import Std
namespace Zhu.NewBound
-- Totals and mask notation from the 107-vertex covering bound.
def total {α} (l : List α) (f : α → Nat) : Nat := (l.map f).sum
section
variable {α β : Type} (l : List α) (r : List β) (f g : α → Nat)
@[simp] theorem nil : total [] f = 0 := by simp [total]
@[simp] theorem cons (x : α) : total (x::l) f = f x + total l f := by simp [total]
theorem bound {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [cons]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun b u => h b (by simp [u])))
theorem both : total l (fun a => f a + g a) = total l f + total l g := by
  induction l <;> simp_all <;> omega
theorem times (k) : total l (fun a => k * f a) = k * total l f := by
  induction l <;> simp_all [Nat.mul_add]
theorem timesR (k) : total l (fun a => f a * k) = total l f * k := by
  induction l <;> simp_all [Nat.add_mul]
theorem constant (k) : total l (fun _ => k) = l.length * k := by
  induction l <;> simp_all [Nat.add_mul] <;> omega
theorem commute (h : α → β → Nat) :
    total l (fun a => total r (h a)) = total r (fun b => total l (fun a => h a b)) := by
  induction l with
  | nil => simp [constant]
  | cons a l ih => simp only [cons,ih,both]
theorem congrT {f g : α → Nat} (h : ∀ a, f a = g a) : total l f = total l g := by
  rw [funext h]
end

abbrev Point := Fin 9
abbrev I := List.finRange 9
abbrev Mask := Fin 512
abbrev masks := List.finRange 512
def has (m : Mask) (d : Point) := m.val.testBit d.val
def size (m : Mask) := I.countP (has m)
def meet (m n : Mask) := I.countP (fun i => has m i && has n i)
def tests (k : Nat) (d : Point) := masks.filter fun m => !has m d && size m == k
private def five := I.map (tests 5)
private def six := I.map (tests 6)
private def get5 (d : Point) := five[d.val]?.getD []
private def get6 (d : Point) := six[d.val]?.getD []
private theorem table5 : tests 5 = get5 := by
  funext d
  exact (show ∀ i, tests 5 i = get5 i by native_decide) d
private theorem table6 : tests 6 = get6 := by
  funext d
  exact (show ∀ i, tests 6 i = get6 i by native_decide) d
def serves (k : Nat) (d : Point) (m x : Mask) :=
  (has x d && decide (meet m x ≤ k-4)).toNat
def hits (k : Nat) (d : Point) (x : Mask) :=
  total (tests k d) (fun m => serves k d m x)

def Good (l : List Mask) :=
  ∀ d, (∀ m ∈ tests 5 d, 1 ≤ total l (serves 5 d m)) ∧
        (∀ m ∈ tests 6 d, 2 ≤ total l (serves 6 d m))

def small (d : Point) (x : Mask) := (has x d && size x ≤ 2).toNat
def kind (n : Nat) (d : Point) (x : Mask) := has x d && size x == n
def cnt (n : Nat) (d : Point) (x : Mask) := (kind n d x).toNat

def charge (d : Point) (x : Mask) :=
  30 * small d x + 20 * cnt 3 d x + 15 * cnt 4 d x + 12 * cnt 5 d x
theorem budget : ∀ x, total I (fun d => charge d x) ≤ 60 := by native_decide
theorem score : ∀ d x, hits 6 d x =
    28 * small d x + 28 * cnt 3 d x + 18 * cnt 4 d x + 6 * cnt 5 d x := by
  simp only [hits,table6]
  native_decide
theorem lengths : ∀ d, (tests 6 d).length = 28 := by native_decide
theorem together : ∀ d x, kind 3 d x → ∀ y, kind 3 d y →
    ∃ m ∈ tests 5 d, serves 5 d m x = 0 ∧ serves 5 d m y = 0 := by
  have test : ∀ d, ((masks.filter (kind 3 d)).all fun x =>
        (masks.filter (kind 3 d)).all fun y =>
          (tests 5 d).any fun m => serves 5 d m x == 0 && serves 5 d m y == 0) = true := by
    simp only [table5]
    native_decide
  simp only [List.all_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at test
  intro d x a y b
  exact test d x (List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨x,rfl⟩,a⟩)
    y (List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨y,rfl⟩,b⟩)
theorem other : ∀ d x, small d x + cnt 4 d x + cnt 5 d x = 0 →
    kind 3 d x = false → ∀ m ∈ tests 5 d, serves 5 d m x = 0 := by
  have test : ∀ d x, small d x + cnt 4 d x + cnt 5 d x = 0 →
      kind 3 d x = false → ((tests 5 d).all fun m => serves 5 d m x == 0) = true := by
    simp only [table5]
    native_decide
  simpa only [List.all_eq_true,beq_iff_eq] using test

theorem reduced (d m) (hm : m ∈ tests 5 d) (l : List Mask)
    (h : total l (small d) + total l (cnt 4 d) + total l (cnt 5 d) = 0) :
    total l (serves 5 d m) = total (l.filter (kind 3 d)) (serves 5 d m) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [cons] at h
    specialize ih (by omega)
    by_cases r : kind 3 d x = true
    · simp [r,ih]
    · have e := other d x (by omega) (Bool.eq_false_iff.mpr r) m hm
      simp [r,ih,e]

theorem two_bad {l} (h : Good l) (d)
    (z : total l (small d) + total l (cnt 4 d) + total l (cnt 5 d) = 0)
    (t : total l (cnt 3 d) = 2) : False := by
  have eq : (l.filter (kind 3 d)).length = total l (cnt 3 d) := by
    clear t z h
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [cons]
      cases e : kind 3 d x <;> simp [e,ih,cnt,Nat.add_comm]
  have pair (q : List Mask) (hq : q.length = 2) : ∃ x y, q = [x,y] := by
    match q with
    | x::y::r =>
      have hr : r = [] := by simpa using hq
      exact ⟨x,y,by rw [hr]⟩
    | [] => simp at hq
    | [_] => simp at hq
  obtain ⟨x,y,e⟩ := pair _ (eq.trans t)
  have kx : kind 3 d x := (List.mem_filter.mp (show x ∈ l.filter (kind 3 d) by simp [e])).2
  have ky : kind 3 d y := (List.mem_filter.mp (show y ∈ l.filter (kind 3 d) by simp [e])).2
  obtain ⟨m,hm,a,b⟩ := together d x kx y ky
  have := (h d).1 m hm
  rw [reduced d m hm l z,e] at this
  simp [a,b] at this

theorem local_cost {l} (h : Good l) (d) : 48 ≤ total l (charge d) := by
  have a : total (tests 6 d) (fun _ => 2) ≤ total (tests 6 d) (fun m => total l (serves 6 d m)) :=
    bound (h d).2
  rw [constant,lengths,commute] at a
  have e : (fun x => total (tests 6 d) (fun m => serves 6 d m x)) =
      (fun x => 28 * small d x + 28 * cnt 3 d x + 18 * cnt 4 d x + 6 * cnt 5 d x) :=
    funext (score d)
  rw [e] at a
  unfold charge
  simp only [both,times] at a ⊢
  apply Classical.byContradiction
  intro low
  apply two_bad h d
  all_goals
    by_cases i : total l (small d) = 0
    · have tri : total l (cnt 3 d) = 0 ∨ total l (cnt 3 d) = 1 ∨ total l (cnt 3 d) = 2 ∨ 3 ≤ total l (cnt 3 d) := by omega
      have four : total l (cnt 4 d) = 0 ∨ total l (cnt 4 d) = 1 ∨ total l (cnt 4 d) = 2 ∨ 3 ≤ total l (cnt 4 d) := by omega
      rcases tri with v|v|v|v <;> rcases four with r|r|r|r <;> omega
    · omega

theorem lower {l} (h : Good l) : 8 ≤ l.length := by
  have a := bound (l:=I) (f:=fun _ => 48) (g:=fun d => total l (charge d))
    (fun i _ => local_cost h i)
  rw [constant,commute] at a
  have b := bound (l:=l) (f:=fun x => total I (fun d => charge d x)) (g:=fun _ => 60)
    (fun x _ => budget x)
  rw [constant] at b
  have : I.length = 9 := by decide
  omega

def exampleMasks : List Mask := [3,12,48,192,256,7,56,448]
theorem sharp : (Good exampleMasks ∧ exampleMasks.length = 8) ∧
    ∀ l, Good l → 8 ≤ l.length := by
  refine ⟨⟨?_,by decide⟩,fun _ h => lower h⟩
  unfold Good
  simp only [table5,table6]
  native_decide
#print axioms sharp
end Zhu.NewBound
