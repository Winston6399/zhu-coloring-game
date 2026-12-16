import Limit.Base
namespace Limit
theorem part {α : Type} {l : List α} {x : α} (e : x ∈ l) (f : α → Nat) :
    f x ≤ total l f := by
  induction l with
  | nil => simp at e
  | cons a l ih =>
    rw [cons]
    rcases List.mem_cons.mp e with rfl|e
    · omega
    · have := ih e;omega

-- Choose one partner for each active omission. At most four such omissions
-- could all be hit by a single four-point test.
theorem transversal (d) (l : List Mask) :
    ∃ m, has m d = false ∧ size m ≤ total l (active d) ∧
      ∀ x ∈ l, active d x = 1 → ∃ i, has m i ∧ has x i := by
  induction l with
  | nil => exact ⟨0,zero.2 d,by simp [zero.1],by simp⟩
  | cons a l ih =>
    obtain ⟨m,h,s,t⟩ := ih
    rw [cons]
    by_cases u : active d a = 1
    · obtain ⟨i,ne,hi⟩ := partner d a u
      obtain ⟨g,e⟩ := grow m i
      refine ⟨extend m i,by simp [e,h,Ne.symm ne],by omega,?_⟩
      intro x p q
      rcases List.mem_cons.mp p with rfl|p
      · exact ⟨i,by simp [e],hi⟩
      obtain ⟨j,hj,k⟩ := t x p q
      exact ⟨j,by simp [e,hj],k⟩
    · refine ⟨m,h,by omega,?_⟩
      intro x p q
      rcases List.mem_cons.mp p with rfl|p
      · contradiction
      exact t x p q

theorem many {l} (h : Broad l) (d) (no : total l (single d) = 0) :
    5 ≤ total l (active d) := by
  apply Classical.byContradiction
  intro z
  obtain ⟨m,hd,le,t⟩ := transversal d l
  obtain ⟨y,hy,sy,sub⟩ := enlarge d m hd (by omega)
  have ym : y ∈ tests 4 d :=
    List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨y,rfl⟩,by simp [hy,sy]⟩
  have pos := (h d).1 y ym
  have upper : total l (serves 4 d y) ≤ total l (fun _ => 0) := by
    apply bound
    intro x hx
    by_cases a : active d x = 1
    · obtain ⟨i,mi,xi⟩ := t x hx a
      have ne : meet y x ≠ 0 := fun e => Bool.false_ne_true ((intersect y x e i (sub i mi)).symm.trans xi)
      simp [serves,ne]
    · have hx0 : active d x = 0 := by
        unfold active at a ⊢
        cases z : (has x d && decide (2 ≤ size x) && decide (size x ≤ 5)) <;> simp_all
      have k := inactive d x hx0 (by have := part hx (single d);omega)
      exact Nat.le_trans (part ym (fun m => serves 4 d m x)) (Nat.le_of_eq k)
  rw [constant] at upper
  simp at upper
  omega

theorem count_tests {l k d c} (h : ∀ m ∈ tests k d, c ≤ total l (serves k d m)) :
    (tests k d).length * c ≤ total l (hits k d) := by
  rw [← constant]
  unfold hits
  rw [commute l (tests k d) (fun x m => serves k d m x)]
  exact bound h

theorem local_cost {l} (h : Broad l) (d) : 840 ≤ total l (cost d) := by
  obtain ⟨p,q⟩ := lengths d
  have h4 := count_tests (h d).1
  have h5 := count_tests (h d).2
  rw [p] at h4
  rw [q] at h5
  have a := bound (l:=l) (f:=fun x => 5 * hits 5 d x + 280 * single d x)
    (g:=cost d) (fun x _ => (scores d x).1)
  have b := bound (l:=l) (f:=fun x => 105 * active d x + 5 * hits 4 d x)
    (g:=fun x => cost d x + 70 * single d x) (fun x _ => (scores d x).2)
  simp only [both,times] at a b
  by_cases e : total l (single d) = 0
  · have := many h d e
    omega
  omega

theorem broad_minimum {l} (h : Broad l) : 14 ≤ l.length := by
  have a := bound (l:=I) (f:=fun _ => 840) (g:=fun d => total l (cost d))
    (fun i _ => local_cost h i)
  rw [constant,commute] at a
  have b := bound (l:=l) (f:=fun x => total I (fun d => cost d x)) (g:=fun _ => 560)
    (fun x _ => budget x)
  rw [constant] at b
  have : I.length = 9 := by decide
  omega
#print axioms broad_minimum
end Limit
