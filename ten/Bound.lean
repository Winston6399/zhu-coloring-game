import Std
namespace WideBound

abbrev UnitId := Fin 10
abbrev Support := Fin 1024
def points := List.finRange 10
def bit (m : Support) (p : UnitId) := m.val.testBit p.val
def pairs : List Nat := [3,5,9,17,6,10,18,12,20,24]
def demands (p : UnitId) : List Nat :=
  ((pairs.flatMap fun a => pairs.map fun b => a + 32*b).filter fun f => !f.testBit p.val)
def serves (p : UnitId) (m : Support) (f : Nat) :=
  !bit m p && (m.val &&& f == f)
def Covers (L : List Support) : Prop :=
  ∀ p, ∀ f ∈ demands p, ∃ m ∈ L, serves p m f

def single (p : UnitId) (m : Support) :=
  !bit m p && points.all (fun q => q == p || bit m q)
def active (p : UnitId) (m : Support) := (demands p).any (serves p m)
def total {α} (l : List α) (f : α → Nat) := (l.map f).sum
def gain (p : UnitId) (m : Support) :=
  if single p m then 105 else
    total (demands p) (fun f => (serves p m f).toNat) + 15*(active p m).toNat

theorem card : ∀ p, (demands p).length = 60 := by native_decide
theorem price : ∀ m, total points (fun p => gain p m) ≤ 105 := by native_decide
theorem excludes : ∀ p m, active p m → single p m ≠ true →
    ∃ q, q ≠ p ∧ ∀ f ∈ demands p, f.testBit q.val → serves p m f = false := by
  native_decide
theorem meet : ∀ p a b : UnitId, a ≠ p → b ≠ p →
    ∃ f ∈ demands p, f.testBit a.val ∧ f.testBit b.val := by native_decide
theorem other : ∀ p : UnitId, ∃ a : UnitId, a ≠ p := by native_decide

theorem need {L} (c : Covers L) (p) (ns : ∀ m ∈ L, single p m ≠ true) :
    3 ≤ (L.filter (active p)).length := by
  let t := L.filter (active p)
  have h (f) (hf : f ∈ demands p) : ∃ m ∈ t, serves p m f := by
    obtain ⟨m,a,b⟩ := c p f hf
    exact ⟨m,List.mem_filter.mpr ⟨a,List.any_eq_true.mpr ⟨_,hf,b⟩⟩,b⟩
  have e (m) (hm : m ∈ t) := excludes p m (List.mem_filter.mp hm).2 (ns m (List.mem_filter.mp hm).1)
  change 3 ≤ t.length
  generalize t = z at h e ⊢
  match z with
  | [] =>
    obtain ⟨q,n⟩ := other p
    obtain ⟨f,hf,_⟩ := meet p q q n n
    simpa using h f hf
  | [i] =>
    obtain ⟨a,n,u⟩ := e i (by simp)
    obtain ⟨f,hf,w,_⟩ := meet p a a n n
    obtain ⟨m,hm,r⟩ := h f hf
    simp only [List.mem_singleton] at hm
    subst m
    exact (Bool.false_ne_true ((u _ hf w).symm.trans r)).elim
  | [i,j] =>
    obtain ⟨a,n,u⟩ := e i (by simp)
    obtain ⟨b,o,v⟩ := e j (by simp)
    obtain ⟨f,hf,w,w'⟩ := meet p a b n o
    obtain ⟨m,hm,r⟩ := h f hf
    simp at hm
    rcases hm with rfl|rfl
    · exact (Bool.false_ne_true ((u _ hf w).symm.trans r)).elim
    exact (Bool.false_ne_true ((v _ hf w').symm.trans r)).elim
  | _::_::_::_ => simp

theorem interchange {α β} (l : List α) (r : List β) (f : α → β → Nat) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons b r h =>
      simp only [total,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add] at *
      exact h
  | cons a l ih =>
    have dist : total r (fun b => f a b + total l (fun x => f x b)) =
        total r (f a) + total r (fun b => total l (fun x => f x b)) := by
      clear ih
      induction r with
      | nil => rfl
      | cons b r h => simp only [total,List.map_cons,List.sum_cons] at *;omega
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem lower {α} {l : List α} {f : α → Nat} {n : Nat} (h : ∀ x ∈ l, n ≤ f x) :
    l.length*n ≤ total l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have t := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have u := h a (by simp)
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul] at *
    omega

theorem contains {α} {l : List α} {f : α → Nat} {x : α} (hx : x ∈ l) :
    f x ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    exact Nat.le_trans (ih h) (by omega)

theorem cost {L} (c : Covers L) (p) : 105 ≤ total L (gain p) := by
  by_cases found : ∃ m ∈ L, single p m
  · obtain ⟨m,h,s⟩ := found
    exact Nat.le_trans (show 105 ≤ gain p m by simp [gain,s]) (contains h)
  have ns : ∀ m ∈ L, single p m ≠ true := fun m h e => found ⟨m,h,e⟩
  let val := fun (m : Support) (f : Nat) => (serves p m f).toNat
  have eq (l : List Support) (n : ∀ m ∈ l, single p m ≠ true) :
      total l (gain p) = total l (fun m => total (demands p) (val m)) + 15*(l.filter (active p)).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have h := ih fun x hx => n x (List.mem_cons_of_mem _ hx)
      have k := n a (by simp)
      simp only [total,List.map_cons,List.sum_cons,gain,k,List.filter_cons,val] at *
      cases active p a <;> simp <;> omega
  rw [eq L ns,interchange]
  have bound : (demands p).length * 1 ≤ total (demands p) (fun f => total L (fun m => val m f)) := by
    apply lower
    intro f hf
    obtain ⟨m,hm,s⟩ := c p f hf
    exact Nat.le_trans (show 1 ≤ val m f by simp [val,s]) (contains (f:=fun a => val a f) hm)
  have := need c p ns
  rw [card] at bound
  omega

theorem minimum {L} (c : Covers L) : 10 ≤ L.length := by
  have h : points.length * 105 ≤ total points (fun p => total L (gain p)) :=
    lower (fun x _ => cost c x)
  rw [interchange,show points.length = 10 by decide] at h
  have upper (l : List Support) : total l (fun m => total points (fun p => gain p m)) ≤ 105*l.length := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have := price a
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  have := upper L
  omega
def family : List Support := [1022,1021,1019,1015,1007,991,959,895,767,511]
theorem attainable : Covers family ∧ family.length = 10 := by
  unfold Covers
  native_decide
theorem extremal : ∀ m : Support, total points (fun p => gain p m) = 105 → m ∈ family := by native_decide
theorem necessary : ∀ m ∈ family, ∃ p, ∃ f ∈ demands p, ∀ n ∈ family, serves p n f → n = m := by native_decide

theorem unique {L} (c : Covers L) (size : L.length = 10) : ∀ m, m ∈ L ↔ m ∈ family := by
  let value := fun m => total points (fun p => gain p m)
  have h : points.length * 105 ≤ total points (fun p => total L (gain p)) :=
    lower (fun x _ => cost c x)
  rw [interchange,show points.length = 10 by decide] at h
  have eq (l : List Support) : total l value +
      total l (fun m => 105 - value m) = 105*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have bound : value a ≤ 105 := price a
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  have inFamily (m) (hm : m ∈ L) : m ∈ family := by
    have gap := contains (f:=fun x => 105 - value x) hm
    change 105 - value m ≤ total L (fun x => 105 - value x) at gap
    have balance := eq L
    change 10*105 ≤ total L value at h
    have bound : value m ≤ 105 := price m
    apply extremal
    change value m = 105
    omega
  intro m
  refine ⟨inFamily m,?_⟩
  intro hm
  obtain ⟨p,f,hf,one⟩ := necessary m hm
  obtain ⟨n,hn,w⟩ := c p f hf
  exact (one n (inFamily n hn) w) ▸ hn
#print axioms unique
#print axioms minimum
#print axioms attainable
end WideBound
