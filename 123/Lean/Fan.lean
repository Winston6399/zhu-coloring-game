import Lean.Bounds
namespace Zhu
variable {k : Nat} {s : Board k}
def beacon (i : Fin 7) : V := ⟨26+16*i.val,by omega⟩
def shared (x : V) : Bool := decide (∃ i, beacon i = x)
theorem sharer : ∀ x, shared x → kind x = 32 ∧ ∀ a, inT a x = false := by native_decide
theorem ordinary : ∀ a l, shared (satV a l) = false := by native_decide
def busy (s : Board k) := Trees.countP (fun j => (s (beacon j)).isSome)
theorem busy_same {x : V} (a : shared x = false) (c : Fin k) :
    busy (put s x c) = busy s := by
  apply List.countP_congr
  intro i _
  have ne : x ≠ beacon i := fun e =>
    Bool.false_ne_true (a.symm.trans (decide_eq_true (show ∃ j, beacon j = x from ⟨i,e.symm⟩)))
  simp [put,ne]

theorem busy_more (x : V) (c : Fin k) :
    busy (put s x c) ≤ min 7 (busy s + 1) := by
  rw [Nat.le_min]
  constructor
  · exact Nat.le_trans List.countP_le_length (by decide)
  suffices ∀ (l : List (Fin 7)), l.Nodup →
      l.countP (fun j => (put s x c (beacon j)).isSome) ≤
      l.countP (fun j => (s (beacon j)).isSome) + 1 from this Trees (by native_decide)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro nd
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,List.countP_cons]
    by_cases eq : x = beacon a
    · have same : l.countP (fun j => (put s x c (beacon j)).isSome) =
          l.countP (fun j => (s (beacon j)).isSome) := by
        apply List.countP_congr
        intro j h
        have ne : x ≠ beacon j := by
          intro e
          have u : a = j := by
            have he := congrArg Fin.val (eq.symm.trans e)
            simp only [beacon] at he
            omega
          exact no (u ▸ h)
        simp [put,ne]
      rw [same]
      split <;> split <;> omega
    · have := ih ok
      simp only [put,if_neg eq] at *
      split <;> omega

theorem stay_shared {t g} (h : Space s t g) {x} (a : shared x) (c : Fin k) :
    Space (put s x c) t g := by
  have hx := (sharer x a).2
  have u : used (put s x c) = used s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,hx]
  have d : touched (put s x c) = touched s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,Here,inL,hx]
  unfold Space
  rw [u,d]
  exact h

def good (f : Fin 7 → Bool) (d : Option (Fin 7)) (j : Fin 7) : Bool :=
  decide ((∀ i, d = some i → covers j.val i.val = false) ∧
    ∃ a b : Fin 7, a ≠ b ∧ f a = false ∧ f b = false ∧ covers j.val a.val ∧ covers j.val b.val)

def quota (f : Fin 7 → Bool) (d : Option (Fin 7)) :=
  (∀ i, d = some i → f i = true) →
    6 - Trees.countP f ≤ Trees.countP (good f d) ∨
    d ≠ none ∧ 3 ≤ Trees.countP (good f d)
instance (f d) : Decidable (quota f d) := by unfold quota; infer_instance

def vector (a b c d e f g : Bool) (i : Fin 7) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

theorem finite_check : ∀ a b c d e f g, quota (vector a b c d e f g) none ∧ ∀ i, quota (vector a b c d e f g) (some i) := by native_decide

theorem design (f : Fin 7 → Bool) (d : Option (Fin 7)) : quota f d := by
  have eq : f = vector (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  cases d with
  | none => exact (finite_check _ _ _ _ _ _ _).1
  | some i => exact (finite_check _ _ _ _ _ _ _).2 i

theorem select_beacon (p : Fin 7 → Bool) (h : busy s < Trees.countP p) :
    ∃ j, p j = true ∧ s (beacon j) = none := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt h
  unfold busy
  suffices ∀ l : List (Fin 7), l.countP p ≤ l.countP (fun j => (s (beacon j)).isSome) from this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons,List.countP_cons]
    have v (e : p a = true) : (s (beacon a)).isSome :=
      Option.isSome_iff_ne_none.mpr fun n => no ⟨a,e,n⟩
    split <;> split <;> first | omega | grind

theorem beacon_ok : ∀ j, kind (beacon j) = 32 ∧
    (∀ a, inT a (beacon j) = false) ∧
    (∀ y, adj (beacon j) y → kind y = 1 ∨ kind y = 2 ∨
      kind y = 16 ∧ ∃ a, inT a y ∧ covers j.val a.val) ∧
    (∀ a : Fin 7, covers j.val a.val → ∀ l i, i ≠ 0 → adj (ringV a l i) (beacon j)) := by native_decide

theorem ring_group : ∀ y, kind y = 16 → ∃ a, inT a y := by native_decide
end Zhu
