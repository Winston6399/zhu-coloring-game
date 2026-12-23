import Lean.Bounds
namespace Zhu
variable {k : Nat} {s : Board k}

abbrev Mark := Fin 9 → Bool
def mark (s : Board k) (a : Fin 9) := hit s (inT a)
def link (a b : Fin 9) (x : V) : Prop :=
  kind x = 32 ∧ broad x = false ∧ reservePoint x = false ∧
  (inT a x ∨ inT b x) ∧
  (∀ y, adj x y → kind y = 1 ∨ kind y = 2 ∨ inT a y ∨ inT b y) ∧
  (∀ i, i ≠ 0 → adj (ringV a 0 i) x) ∧
  (∀ i, i ≠ 0 → adj (ringV b 0 i) x)
def mates (a b : Fin 9) := a ≠ b ∧ (a.val < 4 ↔ b.val < 4)
instance (a b) : Decidable (mates a b) := by unfold mates;infer_instance
instance (a b x) : Decidable (link a b x) := by unfold link;infer_instance
theorem pair_exists : ∀ a b, mates a b → ∃ x, link a b x := by native_decide
def hasPair (f : Mark) := Trees.countP f ≤ 6 → ∃ a b, mates a b ∧ f a = false ∧ f b = false
instance (f) : Decidable (hasPair f) := by unfold hasPair;infer_instance

def restrictBy (f : Mark) (x : V) (a : Fin 9) := f a || !covers x.val a.val
def viable (f : Mark) (d : Option (Fin 9)) (x : V) : Bool :=
  broad x && decide ((∀ i, d = some i → covers x.val i.val = false) ∧
      Trees.countP (restrictBy f x) ≤ 5)
def quota (f : Mark) (d : Option (Fin 9)) :=
  (∀ i, d = some i → f i = true) →
    (if d = none then 6 else 5) - Trees.countP f ≤ vertices.countP (viable f d) ∨
    d ≠ none ∧ 2 ≤ vertices.countP (viable f d)
instance (f d) : Decidable (quota f d) := by unfold quota;infer_instance

def vec (a b c d e f g h i : Bool) (j : Fin 9) : Bool :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | _ => i
theorem data : ∀ a b c d e f g h i, let m := vec a b c d e f g h i; hasPair m ∧ quota m none ∧ ∀ x, quota m (some x) := by native_decide
theorem design (f : Mark) : hasPair f ∧ ∀ d, quota f d := by
  have eq : f = vec (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) := by
    funext i
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  have e := data (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
  exact ⟨e.1,fun d => by cases d with
    | none => exact e.2.1
    | some j => exact e.2.2 j⟩

theorem select_broad {f d} (h : busy s < vertices.countP (viable f d)) :
    ∃ x, broad x ∧ s x = none ∧ (∀ i, d = some i → covers x.val i.val = false) ∧
      Trees.countP (restrictBy f x) ≤ 5 := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt h
  unfold busy total
  suffices ∀ l : List V, l.countP (viable f d) ≤ l.countP (fun j => broad j && (s j).isSome) from this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons,List.countP_cons]
    have v (e : viable f d a = true) : (broad a && (s a).isSome) = true := by
      obtain ⟨b,g⟩ := Bool.and_eq_true_iff.mp e
      exact Bool.and_eq_true_iff.mpr ⟨b,Option.isSome_iff_ne_none.mpr fun n => no ⟨a,b,n,of_decide_eq_true g⟩⟩
    split <;> split <;> first | omega | grind

theorem beacon_ok : ∀ x, broad x →
    (∀ a, inT a x = false) ∧
    (∀ y, adj x y → kind y = 1 ∨ kind y = 2 ∨
      kind y = 16 ∧ ∃ a, inT a y ∧ covers x.val a.val) ∧
    (∀ a : Fin 9, covers x.val a.val → ∀ i, i ≠ 0 → adj (ringV a 0 i) x) := by native_decide
theorem ring_group : ∀ y, kind y = 16 → ∃ a, inT a y := by native_decide

theorem unmarked {a} (h : mark s a = false) : hit s (inT a) ≠ true := Bool.eq_false_iff.mp h
end Zhu
