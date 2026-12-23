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
def excluding (a : Fin 9) : V := ⟨90+a.val/3,by omega⟩
theorem excluding_ok : ∀ i, broad (excluding i) ∧ covers (excluding i).val i.val = false := by native_decide
def law (f : Mark) : Prop :=
  hasPair f ∧ ∀ i, Trees.countP (restrictBy f (excluding i)) ≤
    Trees.countP f + (if f i then 2 else 3)
instance (f) : Decidable (law f) := by unfold law;infer_instance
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
theorem data : ∀ a b c d e f g h i, law (vec a b c d e f g h i) := by native_decide
theorem design (f : Mark) : law f := by
  have eq : f = vec (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) := by
    funext i
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  have e := data (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
  exact e
theorem form : ∀ x, broad x → ∃ i, x = excluding i := by native_decide
theorem beacon_ok : ∀ x, broad x →
    (∀ a, inT a x = false) ∧
    (∀ y, adj x y → kind y = 1 ∨ kind y = 2 ∨
      kind y = 16 ∧ ∃ a, inT a y ∧ covers x.val a.val) ∧
    (∀ a : Fin 9, covers x.val a.val → ∀ i, i ≠ 0 → adj (ringV a 0 i) x) := by native_decide
theorem ring_group : ∀ y, kind y = 16 → ∃ a, inT a y := by native_decide

theorem unmarked {a} (h : mark s a = false) : hit s (inT a) ≠ true := Bool.eq_false_iff.mp h
end Zhu

namespace Zhu
theorem afterReply {f : Mark} (j : V) :
    Trees.countP (fun i => f i || inT i j) ≤ Trees.countP f + 1 := by
  suffices ∀ u : List (Fin 9), u.Nodup →
      u.countP (fun i => f i || inT i j) ≤ u.countP f + 1 from this Trees (by native_decide)
  intro u
  induction u with
  | nil => simp
  | cons a u ih =>
    intro nd
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,List.countP_cons]
    by_cases e : inT a j = true
    · have eq : u.countP (fun i => f i || inT i j) = u.countP f := by
        apply List.countP_congr
        intro i hi
        have ne : inT i j ≠ true := fun g => no ((onlyT _ _ _ g e) ▸ hi)
        simp [ne]
      rw [eq];split <;> split <;> omega
    · have := ih ok
      simp only [Bool.eq_false_iff.mpr e,Bool.or_false]
      split <;> omega

end Zhu
