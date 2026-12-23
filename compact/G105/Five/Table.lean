import Five.Cycle
namespace Zhu.Small
open Zhu.Cycle
abbrev R := Fin 6 → Fin 4
def patch (r : R) (i : Fin 6) (c : Fin 4) : R := fun j => if i = j then c else r j
def prim (c : Fin 4) := c = 1 ∨ c = 2
instance (c : Fin 4) : Decidable (prim c) := by unfold prim;infer_instance
def freeB (r : R) (i : Fin 6) (c : Fin 4) :=
  r i = 0 ∧ prim c ∧ r (next i) ≠ c ∧ r (prev i) ≠ c
instance (r i c) : Decidable (freeB r i c) := by unfold freeB;infer_instance
def poss (r : R) (i : Fin 6) (c : Fin 4) := r i = c ∨ freeB r i c
instance (r i c) : Decidable (poss r i c) := by unfold poss;infer_instance
def good (r : R) (i : Fin 6) := r i = 0 →
  ¬(poss r (next i) 1 ∧ poss r (prev i) 2) ∧ ¬(poss r (next i) 2 ∧ poss r (prev i) 1)
instance (r i) : Decidable (good r i) := by unfold good;infer_instance
def normal (r : R) := ∃ i c, freeB r i c ∧ ∀ j, good (patch r i c) j
instance (r) : Decidable (normal r) := by unfold normal;infer_instance
def dist (i j : Fin 6) := j = i+2 ∨ j = i+4
instance (i j) : Decidable (dist i j) := by unfold dist;infer_instance
def safeN (r : R) (i j : Fin 6) :=
  (prim (r (next j)) ∨ next j = next i ∨ next j = prev i) ∧
  (prim (r (prev j)) ∨ prev j = next i ∨ prev j = prev i)
instance (r i j) : Decidable (safeN r i j) := by unfold safeN;infer_instance
def respond (r : R) := (∀ j, r j ≠ 0) ∨ normal r ∨
  ∃ i, r i = 3 ∧ ∀ j, dist i j → ∃ x c, freeB r x c ∧
    safeN (patch r x c) i j ∧ ∀ k, k ≠ j → good (patch r x c) k
instance (r) : Decidable (respond r) := by unfold respond;infer_instance
def waitOK (r : R) := normal r ∨ ∃ i, r i = 3 ∧ ∀ j, i ≠ j → r j = 0
instance (r) : Decidable (waitOK r) := by unfold waitOK;infer_instance
def zeros (r : R) := (List.finRange 6).countP (fun i => r i == 0)
def valid (r : R) := (∀ i, r i = 0 ∨ r i = 3) →
  (zeros r % 2 = 1 → waitOK r) ∧ ∀ j c, freeB r j c → respond (patch r j c)
instance (r) : Decidable (valid r) := by unfold valid;infer_instance
def mk (a b c d e f : Fin 4) : R := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f
theorem table (r : R) : valid r := by
  have test : ∀ a b c d e f, valid (mk a b c d e f) := by native_decide
  have ext : r = mk (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) := by
    funext i
    have g : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    rcases g i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [ext];apply test
end Zhu.Small
