import Std
namespace Zhu.OpenCtl
def has (x m : Nat) : Bool := x &&& m != 0
theorem injIdx {α} {l : List α} (h : l.Nodup) {i j} (a : i < l.length) (b : j < l.length)
    (e : l[i] = l[j]) : i = j := by
  have h' := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with u|u|u
  · exact False.elim (h' i j a b u e)
  · exact u
  · exact False.elim (h' j i b a u e.symm)

theorem orZero (x y : Nat) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      have g := congrArg (fun z => Nat.testBit z i) h <;> simp at g ⊢ <;> grind
  · rintro ⟨rfl,rfl⟩; rfl
theorem has_or (x y m : Nat) : has (x ||| y) m = (has x m || has y m) := by
  apply Bool.eq_iff_iff.mpr
  simp [has,Nat.and_comm _ m,Nat.and_or_distrib_left,orZero]
  grind
theorem has_join (x a b : Nat) : has x (a ||| b) = (has x a || has x b) := by
  apply Bool.eq_iff_iff.mpr
  simp [has,Nat.and_or_distrib_left,orZero]
  grind

end Zhu.OpenCtl
