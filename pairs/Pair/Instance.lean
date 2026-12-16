import Pair.Main
import Lean.Geometry
namespace Pair

def sameClass (a b : Fin 9) : Bool :=
  a < b && ((a < 4 && b < 4) || (a ≥ 4 && b ≥ 4))
def pairPoint (a b : Fin 9) : Zhu.V :=
  ⟨(74 + Zhu.listPair.idxOf (a.val,b.val)) % 107, by omega⟩
def enough (f : Fin 9 → Bool) :=
  (List.finRange 9).countP f < 7 →
    ∃ a b, sameClass a b ∧ f a ≠ true ∧ f b ≠ true
def tuple (a b c d e f g h i : Bool) (j : Fin 9) :=
  [a,b,c,d,e,f,g,h,i][j.val]?.getD false
theorem enough_all (p : Fin 9 → Bool) : enough p := by
  have test : ∀ a b c d e f g h i, (List.finRange 9).countP (tuple a b c d e f g h i) < 7 →
      ∃ u v, sameClass u v ∧ tuple a b c d e f g h i u ≠ true ∧
        tuple a b c d e f g h i v ≠ true := by native_decide
  have eq : p = tuple (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) := by
    funext j
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases this with e|e|e|e|e|e|e|e|e <;> rw [e] <;> rfl
  rw [eq]
  exact test _ _ _ _ _ _ _ _ _

def example107 : Layout where
  n := 107
  kind := Zhu.kind
  adj := Zhu.adj
  symmetric := Zhu.symmetric
  loopless := Zhu.loopless
  kind_cases := Zhu.kind_cases
  ctl_adj := by native_decide
  hub := by native_decide
  hb := by native_decide
  inT := Zhu.inT
  outsideT := Zhu.outsideT
  onlyT := by native_decide
  ringV := fun a => Zhu.ringV a 0
  leaf_kind := fun a => Zhu.leaf_kind a 0
  ring_adj := fun a => Zhu.ring_adj a 0
  adj01 := by native_decide
  stock := fun x => ⟨104+x.val,by omega⟩
  distinct := by decide
  outside := by native_decide
  spare := by native_decide
  bond := sameClass
  pairV := pairPoint
  dense := enough_all
  pair_adj := by native_decide

section
local instance : Layout := example107

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem end_ok (a b r : Fin 9) (m : bond a b) (h : r = a ∨ r = b) :
    Nonempty (Tip r (pairV a b)) := by
  refine ⟨⟨Zhu.ringV r 0,Zhu.root r,?_,?_,?_⟩⟩
  · clear h
    revert r
    native_decide
  · clear h
    revert r
    native_decide
  · revert a b r
    native_decide

theorem zones : Forest :=
  fun a b m => ⟨end_ok a b _ m (.inl rfl),end_ok a b _ m (.inr rfl)⟩

theorem tested : Bob 5 := obstruction zones
#print axioms tested
end
end Pair
