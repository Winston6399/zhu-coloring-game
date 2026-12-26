import Barrier.Cases
import Barrier.Bob
namespace Zhu.Local
open Zhu.Examples
def pairOf (a b : Group) : Mask := ⟨(2^a.val + 2^b.val)%256,by omega⟩
theorem exterior : ∀ (a j : Group), a ≠ j →
    pairOf a j ∈ Local.pairs ∧
    (∀ s : Mask, s.val.testBit a.val → dis (pairOf a j) s = false) ∧
    (∀ b : Group, (opp (pairOf a j)).val.testBit b.val = !(b == a || b == j)) := by
  native_decide
theorem sSupply (M : Group → Foot) (S : Family) (k : Nat) (b : Bool) (a j : Group)
    (u : M a = 7) (v : M j ≠ 7) (e : opp (pairOf a j) ∈ S) :
    ∃ i, sSlot (graphData M (S.map Fin.val) k b) a j i := by
  have ne : a ≠ j := by grind
  obtain ⟨t,lt,q⟩ := List.getElem_of_mem e
  let y := S.map Fin.val
  have len : t < y.length := by simpa [y]
  have ep : y[t]?.getD 0 = (opp (pairOf a j)).val := by
    rw [List.getElem?_eq_getElem len,Option.getD_some]
    simp [y,q]
  have yes : ((List.finRange 8).find? fun z => M z != 7 && !(y[t]?.getD 0).testBit z.val) = some j := by
    have sameTest : (fun z : Group => M z != 7 && !(y[t]?.getD 0).testBit z.val) =
        (fun z => z == j) := by
      funext z
      rw [ep,(exterior a j ne).2.2 z]
      by_cases h : z = a
      · subst z; simp [u,ne]
      by_cases h2 : z = j
      · subst z; simp [v]
      have v1 : (z == a) = false := by simp [h]
      have v2 : (z == j) = false := by simp [h2]
      simp [v1,v2]
    rw [sameTest]
    exact (show ∀ j : Group, (List.finRange 8).find? (fun z => z == j) = some j by native_decide) j
  have sm : t < y.length + k := by omega
  have big : ¬ t ≥ y.length + k + 13 := by omega
  refine ⟨⟨t,show t < y.length+k+17 by omega⟩,?_,?_,?_,?_⟩
  · change (if t < y.length+k then _ else _) = _
    rw [if_pos sm];exact yes
  · change (if t < y.length+k then 3 else _) = _
    rw [if_pos sm]
  · intro z
    simp only [graphData]
    change (decide (t ≥ y.length+k+13) && _) = false ∧ (_ && decide (t ≥ y.length+k+13)) = false
    simp [big]
  · intro c
    change (if t < y.length+k then if (y[t]?.getD 0).testBit c.val then (1 : Fin 4) else 0 else _) = _
    rw [if_pos sm,ep,(exterior a j ne).2.2 c]
    by_cases h : c = a
    · simp [h]
    by_cases z : c = j <;> simp [z,h]

def tHit (t : Nat) (c : Group) := (Examples.pairs[t]?.getD 0).testBit c.val
def tCharge (t : Nat) := (List.finRange 8).find? (tHit t)
theorem tSupply (M : Group → Foot) (S : List Nat) (k : Nat) (on : Bool) (a b : Group)
    (p : same a b) : ∃ i, tSlot (graphData M S k on) a b i := by
  have tabs : ∀ a b, same a b → ∃ i : Fin 13,
      (tCharge i.val = some a ∨ tCharge i.val = some b) ∧
      ∀ c, tHit i.val c = (c == a || c == b) := by native_decide
  obtain ⟨t,r,u⟩ := tabs a b p
  let j := S.length + k + t.val
  have lo : ¬ j < S.length+k := by unfold j;omega
  have hi : j < S.length+k+13 := by unfold j;omega
  have eq : j-(S.length+k) = t.val := by unfold j;omega
  refine ⟨⟨j,show j < S.length+k+17 by omega⟩,?_,?_,?_,?_⟩
  · simpa only [graphData,if_neg lo,eq,tCharge,tHit] using r
  · simp [graphData,lo,hi]
  · intro z;simp [graphData,Nat.not_le.mpr hi]
  · intro c
    simp only [graphData,if_neg lo,eq]
    change (if tHit t.val c then (2 : Fin 4) else 0) = _
    rw [u];simp
end Zhu.Local
