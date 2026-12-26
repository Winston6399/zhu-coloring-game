import Barrier.Broad
namespace Zhu.Local
theorem rotateTests {h ss} (w : localTest h ss) : localTest (rot h) ss := by
  intro p e i v
  have a := w p e i v
  simp only [rot,Bool.or_eq_true] at a ⊢
  grind

theorem fifth {h : H} {ss : Family} (f : oddOne h) (w : localTest h ss)
    (n : ss.length ≤ 14) (k : Nat) : accepted (construct h ss k) := by
  obtain ⟨a,b,c⟩ := f
  have v := Nat.le_trans (optimum (resFacts h).1 (resFacts h).2 (fromTests w)).1 n
  have union := largePairs _ a _ b _ c v
  change oriented h = true at union
  simp only [oriented,wide,Bool.and_eq_true,decide_eq_true_eq] at union
  have p : ∀ x ∈ four, 4 ≤ pop x.val := by native_decide
  have q : ∀ x ∈ five, 4 ≤ pop x.val := by native_decide
  have wideH := spreadFrom (h:=h) ⟨p _ a,p _ b,q _ c⟩ union.1 union.2
  exact fromStars a wideH (fun _ y _ z => required ⟨a,b,c⟩ w n y z) k

-- Rotations only change the names of the three hybrid vertices.
theorem atLeastFour {h : H} {ss : Family} (b : big h) (w : localTest h ss)
    (n : ss.length ≤ 14) (k : Nat) :
    ∃ g : Layout, (g.toData = construct h ss k ∨
        g.toData = construct (rot h) ss k ∨ g.toData = construct (rot (rot h)) ss k) ∧
      (Examples.vs g).length = 85 + ss.length + k ∧
      BobWins (g:=g) (k:=5) false (fun _ => none) ∧ ¬Alice g 5 := by
  suffices ex : ∃ m, (m = h ∨ m = rot h ∨ m = rot (rot h)) ∧ accepted (construct m ss k) by
    obtain ⟨m,e,v⟩ := ex
    refine ⟨⟨_,v⟩,?_,?_,bobFive _,Control.obstruction _⟩
    · change construct m ss k = _ ∨ construct m ss k = _ ∨ construct m ss k = _
      rcases e with rfl|rfl|rfl <;> simp
    · simp [Examples.vs,construct,Examples.graphData];omega
  rcases sizes b w n with f|f|f|f
  · refine ⟨align h,?_,build f w n k⟩
    unfold align;split
    · exact .inl rfl
    split
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  · exact ⟨h,.inl rfl,fifth f w n k⟩
  · exact ⟨rot h,.inr (.inl rfl),fifth f (rotateTests w) n k⟩
  exact ⟨rot (rot h),.inr (.inr rfl),fifth f (rotateTests (rotateTests w)) n k⟩
#print axioms atLeastFour
end Zhu.Local
