import Barrier.Exclusion
import Barrier.Trim
import Barrier.Small
namespace Zhu.Local

-- No size assumption on the three hybrid supports. They may coincide.
theorem forcedFour {h : H} {ss : Family} (w : localTest h ss) (k : ss.length ≤ 12) :
    Four h := by
  have n : ¬(pop h.1.val < 4 ∨ pop h.2.1.val < 4 ∨ pop h.2.2.val < 4) := by
    intro e
    apply noLight (cut h)
    refine ⟨⟨(trimOK _).1,(trimOK _).1,(trimOK _).1,?_⟩,ss,k,trimCover w⟩
    exact e.imp ((trimOK _).2.1) (fun v => v.imp ((trimOK _).2.1) ((trimOK _).2.1))
  exact largeEnough w k (by omega) (by omega) (by omega)

theorem lowerEleven {h : H} {ss : Family} (w : localTest h ss) : 11 ≤ ss.length := by
  by_cases k : ss.length ≤ 12
  · have q := minimum (forcedFour w k) w
    exact Nat.le_trans q.1 q.2.1
  omega

theorem sharpEleven : (∀ h ss, localTest h ss → 11 ≤ ss.length) ∧
    ∃ h ss, localTest h ss ∧ ss.length = 11 :=
  ⟨fun _ _ w => lowerEleven w,_,_,sharp.2.2.1,sharp.2.1⟩

def generated {h : H} {ss : Family} (w : localTest h ss) (k : ss.length ≤ 12) (extra : Nat) :=
  boardGraph (forcedFour w k) w (Nat.le_trans k (by decide)) extra

theorem unrestricted {h : H} {ss : Family} (w : localTest h ss) (k : ss.length ≤ 12) (extra : Nat) :
    let g := generated w k extra
    Four h ∧ 11 ≤ ss.length ∧ (Examples.vs g).length = 85 + ss.length + extra ∧
    BobWins (g:=g) (k:=5) false (fun _ => none) ∧ ¬Alice g 5 :=
  ⟨forcedFour w k,exclusion (forcedFour w k) w (Nat.le_trans k (by decide)) extra⟩

-- Tightness of the cutoff in forcedFour is a purely local assertion.
def mixed13 : Family := [15,61,94,121,122,167,181,190,199,214,221,235,240]
theorem attainableMixed :
    mixed13.length = 13 ∧ localTest (19,100,136) mixed13 ∧
    pop 19 = 3 ∧ pop 100 = 3 ∧ pop 136 = 2 := by native_decide

#print axioms unrestricted
#print axioms sharpEleven
#print axioms attainableMixed
end Zhu.Local
