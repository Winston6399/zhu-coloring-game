import Barrier.Profiles
import Barrier.Classify
namespace Zhu.Local
-- Reorder the hybrids so that the two large unions meet at the first hybrid.
def align (h : H) := if oriented h then h else if oriented (rot h) then rot h else rot (rot h)

theorem turn {h ss} (f : Four h) (w : localTest h ss) :
    Four (rot h) ∧ localTest (rot h) ss := by
  refine ⟨⟨f.2.1,f.2.2,f.1⟩,?_⟩
  intro p e i v
  have a := w p e i v
  simp only [rot,Bool.or_eq_true] at a ⊢
  grind

theorem alignFacts {h ss} (f : Four h) (w : localTest h ss) (k : ss.length ≤ 14) :
    Four (align h) ∧ localTest (align h) ss ∧ oriented (align h) := by
  have n := Nat.le_trans (minimum f w).2.1 k
  have a := ((info f).2 n).1
  obtain ⟨p,q⟩ := turn f w
  obtain ⟨r,t⟩ := turn p q
  unfold align
  split
  · exact ⟨f,w,by assumption⟩
  next v =>
    split
    · exact ⟨p,q,by assumption⟩
    next u => exact ⟨r,t,(a.resolve_left v).resolve_left u⟩

theorem build {h ss} (f : Four h) (w : localTest h ss) (k : ss.length ≤ 14) (extra : Nat) :
    accepted (construct (align h) ss extra) := by
  obtain ⟨v,t,b⟩ := alignFacts f w k
  simp only [oriented,wide,Bool.and_eq_true,decide_eq_true_eq] at b
  exact enoughSlots v (spreadOf v b.1 b.2) (mandatory v t k) extra

def boardGraph {h ss} (f : Four h) (w : localTest h ss) (k : ss.length ≤ 14)
    (extra : Nat) : Layout := ⟨_,build f w k extra⟩

-- This is the full graph-level corollary. The estimate for ss is independent
-- of the number of additional empty supports.
theorem exclusion {h ss} (f : Four h) (w : localTest h ss) (k : ss.length ≤ 14) (extra : Nat) :
    let g := boardGraph f w k extra
    11 ≤ ss.length ∧ (Examples.vs g).length = 85 + ss.length + extra ∧
    BobWins (g:=g) (k:=5) false (fun _ => none) ∧ ¬Alice g 5 := by
  have u := minimum f w
  refine ⟨Nat.le_trans u.1 u.2.1,?_,bobFive _,Control.obstruction _⟩
  simp [Examples.vs,boardGraph,construct,Examples.graphData]
  omega
#print axioms exclusion
end Zhu.Local
