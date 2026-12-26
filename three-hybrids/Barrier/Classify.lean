import Barrier.Permute
namespace Zhu.Local
def wide (a b : Mask) : Bool := 6 ≤ pop (a.val ||| b.val)
def common (h : H) := pop (h.1.val &&& h.2.1.val &&& h.2.2.val)
def oriented (h : H) := wide h.1 h.2.1 && wide h.1 h.2.2
def rot (h : H) : H := (h.2.1,h.2.2,h.1)
def facts (h : H) :=
  let n := (residual h).length
  11 ≤ n ∧ (n ≤ 14 →
   (oriented h ∨ oriented (rot h) ∨ oriented (rot (rot h))) ∧ common h ≤ 2 ∧
   (shared h → 12 ≤ n ∧ (n < 14 → normal h ∈ reps)))
instance (h) : Decidable (facts h) := by unfold facts;dsimp only;infer_instance
theorem classification : ∀ x ∈ four, ∀ y ∈ four, ∀ z ∈ four, facts (x,y,z) := by native_decide
theorem info {h} (f : Four h) : facts h := classification _ f.1 _ f.2.1 _ f.2.2
theorem minimum {h ss} (f : Four h) (w : localTest h ss) :
    11 ≤ (residual h).length ∧ (residual h).length ≤ ss.length ∧
    (ss.length ≤ (residual h).length → ∀ p ∈ residual h, opp p ∈ ss) :=
  ⟨(info f).1,optimum (resFacts h).1 (resFacts h).2 (fromTests w)⟩
theorem mandatory {h ss} (f : Four h) (w : localTest h ss) (k : ss.length ≤ 14) (a : shared h) :
    ∀ p ∈ residual h, opp p ∈ ss := by
  obtain ⟨_,b,c⟩ := minimum f w
  by_cases u : (residual h).length < 14
  · have t := (((info f).2 (by omega)).2.2 a).2 u
    intro p m;apply Classical.byContradiction;intro n
    exact safeRep t (Bad.normal (show Bad h from ⟨ss,k,fromTests w,p,m,n⟩))
  exact c (by omega)
def example11 : Family := [190,126,189,125,219,231,215,183,119,159,95]
theorem sharp : (residual (240,204,43)).length = 11 ∧ example11.length = 11 ∧
    localTest (240,204,43) example11 ∧ (240 : Mask) ∈ four ∧ (204 : Mask) ∈ four ∧
    (43 : Mask) ∈ four := by native_decide
#print axioms mandatory
end Zhu.Local
