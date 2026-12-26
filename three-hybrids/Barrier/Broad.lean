import Barrier.Unrestricted
namespace Zhu.Local
def five := masks.filter fun s => pop s.val == 5
def big (h : H) := 4 ≤ pop h.1.val ∧ 4 ≤ pop h.2.1.val ∧ 4 ≤ pop h.2.2.val
def oddOne (h : H) := h.1 ∈ four ∧ h.2.1 ∈ four ∧ h.2.2 ∈ five

theorem sizeInfo : ∀ s : Mask, 4 ≤ pop s.val →
    (s ∈ four ∧ avoided s = 6) ∨ (s ∈ five ∧ avoided s = 3) ∨ avoided s ≤ 1 := by native_decide
theorem sizes {h} {ss : Family} (b : big h) (w : localTest h ss) (k : ss.length ≤ 14) :
    Four h ∨ oddOne h ∨ oddOne (rot h) ∨ oddOne (rot (rot h)) := by
  have l := tallyLarge h
  have u := (optimum (resFacts h).1 (resFacts h).2 (fromTests w)).1
  have a := sizeInfo _ b.1
  have d := sizeInfo _ b.2.1
  have e := sizeInfo _ b.2.2
  simp only [Four,oddOne,rot]
  rcases a with ⟨p,p1⟩|⟨p,p1⟩|p1 <;> rcases d with ⟨q,q1⟩|⟨q,q1⟩|q1 <;>
    rcases e with ⟨r,r1⟩|⟨r,r1⟩|r1 <;> first | omega | simp [p,q,r]
theorem largePairs : ∀ x ∈ four, ∀ y ∈ four, ∀ z ∈ five,
    (residual (x,y,z)).length ≤ 14 → oriented (x,y,z) := by native_decide

def shrink (s : Mask) (a : Group) : Mask :=
  let j := ((List.range 8).find? fun i => i != a.val && s.val.testBit i).getD 0
  ⟨(s.val - 2^j)%256, by omega⟩
theorem shrunk : ∀ z ∈ five, ∀ a : Group,
    shrink z a ∈ four ∧ inside (shrink z a) a = inside z a ∧
    (∀ p ∈ pairs, ∀ i ∈ tests p, direct p i z → direct p i (shrink z a)) := by native_decide
theorem required {h : H} {ss} (f : oddOne h) (w : localTest h ss) (n : ss.length ≤ 14)
    {a} (u : profile h a = 7) {j} (e : a ≠ j) : opp (pairOf a j) ∈ ss := by
  let l : H := (h.1,h.2.1,shrink h.2.2 a)
  obtain ⟨b,r,t⟩ := shrunk _ f.2.2 a
  have hitL : localTest l ss := by
    intro p m i q
    have k := w p m i q
    simp only [l,Bool.or_eq_true] at k ⊢
    exact k.imp_left fun s => s.imp_right (t p m i q)
  have both : profile l a = 7 := by
    rw [(profileBits l a).2.2.2]
    simpa only [l,r] using (profileBits h a).2.2.2.mp u
  have y := sharedAt both
  exact mandatory (h:=l) ⟨f.1,f.2.1,b⟩ hitL n y.1 _ (y.2 _ e)
end Zhu.Local
