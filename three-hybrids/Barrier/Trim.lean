import Barrier.Mixed
namespace Zhu.Local
def trim (s : Mask) : Mask :=
  let t := ((List.range 8).filter (fun i => s.val.testBit i)).take 4
  if t.length < 2 then 3 else ⟨((t.map (fun i => 2^i)).sum)%256,by omega⟩
def cut (h : H) : H := (trim h.1,trim h.2.1,trim h.2.2)
theorem trimOK : ∀ s : Mask, reduced (trim s) ∧
    (pop s.val < 4 → pop (trim s).val < 4) ∧
    (∀ p ∈ pairs, ∀ i ∈ tests p, direct p i s → direct p i (trim s)) := by native_decide
theorem trimCover {h ss} (v : localTest h ss) : localTest (cut h) ss := by
  intro p m i e
  have u := v p m i e
  simp only [cut,Bool.or_eq_true] at u ⊢
  exact u.imp_left (fun t => t.imp (fun b => b.imp ((trimOK _).2.2 p m i e)
    ((trimOK _).2.2 p m i e)) ((trimOK _).2.2 p m i e))

def avoided (s : Mask) := (pairs.filter (fun p => dis p s)).length
theorem counts : ∀ s : Mask, 4 ≤ pop s.val →
    avoided s ≤ 6 ∧ (4 < pop s.val → avoided s ≤ 3) ∧ (pop s.val = 4 → s ∈ four) := by
  native_decide
theorem tallyLarge (h : H) :
    28 ≤ (residual h).length + avoided h.1 + avoided h.2.1 + avoided h.2.2 := by
  suffices t : ∀ l : Family, l.length ≤
      (l.filter fun p => !dis p h.1 && !dis p h.2.1 && !dis p h.2.2).length +
      (l.filter fun p => dis p h.1).length + (l.filter fun p => dis p h.2.1).length +
      (l.filter fun p => dis p h.2.2).length by
    have e := t pairs;rw [geometry.2.1] at e;exact e
  intro l;induction l with
  | nil => simp
  | cons p l ih =>
    cases a : dis p h.1 <;> cases b : dis p h.2.1 <;> cases c : dis p h.2.2 <;>
      simp [a,b,c] <;> omega

theorem largeEnough {h : H} {ss : Family} (t : localTest h ss) (k : ss.length ≤ 12)
    (a : 4 ≤ pop h.1.val) (b : 4 ≤ pop h.2.1.val) (c : 4 ≤ pop h.2.2.val) : Four h := by
  have low := tallyLarge h
  have high := (optimum (resFacts h).1 (resFacts h).2 (fromTests t)).1
  obtain ⟨u,x,m⟩ := counts _ a
  obtain ⟨v,y,n⟩ := counts _ b
  obtain ⟨w,z,r⟩ := counts _ c
  exact ⟨m (by omega),n (by omega),r (by omega)⟩
end Zhu.Local
