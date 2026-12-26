import Barrier.Rigidity
namespace Zhu.Local
abbrev H := Mask × Mask × Mask
def Four (h : H) := h.1 ∈ four ∧ h.2.1 ∈ four ∧ h.2.2 ∈ four
def residual (h : H) := pairs.filter fun p =>
    !dis p h.1 && !dis p h.2.1 && !dis p h.2.2
def shared (h : H) := (h.1.val &&& h.2.1.val &&& h.2.2.val) != 0
def direct (p i h : Mask) := dis p h && 2 ≤ pop (i.val &&& h.val)
def localTest (h : H) (ss : Family) :=
  ∀ p ∈ pairs, ∀ i ∈ tests p,
    (direct p i h.1 || direct p i h.2.1 || direct p i h.2.2 ||
      ss.any fun s => dis p s && hit s i) = true
instance (h ss) : Decidable (localTest h ss) := by unfold localTest;infer_instance
theorem fromTests {h ss} (t : localTest h ss) : Covers (residual h) ss := by
  intro p e i v
  obtain ⟨m,d⟩ := List.mem_filter.mp e
  have b := t p m i v
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at d
  simpa [direct,d.1.1,d.1.2,d.2,List.any_eq_true] using b
theorem resFacts (h : H) : (residual h).Nodup ∧ residual h ⊆ pairs :=
  ⟨geometry.1.sublist List.filter_sublist,fun _ e => (List.mem_filter.mp e).1⟩
theorem attainable {h} (f : Four h) : localTest h ((residual h).map opp) := by
  have adequate : ∀ p ∈ pairs, ∀ i ∈ tests p,
      (dis p (opp p) && hit (opp p) i) ∧ ∀ s ∈ four, dis p s → direct p i s := by native_decide
  intro p e i v
  obtain ⟨o,k⟩ := adequate _ e _ v
  by_cases a : dis p h.1
  · simp [k _ f.1 a]
  by_cases b : dis p h.2.1
  · simp [k _ f.2.1 b]
  by_cases c : dis p h.2.2
  · simp [k _ f.2.2 c]
  have m : p ∈ residual h := List.mem_filter.mpr ⟨e,by simp [a,b,c]⟩
  apply (Bool.or_eq_true _ _).mpr; exact (.inr (List.any_eq_true.mpr ⟨opp p,List.mem_map.mpr ⟨_,m,rfl⟩,o⟩))

def reps : List H := [
  (15,23,225),
  (15,51,85),
  (15,51,195),
  (15,51,197),
  (15,51,209),
  (15,113,177),
  (23,27,225),
  (23,39,201),
  (23,43,77),
  (23,43,89),
  (23,43,113),
  (23,43,195),
  (23,43,197),
  (23,43,209),
  (23,51,201),
  (23,51,216),
  (23,57,90),
  (23,57,99),
  (23,57,114),
  (23,57,195),
  (23,57,201),
  (23,57,209),
  (23,57,210),
  (23,57,216),
  (23,99,165),
  (23,99,169),
  (23,105,169),
  (51,53,201),
  (51,60,85),
  (51,85,105),
  (51,85,153),
  (51,85,154)]
theorem tables : ∀ h ∈ reps, rigid (residual h) := by native_decide
def Bad (h : H) : Prop := ∃ ss : Family, ss.length ≤ 14 ∧ Covers (residual h) ss ∧
   ∃ p ∈ residual h, opp p ∉ ss
theorem safeRep {h : H} (b : h ∈ reps) : ¬Bad h := by
  rintro ⟨ss,k,w,p,m,e⟩
  exact e (forceAll (resFacts h).1 (resFacts h).2 w k (tables _ b) p m)
#print axioms safeRep
end Zhu.Local
