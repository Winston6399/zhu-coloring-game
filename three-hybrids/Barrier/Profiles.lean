import Barrier.Slots
namespace Zhu.Local
def code3 (x y z : Bool) : Foot :=
  ⟨x.toNat + 2*y.toNat + 4*z.toNat,by cases x <;> cases y <;> cases z <;> decide⟩
def inside (m : Mask) (a : Group) := m.val.testBit a.val
def profile (h : H) (a : Group) :=
  code3 (inside h.1 a) (inside h.2.1 a) (inside h.2.2 a)
def unionCount (x y : Mask) :=
  ((List.finRange 8).filter fun a => inside x a || inside y a).length
theorem profileBits (h : H) (a : Group) :
    covers (profile h a) 0 = inside h.1 a ∧
    covers (profile h a) 1 = inside h.2.1 a ∧
    covers (profile h a) 2 = inside h.2.2 a ∧
    (profile h a = 7 ↔ inside h.1 a ∧ inside h.2.1 a ∧ inside h.2.2 a) :=
  (show ∀ x y z, covers (code3 x y z) 0 = x ∧ covers (code3 x y z) 1 = y ∧
    covers (code3 x y z) 2 = z ∧ (code3 x y z = 7 ↔ x ∧ y ∧ z) by native_decide) _ _ _
theorem spreadFrom {h : H} (f : 4 ≤ pop h.1.val ∧ 4 ≤ pop h.2.1.val ∧ 4 ≤ pop h.2.2.val) (u : 6 ≤ pop (h.1.val ||| h.2.1.val))
    (v : 6 ≤ pop (h.1.val ||| h.2.2.val)) : spread (profile h) := by
  have tally : ∀ x : Mask, 4 ≤ pop x.val → ∀ y : Mask, 4 ≤ pop y.val → 4 ≤ unionCount x y ∧
      unionCount x y = pop (x.val ||| y.val) ∧ unionCount y x = unionCount x y := by native_decide
  have t1 := tally h.1 f.1 h.2.1 f.2.1
  have t2 := tally h.1 f.1 h.2.2 f.2.2
  have h1 : 6 ≤ unionCount h.1 h.2.1 := t1.2.1.symm ▸ u
  have h2 : 6 ≤ unionCount h.1 h.2.2 := t2.2.1.symm ▸ v
  have h3 : 6 ≤ unionCount h.2.1 h.1 := t1.2.2.symm ▸ h1
  have h4 : 6 ≤ unionCount h.2.2 h.1 := t2.2.2.symm ▸ h2
  intro i j
  have fin : ∀ i : Hy, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases fin i with rfl|rfl|rfl <;> rcases fin j with rfl|rfl|rfl <;>
    simp only [(profileBits h _).1,(profileBits h _).2.1,(profileBits h _).2.2.1]
  · exact (tally _ f.1 _ f.1).1
  · exact h1
  · exact h2
  · exact h3
  · exact (tally _ f.2.1 _ f.2.1).1
  · exact (tally _ f.2.1 _ f.2.2).1
  · exact h4
  · exact (tally _ f.2.2 _ f.2.1).1
  · exact (tally _ f.2.2 _ f.2.2).1
theorem spreadOf {h : H} (f : Four h) (u : 6 ≤ pop (h.1.val ||| h.2.1.val))
    (v : 6 ≤ pop (h.1.val ||| h.2.2.val)) : spread (profile h) := by
  have b : ∀ x ∈ four, 4 ≤ pop x.val := by native_decide
  exact spreadFrom ⟨b _ f.1,b _ f.2.1,b _ f.2.2⟩ u v

theorem sharedAt {h : H} {a : Group} (k : profile h a = 7) :
    shared h ∧ ∀ j : Group, a ≠ j → pairOf a j ∈ residual h := by
  obtain ⟨x,y,z⟩ := (profileBits h a).2.2.2.mp k
  constructor
  · have eq : (h.1.val &&& h.2.1.val &&& h.2.2.val).testBit a.val := by
      simp only [Nat.testBit_and];exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨x,y⟩,z⟩
    apply bne_iff_ne.mpr
    intro e;rw [e] at eq;simp at eq
  · intro j ne
    obtain ⟨p,t,_⟩ := exterior a j ne
    exact List.mem_filter.mpr ⟨p,by rw [t _ x,t _ y,t _ z];rfl⟩
def construct (h : H) (ss : Family) (k : Nat) :=
  Examples.graphData (profile h) (ss.map Fin.val) k (shared h)
theorem fromStars {h : H} {ss : Family} (f : h.1 ∈ four) (w : spread (profile h))
    (u : ∀ a, profile h a = 7 → ∀ j, a ≠ j → opp (pairOf a j) ∈ ss) (k : Nat) :
    accepted (construct h ss k) := by
  refine ⟨w,?_,fun _ a b e => tSupply _ _ _ _ a b e⟩
  intro a e
  obtain ⟨on,_⟩ := sharedAt (h:=h) (a:=a) e
  refine ⟨on,?_⟩
  let l := (List.finRange 8).filter fun j => !(inside h.1 j)
  have len : l.length = 4 :=
    (show ∀ x ∈ four, ((List.finRange 8).filter fun j => !(inside x j)).length = 4 by native_decide) _ f
  rw [←len]
  apply Control.len_le (List.filter_sublist.nodup (by native_decide : (List.finRange 8).Nodup))
  intro j p
  obtain ⟨m,t⟩ := List.mem_filter.mp p
  have ne : profile h j ≠ 7 := by
    intro q
    have y := ((profileBits h j).2.2.2.mp q).1
    rw [y] at t;contradiction
  have nj : a ≠ j := by intro d;subst j;contradiction
  exact List.mem_filter.mpr ⟨m,decide_eq_true
    (sSupply (profile h) ss k (shared h) a j e ne (u a e j nj))⟩
theorem enoughSlots {h : H} {ss : Family} (f : Four h) (w : spread (profile h))
    (u : shared h → ∀ p ∈ residual h, opp p ∈ ss) (k : Nat) :
    accepted (construct h ss k) := by
  refine fromStars f.1 w ?_ k
  intro a e j t
  obtain ⟨v,p⟩ := sharedAt e
  exact u v _ (p j t)
end Zhu.Local
