import Barrier.Geometry
namespace Zhu.Control
variable {g : Layout}
def R (g : Layout) (a : Group) := ringV g a
def PairAt (g : Layout) (a : Group) (x : V g) := ∃ i j : Fin 6, i ≠ 0 ∧ j ≠ 0 ∧
  adj (R g a i) (R g a j) ∧ adj (R g a i) x ∧ adj (R g a j) x

theorem ray (g : Layout) (a : Group) (i : Fin 6) (y : Core) :
    adj (R g a i) (.core y) = edge (g.foot a) (pt a i) y := by
  have h : ∀ a i y p q, (gp (bigger (pt a i) y) = a ∨ edge p (pt a i) y = edge q (pt a i) y) := by
    native_decide
  change edge (g.foot (gp (bigger (pt a i) y))) (pt a i) y = _
  rcases h a i y (g.foot (gp (bigger (pt a i) y))) (g.foot a) with u|u
  · rw [u]
  exact u
theorem ring_adj (g : Layout) (a : Group) (i j : Fin 6) :
    adj (R g a i) (R g a j) = true ↔ j = Cycle.next i ∨ j = Cycle.prev i := by
  change adj _ (.core (pt a j)) = true ↔ _
  rw [ray]
  exact (show ∀ a i j p, edge p (pt a i) (pt a j) = true ↔ j = Cycle.next i ∨ j = Cycle.prev i
    by native_decide) _ _ _ _
theorem ring_inj (g : Layout) (a : Group) (i j : Fin 6) (e : R g a i = R g a j) : i = j :=
  (show ∀ a i j, pt a i = pt a j → i = j by native_decide) a i j (V.core.inj e)
theorem r_edge (g : Layout) (a : Group) (i : Fin 6) : adj (R g a i) (root g a) := by
  unfold root; rw [ray];exact (show ∀ a i p, edge p (pt a i) (base a) by native_decide) _ _ _
theorem d_edge (g : Layout) (a : Group) (i : Fin 6) (y : V g) (e : has (tag y) 24) :
    adj (R g a i) y := by
  cases y with
  | core y =>
    rw [ray]
    exact (show ∀ a i y p, has (bare y) 24 → edge p (pt a i) y by native_decide) _ _ _ _ e
  | out y => simp [tag,kind,has] at e
theorem m_edge (g : Layout) (a : Group) (i : Fin 6) (j : Hy) (t : i ≠ 0)
    (u : covers (g.foot a) j) : adj (R g a i) (site g j) := by
  unfold site; rw [ray]
  exact (show ∀ a i j p, i ≠ 0 → covers p j → edge p (pt a i) (mid j) by native_decide) _ _ _ _ t u
theorem d_block (x y : V g) (e : has (tag x) 24) (a : has (tag y) 32) : adj x y := by
  cases x <;> cases y
  · exact (show ∀ x y p, has (bare x) 24 → has (bare y) 32 → edge p x y by native_decide) _ _ _ e a
  all_goals simp [tag,kind,has] at e a

theorem incident (g : Layout) (a : Group) (i : Fin 6) (x : V g)
    (h : adj (R g a i) x) (e : ∀ j, R g a j ≠ x) :
    PairAt g a x ∧ (i = 0 → x = root g a ∨ has (tag x) 24) := by
  cases x with
  | core x =>
    have out : ∀ j, pt a j ≠ x := fun j q => e j (congrArg V.core q)
    rw [ray] at h
    have test : ∀ a i x p, edge p (pt a i) x → (∀ j, pt a j ≠ x) →
        (∃ j k : Fin 6, j ≠ 0 ∧ k ≠ 0 ∧ (k = Cycle.next j ∨ k = Cycle.prev j) ∧
          edge p (pt a j) x ∧ edge p (pt a k) x) ∧ (i = 0 → x = base a ∨ has (bare x) 24) := by native_decide
    obtain ⟨⟨j,k,s,t,q,b,c⟩,d⟩ := test a i x (g.foot a) h out
    refine ⟨⟨j,k,s,t,(ring_adj g a j k).mpr q,?_,?_⟩,fun u => (d u).imp_left (fun v => congrArg V.core v)⟩
    · rwa [ray]
    · rwa [ray]
  | out x =>
    have bridge (j) : adj (R g a j) (.out x) = pass (g.path x a) (j.val+1) := by
      have b : ∀ a i, role (pt a i) = 32 ∧ gp (pt a i) = a ∧ pos (pt a i) = i.val+1 := by native_decide
      obtain ⟨s,t,u⟩ := b a j
      simp [R,ringV,adj,cross,s,t,u]
    rw [bridge] at h
    have test : ∀ (i : Fin 6) w, pass w (i.val+1) → i ≠ 0 ∧
        ∃ j k : Fin 6, j ≠ 0 ∧ k ≠ 0 ∧ (k = Cycle.next j ∨ k = Cycle.prev j) ∧
          pass w (j.val+1) ∧ pass w (k.val+1) := by native_decide
    obtain ⟨u,j,k,s,t,q,b,c⟩ := test i _ h
    exact ⟨⟨j,k,s,t,(ring_adj g a j k).mpr q,(bridge j).trans b,(bridge k).trans c⟩,
      fun v => False.elim (u v)⟩
end Zhu.Control
