import Lean.End
import Lean.Design
namespace Zhu
variable {k : Nat} {s : Board k} {p q v x y : Fin k}

theorem afterTwo {P Q : V → Bool} (h : hit s P ≠ true) (sub : ∀ z, Q z → P z)
    {i j c d} (a : Q i = false) (b : Q j = false) :
    hit (put (put s i c) j d) Q ≠ true := by
  unfold Ne
  rw [hitPut,hitPut,a,b]
  rintro ((g|g)|g)
  · obtain ⟨z,u,w⟩ := hit_iff.mp g
    exact h (hit_iff.mpr ⟨z,sub z u,w⟩)
  all_goals contradiction


def Aim (s : Board k) (a : Fin 9) (v : Fin k) :=
  ∃ z, s z = some v ∧ ∀ i, i ≠ 0 → adj (ringV a 0 i) z

theorem paired (h : Plan s p q v x y) (sp : Proper s)
    (nq : ¬occurs s 1 q ∧ ¬occurs s 2 q)
    (f : Mark) (cnt : Trees.countP f ≤ 6)
    (ready : ∀ a, f a = false → hit s (inT a) ≠ true ∧ (v ≠ q → Aim s a v)) :
    ¬Wins true s := by
  intro w
  obtain ⟨a,b,m,fa,fb⟩ := (design f).1 cnt
  obtain ⟨z,kz,_,_,inside,near,left,right⟩ := pair_exists _ _ m
  obtain ⟨na,va⟩ := ready a fa
  obtain ⟨nb,vb⟩ := ready b fb
  have leg : Legal s z q := by
    refine ⟨inside.elim (untouched na) (untouched nb),?_⟩
    intro j edge eq
    rcases near j edge with u|u|u|u
    · exact nq.1 ⟨_,u,eq⟩
    · exact nq.2 ⟨_,u,eq⟩
    · rw [untouched na u] at eq;contradiction
    · rw [untouched nb u] at eq;contradiction
  have ne : z ≠ root a := by
    have r : kind (root a) = 64 := (show ∀ a, kind (root a) = 64 by native_decide) a
    grind
  obtain ⟨t,⟨j,d,_,rfl⟩,e,pt,eq,wt⟩ := pair_move w z q leg sp (root a)
    (untouched na (root_ok a).1) ne
  have choose (i : Fin 9) (ff : f i = false) (jj : inT i j = false)
      (serves : ∀ u, u ≠ 0 → adj (ringV i 0 u) z) : False := by
    obtain ⟨ni,vi⟩ := ready i ff
    -- Only the root and its cycle must be untouched at the last step.
    have az : Aim (put (put s z q) j d) i q := ⟨z,eq,serves⟩
    refine finalLeaf (h.ext e) pt i ?_ az ?_ wt
    · by_cases same : v = q
      · exact same.symm ▸ az
      obtain ⟨u,su,au⟩ := vi same
      exact ⟨u,e _ _ su,au⟩
    · exact afterTwo ni (fun y hy => (coreSub i y hy)) (by
        have := localKind i z
        apply Bool.eq_false_iff.mpr;intro he;have := this he;omega) (by
          exact Bool.eq_false_iff.mpr fun e => Bool.false_ne_true (jj.symm.trans (coreSub _ _ e)))
  by_cases ja : inT a j
  · have jb : inT b j = false := Bool.eq_false_iff.mpr fun g => m.1 (onlyT _ _ _ ja g)
    exact choose b fb jb right
  exact choose a fa (Bool.eq_false_iff.mpr ja) left
end Zhu
