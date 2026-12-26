import Barrier.Trap
import Barrier.Arc
namespace Zhu.Control
open Cycle
variable {g : Layout} {a : Group} {s : Board g 5}
def paint (x y v : Fin 5) (i : Fin 7) := if i = 1 then x else if i = 2 then y else v
theorem forceRing (p : Proper s) (x y v : Fin 5) (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v)
    (path : ∀ i, i ≠ 0 → s (R g a i) = none)
    (tip : s (R g a 0) = none ∨ s (R g a 0) = some v)
    (lim : ∀ i d, Legal s (R g a i) d → d = x ∨ d = y ∨ (i = 0 ∧ d = v))
    (safe : ∀ t, Ext s t → Proper t → ∀ w, adj (R g a 0) w → (∀ j, R g a j ≠ w) → t w ≠ some v) :
    ¬ Wins false s := by
  have ok : ∀ t, Ext s t → Proper t → Full t → ∀ i u, admitted 3 i u →
      ∀ w, adj (R g a i) w → (∀ j, R g a j ≠ w) → t w ≠ some (paint x y v u) := by
    intro t e pr fu i u ad w h ext
    have pair (j) (z : j ≠ 0) : t (R g a j) = some x ∨ t (R g a j) = some y := by
      obtain ⟨d,q⟩ := Option.ne_none_iff_exists'.mp (fu (R g a j))
      have lg : Legal s (R g a j) d := ⟨path j z,fun k m b => pr _ _ _ m q (e _ _ b)⟩
      rcases lim j d lg with rfl|rfl|q
      · exact .inl q
      · exact .inr q
      · exact False.elim (z q.1)
    obtain ⟨⟨j,k,z,l,jk,jw,kw⟩,_⟩ := incident g a i w h ext
    have both : t w ≠ some x ∧ t w ≠ some y := by
      rcases pair j z with b|b <;> rcases pair k l with d|d
      · exact False.elim (pr _ _ _ jk b d)
      · exact ⟨pr _ _ _ jw b,pr _ _ _ kw d⟩
      · exact ⟨pr _ _ _ kw d,pr _ _ _ jw b⟩
      · exact False.elim (pr _ _ _ jk b d)
    unfold paint
    split
    · exact both.1
    split
    · exact both.2
    have ei : i = 0 := by unfold admitted at ad;omega
    subst i
    exact safe t e pr w h ext
  have no : ∀ (i j : Fin 7), i ≠ 0 → j ≠ 0 → i.val ≤ 3 → j.val ≤ 3 →
      paint x y v i = paint x y v j → i = j := by
    intro i j a1 b1 a2 b2
    unfold paint;split <;> split <;> grind
  have only : ∀ i d, Legal s (R g a i) d → ∃ u, admitted 3 i u ∧ paint x y v u = d := by
    intro i d h
    rcases lim i d h with rfl|rfl|⟨rfl,rfl⟩
    · exact ⟨1,⟨by decide,.inl (by decide)⟩,rfl⟩
    · exact ⟨2,⟨by decide,.inl (by decide)⟩,rfl⟩
    · exact ⟨3,⟨by decide,.inr ⟨rfl,by decide⟩⟩,rfl⟩
  let T : Trap s 3 := ⟨R g a,paint x y v,ring_inj g a,no,ring_adj g a,by decide,ok,only⟩
  rcases tip with e|e
  · apply T.lift Cycle.three
    refine ⟨selfExt s,p,fun i => ?_⟩
    by_cases u : i = 0
    · subst i; simp [T,Cycle.empty,e]
    simp [T,Cycle.empty,path i u]
  · apply T.lift Cycle.path
    refine ⟨selfExt s,p,fun i => ?_⟩
    by_cases u : i = 0
    · subst i; simp [T,Cycle.put,paint,e];decide
    simp [T,Cycle.empty,Cycle.put,path i u,u]
end Zhu.Control
