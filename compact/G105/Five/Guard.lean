import Five.View
set_option maxRecDepth 6000
namespace Zhu.Small
open Zhu.OpenCtl
variable {s t : Board5} {c p : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}

def Closed (s : Board5) := (∀ c, Held s c) ∧ ∃ z f, Exact s z f
theorem Closed.move (g : Closed s) (m : Move s t) : Guard t := by
  obtain ⟨x,c,leg,rfl⟩ := m
  obtain ⟨z,f,o⟩ := g.2
  obtain ⟨fn,on⟩ := advanceReal o leg
  refine ⟨_,_,0,on,(allHeld on).mpr ?_⟩
  intro d
  obtain ⟨y,hy,h⟩ := g.1 d
  exact ⟨_,hy,extends_move (show Move s (put s x c) from ⟨_,_,leg,rfl⟩) _ _ h⟩

theorem Guard.hold (g : Guard s) (j : kind x = 32) (h : Held s c) (leg : Legal s x c) :
    Guard (put s x c) := by
  obtain ⟨z,f,n,o,r⟩ := g
  obtain ⟨fn,on⟩ := advanceReal o leg
  exact ⟨_,_,n,on,by rwa [staticView o h j]⟩

theorem Guard.reply (g : Guard s) (m : Move s t) :
    Closed t ∨ ∃ y d, (kind y ≤ 16 ∧ kind y ≠ 1) ∧ Legal t y d ∧ Guard (put t y d) := by
  obtain ⟨x,c,leg,rfl⟩ := m
  obtain ⟨z,f,n,o,h⟩ := g
  obtain ⟨fn,on⟩ := advanceReal o leg
  by_cases d : done (view z)
  · left
    refine ⟨?_,_,_,on⟩
    intro b
    obtain ⟨y,hy,eq⟩ := (allHeld o).mp d b
    exact ⟨_,hy,extends_move (show Move s (put s x c) from ⟨_,_,leg,rfl⟩) _ _ eq⟩
  cases n with
  | zero => exact False.elim (d h)
  | succ n =>
    obtain ⟨q,hq,eq⟩ := nextView (projected o leg)
    have ans := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      ((Bool.or_eq_true_iff.mp h).resolve_left d)).2 q hq
    rw [eq] at ans
    rcases Bool.or_eq_true_iff.mp ans with w|w
    · exact .inl ⟨(allHeld on).mp w,_,_,on⟩
    obtain ⟨u,hu,du⟩ := List.any_eq_true.mp w
    obtain ⟨v,hv,ev⟩ := assigned hu
    obtain ⟨y,b,j,l,ff,ofv⟩ := realizeCtl on hv
    exact .inr ⟨y,b,j,l,_,_,n,ofv,by rwa [ev]⟩
end Zhu.Small
