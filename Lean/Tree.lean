import Lean.End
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

theorem innerMove (h : Plan s p q v x y) (sp : Proper s)
    {P : V → Bool} {i c} (fresh : hit s P ≠ true) (a : P i = true)
    (ad : ∀ z, adj i z → kind z = 1 ∨ P z) (d : c = p ∨ c = q) : Legal s i c := by
  refine ⟨untouched fresh a,?_⟩
  intro z g e
  rcases ad z g with u|u
  · exact (h.ban _ (selfExt s) sp c d).1 ⟨_,u,e⟩
  rw [untouched fresh u] at e;contradiction

theorem descend (h : Plan s p q v x y) (sp : Proper s)
    (fresh : ∃ a, hit s (inT a) ≠ true) : ¬Wins true s := by
  intro w
  obtain ⟨a,na⟩ := fresh
  have r := root_ok a
  have leg := innerMove h sp na r.1 r.2.1 (.inl rfl)
  have ab := (branch_ok a 0).1
  obtain ⟨t,⟨j,d,_,rfl⟩,e,pt,rt,wt⟩ := pair_move w _ _ leg sp (branch a 0)
    (untouched na (subB _ _ _ ab)) (fun eq => by rw [←eq,r.2.2] at ab;contradiction)
  obtain ⟨i,gi⟩ : ∃ i, inB a i j = false := (forkB a j).elim (fun g => ⟨0,g⟩) (fun g => ⟨1,g⟩)
  have nt := afterTwo (c:=p) (d:=d) na (subB a i) (r.2.2 i) gi
  have b := branch_ok a i
  have lg := innerMove (h.ext e) pt nt b.1 b.2.1 (.inr rfl)
  obtain ⟨l,_,_,sub⟩ := forkL a i j
  have la := (leaf_kind a l 0).2.2.2
  obtain ⟨u,⟨j',d',_,rfl⟩,e',pu,bu,wu⟩ := pair_move wt _ _ lg pt (satV a l)
    (untouched nt (sub _ la)) (fun eq => by rw [←eq,b.2.2] at la;contradiction)
  obtain ⟨l',eq,nl,sub'⟩ := forkL a i j'
  have nu := afterTwo (c:=q) (d:=d') nt sub' (b.2.2 l') nl
  have ie : (⟨l'.val/2,by omega⟩ : Fin 2) = i := Fin.ext eq
  exact finalLeaf ((h.ext e).ext e') pu a l' (e' _ _ rt) (by rw [ie];exact bu) nu wu
end Zhu
