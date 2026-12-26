import Barrier.Fresh
import Barrier.Select
import Barrier.TrapEnd
namespace Zhu.Control
variable {g : Layout} {s t : B g} {z : S} {f : C → Nat} {l : List C} {x y v p : C}
theorem deadEdge (o : Model s z f l) (lt : z.t < 8) (h : [p,x].Perm (opts f l))
    (n : has (f p) 1 = false) : ¬Wins true s := by
  obtain ⟨a,u⟩ := o.clean lt
  have lg := rLegal o u n
  let q := put s (root g a) p
  have m : Move s q := ⟨_,_,lg,rfl⟩
  intro w
  obtain ⟨t,e,full,pr⟩ := completion (BobStep w lg) (proper_move o.ok m)
  have val (i) : t (R g a i) = some x := by
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (full (R g a i))
    have leg : Legal s (R g a i) d := ⟨u _ ((location g a).2 i),fun y r b =>
      pr _ _ _ r hd (e _ _ (extends_move m _ _ b))⟩
    have b : d ∈ [p,x] := h.symm.subset (o.pickFree (selfExt s) leg)
    simp at b
    rcases b with rfl|rfl
    · exact False.elim (pr _ _ _ (r_edge g a i) hd (e _ _ (by simp [put])))
    exact hd
  exact pr _ _ _ ((ring_adj g a 0 1).mpr (.inl rfl)) (val 0) (val 1)

theorem pathEnd (o : Model s z f l) (h : [v,x,y].Perm (opts f l)) (u : reach z (f v)) :
    ¬ Wins true s := by
  obtain ⟨a,clean,j,cov,sj⟩ := o.hit u
  have fr : v ∈ opts f l := h.subset (by simp)
  have nv : has (f v) 24 = false := by simpa using (List.mem_filter.mp fr).2
  have lg := cLegal o clean nv
  let q := put s (R g a 0) v
  have m : Move s q := ⟨_,_,lg,rfl⟩
  have ext := extends_move m
  obtain ⟨xy,xv,yv⟩ := distinct o h
  have at0 : q (R g a 0) = some v := by simp [q,put]
  intro w
  apply forceRing (a:=a) (proper_move o.ok m) x y v xy xv yv _ (.inr at0) _ _ (BobStep w lg)
  · intro i n
    have e : R g a 0 ≠ R g a i := fun h => n (ring_inj g a _ _ h).symm
    exact (show q (R g a i) = none by unfold q;rw [put,if_neg e];exact clean _ ((location g a).2 i))
  · intro i d hd
    have b : d ∈ [v,x,y] := h.symm.subset (o.pickFree ext hd)
    simp at b
    rcases b with rfl|rfl|rfl
    · by_cases e : i = 0
      · exact .inr (.inr ⟨e,rfl⟩)
      exact False.elim (hd.2 _ (m_edge _ _ _ _ e cov) (ext _ _ sj))
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · intro t e pr w a _
    exact pr _ _ _ a (e _ _ at0)

theorem ringEnd (o : Model s z f l) (h : [v,p,x,y].Perm (opts f l)) (u : reach z (f v))
    (m32 : has (f v) 32) (n : has (f p) 1 = false) : ¬ Wins true s := by
  obtain ⟨a,clean,j,cov,sj⟩ := o.hit u
  have lg := rLegal o clean n
  let q := put s (root g a) p
  have m : Move s q := ⟨_,_,lg,rfl⟩
  have ext := extends_move m
  have nd : [v,p,x,y].Nodup := h.nodup_iff.mpr (List.filter_sublist.nodup o.cols)
  have dis : x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ p ≠ v := by simp at nd;grind
  obtain ⟨xy,xv,yv,pv⟩ := dis
  have r : q (root g a) = some p := by simp [q,put]
  have blank (i) : q (R g a i) = none := by
    have ne : root g a ≠ R g a i := by
      intro e;have z := r_edge g a i; rw [e,loopless] at z;contradiction
    change put s (root g a) p (R g a i) = _
    rw [put,if_neg ne];exact clean _ ((location g a).2 i)
  intro w
  apply forceRing (a:=a) (proper_move o.ok m) x y v xy xv yv (fun i _ => blank i)
    (.inl (blank 0)) _ _ (BobStep w lg)
  · intro i d hd
    have b : d ∈ [v,p,x,y] := h.symm.subset (o.pickFree ext hd)
    simp at b
    rcases b with rfl|rfl|rfl|rfl
    · by_cases e : i = 0
      · exact .inr (.inr ⟨e,rfl⟩)
      exact False.elim (hd.2 _ (m_edge _ _ _ _ e cov) (ext _ _ sj))
    · exact False.elim (hd.2 _ (r_edge g a i) r)
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · intro t e pr y ad out
    rcases (incident _ _ _ _ ad out).2 rfl with rfl|d
    · rw [e _ _ r];exact fun eq => pv (Option.some.inj eq)
    exact marked o m32 (trans ext e) pr _ d

theorem exits (sim : Sim s z) (u : blocked z || exitOK z) : ¬Wins true s := by
  rcases Bool.or_eq_true_iff.mp u with h|h
  · exact block sim h _
  obtain ⟨f,l,o⟩ := sim
  simp only [exitOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    o.cs,List.filter_map,o.d,o.h] at h
  obtain ⟨lt,(⟨k,w⟩|⟨k,w⟩)|⟨⟨v,t⟩,m,w⟩⟩ := h
  · exact last o lt 8 (.inl rfl) k w
  · exact last o lt 16 (.inr rfl) k w
  obtain ⟨d,q,rfl,rfl,b⟩ := takeOut (opts f l) m
  simp only [ending,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.length_map,
    Bool.not_eq_true',List.any_eq_true] at w
  rcases w with ⟨e,a⟩|⟨r,e|⟨n,⟨p,y⟩,k,dn,e⟩⟩
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp e
    exact deadEdge o lt b a
  · obtain ⟨x,y,rfl⟩ := pair q e
    exact pathEnd o b r
  · obtain ⟨p,u,rfl,rfl,pm⟩ := takeOut q k
    rw [List.length_map] at e
    obtain ⟨x,y,rfl⟩ := pair u e
    exact ringEnd o ((pm.cons d).trans b) r n dn
end Zhu.Control
