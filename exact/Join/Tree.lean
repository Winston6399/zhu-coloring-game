import Join.End
namespace Join
variable {k : Nat} {s t : Board k} {p q v x y : Fin k}

theorem survive {u z : V → Bool} {i j : V} {c d : Fin k}
    (e : hit s u ≠ true) (sub : ∀ w, z w → u w)
    (a : z i = false) (b : z j ≠ true) : hit (put (put s i c) j d) z ≠ true := by
  rw [Ne,hitPut,hitPut]
  rintro ((g|g)|g)
  · obtain ⟨w,h,n⟩ := hit_iff.mp g
    exact e (hit_iff.mpr ⟨_,sub w h,n⟩)
  · exact Bool.false_ne_true (a.symm.trans g)
  exact b g

theorem splitLeaves : ∀ a, (∀ l, piece a l (twin a) = false ∧
    ∀ w, piece a l w → sector a w) ∧ ∀ j, ∃ l, piece a l j ≠ true := by native_decide

theorem takePair (h : Plan s p v v x y) (sp : Proper s)
    (a : Group) (fr : hit s (sector a) ≠ true)
    (nu : ¬occurs s 1 v) (ne : ¬occurs s 4 v)
    (z : V) (cz : s z = some v) (sz : served a z) : ¬Wins true s := by
  intro w
  obtain ⟨_,u,adjacent,b⟩ := twin_ok a
  have leg : Legal s (twin a) v := by
    refine ⟨untouched fr u,?_⟩
    intro i ed eq
    rcases adjacent i ed with m|m
    · have r := (show ∀ y, access 128 (kind y) → kind y = 1 ∨ kind y = 4 by native_decide) i m
      rcases r with r|r
      · exact nu ⟨_,r,eq⟩
      exact ne ⟨_,r,eq⟩
    exact Option.noConfusion ((untouched fr m).symm.trans eq)
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move w _ _ leg sp _ (untouched fr (b 0).2.1) (b 0).2.2
  have ch : ∃ l, hit t (piece a l) ≠ true := by
    obtain ⟨j,d,_,rfl⟩ := m
    obtain ⟨l,lj⟩ := (splitLeaves a).2 j
    have f := (splitLeaves a).1 l
    exact ⟨l,survive fr f.2 f.1 lj⟩
  obtain ⟨l,l0⟩ := ch
  have cut : Cut t a l v := by
    intro i n
    by_cases test : i = 2
    · subst i;exact ⟨_,rt,(b l).1⟩
    exact ⟨_,e _ _ cz,sz l i n test⟩
  exact finalLeaf (h.ext e) pt a l cut cut l0 wt

theorem descend (h : Plan s p q v x y) (sp : Proper s) (same : q = v)
    (guards : ∀ t, Ext s t → Proper t → ¬occurs t 2 v ∧ ¬occurs t 4 v)
    (nu : ¬occurs s 1 v)
    (fresh : ∃ a b, a ≠ b ∧ hit s (inT a) ≠ true ∧ hit s (inT b) ≠ true) :
    ¬Wins true s := by
  subst q
  intro w
  obtain ⟨a,b,n,fa,fb⟩ := fresh
  obtain ⟨z,r,u,ad,out,sa,sb⟩ := bridge a b n
  have leg : Legal s z v := by
    refine ⟨u.elim (untouched fa) (untouched fb),?_⟩
    intro i ed eq
    rcases ad i ed with m|m
    · have o := (show ∀ y, access 64 (kind y) → kind y = 1 ∨ kind y = 2 by native_decide) i m
      rcases o with o|o
      · exact nu ⟨_,o,eq⟩
      exact (guards s (selfExt _) sp).1 ⟨_,o,eq⟩
    exact Option.noConfusion ((m.elim (untouched fa) (untouched fb)).symm.trans eq)
  have ta := (twin_ok a).2.1
  have diff : z ≠ twin a := by
    intro eq;rw [eq] at r;have := (twin_ok a).1;omega
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move w _ _ leg sp _
    (untouched fa (Bool.and_eq_true_iff.mp ta).1) diff
  have uv : ¬occurs t 1 v := fun g =>
    no_seen pt g (by decide) (j:=64) (by decide) ⟨_,r,rt⟩
  have et := (guards t e pt).2
  have ch : ∃ l, hit t (sector l) ≠ true ∧ served l z := by
    obtain ⟨j,d,_,rfl⟩ := m
    have sub (l i) (m : sector l i) := (Bool.and_eq_true_iff.mp m).1
    by_cases test : sector a j = true
    · have nb : sector b j ≠ true := fun g => n (onlyT j _ _ (sub _ _ test) (sub _ _ g))
      exact ⟨b,survive fb (sub b) (out b) nb,sb⟩
    exact ⟨a,survive fa (sub a) (out a) test,sa⟩
  obtain ⟨l,f,sl⟩ := ch
  exact takePair (h.ext e) pt l f uv et z rt sl wt
end Join
