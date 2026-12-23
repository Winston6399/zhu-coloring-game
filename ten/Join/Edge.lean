import Join.Tree
namespace Join
variable {k : Nat} {s : Board k} {v p x : Fin k}
theorem adjacentT : ∀ a b, same a b →
    adj (ringV a 0 1) (pairSat a b) ∧ adj (ringV b 0 1) (pairSat a b) := by native_decide

theorem edgeAttack (sp : Proper s)
    (a b : Group) (ab : same a b) (fa : hit s (sector a) ≠ true) (fb : hit s (sector b) ≠ true)
    (nu : ¬occurs s 1 v) (ne : ¬occurs s 4 v)
    (ban : ∀ t, Ext s t → ¬occurs t 1 p)
    (cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = p ∨ c = x) : ¬Wins true s := by
  obtain ⟨aa1,ab1⟩ := adjacentT a b ab
  intro w
  obtain ⟨k,u,adjacent,ha,hb⟩ := pair_ok a b ab
  have leg : Legal s (pairSat a b) v := by
    refine ⟨u.elim (untouched fa) (untouched fb),?_⟩
    intro i ed eq
    rcases adjacent i ed with m|m|m
    · have law := (show ∀ y, access 128 (kind y) → kind y = 1 ∨ kind y = 4 by native_decide) i m
      rcases law with r|r
      · exact nu ⟨_,r,eq⟩
      exact ne ⟨_,r,eq⟩
    · exact Option.noConfusion ((untouched fa m).symm.trans eq)
    exact Option.noConfusion ((untouched fb m).symm.trans eq)
  have diff : pairSat a b ≠ root a 0 := by
    intro e; rw [e,(safeguards a).2.2.1] at k; contradiction
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move w _ _ leg sp _ (untouched fa (safeguards a).2.1) diff
  have ch : ∃ l, hit t (piece l 0) ≠ true ∧ adj (ringV l 0 1) (pairSat a b) ∧ adj (ringV l 0 2) (pairSat a b) := by
    obtain ⟨j,d,_,rfl⟩ := m
    have protect (l) (f : hit s (sector l) ≠ true) (q : sector l j ≠ true) :
        hit (put (put s (pairSat a b) v) j d) (piece l 0) ≠ true :=
      survive f (safeguards l).2.2.2.1 ((safeguards l).2.2.2.2 _ k)
        (fun eq => q ((safeguards l).2.2.2.1 j eq))
    by_cases test : sector a j = true
    · exact ⟨b,protect b fb (separate ab test),ab1,hb⟩
    exact ⟨a,protect a fa test,aa1,ha⟩
  obtain ⟨l,l0,sz,ad⟩ := ch
  have rootOK : Legal t (root l 0) p := by
    refine ⟨untouched l0 (pieces l 0).1,?_⟩
    intro j edge eq
    rcases ((pieces l 0).2 0).2 j edge with a1|a1
    · exact ban _ e ⟨_,a1,eq⟩
    exact Option.noConfusion ((untouched l0 a1).symm.trans eq)
  let u := put t (root l 0) p
  have mv : Move t u := ⟨_,_,rootOK,rfl⟩
  have wu : Wins false u := by
    cases wt with
    | finish f => exact False.elim (f _ rootOK.1)
    | bob _ f => exact f u mv
  obtain ⟨w',ew,full,proper⟩ := completion wu (proper_move pt mv)
  have et := trans (extends_move mv) ew
  have es := trans e et
  have rp : w' (root l 0) = some p := ew _ _ (by simp [u,put])
  have get (i) (g : adj (ringV l 0 i) (pairSat a b)) : w' (ringV l 0 i) = some x := by
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (full (ringV l 0 i))
    have bad (j) (r : j = 8 ∨ j = 16) (o : occurs s j c) : False := by
      obtain ⟨z,kz,cz⟩ := o
      apply proper _ _ _ _ (es _ _ cz) hc
      rw [ctl_adj _ _ (by omega) (by omega),kz,(leaf_kind l 0 i).1]
      rcases r with rfl|rfl <;> decide
    rcases cover c with d|d|rfl|rfl|rfl
    · exact (bad _ (.inl rfl) d).elim
    · exact (bad _ (.inr rfl) d).elim
    · exact (proper _ _ _ g hc (et _ _ rt)).elim
    · exact (proper _ _ _ (attach l 0 i).1 hc rp).elim
    exact hc
  have ee := (show ∀ a, adj (ringV a 0 1) (ringV a 0 2) by native_decide) l
  exact proper _ _ _ ee (get _ sz) (get _ ad)
end Join
