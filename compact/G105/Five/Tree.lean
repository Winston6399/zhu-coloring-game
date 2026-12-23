import Five.End
namespace Zhu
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

theorem safeguards : ∀ a, inT a (root a 0) ∧ sector a (root a 0) ∧ kind (root a 0) = 256 ∧
    (∀ w, piece a 0 w → sector a w) ∧ (∀ w, kind w = 128 → piece a 0 w = false) := by native_decide
theorem separate {a b : Group} (e : same a b) {j} (ka : sector a j) (kb : sector b j) : False := by
  have ab := onlyT j a b (sub ka) (sub kb)
  simp [same,ab] at e

theorem takePair (h : After s v) (sp : Proper s)
    (a b : Group) (ab : same a b) (fa : hit s (sector a) ≠ true) (fb : hit s (sector b) ≠ true)
    (nu : ¬occurs s 1 v) (ne : ¬occurs s 4 v)
    (z : V) (cz : s z = some v) (sa : served a z) (sb : served b z) : ¬Wins true s := by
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
  have ch : ∃ l, hit t (piece l 0) ≠ true ∧ served l z ∧ adj (ringV l 0 2) (pairSat a b) := by
    obtain ⟨j,d,_,rfl⟩ := m
    have protect (l) (f : hit s (sector l) ≠ true) (q : sector l j ≠ true) :
        hit (put (put s (pairSat a b) v) j d) (piece l 0) ≠ true :=
      survive f (safeguards l).2.2.2.1 ((safeguards l).2.2.2.2 _ k)
        (fun eq => q ((safeguards l).2.2.2.1 j eq))
    by_cases test : sector a j = true
    · exact ⟨b,protect b fb (separate ab test),sb,hb⟩
    exact ⟨a,protect a fa test,sa,ha⟩
  obtain ⟨l,l0,sz,ad⟩ := ch
  have cut : Cut t l 0 v := by
    intro i n
    by_cases test : i = 2
    · subst i;exact ⟨_,rt,ad⟩
    exact ⟨_,e _ _ cz,sz i n test⟩
  obtain ⟨_,_,_,plan⟩ := h _ _ (by rw [k];decide) m e pt
  exact nowLeaf plan pt l 0 cut cut l0 wt

end Zhu
