import Five.Locate
import Five.Edge
import Five.Odd
namespace Zhu
variable {k : Nat} {s : Board k} {v p q x : Fin k}

theorem seesOdd : ∀ a b, same a b → ∀ i, isOddPos i →
    adj (ringV a 0 i) (pairSat a b) ∧ adj (ringV b 0 i) (pairSat a b) := by
  unfold isOddPos
  native_decide

set_option maxHeartbeats 1000000
theorem splitPair (sp : Proper s)
    (a b : Group) (ab : same a b) (fa : hit s (sector a) ≠ true) (fb : hit s (sector b) ≠ true)
    (nu : ¬occurs s 1 q) (ne : ¬occurs s 4 q)
    (ban : ∀ t, Ext s t → ¬occurs t 1 p)
    (z : V) (cz : s z = some v) (sa : served a z) (sb : served b z)
    (cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = q ∨ c = p ∨ c = x) :
    ¬Wins true s := by
  intro win
  obtain ⟨k,u,adjacent,ha,hb⟩ := pair_ok a b ab
  have leg : Legal s (pairSat a b) q := by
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
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move win _ _ leg sp _ (untouched fa (safeguards a).2.1) diff
  have ch : ∃ l, hit t (piece l 0) ≠ true ∧ served l z ∧ (l = a ∨ l = b) := by
    obtain ⟨j,d,_,rfl⟩ := m
    have protect (l) (f : hit s (sector l) ≠ true) (avoid : sector l j ≠ true) :
        hit (put (put s (pairSat a b) q) j d) (piece l 0) ≠ true :=
      survive f (safeguards l).2.2.2.1 ((safeguards l).2.2.2.2 _ k)
        (fun eq => avoid ((safeguards l).2.2.2.1 j eq))
    by_cases test : sector a j = true
    · exact ⟨b,protect b fb (separate ab test),sb,.inr rfl⟩
    exact ⟨a,protect a fa test,sa,.inl rfl⟩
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
  refine oddLock (proper_move pt mv) l x ?_ ?_ wu
  · intro i
    have ne0 := (show ∀ g i, root g 0 ≠ ringV g 0 i by native_decide) l i
    simp [u,put,ne0,untouched l0 ((pieces l 0).2 i).1]
  intro w' ew full proper i oi
  have et := trans (extends_move mv) ew
  have es := trans e et
  have rp : w' (root l 0) = some p := ew _ _ (by simp [u,put])
  have tv : adj (ringV l 0 i) (pairSat a b) := by
    rcases ad with rfl|rfl
    · exact (seesOdd _ _ ab i oi).1
    exact (seesOdd _ _ ab i oi).2
  have sv := sz i (by intro h;subst i;contradiction) (by intro h;subst i;contradiction)
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (full (ringV l 0 i))
  have bad (j) (r : j = 8 ∨ j = 16) (o : occurs s j c) : False := by
    obtain ⟨z,kz,cz⟩ := o
    apply proper _ _ _ _ (es _ _ cz) hc
    rw [ctl_adj _ _ (by omega),kz,(leaf_kind l 0 i).1]
    rcases r with rfl|rfl <;> decide
  rcases cover c with d|d|rfl|rfl|rfl|rfl
  · exact (bad _ (.inl rfl) d).elim
  · exact (bad _ (.inr rfl) d).elim
  · exact (proper _ _ _ sv hc (es _ _ cz)).elim
  · exact (proper _ _ _ tv hc (et _ _ rt)).elim
  · exact (proper _ _ _ (attach l 0 i).1 hc rp).elim
  exact hc

theorem stockToSeed {n} (g : supply s v n) (new : ¬occurs s 64 v) :
    ∃ z, kind z = 64 ∧ Legal s z v ∧ Backed (put s z v) v n := by
  obtain ⟨z,h,l,e|m⟩ := g
  · exact (new ⟨_,h,e⟩).elim
  refine ⟨z,h,m,fun _ => ⟨z,h,by simp [put],?_⟩⟩
  rw [unspent _ _ (cheap (.inr (.inl h)))]
  exact l

theorem consume (sp : Proper s) (g : supply s v 2)
    (done : ∀ t, Ext s t → Proper t → Backed t v 1 → ¬Wins true t) : ¬Wins true s := by
  obtain ⟨z,h,l,e|m⟩ := g
  · exact done s (selfExt s) sp (fun _ => ⟨_,h,e,by omega⟩)
  have more : Backed (put s z v) v 2 := by
    refine fun _ => ⟨z,h,by simp [put],?_⟩
    rw [unspent _ _ (cheap (.inr (.inl h)))]
    exact l
  have existsOne : 0 < lives s z := by omega
  obtain ⟨a,_,u⟩ := List.countP_pos_iff.mp existsOne
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at u
  have blank := untouched u.2 (safeguards a).1
  have diff : z ≠ root a 0 := by
    intro e;rw [e,(safeguards a).2.2.1] at h;contradiction
  intro w
  obtain ⟨t,mv,e,pt,_,wt⟩ := pair_move w z v m sp _ blank diff
  obtain ⟨i,c,g,rfl⟩ := mv
  exact done _ e pt (more.move _ _ g 1 (by simp)) wt

theorem descend {y} (h : Plan s p v v x y) (sp : Proper s)
    (ge : ∀ t, Ext s t → Proper t → ¬occurs t 4 v)
    (g : supply s v 2) : ¬Wins true s := by
  apply consume sp g
  intro t e pt bk
  obtain ⟨z,r,eq,_⟩ := bk (by decide)
  have nu : ¬occurs t 1 v := fun f => no_seen pt f (by decide) (j:=64) (by decide) ⟨_,r,eq⟩
  exact assisted pt (h.ext e).after bk (by decide) nu (ge _ e pt)

theorem splitBacked {n} (sp : Proper s) (bk : Backed s v n) (pos : 0 < n)
    (bq : ∀ t, Ext s t → ¬occurs t 1 q) (bp : ∀ t, Ext s t → ¬occurs t 1 p)
    (dif : q ≠ p)
    (cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = q ∨ c = p ∨ c = x) :
    ¬Wins true s := by
  obtain ⟨z,rt,a,b,ab,⟨sa,ha⟩,⟨sb,hb⟩⟩ := peel bk pos
  by_cases ok : ¬occurs s 4 q
  · exact splitPair sp a b ab ha hb (bq _ (selfExt s)) ok bp z rt sa sb cover
  have ep : ¬occurs s 4 p := by
    obtain ⟨i,hi,ci⟩ := Classical.byContradiction ok
    rintro ⟨j,hj,cj⟩
    have sameE : ∀ i j, kind i = 4 → kind j = 4 → i = j := by native_decide
    rw [sameE i j hi hj] at ci
    exact dif (Option.some.inj (ci.symm.trans cj))
  apply splitPair (x:=x) sp a b ab ha hb (bp _ (selfExt s)) ep bq z rt sa sb
  intro c
  have := cover c
  grind


theorem splitAttack (sp : Proper s) (stock : supply s v 2)
    (bq : ∀ t, Ext s t → ¬occurs t 1 q) (bp : ∀ t, Ext s t → ¬occurs t 1 p)
    (dif : q ≠ p)
    (cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = q ∨ c = p ∨ c = x) :
    ¬Wins true s := by
  apply consume sp stock
  intro t e pt bk
  apply splitBacked (x:=x) pt bk (by decide) (fun _ a => bq _ (trans e a)) (fun _ a => bp _ (trans e a)) dif
  intro c
  rcases cover c with l|r|f
  · exact .inl (occ_ext e l)
  · exact .inr (.inl (occ_ext e r))
  exact .inr (.inr f)
end Zhu
