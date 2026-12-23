import Join.Edge
import Join.Odd
namespace Join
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
    rw [ctl_adj _ _ (by omega) (by omega),kz,(leaf_kind l 0 i).1]
    rcases r with rfl|rfl <;> decide
  rcases cover c with d|d|rfl|rfl|rfl|rfl
  · exact (bad _ (.inl rfl) d).elim
  · exact (bad _ (.inr rfl) d).elim
  · exact (proper _ _ _ sv hc (es _ _ cz)).elim
  · exact (proper _ _ _ tv hc (et _ _ rt)).elim
  · exact (proper _ _ _ (attach l 0 i).1 hc rp).elim
  exact hc

theorem splitAttack (sp : Proper s) (fresh : Fresh s)
    (na : ¬occurs s 2 v) (nu : ¬occurs s 1 v)
    (bq : ∀ t, Ext s t → ¬occurs t 1 q) (bp : ∀ t, Ext s t → ¬occurs t 1 p)
    (dif : q ≠ p)
    (cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = q ∨ c = p ∨ c = x) :
    ¬Wins true s := by
  intro win
  obtain ⟨a,b,c,n,fa,fb,fc⟩ := fresh
  obtain ⟨r,u,ad,out,sa,sb,sc⟩ := bridge_ok a b c n
  let z := bridge a b c
  have leg : Legal s z v := by
    refine ⟨u.elim (untouched fa) (fun g => g.elim (untouched fb) (untouched fc)),?_⟩
    intro i ed o
    rcases ad i ed with m|m|m|m
    · have law := (show ∀ y, access 64 (kind y) → kind y = 1 ∨ kind y = 2 by native_decide) i m
      rcases law with j|j
      · exact nu ⟨_,j,o⟩
      exact na ⟨_,j,o⟩
    · exact Option.noConfusion ((untouched fa m).symm.trans o)
    · exact Option.noConfusion ((untouched fb m).symm.trans o)
    exact Option.noConfusion ((untouched fc m).symm.trans o)
  have diff : bridge a b c ≠ root a 0 := by
    intro e; rw [e,(safeguards a).2.2.1] at r; contradiction
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move win _ _ leg sp _ (untouched fa (safeguards a).1) diff
  have go (a b : Group) (ab : same a b) (ha : hit t (sector a) ≠ true)
      (hb : hit t (sector b) ≠ true) (sa : served a z) (sb : served b z) : ¬Wins true t := by
    have cov (c) : occurs t 8 c ∨ occurs t 16 c ∨ c = v ∨ c = q ∨ c = p ∨ c = x := by
      rcases cover c with ⟨y,h,m⟩|⟨y,h,m⟩|rest
      · exact .inl ⟨y,h,e _ _ m⟩
      · exact .inr (.inl ⟨y,h,e _ _ m⟩)
      exact .inr (.inr rest)
    by_cases ok : ¬occurs t 4 q
    · exact splitPair pt a b ab ha hb (bq _ e) ok (fun y h => bp y (trans e h)) z rt sa sb cov
    have ep : ¬occurs t 4 p := by
      obtain ⟨i,hi,ci⟩ := Classical.byContradiction ok
      rintro ⟨j,hj,cj⟩
      have sameE : ∀ i j, kind i = 4 → kind j = 4 → i = j := by native_decide
      rw [sameE i j hi hj] at ci
      exact dif (Option.some.inj (ci.symm.trans cj))
    apply splitPair (x:=x) pt a b ab ha hb (bp _ e) ep (fun y h => bq y (trans e h)) z rt sa sb
    intro c
    have := cov c
    grind
  simp only [trio,Bool.and_eq_true] at n
  obtain ⟨j,d,_,rfl⟩ := m
  have safe (l) (f : hit s (inT l) ≠ true) (m : sector l j ≠ true) :=
    survive (i:=z) (c:=v) (d:=d) f (fun _ hz => sub hz) (out l) m
  by_cases ka : sector a j = true
  · exact go b c n.2 (safe b fb (separate n.1.1 ka))
      (safe c fc (separate n.1.2 ka)) sb sc wt
  by_cases kb : sector b j = true
  · exact go a c n.1.2 (safe a fa ka)
      (safe c fc (separate n.2 kb)) sa sc wt
  exact go a b n.1.1 (safe a fa ka) (safe b fb kb) sa sb wt

end Join
