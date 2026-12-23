import Five.Healthy
import Five.Partner
set_option maxRecDepth 6000
namespace Zhu.Small
open Zhu.Cycle
variable {s t : Board5} {c p : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}

theorem threeRow (_u : Duo s p) (h : row s p a l i = 3) :
    ∃ c, s (ringV a l i) = some c ∧ tone p c = 3 := by
  cases e : s (ringV a l i) with
  | none =>
    have eq : row s p a l i = 0 := zeroRow.mpr e
    omega
  | some c => exact ⟨c,rfl,(someRow e).symm.trans h⟩

theorem extraLegal (g : External s a l i c) (e : Ext s t) (pt : Proper t)
    (emp : t (ringV a l i) = none)
    (other : ∀ j, j = next i ∨ j = prev i → t (ringV a l j) ≠ some c) :
    Legal t (ringV a l i) c := by
  refine ⟨emp,?_⟩
  intro y ad
  by_cases r : ∃ j, ringV a l j = y
  · obtain ⟨j,rfl⟩ := r;exact other j ((internalEdge a l i j).mp ad)
  exact g t e pt y ad (fun j q => r ⟨j,q⟩)

theorem exceptionStable (u : Duo s p) {j v}
    (pos : s (ringV a l i) = some v) (tv : tone p v = 3)
    (ex : External s a l j v)
    (ng : safeN (row s p a l) i j)
    (ok : ∀ k, k ≠ j → good (row s p a l) k) : Stable s a l := by
  intro t e pt k blank
  by_cases eq : k = j
  · subst k
    refine ⟨_,extraLegal ex e pt blank ?_⟩
    intro b h col
    have al : prim (row s p a l b) ∨ b = next i ∨ b = prev i := by
      rcases h with rfl|rfl
      · exact ng.1
      · exact ng.2
    rcases al with g|edge
    · have r := readRow g (Eq.refl (row s p a l b))
      have same := Option.some.inj ((e _ _ r).symm.trans col)
      have eq := toneBack p u.ne _ g
      rw [same,tv] at eq
      rw [←eq] at g
      exact (by decide : ¬prim 3) g
    exact pt _ _ _ ((internalEdge a l i b).mpr edge) (e _ _ pos) col
  exact playableGood u e pt (ok k eq) blank

theorem attacked (u : Duo s p) (g : Guard s) (h : respond (row s p a l)) :
    Stable s a l ∨ PlayAt s p a l := by
  rcases h with full|normal|⟨i,r,all⟩
  · left
    intro t e pt j b
    have ne : s (ringV a l j) ≠ none := fun q => full j (zeroRow.mpr q)
    obtain ⟨d,h⟩ := Option.ne_none_iff_exists'.mp ne
    exact Option.noConfusion (b.symm.trans (e _ _ h))
  · exact .inr (normalPlay u normal)
  obtain ⟨v,h,tv⟩ := threeRow u r
  obtain ⟨j,d,ex⟩ := partner u.ok g h
  obtain ⟨x,b,leg,ng,ok⟩ := all j d
  have lg := playB u leg
  let t := Zhu.put s (ringV a l x) (back p b)
  have m : Move s t := ⟨_,_,lg,rfl⟩
  have e := extends_move m
  have ut := u.ext e (proper_move u.ok m)
  have eq : row t p a l = patch (row s p a l) x b := by
    unfold t;rw [rowPut,toneBack p u.ne b leg.2.1]
  rw [←eq] at ng ok
  exact .inr ⟨_,_,lg,holdB u leg.2.1,.inl (exceptionStable ut (e _ _ h) tv
    (fun w f => ex w (trans e f)) ng ok)⟩

theorem standby (u : Duo s p) (g : Guard s) (h : Quiet s p a l)
    (odd : zeros (row s p a l) % 2 = 1) : PlayAt s p a l := by
  rcases (table _ h).1 odd with n|⟨i,r,blank⟩
  · exact normalPlay u n
  obtain ⟨v,hv,tv⟩ := threeRow u r
  obtain ⟨j,d,ex⟩ := partner u.ok g hv
  have geom : ∀ i j, dist i j → i ≠ j ∧ i ≠ next j ∧ i ≠ prev j := by native_decide
  obtain ⟨n,n1,n2⟩ := geom i j d
  have emp (k) (ne : i ≠ k) := zeroRow.mp (blank k ne)
  have leg : Legal s (ringV a l j) v := by
    apply extraLegal ex (selfExt _) u.ok (emp j n)
    rintro k (rfl|rfl)
    · rw [emp _ n1];simp
    · rw [emp _ n2];simp
  refine ⟨_,_,leg,guardClean g hv (leaf_kind a l i).1,.inr ?_⟩
  unfold Quiet
  rw [rowPut,tv]
  intro k
  unfold patch
  split
  · exact .inr rfl
  exact h k
end Zhu.Small
