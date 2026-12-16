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

-- Two interchangeable satellites each serve all three cycles.
theorem dual_ok : ∀ a i, inT a (dual a i) ∧
    (∀ z, adj (dual a i) z → kind z = 1 ∨ kind z = 2 ∨ inT a z) ∧
    (∀ l, inL a l (dual a i) = false) ∧
    (∀ l j, j ≠ 0 → adj (ringV a l j) (dual a i)) ∧
    adj (dual a i) (root a) = false := by native_decide
theorem forkB : ∀ a y, ∃ i, dual a i ≠ y := by native_decide
theorem forkL : ∀ a j z, ∃ l, inL a l j = false ∧ inL a l z = false := by native_decide
theorem subsetL : ∀ a l x, inL a l x → inT a x := by native_decide

theorem Plan.swap (h : Plan s p q v x y) : Plan s p v q x y := by
  refine ⟨h.qx,h.qy,h.vx,h.vy,?_,?_,?_,?_⟩
  · intro t e pt
    obtain ⟨a,b,c,d,f⟩ := h.ban t e pt
    exact ⟨a,f,c,d,b⟩
  · intro t e pt c d
    exact h.sat t e pt c d.symm
  · intro t e pt c d
    exact h.keep t e pt c (by grind)
  · intro c
    have := h.cover c
    grind

theorem shared (h : Plan s p q v x y) (a : Fin 7)
    (na : hit s (inT a) ≠ true) {j d}
    (pt : Proper (put (put s (root a) p) j d))
    (ex : Ext s (put (put s (root a) p) j d))
    (rt : put (put s (root a) p) j d (root a) = some p)
    (avoid : d ≠ q) :
    ¬Wins true (put (put s (root a) p) j d) := by
  intro wt
  obtain ⟨i,di⟩ := forkB a j
  let t := put (put s (root a) p) j d
  have b := dual_ok a i
  have r := root_ok a
  have lg : Legal t (dual a i) q := by
    refine ⟨by simp [t,put,Ne.symm di,r.2.2.2 i,untouched na b.1],?_⟩
    intro z g eq
    have ok := h.sat _ ex pt q (.inr rfl)
    rcases b.2.1 z g with u|u|u
    · exact ok.1 ⟨_,u,eq⟩
    · exact ok.2 ⟨_,u,eq⟩
    have n : root a ≠ z := by intro hz; rw [←hz,b.2.2.2.2] at g;contradiction
    simp [t,put,n,untouched na u] at eq
    grind
  have clean (l : Fin 3) (e : inL a l j = false) : hit t (inL a l) ≠ true :=
    afterTwo na (subsetL a l) (r.2.2.1 l) e
  obtain ⟨l,ej,_⟩ := forkL a j j
  have la := (leaf_kind a l 0).2.2.2
  obtain ⟨u,⟨j',d',_,rfl⟩,e',pu,bu,wu⟩ := pair_move wt _ _ lg pt (satV a l)
    (untouched (clean l ej) la) (fun eq => by rw [←eq,b.2.2.1] at la;contradiction)
  obtain ⟨l',nj,nj'⟩ := forkL a j j'
  have nu := afterTwo (c:=q) (d:=d') (clean l' nj) (fun _ a => a) (b.2.2.1 l') nj'
  exact finalLeaf ((h.ext ex).ext e') pu a l' (e' _ _ rt) (fun _ => ⟨_,bu,b.2.2.2.1 l'⟩) nu wu

theorem descend (h : Plan s p q v x y) (sp : Proper s)
    (fresh : ∃ a, hit s (inT a) ≠ true) : ¬Wins true s := by
  intro w
  obtain ⟨a,na⟩ := fresh
  have r := root_ok a
  have leg : Legal s (root a) p := by
    refine ⟨untouched na r.1,?_⟩
    intro z g eq
    rcases r.2.1 z g with u|u
    · exact (h.ban _ (selfExt s) sp).1 ⟨_,u,eq⟩
    rw [untouched na u] at eq;contradiction
  have ab := (dual_ok a 0).1
  obtain ⟨t,⟨j,d,_,rfl⟩,e,pt,rt,wt⟩ := pair_move w _ _ leg sp (dual a 0)
    (untouched na ab) (r.2.2.2 0)
  by_cases eq : q = v
  · obtain ⟨l,fj,_⟩ := forkL a j j
    have nu := afterTwo (c:=p) (d:=d) na (subsetL a l) (r.2.2.1 l) fj
    exact finalLeaf (h.ext e) pt a l rt (fun n => False.elim (n eq)) nu wt
  by_cases d0 : d = q
  · exact shared h.swap a na pt e rt (by grind) wt
  exact shared h a na pt e rt d0 wt
end Zhu
