import Join.Game
namespace Join
def isOddPos (i : Fin 6) := i.val % 2 = 1

-- Alice can remove at most two even positions from consideration.
theorem oddWitness : ∀ (g : Group) (j : V), ∃ i : Fin 6,
    ringV g 0 i ≠ j ∧
    (∃ r : Fin 6, isOddPos r ∧ adj (ringV g 0 i) (ringV g 0 r)) ∧
    ∀ y, adj (ringV g 0 i) y →
      (y ≠ j ∧ ∃ r : Fin 6, ringV g 0 r = y) ∨
      (∃ r : Fin 6, isOddPos r ∧ adj y (ringV g 0 r)) := by
  unfold isOddPos
  native_decide

theorem oddLock {k : Nat} {s : Board k} (p : Proper s) (g : Group) (x : Fin k)
    (blank : ∀ i, s (ringV g 0 i) = none)
    (force : ∀ t, Ext s t → Full t → Proper t →
      ∀ i, isOddPos i → t (ringV g 0 i) = some x) : ¬Wins false s := by
  intro w
  cases w with
  | finish f => exact f _ (blank 0)
  | @alice _ t mv wt =>
    have pt := proper_move p mv
    have st := extends_move mv
    obtain ⟨z,tz,fz,pz⟩ := completion wt pt
    have sz : Ext s z := fun y c h => tz y c (st y c h)
    obtain ⟨j,c,_,eq⟩ := mv
    obtain ⟨i,ne,⟨r,hr,ed⟩,safe⟩ := oddWitness g j
    have leg : Legal t (ringV g 0 i) x := by
      constructor
      · rw [eq];simp [put,Ne.symm ne,blank]
      intro y hy h
      rcases safe y hy with ⟨dif,b,hb⟩|⟨a,ha,ya⟩
      · rw [eq] at h
        have z0 : s y = none := hb ▸ blank b
        simp [put,Ne.symm dif,z0] at h
      exact pz _ _ _ ya (tz _ _ h) (force z sz fz pz a ha)
    let u := put t (ringV g 0 i) x
    have m : Move t u := ⟨_,_,leg,rfl⟩
    have wu : Wins false u := by
      cases wt with
      | finish f => exact False.elim (f _ leg.1)
      | bob _ go => exact go u m
    obtain ⟨q,uq,fq,pq⟩ := completion wu (proper_move pt m)
    have sq : Ext s q := fun y a h => uq y a (extends_move m y a (st y a h))
    exact pq _ _ _ ed (uq _ _ (by simp [u,put])) (force q sq fq pq r hr)
#print axioms oddLock
end Join
