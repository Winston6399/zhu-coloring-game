import Barrier.Ink
namespace Zhu.Control
variable {g : Layout}
def Clean (s : B g) (a : Group) := ∀ y, unit y = some a → s y = none
def Safe (s : B g) (y : V g) :=
  ∀ a, Clean s a → ∀ i, i ≠ 0 → i ≠ 2 → adj (ringV g a i) y
theorem Safe.mono {s t : B g} {y} (k : Safe s y) (e : Ext s t) : Safe t y := by
  intro a m;apply k a
  intro x h;cases b : s x with
  | none => rfl
  | some c => have d := e _ _ b;rw [m x h] at d;contradiction
theorem noOut {i : Fin g.n} (h : alone g.toData i) (x : Fin g.n) :
    adj (.out (g:=g) i) (.out x) = false := by
  simp [adj,(h x).1,(h x).2]
theorem sAccess {s : B g} {a j} {i : Fin g.n} (h : sSlot g.toData a j i)
    (d : ¬ Clean s a) (c : C) :
    IsS (.out (g:=g) i) ∧ Safe (put s (.out i) c) (.out i) ∧
    (∀ y, adj (.out (g:=g) i) y → has (tag y) 3 ∨ (kind y = 32 ∧ unit y ≠ some a)) := by
  obtain ⟨q,v,n,w⟩ := h
  refine ⟨⟨rfl,?_⟩,?_,?_⟩
  · intro y e
    cases y with
    | core x =>
      simp only [kind] at e
      rcases e with e|e <;> simp [adj,cross,v,e,has]
    | out x => simp [kind] at e
  · intro b cb r u z
    have h1 : b ≠ a := by
      rintro rfl
      apply d; intro x p
      have e := cb x p
      unfold put at e;split at e
      · contradiction
      exact e
    have h2 : b ≠ j := by
      rintro rfl
      have k := cb (.out i) q
      simp [put] at k
    have m : ∀ b r, role (pt b r) = 32 ∧ gp (pt b r) = b ∧
        (r ≠ 0 → r ≠ 2 → pass 1 (pos (pt b r))) := by native_decide
    simp [adj,ringV,cross,(m b r).1,(m b r).2.1,w,h1,h2,(m b r).2.2 u z]
  intro y e;cases y with
  | out x => rw [noOut n] at e;contradiction
  | core x =>
    simp only [adj,cross,v,w] at e
    have m : ∀ x : Core, ∀ a j : Group,
        (if role x == 32 then pass (if gp x = a ∨ gp x = j then 0 else 1) (pos x)
         else has (role x) 23 && has 3 (role x)) = true →
         has (bare x) 3 ∨ (role x = 32 ∧ 12 ≤ x.val ∧ gp x ≠ a) := by native_decide
    rcases m x a j e with k|⟨k,p,u⟩
    · exact .inl k
    exact .inr ⟨k,by simp [unit,Nat.not_lt.mpr p,u]⟩

theorem tAccess (h : g.armed) {a b} (ab : same a b) :
    ∃ y : V g, (unit y = some a ∨ unit y = some b) ∧
      (∀ x, adj y x → has (tag x) 5 ∨ unit x = some a ∨ unit x = some b) ∧
      (∀ c, c = a ∨ c = b → ∀ i, i ≠ 0 → i ≠ 4 → adj (ringV g c i) y) ∧
      ∀ x : Core, y ≠ .core x := by
  obtain ⟨i,q,v,n,w⟩ := g.checked.2.2 h a b ab
  refine ⟨.out i,q,?_,?_,by simp⟩
  · intro y e; cases y with
    | out x => rw [noOut n] at e;contradiction
    | core x =>
      simp only [adj,cross,v,w] at e
      have m : ∀ x : Core, ∀ a b : Group,
          (if role x == 32 then pass (if gp x = a ∨ gp x = b then 2 else 0) (pos x)
           else has (role x) 23 && has 5 (role x)) = true →
           has (bare x) 5 ∨ (12 ≤ x.val ∧ (gp x = a ∨ gp x = b)) := by native_decide
      rcases m x a b e with k|⟨k,p⟩
      · exact .inl k
      right; simpa [unit,Nat.not_lt.mpr k] using p
  · intro c p r u z
    have m : ∀ c r, role (pt c r) = 32 ∧ gp (pt c r) = c ∧
        (r ≠ 0 → r ≠ 4 → pass 2 (pos (pt c r))) := by native_decide
    simp only [ringV,adj,cross,(m c r).1,beq_self_eq_true,if_true,(m c r).2.1,w,if_pos p]
    exact (m c r).2.2 u z
end Zhu.Control
