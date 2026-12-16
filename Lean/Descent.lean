import Lean.Trap
import Lean.Bounds
namespace Zhu
variable {k : Nat} {s t : Board k}
theorem trans {u : Board k} (a : Ext s t) (b : Ext t u) : Ext s u :=
  fun i c h => b i c (a i c h)
theorem selfExt (s : Board k) : Ext s s := fun _ _ h => h

theorem root_ok : ∀ a, inT a (root a) ∧
    (∀ y, adj (root a) y → kind y = 1 ∨ inT a y) ∧
    ∀ p, inB a p (root a) = false := by native_decide
theorem branch_ok : ∀ a p, inB a p (branch a p) ∧
    (∀ y, adj (branch a p) y → kind y = 1 ∨ inB a p y) ∧
    ∀ l, inL a l (branch a p) = false := by native_decide
theorem subB : ∀ a p y, inB a p y → inT a y := by native_decide
theorem forkB : ∀ a y, inB a 0 y = false ∨ inB a 1 y = false := by native_decide
theorem forkL : ∀ a p y, ∃ l, l.val / 2 = p.val ∧ inL a l y = false ∧
    (∀ x, inL a l x → inB a p x) := by native_decide
theorem attach : ∀ a l i,
    adj (ringV a l i) (root a) ∧ adj (ringV a l i) (branch a ⟨l.val/2,by omega⟩) ∧
    (adj (ringV a l i) (satV a l) = true ↔ i ≠ 0) ∧
    (∀ j, (ringV a l i = ringV a l j → i = j) ∧
      (adj (ringV a l i) (ringV a l j) = true ↔ j = Cycle.next i ∨ j = Cycle.prev i)) ∧
    (∀ y, adj (ringV a l i) y →
     kind y = 4 ∨ kind y = 8 ∨ y = root a ∨ y = branch a ⟨l.val/2,by omega⟩ ∨
     y = satV a l ∨ ∃ j, ringV a l j = y) := by native_decide

structure Plan (s : Board k) (p q v x y : Fin k) : Prop where
  vx : v ≠ x
  vy : v ≠ y
  ban : ∀ t, Ext s t → Proper t → ∀ c, c = p ∨ c = q →
    (¬occurs t 1 c) ∧ c ≠ v ∧ c ≠ x ∧ c ≠ y
  sat : ∀ t, Ext s t → Proper t → ¬occurs t 1 v ∧ ¬occurs t 2 v
  keep : ∀ t, Ext s t → Proper t → ∀ c, c = x ∨ c = y ∨ c = v →
    ¬occurs t 4 c ∧ ¬occurs t 8 c
  cover : ∀ c, occurs s 4 c ∨ occurs s 8 c ∨ c = v ∨ c = x ∨ c = y ∨ c = p ∨ c = q

theorem occ_ext {r c} (e : Ext s t) (h : occurs s r c) : occurs t r c := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,a,e i c b⟩

theorem Plan.ext {p q v x y} (h : Plan s p q v x y) (e : Ext s t) : Plan t p q v x y := by
  refine ⟨h.vx,h.vy,fun u f => h.ban u (trans e f),fun u f => h.sat u (trans e f),
    fun u f => h.keep u (trans e f),?_⟩
  intro c
  rcases h.cover c with a|a|a
  · exact .inl (occ_ext e a)
  · exact .inr (.inl (occ_ext e a))
  · exact .inr (.inr a)

theorem pair_move (w : Wins true s) (x : V) (c : Fin k) (h : Legal s x c)
    (sp : Proper s) (z : V) (e : s z = none) (ne : x ≠ z) :
    ∃ t, Move (put s x c) t ∧ Ext s t ∧ Proper t ∧ t x = some c ∧ Wins true t := by
  have m : Move s (put s x c) := ⟨x,c,h,rfl⟩
  cases w with
  | finish f => exact False.elim (f x h.1)
  | bob _ reply =>
    have rr := reply _ m
    cases rr with
    | finish f => exact False.elim (f z (by simp [put,ne,e]))
    | alice g a => exact ⟨_,g,trans (extends_move m) (extends_move g),
        proper_move (proper_move sp m) g,extends_move g _ _ (by simp [put]),a⟩
end Zhu
