import Lean.Trap
import Lean.Bounds
namespace Zhu
variable {k : Nat} {s t : Board k}
theorem trans {u : Board k} (a : Ext s t) (b : Ext t u) : Ext s u :=
  fun i c h => b i c (a i c h)
theorem selfExt (s : Board k) : Ext s s := fun _ _ h => h

theorem root_ok : ∀ a, inT a (root a) ∧
    (∀ y, adj (root a) y → kind y = 1 ∨ inT a y) ∧
    (∀ l, inL a l (root a) = false) ∧ (∀ i, root a ≠ dual a i) := by native_decide
theorem attach : ∀ a l i,
    adj (ringV a l i) (root a) ∧
    (∀ z, kind z = 32 → adj (ringV a l i) z → i ≠ 0 ∧
      adj (ringV a l 1) z ∧ adj (ringV a l 2) z) ∧
    (adj (ringV a l i) (satV a l) = true ↔ i ≠ 0) ∧
    (∀ j, (ringV a l i = ringV a l j → i = j) ∧
      (adj (ringV a l i) (ringV a l j) = true ↔ j = Cycle.next i ∨ j = Cycle.prev i)) ∧
    (∀ y, adj (ringV a l i) y →
     kind y = 4 ∨ kind y = 8 ∨ y = root a ∨ kind y = 32 ∨
     ∃ j, ringV a l j = y) := by native_decide

structure Plan (s : Board k) (p q v x y : Fin k) : Prop where
  vx : v ≠ x
  vy : v ≠ y
  qx : q ≠ x
  qy : q ≠ y
  ban : ∀ t, Ext s t → Proper t → (¬occurs t 1 p) ∧ p ≠ v ∧ p ≠ x ∧ p ≠ y ∧ p ≠ q
  sat : ∀ t, Ext s t → Proper t → ∀ c, c = v ∨ c = q → ¬occurs t 1 c ∧ ¬occurs t 2 c
  keep : ∀ t, Ext s t → Proper t → ∀ c, c = x ∨ c = y ∨ c = v ∨ c = q →
    ¬occurs t 4 c ∧ ¬occurs t 8 c
  cover : ∀ c, occurs s 4 c ∨ occurs s 8 c ∨ c = v ∨ c = x ∨ c = y ∨ c = p ∨ c = q

theorem occ_ext {r c} (e : Ext s t) (h : occurs s r c) : occurs t r c := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,a,e i c b⟩

theorem Plan.ext {p q v x y} (h : Plan s p q v x y) (e : Ext s t) : Plan t p q v x y := by
  refine ⟨h.vx,h.vy,h.qx,h.qy,fun u f => h.ban u (trans e f),fun u f => h.sat u (trans e f),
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
