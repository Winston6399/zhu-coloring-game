import Five.Playable
import Five.Table
namespace Zhu.Small
open Zhu.Cycle
variable {s t : Board5} {c p : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}

structure Duo (s : Board5) (p : C) : Prop extends Base s where
  second : occurs s 1 p
  ne : p ≠ 0
theorem Duo.ext (u : Duo s p) (e : Ext s t) (pt : Proper t) : Duo t p := by
  obtain ⟨d,h⟩ := u.b
  exact ⟨⟨pt,occ_ext e u.zero,d,occ_ext e h⟩,occ_ext e u.second,u.ne⟩

def tone (p c : C) : Fin 4 := if c = 0 then 1 else if c = p then 2 else 3
def back (p : C) (b : Fin 4) : C := if b = 1 then 0 else p
def row (s : Board5) (p : C) (a : Group) (l : Leaf) : R :=
  fun i => ((s (ringV a l i)).map (tone p)).getD 0
def Quiet (s : Board5) (p : C) (a : Group) (l : Leaf) :=
  ∀ i, row s p a l i = 0 ∨ row s p a l i = 3
theorem toneBack : ∀ p, p ≠ 0 → ∀ b, prim b → tone p (back p b) = b := by native_decide
theorem baseTone : ∀ p c, prim (tone p c) → (c = 0 ∨ c = p) ∧ back p (tone p c) = c := by native_decide
theorem zeroRow : row s p a l i = 0 ↔ s (ringV a l i) = none := by
  unfold row
  cases s (ringV a l i) with
  | none => simp
  | some c => exact (show ∀ p c, (some (tone p c)).getD 0 = 0 ↔ (some c : Option C) = none by native_decide) p c
theorem someRow (h : s (ringV a l i) = some c) : row s p a l i = tone p c := by
  simp [row,h]
theorem readRow {b} (hb : prim b) :
    row s p a l i = b → s (ringV a l i) = some (back p b) := by
  intro e
  cases h : s (ringV a l i) with
  | none =>
    rw [show row s p a l i = 0 from zeroRow.mpr h] at e
    subst b;exact False.elim ((by decide : ¬prim 0) hb)
  | some d =>
    rw [someRow h] at e
    subst b
    rw [(baseTone p d hb).2]
theorem rowPut (s : Board5) (p : C) (a : Group) (l : Leaf) (i : Fin 6) (c : C) :
    row (Zhu.put s (ringV a l i) c) p a l = patch (row s p a l) i (tone p c) := by
  funext j
  by_cases n : i = j
  · subst j;simp [row,Zhu.put,patch]
  have ne := mt ((attach a l i).2.2.2.1 j).1 n
  simp [row,Zhu.put,patch,n,ne]
theorem internalEdge (a : Group) (l : Leaf) (i j : Fin 6) :
    adj (ringV a l i) (ringV a l j) = true ↔ j = next i ∨ j = prev i :=
  ((attach a l i).2.2.2.1 j).2
theorem Duo.seen (u : Duo s p) {b} (h : prim b) : occurs s 1 (back p b) := by
  rcases h with rfl|rfl
  · exact u.zero
  · exact u.second

theorem playB (u : Duo s p) {b} (leg : freeB (row s p a l) i b) :
    Legal s (ringV a l i) (back p b) := by
  apply rim (protectedU u.ok (u.seen leg.2.1)) (zeroRow.mp leg.1)
  intro j ad e
  have eq : row s p a l j = b := (someRow e).trans (toneBack p u.ne b leg.2.1)
  rcases (internalEdge a l i j).mp ad with rfl|rfl
  · exact leg.2.2.1 eq
  · exact leg.2.2.2 eq

theorem asPoss (u : Duo s p) (e : Ext s t) (pt : Proper t) {b} (hb : prim b)
    (h : t (ringV a l i) = some (back p b)) : poss (row s p a l) i b := by
  cases g : s (ringV a l i) with
  | some d =>
    have eq := Option.some.inj ((e _ _ g).symm.trans h)
    subst d;exact .inl ((someRow g).trans (toneBack p u.ne b hb))
  | none =>
    refine .inr ⟨zeroRow.mpr g,hb,?_,?_⟩
    · exact fun q => pt _ _ _ ((internalEdge a l i _).mpr (.inl rfl)) h (e _ _ (readRow hb q))
    · exact fun q => pt _ _ _ ((internalEdge a l i _).mpr (.inr rfl)) h (e _ _ (readRow hb q))

theorem playableGood (u : Duo s p) (e : Ext s t) (pt : Proper t)
    (g : good (row s p a l) i) (blank : t (ringV a l i) = none) :
    ∃ d, Legal t (ringV a l i) d := by
  have emp : s (ringV a l i) = none := by
    cases h : s (ringV a l i) with
    | none => rfl
    | some c => exact Option.noConfusion (blank.symm.trans (e _ _ h))
  have ok := g (zeroRow.mpr emp)
  apply Classical.byContradiction
  intro fail
  have both (b) (hb : prim b) :
      t (ringV a l (next i)) = some (back p b) ∨ t (ringV a l (prev i)) = some (back p b) := by
    apply Classical.byContradiction
    intro no
    refine fail ⟨_,rim (protectedU pt (occ_ext e (u.seen hb))) blank ?_⟩
    intro j ad eq
    rcases (internalEdge a l i j).mp ad with rfl|rfl
    · exact no (.inl eq)
    · exact no (.inr eq)
  have b1 : prim 1 := by decide
  have b2 : prim 2 := by decide
  have diff : back p 1 ≠ back p 2 := Ne.symm u.ne
  rcases both _ b1 with h|h <;> rcases both _ b2 with q|q
  · exact diff (Option.some.inj (h.symm.trans q))
  · exact ok.1 ⟨asPoss u e pt b1 h,asPoss u e pt b2 q⟩
  · exact ok.2 ⟨asPoss u e pt b2 q,asPoss u e pt b1 h⟩
  · exact diff (Option.some.inj (h.symm.trans q))
end Zhu.Small
