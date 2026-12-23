import Five.Game
namespace Zhu
def proper (k : Nat) (c : V → Fin k) : Prop := ∀ i j, adj i j = true → c i ≠ c j
def col (x : V) : Fin 3 :=
  if kind x ≠ 1 && kind x ≠ 2 && kind x ≠ 4 && kind x ≠ 32 then 1 else if kind x == 32 && slot x.val % 2 == 1 then 2 else 0

theorem upper : proper 3 col := by
  unfold proper
  native_decide

theorem lower (k : Nat) (h : k < 3) (c : V → Fin k) : ¬proper k c := by
  intro hc
  have a := hc 8 43 (by decide)
  have b := hc 8 44 (by decide)
  have d := hc 43 44 (by decide)
  omega

inductive Path : V → V → Prop
  | refl (i) : Path i i
  | cons {i j k} (a : adj i j = true) (b : Path j k) : Path i k

def hub (i : V) : V := if i.val < 6 || kind i == 32 then 8 else 0
theorem connected (i : V) : Path i 0 := by
  have h : ∀ x : V, adj x (hub x) = true ∧ (hub x = 0 ∨ adj (hub x) 0 = true) := by native_decide
  apply Path.cons (h i).1
  rcases (h i).2 with e|e
  · rw [e]; exact .refl _
  · exact .cons e (.refl _)
theorem small (k : Nat) (h : k < 3) : ¬ Alice k := by
  intro w
  obtain ⟨t,_,f,p⟩ := completion w (by intro i j c _ e; contradiction)
  let c := fun i => (t i).get (Option.isSome_iff_ne_none.mpr (f i))
  have eq : ∀ i, t i = some (c i) := fun i => (Option.some_get _).symm
  apply lower k h c
  intro i j a e
  exact p i j _ a (eq i) (by rw [e]; exact eq j)

end Zhu
