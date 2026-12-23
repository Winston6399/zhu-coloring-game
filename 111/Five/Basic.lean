import Five.Game
namespace Zhu
def proper (k : Nat) (c : V → Fin k) : Prop := ∀ i j, adj i j = true → c i ≠ c j
def col (x : V) : Fin 5 :=
  if x.val == 109 then 0 else if x.val == 105 then 0 else if x.val == 106 then 2 else if x.val == 107 then 3 else if x.val == 108 then 4 else
  if kind x ≠ 1 && kind x ≠ 2 && kind x ≠ 4 && kind x ≠ 32 then 1 else if kind x == 32 && slot x.val % 2 == 1 then 2 else 0

theorem upper : proper 5 col := by
  unfold proper
  native_decide

theorem lower (k : Nat) (h : k < 5) (c : V → Fin k) : ¬proper k c := by
  intro hc
  let f (i : V) : Fin 4 := ⟨(c i).val,by omega⟩
  have bad (i j) (h : adj i j = true) (eq : f i = f j) : False :=
    hc _ _ h (Fin.ext (congrArg (@Fin.val 4) eq))
  have test : ∀ a b c d e : Fin 4, a = b ∨ a = c ∨ a = d ∨ a = e ∨
      b = c ∨ b = d ∨ b = e ∨ c = d ∨ c = e ∨ d = e := by native_decide
  rcases test (f 23) (f 105) (f 106) (f 107) (f 108) with z|z|z|z|z|z|z|z|z|z
  all_goals exact bad _ _ (by decide) z

inductive Path : V → V → Prop
  | refl (i) : Path i i
  | cons {i j k} (a : adj i j = true) (b : Path j k) : Path i k

def hub (i : V) : V := if i.val == 110 then 0 else if i.val == 109 then 8 else if i.val ≥ 105 then 23 else if i.val < 6 || kind i == 32 then 8 else 0
theorem connected (i : V) : Path i 0 := by
  have chain : Path 23 0 := .cons (j:=109) (by decide) (.cons (j:=8) (by decide) (.cons (by decide) (.refl _)))
  have h : ∀ x : V, x = 23 ∨ adj x 23 ∨
      (adj x (hub x) = true ∧ (hub x = 0 ∨ adj (hub x) 0 = true)) := by native_decide
  rcases h i with rfl|a|a
  · exact chain
  · exact .cons a chain
  apply Path.cons a.1
  rcases a.2 with e|e
  · rw [e]; exact .refl _
  · exact .cons e (.refl _)
theorem small (k : Nat) (h : k < 5) : ¬ Alice k := by
  intro w
  obtain ⟨t,_,f,p⟩ := completion w (by intro i j c _ e; contradiction)
  let c := fun i => (t i).get (Option.isSome_iff_ne_none.mpr (f i))
  have eq : ∀ i, t i = some (c i) := fun i => (Option.some_get _).symm
  apply lower k h c
  intro i j a e
  exact p i j _ a (eq i) (by rw [e]; exact eq j)

end Zhu
