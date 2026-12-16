import Lean.Space
namespace Zhu
variable {k : Nat} {s : Board k} {t g : Nat}

theorem total_put (p : V → Bool) {x} {c : Fin k} (e : s x = none) :
    total (put s x c) p = total s p + (p x).toNat := by
  have h := count_change vertices x nv (memV x)
    (fun y => p y && (s y).isSome)
    (fun y => p y && (put s x c y).isSome)
    (by intro y h;simp [put,h])
  simpa [total,put,e] using h.symm

theorem clues : ∀ x, (broad x → kind x = 32 ∧ reservePoint x = false) ∧
    (reservePoint x → kind x = 32 ∧ broad x = false) ∧
    (broad x ∨ reservePoint x ∨ kind x ≤ 8 → ∀ a, inT a x = false) := by native_decide

theorem fixed {x} (u : broad x ∨ reservePoint x ∨ kind x ≤ 8) (c : Fin k) :
    used (put s x c) = used s := by
  apply List.countP_congr
  intro i _
  simp [hitPut,(clues x).2.2 u]

theorem ordinary {x} (h : Space s t g) (c : Fin k) (e : s x = none)
    (a : broad x = false) (b : reservePoint x = false) :
    Space (put s x c) (t+1) g ∧ busy (put s x c) = busy s := by
  have more : used (put s x c) ≤ used s+1 := oneMore Trees (by native_decide) s inT onlyT _ _
  simp only [Space,busy,total_put _ e,a,b,Bool.toNat_false,Nat.add_zero] at *
  grind

theorem special {x} (h : Space s t g) (c : Fin k) (e : s x = none)
    (a : broad x) :
    Space (put s x c) (t+1) g ∧ busy (put s x c) = busy s+1 := by
  have b := (clues x).1 a
  have eq := fixed (s:=s) (.inl a) c
  simp only [Space,busy,total_put _ e,a,b.2,Bool.toNat_false,Bool.toNat_true,eq,Nat.add_zero] at *
  grind

theorem extra {x} (h : Space s t g) (c : Fin k) (e : s x = none)
    (a : reservePoint x) :
    Space (put s x c) t (g+1) ∧ busy (put s x c) = busy s ∧ g < 3 := by
  have b := (clues x).2.1 a
  have eq := fixed (s:=s) (.inr (.inl a)) c
  have bound : ∀ s : Board k, total s reservePoint ≤ 3 := by
    intro v
    have n : vertices.countP reservePoint = 3 := by native_decide
    rw [← n]
    unfold total
    generalize vertices = l
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.countP_cons,List.countP_cons]
      cases u : reservePoint y <;> simp <;> (try split) <;> omega
  have ub := bound (put s x c)
  simp only [Space,busy,total_put _ e,b.2,a,Bool.toNat_false,Bool.toNat_true,eq,Nat.add_zero] at *
  grind

theorem ctl_step {x} (h : Space s t g) (c : Fin k) (e : s x = none) (a : kind x ≤ 8) :
    Space (put s x c) t g ∧ busy (put s x c) = busy s := by
  have no : broad x = false ∧ reservePoint x = false := by have := clues x;grind
  have eq := fixed (s:=s) (.inr (.inr a)) c
  simp only [Space,busy,total_put _ e,no.1,no.2,Bool.toNat_false,eq,Nat.add_zero] at *
  grind

theorem available (h : Space s t g) (lt : g < 3) : ∃ x, reservePoint x ∧ s x = none := by
  apply Classical.byContradiction
  intro no
  have eq : total s reservePoint = vertices.countP reservePoint := by
    apply List.countP_congr
    intro x _
    by_cases a : reservePoint x = true
    · have b : s x ≠ none := fun e => no ⟨x,a,e⟩
      simp [a,Option.isSome_iff_ne_none,b]
    simp [a]
  have n : vertices.countP reservePoint = 3 := by native_decide
  have := h.2
  omega

theorem extra_adj : ∀ x, reservePoint x → ∀ y, adj x y → kind y = 1 ∨ kind y = 2 := by native_decide
end Zhu
