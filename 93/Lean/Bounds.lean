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
  simp only [Space,busy,total_put _ e,a,b.2,Bool.toNat_true,eq] at *
  grind

theorem ctl_step {x} (h : Space s t g) (c : Fin k) (e : s x = none) (a : kind x ≤ 8) :
    Space (put s x c) t g ∧ busy (put s x c) = busy s := by
  have no : broad x = false ∧ reservePoint x = false := by have := clues x;grind
  have eq := fixed (s:=s) (.inr (.inr a)) c
  simp only [Space,busy,total_put _ e,no.1,no.2,Bool.toNat_false,eq,Nat.add_zero] at *
  grind

end Zhu
