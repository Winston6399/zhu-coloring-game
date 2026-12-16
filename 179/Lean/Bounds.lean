import Lean.Space
namespace Zhu
variable {k : Nat} {s : Board k} {t g : Nat}
theorem any_step (h : Space s t g) (x : V) (c : Fin k) : Space (put s x c) (t+1) g := by
  have u : used (put s x c) ≤ used s + 1 := oneMore Trees (by native_decide) s inT onlyT x c
  have d : touched (put s x c) ≤ touched s + 1 := oneMore leaves (by native_decide) s Here onlyL x c
  unfold Space at *
  omega

theorem ctl_step (h : Space s t g) (x : V) (c : Fin k) (hx : kind x ≤ 8) :
    Space (put s x c) t g := by
  have u : used (put s x c) = used s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,outsideT x hx]
  have d : touched (put s x c) = touched s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,Here,inL,outsideT x hx]
  simpa [Space,u,d] using (show used (put s x c) ≤ t ∧ touched (put s x c) ≤ t+g from by rw [u,d];exact h)

theorem sat_step (h : Space s t g) (a : Fin 7) (l : Fin 3) (c : Fin k)
    (he : hit s (inT a) = true ∨ used s < max 1 t) :
    Space (put s (satV a l) c) (max 1 t) (g + (if 0 < t then 1 else 0)) := by
  have more := any_step h (satV a l) c
  have u : used (put s (satV a l) c) ≤ max 1 t := by
    rcases he with h1|h1
    · have eq : used (put s (satV a l) c) = used s := by
        apply List.countP_congr
        intro i _
        rw [hitPut]
        have z := (leaf_kind a l 0).2.2.2
        simp only [inL,Bool.and_eq_true] at z
        exact ⟨fun e => e.elim id (fun ei => (onlyT _ _ _ z.1.1 ei) ▸ h1), Or.inl⟩
      rw [eq]
      exact Nat.le_trans h.1 (Nat.le_max_right _ _)
    · have q : used (put s (satV a l) c) ≤ used s + 1 :=
        oneMore Trees (by native_decide) s inT onlyT _ _
      omega
  refine ⟨u,?_⟩
  have := more.2
  split <;> omega
end Zhu
