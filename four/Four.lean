import Rules

namespace Zhu.Audit
def fourBook := include_str "four.txt"
theorem cert4 : Control.verify 4 fourBook = true := by native_decide

theorem fourLoss : Bob 4 :=
  determinacy (Control.negative 4 (by decide) (Control.sound 4 _ cert4))

theorem exactGame :
    (∀ k, k < 5 → Bob k) ∧ Least 5 ∧ A 5 ∧ Bob 6 ∧ ¬A 6 ∧ ¬OneStep ∧ ¬AboveMinimum := by
  obtain ⟨_,_,_,_,_,_,low,a,b⟩ := Zhu.witness
  have h := (same 5).mpr a
  have lower (k : Nat) (hk : k < 5) : Bob k := by
    by_cases e : k = 4
    · subst k;exact fourLoss
    exact low k (by omega)
  have m : Least 5 := ⟨h,fun j u => (other j).mp (lower j u)⟩
  exact ⟨lower,m,h,b,(other 6).mp b,refute (by decide) h b m⟩

#print axioms fourLoss
#print axioms exactGame
end Zhu.Audit
