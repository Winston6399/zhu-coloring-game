import Rules
namespace Zhu.Audit

theorem checked :
    A 5 ∧ Bob 6 ∧ ¬A 6 ∧ (Least 4 ∨ Least 5) ∧ ¬OneStep ∧ ¬AboveMinimum := by
  obtain ⟨_,_,_,_,_,_,low,a,b⟩ := Zhu.witness
  have h := (same 5).mpr a
  have m : Least 4 ∨ Least 5 := by
    by_cases q : A 4
    · exact .inl ⟨q,fun i hi => (other i).mp (low i hi)⟩
    right
    refine ⟨h,?_⟩
    intro i hi
    by_cases e : i = 4
    · subst i;exact q
    exact (other i).mp (low i (by omega))
  refine ⟨h,b,(other 6).mp b,m,?_⟩
  rcases m with l|l <;> exact refute (by decide) h b l

#print axioms checked
end Zhu.Audit
