import Rules
namespace Zhu.Audit

theorem checked :
    A 6 ∧ Bob 7 ∧ ¬A 7 ∧ Least 6 ∧ ¬OneStep ∧ ¬AboveMinimum := by
  obtain ⟨_,_,_,_,_,_,a,low,b⟩ := Zhu.witness
  have h := (same 6).mpr a
  have m : Least 6 := ⟨h,fun i hi => (other i).mp (low i hi)⟩
  exact ⟨h,b,(other 7).mp b,m,refute (by decide) h b m⟩

#print axioms checked
end Zhu.Audit
