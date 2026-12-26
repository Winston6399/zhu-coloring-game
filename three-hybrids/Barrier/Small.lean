import Barrier.Bills
import Barrier.Mixed
namespace Zhu.Local
theorem enumerated : ∀ x ∈ heads, ∀ y ∈ nextList x, ∀ z ∈ last x y,
    light (x,y,z) → key (normal (x,y,z)) ∈ listed := by native_decide

theorem noLight (h : H) : ¬Violation h := by
  intro b
  obtain ⟨⟨x,y,z⟩,u,v⟩ := least b
  obtain ⟨a,c,d⟩ := candidates u v
  obtain ⟨ss,k,w⟩ := u.norm.2
  exact Nat.not_lt_of_le k (byRecord (enumerated _ a _ c _ d u.1) w)
#print axioms noLight
end Zhu.Local
