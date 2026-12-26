import Barrier.Control
namespace Zhu.Control
def policy := include_str "../policy.txt"
theorem checked : verify 5 policy = true := by native_decide
theorem initial : ∀ t ∈ replies (start 5), Forces t := sound 5 policy checked
end Zhu.Control
