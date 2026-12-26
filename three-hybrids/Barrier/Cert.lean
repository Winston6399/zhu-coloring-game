import Barrier.Control
namespace Zhu.Control
def policy := include_str "../policy.txt"
def extended := include_str "../armed.txt"
theorem checked : verify 5 false policy = true := by native_decide
theorem checkedArmed : verify 5 true extended = true := by native_decide
theorem initial (b : Bool) : ∀ t ∈ replies (start 5 b), Forces t := by
  cases b
  · exact sound 5 false policy checked
  · exact sound 5 true extended checkedArmed
end Zhu.Control
