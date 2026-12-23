import Five.Enough
import Five.Stock
set_option maxHeartbeats 2000000
namespace Zhu
variable {k : Nat} {s : Board k} {v : Fin k}
def usable (s : Board k) (v : Fin k) := loss s v < lowerX (nx s) + lowerY (ny s) (py s v)
def alt (s : Board k) (v : Fin k) := nx s ≤ 2 ∧ px s v = 0
theorem limitX : px s v ≤ nx s := monotoneCount X (fun i _ => dirtyTox i)
theorem limitY : py s v ≤ ny s := monotoneCount Y (fun i _ => dirtyTox i)

theorem locate {m a p : Nat} {hy : Bool} (volume : used s ≤ m)
    (waste : loss s v ≤ a) (cap : p ≥ 3 ∨ px s v + py s v ≤ p)
    (e : enough m a p hy) : usable s v ∨ hy = true ∧ alt s v := by
  have xp := limitX (s:=s) (v:=v)
  have yp := limitY (s:=s) (v:=v)
  rw [totalUsed] at volume
  simp only [enough,decide_eq_true_eq] at e
  unfold usable lowerX lowerY alt
  grind (splits := 35)

theorem doubleLocate {v w : Fin k} {m a : Nat} (volume : used s ≤ m)
    (hitY : nx s + py s v + py s w ≤ m)
    (la : occupied s ≤ a) (bound : m+a ≤ 4) : usable s v ∨ usable s w := by
  have ev := Nat.le_trans (paidLoss (s:=s) (v:=v)) la
  have ew := Nat.le_trans (paidLoss (s:=s) (v:=w)) la
  have yv := limitY (s:=s) (v:=v)
  have yw := limitY (s:=s) (v:=w)
  rw [totalUsed] at volume
  unfold usable lowerX lowerY
  grind (splits := 35)

theorem tripleLocate {v w u : Fin k} {m a : Nat} (volume : used s ≤ m)
    (hitY : nx s + py s v + py s w + py s u ≤ m)
    (hitX : ny s + px s v + px s w + px s u ≤ m)
    (la : occupied s ≤ a) (bound : m+a ≤ 5) :
    usable s v ∨ alt s v ∨ usable s w ∨ alt s w ∨ usable s u ∨ alt s u := by
  have ev := Nat.le_trans (paidLoss (s:=s) (v:=v)) la
  have ew := Nat.le_trans (paidLoss (s:=s) (v:=w)) la
  have eu := Nat.le_trans (paidLoss (s:=s) (v:=u)) la
  have yv := limitY (s:=s) (v:=v)
  have yw := limitY (s:=s) (v:=w)
  have yu := limitY (s:=s) (v:=u)
  rw [totalUsed] at volume
  unfold usable lowerX lowerY alt
  grind (splits := 35)

theorem stockReady (h : usable s v) (nu : ¬occurs s 1 v) (na : ¬occurs s 2 v) : supply s v 2 := by
  apply winsStock _ nu na
  rw [Sats,List.countP_append]
  exact Nat.lt_of_lt_of_le h (Nat.add_le_add budgetX budgetY.1)
theorem fourReady (h : used s ≤ 1) (f : occupied s = 0)
    (nu : ¬occurs s 1 v) (na : ¬occurs s 2 v) : supply s v 3 := by
  apply winsStock _ nu na
  rw [Sats,List.countP_append]
  rw [totalUsed] at h
  have := (budgetY (s:=s) (v:=v)).2 (by omega)
  have := paidLoss (s:=s) (v:=v)
  omega
end Zhu
