namespace Zhu
-- A stock test in terms of the regions, the number of competing S moves,
-- and a (possibly saturated) count of the desired colour on cycles.
def enough (m a p : Nat) (hy : Bool) : Bool :=
  let b := if hy then
      if m = 0 then 9 else if m = 1 then (if p = 0 then 9 else 6)
      else if m = 2 then (if p = 0 then 9 else if p = 1 then 5 else 2)
      else if m = 3 then (if p = 0 then 5 else if p = 1 then 3 else 1)
      else if m = 4 then (if p = 0 then 5 else if p ≤ 2 then 1 else 0)
      else if m = 5 ∧ p = 0 then 2 else 0
    else if m = 0 then 9 else if m = 1 then (if p = 0 then 6 else 5)
      else if m = 2 then (if p = 0 then 5 else 2)
      else if m = 3 then (if p = 0 then 3 else 1)
      else if m = 4 ∧ p ≤ 1 then 1 else 0
  decide (a < b)
end Zhu
