import Barrier.Permute
namespace Zhu.Local
abbrev Bill := List Nat
def residualTest (h : H) (p i : Mask) :=
  p ∈ pairs ∧ i ∈ tests p ∧ direct p i h.1 = false ∧
    direct p i h.2.1 = false ∧ direct p i h.2.2 = false
instance (h p i) : Decidable (residualTest h p i) := by unfold residualTest; infer_instance
def authorized (h : H) (p i : Mask) :=
  if i = 0 then p ∈ residual h else residualTest h p i
instance (h p i) : Decidable (authorized h p i) := by unfold authorized;split <;> infer_instance
def eligible := ((List.range 256).map fun x => decide (2 ≤ spare x)).toArray
def quick (s i : Mask) := eligible[s.val &&& i.val]?.getD false
theorem quickEq : ∀ s i : Mask, quick s i = hit s i := by native_decide
def due (i : Mask) := if i = 0 then 174 else 1
def pay (p i s : Mask) :=
  if i = 0 then (if s = opp p then 174 else price p s)
  else if dis p s && quick s i then 1 else 0
theorem memberSum {s : Mask} {ss : Family} (e : s ∈ ss) (f : Mask → Nat) :
    f s ≤ sum f ss := by rw [erase1 e f];omega
theorem chargeOK {h ss p i} (w : localTest h ss) (a : authorized h p i) :
    due i ≤ sum (pay p i) ss := by
  by_cases b : i = 0
  · subst i
    simp only [authorized,if_true] at a
    by_cases e : opp p ∈ ss
    · have q := memberSum e (pay p 0)
      simpa only [pay,due,if_true] using q
    have r := rowBound ((resFacts h).2 a) (fromTests w _ a) e
    have bound (l : Family) : sum (price p) (l.filter short) ≤ sum (pay p 0) l := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons s l ih =>
        have le : price p s ≤ pay p 0 s := by
          by_cases u : s = opp p
          · subst s
            have z := geometry.2.2.2.2.2.2.1 p ((resFacts h).2 a)
            simp [pay,price,z]
          simp [pay,u]
        simp only [sum] at ih
        cases z : short s <;> simp only [sum,List.filter_cons,z,if_true,Bool.false_eq_true,if_false,
          List.map_cons,List.sum_cons] <;> omega
    exact Nat.le_trans r (bound ss)
  simp only [authorized,if_neg b,residualTest] at a
  obtain ⟨m,q,x,y,z⟩ := a
  have r := w p m i q
  simp only [x,y,z,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at r
  obtain ⟨s,e,u,v⟩ := r
  have t := memberSum e (pay p i)
  rw [show pay p i s = due i by simp [pay,due,b,u,quickEq,v]] at t
  exact t

def first (t : Nat) : Mask := ⟨t%256,by omega⟩
def second (t : Nat) := first (t/256)
def checked (h : H) (t : Nat) := decide (authorized h (first t) (second t))
def weight (t : Nat) := t/65536
def asks (ts : Bill) := (ts.map fun t => weight t * due (second t)).sum
def pays (ts : Bill) (s : Mask) :=
  (ts.map fun t => weight t * pay (first t) (second t) s).sum
theorem invoice {h ss} (w : localTest h ss) (ts : Bill) (ok : ts.all (checked h)) :
    asks ts ≤ sum (pays ts) ss := by
  have mult (n : Nat) (f g : Mask → Nat) (l : Family) :
      sum (fun s => n*f s + g s) l = n * sum f l + sum g l := by
    induction l with
    | nil => simp [sum]
    | cons s l ih =>
      simp only [sum] at ih
      simp only [sum,List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have b := chargeOK w (show authorized h (first t) (second t) from of_decide_eq_true ok.1)
    change weight t * due (second t) + asks ts ≤
      sum (fun s => weight t * pay (first t) (second t) s + pays ts s) ss
    rw [mult]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ b) (ih ok.2)
def validBill (h : H) (b : Nat) (ts : Bill) :=
  ts.all (checked h) && 12*b < asks ts && masks.all (fun s => pays ts s ≤ b)
theorem over12 {h ss b ts} (w : localTest h ss) (e : validBill h b ts) : 12 < ss.length := by
  simp only [validBill,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
  have bd (l : Family) : sum (pays ts) l ≤ l.length*b := by
    induction l with
    | nil => simp [sum]
    | cons s l ih =>
      rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add (e.2 s (geometry.2.2.2.2.2.2.2 s)) ih
  have k := invoice w ts (List.all_eq_true.mpr e.1.1)
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le e.1.2 (Nat.le_trans k (bd ss)))
end Zhu.Local
