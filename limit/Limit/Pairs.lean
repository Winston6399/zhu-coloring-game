import Limit.Base
namespace Limit
abbrev Edge := Point × Point
def joins (a b : Point) (e : Edge) := (a == e.1 && b == e.2) || (a == e.2 && b == e.1)
def miss (l : List Edge) (a b : Point) := a != b && !(l.any (joins a b))
def Pairs (l : List Edge) := ∀ a b c, miss l a b → miss l b c → miss l a c = false
def arc (l : List Edge) (a b : Point) := (miss l a b).toNat
def degree (l : List Edge) (i : Point) := total I (arc l i)
theorem sym (l : List Edge) (a b) : arc l a b = arc l b a := by
  have e : joins a b = joins b a := by
    funext z
    simp only [joins,Bool.and_comm (b == z.1),Bool.and_comm (b == z.2),Bool.or_comm]
  unfold arc miss
  rw [e,bne_comm]
theorem add_deg {l} (h : Pairs l) (a b) :
    arc l a b * (degree l a + degree l b) ≤ 9 * arc l a b := by
  by_cases e : miss l a b
  · have u := bound (l:=I) (f:=fun c => arc l a c + arc l b c) (g:=fun _ => 1) (by
      intro c _
      by_cases z : miss l b c
      · simp [arc,z,h a b c e z]
      · cases y : miss l a c <;> simp [arc,y,z])
    rw [both,constant] at u
    have p : I.length = 9 := by decide
    rw [p] at u
    change arc l a b * (total I (arc l a) + total I (arc l b)) ≤ _
    simp only [arc,e,Bool.toNat_true,Nat.one_mul,Nat.mul_one]
    exact u
  · simp [arc,e]

theorem square (l : List Edge) :
    total I (fun a => total I (fun b => arc l a b * (degree l a + degree l b))) =
    total I (fun i => degree l i * degree l i) +
    total I (fun i => degree l i * degree l i) := by
  simp only [Nat.mul_add,both]
  have addEq {a b c d : Nat} (x : a = c) (y : b = d) : a + b = c + d := by rw [x,y]
  refine addEq ?_ ?_
  · apply congrT
    intro a
    rw [timesR]
    rfl
  · rw [commute I I (fun a b => arc l a b * degree l b)]
    apply congrT
    intro a
    rw [timesR]
    have e : (fun b => arc l b a) = arc l a := funext fun b => sym l b a
    rw [e]
    rfl

theorem mantel {l} (h : Pairs l) : total I (degree l) ≤ 40 := by
  have p : I.length = 9 := by decide
  have u := bound (l:=I)
    (f:=fun a => total I (fun b => arc l a b * (degree l a + degree l b)))
    (g:=fun a => 9 * degree l a) (by
      intro a _
      dsimp only [degree]
      rw [← times I (arc l a) 9]
      exact bound (fun b _ => add_deg h a b))
  rw [square,times] at u
  have v := bound (l:=I) (f:=fun i => 9 * degree l i)
    (g:=fun i => degree l i * degree l i + 20) (by
      intro a _
      have small : degree l a ≤ 9 := by
        have r := bound (l:=I) (f:=arc l a) (g:=fun _ => 1) (by
          intro b _; cases e : miss l a b <;> simp [arc,e])
        rw [constant,p] at r
        exact r
      have aux : ∀ d : Fin 10, 9*d.val ≤ d.val*d.val + 20 := by decide
      exact aux ⟨_,Nat.lt_succ_of_le small⟩)
  rw [times,both,constant,p] at v
  omega

def inc (a b : Point) (e : Edge) := (joins a b e).toNat
theorem off_diag : total I (fun i => total I (fun j => (i != j).toNat)) = 72 := by native_decide
theorem incidence : ∀ e, total I (fun i => total I (fun j => inc i j e)) ≤ 2 := by
  rintro ⟨a,b⟩
  revert a b
  native_decide
theorem counted (l : List Edge) (a b) : (a != b).toNat ≤ arc l a b + total l (inc a b) := by
  induction l with
  | nil => simp [arc,miss]
  | cons x l ih =>
    rw [cons]
    cases p : joins a b x
    · simpa [inc,arc,miss,p] using ih
    · cases e : (a != b) <;> simp [inc,p] <;> omega

theorem pair_minimum {l} (h : Pairs l) : 16 ≤ l.length := by
  have p := mantel h
  have q := bound (l:=I)
    (f:=fun i => total I (fun j => (i != j).toNat))
    (g:=fun i => total I (fun j => arc l i j + total l (inc i j)))
    (fun i _ => bound (fun j _ => counted l i j))
  simp only [off_diag,both] at q
  have r : total I (fun i => total I (fun j => total l (inc i j))) ≤ 2 * l.length := by
    have eq (i) := commute I l (fun j e => inc i j e)
    simp only [eq]
    rw [commute I l (fun i e => total I (fun j => inc i j e))]
    have t := bound (l:=l) (f:=fun e => total I (fun i => total I (fun j => inc i j e)))
      (g:=fun _ => 2) (fun e _ => incidence e)
    rw [constant,Nat.mul_comm] at t
    exact t
  change 72 ≤ total I (degree l) + total I (fun i => total I (fun j => total l (inc i j))) at q
  have z := Nat.le_trans q (Nat.add_le_add p r)
  omega
#print axioms pair_minimum
end Limit
