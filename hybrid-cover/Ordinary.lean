import Orbit
/- Without hybrid blocks both layers require all 28 slots in the extremal count.
   A rounded inequality for each pure pair closes the fractional gap. -/
namespace Pair8
open Hybrid21
set_option autoImplicit false
def ordinaryOnly (b : Bool) (ss : List Block) : Prop :=
  ∀ r ∈ layer b, ss.any (fun s => robust s r)
def mixed : List Pat := patterns.filter (fun r => pop (r.2 &&& 15) == 1)
def score (p : Nat) (s : Block) :=
  (9 * fee p s + (group p).countP (good s) + 1) / 2
def points (s : Block) :=
  2 * mixed.countP (good s) + (pureP.map (fun p => score p s)).sum
theorem sizes : mixed.length = 144 ∧ pureP.length = 12 ∧ ∀ p ∈ pureP, (group p).length = 6 :=
  by native_decide
theorem atMost : ∀ s, points s ≤ 18 := by native_decide

theorem unionBound {α : Type} (l : List α) (f g : α → Bool) :
    l.countP (fun x => f x || g x) ≤ l.countP f + l.countP g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega

theorem countSub (ts : List Pat) (ss : List Block)
    (h : ∀ r ∈ ts, ss.any (fun s => good s r)) :
    ts.length ≤ (ss.map (fun s => ts.countP (good s))).sum := by
  have h1 : ts.countP (fun r => ss.any (fun s => good s r)) = ts.length := by
    induction ts with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons,h a (by simp),ih (fun x hx => h x (by simp [hx])),List.length_cons]
      simp
  rw [← h1]
  clear h h1
  induction ss with
  | nil => simp
  | cons s l ih =>
    simp only [List.any_cons,List.map_cons,List.sum_cons]
    have q := unionBound ts (good s) (fun r => l.any (fun t => good t r))
    omega

theorem scoreFloor (p : Nat) (hp : p ∈ pureP) (ss : List Block)
    (h : ∀ r ∈ group p, ss.any (fun s => good s r)) :
    17 ≤ (ss.map (score p)).sum := by
  have a := floorFee p hp ss h
  have c := countSub _ _ h
  rw [sizes.2.2 p hp] at c
  have q : 9 * (ss.map (fee p)).sum +
      (ss.map (fun s => (group p).countP (good s))).sum ≤ 2 * (ss.map (score p)).sum := by
    clear h a c
    induction ss with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons,List.sum_cons]
      have u : 9 * fee p s + (group p).countP (good s) ≤ 2 * score p s := by
        unfold score
        omega
      omega
  omega

def credits (ps : List Nat) (s : Block) := (ps.map (fun p => score p s)).sum
theorem collect (ps : List Nat) (ss : List Block)
    (h : ∀ p ∈ ps, 17 ≤ (ss.map (score p)).sum) :
    17 * ps.length ≤ (ss.map (credits ps)).sum := by
  induction ps with
  | nil => simp
  | cons p l ih =>
    have a := h p (by simp)
    have b := ih (fun q hq => h q (by simp [hq]))
    have e : (ss.map (credits (p::l))).sum =
        (ss.map (score p)).sum + (ss.map (credits l)).sum := by
      clear h ih a b
      induction ss with
      | nil => simp
      | cons s t it =>
        simp only [List.map_cons,List.sum_cons,it]
        have one : credits (p::l) s = score p s + credits l s := by simp [credits]
        omega
    rw [List.length_cons,e]
    omega
theorem combined (ss : List Block) :
    2 * (ss.map (fun s => mixed.countP (good s))).sum +
      (ss.map (credits pureP)).sum ≤ 18 * ss.length := by
  induction ss with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have a : 2 * mixed.countP (good s) + credits pureP s ≤ 18 := atMost s
    omega

theorem lower28 (b : Bool) (ss : List Block) (h : ordinaryOnly b ss) : 28 ≤ ss.length := by
  have ha (r : Pat) (hr : r ∈ patterns) : ss.any (fun s => good s r) := by
    obtain ⟨s,hs,g⟩ := List.any_eq_true.mp (h r (sub b r hr))
    exact List.any_eq_true.mpr ⟨s,hs,(equiv s r hr).symm.trans g⟩
  have a := countSub mixed ss (fun r hr => ha r (List.mem_filter.mp hr).1)
  have c := collect pureP ss
    (fun p hp => scoreFloor p hp ss (fun r hr => ha r (List.mem_filter.mp hr).1))
  rw [sizes.1] at a
  rw [sizes.2.1] at c
  have u := combined ss
  omega
def allSix : List Block := (List.range 256).filterMap fun i =>
  if e : i < 256 then if pop i == 6 then some ⟨i,e⟩ else none else none
theorem sharp28 : allSix.Nodup ∧ allSix.length = 28 ∧ ∀ b, ordinaryOnly b allSix := by
  unfold ordinaryOnly
  native_decide
#print axioms lower28
#print axioms sharp28
end Pair8
