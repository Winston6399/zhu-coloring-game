import Std
namespace Zhu.Local
abbrev Mask := Fin 256
abbrev Family := List Mask
def masks := List.finRange 256
def pop (x : Nat) := ((List.range 8).filter fun i => x.testBit i).length
def pairs := masks.filter fun x => pop x.val == 2
def four := masks.filter fun x => pop x.val == 4
def dis (p s : Mask) := p.val &&& s.val == 0
def opp (p : Mask) : Mask := ⟨255 - p.val,by omega⟩
def tests (p : Mask) := four.filter (dis p)
def spare (x : Nat) := pop (x &&& 15) - 1 + (pop (x &&& 240) - 1)
def hit (s i : Mask) : Bool := 2 ≤ spare (s.val &&& i.val)
def pure (p : Mask) := p.val &&& 15 == 0 || p.val &&& 240 == 0
def need (_ : Mask) : Nat := 174
def shortList := masks.filter fun s => pop s.val ≤ 5 && 2 ≤ spare s.val
def short (s : Mask) := pop s.val ≤ 5 && 2 ≤ spare s.val
-- Types of the omitted set, up to class exchange.
def tariff (p s : Mask) : Nat :=
  let z := 255 - s.val
  let j := min (pop (z &&& 15)) (pop (z &&& 240))
  if pure p then
    match pop z, j with
    | 3, 0 => 52
    | 3, _ => 54
    | 4, 0 => 26
    | 4, 1 => 12
    | 4, _ => 42
    | _, _ => 12
  else
    match pop z, j with
    | 3, _ => 51
    | 4, 1 => 21
    | 4, _ => 18
    | _, _ => 21
def price (p s : Mask) := if dis p s && short s then tariff p s else 0
def usable (p : Mask) := shortList.filter (dis p)
def row (p : Mask) (ss : Family) :=
  ∀ i ∈ tests p, ∃ s ∈ ss, dis p s = true ∧ hit s i = true
def works (ss t : Family) := ∀ i ∈ t, ∃ s ∈ ss, hit s i = true
def sum (f : Mask → Nat) (ss : Family) := (ss.map f).sum
theorem erase1 {x : Mask} {l : Family} (e : x ∈ l) (f : Mask → Nat) :
    sum f l = f x + sum f (l.erase x) := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases h : y = x
    · subst y; simp [sum]
    have m := ih (by simpa [Ne.symm h] using e)
    simp [sum] at m
    simp [sum,h]
    omega
theorem subsetSum {l u : Family} (nd : l.Nodup) (sub : l ⊆ u) (f : Mask → Nat) :
    sum f l ≤ sum f u := by
  induction l generalizing u with
  | nil => simp [sum]
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have m : l ⊆ u.erase x := by
      intro y e;rw [List.mem_erase_of_ne (show y ≠ x by grind)]
      exact sub (by simp [e])
    rw [erase1 (sub (by simp : x ∈ x::l)) f]
    exact Nat.add_le_add_left (ih b m) _
-- Refute a cover of the remaining tests below a strict price limit.
-- Each branch covers the head. A witness can always discard that support.
def refute (p : Mask) (choices : Family) : Nat → Nat → Family → Bool
  | 0, _, _ => false
  | _+1, _, [] => false
  | n+1, k, i::l => choices.all fun s =>
      !hit s i || k ≤ price p s || refute p choices n (k-price p s) (l.filter fun j => !hit s j)
theorem correct {p : Mask} {ls : Family} (n : Nat) {k t ss}
    (a : refute p ls n k t) (w : works ss t) (sub : ss ⊆ ls) : k ≤ sum (price p) ss := by
  induction n generalizing k t ss with
  | zero => simp [refute] at a
  | succ n ih =>
    cases t with
    | nil => simp [refute] at a
    | cons i l =>
      obtain ⟨s,m,v⟩ := w i (by simp)
      rw [refute,List.all_eq_true] at a
      have e := a s (sub m)
      rw [erase1 m]
      simp only [v,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at e
      rcases e with e|e
      · omega
      have rest : works (ss.erase s) (l.filter fun j => !hit s j) := by
        intro j h
        obtain ⟨b,u⟩ := List.mem_filter.mp h
        obtain ⟨q,t,d⟩ := w j (by simp [b])
        have ne : q ≠ s := by intro v;subst q;simp [d] at u
        exact ⟨q,(List.mem_erase_of_ne ne).mpr t,d⟩
      have bd := ih e rest (fun _ h => sub (List.mem_of_mem_erase h))
      omega

theorem geometry : pairs.Nodup ∧ pairs.length = 28 ∧ four.length = 70 ∧
    shortList.length = 134 ∧ (∀ p ∈ pairs, (tests p).length = 15 ∧
      (∀ i ∈ tests p, ∀ s : Mask, dis p s → hit s i → s = opp p ∨ short s)) ∧
    (∀ p q : Mask, opp p = opp q → p = q) ∧ (∀ p ∈ pairs, short (opp p) = false) ∧
    (∀ s : Mask, s ∈ masks) := by native_decide
theorem prices : (∀ s : Mask, sum (fun p => price p s) pairs ≤ 156) ∧
    ∀ p ∈ pairs, refute p (usable p) 15 (need p) (tests p) := by native_decide

theorem rowBound {p : Mask} {ss : Family} (hp : p ∈ pairs) (w : row p ss) (m : opp p ∉ ss) :
    need p ≤ sum (price p) (ss.filter short) := by
  let xs := (ss.filter short).filter (dis p)
  have b : works xs (tests p) := by
    intro i e
    obtain ⟨s,y,d,h⟩ := w i e
    have c := (geometry.2.2.2.2.1 p hp).2 i e s d h
    have t := c.resolve_left (by intro k;subst s;contradiction)
    exact ⟨s,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨y,t⟩,d⟩,h⟩
  have a : xs ⊆ usable p := by
    intro s h
    obtain ⟨u,v⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨geometry.2.2.2.2.2.2.2 s,(List.mem_filter.mp u).2⟩,v⟩
  have aux (l : Family) : sum (price p) (l.filter (dis p)) ≤ sum (price p) l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      simp only [sum] at ih
      cases e : dis p x <;> simp [sum,e] <;> omega
  exact Nat.le_trans (correct 15 (prices.2 p hp) b a) (aux _)
#print axioms rowBound
end Zhu.Local
