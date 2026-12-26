import Hybrid21
/- Reduction of the two-direct-block problem. Each move in the sorting
   network relabels both blocks and every ordinary support simultaneously. -/
namespace Pair8
open Hybrid21
set_option maxHeartbeats 3000000
abbrev Duo := Block × Block
def wide : List Pat :=
  ((List.range 256).filter (fun i => pop i == 4)).flatMap fun i =>
    ((List.range 256).filter (fun p => pop p == 2 && p &&& i == 0)).map (i,·)
def layer (all : Bool) := if all then wide else patterns
theorem wideSize : wide.length = 420 ∧ wide.Nodup := by native_decide
theorem sub (b : Bool) : ∀ r ∈ patterns, r ∈ layer b := by
  cases b <;> native_decide

-- Use cached predicates on the intersection, with equivalence checked below.
def stays : Array Bool := ((List.range 256).map fun x =>
  (List.range 8).all fun i => samePair (x &&& (255-2^i))).toArray
def enough : Array Bool := ((List.range 256).map fun x => decide (2 ≤ pop x)).toArray
def ord (s : Block) (r : Pat) : Bool :=
  s.val &&& r.2 == 0 && stays[s.val &&& r.1]?.getD false
def dir (s : Block) (r : Pat) : Bool :=
  s.val &&& r.2 == 0 && enough[s.val &&& r.1]?.getD false
theorem agree : ∀ b, ∀ r ∈ layer b, ∀ s : Block,
    ord s r = robust s r ∧ dir s r = direct s r := by native_decide

def Cover (b : Bool) (d : Duo) (ss : List Block) : Prop :=
  ∀ r ∈ layer b, dir d.1 r || dir d.2 r || ss.any (fun s => ord s r)
def Fit (b : Bool) (d : Duo) (n : Nat) : Prop :=
  ∃ ss, ss.length = n ∧ Cover b d ss
def model (b : Bool) (d : Duo) (ss : List Block) : Prop :=
  ∀ r ∈ layer b, direct d.1 r || direct d.2 r || ss.any (fun s => robust s r)
theorem iffModel (b : Bool) (d : Duo) (ss : List Block) : model b d ss ↔ Cover b d ss := by
  have eq (r) (hr : r ∈ layer b) :
      (dir d.1 r || dir d.2 r || ss.any (fun s => ord s r)) =
      (direct d.1 r || direct d.2 r || ss.any (fun s => robust s r)) := by
    rw [(agree b r hr d.1).2,(agree b r hr d.2).2]
    have ea : (fun s => ord s r) = (fun s => robust s r) :=
      funext fun s => (agree b r hr s).1
    rw [ea]
  exact ⟨fun h r hr => (eq r hr).trans (h r hr), fun h r hr => (eq r hr).symm.trans (h r hr)⟩

-- An oversized direct support can be reduced to any four of its points.
def trim (s : Block) : Block :=
  let t := ((List.range 8).filter (fun i => s.val.testBit i)).take 4
  if t.length < 2 then 3 else ⟨((t.map (fun i => 2^i)).sum)%256,by omega⟩
def small (s : Block) : Bool := 2 ≤ pop s.val && pop s.val ≤ 4
theorem sizeTrim : ∀ s, small (trim s) := by native_decide
theorem dominates : ∀ b, ∀ r ∈ layer b, ∀ s, dir s r → dir (trim s) r := by native_decide
theorem trimFit {b : Bool} {d : Duo} {n} (h : Fit b d n) :
    Fit b (trim d.1,trim d.2) n := by
  obtain ⟨ss,e,f⟩ := h
  refine ⟨ss,e,fun r hr => ?_⟩
  have t := f r hr
  simp only [Bool.or_eq_true] at t ⊢
  exact t.imp (Or.imp (dominates b r hr d.1) (dominates b r hr d.2)) id

-- A transposition is coded by 8*i+j. 64 interchanges the two classes.
def network : List Nat := [1,2,3,10,11,19,37,38,39,46,47,55]
def moves := 64 :: network
def sw (g x : Nat) : Nat :=
  if g == 64 then 16*(x%16)+x/16
  else
    let i := g/8
    let j := g%8
    if x.testBit i == x.testBit j then x else x ^^^ (2^i + 2^j)
def perm (g : Nat) (s : Block) : Block := ⟨sw g s.val % 256,by omega⟩
def act (g : Nat) (d : Duo) : Duo := (perm g d.1,perm g d.2)
def back (g : Nat) (r : Pat) : Pat := (sw g r.1,sw g r.2)
theorem closed : ∀ g ∈ moves, ∀ b, ∀ r ∈ layer b, back g r ∈ layer b := by native_decide
theorem preserve : ∀ g ∈ moves, ∀ b, ∀ r ∈ layer b, ∀ s : Block,
    ord (perm g s) r = ord s (back g r) ∧ dir (perm g s) r = dir s (back g r) := by
  native_decide

theorem actFit {b : Bool} {d : Duo} {n} (h : Fit b d n) (g : Nat) (hg : g ∈ moves) :
    Fit b (act g d) n := by
  obtain ⟨ss,e,f⟩ := h
  refine ⟨ss.map (perm g),by simp [e],fun r hr => ?_⟩
  have ea : (fun s => ord (perm g s) r) = (fun s => ord s (back g r)) :=
    funext fun s => (preserve g hg b r hr s).1
  simp only [act,List.any_map,Function.comp_def,ea,(preserve g hg b r hr d.1).2,
    (preserve g hg b r hr d.2).2]
  exact f (back g r) (closed g hg b r hr)
theorem revFit {b : Bool} {d : Duo} {n} (h : Fit b d n) : Fit b d.swap n := by
  obtain ⟨ss,e,f⟩ := h
  refine ⟨ss,e,fun r hr => ?_⟩
  simpa only [Prod.fst_swap,Prod.snd_swap,Bool.or_comm (dir d.1 r) (dir d.2 r)] using f r hr
def key (d : Duo) := d.1.val*256+d.2.val
def pick (a c : Duo) := if key a ≤ key c then a else c
theorem pickFit {b : Bool} {a c : Duo} {n} (h : Fit b a n) (f : Fit b c n) : Fit b (pick a c) n := by
  unfold pick
  split <;> assumption
def sweep (d : Duo) (gs : List Nat) : Duo :=
  gs.foldl (fun a g => pick a (act g a)) d
theorem sweepFit {b : Bool} {d : Duo} {n} (h : Fit b d n) (gs : List Nat)
    (ok : ∀ g ∈ gs, g ∈ moves) : Fit b (sweep d gs) n := by
  induction gs generalizing d with
  | nil => exact h
  | cons g l ih =>
    exact ih (pickFit h (actFit h g (ok g (by simp)))) (fun a ha => ok a (by simp [ha]))
def normal (d : Duo) : Duo :=
  let f := fun a => sweep a network
  pick (pick (f d) (f (act 64 d))) (pick (f d.swap) (f (act 64 d.swap)))
theorem normalFit {b : Bool} {d : Duo} {n} (h : Fit b d n) : Fit b (normal d) n := by
  have ok : ∀ g ∈ network, g ∈ moves := by intro g hg;exact List.mem_cons_of_mem _ hg
  have a : 64 ∈ moves := by decide
  exact pickFit (pickFit (sweepFit h _ ok) (sweepFit (actFit h _ a) _ ok))
    (pickFit (sweepFit (revFit h) _ ok) (sweepFit (actFit (revFit h) _ a) _ ok))
end Pair8
