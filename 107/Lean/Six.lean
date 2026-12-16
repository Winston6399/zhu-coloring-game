import Std
namespace Zhu.Six
-- Seven types U,A,B,b,cycle,satellite,internal (including e).
-- One seven-bit mask per colour. All four control counts are blanks.
structure Opening where
  u : Nat
  a : Nat
  d : Nat
  h : Nat
  cs : List Nat
  deriving Repr

def first : Opening := ⟨3,3,3,1,[1,0,0,0,0,0]⟩
def has (x m : Nat) := x &&& m != 0
def vacant (s : Opening) (r : Nat) : Bool :=
  match r with
  | 1 => s.u > 0
  | 2 => s.a > 0
  | 4 => s.d > 0
  | 8 => s.h > 0
  | _ => true

def forbid (r : Nat) :=
  match r with
  | 1 => 108
  | 2 => 40
  | 4 => 17
  | 8 => 19
  | 16 => 12
  | 32 => 3
  | _ => 1

def types : List Nat := [1,2,4,8,16,32,64]
def advance (s : Opening) (r i : Nat) : Opening :=
  ⟨s.u-(r==1).toNat,s.a-(r==2).toNat,s.d-(r==4).toNat,s.h-(r==8).toNat,
    s.cs.set i (s.cs[i]?.getD 0 ||| r)⟩
def nexts (s : Opening) (rs : List Nat) : List Opening :=
  rs.flatMap fun r =>
    if vacant s r then
      ((List.range 6).filter fun i => !has (s.cs[i]?.getD 0) (forbid r)).map (advance s r)
    else []

def protect (s : Opening) := s.cs.countP (has · 1)
def two (s : Opening) : Bool :=
  s.u == 0 && s.h == 0 && protect s == 2 && s.cs.all (fun x => x == 0 || x == 1 || x == 8) &&
    s.cs.countP (has · 8) == 1 && s.cs.countP (· == 0) == 3
def three (s : Opening) : Bool := protect s >= 3 && s.h == 0
-- A globally fresh colour suffices throughout the opening. Once there are
-- three protected colours, only b and vertices dominated by it need checking.
def safe (s : Opening) : Bool :=
  s.cs.contains 0 || (protect s >= 3 && (s.h == 0 || s.cs.any (fun x => !has x 19)))
def goal (s : Opening) := two s || three s

inductive Defence : Bool → Opening → Prop
  | done {s} : goal s → Defence false s
  | pair {s} : s.u + s.a > 0 → safe s → (∀ t ∈ nexts s types, safe t = true) →
    (∀ t ∈ nexts s types, Defence true t) → Defence false s
  | already {t} : three t → Defence true t
  | reply {t q} : q ∈ nexts t [1,8] → Defence false q → Defence true t

def verify : Nat → Opening → Bool
  | 0,s => goal s
  | n+1,s => goal s || ((s.u + s.a > 0 && safe s) && (nexts s types).all fun t =>
        safe t && (three t || (nexts t [1,8]).any (verify n)))

theorem checked (n : Nat) (s : Opening) (h : verify n s = true) : Defence false s := by
  induction n generalizing s with
  | zero => exact .done h
  | succ n ih =>
    simp only [verify, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    rcases h with a|⟨a,b⟩
    · exact .done a
    · apply Defence.pair (of_decide_eq_true a.1) a.2 (fun t ht => (b t ht).1)
      intro t ht
      rcases (b t ht).2 with ht3 | ⟨q,hq,hv⟩
      · exact .already ht3
      exact .reply hq (ih q hv)

theorem entry : Defence false first := checked 3 first (by native_decide)

end Zhu.Six
