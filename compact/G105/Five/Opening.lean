import Five.Graph
import Five.OpenCtl
namespace Zhu.Small
open Zhu.OpenCtl
structure Opening where
  u : Nat
  a : Nat
  e : Nat
  d : Nat
  h : Nat
  hy : Nat
  gate : Nat
  cs : List Nat
  deriving Repr
def first : Opening := ⟨3,1,1,2,1,1,1,[1,0,0,0,0]⟩
def vacant (s : Opening) (r : Nat) : Bool :=
  match r with
  | 1 => s.u > 0
  | 2 => s.a > 0
  | 4 => s.e > 0
  | 8 => s.d > 0
  | 16 => s.h > 0

  | _ => (r != 1024 || s.hy > 0) && (r != 2048 || s.gate > 0)
def advance (s : Opening) (r i : Nat) : Opening :=
  ⟨s.u-(r==1).toNat,s.a-(r==2).toNat,s.e-(r==4).toNat,s.d-(r==8).toNat,s.h-(r==16).toNat,
    s.hy-(r==1024).toNat,s.gate-(r==2048).toNat,s.cs.set i (s.cs[i]?.getD 0 ||| r)⟩
def nexts (s : Opening) (rs : List Nat) : List Opening :=
  rs.flatMap fun r =>
    if vacant s r then
      ((List.range 5).filter fun i => !has (s.cs[i]?.getD 0) (mask r)).map (advance s r)
    else []
def mark (x : Nat) := if has x 543 then 512 else x &&& 10239
def view (s : Opening) : Opening := {s with gate := 1, cs := s.cs.map mark}
def clean (s : Opening) := s.cs.all (fun x => !has x 32)
def done (s : Opening) := s.cs.all (· == 512)
def assign (s : Opening) : List Opening :=
  [8,2,4].flatMap fun r =>
    if vacant s r then
      ((List.range 5).filter fun i => s.cs[i]?.getD 0 != 512 &&
        !has (s.cs[i]?.getD 0) (mask r)).map (advance s r)
    else []
def defend : Nat → Opening → Bool
  | 0,s => done s
  | n+1,s => done s || (clean s && (nexts s types).all fun q =>
      done (view q) || (assign (view q)).any fun t => defend n (view t))
def protect (s : Opening) := s.cs.countP (has · 1)
def two (s : Opening) : Bool :=
  s.h == 0 && protect s == 2 && s.cs.all (fun x => !(has x 1 && has x 32)) &&
    defend 2 (view s)
def three (s : Opening) : Bool := protect s >= 3 && s.h == 0
def dormant (s : Opening) := s.gate == 0 || s.cs.countP (fun x => !has x 4096) ≥ 3
def goal (s : Opening) := (three s || two s) && dormant s
def simple (s : Opening) := three s && (s.gate == 0 || s.cs.any (fun x => !has x 12288))
def controls := [1,16,8,2,4]
def active := [1,16,2048,8,2,4]
inductive Defence : Bool → Opening → Prop
  | done {s} : goal s → Defence false s
  | pair {s} : (nexts s controls).isEmpty = false →
    (∀ t ∈ nexts s types, Defence true t) → Defence false s
  | already {t} : simple t → Defence true t
  | reply {t q} : q ∈ nexts t active → Defence false q → Defence true t

def verify : Nat → Opening → Bool
  | 0,s => goal s
  | n+1,s => goal s || (!(nexts s controls).isEmpty && (nexts s types).all fun t =>
        simple t || (nexts t active).any (verify n))

theorem checked (n : Nat) (s : Opening) (h : verify n s = true) : Defence false s := by
  induction n generalizing s with
  | zero => exact .done h
  | succ n ih =>
    simp only [verify, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.not_eq_true'] at h
    rcases h with a|⟨a,b⟩
    · exact .done a
    · apply Defence.pair a
      intro t ht
      rcases b t ht with ht3 | ⟨q,hq,hv⟩
      · exact .already ht3
      exact .reply hq (ih q hv)
end Zhu.Small
