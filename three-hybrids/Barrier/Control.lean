import Barrier.Graph
namespace Zhu.Control
structure S where
  u : Nat
  a : Nat
  e : Nat
  d : Nat
  h : Nat
  t : Nat
  armed : Bool
  tagged : Bool
  cs : List Nat
  deriving Repr, DecidableEq, Hashable, Inhabited
abbrev Act := Nat × Nat
def start (k : Nat) (on : Bool) : S := ⟨4,1,1,2,1,0,on,false,List.replicate k 0⟩
def code (s : S) (i : Nat) := s.cs[i]?.getD 0
def empty (s : S) (m : Nat) := s.cs.all fun x => has x m
def blocked (s : S) : Bool :=
  (s.u > 0 && empty s 4568) || (s.d > 0 && empty s 33) || (s.h > 0 && empty s 39) ||
  (s.t < 7 && (s.cs.filter fun x => !has x 16408).length ≤ 1)
def finish (s : S) (m : Nat) : Bool :=
  match s.cs.filter (fun x => !has x m) with
  | [x] => !has x 24
  | _ => false
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs)::((picks xs).map fun p => (p.1,x::p.2))
def reach (s : S) (v : Nat) :=
  (List.finRange 3).any fun i => has v (bit i) &&
    (s.t < 4 || (s.t < 6 && (List.finRange 3).any fun j => span i j == 6 && has v (bit j)))
def pairT (s : S) (v : Nat) :=
  s.armed && s.t ≤ 4 + s.tagged.toNat && has v 16384 && !has v 4 && has v 32
def ending (s : S) (q : Nat × List Nat) :=
  (q.2.length == 1 && !has q.1 1) ||
  ((reach s q.1 || pairT s q.1) && (q.2.length == 2 || (has q.1 32 &&
    (picks q.2).any fun w => !has w.1 1 && w.2.length == 2 && (reach s q.1 || has w.1 20928))))
def exitOK (s : S) :=
  s.t < 8 && ((s.d > 0 && finish s 33) || (s.h > 0 && finish s 39) ||
    (picks (s.cs.filter (fun x => !has x 24))).any (ending s) ||
    (s.t < 7 && (picks (s.cs.filter (fun x => !has x 16408))).any fun w => w.2.length == 1 && !has w.1 1))
def mlist := [64,128,256]
def kinds := [0,1,2,4,8,16,64,128,256,9760,10784,11296,3616]
def cost (r : Nat) := (r == 0 || r == 4096 || r == 16384 || has r 32).toNat
def allow (s : S) (r : Nat) : Bool :=
  match r with
  | 1 => s.u > 0
  | 2 => s.a > 0
  | 4 => s.e > 0
  | 8 => s.d > 0
  | 16 => s.h > 0
  | _ => !mlist.contains r || !(s.cs.any fun x => has x r)
def aliceMask (r : Nat) := if has r 32 then 24 else avoid r
def legal (bob : Bool) (s : S) (m : Act) : Bool :=
  let (r,i) := m
  let x := code s i
  i < s.cs.length && allow s r &&
    (if bob then
      (r == 8 && !has x 33) || (r == 8224 && s.t < 8 && !has x 24) ||
      (r == 4096 && s.t < 8 && !has x 1) ||
      (r == 16384 && s.tagged && s.t < 4 && !has x 3 && !has x 8192) ||
      (mlist.contains r && !has x 7 && !has x (8*r))
    else !has x (aliceMask r) && (r != 3616 || s.armed) &&
      (!(r == 1 || r == 2) || !has x 16384))
def ink (bob : Bool) (r x : Nat) := if !bob && has r 32 && has x 32 then 11808 else r
def play (bob : Bool) (s : S) (m : Act) : S :=
  let (r,i) := m
  let x := code s i
  { u := s.u - (r == 1).toNat, a := s.a - (r == 2).toNat, e := s.e - (r == 4).toNat
    d := s.d - (r == 8).toNat, h := s.h - (r == 16).toNat
    t := s.t + cost r
    armed := s.armed
    tagged := s.tagged || (r == 3616 && !has x 32)
    cs := (s.cs.set i (x ||| ink bob r x)).mergeSort }
def choices (s : S) : List Act :=
  kinds.flatMap fun r => (List.range s.cs.length).map fun i => (r,i)
def replies (s : S) := ((choices s).filter (legal false s)).map (play false s)
def rank (s : S) := 20 + s.u+s.a+s.e+s.d+s.h - s.t -
  (mlist.filter fun r => s.cs.any fun x => has x r).length
abbrev Book := Std.HashMap S Act
def parseLine (k : Nat) (line : String) : S × Act :=
  let xs := (line.trim.splitOn " ").map String.toNat!
  match xs with
  | u::a::e::d::h::t::j::rest =>
    (⟨u,a,e,d,h,t,decide (j>0),j==2,rest.take k⟩,(rest[k]?.getD 0,rest[k+1]?.getD 0))
  | _ => (default, (0,0))
def parse (k : Nat) (txt : String) : List (S × Act) :=
  (txt.trim.splitOn "\n").map (parseLine k)
def ready (b : Book) (s : S) := b.contains s || blocked s || exitOK s
def closed (b : Book) (s : S) : Bool :=
  match b[s]? with
  | none => blocked s || exitOK s
  | some m =>
    let a := play true s m
    legal true s m && (blocked a || (a.t < 8 && (replies a).all (fun t => rank t < rank s && ready b t)))

-- The hashed dictionary is used only for lookup. The proof needs a check of
-- each possible lookup result, including any successor in the dictionary.
def verify (k : Nat) (on : Bool) (txt : String) :=
  let b := Std.HashMap.ofList (parse k txt)
  (replies (start k on)).all (ready b) && b.toList.all (fun p => closed b p.1)

inductive Forces : S → Prop
  | immediate {s} : blocked s || exitOK s → Forces s
  | kill {s m} : legal true s m → blocked (play true s m) = true → Forces s
  | step {s m} : legal true s m → (play true s m).t < 8 → (∀ t ∈ replies (play true s m), Forces t) → Forces s

theorem sound (k : Nat) (on : Bool) (txt : String) (hv : verify k on txt = true) :
    ∀ t ∈ replies (start k on), Forces t := by
  let b := Std.HashMap.ofList (parse k txt)
  change ((replies (start k on)).all (ready b) && b.toList.all (fun p => closed b p.1)) = true at hv
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hv
  suffices aux : ∀ n s, rank s < n → ready b s = true → Forces s from
    fun t ht => aux (rank t+1) t (by omega) (hv.1 t ht)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro s hn hs
    by_cases h : s ∈ b
    · have hm : (s,b[s]) ∈ b.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (Std.HashMap.getElem?_eq_some_getElem h)
      have e := hv.2 _ hm
      simp only [closed, Std.HashMap.getElem?_eq_some_getElem h, Bool.and_eq_true, Bool.or_eq_true,
        List.all_eq_true] at e
      rcases e.2 with z|z
      · exact .kill e.1 z
      · exact .step e.1 (of_decide_eq_true z.1) fun t ht => ih t (by have zl : rank t < rank s := of_decide_eq_true (z.2 t ht).1; omega) (z.2 t ht).2
    · apply Forces.immediate
      simpa [ready,h] using hs
end Zhu.Control
