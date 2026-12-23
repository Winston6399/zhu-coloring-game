import Std
namespace Zhu.Control

structure S where
  u : Nat
  a : Nat
  d : Nat
  h : Nat
  t : Nat
  g : Nat
  w : Nat
  cs : List Nat
  deriving Repr, DecidableEq, Hashable, Inhabited
abbrev Act := Nat × Nat
def start (k : Nat) : S := ⟨4,3,3,1,0,0,0,List.replicate k 0⟩
def has (x m : Nat) : Bool := x &&& m != 0
def empty (s : S) (m : Nat) := s.cs.all fun x => has x m
def blocked (s : S) : Bool :=
  (s.u > 0 && empty s 76) || (s.d > 0 && empty s 17) || (s.h > 0 && empty s 19)

def finish (s : S) (m : Nat) : Bool :=
  match s.cs.filter (fun x => !has x m) with
  | [x] => !has x 12
  | _ => false

def code (s : S) (i : Nat) := s.cs[i]?.getD 0
def keep (s : S) (i : Nat) : Bool :=
  !has (code s i) 12 && (s.d == 0 || has (code s i) 17)
def removable (s : S) (i : Nat) : Bool :=
  !has (code s i) 1 && (s.u == 0 || has (code s i) 76)
def checkPlan (s : S) (v x y p q : Nat) : Bool :=
  let n := s.cs.length
  let w := code s v
  (v < n && x < n && y < n && p < n && q < n) &&
  (s.h == 0 && v != x && v != y && !has w 3) &&
  (q == v || (has (code s q) 256 && s.g != 0 && s.t - s.w ≤ (if s.g == 1 then 4 else 3))) &&
  (keep s v && !has (code s x) 12 && !has (code s y) 12) &&
  (removable s p && p != x && p != y && p != v && p != q) &&
  (q != x && q != y && !has (code s q) 12 && !has (code s q) 3 &&
    (q == v || (s.u == 0 && s.a == 0) || has (code s q) 64)) &&
  (List.range n).all (fun i => has (code s i) 12 || i == v || i == x || i == y || i == p || i == q)

def treeExit (s : S) : Bool :=
  let ids := List.range s.cs.length
  let pool := ids.filter fun i => !has (code s i) 12
  let filler := (ids.find? (fun i => has (code s i) 8)).getD 0
  pool.any fun v =>
    pool.any fun q =>
    let choices := pool.filter (fun i => i != v && i != q)
    let cs := (choices.filter fun i => !removable s i) ++ (choices.filter (removable s))
    let x := cs.headD 0
    let y := cs[1]?.getD x
    let drops := ids.filter (fun i => !has (code s i) 12 && i != v && i != q && i != x && i != y)
    checkPlan s v x y (drops.headD filler) q

def exitOK (s : S) : Bool :=
  s.t < 7 && ((s.cs.filter (fun x => !has x 12)).length <= 1 ||
    (s.d > 0 && finish s 17) || (s.h > 0 && finish s 19) || treeExit s)

def legal (bob : Bool) (s : S) (m : Act) : Bool :=
  let (r,i) := m
  let x := s.cs[i]?.getD 0
  i < s.cs.length && match r with
  | 1 => s.u > 0 && !has x 76 && (!bob || has x 1)
  | 2 => s.a > 0 && !has x 72
  | 4 => s.d > 0 && !has x 17
  | 8 => s.h > 0 && !has x 19
  | 16 => !has x 12 && (!bob || s.t < 7)
  | 32 => !has x 3 && (if bob then s.t < 6 else true)
  | 128 => bob && !has x 3 && s.g == 0 && s.w < 3 && (!has x 16 || (!has x 128 && s.w == 0))
  | 0 => !bob
  | _ => false

def addTag (r x : Nat) := if r = 128 then 320 else if r = 32 then 64 else if r = 16 ∧ has x 16 then 144 else r

def play (_bob : Bool) (s : S) (m : Act) (cross : Nat := 0) : S :=
  let (r,i) := m
  let x := s.cs[i]?.getD 0
  let flag := if s.w == 0 && s.t > 0 then 1 else 2
  let inc := r == 0 || r == 16 || r == 32
  { u := s.u - (r == 1).toNat, a := s.a - (r == 2).toNat
    d := s.d - (r == 4).toNat, h := s.h - (r == 8).toNat
    w := if cross == 2 then s.w+1 else s.w
    t := s.t + inc.toNat, g := if r == 128 then flag else s.g
    cs := if r == 0 then s.cs else
      (s.cs.set i (x ||| addTag r x)).mergeSort }

def choices (s : S) : List Act :=
  (0,0) :: ([1,2,4,8,16,32].flatMap fun r =>
    (List.range s.cs.length).map fun i => (r,i))

def replies (s : S) :=
  let ms := (choices s).filter (legal false s)
  let extra := ms.filter (fun m => m.1 == 32)
  (ms.map (fun m => play false s m)) ++
    (if s.w + (s.g != 0).toNat < 3 then extra.map (fun m => play false s m 2) else [])
def rank (s : S) := 20 + s.u+s.a+s.d+s.h - (s.t+s.g)
abbrev Book := Std.HashMap S Act
def parseLine (k : Nat) (line : String) : S × Act :=
  let xs := (line.trim.splitOn " ").map String.toNat!
  match xs with
  | u::a::d::h::t::g::w::rest =>
    (⟨u,a,d,h,t,g,w,rest.take k⟩,(rest[k]?.getD 0,rest[k+1]?.getD 0))
  | _ => (default, (0,0))
def parse (k : Nat) (txt : String) : List (S × Act) :=
  (txt.trim.splitOn "\n").map (parseLine k)
def ready (b : Book) (s : S) := b.contains s || blocked s || exitOK s
def closed (b : Book) (s : S) : Bool :=
  match b[s]? with
  | none => blocked s || exitOK s
  | some m =>
    let a := play true s m
    legal true s m && (blocked a || (a.t < 7 && (replies a).all (fun t => rank t < rank s && ready b t)))

-- The hashed dictionary is used only for lookup. The proof needs a check of
-- each possible lookup result, including any successor in the dictionary.
def verify (k : Nat) (txt : String) :=
  let b := Std.HashMap.ofList (parse k txt)
  (replies (start k)).all (ready b) && b.toList.all (fun p => closed b p.1)

inductive Forces : S → Prop
  | immediate {s} : blocked s || exitOK s → Forces s
  | kill {s m} : legal true s m → blocked (play true s m) = true → Forces s
  | step {s m} : legal true s m → (play true s m).t < 7 → (∀ t ∈ replies (play true s m), Forces t) → Forces s

theorem sound (k : Nat) (txt : String) (hv : verify k txt = true) :
    ∀ t ∈ replies (start k), Forces t := by
  let b := Std.HashMap.ofList (parse k txt)
  change ((replies (start k)).all (ready b) && b.toList.all (fun p => closed b p.1)) = true at hv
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
