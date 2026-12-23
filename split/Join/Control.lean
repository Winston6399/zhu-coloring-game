import Std
namespace Join.Control
structure S where
  u : Nat
  a : Nat
  e : Nat
  d : Nat
  h : Nat
  w : Nat
  t : Nat
  o : Nat
  cs : List Nat
  deriving Repr, DecidableEq, Hashable, Inhabited
abbrev Act := Nat × Nat
def start (k : Nat) : S := ⟨4,1,1,2,1,4,0,0,List.replicate k 0⟩
def has (x m : Nat) : Bool := x &&& m != 0
def empty (s : S) (m : Nat) := s.cs.all fun x => has x m
def blocked (s : S) : Bool :=
  (s.u > 0 && empty s 216) || (s.d > 0 && empty s 33) || (s.h > 0 && empty s 39)
def finish (s : S) (m : Nat) : Bool :=
  match s.cs.filter (fun x => !has x m) with
  | [x] => !has x 24
  | _ => false
def code (s : S) (i : Nat) := s.cs[i]?.getD 0
def keep (s : S) (i : Nat) : Bool :=
  let w := code s i
  !has w 31 && (s.d == 0 || has w 32) && (s.e == 0 || has w 128)
def removable (s : S) (i : Nat) : Bool :=
  !has (code s i) 1 && (s.u == 0 || has (code s i) 216)
def checkPlan (s : S) (v x y p q : Nat) : Bool :=
  let n := s.cs.length
  (v < n && x < n && y < n && p < n && q < n) &&
  (s.h == 0 && v != x && v != y && q != x && q != y) &&
  (keep s v && keep s q && (q == v || s.u == 0 || has (code s q) 192)) &&
  (removable s p && p != x && p != y && p != v && p != q) &&
  (List.range n).all (fun i => has (code s i) 24 || i == v || i == x || i == y || i == p || i == q)

def treeExit (s : S) : Bool :=
  let ids := List.range s.cs.length
  let pool := ids.filter (keep s)
  pool.any fun v =>
    let q := v

    (ids.filter (removable s)).any fun p =>
      let rest := ids.filter fun i => i != p && i != v && i != q && !has (code s i) 24
      let fallback := (ids.find? (fun i => i != p && i != v && i != q)).getD 0
      let x := rest.headD fallback
      checkPlan s v x (rest[1]?.getD x) p q

def checkEdge (s : S) (v p x : Nat) :=
  let n := s.cs.length
  (v < n && p < n && x < n) &&
  (s.u == 0 && !has (code s v) 5 && !has (code s p) 1) &&
  (List.range n).all (fun i => has (code s i) 24 || i == v || i == p || i == x)
def edgeExit (s : S) :=
  s.u == 0 && (s.cs.filter (fun w => !has w 24)).length <= 3 &&
  let ids := List.range s.cs.length
  ids.any fun v => ids.any fun p =>
    let x := (ids.find? fun i => !has (code s i) 24 && i != v && i != p).getD 0
    checkEdge s v p x
def checkSplit (s : S) (v w p x : Nat) :=
  let n := s.cs.length
  (v < n && w < n && p < n && x < n) &&
  (s.u == 0 && !has (code s v) 3 && !has (code s w) 1 && !has (code s p) 1 && w != p) &&
  (List.range n).all (fun i => has (code s i) 24 || i == v || i == w || i == p || i == x)

def splitExit (s : S) :=
  s.u == 0 &&
  let ids := List.range s.cs.length
  let opts := ids.filter (fun i => !has (code s i) 25)
  let v := (opts.find? (fun i => !has (code s i) 2)).getD 0
  let rest := opts.filter (· != v)
  let x := (ids.find? (fun i => has (code s i) 1)).getD 0
  checkSplit s v (rest.headD 0) (rest[1]?.getD 0) x

def exitOK (s : S) : Bool :=
  s.t < 7 && ((s.cs.filter (fun x => !has x 24)).length <= 1 ||
    (s.d > 0 && finish s 33) || (s.h > 0 && finish s 39) || ((s.t < 6 || s.o == 1) && (treeExit s || splitExit s)) || edgeExit s)

def ex (r : Nat) : Nat :=
  match r with
  | 1 => 216
  | 2 => 80
  | 4 => 144
  | 8 => 33
  | 16 => 39
  | 32 => 24
  | 64 => 3
  | 128 => 5
  | 512 => 512
  | _ => 0
def allow (s : S) (r : Nat) : Bool :=
  match r with
  | 1 => s.u > 0
  | 2 => s.a > 0
  | 4 => s.e > 0
  | 8 => s.d > 0
  | 16 => s.h > 0
  | 512 => s.w > 0
  | _ => true
def kinds := [1,2,4,8,16,32,64,128]
def legal (bob : Bool) (s : S) (m : Act) : Bool :=
  let (r,i) := m
  let x := code s i
  i < s.cs.length && allow s r && !has x (ex r) &&
    (if bob then kinds.contains r && (r != 1 || (has x 1 && !has x 512)) && (r ≤ 16 || s.t < 6) else true)
def play (bob : Bool) (s : S) (m : Act) : S :=
  let (r,i) := m
  let x := code s i
  { u := s.u - (r == 1).toNat, a := s.a - (r == 2).toNat, e := s.e - (r == 4).toNat
    d := s.d - (r == 8).toNat, h := s.h - (r == 16).toNat
    w := s.w - (r == 512).toNat
    t := s.t + (r == 0 || (r > 16 && r != 512)).toNat
    o := if bob && r == 128 then 1 else s.o
    cs := if r == 0 then s.cs else (s.cs.set i (x ||| r)).mergeSort }
def choices (s : S) : List Act :=
  (0,0) :: ((512 :: kinds).flatMap fun r => (List.range s.cs.length).map fun i => (r,i))
def replies (s : S) := ((choices s).filter (legal false s)).map (play false s)
def rank (s : S) := 20 + s.u+s.a+s.e+s.d+s.h+s.w - s.t
abbrev Book := Std.HashMap S Act
def parseLine (k : Nat) (line : String) : S × Act :=
  let xs := (line.trim.splitOn " ").map String.toNat!
  match xs with
  | u::a::e::d::h::t::o::w::rest =>
    (⟨u,a,e,d,h,w,t,o,rest.take k⟩,(rest[k]?.getD 0,rest[k+1]?.getD 0))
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
end Join.Control
