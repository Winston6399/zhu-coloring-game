import Std
namespace Wide.Control

structure S where
  h : Nat
  t : Nat
  g : Nat
  cs : List Nat
  deriving Repr, DecidableEq, Hashable, Inhabited
abbrev Act := Nat × Nat
def start (k : Nat) : S := ⟨1,0,0,List.replicate k 0⟩
def has (x m : Nat) : Bool := x &&& m != 0
def empty (s : S) (m : Nat) := s.cs.all fun x => has x m
def blocked (s : S) : Bool :=
  s.h > 0 && empty s 19

def code (s : S) (i : Nat) := s.cs[i]?.getD 0
def checkPlan (s : S) (v x y p : Nat) : Bool :=
  let n := s.cs.length
  let w := code s v
  (v < n && x < n && y < n && p < n) &&
  (has w 16 && has w 64 && v != x && v != y) &&
  (has (code s p) 72 && p != x && p != y && p != v) &&
  (List.range n).all (fun i => has (code s i) 12 || i == v || i == x || i == y || i == p)

def treeExit (s : S) : Bool :=
  let ids := List.range s.cs.length
  ids.any fun v => has (code s v) 16 && has (code s v) 64 &&
    ids.any fun p => ids.any fun x => ids.any fun y => checkPlan s v x y p

def exitOK (s : S) : Bool :=
  s.t < 7 && ((s.cs.filter (fun x => !has x 12)).length <= 1 || treeExit s)

def legal (bob : Bool) (s : S) (m : Act) : Bool :=
  let (r,i) := m
  let x := s.cs[i]?.getD 0
  i < s.cs.length && match r with
  | 1 => !bob && !has x 72
  | 2 => !bob && !has x 72
  | 4 => !bob && !has x 16
  | 8 => s.h > 0 && !has x 19
  | 16 => !has x 12 && (!bob || s.t < 7)
  | 32 => !has x 3 && (!bob || s.t < 7)
  | 0 => !bob
  | _ => false

def play (bob : Bool) (s : S) (m : Act) : S :=
  let (r,i) := m
  let x := s.cs[i]?.getD 0
  let keep := bob && r == 32 && s.t > 0 && s.t+s.g < 2 * max 1 s.t
  let inc := r == 0 || r == 16 || r == 32
  { h := s.h - (r == 8).toNat
    t := s.t + (inc && !keep).toNat, g := s.g + keep.toNat
    cs := if r == 0 then s.cs else
      (s.cs.set i (x ||| (if r == 32 then 64 else r))).mergeSort }

def choices (s : S) : List Act :=
  (0,0) :: ([1,2,4,8,16,32].flatMap fun r =>
    (List.range s.cs.length).map fun i => (r,i))

def replies (s : S) := ((choices s).filter (legal false s)).map (play false s)
def rank (s : S) := 20 + s.h - (s.t+s.g)
abbrev Book := Std.HashMap S Act
def parseLine (k : Nat) (line : String) : S × Act :=
  let xs := (line.trim.splitOn " ").map String.toNat!
  match xs with
  | _::_::_::h::t::g::rest =>
    (⟨h,t,g,rest.take k⟩,(rest[k]?.getD 0,rest[k+1]?.getD 0))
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
end Wide.Control

namespace Wide.Control

def upd {k} (f : Fin k → Nat) (c : Fin k) (r : Nat) (y : Fin k) :=
  if y = c then f y ||| (if r = 32 then 64 else r) else f y

theorem injIdx {α} {l : List α} (h : l.Nodup) {i j} (a : i < l.length) (b : j < l.length)
    (e : l[i] = l[j]) : i = j := by
  have h' := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with u|u|u
  · exact False.elim (h' i j a b u e)
  · exact u
  · exact False.elim (h' j i b a u e.symm)

theorem change_map {k} {l : List (Fin k)} (h : l.Nodup) (f : Fin k → Nat) (r i : Nat)
    (a : i < l.length) :
    l.map (upd f l[i] r) =
      (l.map f).set i (f l[i] ||| (if r = 32 then 64 else r)) := by
  apply List.ext_getElem
  · simp
  · intro j p q
    have b : j < l.length := by simpa using p
    rw [List.getElem_map,List.getElem_set,List.getElem_map]
    by_cases ij : i=j
    · subst j; simp [upd]
    · have ne : l[j] ≠ l[i] := fun e => ij (injIdx h a b e.symm)
      simp [upd,ij,ne]

theorem orZero (x y : Nat) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      have g := congrArg (fun z => Nat.testBit z i) h <;> simp at g ⊢ <;> grind
  · rintro ⟨rfl,rfl⟩; rfl
theorem has_or (x y m : Nat) : has (x ||| y) m = (has x m || has y m) := by
  apply Bool.eq_iff_iff.mpr
  simp [has,Nat.and_comm _ m,Nat.and_or_distrib_left,orZero]
  grind
theorem has_join (x a b : Nat) : has x (a ||| b) = (has x a || has x b) := by
  apply Bool.eq_iff_iff.mpr
  simp [has,Nat.and_or_distrib_left,orZero]
  grind

theorem has3 (x) : has x 3 = (has x 1 || has x 2) := has_join x 1 2
theorem has12 (x) : has x 12 = (has x 4 || has x 8) := has_join x 4 8
theorem has19 (x) : has x 19 = (has x 3 || has x 16) := has_join x 3 16
theorem has72 (x) : has x 72 = (has x 8 || has x 64) := has_join x 8 64

end Wide.Control

namespace Wide.Control
def data5 := include_str "../wide.txt"
theorem cert5 : verify 5 data5 = true := by native_decide
theorem control5 : ∀ s ∈ replies (start 5), Forces s := sound 5 _ cert5
#print axioms control5
end Wide.Control
