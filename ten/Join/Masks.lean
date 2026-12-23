import Join.Control
namespace Join.Control
def upd {k} (f : Fin k → Nat) (c : Fin k) (r : Nat) (y : Fin k) :=
  if y = c then bump (f y) r else f y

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
      (l.map f).set i (bump (f l[i]) r) := by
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
  simp [has,Nat.and_comm _ (m &&& 767),Nat.and_or_distrib_left,orZero]
  grind
theorem has_join (x a b : Nat) : has x (a ||| b) = (has x a || has x b) := by
  unfold has
  rw [Nat.and_comm (a ||| b),Nat.and_or_distrib_left,Nat.and_or_distrib_left,
      Nat.and_comm 767 a,Nat.and_comm 767 b]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,Bool.or_eq_true];grind
@[simp] theorem bump_zero (x : Nat) : bump x 0 = x := by simp [bump]
theorem has_bump (x r m : Nat) : has (bump x r) m = (has x m || has r m) := by
  have hide (a) : has (a &&& 767) m = has a m := by
    unfold has
    rw [Nat.and_assoc,Nat.and_comm 767 (m &&& 767),Nat.and_assoc m,Nat.and_self]
  have skip : has 256 m = false := by
    unfold has
    rw [Nat.and_comm m,← Nat.and_assoc]
    change (0 &&& m != 0) = false
    simp
  unfold bump
  split
  · next eq => simp [eq,has]
  dsimp only
  split
  · rw [hide,has_or]
  split <;> simp only [has_or,skip,Bool.or_false]
theorem old_single {x r : Nat} (n : has (bump x r) 31 = false) (q : multi (bump x r) = false) :
    has x 31 = false ∧ multi x = false ∧ (r = 32 → has x 32 = false) := by
  rw [has_bump,Bool.or_eq_false_iff] at n
  have law : has (x ||| r) 31 = false := by simp [has_or,n]
  have mr (a b : Nat) : multi (a ||| b) = (multi a || multi b) := by
    apply Bool.eq_iff_iff.mpr
    simp [multi,Nat.and_comm _ 256,Nat.and_or_distrib_left,orZero]
    grind
  by_cases eq : r = 0
  · simp [eq] at q;exact ⟨n.1,q,by omega⟩
  simp only [bump,eq,if_false,law,Bool.false_eq_true] at q
  split at q
  · simp [mr,show multi 256 = true by decide] at q
  next h =>
    rw [mr,Bool.or_eq_false_iff] at q
    exact ⟨n.1,q.1,fun a => Bool.eq_false_iff.mpr fun b => h (by simp [a,b])⟩

end Join.Control
