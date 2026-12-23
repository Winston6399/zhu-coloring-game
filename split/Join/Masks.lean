import Join.Control
namespace Join.Control
def upd {k} (f : Fin k → Nat) (c : Fin k) (r : Nat) (y : Fin k) :=
  if y = c then f y ||| r else f y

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
      (l.map f).set i (f l[i] ||| r) := by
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

end Join.Control
