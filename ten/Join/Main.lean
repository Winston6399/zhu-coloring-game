import Join.GameWin

/- Same proof for each fixed graph. In this definition both players must
   stop at a blocked position, even if a legal move elsewhere exists. -/
namespace Join.Audit
variable {k : Nat} {s : Board k} {b : Bool}

inductive Immediate : Bool → Board k → Prop
  | finish {turn u} : Full u → Immediate turn u
  | alice {u v} : ¬Blocked u → Move u v → Immediate true v → Immediate false u
  | bob {u} : ¬Blocked u → (∃ v, Move u v) →
      (∀ v, Move u v → Immediate false v) → Immediate true u

theorem no_block (p : Proper s) (w : Wins b s) : ¬Blocked s := by
  rintro ⟨x,z,h⟩
  exact noColour p x h z b w

theorem standard (p : Proper s) : Immediate b s ↔ Wins b s := by
  constructor
  · intro w
    clear p
    induction w with
    | finish f => exact .finish f
    | alice _ m _ ih => exact .alice m ih
    | bob _ m _ ih => exact .bob m ih
  intro w
  induction w with
  | finish f => exact .finish f
  | alice m h ih => exact .alice (no_block p (.alice m h)) m (ih (proper_move p m))
  | bob m h ih =>
    exact .bob (no_block p (.bob m h)) m (fun v a => ih v a (proper_move p a))

theorem exclusive (h : BobWins b s) : ¬Immediate b s := by
  induction h with
  | blocked g =>
    intro w
    cases w with
    | finish f => obtain ⟨x,z,_⟩ := g; exact f x z
    | alice n _ _ => exact n g
    | bob n _ _ => exact n g
  | bob _ m _ ih =>
    intro w
    cases w with
    | finish f => obtain ⟨x,_,a,_⟩ := m; exact f x a.1
    | bob _ _ r => exact ih (r _ m)
  | alice _ ex _ ih =>
    intro w
    cases w with
    | finish f => obtain ⟨_,x,_,a,_⟩ := ex; exact f x a.1
    | alice _ m r => exact ih _ m r

theorem complement (p : Proper s) : BobWins b s ↔ ¬Immediate b s :=
  ⟨exclusive, fun n => determinacy (fun w => n ((standard p).mpr w))⟩

def A (n : Nat) := @Immediate n false (fun _ => none)
theorem same (n : Nat) : A n ↔ Alice n :=
  standard (by simp [Proper])
theorem other (n : Nat) : Bob n ↔ ¬A n :=
  complement (by simp [Proper])

def Least (n : Nat) := A n ∧ ∀ j, j < n → ¬A j
def OneStep := ∀ j, 0 < j → A j → A (j+1)
def AboveMinimum := ∀ i j, Least i → i < j → A j

theorem refute {n m : Nat} (positive : 0 < n) (a : A n) (b : Bob (n+1))
    (least : Least m) : ¬OneStep ∧ ¬AboveMinimum := by
  have le : m ≤ n := Nat.le_of_not_gt (fun g => least.2 n g a)
  have no := (other _).mp b
  exact ⟨fun h => no (h n positive a),fun h => no (h m (n+1) least (by omega))⟩

#print axioms standard
#print axioms complement
end Join.Audit

namespace Join
open Audit

theorem exactFive :
    (∀ x y, adj x y = adj y x) ∧ (∀ x, adj x x = false) ∧
    (∀ x, Path x 0) ∧ (edges = fileEdges ∧ edges.length = 1374) ∧
    (∃ f, proper 5 f) ∧ (∀ k, k < 5 → ∀ f, ¬proper k f) ∧
    (∀ k, k < 5 → Bob k) ∧ Least 5 ∧ A 5 ∧ Bob 6 ∧ ¬A 6 ∧
    ¬OneStep ∧ ¬AboveMinimum := by
  have a := (Audit.same 5).mpr five
  have b := determinacy Control.sixLoss
  have l : Least 5 := ⟨a,fun j h => fun w => small j h ((Audit.same j).mp w)⟩
  exact ⟨symmetric,loopless,connected,edge_check,⟨col,upper⟩,lower,
    fun j h => determinacy (small j h),l,a,b,(other 6).mp b,refute (by decide) a b l⟩

#print axioms exactFive
end Join
