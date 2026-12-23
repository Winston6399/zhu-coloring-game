import Lean.Supply
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 9} {l : Fin 1} {i : Fin 6}

theorem unchanged (act : Legal s x c) {j : Nat} (ne : kind x ≠ j) :
    room (put s x c) j = room s j := by
  have h := room_update s x c act.1 j
  rw [beq_eq_false_iff_ne.mpr ne,Bool.toNat_false,Nat.add_zero] at h
  exact h
theorem lowerRoom (act : Legal s x c) (j : Nat) : room s j ≤ room (put s x c) j + 1 := by
  exact Nat.le_trans (Nat.le_of_eq (room_update s x c act.1 j).symm) (Nat.add_le_add_left (Bool.toNat_le _) _)

theorem quiet (h : Slots s) (act : Legal s x c) (a : kind x ≠ 2) (b : kind x ≠ 4)
    (ok : Unused (put s x c) c → kind x ≠ 16 ∧ kind x ≠ 32) : Slots (put s x c) := by
  have le := monotoneLeft (show Move s (put s x c) from ⟨_,_,act,rfl⟩)
  exact extension h act ok (Nat.le_trans le (Nat.le_trans h.ca (Nat.le_of_eq (unchanged act a).symm)))
    (Nat.le_trans le (Nat.le_trans h.cb (Nat.le_of_eq (unchanged act b).symm)))

theorem fits {y d} (act : Legal s x c) (lg : Legal (put s x c) y d)
    (g : left (put (put s x c) y d) + 1 = left (put s x c)) {j}
    (b : left s ≤ room s j) (diff : kind x ≠ j ∨ kind y ≠ j) :
    left (put (put s x c) y d) ≤ room (put (put s x c) y d) j := by
  have le := monotoneLeft (show Move s (put s x c) from ⟨_,_,act,rfl⟩)
  apply Nat.le_of_succ_le_succ
  apply Nat.le_trans (Nat.le_of_eq g)
  apply Nat.le_trans le
  apply Nat.le_trans b
  rcases diff with a|a
  · exact Nat.le_trans (Nat.le_of_eq (unchanged act a).symm) (lowerRoom lg j)
  exact Nat.le_trans (lowerRoom act j) (Nat.succ_le_succ (Nat.le_of_eq (unchanged lg a).symm))
theorem chooseSlot (h : Slots s) (act : Legal s x c) (pos : 0 < left (put s x c)) :
    ∃ y d, Legal (put s x c) y d ∧ (kind y = 2 ∨ kind y = 4) ∧
      Slots (put (put s x c) y d) := by
  let t := put s x c
  have mv : Move s t := ⟨_,_,act,rfl⟩
  have e := extends_move mv
  have pt := h.toSetup.more mv
  have le : left t ≤ left s := monotoneLeft mv
  have ca := h.ca;have cb := h.cb

  change 0 < left t at pos
  obtain ⟨d,ud,cond⟩ : ∃ d, Unused t d ∧ (Unused t c → d = c) := by
    by_cases u : Unused t c
    · exact ⟨c,u,fun _ => rfl⟩
    obtain ⟨d,g⟩ := left_pos.mp pos
    exact ⟨d,g,fun z => False.elim (u z)⟩
  have old := h.clean d (unused_back e ud)
  obtain ⟨y,a,b⟩ : ∃ y, (kind y = 2 ∧ kind x ≠ 2 ∧ kind x ≠ 32 ∨
      kind y = 4 ∧ kind x ≠ 4 ∧ kind x ≠ 16) ∧ t y = none := by
    by_cases j : kind x = 2 ∨ kind x = 32
    · have n : kind x ≠ 4 := by omega
      have eq := unchanged act n
      obtain ⟨y,r,b⟩ := (room_pos t 4).mp (Nat.lt_of_lt_of_le pos (Nat.le_trans le (Nat.le_trans cb (Nat.le_of_eq eq.symm))))
      exact ⟨y,.inr ⟨r,n,by omega⟩,b⟩
    have n : kind x ≠ 2 := by omega
    have eq := unchanged act n
    obtain ⟨y,r,b⟩ := (room_pos t 2).mp (Nat.lt_of_lt_of_le pos (Nat.le_trans le (Nat.le_trans ca (Nat.le_of_eq eq.symm))))
    exact ⟨y,.inl ⟨r,n,by omega⟩,b⟩
  have r : kind y = 2 ∨ kind y = 4 := by omega
  have leg : Legal t y d := by
    refine (CT (by omega) d).mpr ⟨b,?_⟩
    intro j adj
    rcases a with ⟨z,_,n⟩|⟨z,_,n⟩
    · simp [z,access] at adj
      rcases adj with rfl|rfl
      · exact ud.2.1
      · simpa [t,occ_put s x c act.1,n] using old.2
    · simp [z,access] at adj
      rcases adj with rfl|rfl
      · exact ud.1
      · simpa [t,occ_put s x c act.1,n] using old.1
  have g := drops leg r ud
  have m : Move t (put t y d) := ⟨_,_,leg,rfl⟩
  refine ⟨y,d,leg,r,show Slots (put t y d) from ⟨pt.more m,?_,?_,?_⟩⟩
  · exact fits act leg g ca (by omega)
  · exact fits act leg g cb (by omega)
  intro f uf
  have u := unused_back (extends_move m) uf
  have n := h.clean f (unused_back e u)
  have ne : c ≠ f := by
    intro eq;subst f;have de := cond u;subst d
    rcases r with r|r
    · exact uf.2.2.1 ⟨_,r,by simp [put]⟩
    exact uf.2.2.2 ⟨_,r,by simp [put]⟩
  simp [occ_put t y d leg.1,show kind y ≠ 16 by omega,show kind y ≠ 32 by omega]
  simp [t,occ_put s x c act.1,ne,n.1,n.2]
end Zhu.Six
