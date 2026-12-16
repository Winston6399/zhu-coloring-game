import Lean.Tempo
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 7} {l : Fin 4} {i : Fin 6}

structure Setup (s : Board6) : Prop extends Base s where
  twoU : PairU s
  u0 : room s 1 = 0
  b0 : room s 8 = 0

theorem Setup.more (h : Setup s) (m : Move s t) : Setup t := by
  refine ⟨h.toBase.more m,pair_ext h.twoU (extends_move m),?_,?_⟩
  all_goals
    obtain ⟨x,c,act,rfl⟩ := m
    have := room_update s x c act.1 1
    have := room_update s x c act.1 8
    have := h.u0; have := h.b0; omega

structure Slots (s : Board6) : Prop extends Setup s where
  ca : left s ≤ room s 2
  cb : left s ≤ room s 4
  clean : ∀ d, Unused s d → ¬occurs s 16 d ∧ ¬occurs s 32 d

theorem zeroSlots (h : Setup s) (z : left s = 0) : Slots s :=
  ⟨h,by omega,by omega,fun d g => False.elim (by have := (left_pos (s:=s)).mpr ⟨d,g⟩;omega)⟩

theorem monotoneLeft (m : Move s t) : left t ≤ left s := by
  obtain ⟨x,c,leg,rfl⟩ := m
  have eq := update leg
  have le : (un (put s x c) c).toNat ≤ (un s c).toNat := by
    have g : un (put s x c) c = true → un s c = true := fun h => un_iff.mpr
      (unused_back (extends_move (show Move s (put s x c) from ⟨_,_,leg,rfl⟩)) (un_iff.mp h))
    cases a : un (put s x c) c
    · exact Nat.zero_le _
    rw [g a];exact Nat.le_refl _
  omega

theorem extension (h : Slots s) (act : Legal s x c)
    (ok : Unused (put s x c) c → kind x ≠ 16 ∧ kind x ≠ 32)
    (sa : left (put s x c) ≤ room (put s x c) 2)
    (sb : left (put s x c) ≤ room (put s x c) 4) : Slots (put s x c) := by
  have m : Move s (put s x c) := ⟨_,_,act,rfl⟩
  refine ⟨h.toSetup.more m,sa,sb,?_⟩
  intro d ud
  have := h.clean d (unused_back (extends_move m) ud)
  simp only [occ_put s x c act.1]
  by_cases e : c = d
  · subst d
    exact ⟨fun r => r.elim this.1 (fun z => (ok ud).1 z.1),
      fun r => r.elim this.2 (fun z => (ok ud).2 z.1)⟩
  exact ⟨fun r => r.elim this.1 (fun z => e z.2),fun r => r.elim this.2 (fun z => e z.2)⟩

end Zhu.Six
