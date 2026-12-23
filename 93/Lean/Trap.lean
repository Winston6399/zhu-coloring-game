import Lean.Game

namespace Zhu
open Cycle
variable {k m : Nat}
def admitted (m : Nat) (i : Fin 6) (c : Fin 7) : Prop :=
  c ≠ 0 ∧ (c.val < 3 ∨ (i = 0 ∧ c.val ≤ m))

structure Trap (s : Board k) (m : Nat) where
  v : Fin 6 → V
  c : Fin 7 → Fin k
  vi : ∀ i j, v i = v j → i = j
  ci : ∀ x y, x ≠ 0 → y ≠ 0 → x.val ≤ m → y.val ≤ m → c x = c y → x = y
  ring : ∀ i j, adj (v i) (v j) = true ↔ j = Cycle.next i ∨ j = prev i
  blank : ∀ i, s (v i) = none
  large : 3 ≤ m
  allowed : ∀ t, Ext s t → Proper t → Full t → ∀ i x, admitted m i x → x.val ≤ 3 →
    ∀ y, adj (v i) y = true → (∀ j, v j ≠ y) → t y ≠ some (c x)
  limited : ∀ i d, Legal s (v i) d → ∃ x, admitted m i x ∧ c x = d

namespace Trap
variable {s t : Board k} (T : Trap s m)
def Match (r : Ring) (t : Board k) : Prop :=
  Ext s t ∧ Proper t ∧ ∀ i, (r i = 0 → t (T.v i) = none) ∧
    (r i ≠ 0 → (r i).val ≤ m ∧ t (T.v i) = some (T.c (r i)))

theorem available {r b} (h : T.Match r t) (w : Wins b t) (i : Fin 6) (d : Fin k) :
    (Legal t (T.v i) d → ∃ x, Cycle.legal m r i x = true ∧ T.c x = d) ∧
    ((∃ x, Cycle.legal m r i x = true ∧ x.val ≤ 3 ∧ T.c x = d) → Legal t (T.v i) d) := by
  constructor
  · rintro ⟨z,l⟩
    obtain ⟨x,⟨nz,ax⟩,rfl⟩ := T.limited i d ⟨T.blank i,fun y a e => l y a (h.1 y _ e)⟩
    have ri : r i = 0 := by
      apply Classical.byContradiction
      intro e
      exact Option.noConfusion (z.symm.trans ((h.2.2 i).2 e).2)
    have safe : ∀ j, adj (T.v i) (T.v j) = true → r j ≠ x := by
      intro j a e
      apply l _ a
      rw [← e]
      exact ((h.2.2 j).2 (e ▸ nz)).2
    exact ⟨x,by
      have n := safe _ ((T.ring i _).mpr (Or.inl rfl))
      have p := safe _ ((T.ring i _).mpr (Or.inr rfl))
      simp [Cycle.legal,free,n,p,nz,ri,ax],rfl⟩
  · rintro ⟨x,hx,lx,rfl⟩
    simp only [Cycle.legal,free,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      decide_eq_true_eq] at hx
    obtain ⟨⟨⟨⟨ri,nz⟩,n⟩,p⟩,ax⟩ := hx
    refine ⟨(h.2.2 i).1 ri,?_⟩
    intro y a e
    by_cases ex : ∃ j, T.v j = y
    · obtain ⟨j,rfl⟩ := ex
      have ne : r j ≠ 0 := fun z => by
        have := (h.2.2 j).1 z
        simp [e] at this
      obtain ⟨le,eq⟩ := (h.2.2 j).2 ne
      have big := T.large
      have rj := T.ci _ _ ne nz le (by omega) (Option.some.inj (eq.symm.trans e))
      rcases (T.ring i j).mp a with rfl|rfl
      · exact n rj
      · exact p rj
    · obtain ⟨u,eu,fu,pu⟩ := completion w h.2.1
      exact T.allowed u (fun j d q => eu j d (h.1 _ _ q)) pu fu i x ⟨nz,ax⟩ lx y a
        (by simpa using ex) (eu y _ e)

theorem moved {r} (h : T.Match r t) {i x} (a : Legal t (T.v i) (T.c x)) (l : Cycle.legal m r i x = true) :
    T.Match (Cycle.put r i x) (Zhu.put t (T.v i) (T.c x)) := by
  have z : Move t (Zhu.put t (T.v i) (T.c x)) := ⟨_,_,a,rfl⟩
  refine ⟨fun y d e => extends_move z y d (h.1 y d e),proper_move h.2.1 z,?_⟩
  intro j
  by_cases e : j = i
  · subst j
    simp only [Cycle.legal,free,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      decide_eq_true_eq] at l
    have ne := l.1.1.1.2
    have big := T.large
    have le : x.val ≤ m := by omega
    simp [Zhu.put,Cycle.put,ne,le]
  · have vn : T.v i ≠ T.v j := fun b => e (T.vi _ _ b).symm
    simpa [Cycle.put,Zhu.put,e,vn] using h.2.2 j

theorem outside {r} (h : T.Match r t) {y d} (l : Legal t y d) (e : ∀ j, T.v j ≠ y) :
    T.Match r (Zhu.put t y d) := by
  have z : Move t (Zhu.put t y d) := ⟨_,_,l,rfl⟩
  refine ⟨fun u a g => extends_move z u a (h.1 u a g),proper_move h.2.1 z,?_⟩
  intro j
  simpa [Zhu.put,Ne.symm (e j)] using h.2.2 j

theorem lift {r b} (f : Forced m b r) (h : T.Match r t) : ¬ Wins b t := by
  induction f generalizing t with
  | block bl =>
    simp only [blocked,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at bl
    obtain ⟨i,_,ri,imp⟩ := bl
    intro w
    refine noColour h.2.1 (T.v i) ?_ ((h.2.2 i).1 ri) _ w
    intro d a
    obtain ⟨x,l,_⟩ := (T.available h w i d).1 a
    exact Bool.false_ne_true (imp.symm.trans (List.any_eq_true.mpr ⟨x, by simp [List.finRange]; omega, l⟩))
  | attack q _ ih =>
    simp only [attacks,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨i,_,x,⟨_,l,lx⟩,rfl⟩ := q
    intro w
    have ww := w
    cases w with
    | finish full =>
      exact full _ ((T.available h ww i _).2 ⟨x,l,lx,rfl⟩).1
    | bob _ reply =>
      exact ih (T.moved h ((T.available h ww i _).2 ⟨x,l,lx,rfl⟩) l) (reply _ ⟨_,_,(T.available h ww i _).2 ⟨x,l,lx,rfl⟩,rfl⟩)
  | defend _ _ pass ih =>
    intro w
    have ww := w
    cases w with
    | finish full => exact pass h (.finish full)
    | alice z wt =>
      obtain ⟨y,d,l,rfl⟩ := z
      by_cases ex : ∃ j, T.v j = y
      · obtain ⟨i,rfl⟩ := ex
        obtain ⟨x,hx,rfl⟩ := (T.available h ww i d).1 l
        exact ih _ (List.mem_flatMap.mpr ⟨i,by simp [List.finRange]; omega,
          List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨by simp [List.finRange]; omega,hx⟩,rfl⟩⟩) (T.moved h l hx) wt
      · exact pass (T.outside h l (by simpa using ex)) wt

theorem wins (p : Proper s) (n : m = 3 ∨ m = 4) (T : Trap s m) : ¬Wins false s := by
  have f : Forced m false Cycle.empty := by rcases n with rfl|rfl; exact three; exact four
  exact T.lift f ⟨fun _ _ h => h,p,fun i => by simp [Cycle.empty,T.blank]⟩
end Trap
end Zhu
