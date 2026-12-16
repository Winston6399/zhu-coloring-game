import Pair.Space

namespace Pair
variable [G : Layout]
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
  allowed : ∀ t, Ext s t → Proper t → Full t → ∀ i x, admitted m i x →
    ∀ y, adj (v i) y = true → (∀ j, v j ≠ y) → t y ≠ some (c x)
  limited : ∀ i d, Legal s (v i) d → ∃ x, admitted m i x ∧ c x = d

namespace Trap
variable {s t : Board k} (T : Trap s m)
def Match (r : Ring) (t : Board k) : Prop :=
  Ext s t ∧ Proper t ∧ ∀ i, (r i = 0 → t (T.v i) = none) ∧
    (r i ≠ 0 → (r i).val ≤ m ∧ t (T.v i) = some (T.c (r i)))

theorem available {r b} (h : T.Match r t) (w : Wins b t) (i : Fin 6) (d : Fin k) :
    Legal t (T.v i) d ↔ ∃ x, Cycle.legal m r i x = true ∧ T.c x = d := by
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
  · rintro ⟨x,hx,rfl⟩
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
      exact T.allowed u (fun j d q => eu j d (h.1 _ _ q)) pu fu i x ⟨nz,ax⟩ y a
        (by simpa using ex) (eu y _ e)

theorem moved {r b} (h : T.Match r t) (w : Wins b t) {i x} (l : Cycle.legal m r i x = true) :
    T.Match (Cycle.put r i x) (Pair.put t (T.v i) (T.c x)) := by
  have a := (T.available h w i _).mpr ⟨x,l,rfl⟩
  have z : Move t (Pair.put t (T.v i) (T.c x)) := ⟨_,_,a,rfl⟩
  refine ⟨fun y d e => extends_move z y d (h.1 y d e),proper_move h.2.1 z,?_⟩
  intro j
  by_cases e : j = i
  · subst j
    simp only [Cycle.legal,free,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      decide_eq_true_eq] at l
    have ne := l.1.1.1.2
    have big := T.large
    have le : x.val ≤ m := by omega
    simp [Pair.put,Cycle.put,ne,le]
  · have vn : T.v i ≠ T.v j := fun b => e (T.vi _ _ b).symm
    simpa [Cycle.put,Pair.put,e,vn] using h.2.2 j

theorem outside {r} (h : T.Match r t) {y d} (l : Legal t y d) (e : ∀ j, T.v j ≠ y) :
    T.Match r (Pair.put t y d) := by
  have z : Move t (Pair.put t y d) := ⟨_,_,l,rfl⟩
  refine ⟨fun u a g => extends_move z u a (h.1 u a g),proper_move h.2.1 z,?_⟩
  intro j
  simpa [Pair.put,Ne.symm (e j)] using h.2.2 j

theorem lift {r b} (f : Forced m b r) (h : T.Match r t) : ¬ Wins b t := by
  induction f generalizing t with
  | block bl =>
    simp only [blocked,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at bl
    obtain ⟨i,_,ri,imp⟩ := bl
    intro w
    refine noColour h.2.1 (T.v i) ?_ ((h.2.2 i).1 ri) _ w
    intro d a
    obtain ⟨x,l,_⟩ := (T.available h w i d).mp a
    exact Bool.false_ne_true (imp.symm.trans (List.any_eq_true.mpr ⟨x, by simp [List.finRange]; omega, l⟩))
  | attack q _ ih =>
    simp only [moves,List.mem_flatMap,List.mem_map,List.mem_filter] at q
    obtain ⟨i,_,x,⟨_,l⟩,rfl⟩ := q
    intro w
    have ww := w
    cases w with
    | finish full =>
      exact full _ ((T.available h ww i _).mpr ⟨x,l,rfl⟩).1
    | bob _ reply =>
      exact ih (T.moved h ww l) (reply _ ⟨_,_,(T.available h ww i _).mpr ⟨x,l,rfl⟩,rfl⟩)
  | defend _ _ pass ih =>
    intro w
    have ww := w
    cases w with
    | finish full => exact pass h (.finish full)
    | alice z wt =>
      obtain ⟨y,d,l,rfl⟩ := z
      by_cases ex : ∃ j, T.v j = y
      · obtain ⟨i,rfl⟩ := ex
        obtain ⟨x,hx,rfl⟩ := (T.available h ww i d).mp l
        exact ih _ (List.mem_flatMap.mpr ⟨i,by simp [List.finRange]; omega,
          List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨by simp [List.finRange]; omega,hx⟩,rfl⟩⟩) (T.moved h ww hx) wt
      · exact pass (T.outside h l (by simpa using ex)) wt

theorem wins (p : Proper s) (n : m = 3 ∨ m = 4) (T : Trap s m) : ¬Wins false s := by
  have f : Forced m false Cycle.empty := by rcases n with rfl|rfl; exact three; exact four
  exact T.lift f ⟨fun _ _ h => h,p,fun i => by simp [Cycle.empty,T.blank]⟩
end Trap
end Pair

namespace Pair
variable [G : Layout]
variable {k : Nat} {s t : Board k}
theorem trans {u : Board k} (a : Ext s t) (b : Ext t u) : Ext s u :=
  fun i c h => b i c (a i c h)
theorem selfExt (s : Board k) : Ext s s := fun _ _ h => h

structure Plan (s : Board k) (p v x y : Fin k) : Prop where
  vx : v ≠ x
  vy : v ≠ y
  ban : ∀ t, Ext s t → Proper t → (¬occurs t 1 p) ∧ p ≠ v ∧ p ≠ x ∧ p ≠ y
  sat : ∀ t, Ext s t → Proper t → ¬occurs t 1 v ∧ ¬occurs t 2 v
  keep : ∀ t, Ext s t → Proper t → ¬occurs t 4 v ∧ ¬occurs t 8 v
  cover : ∀ c, occurs s 4 c ∨ occurs s 8 c ∨ c = v ∨ c = x ∨ c = y ∨ c = p

theorem occ_ext {r c} (e : Ext s t) (h : occurs s r c) : occurs t r c := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,a,e i c b⟩

theorem Plan.ext {p v x y} (h : Plan s p v x y) (e : Ext s t) : Plan t p v x y := by
  refine ⟨h.vx,h.vy,fun u f => h.ban u (trans e f),fun u f => h.sat u (trans e f),
    fun u f => h.keep u (trans e f),?_⟩
  intro c
  rcases h.cover c with a|a|a
  · exact .inl (occ_ext e a)
  · exact .inr (.inl (occ_ext e a))
  · exact .inr (.inr a)

theorem pair_move (w : Wins true s) (x : V) (c : Fin k) (h : Legal s x c)
    (sp : Proper s) (z : V) (e : s z = none) (ne : x ≠ z) :
    ∃ t, Move (put s x c) t ∧ Ext s t ∧ Proper t ∧ t x = some c ∧ Wins true t := by
  have m : Move s (put s x c) := ⟨x,c,h,rfl⟩
  cases w with
  | finish f => exact False.elim (f x h.1)
  | bob _ reply =>
    have rr := reply _ m
    cases rr with
    | finish f => exact False.elim (f z (by simp [put,ne,e]))
    | alice g a => exact ⟨_,g,trans (extends_move m) (extends_move g),
        proper_move (proper_move sp m) g,extends_move g _ _ (by simp [put]),a⟩
end Pair
