import Lean.Dead
import Lean.Six
namespace Zhu.Six
open Zhu.Control
abbrev C := Fin 6
abbrev Board6 := Board 6
variable {s t : Board6} {c : C} {x : V} {a : Fin 9} {l : Fin 1} {i : Fin 6}

theorem coreRep : ∀ x, kind x = 16 → ∃ a l i, x = ringV a l i := by native_decide
theorem uniqueRing : ∀ a l i b j d, ringV a l i = ringV b j d → a = b ∧ l = j ∧ i = d := by native_decide
theorem dom : ∀ x u y, kind u = 8 → kind x ≠ 1 → kind x ≠ 2 → kind x ≠ 16 →
    adj x y → adj u y := by
  have one : ∀ u, kind u = 8 → u = 10 := by native_decide
  have d : ∀ x y, kind x ≠ 1 → kind x ≠ 2 → kind x ≠ 16 → adj x y → adj 10 y := by native_decide
  intro x u y hu;rw [one u hu];exact d x y

structure Base (s : Board6) : Prop where
  ok : Proper s
  zero : occurs s 1 0
  b : ∃ c, occurs s 8 c

theorem Base.more (h : Base s) (m : Move s t) : Base t := by
  obtain ⟨c,u⟩ := h.b
  exact ⟨proper_move h.ok m,occ_ext (extends_move m) h.zero,c,occ_ext (extends_move m) u⟩

theorem zeroPlay (p : Proper s) (z : occurs s 1 0) (e : s x = none)
    (g : kind x = 1 ∨ kind x = 2) : Legal s x 0 := by
  apply (CT (by omega) _).mpr
  refine ⟨e,fun j a => no_seen p z (by decide) ?_⟩
  rcases g with u|u
  · rwa [u] at a
  · simp [u,access] at a; rcases a with rfl|rfl <;> decide

theorem outside (h : Base s) (e : s x = none) (j : kind x ≠ 16) : ∃ c, Legal s x c := by
  by_cases g : kind x = 1 ∨ kind x = 2
  · exact ⟨_,zeroPlay h.ok h.zero e g⟩
  obtain ⟨c,u,b,r⟩ := h.b
  exact ⟨c,e,fun y a => h.ok _ _ _ (dom x u y b (by omega) (by omega) j a) r⟩

def Shield (s : Board6) (a : Fin 9) (l : Fin 1) (c : C) :=
  ∀ i y, adj (ringV a l i) y → (∀ j, ringV a l j ≠ y) → s y ≠ some c
def Stable (s : Board6) (a : Fin 9) (l : Fin 1) :=
  ∀ t, Ext s t → Proper t → ∀ i, t (ringV a l i) = none → ∃ c, Legal t (ringV a l i) c
theorem stable_ext (h : Stable s a l) (e : Ext s t) : Stable t a l :=
  fun u g => h u (trans e g)

theorem protectedU (p : Proper s) (g : occurs s 1 c) : Shield s a l c := by
  have geom : ∀ a l i y, adj (ringV a l i) y → (∀ j, ringV a l j ≠ y) →
      access 1 (kind y) := by native_decide
  exact fun i y h n eq => no_seen p g (by decide) (geom a l i y h n) ⟨y,rfl,eq⟩

theorem rim (u : Shield s a l c) (e : s (ringV a l i) = none)
    (h : ∀ j, adj (ringV a l i) (ringV a l j) → s (ringV a l j) ≠ some c) :
    Legal s (ringV a l i) c := by
  refine ⟨e,?_⟩
  intro y ad
  by_cases r : ∃ j, ringV a l j = y
  · obtain ⟨j,rfl⟩ := r;exact h j ad
  exact u i y ad (fun j e => r ⟨j,e⟩)

theorem triple {c d f : C} (u : Shield s a l c) (v : Shield s a l d) (w : Shield s a l f)
    (cd : c ≠ d) (cf : c ≠ f) (df : d ≠ f) (e : s (ringV a l i) = none) :
    ∃ b, Legal s (ringV a l i) b := by
  by_cases r : Legal s (ringV a l i) c
  · exact ⟨_,r⟩
  by_cases q : Legal s (ringV a l i) d
  · exact ⟨_,q⟩
  refine ⟨_,rim w e ?_⟩
  have needs (b) (sh : Shield s a l b) (n : ¬Legal s (ringV a l i) b) :
      s (ringV a l (Cycle.next i)) = some b ∨ s (ringV a l (Cycle.prev i)) = some b := by
    apply Classical.byContradiction
    intro g
    refine n (rim sh e ?_)
    intro j h
    rw [((attach a l i).2.2.2.1 j).2] at h;grind
  have := needs c u r
  have := needs d v q
  intro j h
  rw [((attach a l i).2.2.2.1 j).2] at h;grind

def Three (s : Board6) := ∃ c d f, occurs s 1 c ∧ occurs s 1 d ∧ occurs s 1 f ∧
    c ≠ d ∧ c ≠ f ∧ d ≠ f

theorem thrPlay (h : Base s) (g : Three s) (e : s x = none) : ∃ c, Legal s x c := by
  by_cases j : kind x = 16
  · obtain ⟨a,l,i,rfl⟩ := coreRep x j
    obtain ⟨_,_,_,u,v,w,r,q,z⟩ := g
    exact triple (protectedU h.ok u) (protectedU h.ok v) (protectedU h.ok w) r q z e
  exact outside h e j

theorem thrWin (h : Base s) (g : Three s) (b) : Wins b s := by
  suffices ∀ n t, blanks t < n → Ext s t → Base t → ∀ b, Wins b t from
    this _ s (Nat.lt_succ_self _) (selfExt _) h b
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro t le e ht b
    by_cases ft : Full t
    · exact .finish ft
    obtain ⟨x,hx⟩ := Classical.not_forall.mp ft
    obtain ⟨c,d,f,u,v,w,r,q,z⟩ := g
    obtain ⟨y,act⟩ := thrPlay ht ⟨c,d,f,occ_ext e u,occ_ext e v,occ_ext e w,r,q,z⟩ (Classical.byContradiction hx)
    have m : Move t (put t x y) := ⟨_,_,act,rfl⟩
    have step (a) (mv : Move t a) (p) : Wins p a := by
      apply ih a _ (trans e (extends_move mv)) (ht.more mv)
      obtain ⟨i,c,lg,rfl⟩ := mv
      have := blanks_update t i c lg.1;omega
    cases b
    · exact .alice m (step _ m _)
    exact .bob ⟨_,m⟩ (fun _ mv => step _ mv _)
end Zhu.Six
