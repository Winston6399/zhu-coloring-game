import Five.OpenModel
import Five.Space
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace Zhu.Small
open Zhu.OpenCtl
variable {s t : Board5} {c : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}

theorem coreRep : ∀ x, kind x = 32 → ∃ a l i, x = ringV a l i := by native_decide
theorem uniqueRing : ∀ a l i b j d, ringV a l i = ringV b j d → a = b ∧ l = j ∧ i = d := by native_decide
theorem dom : ∀ x u y, kind u = 16 → kind x ≠ 1 → kind x ≠ 2 → kind x ≠ 4 → kind x ≠ 32 → kind x ≠ 8192 →
    adj x y → adj u y := by
  have one : ∀ u, kind u = 16 → u = 8 := by native_decide
  have d : ∀ x y, kind x ≠ 1 → kind x ≠ 2 → kind x ≠ 4 → kind x ≠ 32 → kind x ≠ 8192 → adj x y → adj 8 y := by native_decide
  intro x u y hu;rw [one u hu];exact d x y

structure Base (s : Board5) : Prop where
  ok : Proper s
  zero : occurs s 1 0
  b : ∃ c, occurs s 16 c

theorem Base.more (h : Base s) (m : Move s t) : Base t := by
  obtain ⟨c,u⟩ := h.b
  exact ⟨proper_move h.ok m,occ_ext (extends_move m) h.zero,c,occ_ext (extends_move m) u⟩

theorem outside (h : Base s) (e : s x = none) (j : kind x ≠ 32) : ∃ c, Legal s x c := by
  by_cases hj : kind x = 8192
  · have small : ∀ i, kind i = 8192 → ∃ a b c : Fin 4, ∀ y, adj i y → y = 8 ∨
        y.val = 99 + a.val ∨ y.val = 99 + b.val ∨ y.val = 99 + c.val := by native_decide
    obtain ⟨a,b,c,g⟩ := small x hj
    let f (m : Fin 4) : V := ⟨99+m.val,by omega⟩
    let r (i) := (s i).getD 0
    have exist : ∀ a b c d : Fin 5, ∃ x : Fin 5, x ∉ [a,b,c,d] := by native_decide
    obtain ⟨v,hv⟩ := exist (r 8) (r (f a)) (r (f b)) (r (f c))
    refine ⟨v,e,?_⟩
    intro y ed eq
    have ys : y = 8 ∨ y = f a ∨ y = f b ∨ y = f c := by
      rcases g y ed with u|u|u|u
      · exact .inl u
      · exact .inr (.inl (Fin.ext u))
      · exact .inr (.inr (.inl (Fin.ext u)))
      exact .inr (.inr (.inr (Fin.ext u)))
    apply hv
    rcases ys with rfl|rfl|rfl|rfl <;> simp [r,eq]
  by_cases g : kind x = 1 ∨ kind x = 2 ∨ kind x = 4
  · have geom : ∀ x y, (kind x = 1 ∨ kind x = 2 ∨ kind x = 4) → adj x y → access 1 (kind y) := by native_decide
    exact ⟨0,e,fun y a b => no_seen h.ok h.zero (by decide) (geom x y g a) ⟨y,rfl,b⟩⟩
  obtain ⟨c,u,b,r⟩ := h.b
  exact ⟨c,e,fun y a => h.ok _ _ _ (dom x u y b (by omega) (by omega) (by omega) j hj a) r⟩

def Shield (s : Board5) (a : Group) (l : Leaf) (c : C) :=
  ∀ i y, adj (ringV a l i) y → (∀ j, ringV a l j ≠ y) → s y ≠ some c
def Stable (s : Board5) (a : Group) (l : Leaf) :=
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

def Three (s : Board5) := ∃ c d f, occurs s 1 c ∧ occurs s 1 d ∧ occurs s 1 f ∧
    c ≠ d ∧ c ≠ f ∧ d ≠ f

theorem thrPlay (h : Base s) (g : Three s) (e : s x = none) : ∃ c, Legal s x c := by
  by_cases j : kind x = 32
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
end Zhu.Small
