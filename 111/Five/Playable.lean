import Five.OpenModel
import Five.Space
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192
namespace Zhu.Small
open Zhu.OpenCtl
variable {s t : Board5} {c : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}

theorem coreRep : ∀ x, kind x = 32 → ∃ a l i, x = ringV a l i := by native_decide
theorem uniqueRing : ∀ a l i b j d, ringV a l i = ringV b j d → a = b ∧ l = j ∧ i = d := by native_decide
theorem dom : ∀ x u y, kind u = 16 → kind x ≠ 1 → kind x ≠ 2 → kind x ≠ 4 → kind x ≠ 32 → kind x ≠ 2048 → kind x ≠ 4096 → kind x ≠ 8192 →
    adj x y → adj u y := by
  have one : ∀ u, kind u = 16 → u = 8 := by native_decide
  have d : ∀ x y, kind x ≠ 1 → kind x ≠ 2 → kind x ≠ 4 → kind x ≠ 32 → kind x ≠ 2048 → kind x ≠ 4096 → kind x ≠ 8192 → adj x y → adj 8 y := by native_decide
  intro x u y hu;rw [one u hu];exact d x y

structure Base (s : Board5) : Prop where
  ok : Proper s
  zero : occurs s 1 0
  b : ∃ c, occurs s 16 c

theorem Base.more (h : Base s) (m : Move s t) : Base t := by
  obtain ⟨c,u⟩ := h.b
  exact ⟨proper_move h.ok m,occ_ext (extends_move m) h.zero,c,occ_ext (extends_move m) u⟩

def Ready (s : Board5) := s 23 ≠ none ∨ ∃ c d, Legal s 23 c ∧ Legal s 23 d ∧ c ≠ d
def OpenGate (s : Board5) := s 23 ≠ none ∨ ∃ c, Legal s 23 c
theorem Ready.opened (r : Ready s) : OpenGate s := by
  rcases r with h|⟨c,_,a,_⟩
  · exact .inl h
  exact .inr ⟨_,a⟩

theorem OpenGate.next (r : Ready s) (m : Move s t) : OpenGate t := by
  obtain ⟨y,d,lg,rfl⟩ := m
  by_cases e : y = 23
  · exact .inl (by simp [put,e])
  rcases r with h|⟨c,b,l1,l2,dif⟩
  · exact .inl (by simp [put,e,h])
  have ok (a : C) (h : Legal s 23 a) (n : d ≠ a) : Legal (put s y d) 23 a := by
    refine ⟨by simp [put,e,h.1],?_⟩
    intro w edge u
    unfold put at u
    split at u
    · exact n (Option.some.inj u)
    exact h.2 w edge u
  by_cases q : d = c
  · exact .inr ⟨_,ok b l2 (q ▸ dif)⟩
  exact .inr ⟨_,ok c l1 q⟩

theorem outside (h : Base s) (gate : OpenGate s) (e : s x = none) (j : kind x ≠ 32) : ∃ c, Legal s x c := by
  by_cases yy : kind x = 8192
  · have link : ∀ x y, kind x = 8192 → adj x y → y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 23 := by native_decide
    let r (i) := (s i).getD 0
    have exist : ∀ a b c d : Fin 5, ∃ x : Fin 5, x ∉ [a,b,c,d] := by native_decide
    obtain ⟨v,hv⟩ := exist (r 6) (r 7) (r 8) (r 23)
    refine ⟨v,e,?_⟩
    intro y ed eq
    apply hv
    rcases link x y yy ed with rfl|rfl|rfl|rfl <;> simp [r,eq]
  by_cases he : kind x = 2048
  · have eq := (show ∀ x, kind x = 2048 → x = 23 by native_decide) x he
    subst x
    exact gate.resolve_left (fun b => b e)
  by_cases hj : kind x = 4096
  · have small : ∀ i, kind i = 4096 → ∃ a b c : Fin 4, ∀ y, adj i y → y = 23 ∨
        y.val = 105 + a.val ∨ y.val = 105 + b.val ∨ y.val = 105 + c.val := by native_decide
    obtain ⟨a,b,c,g⟩ := small x hj
    let f (m : Fin 4) : V := ⟨105+m.val,by omega⟩
    let r (i) := (s i).getD 0
    have exist : ∀ a b c d : Fin 5, ∃ x : Fin 5, x ∉ [a,b,c,d] := by native_decide
    obtain ⟨v,hv⟩ := exist (r 23) (r (f a)) (r (f b)) (r (f c))
    refine ⟨v,e,?_⟩
    intro y ed eq
    have ys : y = 23 ∨ y = f a ∨ y = f b ∨ y = f c := by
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
  exact ⟨c,e,fun y a => h.ok _ _ _ (dom x u y b (by omega) (by omega) (by omega) j he hj yy a) r⟩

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

theorem thrPlay (h : Base s) (gate : OpenGate s) (g : Three s) (e : s x = none) : ∃ c, Legal s x c := by
  by_cases j : kind x = 32
  · obtain ⟨a,l,i,rfl⟩ := coreRep x j
    obtain ⟨_,_,_,u,v,w,r,q,z⟩ := g
    exact triple (protectedU h.ok u) (protectedU h.ok v) (protectedU h.ok w) r q z e
  exact outside h gate e j

theorem thrWin (h : Base s) (closed : s 23 ≠ none) (g : Three s) (b) : Wins b s := by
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
    obtain ⟨d0,h0⟩ := Option.ne_none_iff_exists'.mp closed
    have gate : OpenGate t := .inl (by rw [e _ _ h0];simp)
    obtain ⟨y,act⟩ := thrPlay ht gate ⟨c,d,f,occ_ext e u,occ_ext e v,occ_ext e w,r,q,z⟩ (Classical.byContradiction hx)
    have m : Move t (put t x y) := ⟨_,_,act,rfl⟩
    have step (a) (mv : Move t a) (p) : Wins p a := by
      apply ih a _ (trans e (extends_move mv)) (ht.more mv)
      obtain ⟨i,c,lg,rfl⟩ := mv
      have := blanks_update t i c lg.1;omega
    cases b
    · exact .alice m (step _ m _)
    exact .bob ⟨_,m⟩ (fun _ mv => step _ mv _)
theorem threeOpen (h : Base s) (q : Three s) (gate : OpenGate s) : Wins false s := by
  rcases gate with a|⟨c,l⟩
  · exact thrWin h a q false
  have m : Move s (put s 23 c) := ⟨_,_,l,rfl⟩
  apply Wins.alice m
  apply thrWin (h.more m) (by simp [put])
  obtain ⟨a,b,d,u,v,w,ab,ad,bd⟩ := q
  exact ⟨a,b,d,occ_ext (extends_move m) u,occ_ext (extends_move m) v,occ_ext (extends_move m) w,ab,ad,bd⟩

theorem threeReady (h : Base s) (q : Three s) (gate : Ready s) : Wins true s := by
  by_cases full : Full s
  · exact .finish full
  obtain ⟨x,hx⟩ := Classical.not_forall.mp full
  obtain ⟨c,l⟩ := thrPlay h gate.opened q (Classical.byContradiction hx)
  refine .bob ⟨_,_,_,l,rfl⟩ ?_
  intro t m
  apply threeOpen (h.more m) _ (OpenGate.next gate m)
  obtain ⟨a,b,d,u,v,w,ab,ad,bd⟩ := q
  exact ⟨a,b,d,occ_ext (extends_move m) u,occ_ext (extends_move m) v,occ_ext (extends_move m) w,ab,ad,bd⟩
end Zhu.Small
