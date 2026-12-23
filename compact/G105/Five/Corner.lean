import Five.Economy
set_option maxHeartbeats 1200000
namespace Zhu
variable {k : Nat} {s : Board k} {v : Fin k}

def Marked (s : Board k) := ∀ c, occurs s 4 c → ∃ a, s (root a 0) = some c

theorem Marked.noU (h : Marked s) (e : occurs s 4 v) {t} (ext : Ext s t) (pt : Proper t) :
    ¬occurs t 1 v := by
  obtain ⟨a,f⟩ := h v e
  rintro ⟨x,m,q⟩
  exact pt _ _ _ ((show ∀ a x, kind x = 1 → adj (root a 0) x by native_decide) a x m)
    (ext _ _ f) q

theorem Marked.extend (h : Marked s) (e : occurs s 4 v) {t} (ext : Ext s t) : Marked t := by
  obtain ⟨x,i,f⟩ := e
  obtain ⟨a,g⟩ := h v ⟨x,i,f⟩
  rintro c ⟨y,j,m⟩
  rw [(show ∀ y x, kind y = 4 → kind x = 4 → y=x by native_decide) y x j i,ext _ _ f] at m
  exact ⟨a,by rw [←Option.some.inj m];exact ext _ _ g⟩

theorem markRoot (a : Group) (e : occurs s 4 v) : Marked (put s (root a 0) v) := by
  obtain ⟨x,i,f⟩ := e
  rintro c ⟨y,j,m⟩
  have diff : root a 0 ≠ x := by intro u;rw [←u,(safeguards a).2.2.1] at i;contradiction
  rw [(show ∀ y x, kind y = 4 → kind x = 4 → y=x by native_decide) y x j i] at m
  simp [put,diff,f] at m
  exact ⟨a,by simp [put,m]⟩

theorem freeRoot (h : Space s 3)
    (rig : used s + (hit s wide).toNat = 3 → Rigid s)
    (nu : ¬occurs s 1 v)
    (other : ∃ q, q ≠ v ∧ ∃ x, (kind x = 32 ∨ kind x = 8192) ∧ s x = some q) :
    ∃ a, Legal s (root a 0) v ∧ Space (put s (root a 0) v) 3 := by
  have adjr : ∀ a y, adj (root a 0) y → kind y = 1 ∨ inT a y := by native_decide
  have leg (a) (empty : s (root a 0) = none) (f : ∀ y, inT a y → s y ≠ some v) :
      Legal s (root a 0) v := by
    refine ⟨empty,?_⟩
    intro y g b
    rcases adjr a y g with r|r
    · exact nu ⟨_,r,b⟩
    exact f y r b
  by_cases z : used s + (hit s wide).toNat = 3
  · obtain ⟨q,d,x,r,g⟩ := other
    obtain ⟨a,i⟩ := (show ∀ x, kind x = 32 ∨ kind x = 8192 → ∃ a, inT a x by native_decide) x r
    have occ : s x ≠ none := by simp [g]
    have one (y) (m : inT a y) (n : s y ≠ none) := rig z a x y i m occ n
    have blank : s (root a 0) = none := by
      apply Classical.byContradiction
      intro n
      rw [one _ (safeguards a).1 n,(safeguards a).2.2.1] at r
      omega
    have clear (y) (m : inT a y) (b : s y = some v) : False := by
      have ne : s y ≠ none := by simp [b]
      rw [←one y m ne,g] at b
      exact d (Option.some.inj b)
    refine ⟨a,leg a blank clear,?_⟩
    have hold : used (put s (root a 0) v) = used s := by
      apply List.countP_congr
      intro b _
      rw [hitPut]
      exact or_iff_left_of_imp fun u => (onlyT _ a b (safeguards a).1 u) ▸
        hit_iff.mpr ⟨x,i,occ⟩
    have w : hit (put s (root a 0) v) wide = hit s wide := by
      apply Bool.eq_iff_iff.mpr
      simp [hitPut,(show ∀ a, wide (root a 0) = false by native_decide) a]
    unfold Space;rw [hold,w];exact h
  obtain ⟨a,g⟩ := freshT h (by decide)
  refine ⟨a,leg a (untouched g (safeguards a).1) (fun y m => by simp [untouched g m]),?_⟩
  exact any_step (t:=2) (s:=s) (by unfold Space at *;omega) _ _

theorem altReserve (h : alt s v) : Reserve s := by
  have size : X.countP (fun i => !dirty s i) ≥ 2 := by
    have sum (l : List Group) : l.countP (fun i => !dirty s i) + l.countP (dirty s) = l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.countP_cons,List.countP_cons,List.length_cons]
        cases dirty s a <;> simp <;> omega
    have := sum X
    have hx : X.length = 4 := by decide
    have hh := h.1
    unfold nx at hh
    omega
  have sameX : ∀ i j, i ∈ X → j ∈ X → i ≠ j → same i j ∧ i.val < 4 ∧ j.val < 4 := by native_decide
  have get (l : List Group) (hl : l.Nodup) (sub : ∀ a ∈ l, a ∈ X)
      (sz : l.countP (fun i => !dirty s i) ≥ 2) : Reserve s := by
    induction l with
    | nil => simp at sz
    | cons a l ih =>
      obtain ⟨na,nd⟩ := List.nodup_cons.mp hl
      rw [List.countP_cons] at sz
      split at sz
      next e =>
        obtain ⟨b,m,t⟩ := List.countP_pos_iff.mp (show 0 < l.countP (fun i => !dirty s i) by omega)
        obtain ⟨ab,xa,xb⟩ := sameX a b (sub _ (by simp)) (sub _ (by simp [m])) (fun q => na (q.symm ▸ m))
        simp only [Bool.not_eq_true'] at e t
        exact ⟨a,b,ab,xa,xb,fun p => Bool.false_ne_true (e.symm.trans p),fun p => Bool.false_ne_true (t.symm.trans p)⟩
      exact ih nd (fun i hi => sub i (by simp [hi])) (by omega)
  exact get X (by decide) (fun _ m => m) size

theorem altLegal (h : alt s v) (blank : s 35 = none) (nu : ¬occurs s 1 v)
    (na : ¬occurs s 2 v) (ne : ¬occurs s 4 v) : Legal s 35 v := by
  refine ⟨blank,?_⟩
  intro x g b
  have geom : ∀ x, adj 35 x → kind x = 1 ∨ kind x = 2 ∨ kind x = 4 ∨
      (kind x = 32 ∧ ∃ a ∈ X, inT a x) := by native_decide
  rcases geom x g with i|i|i|⟨i,a,m,y⟩
  · exact nu ⟨_,i,b⟩
  · exact na ⟨_,i,b⟩
  · exact ne ⟨_,i,b⟩
  exact List.countP_eq_zero.mp h.2 a m (toxin.mpr ⟨_,i,y,b⟩)
end Zhu
