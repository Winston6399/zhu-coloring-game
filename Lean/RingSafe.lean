import Lean.Playable
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 7} {l : Fin 4} {i : Fin 6}

def PairU (s : Board6) := ∃ d, occurs s 1 d ∧ d ≠ 0
theorem pair_ext (h : PairU s) (e : Ext s t) : PairU t := by
  obtain ⟨d,u,n⟩ := h;exact ⟨d,occ_ext e u,n⟩

theorem thirdSafe (h : Base s) (g : PairU s) (r : s (ringV a l i) = some c)
    (n : ¬occurs s 1 c) (ca : occurs s 2 c) : Stable s a l := by
  obtain ⟨d,u,ne⟩ := g
  intro t e pt j ej
  have sh : Shield t a l c := by
    intro k y ad out w
    rcases (attach a l k).2.2.2.2 y ad with m|m|m|m|m|⟨z,m⟩
    · exact no_seen pt ⟨y,m,w⟩ (by decide) (j:=16) (by decide) ⟨_,(leaf_kind a l i).1,e _ _ r⟩
    · exact no_seen pt ⟨y,m,w⟩ (by decide) (j:=16) (by decide) ⟨_,(leaf_kind a l i).1,e _ _ r⟩
    · subst y; exact pt _ _ _ (attach a l i).1 (e _ _ r) w
    · subst y; exact pt _ _ _ (attach a l i).2.1 (e _ _ r) w
    · subst y; exact no_seen pt (occ_ext e ca) (by decide) (j:=32) (by decide)
        ⟨_,(leaf_kind a l i).2.1,w⟩
    · exact out z m
  exact triple (protectedU pt (occ_ext e u)) (protectedU pt (occ_ext e h.zero)) sh ne
    (by intro eq;subst d;exact n u) (by intro eq;subst c;exact n h.zero) ej

theorem geomOpp : ∀ a l i, ringV a l i ≠ ringV a l (i+3) ∧
    adj (ringV a l (i+3)) (ringV a l i) = false ∧
    ∀ j, j ≠ i → j ≠ i+3 →
      (∀ k, adj (ringV a l j) (ringV a l k) → k = i+3 ∨ adj (ringV a l i) (ringV a l k)) ∨
      (∀ k, adj (ringV a l j) (ringV a l k) → k = i ∨ adj (ringV a l (i+3)) (ringV a l k)) :=
  by native_decide

theorem oppSafe {d} (uc : occurs s 1 c) (ud : occurs s 1 d) (ne : c ≠ d)
    (r : s (ringV a l i) = some c) (q : s (ringV a l (i+3)) = some d) : Stable s a l := by
  intro t e pt j ej
  have rc := e _ _ r
  have rd := e _ _ q
  rcases (geomOpp a l i).2.2 j (by intro h;subst j;grind) (by intro h;subst j;grind) with left|right
  · refine ⟨_,rim (protectedU pt (occ_ext e uc)) ej ?_⟩
    intro k a
    rcases left k a with h|h
    · grind
    exact pt _ _ _ h rc
  · refine ⟨_,rim (protectedU pt (occ_ext e ud)) ej ?_⟩
    intro k a
    rcases right k a with h|h
    · grind
    exact pt _ _ _ h rd

def Virgin (s : Board6) (a : Fin 7) (l : Fin 4) := ∀ i, s (ringV a l i) = none
def Healthy (s : Board6) := ∀ a l, Virgin s a l ∨ Stable s a l
def Away (s : Board6) (x : V) :=
  ∀ a l i, x = ringV a l i → ¬Virgin s a l

theorem heal (h : Healthy s) (x : V) (c : C) (leg : Legal s x c)
    (q : ∀ a l i, x = ringV a l i → Virgin s a l → Stable (put s x c) a l) :
    Healthy (put s x c) := by
  have mv : Move s (put s x c) := ⟨_,_,leg,rfl⟩
  intro a l
  rcases h a l with g|g
  · by_cases r : ∃ i, x = ringV a l i
    · obtain ⟨i,r⟩ := r;exact .inr (q a l i r g)
    left;intro i;simp [put,g i,show x ≠ ringV a l i from fun e => r ⟨i,e⟩]
  exact .inr (stable_ext g (extends_move mv))

theorem awayCtl (g : kind x ≠ 16) : Away s x := by
  rintro a l i rfl;exact False.elim (g (leaf_kind a l i).1)

theorem easyPlay (h : Base s) (g : Healthy s) (w : Away s x) (e : s x = none) :
    ∃ c, Legal s x c := by
  by_cases q : kind x = 16
  · obtain ⟨a,l,i,rfl⟩ := coreRep x q
    exact ((g a l).resolve_left (w a l i rfl)) _ (selfExt _) h.ok i e
  exact outside h e q
end Zhu.Six
