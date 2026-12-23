import Lean.Badge
namespace Zhu.Control
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem countWide : vertices.countP broad = 3 := by native_decide
theorem emptyWide (small : busy s < 3) : ∃ y, broad y ∧ s y = none := by
  apply Classical.byContradiction
  intro h
  have eq : busy s = vertices.countP broad := by
    apply List.countP_congr
    intro i _
    by_cases b : broad i
    · have e : s i ≠ none := fun g => h ⟨i,b,g⟩
      simp [b,Option.isSome_iff_ne_none,e]
    simp [b]
  rw [eq,countWide] at small
  omega

theorem notBusy {x : V} (e : s x = none) (b : broad x) : busy s < 3 := by
  rw [← countWide]
  unfold busy total
  have h : ∀ a : List V, a.countP (fun i => broad i && (s i).isSome) + (if x ∈ a then 1 else 0) ≤ a.countP broad := by
    intro a
    induction a with
    | nil => simp
    | cons y a ih =>
      rw [List.countP_cons,List.countP_cons]
      by_cases eq : x = y
      · subst y; simp [e,b];omega
      simp [eq];split <;> split <;> grind
  have := h vertices
  rw [if_pos (memV x)] at this
  omega

theorem vacantWide (h : busy s = 0) {x : V} (b : broad x) : s x = none := by
  apply Classical.byContradiction
  intro no
  have p : 0 < busy s := List.countP_pos_iff.mpr
    ⟨x,memV x,Bool.and_eq_true_iff.mpr ⟨b,Option.isSome_iff_ne_none.mpr no⟩⟩
  omega

theorem pickWide (o : Model s z f l) (c : Fin k) (hz : z.g = 0) (hw : z.w < 3)
    (guard : has (f c) 3 = false) (safe : has (f c) 16 = false ∨ has (f c) 128 = false ∧ z.w = 0) :
    ∃ x, broad x ∧ Legal s x c ∧ Trees.countP (restrictBy (mark s) x) + z.w ≤
      z.t + (if z.w == 0 && z.t > 0 then 2 else 3) := by
  have ld : busy s = z.w := by simpa [hz] using o.load
  have ub : Trees.countP (mark s) + z.w ≤ z.t := by
    simpa [hz,ld,used,mark] using o.space.2
  have goal (i : Fin 9) (e : s (excluding i) = none)
      (avoid : ∀ y j, kind y = 16 → s y = some c → inT j y → i = j)
      (align : z.w = 0 → z.t > 0 → mark s i ∨ Trees.countP (mark s) = 0) :
      broad (excluding i) ∧ Legal s (excluding i) c ∧
      Trees.countP (restrictBy (mark s) (excluding i)) + z.w ≤
      z.t + (if z.w == 0 && z.t > 0 then 2 else 3) := by
    obtain ⟨br,skip⟩ := excluding_ok i
    refine ⟨br,⟨e,?_⟩,?_⟩
    · intro y edge sy
      rw [has3] at guard
      rcases (beacon_ok _ br).2.1 y edge with u|u|⟨u,j,v,h⟩
      · have := (o.exacts c 1 (by decide)).mpr ⟨y,u,sy⟩;grind
      · have := (o.exacts c 2 (by decide)).mpr ⟨y,u,sy⟩;grind
      rw [← avoid y j u sy v,skip] at h
      contradiction
    have := (design (mark s)).2 i
    split <;> grind
  by_cases oc : occurs s 16 c
  · have hh := (o.exacts c 16 (by decide)).mpr oc
    obtain ⟨once,w⟩ := safe.resolve_left (by grind)
    obtain ⟨x,kx,sx⟩ := oc
    obtain ⟨i,ix⟩ := ring_group x kx
    refine ⟨_,goal i (vacantWide (ld.trans w) (excluding_ok i).1) ?_ ?_⟩
    · intro y j ky sy jy
      have eq := o.once c once x y kx ky sx sy
      subst y
      exact onlyT x i j ix jy
    · exact fun _ _ => .inl (hit_iff.mpr ⟨x,ix,by simp [sx]⟩)
  have avoid (i : Fin 9) (y j) (a : kind y = 16) (b : s y = some c) (_ : inT j y) : i = j :=
    False.elim (oc ⟨y,a,b⟩)
  by_cases a : z.w = 0 ∧ 0 < Trees.countP (mark s)
  · obtain ⟨i,_,mi⟩ := List.countP_pos_iff.mp a.2
    exact ⟨_,goal i (vacantWide (ld.trans a.1) (excluding_ok i).1) (avoid i) (fun _ _ => .inl mi)⟩
  obtain ⟨x,br,e⟩ := emptyWide (s:=s) (by omega)
  obtain ⟨i,rfl⟩ := form x br
  exact ⟨_,goal i e (avoid i) (fun h _ => .inr (by omega))⟩
end Zhu.Control
