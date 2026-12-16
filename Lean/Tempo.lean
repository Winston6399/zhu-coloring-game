import Lean.RingSafe
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 7} {l : Fin 4} {i : Fin 6}

def cells (w : Leaf) := (List.finRange 6).map (ringV w.1 w.2)
theorem parts : vertices.Perm ((vertices.filter (fun x => kind x != 16)) ++ leaves.flatMap cells) :=
  List.isPerm_iff.mp (by native_decide)
theorem tempo (s : Board6) (odd : blanks s % 2 = 1) : ∃ x, s x = none ∧ Away s x := by
  apply Classical.byContradiction
  intro bad
  let p := fun x => (s x).isNone
  have nz : (vertices.filter (fun x => kind x != 16)).countP p = 0 := by
    apply List.countP_eq_zero.mpr
    intro x m e
    exact bad ⟨x,Option.isNone_iff_eq_none.mp e,awayCtl (bne_iff_ne.mp (List.mem_filter.mp m).2)⟩
  have even (ls : List Leaf) : (ls.flatMap cells).countP p % 2 = 0 := by
    induction ls with
    | nil => rfl
    | cons w ls ih =>
      rw [List.flatMap_cons,List.countP_append]
      by_cases q : Virgin s w.1 w.2
      · have r : (cells w).countP p = 6 := by
          rw [List.countP_eq_length.mpr (by
            intro x hx
            obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
            exact Option.isNone_iff_eq_none.mpr (q i))]
          simp [cells]
        omega
      · have r : (cells w).countP p = 0 := by
          apply List.countP_eq_zero.mpr
          intro x hx v
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
          refine bad ⟨_,Option.isNone_iff_eq_none.mp v,?_⟩
          intro a l j e
          obtain ⟨ea,el,_⟩ := uniqueRing _ _ _ _ _ _ e
          rwa [←ea,←el]
        omega
  change vertices.countP p % 2 = 1 at odd
  rw [parts.countP_eq p,List.countP_append,nz,Nat.zero_add,even] at odd
  contradiction

def Unused (s : Board6) (c : C) :=
  ¬occurs s 1 c ∧ ¬occurs s 8 c ∧ ¬occurs s 2 c ∧ ¬occurs s 4 c

open Classical in
noncomputable def un (s : Board6) (c : C) : Bool := decide (Unused s c)
theorem un_iff : un s c = true ↔ Unused s c := by simp [un]
abbrev palette := List.finRange 6
noncomputable def left (s : Board6) := palette.countP (un s)

theorem left_pos : 0 < left s ↔ ∃ c, Unused s c := by
  rw [left,List.countP_pos_iff]
  exact ⟨fun ⟨c,_,h⟩ => ⟨c,un_iff.mp h⟩,fun ⟨c,h⟩ => ⟨c,range_mem _,un_iff.mpr h⟩⟩

theorem unused_back (e : Ext s t) (h : Unused t c) : Unused s c :=
  ⟨fun a => h.1 (occ_ext e a),fun a => h.2.1 (occ_ext e a),
    fun a => h.2.2.1 (occ_ext e a),fun a => h.2.2.2 (occ_ext e a)⟩

theorem delta (l : List C) (x : C) (h : l.Nodup) (m : x ∈ l)
    (p q : C → Bool) (e : ∀ y, x ≠ y → p y = q y) :
    l.countP p + (q x).toNat = l.countP q + (p x).toNat := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp m with rfl|m
    · have ce : l.countP p = l.countP q := List.countP_congr (fun z hz => by rw [e z (by grind)])
      rw [ce]
      cases h1 : p x <;> cases h2 : q x <;> simp <;> omega
    · rw [e y (by grind)]
      have := ih b m
      omega


theorem update (act : Legal s x c) :
    left (put s x c) + (un s c).toNat = left s + (un (put s x c) c).toNat := by
  apply (delta palette c (by decide) (range_mem _) (un s) (un (put s x c)) ?_).symm
  intro d ne
  apply Bool.eq_iff_iff.mpr
  simp [un_iff,Unused,occ_put s x c act.1,ne]

theorem drops (act : Legal s x c) (r : kind x = 2 ∨ kind x = 4) (u : Unused s c) :
    left (put s x c) + 1 = left s := by
  have n : un (put s x c) c = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have g := un_iff.mp h
    rcases r with r|r
    · exact g.2.2.1 ⟨_,r,by simp [put]⟩
    exact g.2.2.2 ⟨_,r,by simp [put]⟩
  simpa [n,un_iff.mpr u] using update act

theorem same (act : Legal s x c) (r : kind x ≠ 1) (q : kind x ≠ 8)
    (h : (kind x = 2 ∨ kind x = 4) → ¬Unused s c) : left (put s x c) = left s := by
  have eq : un (put s x c) c = un s c := by
    apply Bool.eq_iff_iff.mpr
    rw [un_iff,un_iff]
    refine ⟨unused_back (extends_move ⟨_,_,act,rfl⟩),fun g => ?_⟩
    have m : kind x ≠ 2 ∧ kind x ≠ 4 := ⟨fun a => h (.inl a) g,fun a => h (.inr a) g⟩
    simpa [Unused,occ_put s x c act.1,r,q,m.1,m.2] using g
  have := update act;rw [eq] at this;omega
end Zhu.Six
