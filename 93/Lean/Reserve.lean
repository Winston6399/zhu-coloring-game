import Lean.Masks
import Lean.Tree
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem planned (o : Model s z f l) (lt : z.t < 7) {v x y p q}
    (h : checkPlan z v x y p q = true) : ¬Wins true s := by
  simp only [checkPlan,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hp⟩,hq⟩,⟨⟨⟨hh,vx⟩,vy⟩,w3⟩⟩,cond⟩,
    ⟨⟨kv,kx⟩,ky⟩⟩,⟨⟨⟨⟨rp,px⟩,py⟩,pv⟩,pq⟩⟩,⟨⟨⟨⟨qx,qy⟩,kq⟩,q3⟩,qc⟩⟩,cov⟩
  rw [atIdx o v hv] at w3
  rw [atIdx o q hq] at q3 qc cond
  suffices plan : Plan s (idx o p hp) (idx o q hq) (idx o v hv) (idx o x hx) (idx o y hy) by
    by_cases eq : q = v
    · subst q
      rw [has3,Bool.or_eq_false_iff] at w3
      have miss : ¬occurs s 1 (idx o v hv) ∧ ¬occurs s 2 (idx o v hv) := by
        have a := ext_mask o (idx o v hv)
        grind
      have le : Trees.countP (mark s) ≤ 6 := by
        change used s ≤ 6
        have := o.space.1
        omega
      exact paired plan o.ok miss _ le (fun _ e => ⟨unmarked e,fun h => False.elim (h rfl)⟩)
    · obtain ⟨⟨badge,_⟩,lim⟩ := cond.resolve_left eq
      obtain ⟨_,r,br,paint,le⟩ := o.badge _ badge
      have cnt : Trees.countP (restrictBy (mark s) r) ≤ 6 := by
        by_cases one : z.g = 1 <;> simp [one] at lim le <;> omega
      rw [has3,Bool.or_eq_false_iff] at w3
      have miss : ¬occurs s 1 (idx o v hv) ∧ ¬occurs s 2 (idx o v hv) := by
        have a := ext_mask o (idx o v hv)
        grind
      refine paired plan o.ok miss _ cnt ?_
      intro i he
      simp [restrictBy] at he
      exact ⟨unmarked he.1,fun _ => ⟨r,paint,(beacon_ok _ br).2.2 i he.2⟩⟩
  refine ⟨apart o vx,apart o vy,apart o qx,apart o qy,?_,?_,?_⟩
  · intro u et pu
    exact ⟨protectR o p hp rp et pu,apart o pv,apart o px,apart o py,apart o pq⟩
  · intro u et pu
    exact protectK o hh v hv kv et pu
  intro c
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have le : i < z.cs.length := by simpa [o.cs] using hi
  have g := cov i (List.mem_range.mpr le)
  rw [atIdx o i le,has12,Bool.or_eq_true] at g
  rcases g with (((((u|u)|rfl)|rfl)|rfl)|rfl)|rfl
  · exact .inl (((o.exacts _ 4 (by decide)).mp u))
  · exact .inr (.inl (((o.exacts _ 8 (by decide)).mp u)))
  all_goals simp [idx]

theorem useTree (o : Model s z f l) (lt : z.t < 7) (g : treeExit z) : ¬ Wins true s := by
  simp only [treeExit,List.any_eq_true] at g
  obtain ⟨_,_,_,_,r⟩ := g
  exact planned o lt r
end Zhu.Control
