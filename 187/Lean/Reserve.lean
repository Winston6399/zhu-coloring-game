import Lean.Masks
import Lean.Tree
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem reserve (o : Model s z f l) (lt : z.t < 7) {c}
    (g : has (f c) 3 = false)
    (cond : (z.u = 0 ∧ z.a = 0) ∨ has (f c) 64 = true ∨
      z.t+z.g < 3 * max 1 z.t ∧ max 1 z.t + 1 < 7)
    (w : Wins true s) :
    ∃ t, Ext s t ∧ Proper t ∧ Wins true t ∧ (∃ a, hit t (inT a) ≠ true) ∧
      ∀ u, Ext t u → Proper u → ¬occurs u 1 c ∧ ¬occurs u 2 c := by
  rcases cond with ⟨a,b⟩|h|⟨a,b⟩
  · refine ⟨s,selfExt s,o.ok,w,freshT o.space lt,?_⟩
    rw [o.u] at a; rw [o.a] at b
    rw [has3,Bool.or_eq_false_iff] at g
    intro u e _
    constructor
    · intro q
      exact Bool.false_ne_true (g.1.symm.trans ((o.exacts _ 1 (by decide)).mpr (frozen a e q)))
    · intro q
      exact Bool.false_ne_true (g.2.symm.trans ((o.exacts _ 2 (by decide)).mpr (frozen b e q)))
  · exact ⟨s,selfExt s,o.ok,w,freshT o.space lt,fun _ => sealSat (o.sat c h)⟩
  obtain ⟨i,j,fr,lo⟩ := freshL o.space (by omega) a
  have act := pickSat o g i j fr
  have v := leaf_kind i j 0
  have ne : satV i j ≠ ringV i j 0 := by grind
  obtain ⟨_,⟨u,d,_,rfl⟩,e,pt,r,wt⟩ := pair_move w _ _ act o.ok (ringV i j 0)
    (untouched fr v.2.2.1) ne
  exact ⟨_,e,pt,wt,freshT (any_step (sat_step o.space i j c lo) u d) b,
    fun _ => sealSat ⟨_,v.2.1,r⟩⟩

theorem planned (o : Model s z f l) (lt : z.t < 7) {v x y p q}
    (h : checkPlan z v x y p q = true) : ¬Wins true s := by
  simp only [checkPlan,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hp⟩,hq⟩,⟨⟨⟨hh,vx⟩,vy⟩,w3⟩⟩,cond⟩,
    ⟨⟨kv,kx⟩,ky⟩⟩,⟨⟨⟨⟨rp,px⟩,py⟩,pv⟩,pq⟩⟩,⟨⟨⟨⟨qx,qy⟩,kq⟩,q3⟩,qc⟩⟩,cov⟩
  rw [atIdx o v hv] at w3 cond
  rw [atIdx o q hq] at q3 qc
  intro w
  obtain ⟨t,e,pt,wt,fr,sv⟩ := reserve o lt w3 (or_assoc.mp cond) w
  suffices Plan t (idx o p hp) (idx o q hq) (idx o v hv) (idx o x hx) (idx o y hy) from
    descend this pt fr wt
  refine ⟨apart o vx,apart o vy,apart o qx,apart o qy,?_,?_,?_,?_⟩
  · intro u et pu
    exact ⟨protectR o p hp rp (trans e et) pu,apart o pv,apart o px,apart o py,apart o pq⟩
  · rintro u et pu d (rfl|rfl)
    · exact sv _ et pu
    rcases qc with (eq|⟨a,b⟩)|r
    · subst q;exact sv _ et pu
    · rw [o.u] at a;rw [o.a] at b
      rw [has3,Bool.or_eq_false_iff] at q3
      constructor
      · intro g
        exact Bool.false_ne_true (q3.1.symm.trans ((o.exacts _ 1 (by decide)).mpr (frozen a (trans e et) g)))
      · intro g
        exact Bool.false_ne_true (q3.2.symm.trans ((o.exacts _ 2 (by decide)).mpr (frozen b (trans e et) g)))
    exact sealSat (o.sat _ r) (trans e et) pu
  · rintro u et pu d (rfl|rfl|rfl|rfl)
    · exact protectK o hh x hx kx (trans e et) pu
    · exact protectK o hh y hy ky (trans e et) pu
    · exact protectK o hh v hv kv (trans e et) pu
    · exact protectK o hh q hq kq (trans e et) pu
  intro c
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have le : i < z.cs.length := by simpa [o.cs] using hi
  have g := cov i (List.mem_range.mpr le)
  rw [atIdx o i le,has12,Bool.or_eq_true] at g
  rcases g with (((((u|u)|rfl)|rfl)|rfl)|rfl)|rfl
  · exact .inl (occ_ext e ((o.exacts _ 4 (by decide)).mp u))
  · exact .inr (.inl (occ_ext e ((o.exacts _ 8 (by decide)).mp u)))
  all_goals simp [idx]

theorem useTree (o : Model s z f l) (lt : z.t < 7) (g : treeExit z) : ¬ Wins true s := by
  simp only [treeExit,List.any_eq_true] at g
  obtain ⟨_,_,_,_,r⟩ := g
  exact planned o lt r
end Zhu.Control
