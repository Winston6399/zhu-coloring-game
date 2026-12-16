import Lean.Masks
import Lean.Tree
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem afterReply {f : Mark} (j : V) :
    Trees.countP (fun i => f i || inT i j) ≤ Trees.countP f + 1 := by
  suffices ∀ u : List (Fin 9), u.Nodup →
      u.countP (fun i => f i || inT i j) ≤ u.countP f + 1 from this Trees (by native_decide)
  intro u
  induction u with
  | nil => simp
  | cons a u ih =>
    intro nd
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,List.countP_cons]
    by_cases e : inT a j = true
    · have eq : u.countP (fun i => f i || inT i j) = u.countP f := by
        apply List.countP_congr
        intro i hi
        have ne : inT i j ≠ true := fun g => no ((onlyT _ _ _ g e) ▸ hi)
        simp [ne]
      rw [eq];split <;> split <;> omega
    · have := ih ok
      simp only [Bool.eq_false_iff.mpr e,Bool.or_false]
      split <;> omega

theorem bridge (o : Model s z f l) {c q p x y}
    (plan : Plan s p q c x y)
    (cond : (z.t < 6 ∧ has (f c) 128 = false) ∧
      (has (f c) 16 = false ∨ z.w < 2))
    (g : has (f c) 3 = false)
    (nq : ∀ t, Ext s t → Proper t → ¬occurs t 1 q ∧ ¬occurs t 2 q) :
    ¬Wins true s := by
  intro w
  have avoid : ∃ d : Option (Fin 9), (∀ i, d = some i → mark s i = true) ∧
      (∀ y i, kind y = 16 → s y = some c → inT i y → d = some i) ∧
      (d ≠ none → z.w < 2) := by
    by_cases e : occurs s 16 c
    · have hh := (o.exacts c 16 (by decide)).mpr e
      obtain ⟨x,kx,sx⟩ := e
      obtain ⟨i,ix⟩ := ring_group x kx
      refine ⟨some i,?_,?_,fun _ => cond.2.resolve_left (by rw [hh];decide)⟩
      · rintro j h
        have eq := Option.some.inj h
        subst j
        exact hit_iff.mpr ⟨x,ix,by simp [sx]⟩
      · intro y j ky sy jy
        have eq := o.once c cond.1.2 x y kx ky sx sy
        subst y
        exact congrArg some (onlyT x i j ix jy)
    · exact ⟨none,(fun _ r => nomatch r),fun y _ a b _ => False.elim (e ⟨y,a,b⟩),
        fun r => False.elim (r rfl)⟩
  obtain ⟨d,md,ban,small⟩ := avoid
  have enough : busy s < vertices.countP (viable (mark s) d) := by
    have ub : Trees.countP (mark s) + busy s ≤ z.t := o.space.1
    have lb := o.load
    have lim := cond.1.1
    rcases (design (mark s)).2 d md with alt|⟨e,alt⟩
    · omega
    · have := small e
      omega
  obtain ⟨r,br,h0,skip,le⟩ := select_broad enough
  obtain ⟨out,ad,link⟩ := beacon_ok r br
  have lg : Legal s r c := by
    refine ⟨h0,?_⟩
    intro u adjy h
    rw [has3] at g
    rcases ad u adjy with v|v|⟨v,j,a,cv⟩
    · have := (o.exacts c 1 (by decide)).mpr ⟨u,v,h⟩;grind
    · have := (o.exacts c 2 (by decide)).mpr ⟨u,v,h⟩;grind
    rw [skip j (ban u j v h a)] at cv
    contradiction
  obtain ⟨a,na⟩ := freshT o.space (by omega)
  have nr : r ≠ root a := by
    intro eq
    have := out a
    rw [eq,(root_ok a).1] at this
    contradiction
  obtain ⟨t,⟨j,m,_,rfl⟩,e,pt,pc,wt⟩ := pair_move w _ _ lg o.ok (root a)
    (untouched na (root_ok a).1) nr
  refine paired (plan.ext e) pt (nq _ e pt)
    (fun i => restrictBy (mark s) r i || inT i j) ?_ ?_ wt
  · exact Nat.le_trans (afterReply j) (by omega)
  · intro i hi
    simp only [restrictBy,Bool.or_eq_false_iff,Bool.not_eq_false'] at hi
    exact ⟨afterTwo (unmarked hi.1.1) (fun _ a => a) (out i) hi.2,
       fun _ => ⟨r,pc,link i hi.1.2⟩⟩

theorem planned (o : Model s z f l) (lt : z.t < 7) {v x y p q}
    (h : checkPlan z v x y p q = true) : ¬Wins true s := by
  simp only [checkPlan,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hp⟩,hq⟩,⟨⟨⟨hh,vx⟩,vy⟩,w3⟩⟩,cond⟩,
    ⟨⟨kv,kx⟩,ky⟩⟩,⟨⟨⟨⟨rp,px⟩,py⟩,pv⟩,pq⟩⟩,⟨⟨⟨⟨qx,qy⟩,kq⟩,q3⟩,qc⟩⟩,cov⟩
  rw [atIdx o v hv] at w3 cond
  rw [atIdx o q hq] at q3 qc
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
    · apply bridge o plan (by simpa [eq] using cond) w3
      intro u et pu
      rcases qc with (bad|⟨a,b⟩)|r
      · contradiction
      · rw [o.u] at a;rw [o.a] at b
        rw [has3,Bool.or_eq_false_iff] at q3
        constructor
        · intro g
          exact Bool.false_ne_true (q3.1.symm.trans ((o.exacts _ 1 (by decide)).mpr (frozen a et g)))
        · intro g
          exact Bool.false_ne_true (q3.2.symm.trans ((o.exacts _ 2 (by decide)).mpr (frozen b et g)))
      exact sealSat (o.sat _ r) et pu
  refine ⟨apart o vx,apart o vy,apart o qx,apart o qy,?_,?_,?_⟩
  · intro u et pu
    exact ⟨protectR o p hp rp et pu,apart o pv,apart o px,apart o py,apart o pq⟩
  · rintro u et pu d (rfl|rfl|rfl|rfl)
    · exact protectK o hh x hx kx et pu
    · exact protectK o hh y hy ky et pu
    · exact protectK o hh v hv kv et pu
    · exact protectK o hh q hq kq et pu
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
