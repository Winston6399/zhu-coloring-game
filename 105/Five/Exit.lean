import Five.Dead
import Five.Split
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}
def idx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) : Fin k :=
  l[i]'(by simpa [o.cs] using hi)

theorem atIdx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) :
    code z i = f (idx o i hi) := index o i (by simpa [o.cs] using hi)

theorem apart (o : Model s z f l) {i j} {a : i < z.cs.length} {b : j < z.cs.length}
    (ne : i ≠ j) : idx o i a ≠ idx o j b :=
  fun e => ne (injIdx o.cols (by simpa [o.cs] using a) (by simpa [o.cs] using b) e)


theorem fixedBan (o : Model s z f l) {c : Fin k} {j m : Nat}
    (lo : has 256 m = false) (nj : ∀ y, kind y = j → has (tag y) 31)
    (adjm : ∀ y w, kind y = j → has (tag w) m → adj y w)
    (n : has (f c) 31 = false) (g : room s j = 0 ∨ has (f c) m)
    (e : Ext s t) (pt : Proper t) : ¬occurs t j c := by
  rintro ⟨y,r,h⟩
  rcases g with r0|seen
  · have ex : s y ≠ none := fun q => Nat.ne_of_gt ((room_pos s j).mpr ⟨y,r,q⟩) r0
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp ex
    have : d = c := Option.some.inj ((e _ _ hd).symm.trans h)
    subst d; exact notSeen o n (nj y r) (by decide) hd
  obtain ⟨w,a,b⟩ := (o.flags c m lo).mp seen
  exact pt _ _ _ (adjm y w r a) h (e _ _ b)

theorem guarded (o : Model s z f l) {i} (hi : i < z.cs.length) (hk : keep z i = true)
    (hh : z.h = 0) :
    let c := idx o i hi
    has (f c) 31 = false ∧ ¬occurs s 1 c ∧
    ¬occurs s 2 c ∧
    ∀ t, Ext s t → Proper t → (¬occurs t 8 c ∧ ¬occurs t 16 c) ∧ ¬occurs t 4 c := by
  simp only [keep,atIdx o i hi,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    beq_iff_eq,o.d,o.e] at hk
  obtain ⟨⟨n,d⟩,b⟩ := hk
  rw [o.h] at hh
  refine ⟨n,?_,?_,fun t e pt => ⟨⟨?_,?_⟩,?_⟩⟩
  · rintro ⟨w,h,g⟩
    exact notSeen o n ((show ∀ w, kind w = 1 → has (tag w) 31 by native_decide) w h) (by decide) g
  · rintro ⟨w,h,g⟩
    exact notSeen o n ((show ∀ w, kind w = 2 → has (tag w) 31 by native_decide) w h) (by decide) g
  · exact fixedBan o (j:=8) (m:=32) (by decide) (by native_decide) (by native_decide) n d e pt
  · exact fixedBan o (j:=16) (m:=0) (by decide) (by native_decide) (by native_decide) n (.inl hh) e pt
  · exact fixedBan o (j:=4) (m:=128) (by decide) (by native_decide) (by native_decide) n b e pt

theorem directOK (o : Model s z f l) {i} (hi : i < z.cs.length) (a : direct z i)
    (low : has (f (idx o i hi)) 31 = false) : Legal s 41 (idx o i hi) := by
  simp only [direct,atIdx o i hi,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',o.hy] at a
  apply hybridLegal
  · cases e : s 41 <;> simp [e] at *
  · rintro ⟨w,h,g⟩
    exact notSeen o low ((show ∀ w, kind w = 1 → has (tag w) 31 by native_decide) w h) (by decide) g
  · rintro ⟨w,h,g⟩
    exact notSeen o low ((show ∀ w, kind w = 2 → has (tag w) 31 by native_decide) w h) (by decide) g
  · rintro ⟨w,h,g⟩
    exact notSeen o low ((show ∀ w, kind w = 4 → has (tag w) 31 by native_decide) w h) (by decide) g
  intro h
  exact Bool.false_ne_true (a.2.symm.trans ((o.exacts _ 32 (by decide)).mpr h))

theorem planned (o : Model s z f l) {v x y p q} (resource : Fresh s ∨ (direct z v ∧ paid z ≤ 5))
    (same : q = v) (h : checkPlan z v x y p q = true) : ¬Wins true s := by
  simp only [checkPlan,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hp⟩,hq⟩,⟨⟨⟨⟨hh,vx⟩,vy⟩,qx⟩,qy⟩⟩,
    ⟨⟨kv,kq⟩,_⟩⟩,⟨⟨⟨⟨rp,px⟩,py⟩,pv⟩,pq⟩⟩,cov⟩
  obtain ⟨low,uv,av,sv⟩ := guarded o hv kv hh
  obtain ⟨_,_,_,sq⟩ := guarded o hq kq hh
  suffices plan : Plan s (idx o p hp) (idx o q hq) (idx o v hv) (idx o x hx) (idx o y hy) by
    subst q
    rcases resource with fresh|⟨dr,ct⟩
    · exact descend plan o.ok rfl av (fun t e pt => (sv t e pt).2) uv fresh
    exact late o.ok plan uv av (fun t e pt => (sv t e pt).2) (Nat.le_trans o.budget ct) (directOK o hv dr low)
  · refine ⟨apart o vx,apart o vy,apart o qx,apart o qy,?_,?_,?_⟩
    · intro t e pt
      simp only [removable,atIdx o p hp,Bool.and_eq_true,Bool.or_eq_true,
        beq_iff_eq,Bool.not_eq_true',o.u] at rp
      refine ⟨?_,apart o pv,apart o px,apart o py,apart o pq⟩
      rintro ⟨w,r,g⟩
      rcases rp.2 with r0|seen
      · have ex : s w ≠ none := fun b => Nat.ne_of_gt ((room_pos s 1).mpr ⟨w,r,b⟩) r0
        obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp ex
        have : d = idx o p hp := Option.some.inj ((e _ _ hd).symm.trans g)
        subst d
        exact notSeen o rp.1 ((per w 1 (by decide)).mpr r) (by decide) hd
      obtain ⟨b,ab,hb⟩ := (o.flags _ _ (by decide)).mp seen
      exact pt _ _ _ ((show ∀ w b, kind w = 1 → has (tag b) 216 → adj w b by native_decide)
        _ _ r ab) g (e _ _ hb)
    · rintro t e pt c (rfl|rfl)
      · exact (sv t e pt).1
      · exact (sq t e pt).1
    intro c
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
    have le : i < z.cs.length := by simpa [o.cs] using hi
    have g := cov i (List.mem_range.mpr le)
    rw [atIdx o i le,has24,Bool.or_eq_true] at g
    rcases g with (((((u|u)|rfl)|rfl)|rfl)|rfl)|rfl
    · exact .inl ((o.exacts _ 8 (by decide)).mp u)
    · exact .inr (.inl ((o.exacts _ 16 (by decide)).mp u))
    all_goals simp [idx]

theorem useTree (o : Model s z f l) (fresh : Fresh s) (g : treeExit z) : ¬ Wins true s := by
  simp only [treeExit,List.any_eq_true] at g
  obtain ⟨_,_,_,_,r⟩ := g
  exact planned o (.inl fresh) rfl r

theorem useEdge (o : Model s z f l) (lt : z.t < 7) (g : edgeExit z) : ¬Wins true s := by
  simp only [edgeExit,Bool.and_eq_true,List.any_eq_true] at g
  obtain ⟨_,v,_,p,_,r⟩ := g
  generalize (List.find? _ _).getD 0 = x at r
  simp only [checkEdge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at r
  obtain ⟨⟨⟨⟨hv,hp⟩,hx⟩,⟨⟨hu,nv⟩,np⟩⟩,cov⟩ := r
  rw [atIdx o v hv, show 5 = (1 ||| 4 : Nat) by decide,has_join,Bool.or_eq_false_iff] at nv
  rw [atIdx o p hp] at np
  have bound := o.space
  unfold Space at bound
  obtain ⟨a,b,ab,fa,fb⟩ := chooseTwo (fun i => hit s (inT i)) (by change used s ≤ 6;omega)
  have fresh (i) (h : hit s (inT i) ≠ true) : hit s (sector i) ≠ true := by
    intro t
    obtain ⟨j,hi,hj⟩ := hit_iff.mp t
    exact h (hit_iff.mpr ⟨_,sub hi,hj⟩)
  apply edgeAttack (v:=idx o v hv) (p:=idx o p hp) (x:=idx o x hx) o.ok a b ab (fresh _ fa) (fresh _ fb)
  · intro u;exact Bool.false_ne_true (nv.1.symm.trans ((o.exacts _ 1 (by decide)).mpr u))
  · intro u;exact Bool.false_ne_true (nv.2.symm.trans ((o.exacts _ 4 (by decide)).mpr u))
  · rintro t e ⟨w,k,g⟩
    rw [o.u] at hu
    have ex : s w ≠ none := fun b => Nat.ne_of_gt ((room_pos s 1).mpr ⟨w,k,b⟩) hu
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp ex
    have : d = idx o p hp := Option.some.inj ((e _ _ hd).symm.trans g)
    subst d
    exact notSeen o np ((per w 1 (by decide)).mpr k) (by decide) hd
  intro c
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have le : i < z.cs.length := by simpa [o.cs] using hi
  have h := cov i (List.mem_range.mpr le)
  rw [atIdx o i le,has24,Bool.or_eq_true] at h
  rcases h with (((u|u)|rfl)|rfl)|rfl
  · exact .inl ((o.exacts _ 8 (by decide)).mp u)
  · exact .inr (.inl ((o.exacts _ 16 (by decide)).mp u))
  all_goals simp [idx]

theorem splitGeneral {v p q x : Fin k} (sp : Proper s)
    (support : Fresh s ∨ ∃ n, 0 < n ∧ Backed s v n)
    (na : ¬occurs s 2 v) (nu : ¬occurs s 1 v)
    (bq : ∀ t, Ext s t → ¬occurs t 1 q) (bp : ∀ t, Ext s t → ¬occurs t 1 p)
    (dif : q ≠ p)
    (cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = q ∨ c = p ∨ c = x) :
    ¬Wins true s := by
  rcases support with fresh|⟨n,pos,bk⟩
  · exact splitAttack sp fresh na nu bq bp dif cover
  obtain ⟨z,rt,⟨a,b,ab,⟨sa,ha⟩,⟨sb,hb⟩⟩,_⟩ := bk pos
  by_cases ok : ¬occurs s 4 q
  · exact splitPair sp a b ab ha hb (bq _ (selfExt s)) ok bp z rt sa sb cover
  have ep : ¬occurs s 4 p := by
    obtain ⟨i,hi,ci⟩ := Classical.byContradiction ok
    rintro ⟨j,hj,cj⟩
    have sameE : ∀ i j, kind i = 4 → kind j = 4 → i = j := by native_decide
    rw [sameE i j hi hj] at ci
    exact dif (Option.some.inj (ci.symm.trans cj))
  apply splitPair (x:=x) sp a b ab ha hb (bp _ (selfExt s)) ep bq z rt sa sb
  intro c
  have := cover c
  grind

theorem splitSound (o : Model s z f l) {v q p x} (res : paid z ≤ 4 ∨ prior z v)
    (r : checkSplit z v q p x) : ¬ Wins true s := by
  simp only [checkSplit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at r
  obtain ⟨⟨⟨⟨⟨hv,hq⟩,hp⟩,hx⟩,⟨⟨⟨⟨hu,nv⟩,nq⟩,np⟩,dif⟩⟩,cov⟩ := r
  rw [atIdx o v hv, show 3 = (1 ||| 2 : Nat) by decide,has_join,Bool.or_eq_false_iff] at nv
  rw [atIdx o q hq] at nq
  rw [atIdx o p hp] at np
  have ban (c) (free : has (f c) 1 = false) : ∀ t, Ext s t → ¬occurs t 1 c := by
    rintro t e ⟨w,k,g⟩
    rw [o.u] at hu
    have ex : s w ≠ none := fun b => Nat.ne_of_gt ((room_pos s 1).mpr ⟨w,k,b⟩) hu
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp ex
    have : d = c := Option.some.inj ((e _ _ hd).symm.trans g)
    subst d
    exact notSeen o free ((per w 1 (by decide)).mpr k) (by decide) hd
  refine splitGeneral (v:=idx o v hv) (x:=idx o x hx) o.ok ?_ ?_ ?_ (ban _ nq) (ban _ np) (apart o dif) ?_
  · rcases res with b|b
    · exact .inl (freshPair (Nat.le_trans o.budget b))
    simp only [prior,Bool.and_eq_true,decide_eq_true_eq,atIdx o v hv] at b
    exact .inr ⟨_,b.1,o.backed _ b.2⟩
  · intro u;exact Bool.false_ne_true (nv.2.symm.trans ((o.exacts _ 2 (by decide)).mpr u))
  · intro u;exact Bool.false_ne_true (nv.1.symm.trans ((o.exacts _ 1 (by decide)).mpr u))
  intro c
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have le : i < z.cs.length := by simpa [o.cs] using hi
  have h := cov i (List.mem_range.mpr le)
  rw [atIdx o i le,has24,Bool.or_eq_true] at h
  rcases h with ((((u|u)|rfl)|rfl)|rfl)|rfl
  · exact .inl ((o.exacts _ 8 (by decide)).mp u)
  · exact .inr (.inl ((o.exacts _ 16 (by decide)).mp u))
  all_goals simp [idx]

theorem useSplit (o : Model s z f l) (g : splitExit z) : ¬ Wins true s := by
  simp only [splitExit,Bool.and_eq_true,List.any_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨_,_,_,res,ch⟩ := g
  exact splitSound o res ch

theorem currentOK (o : Model s z f l) {v p x y : Nat} (a : current z v p x y) :
    ∃ (hv : v < z.cs.length) (hp : p < z.cs.length),
      has (f (idx o v hv)) 31 = false ∧
      ∃ i j, Instant s (idx o p hp) (idx o v hv) (idx o v hv) i j := by
  simp only [current,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at a
  obtain ⟨⟨⟨⟨⟨⟨hv,hp⟩,hx⟩,hy⟩,⟨⟨hh,n⟩,d⟩⟩,⟨⟨⟨⟨⟨np,pv⟩,px⟩,py⟩,vx⟩,vy⟩⟩,cov⟩ := a
  rw [atIdx o p hp] at np
  rw [atIdx o v hv] at n d
  rw [o.h] at hh
  rw [o.d] at d
  refine ⟨hv,hp,n,idx o x hx,idx o y hy,apart o vx,apart o vy,apart o vx,apart o vy,
    ⟨?_,apart o pv,apart o px,apart o py,apart o pv⟩,?_,?_⟩
  · intro g; exact Bool.false_ne_true (np.symm.trans ((o.exacts _ 1 (by decide)).mpr g))
  · intro t e pt c hc
    have eq : c = idx o v hv := hc.elim id id
    subst c
    exact ⟨fixedBan o (j:=8) (m:=32) (by decide) (by native_decide) (by native_decide) n d e pt,
      fixedBan o (j:=16) (m:=0) (by decide) (by native_decide) (by native_decide) n (.inl hh) e pt⟩
  intro c
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have le : i < z.cs.length := by simpa [o.cs] using hi
  have g := cov i (List.mem_range.mpr le)
  rw [atIdx o i le,has24,Bool.or_eq_true] at g
  rcases g with ((((u|u)|rfl)|rfl)|rfl)|rfl
  · exact .inl ((o.exacts _ 8 (by decide)).mp u)
  · exact .inr (.inl ((o.exacts _ 16 (by decide)).mp u))
  all_goals simp [idx]

theorem durable (o : Model s z f l) {p : Nat} (hp : p < z.cs.length) (rp : removable z p)
    {v x y} (inst : Instant s (idx o p hp) v v x y) : After s v := by
  apply Plan.after (p:=idx o p hp) (x:=x) (y:=y)
  refine ⟨inst.vx,inst.vy,inst.qx,inst.qy,?_,inst.keep,inst.cover⟩
  intro t e pt
  refine ⟨?_,inst.ban.2⟩
  simp only [removable,atIdx o p hp,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,Bool.not_eq_true',o.u] at rp
  rintro ⟨w,r,g⟩
  rcases rp.2 with r0|seen
  · have ex : s w ≠ none := fun b => Nat.ne_of_gt ((room_pos s 1).mpr ⟨w,r,b⟩) r0
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp ex
    have : d = idx o p hp := Option.some.inj ((e _ _ hd).symm.trans g)
    subst d
    exact inst.ban.1 ⟨_,r,hd⟩
  obtain ⟨b,ab,hb⟩ := (o.flags _ _ (by decide)).mp seen
  exact pt _ _ _ ((show ∀ w b, kind w = 1 → has (tag b) 216 → adj w b by native_decide)
    _ _ r ab) g (e _ _ hb)

theorem useHybrid (o : Model s z f l) (g : hybridExit z) : ¬Wins true s := by
  simp only [hybridExit,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    bne_iff_ne] at g
  obtain ⟨v,_,test⟩ := g
  rcases test with ⟨⟨dr,lim⟩,p,_,a⟩|⟨res,p,_,np,alt⟩
  · exact planned o (.inr ⟨dr,lim⟩) rfl a
  obtain ⟨hv,hp,n,x,y,inst⟩ := currentOK o np
  have aft : After s (idx o v hv) := by
    rcases alt with r|⟨q,_,diff,nq⟩
    · exact durable o hp r inst
    obtain ⟨_,_,_,_,_,inst2⟩ := currentOK o nq
    exact adaptive inst2 inst (apart o diff)
  rcases res with pr|⟨dr,lim⟩
  · simp only [prior,Bool.and_eq_true,decide_eq_true_eq,atIdx o v hv] at pr
    apply assisted o.ok aft (o.backed _ pr.2) pr.1
    · rintro ⟨w,h,u⟩
      exact notSeen o n ((show ∀ w, kind w = 1 → has (tag w) 31 by native_decide) w h) (by decide) u
    rintro ⟨w,h,u⟩
    exact notSeen o n ((show ∀ w, kind w = 4 → has (tag w) 31 by native_decide) w h) (by decide) u
  exact hybrid o.ok aft (reserve (.inl (Nat.le_trans o.budget lim))) (directOK o hv dr n)

end Zhu.Control
