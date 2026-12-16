import Lean.Capacity
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 7} {l : Fin 2} {i : Fin 6}

theorem safeThird (h : Slots t) (i : Fin 6) (w : t (ringV a l i) = some c)
    (n : ¬occurs t 1 c) : Stable t a l := by
  apply thirdSafe h.toBase h.twoU w n
  have r : occurs t 16 c := ⟨_,(leaf_kind a l i).1,w⟩
  apply Classical.byContradiction
  intro m
  exact (h.clean c ⟨n,fun q => no_seen h.ok q (by decide) (j:=16) (by decide) r,
    m,fun q => no_seen h.ok q (by decide) (j:=16) (by decide) r⟩).1 r

theorem restore (h : Slots s) (g : Healthy s) (act : Legal s x c)
    (n : ∀ a l i, x = ringV a l i → Virgin s a l → ¬occurs s 1 c)
    (ht : Slots t) (e : Ext (put s x c) t)
    (keep : ∀ a l, Virgin (put s x c) a l → Virgin t a l) : Healthy t := by
  have mv : Move s (put s x c) := ⟨_,_,act,rfl⟩
  have et := trans (extends_move mv) e
  intro a l
  rcases g a l with v|v
  · by_cases y : ∃ i, x = ringV a l i
    · obtain ⟨i,rfl⟩ := y
      exact .inr (safeThird ht i (e _ _ (by simp [put])) (fun u => n a l i rfl v (frozen h.u0 et u)))
    exact .inl (keep a l (fun i => by simp [put,show x ≠ ringV a l i from fun q => y ⟨i,q⟩,v i]))
  exact .inr (stable_ext v et)

def Answer (t : Board6) := ∃ u, Move t u ∧ Slots u ∧ Healthy u
theorem opposite (h : Slots s) (g : Healthy s) (v : Virgin s a l)
    (act : Legal s (ringV a l i) c) (u : occurs s 1 c) :
    Answer (put s (ringV a l i) c) := by
  obtain ⟨d,w,ne⟩ : ∃ d, occurs s 1 d ∧ c ≠ d := by
    obtain ⟨d,p,n⟩ := h.twoU
    by_cases z : c = 0
    · exact ⟨d,p,by grind⟩
    exact ⟨0,h.zero,z⟩
  let t := put s (ringV a l i) c
  have m : Move s t := ⟨_,_,act,rfl⟩
  have jt := (leaf_kind a l i).1
  have ht : Slots t := quiet h act (by omega) (by omega)
    (fun q => False.elim (q.1 (occ_ext (extends_move m) u)))
  have opp := geomOpp a l i
  have lg : Legal t (ringV a l (i+3)) d := by
    refine rim (protectedU ht.ok (occ_ext (extends_move m) w)) (by simp [t,put,opp.1,v _]) ?_
    intro j _
    simp [t,put,v j,ne]
  let b := put t (ringV a l (i+3)) d
  have r : Move t b := ⟨_,_,lg,rfl⟩
  have jb := (leaf_kind a l (i+3)).1
  have e := trans (extends_move m) (extends_move r)
  refine ⟨b,r,quiet ht lg (by omega) (by omega) (fun q => False.elim (q.1 (occ_ext e w))),?_⟩
  intro f j
  by_cases eq : a = f ∧ l = j
  · obtain ⟨rfl,rfl⟩ := eq
    exact .inr (oppSafe (a:=a) (l:=l) (i:=i) (occ_ext e u) (occ_ext e w) ne
      (extends_move r _ _ (by simp [t,put])) (by simp [b,put]))
  rcases g f j with z|z
  · left;intro k
    have no (p) : ringV a l p ≠ ringV f j k := by
      intro q;obtain ⟨a,b,_⟩ := uniqueRing _ _ _ _ _ _ q;exact eq ⟨a,b⟩
    simp [b,t,put,no,z k]
  exact .inr (stable_ext z e)

theorem answer (h : Slots s) (g : Healthy s) (act : Legal s x c) (ev : blanks s % 2 = 0) :
    Answer (put s x c) := by
  let t := put s x c
  have mv : Move s t := ⟨_,_,act,rfl⟩
  by_cases z : ∃ a l i, x = ringV a l i ∧ Virgin s a l ∧ occurs s 1 c
  · obtain ⟨a,l,i,rfl,v,u⟩ := z
    exact opposite h g v act u
  have n : ∀ a l i, x = ringV a l i → Virgin s a l → ¬occurs s 1 c :=
    fun a l i e v u => z ⟨a,l,i,e,v,u⟩
  by_cases pos : 0 < left t
  · obtain ⟨y,d,lg,r,hb⟩ := chooseSlot h act pos
    have m : Move t (put t y d) := ⟨_,_,lg,rfl⟩
    refine ⟨_,m,hb,restore h g act n hb (extends_move m) ?_⟩
    intro a l v i
    have j := (leaf_kind a l i).1
    have ne : y ≠ ringV a l i := by intro e;rw [←e] at j;omega
    simp [put,ne,t,v i]
  have ht := zeroSlots (h.toSetup.more mv) (by omega)
  have gt := restore h g act n ht (selfExt t) (fun _ _ v => v)
  have odd : blanks t % 2 = 1 := by
    have r : blanks t + 1 = blanks s := blanks_update _ _ c act.1
    omega
  obtain ⟨y,p,q⟩ := tempo t odd
  obtain ⟨d,lg⟩ := easyPlay ht.toBase gt q p
  have m : Move t (put t y d) := ⟨_,_,lg,rfl⟩
  have := monotoneLeft m
  exact ⟨_,m,zeroSlots (ht.toSetup.more m) (by omega),
    heal gt _ _ lg (fun a l i e v => False.elim (q a l i e v))⟩

theorem twoWin (h : Slots s) (g : Healthy s) (ev : blanks s % 2 = 0) : Wins true s := by
  suffices ∀ n s, blanks s < n → Slots s → Healthy s → blanks s % 2 = 0 → Wins true s from
    this _ s (Nat.lt_succ_self _) h g ev
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro u le a b p
    by_cases f : Full u
    · exact .finish f
    apply Wins.bob
    · obtain ⟨x,q⟩ := Classical.not_forall.mp f
      have e : u x = none := Classical.byContradiction q
      suffices ∃ c, Legal u x c by
        obtain ⟨c,leg⟩ := this; exact ⟨_,x,c,leg,rfl⟩
      by_cases r : kind x = 16
      · obtain ⟨j,l,i,rfl⟩ := coreRep x r
        rcases b j l with v|v
        · exact ⟨_,rim (protectedU a.ok a.zero) e (by intro k _;simp [v k])⟩
        exact v _ (selfExt _) a.ok i e
      exact outside a.toBase e r
    rintro t ⟨x,c,act,rfl⟩
    obtain ⟨w,m,hw,gw⟩ := answer a b act p
    refine .alice m (ih w ?_ hw gw ?_)
    all_goals
      obtain ⟨y,d,r,rfl⟩ := m
      have := blanks_update _ _ c act.1
      have := blanks_update _ _ d r.1
      omega
end Zhu.Six
