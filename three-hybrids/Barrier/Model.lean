import Barrier.Extras
namespace Zhu.Control
variable {g : Layout} {s : B g} {z : S} {f : C → Nat} {l : List C}
structure Model (s : B g) (z : S) (f : C → Nat) (l : List C) : Prop where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  u : z.u = room s 1
  a : z.a = room s 2
  e : z.e = room s 4
  d : z.d = room s 8
  h : z.h = room s 16
  space : Space s z.t
  ok : Proper s
  root : ∀ c, has (f c) 4096 → ∃ y, kind y = 4096 ∧ s y = some c
  spoil : ∀ c j y, kind y = 32 → adj (site g j) y → s y = some c → has (f c) (8*bit j)
  armed : z.armed = g.armed
  tagged : z.tagged → ∃ x c, Special x ∧ s x = some c
  sat : ∀ c, has (f c) 16384 → ∃ y, IsS y ∧ s y = some c ∧ Safe s y
  dirty : ∀ c, has (f c) 8192 = false → ∀ y, kind y = 32 → s y = some c →
    Special y ∧ ∀ z, kind z = 32 → s z = some c → z = y
  flags : ∀ c m, low m → (has (f c) m = true ↔ ∃ y, has (tag y) m ∧ s y = some c)
def Sim (s : B g) (z : S) := ∃ f l, Model s z f l
theorem index (o : Model s z f l) (i) (hi : i < l.length) : code z i = f l[i] := by
  rw [code,o.cs,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map];rfl
theorem advance (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V g) (hr : fits b r x) (act : Legal s x l[i])
    (safe : b = true → r = 16384 → Safe (put s x l[i]) x) :
    Sim (put s x l[i]) (play b z (r,i)) := by
  let v := ink b r (f l[i])
  let fn := upd f l[i] v
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := l.mergeSort rel
  have pm : ls.Perm l := List.mergeSort_perm _ _
  obtain ⟨tg,rt,sp,_,cnt⟩ := good hr (f l[i])
  obtain ⟨ss,st,sd⟩ := bonusFacts hr (f l[i])
  have ru (j : Nat) (m : j ∈ [1,2,4,8,16]) :
      room s j - (r == j).toNat = room (put s x l[i]) j := by
    rw [cnt j m,←room_update s x l[i] act.1 j (by simp at m;omega)]
    omega
  have keep := extends_move (show Move s (put s x l[i]) from ⟨_,_,act,rfl⟩)
  refine ⟨fn,ls,pm.nodup_iff.mpr o.cols,fun c => pm.symm.subset (o.cover c),?_,?_,?_,?_,?_,?_,
    o.space.step hr,proper_move o.ok ⟨_,_,act,rfl⟩,?_,?_,o.armed,?_,?_,?_,?_⟩
  · have sort : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
      List.map_mergeSort (fun _ _ _ _ => rfl)
    rw [sort, show fn = upd f l[i] v from rfl, change_map o.cols f v i hi]
    simp only [play,index o i hi,o.cs];rfl
  · simp only [play,o.u,ru 1 (by decide)]
  · simp only [play,o.a,ru 2 (by decide)]
  · simp only [play,o.e,ru 4 (by decide)]
  · simp only [play,o.d,ru 8 (by decide)]
  · simp only [play,o.h,ru 16 (by decide)]
  · intro d h
    have old : has (f d) 4096 → ∃ y, kind y = 4096 ∧ put s x l[i] y = some d := by
      intro u; obtain ⟨y,k,p⟩ := o.root d u; exact ⟨y,k,keep _ _ p⟩
    by_cases e : d = l[i]
    · subst d
      simp only [fn,upd,if_true,has_or,Bool.or_eq_true] at h
      exact h.elim old (fun u => ⟨x,rt u,by simp [put]⟩)
    exact old (by simpa [fn,upd,e] using h)
  · intro d j y k a h
    by_cases e : x = y
    · subst y
      have de : l[i] = d := by simpa [put] using h
      subst d
      simp only [fn,upd,if_true,has_or,Bool.or_eq_true]
      exact .inr (sp j k a)
    have old := o.spoil d j y k a (by simpa [put,e] using h)
    by_cases m : d = l[i]
    · subst d; simp [fn,upd,has_or,old]
    · simpa [fn,upd,m] using old
  · simp only [play,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    rintro (u|u)
    · obtain ⟨x,c,p,h⟩ := o.tagged u; exact ⟨x,c,p,keep _ _ h⟩
    · exact ⟨x,l[i],st u.1,by simp [put]⟩
  · intro d h
    have old : has (f d) 16384 → ∃ y, IsS y ∧ put s x l[i] y = some d ∧ Safe (put s x l[i]) y := by
      intro u; obtain ⟨y,k,p,t⟩ := o.sat d u; exact ⟨y,k,keep _ _ p,t.mono keep⟩
    by_cases e : d = l[i]
    · subst d
      simp only [fn,upd,if_true,has_or,Bool.or_eq_true] at h
      apply h.elim old
      intro u; obtain ⟨bb,rr,z⟩ := ss u
      exact ⟨x,z,by simp [put],safe bb rr⟩
    exact old (by simpa [fn,upd,e] using h)
  · intro d clean
    have before : has (f d) 8192 = false := by
      by_cases e : d = l[i]
      · subst d; simp [fn,upd,has_or] at clean;exact clean.1
      simpa [fn,upd,e] using clean
    by_cases newC : kind x = 32 ∧ d = l[i]
    · obtain ⟨kx,rfl⟩ := newC
      simp [fn,upd,has_or] at clean
      obtain ⟨z,nc⟩ := sd kx clean.2
      have one (y) (k : kind y = 32) (p : put s x l[i] y = some l[i]) : y = x := by
        by_cases e : x = y
        · exact e.symm
        have v := (o.flags l[i] 32 (by rfl)).mpr
          ⟨y,by simp [tag,k,has],by simpa [put,e] using p⟩
        rw [nc] at v;contradiction
      intro y k p
      rw [one y k p]
      exact ⟨z,one⟩
    have prev (y) (k : kind y = 32) (p : put s x l[i] y = some d) : s y = some d := by
      by_cases e : x = y
      · subst y; exact False.elim (newC ⟨k,by simpa [put,eq_comm] using p⟩)
      simpa [put,e] using p
    intro y k p
    obtain ⟨a,t⟩ := o.dirty _ before y k (prev y k p)
    exact ⟨a,fun z k q => t z k (prev z k q)⟩
  intro d m lo
  by_cases e : d = l[i]
  · subst d
    simp only [fn,upd,if_true,v,has_or,Bool.or_eq_true,o.flags _ _ lo,clip lo tg]
    constructor
    · rintro (⟨y,a,q⟩|u)
      · exact ⟨y,a,keep _ _ q⟩
      exact ⟨x,u,by simp [put]⟩
    rintro ⟨y,a,q⟩
    unfold put at q;split at q
    next h => subst y;exact .inr a
    exact .inl ⟨y,a,q⟩
  simp only [fn,upd,if_neg e,o.flags _ _ lo]
  constructor
  · rintro ⟨y,a,q⟩;exact ⟨y,a,keep _ _ q⟩
  rintro ⟨y,a,q⟩
  unfold put at q;split at q
  · exact False.elim (e (Option.some.inj q).symm)
  exact ⟨y,a,q⟩
end Zhu.Control
