import Five.Dead
import Five.Tree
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
    (nj : ∀ y, kind y = j → has (tag y) 31)
    (adjm : ∀ y w, kind y = j → has (tag w) m → adj y w)
    (n : has (f c) 31 = false) (g : room s j = 0 ∨ has (f c) m)
    (e : Ext s t) (pt : Proper t) : ¬occurs t j c := by
  rintro ⟨y,r,h⟩
  rcases g with r0|seen
  · have ex : s y ≠ none := fun q => Nat.ne_of_gt ((room_pos s j).mpr ⟨y,r,q⟩) r0
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp ex
    have : d = c := Option.some.inj ((e _ _ hd).symm.trans h)
    subst d; exact notSeen o n (nj y r) hd
  obtain ⟨w,a,b⟩ := (o.flags c m).mp seen
  exact pt _ _ _ (adjm y w r a) h (e _ _ b)

theorem guarded (o : Model s z f l) {i} (hi : i < z.cs.length) (hk : keep z i = true)
    (hh : z.h = 0) :
    let c := idx o i hi
    has (f c) 31 = false ∧ ¬occurs s 1 c ∧
    ∀ t, Ext s t → Proper t → (¬occurs t 8 c ∧ ¬occurs t 16 c) ∧
      (¬occurs t 2 c ∧ ¬occurs t 4 c) := by
  simp only [keep,atIdx o i hi,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    beq_iff_eq,o.d,o.a,o.e] at hk
  obtain ⟨⟨⟨n,d⟩,a⟩,b⟩ := hk
  rw [o.h] at hh
  refine ⟨n,?_,fun t e pt => ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · rintro ⟨w,h,g⟩
    exact notSeen o n ((show ∀ w, kind w = 1 → has (tag w) 31 by native_decide) w h) g
  · exact fixedBan o (j:=8) (m:=32) (by native_decide) (by native_decide) n d e pt
  · exact fixedBan o (j:=16) (m:=0) (by native_decide) (by native_decide) n (.inl hh) e pt
  · exact fixedBan o (j:=2) (m:=64) (by native_decide) (by native_decide) n a e pt
  · exact fixedBan o (j:=4) (m:=128) (by native_decide) (by native_decide) n b e pt

theorem planned (o : Model s z f l) (lt : z.t < 8) {v x y p q}
    (h : checkPlan z v x y p q = true) : ¬Wins true s := by
  simp only [checkPlan,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hp⟩,hq⟩,⟨⟨⟨⟨hh,vx⟩,vy⟩,qx⟩,qy⟩⟩,
    ⟨⟨kv,kq⟩,lock⟩⟩,⟨⟨⟨⟨rp,px⟩,py⟩,pv⟩,pq⟩⟩,cov⟩
  obtain ⟨_,uv,sv⟩ := guarded o hv kv hh
  obtain ⟨nq,uq,sq⟩ := guarded o hq kq hh
  obtain ⟨a,fr⟩ := freshT o.space lt
  apply descend (p:=idx o p hp) (v:=idx o v hv) (q:=idx o q hq)
    (x:=idx o x hx) (y:=idx o y hy) a 0 0 (by decide) _ o.ok _ _ ⟨uv,uq⟩
    (by rwa [baseZone]) (fun i h => by omega)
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
        exact notSeen o rp.1 ((per w 1 (by decide)).mpr r) hd
      obtain ⟨b,ab,hb⟩ := (o.flags _ _).mp seen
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
  · rintro t e pt c (rfl|rfl)
    · exact (sv t e pt).2
    · exact (sq t e pt).2
  · rw [atIdx o q hq,o.u] at lock
    rcases lock with (rfl|g)|g
    · exact .inl rfl
    · exact .inr fun _ e pt => fixedBan o (j:=1) (m:=192) (by native_decide) (by native_decide)
        nq (.inl g) e pt
    · exact .inr fun _ e pt => fixedBan o (j:=1) (m:=192) (by native_decide) (by native_decide)
        nq (.inr g) e pt

theorem useTree (o : Model s z f l) (lt : z.t < 8) (g : treeExit z) : ¬ Wins true s := by
  simp only [treeExit,List.any_eq_true] at g
  obtain ⟨_,_,_,_,_,_,r⟩ := g
  exact planned o lt r
end Zhu.Control
