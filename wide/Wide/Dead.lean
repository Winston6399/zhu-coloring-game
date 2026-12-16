import Wide.Sim
import Wide.End
namespace Wide.Control
variable [G : Layout]
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}
theorem sealU (o : Model s z f l) {c} (a : has (f c) 72 = true) (e : Ext s t)
    (pt : Proper t) : ¬occurs t 1 c := by
  intro u
  have n := fun {j : Nat} => @no_seen G _ _ 1 pt c u (by decide) j
  rw [has72,Bool.or_eq_true] at a
  rcases a with a|a
  · exact n (j:=8) (by decide) (occ_ext e ((o.exacts c 8 (by decide)).mp a))
  · exact n (j:=32) (by decide) (occ_ext e (o.sat c a))

theorem sealSat {c} (a : occurs s 32 c) (e : Ext s t) (pt : Proper t) :
    ¬occurs t 1 c ∧ ¬occurs t 2 c :=
  ⟨fun u => no_seen pt u (by decide) (j:=32) (by decide) (occ_ext e a),
   fun u => no_seen pt u (by decide) (j:=32) (by decide) (occ_ext e a)⟩

def idx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) : Fin k :=
  l[i]'(by simpa [o.cs] using hi)

theorem atIdx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) :
    code z i = f (idx o i hi) := index o i (by simpa [o.cs] using hi)

theorem apart (o : Model s z f l) {i j} {a : i < z.cs.length} {b : j < z.cs.length}
    (ne : i ≠ j) : idx o i a ≠ idx o j b :=
  fun e => ne (injIdx o.cols (by simpa [o.cs] using a) (by simpa [o.cs] using b) e)

theorem noRoom (o : Model s z f l) (g : blocked z = true) (b) : ¬ Wins b s := by
  simp only [blocked,empty,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,o.h] at g
  have mem (c) : f c ∈ z.cs := by rw [o.cs];exact List.mem_map.mpr ⟨_,o.cover c,rfl⟩
  obtain ⟨a,h⟩ := g
  · obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    refine noColour o.ok x (fun c leg => ?_) e b
    have := (db_move o x j e c).mp leg
    simp [h _ (mem c)] at this

theorem single (o : Model s z f l) (m : Nat)
    (g : (z.cs.filter (fun x => !has x m)).length ≤ 1) {c d}
    (a : has (f c) m = false) (b : has (f d) m = false) : c = d := by
  let u := l.filter (fun i => !has (f i) m)
  have mc : c ∈ u := List.mem_filter.mpr ⟨o.cover c,by simp [a]⟩
  have md : d ∈ u := List.mem_filter.mpr ⟨o.cover d,by simp [b]⟩
  have len : u.length ≤ 1 := by simpa [o.cs,List.filter_map,u,Function.comp_def] using g
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mc
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem md
  have : i = j := by omega
  subst j; rfl

theorem oneCore (o : Model s z f l) (lt : z.t < 7)
    (g : (z.cs.filter (fun x => !has x 12)).length ≤ 1) : ¬ Wins true s := by
  intro w
  obtain ⟨a,fr⟩ := freshT o.space lt
  obtain ⟨t,e,ft,pt⟩ := completion w o.ok
  have get (i) : ∃ c, t (ringV a 0 i) = some c ∧ has (f c) 12 = false := by
    let x := ringV a 0 i
    have j : kind x = 16 := (leaf_kind a 0 i).1
    obtain ⟨c,h⟩ := Option.ne_none_iff_exists'.mp (ft x)
    refine ⟨c,h,?_⟩
    rw [has12,Bool.or_eq_false_iff]
    constructor <;> apply Bool.eq_false_iff.mpr <;> intro u
    · exact no_seen pt (occ_ext e ((o.exacts c 4 (by decide)).mp u)) (by decide)
        (j:=16) (by decide) ⟨x,j,h⟩
    · exact no_seen pt (occ_ext e ((o.exacts c 8 (by decide)).mp u)) (by decide)
        (j:=16) (by decide) ⟨x,j,h⟩
  obtain ⟨c,h,fc⟩ := get 0
  obtain ⟨d,i,fd⟩ := get 1
  have : c = d := single o _ g fc fd
  subst d
  exact pt _ _ _ (adj01 a) h i

theorem planned (forest : Forest) (o : Model s z f l) (lt : z.t < 7) {v x y p}
    (h : checkPlan z v x y p = true) : ¬Wins true s := by
  simp only [checkPlan,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hp⟩,⟨⟨⟨vc,vs⟩,vx⟩,vy⟩⟩,⟨⟨⟨rp,px⟩,py⟩,pv⟩⟩,cov⟩
  rw [atIdx o v hv] at vc vs
  rw [atIdx o p hp] at rp
  suffices Plan s (idx o p hp) (idx o v hv) (idx o x hx) (idx o y hy) from
    descend forest this o.ok (freshT o.space lt)
  refine ⟨apart o vx,apart o vy,?_,?_,?_,?_⟩
  · intro u et pu
    exact ⟨sealU o rp et pu,apart o pv,apart o px,apart o py⟩
  · exact fun _ et pu => sealSat (o.sat _ vs) et pu
  · intro u et pu
    have r := occ_ext et ((o.exacts _ 16 (by decide)).mp vc)
    exact ⟨fun a => no_seen pu a (by decide) (j:=16) (by decide) r,
      fun a => no_seen pu a (by decide) (j:=16) (by decide) r⟩
  intro c
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have le : i < z.cs.length := by simpa [o.cs] using hi
  have g := cov i (List.mem_range.mpr le)
  rw [atIdx o i le,has12,Bool.or_eq_true] at g
  rcases g with ((((u|u)|rfl)|rfl)|rfl)|rfl
  · exact .inl ((o.exacts _ 4 (by decide)).mp u)
  · exact .inr (.inl ((o.exacts _ 8 (by decide)).mp u))
  all_goals simp [idx]

theorem useTree (forest : Forest) (o : Model s z f l) (lt : z.t < 7) (g : treeExit z) : ¬ Wins true s := by
  simp only [treeExit,List.any_eq_true,Bool.and_eq_true] at g
  obtain ⟨_,_,_,_,_,_,_,_,_,r⟩ := g
  exact planned forest o lt r
end Wide.Control
