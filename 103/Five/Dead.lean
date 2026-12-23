import Five.Sim
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem has24 (x) : has x 24 = (has x 8 || has x 16) := has_join x 8 16
theorem noRoom (o : Model s z f l) (g : blocked z = true) (b) : ¬ Wins b s := by
  simp only [blocked,empty,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,o.u,o.d,o.h] at g
  have mem (c) : f c ∈ z.cs := by rw [o.cs];exact List.mem_map.mpr ⟨_,o.cover c,rfl⟩
  rcases g with (⟨a,h⟩|⟨a,h⟩)|⟨a,h⟩
  · obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    refine noColour o.ok x (fun c leg => ?_) e b
    have v := project o leg
    rw [sameCtl _ (by omega),j] at v
    exact Bool.false_ne_true (v.symm.trans (h _ (mem c)))
  · obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    refine noColour o.ok x (fun c leg => ?_) e b
    have := (db_move o x (.inl j) e c).mp leg
    simp [j,h _ (mem c)] at this
  · obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    refine noColour o.ok x (fun c leg => ?_) e b
    have := (db_move o x (.inr j) e c).mp leg
    simp [j,h _ (mem c)] at this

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
    (g : (z.cs.filter (fun x => !has x 24)).length ≤ 1) : ¬ Wins true s := by
  intro w
  obtain ⟨a,fr⟩ := freshT o.space (by omega)
  obtain ⟨t,e,ft,pt⟩ := completion w o.ok
  have get (i) : ∃ c, t (ringV a 0 i) = some c ∧ has (f c) 24 = false := by
    let x := ringV a 0 i
    have j : kind x = 32 := (leaf_kind a 0 i).1
    obtain ⟨c,h⟩ := Option.ne_none_iff_exists'.mp (ft x)
    refine ⟨c,h,?_⟩
    rw [has24,Bool.or_eq_false_iff]
    constructor <;> apply Bool.eq_false_iff.mpr <;> intro u
    · exact no_seen pt (occ_ext e ((o.exacts c 8 (by decide)).mp u)) (by decide)
        (j:=32) (by decide) ⟨x,j,h⟩
    · exact no_seen pt (occ_ext e ((o.exacts c 16 (by decide)).mp u)) (by decide)
        (j:=32) (by decide) ⟨x,j,h⟩
  obtain ⟨c,h,fc⟩ := get 0
  obtain ⟨d,i,fd⟩ := get 1
  have : c = d := single o _ g fc fd
  subst d
  have adj01 : ∀ a, adj (ringV a 0 0) (ringV a 0 1) := by native_decide
  exact pt _ _ _ (adj01 a) h i

theorem lastDB (o : Model s z f l) (lt : z.t < 7) {x}
    (j : kind x = 8 ∨ kind x = 16) (e : s x = none)
    (g : finish z (if kind x = 8 then 33 else 8231)) : ¬ Wins true s := by
  let m := if kind x = 8 then 33 else 8231
  obtain ⟨a,fr⟩ := freshT o.space (by omega)
  unfold finish at g
  split at g
  next u eq =>
    have mem : u ∈ z.cs.filter (fun x => !has x m) := by rw [show z.cs.filter (fun x => !has x m) = [u] from eq];simp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (o.cs ▸ (List.mem_filter.mp mem).1 : u ∈ l.map f)
    have ok := (show has (f c) 24 = false by simpa using g)
    have act := pickCore o a fr ok 0
    let y := ringV a 0 0
    have yk : kind y = 32 := (leaf_kind a 0 0).1
    have edge : adj x y := (ctl_adj x y (by omega)).mpr (by rw [yk];rcases j with h|h <;> rw [h] <;> decide)
    have mv : Move s (put s y c) := ⟨_,_,act,rfl⟩
    intro w
    cases w with
    | finish h => exact h x e
    | bob _ h =>
      refine noColour (proper_move o.ok mv) x (fun d ld => ?_) (by simp [put,show y ≠ x by intro q;rw [q] at yk;omega,e]) false (h _ mv)
      have ld0 : Legal s x d := ⟨e,fun i a b => ld.2 i a (extends_move mv _ _ b)⟩
      have fc : has (f c) m = false := by simpa using (List.mem_filter.mp mem).2
      have cd := single o m (by change (List.filter _ _).length ≤ _;simp [m,eq]) fc ((db_move o x j e d).mp ld0)
      subst d
      exact ld.2 _ edge (by simp [put])
  next => exact False.elim (Bool.false_ne_true g)
end Zhu.Control
