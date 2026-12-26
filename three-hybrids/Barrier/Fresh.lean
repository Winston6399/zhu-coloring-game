import Barrier.Sim
import Barrier.Arc
namespace Zhu.Control
variable {g : Layout} {s t : B g} {z : S} {f : C → Nat} {l : List C}
theorem BobStep {x : V g} {d} (w : Wins true s) (h : Legal s x d) :
    Wins false (put s x d) := by
  cases w with
  | finish u => exact False.elim (u _ h.1)
  | bob _ k => exact k _ ⟨x,d,h,rfl⟩

theorem Model.seenSite (o : Model s z f l) (c) (i : Hy) (v : has (f c) (bit i)) :
    s (Zhu.site g i) = some c := by
  have lo : low (bit i) := (show ∀ j, 511 &&& bit j = bit j by native_decide) i
  obtain ⟨y,p,q⟩ := (o.flags c _ lo).mp v
  cases y with
  | out y => simp [tag,kind,has] at p
  | core y =>
    have eq : y = mid i := (show ∀ j x, has (bare x) (bit j) → x = mid j by native_decide) _ _ p
    subst y;exact q

theorem Model.hit (o : Model s z f l) {v} (q : reach z (f v)) :
    ∃ a, Clean s a ∧ ∃ j, covers (g.foot a) j ∧ s (site g j) = some v := by
  simp only [reach,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at q
  obtain ⟨i,_,hi,u⟩ := q
  have ex : ∃ j, has (f v) (bit j) ∧ z.t < (if i = j then 4 else 6) := by
    rcases u with u|⟨u,j,_,e,q⟩
    · exact ⟨i,hi,by simpa using u⟩
    exact ⟨j,q,by rw [if_neg (Ne.symm e)];exact u⟩
  obtain ⟨j,hj,b⟩ := ex
  have lt := Nat.lt_of_lt_of_le b (g.wide i j)
  obtain ⟨a,ha,ca⟩ := o.space.fresh _ (List.filter_sublist.nodup (by native_decide : (List.finRange 8).Nodup)) lt
  refine ⟨a,ca,?_⟩
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp ha).2 with e|e
  · exact ⟨i,e,o.seenSite _ _ hi⟩
  exact ⟨j,e,o.seenSite _ _ hj⟩

theorem Model.free (o : Model s z f l) {a : Group} {i d} (e : Ext s t)
    (h : Legal t (R g a i) d) : has (f d) 24 = false := by
  apply Bool.eq_false_iff.mpr; intro q
  obtain ⟨x,k,p⟩ := (o.flags d 24 (by rfl)).mp q
  exact h.2 x (d_edge _ a i x k) (e _ _ p)
theorem Model.pickFree (o : Model s z f l) {a : Group} {i d} (e : Ext s t)
    (h : Legal t (R g a i) d) : d ∈ l.filter (fun c => !has (f c) 24) :=
  List.mem_filter.mpr ⟨o.cover d,by simp [o.free e h]⟩
theorem marked (o : Model s z f l) {v} (c : has (f v) 32) (e : Ext s t) (p : Proper t)
    (y : V g) (d : has (tag y) 24) : t y ≠ some v := by
  obtain ⟨x,k,u⟩ := (o.flags v 32 (by rfl)).mp c
  intro h
  exact p y x v (d_block y x d k) h (e _ _ u)

theorem block (sim : Sim s z) (h : blocked z) (b) : ¬ Wins b s := by
  obtain ⟨f,l,o⟩ := sim
  have bad (j : Nat) (v : 0 < room s j) (a : empty z (avoid j)) : ¬Wins b s := by
    obtain ⟨x,r,k⟩ := (room_pos _ _).mp v
    apply noColour o.ok (.core x) _ k
    intro c p
    have q := project o p
    change has (f c) (avoid (role x)) = false at q
    rw [r] at q
    unfold empty at a
    rw [o.cs,List.all_map] at a
    exact Bool.false_ne_true (q.symm.trans (List.all_eq_true.mp a c (o.cover c)))
  simp only [blocked,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,o.u,o.d,o.h] at h
  rcases h with (⟨v,a⟩|⟨v,a⟩)|⟨v,a⟩
  · exact bad 1 v a
  · exact bad 8 v a
  · exact bad 16 v a

theorem last (o : Model s z f l) (lt : z.t < 8) (j : Nat) (jv : j = 8 ∨ j = 16)
    (n : 0 < room s j) (u : finish z (avoid j)) : ¬ Wins true s := by
  obtain ⟨x,k,r⟩ := (room_pos _ _).mp n
  obtain ⟨a,q⟩ := o.clean lt
  unfold finish at u
  rw [o.cs,List.filter_map] at u
  cases e : l.filter ((fun x => !has x (avoid j)) ∘ f) with
  | nil => rw [e] at u;contradiction
  | cons c t =>
    cases t with
    | cons d t => rw [e] at u;contradiction
    | nil =>
      rw [e] at u
      have fr : has (f c) 24 = false := by change (!has (f c) 24) = true at u; simpa using u
      have h := cLegal o q fr
      have mv : Move s (put s (ringV g a 0) c) := ⟨_,_,h,rfl⟩
      have dx : has (tag (V.core (g:=g) x)) 24 := by
        rcases jv with rfl|rfl <;> simp [tag,kind,k,has]
      have ad := d_edge g a 0 (.core x) dx
      have ne : ringV g a 0 ≠ V.core x := by
        intro eq;change adj (ringV g a 0) _ = true at ad;rw [eq,loopless] at ad;contradiction
      intro w
      apply noColour (proper_move o.ok mv) (.core x) _ (by simp [put,ne,r]) _ (BobStep w h)
      intro d hd
      have old : Legal s (.core x) d := ⟨r,fun y z h => hd.2 y z (extends_move mv _ _ h)⟩
      have den := project o old
      change has (f d) (avoid (role x)) = false at den
      rw [k] at den
      have mem : d ∈ l.filter ((fun x => !has x (avoid j)) ∘ f) :=
        List.mem_filter.mpr ⟨o.cover d,by simp [den]⟩
      rw [e,List.mem_singleton] at mem
      exact hd.2 _ (by rw [symmetric];exact ad) (by simp [put,mem,R])
end Zhu.Control
