import Barrier.Model
namespace Zhu.Control
variable {g : Layout} {s : B g} {z : S} {f : C → Nat} {l : List C}
def opts (f : C → Nat) (l : List C) := l.filter ((fun x => !has x 24) ∘ f)
theorem takeOut (q : List C) {a xs} (h : (a,xs) ∈ picks (q.map f)) :
    ∃ d t, f d = a ∧ t.map f = xs ∧ (d::t).Perm q := by
  induction q generalizing xs with
  | nil => simp [picks] at h
  | cons b q ih =>
    simp only [List.map_cons,picks,List.mem_cons,List.mem_map,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨⟨v,t⟩,h,rfl,rfl⟩
    · exact ⟨_,_,rfl,rfl,.refl _⟩
    obtain ⟨d,u,rfl,rfl,p⟩ := ih h
    exact ⟨d,b::u,rfl,rfl,(List.Perm.swap b d u).trans (.cons _ p)⟩
theorem distinct (o : Model s z f l) {v x y} (h : (v::x::[y]).Perm (opts f l)) :
    x ≠ y ∧ x ≠ v ∧ y ≠ v := by
  have n : (v::x::[y]).Nodup := h.nodup_iff.mpr (List.filter_sublist.nodup o.cols)
  simp at n;grind
theorem pair (q : List C) (h : q.length = 2) : ∃ x y, q = [x,y] := by
  match q with
  | [x,y] => exact ⟨x,y,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h
end Zhu.Control
