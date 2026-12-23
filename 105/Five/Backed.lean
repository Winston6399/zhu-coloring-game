import Five.Tree
namespace Zhu
variable {k : Nat} {s : Board k} {v : Fin k}
def Supports (s : Board k) (z : V) (a : Group) := served a z ∧ hit s (sector a) ≠ true
def Backed (s : Board k) (v : Fin k) (n : Nat) : Prop :=
  0 < n → ∃ z, s z = some v ∧
    (∃ a b, same a b ∧ Supports s z a ∧ Supports s z b) ∧
    (2 ≤ n → ∃ a b c, trio a b c ∧ Supports s z a ∧ Supports s z b ∧ Supports s z c)

theorem Supports.next {z a x} (g : Supports s z a) (no : sector a x ≠ true)
    (d : Fin k) : Supports (put s x d) z a :=
  ⟨g.1,fun e => (by rw [hitPut] at e;exact e : hit s (sector a) = true ∨ sector a x = true).elim g.2 no⟩

theorem Backed.move {n} (bound : n ≤ 2) (g : Backed s v n) (x : V) (d : Fin k)
    (l : Legal s x d) (cost : Nat) (paid : cost = 0 → ∀ a, sector a x ≠ true) :
    Backed (put s x d) v (n-cost) := by
  intro nz
  obtain ⟨z,e,⟨a,b,ab,ga,gb⟩,full⟩ := g (by omega)
  refine ⟨z,extends_move (show Move s (put s x d) from ⟨_,_,l,rfl⟩) _ _ e,?_,?_⟩
  · by_cases h : cost = 0
    · exact ⟨a,b,ab,ga.next (paid h a) d,gb.next (paid h b) d⟩
    obtain ⟨i,j,r,t,gi,gj,gr⟩ := full (by omega)
    simp only [trio,Bool.and_eq_true] at t
    by_cases hi : sector i x = true
    · exact ⟨j,r,t.2,gj.next (separate t.1.1 hi) d,gr.next (separate t.1.2 hi) d⟩
    by_cases hj : sector j x = true
    · exact ⟨i,r,t.1.2,gi.next hi d,gr.next (separate t.2 hj) d⟩
    exact ⟨i,j,t.1.1,gi.next hi d,gj.next hj d⟩
  · intro two
    have h : cost = 0 ∨ 2 < n := by omega
    rcases h with h|h
    · obtain ⟨i,j,r,t,gi,gj,gr⟩ := full (by omega)
      exact ⟨i,j,r,t,gi.next (paid h i) d,gj.next (paid h j) d,gr.next (paid h r) d⟩
    omega

theorem startBacked (h : Fresh s) (nu : ¬occurs s 1 v) (na : ¬occurs s 2 v) :
    ∃ z, kind z = 64 ∧ Legal s z v ∧ Backed (put s z v) v 2 := by
  obtain ⟨a,b,c,n,fa,fb,fc⟩ := h
  obtain ⟨r,u,ad,out,sa,sb,sc⟩ := bridge_ok a b c n
  let z := bridge a b c
  have leg : Legal s z v := by
    refine ⟨u.elim (untouched fa) (fun g => g.elim (untouched fb) (untouched fc)),?_⟩
    intro i ed o
    rcases ad i ed with m|m|m|m
    · have law := (show ∀ y, access 64 (kind y) → kind y = 1 ∨ kind y = 2 by native_decide) i m
      rcases law with j|j
      · exact nu ⟨_,j,o⟩
      exact na ⟨_,j,o⟩
    · exact Option.noConfusion ((untouched fa m).symm.trans o)
    · exact Option.noConfusion ((untouched fb m).symm.trans o)
    exact Option.noConfusion ((untouched fc m).symm.trans o)
  have new (i) (f : hit s (inT i) ≠ true) (h : served i z) :
      Supports (put s z v) z i := by
    apply Supports.next _ (by rw [show sector i z = false from out i];decide) v
    refine ⟨h,fun bad => ?_⟩
    obtain ⟨x,hx,ne⟩ := hit_iff.mp bad
    exact ne (untouched f (sub hx))
  have ab := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp n).1).1
  exact ⟨z,r,leg,fun _ => ⟨z,by simp [put],⟨a,b,ab,new a fa sa,new b fb sb⟩,
    fun _ => ⟨a,b,c,n,new a fa sa,new b fb sb,new c fc sc⟩⟩⟩

end Zhu
