import Ring.Base
namespace Ring

theorem protected_reply : ∀ i : I, ∀ c : Fin 3, c.val ≠ 0 →
    safe 8 true (put (put empty i c.val) (i+3) (3-c.val)) = true := by native_decide

theorem extra_reply : ∀ i j : I, i ≠ j → j ≠ i+1 → j ≠ i+5 →
    safe 8 true (put (put empty i 3) j 3) = true := by native_decide

theorem opposite : ∀ i : I, far i (i+3) := by unfold far;native_decide

theorem apart : ∀ i j : I, i ≠ j → j ≠ i+1 → j ≠ i+5 →
    i ≠ j+1 ∧ i ≠ j+5 := by native_decide

theorem fresh {i j : I} (u : far i j) {c d : Nat} (pos : d ≠ 0) :
    Free (put empty i c) j d := by
  obtain ⟨a,b,e⟩ := u
  obtain ⟨r,t⟩ := apart i j a b e
  simp [Free,put,empty,a,r,t,Ne.symm pos,pos]

def Response (L : Offers) := ∀ i c, Legal L empty i c →
  ∃ j d, Legal L (put empty i c) j d ∧ Hold true (put (put empty i c) j d)

theorem reply {L} (h : Paired L) : Response L := by
  intro i c a
  have nz := a.1.2.1
  by_cases b : c ≤ 2
  · refine ⟨i+3,3-c,⟨fresh (opposite i) (by omega),.inl (by omega)⟩,?_⟩
    apply checked (n:=8)
    have z : shrink empty = empty := rfl
    rw [project,project,z,Nat.min_eq_left (show c ≤ 3 by omega),
      Nat.min_eq_left (show 3-c ≤ 3 by omega)]
    exact protected_reply i ⟨c,by omega⟩ nz
  obtain ⟨j,farj,q⟩ := h c (by omega) i (a.2.resolve_left b)
  refine ⟨j,c,⟨fresh farj nz,.inr q⟩,?_⟩
  apply checked (n:=8)
  have z : shrink empty = empty := rfl
  rw [project,project,z,Nat.min_eq_right (show 3 ≤ c by omega)]
  exact extra_reply i j farj.1 farj.2.1 farj.2.2

theorem sufficient {L} (h : Paired L) : Robust L := by
  intro P
  have hp : Paired (keep L P) := by
    rintro c a i ⟨m,p⟩
    obtain ⟨j,u,q⟩ := h c a i m
    exact ⟨j,u,q,p⟩
  refine .bob ⟨0,1,by simp [Free,empty],.inl (by decide)⟩ ?_
  intro i c g
  obtain ⟨j,d,l,t⟩ := reply hp i c g
  exact .alice l (t.win _)
end Ring
