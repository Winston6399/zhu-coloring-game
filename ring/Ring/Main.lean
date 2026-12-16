import Ring.Reply
namespace Ring
variable {L : Offers} {s : Board} {b : Bool}

theorem lift_legal {i c j d} (h : Legal L s i c) (l : Legal L (put s i c) j d) :
    Legal L s j d := by
  obtain ⟨⟨a,n,f,g⟩,o⟩ := l
  have p := h.1.2.1
  unfold put at a f g
  refine ⟨⟨?_,n,?_,?_⟩,o⟩
  · split at a <;> grind
  · split at f
    · grind [Free,Legal]
    · exact f
  · split at g
    · grind [Free,Legal]
    · exact g

theorem playable (w : Win L b s) : ∀ j, s j = 0 → ∃ d, Legal L s j d := by
  induction w with
  | full f => exact fun i e => False.elim (f i e)
  | @alice s i c g _ ih =>
    intro j z
    by_cases e : i = j
    · subst i;exact ⟨_,g⟩
    obtain ⟨d,l⟩ := ih j (by simp [put,e,z])
    exact ⟨d,lift_legal g l⟩
  | @bob s x _ ih =>
    obtain ⟨i,c,g⟩ := x
    intro j z
    by_cases e : i = j
    · subst i;exact ⟨_,g⟩
    obtain ⟨d,l⟩ := ih i c g j (by simp [put,e,z])
    exact ⟨d,lift_legal g l⟩

-- Remove i. Every j on the five-vertex path has a vertex k at
-- distance two, with an internal midpoint m.
theorem path : ∀ i j : I, i ≠ j → ∃ k m : I,
    i ≠ k ∧ j ≠ k ∧ j ≠ k+1 ∧ j ≠ k+5 ∧
    i ≠ m ∧ j ≠ m ∧ k ≠ m ∧ m ≠ i+1 ∧ m ≠ i+5 ∧
    ((m+1 = j ∧ m+5 = k) ∨ (m+1 = k ∧ m+5 = j)) := by native_decide

theorem necessary (w : Robust L) : Paired L := by
  intro c high i hc
  apply Classical.byContradiction
  intro bad
  let A := keep L (fun x => x = c)
  have win : Win A true empty := w _
  have play : Legal A empty i c := ⟨by simp [Free,empty];omega,.inr ⟨hc,rfl⟩⟩
  have one : Win A false (put empty i c) := by
    cases win with
    | full f => exact False.elim (f i rfl)
    | bob _ g => exact g i c play
  cases one with
  | full f => exact f (i+3) (by simp [put,empty,(opposite i).1])
  | @alice _ j d g two =>
    have ne : i ≠ j := by
      have a := g.1.1
      intro e
      simp [e,put] at a
      omega
    have lo : d ≤ 2 := by
      rcases g.2 with d2|⟨offer,eq⟩
      · exact d2
      have nd : j ≠ i+1 := by
        intro e
        have := g.1.2.2.2
        have r : ∀ z : I, z+1+5=z := by decide
        simp [put,e,r,eq] at this
      have nf : j ≠ i+5 := by
        intro e
        have := g.1.2.2.1
        have r : ∀ z : I, z+5+1=z := by decide
        simp [put,e,r,eq] at this
      exact False.elim (bad ⟨j,⟨ne,nd,nf⟩,eq ▸ offer⟩)
    have pos := g.1.2.1
    obtain ⟨k,m,ik,jk,n1,n5,im,jm,km,m1,m5,route⟩ := path i j ne
    let t := put (put empty i c) j d
    have z : t k = 0 := by simp [t,put,ik,jk,empty]
    have legal : Legal A t k (3-d) := by
      refine ⟨⟨z,by omega,?_,?_⟩,.inl (by omega)⟩
      · simp only [t,put,if_neg n1,empty]; split <;> omega
      · simp only [t,put,if_neg n5,empty]; split <;> omega
    have last : Win A false (put t k (3-d)) := by
      cases two with
      | full f => exact False.elim (f k z)
      | bob _ r => exact r k (3-d) legal
    obtain ⟨x,⟨_,xn,u,v⟩,a⟩ := playable last m (by simp [t,put,km,jm,im,empty])
    rcases a with small|⟨offer,eq⟩
    · rcases route with ⟨p,q⟩|⟨p,q⟩ <;>
        simp [p,q,t,put,Ne.symm jk] at u v <;> omega
    exact bad ⟨m,⟨im,m1,m5⟩,eq ▸ offer⟩

theorem classification (L : Offers) : Robust L ↔ Paired L := ⟨necessary,sufficient⟩
#print axioms classification
#print axioms reply
end Ring
