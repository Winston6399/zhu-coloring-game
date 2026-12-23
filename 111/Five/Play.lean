import Five.Special
set_option maxRecDepth 6000
namespace Zhu.Small

variable {s t : Board5} {c p : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}

def Armed (s : Board5) := s 23 ≠ none ∨ ∃ a b c, ¬occurs s 4096 a ∧ ¬occurs s 4096 b ∧
    ¬occurs s 4096 c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem Armed.ready (r : Armed s) : Ready s := by
  by_cases e : s 23 ≠ none
  · exact .inl e
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := r.resolve_left e
  have ok (v : C) (h : ¬occurs s 4096 v) (g : s 109 ≠ some v) : Legal s 23 v := by
    refine ⟨Classical.byContradiction e,?_⟩
    intro y edge col
    rcases (show ∀ y, adj 23 y → y = 109 ∨ kind y = 4096 by native_decide) y edge with rfl|k
    · exact g col
    exact h ⟨_,k,col⟩
  by_cases x : s 109 = some a
  · exact .inr ⟨b,c,ok b hb (by grind),ok c hc (by grind),bc⟩
  by_cases y : s 109 = some b
  · exact .inr ⟨a,c,ok a ha x,ok c hc (by grind),ac⟩
  exact .inr ⟨a,b,ok a ha x,ok b hb y,ab⟩

theorem Armed.quiet (r : Armed s) (y : V) (d : C) (j : kind y ≠ 4096) :
    Armed (put s y d) := by
  have ok (v) (h : ¬occurs s 4096 v) : ¬occurs (put s y d) 4096 v := by
    rintro ⟨i,k,u⟩
    have ne : y ≠ i := by grind
    exact h ⟨i,k,by simpa [put,ne] using u⟩
  rcases r with b|⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
  · exact .inl (by unfold put;split <;> simp_all)
  exact .inr ⟨a,b,c,ok a ha,ok b hb,ok c hc,ab,ac,bc⟩

def Next (s : Board5) (p : C) := ∃ t, Move s t ∧ Healthy t p ∧ Guard t ∧ Armed t

theorem Guard.ignored (g : Guard s) (j : kind x = 2048 ∨ kind x = 4096) (l : Legal s x c) :
    Guard (put s x c) := by
  obtain ⟨z,f,n,o,h⟩ := g
  obtain ⟨fn,on⟩ := advanceReal o l
  exact ⟨_,_,n,on,by rwa [idleView o c j]⟩

theorem Armed.afterBob (r : Armed s) (g : Healthy s p) (gd : Guard s)
    (m : Move s t) : Armed t ∨ Wins false t ∨ Next t p := by
  have gate := OpenGate.next r.ready m
  obtain ⟨x,c,l,rfl⟩ := m
  by_cases j : kind x = 4096
  · rcases gate with h|⟨d,ld⟩
    · exact .inl (.inl h)
    have gd2 := (gd.ignored (.inr j) l).ignored (x:=23) (.inl (by decide)) ld
    exact .inr (.inr ⟨_,⟨_,_,ld,rfl⟩,outsideHealthy (outsideHealthy g l (by omega)) ld
      (by decide),gd2,.inl (by simp [put])⟩)
  exact .inl (r.quiet x c j)


theorem Closed.guard (d : Closed s) : Guard s := by
  obtain ⟨z,f,o⟩ := d.2
  exact ⟨_,_,0,o,(allHeld o).mpr d.1⟩

theorem idle (gate : Armed s) (u : Duo s p) (g : Healthy s p) (d : Closed s) (odd : blanks s % 2 = 1) :
    Next s p := by
  by_cases closed : s 23 ≠ none
  case neg =>
    obtain ⟨v,l⟩ := gate.ready.opened.resolve_left (fun h => closed h)
    have m : Move s (put s 23 v) := ⟨_,_,l,rfl⟩
    exact ⟨_,m,outsideHealthy g l (by decide),d.move m,.inl (by simp [put])⟩
  have stay {t} (m : Move s t) : Armed t := by
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp closed
    exact .inl (by rw [extends_move m _ _ hv];simp)
  rcases waitExists s odd p with ⟨x,e,j⟩|⟨a,l,o⟩
  · obtain ⟨c,leg⟩ := outside u.toBase gate.ready.opened e j
    have m : Move s (put s x c) := ⟨_,_,leg,rfl⟩
    exact ⟨_,m,outsideHealthy g leg j,d.move m,stay m⟩
  rcases g a l with h|h
  · have nonempty : 0 < zeros (row s p a l) := by omega
    obtain ⟨i,_,b⟩ := List.countP_pos_iff.mp nonempty
    obtain ⟨c,leg⟩ := h s (selfExt s) u.ok i (zeroRow.mp (beq_iff_eq.mp b))
    have m : Move s (put s (ringV a l i) c) := ⟨_,_,leg,rfl⟩
    exact ⟨_,m,localHealthy g leg (.inl (stable_ext h (extends_move m))),d.move m,stay m⟩
  obtain ⟨i,c,leg,_,ok⟩ := standby u d.guard h o
  have m : Move s (put s (ringV a l i) c) := ⟨_,_,leg,rfl⟩
  exact ⟨_,m,localHealthy g leg ok,d.move m,stay m⟩

theorem rescue (gate : Armed (put s (ringV a l i) c)) (g : Healthy s p) (leg : Legal s (ringV a l i) c)
    (gt : Guard (put s (ringV a l i) c)) (play : PlayAt (put s (ringV a l i) c) p a l) :
    Next (put s (ringV a l i) c) p := by
  obtain ⟨j,d,lg,h,ok⟩ := play
  let t := put s (ringV a l i) c
  have m : Move t (put t (ringV a l j) d) := ⟨_,_,lg,rfl⟩
  refine ⟨_,m,?_,gt.hold (leaf_kind a l j).1 h lg,
    gate.quiet _ _ (by rw [(leaf_kind a l j).1];decide)⟩
  intro b k
  by_cases eq : a = b ∧ l = k
  · obtain ⟨rfl,rfl⟩ := eq;exact ok
  have away (i x) : ringV a l i ≠ ringV b k x := by
    intro same
    obtain ⟨e,f,_⟩ := uniqueRing _ _ _ _ _ _ same
    exact eq ⟨e,f⟩
  rcases otherHealthy g leg (away i) with hs|hq
  · exact .inl (stable_ext hs (extends_move m))
  right;unfold Quiet;rw [otherRow _ _ _ (away j)];exact hq

theorem splitBob (gate : Armed t) (u : Duo s p) (g : Healthy s p) (gd : Guard s) (m : Move s t) :
    Healthy t p ∨ Next t p := by
  obtain ⟨x,c,leg,rfl⟩ := m
  by_cases j : kind x = 32
  · obtain ⟨a,l,i,rfl⟩ := coreRep x j
    let t := put s (ringV a l i) c
    have m : Move s t := ⟨_,_,leg,rfl⟩
    rcases g a l with hs|hq
    · exact .inl (localHealthy g leg (.inl (stable_ext hs (extends_move m))))
    by_cases tone3 : tone p c = 3
    · left; apply localHealthy g leg;right
      unfold Quiet;rw [rowPut,tone3]
      intro b
      unfold patch;split
      · exact .inr rfl
      exact hq b
    have pr : prim (tone p c) := (show ∀ p c, tone p c ≠ 3 → prim (tone p c) by native_decide) _ _ tone3
    have held : Held s c := by
      have hh := holdB u pr
      rwa [(baseTone p c pr).2] at hh
    have gt := gd.hold j held leg
    have ut := u.ext (extends_move m) (proper_move u.ok m)
    have free : freeB (row s p a l) i (tone p c) := by
      have no (k) : row s p a l k ≠ tone p c := by
        intro he
        have h := hq k
        rw [he] at h
        unfold prim at pr
        omega
      exact ⟨zeroRow.mpr leg.1,pr,no _,no _⟩
    have ok : respond (row t p a l) := by
      unfold t;rw [rowPut];exact (table _ hq).2 i _ free
    rcases attacked ut gt ok with h|h
    · exact .inl (localHealthy g leg (.inl h))
    exact .inr (rescue gate g leg gt h)
  exact .inl (outsideHealthy g leg j)

theorem pair (gate : Armed t) (u : Duo s p) (g : Healthy s p) (gd : Guard s) (m : Move s t)
    (odd : blanks t % 2 = 1) : Next t p := by
  rcases splitBob gate u g gd m with h|h
  · rcases gd.reply m with d|⟨y,c,r,l,v⟩
    · exact idle gate (u.ext (extends_move m) (proper_move u.ok m)) h d odd
    exact ⟨_,⟨_,_,l,rfl⟩,outsideHealthy h l (by have := r.1;omega),v,gate.quiet _ _ (by have := r.1;omega)⟩
  exact h

theorem enough (gate : Armed s) (u : Duo s p) (g : Healthy s p) (e : s x = none) : ∃ c, Legal s x c := by
  by_cases j : kind x = 32
  · obtain ⟨a,l,i,rfl⟩ := coreRep x j
    rcases g a l with h|h
    · exact h _ (selfExt _) u.ok i e
    exact ⟨_,quietPlay u h e⟩
  exact outside u.toBase gate.ready.opened e j
theorem dropMove (m : Move s t) : blanks t + 1 = blanks s := by
  obtain ⟨x,c,l,rfl⟩ := m
  exact blanks_update _ _ _ l.1

theorem endgame (u : Duo s p) (g : Healthy s p) (gd : Guard s)
    (gate : Armed s) (even : blanks s % 2 = 0) : Wins true s := by
  suffices ∀ n (s : Board5), blanks s < n → Duo s p → Healthy s p → Guard s →
      Armed s → blanks s % 2 = 0 → Wins true s from this _ _ (Nat.lt_succ_self _) u g gd gate even
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro t le ut gt dt rt et
    by_cases ft : Full t
    · exact .finish ft
    obtain ⟨x,ne⟩ := Classical.not_forall.mp ft
    obtain ⟨c,leg⟩ := enough rt ut gt (Classical.byContradiction ne)
    refine .bob ⟨_,_,_,leg,rfl⟩ ?_
    intro q m
    have cnt := dropMove m
    have nxt : Next q p ∨ Wins false q := by
      rcases rt.afterBob gt dt m with good|win|alt
      · exact .inl (pair good ut gt dt m (by omega))
      · exact .inr win
      exact .inl alt
    rcases nxt.symm with win|win
    · exact win
    obtain ⟨w,mw,gw,dw,rd⟩ := win
    have cnt2 := dropMove mw
    have uw := ut.ext (trans (extends_move m) (extends_move mw))
      (proper_move (proper_move ut.ok m) mw)
    exact .alice mw (ih w (by omega) uw gw dw rd (by omega))
end Zhu.Small
