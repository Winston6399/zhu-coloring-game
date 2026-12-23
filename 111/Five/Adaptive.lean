import Five.Hybrid
namespace Zhu
variable {k : Nat} {s : Board k} {v p q x y : Fin k}

theorem Instant.move {t : Board k} (h : Instant s p v v x y) (e : Ext s t)
    (np : ¬occurs t 1 p) : Instant t p v v x y := by
  refine ⟨h.vx,h.vy,h.qx,h.qy,⟨np,h.ban.2⟩,fun u eu => h.keep u (trans e eu),?_⟩
  intro c
  rcases h.cover c with a|a|a
  · exact .inl (occ_ext e a)
  · exact .inr (.inl (occ_ext e a))
  exact .inr (.inr a)

theorem adaptive {a b : Fin k} (hp : Instant s p v v x y) (hq : Instant s q v v a b)
    (ne : p ≠ q) : After s v := by
  intro z t nz m e _
  obtain ⟨j,d,_,rfl⟩ := m
  have avoid (r : Fin k) (old : ¬occurs s 1 r) (diff : d ≠ r) :
      ¬occurs (put (put s z v) j d) 1 r := by
    rintro ⟨w,kw,rw⟩
    have wz : z ≠ w := by intro eq;exact nz (eq.symm ▸ kw)
    by_cases jw : j = w
    · exact diff (Option.some.inj (by simpa [put,jw] using rw : some d = some r))
    exact old ⟨w,kw,by simpa [put,wz,jw] using rw⟩
  by_cases eq : d = p
  · exact ⟨_,_,_,hq.move e (avoid q hq.ban.1 (eq ▸ ne))⟩
  exact ⟨_,_,_,hp.move e (avoid p hp.ban.1 eq)⟩

theorem hybridLegal (blank : s 41 = none) (nu : ¬occurs s 1 v)
    (na : ¬occurs s 2 v) (ne : ¬occurs s 4 v) (nc : ¬occurs s 32 v) : Legal s 41 v := by
  have geom : ∀ i, adj 41 i → kind i = 1 ∨ kind i = 2 ∨ kind i = 4 ∨ kind i = 32 := by native_decide
  refine ⟨blank,?_⟩
  intro i g h
  rcases geom i g with a|a|a|a
  · exact nu ⟨_,a,h⟩
  · exact na ⟨_,a,h⟩
  · exact ne ⟨_,a,h⟩
  exact nc ⟨_,a,h⟩

theorem late (sp : Proper s) (plan : Plan s p v v x y)
    (nu : ¬occurs s 1 v) (na : ¬occurs s 2 v)
    (ge : ∀ t, Ext s t → Proper t → ¬occurs t 4 v)
    (m : used s ≤ 5) (lg : Legal s 41 v) : ¬ Wins true s := by
  by_cases fresh : Fresh s
  · exact descend plan sp rfl na ge nu fresh
  exact hybrid sp plan.after (reserve (.inr ⟨m,fresh⟩)) lg

theorem hybrid_space {t : Nat} (h : Space s t) (z : V) (c : Fin k) (hz : kind z = 1024) :
    Space (put s z c) t := by
  have iso : ∀ z, kind z = 1024 → wide z = false ∧ ∀ i, inT i z = false := by native_decide
  have u : used (put s z c) = used s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,(iso z hz).2]
  have eq : hit (put s z c) wide = hit s wide := Bool.eq_iff_iff.mpr (by simp [hitPut,(iso z hz).1])
  unfold Space at *
  rw [eq,u]
  exact h
end Zhu
