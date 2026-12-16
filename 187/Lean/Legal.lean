import Lean.Model
namespace Zhu.Control
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem forb (p : Proper s) {x y c} (hx : s x = some c) (hy : s y = some c)
    (e : adj x y = true) : False := p _ _ _ e hx hy

theorem CT {x : V} (hx : kind x ≤ 8) (c : Fin k) :
    Legal s x c ↔ s x = none ∧ ∀ r, access (kind x) r = true → ¬occurs s r c := by
  unfold Legal occurs
  constructor
  · rintro ⟨z0,g⟩
    refine ⟨z0,?_⟩
    rintro j a ⟨y,rfl,h⟩
    exact g y ((ctl_adj x y hx).mpr a) h
  · rintro ⟨z0,g⟩
    exact ⟨z0,fun y a h => g _ ((ctl_adj x y hx).mp a) ⟨y,rfl,h⟩⟩

theorem ext_mask (o : Model s z f l) (c : Fin k) :
    (has (f c) 1 = true ↔ occurs s 1 c) ∧
    (has (f c) 2 = true ↔ occurs s 2 c) ∧
    (has (f c) 4 = true ↔ occurs s 4 c) ∧
    (has (f c) 8 = true ↔ occurs s 8 c) ∧
    (has (f c) 16 = true ↔ occurs s 16 c) :=
  ⟨o.exacts c 1 (by decide),o.exacts c 2 (by decide),o.exacts c 4 (by decide),
   o.exacts c 8 (by decide),o.exacts c 16 (by decide)⟩

theorem no_seen {r} (p : Proper s) {c} (h : occurs s r c) (hr : r ≤ 8) {j}
    (a : access r j) : ¬occurs s j c := by
  obtain ⟨x,e,g⟩ := h
  rintro ⟨y,u,v⟩
  exact forb p g v ((ctl_adj x y (by omega)).mpr (by rwa [e,u]))

theorem index (o : Model s z f l) (i) (hi : i < l.length) :
    z.cs[i]?.getD 0 = f l[i] := by
  rw [o.cs,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map];rfl

theorem u_move (o : Model s z f l) {c} (h : has (f c) 1) {x} (j : kind x = 1) (e : s x = none) :
    Legal s x c :=
  (CT (by omega) c).mpr ⟨e,fun _ a => no_seen o.ok ((o.exacts c 1 (by decide)).mp h)
    (by decide) (by rwa [j] at a)⟩

theorem a_move (o : Model s z f l) {c} (h : has (f c) 72 = false)
    (g : z.u = 4 ∨ has (f c) 3 = true) {x} (j : kind x = 2) (e : s x = none) :
    Legal s x c := by
  refine (CT (by omega) c).mpr ⟨e,?_⟩
  intro i a
  rw [j] at a
  have ai : i = 8 ∨ i = 32 := by simpa [access] using a
  have h8 := o.exacts c 8 (by decide)
  rw [has72] at h
  rcases ai with rfl|rfl
  · grind
  rcases g with g|g
  · have aa := o.allS (by rw [←o.u];exact g) c
    grind
  rw [has3,Bool.or_eq_true] at g
  rcases g with g|g
  · exact no_seen o.ok ((o.exacts c 1 (by decide)).mp g) (by decide) (by decide)
  · exact no_seen o.ok ((o.exacts c 2 (by decide)).mp g) (by decide) (by decide)

theorem db_move (o : Model s z f l) (x : V) (j : kind x = 4 ∨ kind x = 8) (e : s x = none) (c) :
    Legal s x c ↔ has (f c) (if kind x = 4 then 17 else 19) = false := by
  obtain ⟨a,b,_,_,d⟩ := ext_mask o c
  rw [CT (by omega),and_iff_right e]
  rcases j with j|j
  · simp [j,access,has17]; grind
  · simp [j,access,has19,has3]; grind

theorem Ucount {x : V} (e : s x = none) : 0 < room s (kind x) :=
  (room_pos _ _).mpr ⟨x,rfl,e⟩

theorem abstract_move (o : Model s z f l) {x : V} {c} (h : Legal s x c)
    (i) (hi : i < l.length) (hc : l[i] = c)
    (r : Nat) (hr : represents s x r) (hs : r = 32 → z.u = 4) :
    legal false z (r,i) = true := by
  have zc : i < z.cs.length := by simpa [o.cs] using hi
  have size := Ucount h.1
  have jf := index o i hi
  rw [hc,List.getElem?_eq_getElem zc,Option.getD_some] at jf
  have no (j) (g : j ≤ 8) (a : access j (kind x)) : ¬occurs s j c := by
    rintro ⟨y,e,v⟩
    exact h.2 y (by rw [symmetric];exact (ctl_adj y x (by omega)).mpr (by rwa [e])) v
  have nh (j) (e : kind x ≤ 8) (a : access (kind x) j) := ((CT e c).mp h).2 j a
  obtain ⟨a,b,d,f8,t⟩ := ext_mask o c
  have ss := o.sat c
  rcases hr with ⟨rfl,g⟩|⟨rfl,_⟩
  · rcases kind_cases x with j|j|j|j|j|j|j <;> rw [j] at size ⊢
    · have e4 := nh 4 (by omega) (by rw [j];decide)
      have e8 := nh 8 (by omega) (by rw [j];decide)
      have e32 := nh 32 (by omega) (by rw [j];decide)
      simp [legal,zc,jf,has76,has12,o.u,size]; grind
    · have e8 := nh 8 (by omega) (by rw [j];decide)
      have e32 := nh 32 (by omega) (by rw [j];decide)
      simp [legal,zc,jf,has72,o.a,size]; grind
    · have hh := (db_move o x (.inl j) h.1 c).mp h
      simpa [legal,zc,jf,j,o.d,size] using hh
    · have hh := (db_move o x (.inr j) h.1 c).mp h
      simpa [legal,zc,jf,j,o.h,size] using hh
    · have e4 := no 4 (by decide) (by rw [j];decide)
      have e8 := no 8 (by decide) (by rw [j];decide)
      simp [legal,zc,jf,has12]; grind
    · have e1 := no 1 (by decide) (by rw [j];decide)
      have e2 := no 2 (by decide) (by rw [j];decide)
      simp [legal,zc,jf,has3,hs j]; grind
    · contradiction
  · simp [legal,zc]
end Zhu.Control
