import Wide.Space
import Wide.Control
namespace Wide.Control
variable [G : Layout]
variable {k : Nat} {s : Board k} {z : S}

structure Tags (s : Board k) (f : Fin k → Nat) : Prop where
  exacts : ∀ d j, j ∈ [1,2,4,8,16] → (has (f d) j = true ↔ occurs s j d)
  sat : ∀ d, has (f d) 64 → occurs s 32 d
  allS : ∀ d, occurs s 32 d → has (f d) 64

structure Model (s : Board k) (z : S) (f : Fin k → Nat) (l : List (Fin k)) : Prop extends Tags s f where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  h : z.h = room s 8
  space : Space s z.t z.g
  ok : Proper s
def Sim (s : Board k) (z : S) := ∃ f l, Model s z f l

def represents (_s : Board k) (x : V) (r : Nat) : Prop :=
  (r = kind x ∧ r ≠ 64) ∨
  (r = 0 ∧ kind x = 64)

omit G in
theorem bits : ∀ r : Fin 65, ∀ j : Fin 17,
    r.val ∈ [0,1,2,4,8,16,32] → j.val ∈ [1,2,4,8,16] →
    (has (if r.val = 32 then 64 else r.val) j.val = true ↔ r.val = j.val) := by native_decide
variable {f : Fin k → Nat} {l : List (Fin k)}
theorem tag_step (h : Tags s f) (x : V) (c : Fin k) (z0 : s x = none) (r)
    (hr : represents s x r) : Tags (Wide.put s x c) (upd f c r) := by
  have kindx := kind_cases x
  have rr : r ∈ [0,1,2,4,8,16,32] := by unfold represents at hr; simp; grind
  have less : r < 65 := by simp at rr; omega
  have b64 : has (if r = 32 then 64 else r) 64 = true ↔ r = 32 := by
    have hh : ∀ j : Fin 65, j.val ∈ [0,1,2,4,8,16,32] →
      (has (if j.val = 32 then 64 else j.val) 64 = true ↔ j.val = 32) := by native_decide
    exact hh ⟨r,less⟩ rr
  constructor
  · intro d j hj
    have jl : j < 17 := by simp at hj; omega
    have bit : has (if r = 32 then 64 else r) j = true ↔ r = j := bits ⟨r,less⟩ ⟨j,jl⟩ rr hj
    have e := h.exacts d j hj
    rw [occ_put _ _ _ z0]
    unfold upd
    split <;> simp only [has_or,Bool.or_eq_true,bit,e] <;> unfold represents at hr <;> simp at hj <;> grind
  · intro d
    rw [occ_put _ _ _ z0]
    have e := h.sat d
    unfold upd
    split <;> (try simp only [has_or,Bool.or_eq_true,b64]) <;> unfold represents at hr <;> grind
  · intro d
    have e := h.allS d
    rw [occ_put _ _ _ z0]
    unfold upd
    split <;> (try simp only [has_or,Bool.or_eq_true,b64]) <;> unfold represents at hr <;> grind

theorem advance_sim (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V) (hr : represents s x r) (act : Legal s x l[i])
    (sp : Space (Wide.put s x l[i]) (play b z (r,i)).t (play b z (r,i)).g) :
    Sim (Wide.put s x l[i]) (play b z (r,i)) := by
  let fn := upd f l[i] r
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := if r = 0 then l else l.mergeSort rel
  have pm : ls.Perm l := by unfold ls; split; exact List.Perm.refl _; exact List.mergeSort_perm _ _
  have ru (j : Nat) (m : j ∈ [1,2,4,8]) :
      room s j - (r == j).toNat = room (Wide.put s x l[i]) j := by
    have e : (r == j) = (kind x == j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      unfold represents at hr
      simp at m
      grind
    rw [e,← room_update s x l[i] act.1 j]
    omega
  refine ⟨fn,ls,tag_step o.toTags x l[i] act.1 r hr,pm.nodup_iff.mpr o.cols,
    fun c => pm.symm.subset (o.cover c),?_,?_,sp,
    proper_move o.ok ⟨_,_,act,rfl⟩⟩
  · simp only [play,o.cs,List.getElem?_eq_getElem (show i < (l.map f).length by simpa using hi),
      Option.getD_some,List.getElem_map,ls]
    by_cases a : r = 0
    · simp [a,fn,upd]
    · have eq : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
        List.map_mergeSort (fun _ _ _ _ => rfl)
      rw [if_neg a,eq]
      simp [a,fn,change_map o.cols f r i hi]
  · simp only [play,o.h]; exact ru 8 (by decide)
end Wide.Control

namespace Wide.Control
variable [G : Layout]
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem forb (p : Proper s) {x y c} (hx : s x = some c) (hy : s y = some c)
    (e : adj x y = true) : False := p _ _ _ e hx hy

theorem CT {x : V} (hx : kind x = 8) (c : Fin k) :
    Legal s x c ↔ s x = none ∧ ∀ r, access (kind x) r = true → ¬occurs s r c := by
  unfold Legal occurs
  constructor
  · rintro ⟨z0,g⟩
    refine ⟨z0,?_⟩
    rintro j a ⟨y,rfl,h⟩
    exact g y (ctl_adj x y (by omega) a) h
  · rintro ⟨z0,g⟩
    exact ⟨z0,fun y a h => g _ (G.hub x y hx a) ⟨y,rfl,h⟩⟩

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
  exact forb p g v (ctl_adj x y (by omega) (by rwa [e,u]))

theorem index (o : Model s z f l) (i) (hi : i < l.length) :
    z.cs[i]?.getD 0 = f l[i] := by
  rw [o.cs,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map];rfl

theorem db_move (o : Model s z f l) (x : V) (j : kind x = 8) (e : s x = none) (c) :
    Legal s x c ↔ has (f c) 19 = false := by
  obtain ⟨a,b,_,_,d⟩ := ext_mask o c
  rw [CT j,and_iff_right e]
  simp [j,access,has19,has3]; grind

theorem Ucount {x : V} (e : s x = none) : 0 < room s (kind x) :=
  (room_pos _ _).mpr ⟨x,rfl,e⟩

theorem abstract_move (o : Model s z f l) {x : V} {c} (h : Legal s x c)
    (i) (hi : i < l.length) (hc : l[i] = c)
    (r : Nat) (hr : represents s x r) :
    legal false z (r,i) = true := by
  have zc : i < z.cs.length := by simpa [o.cs] using hi
  have size := Ucount h.1
  have jf := index o i hi
  rw [hc,List.getElem?_eq_getElem zc,Option.getD_some] at jf
  have no (j) (g : j ≤ 8) (a : access j (kind x)) : ¬occurs s j c := by
    rintro ⟨y,e,v⟩
    exact h.2 y (by rw [symmetric];exact ctl_adj y x (by omega) (by rwa [e])) v
  have nh (j) (e : kind x ≤ 8) (a : access (kind x) j) : ¬occurs s j c := by
    rintro ⟨y,hy,ey⟩
    exact h.2 y (ctl_adj x y e (by rwa [hy])) ey
  obtain ⟨a,b,d,f8,t⟩ := ext_mask o c
  have ss := o.sat c
  rcases hr with ⟨rfl,g⟩|⟨rfl,_⟩
  · rcases kind_cases x with j|j|j|j|j|j|j <;> rw [j] at size ⊢
    · have e8 := nh 8 (by omega) (by rw [j];decide)
      have e32 := nh 32 (by omega) (by rw [j];decide)
      simp [legal,zc,jf,has72]; grind
    · have e8 := nh 8 (by omega) (by rw [j];decide)
      have e32 := nh 32 (by omega) (by rw [j];decide)
      simp [legal,zc,jf,has72]; grind
    · have e16 := nh 16 (by omega) (by rw [j];decide)
      simp [legal,zc,jf]; grind
    · have hh := (db_move o x j h.1 c).mp h
      simpa [legal,zc,jf,o.h,size] using hh
    · have e4 := no 4 (by decide) (by rw [j];decide)
      have e8 := no 8 (by decide) (by rw [j];decide)
      simp [legal,zc,jf,has12]; grind
    · have e1 := no 1 (by decide) (by rw [j];decide)
      have e2 := no 2 (by decide) (by rw [j];decide)
      simp [legal,zc,jf,has3]; grind
    · contradiction
  · simp [legal,zc]
end Wide.Control
