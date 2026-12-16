import Lean.Sim
import Lean.Descent
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}
theorem frozen {j c} (a : room s j = 0) (e : Ext s t) (h : occurs t j c) : occurs s j c := by
  obtain ⟨x,b,d⟩ := h
  cases g : s x with
  | none => have := (room_pos s j).mpr ⟨x,b,g⟩;omega
  | some u =>
    have := e _ _ g
    rw [d] at this
    exact ⟨x,b,by rw [g,Option.some.inj this]⟩

theorem sealU (o : Model s z f l) {c} (a : has (f c) 76 = true) (e : Ext s t)
    (pt : Proper t) : ¬occurs t 1 c := by
  intro u
  have n := fun {j : Nat} => @no_seen _ _ 1 pt c u (by decide) j
  rw [has76,has12,Bool.or_eq_true,Bool.or_eq_true] at a
  rcases a with (a|a)|a
  · exact n (j:=4) (by decide) (occ_ext e ((o.exacts c 4 (by decide)).mp a))
  · exact n (j:=8) (by decide) (occ_ext e ((o.exacts c 8 (by decide)).mp a))
  · exact n (j:=32) (by decide) (occ_ext e (o.sat c a))

theorem sealSat {c} (a : occurs s 32 c) (e : Ext s t) (pt : Proper t) :
    ¬occurs t 1 c ∧ ¬occurs t 2 c :=
  ⟨fun u => no_seen pt u (by decide) (j:=32) (by decide) (occ_ext e a),
   fun u => no_seen pt u (by decide) (j:=32) (by decide) (occ_ext e a)⟩

def idx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) : Fin k :=
  l[i]'(by simpa [o.cs] using hi)

theorem atIdx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) :
    code z i = f (idx o i hi) := index o i (by simpa [o.cs] using hi)

theorem apart (o : Model s z f l) {i j} {a : i < z.cs.length} {b : j < z.cs.length}
    (ne : i ≠ j) : idx o i a ≠ idx o j b :=
  fun e => ne (injIdx o.cols (by simpa [o.cs] using a) (by simpa [o.cs] using b) e)

theorem protectK (o : Model s z f l) (h : z.h = 0) (i) (hi : i < z.cs.length)
    (g : keep z i = true) (e : Ext s t) (pt : Proper t) :
    ¬occurs t 4 (idx o i hi) ∧ ¬occurs t 8 (idx o i hi) := by
  simp only [keep,atIdx o i hi,has12,has17,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.or_eq_false_iff,beq_iff_eq] at g
  obtain ⟨a,b,d,h8,r⟩ := ext_mask o (idx o i hi)
  rw [o.h] at h
  refine ⟨fun u => ?_,fun w => Bool.false_ne_true (g.1.2.symm.trans (h8.mpr (frozen h e w)))⟩
  rcases g.2 with g'|g'|g'
  · rw [o.d] at g'
    exact Bool.false_ne_true (g.1.1.symm.trans (d.mpr (frozen g' e u)))
  · exact no_seen pt u (by decide) (j:=1) (by decide) (occ_ext e (a.mp g'))
  · exact no_seen pt u (by decide) (j:=16) (by decide) (occ_ext e (r.mp g'))

theorem protectR (o : Model s z f l) (i) (hi : i < z.cs.length)
    (g : removable z i = true) (e : Ext s t) (pt : Proper t) : ¬occurs t 1 (idx o i hi) := by
  simp only [removable,atIdx o i hi,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq] at g
  rcases g.2 with a|a
  · rw [o.u] at a
    intro w
    have := (o.exacts _ 1 (by decide)).mpr (frozen a e w)
    grind
  exact sealU o a e pt
end Zhu.Control
