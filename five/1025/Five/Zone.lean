import Five.Space
namespace Zhu
abbrev Depth := Fin 4
def branch (a : Group) (l : Leaf) (d : Depth) : V :=
  ⟨9+127*a.val+(2^d.val-1+l.val/2^(4-d.val))%15, by omega⟩
def zone (a : Group) (l : Leaf) (d : Nat) (z : V) : Bool :=
  let p := pos z.val
  let k := if p < 15 then depth p else 4
  let i := if p < 15 then p+1-2^k else leaf z.val
  inT a z && d ≤ k && i / 2^(k-d) == l.val / 2^(4-d)
def flip (l : Leaf) (d : Depth) : Leaf := ⟨(l.val ^^^ 2^(3-d.val)) % 16,by omega⟩
def level (d : Depth) := if d.val % 2 == 0 then 64 else 128
theorem baseZone : ∀ a l, zone a l 0 = inT a := by
  have h : ∀ a l z, zone a l 0 z = inT a z := by native_decide
  exact fun a l => funext (h a l)
theorem inside : ∀ a l (d : Depth), zone a l d.val (branch a l d) ∧
    zone a l d.val (root a l) ∧ branch a l d ≠ root a l ∧ kind (branch a l d) = level d ∧
    ∀ y, adj (branch a l d) y → kind y = 1 ∨
     kind y = (if d.val%2 = 0 then 2 else 4) ∨ zone a l d.val y := by native_decide
theorem child : ∀ a l (d : Depth),
    let j := flip l d
    let u := zone a l (d.val+1)
    let v := zone a j (d.val+1)
    u (branch a l d) = false ∧ v (branch a l d) = false ∧
    (∀ i : Depth, i.val ≤ d.val → branch a j i = branch a l i) ∧
    ∀ z, (u z → v z = false) ∧ (u z → zone a l d.val z) ∧ (v z → zone a l d.val z) :=
  by native_decide
theorem lastZone : ∀ a l z, zone a l 4 z =
    (inT a z && pos z.val ≥ 15 && leaf z.val == l.val) := by native_decide
theorem conflict : ∀ a l i, i ≠ 0 →
    (adj (ringV a l i) (branch a l 0) ∨ adj (ringV a l i) (branch a l 1)) ∧
    (adj (ringV a l i) (branch a l 2) ∨ adj (ringV a l i) (branch a l 3)) := by native_decide
end Zhu
