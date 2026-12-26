import Barrier.Weights
namespace Zhu.Local
def unpack (j : Nat) : H := (first (j/65536),second j,first j)
theorem unpackKey (h : H) : unpack (key h) = h := by
  obtain ⟨x,y,z⟩ := h
  simp only [unpack,key,first,second,Prod.mk.injEq,Fin.ext_iff]
  omega
abbrev Record := Nat × Nat × Bill
def parseRecord (line : String) : Record :=
  match (line.trim.splitOn " ").map String.toNat! with
  | j::b::ts => (j,b,ts)
  | _ => (0,0,[])
def records := (((include_str "../dual.txt").trim).splitOn "\n").map parseRecord
def listed := records.map Prod.fst
theorem audited : records.length = 1679 ∧
    ∀ r ∈ records, validBill (unpack r.1) r.2.1 r.2.2 := by native_decide
theorem byRecord {h ss} (v : key h ∈ listed) (w : localTest h ss) :
    12 < ss.length := by
  obtain ⟨r,a,b⟩ := List.mem_map.mp v
  have e := audited.2 _ a
  rw [b,unpackKey] at e
  exact over12 w e
#print axioms byRecord
end Zhu.Local
