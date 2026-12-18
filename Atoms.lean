import Minors

namespace Tomography.Audit
abbrev V := Fin 16
abbrev Row := List (V × V)
abbrev Table := List Row

def Rel (t : Table) (i j k l : V) : Prop :=
  ∃ r ∈ t, (i,j) ∈ r ∧ (k,l) ∈ r

def Fits (r : Row) (u : ℕ) : Prop :=
  ∀ e ∈ r, u.testBit e.1 = u.testBit e.2

def Covers (t : Table) (u v : ℕ) : Prop :=
  ∀ r ∈ t, Fits r u ∨ Fits r v ∨ Fits r (u ^^^ v)

-- Truth table indexed by all 16-bit vertex labelings.
def atom (i : V) : ℕ :=
  let b := (1:ℕ) <<< (1 <<< i.val)
  (((1:ℕ) <<< 65536) - 1) / (b+1) * b

private theorem atom_check : ∀ i : V, let a := atom i; (List.range 65536).all (fun m =>
    a.testBit m == m.testBit i.val) = true := by native_decide

theorem atom_spec : ∀ i : V, ∀ m : Fin 65536,
    (atom i).testBit m.val = m.val.testBit i.val := by
  intro i m
  exact eq_of_beq (List.all_eq_true.mp (atom_check i) m (List.mem_range.mpr m.isLt))

end Tomography.Audit
