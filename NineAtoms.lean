import Minors

namespace Tomography.Nine
abbrev V := Fin 18
abbrev Row := List (V × V)
abbrev Table := List Row

def Rel (t : Table) (i j k l : V) : Prop :=
  ∃ r ∈ t, (i,j) ∈ r ∧ (k,l) ∈ r

def Fits (r : Row) (u : ℕ) : Prop :=
  ∀ e ∈ r, u.testBit e.1 = u.testBit e.2

def Covers (t : Table) (u v : ℕ) : Prop :=
  ∀ r ∈ t, Fits r u ∨ Fits r v ∨ Fits r (u ^^^ v)

-- Build truth tables for individual bits by concatenating half tables.
def truth (f : ℕ → Bool) (base : ℕ) : ℕ → ℕ
  | 0 => (f base).toNat
  | n+1 => truth f base n ||| (truth f (base+2^n) n <<< (2^n))

private theorem truth_ok (f : ℕ → Bool) (n base : ℕ) :
    truth f base n < 2^(2^n) ∧
    ∀ k < 2^n, (truth f base n).testBit k = f (base+k) := by
  induction n generalizing base with
  | zero =>
    rw [truth]
    constructor
    · cases f base <;> decide
    · intro k hk
      have : k=0 := by simpa using hk
      subst k
      cases hh : f base <;> simp [hh]
  | succ n ih =>
    obtain ⟨lo,lp⟩ := ih base
    obtain ⟨hi,hp⟩ := ih (base+2^n)
    rw [truth,pow_succ,mul_two]
    constructor
    · apply Nat.or_lt_two_pow
      · exact lo.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      · rw [Nat.shiftLeft_eq,pow_add]
        exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)
    · intro k hk
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases h : k < 2^n
      · simp [lp k h,show ¬ k ≥ 2^n by omega]
      · have eq : (truth f base n).testBit k = false := Nat.testBit_lt_two_pow
          (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [eq,hp _ (by omega),show base+2^n+(k-2^n)=base+k by omega]
        simp [show k ≥ 2^n by omega]

def atom (i : V) : ℕ :=
  let b := (1:ℕ) <<< (1 <<< i.val)
  (((1:ℕ) <<< 262144) - 1) / (b+1) * b
private theorem fast : ∀ i : V, atom i = truth (fun x => x.testBit i) 0 18 := by native_decide
theorem atom_spec (i : V) (m : Fin 262144) :
    (atom i).testBit m.val = m.val.testBit i.val := by
  rw [fast]
  simpa using (truth_ok (fun x => x.testBit i) 18 0).2 m m.isLt

end Tomography.Nine
