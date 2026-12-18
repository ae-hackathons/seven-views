import Atoms
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Tomography.Audit
structure Term where
  k : ℤ
  a : V
  b : V
  c : V
  d : V

structure Cert where
  i : V
  j : V
  scale : ℤ
  terms : List Term

abbrev Mat := V → V → ℤ

def value (w : Mat) : List Term → ℤ
  | [] => 0
  | e::es => e.k * (w e.a e.c + w e.b e.d - w e.a e.d - w e.b e.c) + value w es

def delta (i j a b : V) : ℤ := if i = a then (if j = b then 1 else 0) else 0

def basis (i j a b : V) : ℤ :=
  if a = 0 ∨ b = 0 then 0 else delta i j a b - delta i j b a

def legal (t : Table) (e : Term) :=
  t.any fun r => r.contains (e.a,e.b) && r.contains (e.c,e.d)

def verified (t : Table) (c : Cert) :=
  decide (0 < c.i.val ∧ c.i < c.j ∧ c.j.val < 14 ∧ c.scale ≠ 0) &&
  c.terms.all (legal t) &&
  (List.finRange 16).all fun i => (List.finRange 16).all fun j =>
    value (basis i j) c.terms == c.scale * basis i j c.i c.j

variable {t : Table} {w : Mat}

private theorem vanish (sys : MinorSystem (Rel t) w) (es : List Term)
    (ok : es.all (legal t) = true) : value w es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨head,rest⟩ := ok
    obtain ⟨r,hr,h⟩ := List.any_eq_true.mp head
    have rel : Rel t e.a e.b e.c e.d := ⟨r,hr,by simpa using h⟩
    rw [value, sys.parallel _ _ _ _ rel, ih rest]
    ring

private theorem delta_sum (w : Mat) (a b : V) :
    (∑ i : V, ∑ j : V, w i j * delta i j a b) = w a b := by
  simp [delta, mul_ite]

private theorem expand (sys : MinorSystem (Rel t) w) (origin : ∀ i, w 0 i = 0)
    (a b : V) :
    (∑ i : V, ∑ j : V, w i j * basis i j a b) = 2 * w a b := by
  by_cases zero : a = 0 ∨ b = 0
  · rcases zero with rfl|rfl
    · simp [basis,origin]
    · simp [basis,sys.skew a 0,origin]
  simp only [basis, if_neg zero, mul_sub, Finset.sum_sub_distrib]
  rw [delta_sum,delta_sum,sys.skew b a]
  ring

private theorem value_sum (sys : MinorSystem (Rel t) w) (origin : ∀ i, w 0 i = 0)
    (es : List Term) :
    (∑ i : V, ∑ j : V, w i j * value (basis i j) es) = 2 * value w es := by
  induction es with
  | nil => simp [value]
  | cons e es ih =>
    simp only [value, mul_add, Finset.sum_add_distrib]
    have dist (i j : V) (z : ℤ) : w i j * (e.k * z) = e.k * (w i j * z) := by ring
    rw [ih]
    simp only [dist, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, expand sys origin]
    ring

theorem verified_sound (c : Cert) (ok : verified t c = true)
    (sys : MinorSystem (Rel t) w) (origin : ∀ i, w 0 i = 0)
    (hull : ∀ i j : V, 0 < i.val → i < j → j.val < 14 → w i j ≠ 0) : False := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hi,hij,hj,hs⟩,leg⟩,coeff⟩ := ok
  have eq (i j : V) : value (basis i j) c.terms = c.scale * basis i j c.i c.j := by
    have r := List.all_eq_true.mp coeff i (by simp)
    exact eq_of_beq (List.all_eq_true.mp r j (by simp))
  have e := value_sum sys origin c.terms
  have swap (i j : V) :
      w i j * (c.scale * basis i j c.i c.j) = c.scale * (w i j * basis i j c.i c.j) := by ring
  simp only [eq,swap,← Finset.mul_sum,expand sys origin,vanish sys _ leg,mul_zero] at e
  exact mul_ne_zero hs (mul_ne_zero (by decide : (2:ℤ) ≠ 0) (hull _ _ hi hij hj)) e


def derivable (t : Table) (proof target : List Term) :=
  proof.all (legal t) &&
  (List.finRange 16).all fun i => (List.finRange 16).all fun j =>
    value (basis i j) proof == value (basis i j) target

theorem consequence {proof target : List Term} (ok : derivable t proof target = true)
    (sys : MinorSystem (Rel t) w) (origin : ∀ i, w 0 i = 0) : value w target = 0 := by
  simp only [derivable,Bool.and_eq_true] at ok
  have eq (i j : V) : value (basis i j) proof = value (basis i j) target := by
    have r := List.all_eq_true.mp ok.2 i (by simp)
    exact eq_of_beq (List.all_eq_true.mp r j (by simp))
  have e := value_sum sys origin proof
  simp only [eq,value_sum sys origin,vanish sys _ ok.1,mul_zero] at e
  omega

end Tomography.Audit
