import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

namespace Tomography

abbrev Point := ℤ × ℤ

/-- Constant on each line parallel to d. -/
def offset (d p : Point) : ℤ := d.1 * p.2 - d.2 * p.1

def xray (A : Finset Point) (d : Point) (k : ℤ) : ℕ :=
  (A.filter fun p => offset d p = k).card

structure Directions (D : Finset Point) : Prop where
  valid : ∀ d ∈ D, d ≠ (0, 0)
  separate : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → offset d e ≠ 0

theorem intersect {d e p q : Point} (h : offset d e ≠ 0)
    (hd : offset d q = offset d p) (he : offset e q = offset e p) : q = p := by
  have hx : offset d e * (q.1 - p.1) = 0 := by
    calc
      _ = e.1 * (offset d q - offset d p) - d.1 * (offset e q - offset e p) := by
        unfold offset
        ring
      _ = 0 := by rw [hd, he]; ring
  have hy : offset d e * (q.2 - p.2) = 0 := by
    calc
      _ = e.2 * (offset d q - offset d p) - d.2 * (offset e q - offset e p) := by
        unfold offset
        ring
      _ = 0 := by rw [hd, he]; ring
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h))

private theorem inclusion {A B D : Finset Point} (dirs : Directions D)
    (size : B.card < D.card) (same : ∀ d ∈ D, xray A d = xray B d) : A ⊆ B := by
  intro p hp
  by_contra missing
  -- Each line through p contains a witness in B.
  have witness : ∀ d ∈ D, ∃ q ∈ B, offset d q = offset d p := by
    intro d hd
    have pos : 0 < xray A d (offset d p) :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    rw [same d hd] at pos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp pos
    exact ⟨q, Finset.mem_filter.mp hq⟩
  choose! f mem line using witness
  -- Two different directions can only share p, which is missing.
  apply (Nat.not_le.mpr size)
  apply Finset.card_le_card_of_injOn f mem
  intro d hd e he eq
  by_contra ne
  have h := line e he
  rw [← eq] at h
  exact missing ((intersect (dirs.separate d hd e he ne) (line d hd) h) ▸ mem d hd)

/-- Rényi's theorem for two lattice images with at most n points each. -/
theorem renyi {A B D : Finset Point} {n : ℕ} (dirs : Directions D)
    (ha : A.card ≤ n) (hb : B.card ≤ n) (count : n + 1 ≤ D.card)
    (same : ∀ d ∈ D, xray A d = xray B d) : A = B :=
  Finset.Subset.antisymm (inclusion dirs (lt_of_le_of_lt hb count) same)
    (inclusion dirs (lt_of_le_of_lt ha count) fun d hd => (same d hd).symm)

end Tomography
