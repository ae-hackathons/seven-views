import Minors

namespace Tomography.Nine

/-- The homogeneous cubic has no nonzero rational root. -/
theorem cubic (m n : ℤ) (nz : m ≠ 0)
    (e : n^3 - 3*n*m^2 + m^3 = 0) : False := by
  have mod := congrArg (fun k : ℤ => k % 2) e
  dsimp at mod
  have p2 (k : ℤ) : k^2 % 2 = (k%2 * (k%2))%2 := by rw [sq, Int.mul_emod]
  have p3 (k : ℤ) : k^3 % 2 = ((k%2 * (k%2))%2 * (k%2))%2 := by
    rw [pow_succ,Int.mul_emod,p2]
  rw [Int.add_emod,Int.sub_emod,p3,p3,Int.mul_emod (3*n),Int.mul_emod 3,p2] at mod
  have both : m%2 = 0 ∧ n%2 = 0 := by
    rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with a|a <;>
      rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with b|b <;>
      rw [a,b] at mod <;> first | contradiction | exact ⟨a,b⟩
  have a : m = 2 * (m/2) := by omega
  have b : n = 2 * (n/2) := by omega
  apply cubic (m/2) (n/2) (by omega)
  rw [a,b] at e
  linarith
termination_by m.natAbs
decreasing_by omega

private theorem iterate (m n : ℤ) (z : ℕ → ℤ)
    (rec : ∀ j, n * z (j+1) = m * (z j + z (j+2))) (j : ℕ) :
    n^2 * z (j+2) = m^2 * (z j + 2*z (j+2) + z (j+4)) := by
  calc
    _ = n * (n * z (j+2)) := by ring
    _ = n * (m * (z (j+1) + z (j+3))) := by rw [rec (j+1)]
    _ = m * (n * z (j+1) + n * z (j+3)) := by ring
    _ = _ := by rw [rec j, rec (j+2)]; ring

theorem nine_period (m n : ℤ) (nz : m ≠ 0) (x : ℕ → ℤ)
    (per : ∀ j, x (j+9) = x j)
    (rec : ∀ j, n * (x (j+2) - x (j+1)) =
      m * ((x (j+1) - x j) + (x (j+3) - x (j+2)))) :
    x 6 = x 3 := by
  let z := fun j => x (j+3) - x j
  have r (j : ℕ) : n * z (j+1) = m * (z j + z (j+2)) := by
    unfold z
    linarith only [rec j, rec (j+1), rec (j+2)]
  have sum : z 0 + z 6 = -z 3 := by
    unfold z
    have eq : x 9 = x 0 := per 0
    norm_num
    linarith
  have g : n^3 * z 3 = m^3 * (z 0 + z 6) + 3*n*m^2 * z 3 := by
    calc
      _ = n^2 * (n * z 3) := by ring
      _ = m * (n^2 * z 2 + n^2 * z 4) := by rw [r 2]; ring
      _ = m^3 * (z 0 + z 6) + 3*m^2 * (m * (z 2 + z 4)) := by
        rw [iterate m n z r 0, iterate m n z r 2]
        norm_num
        ring
      _ = _ := by rw [← r 2]; ring
  rw [sum] at g
  have prod : (n^3 - 3*n*m^2 + m^3) * z 3 = 0 := by linarith only [g]
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (cubic m n nz))

private theorem coord (a b c x : Point) :
    offset c b * offset a x + offset a c * offset b x =
    offset a b * offset c x := by unfold offset; ring

private theorem equations (a b d : Point) (r s : ℕ → Point)
    (first : ∀ j, offset a (r j) = offset a (s j))
    (second : ∀ j, offset b (r j) = offset b (s (j+1)))
    (k : ℕ) (step : ∀ j, offset d (r j) = offset d (s (j+k+1))) (j : ℕ) :
    offset d b * (offset a (r (j+k+1)) - offset a (r j)) +
    offset a d * (offset b (r (j+k)) - offset b (r j)) = 0 := by
  rw [first (j+k+1), second (j+k)]
  have e := coord a b d (r j)
  rw [step j] at e
  linarith only [e, coord a b d (s (j+k+1))]

/-- Four parallel matchings, indexed cyclically on two sets of nine.
Consecutive shifts by 0,1,2,3 force a repeated projection in view a. -/
theorem four_shifts (a b c d : Point) (r s : ℕ → Point)
    (ab : offset a b ≠ 0) (cd : offset c d ≠ 0) (period : ∀ j, r (j+9) = r j)
    (first : ∀ j, offset a (r j) = offset a (s j))
    (second : ∀ j, offset b (r j) = offset b (s (j+1)))
    (third : ∀ j, offset c (r j) = offset c (s (j+2)))
    (fourth : ∀ j, offset d (r j) = offset d (s (j+3))) :
    offset a (r 6) = offset a (r 3) := by
  let m := offset a c * offset d b - offset c b * offset a d
  let n := 2 * offset c b * offset a d - offset a c * offset d b
  have nz : m ≠ 0 := by
    have eq : m = -(offset a b * offset c d) := by unfold m offset; ring
    rw [eq]
    exact neg_ne_zero.mpr (mul_ne_zero ab cd)
  apply nine_period m n nz (fun j => offset a (r j)) (fun j => by dsimp; rw [period])
  intro j
  have g := equations a b c r s first second 1 third
  have f := equations a b d r s first second 2 fourth j
  have u := congrArg (fun t => offset a d * t) (g j)
  have v := congrArg (fun t => offset a d * t) (g (j+1))
  have w := congrArg (fun t => offset a c * t) f
  dsimp at u v w
  unfold n m
  linarith only [u,v,w]

end Tomography.Nine
