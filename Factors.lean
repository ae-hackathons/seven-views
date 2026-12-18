import MomentAudit

namespace Tomography.MomentAudit

/-- Infinite coefficient sequences, ordered by ascending exponent of s.
Multiplication by x*s + y*t needs just two neighboring coefficients. -/
def timesLine (v : Point) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => v.2 * f 0
  | k+1 => v.2 * f (k+1) + v.1 * f k

def factors (f : ℕ → ℤ) : List Point → ℕ → ℤ
  | [] => f
  | v::vs => timesLine v (factors f vs)

def orderAt (p : ℤ) (f : ℕ → ℤ) (e : ℕ) :=
  (¬ p ∣ f e) ∧ ∀ i < e, p ∣ f i

def frequency (p : ℤ) : List Point → ℕ
  | [] => 0
  | v::vs => if p ∣ v.2 then frequency p vs + 1 else frequency p vs

theorem factor_shift (p : ℤ) (hp : PrimeTest p) (v : Point)
    (primitive : ¬ (p ∣ v.1 ∧ p ∣ v.2))
    (f : ℕ → ℤ) (e : ℕ) (ord : orderAt p f e) :
    orderAt p (timesLine v f) (if p ∣ v.2 then e+1 else e) := by
  have ndiv (x : ℤ) (h : ¬p ∣ x) : ¬ p ∣ x * f e :=
    fun z => (hp.2 _ _ z).elim h ord.1
  split
  next hy =>
    constructor
    · intro d
      have t := dvd_sub d (dvd_mul_of_dvd_left hy (f (e+1)))
      rw [timesLine,add_sub_cancel_left] at t
      exact ndiv v.1 (fun hx => primitive ⟨hx,hy⟩) t
    · rintro (_|i) lt
      · exact dvd_mul_of_dvd_left hy _
      · exact dvd_add (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_right (ord.2 i (by omega)) _)
  next ny =>
    constructor
    · intro d
      cases e with
      | zero => exact ndiv v.2 ny d
      | succ i =>
        have t := dvd_sub d (dvd_mul_of_dvd_right (ord.2 i (by omega)) v.1)
        rw [timesLine,add_sub_cancel_right] at t
        exact ndiv v.2 ny t
    · rintro (_|i) lt
      · exact dvd_mul_of_dvd_right (ord.2 _ lt) _
      · exact dvd_add (dvd_mul_of_dvd_right (ord.2 _ lt) _)
          (dvd_mul_of_dvd_right (ord.2 i (by omega)) _)

theorem product_order (p : ℤ) (hp : PrimeTest p) (f : ℕ → ℤ) (e : ℕ)
    (ord : orderAt p f e) (vs : List Point)
    (prim : ∀ v ∈ vs, ¬ (p ∣ v.1 ∧ p ∣ v.2)) :
    orderAt p (factors f vs) (frequency p vs + e) := by
  induction vs with
  | nil => simpa [frequency,factors]
  | cons v vs ih =>
    have h := factor_shift p hp v (prim v (by simp)) _ _
      (ih fun x hx => prim x (by simp [hx]))
    simp only [factors,frequency]
    split <;> split at h <;> first | contradiction | simpa [Nat.add_right_comm] using h

theorem twenty_from_factors (S : Finset Point) (w : Point → ℤ) (q : ℕ)
    (lo : 7 ≤ q) (hi : q ≤ 9) (vs : List Point) (seven : vs.length = 7)
    (prim : ∀ v ∈ vs, ¬ ((primeFor q : ℤ) ∣ v.1 ∧ (primeFor q : ℤ) ∣ v.2))
    (largest : vs.length ≤ (primeFor q + 1)*frequency (primeFor q) vs)
    (balanced : 2*frequency (primeFor q) vs ≤ vs.length)
    (below : ∀ i, deg i < q → moment S w i = 0)
    (nonzero : ∃ i ≤ q, moment S w (i,q-i) ≠ 0)
    (f : ℕ → ℤ) (residual : ∃ i ≤ q-7, ¬ (primeFor q : ℤ) ∣ f i)
    (cross : ∀ i ≤ q, ∀ j ≤ q,
      (q.choose i : ℤ) * moment S w (i,q-i) * factors f vs j =
      (q.choose j : ℤ) * moment S w (j,q-j) * factors f vs i) :
    20 ≤ S.card := by
  rw [seven] at largest balanced
  obtain ⟨i,ihigh,ni⟩ := residual
  let E := (Finset.range (q-7+1)).filter (fun k => ¬ (primeFor q : ℤ) ∣ f k)
  obtain ⟨e,he,least⟩ := E.exists_min_image id ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),ni⟩⟩
  obtain ⟨le,ne⟩ := Finset.mem_filter.mp he
  have ub := Finset.mem_range.mp le
  have ord : orderAt (primeFor q) f e := by
    refine ⟨ne,?_⟩
    intro j hj
    by_contra n
    exact (Nat.not_le_of_lt hj) (least j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),n⟩))
  have ok := product_order _ (units q lo hi).1 f e ord vs prim
  exact twenty S w q _ e lo hi largest balanced (by omega) below nonzero _ cross ok.1 ok.2

#print axioms twenty_from_factors
end Tomography.MomentAudit
