import PowerSums

namespace Tomography.MomentAudit

abbrev SeqZ := ℕ → ℤ
def tailZ (f : SeqZ) (i : ℕ) := f (i+1)
def ev (n : ℕ) (f : SeqZ) (s t : ℤ) :=
  ∑ i ∈ Finset.range (n+1), f i * s^i * t^(n-i)

@[simp] theorem ev_zero (f : SeqZ) (s t : ℤ) : ev 0 f s t = f 0 := by simp [ev]

theorem ev_succ (n : ℕ) (f : SeqZ) (s t : ℤ) :
    ev (n+1) f s t = f 0 * t^(n+1) + s * ev n (tailZ f) s t := by
  unfold ev
  rw [Finset.sum_range_succ',add_comm,Finset.mul_sum]
  simp only [pow_zero,mul_one, Nat.sub_zero,Nat.add_sub_add_right,tailZ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

theorem ev_lin (n : ℕ) (f g : SeqZ) (a b s t : ℤ) :
    ev n (fun i => a*f i + b*g i) s t = a*ev n f s t + b*ev n g s t := by
  unfold ev
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ev_pad (n : ℕ) (f : SeqZ) (h : f (n+1) = 0) (s t : ℤ) :
    ev (n+1) f s t = t * ev n f s t := by
  unfold ev
  rw [Finset.sum_range_succ,h,zero_mul,zero_mul,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega, pow_succ t]
  ring

/-- Infinitely many evaluations determine all coefficients, over integers. -/
theorem ev_unique (n : ℕ) (f : SeqZ) (hz : ∀ s : ℤ, s ≠ 0 → ev n f s 1 = 0) :
    ∀ i ≤ n, f i = 0 := by
  induction n generalizing f with
  | zero =>
    have := hz 1 one_ne_zero
    simpa using this
  | succ n ih =>
    have h (s : ℤ) (ne : s ≠ 0) : f 0 + s * ev n (tailZ f) s 1 = 0 := by
      simpa [ev_succ] using hz s ne
    have head : f 0 = 0 := by
      by_contra nz
      have e := h (2*f 0) (mul_ne_zero (by decide) nz)
      have dv : 2*f 0 ∣ f 0 := ⟨-ev n (tailZ f) (2*f 0) 1,by linarith⟩
      have bound := Int.natAbs_le_of_dvd_ne_zero dv nz
      rw [Int.natAbs_mul, show (2:ℤ).natAbs = 2 by decide] at bound
      omega
    rintro (_|i) hi
    · exact head
    · apply ih (tailZ f) _ i (by omega)
      intro s ne
      have e := h s ne
      rw [head,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left ne

theorem ev_compare (n : ℕ) (f g : SeqZ) (a b : ℤ)
    (h : ∀ s t, a * ev n f s t = b * ev n g s t) :
    ∀ i ≤ n, a * f i = b * g i := by
  intro i hi
  have e := ev_unique n (fun i => a*f i + (-b)*g i) (by
    intro s _
    rw [ev_lin,h,neg_mul,add_neg_cancel]) i hi
  dsimp at e
  linarith

def front (a : ℤ) (f : SeqZ) : SeqZ
  | 0 => a
  | i+1 => f i

theorem ev_front (n : ℕ) (a : ℤ) (f : SeqZ) (s t : ℤ) :
    ev (n+1) (front a f) s t = a*t^(n+1)+s*ev n f s t := by
  rw [ev_succ]
  rfl

def peel (v : Point) (f : SeqZ) (i : ℕ) :=
  v.2 * f (i+1) - if i = 0 then v.1 * f 0 else 0

theorem peel_eq (n : ℕ) (v : Point) (f : SeqZ) (s t : ℤ) :
    v.2 * ev (n+1) f s t =
    (v.1*s+v.2*t) * (f 0*t^n) + s*ev n (peel v f) s t := by
  have aux : ev n (peel v f) s t = v.2*ev n (tailZ f) s t - v.1*f 0*t^n := by
    unfold ev
    simp only [peel,tailZ,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      · intro i hi ne
        simp [ne]
  rw [aux,ev_succ,pow_succ t]
  ring

theorem divide (n : ℕ) (v : Point) (valid : v ≠ (0,0)) (f : SeqZ)
    (root : ev (n+1) f (-v.2) v.1 = 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ g : SeqZ, ∀ s t,
      c * ev (n+1) f s t = (v.1*s+v.2*t) * ev n g s t := by
  by_cases z : v.2 = 0
  · have nz : v.1 ≠ 0 := fun x => valid (Prod.ext x z)
    rw [ev_succ,z,neg_zero,zero_mul,add_zero] at root
    have head := (mul_eq_zero.mp root).resolve_right (pow_ne_zero _ nz)
    refine ⟨_,nz,tailZ f,?_⟩
    intro s t
    rw [ev_succ,z,head]
    ring
  induction n generalizing f with
  | zero =>
    have h := peel_eq 0 v f (-v.2) v.1
    rw [root,ev_zero,show v.1 * -v.2 + v.2*v.1 = 0 by ring] at h
    have k : peel v f 0 = 0 := (mul_eq_zero.mp
        (show -v.2 * peel v f 0 = 0 by linarith)).resolve_left (neg_ne_zero.mpr z)
    refine ⟨_,z,f,?_⟩
    intro s t
    rw [peel_eq,ev_zero,ev_zero,k]
    ring
  | succ n ih =>
    have h := peel_eq (n+1) v f (-v.2) v.1
    rw [root,show v.1 * -v.2 + v.2*v.1 = 0 by ring,mul_zero,zero_mul,zero_add] at h
    obtain ⟨c,nc,g,hg⟩ := ih (peel v f) ((mul_eq_zero.mp h.symm).resolve_left
      (neg_ne_zero.mpr z))
    refine ⟨c*v.2,mul_ne_zero nc z,front (c*f 0) g,?_⟩
    intro s t
    rw [mul_assoc,peel_eq,ev_front]
    linarith only [congrArg (fun u : ℤ => s*u) (hg s t)]

theorem ev_line (n : ℕ) (v : Point) (f : SeqZ) (cap : f (n+1) = 0) (s t : ℤ) :
    ev (n+1) (timesLine v f) s t = (v.1*s+v.2*t) * ev n f s t := by
  have h : tailZ (timesLine v f) = fun i => v.2*tailZ f i + v.1*f i := rfl
  have u := ev_succ n f s t
  rw [ev_pad n f cap] at u
  rw [ev_succ,h,ev_lin,timesLine]
  linarith only [congrArg (fun z : ℤ => v.2*z) u]

theorem extract (vs : List Point)
    (pair : vs.Pairwise (fun x y => offset x y ≠ 0))
    (valid : ∀ x ∈ vs, x ≠ (0,0))
    (q : ℕ) (f : SeqZ) (nz : ∃ s t, ev q f s t ≠ 0)
    (roots : ∀ v ∈ vs, ev q f (-v.2) v.1 = 0) :
    vs.length ≤ q ∧ ∃ c : ℤ, c ≠ 0 ∧ ∃ g : SeqZ,
    (∀ i > q-vs.length, g i = 0) ∧ ∀ s t,
    c * ev q f s t = ev q (factors g vs) s t := by
  induction vs generalizing q f with
  | nil =>
    refine ⟨by simp,1,one_ne_zero,fun i => if i ≤ q then f i else 0,?_,?_⟩
    · intro i hi
      simp at hi
      simp [not_le_of_gt hi]
    · intro s t
      rw [one_mul,factors]
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp [h]
  | cons v vs ih =>
    have root := roots v (by simp)
    cases q with
    | zero =>
      obtain ⟨s,t,h⟩ := nz
      simp [ev_zero] at root h
      contradiction
    | succ n =>
      obtain ⟨c,nc,g,hg⟩ := divide n v (valid _ (by simp)) f root
      obtain ⟨a,b,ne⟩ := nz
      have ng : ev n g a b ≠ 0 := by
        intro eq
        have r := hg a b
        rw [eq,mul_zero] at r
        exact mul_ne_zero nc ne r
      obtain ⟨sep,rest⟩ := List.pairwise_cons.mp pair
      have rg (x) (hx : x ∈ vs) : ev n g (-x.2) x.1 = 0 := by
        have r := hg (-x.2) x.1
        rw [roots _ (by simp [hx]),mul_zero] at r
        apply (mul_eq_zero.mp r.symm).resolve_left
        rw [show v.1 * -x.2 + v.2*x.1 = -offset v x by unfold offset; ring]
        exact neg_ne_zero.mpr (sep _ hx)
      obtain ⟨le,d,nd,r,cap,eq⟩ := ih rest (fun x hx => valid x (by simp [hx]))
        n g ⟨a,b,ng⟩ rg
      have pad : ∀ (l : List Point) (i : ℕ), n-vs.length+l.length < i → factors r l i = 0 := by
        intro l
        induction l with
        | nil => simpa [factors] using cap
        | cons x l h =>
          intro i hi
          rw [List.length_cons] at hi
          cases i with
          | zero => omega
          | succ i =>
            rw [factors,timesLine,h _ (by omega),h i (by omega)]
            ring
      refine ⟨by simpa using le,d*c,mul_ne_zero nd nc,r,by simpa using cap,?_⟩
      intro s t
      rw [mul_assoc,hg,factors,ev_line _ _ _ (pad vs (n+1) (by omega)),← eq]
      ring

theorem scaled_factors (vs : List Point) (f g : SeqZ) (d : ℤ)
    (same : ∀ i, f i = d * g i) : ∀ i, factors f vs i = d * factors g vs i := by
  induction vs with
  | nil => exact same
  | cons v vs ih =>
    rintro (_|i)
    · rw [factors,factors,timesLine,timesLine,ih]; ring
    · rw [factors,factors,timesLine,timesLine,ih,ih i]; ring

theorem residual_exists (r : SeqZ) (vs : List Point) (n : ℕ)
    (cap : ∀ i > n, r i = 0) (nz : ∃ s t, ev (n+vs.length) (factors r vs) s t ≠ 0)
    (p : ℤ) (pos : 1 < p) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ h : SeqZ, (∀ i, r i = d * h i) ∧ ∃ i ≤ n, ¬ p ∣ h i := by
  have ex : ∃ i ≤ n, r i ≠ 0 := by
    by_contra! all
    obtain ⟨s,t,z⟩ := nz
    have e := scaled_factors vs r r 0 (fun i => by
      rw [zero_mul]
      rcases le_or_gt i n with h|h
      · exact all i h
      · exact cap i h)
    exact z (Finset.sum_eq_zero fun i _ => by rw [e i,zero_mul,zero_mul,zero_mul])
  obtain ⟨i,hi,ne⟩ := ex
  obtain ⟨d,nd,h,same,j,hj,nj⟩ := primitive r n p pos i hi ne
  refine ⟨d,nd,fun k => if k ≤ n then h k else 0,?_,j,hj,by simpa [hj]⟩
  intro k
  dsimp only
  split
  next hk => exact same _ hk
  next hk => rw [cap _ (by omega),mul_zero]

def coeff (S : Finset Point) (w : Point → ℤ) (q i : ℕ) :=
  (q.choose i : ℤ) * moment S w (i,q-i)

theorem from_roots (S : Finset Point) (w : Point → ℤ) (q : ℕ)
    (hi : q ≤ 9) (vs : List Point) (seven : vs.length = 7)
    (prim : ∀ v ∈ vs, ¬ ((primeFor q : ℤ) ∣ v.1 ∧ (primeFor q : ℤ) ∣ v.2))
    (largest : vs.length ≤ (primeFor q + 1)*frequency (primeFor q) vs)
    (balanced : 2*frequency (primeFor q) vs ≤ vs.length)
    (pair : vs.Pairwise (fun x y => offset x y ≠ 0))
    (below : ∀ i, deg i < q → moment S w i = 0)
    (nz : ∃ s t, ev q (coeff S w q) s t ≠ 0)
    (roots : ∀ v ∈ vs, ev q (coeff S w q) (-v.2) v.1 = 0) :
    20 ≤ S.card := by
  have valid : ∀ v ∈ vs, v ≠ (0,0) := by
    rintro v hv rfl
    exact prim _ hv ⟨dvd_zero _,dvd_zero _⟩
  obtain ⟨le,c,nc,r,cap,prod⟩ := extract vs pair valid q _ nz roots
  have lo : 7 ≤ q := seven ▸ le
  obtain ⟨s,t,ne⟩ := nz
  have ex : ∃ x y, ev (q-vs.length+vs.length) (factors r vs) x y ≠ 0 := by
    rw [Nat.sub_add_cancel le]
    exact ⟨s,t,by rw [← prod]; exact mul_ne_zero nc ne⟩
  obtain ⟨d,nd,h,same,unit⟩ := residual_exists r vs _ cap ex _ (units q lo hi).1.1
  have eq := ev_compare q (coeff S w q) (factors r vs) c 1
    (fun x y => by rw [one_mul,prod])
  have rel (i) (hi : i ≤ q) :
      c * coeff S w q i = d * factors h vs i := by
    rw [eq i hi,one_mul,scaled_factors vs r h d same i]
  rw [seven] at unit
  apply twenty_from_factors S w q lo hi vs seven prim largest balanced below _ h unit
  · intro i hi j hj
    change coeff S w q i * _ = coeff S w q j * _
    apply mul_left_cancel₀ nc
    rw [← mul_assoc,← mul_assoc,rel i hi,rel j hj]
    ring
  · by_contra! all
    apply ne
    apply Finset.sum_eq_zero
    intro i hi
    simp [coeff,all i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

end Tomography.MomentAudit
