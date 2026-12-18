import Balance
import Bounds

namespace Tomography.MomentAudit

theorem Frame.injective (T : Frame) (ht : T.det ≠ 0) : Function.Injective T.act := by
  intro x y e
  have h (z) : dil T.det z = (Frame.mk T.d (-T.b) (-T.c) T.a).act (T.act z) := by
    apply Prod.ext <;> simp [act,dil,det] <;> ring
  have eq := (h x).trans (by rw [e,← h])
  exact Prod.ext (mul_left_cancel₀ ht (congrArg Prod.fst eq))
    (mul_left_cancel₀ ht (congrArg Prod.snd eq))

theorem ev_coeff (S : Finset Point) (w : Point → ℤ) (q : ℕ) (s t : ℤ) :
    ev q (coeff S w q) s t = ∑ z ∈ S, w z*(s*z.1+t*z.2)^q := by
  unfold ev coeff moment
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mon,mul_pow]
  ring

def weight (X Y : Finset Point) (z : Point) : ℤ :=
  (if z ∈ X then 1 else 0) - (if z ∈ Y then 1 else 0)

theorem bridge (A B : Finset Point) (T : Frame) (ht : T.det ≠ 0) (r : ℕ) (s t : ℤ) :
    ev r (coeff (A.image T.act ∪ B.image T.act)
      (weight (A.image T.act) (B.image T.act)) r) s t =
    powerSum A (T.a*s+T.c*t) (T.b*s+T.d*t) r -
    powerSum B (T.a*s+T.c*t) (T.b*s+T.d*t) r := by
  let S := A.image T.act ∪ B.image T.act
  have part (C : Finset Point) (h : C.image T.act ⊆ S) :
      (∑ z ∈ S, (if z ∈ C.image T.act then (1 : ℤ) else 0)*(s*z.1+t*z.2)^r) =
      powerSum C (T.a*s+T.c*t) (T.b*s+T.d*t) r := by
    have eq : S.filter (· ∈ C.image T.act) = C.image T.act := by
      ext z
      exact Finset.mem_filter.trans (and_iff_right_of_imp (fun a => h a))
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,eq]
    rw [Finset.sum_image (T.injective ht).injOn]
    apply Finset.sum_congr rfl
    intro z _
    unfold Frame.act
    ring
  rw [ev_coeff]
  simp only [weight,sub_mul,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (part A Finset.subset_union_left) (part B Finset.subset_union_right)

theorem offset_sum {A B : Finset Point} {u : Point} (eq : xray A u = xray B u) (q : ℕ) :
    ∑ z ∈ A, (offset u z)^q = ∑ z ∈ B, (offset u z)^q := by
  let K := (A ∪ B).image (offset u)
  have part (C : Finset Point) (h : C ⊆ A ∪ B) :
      ∑ z ∈ C, (offset u z)^q = ∑ k ∈ K, (xray C u k : ℤ) * k^q := by
    have sub : ∀ z ∈ C, offset u z ∈ K := fun z hz => Finset.mem_image_of_mem _ (h hz)
    rw [← Finset.sum_fiberwise_of_maps_to sub]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = ∑ _z ∈ C.filter (fun z => offset u z = k), k^q :=
        Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2])
      _ = _ := by simp [xray]
  rw [part A Finset.subset_union_left,part B Finset.subset_union_right,eq]

theorem project (C : Finset Point) (T : Frame) (u v : Point) (m : ℤ)
    (h : T.act u = dil m v) (q : ℕ) :
    m^q * powerSum C (T.a*(-v.2)+T.c*v.1) (T.b*(-v.2)+T.d*v.1) q =
    T.det^q * ∑ z ∈ C, (offset u z)^q := by
  unfold powerSum
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_pow,← mul_pow,← Frame.area,h]
  unfold offset dil Frame.act
  ring

theorem scale (C : Finset Point) (m s t : ℤ) (q : ℕ) :
    powerSum C (m*s) (m*t) q = m^q * powerSum C s t q := by
  unfold powerSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_pow]
  ring

theorem uniqueness {A B D : Finset Point} (dr : Directions D) (seven : D.card = 7)
    (ha : A.card ≤ 9) (hb : B.card ≤ 9) (same : ∀ u ∈ D, xray A u = xray B u) :
    A = B := by
  classical
  by_contra ne
  have ex := differing ha hb ne
  let q := Nat.find ex
  obtain ⟨hi,s,t,diff⟩ := Nat.find_spec ex
  change q ≤ 9 at hi
  change powerSum A s t q ≠ powerSum B s t q at diff
  obtain ⟨T,vs,c,prim,large,small⟩ := balanced_frame dr seven (primeFor q)
    (by unfold primeFor; split_ifs <;> simp)
  let S := A.image T.act ∪ B.image T.act
  let w := weight (A.image T.act) (B.image T.act)
  have bound : 20 ≤ S.card := by
    apply from_roots S w q hi vs c.seven prim large small ((vol_pos _).mp c.pos)
    · rintro ⟨i,j⟩ lt
      change i+j < q at lt
      have zero (x : ℤ) (_ : x ≠ 0) : ev (i+j) (coeff S w (i+j)) x 1 = 0 := by
        unfold S w
        rw [bridge A B T c.invert,sub_eq_zero]
        by_contra fail
        exact Nat.find_min ex lt ⟨by omega,_,_,fail⟩
      have van := ev_unique _ _ zero i (by omega)
      unfold coeff at van
      rw [Nat.add_sub_cancel_left] at van
      exact (mul_eq_zero.mp van).resolve_left (by
        exact_mod_cast (Nat.choose_pos (show i ≤ i+j by omega)).ne')
    · refine ⟨T.d*s-T.c*t,T.a*t-T.b*s,?_⟩
      unfold S w
      rw [bridge A B T c.invert,
        show T.a*(T.d*s-T.c*t)+T.c*(T.a*t-T.b*s) = T.det*s by unfold Frame.det; ring,
        show T.b*(T.d*s-T.c*t)+T.d*(T.a*t-T.b*s) = T.det*t by unfold Frame.det; ring,
        scale,scale,← mul_sub]
      exact mul_ne_zero (pow_ne_zero _ c.invert) (sub_ne_zero.mpr diff)
    · intro v hv
      obtain ⟨u,hu,m,hm,e⟩ := c.track v hv
      unfold S w
      rw [bridge A B T c.invert,sub_eq_zero]
      apply mul_left_cancel₀ (pow_ne_zero q hm)
      rw [project A T u v m e,project B T u v m e,offset_sum (same u hu)]
  have le : S.card ≤ A.card+B.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  omega

end Tomography.MomentAudit

namespace Tomography

/-- Sizes of two different lattice images with identical X-rays in some
seven pairwise nonparallel lattice directions. No bounding box is assumed. -/
def sevenSizes : Set ℕ := {n | ∃ A B D : Finset Point, A ≠ B ∧
  A.card = n ∧ B.card = n ∧ D.card = 7 ∧ Directions D ∧ ∀ d ∈ D, xray A d = xray B d}

/-- The discrete tomography ambiguity number ψ(7) is ten. -/
theorem seven_minimum : IsLeast sevenSizes 10 := by
  refine ⟨ten_exists,?_⟩
  rintro n ⟨A,B,D,ne,ha,hb,seven,dr,same⟩
  by_contra! small
  exact ne (MomentAudit.uniqueness dr seven (by omega) (by omega) same)

#print axioms MomentAudit.uniqueness
#print axioms ten_exists
#print axioms seven_minimum

end Tomography
