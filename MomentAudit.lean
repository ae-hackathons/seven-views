import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

namespace Tomography.MomentAudit

abbrev Point := ℤ × ℤ

/-- Integer elimination, with no field or matrix package. -/
theorem dependence {I J : Type} (s : Finset I) (t : Finset J)
    (v : I → J → ℤ) (lt : t.card < s.card) :
    ∃ c : I → ℤ, (∃ i ∈ s, c i ≠ 0) ∧ ∀ j ∈ t, ∑ i ∈ s, c i * v i j = 0 := by
  classical
  induction t using Finset.induction_on generalizing s v with
  | empty =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by simpa using lt)
    exact ⟨fun _ => 1,⟨i,hi,one_ne_zero⟩,by simp⟩
  | @insert j t hj ih =>
    rw [Finset.card_insert_of_not_mem hj] at lt
    by_cases pivot : ∃ a ∈ s, v a j ≠ 0
    · obtain ⟨a,ha,nz⟩ := pivot
      let w := fun i k => v a j * v i k - v i j * v a k
      obtain ⟨c,⟨b,hb,nb⟩,h⟩ := ih (s.erase a) w (by rw [Finset.card_erase_of_mem ha]; omega)
      let C := fun i => if i = a then -(∑ x ∈ s.erase a, c x * v x j) else c i * v a j
      refine ⟨C,⟨b,(Finset.mem_erase.mp hb).2,?_⟩,?_⟩
      · simp [C,(Finset.mem_erase.mp hb).1,nb,nz]
      intro k hk
      have eq : ∑ i ∈ s.erase a, c i * w i k = 0 := by
        rcases Finset.mem_insert.mp hk with rfl|ht
        · simp [w,mul_comm]
        · exact h k ht
      rw [← Finset.sum_erase_add _ _ ha]
      change _ + C a * _ = _
      have ca : C a = -(∑ x ∈ s.erase a, c x * v x j) := by simp [C]
      rw [ca,neg_mul,Finset.sum_mul,← sub_eq_add_neg,← Finset.sum_sub_distrib,← eq]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [C,if_neg (Finset.mem_erase.mp hi).1,w]
      ring
    · push_neg at pivot
      obtain ⟨c,nz,h⟩ := ih s v (by omega)
      refine ⟨c,nz,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|ht
      · exact Finset.sum_eq_zero fun i hi => by rw [pivot i hi,mul_zero]
      · exact h k ht

def PrimeTest (p : ℤ) : Prop :=
  1 < p ∧ ∀ x y : ℤ, p ∣ x*y → p ∣ x ∨ p ∣ y

/-- A square matrix triangular modulo p with unit diagonal modulo p
has trivial integer kernel. The index key need only be injective on s. -/
theorem triangular {I : Type} (s : Finset I) (key : I → ℕ)
    (M : I → I → ℤ) {p : ℤ} (hp : PrimeTest p)
    (diag : ∀ i ∈ s, ¬ p ∣ M i i)
    (low : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → key i ≤ key j → p ∣ M i j)
    (c : I → ℤ) (ker : ∀ j ∈ s, ∑ i ∈ s, c i * M i j = 0)
    (a : I) (ha : a ∈ s) (na : c a ≠ 0) : False := by
  classical
  have pos := hp.1
  by_cases h : ∃ i ∈ s, ¬ p ∣ c i
  · obtain ⟨i,hi,ni⟩ := h
    obtain ⟨j,hj,mx⟩ := (s.filter fun r => ¬ p ∣ c r).exists_max_image key
      ⟨i, Finset.mem_filter.mpr ⟨hi,ni⟩⟩
    obtain ⟨mem,nd⟩ := Finset.mem_filter.mp hj
    have hd : p ∣ ∑ i ∈ s.erase j, c i * M i j := by
      apply Finset.dvd_sum
      intro k hk
      obtain ⟨ne,ks⟩ := Finset.mem_erase.mp hk
      by_cases d : p ∣ c k
      · exact dvd_mul_of_dvd_left d _
      · exact dvd_mul_of_dvd_right (low k ks j mem ne
          (mx k (Finset.mem_filter.mpr ⟨ks,d⟩))) _
    have eq := ker j mem
    rw [← Finset.sum_erase_add _ _ mem] at eq
    have dv : p ∣ c j * M j j := by
      rw [show c j * M j j = -(∑ i ∈ s.erase j, c i * M i j) by omega]
      exact dvd_neg.mpr hd
    exact (hp.2 _ _ dv).elim nd (diag j mem)
  · push_neg at h
    let b := fun i => c i / p
    have eq (i) (hi : i ∈ s) : b i * p = c i := Int.ediv_mul_cancel (h i hi)
    have nb : b a ≠ 0 := fun z => na (by rw [← eq a ha,z,zero_mul])
    apply triangular s key M hp diag low b _ a ha nb
    intro j hj
    apply mul_right_cancel₀ (show p ≠ 0 by omega)
    rw [Finset.sum_mul,zero_mul,← ker j hj]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_right_comm,eq i hi]
termination_by (c a).natAbs
decreasing_by
  have hpos := Int.natAbs_pos.mpr nb
  have ht := congrArg Int.natAbs (eq a ha)
  rw [Int.natAbs_mul] at ht
  have hp' : 1 < p.natAbs := by omega
  nlinarith

abbrev Ex := ℕ × ℕ
def deg (i : Ex) := i.1+i.2
def mon (i : Ex) (z : Point) := z.1^i.1 * z.2^i.2
def moment (S : Finset Point) (w : Point → ℤ) (i : Ex) :=
  ∑ z ∈ S, w z * mon i z

/-- If the first nonzero homogeneous moment layer has its first
unit (after normalization) at (a,b), the support fills a rectangle
in the sense of a cardinality lower bound. -/
theorem rectangle (S : Finset Point) (w : Point → ℤ) (a b : ℕ)
    (scale p : ℤ) (nz : scale ≠ 0) (hp : PrimeTest p)
    (h : ℕ → ℤ)
    (below : ∀ i, deg i < a+b → moment S w i = 0)
    (layer : ∀ i, deg i = a+b → moment S w i = scale * h i.1)
    (lead : ¬ p ∣ h a) (early : ∀ i < a, p ∣ h i) :
    (a+1)*(b+1) ≤ S.card := by
  classical
  let R := Finset.range (a+1) ×ˢ Finset.range (b+1)
  by_contra! lt
  obtain ⟨c,⟨k,hk,nk⟩,rel⟩ := dependence R S mon (by simpa [R] using lt)
  obtain ⟨u,hu,mx⟩ := (R.filter fun i => c i ≠ 0).exists_max_image deg
    ⟨k, Finset.mem_filter.mpr ⟨hk,nk⟩⟩
  obtain ⟨ur,nu⟩ := Finset.mem_filter.mp hu
  let T := R.filter fun i => deg i = deg u
  let r := fun (j : Ex) => (a-j.1,b-j.2)
  let M := fun (i j : Ex) => h (i.1 + (a-j.1))
  have bounds (j) (hj : j ∈ T) : j.1 ≤ a ∧ j.2 ≤ b ∧ deg j = deg u := by
    simpa [T,R,and_assoc,Nat.lt_succ_iff] using hj
  have diag (i) (hi : i ∈ T) : ¬p ∣ M i i := by
    unfold M
    rw [Nat.add_sub_of_le (bounds i hi).1]
    exact lead
  have low (i) (hi : i ∈ T) (j) (hj : j ∈ T) (ne : i ≠ j)
      (le : i.1 ≤ j.1) : p ∣ M i j := by
    have bi := bounds i hi
    have bj := bounds j hj
    have diff : i.1 ≠ j.1 := by
      intro eq
      apply ne
      unfold deg at bi bj
      exact Prod.ext eq (by omega)
    exact early _ (by omega)
  apply triangular T Prod.fst M hp diag low c _ u (Finset.mem_filter.mpr ⟨ur,rfl⟩) nu
  intro j hj
  have bj := bounds j hj
  let F := fun i => c i * moment S w (i + r j)
  have total : ∑ i ∈ R, F i = 0 := by
    unfold F moment
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro z hz
    calc
      _ = (∑ i ∈ R, c i * mon i z) * (w z * mon (r j) z) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [mon,Prod.fst_add,Prod.snd_add,pow_add]
        ring
      _ = 0 := by rw [rel z hz,zero_mul]
  have trim : ∑ i ∈ T, F i = 0 := by
    rw [← total]
    refine Finset.sum_filter_of_ne (p := fun i => deg i = deg u) ?_
    intro i hi n
    have ci : c i ≠ 0 := fun z => n (by simp [F,z])
    have m := mx i (Finset.mem_filter.mpr ⟨hi,ci⟩)
    by_contra ne
    apply n
    have small : deg (i+r j) < a+b := by
      unfold deg at *
      simp only [r,Prod.fst_add,Prod.snd_add]
      omega
    simp [F,below _ small]
  apply mul_left_cancel₀ nz
  rw [Finset.mul_sum,mul_zero,← trim]
  apply Finset.sum_congr rfl
  intro i hi
  have bi := bounds i hi
  have ht : deg (i+r j) = a+b := by
    unfold deg at *
    simp only [r,Prod.fst_add,Prod.snd_add]
    omega
  unfold F M
  rw [layer _ ht]
  simp only [Prod.fst_add,r]
  ring

def primeFor (q : ℕ) : ℕ := if q = 7 then 2 else if q = 8 then 3 else 5

private theorem small_prime (p : ℕ) (h : p = 2 ∨ p = 3 ∨ p = 5) : PrimeTest p := by
  have pos : 1 < (p : ℤ) := by omega
  have table : ∀ i j : Fin p, (p : ℤ) ∣ (i.val : ℤ) * j.val →
      (p : ℤ) ∣ (i.val : ℤ) ∨ (p : ℤ) ∣ (j.val : ℤ) := by
    rcases h with rfl|rfl|rfl <;> decide
  refine ⟨pos,?_⟩
  intro x y d
  have rem (t : ℤ) : ∃ i : Fin p, (i.val : ℤ) = t % p := by
    have := Int.emod_nonneg t (show (p : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos t (show 0 < (p : ℤ) by omega)
    exact ⟨⟨(t%p).toNat,by omega⟩,by simp; omega⟩
  obtain ⟨i,hi⟩ := rem x
  obtain ⟨j,hj⟩ := rem y
  specialize table i j
  simp only [hi,hj,Int.dvd_iff_emod_eq_zero,Int.emod_emod] at table
  rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod] at d
  simpa only [Int.dvd_iff_emod_eq_zero] using table d

theorem units (q : ℕ) (lo : 7 ≤ q) (hi : q ≤ 9) :
    PrimeTest (primeFor q) ∧ ∀ i ≤ q, ¬ (primeFor q : ℤ) ∣ (q.choose i : ℤ) := by
  constructor
  · apply small_prime
    unfold primeFor
    split_ifs <;> simp
  · have check : ∀ i : Fin (q+1), ¬ (primeFor q : ℤ) ∣ (q.choose i.val : ℤ) := by
      rcases (show q = 7 ∨ q = 8 ∨ q = 9 by omega) with rfl|rfl|rfl <;> decide
    exact fun i hi => check ⟨i,by omega⟩

/-- For a balanced class of t out of seven factors and residual
order e, the rectangle has area at least 20, 21 or 24. -/
theorem bounds (q t e : ℕ) (lo : 7 ≤ q) (hi : q ≤ 9)
    (largest : 7 ≤ (primeFor q + 1)*t) (balanced : 2*t ≤ 7)
    (extra : e ≤ q-7) :
    20 ≤ (t+e+1)*(q-(t+e)+1) := by
  have check : ∀ u : Fin 4, ∀ v : Fin 3, 7 ≤ (primeFor q + 1)*u.val →
      v.val ≤ q-7 → 20 ≤ (u.val+v.val+1)*(q-(u.val+v.val)+1) := by
    rcases (show q = 7 ∨ q = 8 ∨ q = 9 by omega) with rfl|rfl|rfl <;> decide
  exact check ⟨t,by omega⟩ ⟨e,by omega⟩ largest extra

theorem primitive (v : ℕ → ℤ) (q : ℕ) (p : ℤ) (pos : 1 < p)
    (j : ℕ) (hj : j ≤ q) (nz : v j ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ h : ℕ → ℤ,
      (∀ i ≤ q, v i = d * h i) ∧ ∃ i ≤ q, ¬p ∣ h i := by
  by_cases ex : ∃ i ≤ q, ¬p ∣ v i
  · exact ⟨1,one_ne_zero,v,by simp,ex⟩
  push_neg at ex
  let b := fun i => v i / p
  have eq (i) (hi : i ≤ q) : p * b i = v i := Int.mul_ediv_cancel' (ex i hi)
  have nb : b j ≠ 0 := fun z => nz (by rw [← eq j hj,z,mul_zero])
  obtain ⟨d,nd,h,hv,u⟩ := primitive b q p pos j hj nb
  refine ⟨p*d,mul_ne_zero (by omega) nd,h,?_,u⟩
  intro i hi
  rw [← eq i hi,hv i hi,mul_assoc]
termination_by (v j).natAbs
decreasing_by
  have hpos := Int.natAbs_pos.mpr nb
  have ht := congrArg Int.natAbs (eq j hj)
  rw [Int.natAbs_mul] at ht
  have hp' : 1 < p.natAbs := by omega
  nlinarith

/-- Two proportional integer lists each nonzero modulo p have
the same vanishing pattern modulo p. -/
private theorem proportional (f g : ℕ → ℤ) (q : ℕ) {p : ℤ} (hp : PrimeTest p)
    (u : ∃ i ≤ q, ¬p ∣ f i) (v : ∃ j ≤ q, ¬p ∣ g j)
    (cross : ∀ i ≤ q, ∀ j ≤ q, f i * g j = f j * g i) :
    ∀ i ≤ q, p ∣ f i ↔ p ∣ g i := by
  obtain ⟨a,ha,na⟩ := u
  obtain ⟨b,hb,nb⟩ := v
  intro i hi
  constructor
  · intro d
    have m : p ∣ f a * g i := by rw [cross a ha i hi]; exact dvd_mul_of_dvd_left d _
    exact (hp.2 _ _ m).resolve_left na
  · intro d
    have m : p ∣ f i * g b := by rw [cross i hi b hb]; exact dvd_mul_of_dvd_right d _
    exact (hp.2 _ _ m).resolve_right nb

/-- The geometric inputs here are replaced by the first nonzero moment
degree and the leading exponent of its primitive product modulo p.
Proportionality is expressed without choosing any rational scale. -/
theorem twenty (S : Finset Point) (w : Point → ℤ) (q t e : ℕ)
    (lo : 7 ≤ q) (hi : q ≤ 9) (largest : 7 ≤ (primeFor q + 1)*t)
    (balanced : 2*t ≤ 7) (extra : e ≤ q-7)
    (below : ∀ i, deg i < q → moment S w i = 0)
    (nonzero : ∃ i ≤ q, moment S w (i,q-i) ≠ 0)
    (g : ℕ → ℤ)
    (cross : ∀ i ≤ q, ∀ j ≤ q,
      (q.choose i : ℤ) * moment S w (i,q-i) * g j =
      (q.choose j : ℤ) * moment S w (j,q-j) * g i)
    (lead : ¬ (primeFor q : ℤ) ∣ g (t+e))
    (early : ∀ i < t+e, (primeFor q : ℤ) ∣ g i) :
    20 ≤ S.card := by
  obtain ⟨hp,good⟩ := units q lo hi
  obtain ⟨j,hj,nj⟩ := nonzero
  obtain ⟨d,nd,h,eq,⟨k,hk,nk⟩⟩ := primitive (fun i => moment S w (i,q-i)) q
    (primeFor q) hp.1 j hj nj
  let f := fun i => (q.choose i : ℤ) * h i
  have aux (i) (hi : i ≤ q) : (primeFor q : ℤ) ∣ f i ↔ (primeFor q : ℤ) ∣ h i :=
    ⟨fun a => (hp.2 _ _ a).resolve_left (good i hi),fun a => dvd_mul_of_dvd_right a _⟩
  have top : t+e ≤ q := by omega
  have prop := proportional f g q hp ⟨k,hk,fun a => nk ((aux k hk).mp a)⟩
    ⟨t+e,top,lead⟩ (by
      intro i hi j hj
      have r := cross i hi j hj
      rw [eq i hi,eq j hj] at r
      apply mul_left_cancel₀ nd
      unfold f
      linarith only [r])
  apply le_trans (bounds q t e lo hi largest balanced extra)
  apply rectangle S w (t+e) (q-(t+e)) d _ nd hp h
  · intro i hi
    exact below i (by omega)
  · rintro ⟨a,b⟩ ab
    simp only [deg] at ab
    have e' := eq a (by omega)
    rw [show q-a = b by omega] at e'
    exact e'
  · exact fun z => lead ((prop _ top).mp ((aux _ top).mpr z))
  · intro i hi
    have l : i ≤ q := by omega
    exact (aux i l).mp ((prop i l).mpr (early i hi))

#print axioms twenty
end Tomography.MomentAudit
