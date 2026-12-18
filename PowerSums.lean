import Factors
import Renyi
import Mathlib.Data.Nat.Choose.Sum

namespace Tomography.MomentAudit

def ps (l : List ℤ) (k : ℕ) := (l.map (fun x => x^k)).sum

def elemSym : List ℤ → ℕ → ℤ
  | [], k => if k = 0 then 1 else 0
  | a::l, k => match k with
    | 0 => 1
    | i+1 => elemSym l (i+1) + a * elemSym l i

@[simp] theorem elem_zero (l : List ℤ) : elemSym l 0 = 1 := by cases l <;> rfl
@[simp] theorem ps_cons (a : ℤ) (l : List ℤ) (k : ℕ) :
    ps (a::l) k = a^k + ps l k := by simp [ps]

def alt (l : List ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => ps l (i+1)
  | k+1 => ps l (i+1) * elemSym l (k+1) - alt l (i+1) k

theorem alt_cons (a : ℤ) (l : List ℤ) (i k : ℕ) :
    alt (a::l) i (k+1) = a^(i+1)*elemSym l (k+1) + alt l i (k+1) + a * alt l i k := by
  induction k generalizing i with
  | zero => simp only [alt,elemSym,ps_cons,elem_zero,pow_succ]; ring
  | succ k ih =>
    rw [alt,ih,ps_cons,elemSym]
    simp only [alt]
    rw [pow_succ a (i+1)]
    ring

theorem newton (l : List ℤ) (k : ℕ) : alt l 0 k = (k+1:ℤ)*elemSym l (k+1) := by
  induction l generalizing k with
  | nil =>
    have aux (j : ℕ) : ∀ i, alt [] i j = 0 := by
      induction j with
      | zero => simp [alt,ps]
      | succ j h => simp [alt,ps,h]
    simp [aux,elemSym]
  | cons a l ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [alt] at h
      simp [alt,h,elemSym,elem_zero,add_comm]
    | succ k =>
      rw [alt_cons,ih (k+1),ih k,elemSym]
      push_cast
      ring

theorem ps_determine (l m : List ℤ) (n : ℕ) (same : ∀ i ≤ n, ps l i = ps m i) :
    elemSym l n = elemSym m n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have aux (j : ℕ) (i : ℕ) (h : i+j ≤ k) : alt l i j = alt m i j := by
        induction j generalizing i with
        | zero => simp only [alt,same _ (by omega : i+1 ≤ k+1)]
        | succ j hj =>
          rw [alt,alt,same _ (by omega : i+1 ≤ k+1),ih (j+1) (by omega)
            (fun u hu => same u (by omega)),hj (i+1) (by omega)]
      have e := aux k 0 (by omega)
      rw [newton,newton] at e
      exact mul_left_cancel₀ (by omega : (k:ℤ)+1 ≠ 0) e

theorem top_sym (l : List ℤ) :
    elemSym l l.length = l.prod ∧ ∀ i > l.length, elemSym l i = 0 := by
  induction l with
  | nil =>
    constructor
    · rfl
    · intro i hi
      simp [elemSym]; simp at hi; omega
  | cons a l ih =>
    simp only [List.length_cons,List.prod_cons]
    constructor
    · rw [elemSym,ih.1,ih.2 _ (by omega),zero_add]
    · rintro (_|i) hi
      · omega
      · rw [elemSym,ih.2 _ (by omega),ih.2 i (by omega),mul_zero,zero_add]

def powerSum (A : Finset Point) (s t : ℤ) (r : ℕ) :=
  ∑ x ∈ A, (s*x.1+t*x.2)^r

theorem shift_ps (A : Finset Point) (s t b : ℤ) (r : ℕ) :
    ps (A.toList.map (fun x => s*x.1+t*x.2+b)) r =
    ∑ i ∈ Finset.range (r+1), powerSum A s t i * b^(r-i) * r.choose i := by
  unfold ps
  rw [List.map_map,← List.sum_toFinset _ A.nodup_toList, Finset.toList_toFinset]
  simp only [Function.comp_apply,add_pow _ b r]
  rw [Finset.sum_comm]
  simp only [powerSum,Finset.sum_mul]

private theorem avoid (B : Finset Point) (a : Point) (ha : a ∉ B) :
    ∃ m : ℤ, ∀ t ≥ m, ∀ x ∈ B, 1*x.1+t*x.2 ≠ 1*a.1+t*a.2 := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert b B hb ih =>
    obtain ⟨m,hm⟩ := ih (fun h => ha (Finset.mem_insert_of_mem h))
    by_cases hit : ∃ t : ℤ, 1*b.1+t*b.2 = 1*a.1+t*a.2
    · obtain ⟨u,hu⟩ := hit
      refine ⟨max m (u+1),?_⟩
      intro t ht x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · intro eq
        have z : (t-u)*(x.2-a.2) = 0 := by linarith only [hu,eq]
        have y := (mul_eq_zero.mp z).resolve_left (by omega)
        have same : x.2 = a.2 := sub_eq_zero.mp y
        rw [same] at eq
        exact ha (Finset.mem_insert.mpr (Or.inl (Prod.ext (by omega) same.symm)))
      · exact hm t (by omega) x h
    · refine ⟨m,?_⟩
      intro t ht x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact fun eq => hit ⟨t,eq⟩
      · exact hm t ht x h

theorem moment_subset {A B : Finset Point} (ha : A.card ≤ 9) (_hb : B.card ≤ 9)
    (same : ∀ r ≤ 9, ∀ s t, powerSum A s t r = powerSum B s t r) : A ⊆ B := by
  have sz := same 0 (by omega) 0 0
  intro a h
  by_contra n
  obtain ⟨t,ht⟩ := avoid B a n
  let b := -(1*a.1+t*a.2)
  let f := fun x : Point => 1*x.1+t*x.2+b
  have eq : elemSym (A.toList.map f) A.card = elemSym (B.toList.map f) A.card := by
    apply ps_determine
    intro r hr
    unfold f
    rw [shift_ps,shift_ps]
    apply Finset.sum_congr rfl
    intro i hi
    rw [same i (by have := Finset.mem_range.mp hi; omega)]
  have ca := (top_sym (A.toList.map f)).1
  have cb := (top_sym (B.toList.map f)).1
  rw [List.length_map,Finset.length_toList] at ca cb
  simp [powerSum] at sz
  rw [ca,sz,cb] at eq
  have zero : (A.toList.map f).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨a,by simpa using h,by unfold f b; ring⟩)
  obtain ⟨x,hx,hz⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp (eq.symm.trans zero))
  exact ht t (le_refl _) x (by simpa using hx) (by unfold f b at hz; omega)

theorem differing {A B : Finset Point} (ha : A.card ≤ 9) (hb : B.card ≤ 9)
    (ne : A ≠ B) : ∃ r ≤ 9, ∃ s t, powerSum A s t r ≠ powerSum B s t r := by
  by_contra! same
  exact ne (Finset.Subset.antisymm (moment_subset ha hb same)
    (moment_subset hb ha fun i hi s t => (same i hi s t).symm))

end Tomography.MomentAudit
