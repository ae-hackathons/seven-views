import NineCheck

namespace Tomography.Nine

/-- A monochromatic support edge needs two extras of the opposite color.
Distinct supporting lines share at most one point. Both orientations of
each chosen pair inject into the ordered pairs of distinct extras. -/
theorem edge_budget {ι : Type} (edges : Finset ι) (extras : Finset Point)
    (onLine : ι → Point → Prop) [∀ i, DecidablePred (onLine i)]
    (need : ∀ i ∈ edges, 2 ≤ (extras.filter (onLine i)).card)
    (unique : ∀ i ∈ edges, ∀ j ∈ edges, ∀ x y, x ≠ y →
      onLine i x → onLine i y → onLine j x → onLine j y → i = j) :
    2 * edges.card ≤ extras.card * (extras.card - 1) := by
  classical
  have ex : ∀ i, ∃ x y : Point, i ∈ edges →
      x ∈ extras ∧ y ∈ extras ∧ x ≠ y ∧ onLine i x ∧ onLine i y := by
    intro i
    by_cases hi : i ∈ edges
    · obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (need i hi)
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      obtain ⟨c,d⟩ := Finset.mem_filter.mp hy
      exact ⟨x,y,fun _ => ⟨a,c,ne,b,d⟩⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose x y hx using ex
  let f : ι × Bool → Point × Point := fun (i,b) =>
    if b then (x i,y i) else (y i,x i)
  have good (i : ι) (hi : i ∈ edges) (b : Bool) :
      f (i,b) ∈ extras.offDiag ∧ onLine i (f (i,b)).1 ∧ onLine i (f (i,b)).2 := by
    obtain ⟨a,c,ne,l,r⟩ := hx i hi
    cases b
    · exact ⟨Finset.mem_offDiag.mpr ⟨c,a,ne.symm⟩,r,l⟩
    · exact ⟨Finset.mem_offDiag.mpr ⟨a,c,ne⟩,l,r⟩
  have bound : (edges ×ˢ ({false,true} : Finset Bool)).card ≤ extras.offDiag.card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨i,b⟩ hi
      exact (good i (Finset.mem_product.mp hi).1 b).1
    · rintro ⟨i,b⟩ hi ⟨j,c⟩ hj eq
      have h := (Finset.mem_product.mp hi).1
      have k := (Finset.mem_product.mp hj).1
      obtain ⟨mem,l,r⟩ := good i h b
      have z := (good j k c).2
      rw [← eq] at z
      have same := unique i h j k _ _ (Finset.mem_offDiag.mp mem).2.2 l r z.1 z.2
      subst j
      have ne := (hx i h).2.2.1
      cases b <;> cases c <;> simp_all only [f, Bool.false_eq_true, if_false, if_true,
        Prod.mk.injEq, ne, ne.symm, and_self, and_false, false_and]
  rw [Finset.card_product, show ({false,true} : Finset Bool).card = 2 by decide,
      Finset.offDiag_card] at bound
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm 2]
  exact bound
end Tomography.Nine
#print axioms Tomography.Nine.edge_budget
