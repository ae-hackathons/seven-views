import NineGeometry
import NineCoverage
import NineReduction

namespace Tomography.Nine

/-- The finite obstruction in the original coordinate frame. -/
theorem no_projection_table {h : ℕ} (size : 14 ≤ h ∧ h ≤ 18)
    (p : V → Point) (d : Fin 7 → Point) (r : Fin 7 → ℕ)
    (area : offset (p 1 - p 0) (p 2 - p 0) ≠ 0)
    (valid : ∀ i, d i ≠ (0,0))
    (sep : ∀ i j, i ≠ j → offset (d i) (d j) ≠ 0)
    (proj : ∀ i x y, level (r i) x = level (r i) y ↔ offset (d i) (p x) = offset (d i) (p y))
    (mem : (List.finRange 7).map r ∈ Generate.generate h) : False := by
  obtain ⟨f,real⟩ := normalize valid sep proj
  have hh : h ∈ Generate.spec.map Prod.fst := by
    change h ∈ [17,16,15,14,18]
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  exact Generate.no_generated hh mem _ f (by simp) area real

#print axioms no_projection_table
end Tomography.Nine
