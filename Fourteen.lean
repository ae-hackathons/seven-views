import Screen

namespace Tomography.Audit

-- Use the 16-label checker with two copies of vertex zero. No new
-- geometric points are introduced.
def chords14 (i : Fin 7) : Row :=
  [(0,14),(0,15)] ++ (List.finRange 7).map fun j =>
      (⟨(i.val + j.val + 1) % 14, by omega⟩, ⟨(i.val + 14 - j.val) % 14, by omega⟩)

def table14 := (List.finRange 7).map chords14

private theorem checked14 : screen (table14.map good) = true := by native_decide

def pad (p : Fin 14 → Point) (i : V) :=
  if h : i.val < 14 then p ⟨i.val,h⟩ else p 0

theorem no_fourteen (p : Fin 14 → Point) (origin : p 0 = (0,0))
    (area : offset (p 1) (p 2) ≠ 0)
    (chords : ∀ i : Fin 7, ∃ u : Point, u ≠ (0,0) ∧ ∀ j : Fin 7,
      offset u (p ⟨(i.val+j.val+1)%14,by omega⟩) =
      offset u (p ⟨(i.val+14-j.val)%14,by omega⟩)) : False := by
  have lines : ∀ a b c d, Rel table14 a b c d → ∃ u : Point, u ≠ (0,0) ∧
      offset u (pad p a) = offset u (pad p b) ∧
      offset u (pad p c) = offset u (pad p d) := by
    rintro a b c d ⟨r,hr,hab,hcd⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨u,hu,step⟩ := chords i
    have eq (e : V × V) (he : e ∈ chords14 i) :
        offset u (pad p e.1) = offset u (pad p e.2) := by
      rcases List.mem_append.mp he with h | h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> rfl
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        simp only [pad, dif_pos (Nat.mod_lt _ (by decide : 0 < 14))]; exact step j
    exact ⟨u,hu,eq _ hab,eq _ hcd⟩
  obtain ⟨w,h⟩ := binary_obstruction (pad p) 0 1 2 origin area lines
  exact no_binary (by simp [table14]) checked14 h

end Tomography.Audit
