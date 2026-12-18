import Sweep
import Witnesses

namespace Tomography.Audit

def rejected (t : List View) : Bool :=
  (t.length == 7 && binaryFails t) ||
  witnesses.any fun pair => pair.1 == codes t && verified ((codes t).map ties) pair.2

def count : Shape → ℕ
  | .fifteen => 94
  | .together => 13122
  | .apart => 7042

def check (s : Shape) : Bool :=
  let ts := candidates s
  ts.length == count s && ts.all rejected

theorem checked (s : Shape) : check s = true := by
  cases s <;> native_decide

theorem rejected_all {s : Shape} {t : List View} (mem : t ∈ candidates s) :
    rejected t = true := by
  have h := checked s
  simp only [check,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 _ mem

/-- No realization of any generated table by integer points. The input is
translated so that point 0 is the origin. Only the first 14 labels need
to be in convex position, and only their triangles with 0 are used. -/
theorem no_realization {s : Shape} {t : List View} (mem : t ∈ candidates s)
    (p : V → Point) (origin : p 0 = (0,0))
    (hull : ∀ i j : V, 0 < i.val → i < j → j.val < 14 → offset (p i) (p j) ≠ 0)
    (lines : ∀ i j k l, Rel ((codes t).map ties) i j k l →
      ∃ d : Point, d ≠ (0,0) ∧ offset d (p i) = offset d (p j) ∧
      offset d (p k) = offset d (p l)) : False := by
  have h := rejected_all mem
  simp only [rejected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨len,bad⟩ | exception
  · obtain ⟨w, hw⟩ := binary_obstruction p 0 1 2 origin
      (hull 1 2 (by decide) (by decide) (by decide)) lines
    exact binaryFails_sound t len bad hw
  · obtain ⟨pair,_,ok⟩ := List.any_eq_true.mp exception
    simp only [Bool.and_eq_true] at ok
    exact verified_sound pair.2 ok.2 (minor_system p lines)
      (fun i => by simp [origin,offset]) hull

#print axioms no_realization
end Tomography.Audit
