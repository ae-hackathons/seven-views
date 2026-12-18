import PolygonData

namespace Tomography.Audit

-- On a 16-vertex hull, opposite parallel supports are eight edges apart.
-- Choose the unprescribed pair as edges 7 and 15.
def polygon : Table :=
  (List.finRange 7).map fun i => (List.finRange 8).map fun j =>
    let x : V := ⟨(i.val + j.val + 1) % 16, by omega⟩
    let y : V := ⟨(i.val + 16 - j.val) % 16, by omega⟩
    (min x y, max x y)

def edge (p : V → Point) (i : V) := p (i+1) - p i
def pairTerm (k : ℤ) (i j : V) : Term := ⟨k,i+1,i,j+1,j⟩

def targets : List (List Term) :=
  [[pairTerm 1 0 2, pairTerm (-1) 2 4],
   [pairTerm 1 0 2, pairTerm (-1) 4 6],
   [pairTerm 1 0 2, pairTerm (-1) 6 8],
   [pairTerm 1 0 4, pairTerm (-1) 2 6],
   [pairTerm 1 0 6, pairTerm (-1) 2 8],
   [pairTerm 1 0 8]]

private theorem certificates :
    targets.all (fun x => polygonProofs.any fun y => derivable polygon y x) = true := by
  native_decide

private theorem irrational (a b : ℤ) (nz : a ≠ 0) (h : b*b = 2*(a*a)) : False := by
  have even : b % 2 = 0 := by
    have r : b*b % 2 = 0 := by omega
    rw [Int.mul_emod] at r
    by_contra ne
    have o : b % 2 = 1 := by omega
    rw [o] at r
    contradiction
  let c := b/2
  have bc : b = 2*c := by unfold c; omega
  have next : a*a = 2*(c*c) := by rw [bc] at h; linarith
  have cn : c ≠ 0 := by
    intro eq
    rw [eq] at next
    exact mul_ne_zero nz nz (by simpa using next)
  have lt : c.natAbs < a.natAbs := by
    have sq : a.natAbs * a.natAbs = 2 * (c.natAbs * c.natAbs) := by
      have e := congrArg Int.natAbs next
      simpa [Int.natAbs_mul] using e
    have cp : 0 < c.natAbs := by omega
    by_contra! ge
    have := Nat.mul_le_mul ge ge
    have := Nat.mul_pos cp cp
    omega
  exact irrational c a cn next
termination_by a.natAbs

private theorem four (a b c d : Point) :
    offset a b * offset c d = offset a c * offset b d - offset a d * offset b c := by
  unfold offset
  ring

private theorem term_eq (p : V → Point) (k : ℤ) (i j : V) (l : List Term) :
    value (fun a b => offset (p a) (p b)) (pairTerm k i j :: l) =
    k * offset (edge p i) (edge p j) + value (fun a b => offset (p a) (p b)) l := by
  rw [value]
  simp only [pairTerm, edge, offset, Prod.fst_sub, Prod.snd_sub]
  ring

theorem no_polygon (p : V → Point) (origin : p 0 = (0,0))
    (distinct : offset (edge p 0) (edge p 4) ≠ 0)
    (lines : ∀ i j k l, Rel polygon i j k l → ∃ d : Point, d ≠ (0,0) ∧
       offset d (p i) = offset d (p j) ∧ offset d (p k) = offset d (p l)) : False := by
  have sys := minor_system p lines
  have valid (x) (hx : x ∈ targets) : value (fun i j => offset (p i) (p j)) x = 0 := by
    obtain ⟨y,_,hy⟩ := List.any_eq_true.mp (List.all_eq_true.mp certificates x hx)
    exact consequence hy sys (fun i => by simp [origin,offset])
  have nil : value (fun i j => offset (p i) (p j)) [] = 0 := rfl
  simp only [targets, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, term_eq, nil, one_mul, neg_one_mul, add_zero, add_neg_eq_zero]
    at valid
  obtain ⟨h24,h46,h68,h26,h28,h08⟩ := valid
  have g := four (edge p 0) (edge p 2) (edge p 6) (edge p 8)
  have f := four (edge p 0) (edge p 2) (edge p 4) (edge p 6)
  rw [← h68,← h28,h08,zero_mul,sub_zero] at g
  rw [← h46,← h26,← h24] at f
  let a := offset (edge p 0) (edge p 2)
  let b := offset (edge p 0) (edge p 4)
  let c := offset (edge p 0) (edge p 6)
  change a*a = c*c at g
  change a*a = b*b - c*a at f
  change b ≠ 0 at distinct
  have fact : (a-c)*(a+c) = 0 := by linarith
  rcases mul_eq_zero.mp fact with eq|eq
  · have same : c = a := (sub_eq_zero.mp eq).symm
    rw [same] at f
    apply irrational a b _ (by linarith)
    intro z
    rw [z] at f
    exact mul_ne_zero distinct distinct (by linarith)
  · have opp : c = -a := by omega
    rw [opp] at f
    exact mul_ne_zero distinct distinct (by linarith)

end Tomography.Audit
