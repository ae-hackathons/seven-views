import Cycle
import NineScreen
namespace Tomography.Nine

abbrev Labels := List ℕ
def level (r : ℕ) (i : V) := (r >>> (4*i.val)) % 16

def vertices : List V := List.finRange 18
def ties (r : ℕ) : Row :=
  vertices.flatMap fun i =>
    ((vertices.filter fun j => i < j && level r i == level r j).map fun j => (i,j))

def Realizes (p : V → Point) (d : ℕ → Point) (rows : Labels) : Prop :=
  (∀ a ∈ rows, d a ≠ (0,0)) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, a ≠ b → offset (d a) (d b) ≠ 0) ∧
  ∀ a ∈ rows, ∀ i j, level a i = level a j ↔ offset (d a) (p i) = offset (d a) (p j)

def mate (r : ℕ) (i : V) : V :=
  (vertices.find? fun j => i != j && level r i == level r j).getD 0

def orbit (a b : ℕ) : ℕ → V
  | 0 => 0
  | n+1 => mate a (mate b (orbit a b n))

-- The matcher is only a hint. Check every equality around the 9-cycle.
def cycleOK (a b c d : ℕ) : Bool :=
  let x := orbit a b
  let y := fun i => mate a (x (i%9))
  a != b && c != d && level a (x 6) != level a (x 3) &&
    (List.range 9).all fun j =>
      level a (x j) == level a (y j) &&
      level b (x j) == level b (y (j+1)) &&
      level c (x j) == level c (y (j+2)) &&
      level d (x j) == level d (y (j+3))

theorem cycle_sound {p : V → Point} {d : ℕ → Point} {rows : Labels}
    (real : Realizes p d rows) {a b c e : ℕ}
    (ha : a ∈ rows) (hb : b ∈ rows) (hc : c ∈ rows) (he : e ∈ rows)
    (cert : cycleOK a b c e = true) : False := by
  let x := fun i => orbit a b (i%9)
  let y := fun i => mate a (x i)
  simp only [cycleOK, Bool.and_eq_true,bne_iff_ne] at cert
  obtain ⟨⟨⟨ab,ce⟩,ne⟩,adj⟩ := cert
  have f (j : ℕ) :
      level a (x j) = level a (y j) ∧
      level b (x j) = level b (y (j+1)) ∧
      level c (x j) = level c (y (j+2)) ∧
      level e (x j) = level e (y (j+3)) := by
    have h := List.all_eq_true.mp adj (j%9) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true,beq_iff_eq,Nat.mod_mod,Nat.mod_add_mod] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  apply ne
  apply (real.2.2 a ha _ _).mpr
  exact four_shifts (d a) (d b) (d c) (d e) (fun i => p (x i)) (fun i => p (y i))
    (real.2.1 a ha b hb ab) (real.2.1 c hc e he ce)
    (fun j => by simp [x])
    (fun j => (real.2.2 a ha _ _).mp (f j).1)
    (fun j => (real.2.2 b hb _ _).mp (f j).2.1)
    (fun j => (real.2.2 c hc _ _).mp (f j).2.2.1)
    (fun j => (real.2.2 e he _ _).mp (f j).2.2.2)

def guesses : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,2,3),(0,6,5,4),(1,2,3,4),(0,3,1,4),(0,1,3,5),(0,2,3,4),(0,1,2,4)]

def hasCycle (rows : Labels) :=
  guesses.any fun (i,j,k,l) =>
    match rows[i]?, rows[j]?, rows[k]?, rows[l]? with
    | some a, some b, some c, some e => cycleOK a b c e
    | _,_,_,_ => false

theorem cycle_reject {p : V → Point} {d : ℕ → Point} {rows : Labels}
    (real : Realizes p d rows) (test : hasCycle rows = true) : False := by
  obtain ⟨⟨i,j,k,l⟩,_,h⟩ := List.any_eq_true.mp test
  dsimp only at h
  split at h
  next a b c e ha hb hc he =>
    exact cycle_sound real (List.mem_of_getElem? ha) (List.mem_of_getElem? hb)
      (List.mem_of_getElem? hc) (List.mem_of_getElem? he) h
  next => contradiction

theorem reject_table {p : V → Point} {d : ℕ → Point} {rows : Labels}
    (origin : p 0 = (0,0)) (area : offset (p 1) (p 2) ≠ 0)
    (real : Realizes p d rows) (len : rows.length = 7)
    (test : (screen ((rows.map ties).map good) || hasCycle rows) = true) : False := by
  rw [Bool.or_eq_true] at test
  rcases test with s|c
  · have lines : ∀ i j k l, Rel (rows.map ties) i j k l → ∃ u : Point, u ≠ (0,0) ∧
        offset u (p i) = offset u (p j) ∧ offset u (p k) = offset u (p l) := by
      rintro i j k l ⟨r,hr,hij,hkl⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      have tied {i j} (mem : (i,j) ∈ ties a) : offset (d a) (p i) = offset (d a) (p j) := by
        obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp mem
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
        cases eq
        exact (real.2.2 a ha _ _).mp (eq_of_beq (Bool.and_eq_true_iff.mp
          (List.mem_filter.mp hy).2).2)
      exact ⟨d a,real.1 a ha,tied hij,tied hkl⟩
    obtain ⟨u,h⟩ := binary_obstruction p 0 1 2 origin area lines
    exact no_binary (by simpa using len) s h
  · exact cycle_reject real c

end Tomography.Nine
