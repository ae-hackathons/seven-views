import NineCheck

namespace Tomography.Nine

-- The ASCII manifest is fixed input to the theorem. Its generation is
-- audited separately. Every index occupies two base-90 characters.
def viewsText := include_str "nine/views.txt"
def readView (s : String) : ℕ :=
  s.toList.foldr (fun c a => 16*a + (c.toNat-48)) 0

def dictionary := ((viewsText.splitOn "\n").dropLast.map readView).toArray

def readIndex (s : ByteArray) (base j : ℕ) : ℕ :=
  ((s.get! (base+2*j)).toNat - 33)*90 + ((s.get! (base+2*j+1)).toNat - 33)

def indices (s : ByteArray) (i : ℕ) :=
  (List.range 7).map (readIndex s (15*i))

def decode (s : ByteArray) (i : ℕ) : Labels :=
  (indices s i).map fun j => dictionary[j]?.getD 0

-- Avoid computing the 18 large truth-table constants once per pair.
def constants := (List.finRange 18).toArray.map atom

def fastGood : Row → ℕ
  | [] => full
  | (i,j)::tl => fastGood tl &&& (full ^^^ (constants[i.val]! ^^^ constants[j.val]!))

theorem fast_eq (r : Row) : fastGood r = good r := by
  have eq : ∀ i : V, constants[i.val]! = atom i := by native_decide
  induction r with
  | nil => rfl
  | cons e r ih =>
    cases e
    simp only [fastGood,good,eq,ih]

def filters (arr : Array ℕ) := arr.map (fun c => fastGood (ties c))

def test (cache : Array ℕ) (s : ByteArray) (i : ℕ) : Bool :=
  let ids := indices s i
  ids.all (fun j => j < cache.size) &&
    (screen (ids.map fun j => cache[j]?.getD 0) || hasCycle (decode s i))

def replay (s : ByteArray) (n : ℕ) :=
  let cache := filters dictionary
  s.size == 15*n && (List.range n).all (test cache s)

theorem replay_sound {s : ByteArray} {n : ℕ} (result : replay s n = true)
    {i : ℕ} (hi : i < n) (p : V → Point) (d : ℕ → Point)
    (origin : p 0 = (0,0)) (area : offset (p 1) (p 2) ≠ 0)
    (real : Realizes p d (decode s i)) : False := by
  apply reject_table origin area real (by simp [decode,indices])
  simp only [replay,Bool.and_eq_true] at result
  have ok := List.all_eq_true.mp result.2 i (List.mem_range.mpr hi)
  simp only [test,Bool.and_eq_true] at ok
  have eq : ((indices s i).map fun j => (filters dictionary)[j]?.getD 0) =
      (((decode s i).map ties).map good) := by
    simp only [decode,List.map_map]
    apply List.map_congr_left
    intro j hj
    have lt := of_decide_eq_true (List.all_eq_true.mp ok.1 j hj)
    simp only [filters, Array.size_map] at lt
    simp [filters,Array.getElem?_eq_getElem lt,fast_eq]
  rw [← eq]
  exact ok.2

end Tomography.Nine
