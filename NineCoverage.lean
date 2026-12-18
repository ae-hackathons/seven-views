import NineDecision
import NineWalk

namespace Tomography.Nine.Generate

def generate (h : ℕ) : List L :=
  (patterns h).flatMap fun q =>
    let ms := init h q
    (colors h q).flatMap (colorWalk ms)

def spec := [(17,case17,3),(16,case16,383),(15,case15,43),(14,case14,217502),(18,case18,4)]

def agrees (z : ℕ × ByteArray × ℕ) :=
  (generate z.1).mergeSort == ((List.range z.2.2).map (decode z.2.1)).mergeSort

theorem enumeration : spec.all agrees = true := by native_decide

theorem no_generated {h : ℕ} (hh : h ∈ spec.map Prod.fst)
    {rows : L} (mem : rows ∈ generate h)
    (p : V → Point) (d : ℕ → Point) (origin : p 0 = (0,0))
    (area : offset (p 1) (p 2) ≠ 0) (real : Realizes p d rows) : False := by
  obtain ⟨⟨k,s,n⟩,hm,e⟩ := List.mem_map.mp hh
  change k = h at e
  subst k
  have a := List.all_eq_true.mp enumeration _ hm
  unfold agrees at a
  have eq : (generate h).mergeSort = ((List.range n).map (decode s)).mergeSort :=
    eq_of_beq a
  have sorted : rows ∈ (generate h).mergeSort := List.mem_mergeSort.mpr mem
  rw [eq,List.mem_mergeSort] at sorted
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp sorted
  have incl : (s,n) ∈ cases18 := List.mem_map_of_mem (f := Prod.snd) hm
  exact no_listed_pair incl (List.mem_range.mp hi) p d origin area real

#print axioms no_generated
end Tomography.Nine.Generate
