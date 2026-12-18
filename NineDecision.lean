import NineReplay

namespace Tomography.Nine

def case17 := (include_str "nine/case17.txt").toUTF8
def case16 := (include_str "nine/case16.txt").toUTF8
def case15 := (include_str "nine/case15.txt").toUTF8
def case14 := (include_str "nine/case14.txt").toUTF8
def case18 := (include_str "nine/case18.txt").toUTF8

def cases18 := [(case17,3),(case16,383),(case15,43),(case14,217502),(case18,4)]

theorem complete : cases18.all (fun (s,n) => replay s n) = true := by native_decide

theorem no_listed_pair {s : ByteArray} {n i : ℕ} (mem : (s,n) ∈ cases18) (hi : i < n)
    (p : V → Point) (d : ℕ → Point) (origin : p 0 = (0,0))
    (area : offset (p 1) (p 2) ≠ 0) (h : Realizes p d (decode s i)) : False :=
  replay_sound (s := s) (List.all_eq_true.mp complete (s,n) mem) hi p d origin area h

#print axioms no_listed_pair
end Tomography.Nine
