import Screen

namespace Tomography.Audit

inductive Shape where
  | fifteen
  | together
  | apart
  deriving Repr, DecidableEq

-- Vertex 0 occupies the least significant 3 bits. A label is its level,
-- starting at zero on the supporting edge i -> i+1.
def vertices : List V := List.finRange 16

def level (code : ℕ) (i : V) := (code >>> (3*i.val)) % 8

def makeRow (h i skipL skipR extra₁ extra₂ : ℕ) : ℕ :=
  vertices.foldl (fun acc v =>
    let j := v.val
    let left := (j+h-i-1) % h
    let right := (i+h-j) % h
    let val := if j ≥ h then (if j == h then extra₁ else extra₂)
      else if left < 7 then left + (if left ≥ skipL then 1 else 0)
      else right + (if right ≥ skipR then 1 else 0)
    acc ||| (val <<< (3*j))) 0

def gaps := [1,2,3,4,5,6]
def menu (s : Shape) (i : ℕ) : List ℕ :=
  match s with
  | .fifteen => gaps.map fun j => makeRow 15 i j 8 j 0
  | .together | .apart =>
    if s == .together && i == 0 then
      ((List.range 7).map fun j => makeRow 14 i 8 8 j j) ++
      (gaps.map fun j => makeRow 14 i j j j j)
    else gaps.flatMap fun j => (gaps.erase j).map fun k =>
      makeRow 14 i j k (min j k) (max j k)

def pairs : Row := vertices.flatMap fun i =>
  (vertices.filter fun j => i < j).map fun j => (i,j)

def ties (code : ℕ) : Row :=
  pairs.filter fun (i,j) => level code i == level code j

-- Keep the proof that cached color masks are the ones for this row.
structure View where
  code : ℕ
  pos : ℕ
  neg : ℕ
  eq : ℕ
  mask : ℕ
  correct : mask = good (ties code)

def compareMask (c : ℕ) (test : ℕ → ℕ → Bool) :=
  pairs.foldl (fun a (i,j) => (a <<< 1) + (test (level c i) (level c j)).toNat) 0

def prepare (c : ℕ) : View :=
  let p := compareMask c (fun x y => x > y)
  let n := compareMask c (fun x y => x < y)
  ⟨c,p,n,((1 <<< 120)-1) ^^^ (p ||| n), good (ties c), rfl⟩

-- The total per-pair variation on the half-turn, including the last step
-- to the opposite of the first view, must be exactly two. Equivalently
-- after each step, strict orders agreeing with the first view can only
-- shrink, and a tie cannot recur.
def stepOK (a b c : View) : Bool :=
  let stay := (a.pos &&& (c.pos ||| c.eq) &&& (b.neg ||| b.eq)) |||
              (a.neg &&& (c.neg ||| c.eq) &&& (b.pos ||| b.eq))
  let initial := a.eq &&& (c.eq ||| (b.pos &&& c.neg) ||| (b.neg &&& c.pos))
  (stay ||| initial) == 0

def extend (first prev : View) : List (List View) → List (List View)
  | [] => [[]]
  | choices::rest =>
    choices.flatMap fun v => if stepOK first prev v then
      (extend first v rest).map (v :: ·) else []

def candidates (s : Shape) :=
  let rest := ((List.range 6).map fun i => (menu s (i+1)).map prepare)
  ((menu s 0).map prepare).flatMap fun a => (extend a a rest).map (a :: ·)

def codes (t : List View) := t.map View.code

def binaryFails (t : List View) := screen (t.map View.mask)

theorem binaryFails_sound (t : List View) (len : t.length = 7)
    (chk : binaryFails t = true) {w : V → V → ℤ}
    (h : BinaryMinors (Rel ((codes t).map ties)) 0 w) : False := by
  apply no_binary (by simpa [codes] using len) _ h
  have eq : ((codes t).map ties).map good = t.map View.mask := by
    simp only [codes,List.map_map]
    apply List.map_congr_left
    intro a _
    exact a.correct.symm
  rw [eq]
  exact chk

end Tomography.Audit
