import NineReplay
import Mathlib.Data.List.Sublists

namespace Tomography.Nine.Generate

abbrev L := List ℕ
abbrev Pattern := Array ℕ

def patterns (h : ℕ) : List Pattern :=
  ((List.range h).sublistsLen (h-14)).filterMap fun absent =>
    let q := ((List.range h).filter fun j => !(absent.contains j)).toArray
    let fits := (List.range 7).all fun i =>
      let d := q[i+7]! - q[i]!
      d ≤ 9 && h-d ≤ 9
    -- Keep the lexicographically least boundary under the dihedral group.
    let minimal := q.all fun i =>
      [1,h-1].all fun s =>
        let alt := (q.toList.map fun j => (s*(h+j-i))%h).mergeSort
        decide (q.toList ≤ alt)
    if fits && minimal then some q else none

-- Place two points on every occupied level, then allocate the
-- remaining pairs freely. The two increasing chains occupy the hull.
def menu18 (h a : ℕ) : List L :=
  [7,8,9].flatMap fun m =>
    let levels := List.range m
    let chains := fun n => levels.sublistsLen n |>.filter fun v =>
      v.contains 0 && v.contains (m-1)
    (chains a).flatMap fun l =>
      (chains (h-a)).flatMap fun r =>
        let hull := l ++ r.reverse
        let gaps := levels.flatMap fun j => List.replicate (2 - hull.count j) j
        let add := if m == 9 then [[]] else if m == 8 then
          levels.map fun x => [x,x]
        else levels.flatMap fun x =>
          ((levels.drop x).map fun y => [x,x,y,y])
        add.flatMap fun e =>
          ((gaps ++ e).permutations.eraseDups.map fun extras => hull ++ extras)

def wrap (row : L) (h i : ℕ) : L :=
  let hull := row.take h
  hull.rotateRight (i+1) ++ row.drop h

def bit (i : ℕ) : ℕ := 1 <<< i

def allMask (n : ℕ) : ℕ := bit n - 1

def pop (x : ℕ) : ℕ :=
  (List.range 18).foldl (fun a i => a + (x.testBit i).toNat) 0

def colors (h : ℕ) (q : Pattern) : L :=
  ((List.range 18).sublistsLen 9).filterMap fun cs =>
    let s := cs.foldl (fun a j => a ||| bit j) 0
    let n := pop (s >>> h)
    let need := fun b => (q.toList.filter fun j =>
      s.testBit j == b && s.testBit ((j+1)%h) == b).length
    if s.testBit 0 && 2*need false ≤ n*(n-1) &&
      2*need true ≤ (18-h-n)*(17-h-n) then some s else none

-- Pack a predicate on row indices into one integer. Concatenating
-- balanced subtrees avoids quadratic growth in the mask width.
def bitmap (a : Array α) (p : α → Bool) (offset : ℕ) : ℕ → ℕ
  | 0 => if h : offset < a.size then (p a[offset]).toNat else 0
  | n+1 => let lo := bitmap a p offset n
           let hi := bitmap a p (offset + bit n) n
           lo ||| (hi <<< bit n)
def mask (a : Array α) (p : α → Bool) := bitmap a p 0 (a.size.log2+1)

structure Entry where
  code : ℕ
  positive : ℕ
  negative : ℕ
  equal : ℕ
  -- For ties with a hull vertex, its position on the increasing
  -- or decreasing chain determines the order in any later view.
  afterPos : ℕ
  afterNeg : ℕ

def pairs := (List.range 18).flatMap fun i => (List.range i).map fun j => (i,j)

def entry (h i j : ℕ) (row : L) : Entry := Id.run do
  let r := row.toArray
  let mut pos := 0
  let mut neg := 0
  let mut ap := 0
  let mut an := 0
  let mut idx := 0
  for (x,y) in pairs do
    if r[x]! > r[y]! then pos := pos ||| bit idx
    else if r[x]! < r[y]! then neg := neg ||| bit idx
    else if y < h then
      -- For directed edge i, the ascending chain ends on the right
      -- of each tied chord. Its projection decreases relative to x.
      if i < y && y ≤ j then ap := ap ||| bit idx else an := an ||| bit idx
    idx := idx+1
  return ⟨row.foldr (fun x a => 16*a+x) 0,pos,neg,
    allMask idx ^^^ (pos ||| neg),ap,an⟩

deriving instance Inhabited for Entry
structure Menu where
  entries : Array Entry
  pos : Array ℕ
  neg : Array ℕ
  -- For each level and point, a mask of choices having that incidence.
  incidence : Array (Array ℕ)

def build (h i j : ℕ) (rows : List L) : Menu :=
  let es := (rows.map fun r => entry h i j (wrap r h i)).toArray
  let ids := (List.range 153).toArray
  let inc := (List.range 9).toArray.map fun k =>
    (List.range 18).toArray.map fun x => mask es fun r => ((r.code >>> (4*x)) % 16) == k
  ⟨es,ids.map (fun k => mask es (fun r => r.positive.testBit k)),
      ids.map (fun k => mask es (fun r => r.negative.testBit k)),inc⟩

-- Bit-sliced population count. One column for each possible row.
def sums (v : Array ℕ) (sign : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut d := 0
  for i in [:18] do
    if sign.testBit i then
      let x := v[i]!
      let y := a &&& x
      let z := b &&& y
      d := d ^^^ (c &&& z)
      c := c ^^^ z
      b := b ^^^ y
      a := a ^^^ x
  return (a,b,c,d)

def balanced (m : Menu) (s : ℕ) : ℕ := Id.run do
  let mut bad := 0
  for v in m.incidence do
    let (a,b,c,d) := sums v s
    let (e,f,g,k) := sums v (s ^^^ 262143)
    bad := bad ||| (a ^^^ e) ||| (b ^^^ f) ||| (c ^^^ g) ||| (d ^^^ k)
  return allMask m.entries.size ^^^ bad

end Tomography.Nine.Generate
