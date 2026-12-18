import NineGenerate
namespace Tomography.Nine.Generate

-- Intersect allowed rows for required strict comparisons. A zero mask
-- stops immediately. There are exactly 153 unordered point pairs.
def restrict (a : Array ℕ) (r mask : ℕ) : ℕ := Id.run do
  let mut todo := r
  let mut result := mask
  for _ in [:153] do
    if todo == 0 || result == 0 then break
    let k := todo.log2
    result := result &&& a[k]!
    todo := todo ^^^ bit k
  return result

def nextMask (first prev : Entry) (m : Menu) (ok : ℕ) (initial : Bool) : ℕ := Id.run do
  let p := prev.afterPos ||| (first.negative &&& (prev.positive ||| prev.equal)) |||
    (first.equal &&& prev.positive)
  let n := prev.afterNeg ||| (first.positive &&& (prev.negative ||| prev.equal)) |||
    (first.equal &&& prev.negative)
  let mut possible := restrict m.pos p ok
  possible := restrict m.neg n possible
  if initial then
    let mut z := first.equal
    for _ in [:153] do
      if z == 0 || possible == 0 then break
      let k := z.log2
      possible := possible &&& (m.pos[k]! ||| m.neg[k]!)
      z := z ^^^ bit k
  return possible

def walk (a b : Entry) (path : L) (initial : Bool) : List (Menu × ℕ) → List L
  | [] => [path.reverse]
  | (m,ok)::ms => Id.run do
    let mut todo := nextMask a b m ok initial
    let mut acc := []
    for _ in [:m.entries.size] do
      if todo == 0 then break
      let i := todo.log2
      let v := m.entries[i]!
      acc := walk a v (v.code::path) false ms ++ acc
      todo := todo ^^^ bit i
    return acc

def init (h : ℕ) (q : Pattern) : List Menu := (List.range 7).map fun i =>
  let j := q[i+7]!
  let a := q[i]!
  let rows := menu18 h (j-a)
  let rows := if i == 0 then rows.filter fun r => (r.drop h).mergeSort == r.drop h else rows
  build h a j rows

def colorWalk (menus : List Menu) (s : ℕ) : List L :=
  match menus with
  | [] => []
  | m::ms => Id.run do
    let mut todo := balanced m s
    if todo == 0 then return []
    let rest := ms.map fun u => (u,balanced u s)
    if rest.any (fun r => r.2 == 0) then return []
    let mut acc := []
    for _ in [:m.entries.size] do
      if todo == 0 then break
      let i := todo.log2
      let v := m.entries[i]!
      acc := walk v v [v.code] true rest ++ acc
      todo := todo ^^^ bit i
    return acc
end Tomography.Nine.Generate
