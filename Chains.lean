import Bridge
import Polygon

namespace Tomography.Audit

/- An independent single-row description. Take increasing subsequences of
all levels, one per chain, then place the extras and require even counts.
No skip positions or 6/30/13 row counts are assumed here. -/
abbrev Plan := V → ℕ

def chains (m len : ℕ) : List (List ℕ) :=
  (List.range m).sublists.filter fun xs =>
    xs.length == len && xs.contains 0 && xs.contains (m-1)

def extraLevels (s : Shape) (i m : ℕ) : List (List ℕ) :=
  match s with
  | .fifteen => (List.range m).map fun x => [x]
  | .together | .apart =>
    (List.range m).flatMap fun x => (List.range m).filterMap fun y =>
      if (if s == .together && i == 0 then x == y else decide (x < y))
        then some [x,y] else none

def plans (s : Shape) (i : ℕ) : List Plan :=
  let h := if s == .fifteen then 15 else 14
  [7,8].flatMap fun m =>
    (chains m 7).flatMap fun a => (chains m (h-7)).flatMap fun b =>
      (extraLevels s i m).filterMap fun e =>
        let levels := a ++ b.reverse ++ e
        if (List.range m).all (fun k =>
             0 < levels.count k && levels.count k % 2 == 0) then
          -- a ++ reverse b lists the hull starting at vertex i+1.
          some (fun v : V =>
            let k := if v.val < h then (h+v.val-(i+1)) % h else v.val
            levels[k]?.getD 99)
        else none

def encode (a : Plan) : ℕ := vertices.foldr (fun v n => 8*n + a v) 0

def planCheck (s : Shape) (i : Fin 7) :=
  (plans s i).all fun a =>
    let c := encode a
    (menu s i).contains c && vertices.all fun v => level c v == a v

theorem all_plans (s : Shape) : ∀ i : Fin 7, planCheck s i = true := by
  cases s <;> native_decide

private theorem plan_ok {s : Shape} {i : Fin 7} {a : Plan} (mem : a ∈ plans s i) :
    encode a ∈ menu s i ∧ ∀ v, level (encode a) v = a v := by
  have h := List.all_eq_true.mp (all_plans s i) a mem
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1, fun v => eq_of_beq (List.all_eq_true.mp h.2 v (by simp [vertices]))⟩

/-- Projection orders from increasing chains and even level sizes cannot
be realized in the integer plane. There is no assumption that the table
survives a search or appears in the optimized menus. -/
theorem no_chains (s : Shape) (p : V → Point) (inj : Function.Injective p)
    (origin : p 0 = (0,0))
    (hull : ∀ i j : V, 0 < i.val → i < j → j.val < 14 → offset (p i) (p j) ≠ 0)
    (d : Fin 7 → Point) (a : Fin 7 → Plan)
    (order : ∀ i j, i < j → 0 < offset (d i) (d j))
    (valid : ∀ i, d i ≠ (0,0)) (mem : ∀ i : Fin 7, a i ∈ plans s i.val)
    (real : ∀ i u v, a i u ≤ a i v ↔ offset (d i) (p u) ≤ offset (d i) (p v)) :
    False := by
  let f := fun i => (encode (a i),d i)
  apply no_sweep s p inj origin hull ((List.finRange 7).map f)
  · rw [List.pairwise_map]
    have sort : (List.finRange 7).Pairwise (· < ·) := by decide
    exact sort.imp (fun {i j} hij => order i j hij)
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact valid i
  · intro r hr u v
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    change level (encode (a i)) u ≤ level (encode (a i)) v ↔ _
    rw [(plan_ok (i := i) (mem i)).2, (plan_ok (i := i) (mem i)).2]
    exact real i u v
  · have eq : menus s = (List.finRange 7).map (fun i => menu s i.val) := by
      cases s <;> native_decide
    rw [eq]
    suffices aux : ∀ l : List (Fin 7), List.Forall₂
        (fun r m => r.1 ∈ m) (l.map f) (l.map fun i => menu s i.val) from aux _
    intro l
    induction l with
    | nil => exact .nil
    | cons i _ ih => exact .cons (plan_ok (i := i) (mem i)).1 ih


-- A non-vacuity check on the independent single-row description.
theorem plan_counts (s : Shape) : ∀ i : Fin 7, (plans s i.val).length =
    match s with
    | .fifteen => 6
    | .apart => 30
    | .together => if i.val = 0 then 13 else 30 := by
  cases s <;> native_decide

theorem no_sixteen_polygon (p : V → Point) (origin : p 0 = (0,0))
    (distinct : offset (edge p 0) (edge p 4) ≠ 0)
    (chords : ∀ i : Fin 7, ∃ u : Point, u ≠ (0,0) ∧ ∀ j : Fin 8,
      offset u (p ⟨(i.val+j.val+1)%16,by omega⟩) =
      offset u (p ⟨(i.val+16-j.val)%16,by omega⟩)) : False := by
  apply no_polygon p origin distinct
  rintro a b c d ⟨r,hr,hab,hcd⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,hu,step⟩ := chords i
  have sorted (x y : V) (eq : offset u (p x) = offset u (p y)) :
      offset u (p (min x y)) = offset u (p (max x y)) := by
    rcases le_total x y with le|le
    · rwa [min_eq_left le,max_eq_right le]
    · rw [min_eq_right le,max_eq_left le,eq]
  refine ⟨u,hu,?_,?_⟩
  · obtain ⟨j,_,e⟩ := List.mem_map.mp hab
    cases e
    exact sorted _ _ (step j)
  · obtain ⟨j,_,e⟩ := List.mem_map.mp hcd
    cases e
    exact sorted _ _ (step j)

end Tomography.Audit
