import Decision

namespace Tomography.Audit

private def bits (l : Row) (f : V → V → Bool) :=
  l.foldl (fun a (i,j) => (a <<< 1) + (f i j).toNat) 0

private theorem bit_at (l : Row) (k : ℕ) :
    (k < l.length → ∃ e ∈ l, ∀ f, (bits l f).testBit k = f e.1 e.2) ∧
    (l.length ≤ k → ∀ f, (bits l f).testBit k = false) := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp [bits]
  | append_singleton l e ih =>
    have eq (f) : bits (l ++ [e]) f = bits l f * 2 + (f e.1 e.2).toNat := by
      simp [bits,List.foldl_append,Nat.shiftLeft_eq]
    cases k with
    | zero =>
      refine ⟨fun _ => ⟨e, by simp, ?_⟩, by simp⟩
      intro f
      rw [eq,Nat.testBit_zero]
      cases f e.1 e.2 <;> simp
    | succ k =>
      have step (f) : (bits (l ++ [e]) f).testBit (k+1) = (bits l f).testBit k := by
        rw [eq,Nat.testBit_succ]
        congr 1
        cases f e.1 e.2 <;> simp
        omega
      constructor
      · intro h
        obtain ⟨a,ha,f⟩ := (ih k).1 (by simpa using h)
        exact ⟨a,by simp [ha],fun g => (step g).trans (f g)⟩
      · intro h f
        exact (step f).trans ((ih k).2 (by simpa using h) f)

def Matches (p : V → Point) (r : ℕ × Point) : Prop :=
  ∀ i j, level r.1 i ≤ level r.1 j ↔ offset r.2 (p i) ≤ offset r.2 (p j)

def Before (a b : ℕ × Point) := 0 < offset a.2 b.2

private theorem prepare_at {p : V → Point} {k : ℕ} {i j : V}
    (small : k < 120) (bit : ∀ f, (bits pairs f).testBit k = f i j)
    {r : ℕ × Point} (h : Matches p r) :
    (prepare r.1).pos.testBit k = decide (offset r.2 (p i) > offset r.2 (p j)) ∧
    (prepare r.1).neg.testBit k = decide (offset r.2 (p i) < offset r.2 (p j)) ∧
    (prepare r.1).eq.testBit k = decide (offset r.2 (p i) = offset r.2 (p j)) := by
  have get (test : ℕ → ℕ → Bool) : (compareMask r.1 test).testBit k =
      test (level r.1 i) (level r.1 j) := bit (fun x y => test (level r.1 x) (level r.1 y))
  have a := h i j
  have b := h j i
  simp only [prepare,Nat.testBit_xor,Nat.testBit_or,get,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_true small]
  rcases lt_trichotomy (level r.1 i) (level r.1 j) with x|x|x
  · have y : offset r.2 (p i) < offset r.2 (p j) := by omega
    simp [x,x.ne,not_lt.mpr x.le,y,y.ne,not_lt.mpr y.le]
  · have y : offset r.2 (p i) = offset r.2 (p j) := by omega
    simp [x,y]
  · have y : offset r.2 (p j) < offset r.2 (p i) := by omega
    simp [x,x.ne',not_lt.mpr x.le,y,y.ne',not_lt.mpr y.le]

private theorem step_sound {p : V → Point} (inj : Function.Injective p)
    {a b c : ℕ × Point} (ma : Matches p a) (mb : Matches p b) (mc : Matches p c)
    (ab : a = b ∨ Before a b) (ac : Before a c) (bc : Before b c) :
    stepOK (prepare a.1) (prepare b.1) (prepare c.1) = true := by
  unfold stepOK
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro k
  have len : pairs.length = 120 := by native_decide
  by_cases hk : k < pairs.length
  · obtain ⟨⟨i,j⟩,mem,bit⟩ := (bit_at pairs k).1 hk
    have ij : i < j := by
      obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp mem
      obtain ⟨y,hy,hxy⟩ := List.mem_map.mp hx
      cases hxy
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    have ne := inj.ne ij.ne
    have small : k < 120 := by omega
    obtain ⟨ap,an,az⟩ := prepare_at small bit ma
    obtain ⟨bp,bn,bz⟩ := prepare_at small bit mb
    obtain ⟨cp,cn,cz⟩ := prepare_at small bit mc
    have nt : offset a.2 (p i) = offset a.2 (p j) →
        offset c.2 (p i) ≠ offset c.2 (p j) :=
      fun h g => ne (intersect (ne_of_gt ac) h g)
    simp only [Nat.testBit_or,Nat.testBit_and,ap,an,az,bp,bn,bz,cp,cn,cz,
      Nat.zero_testBit,Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_true_eq,
      decide_eq_false_iff_not,Bool.or_eq_true,Bool.and_eq_true]
    rcases ab with rfl|ab
    · omega
    · have f := fun lo hi => sweep_strict ab bc ac (p := p i) (q := p j) lo hi (by exact ne)
      have g := fun lo hi => sweep_strict ab bc ac (p := p j) (q := p i) lo hi (by exact Ne.symm ne)
      omega
  · have none (x) (f) : (compareMask x f).testBit k = false :=
      (bit_at pairs k).2 (by omega) (fun i j => f (level x i) (level x j))
    have zero : ((1 <<< 120) - 1 : ℕ).testBit k = false := by
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]; simp [show ¬ k < 120 by omega]
    simp only [prepare,Nat.testBit_or,Nat.testBit_and,none,Nat.testBit_xor,zero,Nat.zero_testBit]
    rfl

private theorem extend_sound {p : V → Point} (inj : Function.Injective p)
    (a b : ℕ × Point) (ma : Matches p a) (mb : Matches p b)
    (ab : a = b ∨ Before a b) (rs : List (ℕ × Point)) (ms : List (List ℕ))
    (ha : ∀ r ∈ rs, Before a r) (hb : ∀ r ∈ rs, Before b r)
    (sorted : rs.Pairwise Before) (real : ∀ r ∈ rs, Matches p r)
    (choices : List.Forall₂ (fun r m => r.1 ∈ m) rs ms) :
    rs.map (fun r => prepare r.1) ∈ extend (prepare a.1) (prepare b.1)
      (ms.map (List.map prepare)) := by
  induction choices generalizing b with
  | nil => simp [extend]
  | @cons c m cs ms hc _ ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
    have mc := real c (by simp)
    have ac := ha c (by simp)
    have ok := step_sound inj ma mb mc ab ac (hb c (by simp))
    rw [List.map_cons, List.map_cons,extend]
    apply List.mem_flatMap.mpr
    refine ⟨prepare c.1,List.mem_map_of_mem hc,?_⟩
    rw [if_pos ok]
    exact List.mem_map_of_mem (ih c mc (.inr ac)
      (fun r hr => ha _ (by simp [hr])) before tail (fun r hr => real _ (by simp [hr])))

def menus (s : Shape) := menu s 0 :: (List.range 6).map (fun i => menu s (i+1))

/-- No choice from the seven single-view menus is realizable by integer
points with the given projection order. No pruning hypothesis is needed. -/
theorem no_sweep (s : Shape) (p : V → Point) (inj : Function.Injective p)
    (origin : p 0 = (0,0))
    (hull : ∀ i j : V, 0 < i.val → i < j → j.val < 14 → offset (p i) (p j) ≠ 0)
    (rs : List (ℕ × Point)) (sorted : rs.Pairwise Before)
    (valid : ∀ r ∈ rs, r.2 ≠ (0,0)) (real : ∀ r ∈ rs, Matches p r)
    (choices : List.Forall₂ (fun r m => r.1 ∈ m) rs (menus s)) : False := by
  let f := fun r : ℕ × Point => prepare r.1
  have mem : rs.map f ∈ candidates s := by
    unfold menus at choices
    cases choices with
    | @cons a _ rest _ h tail =>
      obtain ⟨ha,hrest⟩ := List.pairwise_cons.mp sorted
      have ma := real a (by simp)
      apply List.mem_flatMap.mpr
      refine ⟨prepare a.1,List.mem_map_of_mem h,?_⟩
      have done := extend_sound inj a a ma ma (.inl rfl) rest _ ha ha hrest
        (fun r hr => real _ (by simp [hr])) tail
      rw [List.map_map] at done
      exact List.mem_map_of_mem done
  apply no_realization mem p origin hull
  rintro i j k l ⟨r,hr,hij,hkl⟩
  obtain ⟨code,hcode,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hcode
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hv
  have same (x y : V) (e : (x,y) ∈ ties row.1) :
      offset row.2 (p x) = offset row.2 (p y) := by
    have eq : level row.1 x = level row.1 y := eq_of_beq (List.mem_filter.mp e).2
    exact le_antisymm ((real row hrow x y).mp eq.le) ((real row hrow y x).mp eq.ge)
  exact ⟨row.2,valid row hrow,same i j hij,same k l hkl⟩

#print axioms no_sweep
end Tomography.Audit
