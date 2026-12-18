import NineAtoms
namespace Tomography.Nine

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (pack f n) ||| (if f n then 2^n else 0)

theorem pack_spec (f : ℕ → Bool) (n : ℕ) :
    pack f n < 2^n ∧ ∀ i < n, (pack f n).testBit i = f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    have a : 2^n < (2:ℕ)^(n+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^n := Nat.two_pow_pos _
      omega
    constructor
    · apply Nat.or_lt_two_pow (ih.1.trans a)
      split <;> omega
    intro i hi
    rw [Nat.testBit_or]
    by_cases e : n = i
    · subst i
      rw [Nat.testBit_lt_two_pow ih.1]
      cases h : f n <;> simp [Nat.testBit_two_pow]
    rw [ih.2 i (by omega)]
    split <;> simp [Nat.testBit_two_pow,e]

def code (f : V → Bool) := pack (fun i => if h : i < 18 then f ⟨i,h⟩ else false) 18

theorem code_lt (f : V → Bool) : code f < 262144 := (pack_spec _ 18).1

theorem code_bit (f : V → Bool) (i : V) : (code f).testBit i = f i := by
  unfold code
  rw [(pack_spec _ 18).2 i i.isLt]
  simp [i.isLt]

def full : ℕ := (1 <<< 262144) - 1
def good : Row → ℕ
  | [] => full
  | (i,j)::tl => good tl &&& (full ^^^ (atom i ^^^ atom j))

set_option exponentiation.threshold 262144 in
theorem full_spec {m : ℕ} (hm : m < 262144) : full.testBit m = true := by
  rw [full, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hm

theorem good_spec (r : Row) {m : ℕ} (hm : m < 262144) :
    (good r).testBit m = true ↔ Fits r m := by
  induction r with
  | nil => simp [good, full_spec hm, Fits]
  | cons e r ih =>
    obtain ⟨i,j⟩ := e
    rw [good, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      atom_spec i ⟨m,hm⟩, atom_spec j ⟨m,hm⟩, full_spec hm, Bool.and_eq_true, ih]
    simp [Fits, and_comm]

-- If the first labeling changes across one edge and the second across
-- another, every edge must preserve their XOR.
private def areaBit (a b c d : Bool) : ℤ :=
  if (a && d) ^^ (c && b) then 1 else 0

private def parallelBit (a b c d e f g h : Bool) : Prop :=
  (areaBit a b e f + areaBit c d g h) % 2 =
  (areaBit a b g h + areaBit c d e f) % 2

private theorem diff (a b c d e f g h : Bool)
    (p : parallelBit a b c d e f g h) (ne : a ≠ c) :
    ((e ^^ g) && (b ^^ d)) = (f ^^ h) := by
  revert a b c d e f g h
  unfold parallelBit
  native_decide

def Valid (u : ℕ) : Prop := u < 262144 ∧ u ≠ 0 ∧ u.testBit 0 = false

def Independent (u v : ℕ) : Prop := Valid u ∧ Valid v ∧ Valid (u ^^^ v)

private theorem area_identity (a b c d : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    (a*d + b*c) % 2 = areaBit (a == 1) (b == 1) (c == 1) (d == 1) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> decide

theorem labels {t : Table} {w : V → V → ℤ} (h : BinaryMinors (Rel t) 0 w) :
    ∃ u v, Independent u v ∧ Covers t u v := by
  obtain ⟨x,y,one⟩ := h.nonzero
  let u := code fun i => w i x == 1
  let v := code fun i => w i y == 1
  have hu (i : V) : u.testBit i = (w i x == 1) := code_bit _ i
  have hv (i : V) : v.testBit i = (w i y == 1) := code_bit _ i
  have u0 : u.testBit 0 = false := by simpa [h.origin] using hu 0
  have v0 : v.testBit 0 = false := by simpa [h.origin] using hv 0
  have uy : u.testBit y = true := by rw [hu,h.sym,one]; rfl
  have vx : v.testBit x = true := by rw [hv,one]; rfl
  have ux : u.testBit x = false := by rw [hu,h.diag]; rfl
  have wx : (u ^^^ v).testBit x = true := by rw [Nat.testBit_xor,ux,vx]; rfl
  refine ⟨u,v,⟨⟨code_lt _,?_,u0⟩,⟨code_lt _,?_,v0⟩,
    ⟨Nat.xor_lt_two_pow (code_lt _) (code_lt _) (n := 18),?_,?_⟩⟩,?_⟩
  · intro e; simp [e] at uy
  · intro e; simp [e] at vx
  · intro e; rw [e] at wx; simp at wx
  · rw [Nat.testBit_xor,u0,v0]; rfl
  have det (i j : V) :
      w i j = areaBit (u.testBit i) (v.testBit i) (u.testBit j) (v.testBit j) := by
    rw [hu,hv,hu,hv]
    exact (h.reconstruct x y one i j).trans (area_identity _ _ _ _
      (h.bit i x) (h.bit i y) (h.bit j x) (h.bit j y))
  intro r hr
  by_cases fit : Fits r u
  · exact .inl fit
  unfold Fits at fit
  push_neg at fit
  obtain ⟨⟨i,j⟩, hij, ne⟩ := fit
  have eq (e : V × V) (he : e ∈ r) :
      ((u.testBit e.1 ^^ u.testBit e.2) && (v.testBit i ^^ v.testBit j)) =
        (v.testBit e.1 ^^ v.testBit e.2) := by
    have par := h.parallel i j e.1 e.2 ⟨r,hr,hij,he⟩
    rw [det i e.1, det j e.2, det i e.2, det j e.1] at par
    exact diff _ _ _ _ _ _ _ _ par ne
  right
  cases z : v.testBit i ^^ v.testBit j
  · left
    intro e he
    have := eq e he
    rw [z] at this
    revert this
    generalize v.testBit e.1 = a
    generalize v.testBit e.2 = b
    cases a <;> cases b <;> simp
  · right
    intro e he
    have := eq e he
    rw [z] at this
    rw [Nat.testBit_xor,Nat.testBit_xor]
    revert this
    generalize u.testBit e.1 = a
    generalize u.testBit e.2 = b
    generalize v.testBit e.1 = c
    generalize v.testBit e.2 = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

end Tomography.Nine
