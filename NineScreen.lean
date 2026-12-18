import NineMasks

namespace Tomography.Nine

-- Every set bit must pass the predicate. Running out of fuel rejects.
def checkBits (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => a == 0
  | fuel+1, a => if a == 0 then true else
      p a.log2 && checkBits p fuel (a ^^^ (1 <<< a.log2))

theorem bits_ok {p : ℕ → Bool} {fuel a m : ℕ}
    (chk : checkBits p fuel a = true) (ha : a.testBit m = true) : p m = true := by
  induction fuel generalizing a with
  | zero => simp [checkBits] at chk; simp [chk] at ha
  | succ n ih =>
    have nz : a ≠ 0 := by intro eq; simp [eq] at ha
    simp only [checkBits, beq_iff_eq, nz, if_false, Bool.and_eq_true] at chk
    by_cases eq : a.log2 = m
    · exact eq ▸ chk.1
    apply ih chk.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp [eq,ha]

def active := full ^^^ atom 0 ^^^ 1

theorem active_ok {m : ℕ} (h : Valid m) : active.testBit m = true := by
  obtain ⟨l,nz,bit⟩ := h
  rw [active,Nat.testBit_xor,Nat.testBit_xor,full_spec l,atom_spec 0 ⟨m,l⟩]
  have one : (1:ℕ).testBit m = false := by
    rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow]
    simp [Ne.symm nz]
  change (true ^^ m.testBit 0 ^^ _) = true
  rw [bit,one]; rfl

def freq : List ℕ → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | a::as =>
    let (x,y,z) := freq as
    (x ||| a, y ||| (a &&& x), z ||| (a &&& y))

def score (ts : List ℕ) (m : ℕ) := (ts.filter fun a => a.testBit m).length

theorem freq_ok (ts : List ℕ) (m : ℕ) :
    ((freq ts).1.testBit m = true ↔ 1 ≤ score ts m) ∧
    ((freq ts).2.1.testBit m = true ↔ 2 ≤ score ts m) ∧
    ((freq ts).2.2.testBit m = true ↔ 3 ≤ score ts m) := by
  induction ts with
  | nil => simp [freq,score]
  | cons a ts ih =>
    have s : score (a::ts) m = score ts m + (if a.testBit m then 1 else 0) := by
      cases h : a.testBit m <;> simp [score,h]
    simp only [freq,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      ih.1,ih.2.1,ih.2.2,s]
    cases a.testBit m <;> (simp <;> try omega)

def Hit (ts : List ℕ) (u v : ℕ) : Prop :=
  ∀ a ∈ ts, a.testBit u = true ∨ a.testBit v = true ∨ a.testBit (u ^^^ v) = true

theorem hits_count {ts : List ℕ} {u v : ℕ} (h : Hit ts u v) :
    ts.length ≤ score ts u + score ts v + score ts (u ^^^ v) := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have rest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have top := h a (by simp)
    have s (m : ℕ) : score (a::ts) m = score ts m + (if a.testBit m then 1 else 0) := by
      cases hh : a.testBit m <;> simp [score,hh]
    rw [s,s,s,List.length_cons]
    rcases top with t|t|t <;> rw [if_pos t] <;> omega

def reject (ts : List ℕ) (u v : ℕ) : Bool :=
  !(ts.all fun a => a.testBit u || a.testBit v || a.testBit (u ^^^ v))

def screenAt (ts : List ℕ) (u : ℕ) : Bool :=
  match ts.find? (fun a => !(a.testBit u)) with
  | none => false
  | some a => checkBits (reject ts u) 512 (a &&& active)

def screen (ts : List ℕ) : Bool :=
  checkBits (screenAt ts) 1024 ((freq ts).2.2 &&& active)


theorem screen_ok {ts : List ℕ} (len : ts.length = 7) (s : screen ts = true)
    {u v : ℕ} (ind : Independent u v) (hit : Hit ts u v) : False := by
  have elim {x y : ℕ} (xv : Valid x) (yv : Valid y) (zv : Valid (x ^^^ y))
      (hx : Hit ts x y) (sc : 3 ≤ score ts x) : False := by
    have chk : screenAt ts x = true := bits_ok s (by
      rw [Nat.testBit_and, active_ok xv, (freq_ok ts x).2.2.mpr sc]; rfl)
    unfold screenAt at chk
    split at chk
    · contradiction
    next a eq =>
      have no : a.testBit x = false := by simpa using List.find?_some eq
      have r := hx a (List.mem_of_find?_eq_some eq)
      have failed {z : ℕ} (hz : Valid z) (b : a.testBit z = true)
          (all : Hit ts x z) : False := by
        have c : reject ts x z = true := bits_ok chk (by
          rw [Nat.testBit_and,b,active_ok hz];rfl)
        have f : (ts.all fun a => a.testBit x || a.testBit z ||
            a.testBit (x ^^^ z)) = true := by
          apply List.all_eq_true.mpr
          intro i hi
          simp only [Bool.or_eq_true, or_assoc]
          exact all i hi
        simp [reject,f] at c
      rcases r with h|h|h
      · simp [no] at h
      · exact failed yv h hx
      · apply failed zv h
        intro i hi
        rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
        exact (hx i hi).imp_right Or.symm
  have hc := hits_count hit
  obtain ⟨a,b,c⟩ := ind
  by_cases l : 3 ≤ score ts u
  · exact elim a b c hit l
  by_cases k : 3 ≤ score ts v
  · apply elim b a (by rwa [Nat.xor_comm]) _ k
    intro i hi
    rw [Nat.xor_comm,or_left_comm]
    exact hit i hi
  apply elim c b (by rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]) _ (by omega)
  intro i hi
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  have := hit i hi
  tauto

theorem no_binary {t : Table} (len : t.length = 7) (s : screen (t.map good) = true)
    {w : V → V → ℤ} (h : BinaryMinors (Rel t) 0 w) : False := by
  obtain ⟨u,v,ind,cover⟩ := labels h
  apply screen_ok (by simpa using len) s ind
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  rw [good_spec r ind.1.1,good_spec r ind.2.1.1,good_spec r ind.2.2.1]
  exact cover r hr

end Tomography.Nine
