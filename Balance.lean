import BinaryForms

namespace Tomography.MomentAudit
structure Frame where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Frame.det (U : Frame) := U.a*U.d-U.b*U.c
def Frame.act (U : Frame) (x : Point) : Point :=
  (U.a*x.1+U.b*x.2,U.c*x.1+U.d*x.2)
def Frame.comp (U T : Frame) : Frame :=
  ⟨U.a*T.a+U.b*T.c,U.a*T.b+U.b*T.d,U.c*T.a+U.d*T.c,U.c*T.b+U.d*T.d⟩

theorem Frame.det_comp (U T : Frame) : (U.comp T).det = U.det*T.det := by
  unfold comp det
  ring

theorem Frame.act_comp (U T : Frame) (x : Point) :
    (U.comp T).act x = U.act (T.act x) := by
  apply Prod.ext <;> simp [comp,act] <;> ring

def dil (m : ℤ) (x : Point) : Point := (m*x.1,m*x.2)

theorem Frame.act_dil (U : Frame) (x : Point) (m : ℤ) :
    U.act (dil m x) = dil m (U.act x) := by
  apply Prod.ext <;> simp [dil,act] <;> ring

theorem Frame.area (U : Frame) (x y : Point) :
    offset (U.act x) (U.act y) = U.det * offset x y := by
  unfold offset act det
  ring

def eye : Frame := ⟨1,0,0,1⟩
@[simp] theorem eye_act (x : Point) : eye.act x = x := by simp [eye,Frame.act]
@[simp] theorem eye_det : eye.det = 1 := by decide

/-- Product of absolute determinants over unordered pairs.
Over seven vectors a scalar on one vector occurs six times. -/
def volume : List Point → ℕ
  | [] => 1
  | x::l => (l.map (fun y => (offset x y).natAbs)).prod * volume l

theorem vol_pos (l : List Point) :
    volume l ≠ 0 ↔ l.Pairwise (fun x y => offset x y ≠ 0) := by
  induction l with
  | nil => simp [volume]
  | cons x l ih =>
    simp only [volume,ne_eq,mul_eq_zero,not_or,List.prod_eq_zero_iff,List.mem_map,
      List.pairwise_cons,Int.natAbs_eq_zero]
    push_neg
    exact and_congr Iff.rfl ih

theorem vol_transform (l : List Point) (U : Frame) (k : Point → ℕ)
    (f : Point → Point) (h : ∀ v, U.act v = dil (k v) (f v)) :
    volume (l.map f) * (l.map k).prod^(l.length-1) =
    U.det.natAbs^(l.length.choose 2) * volume l := by
  have pair (x y : Point) :
      (offset (f x) (f y)).natAbs * (k x * k y) =
      U.det.natAbs * (offset x y).natAbs := by
    have e := U.area x y
    rw [h x,h y,show offset (dil (k x) (f x)) (dil (k y) (f y)) =
        offset (f x) (f y) * ((k x : ℤ) * k y) by unfold offset dil; ring] at e
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs e
  induction l with
  | nil => simp [volume]
  | cons x l ih =>
    have row : (l.map (fun y => (offset (f x) (f y)).natAbs)).prod *
        ((k x)^l.length * (l.map k).prod) =
        U.det.natAbs^l.length * (l.map (fun y => (offset x y).natAbs)).prod := by
      have eq := congrArg List.prod (congrArg (fun g => l.map g) (funext (pair x)))
      simpa only [List.prod_map_mul,List.map_const',List.prod_replicate] using eq
    simp only [List.map_cons,volume,List.map_map,Function.comp_def,List.prod_cons,
      List.length_cons,Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ l.length 1,show l.length.choose 1 = l.length by simp,pow_add,mul_pow]
    by_cases h0 : l.length = 0
    · have hl : l = [] := List.length_eq_zero_iff.mp h0
      subst l
      simp [volume]
    have inc : (l.map k).prod ^ l.length =
        (l.map k).prod * (l.map k).prod ^ (l.length-1) := by
      conv_lhs => rw [show l.length = l.length-1+1 by omega]
      rw [pow_succ,mul_comm]
    rw [inc]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg₂ (· * ·) row ih

structure Candidate (D : Finset Point) (T : Frame) (vs : List Point) : Prop where
  invert : T.det ≠ 0
  seven : vs.length = 7
  pos : volume vs ≠ 0
  track : ∀ v ∈ vs, ∃ u ∈ D, ∃ m : ℤ, m ≠ 0 ∧ T.act u = dil m v

def Minimal (D : Finset Point) (T : Frame) (vs : List Point) :=
  Candidate D T vs ∧ ∀ U ws, Candidate D U ws → volume vs ≤ volume ws

variable {D : Finset Point} {T : Frame} {vs : List Point}

theorem minimizer (dr : Directions D) (seven : D.card = 7) :
    ∃ T vs, Minimal D T vs := by
  classical
  have c : Candidate D eye D.toList := by
    refine ⟨by simp,by simpa, (vol_pos _).mpr ?_,?_⟩
    · exact D.nodup_toList.pairwise_of_forall_ne
        (fun a ha b hb ne => dr.separate a (by simpa using ha) b (by simpa using hb) ne)
    · exact fun v hv => ⟨v,by simpa using hv,1,by decide,by simp [dil]⟩
  have ex : ∃ n, ∃ U ws, Candidate D U ws ∧ volume ws = n :=
    ⟨_,_,_,c,rfl⟩
  obtain ⟨U,ws,e,h⟩ := Nat.find_spec ex
  exact ⟨U,ws,e,fun V xs f => h ▸ Nat.find_min' ex ⟨V,xs,f,rfl⟩⟩

theorem Candidate.transform (c : Candidate D T vs) (U : Frame) (hu : U.det ≠ 0)
    (k : Point → ℕ) (kn : ∀ x, k x ≠ 0) (f : Point → Point)
    (h : ∀ v, U.act v = dil (k v) (f v)) : Candidate D (U.comp T) (vs.map f) := by
  refine ⟨by rw [Frame.det_comp]; exact mul_ne_zero hu c.invert,by simp [c.seven],?_,?_⟩
  · have e := vol_transform vs U k f h
    intro z
    rw [z,zero_mul] at e
    exact mul_ne_zero (pow_ne_zero _ (by simpa using hu)) c.pos e.symm
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,hu,m,hm,he⟩ := c.track x hx
    refine ⟨u,hu,m*(k x),mul_ne_zero hm (by exact_mod_cast kn x),?_⟩
    rw [Frame.act_comp,he,Frame.act_dil,h]
    apply Prod.ext <;> simp [dil,mul_assoc]

abbrev bad (p : ℕ) (U : Frame) (v : Point) :=
  (p : ℤ) ∣ (U.act v).1 ∧ (p : ℤ) ∣ (U.act v).2
def factor (p : ℕ) (U : Frame) (v : Point) := if bad p U v then p else 1
def down (p : ℕ) (U : Frame) (v : Point) : Point :=
  if bad p U v then ((U.act v).1 / p,(U.act v).2 / p) else U.act v

theorem budget (c : Minimal D T vs) (p : ℕ) (hp : 1 < p) (U : Frame) (hu : U.det ≠ 0) :
    (vs.map (factor p U)).prod ^ 6 ≤ U.det.natAbs ^ 21 := by
  have h (v) : U.act v = dil (factor p U v) (down p U v) := by
    by_cases a : bad p U v
    · simp only [factor,down,if_pos a,Nat.cast_id,dil,Prod.mk.eta,Int.mul_ediv_cancel' a.1,Int.mul_ediv_cancel' a.2]
    · simp [factor,down,a,dil]
  have e := vol_transform vs U _ _ h
  rw [c.1.seven,show Nat.choose 7 2 = 21 by decide] at e
  have le := c.2 _ _ (c.1.transform U hu _ (by intro v; unfold factor; split <;> omega) _ h)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero c.1.pos)
  rw [← e,mul_comm]
  exact Nat.mul_le_mul_right _ le

theorem clean (c : Minimal D T vs) (p : ℕ) (hp : 1 < p) (v) (hv : v ∈ vs) :
    ¬ ((p : ℤ) ∣ v.1 ∧ (p : ℤ) ∣ v.2) := by
  intro a
  have b := budget c p hp eye (by simp)
  simp only [eye_det,Int.natAbs_one,one_pow] at b
  have d : p ∣ (vs.map (factor p eye)).prod := by
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨v,hv,if_pos (by simpa only [bad,eye_act] using a : bad p eye v)⟩
  have pos : (vs.map (factor p eye)).prod ≠ 0 := by
    simp only [ne_eq,List.prod_eq_zero_iff,List.mem_map]
    push_neg
    intro x _
    unfold factor
    split <;> omega
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero pos) d
  have e := Nat.pow_le_pow_left le 6
  have z := (Nat.pow_le_pow_iff_right hp (n:=6) (m:=0)).mp
    (by rw [pow_zero]; exact e.trans b)
  omega

def stretch (p : ℕ) : Frame := ⟨p,0,0,1⟩

theorem spread (c : Minimal D T vs) (p : ℕ) (hp : 1 < p) :
    2 * frequency p vs ≤ vs.length := by
  have eq (l : List Point) : (l.map (factor p (stretch p))).prod = p ^ frequency p l := by
    induction l with
    | nil => simp [frequency]
    | cons x l ih =>
      rw [List.map_cons,List.prod_cons,ih]
      simp only [frequency,factor,bad,stretch,Frame.act,one_mul,zero_mul,add_zero,zero_add,
        dvd_mul_right,true_and]
      split <;> ring
  have det : (stretch p).det = p := by simp [stretch,Frame.det]
  have h := budget c p hp _ (by rw [det]; omega : (stretch p).det ≠ 0)
  rw [eq,det,Int.natAbs_natCast,← pow_mul] at h
  have := (Nat.pow_le_pow_iff_right hp).mp h
  rw [c.1.seven]
  omega

def turn (p k : ℕ) : Frame := if k = p then eye else ⟨0,1,1,-(k : ℤ)⟩

theorem cover (p : ℕ) (h : p = 2 ∨ p = 3 ∨ p = 5) (v : Point) :
    ∃ k ∈ Finset.range (p+1), (p : ℤ) ∣ ((turn p k).act v).2 := by
  by_cases a : (p : ℤ) ∣ v.2
  · exact ⟨p,by simp,by simpa [turn] using a⟩
  have table : ∀ i j : Fin p, ¬ (p : ℤ) ∣ (j.val : ℤ) →
      ∃ k : Fin p, (p : ℤ) ∣ (i.val : ℤ) - k.val * (j.val : ℤ) := by
    rcases h with rfl|rfl|rfl <;> decide
  have rem (t : ℤ) : ∃ i : Fin p, (i.val : ℤ) = t % p := by
    have := Int.emod_nonneg t (show (p : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos t (show 0 < (p : ℤ) by omega)
    exact ⟨⟨(t%p).toNat,by omega⟩,by simp; omega⟩
  obtain ⟨i,hi⟩ := rem v.1
  obtain ⟨j,hj⟩ := rem v.2
  obtain ⟨k,hk⟩ := table i j (by simpa [hj,Int.dvd_iff_emod_eq_zero] using a)
  refine ⟨k.val,Finset.mem_range.mpr (by omega),?_⟩
  simp only [turn,if_neg (ne_of_lt k.isLt),Frame.act,one_mul,neg_mul,← sub_eq_add_neg]
  rw [hi,hj,Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod,Int.emod_emod,
    Int.emod_emod] at hk
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod]
  exact hk

theorem large_turn (p : ℕ) (h : p = 2 ∨ p = 3 ∨ p = 5) (l : List Point) :
    ∃ k, l.length ≤ (p+1)*frequency p (l.map (turn p k).act) := by
  let R := Finset.range (p+1)
  have total : l.length ≤ ∑ k ∈ R, frequency p (l.map (turn p k).act) := by
    induction l with
    | nil => simp
    | cons v l ih =>
      obtain ⟨k,hk,d⟩ := cover p h v
      have eq (j) : frequency p ((v::l).map (turn p j).act) =
          frequency p (l.map (turn p j).act) +
          if (p : ℤ) ∣ ((turn p j).act v).2 then 1 else 0 := by
        simp only [List.map_cons,frequency]
        split <;> simp
      simp only [eq,Finset.sum_add_distrib,List.length_cons]
      apply Nat.add_le_add ih
      have le := Finset.single_le_sum (f := fun j => if (p : ℤ) ∣ ((turn p j).act v).2 then
          (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hk
      simpa only [if_pos d] using le
  obtain ⟨k,_,mx⟩ := Finset.exists_max_image R (fun j => frequency p (l.map (turn p j).act))
    ⟨p,by simp [R]⟩
  refine ⟨k,total.trans ?_⟩
  simpa [R] using Finset.sum_le_sum mx

theorem balanced_frame (dr : Directions D) (seven : D.card = 7) (p : ℕ)
    (h : p = 2 ∨ p = 3 ∨ p = 5) :
    ∃ T vs, Candidate D T vs ∧
      (∀ v ∈ vs, ¬ ((p : ℤ) ∣ v.1 ∧ (p : ℤ) ∣ v.2)) ∧
      vs.length ≤ (p+1)*frequency p vs ∧ 2*frequency p vs ≤ vs.length := by
  obtain ⟨U,l,c⟩ := minimizer dr seven
  obtain ⟨k,le⟩ := large_turn p h l
  let R := turn p k
  have det : R.det = 1 ∨ R.det = -1 := by
    unfold R turn
    split <;> simp [eye,Frame.det]
  have step (v) : R.act v = dil ((1 : ℕ) : ℤ) (R.act v) := by simp [dil]
  have eq : volume (l.map R.act) = volume l := by
    have e := vol_transform l R (fun _ => 1) R.act step
    rcases det with d|d <;> simpa [d,List.map_const',List.prod_replicate] using e
  have m : Minimal D (R.comp U) (l.map R.act) :=
    ⟨c.1.transform R (by omega) (fun _ => 1) (by simp) _ step,
      fun V xs b => eq ▸ c.2 V xs b⟩
  exact ⟨_,_,m.1,clean m p (by omega),by simpa only [List.length_map] using le,
    spread m p (by omega)⟩

end Tomography.MomentAudit
