import ChenDifference

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

variable {r R : ℝ} {j b d X : ℕ}

def ceiling (j b : ℕ) (R : ℝ) := ((2:ℝ)^b / 2^j - 1) * atom j j R

theorem ceiling_pos (l : j < b) (a : 0 < R) : 0 < ceiling j b R := by
  have t : (2:ℝ)^j < 2^b := pow_lt_pow_right₀ (by norm_num) l
  exact mul_pos (sub_pos.mpr ((one_lt_div (by positivity)).mpr t)) (atom_lead j a)

theorem column (l : j < b) (p : 0 < r) (a : r ≤ R) (h : R ≤ 1/2) (d : ℕ) :
    2^b * atom j d (r/2) - atom j d r ≤
      if d ∈ Ico j b then ceiling j b R else 0 := by
  have t : 2^b * atom j d (r/2) - atom j d r = (2^b / 2^d - 1) * atom j d r := by
    rw [atom,atom,div_pow]
    ring
  rw [t]
  split
  next u =>
    obtain ⟨i,y⟩ := mem_Ico.mp u
    have g : 0 ≤ (2:ℝ)^b / 2^j - 1 := sub_nonneg.mpr
      ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) l.le))
    exact mul_le_mul (sub_le_sub (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) i)) le_rfl) (atom_max j d p a h) (atom_pos _ _ p.le) g
  next u =>
    by_cases y : d < j
    · rw [atom,zero_after (Nat.succ_pos d) y,zero_mul,mul_zero]
    have t : b ≤ d := by rw [mem_Ico] at u;omega
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) t))) (atom_pos _ _ p.le)

theorem raw_bound (l : j < b) (p : 0 < r) (a : r ≤ R) (h : R ≤ 1/2) (X : ℕ) :
    2^b * delta (fun t => Soft.mass t X) j (r/2) - delta (fun t => Soft.mass t X) j r ≤
      ceiling j b R * (∑ i ∈ Ico j b, countAt X i : ℕ) := by
  rw [atomic,atomic,Finset.mul_sum,←sum_sub_distrib]
  refine (sum_le_sum (fun q _ => column l p a h (degree q))).trans_eq ?_
  let P := (primes X).filter (fun q => degree q ∈ Ico j b)
  have e := sum_fiberwise_of_maps_to' (g:=degree) (s:=P) (t:=Ico j b)
    (fun _ m => (mem_filter.mp m).2) (fun _ => ceiling j b R)
  rw [←sum_filter,←e,Nat.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i v
  have g : P.filter (fun q => degree q = i) = (primes X).filter (fun q => degree q = i) := by
    ext q
    simp only [P,mem_filter]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.symm ▸ v⟩,t.2⟩⟩
  rw [g,sum_const,nsmul_eq_mul,mul_comm]
  rfl

def demand (j b : ℕ) (R ε u v : ℝ) : ℕ :=
  ⌈(2^b * (v-factorCost j*ε) - (u+factorCost j*ε)) / ceiling j b R⌉₊

theorem infer (l : j < b) (p : 0 < r) (a : r ≤ R) (h : R ≤ 1/2)
    {ε : ℝ} {f : ℝ → ℝ}
    (obs : ∀ i ≤ j+1, |f (r/2^i) - Soft.mass (r/2^i) X| ≤ ε) :
    demand j b R ε (delta f j r) (delta f j (r/2)) ≤ ∑ i ∈ Ico j b, countAt X i := by
  have u := (abs_le.mp (error f (fun z => Soft.mass z X) j r ε
    (fun i v => obs i (by omega)))).1
  have v := (abs_le.mp (error f (fun z => Soft.mass z X) j (r/2) ε
    (fun i w => by rw [div_div,←pow_succ'];exact obs (i+1) (by omega)))).2
  rw [demand,Nat.ceil_le,div_le_iff₀ (ceiling_pos l (p.trans_le a)),mul_comm _ (ceiling j b R)]
  linarith only [u, mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℝ)^b),
    raw_bound l p a h X]

#print axioms column
#print axioms raw_bound
#print axioms infer
end
end GapTwo.Chen
