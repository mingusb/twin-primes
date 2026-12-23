module
public import RootSample

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Elementary substitutes for the prime-product estimates. We use only
the product of distinct prime divisors, harmonic sums, and positivity. -/
open Real
def num (P : Finset ℕ) := ∏ p ∈ P, p

theorem individual (x n : ℕ) (h : n ∈ range x) :
    (∑ p ∈ x.primesLE, if p ∣ n+1 then log p else 0) ≤ log x := by
  have sn : 0 < n+1 := Nat.succ_pos _
  have c : x.primesLE.filter (fun p => p ∣ n+1) = (n+1).primeFactors := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    exact ⟨fun t => ⟨t.1.2,t.2,sn.ne'⟩,fun t =>
      ⟨⟨(Nat.le_of_dvd sn t.2.1).trans (mem_range.mp h),t.1⟩,t.2.1⟩⟩
  have pos (p : ℕ) (m : p ∈ (n+1).primeFactors) :=
    (Nat.prime_of_mem_primeFactors m).pos
  rw [← sum_filter,c,← Real.log_prod (fun p m => by exact_mod_cast (pos p m).ne'),← Nat.cast_prod]
  apply Real.log_le_log
  · exact Nat.cast_pos.mpr (prod_pos pos)
  · exact_mod_cast (Nat.le_of_dvd sn (Nat.prod_primeFactors_dvd (n+1))).trans (mem_range.mp h)

theorem logweight {x : ℕ} (xh : 0 < x) :
    (∑ p ∈ x.primesLE, log p / (p:ℝ)) ≤ 2*log x := by
  have a : (∑ p ∈ x.primesLE, (↑(x/p):ℝ)*log p) ≤ (x:ℝ)*log x := by
    have t := sum_le_sum (individual x)
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at t
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples] using t
  have xp : (0:ℝ)<x := by positivity
  apply le_of_mul_le_mul_left _ xp
  rw [mul_sum]
  refine le_trans (b:=(2:ℝ)*(∑ p ∈ x.primesLE, (↑(x/p):ℝ)*log p)) ?_ (by linarith)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨l,pri⟩ := Nat.mem_primesLE.mp hp
  have pp : (0:ℝ) < p := by exact_mod_cast pri.pos
  have u := Nat.div_pos l pri.pos
  have ll : x ≤ p*(2*(x/p)) :=
    (Nat.lt_mul_div_succ x pri.pos).le.trans (Nat.mul_le_mul_left _ (by omega))
  have lo : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast pri.pos)
  have k : (x:ℝ) ≤ p*(2*(↑(x/p):ℝ)) := by exact_mod_cast ll
  rw [← mul_div_assoc,div_le_iff₀ pp]
  exact (mul_le_mul_of_nonneg_right k lo).trans_eq (by ring)

theorem harmonic_rough {m : ℕ} (h : 1 ≤ m) :
    ∑ n ∈ Icc 1 m, (1:ℝ)/n ≤ 1+log m := by
  induction m, h using Nat.le_induction with
  | base => norm_num
  | succ m h ih =>
    have p : (0:ℝ)<m := by positivity
    have q := Real.one_sub_inv_le_log_of_pos (show 0 < ((m:ℝ)+1)/m by positivity)
    rw [Real.log_div (by positivity) p.ne',inv_div] at q
    have j : (1:ℝ)-m/(m+1:ℝ)=1/(m+1:ℝ) := by field_simp; ring
    rw [j] at q
    have s : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext u
      simp only [mem_Icc,mem_insert]
      omega
    rw [s,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    linarith only [q,ih]
#print axioms logweight

end
end PrimeWindows.Gap.RootBasis
