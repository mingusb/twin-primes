import OrderSavings

/-! Pomerance's upper bound for the counting function of base-2
pseudoprimes with an explicit cutoff and a secondary term.
All logarithms here are natural, and the cutoff is theoretical. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open SieveKit ShiftTransfer SieveFusion Filter

def third (x : ℝ) := log (log (log x))

/-- The leading saving in Pomerance (1981), Theorem 2. -/
def benchmark (x : ℝ) := x ^ (1-third x/(2*log (log x)))

/-- A lower-order correction obtained with the same prime splitting. -/
def saving (v : ℝ) := max (v+1/2) (v+log v-25/2)

def Large (x : ℝ) := 3 ≤ x ∧ 4096 ≤ third x

theorem triple {x : ℝ} (h : Large x) :
    1 < x ∧ 1 < log x ∧ 1 < log (log x) := by
  obtain ⟨hx,ht⟩ := h
  have b : 1 < log x := (lt_log_iff_exp_lt (by linarith)).mpr (exp_one_lt_three.trans_le hx)
  exact ⟨by linarith,b,(log_pos_iff (log_pos b).le).mp
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4096) ht)⟩

theorem high_second {x : ℝ} (h : Large x) : 4096 ≤ log (log x) := by
  have p := (triple h).2.2
  have e := log_le_sub_one_of_pos (show 0 < log (log x) by linarith)
  have y : 4096 ≤ log (log (log x)) := h.2
  linarith

theorem le_range {x : ℝ} (h : Large x) : x ≤ bitRange x := by
  obtain ⟨px,lx,_⟩ := triple h
  have w := width (high_second h)
  rw [exp_log (by linarith : 0 < log x)] at w
  exact (exp_log (by linarith : 0 < x)).symm.le.trans (exp_le_exp.mpr w)

theorem gain {v : ℝ} (h : 4096 ≤ v) :
    ∃ q, Budget (exp v) q ∧ saving v = exp v*q-1/2 := by
  rcases le_total (log v) 13 with a|a
  · refine ⟨_,standard h,?_⟩
    rw [saving,max_eq_left (by linarith),mul_div_cancel₀ _ (exp_pos _).ne']
    ring
  · refine ⟨_,refined h (by linarith),?_⟩
    rw [saving,max_eq_right (by linarith),mul_div_cancel₀ _ (exp_pos _).ne']
    ring

theorem sharper {N : ℕ} (high : Large N) :
    ceiling N (saving (third N)) < benchmark N := by
  obtain ⟨a,_,b⟩ := triple high
  apply rpow_lt_rpow_of_exponent_lt a
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_right (lt_of_lt_of_le
    (by linarith : third N < third N + 1/2) (le_max_left _ _)) (by linarith)

theorem uniform_base {A N : ℕ} (ha : 1 < A) (an : (A:ℝ) ≤ bitRange N) (high : Large N) :
    50*((rejects A N).card:ℝ) < ceiling N (saving (third N)) := by
  obtain ⟨a,b,c⟩ := triple high
  obtain ⟨q,k,e⟩ := gain high.2
  rw [e]
  apply savings ha an k
  unfold third
  rw [exp_log (by linarith : 0 < log (log N)),exp_log (by linarith : 0 < log N),
    exp_log (by linarith : 0 < (N:ℝ))]

theorem screens {A N : ℕ} {s : Screen}
    (go : ∀ n, 3 < n → s.keep n = true → A^n ≡ A [MOD n]) :
    errs s N ⊆ rejects A N := by
  intro n hn
  obtain ⟨w,k,b⟩ := mem_filter.mp hn
  obtain ⟨l,r⟩ := mem_Ioc.mp w
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,r⟩,b,go n l k⟩

theorem fixed_base {s : Screen} (test : usesTwo s)
    {N : ℕ} (high : Large N) :
    50*((errs s N).card:ℝ) < ceiling N (saving (third N)) := by
  have enough : (↑(2:ℕ):ℝ) ≤ bitRange N :=
    le_trans (by norm_num : (↑(2:ℕ):ℝ) ≤ 3) (high.1.trans (le_range high))
  apply lt_of_le_of_lt _ (uniform_base (by decide : 1 < 2) enough high)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card
  apply screens
  intro n big t
  have e := (test n big t).mul_right 2
  simpa only [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n),one_mul] using e

/-- The published single-base estimate for natural cutoffs. -/
theorem pomerance {N : ℕ} (high : Large N) :
    ((errs (fermat 2) N).card:ℝ) < benchmark N := by
  apply lt_trans _ (sharper high)
  exact (show ((errs (fermat 2) N).card:ℝ) ≤ 50*((errs (fermat 2) N).card:ℝ)
    by linarith [Nat.cast_nonneg (α:=ℝ) (errs (fermat 2) N).card]).trans_lt
      (fixed_base just_two high)

/-- No comparison hypotheses or analytic estimates occur in the eventual result. -/
theorem at_infinity :
    ∀ᶠ N : ℕ in atTop, ((errs (fermat 2) N).card:ℝ) < benchmark N := by
  have tend : Tendsto (fun N : ℕ => third N) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [tend.eventually (eventually_ge_atTop 4096),eventually_ge_atTop 3] with N h g
  exact pomerance ⟨by exact_mod_cast g,h⟩

#print axioms uniform_base
#print axioms fixed_base
#print axioms at_infinity

end
end SingleBase.Pom
