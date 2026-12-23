module
public import RegionSupport
public import PairIntegral

@[expose] public section


/-! Endpoints from the decreased six-prime charge, the triple
estimate and the extended pair rectangle. The analytic statements
are explicit premises. Each estimate has its own vanishing error. -/
namespace PrimeWindows.Benchmark.Overlap
open Real SieveDigits PrimeWindows.Triple Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The signed rows before S16, the triple charge and the two
single-prime rows. The scalar function is the residual count after
dropping the selected marks. -/
def Before (residual : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    (Marked.rest+0.245969-η)*forecast x ≤
      4*chenCount x + charges x + Marked.singles x + residual x

def After (residual : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    residual x ≤ (0.245969-C+η)*forecast x



def cap (k J : ℝ) :=
  exp (-eulerMascheroniConstant)/5 * (27.4829+0.016609302) +
    k*0.195422655864/5 - 2/5 * (0.02495757+area+0.008069424+J) + 1/10^10



theorem quarter (l : LargePool 1.2881656798) (s : StripPrice 3 4 K) :
    SmallPool 0.353001359 :=
  PairBand.pool_bound l s (by norm_num [K]; linarith only [ratio34])

theorem wei (l : LargePool 1.2881656798) (b : StripPrice 3372 5000 K) :
    Supply 3372 5000 0.007616538 := by
  apply excluded_transfer l b
  norm_num [K]
  linarith only [Marked.log_loose]

set_option maxHeartbeats 2000000 in
theorem log_end : log (1000000/672822) < 0.396274471691 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 15)
  norm_num [Finset.sum_range_succ,Nat.factorial]




set_option exponentiation.threshold 8192 in
theorem first {y : ℕ} (big : 2^4096 ≤ y) :
    (∀ m, 1 ≤ m → m < 10 → balanceAt 3.1858547324 0.353001359 y m ≤ 0) ∧
    0.33726*forecast y < balanceAt 3.1858547324 0.353001359 y 10 := by
  have b := lt_of_lt_of_le (by decide +kernel : 1 < (2:ℕ)^4096) big
  constructor
  · intro m p h
    apply short_scale b p (by norm_num)
    have u : (m:ℝ) ≤ 9 := by exact_mod_cast show m ≤ 9 by omega
    linarith only [u]
  · have u := rate16 big (by decide : 1 ≤ 10) (by decide)
    norm_num at u
    unfold balanceAt allowance
    linarith only [u,forecast_gt b]


#print axioms quarter
#print axioms wei
#print axioms first
end
end PrimeWindows.Benchmark.Overlap
