import RegionSupport
import PairIntegral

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

/-- Keep the price and the savings variable for later improvements. -/
theorem combine_rows {res : ℕ → ℝ} {C J k m : ℝ}
    (a : Before res) (b : After res C) (h : Marked.NewRows)
    (q : Cost k J) (mass : MassInput) (hk : 0 ≤ k)
    (room : 4*m < Marked.rest+C-(Marked.linearPrice-0.002741819)
        -(k*(3.964504662/3.26566)-J)) : LargePool m := by
  have v : k*total ≤ k*(3.964504662/3.26566) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mpr (by
      rw [mul_comm]; exact mass)) hk
  let η := (Marked.rest+C-(Marked.linearPrice-0.002741819)
        -(k*(3.964504662/3.26566)-J)-4*m)/4
  have e : 0 < η := by unfold η; linarith only [room]
  have gap : 4*m ≤ (Marked.rest+0.245969-η) - (0.245969-C+η)
        - (Marked.linearPrice-0.002741819+η) - (k*total-J+η) := by
    unfold η
    linarith only [v]
  filter_upwards [a η e,b η e,h η e,q η e] with x w p s t
  have z := mul_le_mul_of_nonneg_right gap (forecast_ge x)
  rw [sub_mul,sub_mul,sub_mul] at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← mul_assoc]
  exact z.trans (by linear_combination w+p+s+t)

theorem pool {res : ℕ → ℝ} (a : Before res) (b : After res sixSaving)
    (h : Marked.NewRows) (q : Cost K tripleSaving) (mass : MassInput) :
    LargePool 1.2881656798 := by
  apply combine_rows a b h q mass (by norm_num [K])
  rw [digits.1,digits.2]
  norm_num [Marked.rest,subtotal,K]
  linarith only [Marked.discount]

def cap (k J : ℝ) :=
  exp (-eulerMascheroniConstant)/5 * (27.4829+0.016609302) +
    k*0.195422655864/5 - 2/5 * (0.02495757+area+0.008069424+J) + 1/10^10

theorem digits_cap : cap K PairBand.saving < 3.1858547324 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg, one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  norm_num [cap,K]
  linarith only [l,area_floor,PairBand.integral_bound]

theorem upper (t : CountLimit (cap K PairBand.saving)) : CountLimit 3.1858547324 := by
  intro ε p
  filter_upwards [t ε p] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (add_le_add digits_cap.le le_rfl) (forecast_ge x))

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

theorem edge (l : LargePool 1.2881656798) (b : StripPrice 672822 1000000 K) :
    Supply 672822 1000000 0.000001481 := by
  apply excluded_transfer l b
  norm_num [K]
  linarith only [log_end]

def join {res : ℕ → ℝ} (a : Before res) (b : After res sixSaving)
    (h : Marked.NewRows) (q : Cost K tripleSaving) (mass : MassInput)
    (t : CountLimit (cap K PairBand.saving)) (s : StripPrice 3 4 K) :
    Policy :=
  let l := pool a b h q mass
  ⟨3.1858547324,1.2881656798,0.353001359,K,upper t,l,quarter l s,s⟩

theorem gain (ε : ℝ) (x y : ℕ) :
    allowance 3.1858547324 0.353001359 ε x y -
    allowance 3.1870248585 0.347475438 ε x y =
    0.005525921*forecast x + 0.0011701261*forecast y := by
  unfold allowance; ring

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

theorem test (t : CountLimit (cap K PairBand.saving)) (l : LargePool 1.2881656798)
    (s : StripPrice 3 4 K) {ε : ℝ} (pos : 0 < ε)
    (need : QuarterBudget 3.1858547324 0.353001359 ε) :
    PaperLib.Nat.TwinPrimeConjecture :=
  solve_quarter (upper t) (quarter l s) pos need

#print axioms pool
#print axioms upper
#print axioms quarter
#print axioms wei
#print axioms edge
#print axioms join
#print axioms first
#print axioms test
end
end PrimeWindows.Benchmark.Overlap
