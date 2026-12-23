module
public import Strip.Region
public import MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergDenominatorAsymptotic

@[expose] public section


/-! The power of two is an auxiliary sieve parameter. It never changes
the interval (X,2X] or the shift 2. Its only prime divisor is 2, so the
Liu singular series agrees exactly with the product in Strip.Spec. -/
namespace Strip
open MathlibNt.SieveTheory.LiuWeight MathlibNt.SieveTheory.SingularSeries
open Real Filter Finset
noncomputable section

def aux (X : ℕ) := 2 ^ (Nat.log 2 X + 1)
def radius (X : ℕ) (δ : ℝ) := paperQSourceCutoff (aux X) δ
def moduli (X : ℕ) (δ : ℝ) := liuPaperQModulus (aux X) δ
def carrier (X : ℕ) (δ : ℝ) := liuSelbergLambdaSourceCarrier (aux X) δ
def coeff (X : ℕ) (δ : ℝ) := liuSelbergOptimalLambda (aux X) δ
def factor (X : ℕ) (δ : ℝ) := liuSelbergCoefficientFactor (aux X) δ (coeff X δ)
def limitQ (X : ℕ) (δ : ℝ) := radius X δ ^ 2

theorem next (X : ℕ) : X < aux X := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
theorem twice {X : ℕ} (h : 1 ≤ X) : aux X ≤ 2*X := by
  unfold aux
  rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.pow_log_le_self _ (by omega)
theorem even_aux (X : ℕ) : Even (aux X) := Nat.even_pow.mpr ⟨by decide,by omega⟩

theorem same_constant : liuUniversalProduct = c₂ := by
  apply tprod_congr
  intro p
  unfold liuBaseDeviation
  split <;> simp [*,sub_eq_add_neg,neg_div]

theorem positive_c₂ : 0 < c₂ := same_constant ▸ liuUniversalProduct_pos

theorem normalization (X : ℕ) : liuSingularSeries (aux X) = c₂ := by
  have e : ((aux X).primeFactors.filter fun p => 2 < p) = ∅ := by
    ext p
    simp only [aux,Nat.primeFactors_pow 2 (Nat.succ_ne_zero _),
      Nat.prime_two.primeFactors,mem_filter,mem_singleton,notMem_empty,iff_false]
    omega
  rw [liuSingularSeries,liuCorrection,e,prod_empty,one_mul,same_constant]

variable {δ τ : ℝ} {X : ℕ}

theorem aux_limit : Tendsto aux atTop atTop :=
  tendsto_atTop_mono (fun x => (next x).le) tendsto_id

theorem radius_one (X : ℕ) (hd : δ < 1/2) : 1 ≤ radius X δ := by
  have x := next X
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ aux X by omega)) (by linarith)

theorem mem_carrier {d : ℕ} :
    d ∈ carrier X δ ↔ d ∣ moduli X δ ∧ d ≤ radius X δ :=
  mem_liuSelbergLambdaSourceCarrier

theorem contains_one (X : ℕ) (hd : δ < 1/2) : 1 ∈ carrier X δ :=
  mem_carrier.mpr ⟨one_dvd _,radius_one X hd⟩

theorem coeff_one (X : ℕ) (hd : δ < 1/2) : coeff X δ 1 = 1 :=
  liuSelbergOptimalLambda_one (even_aux X) (radius_one X hd)

theorem coeff_abs (X d : ℕ) (hd : δ < 1/2) : |coeff X δ d| ≤ 1 :=
  abs_liuSelbergOptimalLambda_le_one (even_aux X) (radius_one X hd)

theorem sharp (hτ : 0 < τ) (hd : δ < 1/2)
    (room : δ < τ/(2*(8+τ))) : ∀ᶠ X : ℕ in atTop,
    factor X δ ≤ (8+τ)*c₂ / log (X:ℝ) := by
  have h := liuSelbergDenominatorLowerBound_of_lt_margin hτ room
  filter_upwards [aux_limit.eventually h,eventually_gt_atTop 1] with X w hx
  have ha := next X
  have pl : (1:ℝ) < X := by exact_mod_cast hx
  have px : (0:ℝ) < X := by linarith
  have le : (X:ℝ) ≤ aux X := by exact_mod_cast ha.le
  have h2 : 2 ≤ aux X := by omega
  have hr := radius_one X hd
  have n := one_div_liuSelbergDenominator_le (by linarith : 0 < 8+τ)
    h2 (even_aux X) hr (w h2 (even_aux X) hr)
  rw [normalization] at n
  have cp := positive_c₂
  unfold factor coeff
  rw [liuSelbergCoefficientFactor_optimalLambda (even_aux X) hr]
  exact n.trans (div_le_div₀ (by positivity) le_rfl (Real.log_pos pl)
    (Real.log_le_log px le))

#print axioms normalization
#print axioms sharp
end
end Strip
