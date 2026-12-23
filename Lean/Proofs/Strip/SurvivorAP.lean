module
public import Strip.SurvivorSpec
public import Strip.Residue
public import MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional

@[expose] public section


/-! Specialize the prefix-maximal Bombieri–Vinogradov theorem of
[subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean/tree/9d4c3a4010d42aedd9e7231bf94386019cfffccc)
to the positive shift. Averaging over the reduced residues on the actual
interval replaces the logarithmic integral by the exact prime count.
The two endpoint errors are paid against one prefix maximum. -/
namespace Strip.Survivor
open Finset Real Filter Classical
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

def ap (X d a : ℕ) := ∑ p ∈ primes X, if p % d = a then (1:ℝ) else 0

variable {X d a : ℕ} {θ : ℝ}

theorem units (d : ℕ) : (unitResidues d).card = d.totient := by
  unfold Nat.totient unitResidues
  congr 1
  ext n
  simp only [mem_filter, Nat.coprime_comm (n:=d)]

theorem average (p : 0 < d) (h : d ≤ X) :
    ∑ a ∈ unitResidues d, ap X d a = ((primes X).card:ℝ) := by
  unfold ap
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ primes X, (1:ℝ) := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨b,pr⟩ := mem_filter.mp hq
      have gt := h.trans_lt (mem_Ioc.mp b).1
      have cop : q.Coprime d :=
        pr.coprime_iff_not_dvd.mpr fun e => gt.not_ge (Nat.le_of_dvd p e)
      have m : q % d ∈ unitResidues d := by
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt q p), ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
        exact cop.symm
      rw [sum_ite_eq, if_pos m]
    _ = _ := by simp

theorem shifted (p : 0 < d) (odd : Odd d) :
    d - 2 ∈ unitResidues d ∧ classSize X d = ap X d (d - 2) := by
  rcases eq_or_lt_of_le (show 1 ≤ d from p) with one | gt
  · rw [← one]
    constructor
    · simp [unitResidues]
    · unfold classSize ap
      apply sum_congr rfl
      intro q _
      simp [Nat.mod_one]
  have t : 2 ≤ d := gt
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
    (Nat.coprime_self_sub_left t).mpr (Nat.coprime_two_left.mpr odd)⟩, ?_⟩
  apply sum_congr rfl
  intro q _
  have c : d - 2 + 2 ≡ 0 [MOD d] := by
    rw [Nat.sub_add_cancel t, Nat.modEq_zero_iff_dvd]
  have e : d ∣ q+2 ↔ q % d = d-2 := by
    have f : d ∣ q+2 ↔ q ≡ d-2 [MOD d] := by
      rw [←Nat.modEq_zero_iff_dvd]
      exact ⟨fun b => Nat.ModEq.add_right_cancel' 2 (b.trans c.symm),
        fun b => (b.add_right 2).trans c⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (show d-2 < d by omega)] at f
  simp only [e]

theorem ap_diff (h : a ∈ unitResidues d) :
    ap X d a = (primesInAP (2*X) d a:ℝ) - primesInAP X d a := by
  have lt := mem_range.mp (mem_filter.mp h).1
  unfold ap primes
  rw [sum_filter]
  have f := prefix_diff (fun q => if q.Prime ∧ q ≡ a [MOD d] then (1:ℝ) else 0)
    (show X ≤ 2*X by omega)
  rw [sum_boole, sum_boole, sum_boole] at f
  rw [← sum_boole] at f
  rw [← show (∑ q ∈ Ioc X (2*X), if q.Prime ∧ q ≡ a [MOD d] then (1:ℝ) else 0)
      = (primesInAP (2*X) d a:ℝ) - primesInAP X d a from f]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt lt, ite_and]

theorem endpoint (N : ℕ) (n : N ≤ scale X) (h : a ∈ unitResidues d) :
    |standardPrimeAPError N d a| ≤ standardPrimeAPPrefixMaxError (scale X) d := by
  apply (abs_standardPrimeAPError_le_max h).trans
  exact le_max' ((range (scale X + 1)).image (fun y => standardPrimeAPMaxError y d)) _
    (mem_image.mpr ⟨N, mem_range.mpr (by omega), rfl⟩)

theorem interval (h : a ∈ unitResidues d) :
    |ap X d a - (trueLogarithmicIntegral (2*X) - trueLogarithmicIntegral X) / d.totient|
      ≤ 2 * standardPrimeAPPrefixMaxError (scale X) d := by
  rw [ap_diff h, show (primesInAP (2*X) d a:ℝ) - primesInAP X d a -
        (trueLogarithmicIntegral (2*X) - trueLogarithmicIntegral X) / d.totient =
        standardPrimeAPError (2*X) d a - standardPrimeAPError X d a by
          unfold standardPrimeAPError
          push_cast
          ring, two_mul (standardPrimeAPPrefixMaxError (scale X) d)]
  exact (abs_sub _ _).trans (add_le_add (endpoint (X:=X) (2*X) (by unfold scale; omega) h)
    (endpoint (X:=X) X (by unfold scale; omega) h))

theorem centered (p : 0 < d) (h : d ≤ X) (odd : Odd d) :
    |remainder X d| ≤ 4 * standardPrimeAPPrefixMaxError (scale X) d := by
  obtain ⟨unit,eq⟩ := shifted (X:=X) p odd
  have pos : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr p)
  have ident : ∑ a ∈ unitResidues d, (ap X d (d-2) - ap X d a) =
      d.totient * remainder X d := by
    rw [sum_sub_distrib, average p h, sum_const, nsmul_eq_mul, units,
      remainder, mean, eq, mul_sub, mul_inv_cancel_left₀ pos.ne']
  rw [← mul_le_mul_iff_right₀ pos, ← abs_of_pos pos, ← abs_mul, ← ident,
    abs_of_pos pos]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ unitResidues d, 4 * standardPrimeAPPrefixMaxError (scale X) d := by
      apply sum_le_sum
      intro a ha
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (interval (X:=X) unit)).1,
        (abs_le.mp (interval (X:=X) unit)).2,(abs_le.mp (interval (X:=X) ha)).1,
        (abs_le.mp (interval (X:=X) ha)).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, units]

theorem low_range (B : ℝ) (p : 0 ≤ θ) (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop, low X θ ⊆ Icc 1 (panModulusCutoff (scale X) B) := by
  filter_upwards [scale_limit.eventually (eventually_log_rpow_le_rpow B (1/2-θ)
    (by linarith)), eventually_gt_atTop 1] with X h x
  have v : 1 < (scale X:ℝ) := by exact_mod_cast (show 1 < scale X by unfold scale; omega)
  have u : (X:ℝ) ≤ scale X := by exact_mod_cast (show X ≤ scale X by unfold scale; omega)
  have s : 0 < (scale X:ℝ) := by linarith
  have l := Real.log_pos v
  intro d hd
  obtain ⟨mem,_,bound⟩ := mem_filter.mp hd
  refine mem_Icc.mpr ⟨(mem_Icc.mp mem).1, Nat.le_floor ?_⟩
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul (bound.trans (Real.rpow_le_rpow (by positivity) u p)) h
    (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add s, add_sub_cancel]

theorem prefix_bound {B : ℝ}
    (incl : low X θ ⊆ Icc 1 (panModulusCutoff (scale X) B)) :
    smallError X θ ≤ 4 * ∑ d ∈ Icc 1 (panModulusCutoff (scale X) B),
      standardPrimeAPPrefixMaxError (scale X) d := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl
    (fun d _ _ => mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ d)))
  apply sum_le_sum
  intro d hd
  obtain ⟨mem,odd,_⟩ := mem_filter.mp hd
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  exact centered lo hi odd

/-- For any fixed power below one half, the absolute error on every odd
modulus together is negligible, even with arbitrary fixed logarithmic
losses. The center is the actual cardinality of the prime band divided by φ. -/
theorem distribution (p : 0 ≤ θ) (q : θ < 1/2) (k : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (log (X:ℝ))^k * smallError X θ ≤ ε * forecast X := by
  obtain ⟨B,_,C,c,bv⟩ :=
    AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.standardBombieriVinogradov
      ((k+3:ℕ):ℝ) (by positivity)
  filter_upwards [scale_limit.eventually bv, low_range B p q, eventually_gt_atTop 1,
    Strip.absorb e (by positivity : 0 < 2*C)] with X dist incl x pay
  have xs : X ≤ scale X := by unfold scale; omega
  have l : 1 < (X:ℝ) := by exact_mod_cast x
  have u : (X:ℝ) ≤ scale X := by exact_mod_cast xs
  have lx := Real.log_pos l
  have ls := Real.log_pos (l.trans_le u)
  have d := (prefix_bound incl).trans
    (mul_le_mul_of_nonneg_left (dist (by omega)) (by norm_num))
  have nn : 0 ≤ smallError X θ := sum_nonneg (fun _ _ => abs_nonneg _)
  have le := pow_le_pow_left₀ lx.le (Real.log_le_log (by linarith) u) k
  refine (mul_le_mul le d nn (by positivity)).trans (le_trans (le_of_eq ?_) pay)
  rw [Real.rpow_natCast, pow_add,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

#print axioms centered
#print axioms distribution
end
end Strip.Survivor
