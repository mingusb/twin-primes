module
public import ChenLowerFactor

@[expose] public section


namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

def D (X : ℕ) := height (Y X) 0.499975
def neg (X : ℕ) := lowerRosserWeight (modulus (base X)) (D X)

theorem lower_rosser : ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
    sieveProductPrimeFactors (model Q (good X 0.1)) * lowerFactor X B ≤
      (model Q (good X 0.1)).mainSum (neg X) := by
  obtain ⟨C,c,k⟩ := dimension
  obtain ⟨A,_,h⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  refine ⟨A * exp (√C),?_⟩
  have p : (0:ℝ) < 0.499975 := by norm_num
  have m := (height_log p).comp y_top
  filter_upwards [((height_limit p).comp y_top).eventually (eventually_ge_atTop 2),
    lower_ratio.eventually (lt_mem_nhds (by norm_num : (2:ℝ) < 0.499975/0.1)),
    lower_ratio.eventually (gt_mem_nhds (by norm_num : (0.499975:ℝ)/0.1 < 5)),
    m.eventually (eventually_ge_atTop ((5:ℝ)^13)),
    m.eventually (eventually_ge_atTop (exp 1))] with X d l r g j
  intro Q
  have z := ep X 0.1
  have pr (q : ℕ) (mq : q ∈ (model Q (good X 0.1)).prodPrimes.primeFactors) :
      (q:ℝ) < edge X 0.1 + 1 := by
    rw [active,cutoff,Barrier.head_iff z.le] at mq
    linarith [mq.2.1]
  exact h (model Q (good X 0.1)) C c (k Q _) (D X) (edge X 0.1+1) d
    (by linarith) pr l.le ((pow_le_pow_left₀ (by linarith) r.le 13).trans g) j

theorem initial : ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 0 < Q → Odd Q → small Q X →
    basePrice * forecast X * price Q ≤ ((rows X Q (base X)).card:ℝ) + bill X Q := by
  obtain ⟨B,b⟩ := lower_rosser
  filter_upwards [b,lower_main B,support,eventually_ge_atTop 1] with X e r s x
  intro Q u o v
  have h := good X 0.1
  have i := inside (by norm_num : (0.00002:ℝ) ≤ 0.1) x o v
  have j : 0 ≤ price Q := (by positivity : (0:ℝ) ≤ 1 / Q).trans (price_ge (h.sub i) u)
  have c (d : ℕ) (m : d < D X) : (d:ℝ) ≤ level X :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ m)).trans (Nat.floor_le (ep X _).le)
  have n := local_error h u o x (D:=D X)
    (fun d m => (mul_le_mul_of_nonneg_left (c d m) (Nat.cast_nonneg _)).trans (s Q v))
    (lowerRosserWeight_hasLowerLevelSupport _ _) (abs_lowerRosserWeight_le_one _ _)
  have w (p : ℕ) (m : p ∈ base X) : p < D X := by
    have g := ((Barrier.head_iff (ep X 0.1).le).mp m).2.1.trans
      (Real.rpow_le_rpow_of_exponent_le (yp X).le (by norm_num : (0.1:ℝ) ≤ 0.499975))
    exact Nat.lt_succ_of_le (Nat.le_floor g)
  have f := lower X u h w
  rw [expansion h] at f
  change (model Q h).mainSum (neg X) * (primes X).card / Q.totient +
    noise X Q (base X) (neg X) ≤ _ at f
  have a := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (e Q) (Nat.cast_nonneg (α:=ℝ) (primes X).card))
    (Nat.cast_nonneg (α:=ℝ) Q.totient)
  have y : sieveProductPrimeFactors (model Q h) * lowerFactor X B *
      (primes X).card / Q.totient = mass X 0.1 * lowerFactor X B * price Q := by
    rw [show ∀ t b c d : ℝ, t*b*c/d = t/d*c*b by intros;ring,euler h u i]
    unfold mass Barrier.W
    unfold cutoff
    ring
  change |noise X Q (base X) (neg X)| ≤ _ at n
  refine ((mul_le_mul_of_nonneg_right r j).trans (y.ge.trans a)).trans ?_
  apply sub_le_iff_le_add.mp
  rw [sub_eq_add_neg]
  exact (add_le_add le_rfl (abs_le.mp n).1).trans f


end
end GapTwo.Chen
