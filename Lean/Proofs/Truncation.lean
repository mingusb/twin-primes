module
public import TableScores

@[expose] public section


/-! Re-optimize the two Cauchy parameters in Lemma 3.843 and the
coefficient z of Theorem 3.836, keeping the three bounds of Lemma
3.849. No floating point operation enters the proof. -/
namespace PrimeWindows.Gap.Recompute
open Real Finset
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

def t0 : ℝ := 2874*0.2866/3477
def t1 : ℝ := 3184*0.2866/3477
def cauchy (s c : ℝ) := (s+34*c) * log (1+(s-t0)/c)

theorem log_upper :
    log (1+(0.2628609-t0)/0.010008) ≤ 1.279373046 ∧
    log (1+(0.2866-t0)/0.005308) ≤ 2.338330958 := by
  unfold t0
  constructor
  · apply le_of_lt
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 17)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply le_of_lt
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
    norm_num [Finset.sum_range_succ,Nat.factorial]

def inner := cauchy 0.2628609 0.010008 * 0.171572
def outer := cauchy 0.2866 0.005308 * 0.242983
def late := 34*(0.2628609-t1)*0.00038235
def z : ℝ := 44.156
def truncated (a b c : ℝ) :=
  0.000000417*b + (1+z)*(√(0.000000417*a)+√(0.000064498*c))^2 + (0.00047232*b)/z

theorem auxiliary :
    inner ≤ 0.1323904413 ∧ outer ≤ 0.2653784801 ∧ late ≤ 0.000005357549 := by
  unfold inner outer late cauchy
  refine ⟨?_,?_,by norm_num [t1]⟩
  · linarith only [log_upper.1]
  · linarith only [log_upper.2]

theorem trunc {a b c : ℝ} (ha : a ≤ inner) (hb : b ≤ outer) (hc : c ≤ late) :
    truncated a b c ≤ 0.000005852295 := by
  have r : √(0.000000417*a) ≤ 0.000234961304 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [ha,auxiliary.1]⟩
  have s : √(0.000064498*c) ≤ 0.000018589008 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hc,auxiliary.2.2]⟩
  have w := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (add_le_add r s) 2
  unfold truncated z
  rw [show (0.00047232*b)/44.156 = (0.00047232*b)*250/11039 by ring]
  linarith only [hb,auxiliary.2.1,w]

theorem direct :
    truncated inner outer late ≤ 0.000005852295 ∧
    0.000005852295 + 0.000000021705 ≤ (0.000005874:ℝ) :=
  ⟨trunc le_rfl le_rfl le_rfl,by norm_num⟩

#print axioms direct
end
end PrimeWindows.Gap.Recompute
