module
public import Strip.SurvivorMertens
public import Strip.SurvivorBound

@[expose] public section


/-! The first omitted Rosser pairs impose a strict quantitative ceiling
on every choice of stopping levels at or below √X. The argument uses the
first loss only. No parity conjecture or assumption on primes is used. -/
namespace Strip.Survivor.Barrier
open Finset Real Filter Classical
open scoped Topology
noncomputable section

def mass := 6 * log (18/5)
def ceiling := exp (-eulerMascheroniConstant) * (8 - mass)

theorem scaled {X q : ℕ} {δ : ℝ} (x : 1 < X) (m : q ∈ band X)
    (h : K-δ ≤ W (y X q) * log (y X q)) :
    (K-δ) * (kernel (log q/log X) / q) ≤ 1/(q:ℝ) * W (y X q) * log X := by
  have b := (range x m).2
  have p : 0 < width (log q/log X) := by unfold width; linarith
  have u : 0 < (q:ℝ) := Nat.cast_pos.mpr (band_iff.mp m).2.2.pos
  have v : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have id : log (y X q) = width (log q/log X) * log X := Real.log_rpow v _
  rw [id] at h
  unfold kernel
  apply (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 1/width (log q/log X) / (q:ℝ))).trans_eq
  field_simp

theorem eventual {δ : ℝ} (d : 0 < δ) : ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ,
    (∀ t, D t ≤ (X:ℝ)^(1/2:ℝ)) →
    density X D * log X ≤ 8*(K+δ) - (K-δ)*loss X := by
  obtain ⟨M,b⟩ := eventually_atTop.mp
    (W_limit.eventually (lt_mem_nhds (show K-δ < K by linarith)))
  have a := W_limit.eventually (gt_mem_nhds (show K < K+δ by linarith))
  have l := tendsto_power (by norm_num : (0:ℝ) < 1/8)
  have g := tendsto_power (by norm_num [width] : 0 < width (3/11))
  filter_upwards [l.eventually a,l.eventually (eventually_ge_atTop 2),
    g.eventually (eventually_ge_atTop M),eventually_gt_atTop 1] with X w p m x
  intro D h
  have u : 1 < (X:ℝ) := by exact_mod_cast x
  have v : 0 < (X:ℝ) := by linarith
  have e := mul_le_mul_of_nonneg_right (first_loss x p h) (Real.log_pos u).le
  rw [sub_mul,sum_mul] at e
  refine e.trans (sub_le_sub ?_ ?_)
  · rw [Real.log_rpow v] at w
    linarith only [w]
  · rw [loss,mul_sum]
    apply sum_le_sum
    intro q mq
    exact scaled x mq (b _ (m.trans (LE x mq).1)).le

theorem asymptotic {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ, (∀ t, D t ≤ (X:ℝ)^(1/2:ℝ)) →
    density X D * log X ≤ 2*c₂*(ceiling+ε) := by
  have c := positive_c₂
  have m : 0 < mass := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  let δ := c₂ * ε / (8+mass)
  have d : 0 < δ := by unfold δ; positivity
  have id : δ * (8+mass) = c₂*ε := div_mul_cancel₀ _ (by positivity)
  have a : 8*(K+δ) - (K-δ)*mass < 2*c₂*(ceiling+ε) := by
    unfold ceiling K
    linarith only [id,mul_pos c e]
  have t : Tendsto (fun X => 8*(K+δ) - (K-δ)*loss X) atTop (𝓝 (8*(K+δ) - (K-δ)*mass)) :=
    tendsto_const_nhds.sub (loss_limit.const_mul _)
  filter_upwards [eventual d,t.eventually (gt_mem_nhds a)] with X h le
  exact fun D u => (h D u).trans le.le

/-- Subtracting the first Euler correction makes H_n - log n
increase to γ from below. The logarithmic increment is bounded by
the first three terms of the exponential series. -/
def corrected (n : ℕ) : ℝ := harmonic n - log n - 1/2/(n:ℝ)

theorem increment {n : ℕ} (p : 0 < n) : corrected n ≤ corrected (n+1) := by
  have a : 0 < (n:ℝ) := by exact_mod_cast p
  let t := 1/((n:ℝ)+1) + 1/2/(n:ℝ) - 1/2/((n:ℝ)+1)
  have eq : t = 1/2/(n:ℝ) + 1/2/((n:ℝ)+1) := by unfold t; ring
  have pt : 0 ≤ t := by rw [eq]; positivity
  have exp := Real.sum_le_exp_of_nonneg pt 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at exp
  have id : 1 + t + t^2 / 2 - ((n:ℝ)+1)/n = 1 / (8 * (n:ℝ)^2 * ((n:ℝ)+1)^2) := by
    rw [eq]
    field_simp
    ring
  have logle : log (((n:ℝ)+1)/n) ≤ t := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have z : 0 ≤ 1 / (8 * (n:ℝ)^2 * ((n:ℝ)+1)^2) := by positivity
    linarith only [exp,id,z]
  rw [Real.log_div (by positivity) a.ne'] at logle
  rw [corrected,corrected,harmonic_succ]
  push_cast
  unfold t at logle
  simp only [one_div] at logle
  linarith only [logle]

theorem euler_lower : 0.57719 < eulerMascheroniConstant := by
  have lim : Tendsto corrected atTop (𝓝 eulerMascheroniConstant) := by
    have c := Real.tendsto_harmonic_sub_log.sub
      ((tendsto_const_nhds (x:=(1:ℝ)/2)).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at c
    exact c
  have h : corrected 64 ≤ eulerMascheroniConstant := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop 64] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (increment (by omega))
  apply lt_of_lt_of_le _ h
  have six := Real.log_pow 2 6
  norm_num at six
  unfold corrected
  norm_num
  linarith only [six,Real.log_two_lt_d9]

theorem ceiling_lt : ceiling < 0.176527 := by
  have a := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 13/23)
    (by norm_num : (13:ℝ)/23 < 1) 12
  rw [show ((1:ℝ)+13/23)/(1-13/23) = 18/5 by norm_num] at a
  norm_num [Finset.sum_range_succ] at a
  have b : 8-mass ≤ 0.3143975 := by unfold mass; linarith only [a]
  have g : exp (-eulerMascheroniConstant) < 0.561475 := by
    apply (Real.exp_lt_exp.mpr (neg_lt_neg euler_lower)).trans
    rw [Real.exp_neg,←one_div,div_lt_iff₀ (Real.exp_pos _)]
    have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57719) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    linarith only [e]
  unfold ceiling
  linarith only [mul_le_mul_of_nonneg_left b (Real.exp_pos (-eulerMascheroniConstant)).le,g]

#print axioms asymptotic
#print axioms ceiling_lt
end
end Strip.Survivor.Barrier
