module
public import Strip.SurvivorFirstLoss
public import Strip.Scale

@[expose] public section


/-! Normalize the Euler product and the largest-prime sum at their real
endpoints. The Mertens theorems and the truncated singular-series
convergence are from the pinned goldbach-lean library. -/
namespace Strip.Survivor.Barrier
open Finset Real Filter Classical
open MathlibNt.SieveTheory.MertensTheorem MathlibNt.SieveTheory.SingularSeries
open scoped Topology
noncomputable section

def K := 2 * c₂ * exp (-eulerMascheroniConstant)

theorem prime_limit :
    Tendsto (fun n : ℕ => primeProduct n * log n) atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨C,b⟩ := mertens_product_formula
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    ((tendsto_const_nhds (x:=C)).div_atTop l)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p := Real.log_pos (by exact_mod_cast (show 1 < n from hn) : 1 < (n:ℝ))
  have a := mul_le_mul_of_nonneg_right (b n hn) p.le
  rw [Real.dist_eq]
  rw [←abs_of_pos p,←abs_mul,abs_of_pos p,sub_mul,div_mul_cancel₀ _ p.ne'] at a
  exact a.trans_eq (by field_simp)

theorem W_eq (n : ℕ) (hn : 2 ≤ n) :
    W n = primeProduct n * (2 * liuSingularSeriesTruncated 2 n) := by
  have eq : head (n:ℝ) = (Finset.range (n+1)).filter (fun p => p.Prime ∧ ¬p ∣ 2) := by
    ext p
    rw [head, Nat.floor_natCast, mem_filter, mem_Icc, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨a,b⟩,pr⟩
      exact ⟨by omega,pr,fun d => (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) d)⟩
    · rintro ⟨a,pr,d⟩
      have p2 := pr.two_le
      have ne : p ≠ 2 := fun h => d (h ▸ dvd_refl _)
      exact ⟨⟨by omega,by omega⟩,pr⟩
  have id := sieveProduct_identity 2 (n+1) (by omega) (by decide)
  rw [Nat.add_sub_cancel,singularSeriesTruncated_eq_two_mul_liuSingularSeriesTruncated
    2 n (by decide) hn] at id
  rw [W,V,eq,←id,goldbachSieveProduct]
  simp only [g,one_div]

theorem W_nat : Tendsto (fun n : ℕ => W n * log n) atTop (𝓝 K) := by
  have e := normalization 1
  rw [show aux 1 = 2 by decide] at e
  have s := tendsto_liuSingularSeriesTruncated 2 (by decide)
  rw [e] at s
  apply ((s.const_mul 2).mul prime_limit).congr'
  filter_upwards [eventually_ge_atTop 2] with n h
  rw [W_eq n h]
  ring

theorem W_limit : Tendsto (fun z : ℝ => W z * log z) atTop (𝓝 K) := by
  have a := (tendsto_nat_floor_div_atTop (R:=ℝ)).log one_ne_zero
  have b := (a.div_atTop Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at b
  have u := (W_nat.comp (tendsto_nat_floor_atTop (α:=ℝ))).div b one_ne_zero
  rw [div_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually (eventually_gt_atTop 1)] with z h p
  have z0 : 0 < z := by linarith
  have l := Real.log_pos (by linarith : 1 < z)
  have m : 1 < (⌊z⌋₊:ℝ) := by exact_mod_cast p
  have n := Real.log_pos m
  have id : W (⌊z⌋₊:ℝ) = W z := by simp [W,head]
  dsimp only [Pi.div_apply,Function.comp_apply]
  rw [id, Real.log_div (by linarith) z0.ne',sub_div,div_self l.ne',sub_add_cancel]
  field_simp

def kernel (t : ℝ) := 1 / width t
def loss (X : ℕ) := ∑ q ∈ band X, kernel (log q/log X) / q

theorem integral :
    (∫ t in (1:ℝ)/8..3/11, kernel t / t) = 6*log (18/5) := by
  let f (t : ℝ) := 6 * (log t - log (1/2-t))
  have h (t : ℝ) (ht : t ∈ Set.uIcc ((1:ℝ)/8) (3/11)) : 0 < t ∧ 0 < 1/2-t := by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have d (t : ℝ) (ht : t ∈ Set.uIcc ((1:ℝ)/8) (3/11)) :
      HasDerivAt f (kernel t / t) t := by
    obtain ⟨p,q⟩ := h t ht
    have a := ((hasDerivAt_id' t).const_sub (1/2)).log q.ne'
    have eq : kernel t / t = 6*(1/t - -1/(1/2-t)) := by
      unfold kernel width
      generalize hs : (1:ℝ)/2-t = u at *
      field_simp
      linarith only [hs]
    rw [eq]
    exact (((hasDerivAt_id' t).log p.ne').sub a).const_mul 6
  have ct : ContinuousOn (fun t => kernel t/t) (Set.uIcc ((1:ℝ)/8) (3/11)) := by
    intro t ht
    obtain ⟨p,q⟩ := h t ht
    apply ContinuousAt.continuousWithinAt
    unfold kernel width
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ct.intervalIntegrable]
  unfold f
  rw [←Real.log_div (by norm_num) (by norm_num),←Real.log_div (by norm_num) (by norm_num),
    ←mul_sub,←Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem loss_limit : Tendsto loss atTop (𝓝 (6*log (18/5))) := by
  have ct : ContinuousOn kernel (Set.Icc (1/8:ℝ) (3/11)) := by
    intro t ht
    have p : 0 < 1/2-t := by linarith [ht.2]
    apply ContinuousAt.continuousWithinAt
    unfold kernel width
    fun_prop (disch := positivity)
  rw [←integral]
  exact tendsto_weightedPrimeReciprocalLogSum (by norm_num) (by norm_num) ct

#print axioms W_limit
#print axioms loss_limit
end
end Strip.Survivor.Barrier
