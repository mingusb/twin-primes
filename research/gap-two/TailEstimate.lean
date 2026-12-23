import TailFinite

namespace GapTwo.Tail
open Strip Strip.Survivor Finset Classical Filter Real
open scoped Topology
noncomputable section

variable {P S : Finset ℕ} {X : ℕ}

theorem factors (h : Good P) : (modulus P).primeFactors = P :=
  Nat.primeFactors_prod (fun q m => (h q m).2)

theorem positive (h : Good P) : 0 < modulus P :=
  prod_pos (fun q m => (h q m).2.pos)

theorem odd_number (h : Good P) : Odd (modulus P) := by
  apply Nat.coprime_two_left.mp
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro dv
  have a : 2 ∈ (modulus P).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,(positive h).ne'⟩
  rw [factors h] at a
  exact (by decide : ¬3 ≤ (2:ℕ)) (h _ a).1

theorem distinct (h : Good P) : Set.InjOn modulus ↑P.powerset := by
  intro s i t j k
  exact (factors (h.sub (mem_powerset.mp i))).symm.trans
    ((congrArg Nat.primeFactors k).trans (factors (h.sub (mem_powerset.mp j))))

theorem visible (h : Good P) :
    ∀ᶠ X : ℕ in atTop, P.powerset.image modulus ⊆ low X (1/4) := by
  filter_upwards [(tendsto_power (by norm_num : (0:ℝ) < 1/4)).eventually
    (eventually_ge_atTop ((modulus P):ℝ)),eventually_ge_atTop (modulus P)] with X a b
  intro d m
  obtain ⟨s,i,rfl⟩ := mem_image.mp m
  have j := mem_powerset.mp i
  have v : modulus s ≤ modulus P :=
    Nat.le_of_dvd (positive h) (prod_dvd_prod_of_subset s P id j)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨positive (h.sub j),v.trans b⟩,
    odd_number (h.sub j),(Nat.cast_le.mpr v).trans a⟩

theorem absolute_cost (h : Good P) (v : P.powerset.image modulus ⊆ low X (1/4)) :
    |∑ S ∈ P.powerset, coeff S * remainder X (modulus S)| ≤ smallError X (1/4) := by
  have t : (∑ d ∈ P.powerset.image modulus, |remainder X d|) ≤ smallError X (1/4) :=
    sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => abs_nonneg _)
  rw [sum_image (distinct h)] at t
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ t)
  apply sum_le_sum
  intro s _
  rw [abs_mul,coeff,abs_pow,abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (by norm_num))

theorem bound (h : Good P) (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((few X k).card:ℝ) * (1/2:ℝ)^k ≤ scaleDown P * (primes X).card + forecast X := by
  filter_upwards [visible h,Survivor.distribution (θ:=1/4) (by norm_num) (by norm_num) 0
    (by norm_num : (0:ℝ) < 1)] with X v u
  rw [pow_zero,one_mul,one_mul] at u
  apply (discount_lower h X k).trans
  rw [identity h]
  exact add_le_add le_rfl ((le_abs_self _).trans ((absolute_cost h v).trans u))

theorem cube (h : Good P) : scaleDown P ^ 3 ≤ Barrier.V P := by
  rw [scaleDown,←prod_pow,Barrier.V]
  refine prod_le_prod (fun q m => ?_) (fun q m => ?_)
  · exact pow_nonneg (by linarith only [(Barrier.g_pos (h q m).1).2.1]) _
  · have u : (3:ℝ) ≤ q := by exact_mod_cast (h q m).1
    have t : Barrier.g q ≤ 1/2 := by
      rw [Barrier.g,←one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have p := (Barrier.g_pos (h q m).1).1
    nlinarith only [p,mul_le_mul_of_nonneg_left t p,pow_nonneg p 3]

theorem choose {η : ℝ} (e : 0 < η) : ∃ P, Good P ∧ scaleDown P < η := by
  have v := Barrier.W_limit.div_atTop Real.tendsto_log_atTop
  have w := v.eventually (gt_mem_nhds (show (0:ℝ)<η^3 by positivity))
  obtain ⟨z,h,k⟩ := (w.and (eventually_gt_atTop (1:ℝ))).exists
  have g : Good (Barrier.head z) := by
    intro q m
    have l := (Barrier.head_iff (by linarith : 0 ≤ z)).mp m
    exact ⟨l.1,l.2.2⟩
  refine ⟨_,g,?_⟩
  have l := Real.log_pos k
  change Barrier.W z * log z / log z < η^3 at h
  rw [mul_div_assoc, div_self l.ne', mul_one] at h
  by_contra! u
  exact h.not_ge ((pow_le_pow_left₀ e.le u 3).trans (cube g))

#print axioms bound
#print axioms choose
end
end GapTwo.Tail
