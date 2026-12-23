import LadderLimit

namespace GapTwo.Linear
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
open GapTwo.Ladder Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

variable {P : Finset ℕ} {D X : ℕ} {B a ε : ℝ}

theorem basic (d X : ℕ) : errorAt (fun _ => 1) X d = remainder X d := by
  simp only [errorAt,deviation,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,remainder,
    classSize,mean]
  ring

theorem cap_noise (h : Tail.Good P) (w : ℕ → ℝ) (r : HasLowerLevelSupport (modulus P) D w)
    (u : ∀ d, |w d| ≤ 1)
    (c : ∀ d : ℕ, d < D → d ≤ X ∧ d ≤ panModulusCutoff (Strip.scale X) B) :
    |Chen.noise X 1 P w| ≤ tolls X B := by
  let A := (modulus P).divisors.filter fun d => d < D
  have n (d : ℕ) (m : d ∈ (modulus P).divisors) (p : d ∉ A) :
      w d * remainder X (1*d) = 0 := by
    rw [r d (Nat.mem_divisors.mp m).1 (fun t => p (mem_filter.mpr ⟨m,t⟩)),zero_mul]
  have b : A ⊆ Icc 1 (panModulusCutoff (Strip.scale X) B) := fun d m =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp m).1,(c d (mem_filter.mp m).2).2⟩
  have j := sum_le_sum_of_subset_of_nonneg b (f:=toll X)
    (fun _ _ _ => mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ _))
  rw [Chen.noise,←sum_subset (filter_subset _ _) n]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (j.trans_eq ?_))
  · intro d m
    obtain ⟨k,t⟩ := mem_filter.mp m
    have f := by_parts (Nat.pos_of_mem_divisors k) (c d t).1
      ((Tail.odd_number h).of_dvd_nat (Nat.mem_divisors.mp k).1)
      (w:=fun _ => 1) monotone_const zero_le_one
    rw [one_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (u d)).trans
      (by simpa only [basic,one_mul] using f)
  · rw [tolls,Finset.mul_sum];rfl

theorem small_noise (p : 0 < a) (s : a < 1/2) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P, Tail.Good P →
      |Chen.noise X 1 P (lowerRosserWeight (modulus P) (height X a))| ≤ ε * forecast X := by
  obtain ⟨B,_,t⟩ := toll_control 0
  filter_upwards [Screen.panel_range p.le s B,t ε e] with X c b P h
  rw [pow_zero,one_mul] at b
  exact le_trans (cap_noise h _ (lowerRosserWeight_hasLowerLevelSupport _ _)
    (abs_lowerRosserWeight_le_one _ _) fun d m => c d
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ m)).trans (Nat.floor_le (by positivity)))) b

#print axioms basic
#print axioms cap_noise
#print axioms small_noise
end
end GapTwo.Linear
