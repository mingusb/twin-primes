import Strip.SurvivorAP
import Strip.SurvivorMain

/-! The AP error for p - 2 with p prime. We now use the residue +2,
including the case d = 1. The BV theorem, normalization and prefix
estimates are those of Strip.SurvivorAP. -/
namespace GapTwo.Left
open Strip Strip.Survivor Finset Real Filter Classical
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

def err (X d : ℕ) := ap X d (2%d) - mean X d
def cost (X : ℕ) (θ : ℝ) := ∑ d ∈ low X θ, |err X d|

variable {X d : ℕ} {θ : ℝ}

theorem reverse_ap (big : 2 ≤ X) (d : ℕ) :
    ap X d (2%d) = ∑ p ∈ primes X, if d ∣ p-2 then (1:ℝ) else 0 := by
  refine sum_congr rfl ?_
  intro p hp
  have x := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have f : d ∣ p-2 ↔ p % d = 2 % d := by
    rw [←Nat.modEq_iff_dvd' (by omega : 2 ≤ p),Nat.ModEq,eq_comm]
  simp only [f]

theorem centered (p : 0 < d) (h : d ≤ X) (o : Odd d) :
    |err X d| ≤ 4 * standardPrimeAPPrefixMaxError (scale X) d := by
  have unit : 2%d ∈ unitResidues d := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),?_⟩
    rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec]
    exact (Nat.coprime_two_left.mpr o).symm
  have pos : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr p)
  have ident : ∑ a ∈ unitResidues d, (ap X d (2%d) - ap X d a) =
      d.totient * err X d := by
    rw [sum_sub_distrib,average p h,sum_const,nsmul_eq_mul,units,
      err,mean,mul_sub,mul_inv_cancel_left₀ pos.ne']
  rw [←mul_le_mul_iff_right₀ pos,←abs_of_pos pos,←abs_mul,←ident,abs_of_pos pos]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ unitResidues d, 4 * standardPrimeAPPrefixMaxError (scale X) d := by
      apply sum_le_sum
      intro a ha
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (interval (X:=X) unit)).1,
        (abs_le.mp (interval (X:=X) unit)).2,(abs_le.mp (interval (X:=X) ha)).1,
        (abs_le.mp (interval (X:=X) ha)).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,units]

theorem negligible (p : 0 ≤ θ) (q : θ < 1/2) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, cost X θ ≤ ε * forecast X := by
  obtain ⟨B,_,C,c,bv⟩ :=
    AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.standardBombieriVinogradov
      (3:ℝ) (by positivity)
  filter_upwards [scale_limit.eventually bv,low_range B p q,eventually_gt_atTop 1,
    Strip.absorb e (by positivity : 0 < 2*C)] with X dist incl x pay
  have xs : X ≤ scale X := by unfold scale; omega
  have a : cost X θ ≤ 4 * ∑ d ∈ Icc 1 (panModulusCutoff (scale X) B),
      standardPrimeAPPrefixMaxError (scale X) d := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl
      (fun d _ _ => mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ d)))
    apply sum_le_sum
    intro d hd
    obtain ⟨mem,odd,_⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    exact centered lo hi odd
  apply (a.trans (mul_le_mul_of_nonneg_left (dist (by omega)) (by norm_num))).trans
  refine le_trans (le_of_eq ?_) pay
  ring

#print axioms centered
#print axioms negligible
end
end GapTwo.Left
