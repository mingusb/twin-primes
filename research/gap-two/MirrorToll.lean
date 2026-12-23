import MirrorSingle

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

variable {X D d : ℕ}

theorem steady (d : ℕ) : Monotone (shareOf d) := by
  intro p q h
  exact sub_le_sub_left (div_le_div_of_nonneg_left (log_natCast_nonneg d)
    (log_near p) (log_le_log (by positivity) (by exact_mod_cast (by omega : p+2 ≤ q+2)))) 1

theorem individual (s : 0 < d) (o : Odd d) (v : d ≤ X) :
    |(moebius d:ℝ)*errorAt (shareOf d) X d| ≤ toll X d := by
  have b : 0 ≤ shareOf d X := sub_nonneg.mpr ((div_le_one (log_near _)).mpr
    (log_le_log (Nat.cast_pos.mpr s) (Nat.cast_le.mpr (by omega))))
  have t : shareOf d (2*X) ≤ 1 := sub_le_self _
    (div_nonneg (log_natCast_nonneg d) (log_near _).le)
  have a : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=d)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) a).trans ((by_parts s v o
    (steady d) b).trans (mul_le_of_le_one_left
      (mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ _)) t))

def tolls (X : ℕ) (B : ℝ) :=
  4 * ∑ d ∈ Icc 1 (panModulusCutoff (Strip.scale X) B),
    standardPrimeAPPrefixMaxError (Strip.scale X) d

theorem estimate {B : ℝ} (x : 2 ≤ X) (v : D ≤ X)
    (a : D ≤ panModulusCutoff (Strip.scale X) B) :
    |shortBill D X - funds D X| ≤ tolls X B := by
  have s : odds D ⊆ Icc 1 (panModulusCutoff (Strip.scale X) B) := fun _ m =>
    mem_Icc.mpr ⟨(odds_iff.mp m).1,(odds_iff.mp m).2.1.trans a⟩
  rw [difference x,tolls,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := toll X) ?_).trans
    (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => mul_nonneg
      (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ _))))
  intro d m
  obtain ⟨s,b,o⟩ := odds_iff.mp m
  exact individual s o (b.trans v)

theorem toll_control (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (log X)^j * tolls X B ≤ ε * forecast X := by
  obtain ⟨B,b,C,c,bv⟩ :=
    AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.standardBombieriVinogradov
      ((j+3:ℕ):ℝ) (by positivity)
  refine ⟨B,b,?_⟩
  intro ε e
  filter_upwards [Strip.scale_limit.eventually bv, eventually_gt_atTop 1,
    Strip.absorb e (by positivity : 0 < 2*C)] with X dist x pay
  have xs : X ≤ Strip.scale X := by unfold Strip.scale; omega
  have l : 1 < (X:ℝ) := by exact_mod_cast x
  have u : (X:ℝ) ≤ Strip.scale X := by exact_mod_cast xs
  have lx := Real.log_pos l
  have ls := Real.log_pos (l.trans_le u)
  have r : 0 ≤ tolls X B := mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    standardPrimeAPPrefixMaxError_nonneg _ _)
  have le := pow_le_pow_left₀ lx.le (Real.log_le_log (by linarith) u) j
  have w := mul_le_mul_of_nonneg_left (dist (by omega)) (by norm_num : (0:ℝ) ≤ 4)
  refine (mul_le_mul le w r (by positivity)).trans (le_trans (le_of_eq ?_) pay)
  rw [Real.rpow_natCast, pow_add,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

#print axioms toll_control
#print axioms estimate
end
end GapTwo.Mirror
