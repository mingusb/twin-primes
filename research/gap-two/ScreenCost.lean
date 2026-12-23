import ScreenRows

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {D Q R X : ℕ} {B : ℝ} {K : Finset ℕ} {w : ℕ → ℝ}

theorem count_once (o : Odd Q) (s : K ⊆ Q.divisors) (r : ∀ k ∈ K, k ≤ R)
    (h : D*R ≤ panModulusCutoff (Strip.scale X) B) (v : D*R ≤ X)
    (c : ∀ k ∈ K, |w k| ≤ 1) :
    |actual Q D X K w - expected Q D X * center K w| ≤ tolls X B := by
  rw [difference s]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (budget o s r h))
  apply sum_le_sum
  intro d m
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k i => ?_)
  obtain ⟨u,l,t⟩ := odds_iff.mp (mem_filter.mp m).1
  have z := o.of_dvd_nat (Nat.mem_divisors.mp (s i)).1
  have a := (Nat.mul_le_mul l (r _ i)).trans v
  have b : 0 ≤ shareOf d X := sub_nonneg.mpr ((div_le_one (log_near _)).mpr
    (log_le_log (Nat.cast_pos.mpr u) (Nat.cast_le.mpr
      ((Nat.le_mul_of_pos_right d z.pos).trans (by omega : d*k ≤ X+2)))))
  have e := by_parts (Nat.mul_pos u z.pos) a (t.mul z) (steady d) b
  have q : shareOf d (2*X) ≤ 1 := sub_le_self _
    (div_nonneg (log_natCast_nonneg d) (log_near _).le)
  have y : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=d)
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ y (abs_nonneg _) (c k i))).trans
    (e.trans (mul_le_of_le_one_left
      (mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ _)) q))

theorem panel_range {θ : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ (X:ℝ)^θ →
      n ≤ X ∧ n ≤ panModulusCutoff (Strip.scale X) B := by
  filter_upwards [eventually_gt_atTop 1,Strip.scale_limit.eventually
    (eventually_log_rpow_le_rpow B (1/2-θ) (by linarith))] with X x y n m
  have p : 1 < (X:ℝ) := by exact_mod_cast x
  have u : (X:ℝ) ≤ Strip.scale X := by
    exact_mod_cast (show X ≤ Strip.scale X by unfold Strip.scale;omega)
  have g := Real.log_pos (p.trans_le u)
  have z : 0 < (Strip.scale X:ℝ) := by linarith
  refine ⟨Nat.cast_le.mp (m.trans (rpow_le_self_of_one_le p.le (by linarith))), Nat.le_floor ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul (m.trans (Real.rpow_le_rpow (by positivity) u t)) y
    (by positivity) (by positivity)).trans_eq (by rw [←Real.rpow_add z,add_sub_cancel])

theorem joint {θ ε : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Q D R : ℕ, Odd Q → ((D*R:ℕ):ℝ) ≤ (X:ℝ)^θ →
      ∀ K ⊆ Q.divisors, (∀ k ∈ K, k ≤ R) → ∀ w : ℕ → ℝ, (∀ k ∈ K, |w k| ≤ 1) →
      (log X)^j * |actual Q D X K w - expected Q D X * center K w| ≤ ε * forecast X := by
  obtain ⟨B,_,g⟩ := toll_control j
  filter_upwards [panel_range t s B,g ε e] with X h a Q D R o b K i r w c
  have k := h _ b
  exact (mul_le_mul_of_nonneg_left (count_once o i r k.2 k.1 c)
    (pow_nonneg (log_natCast_nonneg X) j)).trans a

#print axioms count_once
#print axioms joint
end
end GapTwo.Screen
