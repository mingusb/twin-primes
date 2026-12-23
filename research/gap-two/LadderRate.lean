import LadderStep

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

def ratio : ℝ := 2001/1000
def length : ℝ := 347/500

theorem ratio_gt : 2 < ratio := by norm_num [ratio]
theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem length_pos : 0 < length := by norm_num [length]
theorem log_ratio : log ratio ≤ length := by
  have g := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2001/2000)
  rw [show ratio = 2 * (2001/2000:ℝ) by norm_num [ratio],log_mul (by norm_num) (by norm_num)]
  unfold length
  linarith only [g,Real.log_two_lt_d9]

def lossRatio (r : ℕ) := ratio^2 * length / ((r:ℝ)+1)
def price (r : ℕ) := ratio * term length r / (1 - lossRatio r)

theorem room {r : ℕ} (p : 2 ≤ r) : 0 < 1 - lossRatio r := by
  have v : (2:ℝ) ≤ r := by exact_mod_cast p
  rw [sub_pos,lossRatio,div_lt_iff₀ (by positivity)]
  norm_num [ratio,length]
  linarith

theorem price_pos {r : ℕ} (p : 2 ≤ r) : 0 < price r := by
  have y := length_pos
  exact div_pos (mul_pos ratio_pos (by unfold term;positivity)) (room p)

theorem next_term (r : ℕ) : term length (r+1) = term length r * length / ((r:ℝ)+1) := by
  rw [term,term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem price_step {r : ℕ} (p : 2 ≤ r) :
    ratio * term length r + ratio^2 * price (r+1) ≤ price r := by
  have v : lossRatio (r+1) ≤ lossRatio r := by
    rw [lossRatio,lossRatio,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) length_pos.le)
      (by positivity) (by linarith)
  have t := ratio_pos
  have y := length_pos
  have a : 0 ≤ term length (r+1) := by unfold term; positivity
  have i : price (r+1) ≤ ratio * term length (r+1) / (1 - lossRatio r) :=
    div_le_div_of_nonneg_left (by positivity) (room p) (sub_le_sub_left v _)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left i (sq_nonneg _)))
  apply le_of_eq
  rw [price,next_term,←mul_div_assoc,←mul_div_assoc]
  have l := room p
  field_simp
  unfold lossRatio
  field_simp
  ring

#print axioms log_ratio
#print axioms price_pos
#print axioms next_term
#print axioms price_step
end
end GapTwo.Ladder
