import ClumpMiddle

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

def turn := 2 * Real.pi / 7
def cubic (x : ℝ) := 8*x^3+4*x^2-4*x-1

theorem root_eq : cubic (cos turn) = 0 := by
  have r : cos turn < 1 := by
    rw [←Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by unfold turn;linarith only [Real.pi_pos]) (by unfold turn;positivity)
  have h : cos (2*(2*turn)) = cos (3*turn) := by
    rw [show 2*(2*turn) = 2*π - 3*turn by unfold turn;ring,cos_two_pi_sub]
  rw [cos_two_mul,cos_two_mul,cos_three_mul] at h
  have k : (cos turn-1) * cubic (cos turn) = 0 := by
    unfold cubic
    linarith only [h]
  exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr r.ne)

theorem increasing_cubic : StrictMonoOn cubic (Set.Ici (1/2)) := by
  intro x a y b h
  change (1:ℝ)/2 ≤ x at a
  have t : 4 ≤ 4*(y+x) := by linarith
  have e : 0 < 8*(y^2+y*x+x^2) := by
    have w : 0 < x := by linarith
    have r := w.trans h
    positivity
  have q : 0 < 8*(y^2+y*x+x^2) + 4*(y+x) - 4 := by linarith
  unfold cubic
  linarith only [mul_pos (sub_pos.mpr h) q]

theorem angles :
    0.6234898 ≤ cos turn ∧ -0.222521 ≤ cos (2*turn) ∧ -0.900969 ≤ cos (3*turn) := by
  have u : 1/2 ≤ cos turn := by
    rw [←Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by unfold turn;positivity)
      (by linarith only [Real.pi_pos]) (by unfold turn;linarith only [Real.pi_pos])
  have e := root_eq
  have l : 0.6234898 ≤ cos turn := by
    by_contra! w
    have a := increasing_cubic u (by norm_num [Set.mem_Ici]) w
    rw [e] at a
    norm_num [cubic] at a
  have r : cos turn ≤ 0.62348981 := by
    by_contra! w
    have a := increasing_cubic (by norm_num [Set.mem_Ici]) u w
    rw [e] at a
    norm_num [cubic] at a
  unfold cubic at e
  rw [cos_two_mul,cos_three_mul]
  have k := pow_le_pow_left₀ (by linarith : 0 ≤ cos turn) r 2
  exact ⟨l,by nlinarith only [l],by linarith only [e,r,k]⟩

#print axioms root_eq
#print axioms increasing_cubic
#print axioms angles
end
end GapTwo.Clump
