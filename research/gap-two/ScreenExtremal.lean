import ScreenFlip

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m h : ℕ}

def rotated (p : 0 < m) : Mix m where
  weight := fun _ => (m:ℝ)⁻¹
  angle := fun i => theta (4*m) (2*i+1)
  ok := fun _ _ => by positivity
  unit := by rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem rotated_at (p : 0 < m) (d : ℕ) :
    (rotated p).atIndex d =
      (∑ i ∈ range m, wave (4*m) (2*i+1) d)/(m:ℝ) := by
  rw [Mix.atIndex,←inv_mul_eq_div,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [rotated,tone,theta,wave]
  congr 2
  ring

theorem odd_grid (p : 0 < h) (d : ℕ) :
    (∑ i ∈ range h, wave (2*h) (2*i+1) d) =
      (if 2*h ∣ d then ((2*h:ℕ):ℝ) else 0) - (if h ∣ d then (h:ℝ) else 0) := by
  have t := root_identity (by omega : 0 < 2*h) d
  have e (i : ℕ) : wave (2*h) (2*i) d = wave h i d := by
    rw [wave,wave,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    field_simp
  rw [even_odd] at t
  simp only [e,root_identity p] at t
  linarith only [t]

theorem rotated_profile (p : 0 < m) (d : ℕ) :
    (rotated p).atIndex d = if 4*m ∣ d then 1 else if 2*m ∣ d then -1 else 0 := by
  have t := odd_grid (by omega : 0 < 2*m) d
  rw [show 2*(2*m)=4*m by omega,two_mul m,sum_range_add] at t
  have r : (∑ i ∈ range m, wave (4*m) (2*(m+i)+1) d) =
       ∑ i ∈ range m, wave (4*m) (2*i+1) d := by
    rw [←sum_range_reflect (fun i => wave (4*m) (2*i+1) d) m]
    refine sum_congr rfl fun i l => ?_
    have o := mem_range.mp l
    rw [show 2*(m+i)+1 = 4*m-(2*(m-1-i)+1) by omega]
    exact reflected (by omega) (by omega) _
  rw [r,←two_mul m] at t
  rw [rotated_at,div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
  by_cases b : 4*m ∣ d
  · have w : 2*m ∣ d := dvd_trans (by exact ⟨2,by omega⟩) b
    rw [if_pos b,if_pos w] at t
    rw [if_pos b]
    push_cast at t
    linarith only [t]
  rw [if_neg b] at t ⊢
  split <;> rename_i o
  · rw [if_pos o] at t
    push_cast at t
    linarith only [t]
  rw [if_neg o] at t
  linarith only [t]

theorem rotated_run (p : 0 < m) : (rotated p).blank (4*m-1) := by
  intro d e l
  have h : ¬4*m ∣ d := fun i => by have := Nat.le_of_dvd e i; omega
  rw [rotated_profile,if_neg h]
  split <;> norm_num

theorem no_choice (a : Mix m) (v : a.blank (4*m-1)) (d : ℕ) :
    a.atIndex d = if 4*m ∣ d then 1 else if 2*m ∣ d then -1 else 0 := by
  rw [a.unique (rotated a.count_pos) v (rotated_run _) d,rotated_profile]

theorem on_sift (p : 0 < m) (X : ℕ) :
    folded X m = ∑ q ∈ sift X, (rotated p).atIndex (cardFactors (q+2)-1) := by
  simp only [folded,phase,rotated_at]
  rw [sum_comm,←sum_div]
  rfl

#print axioms rotated_at
#print axioms odd_grid
#print axioms rotated_profile
#print axioms rotated_run
#print axioms no_choice
#print axioms on_sift
end
end GapTwo.Screen
