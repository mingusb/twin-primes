module
public import FanGeometry

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

def lap (M : Matrix (Fin 5) (Fin 5) ℝ) :=
  M 0 0 * (M 1 1 * (M 2 2 * (M 3 3 * M 4 4 - M 4 3 * M 3 4) - M 3 2 * (M 2 3 * M 4 4 - M 4 3 * M 2 4) + M 4 2 * (M 2 3 * M 3 4 - M 3 3 * M 2 4)) - M 2 1 * (M 1 2 * (M 3 3 * M 4 4 - M 4 3 * M 3 4) - M 3 2 * (M 1 3 * M 4 4 - M 4 3 * M 1 4) + M 4 2 * (M 1 3 * M 3 4 - M 3 3 * M 1 4)) + M 3 1 * (M 1 2 * (M 2 3 * M 4 4 - M 4 3 * M 2 4) - M 2 2 * (M 1 3 * M 4 4 - M 4 3 * M 1 4) + M 4 2 * (M 1 3 * M 2 4 - M 2 3 * M 1 4)) - M 4 1 * (M 1 2 * (M 2 3 * M 3 4 - M 3 3 * M 2 4) - M 2 2 * (M 1 3 * M 3 4 - M 3 3 * M 1 4) + M 3 2 * (M 1 3 * M 2 4 - M 2 3 * M 1 4))) 
  - M 1 0 * (M 0 1 * (M 2 2 * (M 3 3 * M 4 4 - M 4 3 * M 3 4) - M 3 2 * (M 2 3 * M 4 4 - M 4 3 * M 2 4) + M 4 2 * (M 2 3 * M 3 4 - M 3 3 * M 2 4)) - M 2 1 * (M 0 2 * (M 3 3 * M 4 4 - M 4 3 * M 3 4) - M 3 2 * (M 0 3 * M 4 4 - M 4 3 * M 0 4) + M 4 2 * (M 0 3 * M 3 4 - M 3 3 * M 0 4)) + M 3 1 * (M 0 2 * (M 2 3 * M 4 4 - M 4 3 * M 2 4) - M 2 2 * (M 0 3 * M 4 4 - M 4 3 * M 0 4) + M 4 2 * (M 0 3 * M 2 4 - M 2 3 * M 0 4)) - M 4 1 * (M 0 2 * (M 2 3 * M 3 4 - M 3 3 * M 2 4) - M 2 2 * (M 0 3 * M 3 4 - M 3 3 * M 0 4) + M 3 2 * (M 0 3 * M 2 4 - M 2 3 * M 0 4))) 
  + M 2 0 * (M 0 1 * (M 1 2 * (M 3 3 * M 4 4 - M 4 3 * M 3 4) - M 3 2 * (M 1 3 * M 4 4 - M 4 3 * M 1 4) + M 4 2 * (M 1 3 * M 3 4 - M 3 3 * M 1 4)) - M 1 1 * (M 0 2 * (M 3 3 * M 4 4 - M 4 3 * M 3 4) - M 3 2 * (M 0 3 * M 4 4 - M 4 3 * M 0 4) + M 4 2 * (M 0 3 * M 3 4 - M 3 3 * M 0 4)) + M 3 1 * (M 0 2 * (M 1 3 * M 4 4 - M 4 3 * M 1 4) - M 1 2 * (M 0 3 * M 4 4 - M 4 3 * M 0 4) + M 4 2 * (M 0 3 * M 1 4 - M 1 3 * M 0 4)) - M 4 1 * (M 0 2 * (M 1 3 * M 3 4 - M 3 3 * M 1 4) - M 1 2 * (M 0 3 * M 3 4 - M 3 3 * M 0 4) + M 3 2 * (M 0 3 * M 1 4 - M 1 3 * M 0 4))) 
  - M 3 0 * (M 0 1 * (M 1 2 * (M 2 3 * M 4 4 - M 4 3 * M 2 4) - M 2 2 * (M 1 3 * M 4 4 - M 4 3 * M 1 4) + M 4 2 * (M 1 3 * M 2 4 - M 2 3 * M 1 4)) - M 1 1 * (M 0 2 * (M 2 3 * M 4 4 - M 4 3 * M 2 4) - M 2 2 * (M 0 3 * M 4 4 - M 4 3 * M 0 4) + M 4 2 * (M 0 3 * M 2 4 - M 2 3 * M 0 4)) + M 2 1 * (M 0 2 * (M 1 3 * M 4 4 - M 4 3 * M 1 4) - M 1 2 * (M 0 3 * M 4 4 - M 4 3 * M 0 4) + M 4 2 * (M 0 3 * M 1 4 - M 1 3 * M 0 4)) - M 4 1 * (M 0 2 * (M 1 3 * M 2 4 - M 2 3 * M 1 4) - M 1 2 * (M 0 3 * M 2 4 - M 2 3 * M 0 4) + M 2 2 * (M 0 3 * M 1 4 - M 1 3 * M 0 4))) 
  + M 4 0 * (M 0 1 * (M 1 2 * (M 2 3 * M 3 4 - M 3 3 * M 2 4) - M 2 2 * (M 1 3 * M 3 4 - M 3 3 * M 1 4) + M 3 2 * (M 1 3 * M 2 4 - M 2 3 * M 1 4)) - M 1 1 * (M 0 2 * (M 2 3 * M 3 4 - M 3 3 * M 2 4) - M 2 2 * (M 0 3 * M 3 4 - M 3 3 * M 0 4) + M 3 2 * (M 0 3 * M 2 4 - M 2 3 * M 0 4)) + M 2 1 * (M 0 2 * (M 1 3 * M 3 4 - M 3 3 * M 1 4) - M 1 2 * (M 0 3 * M 3 4 - M 3 3 * M 0 4) + M 3 2 * (M 0 3 * M 1 4 - M 1 3 * M 0 4)) - M 3 1 * (M 0 2 * (M 1 3 * M 2 4 - M 2 3 * M 1 4) - M 1 2 * (M 0 3 * M 2 4 - M 2 3 * M 0 4) + M 2 2 * (M 0 3 * M 1 4 - M 1 3 * M 0 4)))


theorem expand (M : Matrix (Fin 5) (Fin 5) ℝ) : M.det = lap M := by
  have mini (A : Matrix (Fin 2) (Fin 2) ℝ) : A.det = A 0 0*A 1 1 - A 1 0*A 0 1 := by
    rw [Matrix.det_fin_two, mul_comm (A 0 1)]
  simp only [Matrix.det_succ_column_zero (n:=4), Fin.sum_univ_five,
    Matrix.det_succ_column_zero (n:=3), Fin.sum_univ_four,
    Matrix.det_succ_column_zero (n:=2), Fin.sum_univ_three, mini]
  norm_num [neg_mul, sub_eq_add_neg, lap]
  rfl
