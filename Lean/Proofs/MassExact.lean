module
public import MassLog

@[expose] public section


namespace Calculator.PatternMass
open Real MeasureTheory Set PrimeWindows.Triple
noncomputable section


def rational := commonQ 56 (1/12) (1/3) 2 + commonQ 56 (5/36) (2/7) (5/2)
  + 2*lastQ 56 (2/7) (1/3)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
theorem end_digits : rational < 1213997009798503/10^15 := by decide +kernel

theorem raw : total ≤ (rational : ℝ) := by
  have e : Even 56 := by decide
  have a := first 56 e (a:=1/12) (b:=1/3) (v:=1/3) (c:=2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := first 56 e (a:=5/36) (b:=2/7) (v:=2/7) (c:=5/2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := terminal 56 e (a:=2/7) (b:=1/3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold rational total r12 r13 r14
  push_cast at a b c ⊢
  exact add_le_add (add_le_add a b) (mul_le_mul_of_nonneg_left c (by norm_num))

theorem exact_total : total < 1.213997009798503 := by
  apply lt_of_le_of_lt raw
  have h := (Rat.cast_lt (K:=ℝ)).mpr end_digits
  push_cast at h
  linarith only [h]

theorem cost : 3.26566*total < 3.964501475019 := by linarith only [exact_total]
theorem proved : MassInput := by unfold MassInput; linarith only [cost]
#print axioms exact_total
#print axioms proved
