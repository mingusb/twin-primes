import WheelUniform
import MeasuredSignals

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

open Running Endpoint Table19 PrimeWindows.checks

attribute [local irreducible] common brun partialSum
theorem estimated {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N)) :
    common ≤ 0.234437090640462104 :=
  proof_tail Wheel.weight_lower Wheel.weight_upper f s

theorem upper_no_moments {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N))
    (p : highStart) (x : Census (PrimeWindows.Brun.expand dFull0))
    (y : Census (PrimeWindows.Brun.expand dFull1)) :
    brun < 2.07599605616941 := by
  have h := liability (Extra.accurate x).2 (Extra.accurate y).2 p (estimated f s)
  linarith

theorem upper_on_drift {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N))
    {a b : ℝ} (x : Under (10^17) dFull0 a) (y : Under (10^18) dFull1 b)
    (p : highStart) (d : 10*a+b ≤ 7794515295843) : brun < 2.0760116452 :=
  floor_only x y p (estimated f s) d

theorem two_ends {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N))
    (p : Prefix17) (x : Census (PrimeWindows.Brun.expand dFull0))
    (y : Census (PrimeWindows.Brun.expand dFull1)) (a : Extra.recorded Extra.survey) :
    (1.84180170074071235 < brun ∧ brun < 2.07599605616941) ∧
      (Positions → 1.84180170532689612 < brun ∧ brun < 2.07599605158322) :=
  both_inputs p x y a (estimated f s)

theorem clean_upper {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N))
    (p : Prefix17) (x : Census (PrimeWindows.Brun.expand dFull0))
    (y : Census (PrimeWindows.Brun.expand dFull1)) :
    brun < 2.07599605616941 ∧ (Positions → brun < 2.07599605158322) :=
  with_product Wheel.weight_lower Wheel.weight_upper f s p x y

#print axioms estimated
#print axioms two_ends
#print axioms upper_no_moments
#print axioms clean_upper

end
end PrimeWindows.Brun.Pole.Gu
