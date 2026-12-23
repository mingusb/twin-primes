import BrunDigitCosts

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common bothPrimes

theorem budget_lower {d e i j : ℝ} (x : Budget (10^17) dFull0 d i)
    (y : Budget (10^18) dFull1 e j)
    (a : 1.834700669441 ≤ partialSum (10^17) ∧ price d e i j + lowCost ≤ 6723.398 ∨
     1.83470066944120276 ≤ partialSum (10^17) ∧ price d e i j + lowCost ≤ 209483.398) :
    1.84180169704896 < brun := by
  have step := combined_low okFull0 okFull1 room_first room_second x y
  apply lt_of_lt_of_le _ (includes (10^19))
  rcases a with t | t <;> linarith only [t.1,t.2,step]

theorem usual {d e : ℝ} (x : Budget (10^17) dFull0 d d)
    (y : Budget (10^18) dFull1 e e) (p : 1.834700669441 ≤ partialSum (10^17))
    (t : Digits 12 12 12) (r : 10*d+e ≤ 1147) :
    1.84180169704896 < brun := by
  refine budget_lower x y (.inl ⟨p,?_⟩)
  unfold price
  linarith only [r,(losses t).1,twelve.2]

theorem four_levels {d e : ℝ} (x : Budget (10^17) dFull0 d d)
    (y : Budget (10^18) dFull1 e e) (p : Sample.Four)
    (t : Digits 11 11 11) (r : 10*d+e ≤ 71183) :
    1.84180169704896 < brun := by
  refine budget_lower x y (.inr ⟨(Sample.precise p).1.le,?_⟩)
  unfold price
  linarith only [r,(losses t).1,eleven.2]

private theorem credit_calc {a b c d e t : ℝ}
    (hp : a ≤ 1.834700669442)
    (finite : b-a ≤ 0.007101059141884083884851725930 + t/10^18)
    (credit : 242767641135786986578131721 ≤ 10^30*(c-d)) (pos : 0 ≤ d) :
    e ≤ (e-(b-c)) + 1.841558960942748296898273594209 + t/10^18 := by
  linarith only [hp,finite,credit,pos]

theorem budget_upper (p : highStart)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    brun ≤ common + 1.841558960942748296898273594209 + highCost/10^18 := by
  have K2 : SecondVerified dFull1 := okFull1
  have c := all_credits K2 y (show 10^19 ≤ Y from le_rfl)
  rw [endpointFull1] at c
  simp only [K,Nat.cast_pow,Nat.cast_ofNat] at c
  have h := combined_high okFull0 okFull1 x y
  rw [common,smooth_sum.tsum_eq,smoothPart,finiteRemainder]
  exact @credit_calc (partialSum (10^17)) (partialSum (10^19)) (paidSum (10^19))
    (paidSum (10^18)) brun highCost p h c (prefix_nonneg ((10:ℕ)^(18:ℕ)))

theorem nine_enough (p : highStart)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) (t : smoothHi)
    (r : Digits 9 9 9) : brun < 2.07601163765 := by
  have h : common ≤ 0.2344526767 := t
  linarith only [h,budget_upper p x y,(losses r).2,nine.2]

#print axioms budget_lower
#print axioms usual
#print axioms four_levels
#print axioms budget_upper
#print axioms nine_enough

end
end PrimeWindows.Brun.Running
