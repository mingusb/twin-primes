import BrunDigitLimits

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common bothPrimes

/-- These minima apply to the three independent decimal intervals and
the fixed prices and starting bounds, with no debit for count errors. -/
theorem minima :
    IsLeast {n : ℕ | ∃ i j k, i+j+k=n ∧ lowerPenalty i j k < 6723.398140312167} 34 ∧
    IsLeast {n : ℕ | ∃ i j k, i+j+k=n ∧ lowerPenalty i j k < 209483.398140312167} 30 ∧
    IsLeast {n : ℕ | ∃ i j k, i+j+k=n ∧ upperPenalty i j k < 7251703.101726405791} 24 := by
  refine ⟨⟨⟨10,12,12,rfl,mixed.1.trans (by norm_num)⟩,?_⟩,
          ⟨⟨9,11,10,rfl,mixed.2.1.trans (by norm_num)⟩,?_⟩,
          ⟨⟨7,8,9,rfl,mixed.2.2.trans (by norm_num)⟩,?_⟩⟩
  · rintro n ⟨i,j,k,rfl,h⟩
    exact need34 h.le
  · rintro n ⟨i,j,k,rfl,h⟩
    exact need30 h.le
  · rintro n ⟨i,j,k,rfl,h⟩
    exact need24 h.le

theorem low34 {d e : ℝ} (x : Budget (10^17) dFull0 d d)
    (y : Budget (10^18) dFull1 e e) (p : 1.834700669441 ≤ partialSum (10^17))
    (t : Digits 10 12 12) (r : 10*d+e ≤ 274) : 1.84180169704896 < brun := by
  refine budget_lower x y (.inl ⟨p,?_⟩)
  unfold price
  linarith only [r,(losses t).1,mixed.1]

theorem low30 {d e : ℝ} (x : Budget (10^17) dFull0 d d)
    (y : Budget (10^18) dFull1 e e) (p : Sample.Four)
    (t : Digits 9 11 10) (r : 10*d+e ≤ 10811) :
    1.84180169704896 < brun := by
  refine budget_lower x y (.inr ⟨(Sample.precise p).1.le,?_⟩)
  unfold price
  linarith only [r,(losses t).1,mixed.2.1]

theorem high24 (p : highStart)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) (t : smoothHi)
    (r : Digits 7 8 9) : brun < 2.07601163765 := by
  have h : common ≤ 0.2344526767 := t
  linarith only [h,budget_upper p x y,(losses r).2,mixed.2.2]

theorem same_report (z : Prefix17) (t : smoothHi)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) (r : Digits 10 12 12) :
    1.84180169704896 < brun ∧ brun < 2.07601163765 := by
  have start : highStart := z.2.trans (by norm_num)
  have h : common ≤ 0.2344526767 := t
  have v := (cheaper (show 7≤10 by decide) (show 8≤12 by decide) (show 9≤12 by decide)).2
  refine ⟨low34 (Budget.of_exact x) (Budget.of_exact y) ((by norm_num : (1.834700669441:ℝ) ≤
    1834700669441/10^12).trans z.1) r (by norm_num),?_⟩
  linarith only [h,budget_upper start x y,(losses r).2,v,mixed.2.2]

#print axioms minima
#print axioms low34
#print axioms low30
#print axioms high24
#print axioms same_report

end
end PrimeWindows.Brun.Running
