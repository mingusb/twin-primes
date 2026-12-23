module
public import RightPrecision

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

attribute [local irreducible] partialSum brun common

/-- The twenty measured counts. Only one-sided lower certificates for
the corresponding blocks are used. -/
def survey : List ℕ :=
  [2069454102, 2069518462, 2069391498, 2069485861,
   2069425260, 2069507188, 2069438250, 2069488815,
   2069565197, 2069431111, 2069483163, 2069581388,
   2069525728, 2069554655, 2069505078, 2069520780,
   2069455959, 2069463545, 2069486490, 2069494840]

theorem run_length : survey.length = 20 := by decide +kernel
theorem run_sum : survey.sum = 41389777370 := by decide +kernel
theorem run_value : exactTotal survey = 8277929398455539665796 := by decide +kernel

theorem extra_bound (r : recorded survey) : 41389777370 ≤ nPairs := by
  rw [←run_sum]
  exact (segment r run_length).1

variable {d e : ℝ}
theorem extended (r : recorded survey) (u : 1.834700669441 ≤ partialSum (10^17))
    (s : Over (10^17) dFull0 d) (t : Over (10^18) dFull1 e) :
    1.841801700740712352446347320210-2*(10*d+e)/10^18 ≤ partialSum stop := by
  have v := add_counts r run_length u s t
  rw [run_value] at v
  unfold coarse at v
  linarith only [v]

theorem moments (r : recorded survey) (u : 1.834700669441 ≤ partialSum (10^17))
    (m : Positions) (s : Census (expand dFull0)) (t : Census (expand dFull1)) :
    1.841801705326896121853679977963 ≤ partialSum stop := by
  have v := add_moments r run_length u m s t
  rw [run_value] at v
  linarith only [v]

theorem price_crossings (r : recorded survey) (u : 1.834700669441 ≤ partialSum (10^17))
    (s : Over (10^17) dFull0 d) (t : Over (10^18) dFull1 e) :
    (10*d+e ≤ 1845876176 → 1.84180169704896 < brun) ∧
    (10*d+e ≤ 370356176 → 1.84180170 < brun) := by
  have v := (extended r u s t).trans (includes _)
  constructor <;> intro h <;> linarith only [v,h]

theorem two_ends (r : recorded survey) (p : Prefix17)
    (hd : 0 ≤ d) (he : 0 ≤ e) (x : Margin (10^17) dFull0 d)
    (y : Margin (10^18) dFull1 e) (z : common ≤ 0.23443714806741) :
    (10*d+e ≤ 1845876176 → 1.84180169704896 < brun ∧ brun < 2.075996117289) ∧
    (10*d+e ≤ 370356176 → 1.84180170 < brun ∧ brun < 2.075996114338) := by
  have w := price_crossings r (p.1.trans' (by norm_num)) (abs_bound x hd).1 (abs_bound y he).1
  have q := (reserve_both r run_length p hd he x y z).2
  exact ⟨fun h => ⟨w.1 h,by linarith only [q,h]⟩,fun h => ⟨w.2 h,by linarith only [q,h]⟩⟩

#print axioms run_value
#print axioms moments
#print axioms two_ends

end
end PrimeWindows.Brun.Running.Extra
