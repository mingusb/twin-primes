import Shared64
import GapRelay

/-! Convert the finite error rate into the precise term needed for
the gap certificate. The coefficient is applied to an error price,
not to the observed count or to the contribution of empty windows. -/
namespace PrimeWindows.Gap
open PrimeWindows.Benchmark SingleBase SieveKit ShiftTransfer Finset
noncomputable section

theorem loss_ratio (D : ℝ) : D*(6/2^42) = 31457280*(D*(4/(5*2^64))) := by ring

theorem net64 {s : Finset ℕ} {w : ℕ → ℝ} {t : Screen} {N : ℕ}
    (low : 2^4095 ≤ N) (high : N+154 ≤ 2^4097) (test : usesTwo t)
    (rs : List Screen) (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N+154)
    (pos : ∀ n ∈ s, 0 ≤ w n) {cut : ℝ} (h : 0 ≤ cut) :
    charge s w - credit s w ≤ isolatedCost s w t cut - emptyFloor s w rs +
      cut*N * (4/(5*2^64)) := by
  have raw : 5*(2:ℝ)^64 * ((errs t (N+154)).card:ℝ) ≤ 4*N := by
    exact_mod_cast PrimeTickets.margin64 test low high
  have a : ((errs t (N+154)).card:ℝ) ≤ (N:ℝ)*(4/(5*2^64)) := by
    linarith only [raw]
  have b := isolation (b:=w) t extent h a
  have c := screen_lower rs (fun n hn => (extent n hn).1) pos
  linarith only [b,c]

theorem success64 {k N : ℕ} {s : Finset ℕ} {w : ℕ → ℝ} {t : Screen}
    (low : 2^4095 ≤ N) (high : N+154 ≤ 2^4097) (test : usesTwo t)
    (rs : List Screen) (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N+154)
    (obs : Supports k s w) {cut : ℝ} (h : 0 ≤ cut)
    (raw : isolatedCost s w t cut - emptyFloor s w rs ≤
      0.000006 * ∑ n ∈ s, w n)
    (price : cut*N ≤ 10000000000000 * ∑ n ∈ s, w n) : Close k := by
  have a := net64 low high test rs extent obs.2.1 h
  have b := sum_nonneg obs.2.1
  apply use_net obs
  linarith only [a,b,raw,price]

#print axioms loss_ratio
#print axioms net64
#print axioms success64
end
end PrimeWindows.Gap
