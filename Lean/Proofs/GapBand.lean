module
public import GapNetwork

@[expose] public section


/-! Restrict the error account to the part of the number line reached by
the experiment. All theorems allow arbitrary nonnegative cutoffs. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical
noncomputable section

def bandErrors (t : Screen) (x N : ℕ) :=
  (Ioc x N).filter fun n => t.keep n = true ∧ ¬n.Prime

def after (x : ℕ) (t : Screen) : Screen where
  keep n := if x < n then t.keep n else decide n.Prime
  safe p large prime := by simp [prime,t.safe p large prime]

theorem band_errors (t : Screen) {x : ℕ} (big : 3 ≤ x) (N : ℕ) :
    errs (after x t) N = bandErrors t x N := by
  ext n
  by_cases h : x < n
  · have g : 3 < n := lt_of_le_of_lt big h
    simp [errs,after,bandErrors,h,g]
  · simp [errs,after,bandErrors,h]

theorem band_price {x : ℕ} {s : Finset ℕ} {b : ℕ → ℝ} {cut : ℝ}
    (t : Screen) (above : ∀ n ∈ s, x < n) :
    isolatedCost s b (after x t) cut = isolatedCost s b t cut := by
  apply sum_congr rfl
  intro n hn
  have h := above n hn
  have g : x < n+156 := by omega
  have eq : seenBetween (after x t) n = seenBetween t n := by
    apply filter_congr
    intro m hm
    have a := mem_Ioo.mp hm
    simp [after,show x < m by omega]
  rw [eq]
  simp [after,h,g]

def localBill {x N : ℕ} {s : Finset ℕ} (b : ℕ → ℝ) (t : Screen)
    (big : 3 ≤ x) (extent : ∀ n ∈ s, x < n ∧ n+156 ≤ N)
    (cut : ℝ) (pos : 0 ≤ cut) {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E) :
    Bill (charge s b) := by
  refine ⟨isolatedCost s b t cut + cut*E,?_⟩
  rw [← band_price t (fun n hn => (extent n hn).1)]
  apply isolation _ _ pos
  · rw [band_errors t big]
    exact err
  · intro n hn
    have := extent n hn
    omega

#print axioms localBill
end
end PrimeWindows.Gap
