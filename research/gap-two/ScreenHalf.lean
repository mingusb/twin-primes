import ScreenSplit

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {h a m X : ℕ} {ε : ℝ}

def circle (X m : ℕ) :=
  ∑ a ∈ range m, phase X (2*m+2) (2*m+1) (a+1)
def score (X m : ℕ) := fee X (2*m+2) + 2 * circle X m

theorem reflected (u : 0 < h) (v : a ≤ h) (d : ℕ) :
    wave h (h-a) d = wave h a d := by
  have t : 0 < (h:ℝ) := by positivity
  rw [wave,wave,Nat.cast_sub v,show 2*π*((h:ℝ)-a)*d/h =
    (d:ℝ)*(2*π) - (2*π*a*d/h) by field_simp,Real.cos_nat_mul_two_pi_sub]

theorem half_sum (f : ℕ → ℝ) (m : ℕ)
    (s : ∀ a, 1 ≤ a → a ≤ m → f (2*m+1-a) = f a) :
    ∑ a ∈ (range (2*m+1)).erase 0, f a = 2 * ∑ a ∈ range m, f (a+1) := by
  rw [sum_erase_eq_sub (mem_range.mpr (by omega)),sum_range_succ',add_sub_cancel_right,
      two_mul,sum_range_add,two_mul]
  congr 1
  rw [←sum_range_reflect (fun a => f (a+1)) m]
  refine sum_congr rfl fun i h => ?_
  have g := mem_range.mp h
  rw [←s (m-1-i+1) (by omega) (by omega)]
  congr 1
  omega

theorem half_phase (X m : ℕ) :
    subtotal X (2*m+2) (2*m+1) = 2 * circle X m := by
  rw [subtotal,circle]
  apply half_sum
  intro a _ i
  exact sum_congr rfl (fun p _ => reflected (by omega) (by omega) _)

theorem half_score (X m : ℕ) : totalWave X (2*m+2) (2*m+1) = score X m := by
  rw [totalWave,half_phase,score]

theorem half_exact (x : 2 ≤ X)
    (t : ((rough X (2*m+2)).filter fun p => (p+2).Prime) = Soft.twins X) :
    ((rough X (2*m+2)).card:ℝ) + 2 * circle X m = ((2*m+1:ℕ):ℝ) * (Soft.twins X).card := by
  rw [←half_phase]
  exact Screen.exact x (by omega) (by omega) (by omega) t

theorem half_recover (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, ((j:ℝ)+4)*Drift.scale X ≤ m →
      (log X)^j * |score X m - ((2*m+1:ℕ):ℝ)*(Soft.twins X).card| ≤ ε * forecast X := by
  filter_upwards [recover j e] with X w m g
  rw [←half_score]
  exact w _ _ (by push_cast;linarith only [g]) (by omega) (by omega)

#print axioms half_sum
#print axioms half_phase
#print axioms half_exact
#print axioms half_recover
end
end GapTwo.Screen
