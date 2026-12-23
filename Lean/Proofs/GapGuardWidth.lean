module
public import GapFlankTransfer

@[expose] public section


/-! Proportional-to-logarithmic flanks fit the loss budget. Constants
in the choice of width are fixed before the location x is chosen. -/
namespace PrimeWindows.Gap.Guard
open Finset Classical Real Bare Flanks
noncomputable section
variable {D R x M L Z : ℕ} {K U t : ℝ}

def multiplier (D : ℕ) (K : ℝ) := ((left (max 140 D).primesLE)⁻¹*K)^35

theorem constant_pos (D : ℕ) (p : 0 < K) : 0 < multiplier D K :=
  pow_pos (mul_pos (inv_pos.mpr (tone (fun _ m => (Nat.mem_primesLE.mp m).2))) p) _

def width (D : ℕ) (K U t : ℝ) := t / ((1632*multiplier D K + 16)*U)

theorem width_pos (D : ℕ) (k : 0 < K) (u : 0 < U) (p : 0 < t) :
    0 < width D K U t := by
  have := constant_pos D k
  unfold width
  positivity

theorem lower_log (z : 1 < Z) (cut : max 140 D ≤ Z) (pos : 0 < K)
    (hx : 1 < x) (comp : Real.log x ≤ K*Real.log Z) :
    wall (sectionPrimes (max 140 D) Z) * Real.log x ^ 35 ≤ multiplier D K := by
  have w : 0 ≤ wall (sectionPrimes (max 140 D) Z) := by
    rw [wall_eq]; exact pow_nonneg (tone (fun _ m => (prime_limits m).1)).le _
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x)).le comp 35) w).trans
  unfold multiplier
  rw [mul_comm K, mul_pow, mul_pow _ K,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_cost z cut) (by positivity)

/-- Both the main term and the incomplete-period term are included. -/
theorem fits (z : 1 < Z) (cut : max 140 D ≤ Z) (pos : 0 < K)
    (hx : 1 < x) (comp : Real.log x ≤ K*Real.log Z)
    (span : L ≤ 3*x) (tail : (M:ℝ)^4 * Real.log x ^ 35 ≤ x)
    (u : 0 < U) (p : 0 < t)
    (fixed : (D:ℝ)+1 ≤ width D K U t * Real.log x)
    (near : (R:ℝ) ≤ width D K U t * Real.log x) :
    waste D R Z M L * (U*logWeight x/x) ≤ t := by
  let a := width D K U t
  let b := multiplier D K
  let w := wall (sectionPrimes (max 140 D) Z)
  let l := Real.log x
  have wl : w*l^35 ≤ b := lower_log z cut pos hx comp
  have lp : 0 < l := Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x)
  have wp : 0 ≤ w := by
    unfold w; rw [wall_eq]; exact pow_nonneg (tone (fun _ m => (prime_limits m).1)).le _
  have bp : 0 < b := constant_pos D pos
  have ap : 0 < a := width_pos D pos u p
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have len : (L:ℝ) ≤ 3*x := by exact_mod_cast span
  have r : (D:ℝ) + R ≤ 2*a*l := by
    change (D:ℝ)+1 ≤ a*l at fixed
    change (R:ℝ) ≤ a*l at near
    linarith only [near,fixed]
  have h : (D:ℝ) + 2*R + 1 ≤ 4*a*l := by
    change (D:ℝ)+1 ≤ a*l at fixed
    change (R:ℝ) ≤ a*l at near
    linarith only [near,fixed,Nat.cast_nonneg (α:=ℝ) R]
  have x1 : 2*(L:ℝ)*w*(136*(D+R:ℝ)) * l^34 ≤ 1632*b*a*x := by
    calc
      _ ≤ 2*(3*x)*w*(136*(2*a*l))*l^34 := by gcongr
      _ = 1632*(w*l^35)*a*x := by ring
      _ ≤ _ := by gcongr
  have x2 : ((D:ℝ)+2*R+1)*(4*(M:ℝ)^4)*l^34 ≤ 16*a*x := by
    calc
      _ ≤ (4*a*l)*(4*(M:ℝ)^4)*l^34 := by gcongr
      _ = 16*a*((M:ℝ)^4*l^35) := by ring
      _ ≤ _ := by gcongr
  have d : a*((1632*b+16)*U) = t := div_mul_cancel₀ _ (by positivity)
  rw [←mul_div_assoc,div_le_iff₀ xp,←mul_assoc,mul_right_comm]
  calc
    _ ≤ (1632*b*a*x + 16*a*x)*U := by
      unfold waste logWeight
      rw [add_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add x1 x2) u.le
    _ = t*x := by rw [←d]; ring

#print axioms fits
end
end PrimeWindows.Gap.Guard
