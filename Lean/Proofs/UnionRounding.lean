module
public import UnionLevels

@[expose] public section


namespace PrimeWindows.Regions.UnionPrice
open Real MeasureTheory Set
noncomputable section
set_option maxRecDepth 5500
set_option maxHeartbeats 1300000


theorem positive (x y : ℝ) : 0 ≤ credit x y := by
  have pos : 0 ≤ hplus x y := le_max_right _ _
  apply le_trans _ (le_max_right _ _)
  unfold psi
  positivity

theorem scaled {a b : ℕ} (bp : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a:ℝ) / (b:ℝ) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < b)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem raised_cost {h : ℕ} {x y : ℝ} (hh : (h:ℝ) ≤ N*high x y) :
    (price h : ℝ)/10^9 ≤ credit x y := by
  let u := h-3*N
  have v : (u:ℝ)/N ≤ hplus x y := by
    by_cases p : 3*N ≤ h
    · unfold u
      rw [Nat.cast_sub p,Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by norm_num [N] : (0:ℝ) < N)]
      have hl : high x y - 3 ≤ hplus x y := le_max_left _ _
      norm_num [N] at hh ⊢
      linarith only [hh,hl]
    · rw [show u = 0 from Nat.sub_eq_zero_of_le (le_of_not_ge p),Nat.cast_zero,zero_div]
      exact le_max_right _ _
  have t := scaled (a:=5*N*10^9*u*u) (b:=(3*N+u)*(2*N+u)*(N+u)) (by unfold N; positivity)
  apply le_trans (div_le_div_of_nonneg_right t (by positivity : (0:ℝ) ≤ 10^9))
  apply le_trans _ ((psi_mono (by positivity : 0 ≤ (u:ℝ)/N) v
    ((cap x y).trans (by norm_num))).trans (le_max_right _ _))
  apply le_of_eq
  unfold psi
  push_cast
  have np : (0:ℝ) < N := by norm_num [N]
  have hp : 0 ≤ (u:ℝ) := by positivity
  generalize (u:ℝ) = U at hp ⊢
  generalize (N:ℝ) = n at np ⊢
  rw [show 3+U/n = (3*n+U)/n by field_simp,
      show 2+U/n = (2*n+U)/n by field_simp,
      show 1+U/n = (n+U)/n by field_simp]
  field_simp
  ring

theorem direct_cost {a : ℕ} {x y : ℝ} (h : (a:ℝ) ≤ N*low x y) :
    (directCost a : ℝ)/10^9 ≤ credit x y := by
  by_cases p : 10^10*N ≤ 3250686800*a
  · have ap : 0 < a := by norm_num [N] at p; omega
    have np : (0:ℝ) < N := by norm_num [N]
    have lt : (0:ℝ) < a := by exact_mod_cast ap
    have h' : (a:ℝ)/N ≤ low x y := by rw [div_le_iff₀ np, mul_comm]; exact h
    have q := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10) (div_pos lt np) h'
    have t := scaled (a:=3250686800*a-10^10*N) ap
    apply le_trans (div_le_div_of_nonneg_right t (by positivity : (0:ℝ) ≤ 10^9))
    apply le_trans _ ((sub_le_sub_left q 3.2506868).trans (le_max_left _ _))
    rw [Nat.cast_sub p]
    push_cast
    apply le_of_eq
    field_simp
    ring
  · rw [directCost,Nat.sub_eq_zero_of_le (le_of_not_ge p),Nat.zero_div,Nat.cast_zero,zero_div]
    exact positive _ _

theorem point_cost {i j : ℕ} {x y : ℝ}
    (si : i+1+1050 ≤ N) (sj : j+1+1050 ≤ N) (sk : N-i-j+1050 ≤ N)
    (a : band i (i+1) x) (b : band j (j+1) y)
    (c : band (N-i-j-2) (N-i-j) (1-x-y)) :
    (point i j : ℝ)/10^9 ≤ credit x y := by
  have n : (0:ℝ) ≤ N := by positivity
  have h : (D i j : ℝ) ≤ N*low x y := by
    unfold D low tmax
    simp only [Nat.cast_max,mul_max_of_nonneg _ _ n]
    exact max_le_max (direct_min (by omega) a) (max_le_max (direct_min (by omega) b)
      (direct_min (by omega) c))
  have t : (E i j : ℝ) ≤ N*high x y := by
    unfold E high tmax
    simp only [Nat.cast_max,mul_max_of_nonneg _ _ n]
    exact max_le_max h (max_le_max (shifted_min si a)
      (max_le_max (shifted_min sj b) (shifted_min sk c)))
  rw [point,Nat.cast_max,← max_div_div_right (by positivity : (0:ℝ) ≤ 10^9)]
  exact max_le (direct_cost h) (raised_cost t)
