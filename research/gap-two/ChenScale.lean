import ChenErrors

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
noncomputable section

def edge (X : ℕ) (a : ℝ) := (Y X:ℝ)^a
def cutoff (X : ℕ) (a : ℝ) := Barrier.head (edge X a)
def level (X : ℕ) := edge X 0.499975
def base (X : ℕ) := cutoff X 0.1
def medium (X : ℕ) := band X 0.1 H

variable {a b : ℝ} {X Q : ℕ}

theorem yp0 (X : ℕ) : 0 < (Y X:ℝ) := lt_trans zero_lt_one (yp X)
theorem ep (X : ℕ) (a : ℝ) : 0 < edge X a := Real.rpow_pos_of_pos (yp0 X) _
theorem good (X : ℕ) (a : ℝ) : Tail.Good (cutoff X a) := Thin.good (ep X a).le
theorem elog (X : ℕ) (a : ℝ) : log (edge X a) = a * log (Y X) :=
  Real.log_rpow (yp0 X) _
theorem growth (p : 0 < a) : Tendsto (fun X => edge X a) atTop atTop :=
  (tendsto_power p).comp y_top

theorem y_ratio : Tendsto (fun X : ℕ => log (Y X) / log X) atTop (𝓝 1) := by
  have t := endpoint_ratio.div_const (3/11:ℝ)
  rw [div_self (by norm_num : (3/11:ℝ) ≠ 0)] at t
  apply t.congr'
  filter_upwards with X
  rw [Ordinary.endpoint,Real.log_rpow (by positivity),Y]
  push_cast
  ring

theorem w_ratio (p : 0 < a) :
    Tendsto (fun X : ℕ => Barrier.W (edge X a) * log X) atTop (𝓝 (Barrier.K/a)) := by
  have t := (Barrier.W_limit.comp (growth p)).div (y_ratio.const_mul a) (by positivity)
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 1] with X x
  have u := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have v := yl X
  change Barrier.W (edge X a) * log (edge X a) / (a * (log (Y X) / log X)) = _
  rw [elog]
  field_simp

def mass (X : ℕ) (a : ℝ) := Barrier.W (edge X a) * (primes X).card

theorem mass_ratio (p : 0 < a) :
    Tendsto (fun X => mass X a / forecast X) atTop (𝓝 (exp (-eulerMascheroniConstant)/a)) := by
  have c := positive_c₂
  have h := ((w_ratio p).mul band_limit).div_const (2*c₂)
  rw [mul_one,Barrier.K] at h
  convert h.congr' _ using 2
  · field_simp
  filter_upwards [eventually_gt_atTop 1] with X x
  have t := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have e : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  rw [forecast,mass]
  field_simp

def small (Q X : ℕ) : Prop := (Q:ℝ) ≤ (X:ℝ)^(0.00002:ℝ)

theorem support : ∀ᶠ X : ℕ in atTop, ∀ Q, small Q X →
    (Q:ℝ) * level X ≤ (X:ℝ)^(0.499999:ℝ) := by
  filter_upwards [power_gap (C:=4) (by norm_num : (0.499975:ℝ) < 0.499979),
      eventually_ge_atTop 1] with X l x
  intro Q u
  have h : level X ≤ 4*(X:ℝ)^(0.499975:ℝ) := by
    refine (Real.rpow_le_rpow (yp0 X).le (show (Y X:ℝ) ≤ 4*X by
      exact_mod_cast (show Y X ≤ 4*X by unfold Y; omega)) (by norm_num : (0:ℝ) ≤ 0.499975)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  refine (mul_le_mul u (h.trans l) (ep X 0.499975).le (by positivity)).trans ?_
  rw [←Real.rpow_add (by exact_mod_cast x : 0 < (X:ℝ))]
  norm_num

theorem inside {a : ℝ} (b : 0.00002 ≤ a) (x : 1 ≤ X) (u : Odd Q) (v : small Q X) :
    Q.primeFactors ⊆ cutoff X a := by
  intro q m
  obtain ⟨j,g,n⟩ := Nat.mem_primeFactors.mp m
  have o : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr u (even_iff_two_dvd.mpr g)
  refine (Barrier.head_iff (ep X a).le).mpr ⟨by have := j.two_le;omega,?_,j⟩
  exact ((Nat.cast_le.mpr (Nat.le_of_dvd (by omega : 0 < Q) g)).trans v).trans
    ((Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (show X ≤ Y X by unfold Y;omega))
      (by norm_num : (0:ℝ) ≤ 0.00002)).trans (Real.rpow_le_rpow_of_exponent_le (yp X).le b))

#print axioms mass_ratio
#print axioms support
#print axioms inside
end
end GapTwo.Chen
