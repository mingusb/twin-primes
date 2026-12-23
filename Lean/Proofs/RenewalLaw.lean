module
public import TiltAggregate

@[expose] public section


/-! Construct the list density in units of the cutoff. Interval n
requires only n iterations. The limiting object stabilizes pointwise
on every bounded interval, with no appeal to a convergence assumption. -/
namespace PrimeWindows.Gap.Renewal.Buchstab
open Real Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1000000

def stage : ℕ → ℝ → ℝ
  | 0, t => 1 / max 1 t
  | n+1, t => (1 + ∫ s in (1:ℝ)..max 1 (t-1), stage n s) / max 1 t

theorem finite (n : ℕ) : Continuous (stage n) := by
  have h (x : ℝ) : max 1 x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  induction n with
  | zero =>
    rw [show stage 0 = fun t => 1 / max 1 t by funext x; rw [stage]]
    have ct : Continuous (fun t : ℝ => max 1 t) := by fun_prop
    exact (continuous_const (y := (1:ℝ))).div ct h
  | succ n ih =>
    have k := intervalIntegral.continuous_primitive
      (μ:=volume) (fun a b => ih.intervalIntegrable a b) 1
    rw [show stage (n+1) = fun t =>
      (1 + ∫ s in (1:ℝ)..max 1 (t-1), stage n s) / max 1 t by funext x; rw [stage]]
    exact (continuous_const.add (k.comp (continuous_const.max
      (continuous_id.sub continuous_const)))).div (continuous_const.max continuous_id) h

theorem nonneg (n : ℕ) (x : ℝ) : 0 ≤ stage n x := by
  induction n generalizing x with
  | zero => rw [stage]; positivity
  | succ n ih =>
    rw [stage]
    have h := intervalIntegral.integral_nonneg (μ:=volume) (le_max_left 1 (x-1))
      (fun y _ => ih y)
    exact div_nonneg (add_nonneg zero_le_one h) (le_trans zero_le_one (le_max_left ..))

theorem base (n : ℕ) {t : ℝ} (h : t ≤ 2) : stage n t = 1 / max 1 t := by
  cases n with
  | zero => rfl
  | succ n => rw [stage,max_eq_left (show t-1 ≤ 1 by linarith),intervalIntegral.integral_same,add_zero]

theorem stable (n m : ℕ) (nm : n ≤ m) {x : ℝ} (hi : x ≤ n+2) :
    stage m x = stage n x := by
  induction n generalizing m x with
  | zero =>
    have h : x ≤ 2 := by simpa using hi
    rw [base m h,base 0 h]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have w : (∫ s in (1:ℝ)..max 1 (x-1), stage m s) =
          ∫ s in (1:ℝ)..max 1 (x-1), stage n s := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (le_max_left ..)]
        intro s hs
        apply ih m (by omega)
        apply hs.2.trans
        push_cast at hi
        exact max_le (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) (by linarith)
      rw [stage,stage,w]

def density (x : ℝ) := stage ⌈x⌉₊ x

theorem at_stage (n : ℕ) {x : ℝ} (hi : x ≤ n+2) : density x = stage n x := by
  have h := Nat.le_ceil x
  exact (stable ⌈x⌉₊ (max ⌈x⌉₊ n) (le_max_left ..) (by linarith : x ≤ (⌈x⌉₊:ℝ)+2)).symm.trans
    (stable n _ (le_max_right ..) hi)

theorem continuous_density : Continuous density := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (finite ⌈x⌉₊).continuousAt.congr
  filter_upwards [Iio_mem_nhds (show x < (⌈x⌉₊:ℝ)+2 by linarith only [Nat.le_ceil x])]
    with y hy
  exact (at_stage _ (le_of_lt hy)).symm

theorem density_law : Law density := by
  refine ⟨fun a b _ _ => continuous_density.intervalIntegrable a b,?_,?_⟩
  · intro x hx
    rw [density,base _ hx.2,max_eq_right hx.1]
  intro x hx
  let n := ⌈x⌉₊
  have le : x ≤ (n:ℝ) := Nat.le_ceil x
  have k : (∫ t in (1:ℝ)..x-1, density t) = ∫ t in (1:ℝ)..x-1, stage n t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show 1 ≤ x-1 by linarith)]
    intro t ht
    exact at_stage _ (by linarith only [ht.2,le])
  rw [at_stage (n+1) (by push_cast;linarith : x ≤ (↑(n+1:ℕ):ℝ)+2),stage,
      max_eq_right (show 1 ≤ x-1 by linarith),max_eq_right (show 1 ≤ x by linarith),k,
      mul_div_cancel₀ _ (by linarith : x ≠ 0)]

#print axioms density_law
end
end PrimeWindows.Gap.Renewal.Buchstab
