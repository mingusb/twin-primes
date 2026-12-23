import GapRenewal

namespace Calculator.Linear
open Real Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1600000

def seed (b : Bool) : ℝ := if b then 2 else 0

def stage : ℕ → Bool → ℝ → ℝ
  | 0, b, t => seed b / max 1 t
  | n+1, b, t => (seed b + ∫ s in (1:ℝ)..max 1 (t-1), stage n (!b) s) / max 1 t

theorem finite (n : ℕ) (b : Bool) : Continuous (stage n b) := by
  have h (x : ℝ) : max 1 x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  induction n generalizing b with
  | zero =>
    rw [show stage 0 b = fun t => seed b / max 1 t by funext x; rw [stage]]
    have ct : Continuous (fun t : ℝ => max 1 t) := by fun_prop
    exact (continuous_const (y := seed b)).div ct h
  | succ n ih =>
    have k := intervalIntegral.continuous_primitive
      (μ:=volume) (fun u v => (ih (!b)).intervalIntegrable u v) 1
    rw [show stage (n+1) b = fun t =>
      (seed b + ∫ s in (1:ℝ)..max 1 (t-1), stage n (!b) s) / max 1 t by funext x; rw [stage]]
    exact (continuous_const.add (k.comp (continuous_const.max
      (continuous_id.sub continuous_const)))).div (continuous_const.max continuous_id) h

theorem nonneg (n : ℕ) (b : Bool) (x : ℝ) : 0 ≤ stage n b x := by
  induction n generalizing x b with
  | zero => cases b <;> norm_num [stage,seed]; positivity
  | succ n ih =>
    rw [stage]
    have h := intervalIntegral.integral_nonneg (μ:=volume) (le_max_left 1 (x-1))
      (fun y _ => ih (!b) y)
    exact div_nonneg (add_nonneg (by cases b <;> norm_num [seed]) h) (le_trans zero_le_one (le_max_left ..))

theorem base (n : ℕ) (b : Bool) {t : ℝ} (h : t ≤ 2) : stage n b t = seed b / max 1 t := by
  cases n with
  | zero => rfl
  | succ n => rw [stage,max_eq_left (show t-1 ≤ 1 by linarith),intervalIntegral.integral_same,add_zero]

theorem stable (n m : ℕ) (b : Bool) (nm : n ≤ m) {x : ℝ} (hi : x ≤ n+2) :
    stage m b x = stage n b x := by
  induction n generalizing m b x with
  | zero =>
    have h : x ≤ 2 := by simpa using hi
    rw [base m b h,base 0 b h]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have w : (∫ s in (1:ℝ)..max 1 (x-1), stage m (!b) s) =
          ∫ s in (1:ℝ)..max 1 (x-1), stage n (!b) s := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (le_max_left ..)]
        intro s hs
        apply ih m (!b) (by omega)
        apply hs.2.trans
        push_cast at hi
        exact max_le (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) (by linarith)
      rw [stage,stage,w]

def sieve (b : Bool) (x : ℝ) := stage ⌈x⌉₊ b x

theorem at_stage (n : ℕ) (b : Bool) {x : ℝ} (hi : x ≤ n+2) : sieve b x = stage n b x := by
  have h := Nat.le_ceil x
  exact (stable ⌈x⌉₊ (max ⌈x⌉₊ n) b (le_max_left ..) (by linarith : x ≤ (⌈x⌉₊:ℝ)+2)).symm.trans
    (stable n _ b (le_max_right ..) hi)

theorem smooth (b : Bool) : Continuous (sieve b) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (finite ⌈x⌉₊ b).continuousAt.congr
  filter_upwards [Iio_mem_nhds (show x < (⌈x⌉₊:ℝ)+2 by linarith only [Nat.le_ceil x])]
    with y hy
  exact (at_stage _ b (le_of_lt hy)).symm


theorem start (b : Bool) {x : ℝ} (h : x ≤ 2) : sieve b x = seed b / max 1 x :=
  base _ _ h

theorem pos (b : Bool) (x : ℝ) : 0 ≤ sieve b x := nonneg _ _ _

theorem decompose (b : Bool) {x : ℝ} (hx : 2 ≤ x) :
    x*sieve b x = seed b + ∫ t in (1:ℝ)..x-1, sieve (!b) t := by
  let n := ⌈x⌉₊
  have le : x ≤ (n:ℝ) := Nat.le_ceil x
  have k : (∫ t in (1:ℝ)..x-1, sieve (!b) t) = ∫ t in (1:ℝ)..x-1, stage n (!b) t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show 1 ≤ x-1 by linarith)]
    intro t ht
    exact at_stage _ _ (by linarith only [ht.2,le])
  rw [at_stage (n+1) b (by push_cast;linarith : x ≤ (↑(n+1:ℕ):ℝ)+2), stage,
      max_eq_right (show 1 ≤ x-1 by linarith),max_eq_right (show 1 ≤ x by linarith),k,
      mul_div_cancel₀ _ (by linarith : x ≠ 0)]

abbrev upper := sieve true
abbrev lower := sieve false
theorem early {x : ℝ} (h : x ≤ 2) : lower x = 0 := by simp [lower,start _ h,seed]
theorem first {x : ℝ} (h : x ∈ Icc (1:ℝ) 3) : upper x = 2/x := by
  by_cases a : x ≤ 2
  · rw [upper,start _ a, max_eq_right h.1]; rfl
  have e := decompose true (le_of_not_ge a)
  have k : (∫ t in (1:ℝ)..x-1, lower t) = ∫ _ in (1:ℝ)..x-1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show 1 ≤ x-1 by linarith)]
    exact fun t ht => early (by linarith [h.2,ht.2])
  change x*upper x = 2+ ∫ t in (1:ℝ)..x-1, lower t at e
  rw [k] at e
  simp only [intervalIntegral.integral_zero, add_zero] at e
  exact (eq_div_iff (by linarith)).mpr (by rw [mul_comm,e])

#print axioms first
