module
public import LiftGoal

@[expose] public section


/-! Conditioning of the extrapolation. The estimate below is uniform in
depth, and only the m+1 actual sample locations need to be controlled. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
noncomputable section

def extrapolate (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => f t
  | m+1, t => (2^(m+1)*extrapolate f m (t/2) - extrapolate f m t)/(2^(m+1)-1)

theorem normalize (m X : ℕ) (t : ℝ) :
    extrapolate (fun z => Soft.mass z X) m t = (-1:ℝ)^m * raw m t X / gain m := by
  induction m generalizing t with
  | zero => simp [extrapolate,raw,gain]
  | succ m ih =>
    have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
    have p : 0 < (2:ℝ)^(m+1) - 1 := (by positivity : 0 < (2:ℝ)^m).trans_le (step m)
    rw [extrapolate,ih,ih,raw,gain,pow_succ (-1:ℝ)]
    field_simp
    ring

theorem odd (d X : ℕ) (t : ℝ) :
    extrapolate (fun z => Soft.mass z X) (2*d+1) t = value d t X / gain (2*d+1) := by
  rw [normalize,pow_succ (-1:ℝ),pow_mul]
  norm_num [value]

def sensitivity : ℕ → ℝ
  | 0 => 1
  | m+1 => (2^(m+1)+1)/(2^(m+1)-1)*sensitivity m

theorem sens_pos (m : ℕ) : 0 < sensitivity m := by
  induction m with
  | zero => norm_num [sensitivity]
  | succ m ih =>
    have p : 0 < (2:ℝ)^(m+1) - 1 := (by positivity : 0 < (2:ℝ)^m).trans_le (step m)
    rw [sensitivity]
    positivity

def envelope (m : ℕ) := (2^m+1)/(2^m-1) * sensitivity m

theorem tighter {m : ℕ} (p : 0 < m) : envelope (m+1) ≤ envelope m := by
  have w := sens_pos m
  have u : 0 < (2:ℝ)^m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) p.ne')
  have q : 0 < (2:ℝ)^m*2 - 1 := by linarith
  rw [envelope,envelope,sensitivity,pow_succ]
  field_simp
  linarith only

theorem stable (m : ℕ) : sensitivity m ≤ 8.26 := by
  by_cases l : m ≤ 3
  · interval_cases m <;> norm_num [sensitivity]
  have v : 0 < (2:ℝ)^m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have z : sensitivity m ≤ envelope m := by
    exact le_mul_of_one_le_left (sens_pos _).le ((one_le_div v).mpr (by linarith))
  apply z.trans
  have b : 4 ≤ m := by omega
  clear z v l
  induction m, b using Nat.le_induction with
  | base => norm_num [envelope,sensitivity]
  | succ n h ih => exact (tighter (m:=n) (by omega)).trans ih

theorem propagated (f g : ℝ → ℝ) (m : ℕ) (r δ : ℝ)
    (h : ∀ j : ℕ, j ≤ m → |f (r/2^j) - g (r/2^j)| ≤ δ) :
    |extrapolate f m r - extrapolate g m r| ≤ sensitivity m * δ := by
  induction m generalizing r with
  | zero => simpa [extrapolate,sensitivity] using h 0 le_rfl
  | succ m ih =>
    have l := ih (r/2) (fun j v => by
      rw [div_div,←pow_succ']
      exact h (j+1) (by omega))
    have u := ih r (fun j v => h j (by omega))
    have p : 0 < (2:ℝ)^(m+1) - 1 := (by positivity : 0 < (2:ℝ)^m).trans_le (step m)
    rw [extrapolate,extrapolate,←sub_div,abs_div,abs_of_pos p,sensitivity,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right p]
    rw [show ∀ a b c d : ℝ, 2^(m+1)*a-b-(2^(m+1)*c-d) =
      2^(m+1)*(a-c)-(b-d) by intros;ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(m+1))]
    linarith only [u,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2:ℝ)^(m+1))]

#print axioms odd
#print axioms stable
#print axioms propagated
end
end GapTwo.Lift
