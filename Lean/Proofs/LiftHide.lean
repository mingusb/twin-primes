module
public import LiftSplit

@[expose] public section


/-! A common transcript of n noisy observations, compatible both
with no constant term and with constant term one. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def agrees (s : Finset ℕ) (N : ℕ → ℕ) (n : ℕ) (r δ : ℝ) (g : ℝ → ℝ) :=
  ∀ i : ℕ, i < n → |g (r/2^i) - reading s N (r/2^i)| ≤ δ

def hides (n : ℕ) (P r δ : ℝ) : Prop :=
  ∃ (s : Finset ℕ) (A B : ℕ → ℕ) (g : ℝ → ℝ),
    0 ∈ s ∧ A 0 = 1 ∧ B 0 = 0 ∧
    (∑ j ∈ s, A j) = (∑ j ∈ s, B j) ∧ ((∑ j ∈ s, A j:ℕ):ℝ) ≤ P ∧
    agrees s A n r δ g ∧ agrees s B n r δ g

def hideCost (n : ℕ) (U : ℝ) := (∏ i ∈ range n, (1+2^i*U)) + (n:ℝ)/2

theorem hides_pair {n : ℕ} {r U δ P : ℝ} (a : 0 < r) (b : r ≤ 1)
    (l : 1/r ≤ U) (d : r/4 ≤ δ) (p : hideCost n U ≤ P) :
    hides n P r δ := by
  let f := coefs (1/r) n
  let c := nearest f
  let s := range (n+2)
  let A := plusBins n c
  let B := minusBins n c
  let g t := (reading s A t + reading s B t)/2
  have e : f 0 = 1 := coef_zero _ _
  have z : ∀ j, 0 ≤ f j := coef_pos (by positivity) _
  have y : c 0 = 1 := nearest_one e
  obtain ⟨C,D⟩ := split_counts n c
  obtain ⟨F,G⟩ := split_constant n y
  have Q : ∀ i < n, |reading s A (r/2^i) - reading s B (r/2^i)| ≤ 2*δ := by
    intro i h
    have v : r/2^i ≤ r := div_le_self a.le (one_le_pow₀ (by norm_num))
    have o := nearest_reading z e (by positivity) (v.trans b) (vanishes a h)
    rw [show reading s A _ - reading s B _ = _ from split_readings n c (r/2^i)]
    exact o.trans (by linarith only [d,v])
  refine ⟨s,A,B,g,mem_range.mpr (by omega),F,G,C.trans D.symm,?_,?_,?_⟩
  · rw [C,Nat.cast_sum]
    exact (nearest_population z e).trans
      ((add_le_add (total_coef (by positivity) l n) le_rfl).trans p)
  · intro i h
    unfold g
    rw [abs_le]
    obtain ⟨u,v⟩ := abs_le.mp (Q i h)
    constructor <;> linarith only [u,v]
  intro i h
  unfold g
  rw [abs_le]
  obtain ⟨u,v⟩ := abs_le.mp (Q i h)
  constructor <;> linarith only [u,v]

theorem six_budget : hideCost 6 8 = 10880317308 := by
  norm_num [hideCost,prod_range_succ]

theorem six :
    hides 6 51282051282 (ratioRate (10^12)) (1/20) := by
  obtain ⟨u,v⟩ := trillion_rate
  have p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) u
  apply hides_pair p (v.trans (by norm_num)) (U:=8)
  · rw [div_le_iff₀ p]
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mp u
  · exact (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)
  rw [six_budget]
  norm_num



end
end GapTwo.Lift
