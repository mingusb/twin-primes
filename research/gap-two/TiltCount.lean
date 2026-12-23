import TiltUniform

/-! One bound for every factor count. Here j is one less than
the largest allowed number of prime factors, with multiplicity. -/
namespace GapTwo.Tilt
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def span (j : ℕ) : ℝ := max 4.001 ((j:ℝ)+1)
def rate (j X : ℕ) : ℝ := min 1 ((j:ℝ) / Drift.scale X)
def budget (j X : ℕ) := 1.4 * span j * exp (rate j X * Drift.scale X) / (rate j X)^j
def limitCount (j X : ℕ) := min (1.001 * log X) (budget j X)

theorem weighted : ∀ᶠ X : ℕ in atTop, ∀ j : ℕ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    ((Tail.few X (j+1)).card:ℝ) * r^j ≤ 1.4 * span j * exp (r*Drift.scale X) * Sharp.size X := by
  filter_upwards [uniform,eventually_gt_atTop 1] with X g x
  intro j r a b
  have d : 4.001 ≤ span j := le_max_left _ _
  have v : (j:ℝ)+1 ≤ span j := le_max_right _ _
  have m : 0 < span j := by linarith
  refine g j (span j) d (max_le (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    (by linarith [Nat.cast_nonneg (α:=ℝ) j])) _ (filter_subset _ _) ?_ r a b
  intro p t
  obtain ⟨i,h⟩ := mem_filter.mp t
  have l := (mem_Ioc.mp (mem_filter.mp i).1).1
  have e : 1/span j * ((j+1:ℕ):ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ m]
    push_cast
    simpa using v
  have q := Thin.omitted x e (by positivity) (by omega : X < p+2) h
  exact (Nat.le_of_lt_succ (lt_of_lt_of_le q h))

theorem positive {X : ℕ} (v : 0 < Drift.scale X) (j : ℕ) : 0 < (rate j X)^j := by
  by_cases u : j = 0
  · simp [u]
  unfold rate
  positivity

theorem all : ∀ᶠ X : ℕ in atTop, ∀ j : ℕ,
    ((Tail.few X (j+1)).card:ℝ) ≤ limitCount j X * Sharp.size X := by
  filter_upwards [weighted,many,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X b p l x
  intro j
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have xl := Real.log_pos xp
  rw [limitCount]
  rcases min_choice (1.001*log X) (budget j X) with e|e <;> rw [e]
  · obtain ⟨n,h⟩ := exists_nat_ge (Drift.scale X)
    have w := p n h 1 zero_le_one le_rfl
    rw [one_pow,mul_one,one_mul,Drift.scale,Real.exp_log xl] at w
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans w
  rw [budget,div_mul_eq_mul_div,le_div_iff₀ (positive l j)]
  exact b j _ (by unfold rate;positivity) (min_le_left _ _)

theorem below {j X : ℕ} (hj : 0 < j) (u : (j:ℝ) ≤ Drift.scale X) :
    budget j X = 1.4 * span j * (exp 1 * Drift.scale X / j)^j := by
  have p : 0 < (j:ℝ) := by positivity
  have l := p.trans_le u
  rw [budget,rate,min_eq_right ((div_le_iff₀ l).mpr (by simpa)),div_mul_cancel₀ _ l.ne',
    ←mul_one (j:ℝ), Real.exp_nat_mul, mul_one, div_pow,div_pow,mul_pow]
  field_simp

#print axioms all
#print axioms below
end
end GapTwo.Tilt
