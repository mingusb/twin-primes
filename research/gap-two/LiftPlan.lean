import LiftExactSamples

/-! Sample planning is uniform in the interval and the population
ceiling. The triggering inequality is sufficient for every histogram. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem budget_possible {P R δ : ℝ} (p : 0 ≤ P) (u : 0 ≤ R) (v : R ≤ 1/2)
    (d : δ ≤ 1/20) : ∃ m : ℕ, budget m P R δ < 1/2 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one u (by linarith only [v])).mul_const P
  rw [zero_mul] at t
  obtain ⟨m,y⟩ := (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.174))).exists
  have l : miss m R ≤ R^m := (div_le_self (pow_nonneg u _) (one_le_pow₀ (by norm_num))).trans
    (pow_le_pow_of_le_one u (by linarith only [v]) (Nat.le_succ _))
  refine ⟨m,?_⟩
  rw [budget]
  change R^m*P < 0.174 at y
  linarith only [mul_le_mul_of_nonneg_right l p,stable m,
    mul_le_mul_of_nonneg_left d (sens_pos m).le,y]

theorem plan {P r : ℝ} (p : 0 ≤ P) (a : 0 < r) (b : r ≤ 1/5) :
    ∃ m : ℕ, budget m P r (1/20) < 1/2 ∧
      identifies (m+1) P r (1/20) ∧
      (∀ k < m, hides k P r (1/20) ∧ ¬identifies k P r (1/20)) := by
  have t : r ≤ 1/2 := by linarith only [b]
  have e := budget_possible p a.le t (le_refl (1/20))
  refine ⟨Nat.find e,Nat.find_spec e,identifies_of_budget a.le le_rfl t (Nat.find_spec e),?_⟩
  intro k h
  have f := failed_budget a b (le_of_not_gt (Nat.find_min e h))
  exact ⟨f,not_identifies f le_rfl⟩

theorem count_correct {X m : ℕ} {r R P δ : ℝ} {g : ℝ → ℝ}
    (p : ((primes X).card:ℝ) ≤ P) (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (u : budget m P R δ < 1/2) (h : accurate X m r δ g) :
    |centre m R P (extrapolate g m r) - ((Soft.twins X).card:ℝ)| < 1/2 := by
  rw [←bin_zero]
  exact lt_of_le_of_lt (offset (s:=bins X) (N:=countAt X) (mem_insert_self _ _)
    (by rwa [bin_count]) a b c (fun i v => by rw [bin_reading];exact h i v)) u

theorem threshold {T : ℕ} {z : ℝ} (h : |z - (T:ℝ)| < 1/2) : 1/2 < z ↔ 0 < T := by
  obtain ⟨u,v⟩ := abs_lt.mp h
  constructor
  · intro b
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,Nat.cast_zero] at v
    linarith only [b,v]
  intro b
  have t : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast b
  linarith only [u,t]

theorem auto_goal (m : ℕ → ℕ) (R P δ : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (settings : ∀ X ≥ 16, ((primes X).card:ℝ) ≤ P X ∧ ratioRate X ≤ R X ∧
      R X ≤ 1/2 ∧ budget (m X) (P X) (R X) (δ X) < 1/2 ∧
      accurate X (m X) (ratioRate X) (δ X) (g X)) :
    arbitrarily (fun X => 1/2 < centre (m X) (R X) (P X)
      (extrapolate (g X) (m X) (ratioRate X))) ↔ Shared.Goal := by
  rw [←unbounded]
  have e (X : ℕ) (l : 16 ≤ X) :
      1/2 < centre (m X) (R X) (P X) (extrapolate (g X) (m X) (ratioRate X)) ↔ testAt X := by
    obtain ⟨p,b,c,h,y⟩ := settings X l
    rw [single l]
    exact threshold (count_correct p (half_rate l).1.le b c h y)
  constructor
  · intro a N
    obtain ⟨X,l,w⟩ := a (16+N)
    exact ⟨X,by omega,(e X (by omega)).mp w⟩
  intro a N
  obtain ⟨X,l,w⟩ := a (16+N)
  exact ⟨X,by omega,(e X (by omega)).mpr w⟩

#print axioms plan
#print axioms count_correct
#print axioms auto_goal
end
end GapTwo.Lift
