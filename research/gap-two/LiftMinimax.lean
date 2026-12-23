import LiftPrice

/-! Uniform upper and lower bounds for the same measurement problem.
The decision problem is weaker than exact recovery. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def identifies (n : ℕ) (P r δ : ℝ) : Prop :=
  ∀ (s u : Finset ℕ) (A B : ℕ → ℕ) (g : ℝ → ℝ),
    0 ∈ s → 0 ∈ u →
    ((∑ j ∈ s, A j:ℕ):ℝ) ≤ P → ((∑ j ∈ u, B j:ℕ):ℝ) ≤ P →
    agrees s A n r δ g → agrees u B n r δ g → A 0 = B 0

def budget (m : ℕ) (P R δ : ℝ) := sensitivity m * δ + miss m R * P / 2

theorem identifies_of_budget {P r R δ : ℝ} {m : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2) (e : budget m P R δ < 1/2) :
    identifies (m+1) P r δ := by
  intro s u A B g h j p q v w
  obtain ⟨l,t⟩ := abs_lt.mp ((offset h p a b c (fun i k => v i (by omega))).trans_lt e)
  obtain ⟨f,y⟩ := abs_lt.mp ((offset j q a b c (fun i k => w i (by omega))).trans_lt e)
  have I : (A 0:ℝ) < (B 0:ℝ) + 1 := by linarith only [l,y]
  have J : (B 0:ℝ) < (A 0:ℝ) + 1 := by linarith only [f,t]
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast I)) (Nat.le_of_lt_succ (by exact_mod_cast J))

theorem not_identifies {P r δ : ℝ} {n k : ℕ} (w : hides n P r δ) (p : k ≤ n) :
    ¬ identifies k P r δ := by
  obtain ⟨s,A,B,g,j,h,y,e,v,l,u⟩ := w
  intro m
  have t := m s s A B g j j v (by rwa [←e]) (fun i d => l i (by omega)) (fun i d => u i (by omega))
  omega

theorem one_step {r : ℝ} (a : 0 < r) (b : r ≤ 1/5) (n : ℕ) :
    budget n (hideCost n (1/r)) r (1/20) < 1/2 := by
  rw [budget]
  have l : miss n r * hideCost n (1/r) ≤ 3*(r/2^n) := by
    rw [←vol_price a,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hide_price a b n) (by unfold miss;positivity)
  by_cases q : n ≤ 1
  · interval_cases n <;> norm_num [sensitivity] at l ⊢ <;> linarith only [l,b]
  have t : (4:ℝ) ≤ 2^n := (by norm_num : (4:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have d : r/2^n ≤ 1/20 := (div_le_iff₀ (by positivity)).mpr (by linarith only [t,b])
  linarith only [stable n,l,d]

theorem failed_budget {r P : ℝ} {n : ℕ} (a : 0 < r) (b : r ≤ 1/5)
    (v : 1/2 ≤ budget n P r (1/20)) : hides n P r (1/20) := by
  refine hides_pair a (by linarith only [b]) le_rfl (by linarith only [b]) ?_
  by_contra! h
  have m := mul_le_mul_of_nonneg_left h.le (show 0 ≤ miss n r by unfold miss;positivity)
  have w := one_step a b n
  unfold budget at v w
  linarith only [v,w,m]

theorem within_one {r P : ℝ} {n : ℕ} (a : 0 < r) (b : r ≤ 1/5)
    (v : 1/2 ≤ budget n P r (1/20)) (w : budget (n+1) P r (1/20) < 1/2) :
    hides n P r (1/20) ∧ identifies (n+2) P r (1/20) :=
  ⟨failed_budget a b v,identifies_of_budget a.le le_rfl (by linarith only [b]) w⟩

theorem seven_minimal :
    identifies 7 51282051282 (ratioRate (10^12)) (1/20) ∧
      ∀ k < 7, ¬identifies k 51282051282 (ratioRate (10^12)) (1/20) := by
  refine ⟨identifies_of_budget (le_trans (by norm_num) trillion_rate.1)
    trillion_rate.2 (by norm_num) (seven_budget.trans (by norm_num)),?_⟩
  exact fun _ h => not_identifies six (by omega)

#print axioms one_step
#print axioms failed_budget
#print axioms within_one
#print axioms seven_minimal
end
end GapTwo.Lift
