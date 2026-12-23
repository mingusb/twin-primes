import LiftPatch

/-! A limitation shared by all methods that use only noisy readings
and necessary histogram constraints. No new list of primes is asserted. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

/-- Use even the exact population and the first K composite columns.
Allow changes only in degrees that actually occur, plus degree zero. -/
def Fits (X n K : ℕ) (δ : ℝ) (H : ℕ → ℕ) : Prop :=
  (∑ j ∈ bins X, H j) = (primes X).card ∧
  (∀ j, 0 < j → (j ≤ K ∨ countAt X j = 0) → H j = countAt X j) ∧
  ∀ i < n, |Soft.mass (ratioRate X/2^i) X - reading (bins X) H (ratioRate X/2^i)| ≤ δ

theorem ambiguity_of_transfer (n K : ℕ) {W : ℕ → ℝ}
    (v : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, |D| ≤ c*W X →
      ∃ s J w, Transfer X (K+1) n s J w D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    ∀ T : ℕ, |((Soft.twins X).card:ℝ) - T| ≤ c*W X →
      ∃ H, Fits X n K (ratioRate X^K) H ∧ H 0 = T := by
  obtain ⟨c,p,h⟩ := v
  refine ⟨c,p,?_⟩
  have m := rate_zero.const_mul (n:ℝ)
  rw [mul_zero] at m
  filter_upwards [h,rate_small,m.eventually (gt_mem_nhds zero_lt_one)] with X f r b
  intro T l
  rw [←bin_zero] at l
  obtain ⟨s,J,w,g⟩ := f _ l
  obtain ⟨H,u,v,e,q⟩ := perturb (by omega) r g
  refine ⟨H,⟨v,fun j a d => e j a (by omega),?_⟩,u⟩
  intro i a
  obtain ⟨A,B⟩ := q i a
  rw [abs_of_nonneg A]
  refine B.trans ?_
  rw [pow_succ',←mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg r.1.le _) b.le

theorem ambiguity (n K : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    ∀ T : ℕ, |((Soft.twins X).card:ℝ) - T| ≤ c*hurdle X →
      ∃ H, Fits X n K (ratioRate X^K) H ∧ H 0 = T := by
  exact ambiguity_of_transfer n K (exchange (K:=K+1) (by omega) n)

theorem ambiguity_power (n K : ℕ) {s A : ℝ} (h : s < 1) (a : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℕ,
      |((Soft.twins X).card:ℝ) - T| ≤ A*(X:ℝ)^s →
      ∃ H, Fits X n K (ratioRate X^K) H ∧ H 0 = T := by
  obtain ⟨c,p,u⟩ := ambiguity n K
  filter_upwards [u,hurdle_gt_power h (div_pos a p)] with X d b
  rw [div_mul_eq_mul_div,div_lt_iff₀ p,mul_comm (hurdle X)] at b
  exact fun T v => d T (v.trans b.le)

theorem certificate_cost (n K : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    (∀ H, Fits X n K (ratioRate X^K) H → 0 < H 0) →
    c*hurdle X < ((Soft.twins X).card:ℝ) := by
  obtain ⟨c,p,u⟩ := ambiguity n K
  refine ⟨c,p,?_⟩
  filter_upwards [u] with X e
  intro b
  by_contra! l
  obtain ⟨H,f,v⟩ := e 0 (by simpa using l)
  exact (b H f).ne' v

theorem uncertainty (n K : ℕ) {s A : ℝ} (h : s < 1) (a : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ A*(X:ℝ)^s →
      ∃ H, Fits X n K (ratioRate X^K) H ∧ H 0 = (Soft.twins X).card + D := by
  filter_upwards [ambiguity_power n K h a] with X b
  intro D d
  exact b _ (by simpa using d)

#print axioms ambiguity
#print axioms ambiguity_power
#print axioms certificate_cost
#print axioms uncertainty
end
end GapTwo.Lift
