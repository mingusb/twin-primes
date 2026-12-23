import Strip.JointCount
import Strip.TripleSeries
import Strip.SurvivorBound

/-! Combine all three analytic results in one kernel. The estimate is
uniform over the choice of sieve weights and the comparison share.
No estimate of the high-modulus signed sum or far share is assumed. -/
namespace Strip.Joint
open Filter Finset Classical
noncomputable section

theorem near_bound : ∀ᶠ X : ℕ in atTop,
    ((rows X).card:ℝ) ≤ 0.08000266684 * forecast X := by
  have log : Real.log (101/99) < 0.02000066671 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.02000066671) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have e := close_bound (0.08000266684 - 4 * Real.log (101/99)) (by linarith)
  rwa [add_sub_cancel] at e


theorem paid {θ : ℝ} (p : 0 ≤ θ) (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ,
      signedSupply X θ D - 0.304805786602 * forecast X ≤ possible X := by
  let e := 0.304805786602-4*Triple.mass
  have he : 0 < e/2 := by unfold e;linarith only [Triple.enclosed.2]
  filter_upwards [Triple.upper _ he,Survivor.lower p q he] with X cap supply
  intro D
  have k : (possible X:ℝ) + (Triple.target X).card = (Survivor.rows X).card := by
    exact_mod_cast decompose X
  specialize supply D
  unfold signedSupply
  unfold e at supply cap
  linarith only [supply,cap,k]

theorem room {X : ℕ} {θ : ℝ} (D : Finset ℕ → ℝ)
    (h : signedSupply X θ D - 0.304805786602 * forecast X ≤ possible X)
    {f : ℝ} (u : f ≤ 1) : score X θ f D ≤ score X θ 1 D := by
  have l := h.trans (Nat.cast_le.mpr (contain X))
  unfold score
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr u)]

theorem combined : Claim := by
  intro θ p q
  filter_upwards [paid p q,near_bound] with X lower upper
  intro D f _ u
  refine (room D (lower D) u).trans ?_
  have k : ((twinSet X).card:ℝ) + (rows X).card + far X = pool X := by
    exact_mod_cast partition X
  unfold score
  linarith only [k,upper]

/-- An arbitrarily late positive certificate gives a prime pair
beyond every bound. Positivity is a separate research problem. -/
theorem via_score {θ : ℝ} (p : 0 ≤ θ) (q : θ < 1/2)
    (h : ∀ B, ∃ X ≥ B, ∃ D f, 0 ≤ f ∧ f ≤ 1 ∧ 0 < score X θ f D) :
    ∀ b : ℕ, ∃ r : ℕ, b < r ∧ r.Prime ∧ (r+2).Prime := by
  obtain ⟨n,H⟩ := eventually_atTop.mp (combined θ p q)
  intro b
  obtain ⟨X,big,D,f,l,u,k⟩ := h (max n b)
  have m := k.trans_le (H X (by omega) D f l u)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (Nat.cast_pos.mp m)
  obtain ⟨s,t⟩ := mem_filter.mp hr
  exact ⟨r,lt_of_le_of_lt (by omega : b ≤ X) (mem_Ioc.mp s).1,t⟩

#print axioms near_bound
#print axioms paid
#print axioms combined
#print axioms via_score
end
end Strip.Joint
