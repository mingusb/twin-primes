import MarginFloor
import PoolSurvivors

/-! Upper and lower constraints on the exact comparison, in the
same dyadic interval, at the rate chosen independently of its data. -/
namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def hurdle (X : ℕ) := forecast X / (6400*(Drift.scale X)^2)

theorem nontrivial {X : ℕ} {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) :
    ((Pool.survivors 2 X).card:ℝ) * (r^4/2) ≤ loss r X := by
  rw [←nsmul_eq_mul,←sum_const,loss,Tail.total]
  have z (p : ℕ) (_ : p ∈ primes X) (_ : p ∉ Pool.survivors 2 X) :
      0 ≤ deduction r (cardFactors (p+2)) :=
    nonnegative a _ (cardFactors_pos_iff_one_lt.mpr (by omega))
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) z)
  intro p m
  obtain ⟨_,l,u⟩ := mem_filter.mp m
  refine le_trans ?_ (rest a l)
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one a b (by omega)) (by norm_num)

theorem floor : ∀ᶠ X : ℕ in atTop,
    0 < hurdle X ∧ hurdle X ≤ loss (ratioRate X) X := by
  filter_upwards [Pool.eligible, Drift.scale_limit.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with X t l x
  have p := Moving.positive x
  have q : 0 < Drift.scale X := by linarith
  have a : 0 ≤ ratioRate X := by unfold ratioRate;positivity
  have b : ratioRate X ≤ 1 := (div_le_one (by positivity : 0 < 2*Drift.scale X)).mpr (by linarith)
  unfold hurdle
  refine ⟨by positivity,le_trans ?_ (nontrivial a b)⟩
  rw [ratioRate]
  field_simp
  linarith only [t]

theorem test : ∀ᶠ X : ℕ in atTop,
    ((Soft.twins X).card:ℝ) - 0.452 * Sharp.size X ≤ margin X ∧
    margin X ≤ ((Soft.twins X).card:ℝ) - hurdle X ∧ 0 < hurdle X := by
  filter_upwards [interval,floor] with X b f
  exact ⟨b.1, by rw [margin,identity];exact sub_le_sub_left f.2 _, f.1⟩

theorem required (w : arbitrarily passes) :
    ∀ N : ℕ, ∃ X ≥ N, hurdle X < ((Soft.twins X).card:ℝ) := by
  obtain ⟨k,g⟩ := eventually_atTop.mp floor
  intro N
  obtain ⟨X,h,t⟩ := w (max k N)
  exact ⟨X,(le_max_right _ _).trans h,
    (g _ ((le_max_left _ _).trans h)).2.trans_lt ((pass_iff X).mp t)⟩

theorem fails_if_sparse (h : ∀ᶠ X : ℕ in atTop, ((Soft.twins X).card:ℝ) ≤ hurdle X) :
    ¬ arbitrarily passes := by
  obtain ⟨n,t⟩ := eventually_atTop.mp h
  intro v
  obtain ⟨X,b,k⟩ := required v n
  exact k.not_ge (t X b)

theorem succeeds_if_dense (g : ∀ N : ℕ, ∃ X ≥ N,
    0.452 * Sharp.size X < ((Soft.twins X).card:ℝ)) : arbitrarily passes := by
  by_contra e
  obtain ⟨n,t⟩ := eventually_atTop.mp (failure_forces e)
  obtain ⟨X,h,u⟩ := g n
  exact u.not_ge (t X h)

#print axioms test
#print axioms required
#print axioms fails_if_sparse
#print axioms succeeds_if_dense
end
end GapTwo.Moments
