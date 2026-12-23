import SharpFive
import ThinSeries

/-! Sum the polynomially weighted geometric tail by telescoping.
No choice of truncation or uncomputed constant enters the leading bound. -/
namespace GapTwo.Sharp
open Strip Finset Filter Real Classical
noncomputable section

def G (u : ℝ) (j : ℕ) :=
  u^j * (((j:ℝ)+11)*(j+1)*(1-u)^2 + (2*j+13)*u*(1-u) + 2*u^2) / (1-u)^3

def term (u : ℝ) (j : ℕ) := ((j:ℝ)+11)*(j+1)*u^j
def costCurve (u : ℝ) := 5 * u^2 * (11-9*u) / (1-u)^3

theorem step {u : ℝ} (b : u < 1) (j : ℕ) :
    term u j = G u j - G u (j+1) := by
  have h : 0 < 1-u := by linarith
  unfold G term
  rw [pow_succ]
  push_cast
  field_simp
  ring

theorem series {u : ℝ} (a : 0 ≤ u) (b : u < 1) (n : ℕ) :
    (∑ j ∈ range n, term u j) ≤ (11-9*u) / (1-u)^3 := by
  have t : 0 ≤ G u n := by
    have h := sub_pos.mpr b
    unfold G
    positivity
  simp_rw [step b]
  rw [sum_range_sub',G]
  exact (sub_le_self _ t).trans_eq (by push_cast;ring)

def charge (r : ℝ) (X k : ℕ) := ((Thin.exactCount X k).card:ℝ) * Thin.fine r k

theorem gather {r : ℝ} (a : 0 ≤ r) (X : ℕ) :
    ((Soft.twins X).card:ℝ) - Soft.score r X ≤
      ∑ j ∈ range (Thin.stop X), charge r X (j+3) := by
  rw [Thin.decomposition]
  have t : (∑ k ∈ range (Thin.stop X), charge r X k) ≤
      ∑ k ∈ range (3 + Thin.stop X), charge r X k := by
    rw [add_comm,Finset.sum_range_add]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro k _
    unfold charge Thin.fine
    positivity
  rw [Finset.sum_range_add] at t
  have v : (∑ k ∈ range 3, charge r X k) = 0 := by
    apply sum_eq_zero
    intro k m
    simp [charge,Thin.fine,Nat.sub_eq_zero_of_le (by have := mem_range.mp m;omega : k ≤ 2)]
  rw [v,zero_add] at t
  simpa only [add_comm 3,charge] using t

theorem all_scores : ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r * Drift.scale X < 1 →
    ((Soft.twins X).card:ℝ) - Soft.score r X ≤ costCurve (r*Drift.scale X) * size X := by
  filter_upwards [five,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X f l
  intro r a b
  let u := r*Drift.scale X
  have up : 0 ≤ u := mul_nonneg a l.le
  have zp : 0 ≤ size X := by unfold size; positivity
  have t (j : ℕ) : charge r X (j+3) ≤ 5 * size X * u^2 * term u j := by
    have q : Thin.exactCount X (j+3) ⊆ Tail.few X (j+3) := fun _ m =>
      mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.le⟩
    have v := (Nat.cast_le.mpr (card_le_card q)).trans (f _ (by omega))
    refine (mul_le_mul_of_nonneg_right v (by unfold Thin.fine;positivity :
      0 ≤ Thin.fine r (j+3))).trans_eq ?_
    rw [Thin.fine,show j+3-2=j+1 by omega,show j+3-1=j+2 by omega,term]
    unfold u
    push_cast
    ring
  refine ((gather a X).trans (sum_le_sum (fun j _ => t j))).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (series up b (Thin.stop X)) (by positivity)).trans_eq
    (by unfold costCurve u;ring)

#print axioms series
#print axioms all_scores
end
end GapTwo.Sharp
