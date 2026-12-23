import TwoMoments

namespace GapTwo.Moments
open Strip Filter Real Finset Classical
open ArithmeticFunction hiding log
noncomputable section

def ratioRate (X : ℕ) := 1 / (2 * Drift.scale X)
def passes (X : ℕ) := Soft.mass (ratioRate X) X < 2 * Soft.mass (ratioRate X/2) X
def passesScore (X : ℕ) := 3*Soft.mass (ratioRate X) X < 4*Soft.mass (ratioRate X/2) X
def arbitrarily (P : ℕ → Prop) := ∀ N : ℕ, ∃ X ≥ N, P X

theorem unbounded_test (h : arbitrarily passes) : Shared.Goal := by
  obtain ⟨m,w⟩ := eventually_atTop.mp (Drift.scale_limit.eventually (eventually_gt_atTop 0))
  apply unbounded
  intro N
  obtain ⟨X,b,d⟩ := h (max m N)
  have t := w X ((le_max_left _ _).trans b)
  exact ⟨X,(le_max_right _ _).trans b,ratioRate X,by unfold ratioRate; positivity,d⟩

theorem unbounded_score (h : arbitrarily passesScore) : Shared.Goal := by
  obtain ⟨m,w⟩ := eventually_atTop.mp (Drift.scale_limit.eventually (eventually_gt_atTop 0))
  apply unbounded_test
  intro N
  obtain ⟨X,b,d⟩ := h (max m N)
  have t := w X ((le_max_left _ _).trans b)
  have p : 0 ≤ ratioRate X := by unfold ratioRate; positivity
  have z : 0 ≤ Soft.mass (ratioRate X) X := by unfold Soft.mass Tail.total;apply sum_nonneg;intros;positivity
  exact ⟨X,(le_max_right _ _).trans b,by unfold passes; unfold passesScore at d;linarith⟩

def totalOn (A : Finset ℕ) (r : ℝ) := ∑ p ∈ A, r^(cardFactors (p+2)-1)

theorem all_intervals (A : Finset ℕ) {r : ℝ} (p : 0 ≤ r) :
    2 * totalOn A (r/2) - totalOn A r ≤ ((A.filter fun n => (n+2).Prime).card:ℝ) := by
  rw [totalOn,totalOn,←sum_boole,Finset.mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro n _
  have v := cardFactors_pos_iff_one_lt.mpr (show 1 < n+2 by omega)
  simp only [←cardFactors_eq_one_iff_prime]
  generalize cardFactors (n+2) = k at v ⊢
  by_cases h : k=1
  · subst k;norm_num
  rw [if_neg h,sub_nonpos,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (pow_nonneg p _)

theorem arbitrarily_long_empty (N w : ℕ) : ∃ a ≥ N, ∀ r : ℝ,
    ¬ totalOn ((Ioc a (a+w)).filter Nat.Prime) r <
        2*totalOn ((Ioc a (a+w)).filter Nat.Prime) (r/2) := by
  let m := N+w+2
  have q : 2 ≤ m := by unfold m; omega
  have b := Nat.self_le_factorial m
  have c : N ≤ m.factorial + 1 := by unfold m at *; omega
  refine ⟨m.factorial+1,c,?_⟩
  have z : (Ioc (m.factorial+1) (m.factorial+1+w)).filter Nat.Prime = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p v
    obtain ⟨u,t⟩ := mem_filter.mp v
    obtain ⟨l,h⟩ := mem_Ioc.mp u
    let d := p - m.factorial
    have y : 2 ≤ d := by unfold d; omega
    have e : d ≤ m := by unfold d;unfold m at *;omega
    have a := Nat.dvd_factorial (show d > 0 by omega) e
    have f := dvd_add a (dvd_refl d)
    rw [show m.factorial + d = p by unfold d;omega] at f
    rcases (Nat.dvd_prime t).mp f with s|s <;> omega
  simp [z,totalOn]

#print axioms all_intervals
#print axioms unbounded_test
#print axioms unbounded_score
#print axioms arbitrarily_long_empty
end
end GapTwo.Moments
