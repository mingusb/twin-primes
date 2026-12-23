module
public import TiltSmooth
public import EveryCost

@[expose] public section


namespace GapTwo.Tilt
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def paid (r : ℝ) (X : ℕ) := ∑ p ∈ smooth X, r^(cardFactors (p+2)-1)
def series (j : ℕ) := width j * (1/2:ℝ)^j
def rest (j : ℕ) := (4*(j:ℝ)+20) * (1/2:ℝ)^j

theorem telescoping (n : ℕ) : (∑ j ∈ range n, series j) ≤ 20 := by
  have t (j : ℕ) : series j = rest j - rest (j+1) := by
    unfold series rest width
    rw [pow_succ]
    push_cast
    ring
  simp_rw [t]
  rw [sum_range_sub',show rest 0 = 20 by norm_num [rest]]
  exact sub_le_self _ (by unfold rest; positivity)

theorem gather {X : ℕ} (x : 1 < X) (r : ℝ) :
    paid r X = ∑ j ∈ range (Thin.stop X), ((atoms X j).card:ℝ) * r^(j+1) := by
  have h : ∀ p ∈ smooth X, cardFactors (p+2)-2 ∈ range (Thin.stop X) := by
    intro p m
    have b := (mem_filter.mp m).1
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans
      (single_le_sum (f:=fun q => cardFactors (q+2)) (fun _ _ => Nat.zero_le _) b)))
  have k (p : ℕ) (m : p ∈ smooth X) : 2 ≤ cardFactors (p+2) := by
    obtain ⟨b,c⟩ := mem_filter.mp m
    have u := (mem_Ioc.mp (mem_filter.mp b).1).1
    by_contra! e
    exact (Thin.omitted x (by norm_num : (1:ℝ)/4.001 * ((1:ℕ):ℝ) ≤ 1)
      (by norm_num) (by omega : X < p+2) (by omega)).not_ge c
  rw [paid,←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro j _
  have f : (smooth X).filter (fun p => cardFactors (p+2)-2 = j) = atoms X j := by
    apply filter_congr
    intro p m
    have := k p m
    omega
  rw [f,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro p m
  rw [(mem_filter.mp m).2,show j+2-1=j+1 by omega]

theorem spill : ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1/2 →
    paid r X ≤ 28*r * exp (2*r*Drift.scale X) * Sharp.size X := by
  filter_upwards [uniform,eventually_gt_atTop 1] with X e x
  intro r a b
  let B := 1.4*r*exp (2*r*Drift.scale X)*Sharp.size X
  have pos : 0 ≤ B := by unfold B Sharp.size; positivity
  have t (j : ℕ) : ((atoms X j).card:ℝ) * r^(j+1) ≤ B * series j := by
    have u : 4.001 ≤ width j := by unfold width;linarith [Nat.cast_nonneg (α:=ℝ) j]
    have d : atoms X j ⊆ primes X := fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
    have v : ∀ p ∈ atoms X j, (Tail.hit (sample (width j) X) (p+2)).card ≤ j := by
      intro p m
      have l := (mem_Ioc.mp (mem_filter.mp (d m)).1).1
      exact twice x (by omega : X < p+2) (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2
    have c := e j (width j) u le_rfl _ d v (2*r) (by positivity) (by linarith)
    have g := mul_le_mul_of_nonneg_right c (show 0 ≤ r*(1/2:ℝ)^j by positivity)
    rw [mul_assoc _ ((2*r)^j),mul_left_comm ((2*r)^j),←mul_pow] at g
    rw [show 2*r*(1/2) = r by ring] at g
    unfold B series
    rw [pow_succ]
    linarith only [g]
  rw [gather x r]
  refine (sum_le_sum (fun j _ => t j)).trans ?_
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (telescoping _) pos).trans_eq ?_
  unfold B
  ring

#print axioms spill
end
end GapTwo.Tilt
