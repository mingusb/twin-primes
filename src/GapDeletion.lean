import GapPriceLines

/-! A price proportional to the retained length is paid only 33 times.
The insertion sets are fibers of an actual map, so reindexing the two
sums does not require a multiplicity assumption. -/
namespace PrimeWindows.Gap.Projection
open Finset
noncomputable section

open Classical
variable {E J : Type*}

theorem layer (S : Finset E) (R : Finset J) (d : E → J) (f μ w : E → ℝ)
    (ρ c k : J → ℝ) (maps : ∀ e ∈ S, d e ∈ R)
    (fact : ∀ e ∈ S, ρ (d e)*μ e = w e) (pos : ∀ e ∈ S, 0 ≤ μ e)
    (nn : ∀ j ∈ R, 0 ≤ ρ j ∧ 0 ≤ c j)
    (cap : ∀ j ∈ R, c j * (∑ e ∈ S with d e = j, μ e) ≤ k j) :
    (∑ j ∈ R, ρ j * (c j * (∑ e ∈ S with d e = j, μ e*f e)^2)) ≤
      ∑ e ∈ S, w e*f e^2*k (d e) := by
  rw [←sum_fiberwise_of_maps_to maps (fun e => w e*f e^2*k (d e))]
  apply sum_le_sum
  intro j hj
  obtain ⟨a,b⟩ := nn j hj
  let U := S.filter fun e => d e = j
  have pm (e : E) (me : e ∈ U) : 0 ≤ μ e := pos e (mem_filter.mp me).1
  have C : (∑ e ∈ U, μ e*f e)^2 ≤ (∑ e ∈ U, μ e*f e^2)*(∑ e ∈ U, μ e) := by
    simpa only [mul_one] using (fiber_bound U μ (fun _ => 1) f
      (c:=∑ e ∈ U, μ e) pm (fun _ _ => by norm_num) (by simp))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left C b) a).trans ?_
  rw [mul_left_comm (c j)]
  have nz : 0 ≤ ∑ e ∈ U, μ e*f e^2 :=
    sum_nonneg fun e he => mul_nonneg (pm _ he) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cap j hj) nz) a).trans_eq ?_
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro e he
  obtain ⟨h,eq⟩ := mem_filter.mp he
  rw [← fact _ h,eq]
  ring

theorem restored (S : Finset E) (R : Fin 34 → Finset J) (d : Fin 34 → E → J)
    (f w : E → ℝ) (μ : Fin 34 → E → ℝ) (ρ c len : Fin 34 → J → ℝ)
    {B H ε : ℝ} (bp : 0 ≤ B) (maps : ∀ i, ∀ e ∈ S, d i e ∈ R i)
    (fact : ∀ i, ∀ e ∈ S, ρ i (d i e)*μ i e = w e) (pos : ∀ i, ∀ e ∈ S, 0 ≤ μ i e)
    (nn : ∀ i, ∀ j ∈ R i, 0 ≤ ρ i j ∧ 0 ≤ c i j)
    (cap : ∀ i, ∀ j ∈ R i, c i j * (∑ e ∈ S with d i e = j, μ i e) ≤ B*len i j+ε)
    (room : ∀ e ∈ S, ∑ i, len i (d i e) ≤ 33*H) :
    (∑ i, ∑ j ∈ R i, ρ i j * (c i j * (∑ e ∈ S with d i e = j, μ i e*f e)^2)) ≤
      (33*H*B+34*ε) * ∑ e ∈ S, w e*f e^2 := by
  apply le_trans (sum_le_sum fun i _ =>
    layer S (R i) (d i) f (μ i) w (ρ i) (c i) (fun j => B*len i j+ε)
      (maps i) (fact i) (pos i) (nn i) (cap i))
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro e he
  have nz : 0 ≤ w e*f e^2 := by
    rw [← fact 0 e he]
    exact mul_nonneg (mul_nonneg (nn _ _ (maps 0 _ he)).1 (pos _ _ he)) (sq_nonneg _)
  rw [←mul_sum, sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin,Nat.cast_ofNat,mul_comm (33*H*B+34*ε)]
  apply mul_le_mul_of_nonneg_left _ nz
  rw [mul_comm (33*H)]
  exact add_le_add (mul_le_mul_of_nonneg_left (room _ he) bp) le_rfl

theorem leave_one (t : Fin 34 → ℝ) {H : ℝ} (le : ∑ i, t i ≤ H) :
    (∑ i, ((∑ j, t j) - t i)) ≤ 33*H := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  linarith only [le]

theorem rates :
    33*X*innerRate ≤ 0.923859930 ∧ 33*Y*outerRate ≤ 2.012223464 := by
  norm_num [X,Y,innerRate,outerRate]

#print axioms layer
#print axioms restored
#print axioms leave_one
#print axioms rates

end
end PrimeWindows.Gap.Projection
