module
public import PowerMass

@[expose] public section


/-! Rankin's trick, using the finite-prime Euler product in Mathlib. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

theorem prime_discount {p : ℕ} (hp : p.Prime) {r : ℝ} (hr : r ≤ 1/2) :
    (p:ℝ)^(r-1) ≤ 3/4 := by
  have low : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have high : ((p:ℝ)^(r-1))^2 ≤ 1/2 := by
    rw [← rpow_mul_natCast (by positivity)]
    calc
      _ ≤ (p:ℝ)^(-1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith)
        (by push_cast; linarith)
      _ ≤ _ := by rw [rpow_neg_one,← one_div]; exact one_div_le_one_div_of_le (by norm_num) low
  nlinarith

theorem euler {r : ℝ} (hr : r ≤ 1/2) {s t : Finset ℕ}
    (prime : ∀ p ∈ s, Nat.Prime p)
    (support : ∀ n ∈ t, n ≠ 0 ∧ n.primeFactors ⊆ s) :
    ∑ n ∈ t, (n:ℝ)^(r-1) ≤ exp (4 * ∑ p ∈ s, (p:ℝ)^(r-1)) := by
  classical
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)^(r-1)
    map_one' := by simp
    map_mul' := fun a b => by
      simp only [Nat.cast_mul]
      exact mul_rpow (by positivity) (by positivity) }
  have fp (n : ℕ) : 0 ≤ f n := rpow_nonneg (by positivity) _
  have small {p : ℕ} (h : p.Prime) : ‖f p‖ < 1 := by
    rw [Real.norm_of_nonneg (fp p)]
    exact (prime_discount h hr).trans_lt (by norm_num)
  have ser := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) small s).2
  have sub {n : ℕ} (h : n ∈ t) : n ∈ Nat.factoredNumbers s :=
    Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨(support n h).1,
      fun p _ hp hd => (support n h).2
        (Nat.mem_primeFactors.mpr ⟨hp,hd,(support n h).1⟩)⟩
  let g : {n // n ∈ t} → Nat.factoredNumbers s := fun n => ⟨n.val,sub n.property⟩
  have inj : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers s => x.val) h)
  have b := ser.summable.sum_le_tsum (t.attach.image g) (fun i _ => fp i.val)
  rw [ser.tsum_eq, sum_image (inj.injOn),filter_true_of_mem prime] at b
  rw [← sum_attach t (fun n => (n:ℝ)^(r-1))]
  apply b.trans
  rw [mul_sum,exp_sum]
  apply Finset.prod_le_prod₀
  · intro p h
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr ((prime_discount (prime p h) hr).trans (by norm_num))
  intro p h
  have le : f p ≤ 3/4 := prime_discount (prime p h) hr
  apply le_trans _ (add_one_le_exp (4 * f p))
  apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - f p)).mpr
  nlinarith [mul_nonneg (fp p) (sub_nonneg.mpr le)]

theorem divisor_mass {m : ℕ} {r : ℝ} (hr : r ≤ 1/2) :
    ∑ d ∈ m.divisors, (d:ℝ)^(r-1) ≤ exp (4*∑ p ∈ m.primeFactors, (p:ℝ)^(r-1)) := by
  apply euler hr (fun _ h => (Nat.mem_primeFactors.mp h).1)
  intro n h
  obtain ⟨d,nz⟩ := Nat.mem_divisors.mp h
  refine ⟨ne_zero_of_dvd_ne_zero nz d,fun p hp => ?_⟩
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨a,b.trans d,nz⟩

end
end SingleBase.Pom
