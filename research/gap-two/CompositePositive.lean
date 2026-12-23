import PairedPositive

namespace GapTwo.Composite
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

theorem first_sum (n X : ℕ) (tag : ℕ → ℕ) {r : ℝ} (p : 0 ≤ r) :
    (∑ k ∈ range n, r^(k+1) * ((bin X tag k:ℝ)+bin X tag (k+1))) ≤
      (1+r)*sample X tag r - bin X tag 0 := by
  let f (j : ℕ) := if j=0 then (0:ℝ) else r^j
  have pos (j) : 0 ≤ f j := by unfold f; split <;> positivity
  have a := Paired.restrict (W:=(range n).image Nat.succ) X tag pos
  have b := Paired.restrict (W:=range n) X tag (g:=fun j => r^(j+1)) (fun j => by positivity)
  rw [sum_image (fun _ _ _ _ e => Nat.succ.inj e)] at a
  simp only [f,Nat.succ_ne_zero,if_false] at a
  rw [show (∑ i ∈ primes X, r^(tag i+1)) = r*sample X tag r by
    simp [sample,pow_succ',mul_sum]] at b
  have v : (∑ i ∈ primes X, if tag i=0 then (0:ℝ) else r^tag i) =
      sample X tag r - bin X tag 0 := by
    rw [bin,←sum_boole,sample,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases u : tag i = 0 <;> simp [u]
  rw [v] at a
  simp only [mul_add,sum_add_distrib]
  exact (add_le_add b a).trans_eq (by ring)

theorem cost (n X : ℕ) (tag : ℕ → ℕ) {r : ℝ} (p : 0 ≤ r) :
    r * ((bin X tag 0:ℝ)+bin X tag 1) +
      (∑ i ∈ range n, Chen.penalty 0 r (i+1) * ((bin X tag (i+1):ℝ)+bin X tag (i+2))) ≤
      (1+r)*sample X tag r - bin X tag 0 := by
  have a := first_sum (n+1) X tag p
  rw [sum_range_succ',Nat.zero_add,pow_one,add_comm] at a
  simpa only [Chen.penalty,Lift.residual,gain,one_mul,div_one,Nat.zero_add,Nat.add_comm 1] using a

#print axioms first_sum
#print axioms cost
end
end GapTwo.Composite
