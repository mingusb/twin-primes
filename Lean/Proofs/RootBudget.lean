module
public import RootWindow

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Combine the error on progressions with the mass of all mismatches. -/
variable {H R : Finset ℕ} {x : ℕ} {φ : Test} {L K : ℝ}
variable {F : ℕ → ℕ → Site H}

theorem total_error (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (c : H.card = 34) (a : ℕ) (v : Visible (allPrimes x) R F)
    (z : ∀ i ∈ R, (↑(num (occupied (allPrimes x) (F i))):ℝ) ≤ ceiling x) :
    (∑ i ∈ R, ∑ j ∈ R, |moment φ x a (F i) (F j) - main (allPrimes x) F i j|) ≤
      meshCost x L + (20*Erase.scale x)^34*err (cutoff x) := by
  let P := allPrimes x
  let g := fun i => cost P (F i)
  have loc (i : ℕ) (hi : i ∈ R) (j : ℕ) (hj : j ∈ R) :
      |moment φ x a (F i) (F j) - main P F i j| ≤
        fee x L*(g i*g j) + diffMass P F i j := by
    rw [← diff_eq (fun _ k => (ends_rough k).2.2) v hi hj]
    exact (abs_sub_le _ (avgChannel P (F i) (F j)) _).trans
      (add_le_add (window h l u _ _ _) le_rfl)
  have r := sum_le_sum fun i hi => sum_le_sum (loc i hi)
  simp only [sum_add_distrib] at r
  refine r.trans (add_le_add ?_ (disputes c h.low h.ok h.lg v))
  simp only [← mul_sum,← sum_mul]
  have k : 0 ≤ fee x L := by
    have hl := l.1
    unfold fee
    positivity
  refine le_trans ?_ (fee_bound h l.1)
  have y : 0 ≤ ∑ i ∈ R, g i := sum_nonneg fun i _ => pow_nonneg (by norm_num) _
  rw [← pow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y (total_cost c h.ok h.lg v z) 2) k

def blend (x : ℕ) (R : Finset ℕ) (f g : Vec) (A : ℕ → ℕ → ℝ) :=
  (∑ i ∈ R, ∑ j ∈ R, (f i * g j)*A i j)/Erase.scale x ^ 34

theorem mix {A B : ℕ → ℕ → ℝ} {f g : Vec} (h : Late x) (hh : 0 ≤ L)
    (f0 : ∀ i ∈ R, |f i| ≤ K) (g0 : ∀ j ∈ R, |g j| ≤ K)
    (e : (∑ i ∈ R, ∑ j ∈ R, |A i j - B i j|) ≤
      meshCost x L + (20*Erase.scale x)^34*err (cutoff x)) :
    |blend x R f g A - blend x R f g B| ≤ priceError x L K := by
  have e₀ : 0 ≤ meshCost x L := by
    have ln := zero_le_one.trans h.lg
    unfold meshCost ceiling
    positivity
  have u := scale_high h
  have t := positive_scale h.lg
  unfold blend
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < Erase.scale x^34),div_le_iff₀ (by positivity)]
  simp only [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=K^2*(∑ i ∈ R, ∑ j ∈ R, |A i j - B i j|)) ?_ ?_
  · simp only [mul_sum]
    apply sum_le_sum
    intro i hi
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j hj
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (f0 i hi) (g0 j hj) (abs_nonneg _) ((abs_nonneg _).trans (f0 i hi))) (abs_nonneg _)
  · refine (mul_le_mul_of_nonneg_left e (sq_nonneg K)).trans ?_
    unfold priceError
    rw [mul_assoc (K^2),mul_pow,add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_right e₀ (one_le_pow₀ u))
        (le_of_eq (by ring))) (sq_nonneg K)

#print axioms total_error

end
end PrimeWindows.Gap.RootBasis
