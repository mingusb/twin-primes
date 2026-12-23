module
public import ForceTotal

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


def wave (x : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H) (f : Vec) (n : ℕ) :=
  (Erase.scale x)⁻¹^34 * ∑ i ∈ R, f i * lump x F n i

theorem read_forced (R : Finset ℕ) (F : ℕ → ℕ → Site H) (φ : Test) (c : ℕ → ℕ)
    (p d : ℕ) (f : Vec) (k : 0 < Erase.scale x) :
    blend x R f f
      (fun i j => conditioned φ x (c (cutoff x)) p d (F i) (F j)) =
    TrialBounds.avg x φ c (fun n => mark p d n * (wave x R F f n)^2) := by
  have h (i j : ℕ) : conditioned φ x (c (cutoff x)) p d (F i) (F j) =
      ∑ n ∈ Localize.band x c, (wheel (cutoff x):ℝ) * (wt φ x n *
        (mark p d n*(lump x F n i * lump x F n j))) := by
    rw [conditioned,sample,mul_sum]
    rfl
  unfold blend TrialBounds.avg
  simp only [h,mul_sum]
  rw [interchange,sum_div]
  apply sum_congr rfl
  intro n _
  rw [wave,pow_two,mul_mul_mul_comm ((Erase.scale x)⁻¹^34),Finset.sum_mul_sum]
  simp only [mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  change _ = ((wheel (cutoff x):ℝ)*Erase.scale x^34/x * φ.g (point x n))*_
  unfold wt
  field_simp

def costConst : ℝ := 20^34*2

theorem forced_bound {A : ℕ → ℕ → ℝ} {f : Vec} (h : Late x) (hh : 0 ≤ L)
    (f0 : ∀ i ∈ R, |f i| ≤ K)
    (e : (∑ i ∈ R, ∑ j ∈ R, |A i j|) ≤ meshCost x L + (20*Erase.scale x)^34*2/p) :
    blend x R f f A ≤ K^2*(meshCost x L + costConst/p) := by
  have e₀ : 0 ≤ meshCost x L := by
    have ln := zero_le_one.trans h.lg
    unfold meshCost ceiling
    positivity
  have u := scale_high h
  have t := positive_scale h.lg
  unfold blend
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (b:=K^2*(∑ i ∈ R, ∑ j ∈ R, |A i j|)) ?_ ?_
  · simp only [mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (f0 i hi) (f0 j hj) (abs_nonneg _) ((abs_nonneg _).trans (f0 i hi))) (abs_nonneg _)
  · refine (mul_le_mul_of_nonneg_left e (sq_nonneg K)).trans ?_
    unfold costConst
    rw [mul_assoc (K^2),mul_pow,add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_right e₀ (one_le_pow₀ u))
        (le_of_eq (by ring))) (sq_nonneg K)

theorem forced (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (c : H.card = 34) (b : ℕ → ℕ) (v : Visible (allPrimes x) R F)
    (z : ∀ i ∈ R, (↑(num (occupied (allPrimes x) (F i))):ℝ) ≤ ceiling x)
    (early : err (cutoff x) ≤ 1) (hf : p ∈ allPrimes x) (d : ℕ)
    (ni : ∀ i ∈ R, F i p = none) (f : Vec) (f0 : ∀ i ∈ R, |f i| ≤ K) :
    TrialBounds.avg x φ b (fun n => mark p d n * (wave x R F f n)^2) ≤
      K^2*(meshCost x L + costConst/p) := by
  rw [← read_forced R F φ b p d f (positive_scale h.lg)]
  exact forced_bound h l.1 f0 (sample_budget h l u c _ v z early hf d ni)
#print axioms forced

end
end PrimeWindows.Gap.Frequency
