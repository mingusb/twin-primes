module
public import ForceCollapse

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
def spanAt (x p : ℕ) := log p / log x
def surcharge (x p : ℕ) := spanAt x p + 1/((p:ℝ)-1)
def Moves (x p : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H) (f : Vec) (K : ℝ) :=
  ∀ j ∈ base R F p, ∀ d : ↥H,
    |f j - entry x p R F f j (some d)| ≤ K*spanAt x p

theorem sign_sum (v : Visible (allPrimes x) R F) (f : Vec) {j : ℕ} (t : j ∈ base R F p) (d : ↥H) :
    collapseAt x p R F f d j =
      (f j - entry x p R F f j (some d)) +
      ∑ s ∈ univ.erase d, entry x p R F f j (some s) * (1/((p:ℝ)-1)) := by
  unfold collapseAt
  rw [Fintype.sum_option,entry_base v f t,← add_sum_erase _ _ (mem_univ d)]
  simp only [sign,mul_one,ite_true,mul_neg,← add_assoc,sub_eq_add_neg]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem collapse_small (h : Late x) (c : H.card = 34) (hf : p ∈ allPrimes x)
    (v : Visible (allPrimes x) R F)
    {f : Vec} (k : 0 ≤ K) (t : ∀ i ∈ R, |f i| ≤ K)
    (smooth : Moves x p R F f K) (d : ↥H) (j : ℕ) (hj : j ∈ base R F p) :
    |collapseAt x p R F f d j| ≤ (33*K)*surcharge x p := by
  have pp : (1:ℝ) < p := by exact_mod_cast (ends_rough hf).2.2.one_lt
  have b : 0 ≤ spanAt x p := div_nonneg (log_nonneg pp.le) (zero_le_one.trans h.lg)
  have y : 0 ≤ (1:ℝ)/(p-1:ℝ) := one_div_nonneg.mpr (by linarith)
  rw [sign_sum v f hj d]
  refine (abs_add_le _ _).trans ?_
  have m (s : ↥H) (_ : s ∈ univ.erase d) :
      |entry x p R F f j (some s) * (1/((p:ℝ)-1))| ≤ K * (1/((p:ℝ)-1)) := by
    rw [abs_mul,abs_of_nonneg y]
    exact mul_le_mul_of_nonneg_right (entry_bound v t k j p _) y
  have g := sum_le_sum m
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ d),card_univ,Fintype.card_coe,c] at g
  refine (add_le_add (smooth j hj d) ((abs_sum_le_sum_abs _ _).trans g)).trans ?_
  unfold surcharge
  norm_num
  nlinarith only [mul_nonneg k b]
#print axioms collapse_small

end
end PrimeWindows.Gap.Frequency
