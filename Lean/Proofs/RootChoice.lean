module
public import RootNormal

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Sum over assignments of a prime to no shift or a unique shift. -/
variable {H P : Finset ℕ}
abbrev Site (H : Finset ℕ) := Option ↥H
abbrev SitePair (H : Finset ℕ) := Site H × Site H

def plain (a : Site H) : Option ℕ := a.map (fun h => h.val)
def price (p : ℕ) (a : SitePair H) : ℝ := |mean p (plain a.1) (plain a.2)|
def clean (p : ℕ) (a : SitePair H) : ℝ := if a.1 = a.2 then price p a else 0
def cleanTotal (H : Finset ℕ) (p : ℕ) := ∑ u : SitePair H, clean p u
def gross (H : Finset ℕ) (p : ℕ) := ∑ u : SitePair H, price p u

theorem clean_nonneg (p : ℕ) (a : SitePair H) : 0 ≤ clean p a := by
  unfold clean price
  split <;> positivity

theorem costs (p : ℕ) (a : SitePair H) : clean p a ≤ price p a := by
  unfold clean price
  split <;> simp

theorem extra (p : ℕ) (a : SitePair H) :
    price p a ≤ clean p a + 1/((p:ℝ)-1)^2 := by
  have j : (0:ℝ) ≤ 1/((p:ℝ)-1)^2 := by positivity
  by_cases z : a.1 = a.2
  · rw [clean,ite_eq_left z]
    exact le_add_of_nonneg_right j
  rw [clean,ite_eq_right z,zero_add]
  rcases a with ⟨_|h,_|k⟩
  · exact (z rfl).elim
  · simpa [price,plain,mean] using j
  · simpa [price,plain,mean] using j
  · have d : h.val ≠ k.val := fun e => z (congrArg some (Subtype.ext e))
    simp only [price,plain,Option.map_some,mean,d,ite_false]
    rw [neg_div,abs_neg,abs_of_nonneg j]

theorem cleanSum (H : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
    cleanTotal H p = 1+(H.card:ℝ)*(1/((p:ℝ)-1)) := by
  have h (a : Site H) : (∑ b : Site H, clean p (a,b)) = price p (a,a) := by
    simp [clean]
  unfold cleanTotal
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [Fintype.sum_option]
  simp [price,plain,mean]
  exact Or.inl hp.pos

theorem bound_clean (H : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
    1 ≤ cleanTotal H p ∧ cleanTotal H p ≤ eu p ^ H.card := by
  have u : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h : (0:ℝ) ≤ 1/((p:ℝ)-1) := one_div_nonneg.mpr (by linarith)
  rw [cleanSum H hp]
  exact ⟨le_add_of_nonneg_right (by positivity),one_add_mul_le_pow (by linarith) _⟩

theorem bound_gross (H : Finset ℕ) (c : H.card = 34) {p : ℕ} (hp : Nat.Prime p) :
    gross H p ≤ cleanTotal H p * star p ^ 3675 := by
  have u : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (0:ℝ) < (p:ℝ)-1 := by linarith
  have y : (0:ℝ) < (p:ℝ)^2-1 := by nlinarith
  have b : (0:ℝ) ≤ 1/((p:ℝ)^2-1) := by positivity
  have z := sum_le_sum (s:=(univ : Finset (SitePair H))) (fun a _ => extra p a)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul,card_univ] at z
  have e : Fintype.card (SitePair H) = 1225 := by simp [SitePair,Site,c]
  rw [e] at z
  have r : (↑(1225:ℕ):ℝ)*(1/((p:ℝ)-1)^2) ≤
      (↑(3675:ℕ):ℝ)*(1/((p:ℝ)^2-1)) := by
    push_cast
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  have t := (bound_clean H hp).1
  have k : (0:ℝ) ≤ cleanTotal H p := by linarith
  refine z.trans (le_trans (add_le_add_right r _) ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (one_add_mul_le_pow (show -2 ≤ 1/((p:ℝ)^2-1) by linarith) 3675) k)
  rw [mul_add,mul_one]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) t)
#print axioms bound_gross

end
end PrimeWindows.Gap.RootBasis
