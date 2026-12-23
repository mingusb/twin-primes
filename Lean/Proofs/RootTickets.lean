module
public import RootDisputes

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 6500


/-! Each additional prime may multiply the discrepancy by eight.
Bound the resulting weighted count, without a divisor-function estimate. -/
variable {H P R : Finset ℕ}

def ceiling (x : ℕ) := (x:ℝ)^(1/3:ℝ)
def occupied (P : Finset ℕ) (a : ℕ → Site H) := P.filter fun p => a p ≠ none
def cost (P : Finset ℕ) (a : ℕ → Site H) := (8:ℝ)^(occupied P a).card
def ticket (p : ℕ) (s : Site H) : ℝ := if s ≠ none then 8/(p:ℝ) else 1

theorem ticket_pos (p : ℕ) (s : Site H) : 0 ≤ ticket p s := by
  unfold ticket
  split <;> positivity

theorem ticket_sum (H : Finset ℕ) (c : H.card = 34) {p : ℕ} (hp : Nat.Prime p) :
    (∑ s : Site H, ticket p s) ≤ eu p ^ 272 := by
  have e : (∑ s : Site H, ticket p s) = 1+272*(1/(p:ℝ)) := by
    rw [Fintype.sum_option]
    simp [ticket,c]
    ring
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have u : (0:ℝ)<p-1 := by linarith
  have z : (1:ℝ)/p ≤ 1/((p:ℝ)-1) :=
    one_div_le_one_div_of_le u (by linarith)
  rw [e]
  refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ 1/((p:ℝ)-1) by
    have : (0:ℝ) ≤ 1/(p:ℝ) := by positivity
    linarith) 272)
  push_cast
  gcongr

theorem individual_cost {x : ℕ} {a : ℕ → Site H}
    (z : (↑(num (occupied P a)):ℝ) ≤ ceiling x) (p : ∀ q ∈ P, Nat.Prime q) :
    cost P a ≤ ceiling x * ∏ q ∈ P, ticket q (a q) := by
  have pp : 0 < num (occupied P a) :=
    prod_pos fun q h => (p q (mem_filter.mp h).1).pos
  have hh : (∏ q ∈ P, ticket q (a q)) = cost P a / (num (occupied P a):ℝ) := by
    unfold ticket
    rw [← prod_filter (fun p => a p ≠ none) (fun p => (8:ℝ)/p),
      prod_div_distrib,prod_const,← Nat.cast_prod]
    rfl
  rw [hh]
  calc
    _ = (num (occupied P a):ℝ)*(cost P a/(num (occupied P a):ℝ)) :=
      (mul_div_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right z (by unfold cost; positivity)

theorem total_cost {x : ℕ} (c : H.card = 34) (le : cutoff x ≤ x) (lg : 1 ≤ Real.log x)
    {F : ℕ → ℕ → Site H} (v : Visible (rough (cutoff x) x) R F)
    (z : ∀ i ∈ R, (↑(num (occupied (rough (cutoff x) x) (F i))):ℝ) ≤ ceiling x) :
    (∑ i ∈ R, cost (rough (cutoff x) x) (F i)) ≤
      ceiling x*(20*Erase.scale x)^272 := by
  let P := rough (cutoff x) x
  have t (i : ℕ) (r : i ∈ R) :
      cost P (F i) ≤ ceiling x*(∏ q ∈ P, ticket q (F i q)) :=
    individual_cost (x:=x) (P:=P) (a:=F i) (z i r)
      (fun q a => (ends_rough (w:=cutoff x) (x:=x) a).2.2)
  have b := sum_le_sum t
  rw [← mul_sum] at b
  have u : (∏ p ∈ P, ∑ j : Site H, ticket p j) ≤ ∏ p ∈ P, eu p ^ 272 :=
    less (fun p _ => sum_nonneg fun _ _ => ticket_pos _ _)
      (fun p hp => ticket_sum H c (ends_rough (w:=cutoff x) (x:=x) hp).2.2)
  rw [prod_pow] at u
  have v₁ : 0 ≤ (∏ p ∈ P, eu p) := prod_nonneg fun p i =>
    zero_le_one.trans (weight1 (ends_rough (w:=cutoff x) (x:=x) i).2.2)
  have e := (fullNet v ticket ticket_pos).trans (u.trans
    (pow_le_pow_left₀ v₁ (compare le lg) 272))
  exact b.trans (mul_le_mul_of_nonneg_left e (by unfold ceiling; positivity))

#print axioms total_cost

end
end PrimeWindows.Gap.RootBasis
