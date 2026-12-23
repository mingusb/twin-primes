module
public import FactSieveCRT

@[expose] public section


/-! A finite upper sieve. The last incomplete period is included in the error. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

lemma incomplete (f : ℕ → ℝ) {P : ℕ} {μ V : ℝ}
    (hp : 0 < P) (hn : 0 ≤ μ) (hv : 0 ≤ V)
    (full : ∑ r ∈ range P, f r = P*μ) (period : ∀ r, f (P+r) = f r)
    (bound : ∀ r, f r ≤ V) (L : ℕ) :
    ∑ r ∈ range L, f r ≤ L*μ + P*V := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases lo : L < P
    · have u := sum_le_card_nsmul (range L) f V (fun i _ => bound i)
      rw [card_range,nsmul_eq_mul] at u
      exact (u.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lo.le) hv)).trans
        (le_add_of_nonneg_left (by positivity))
    have step := ih (L-P) (by omega)
    have eq : P + (L-P) = L := by omega
    conv_lhs => rw [← eq,sum_range_add,full]
    simp only [period]
    have e : (P:ℝ) + ↑(L-P) = L := by exact_mod_cast eq
    rw [← e,add_mul,add_assoc]
    exact add_le_add_right step _

lemma union_small {q M : ℕ} {S T : Finset ℕ} (a : admissible q S)
    (s : modulus S ≤ M) (t : modulus T ≤ M) :
    modulus (S ∪ T) ≤ M^2 := by
  have pos : 0 < modulus (S ∩ T) :=
    modulus_pos (q:=q) (fun p hp => a p (mem_inter.mp hp).1)
  have eq : modulus (S ∪ T) * modulus (S ∩ T) = modulus S * modulus T :=
    prod_union_inter (f:=fun x => x)
  rw [sq]
  exact (Nat.le_mul_of_pos_right _ pos).trans (eq.le.trans (Nat.mul_le_mul s t))

theorem pair_bound {q M : ℕ} {S T : Finset ℕ} (a : admissible q S) (b : admissible q T)
    (s : modulus S ≤ M) (t : modulus T ≤ M) (L : ℕ) :
    ∑ r ∈ range L, term q S r * term q T r ≤ L * diagonal S T + (M:ℝ)^4 := by
  let P := modulus (S ∪ T)
  have per (r : ℕ) : term q S (P+r) * term q T (P+r) = term q S r * term q T r := by
    have hs : ∀ l ∈ S, l ∣ P :=
      fun l hl => dvd_prod_of_mem (fun i => i) (mem_union_left T hl)
    have ht : ∀ l ∈ T, l ∣ P :=
      fun l hl => dvd_prod_of_mem (fun i => i) (mem_union_right S hl)
    rw [shift hs,shift ht]
  have pos : 0 ≤ diagonal S T := by
    unfold diagonal
    split
    · exact (density_pos a).le
    · exact le_rfl
  have bound (r : ℕ) : term q S r * term q T r ≤ (M:ℝ)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,sq]
    exact mul_le_mul ((term_abs a r).trans (by exact_mod_cast s))
      ((term_abs b r).trans (by exact_mod_cast t)) (abs_nonneg _) (by positivity)
  have e := incomplete (fun r => term q S r * term q T r)
    (modulus_pos (admissible_union a b)) pos (sq_nonneg (M:ℝ)) (orthogonal a b) per bound L
  apply e.trans
  have small : (P:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast union_small a s t
  have f := mul_le_mul_of_nonneg_right small (sq_nonneg (M:ℝ))
  exact add_le_add_right (f.trans_eq (by ring)) _

def mass (F : Finset (Finset ℕ)) := ∑ S ∈ F, density S
def score (q : ℕ) (F : Finset (Finset ℕ)) (r : ℕ) := ∑ S ∈ F, term q S r


lemma expand_square (q L : ℕ) (F : Finset (Finset ℕ)) :
    (∑ r ∈ range L, (score q F r)^2) =
    ∑ S ∈ F, ∑ T ∈ F, ∑ r ∈ range L, term q S r * term q T r := by
  simp only [score,sq,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma diagonal_total (F : Finset (Finset ℕ)) :
    ∑ S ∈ F, ∑ T ∈ F, diagonal S T = mass F := by
  apply sum_congr rfl
  intro S hs
  unfold diagonal
  rw [sum_ite_eq,ite_eq_left hs]

theorem square_sum {q M : ℕ} {F : Finset (Finset ℕ)}
    (a : ∀ S ∈ F, admissible q S) (s : ∀ S ∈ F, modulus S ≤ M) (L : ℕ) :
    ∑ r ∈ range L, (score q F r)^2 ≤ L * mass F + (F.card:ℝ)^2 * (M:ℝ)^4 := by
  rw [expand_square]
  calc
    _ ≤ ∑ S ∈ F, ∑ T ∈ F, ((L:ℝ) * diagonal S T + (M:ℝ)^4) :=
      sum_le_sum (fun S hs => sum_le_sum (fun T ht =>
        pair_bound (a S hs) (a T ht) (s S hs) (s T ht) L))
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,diagonal_total,sum_const,nsmul_eq_mul]
      ring

def avoids (q r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ S ∈ F, ∀ l ∈ S, (↑(q*r) : ZMod l) ≠ 0 ∧ (↑(q*r) : ZMod l) ≠ 2

lemma score_good {q r : ℕ} {F : Finset (Finset ℕ)} (ok : avoids q r F) :
    score q F r = mass F := by
  apply sum_congr rfl
  intro S hs
  apply prod_congr rfl
  intro l hl
  exact ite_eq_right (not_or.mpr (ok S hs l hl))

theorem upper_sieve {q M L : ℕ} {F : Finset (Finset ℕ)} {good : Finset ℕ}
    (a : ∀ S ∈ F, admissible q S) (s : ∀ S ∈ F, modulus S ≤ M)
    (sub : good ⊆ range L) (ok : ∀ r ∈ good, avoids q r F) :
    good.card * (mass F)^2 ≤ L * mass F + (F.card:ℝ)^2 * (M:ℝ)^4 := by
  calc
    _ = ∑ _r ∈ good, (mass F)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ r ∈ good, (score q F r)^2 :=
      sum_congr rfl (fun r hr => by rw [score_good (ok r hr)])
    _ ≤ ∑ r ∈ range L, (score q F r)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := square_sum a s L

#print axioms upper_sieve

end
end ShiftTest.Facts.Sieve
