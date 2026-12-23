import ScreenBatches

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {X p r : ℕ} {A : Finset ℕ}

theorem all_tickets (x : 2 ≤ X) (m : p ∈ sift X) (s : A ⊆ (p+2).primeFactors)
    (b : modulus A ≤ bound X) : (2:ℝ)^A.card ≤ tickets X p := by
  have g := (odd_factors (neighbor (k:=span X) x m).2).sub s
  have j (S : Finset ℕ) (i : S ∈ A.powerset) :
      modulus S ∈ testsAt X ∧ modulus S ∣ p+2 ∧ |mu (modulus S)| = 1 := by
    have f := mem_powerset.mp i
    have v : modulus S ∣ modulus A := prod_dvd_prod_of_subset S A id f
    have u : modulus S ∣ p+2 := dvd_trans (prod_dvd_prod_of_subset _ _ id (f.trans s))
      (Nat.prod_primeFactors_dvd _)
    have h := g.sub f
    have e : mu (modulus S)^2 = 1 := by
      unfold mu
      exact_mod_cast moebius_sq_eq_one_of_squarefree (Chen.squarefree h)
    have w : |mu (modulus S)| = 1 := by
      rw [←Real.sqrt_sq_eq_abs,e,sqrt_one]
    refine ⟨mem_filter.mpr ⟨odds_iff.mpr ⟨Tail.positive h,?_,Tail.odd_number h⟩,?_⟩,u,w⟩
    · exact (Nat.le_of_dvd (Tail.positive g) v).trans b
    · exact Nat.Coprime.of_dvd_left u (mem_filter.mp m).2
  have i : A.powerset.image modulus ⊆ testsAt X := by
    intro d a
    obtain ⟨S,e,rfl⟩ := mem_image.mp a
    exact (j S e).1
  unfold tickets mask
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => by split <;> positivity))
  rw [sum_image (Tail.distinct g),sum_congr (g:=fun _ => (1:ℝ)) rfl
    (fun S e => (if_pos (j S e).2.1).trans (j S e).2.2),sum_const,card_powerset,nsmul_eq_mul]
  simp

def rich (X r : ℕ) := (sift X).filter fun p => 3*r ≤ (p+2).primeFactors.card

theorem many_factors : ∀ᶠ X : ℕ in atTop, ∀ r : ℕ,
    (2:ℝ)^r * (rich X r).card ≤ budgetMass X := by
  filter_upwards [ticket_total,eventually_ge_atTop 2] with X h x r
  have t := sum_le_sum_of_subset_of_nonneg (show rich X r ⊆ sift X from filter_subset _ _)
    (fun p _ _ => ticket_pos X p)
  refine le_trans ?_ (t.trans h)
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p i => ?_
  obtain ⟨m,c⟩ := mem_filter.mp i
  obtain ⟨A,a,u,v⟩ := batch x m c
  rw [←u]
  exact all_tickets x m a v

#print axioms all_tickets
#print axioms many_factors
end
end GapTwo.Screen
