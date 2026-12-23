module
public import GapSmooth

@[expose] public section


/-! After forcing a small divisor at one site, pair matching roots
with and without that prime. Sum the resulting upper estimates over
the small primes, allowing a separate sampling discrepancy. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

/-- Folding the terms with and without p at the divisible site
cancels the constant term. The other sites are priced absolutely. -/
theorem folded {y z t L A r : ℝ} {others : ℕ → ℝ} {S : Finset ℕ}
    (nr : 0 ≤ r) (step : |y-z| ≤ L*t) (bound : ∀ j ∈ S, |others j| ≤ A) :
    |y-z+r*(∑ j ∈ S, others j)| ≤ L*t + r*(S.card*A) := by
  have h := abs_sum_le_sum_abs others S
  have b : (∑ j ∈ S, |others j|) ≤ S.card * A := by
    simpa using sum_le_sum (g := fun _ => A) bound
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg nr]
  exact add_le_add step (mul_le_mul_of_nonneg_left (h.trans b) nr)


theorem bad_union {P s : Finset ℕ} {bad : ℕ → Finset ℕ} {ρ g : ℕ → ℝ}
    (μ : ∀ n ∈ s, 0 ≤ ρ n) (sub : ∀ p ∈ P, bad p ⊆ s) :
    energy (P.biUnion bad) ρ g ≤ ∑ p ∈ P, energy (bad p) ρ g := by
  have all (n : ℕ) (h : n ∈ P.biUnion bad) : 0 ≤ ρ n * g n^2 := by
    obtain ⟨p,a,b⟩ := mem_biUnion.mp h
    exact mul_nonneg (μ n (sub p a b)) (sq_nonneg _)
  have paid (p : ℕ) (h : p ∈ P) :
      energy (bad p) ρ g = ∑ n ∈ P.biUnion bad, if n ∈ bad p then ρ n * g n^2 else 0 := by
    rw [←sum_filter]
    have e : (P.biUnion bad).filter (· ∈ bad p) = bad p := by
      ext n
      rw [mem_filter]
      exact and_iff_right_of_imp fun m => mem_biUnion.mpr ⟨p,h,m⟩
    rw [e]
    rfl
  rw [sum_congr rfl paid,sum_comm]
  apply sum_le_sum
  intro n hn
  obtain ⟨p,hp,hnp⟩ := mem_biUnion.mp hn
  have a := all n (mem_biUnion.mpr ⟨p,hp,hnp⟩)
  apply le_trans _ (single_le_sum (f := fun q => if n ∈ bad q then ρ n * g n^2 else 0)
    (fun _ _ => by split <;> first | exact a | exact le_rfl) hp)
  simp [hnp]

theorem small_primes {P : Finset ℕ} {t r mass err : ℕ → ℝ} {B η e : ℝ}
    (pos : 0 ≤ B) (nη : 0 ≤ η)
    (site : ∀ p ∈ P, mass p ≤ B * (t p ^ 2 / p + r p) + err p)
    (low : ∀ p ∈ P, 0 ≤ t p) (high : ∀ p ∈ P, t p ≤ η)
    (mertens : (∑ p ∈ P, t p / p) ≤ 2*η) (tail : (∑ p ∈ P, r p) ≤ η^2)
    (error : (∑ p ∈ P, err p) ≤ e) :
    (∑ p ∈ P, mass p) ≤ 3*B*η^2 + e := by
  have first : (∑ p ∈ P, t p ^ 2 / p) ≤ η * (∑ p ∈ P, t p / p) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [←mul_div_assoc,sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (high p hp) (low p hp))
      (Nat.cast_nonneg p)
  have est := sum_le_sum site
  rw [sum_add_distrib,←mul_sum,sum_add_distrib] at est
  have q := first.trans (mul_le_mul_of_nonneg_left mertens nη)
  linarith only [est,error,mul_le_mul_of_nonneg_left (add_le_add q tail) pos]

#print axioms folded
#print axioms bad_union
#print axioms small_primes

end
end PrimeWindows.Gap.Bare
