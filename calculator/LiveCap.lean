import LiveValues
import SharedCap

namespace Calculator.LiveValues
open PrimeWindows.Gap
noncomputable section

/-- Bound the approximation only once, on the full set of double hits.
The two exceptional sets are charged in the same auxiliary square. -/
def pairBudget (p d c t : ℝ) := (p-d)/c * 18730/18731 - 18732*t

theorem allowance :
    24.55710854 < 10^6*pairBudget liveP liveNew Schur.price Flanks.tol ∧
    10^6*pairBudget liveP liveNew Schur.price Flanks.tol < 24.55710855 := by
  norm_num [pairBudget,liveP,liveNew,Schur.price,Flanks.tol]
end
end Calculator.LiveValues

namespace PrimeWindows.Gap.Flanks
open Finset Classical Bare Guard Progression Calculator.LiveValues
noncomputable section
variable {H : Finset ℕ} {z : Trial H} {Z R : ℕ}

structure Approx (z : Trial H) (Z R : ℕ) where
  B : Finset ℕ
  g : ℕ → ℝ
  score : Schur.Uses z
  incl : B ⊆ z.s
  rough : ∀ n ∈ z.s, n ∉ B → Clear H Z n
  approx : energy z.s z.ρ (fun n => z.y n-g n) ≤ tol
  small : energy B z.ρ g ≤ tol
  stray : energy (strangers z B 156 R) z.ρ g ≤ tol

def Witness.toApprox (w : Witness z Z R) : Approx z Z R :=
  ⟨w.B,w.g,w.score.1,w.incl,w.ok.rough,w.approx,w.small,(w.ok.stray w.g w.pos w.cap).trans w.loss⟩

/-- A cost assumed only on isolated pairs controls the entire two-hit
energy after allowing for the two kinds of exceptional translates. -/
theorem Approx.full_pairs (w : Approx z Z R) {b : ℕ} (fit : Fit H)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : ∀ n ∈ z.s, b < n) {C V : ℝ} (nonneg : 0 ≤ V)
    (pair_cap : ∀ n ∈ starts z Z R, n ∉ w.B → z.ρ n * w.g n ^ 2 ≤ V)
    (upper : ((starts z Z R).card : ℝ) ≤ C) :
    energy z.pairs z.ρ w.g ≤ 2*tol+V*C := by
  let E := strangers z w.B 156 R
  have sub : z.pairs ⊆ z.s := filter_subset _ _
  have e : E ⊆ z.s := (filter_subset _ _).trans sdiff_subset
  have outside : energy E z.ρ w.g ≤ tol := w.stray
  have bad : energy (z.pairs ∩ (w.B ∪ E)) z.ρ w.g ≤ 2*tol := by
    apply (energy_mono (fun n h => z.measure n ((union_subset w.incl e) h))
      inter_subset_right _).trans
    exact (union_energy z.measure w.incl e).trans (by linarith only [w.small,outside])
  have good (n : ℕ) (hn : n ∈ z.pairs \ (w.B ∪ E)) :
      n ∈ starts z Z R ∧ n ∉ w.B := by
    obtain ⟨hp,he⟩ := mem_sdiff.mp hn
    have hs := sub hp
    have h : n ∉ w.B := fun a => he (mem_union_left E a)
    have quiet : Quiet H 156 R n := by
      by_contra u
      exact he (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,h⟩,u⟩))
    exact ⟨mem_filter.mpr ⟨hs,w.rough n hs h,from_marks fit apart (late n hs)
      (mem_filter.mp hp).2 quiet⟩,h⟩
  have size : ((z.pairs \ (w.B ∪ E)).card:ℝ) ≤ C :=
    le_trans (by exact_mod_cast card_le_card (show z.pairs \ (w.B ∪ E) ⊆ starts z Z R from
      fun n h => (good n h).1)) upper
  have q := price_bad (s:=z.pairs \ (w.B ∪ E)) (ρ:=z.ρ) (d:=w.g)
    (fun n h => pair_cap n (good n h).1 (good n h).2)
  have split : energy (z.pairs ∩ (w.B ∪ E)) z.ρ w.g + energy (z.pairs \ (w.B ∪ E)) z.ρ w.g =
      energy z.pairs z.ρ w.g := sum_inter_add_sum_sdiff ..
  linarith only [split,bad,q,mul_le_mul_of_nonneg_right size nonneg]

theorem Approx.cost_floor (w : Approx z Z R) {b : ℕ} (fit : Fit H)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : ∀ n ∈ z.s, b < n) {C V p d : ℝ} (nonneg : 0 ≤ V)
    (pair_cap : ∀ n ∈ starts z Z R, n ∉ w.B → z.ρ n * w.g n ^ 2 ≤ V)
    (upper : ((starts z Z R).card : ℝ) ≤ C)
    (lo : p ≤ z.prime) (hi : z.total ≤ d) :
    pairBudget p d Schur.price tol ≤ V*C := by
  have pay := Schur.bill w.score (fun i h => two_or_less fit (late i h) apart)
  have u := w.full_pairs fit apart late nonneg pair_cap upper
  have sub : z.pairs ⊆ z.s := filter_subset _ _
  have e := (energy_mono z.measure sub (fun n => z.y n-w.g n)).trans w.approx
  unfold pairBudget Schur.price
  unfold Schur.price Trial.pairMass at pay
  have a : (p-d) / 1.013366659 ≤ energy z.pairs z.ρ z.y :=
    (div_le_iff₀ (by norm_num)).mpr (by linarith only [lo,hi,pay])
  linarith only [a,u,e,compare_squares sub w.g]

theorem Approx.required (w : Approx z Z R) {b : ℕ} (fit : Fit H)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : ∀ n ∈ z.s, b < n) {C V : ℝ} (nonneg : 0 ≤ V)
    (pair_cap : ∀ n ∈ starts z Z R, n ∉ w.B → z.ρ n * w.g n ^ 2 ≤ V)
    (upper : ((starts z Z R).card : ℝ) ≤ C)
    (lo : liveP ≤ z.prime) (hi : z.total ≤ liveNew) :
    0.00002455710854 < V*C := by
  exact lt_of_lt_of_le (by linarith only [allowance.1])
    (w.cost_floor fit apart late nonneg pair_cap upper lo hi)

theorem solve_with_pairs (fit : Fit H)
    (supply : ∀ b : ℕ, ∃ (z : Trial H) (Z R : ℕ) (w : Approx z Z R) (V C : ℝ),
      (∀ n ∈ z.s, b < n) ∧ 0 ≤ V ∧
      (∀ n ∈ starts z Z R, n ∉ w.B → z.ρ n * w.g n ^ 2 ≤ V) ∧
      ((starts z Z R).card : ℝ) ≤ C ∧ liveP ≤ z.prime ∧ z.total ≤ liveNew ∧
      V*C ≤ 0.00002455710854) : RecursWithin 154 := by
  by_contra no
  obtain ⟨b,sep⟩ := separation no
  obtain ⟨z,Z,R,w,V,C,late,v,c,n,p,d,e⟩ := supply b
  exact (w.required fit sep late v c n p d).not_ge e

theorem Witness.updated_exclusion (w : Witness z Z R)
    (mass : 0.99999965 ≤ energy z.s z.ρ z.y) {C : ℝ}
    (meets : w.U * C ≤ 0.00002455710854) :
    C < ((z.s \ w.B).card:ℝ)/40721 := by
  have m := w.cover_cost mass (le_refl _)
  have t : w.U * C * 40721 < w.U * ((z.s \ w.B).card:ℝ) := by linarith only [m,meets]
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 40721)]
  exact lt_of_mul_lt_mul_left (by simpa only [mul_assoc] using t) w.pos

#print axioms Approx.cost_floor
#print axioms solve_with_pairs
#print axioms Witness.updated_exclusion
end
end PrimeWindows.Gap.Flanks
