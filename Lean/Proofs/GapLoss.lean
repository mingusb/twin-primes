module
public import GapRemainder

@[expose] public section


/-! Inputs from the smooth approximation, the harmonic estimate,
and the expansion of two roots with one extra forced prime. There is
no hypothesis about the count of patterns with two prime hits. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

structure Loss {H : Finset ℕ} (z : Trial H) (η : ℝ) (g : ℕ → ℝ) where
  P : Finset ℕ
  w : ℕ
  t : ℕ → ℝ
  bad : ℕ → Finset ℕ
  err : ℕ → ℝ
  L : ℝ
  C : ℝ
  E : ℝ
  base : 0 < w
  per : ∀ p ∈ P, w < p
  tail : (w:ℝ)⁻¹ ≤ η^2
  pos : 0 ≤ C
  low : ∀ p ∈ P, 0 ≤ t p
  high : ∀ p ∈ P, t p ≤ η
  harm : (∑ p ∈ P, t p / p) ≤ 2*η
  error : (∑ p ∈ P, err p) ≤ E
  sub : ∀ p ∈ P, bad p ⊆ z.s
  fold : ∀ p ∈ P, ∃ r : FoldedMoment L (t p) C,
    energy (bad p) z.ρ g ≤ r.term p + err p
  choice : 3*(2*C*L^2)*η^2 + E ≤ pairFloor/8

namespace Loss
variable {H : Finset ℕ} {z : Trial H} {η : ℝ} {g : ℕ → ℝ} (b : Loss z η g)

def removed := b.P.biUnion b.bad

theorem incl : b.removed ⊆ z.s := by
  intro n h
  obtain ⟨p,hp,m⟩ := mem_biUnion.mp h
  exact b.sub _ hp m

theorem lost (h : 0 < η) : energy b.removed z.ρ g ≤ pairFloor/8 := by
  have step (p : ℕ) (hp : p ∈ b.P) :
      energy (b.bad p) z.ρ g ≤ (2*b.C*b.L^2)*(b.t p ^ 2 / p + remnant p) + b.err p := by
    obtain ⟨a,m⟩ := b.fold _ hp
    have big : 1 < p := lt_of_le_of_lt b.base (b.per _ hp)
    exact m.trans (add_le_add (a.estimate big b.pos) le_rfl)
  have nn : 0 ≤ 2*b.C*b.L^2 := mul_nonneg (mul_nonneg (by norm_num) b.pos) (sq_nonneg _)
  have tail := (remainder_sum b.base b.per).trans b.tail
  have m := small_primes nn h.le step b.low b.high b.harm tail b.error
  exact (bad_union z.measure b.sub).trans (m.trans b.choice)

#print axioms lost
end Loss
end
end PrimeWindows.Gap.Bare
