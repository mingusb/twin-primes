module
public import GapLive

@[expose] public section


/-! The constants in this test cannot vary with the location of the
window. All unrestricted harmonic sums in a coordinate are normalized
before using the combinatorial cap. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

structure Packet (H : Finset ℕ) (x n : ℕ) (η A y : ℝ) where
  live : Finset ℕ
  value : ∀ h ∈ H, n+h ≤ x^2
  divides : live ⊆ (∏ h ∈ H, (n+h)).primeFactors
  big : ∀ p ∈ live, η ≤ Real.log p / Real.log x
  roots : Finset RootCode
  U : Finset ℕ
  q : ℕ → ℝ
  part : RootCode → ℝ
  mapped : ∀ i ∈ roots, i.1 ⊆ live ∧ ∀ j, i.2 j ∈ U
  nn : ∀ i, 0 ≤ q i
  harmonic : ∑ i ∈ U, q i ≤ 1
  control : ∀ i ∈ roots, |part i| ≤ A * ∏ j, q (i.2 j)
  formula : y = ∑ i ∈ roots, part i

def cap (k : ℕ) (A G : ℝ) := G * ((2:ℝ)^k * A)^2

theorem cap_pos {A G : ℝ} (a : 0 < A) (b : 0 < G) (k : ℕ) : 0 < cap k A G := by
  unfold cap
  positivity

theorem Packet.bound {H : Finset ℕ} {x n k : ℕ} {η A G y ρ : ℝ}
    (q : Packet H x n η A y) (hx : 1 < x) (pos : 0 < n) (many : H.card = 34)
    (a : 0 < A) (e : 0 < η) (slack : 68 ≤ k*η)
    (μ : 0 ≤ ρ) (price : ρ ≤ G*logWeight x/x) :
    ρ * y^2 ≤ cap k A G * logWeight x/x := by
  have size := live_bound hx many pos q.value q.divides e slack q.big
  have u := code_bound q.roots q.live q.U id (fun _ _ _ _ h => h)
    q.mapped q.part q.q q.nn q.harmonic a.le q.control
  have b : |y| ≤ (2:ℝ)^k * A := by
    rw [q.formula]
    exact u.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) size) a.le)
  have h : y^2 ≤ ((2:ℝ)^k * A)^2 := by nlinarith only [b,abs_nonneg y,sq_abs y]
  apply le_trans (mul_le_mul_of_nonneg_left h μ)
  apply le_trans (mul_le_mul_of_nonneg_right price (sq_nonneg _))
  unfold cap
  exact le_of_eq (by ring)

#print axioms Packet.bound
end
end PrimeWindows.Gap.Bare
