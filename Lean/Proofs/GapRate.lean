module
public import GapLoss
public import GapPacket

@[expose] public section


/-! The finite statement that turns the analytic estimates into a rate.
The scales and pointwise bounds are fixed before quantifying over x.
This file makes no assertion that a particular family meets the inputs. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

structure Scale where
  η : ℝ
  A : ℝ
  G : ℝ
  k : ℕ
  eta : 0 < η
  coef : 0 < A
  weight : 0 < G
  count : 68 ≤ k*η

def Scale.rate (q : Scale) := pairFloor/(4*cap q.k q.A q.G)


structure Sample {H : Finset ℕ} (q : Scale) (x : ℕ) (z : Trial H) where
  g : ℕ → ℝ
  prime : 0.9553671275858655 - ε ≤ z.prime
  total : z.total ≤ 0.95536081653125 + ε
  close : energy z.s z.ρ (fun n => z.kept n - g n) ≤ pairFloor/8
  weight : ∀ n ∈ z.s, z.ρ n ≤ q.G*logWeight x/x
  loss : Loss z q.η g
  detail : ∀ n ∈ z.s, n ∉ loss.removed → Nonempty (Packet H x n q.η q.A (g n))

namespace Sample
variable {H : Finset ℕ} {q : Scale} {x : ℕ} {z : Trial H} (v : Sample q x z)

include v in
theorem count (many : H.card = 34) (hx : 1 < x) (nz : ∀ n ∈ z.s, 0 < n) :
    AtRate q.rate x z.pairs.card := by
  have localBound (n) (h : n ∈ z.s) (r : n ∉ v.loss.removed) :
      z.ρ n * v.g n ^ 2 ≤ cap q.k q.A q.G * logWeight x / x := by
    obtain ⟨a⟩ := v.detail n h r
    exact a.bound hx (nz n h) many q.coef q.eta q.count (z.measure n h) (v.weight n h)
  have mass := z.retained_mass many v.prime v.total
  have e := smooth_transfer z.measure (show z.pairs ⊆ z.s from filter_subset _ _) v.loss.removed
    mass v.close (v.loss.lost q.eta) v.loss.incl localBound
  exact (scale_count (cap_pos q.coef q.weight _) (by omega : 0 < x) e).mono
    (card_le_card sdiff_subset)

#print axioms count
end Sample


def translates (H : Finset ℕ) (m x : ℕ) (R : ℕ → Prop) :=
  (Ioc x (2*x)).filter fun n => interval m x n ∧ R n ∧ 1 < (hits H n).card


end
end PrimeWindows.Gap.Bare
