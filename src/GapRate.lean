import GapLoss
import GapPacket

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

theorem Scale.rate_pos (q : Scale) : 0 < q.rate :=
  div_pos (by norm_num [pairFloor]) (mul_pos (by norm_num) (cap_pos q.coef q.weight _))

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

/-- Every member of the sample must respect the fixed selection rule R.
Typical rules fix residues of the shift or exclude unmarked sites. -/
def Family (H : Finset ℕ) (m : ℕ) (R : ℕ → Prop) : Prop :=
  ∃ q : Scale, ∃ k, ∀ x ≥ k, ∃ z : Trial H,
    (∀ n ∈ z.s, interval m x n ∧ R n) ∧ Nonempty (Sample q x z)

def translates (H : Finset ℕ) (m x : ℕ) (R : ℕ → Prop) :=
  (Ioc x (2*x)).filter fun n => interval m x n ∧ R n ∧ 1 < (hits H n).card

theorem translate_count {H : Finset ℕ} {m : ℕ} {R : ℕ → Prop}
    (src : Family H m R) (many : H.card = 34) (pos : 0 < m) :
    ∃ c > (0:ℝ), ∃ k, ∀ x ≥ k, AtRate c x (translates H m x R).card := by
  obtain ⟨q,k,hk⟩ := src
  refine ⟨q.rate,q.rate_pos,max k 2,fun x hx => ?_⟩
  obtain ⟨z,s,⟨v⟩⟩ := hk x (by omega)
  have nz (n) (h : n ∈ z.s) := Nat.zero_lt_of_lt (s n h).1.1
  apply (v.count many (by omega) nz).mono
  apply card_le_card
  intro n h
  obtain ⟨hn,a⟩ := mem_filter.mp h
  obtain ⟨w,r⟩ := s n hn
  have l := w.1
  have u := (Nat.le_mul_of_pos_left _ pos).trans_lt w.2
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,w,r,a⟩

#print axioms translate_count
end
end PrimeWindows.Gap.Bare
