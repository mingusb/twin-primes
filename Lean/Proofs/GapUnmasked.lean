module
public import GapEndpointAll
public import GapRate156

@[expose] public section


/-! A version with only the unmasked outer profile. The uniform loss
budget is explicit. This avoids a regularity hypothesis on the retained
profile, whose cutoffs depend on the factorization of the root. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section
open Price Benchmark

namespace Loss
variable {H : Finset ℕ} {z : Trial H} {η : ℝ} {g : ℕ → ℝ} (b : Loss z η g)

theorem lost_at {d : ℝ} (h : 0 < η)
    (allow : 3*(2*b.C*b.L^2)*η^2 + b.E ≤ d) : energy b.removed z.ρ g ≤ d := by
  have step (p : ℕ) (hp : p ∈ b.P) :
      energy (b.bad p) z.ρ g ≤ (2*b.C*b.L^2)*(b.t p ^ 2 / p + remnant p) + b.err p := by
    obtain ⟨a,m⟩ := b.fold _ hp
    have big : 1 < p := lt_of_le_of_lt b.base (b.per _ hp)
    exact m.trans (add_le_add (a.estimate big b.pos) le_rfl)
  have nn : 0 ≤ 2*b.C*b.L^2 := mul_nonneg (mul_nonneg (by norm_num) b.pos) (sq_nonneg _)
  have tail := (remainder_sum b.base b.per).trans b.tail
  have m := small_primes nn h.le step b.low b.high b.harm tail b.error
  exact (bad_union z.measure b.sub).trans (m.trans allow)

end Loss

namespace Price

def fullRate (q : Scale) := freeMass/(4*cap q.k q.A q.G)

theorem fullRate_pos (q : Scale) : 0 < (fullRate q) :=
  div_pos (by norm_num [freeMass]) (mul_pos (by norm_num) (cap_pos q.coef q.weight _))

structure FullSample {H : Finset ℕ} (q : Scale) (x : ℕ) (z : Trial H) where
  g : ℕ → ℝ
  link : Linked z source
  prime : 0.9553671275858655 - ε ≤ z.prime
  total : z.total ≤ 0.95536081653125 + ε
  close : energy z.s z.ρ (fun n => z.y n - g n) ≤ freeMass/8
  weight : ∀ n ∈ z.s, z.ρ n ≤ q.G*logWeight x/x
  loss : Loss z q.η g
  budget : 3*(2*loss.C*loss.L^2)*q.η^2 + loss.E ≤ freeMass/8
  detail : ∀ n ∈ z.s, n ∉ loss.removed → Nonempty (Packet H x n q.η q.A (g n))

namespace FullSample
variable {H : Finset ℕ} {q : Scale} {x : ℕ} {z : Trial H} (v : FullSample q x z)

include v in
theorem count (many : H.card = 34) (hx : 1 < x) (nz : ∀ n ∈ z.s, 0 < n) :
    AtRate (fullRate q) x z.pairs.card := by
  have localBound (n) (h : n ∈ z.s) (r : n ∉ v.loss.removed) :
      z.ρ n * v.g n ^ 2 ≤ cap q.k q.A q.G * logWeight x / x := by
    obtain ⟨a⟩ := v.detail n h r
    exact a.bound hx (nz n h) many q.coef q.eta q.count (z.measure n h) (v.weight n h)
  have mass := all_floor v.link many v.prime v.total
  have e := smooth_transfer z.measure (show z.pairs ⊆ z.s from filter_subset _ _) v.loss.removed
    mass v.close (v.loss.lost_at q.eta v.budget) v.loss.incl localBound
  exact (scale_count (cap_pos q.coef q.weight _) (by omega : 0 < x) e).mono
    (card_le_card sdiff_subset)

#print axioms count
end FullSample

/-- Every member of the sample must respect the fixed selection rule R.
Typical rules fix residues of the shift or exclude unmarked sites. -/
def FullFamily (H : Finset ℕ) (m : ℕ) (R : ℕ → Prop) : Prop :=
  ∃ q : Scale, ∃ k, ∀ x ≥ k, ∃ z : Trial H,
    (∀ n ∈ z.s, interval m x n ∧ R n) ∧ Nonempty (FullSample q x z)

theorem translate_count {H : Finset ℕ} {m : ℕ} {R : ℕ → Prop}
    (src : FullFamily H m R) (many : H.card = 34) (pos : 0 < m) :
    ∃ c > (0:ℝ), ∃ k, ∀ x ≥ k, AtRate c x (translates H m x R).card := by
  obtain ⟨q,k,hk⟩ := src
  refine ⟨(fullRate q),fullRate_pos q,max k 2,fun x hx => ?_⟩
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
end Price
end
end PrimeWindows.Gap.Bare
