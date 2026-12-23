import GapEndpointAll
import GapRate156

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

theorem prime_starts {R : ℕ → Prop} (src : FullFamily h34 2 R) :
    ∃ c > (0:ℝ), ∃ k, ∀ x ≥ k, AtRate c x (near 156 x).card := by
  obtain ⟨c,pos,k,h⟩ := translate_count src data34.1 (by decide)
  refine ⟨c/34,by positivity,max 312 k,fun x hx => ?_⟩
  have z := (h x (by omega)).mono (starts_ratio (by omega : 312 ≤ x) R)
  unfold AtRate at *
  push_cast at z
  linarith only [z]

theorem each_fiber {H : Finset ℕ} {m p a : ℕ} (pos : 0 < m) (fit : Fit H)
    (src : FullFamily H m (fun n => n ≡ a [MOD p])) (no : ¬RecursWithin 154) :
    ∃ c > (0:ℝ), ∃ k, ∀ x ≥ k, AtRate c x (fiber m x p a).card := by
  obtain ⟨c,l,k,h⟩ := translate_count src fit.1 pos
  obtain ⟨b,hb⟩ := separation no
  refine ⟨c,l,max k b,fun x hx => ?_⟩
  apply (h x (by omega)).mono
  apply card_le_card
  intro n hn
  obtain ⟨i,w,r,z⟩ := translate_data hn
  have g := endpoints fit hb ((le_of_max_le_right hx).trans_lt w.1) z
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨i,w,g⟩,r⟩

def AllClasses : Prop := ∀ H, Fit H → ∀ p a, Nat.Prime p → good H p a →
  ∀ m, 0 < m → FullFamily H m (fun n => n ≡ a [MOD p])

theorem rate_or_short (src : AllClasses) {p a m : ℕ}
    (hp : p.Prime) (big : 73 ≤ p) (lo : ¬p ∣ a) (hi : ¬p ∣ a+156)
    (pos : 0 < m)
    (cheap : ∀ c > (0:ℝ), ∀ k, ∃ x ≥ k, ((fiber m x p a).card:ℝ)*logWeight x < c*x) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨H,fit,tag⟩ := Progression.cover hp big lo hi
  obtain ⟨c,l,k,h⟩ := each_fiber pos fit (src H fit p a hp tag m pos) no
  obtain ⟨x,hx,v⟩ := cheap c l k
  exact v.not_ge (h x hx)


#print axioms translate_count
#print axioms prime_starts
#print axioms each_fiber
#print axioms rate_or_short
end Price
end
end PrimeWindows.Gap.Bare
