module
public import GapGuardWindow

@[expose] public section


/-! Apply the same finite bound to the raw translation count and
to the two-hit test. The outgoing square is the original outer square. -/
namespace PrimeWindows.Gap.Flanks
open Finset Classical Bare Guard Progression
noncomputable section

variable {H B : Finset ℕ} {z : Trial H} {D R Z M L x : ℕ}
def strangers (z : Trial H) (B : Finset ℕ) (D R : ℕ) :=
  (z.s \ B).filter fun n => ¬Quiet H D R n
def selected (z : Trial H) (Z D R : ℕ) :=
  z.pairs.filter fun n => Clear H Z n ∧ Quiet H D R n

structure Setup (z : Trial H) (B : Finset ℕ) (D R Z M L : ℕ) : Prop where
  size : H.card = 34
  small : ∀ a ∈ H, a ≤ D
  depth : 1 < Z
  cut : Z^280 ≤ M
  sub : z.s ⊆ range L
  late : ∀ n ∈ z.s, Z+R < n
  rough : ∀ n ∈ z.s, n ∉ B → Clear H Z n

namespace Setup

theorem stray (w : Setup z B D R Z M L) (d : ℕ → ℝ) {U : ℝ}
    (pos : 0 ≤ U) (cap : ∀ n ∈ z.s, n ∉ B → z.ρ n * d n ^ 2 ≤ U) :
    energy (strangers z B D R) z.ρ d ≤ waste D R Z M L * U := by
  have mem (n) (m : n ∈ strangers z B D R) := mem_sdiff.mp (mem_filter.mp m).1
  have price := price_bad (s:=strangers z B D R) (d:=d) (ρ:=z.ρ)
    (fun n h => cap n (mem n h).1 (mem n h).2)
  exact price.trans (mul_le_mul_of_nonneg_right (window w.size w.small w.depth w.cut w.sub
    (fun n h => w.late n (mem n h).1) (fun _ h => (mem _ h).1)
    (fun n h => w.rough n (mem n h).1 (mem n h).2)
    (fun _ h => (mem_filter.mp h).2)) pos)

theorem local_mass (w : Setup z B 156 R Z M L) {b : ℕ} (fit : Fit H)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : ∀ n ∈ z.s, b < n) (src : Schur.Ready z) (d : ℕ → ℝ)
    (inside : B ⊆ z.s)
    (smooth : energy z.s z.ρ (fun n => z.y n-d n) ≤ tol)
    (small : energy B z.ρ d ≤ tol) {U : ℝ}
    (pos : 0 ≤ U) (cap : ∀ n ∈ z.s, n ∉ B → z.ρ n * d n ^ 2 ≤ U)
    (loss : waste 156 R Z M L * U ≤ tol) :
    Schur.newMass < charge z Z R := by
  have sub : strangers z B 156 R ⊆ z.s := (filter_subset _ _).trans sdiff_subset
  exact retained fit apart late src d inside sub w.rough
    (fun n h x y => by
      by_contra u
      exact y (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,x⟩,u⟩))
    smooth small ((w.stray d pos cap).trans loss)

theorem isolated_count {q : Scale}
    (v : Price.FullSample q x z) (w : Setup z v.loss.removed D R Z M L)
    (hx : 1 < x)
    (half : 3*(2*v.loss.C*v.loss.L^2)*q.η^2 + v.loss.E ≤ Price.freeMass/16)
    (loss : waste D R Z M L * (cap q.k q.A q.G * logWeight x / x) ≤ Price.freeMass/16) :
    AtRate (Price.fullRate q) x (selected z Z D R).card := by
  let E := strangers z v.loss.removed D R
  have localBound (n) (h : n ∈ z.s) (r : n ∉ v.loss.removed) :
      z.ρ n * v.g n ^ 2 ≤ cap q.k q.A q.G * logWeight x / x := by
    obtain ⟨a⟩ := v.detail n h r
    exact a.bound hx (by have := w.late n h; omega) w.size q.coef q.eta q.count
      (z.measure n h) (v.weight n h)
  have g : E ⊆ z.s := (filter_subset _ _).trans sdiff_subset
  have pos := cap_pos q.coef q.weight q.k
  have cost := (w.stray v.g (by unfold logWeight; positivity) localBound).trans loss
  have a : energy (v.loss.removed ∪ E) z.ρ v.g ≤ Price.freeMass/8 := by
    have s := union_energy (d:=v.g) z.measure v.loss.incl g
    change energy E z.ρ v.g ≤ _ at cost
    linarith only [s,cost,v.loss.lost_at q.eta half]
  have sub : z.pairs \ (v.loss.removed ∪ E) ⊆ selected z Z D R := by
    intro n h
    obtain ⟨m,u⟩ := mem_sdiff.mp h
    have t := (mem_filter.mp m).1
    have f : n ∉ v.loss.removed := fun c => u (mem_union_left _ c)
    refine mem_filter.mpr ⟨m,w.rough n t f,?_⟩
    by_contra no
    exact u (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨t,f⟩,no⟩))
  have y := smooth_transfer z.measure (show z.pairs ⊆ z.s from filter_subset _ _)
    (v.loss.removed ∪ E) (Price.all_floor v.link w.size v.prime v.total) v.close a
    (union_subset v.loss.incl g)
    (fun n h f => localBound n h (fun k => f (mem_union_left _ k)))
  exact (scale_count pos (by omega : 0 < x) y).mono (card_le_card sub)

#print axioms local_mass
#print axioms isolated_count
end Setup
end
end PrimeWindows.Gap.Flanks
