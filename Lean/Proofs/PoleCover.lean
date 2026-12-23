module
public import PoleExplicit
public import BrunInputs

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

open Filter Topology Finset

/-- The two columns pay for different neighbours, so the shared prime 5
is charged twice. A pointwise limit is needed only on actual twin pairs. -/
structure Columns where
  smaller : ℕ → ℕ → ℝ
  larger : ℕ → ℕ → ℝ
  total : ℕ → ℝ
  pos₁ : ∀ k p, 0 ≤ smaller k p
  pos₂ : ∀ k p, 0 ≤ larger k p
  mass : ∀ k, HasSum (fun p => smaller k p + larger k p) (total k)

def Columns.charge (w : Columns) (k x : ℕ) :=
  w.smaller k (x-1) + w.larger k (x+1)

def Columns.Covers (w : Columns) : Prop :=
  ∀ x, TwinsAt x → ∃ a : ℝ, Tendsto (fun k => w.charge k x) atTop (𝓝 a) ∧ paidPair x ≤ a

theorem Columns.partial (w : Columns) (k N : ℕ) :
    (∑ x ∈ centers 0 N, w.charge k x) ≤ w.total k := by
  let z := centers 0 N
  let f := fun x : ℕ => x-1
  let g := fun x : ℕ => x+1
  have hh {x} (p : x ∈ z) : 3 ≤ x ∧ x < N :=
    ⟨positive (mem_filter.mp p).2,(mem_Ico.mp (mem_filter.mp p).1).2⟩
  have hf : Set.InjOn f z := by
    intro x hx y hy e
    have := hh hx
    have := hh hy
    unfold f at e
    omega
  have hg : Set.InjOn g z := by intro x _ y _ e; unfold g at e; omega
  have sf : z.image f ⊆ range (N+1) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have := hh hx
    exact mem_range.mpr (by unfold f; omega)
  have sg : z.image g ⊆ range (N+1) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have := hh hx
    exact mem_range.mpr (by unfold g; omega)
  have l := sum_le_sum_of_subset_of_nonneg sf (fun p _ _ => w.pos₁ k p)
  have r := sum_le_sum_of_subset_of_nonneg sg (fun p _ _ => w.pos₂ k p)
  rw [sum_image hf] at l
  rw [sum_image hg] at r
  have c := (w.mass k).summable.sum_le_tsum (range (N+1))
    (fun p _ => add_nonneg (w.pos₁ k p) (w.pos₂ k p))
  rw [sum_add_distrib,(w.mass k).tsum_eq] at c
  unfold charge
  rw [sum_add_distrib]
  exact (add_le_add l r).trans c

theorem Columns.pass (w : Columns) (hw : w.Covers) {M : ℝ}
    (cap : ∀ k, w.total k ≤ M) : common ≤ M := by
  have lim := smooth_sum.tendsto_sum_nat
  rw [common,smooth_sum.tsum_eq]
  apply le_of_tendsto lim
  apply Eventually.of_forall
  intro N
  change paidSum N ≤ M
  have eq : paidSum N = ∑ x ∈ centers 0 N, paidPair x := by
    simp only [paidSum,paidTerm,centers,Nat.Ico_zero_eq_range,sum_filter]
  rw [eq]
  have ev (x : ℕ) (hx : x ∈ centers 0 N) :
      ∃ a : ℝ, Tendsto (fun k => w.charge k x) atTop (𝓝 a) ∧ paidPair x ≤ a :=
    hw x (mem_filter.mp hx).2
  choose! a ha ba using ev
  apply le_trans (sum_le_sum ba)
  exact le_of_tendsto (tendsto_finsetSum (centers 0 N) ha)
    (Eventually.of_forall (fun k => (w.partial k N).trans (cap k)))

theorem series (w : Columns) (cover : w.Covers) {b : ℝ} (hb : minB ≤ b)
    (spec : ∀ k, Spectral b (w.total k)) :
    common ≤ 0.23443714806741 :=
  w.pass cover (fun k => analytic hb (spec k))

#print axioms series

end
end PrimeWindows.Brun.Pole
