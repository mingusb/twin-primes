module
public import ConductorCover

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 4600

def core (b : ℝ) (N p : ℕ) := sqr b p (p+2) N + sqr b p (p-2) N
def sieve (b : ℝ) (N p : ℕ) := full b p (p+2) N + full b p (p-2) N

theorem base_nonneg (b : ℝ) (N p : ℕ) : 0 ≤ core b N p :=
  add_nonneg (nonneg ..) (nonneg ..)

theorem under (b : ℝ) (N p : ℕ) : core b N p ≤ sieve b N p :=
  add_le_add (compare ..) (compare ..)

def twinColumns {b : ℝ} (s : ∀ N, Summable (sieve b N)) : Columns where
  smaller N p := sqr b p (p+2) N
  larger N p := sqr b p (p-2) N
  total N := ∑' p, core b N p
  pos₁ := fun _ _ => nonneg ..
  pos₂ := fun _ _ => nonneg ..
  mass := fun k => ((s k).of_nonneg_of_le (base_nonneg b k) (under b k)).hasSum

attribute [local irreducible] full sqr common
theorem at_only {b : ℝ} {f g : ℕ → ℕ → ℝ} {p : ℕ}
    (h : ∀ k : ℕ, f k p = g k p) (s : Supports b f p) : Supports b g p := by
  unfold Supports at *
  simp only [← h]
  exact s

theorem cover_twins {b : ℝ} (hb : minB ≤ b) (hg : Lower b)
    (s : ∀ N, Summable (sieve b N)) : RawCover b (twinColumns s) := by
  intro x hx
  have ho : 3 ≤ x := positive hx
  have pl : Nat.Prime (x-1+2) := by rw [show x-1+2 = x+1 by omega]; exact hx.2
  have ph : Nat.Prime (x+1-2) := by rw [show x+1-2 = x-1 by omega]; exact hx.1
  constructor
  · apply at_only _ (paid hb hg hx.1 pl (by omega))
    intro k
    rfl
  · apply at_only _ (paid hb hg hx.2 ph (by omega))
    intro k
    rfl

/-- The only weight sums still to be estimated here are G and the
specified double sieve. No choice of covering arrays is an input. -/
theorem from_sieve {b : ℝ} (hb : minB ≤ b) (hg : Lower b)
    (s : ∀ N, Summable (sieve b N))
    (spec : ∀ N, Spectral b (∑' p, sieve b N p)) :
    common ≤ 0.23443714806741 := by
  apply (twinColumns s).pass (cover hb (cover_twins hb hg s))
  intro k
  have t := (s k).of_nonneg_of_le (base_nonneg b k) (under b k)
  exact (t.tsum_le_tsum (under b k) (s k)).trans (analytic hb (spec k))

#print axioms cover_twins
#print axioms from_sieve
end
end PrimeWindows.Brun.Pole.Gu
