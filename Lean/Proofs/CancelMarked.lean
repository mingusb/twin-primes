module
public import CancelCharge

@[expose] public section


namespace Calculator.ChenCharge.Coupon
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {x p d r s t y z : ℕ}


def links (x p d : ℕ) := (smalls x p).filter fun u => size x u + size x d < 17/42

theorem three (h : r ∈ smalls x p ∧ s ∈ smalls x p ∧ t ∈ smalls x p)
    (a : size x r < size x s) (b : size x s < size x t)
    (m : size x t + size x d < 17/42) : 3 ≤ eligible x p d := by
  have rs : r ≠ s := by intro l; rw [l] at a; exact lt_irrefl _ a
  have st : s ≠ t := by intro l; rw [l] at b; exact lt_irrefl _ b
  have rt : r ≠ t := by intro l; rw [l] at a; linarith only [a,b]
  have i : ({r,s,t} : Finset ℕ) ⊆ links x p d := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    unfold links
    rw [mem_filter]
    rcases hv with rfl|rfl|rfl
    · exact ⟨h.1,by linarith only [a,b,m]⟩
    · exact ⟨h.2.1,by linarith only [b,m]⟩
    · exact ⟨h.2.2,m⟩
  rw [show 3 = ({r,s,t} : Finset ℕ).card by simp [rs,rt,st]]
  exact card_le_card i

/-- Covers both middle-factor sectors. No assumption on the
number of small factors other than the rank of s is needed. -/
theorem absent (h : r ∈ smalls x p ∧ s ∈ smalls x p ∧ t ∈ smalls x p)
    (a : size x r < size x s) (b : size x s < size x t)
    (m : size x t + size x d < 17/42) (hd : d ∈ middle x p)
    (hz : z ∈ middle x p) (lo : 17/42 < size x s + size x z)
    (second : ∀ u ∈ smalls x p, u ≠ r → size x s ≤ size x u)
    (v : j x p = 0) : More x p := by
  refine Or.inl ⟨v,⟨d,hd,three h a b m⟩,z,hz,?_⟩
  have i : links x p z ⊆ {r} := by
    intro u hu
    obtain ⟨w,e⟩ := mem_filter.mp hu
    rw [mem_singleton]
    by_contra t
    linarith only [second _ w t,e,lo]
  exact (card_le_card i).trans (le_of_eq (card_singleton _))

/-- The last sector has a fourth small prime beyond the cutoff.
The original four-small-prime saving would require all four links. -/
theorem short (h : r ∈ smalls x p ∧ s ∈ smalls x p ∧ t ∈ smalls x p)
    (a : size x r < size x s) (b : size x s < size x t)
    (m : size x t + size x d < 17/42) (hd : middle x p = {d})
    (hy : y ∈ smalls x p) (lo : 17/42 < size x y + size x d)
    (v : 1 ≤ j x p) (hk : k x p = 4) : More x p := by
  refine Or.inr ⟨v,hk,d,hd,le_antisymm ?_ (three h a b m)⟩
  have n : y ∉ links x p d := fun h => (not_lt_of_ge lo.le) (mem_filter.mp h).2
  have s : links x p d ⊂ smalls x p := ⟨filter_subset _ _,fun w => n (w hy)⟩
  have u : eligible x p d < k x p := card_lt_card s
  omega

theorem original (hd : d ∈ middle x p)
    (v : 1 ≤ j x p) (hk : 3 ≤ k x p)
    (h : ∀ u ∈ smalls x p, size x u + size x d < 17/42) : Old x p := by
  have e : eligible x p d = k x p := by
    rw [eligible,k,filter_true_of_mem h]
  exact ⟨v,d,hd,e.symm,e.symm ▸ hk⟩



