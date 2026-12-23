import TriadReject

namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- Refine the greedy three-class inequality at every cutoff. -/
theorem all_cutoffs {E : ℕ → Prop} (meet : Counts.MeetsAll 50 E) {n L : ℕ}
    (fit : 6*n ≤ L+2) : 2403*n ≤ 115345*(Tally E 0 L + 1) := by
  let I := range (3*n)
  let D := Modular.allowed E L
  by_contra! less
  have d : 115345*D.card < 2403*n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Modular.restrict L)) less
  have zero : 0 ∈ D := mem_insert_self ..
  obtain ⟨A,sub,avoid,cov⟩ := greedy I D zero
  have u := avoiding fit sub avoid
  have k : A.card ≤ 145 := by
    by_contra! q
    exact u ((Counts.scales meet).2.1 _ q)
  have count : A.card = 145 := by
    by_contra h
    have step := ((card_le_card cov).trans (card_sums A D)).trans
      (Nat.mul_le_mul_right _ (show A.card ≤ 144 by omega))
    rw [show I.card = 3*n from card_range _] at step
    omega
  have l (r : Z3) : 48 ≤ Cyclic.mass A r := by
    have y := card_filter_add_card_filter_not (s:=A) (fun i : ℕ => (i:Z3)=r)
    have q := capped meet u r
    have h : A.card ≤ 97 + Cyclic.mass A r := by
      unfold Cyclic.mass
      rw [← y,add_comm]
      exact Nat.add_le_add_right q _
    omega
  obtain ⟨r,nz,apart',le,join⟩ := choose_side D
  have s (i : Z3) : n ≤ Cyclic.ways A D i := Cyclic.lower fun _ m _ => cov m
  have low := minmass count l s r
  refine reject nz zero ?_ join d low le
  intro B inside free
  have e := avoiding fit (inside.trans (union_subset (part_le I 0) (part_le I r))) free
  have g : B ⊆ B.filter fun i : ℕ => (i:Z3) ≠ -r := by
    intro i hi
    refine mem_filter.mpr ⟨hi,?_⟩
    rcases mem_union.mp (inside hi) with v|v
    · rw [(mem_part.mp v).2]
      exact (neg_ne_zero.mpr nz).symm
    · rw [(mem_part.mp v).2]
      exact apart'
  exact (card_le_card g).trans (capped meet e (-r))

theorem refined {E : ℕ → Prop} (meet : Counts.MeetsAll 50 E) :
    3472 ≤ Tally E 0 1000000 := by
  have h := all_cutoffs meet (n:=166667) (L:=1000000) (by decide)
  omega

#print axioms all_cutoffs
#print axioms refined
end
end PrimeWindows.Gap.Extract.Modular.Triad
