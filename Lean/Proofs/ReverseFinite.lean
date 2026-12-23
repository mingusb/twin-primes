module
public import ReverseAP
public import Shared

@[expose] public section


/-! Decouple the size of the prime interval from the sieve parameter.
The least-divisor pairing in Strip.SurvivorRosser applies to any odd
input once its least prime factor belongs to the sieving set. -/
namespace GapTwo.Left
open Strip Strip.Survivor Finset Real Filter Classical GapTwo.Shared
noncomputable section

def pass (t n : ℕ) : Prop := (2*t+2)^3 < n.minFac^11

variable {t X p : ℕ} {D : Finset ℕ → ℝ}

theorem least_mem' (o : Odd p) (h : ¬keep t p) : (p+2).minFac ∈ small t := by
  have pr := Nat.minFac_prime (show p+2 ≠ 1 by omega)
  have gt : 3 ≤ (p+2).minFac := by
    have dv := Nat.minFac_dvd (p+2)
    have ne : (p+2).minFac ≠ 2 := by
      intro eq
      rw [eq] at dv
      obtain ⟨k,hk⟩ := o
      omega
    have := pr.two_le
    omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨gt,?_⟩,pr,le_of_not_gt h⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  exact (Nat.pow_le_pow_right pr.pos (by decide : 3 ≤ 11)).trans (le_of_not_gt h)

theorem row' (o : Odd p) :
    ∑ s ∈ active t D p, sign s ≤ if keep t p then 1 else 0 := by
  rw [Survivor.difference]
  split
  next h =>
    have sub : (active t D p).filter (fun s => Even s.card) ⊆ {∅} := by
      intro s hs
      have m := (mem_filter.mp hs).1
      rw [mem_singleton]
      by_contra bad
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr bad
      have a := (mem_filter.mp (part (mem_filter.mp m).1 hq)).2.2
      exact (not_le.mpr h) ((Nat.pow_le_pow_left (least m hq) 11).trans a)
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    exact_mod_cast (card_le_card sub).trans (card_singleton _).le
  next h =>
    apply sub_nonpos.mpr
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (toggle (p+2).minFac) _ (toggle_injective _).injOn
    intro s hs
    obtain ⟨m,a⟩ := mem_filter.mp hs
    exact mem_filter.mpr (toggle_active m a (least_mem' o h))




end
end GapTwo.Left
