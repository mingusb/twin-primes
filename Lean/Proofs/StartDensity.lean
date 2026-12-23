module
public import ForceUnion
public import GapPresieveDensity

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


def samples (H : Finset ℕ) (x : ℕ) := shifts (cutoff x).primesLE (choices H)
def tariff := Bare.volume (Nat.primesLE 34) / fraction 34 34

theorem tariff_pos : 0 < tariff := by
  have u := (range_bounds (by decide : 0 < 34) (le_refl 34)).1
  exact div_pos (prod_pos (fun _ i => Nat.cast_pos.mpr (Nat.mem_primesLE.mp i).2.pos)) u

theorem count_samples (x : ℕ) (a : Admissible H) : 0 < (samples H x).card :=
  (prod_pos fun _ i => choices_nn a (Nat.mem_primesLE.mp i).2).trans_le
    (independent_choices (fun _ i => (Nat.mem_primesLE.mp i).2)
      (A:=choices H) (fun _ _ => filter_subset _ _))

theorem shift_clear {n : ℕ} (a : n % wheel (cutoff x) ∈ samples H x) :
    Clear H (cutoff x) n := by
  intro h t p hp m b
  have v := (mem_filter.mp a).2 p (Nat.mem_primesLE.mpr ⟨m,hp⟩)
  have z : n ≡ n % wheel (cutoff x) % p [MOD p] :=
    respects hp m (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm
  exact (mem_filter.mp v).2 h t
    (Nat.modEq_zero_iff_dvd.mp ((z.add_right h).symm.trans (Nat.modEq_zero_iff_dvd.mpr b)))

theorem sum_density (h : 34 ≤ cutoff x) (c : H.card=34) (a : Admissible H) :
    fraction 34 34 * (∏ p ∈ (cutoff x).primesLE, normalizer p) ≤
      Bare.volume (Nat.primesLE 34) * ((samples H x).card / Bare.volume (cutoff x).primesLE) := by
  let S := Nat.primesLE 34
  let P := rough 34 (cutoff x)
  have st : S ∪ P = (cutoff x).primesLE := union_sdiff_of_subset (Nat.primesLE_mono h)
  have su : P ⊆ Ioc 34 (cutoff x) :=
    fun _ m => mem_Ioc.mpr ⟨(ends_rough m).1,(ends_rough m).2.1⟩
  have z : Disjoint S P := disjoint_sdiff_self_right
  have pr (p) (i : p ∈ S ∪ P) := (Nat.mem_primesLE.mp (st ▸ i)).2
  have v := Bare.density c h su z pr (A:=choices H)
    (fun _ _ => filter_subset _ _)
    (fun _ i => card_pos.mp (choices_nn a (Nat.mem_primesLE.mp i).2)) (fun _ _ => rfl)
  rw [st] at v
  exact v

theorem same_norm (x : ℕ) : (∏ p ∈ (cutoff x).primesLE, normalizer p) *
    Bare.logWeight x = Erase.scale x ^34 := by
  let P := (cutoff x).primesLE
  have wp : (wheel (cutoff x):ℝ) = ∏ p ∈ P, (p:ℝ) := Nat.cast_prod _ _
  have r : (∏ p ∈ P, (1-1/(p:ℝ))) = ((wheel (cutoff x)).totient:ℝ) / wheel (cutoff x) := by
    have t : (↑(wheel (cutoff x)).totient:ℝ) = ∏ p ∈ P, ((p:ℝ)-1) :=
      tot (fun _ h => (Nat.mem_primesLE.mp h).2)
    rw [wp,t,← prod_div_distrib]
    refine prod_congr rfl ?_
    intro p hp
    have e : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
    field_simp
  unfold normalizer Bare.logWeight Erase.scale
  dsimp
  rw [prod_pow,r,← mul_pow,div_mul_eq_mul_div]
#print axioms sum_density
#print axioms same_norm

end
end PrimeWindows.Gap.Frequency
