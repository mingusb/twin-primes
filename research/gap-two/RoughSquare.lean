import Starter
import AllTriples

/-! The Selberg square used for the triple estimate is one on every
rough start, not only on prime starts. This extension lets us charge
the same packets against both tests in one and the same window. -/
namespace GapTwo.Left
open Strip Strip.Survivor.Ordinary Finset Real Filter Classical
open scoped Topology
noncomputable section

variable {δ r : ℝ} {t X n : ℕ}

theorem unit_rough (k : δ < 1/2) (h : radius X δ < n.minFac) :
    sqWeight X δ n = 1 := by
  unfold sqWeight
  rw [sum_eq_single_of_mem 1 (contains_one X k)]
  · simp [coeff_one X k]
  intro d hd ne
  have lt := (mem_carrier.mp hd).2.trans_lt h
  have dp := Nat.pos_of_dvd_of_pos (mem_carrier.mp hd).1
    (MathlibNt.SieveTheory.LiuWeight.liuPaperQModulus_squarefree _ _).ne_zero.bot_lt
  have a : ¬ d ∣ n := fun dv => lt.not_ge (Nat.minFac_le_of_dvd (by omega) dv)
  simp [a]

theorem threshold (ur : r ≤ 1) (x : 1 ≤ X)
    (p : pass (auxSize X r) n) : (2*(X:ℝ))^(r*(3/11)) < n.minFac := by
  have a : (X:ℝ)^r ≤ auxSize X r := by
    have v := Nat.lt_floor_add_one ((X:ℝ)^r)
    simpa [auxSize,height] using v.le
  have b : (2*(X:ℝ))^r ≤ 2*(auxSize X r:ℝ)+2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h : (2:ℝ)^r ≤ 2 := (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) ur).trans_eq (Real.rpow_one _)
    linarith only [mul_le_mul h a (by positivity) (by norm_num)]
  have u : (2*(auxSize X r:ℝ)+2)^3 < (n.minFac:ℝ)^11 := by exact_mod_cast p
  have s := (pow_le_pow_left₀ (by positivity) b 3).trans_lt u
  by_contra! w
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) w 11
  rw [← Real.rpow_mul_natCast (by positivity),
    show r*(3/11)*((11:ℕ):ℝ)=r*((3:ℕ):ℝ) by ring,
    Real.rpow_mul_natCast (by positivity)] at v
  exact s.not_ge v

theorem long_enough (ur : r ≤ 1) (x : 1 ≤ X)
    (k : δ < 1/2) (l : 1/4-δ/2 ≤ r*(3/11)) (p : pass (auxSize X r) n) :
    radius X δ < n.minFac := by
  have a : (radius X δ:ℝ) ≤ (aux X:ℝ)^(1/4-δ/2:ℝ) :=
    Nat.floor_le (by positivity)
  have b : (aux X:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast twice x
  have j : (1:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show 1 ≤ 2*X by omega)
  apply (Nat.cast_lt (α:=ℝ)).mp
  exact ((a.trans (Real.rpow_le_rpow (by positivity) b (by linarith))).trans
    (Real.rpow_le_rpow_of_exponent_le j l)).trans_lt (threshold ur x p)

theorem filtered_majorant (ur : r ≤ 1) (x : 1 ≤ X)
    (k : δ < 1/2) (l : 1/4-δ/2 ≤ r*(3/11)) :
    ((minus X (auxSize X r)).card:ℝ) ≤ Packet.majorant X Triple.grouped δ := by
  let S := minus X (auxSize X r)
  let work := Packet.pairs X Triple.grouped
  let hits := work.filter fun v => candidate v ∈ S
  have sub : S ⊆ hits.image candidate := by
    intro n hn
    obtain ⟨m,hm,s,hs,e⟩ := Shared.cover_all X n (mem_filter.mp hn).1
    have he : candidate ⟨m,s⟩ = n := by simp [candidate,e]
    exact mem_image.mpr ⟨⟨m,s⟩,mem_filter.mpr
      ⟨mem_sigma.mpr ⟨hm,hs⟩,he.symm ▸ hn⟩,he⟩
  have u (i : Pair) (hi : i ∈ hits) : sqWeight X δ (candidate i) = 1 :=
    unit_rough k (long_enough ur x k l (mem_filter.mp (mem_filter.mp hi).2).2)
  calc
    _ ≤ (hits.card:ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
    _ = ∑ i ∈ hits, sqWeight X δ (candidate i) := by
      rw [sum_congr rfl u,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

#print axioms unit_rough
#print axioms threshold
#print axioms filtered_majorant
end
end GapTwo.Left
