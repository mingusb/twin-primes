import FermatBank

/-! Transfer the exact Erdős 1057 target of Kohlmeyer, Kruer, Howe and
Huffman. The premise 'Source' is explicit. In a separate build against
their original toolchain, GateCheck applies this argument to Bounty.target.
No input in this file concerns the translated pair (p,p+2). -/
namespace SingleBase.Gate
open Finset Filter Topology
noncomputable section

def universal (n : ℕ) : Prop :=
  ∀ b ≥ 1, n.Coprime b → n ∣ b^(n-1)-1 ∧ ¬n.Prime ∧ 1 < n

def total (x : ℝ) : ℝ := (Set.ncard {n : ℕ | universal n ∧ (n:ℝ) ≤ x} : ℝ)

def Source := Tendsto (fun x : ℝ => Real.log (total x) / Real.log x) atTop (𝓝 1)

def failures (N : ℕ) :=
  (Ioc 3 N).filter (fun n : ℕ => 2^(n-1) ≡ 1 [MOD n] ∧ ¬n.Prime)

theorem one_base {n : ℕ} (h : universal n) :
    3 < n ∧ 2^(n-1) ≡ 1 [MOD n] ∧ ¬n.Prime := by
  obtain ⟨_,bad,large⟩ := h 1 le_rfl (by simp)
  have high : 3 < n := by
    have a : n ≠ 2 := by rintro rfl; exact bad Nat.prime_two
    have b : n ≠ 3 := by rintro rfl; exact bad Nat.prime_three
    omega
  have odd : Odd n := by
    rw [Nat.odd_iff]
    by_contra even
    have hn : n % 2 = 0 := Nat.mod_two_ne_one.mp even
    have rel : n.Coprime (n-1) := by
      have a : (1+(n-1)).Coprime (n-1) := Nat.coprime_add_self_left.mpr (by simp)
      rwa [show 1+(n-1)=n by omega] at a
    have t := (h (n-1) (by omega) rel).1
    have first : 1 ≡ (n-1)^(n-1) [MOD n] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr t
    have sq : (n-1)^2 ≡ 1 [MOD n] := by
      apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]
      refine ⟨n-2,?_⟩
      have z : n-1 = (n-2)+1 := by omega
      rw [z]
      have w : (n-2+1)^2 = 1 + n*(n-2) := by
        nth_rw 2 [show n = n-2+2 by omega]
        ring
      omega
    have f := (sq.pow ((n-2)/2)).mul_right (n-1)
    rw [← pow_mul, ← pow_succ,one_pow,one_mul,
      show 2*((n-2)/2)+1=n-1 by omega] at f
    have := (first.trans f).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have y := (h 2 (by decide) (Nat.coprime_two_right.mpr odd)).1
  exact ⟨high,((Nat.modEq_iff_dvd' (Nat.two_pow_pos (n-1))).mpr y).symm,bad⟩

theorem dominates (N : ℕ) : total N ≤ ((failures N).card:ℝ) := by
  have sub : {n : ℕ | universal n ∧ (n:ℝ) ≤ (N:ℝ)} ⊆ (failures N : Set ℕ) := by
    intro n h
    obtain ⟨u,l⟩ := h
    obtain ⟨big,rest⟩ := one_base u
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨big,by exact_mod_cast l⟩,rest⟩
  have fin := Set.ncard_le_ncard sub (failures N).finite_toSet
  rw [Set.ncard_coe_finset] at fin
  unfold total
  exact_mod_cast fin

theorem source_at_naturals (src : Source) :
    Tendsto (fun N : ℕ => Real.log (total N) / Real.log N) atTop (𝓝 1) :=
  src.comp tendsto_natCast_atTop_atTop

theorem power (src : Source) {r : ℝ} (pos : 0 < r) (less : r < 1) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^r < ((failures N).card:ℝ) := by
  have good : ∀ᶠ N : ℕ in atTop, r < Real.log (total N) / Real.log N :=
    (source_at_naturals src).eventually (Ioi_mem_nhds less)
  filter_upwards [good,eventually_gt_atTop 1] with N f l
  have hN : (1:ℝ) < N := by exact_mod_cast l
  have f := (lt_div_iff₀ (Real.log_pos hN)).mp f
  have y : 0 < total N := by
    have nonneg : 0 ≤ total N := by unfold total;positivity
    by_contra! no
    rw [le_antisymm no nonneg,Real.log_zero] at f
    exact (mul_pos pos (Real.log_pos hN)).not_gt f
  apply lt_of_lt_of_le _ (dominates N)
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hN) r) y).mp
  rwa [Real.log_rpow (zero_lt_one.trans hN)]

theorem full_exponent (src : Source) :
    Tendsto (fun N : ℕ => Real.log (failures N).card / Real.log N) atTop (𝓝 1) := by
  have nonzero : ∀ᶠ N : ℕ in atTop, 0 < total N := by
    have nearby : ∀ᶠ N : ℕ in atTop, 0 < Real.log (total N) / Real.log N :=
      (source_at_naturals src).eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [nearby] with N h
    have p : 0 ≤ total N := by unfold total;positivity
    by_contra! q
    simp [le_antisymm q p] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (source_at_naturals src)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [nonzero,eventually_gt_atTop 1] with N h v
    have p : (1:ℝ) < N := by exact_mod_cast v
    exact div_le_div_of_nonneg_right (Real.log_le_log h (dominates N)) (Real.log_pos p).le
  · filter_upwards [nonzero,eventually_gt_atTop 1] with N h v
    have p : (1:ℝ) < N := by exact_mod_cast v
    have bound : (failures N).card ≤ N := (card_le_card
      (show failures N ⊆ Ioc 3 N from filter_subset ..)).trans
        (by rw [Nat.card_Ioc];omega)
    exact (div_le_one (Real.log_pos p)).mpr
      (Real.log_le_log (h.trans_le (dominates N)) (by exact_mod_cast bound))

theorem no_power (src : Source) {r : ℝ} (pos : 0 < r) (less : r < 1) :
    ¬ ∃ K : ℝ, ∃ᶠ N : ℕ in atTop, ((failures N).card:ℝ) ≤ K*(N:ℝ)^r := by
  rintro ⟨K,small⟩
  let t := (1-r)/2
  have tp : 0 < t := by unfold t;linarith
  have g : Tendsto (fun N : ℕ => (N:ℝ)^t) atTop atTop :=
    (tendsto_rpow_atTop tp).comp tendsto_natCast_atTop_atTop
  apply small
  filter_upwards [power src (add_pos tp pos) (by unfold t;linarith),
    g.eventually (eventually_gt_atTop K),eventually_gt_atTop 0] with N big lt pn
  have nz : (0:ℝ) < N := by exact_mod_cast pn
  rw [not_le]
  rw [Real.rpow_add nz] at big
  exact lt_trans (mul_lt_mul_of_pos_right lt (Real.rpow_pos_of_pos nz _)) big

#print axioms no_power
#print axioms power
#print axioms full_exponent
end
end SingleBase.Gate
