module
public import PrimeLoad

@[expose] public section


/-! Control the large and small prime factors simultaneously. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

theorem heavy_prime_sum {m : ℕ} {u q : ℝ} (hm : 0 < m)
    (h : log m ≤ exp u) (hu : 1 ≤ u) (hi : q ≤ 1)
    (price : exp (u*q) ≤ u*(u*q)/1024) :
    ∑ p ∈ m.primeFactors.filter (fun p : ℕ => exp u < (p:ℝ)), (p:ℝ)^(q-1) ≤ u/1024 := by
  have up : 0 < u := by linarith
  let C := (exp u)^(q-1)/u
  have cp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ p ∈ m.primeFactors.filter (fun p : ℕ => exp u < (p:ℝ)), C * log p := by
      apply sum_le_sum
      intro p hp
      have e := (mem_filter.mp hp).2
      have b : u ≤ log p := (le_log_iff_exp_le (by linarith [exp_pos u])).mpr e.le
      apply (rpow_le_rpow_of_nonpos (exp_pos u) e.le (sub_nonpos.mpr hi)).trans
      calc
        _ = C*u := (div_mul_cancel₀ _ up.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left b cp
    _ ≤ C*exp u := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ cp
      apply le_trans _ (log_multipliers hm h)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hp _ =>
        log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primeFactors.mp hp).1.pos)
    _ ≤ _ := by
      unfold C
      rw [div_mul_eq_mul_div,rpow_sub_one (exp_pos u).ne',div_mul_cancel₀ _ (exp_pos u).ne',
        rpow_def_of_pos (exp_pos u),log_exp]
      apply (div_le_iff₀ up).mpr
      nlinarith only [price,mul_le_mul_of_nonneg_left hi (sq_nonneg u)]

theorem factor_load {m : ℕ} {u q : ℝ} (hm : 0 < m) (h : log m ≤ exp u)
    (hu : 1 ≤ u) (hq : 0 < q) (hi : q ≤ 1)
    (small : q * exp (u*q/2) ≤ 1/1024)
    (price : exp (u*q) ≤ u*(u*q)/1024) (tiny : exp 1024 ≤ u/1024) :
    ∑ p ∈ m.primeFactors, (p:ℝ)^(q-1) ≤ u/32 := by
  rw [← sum_filter_add_sum_filter_not m.primeFactors (fun p : ℕ => exp u < (p:ℝ))]
  let s := m.primeFactors.filter fun p : ℕ => ¬ exp u < (p:ℝ)
  have low : ∑ p ∈ s, (p:ℝ)^(q-1) ≤ 25*u/1024 := by
    rw [← sum_filter_add_sum_filter_not s (fun p : ℕ => 1024 ≤ log p)]
    have a := light_prime_sum hu hq hi small price (s.filter (fun p : ℕ => 1024 ≤ log p))
      (fun p hp => by
        obtain ⟨b,c⟩ := mem_filter.mp hp
        obtain ⟨d,e⟩ := mem_filter.mp b
        exact ⟨(Nat.mem_primeFactors.mp d).1,le_of_not_gt e,c⟩)
    let t := s.filter (fun p : ℕ => ¬ 1024 ≤ log p)
    have b : ∑ p ∈ t, (p:ℝ)^(q-1) ≤ u/1024 := by
      have pp (p : ℕ) (hp : p ∈ t) : 0 < p :=
        (Nat.mem_primeFactors.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.pos
      have sub : t ⊆ Icc 1 ⌊exp 1024⌋₊ := by
        intro p hp
        have e : log p ≤ 1024 := le_of_not_ge (mem_filter.mp hp).2
        exact mem_Icc.mpr ⟨pp p hp,Nat.le_floor ((log_le_iff_le_exp
          (show 0 < (p:ℝ) by exact_mod_cast pp p hp)).mp e)⟩
      apply (sum_le_card_nsmul _ _ 1 (fun p hp =>
        rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (pp p hp))
          (sub_nonpos.mpr hi))).trans
      rw [nsmul_eq_mul,mul_one]
      have b := card_le_card sub
      rw [Nat.card_Icc,Nat.add_sub_cancel] at b
      exact (Nat.cast_le.mpr b).trans ((Nat.floor_le (exp_pos _).le).trans tiny)
    exact (add_le_add a b).trans (by linarith)
  exact (add_le_add (heavy_prime_sum hm h hu hi price) low).trans
    (by linarith)

end
end SingleBase.Pom
