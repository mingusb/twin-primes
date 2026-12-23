import ChenRaw

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
noncomputable section

variable {P : Finset ℕ} {Q X D : ℕ} {w : ℕ → ℝ}

def bill (X Q : ℕ) := ∑ d ∈ Moving.divisors Q X, |remainder X d|
theorem bill_pos (X Q : ℕ) : 0 ≤ bill X Q := sum_nonneg (fun _ _ => abs_nonneg _)

theorem local_error (h : Tail.Good P) (u : 0 < Q) (o : Odd Q) (x : 1 ≤ X)
    (cut : ∀ d < D, (Q:ℝ)*d ≤ (X:ℝ)^(0.499999:ℝ))
    (endw : ∀ d, d ∣ modulus P → ¬d < D → w d = 0)
    (small : ∀ d, |w d| ≤ 1) :
    |noise X Q P w| ≤ bill X Q := by
  let A := (modulus P).divisors.filter fun d => d < D
  have sub : A.image (Q*·) ⊆ Moving.divisors Q X := by
    intro n m
    obtain ⟨d,r,rfl⟩ := mem_image.mp m
    obtain ⟨i,l⟩ := mem_filter.mp r
    have v := (Nat.mem_divisors.mp i).1
    have j : Odd d := Nat.not_even_iff_odd.mp fun t =>
      Nat.not_even_iff_odd.mpr (Tail.odd_number h) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp t).trans v))
    have g : ((Q*d:ℕ):ℝ) ≤ (X:ℝ)^(0.499999:ℝ) := by rw [Nat.cast_mul];exact cut d l
    have b : Q*d ≤ X := Nat.cast_le.mp (g.trans
      (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr x) (by norm_num)))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos u (Nat.pos_of_dvd_of_pos v (Tail.positive h)),b⟩,o.mul j,g⟩,dvd_mul_right _ _⟩
  have a : (∑ d ∈ A.image (Q*·), |remainder X d|) ≤ bill X Q :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _
  rw [sum_image (fun _ _ _ _ k => Nat.eq_of_mul_eq_mul_left u k),show A = _ from rfl,sum_filter] at a
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ a)
  apply sum_le_sum
  intro d i
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (small d)
  next g => simp [endw d (Nat.mem_divisors.mp i).1 g]

theorem band_error (X Q : ℕ) (B : Finset ℕ) (a : ∀ q ∈ B, Nat.Prime q) :
    (∑ q ∈ B, bill X (Q*q)) ≤ (log X / log 2) * bill X Q := by
  simp only [bill,Moving.divisors,sum_filter]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨l,h⟩ := mem_Icc.mp (mem_filter.mp hd).1
  by_cases b : Q ∣ d
  · have v : (B.filter fun q => Q*q ∣ d) ⊆ d.primeFactors := by
      intro q m
      obtain ⟨j,g⟩ := mem_filter.mp m
      exact Nat.mem_primeFactors.mpr ⟨a q j,(dvd_mul_left q Q).trans g,by omega⟩
    rw [if_pos b,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card v)).trans
      (Moving.bits l h)) (abs_nonneg _)
  have j (q : ℕ) : ¬ Q*q ∣ d := fun v => b ((dvd_mul_right _ _).trans v)
  simp [b,j]

theorem total_error (k : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) →
    (∑ Q ∈ Pool.pool k X, (bill X Q + ∑ q ∈ B, bill X (Q*q))) ≤ ε * forecast X := by
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [distribution (θ:=0.499999) (by norm_num) (by norm_num)
    (k+1) (show 0 < ε/2 * (log 2)^(k+1) by positivity),eventually_ge_atTop 2] with X h x
  intro B a
  let r := log X / log 2
  have g : 1 ≤ r := (one_le_div l).mpr (Real.log_le_log (by norm_num)
    (by exact_mod_cast x : (2:ℝ) ≤ X))
  have y : (∑ Q ∈ Pool.pool k X, bill X Q) ≤ r^k * smallError X 0.499999 := by
    refine le_trans ?_ (Moving.tally k X)
    unfold Pool.pool
    exact (sum_image_le_of_nonneg (fun _ _ => bill_pos _ _)).trans
      (sum_le_sum_of_subset_of_nonneg (fun _ i => Pool.tuples_sub i) fun _ _ _ => bill_pos _ _)
  calc
    _ ≤ ∑ Q ∈ Pool.pool k X, 2*r * bill X Q := by
      apply sum_le_sum
      intro Q _
      linarith only [show (∑ q ∈ B, bill X (Q*q)) ≤ r * bill X Q from band_error X Q B a,
        mul_le_mul_of_nonneg_right g (bill_pos X Q)]
    _ ≤ 2*r * (r^k * smallError X 0.499999) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left y (by linarith)
    _ = 2 * ((log X)^(k+1) * smallError X 0.499999) / (log 2)^(k+1) := by
      unfold r
      rw [pow_succ,pow_succ,div_pow]
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [h]

#print axioms local_error
#print axioms band_error
#print axioms total_error
end
end GapTwo.Chen
