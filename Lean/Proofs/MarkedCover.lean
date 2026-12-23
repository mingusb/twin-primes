module
public import MarkedBulk

@[expose] public section


namespace GapTwo.Ford
open Strip Strip.Survivor Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def exceptional (j X : ℕ) :=
  (primes X).filter fun p => (Tail.hit (small j X) (p+2)).card < j

theorem cover {X : ℕ} (x : 1 < X) (j : ℕ) :
    Tail.few X (j+1) ⊆ exceptional j X ∪
      ((subsets j X).biUnion fun S => cell (big X) S X) := by
  intro p m
  obtain ⟨b,k⟩ := mem_filter.mp m
  have u := (mem_Ioc.mp (mem_filter.mp b).1).1
  have l : X < p+2 := by omega
  by_cases a : (Tail.hit (small j X) (p+2)).card < j
  · exact mem_union_left _ (mem_filter.mpr ⟨b,a⟩)
  have f : ¬ Tilt.full X (p+2) := by
    intro w
    have q : 2 ≤ cardFactors (p+2) := by
      by_contra! v
      exact (Thin.omitted x (by norm_num : (1:ℝ)/4.001 * ((1:ℕ):ℝ) ≤ 1)
        (by norm_num) l (by omega)).not_ge w
    obtain ⟨i,y⟩ : ∃ i, cardFactors (p+2) = i+2 := ⟨cardFactors (p+2)-2,by omega⟩
    have t : small j X ⊆ Tilt.sample (Tilt.width i) X := by
      apply nest x.le (by unfold Tilt.width; positivity)
      unfold divisor Tilt.width
      have ij : (i:ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    have v : Tail.hit (small j X) (p+2) ⊆ Tail.hit (Tilt.sample (Tilt.width i) X) (p+2) :=
      filter_subset_filter _ t
    have z := (card_le_card v).trans (Tilt.twice x l w y)
    omega
  have s : small j X ⊆ big X := nest x.le (by norm_num) (by
    unfold divisor; linarith [Nat.cast_nonneg (α:=ℝ) j])
  have g : Tail.hit (small j X) (p+2) ⊆ Tail.hit (big X) (p+2) := filter_subset_filter _ s
  have y : (Tail.hit (big X) (p+2)).card < cardFactors (p+2) := lt_of_not_ge f
  have e := card_le_card g
  exact mem_union_right _ (mem_biUnion.mpr ⟨Tail.hit (small j X) (p+2),
    mem_powersetCard.mpr ⟨filter_subset _ _, by omega⟩,
    mem_filter.mpr ⟨b,(eq_of_subset_of_card_le g (by omega)).symm⟩⟩)

theorem count {X : ℕ} (x : 1 < X) (j : ℕ) :
    ((Tail.few X (j+1)).card:ℝ) ≤ (exceptional j X).card + bulk j X := by
  have t := (card_le_card (cover x j)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  unfold bulk
  exact_mod_cast t

theorem scarce (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    (j.factorial:ℝ) * (exceptional j X).card ≤ 0.02 * Sharp.size X * Drift.scale X ^ j := by
  cases j with
  | zero =>
    filter_upwards with X
    simp only [exceptional,Nat.not_lt_zero,filter_false,card_empty,Nat.cast_zero,mul_zero]
    unfold Sharp.size
    positivity
  | succ j =>
    let C := 1.4 * divisor (j+1) * exp 1
    obtain ⟨Z,_,w⟩ := Tilt.upper
    have p := dpos (j+1)
    have z : Tendsto (Tilt.height (divisor (j+1))) atTop atTop :=
      tendsto_power (show 0 < 1 / divisor (j+1) by positivity)
    filter_upwards [w,z.eventually (eventually_ge_atTop Z),
      Drift.scale_limit.eventually (eventually_gt_atTop 1),
      Drift.scale_limit.eventually (eventually_ge_atTop (50*C*((j+1).factorial:ℝ)))]
      with X t u l v
    have h : 0 < Drift.scale X := by linarith
    have a : 0 ≤ (Drift.scale X)⁻¹ := by positivity
    have b := inv_lt_one_of_one_lt₀ l
    have r : ((exceptional (j+1) X).card:ℝ) * (Drift.scale X)⁻¹ ^ j ≤ C * Sharp.size X := by
      have y := t (divisor (j+1)) (by unfold divisor;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j])
        u _ a b
      rw [inv_mul_cancel₀ h.ne'] at y
      rw [←nsmul_eq_mul,←sum_const]
      refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => pow_nonneg a _)).trans y)
      intro p m
      exact pow_le_pow_of_le_one a b.le (Nat.le_of_lt_succ (mem_filter.mp m).2)
    rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at r
    refine (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (j+1).factorial)).trans ?_
    have d : 0 ≤ Sharp.size X * Drift.scale X ^ j := by unfold Sharp.size;positivity
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right v d]

#print axioms count
#print axioms scarce
end
end GapTwo.Ford
