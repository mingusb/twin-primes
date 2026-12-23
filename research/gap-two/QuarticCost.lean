import ShapeWindows

namespace GapTwo.Quartic
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
noncomputable section

open GapTwo.Clump (matched share ledger relocate passage)
variable {X : ℕ} {a : ℝ}

theorem coverage (t : 0 < a) (h : a ≤ 1) (x : 2 ≤ X) (u : ∀ m ∈ regionRows a X, 0 ≤ share X m) :
    (∑ p ∈ clean a X, ∑ q ∈ (p+2).primeFactors, share X ((p+2)/q)) ≤ ledger (regionRows a) X := by
  have eq (m : ℕ) : share X m * ((matched X m).card:ℝ) = ∑ _ ∈ matched X m, share X m := by
    simp only [sum_const,nsmul_eq_mul,mul_comm]
  rw [Clump.ledger]
  simp_rw [eq]
  rw [sum_sigma',sum_sigma']
  apply relocate passage
  · intro b hb
    obtain ⟨i,T⟩ := mem_sigma.mp hb
    exact mem_sigma.mpr (covered t h x i T)
  · rintro ⟨p,q⟩ v ⟨b,c⟩ w e
    have r := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (mem_sigma.mp v).2).2.1
    have t := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (mem_sigma.mp w).2).2.1
    have y := congrArg (fun z : Strip.Pair => z.2*z.1) e
    have z : q = c := congrArg Sigma.snd e
    dsimp only [passage] at r t y
    rw [r,t] at y
    rw [Nat.add_right_cancel y,z]
  · exact fun _ _ => rfl
  · exact fun b i => u b.1 (mem_sigma.mp i).1

theorem moving_clean {a : ℕ → ℝ} (mo : Slide.Motion a) :
    ∀ᶠ X : ℕ in atTop, 0.99996 * ((clean (a X) X).card:ℝ) ≤
      (4.0001 * 0.02777812 * Shape.fraction (a X) + 0.000000001)*(a X)^3*forecast X := by
  have b : Clump.prepared (fun X => regionRows (a X) X) :=
    (Clump.ready 3 (by decide)).mono fun _ w _ v => w _ (mem_filter.mp v).1
  have g : ∀ X, ∀ m ∈ regionRows (a X) X, Clump.high X m ∧ cardFactors m ≤ 4 := by
    intro X m i
    obtain ⟨_,_,z,c,_⟩ := mem_filter.mp (mem_filter.mp i).1
    exact ⟨z,by omega⟩
  have flex : Tendsto (fun X : ℕ => (0.000000001 * (a X)^3) * log X) atTop atTop := by
    simpa only [mul_assoc] using mo.wide.const_mul_atTop (by norm_num : (0:ℝ) < 0.000000001)
  filter_upwards [Clump.floor_weight (by decide : 3 ≤ 4),
    Clump.ledger_flex (ε:=fun X => 0.000000001 * (a X)^3) flex b g,b,
    Clump.available b 2,eventually_ge_atTop 2,Shape.volume mo,mo.small] with X e f r v x m u
  obtain ⟨t,h⟩ := u
  have p := Moving.positive x
  calc
    _ ≤ ∑ j ∈ clean (a X) X, ∑ q ∈ (j+2).primeFactors, share X ((j+2)/q) := by
      simpa only [sum_const,nsmul_eq_mul,mul_comm (↑(clean (a X) X).card:ℝ)] using
        sum_le_sum (s:=clean (a X) X) (fun j d => e _ (sub t h _ d))
    _ ≤ _ := by
      refine (coverage t h x (fun i q => (Clump.fraction x (r i q).1 (v i q)).1.le)).trans
        (f.trans ?_)
      linarith only [mul_le_mul_of_nonneg_left m p.le]

theorem shaped_upper {a : ℕ → ℝ} (mo : Slide.Motion a) :
    ∀ᶠ X : ℕ in atTop, ((candidates (a X) X).card:ℝ) < 0.11112*(a X)^3*Shape.fraction (a X)*forecast X := by
  filter_upwards [moving_clean mo,span_top.eventually (eventually_ge_atTop 8),
    Slide.few_duplicates mo,eventually_gt_atTop 1,mo.small] with X b w v x u
  obtain ⟨t,h⟩ := u
  have l : candidates (a X) X ⊆ clean (a X) X ∪ dup X := by
    intro p i
    by_cases s : Squarefree (p+2)
    · exact mem_union_left _ (mem_filter.mpr ⟨i,s⟩)
    have y : (4+a X:ℝ) ≤ Screen.span X := by linarith only [w,h]
    exact mem_union_right _ (mem_filter.mpr ⟨include_rough X (by linarith) y
      (mem_filter.mp i).1,s⟩)
  have d := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card l).trans (card_union_le _ _))
  rw [Nat.cast_add] at d
  have p := mul_pos (pow_pos t 3) (Moving.positive x)
  linarith only [d,b,v,p,mul_le_mul_of_nonneg_right (Shape.minimum t h) p.le]

theorem moving_upper {a : ℕ → ℝ} (mo : Slide.Motion a) :
    ∀ᶠ X : ℕ in atTop, ((candidates (a X) X).card:ℝ) < 0.11112*(a X)^3*forecast X := by
  filter_upwards [shaped_upper mo,mo.small,eventually_gt_atTop 1] with X b u x
  exact b.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by have := u.1;positivity) (Shape.strict u.1).le) (Moving.positive x).le)

theorem constant (t : 0 < a) (h : a ≤ 1) : Slide.Motion (fun _ => a) :=
  ⟨Eventually.of_forall (fun _ => ⟨t,h⟩),logX.const_mul_atTop (pow_pos t 3)⟩

theorem upper (t : 0 < a) (h : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ((candidates a X).card:ℝ) < 0.11112*a^3*forecast X :=
  moving_upper (constant t h)

#print axioms coverage
#print axioms moving_clean
#print axioms shaped_upper
#print axioms moving_upper
#print axioms constant
#print axioms upper
end
end GapTwo.Quartic
