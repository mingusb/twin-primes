import SlidePrefix

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

open MathlibNt.SieveTheory.MertensTheorem

theorem window_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℕ, 16 ≤ log (Y U) → ∀ v : ℕ, 0 < v → ∀ i : ℕ,
      Clump.unit U v i ≤ 1/((v:ℝ)+i) + C / log (Y U) := by
  obtain ⟨B,A,g,p⟩ := uniform_prefix
  refine ⟨2*A,by positivity,?_⟩
  intro U l v h i
  let a := Clump.endpt v 1 i
  let b := Clump.endpt v 1 (i+1)
  have t : 1/8 ≤ a := by
    unfold a Clump.endpt
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have ap : 0 < a := by linarith
  have u : a ≤ b := by
    unfold a b Clump.endpt
    push_cast
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have bp := ap.trans_le u
  have r : Clump.unit U v i = primeReciprocalSum (rpowFloor (Y U) b) -
      primeReciprocalSum (rpowFloor (Y U) a) := by
    have z : rpowFloor (Y U) a ≤ rpowFloor (Y U) b :=
      Nat.floor_mono (rpow_le_rpow_of_exponent_le (yp U).le u)
    have j : (range (rpowFloor (Y U) a+1)).filter Nat.Prime ⊆
        (range (rpowFloor (Y U) b+1)).filter Nat.Prime :=
      filter_subset_filter _ (range_mono (Nat.add_le_add_right z 1))
    have l : Clump.window U v i = (range (rpowFloor (Y U) b+1)).filter Nat.Prime \
        (range (rpowFloor (Y U) a+1)).filter Nat.Prime := by
      ext w
      change w ∈ (Ioc (rpowFloor (Y U) a) (rpowFloor (Y U) b)).filter Nat.Prime ↔ _
      simp only [mem_filter,mem_Ioc]
      by_cases t0 : w.Prime <;> simp [t0,and_comm]
    rw [Clump.unit,l,primeReciprocalSum,primeReciprocalSum,eq_sub_iff_add_eq]
    exact sum_sdiff j
  have c : log (b*log (Y U)) - log (a*log (Y U)) ≤ 1/((v:ℝ)+i) := by
    rw [←Real.log_div (mul_pos bp (yl U)).ne' (mul_pos ap (yl U)).ne',
      mul_div_mul_right _ _ (yl U).ne']
    apply (log_le_sub_one_of_pos (div_pos bp ap)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ ap]
    unfold a b Clump.endpt
    push_cast
    field_simp
    linarith
  rw [r,mul_div_assoc]
  linarith only [c,(abs_le.mp (p U l b (t.trans u))).2,(abs_le.mp (p U l a t)).1]

theorem mass_uniform : ∃ C : ℝ, 16 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ U : ℕ,
    C ≤ a*log (Y U) → Clump.mass U (mesh a) 3 Quartic.depth ≤ 0.02777812*a^3 := by
  obtain ⟨D,u,q⟩ := window_uniform
  refine ⟨16+10^12*D,by linarith [show (0:ℝ)<10^12*D by positivity],?_⟩
  intro a t h U y
  have p := yl U
  have m : 0 < mesh a := Nat.ceil_pos.mpr (by positivity : (0:ℝ) < 1000000/a)
  have g : D/log (Y U) ≤ a/10^12 := by
    rw [div_le_div_iff₀ p (by norm_num)]
    linarith only [y]
  have w : 16 ≤ log (Y U) := by
    linarith only [y,mul_le_mul_of_nonneg_right h p.le,show (0:ℝ)<10^12*D by positivity]
  have k : 1/(mesh a:ℝ) ≤ a/1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold mesh
    linarith only [(div_le_iff₀ t).mp (Nat.le_ceil (1000000/a))]
  apply (simplex_at U (mesh a) Quartic.depth (by positivity : (0:ℝ) ≤ a/1000000+a/10^12)
    (fun i _ => (q U w _ m i).trans (add_le_add ((one_div_le_one_div_of_le
      (by positivity : (0:ℝ)<mesh a) (le_add_of_nonneg_right (Nat.cast_nonneg i))).trans k) g))).trans
  unfold Quartic.depth
  push_cast
  linarith only [pow_pos t 3]

#print axioms window_uniform
#print axioms mass_uniform
end
end GapTwo.Slide
