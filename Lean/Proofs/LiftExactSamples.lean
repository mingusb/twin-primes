module
public import LiftMinimax

@[expose] public section


/-! Reciprocal integer rates. The collision polynomial already has
integer coefficients, so the readings can now be exact. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def exactCoefficients (u : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | n+1 => fun j => (if j ≤ n then exactCoefficients u n j else 0) +
      if j = 0 then 0 else 2^n*u*exactCoefficients u n (j-1)

theorem integral_coefs (u n j : ℕ) :
    (exactCoefficients u n j:ℝ) = coefs u n j := by
  induction n generalizing j with
  | zero => simp [exactCoefficients,coefs]
  | succ n ih => simp [exactCoefficients,coefs,widen,ih]

theorem exact_hides {u n : ℕ} {P δ : ℝ} (p : 0 < u) (d : 0 ≤ δ)
    (q : (∏ i ∈ range n, (1+2^i*(u:ℝ))) ≤ P) :
    hides n P (1/u) δ := by
  let h := exactCoefficients u n
  have a : h 0 = 1 := Nat.cast_injective (R:=ℝ)
    (by rw [Nat.cast_one];exact (integral_coefs u n 0).trans (coef_zero _ _))
  have c : (fun i => (h i:ℝ)) = coefs u n := funext (integral_coefs u n)
  obtain ⟨C,D⟩ := split_counts n h
  obtain ⟨F,G⟩ := split_constant n a
  refine ⟨range (n+2),plusBins n h,minusBins n h,reading (range (n+2)) (plusBins n h),
    mem_range.mpr (by omega),F,G,C.trans D.symm,?_,?_,?_⟩
  · rw [C,Nat.cast_sum]
    simp_rw [h,integral_coefs]
    exact (total_coef (by positivity) le_rfl n).trans q
  · intro i _
    simpa using d
  intro i e
  rw [split_readings,c]
  have y := vanishes (by positivity : 0 < (1:ℝ)/u) e
  rw [one_div_one_div] at y
  rw [y,mul_zero,abs_zero]
  exact d


end
end GapTwo.Lift
