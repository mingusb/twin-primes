import SoftLimit
import Load

/-! An upper bound for the total error in the Selberg square on p+2.
Only the unweighted Bombieri--Vinogradov theorem is used as input. -/
namespace GapTwo.Bill
open Strip Strip.Survivor Finset Filter Real Classical Tail
noncomputable section

theorem local_bound {q : ℕ} (h : 3 ≤ q) :
    (1-Barrier.g q)^9 * (1+9*Barrier.g q) ≤ 1 := by
  have l := (Barrier.g_pos h).1
  have r := (Barrier.g_pos h).2.1
  have t : 1+9*Barrier.g q ≤ (1+Barrier.g q)^9 := by
    simpa using one_add_mul_le_pow (show (-2:ℝ) ≤ Barrier.g q by linarith) 9
  apply le_trans (mul_le_mul_of_nonneg_left t (pow_nonneg (sub_nonneg.mpr r) 9))
  rw [←mul_pow]
  exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr r) (by positivity))
    (by nlinarith [sq_nonneg (Barrier.g q)])

theorem product {P : Finset ℕ} (h : Good P) :
    Barrier.V P ^ 9 * ∑ S ∈ P.powerset,
      ((3:ℝ)^S.card)^2 / (modulus S).totient ≤ 1 := by
  have e : (∑ S ∈ P.powerset, ((3:ℝ)^S.card)^2 / (modulus S).totient) =
      ∏ q ∈ P, (1+9*Barrier.g q) := by
    rw [prod_one_add]
    apply sum_congr rfl
    intro S s
    have hs := h.sub (mem_powerset.mp s)
    rw [prod_mul_distrib,prod_const,(arithmetic (s:=S) (fun _ a => (hs _ a).2)).2,
      Nat.cast_prod,div_eq_mul_inv,←prod_inv_distrib,←pow_mul,mul_comm _ 2,pow_mul]
    norm_num
    have g : (∏ q ∈ S, ((↑(q-1):ℝ))⁻¹) = ∏ q ∈ S, Barrier.g q := by
      apply prod_congr rfl
      intro q m
      rw [Barrier.g,Nat.cast_sub (hs q m).2.one_le,Nat.cast_one]
    rw [←prod_inv_distrib,g]
  rw [e,Barrier.V,←prod_pow,←prod_mul_distrib]
  apply prod_le_one
  · intro q m
    have a := Barrier.g_pos (h q m).1
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr a.2.1) 9)
      (by linarith [a.1])
  exact fun q m => local_bound (h q m).1

def simple (X : ℕ) := (low X (1/3)).filter Squarefree
def tax (X : ℕ) := ∑ d ∈ simple X, ((3:ℝ)^d.primeFactors.card)^2 / d.totient

theorem budget (X : ℕ) : (Barrier.W X)^9 * tax X ≤ 1 := by
  let P := Barrier.head (X:ℝ)
  have h : Good P := by
    intro q m
    obtain ⟨l,_,r⟩ := (Barrier.head_iff (Nat.cast_nonneg X)).mp m
    exact ⟨l,r⟩
  have incl : simple X ⊆ P.powerset.image modulus := by
    intro d m
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨k,odd,_⟩ := mem_filter.mp a
    obtain ⟨l,r⟩ := mem_Icc.mp k
    refine mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree b⟩
    intro q i
    obtain ⟨p,t,_⟩ := Nat.mem_primeFactors.mp i
    have y := p.two_le
    have u : q ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr t)
    exact (Barrier.head_iff (Nat.cast_nonneg X)).mpr
      ⟨by omega,Nat.cast_le.mpr ((Nat.le_of_dvd l t).trans r),p⟩
  have a : tax X ≤ ∑ d ∈ P.powerset.image modulus,
      ((3:ℝ)^d.primeFactors.card)^2 / d.totient :=
    sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
  rw [sum_image (distinct h)] at a
  apply le_trans _ (product h)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Barrier.V_pos (fun q m => (h q m).1)) 9)
  apply a.trans_eq
  apply sum_congr rfl
  intro S m
  rw [factors (h.sub (mem_powerset.mp m))]

#print axioms budget
end
end GapTwo.Bill
