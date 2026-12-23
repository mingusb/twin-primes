import PairProjection

/-! A lower bound on a particular upper-estimate formula. No lower
bound on the actual number of endpoint pairs is inferred. -/
namespace PrimeWindows.Gap
open Finset
noncomputable section

theorem pair_mass {ι E : Type*} [DecidableEq ι] (c : SplitSystem ι E)
    (s : Finset ι) (x : E) {A g L : ℝ}
    (first : A = L*c.one s x) (second : g = L^2*c.two s x)
    (m : c.m x ≤ 1) (lo : 0.236026 ≤ L) (hi : L ≤ 0.236027)
    (erase : 1.000768 ≤ A) : 0.77548 ≤ g := by
  have a := c.physical s x 4 first second
  norm_num at a
  have b := mul_le_mul_of_nonneg_left erase (show 0 ≤ L by linarith only [lo])
  have h := mul_le_mul_of_nonneg_left m (sq_nonneg L)
  have d := mul_nonneg (sub_nonneg.mpr hi)
    (show 0 ≤ 20*(0.236027+L)-8*1.000768 by linarith only [lo])
  linarith only [a,b,h,d]

/-- A scalar square dominating Y²-Z² must have α²-β² ≥ 1.
The zero case is excluded by testing (Y,Z) = (1,0). -/
theorem scalar_necessary {α β : ℝ}
    (dom : ∀ y z : ℝ, y^2-z^2 ≤ (α*y+β*z)^2) : 1 ≤ α^2-β^2 := by
  have hh : 1 ≤ α^2 := by simpa using dom 1 0
  have d : 0 ≤ α^2-β^2 := by linarith only [dom β (-α)]
  have w := dom α (-β)
  by_contra! h
  rcases d.eq_or_lt with de|dg
  · have eq : β^2 = α^2 := by linarith only [de]
    have v := dom (α*(α^2+1)) (-(β*α^2))
    have e : α*(α*(α^2+1))+β*(-(β*α^2)) = α^2 := by
      linear_combination -(α^2)*eq
    rw [e] at v
    have j := congrArg (fun z => z*(α^2)^2) eq
    linarith only [j,v,hh,sq_nonneg (α^2)]
  · linarith only [w,mul_pos dg (sub_pos.mpr h)]

theorem witness {α β g e : ℝ} (unit : 1 ≤ α^2-β^2) (hi : e^2 ≤ 0.1411^2*g)
    (mass : 0.77548 ≤ g) :
    0.77548*(0.77548-0.1411^2) ≤ (α*g+β*e)^2 := by
  have z := mul_nonneg (sub_nonneg.mpr mass)
    (show 0 ≤ g+0.77548-0.1411^2 by linarith only [mass])
  have y : 0.77548*(0.77548-0.1411^2) ≤ g^2-e^2 := by linarith only [hi,z]
  have w := mul_nonneg (sub_nonneg.mpr unit)
    (show 0 ≤ g^2-e^2 by linarith only [y])
  linarith only [y,w,sq_nonneg (α*e+β*g)]

/-- A sum of scalar squares may also be used. Applying the pointwise
majorization to the two inner products suffices for this bound. -/
theorem multi_witness {ι : Type*} (s : Finset ι) (v : ι → ℝ → ℝ → ℝ)
    (dom : ∀ y z : ℝ, y^2-z^2 ≤ ∑ i ∈ s, (v i y z)^2) {g e : ℝ}
    (hi : e^2 ≤ 0.1411^2*g) (mass : 0.77548 ≤ g) :
    0.77548*(0.77548-0.1411^2) ≤ ∑ i ∈ s, (v i g e)^2 := by
  have z := mul_nonneg (sub_nonneg.mpr mass)
    (show 0 ≤ g+0.77548-0.1411^2 by linarith only [mass])
  linarith only [hi,z,dom g e]

theorem ordinary_floor {price w : ℝ} (lo : 0.77548*(0.77548-0.1411^2) ≤ w)
    (cauchy : w ≤ 1122 * 0.0667 * 1.00808 * price) : 0.007766 < price := by
  linarith only [lo,cauchy]

theorem blended_floor {price w : ℝ} (lo : 0.77548*(0.77548-0.1411^2) ≤ w)
    (cauchy : w ≤ 1122 * 0.1261 * 1.00808 * price) : 0.004108 < price := by
  linarith only [lo,cauchy]

#print axioms pair_mass
#print axioms scalar_necessary
#print axioms witness
#print axioms multi_witness
#print axioms ordinary_floor
#print axioms blended_floor
end
end PrimeWindows.Gap
