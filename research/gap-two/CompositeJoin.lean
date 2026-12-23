import CompositeCount

namespace GapTwo.Composite
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

def allowance (a q : ℝ) :=
  q + (0.34325 * full 0 a + 0.34325 * generator 1 a)/a

theorem algebra {a q b c z L M N T D : ℝ} (p : 0 < a) (l : 0 < L) (e : 0 < M)
    (g : 0 ≤ T) (s : q*M ≤ T + N)
    (h : a/L*N+b*(M/L)+(1+a/L)*(c*(M/L)) < (1+a/L)*(2+a/L)*D)
    (u : (1+a/L)*(2+a/L)*z*a/2 < q*a+b+(1+a/L)*c) :
    z*M < T + (2*L/a)*D := by
  let r := a/L
  have R : 0 < r := by unfold r;positivity
  have B : 0 < (1+r)*(2+r)*r/2 := by positivity
  apply lt_of_mul_lt_mul_left _ B.le
  have i : ((1+a/L)*(2+a/L)*z*a/2)*(M/L) = (1+r)*(2+r)*r/2*(z*M) := by
    unfold r;ring
  have j : (1+r)*(2+r)*r/2*((2*L/a)*D) = (1+r)*(2+r)*D := by
    unfold r; field_simp
  have x := mul_lt_mul_of_pos_right u (div_pos e l)
  rw [i] at x
  rw [mul_add _ T,j]
  have y : r*T ≤ (1+r)*(2+r)*r/2*T := by
    apply mul_le_mul_of_nonneg_right _ g
    nlinarith [show 0 ≤ r*r*r by positivity]
  have w : q*a*(M/L) = r*(q*M) := by unfold r;ring
  change r*N+b*(M/L)+(1+r)*(c*(M/L)) < (1+r)*(2+r)*D at h
  change _ < (q*a+b+(1+r)*c)*(M/L) at x
  linarith only [h,x,y,w,mul_le_mul_of_nonneg_left s R.le]

theorem usable {a q z : ℝ} (p : 0 < a) (k : z < allowance a q) :
    ∃ b c : ℝ, b < 0.34325 * full 0 a ∧ c < 0.34325 * generator 1 a ∧
    ∀ᶠ X : ℕ in atTop,
    (1+a/Drift.scale X)*(2+a/Drift.scale X)*z*a/2 < q*a+b+(1+a/Drift.scale X)*c := by
  rw [allowance,←sub_lt_iff_lt_add',lt_div_iff₀ p] at k
  let δ := (0.34325*full 0 a + 0.34325*generator 1 a - (z-q)*a)/3
  have g : 0 < δ := by unfold δ; linarith
  let b := 0.34325*full 0 a - δ
  let c := 0.34325*generator 1 a - δ
  refine ⟨b,c,sub_lt_self _ g,sub_lt_self _ g,?_⟩
  have s := (tendsto_const_nhds (x:=a)).div_atTop Drift.scale_limit
  have h := ((((s.const_add 1).mul (s.const_add 2)).mul_const z).mul_const a).div_const 2
  have w := ((s.const_add 1).mul_const c).const_add (q*a+b)
  exact h.eventually_lt w (by unfold b c δ;linarith)

#print axioms algebra
#print axioms usable
end
end GapTwo.Composite
