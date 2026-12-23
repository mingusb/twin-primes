module
public import PublishedGap
public import GapPriceLines

@[expose] public section


/-! Reprice the two weights using the original lower-cut and grid
majorants (Table A.4), original ordinary cap and original truncation
allowance. No reduction of a numerical safety factor is used. -/
namespace PrimeWindows.Gap.Published
open Schur Split
noncomputable section
set_option maxHeartbeats 4000000

def p0 : ℝ := 0.95537267572770
def b0 : ℝ := 0.95536061546476
def b1 : ℝ := 0.95536055176828

structure Bounds where
  v : ℝ
  u : ℝ
  f : ℝ
  linearCost : ℝ
  squareCost : ℝ
  vn : 0 ≤ v
  un : 0 ≤ u
  fnn : 0 ≤ f
  va : v ≤ low.v + grid.v
  ua : u ≤ low.u + grid.u
  fa : f ≤ low.f + grid.f
  lc : linearCost ≤ linear low + linear grid
  sc : squareCost ≤ Projection.loss v u f

/-- R4 and R5 of Table A.4 include a factor exp(1). -/
theorem grid_terms :
    (76.33161720952156 + 0.00000000000000130 + 0.0001) / Real.exp 1 ≤ grid.p ∧
    (5.839238654233363 + 0.000000000000000370 + 0.0001) / Real.exp 1 ≤ grid.q := by
  have e : 2.71828182845904 ≤ Real.exp 1 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 20)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  simp only [grid]
  constructor <;> rw [div_le_iff₀ (Real.exp_pos 1)] <;> linarith only [e]

def credit (m : Bounds) : ℝ :=
  0.963611021798814822 - 0.008094397060914398 -
    (m.linearCost + m.squareCost)/10^6 - 0.000005874

theorem credit_bound (m : Bounds) : p0 ≤ credit m := by
  have h := m.sc.trans (Projection.envelope m.vn m.un m.fnn)
  have l := m.lc
  unfold linear at l
  have a := m.va
  have b := m.ua
  have c := m.fa
  simp only [low,grid] at a b c
  unfold p0 credit
  linarith only [h,a,b,c,l,low_bound.1,low_bound.2,grid_bound.1,grid_bound.2]

theorem ordinary_bounds (m : Bounds) {j vv vu uu : ℝ}
    (d : j ≤ 0.95500437253125)
    (a : vv ≤ 0.9999996643091280721933950)
    (b : 1.0371186296614240941626450 ≤ vu)
    (c : uu ≤ 1.2087457078396161907206750) :
    j + unaltered m.v m.u m.f/10^6 ≤ b0 ∧
    j + principal vv vu uu + discarded m.v m.u m.f/10^6 ≤ b1 := by
  have h := m.va
  have i := m.ua
  have k := m.fa
  simp only [low,grid] at h i k
  unfold unaltered principal discarded b0 b1
  constructor <;> linarith only [h,i,k,a,b,c,d]

theorem conserved {p d e : ℝ} (hp : p0 - 0.00000000000001 ≤ p)
    (hd : d ≤ b0 + 0.00000000000001) (he : e ≤ b1 + 0.00000000000001) :
    1.00001262378*d < p ∧ 1.00001269045*e < p ∧
    1.013366659*0.00001196404 < p - e := by
  unfold p0 at hp
  unfold b0 at hd
  unfold b1 at he
  constructor
  · linarith only [hp,hd]
  constructor <;> linarith only [hp,he]

theorem loss {G P : ℝ} (budget : 1 < G)
    (upper : G ≤ 34*0.4996*Real.log 34/33) (a : 1.00001262378 ≤ P) :
    (G-P)/(G-1) < 0.999984514 := by
  apply (div_lt_iff₀ (sub_pos.mpr budget)).mpr
  linarith only [insertion.2,upper,a]

#print axioms grid_terms
#print axioms credit_bound
#print axioms ordinary_bounds
#print axioms conserved
#print axioms loss
end
end PrimeWindows.Gap.Published
