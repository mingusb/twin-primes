module
public import GapWheel34
public import GapWheelPrice

@[expose] public section


/-! Feed every verified residue count into the isolated-score test.
All alternatives keep the cost of boundaries, without assuming
independence of the small primes or of the two endpoints. -/
namespace PrimeWindows.Gap.Flanks
open Guard Finset Classical Bare Progression Bands Benchmark ShiftTransfer ShiftTest SieveKit
noncomputable section
variable {H S : Finset ℕ} {z : Trial H} {Z R M x a K q r : ℕ} {p : Policy} {δ ε : ℝ}

def wheelFee (x q r Z M : ℕ) := periodic x q r (cost34 (lengthAt x q) Z M)

theorem wheel_joint (w : WheelCap H Z q r)
    (meas : Measured p δ ε x) (h : Right.Multiplicity x 1000000 K)
    (fit : Fit H) (sub : z.s ⊆ band x) (modulo : ∀ n ∈ z.s, n%qstep = a)
    (hz : 1 < Z) (cut : Z^280 ≤ M) (large : 3 ≤ x)
    (v : Table x) (u : Bounds ((primes x).card:ℝ))
    (t : Bounds ((near 1000000 x).card:ℝ)) (wide : 156 ≤ R)
    {B : ℝ} (pos : 0 ≤ B) (cap : ∀ n ∈ starts z Z R, z.ρ n*z.y n^2 ≤ B) :
    charge z Z R ≤ min (paid z)
      (B * min (ceiling t.hi u.hi v.twins.lo K x R (cost34 (room x) Z M))
        (wheelFee x q r Z M)) := by
  have old := stacked meas h fit sub modulo hz cut large v u t wide pos cap
  have s : starts z Z R ⊆ z.s := filter_subset _ _
  have count := multiple_periods w fit (s.trans sub) (fun n m => modulo n (s m)) hz cut
    (fun _ m => (mem_filter.mp m).2.1)
  have bill := price_bad (ρ:=z.ρ) (d:=z.y) cap
  have fee : charge z Z R ≤ B * wheelFee x q r Z M :=
    bill.trans (by rw [mul_comm B];exact mul_le_mul_of_nonneg_right count pos)
  rw [mul_min_of_nonneg _ _ pos,←min_assoc]
  exact le_min old fee

def period34 : ℕ := 225319534991831177328890236228992001350685163362356544091910
def survivors34 : ℕ := 13377792045529494759941826928296117187500
def leading (x q r : ℕ) (u : ℝ) := 2 * ((x:ℝ)/q) * r * u^34
def finiteFee (x q r : ℕ) (u : ℝ) (M : ℕ) :=
  (r:ℝ)*min (lengthAt x q : ℝ) (2*(lengthAt x q:ℝ)*u^34 + 4*(M:ℝ)^4)

theorem formula (x q r Z M : ℕ) :
    wheelFee x q r Z M = finiteFee x q r (left (sectionPrimes 156 Z)) M := by rfl

theorem main_saving (x : ℕ) (u : ℝ) :
    1150392 * leading x period34 survivors34 u ≤ leading x qstep 1 u := by
  have h : (1150392:ℝ) * (2 / period34) * survivors34 ≤ 2 / qstep := by
    norm_num [period34,qstep,survivors34]
  have m := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) (show 0 ≤ u^34 by positivity))
  unfold leading
  push_cast
  convert m using 1 <;> ring

theorem finite_upper (x q r M : ℕ) (hq : 0 < q) (u : ℝ) :
    finiteFee x q r u M ≤ leading x q r u + r*(2*u^34 + 4*(M:ℝ)^4) := by
  have t : ((lengthAt x q:ℕ):ℝ) ≤ x/(q:ℝ)+1 := by
    unfold lengthAt
    push_cast
    apply add_le_add_left
    apply (le_div_iff₀ (by exact_mod_cast hq : (0:ℝ) < q)).mpr
    exact_mod_cast (Nat.div_mul_le_self (x-1) q).trans (Nat.sub_le x 1)
  have v := mul_le_mul_of_nonneg_right t (show 0 ≤ 2*u^34 by positivity)
  unfold finiteFee
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg r)).trans
  unfold leading
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) r)]

#print axioms wheel_joint
#print axioms main_saving
#print axioms finite_upper
end
end PrimeWindows.Gap.Flanks
