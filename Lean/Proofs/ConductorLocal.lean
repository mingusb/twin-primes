module
public import ConductorSquare

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

open scoped Classical
/-- p is the observed integer. q is its tested neighbour. This ratio
is zero at primes dividing p, and -1 at primes dividing q alone. -/
def kappa (l : ℕ) : ℝ := (l:ℝ)-2
def ratio (p q l : ℕ) : ℝ :=
  if l ∣ p then 0 else if l ∣ q then -1 else 1/kappa l

theorem kp {l : ℕ} (h : 2 < l) : 1 ≤ kappa l := by
  have : 3 ≤ (l:ℝ) := by exact_mod_cast h
  unfold kappa
  linarith

theorem unit {l : ℕ} (h : 2 < l) : 0 ≤ 1/kappa l ∧ 1/kappa l ≤ 1 := by
  have j := kp h
  exact ⟨div_nonneg zero_le_one (by linarith),one_div_le_one_div_of_le zero_lt_one j |>.trans (by norm_num)⟩

theorem ratio_abs (p q : ℕ) {l : ℕ} (h : 2 < l) :
    |ratio p q l| ≤ 1 := by
  obtain ⟨m,r⟩ := unit h
  unfold ratio
  split_ifs
  · norm_num
  · norm_num
  · rwa [abs_of_nonneg m]

def mainEntry (p q l d : ℕ) : ℝ := if l ∣ d then ratio p q l else 1
def extraEntry (l d : ℕ) : ℝ := if l ∣ d then 1 else 0
def diag (p l : ℕ) : ℝ := if l ∣ p then 1/kappa l else 0

/-- For two selected indices the product-plus-diagonal formula
is exactly the (1,1) entry of Gu (5). -/
theorem selected (p q d e : ℕ) {l : ℕ} (h : 2 < l) (a : l ∣ d) (b : l ∣ e) :
    mainEntry p q l d*mainEntry p q l e + diag p l*(extraEntry l d*extraEntry l e) =
    (1-(kappa l-1)*ratio p q l)/kappa l := by
  have hh : 0 < kappa l := zero_lt_one.trans_le (kp h)
  simp only [mainEntry,extraEntry,diag,a,b,ite_true,ratio]
  split_ifs <;> field_simp <;> ring

def wheel (p q : ℕ) : ℝ :=
  delta*(1+ratio p q 3)*(1+ratio p q 5)*(1+ratio p q 7)

theorem wheel_nonneg (p q : ℕ) : 0 ≤ wheel p q := by
  have f (l : ℕ) (h : 2 < l) : 0 ≤ 1+ratio p q l := by
    linarith only [(abs_le.mp (ratio_abs p q h)).1]
  have a := f 3 (by decide)
  have b := f 5 (by decide)
  have c := f 7 (by decide)
  have y : 0 < delta := by norm_num [delta]
  exact mul_nonneg (mul_nonneg (mul_nonneg y.le a) b) c

theorem at_prime {p q l : ℕ} (a : Nat.Prime p) (b : Nat.Prime q)
    (c : Nat.Prime l) (x : l < p) (y : l < q) :
    ratio p q l = 1/kappa l := by
  simp only [ratio,Nat.prime_dvd_prime_iff_eq c a,Nat.prime_dvd_prime_iff_eq c b,
    ite_eq_right (ne_of_lt x),ite_eq_right (ne_of_lt y)]

theorem wheel_twin {p q : ℕ} (a : Nat.Prime p) (b : Nat.Prime q)
    (x : 7 < p) (y : 7 < q) : wheel p q = 1 := by
  unfold wheel
  rw [at_prime a b (by decide : Nat.Prime 3) (by omega) (by omega),
    at_prime a b (by decide : Nat.Prime 5) (by omega) (by omega),
    at_prime a b (by decide : Nat.Prime 7) x y]
  norm_num [delta,kappa]

#print axioms selected
#print axioms wheel_twin
end
end PrimeWindows.Brun.Pole.Gu
