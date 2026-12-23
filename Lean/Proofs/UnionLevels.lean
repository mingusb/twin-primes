module
public import UnionPrice

@[expose] public section


namespace PrimeWindows.Regions.UnionPrice
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1300000


/-- Five times the unshifted and shifted distribution levels. -/
def d (v : ℝ) := min (5*(1-v)) (2+3*v)
def e (v : ℝ) := min (5*(1-v-5/24)) (2+3*v+3/5)
def tmax (f : ℝ → ℝ) (x y : ℝ) := max (f x) (max (f y) (f (1-x-y)))
def low (x y : ℝ) := tmax d x y
def high (x y : ℝ) := max (low x y) (tmax e x y)
def hplus (x y : ℝ) := max (high x y - 3) 0
def psi (u : ℝ) := 5*u*u/((3+u)*(2+u)*(1+u))
def credit (x y : ℝ) :=
  max (3.2506868-10/(low x y)) (psi (hplus x y))

theorem cap (x y : ℝ) : hplus x y ≤ 1/8 := by
  have dl (v : ℝ) : d v ≤ 25/8 := by unfold d; simp only [min_le_iff]; grind
  have el (v : ℝ) : e v ≤ 25/8 := by unfold e; simp only [min_le_iff]; grind
  have h : high x y ≤ 25/8 := by
    unfold high low tmax
    simp only [max_le_iff]
    exact ⟨⟨dl _,dl _,dl _⟩,el _,el _,el _⟩
  exact max_le (by linarith) (by norm_num)

theorem psi_mono {a b : ℝ} (p : 0 ≤ a) (l : a ≤ b) (h : b ≤ 1) :
    psi a ≤ psi b := by
  have q := p.trans l
  have r : 0 ≤ a*b := by positivity
  have s : a*b ≤ 1 := by nlinarith
  have g : 0 ≤ 6*(a+b)+a*b*(11-a*b) := by
    have : 0 ≤ 11-a*b := by linarith
    positivity
  unfold psi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ 5*(b-a)*(6*(a+b)+a*b*(11-a*b)) from
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr l)) g]

def band (i j : ℕ) (x : ℝ) := (i:ℝ) ≤ N*x ∧ N*x ≤ j

theorem direct_min {i j : ℕ} (hj : j ≤ N) {x : ℝ} (ht : band i j x) :
    (direct i j : ℝ) ≤ (N:ℝ)*d x := by
  unfold direct d
  rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ ↑N)]
  simp only [Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_sub hj]
  obtain ⟨p,q⟩ := ht
  exact min_le_min (by linarith) (by linarith)

theorem shifted_min {i j : ℕ} (hj : j+1050 ≤ N) {x : ℝ} (ht : band i j x) :
    (shifted i j : ℝ) ≤ (N:ℝ)*e x := by
  unfold shifted e
  rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ ↑N)]
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_sub (show 1050 ≤ N-j by omega),
    Nat.cast_sub (show j ≤ N by omega)]
  obtain ⟨p,q⟩ := ht
  unfold N at p q ⊢
  push_cast at p q ⊢
  exact min_le_min (by linarith) (by linarith)
