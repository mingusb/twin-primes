module
public import MassCompare

@[expose] public section


namespace Calculator.PatternMass
open Real MeasureTheory Set PrimeWindows.Triple
noncomputable section


open Finset
attribute [local norm_cast] cast_J
def z (x : ℚ) := (x-1)/(x+1)
def low (n : ℕ) (x : ℚ) := 2 * ∑ i ∈ range n, (z x)^(2*i+1)/(2*(i:ℚ)+1)
def hi (n : ℕ) (x : ℚ) := low n x + 2*((z x)^(2*n+1)/(1-(z x)^2))

theorem ledger (n : ℕ) {x : ℚ} (hx : 1 ≤ x) :
    0 ≤ (low n x : ℝ) ∧ (low n x : ℝ) ≤ log x ∧ log x ≤ (hi n x : ℝ) := by
  have px : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h : (z x : ℝ) = ((x:ℝ)-1)/(x+1) := by unfold z; push_cast; rfl
  have hp : 0 ≤ (z x : ℝ) := by rw [h]; exact div_nonneg (by linarith) (by linarith)
  have h₁ : (z x : ℝ) < 1 := by
    rw [h,div_lt_iff₀ (by linarith : (0:ℝ) < x+1)]; linarith
  have e : (1+(z x : ℝ))/(1-z x) = x := by
    rw [div_eq_iff (by linarith : (1:ℝ)-z x ≠ 0),h]
    have h₂ : (0:ℝ) < x+1 := by linarith
    field_simp
    ring
  have a := sum_range_le_log_div hp h₁ n
  have b := log_div_le_sum_range_add hp h₁ n
  rw [e] at a b
  unfold hi low
  push_cast
  refine ⟨by positivity,?_,?_⟩ <;> linarith

def commonQ (n : ℕ) (a b c : ℚ) := hi n c * hi n (odds b/odds a) +
    J n (odds b/c) - J n (-odds b) - J n (odds a/c) + J n (-odds a)
def lastQ (n : ℕ) (a b : ℚ) := (hi n (1/odds a)^2-low n (1/odds b)^2)/2+
      J n (odds b) - J n (odds a)

@[norm_cast] theorem cast_odds (a : ℚ) : ((odds a:ℚ):ℝ) = odds (a:ℝ) := by
  unfold odds
  push_cast
  rfl

theorem first (n : ℕ) (hn : Even n) {a b v c : ℚ}
    (pa : 0 < a) (ab : a ≤ b) (le : b ≤ 1/3) (v₀ : 0 < v)
    (v₁ : v ≤ 1/3) (e : c = (1-v)/v)
    (hx : 1 ≤ c) (hy : 1 ≤ odds b/odds a) :
    mass ⟨a,b,fun _ => v⟩ ≤ (commonQ n a b c : ℝ) := by
  have eq := common n hn (a:ℝ) (b:ℝ) (v:ℝ) (c:ℝ) (by exact_mod_cast pa)
    (by exact_mod_cast ab) (by simpa using (Rat.cast_le (K:=ℝ)).mpr le)
    (by exact_mod_cast v₀) (by simpa using (Rat.cast_le (K:=ℝ)).mpr v₁)
    (by rw [e]; push_cast; rfl)
  have x := ledger n hx
  have y := ledger n hy
  have p := mul_le_mul x.2.2 y.2.2 (y.1.trans y.2.1) (x.1.trans (x.2.1.trans x.2.2))
  apply eq.trans
  unfold commonQ
  push_cast at p ⊢
  linarith only [p]

theorem terminal (n : ℕ) (hn : Even n) {a b : ℚ}
    (pa : 0 < a) (ab : a ≤ b) (le : b ≤ 1/3)
    (hx : 1 ≤ 1/odds a) (hy : 1 ≤ 1/odds b) :
    mass ⟨a,b,id⟩ ≤ (lastQ n a b : ℝ) := by
  have eq := last n hn (a:ℝ) (b:ℝ) (by exact_mod_cast pa) (by exact_mod_cast ab)
    (by simpa using (Rat.cast_le (K:=ℝ)).mpr le)
  have x := ledger n hx
  have y := ledger n hy
  have p := pow_le_pow_left₀ (x.1.trans x.2.1) x.2.2 2
  have q := pow_le_pow_left₀ y.1 y.2.1 2
  apply eq.trans
  unfold lastQ
  push_cast at p q ⊢
  linarith only [p,q]
