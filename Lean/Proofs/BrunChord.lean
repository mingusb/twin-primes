module
public import BrunBlock

@[expose] public section


/-! For an upper bound use the chord across the block. The sign of its
tilted slope decides which of the two bounds on the mean to use.
The anchor may be chosen independently for the two directions. -/
namespace PrimeWindows.Brun
open Finset

def divisor (a b : ℕ) := (a-1)*(b-1)
def far (a b z t : ℕ) :=
  if divisor a b ≤ t^2 then a+z else b-z

def overcharge (t a b n z : ℕ) : ℕ :=
  let d := divisor a b
  let r := far a b z t
  (2*K*n*((a+b-1-r)*t^2+r*d)+(d-1))/d

def Row.upper (ks : List ℕ) (t : ℕ) (r : Row) :=
  overcharge t r.start r.stop r.count (radial ks r.count)

noncomputable section

def chord (a b t : ℝ) := 2*(a+b-1)*t^2/((a-1)*(b-1))

theorem positive_divisor {a b : ℕ} (ha : 1 < a) (hb : a ≤ b) : 0 < divisor a b :=
  Nat.mul_pos (by omega) (by omega)

theorem cast_divisor {a b : ℕ} (ha : 1 < a) (hb : a ≤ b) :
    (divisor a b:ℝ) = ((a:ℝ)-1)*((b:ℝ)-1) := by
  unfold divisor
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]

def tilt (a b t : ℝ) := 2-2*t^2/((a-1)*(b-1))

theorem above {a b x : ℝ} (ha : 1 < a) (l : a ≤ x) (r : x ≤ b) (t : ℝ) :
    t^2*(1/(x-1)+1/(x+1)) + 2*x ≤ chord a b t + tilt a b t*x := by
  have ap : 0 < a-1 := by linarith
  have bp : 0 < b-1 := by linarith
  have xp : 0 < x-1 := by linarith
  have up : 1/(x+1) ≤ 1/(x-1) := one_div_le_one_div_of_le xp (by linarith)
  calc
    _ ≤ t^2*(2/(x-1)) + 2*x := by
      rw [show 2/(x-1) = 1/(x-1) + 1/(x-1) by ring]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right up _) (sq_nonneg t)) _
    _ ≤ _ := by
      unfold chord tilt
      field_simp
      linarith only [mul_nonneg (sq_nonneg t) (mul_nonneg
        (sub_nonneg.mpr l) (sub_nonneg.mpr r))]

theorem far_bills {a b z t : ℕ} {s : Finset ℕ} (ha : 1 < a) (hb : a ≤ b)
    (e : Enclosed s a b z) :
    tilt a b t * (((∑ x ∈ s, x : ℕ):ℝ)) ≤
      tilt a b t * (s.card*(far a b z t:ℝ)) := by
  have dp : 0 < (divisor a b:ℝ) := by exact_mod_cast positive_divisor ha hb
  unfold tilt far
  rw [←cast_divisor ha hb]
  obtain ⟨lo,hi⟩ := e
  split
  · rename_i h
    apply mul_le_mul_of_nonpos_left (by exact_mod_cast lo)
    rw [sub_nonpos,le_div_iff₀ dp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
  · rename_i h
    have up : (∑ x ∈ s, x) ≤ s.card*(b-z) := by
      rw [Nat.mul_sub]
      exact Nat.le_sub_of_add_le hi
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast up)
    rw [sub_nonneg,div_le_iff₀ dp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge h)) (by norm_num)

end

end PrimeWindows.Brun
