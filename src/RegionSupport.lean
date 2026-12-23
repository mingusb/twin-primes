import MarkSupply
import RegionData

/-! Connect the integer tests to the geometry of the two integrals.
One type of summand corresponds to an ordered marking. A debit in
the third prime band can cancel one such marking, never two. -/
namespace PrimeWindows.Benchmark.Overlap
open SieveDigits PrimeWindows.Regions

noncomputable section

def base (k : ℤ) := (k-2)*(k-3)/2

theorem rewrite_points {k : ℤ}  :
    3-2*k+k*(k-1)/2 = base k := by
  unfold base
  have w : (k-2)*(k-3) = k*(k-1)+2*(3-2*k) := by ring
  rw [w]
  omega

/-- l is the number of marks, elig the sum of their counts n_q.
extra counts all eligible third small primes after the first two.
negative terms n_q - 2 supply only additional slack. -/
theorem remove_one {k l j elig extra : ℤ} (_small : 2 ≤ k) (one : 1 ≤ j)
    (h : elig-2*l ≤ extra) :
    3-2*(k+l)-j+k*(k-1)/2+elig ≤ base k + (extra-1) := by
  have := rewrite_points (k:=k)
  omega

theorem three_marks (e : ℤ) :
    3-2*(3+2)-1+3*(3-1)/2+(3+e) = base 3 + ((3-2)+(e-2)-1) := by
  norm_num [base]; ring

theorem four_marks :
    3-2*(4+1)-1+4*(4-1)/2+4 = base 4 + ((4-2)-1) := by
  norm_num [base]

def selected (b r s t d y : ℝ) :=
  r < s ∧ s < t ∧ t < b ∧ b ≤ d ∧ (b ≤ y ∧ y < d ∨ s < y ∧ y < t)

def ordered (b r s t d y : ℝ) : List ℝ :=
  if b ≤ y then [r,s,t,y,d] else [r,s,y,t,d]

/-- Sort the five exponents below 2/7. Either position of the
unmarked fifth one is recovered just from the sorted tuple. -/
theorem unique {b r s t d y R S T D Y : ℝ} (h : selected b r s t d y)
    (k : selected b R S T D Y) (eq : ordered b r s t d y = ordered b R S T D Y) :
    r = R ∧ s = S ∧ t = T ∧ d = D ∧ y = Y := by
  unfold ordered at eq
  obtain ⟨_,_,p,_,_⟩ := h
  obtain ⟨_,_,q,_,_⟩ := k
  split_ifs at eq with a f g <;> simp at eq <;> grind

theorem no_square {r s t d θ : ℝ} (cap : θ ≤ 5/8) (side : 5/8 ≤ 2*r+s+t+d) :
    ¬d+t+s+2*r < θ := by linarith

def level (w : ℝ) := min (1-w) ((2+3*w)/5)
def lo (D : ℝ) := (5*D-2)/3
def hi (D : ℝ) := 1-D

theorem layer_base : 2/0.615255 ≤ K := by norm_num [K]

theorem direct {D w : ℝ} (a : 0.615255 ≤ D)
    (l : lo D ≤ w) (h : w ≤ hi D) :
    1/3 < w ∧ w < 2/5 ∧ D ≤ level w ∧ 2/level w ≤ 2/D ∧ 2/D ≤ K := by
  unfold lo at l
  unfold hi at h
  have d : D ≤ level w := le_min (by linarith) (by linarith)
  exact ⟨by linarith,by linarith,d,
    div_le_div_of_nonneg_left (by norm_num) (by linarith) d,
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) a).trans layer_base⟩

/-- In the middle-prime cells the smallest exponent is below 2/7.
Consequently it cannot use a second copy of row 14. -/
theorem middle {D w z : ℝ} (a : 0.615255 ≤ D)
    (l : lo D ≤ w) (h : z ≤ 1-2*w) :
    z < 2/7 ∧ z < w ∧ w ≤ 1-w-z := by
  unfold lo at l
  exact ⟨by linarith,by linarith,by linarith⟩

/-- When w is largest, either labelling of the other exponents is
allowed if both are at least 2/7. At most two copies are used. -/
theorem last {D w z : ℝ} (a : 0.615255 ≤ D) (b : D ≤ 5/8)
    (l : lo D ≤ w) (h : w ≤ hi D) (low : 2/7 ≤ z) (high : z ≤ lo D) :
    5/36 < 1-w-z ∧ 1-w-z < lo D ∧ min z (1-w-z) < 1/3 ∧ z ≤ w := by
  unfold lo at l high ⊢
  unfold hi at h
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  by_cases q : z < 1/3
  · exact lt_of_le_of_lt (min_le_left _ _) q
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem topRow {D w z : ℝ} (a : 0.615255 ≤ D) (b : D ≤ 5/8)
    (l : lo D ≤ w) (h : w ≤ hi D) (low : 1/3 ≤ z) (high : z ≤ lo D) :
    1/12 < 1-w-z ∧ 1-w-z < 1/3 ∧ z ≤ w := by
  unfold lo at l high
  unfold hi at h
  exact ⟨by linarith,by linarith,by linarith⟩

def tripleSaving : ℝ := (layer:ℝ)/Regions.scale
def sixSaving : ℝ := (removed:ℝ)/Regions.scale

theorem digits :
    tripleSaving = 0.00849933256682 ∧ sixSaving = 0.01083356640032 := by
  norm_num [tripleSaving,sixSaving,layer_sum,removed_sum,Regions.scale]

#print axioms remove_one
#print axioms unique
#print axioms direct
#print axioms digits
end
end PrimeWindows.Benchmark.Overlap
