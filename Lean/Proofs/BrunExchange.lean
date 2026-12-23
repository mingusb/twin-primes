module
public import CountExchange
public import RampTail

@[expose] public section


/-! Convert directly between counts of pairs and sums of their reciprocals.
The two cutoffs must be shifted by exactly two because the table uses
centres on a half-open interval and the count uses first primes. -/
namespace PrimeWindows.Benchmark
open Brun Finset ShiftTest Classical
noncomputable section

theorem exact_centers (n : ℕ) :
    (centers (n+2) (2*n+2)).card = T n := by
  refine le_antisymm (centers_count n) ?_
  unfold T
  apply card_le_card_of_injOn (fun p => p+1)
  · intro p hp
    obtain ⟨r,a,b⟩ := mem_filter.mp hp
    obtain ⟨l,h⟩ := inside.mp r
    change p+1 ∈ centers (n+2) (2*n+2)
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩
    simp only [TwinsAt,Nat.add_sub_cancel]
    exact ⟨a,b⟩
  · intro p _ q _ eq
    exact Nat.add_right_cancel eq

theorem weight_pos {n : ℕ} (h : 2 ≤ n) : 0 < weight n := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast h
  have : 0 < (n:ℝ)-1 := by linarith
  unfold weight
  positivity

theorem lighter {a b : ℕ} (h : 2 ≤ a) (i : a ≤ b) : weight b ≤ weight a := by
  have ha : 2 ≤ (a:ℝ) := by exact_mod_cast h
  have hi : (a:ℝ) ≤ b := by exact_mod_cast i
  apply add_le_add
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

def massGain (n : ℕ) := partialSum (2*n+2) - partialSum (n+2)

theorem value_count (n : ℕ) :
    (T n:ℝ) * weight (2*n+2) ≤ massGain n ∧
    massGain n ≤ (T n:ℝ) * weight (n+2) := by
  have h := add_block (a:=n+2) (b:=2*n+2) (by omega)
  unfold massGain
  rw [← h,add_sub_cancel_left,← exact_centers,← nsmul_eq_mul,← sum_const,
    ← nsmul_eq_mul,← sum_const]
  constructor
  · apply sum_le_sum
    intro i hi
    have m := mem_Ico.mp (mem_filter.mp hi).1
    exact lighter (by omega) m.2.le
  · apply sum_le_sum
    intro i hi
    exact lighter (by omega) (mem_Ico.mp (mem_filter.mp hi).1).1

def toMass {n : ℕ} (b : Window n) : Bounds (massGain n) :=
  ⟨b.lo * weight (2*n+2),b.hi * weight (n+2),
   (mul_le_mul_of_nonneg_right b.lower (weight_pos (by omega)).le).trans (value_count n).1,
   (value_count n).2.trans (mul_le_mul_of_nonneg_right b.upper (weight_pos (by omega)).le)⟩

def toCount {n : ℕ} (b : Bounds (massGain n)) : Window n :=
  ⟨b.lo / weight (n+2), b.hi / weight (2*n+2),
   (div_le_iff₀ (weight_pos (by omega))).mpr (b.lower.trans (value_count n).2),
   (le_div_iff₀ (weight_pos (by omega))).mpr ((value_count n).1.trans b.upper)⟩

/-- Sharpened global bounds are usable with any proved estimate for
the tail beyond the partial sum. -/
def rest (y : ℕ) := brun - partialSum y

def residual {y : ℕ} (total : Bounds brun) (early : Bounds (partialSum y)) :
    Bounds (rest y) :=
  (total.difference early (by unfold rest; ring)).nonnegative
    (sub_nonneg.mpr (includes y))

def prefixFromTail {y : ℕ} (total : Bounds brun) (after : Bounds (rest y)) :
    Bounds (partialSum y) := total.difference after (by unfold rest; ring)

def fromSums {n : ℕ} (early : Bounds (partialSum (n+2)))
    (late : Bounds (partialSum (2*n+2))) : Window n :=
  toCount (late.difference early (by unfold massGain; ring))

def toLater {n : ℕ} (early : Bounds (partialSum (n+2))) (b : Window n) :
    Bounds (partialSum (2*n+2)) := early.sum (toMass b) (by unfold massGain; ring)

/-- A count estimate plus bounds before and after the window can
improve either endpoint for the whole infinite sum. -/
def toBrun {n : ℕ} (early : Bounds (partialSum (n+2))) (b : Window n)
    (after : Bounds (rest (2*n+2))) : Bounds brun :=
  (toLater early b).sum after (by unfold rest; ring)

theorem mass_tightens {n : ℕ} {p q : Window n} (better : p.Refines q) :
    (toMass p).Refines (toMass q) :=
  ⟨mul_le_mul_of_nonneg_right better.1 (weight_pos (by omega)).le,
   mul_le_mul_of_nonneg_right better.2 (weight_pos (by omega)).le⟩

theorem count_tightens {n : ℕ} {p q : Bounds (massGain n)} (better : p.Refines q) :
    (toCount p).Refines (toCount q) :=
  ⟨div_le_div_of_nonneg_right better.1 (weight_pos (by omega)).le,
   div_le_div_of_nonneg_right better.2 (weight_pos (by omega)).le⟩

#print axioms exact_centers
#print axioms value_count
#print axioms count_tightens
end
end PrimeWindows.Benchmark
