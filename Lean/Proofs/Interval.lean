module
public import GapSlotLimit
public import GapWheel34

@[expose] public section


/-!
A finite count in one residue class. We count together the tests on
positions n₀ + q i. Each prime has a small set of admissible phases.
The arithmetic verifier keeps a bit at position 14i for a possible i.
Taking the integer modulo 16383 counts those bits when fewer than
16383 positions are considered. No native-decide oracle is used.
-/
namespace Calculator.Interval
open PrimeWindows PrimeWindows.Gap Flanks Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400000

def lane (n : ℕ) := (2^(14*n)-1)/16383

theorem lane_add (n : ℕ) : lane (n+1) = 2^(14*n) + lane n := by
  have h : 0 < (2:ℕ)^(14*n) := by positivity
  unfold lane
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  rw [show (2:ℕ)^(14*n) * 2^14 - 1 =
        2^(14*n) - 1 + 16383 * 2^(14*n) by omega, Nat.add_mul_div_left _ _ (by decide)]
  exact Nat.add_comm ..

theorem lane_lt (n : ℕ) : lane n < 2^(14*n) :=
  (Nat.div_le_self ..).trans_lt (Nat.sub_lt (by positivity) (by decide))

theorem high_bit {a n : ℕ} (lo : a < 2^n) :
    2^n + a = 2^n ||| a := by
  simpa using Nat.two_pow_add_eq_or_of_lt lo 1

theorem one_bit (a n : ℕ) :
    a &&& (2^n) = if a.testBit n then 2^n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : n = i
  · subst i; cases e : a.testBit n <;> simp [e]
  · split <;> simp [h]

def visible (a n : ℕ) := (Finset.range n).filter fun i => a.testBit (14*i) = true

theorem count_bits (a n : ℕ) :
    (a &&& lane n) % 16383 = (visible a n).card % 16383 := by
  induction n with
  | zero => norm_num [lane,visible]
  | succ n ih =>
    rw [lane_add, high_bit (lane_lt n), Nat.and_or_distrib_left, one_bit]
    unfold visible at *
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases bit : a.testBit (14*n) = true
    · rw [ite_eq_left bit,ite_eq_left bit,← high_bit (Nat.and_le_right.trans_lt (lane_lt n)),
        Finset.card_insert_of_notMem (by simp)]
      have one : (2:ℕ)^(14*n) % 16383 = 1 := by
        rw [pow_mul,Nat.pow_mod]
        norm_num
      rw [Nat.add_mod,one,ih,Nat.add_comm 1,← Nat.add_mod_mod]
      simp [Nat.add_mod]
    · simpa [bit] using ih

theorem count_cap {s : Finset ℕ} {a n : ℕ} (hn : n < 16383)
    (inside : s ⊆ range n) (kept : ∀ t ∈ s, a.testBit (14*t) = true) :
    s.card ≤ (a &&& lane n) % 16383 := by
  have high : (visible a n).card < 16383 := by
    apply lt_of_le_of_lt (Finset.card_le_card (filter_subset _ _))
    simpa using hn
  rw [count_bits,Nat.mod_eq_of_lt high]
  exact Finset.card_le_card fun t h => mem_filter.mpr ⟨inside h,kept t h⟩

def spread : List ℕ → ℕ
  | [] => 0
  | i::xs => (1 <<< (14*i)) ||| spread xs

theorem spread_keeps {i : ℕ} {v : List ℕ} (hi : i ∈ v) :
    (spread v).testBit (14*i) = true := by
  induction v with
  | nil => simp at hi
  | cons j tail ih =>
    rw [spread,Nat.testBit_or]
    rcases List.mem_cons.mp hi with h|h
    · subst i; simp [Nat.shiftLeft_eq]
    · simp [ih h]












end Calculator.Interval
