module
public import FixedTail

@[expose] public section


/-! Specialize the fixed-rank bound to the exact two-base error statement
used by FactTwoBases. This is an elementary logarithmic saving, not the
stronger logarithmic factor in Pineda Montoya et al., arXiv:2611.40082. -/
namespace ShiftTest.Facts.Fixed
open Finset Filter
noncomputable section
variable {k : ℕ} (A : Basis k)

def height (k N : ℕ) := Nat.log 2 N / (2*k+2) + 1

theorem height_bounds {N : ℕ} (hn : 0 < N) (k : ℕ) :
    N ≤ (2^height k N)^(2*k+2) ∧
    (2^height k N)^(2*k+2) ≤ 2^(2*k+2)*N := by
  let h := 2*k+2
  let l := Nat.log 2 N
  have pos : 0 < h := by unfold h; omega
  have hi : l < (l/h+1)*h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have lo : (l/h+1)*h ≤ h+l := by
    rw [add_mul,one_mul,add_comm]
    exact Nat.add_le_add_left (Nat.div_mul_le_self l h) h
  rw [← pow_mul]
  exact ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
    (Nat.pow_le_pow_right (by decide) hi), (Nat.pow_le_pow_right (by decide) lo).trans
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne'))⟩

/-- Quantitative, with no implicit constants. All bases are fixed. -/
theorem bound {N : ℕ} (hk : 0 < k) (hn : 0 < N) :
    (height k N * (possible A N).card)^(2*k+2) ≤
      (totalCost A)^(2*k+2) * (2^(2*k+2)*N)^(k+2) := by
  obtain ⟨a,b⟩ := height_bounds hn k
  apply (Nat.pow_le_pow_left (power_bound A hk (Nat.succ_pos _) a) _).trans
  rw [mul_pow,pow_right_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)

def pair : Basis 2 where
  b := fun i => if i = 0 then 2 else 3
  prime := by intro i; split <;> decide
  unique := by intro i j; fin_cases i <;> fin_cases j <;> decide
  bits := 3
  bound := by rw [Fin.prod_univ_two]; decide

theorem exceptions_subset (X : ℕ) : exceptions23 X ⊆ possible pair (2*X+2) := by
  classical
  intro n h
  obtain ⟨w,q,r,hq,hr,lt,eq,a⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨w,q,r,hq.one_lt,lt,hr,eq,period_dvd pair (fun i => ?_)⟩
  apply lower_mod hq hr
  rw [eq]
  change (if i = 0 then 2 else 3)^(n-1) ≡ 1 [MOD n]
  split
  · exact a.2.1
  exact a.2.2

theorem pair_constant : totalCost pair = 26 := by rfl

theorem pair_bound (X : ℕ) :
    (height 2 (2*X+2) * (exceptions23 X).card)^3 ≤
      26^3 * (64 * (2*X+2))^2 := by
  let N := 2*X+2
  obtain ⟨h,v⟩ := height_bounds (by unfold N; omega : 0 < N) 2
  have f := power_bound pair (by decide) (Nat.succ_pos _) h
  rw [pair_constant] at f
  have p := (Nat.mul_le_mul_left (height 2 N) (card_le_card (exceptions_subset X))).trans f
  apply (Nat.pow_le_pow_left p 3).trans
  rw [mul_pow,← pow_mul,show (2+2)*3 = (2*2+2)*2 by rfl,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2)

private theorem getHeight {X k : ℕ} (hx : 2^(6*k) ≤ X) :
    0 < X ∧ k ≤ height 2 (2*X+2) := by
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hn : X ≤ 2*X+2 := by omega
  have l := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (xp.trans_le hn).ne').mpr (hx.trans hn)
  unfold height
  omega

/-- The conspicuously large cutoff pays for simple universal constants.
No minimality or practical crossover is claimed. -/
theorem explicit_error {X : ℕ} (hx : 2^(6*(41*26)) ≤ X) :
    (exceptions23 X).card^3 < X^2 := by
  obtain ⟨xp,j⟩ := getHeight (k:=41*26) hx
  have s := (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right (exceptions23 X).card j) 3).trans (pair_bound X)
  rw [mul_pow] at s
  apply Nat.lt_of_mul_lt_mul_left (a:=(41*26)^3)
  apply s.trans_lt
  calc
    _ ≤ 26^3 * (256 * X)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (26^3 * 256^2)*X^2 := by rw [mul_pow, mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem unconditional : ErrorEstimate :=
  eventually_atTop.2 ⟨2^(6*(41*26)),fun _ hx => explicit_error hx⟩

theorem from_pass_count (many : Enough atMostTwo) : PaperLib.Nat.TwinPrimeConjecture :=
  chen_route unconditional many

#print axioms bound
#print axioms pair_bound
#print axioms unconditional
#print axioms from_pass_count
end
end ShiftTest.Facts.Fixed
