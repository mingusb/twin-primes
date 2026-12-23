import ScreenDyadic

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

def nearest (r : ℕ) (w : ℝ) := ⌊((r:ℝ)+w+1)/2⌋₊

def peel (P : ℕ) (u : ℕ → ℝ) : ℕ → ℕ
  | 0 => P
  | j+1 => nearest (peel P u j) (u j)

def decode (n P : ℕ) (v : ℝ → ℝ) :=
  peel P (fun j => oddMean (2^j) v) (Nat.clog 2 n)

variable {n P r a h : ℕ} {v w : ℝ → ℝ}

theorem mean_safe (p : 0 < h)
    (u : ∀ a < h, |v (theta (2*h) (2*a+1)) - w (theta (2*h) (2*a+1))| < 1) :
    |oddMean h v - oddMean h w| < 1 := by
  have b : 0 < (h:ℝ) := by positivity
  rw [oddMean,oddMean,←sub_div,abs_div,abs_of_pos b,div_lt_one b,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  simpa only [sum_const,nsmul_eq_mul,card_range,mul_one] using
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr p.ne') (fun i e => u i (mem_range.mp e))

theorem step_safe {z : ℝ} (g : |z-(2*(a:ℝ)-r)| < 1) : nearest r z = a := by
  have y := abs_lt.mp g
  rw [nearest,Nat.floor_eq_iff (by linarith only [y,Nat.cast_nonneg (α:=ℝ) a])]
  constructor <;> linarith only [y]

theorem peeled (t : ℕ) (c : ℕ → ℕ) {u : ℕ → ℝ} (p : P = ∑ i ∈ range n, c i)
    (b : ∀ j < t, |u j - oddMean (2^j) (readNat n c)| < 1) :
    peel P u t = bucket n (2^t) c := by
  induction t with
  | zero => rw [peel,pow_zero,first_bucket,p]
  | succ t ih =>
    rw [peel,ih (fun j h => b j (by omega)),pow_succ']
    exact step_safe (by rw [←odd_value (by positivity : 0 < 2^t) n c]; exact b t (by omega))

theorem decode_correct (c : ℕ → ℕ) (x : 0 < n) (p : P = ∑ i ∈ range n, c i)
    (b : ∀ j < Nat.clog 2 n, ∀ a < 2^j,
      |v (theta (2*(2^j)) (2*a+1)) - readNat n c (theta (2*(2^j)) (2*a+1))| < 1) :
    decode n P v = c 0 := by
  rw [decode,peeled _ c p (fun j i => mean_safe (by positivity) (b j i))]
  exact final_bucket x (Nat.le_pow_clog (by decide) _) c

#print axioms mean_safe
#print axioms step_safe
#print axioms peeled
#print axioms decode_correct
end
end GapTwo.Screen
