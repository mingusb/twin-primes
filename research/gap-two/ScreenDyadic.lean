import ScreenMinimax

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- c d counts the neighbors with d+1 prime factors. A row compares
the two ways in which d can be divisible by h modulo 2h. -/
def bucket (n h : ℕ) (c : ℕ → ℕ) :=
  ∑ d ∈ range n, if h ∣ d then c d else 0
def readNat (n : ℕ) (c : ℕ → ℕ) := cosRead n (fun i => (c i:ℝ))
def theta (h a : ℕ) := 2*π*a/h
def oddMean (h : ℕ) (v : ℝ → ℝ) := (∑ a ∈ range h, v (theta (2*h) (2*a+1)))/h

variable {n h : ℕ}

theorem grid (p : 0 < h) (n : ℕ) (c : ℕ → ℕ) :
    ∑ a ∈ range h, readNat n c (theta h a) = (h:ℝ) * bucket n h c := by
  unfold readNat cosRead
  rw [sum_comm,bucket,Nat.cast_sum,Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have e (a : ℕ) : cos (d * theta h a) = wave h a d := by
    unfold theta wave
    congr 1
    ring
  simp only [e,←Finset.mul_sum,root_identity p]
  split <;> simp [mul_comm]

theorem even_odd (f : ℕ → ℝ) (h : ℕ) :
    ∑ i ∈ range (2*h), f i = (∑ i ∈ range h, f (2*i)) + (∑ i ∈ range h, f (2*i+1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1) = 2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun i => f (2*i)),sum_range_succ (fun i => f (2*i+1))]
    ring

theorem odd_value (p : 0 < h) (n : ℕ) (c : ℕ → ℕ) :
    oddMean h (readNat n c) = 2 * (bucket n (2*h) c:ℝ) - bucket n h c := by
  have h₁ : 0 < (h:ℝ) := by positivity
  have s (a : ℕ) : theta (2*h) (2*a) = theta h a := by
    simp only [theta,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have u := grid (by omega : 0 < 2*h) n c
  rw [even_odd] at u
  simp only [s,grid p,Nat.cast_mul,Nat.cast_ofNat] at u
  rw [oddMean,div_eq_iff h₁.ne']
  linarith only [u]

theorem first_bucket (n : ℕ) (c : ℕ → ℕ) :
    bucket n 1 c = ∑ i ∈ range n, c i := by simp [bucket]

theorem final_bucket (x : 0 < n) (y : n ≤ h) (c : ℕ → ℕ) :
    bucket n h c = c 0 := by
  have r (d : ℕ) (i : d ∈ range n) : h ∣ d ↔ d=0 :=
    ⟨fun v => Nat.eq_zero_of_dvd_of_lt v ((mem_range.mp i).trans_le y),by simp +contextual⟩
  rw [bucket,sum_congr rfl (g:=fun d => if d=0 then c d else 0)
    (fun d i => by simp only [r d i])]
  simp [x]

#print axioms grid
#print axioms odd_value
#print axioms first_bucket
#print axioms final_bucket
end
end GapTwo.Screen
