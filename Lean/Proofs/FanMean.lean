module
public import FanCheck

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


theorem shift_mean {n k : ℕ} (T : Fin (n+1) → V k) (x : V n) :
    vector (fun i => bary (T i)) x = bary (vector T x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [vector,mix,bary,put,Fin.cons_zero,mul_sub,mul_one,Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm, show (∑ i, Fin.cons (1-∑ j, x j) x i) = 1 from weights x]
  | succ j => simp [vector,mix,bary,put]

theorem mean {n k : ℕ} (T : Fin (n+1) → V k) :
    centre (fun i => bary (T i)) = bary (centre T) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [centre,avg,bary,put,Fin.cons_zero,Finset.sum_sub_distrib,Finset.sum_const,
      nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,sub_div,
      ← Finset.sum_div]
    rw [Finset.sum_comm, div_self (by positivity)]
  | succ j => simp [centre,avg,bary,put]

theorem xpos {L : ℕ} {p : Point} (a : good L p) (j : Fin 6) : 0 < bary (xy L p) j := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := a
  have h : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h' := show (p.a:ℝ)+p.b+p.c+p.d+p.e < L by exact_mod_cast e₆
  fin_cases j <;> simp [bary,put,xy,Fin.sum_univ_succ] <;> try positivity
  rw [← add_div,← add_div,← add_div,← add_div,div_lt_iff₀ h]
  linarith
