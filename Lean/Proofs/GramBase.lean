module
public import GramWeight
public import GramA
public import GramB

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


noncomputable section

def H0 : Head := ⟨0.01313748015995,-0.00431575693772,0.00151058326153⟩
def H1 : Head := ⟨0.00003781761672,0.00051204396354,0.00754561247393⟩
def allowance (x y : ℝ) := 0.0000000000252*(x^2+y^2)

theorem guard_form {h : Head} {m : Border} (ok : good m) (ps : (Schur.residual m h).safe)
    (x y u v : ℝ) : 0 ≤ h.eval x y + border m x y u v := by
  have j := Head.pos ps x y
  have c := complete (e := m.e) (f := m.f) (g := m.g)
    (a := m.a*x+m.c*y) (b := m.b*x+m.d*y) ok.1 ok.2 u v
  apply nonneg_of_mul_nonneg_right _ ok.2
  simp only [Schur.residual,scaled,Head.eval,det,border] at j ⊢
  linarith only [j,c]

theorem first_guard : good source ∧ (Schur.residual source H0).safe := by
  norm_num [Schur.residual,good,Head.safe,det,scaled,source,H0]
theorem second_guard : good (minus source 1) ∧ (Schur.residual (minus source 1) H1).safe := by
  norm_num [Schur.residual,good,Head.safe,det,scaled,source,minus,H1]

theorem partial_norm {b : Vec} (h : b 0 = 1) (x y : ℝ) :
    x^2+y^2 ≤ sqs (coords b x y) := by
  have p : ({0,48} : Finset ℕ) ⊆ range 96 := by decide
  have u := sum_le_sum_of_subset_of_nonneg (f:=fun i => (coords b x y i)^2)
    p (fun i _ _ => sq_nonneg _)
  simpa [sqs,(rowzero h x y).1,(rowzero h x y).2] using u

theorem lower_zero {b : Vec} (h : b 0 = 1) (x y : ℝ) :
    H0.eval x y + allowance x y ≤ core b x y := by
  have s := Form.positive checkedA (coords b x y)
  change _ ≤ sumQ (plain original - head 1313748015995 (-431575693772) 151058326153) _ at s
  rw [qsub,qhead,(rowzero h x y).1,(rowzero h x y).2] at s
  push_cast at s
  simp only [H0,Head.eval,allowance,core]
  linarith only [s,partial_norm h x y]

theorem lower_single {b : Vec} (h : b 0 = 1) (x y : ℝ) :
    H1.eval x y + allowance x y ≤ core b x y - (x^2-y^2) := by
  have s := Form.positive checkedB (coords b x y)
  change _ ≤ sumQ (plain original - skew sk -
      head (10^14+3781761672) 51204396354 (754561247393-10^14)) _ at s
  rw [qsub,qsub,no_skew antisym,qhead,(rowzero h x y).1,(rowzero h x y).2] at s
  push_cast at s
  simp only [H1,Head.eval,allowance,core]
  linarith only [s,partial_norm h x y]
