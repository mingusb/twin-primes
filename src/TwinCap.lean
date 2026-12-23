import TwinBins
import StripNumbers

/-! Transfer the two sieve estimates of Appendix L to the twin count.
The input statements concern two different sums. Their analytic proofs
are outside this module. No uniform finite starting point is assumed. -/
namespace PrimeWindows.TwinBins
open Filter PrimeWindows.Benchmark
noncomputable section

def scales (x : ℕ) (d e : ℝ) (r : Cuts) : Prop :=
  r.a = (x:ℝ)^(0.12313:ℝ) ∧ r.b = (x:ℝ)^(0.163:ℝ) ∧
  r.b ≤ r.c ∧ r.c ≤ (x:ℝ)^(0.2:ℝ) ∧
  r.d = (x:ℝ)^d ∧ r.e = (x:ℝ)^e

/-- The two estimates must use the very same cuts. They may depend on η. -/
def Estimates (d e S V K : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∃ r : Cuts,
    scales x d e r ∧ signed r x ≤ (S+η)*forecast x ∧
    payment r x ≤ (K*V+η)*forecast x

theorem transfer {d e S V K z : ℝ} (pos : 0 < e) (lt : e < 1)
    (p : Estimates d e S V K) (cost : S+K*V ≤ 5*z) : CountLimit z := by
  intro ε hp
  have small := initial_cost (d:=1-e) (half_pos hp) (by linarith) (by linarith)
  rw [sub_sub_cancel] at small
  filter_upwards [small,p (ε/2) (half_pos hp)] with x h g
  obtain ⟨r,f,a,b⟩ := g
  have f' := f.2.2.2.2.2
  have main := cover r x
  rw [f'] at main
  have u := forecast_ge x
  linarith only [main,h,a,b,mul_le_mul_of_nonneg_right cost u,
    mul_nonneg hp.le u]

theorem first (p : Estimates 0.24589 0.275 15.363605368 0.188897323 3.246034) :
    CountLimit 3.195355 :=
  transfer (by norm_num) (by norm_num) p (by norm_num)

def Revised := Estimates 0.26096 0.27434 15.300384798 0.199605018 3.246034

theorem revised (p : Revised) : CountLimit 3.189662 :=
  transfer (by norm_num) (by norm_num) p (by norm_num)

theorem tighter (x : ℕ) (ε l r : ℝ) :
    credit 3.203 1.2759 0.20052 ε x l r ≤ credit 3.189662 1.2759 0.342074 ε x l r :=
  credit_improves (forecast_ge _) (forecast_ge _) (by norm_num) le_rfl (by norm_num)
    le_rfl le_rfl

/-- A sufficient test. The estimate on rejected partners is still required. -/
theorem apply_joint (p : Revised) (m : ChenLi) (q : StripPrice 3 4 3.246034)
    {ε : ℝ} (pos : 0 < ε) (needed : RejectBudget 3.189662 0.342074 ε) :
    PaperLib.Nat.TwinPrimeConjecture :=
  solve (revised p) (four_products m q) pos needed

#print axioms first
#print axioms revised
#print axioms tighter
#print axioms apply_joint
end
end PrimeWindows.TwinBins
