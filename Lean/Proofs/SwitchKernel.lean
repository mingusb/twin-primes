module
public import SwitchRough

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

/-! The remaining distribution problem, separated from the positivity
and density of the sieve. These definitions use upper endpoints for
dyadic intervals. Moduli are odd because the fixed residue is two. -/
structure Block where
  band : ℕ
  domain : Finset ℕ
  coef : ℕ → ℝ

def Block.unit (w : Block) :=
  0 < w.band ∧ ∀ d ∈ w.domain, w.band < 2*d ∧ d ≤ w.band ∧ |w.coef d| ≤ 1
def Block.odd (w : Block) :=
  w.unit ∧ ∀ d ∈ w.domain, Odd d
def Block.sized (w : Block) (y : ℕ) (a : ℝ) :=
  w.odd ∧ (w.band:ℝ) ≤ (y:ℝ)^a

def root (R : ℕ) := (Icc 1 R).filter (fun p => R < 2*p ∧ p.Prime)

structure Kernel where
  y : ℕ
  R : ℕ
  M : Block
  A : Block
  B : Block
  C : Block

def countResidue (m d : ℕ) : ℝ := if d ∣ m-2 then 1 else 0
def expected (m d : ℕ) : ℝ := if m.Coprime d then (d.totient:ℝ)⁻¹ else 0

def sweep (k : Kernel) (f : ℕ → ℕ → ℝ) :=
  ∑ a ∈ k.A.domain, ∑ b ∈ k.B.domain, ∑ c ∈ k.C.domain,
    ∑ r ∈ root k.R, ∑ m ∈ k.M.domain,
      k.A.coef a * k.B.coef b * k.C.coef c * k.M.coef m * f (r*m) (a*b*c)

def delta (k : Kernel) := sweep k (fun m d => countResidue m d-expected m d)

theorem separate (k : Kernel) :
    sweep k countResidue = sweep k expected + delta k := by
  unfold delta sweep
  simp only [mul_sub,sum_sub_distrib]
  abel

def Physical (k : Kernel) (u : ℝ) :=
  1 < k.y ∧ 2 < k.R ∧ k.M.unit ∧
    k.y ≤ k.R * k.M.band ∧ k.R*k.M.band ≤ 4*k.y ∧
    (k.R:ℝ) = (k.y:ℝ)^u ∧
    ∀ p ∈ root k.R, (k.y:ℝ)^(1/(log (log k.y))^3) ≤ (p:ℝ)

def Testable (k : Kernel) (ε : ℝ) :=
  ∃ u a b c : ℝ, Physical k u ∧ k.A.sized k.y a ∧ k.B.sized k.y b ∧
    k.C.sized k.y c ∧ a ≤ u-ε ∧ 2*u+b+2*c ≤ 1-15*ε ∧ 2*u+5*b+2*c ≤ 2-40*ε

def envelope (y B : ℕ) := (y:ℝ) / (log y)^B

/-- The first capacity is relative to the actual width of the
prime variable. An upper estimate on that width would not suffice. -/
theorem Testable.sizes {k : Kernel} {ε : ℝ} (h : Testable k ε) :
    (k.A.band:ℝ)*(k.y:ℝ)^ε ≤ k.R ∧
    (k.R:ℝ)^2*k.B.band*(k.C.band:ℝ)^2 ≤ (k.y:ℝ)^(1-15*ε) ∧
    (k.R:ℝ)^2*(k.B.band:ℝ)^5*(k.C.band:ℝ)^2 ≤ (k.y:ℝ)^(2-40*ε) := by
  obtain ⟨u,a,b,c,h,sa,sb,sc,p,q,r⟩ := h
  have go : (1:ℝ) < k.y := by exact_mod_cast h.1
  have hp : (0:ℝ) < k.y := zero_lt_one.trans go
  rw [h.2.2.2.2.2.1]
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right sa.2 (by positivity : (0:ℝ) ≤ (k.y:ℝ)^ε)).trans
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le go.le (by linarith only [p])
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left sb.2 (sq_nonneg ((k.y:ℝ)^u)))
      (pow_le_pow_left₀ (by positivity) sc.2 2) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le go.le (by push_cast; linarith only [q])
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sb.2 5)
      (sq_nonneg ((k.y:ℝ)^u))) (pow_le_pow_left₀ (by positivity) sc.2 2)
      (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le go.le (by push_cast; linarith only [r])

/-- Analytic input: the prime-indicator special case of Pascadi,
Proposition 4.4, residue 2. An arbitrarily high logarithmic saving
absorbs constants and dyadic endpoint conventions. -/
def AP : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ N : ℕ, ∀ k : Kernel, N ≤ k.y → Testable k ε →
    |delta k| ≤ envelope k.y B

theorem price (h : AP) (ε : ℝ) (p : 0 < ε) (B : ℕ) :
    ∃ N : ℕ, ∀ k : Kernel, N ≤ k.y → Testable k ε →
      sweep k countResidue ≤ sweep k expected + envelope k.y B := by
  obtain ⟨N,n⟩ := h ε p B
  refine ⟨N,fun k y e => ?_⟩
  rw [separate]
  exact add_le_add le_rfl ((le_abs_self _).trans (n k y e))

#print axioms separate
#print axioms price

end
end Calculator.Switching
