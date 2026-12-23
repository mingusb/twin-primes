module
public import ExactRange
public import ScaleUpper
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! Benchmarks are typed by predicate, direction and cutoff. The cited
analytic estimates are named inputs, never local axioms. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange Filter Real Classical
noncomputable section

/-- The Hardy--Littlewood comparison function, using both residue factors. -/
def forecast (x : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else (1:ℝ))
    * (x:ℝ) / (log (x:ℝ))^2

def primeCount (x : ℕ) : ℝ := (twins x).card

/-- A product of one or two primes, with repetitions allowed. -/
def chenSet (x : ℕ) := (Icc 1 x).filter fun p =>
  p.Prime ∧ ∃ r q, (r=1 ∨ Nat.Prime r) ∧ Nat.Prime q ∧ r*q=p+2

def chenCount (x : ℕ) : ℝ := (chenSet x).card
def restricted (x : ℕ) : ℝ := (pool 3 4 x).card

/-- Pascadi, arXiv:2505.00653, Corollary 1.4. The epsilon cannot be dropped. -/
def Pascadi : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, primeCount x ≤ (3.203+ε)*forecast x

/-- Runbo Li, arXiv:2405.05727, Theorem 1.3. -/
def ChenLi : Prop :=
  ∀ᶠ x : ℕ in atTop, 1.2759*forecast x ≤ chenCount x

/-- J. Li and J. Liu, arXiv:2606.05224v2, Theorem 1.2. -/
def LiLiu : Prop :=
  ∀ᶠ x : ℕ in atTop, 0.036*forecast x < restricted x

theorem nesting (x : ℕ) : twins x ⊆ pool 3 4 x ∧ pool 3 4 x ⊆ chenSet x := by
  refine ⟨(genuine 3 4 x []).trans (filter_subset ..),?_⟩
  intro p hp
  obtain ⟨a,b,r,q,c,d,e,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,b,r,q,c,d,e⟩

theorem monotone : Monotone primeCount := by
  intro x y le
  apply Nat.cast_le.mpr
  apply card_le_card
  exact filter_subset_filter _ (Icc_subset_Icc (le_refl _) le)

theorem window (x : ℕ) : primeCount (2*x) = primeCount x + (ShiftTest.T x : ℝ) := by
  let A := twins x
  let B := (ShiftTest.band x).filter ShiftTest.Twins
  have both : twins (2*x) = A ∪ B := by
    ext p
    simp only [A,B,twins,ShiftTest.band,ShiftTest.Twins,mem_union,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      rcases le_or_gt p x with e|e
      · exact Or.inl ⟨⟨a,e⟩,h⟩
      · exact Or.inr ⟨⟨e,b⟩,h⟩
    · rintro (⟨⟨a,b⟩,h⟩ | ⟨⟨a,b⟩,h⟩) <;> exact ⟨by omega,h⟩
  have sep : Disjoint A B := by
    rw [disjoint_left]
    intro p a b
    exact (mem_Ioc.mp (mem_filter.mp b).1).1.not_ge (mem_Icc.mp (mem_filter.mp a).1).2
  unfold primeCount
  rw [both,card_union_of_disjoint sep,Nat.cast_add]
  rfl

/-- The same cumulative endpoint gets both the local estimate and the
analytic comparison. An improvement cannot be hidden by the weaker rule. -/
theorem combined_ceiling {x : ℕ} {a b : ℝ}
    (upper : primeCount (2*x) ≤ a) (dyadic : (ShiftTest.T x:ℝ) ≤ b) :
    primeCount (2*x) ≤ min a (primeCount x+b) ∧
      (ShiftTest.T x:ℝ) ≤ min b (a-primeCount x) := by
  rw [window] at upper ⊢
  exact ⟨le_min upper (by gcongr),le_min dyadic (by linarith)⟩

theorem at_powers (p : Pascadi) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
    let x := 2^j
    let a := (3.203+ε)*forecast (2*x)
    let b := 576*(x:ℝ)/(j+1:ℝ)^2
    primeCount (2*x) ≤ min a (primeCount x+b) ∧
      (ShiftTest.T x:ℝ) ≤ min b (a-primeCount x) := by
  obtain ⟨n,h⟩ := eventually_atTop.mp (p ε positive)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 201] with j low hi
  apply combined_ceiling (h (2*2^j) (by have := Nat.lt_two_pow_self (n:=j); omega))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast TwinUpper.quantitative hi

#print axioms window
#print axioms at_powers
end
end PrimeWindows.Benchmark
