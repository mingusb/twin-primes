module
public import JointNetwork

@[expose] public section


/-! Ibarra §7.1 prices three overlapping charges on ordered products
r s q. Each occurrence is charged once in its own sum, with the
coefficient two on row 14. The sieve proof for a product must handle
these three ranges. A price for two factors alone would not suffice. -/
namespace PrimeWindows.Triple
open PrimeWindows.Benchmark Filter Classical Real MeasureTheory
noncomputable section

structure Row where
  lo : ℝ
  hi : ℝ
  minU : ℝ → ℝ

def r12 : Row := ⟨1/12,1/3,fun _ => 1/3⟩
def r13 : Row := ⟨5/36,2/7,fun _ => 2/7⟩
def r14 : Row := ⟨2/7,1/3,id⟩

def size (x p : ℕ) := Real.log p / Real.log x

def select (w : Row) (x : ℕ) (z : ℕ × ℕ × ℕ) : Prop :=
  let (r,s,q) := z
  r.Prime ∧ s.Prime ∧ q.Prime ∧ r < s ∧ s < q ∧ r*s*q ≤ x+2 ∧
    (r*s*q-2).Prime ∧ w.lo ≤ size x r ∧ size x r < w.hi ∧ w.minU (size x r) ≤ size x s

def hits (w : Row) (x : ℕ) : ℝ :=
  let all := Finset.Icc 2 (x+2)
  (((all ×ˢ all ×ˢ all).filter (select w x)).card:ℝ)

def mass (w : Row) : ℝ :=
  ∫ t in Set.Icc w.lo w.hi,
    Real.log ((1-t-w.minU t)/w.minU t) / (t*(1-t))

def charges (x : ℕ) := hits r12 x + hits r13 x + 2*hits r14 x
def total := mass r12 + mass r13 + 2*mass r14

/-- Ibarra's weighted inequality before pricing the three negative
charges, including the two separate savings (7.2) and (7.3). -/
def subtotal : ℝ := 9.068382-0.000015+0.00045383+0.002741819
def ChenInput : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    (subtotal-η)*forecast x ≤ 4*chenCount x + charges x

/-- Mass before the prime test on the product minus two, Ibarra §7.4. -/
def MassInput : Prop := 3.26566*total ≤ 3.964504662

/-- An upper bound on shifted products within one row. J accounts for
the gain from optimizing the sieve on subregions of that very row. -/
def Price (w : Row) (K J : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    hits w x ≤ (K*mass w-J+η)*forecast x

def Cost (K J : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    charges x ≤ (K*total-J+η)*forecast x

theorem combine {K u v w : ℝ} (a : Price r12 K u) (b : Price r13 K v)
    (c : Price r14 K w) : Cost K (u+v+2*w) := by
  intro η pos
  have p : 0 < η/4 := by positivity
  filter_upwards [a _ p,b _ p,c _ p] with x i j k
  unfold charges total
  linarith only [i,j,k]

theorem lower {K J m : ℝ} (s : ChenInput) (h : MassInput) (a : Cost K J)
    (pos : 0 ≤ K)
    (room : 4*m < subtotal-K*(3.964504662/3.26566)+J) : LargePool m := by
  have p : K*total ≤ K*(3.964504662/3.26566) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mpr (by
      rw [mul_comm]; exact h)) pos
  let η := (subtotal-K*(3.964504662/3.26566)+J-4*m)/2
  have pp : 0 < η := by unfold η; linarith only [room]
  have margin : 4*m ≤ subtotal-K*total+J-2*η := by unfold η; linarith only [p]
  filter_upwards [s η pp,a η pp] with x src ub
  linarith only [src,ub,mul_le_mul_of_nonneg_right margin (forecast_ge x)]

structure Three (K : ℝ) : Prop where
  first : Price r12 K 0
  second : Price r13 K 0
  third : Price r14 K 0

theorem all_three (s : ChenInput) (h : MassInput) (a : Three 3.246034) :
    LargePool 1.28272 :=
  lower s h (combine a.first a.second a.third) (by norm_num) (by norm_num [subtotal])

theorem candidates (s : ChenInput) (h : MassInput) (a : Three 3.246034)
    (b : StripPrice 3 4 3.246034) : SmallPool 0.348894 :=
  PairBand.pool_bound (all_three s h a) b (by linarith only [Benchmark.ratio34])

theorem both_prices (s : ChenInput) (h : MassInput) (a : Three 3.246034)
    (b : StripPrice 3 4 3.236490787) : SmallPool 0.351639 :=
  PairBand.pool_bound (all_three s h a) b (by linarith only [Benchmark.ratio34])

#print axioms combine
#print axioms lower
#print axioms all_three
#print axioms candidates
#print axioms both_prices
end
end PrimeWindows.Triple
