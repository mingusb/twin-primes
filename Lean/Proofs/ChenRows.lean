module
public import ChenPayment

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Filter PrimeWindows.Benchmark.Overlap SieveDigits SharpRows LiveValues

def marked (x : ℕ) := ∑ p ∈ supp x, weight x p
def extra (x : ℕ) := ∑ p ∈ supp x, residual x p

theorem singles (x : ℕ) : ∑ p ∈ supp x, (j x p:ℝ) ≤ Marked.singles x := by
  unfold Marked.singles
  let H := fun p : ℕ => if ∀ q ∈ (p+2).primeFactors, x ≤ q^12 then
    (((p+2).primeFactors.filter fun d => x^2 ≤ d^7 ∧ d^3 < x).card:ℝ) else 0
  have e : ∑ p ∈ supp x, (j x p:ℝ) = ∑ p ∈ supp x, H p := by
    refine sum_congr rfl ?_
    intro p m
    dsimp [H]
    have u : ∀ q ∈ (p+2).primeFactors, x ≤ q^12 := (spec m).2.2.2
    rw [ite_eq_left u,j,singles_at m]
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ (starts x))
    (fun p _ _ => by unfold H; split <;> positivity)

theorem two (x : ℕ) : ∑ p ∈ supp x, pay x p ≤ 4*chenCount x := by
  simp only [pay,← sum_filter,sum_const,nsmul_eq_mul,chenCount]
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (show (supp x).filter (· ∈ chenSet x) ⊆ chenSet x from
      fun _ t => (mem_filter.mp t).2))) (by norm_num)

/-- There is no error term in the combinatorial inequality. -/
theorem finite (x : ℕ) :
    marked x ≤ 4*chenCount x + charges x + Marked.singles x + extra x := by
  have h := sum_le_sum (s:=supp x) (fun _ a => pointwise a)
  simp only [sum_add_distrib] at h
  exact h.trans (add_le_add (add_le_add (add_le_add (two x) (fee_le x)) (singles x)) le_rfl)

def S1 (x : ℕ) : ℝ := (supp x).card
def S2 (x : ℕ) := ∑ p ∈ supp x, if k x p = 0 then (1:ℝ) else 0
def S3 (x : ℕ) := ∑ p ∈ supp x, ((k x p).choose 2 : ℝ)
def S45 (x : ℕ) := ∑ p ∈ supp x, ∑ q ∈ middle x p, (eligible x p q:ℝ)
def S67 (x : ℕ) := ∑ p ∈ supp x, ((k x p:ℝ) + l x p)
def S15 (x : ℕ) := ∑ p ∈ supp x, (((k x p - 2).choose 2):ℝ)

theorem decompose (x : ℕ) :
    marked x = 3*S1 x + S2 x + S3 x + S45 x - 2*S67 x - S15 x := by
  unfold marked weight S1 S2 S3 S45 S67 S15
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

def low (f : ℕ → ℝ) (c : ℝ) := ∀ e : ℝ, 0 < e → ∀ᶠ x : ℕ in atTop, (c-e)*forecast x ≤ f x
def high (f : ℕ → ℝ) (c : ℝ) := ∀ e : ℝ, 0 < e → ∀ᶠ x : ℕ in atTop, f x ≤ (c+e)*forecast x

/-- Inputs are the individual component estimates of Ibarra §7.1–2
on the squarefree support. No lower bound on Chen primes is an input. -/
structure Rows : Prop where
  first : low S1 (6.737439-0.000001)
  second : low S2 (4.011646+0.00045383-0.000001)
  third : low S3 (0.875194-0.000001)
  pair : low S45 (1.917212+0.282826-0.000002)
  mark : high S67 (7.410929+0.925271+0.000002)
  fourth : high S15 (0.031709+0.000001)

theorem signed_estimate (h : Rows) : low marked (Marked.rest+0.245969) := by
  intro e he
  have p : 0 < e/9 := by positivity
  filter_upwards [h.first _ p,h.second _ p,h.third _ p,h.pair _ p,h.mark _ p,h.fourth _ p]
    with x a b c d f g
  rw [decompose]
  unfold Marked.rest subtotal
  linarith only [a,b,c,d,f,g,forecast_ge x]

theorem before (s : low marked (Marked.rest+0.245969)) : Before extra := by
  intro e he
  filter_upwards [s e he] with x a
  exact a.trans (finite x)

theorem all_three (s : Rows) (b : After extra liveC)
    (h : Ordinary) (q : Cost K liveJ) (f : StripPrice 3 4 K) (g : StripPrice 3372 5000 K) :
    LargePool 1.288268806639960 ∧ SmallPool 0.35310448789840 ∧
    Supply 3372 5000 0.00771966485563 :=
  joint (before (signed_estimate s)) b h q f g

#print axioms decompose
#print axioms finite
#print axioms all_three

end
end Calculator.ChenCharge
