import ChenRoute

namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Filter PrimeWindows.Benchmark.Overlap SieveDigits SharpRows LiveValues




/-- Raw joint amount needed to restore the original three rows. -/
def due : ℝ := 4*1.2881656798 - 9.0727893226 + K*1.213997009798503

theorem required (c j : ℝ) :
    1.2881656798 ≤ livePool K c j ↔ due ≤ c+j := by
  unfold due livePool
  constructor <;> intro h <;> linarith

theorem limits :
    0.02619746520455 < due ∧ due < 0.02619746520456 ∧
    0.01610478222415 < due-denseJ ∧ due-denseJ < 0.01610478222416 ∧
    0.00949263377945 < due-liveC ∧ due-liveC < 0.00949263377946 := by
  norm_num [due,K,denseJ,liveC]

/-- No lower estimate for the number of primes or almost primes is
hidden in this term. It counts the marked products and triple charges. -/
def bill (x : ℕ) := extra x + charges x
def enough (z : ℝ) : Prop := high bill (0.245969 + K*total - z)

theorem bill_of_parts {c j : ℝ} (a : After extra c) (b : Cost K j) : enough (c+j) := by
  intro e p
  have d : 0 < e/2 := by positivity
  filter_upwards [a _ d,b _ d] with x f g
  unfold bill
  linarith only [f,g]

theorem accept {z : ℝ} (s : Rows) (h : Ordinary) (w : enough z) :
    LargePool (livePool K z 0) := by
  have v := before (signed_estimate s)
  have q : 4*livePool K z 0 < Marked.rest+z-onePrice-K*total := by
    have y := mul_le_mul_of_nonneg_left PatternMass.exact_total.le
      (show 0 ≤ K by norm_num [K])
    norm_num [Marked.rest,subtotal,livePool]
    linarith only [y,head]
  let e := (Marked.rest+z-onePrice-K*total-4*livePool K z 0)/3
  have d : 0 < e := by unfold e; linarith only [q]
  filter_upwards [v _ d,h _ d,w _ d] with x m n u
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← mul_assoc]
  have id : 4*livePool K z 0 = (Marked.rest+0.245969-e) -
      (onePrice+e) - (0.245969+K*total-z+e) := by unfold e; ring
  rw [id,sub_mul,sub_mul]
  unfold bill at u
  linarith only [m,n,u]

def originals : Prop := LargePool 1.2881656798 ∧ SmallPool 0.353001359 ∧
    Supply 3372 5000 0.007616538

theorem restore {z : ℝ} (s : Rows) (h : Ordinary) (w : enough z) (u : due ≤ z)
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) : originals := by
  have x : LargePool 1.2881656798 := by
    have d := (required z 0).mpr (by simpa only [add_zero] using u)
    filter_upwards [accept s h w] with t f
    exact (mul_le_mul_of_nonneg_right d (forecast_ge t)).trans f
  exact ⟨x,quarter x a,wei x b⟩

theorem recovery (s : Rows) (h : Ordinary) (r : high extra 0.22986421777584)
    (q : Cost K denseJ) (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    originals := by
  have m : After extra 0.01610478222416 := by
    unfold After
    norm_num
    norm_num [high] at r
    exact r
  exact restore s h (bill_of_parts m q) (by norm_num [due,K,denseJ]) a b

#print axioms required
#print axioms accept
#print axioms recovery

end
end Calculator.ChenCharge
