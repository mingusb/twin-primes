import Nested

/-! Two summaries of a finite interval. The joint bound is obtained
before the comparison to the exact twin count. No native compilation. -/
namespace Calculator.Measured
open ShiftTest Finset ArithmeticFunction Nested
set_option maxRecDepth 30000
set_option maxHeartbeats 640000

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && decide (p.minFac = p)
def twoB (n : ℕ) := primeB (n/n.minFac)
def keepB (c : Cut) (x : ℕ) :=
  (Ioc x (2*x)).filter fun p => primeB p ∧ (2*x+2)^c.u < (p+2).minFac^c.v
def nearB (c : Cut) (x : ℕ) :=
  (keepB c x).filter fun p => twoB (p+2) ∧ (p+2)^99 ≤ (p+2).minFac^200
def farB (c : Cut) (x : ℕ) :=
  (keepB c x).filter fun p => twoB (p+2) ∧ ¬(p+2)^99 ≤ (p+2).minFac^200
def goodB (c : Cut) (x : ℕ) :=
  (keepB c x).filter fun p => twoB (p+2) ∨ primeB (p+2)
def observed (x : ℕ) := (Ioc x (2*x)).filter fun p => primeB p ∧ primeB (p+2)
def upper : Cut := ⟨3,11,by decide,by decide,by decide⟩

theorem prime_iff (p : ℕ) : primeB p ↔ p.Prime := by
  simp [primeB,Nat.prime_def_minFac]

theorem two_iff (p : ℕ) : twoB (p+2) ↔ cardFactors (p+2) = 2 := by
  rw [twoB,prime_iff,← cardFactors_eq_one_iff_prime]
  let n := p+2
  have h : n.minFac.Prime := Nat.minFac_prime (by unfold n; omega)
  have e : n.minFac * (n/n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have g : n/n.minFac ≠ 0 := by
    intro f
    rw [f,mul_zero] at e
    unfold n at e
    omega
  have u := cardFactors_mul h.ne_zero g
  rw [e,cardFactors_apply_prime h] at u
  change cardFactors (n/n.minFac) = 1 ↔ cardFactors n = 2
  omega

theorem kept (c : Cut) (x : ℕ) : keepB c x = rows c x := by
  ext p
  simp only [keepB,mem_filter,prime_iff,rows,primes,band,keep,and_assoc]

theorem near_eq (c : Cut) (x : ℕ) : (nearB c x).card = close c x := by
  unfold nearB close
  rw [kept]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  classical
  rw [mem_filter,mem_filter]
  simp only [two_iff,closeFactors]

theorem far_eq (c : Cut) (x : ℕ) : (farB c x).card = far c x := by
  unfold farB far
  rw [kept]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  classical
  rw [mem_filter,mem_filter]
  simp only [two_iff,closeFactors]

theorem good_eq (c : Cut) (x : ℕ) : (goodB c x).card = Nested.pool c x := by
  unfold goodB Nested.pool
  rw [kept]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [mem_filter,two_iff,prime_iff,← cardFactors_eq_one_iff_prime]
  refine and_congr_right fun m => ?_
  have := choices m
  omega

theorem measurements :
    nearCount 4096 = 2 ∧ far base 4096 = 63 ∧ Nested.pool base 4096 = 135 ∧
    (rows upper 4096).card = 128 ∧ count upper 4096 3 = 4 := by
  have A : (nearB base 4096).card = 2 ∧ (farB base 4096).card = 63 ∧
      (goodB base 4096).card = 135 := by decide +kernel
  have B : (keepB upper 4096).card = 128 ∧ (goodB upper 4096).card = 124 := by
    decide +kernel
  rw [near_eq,common (by decide),far_eq,good_eq] at A
  rw [kept,good_eq] at B
  have := decompose upper 4096
  omega

/-- Only the two reported summaries are used. -/
theorem combine {x : ℕ} (hx : 5 ≤ x) (a : 15*far base x ≤ 7*Nested.pool base x)
    (n : nearCount x ≤ 2) (u : 128 ≤ (rows upper x).card)
    (d : count upper x 3 ≤ 4) : 65 ≤ T x := by
  have := pool_mono (a:=base) (b:=upper) (by unfold before base upper; decide) x
  have := split_pool hx base
  have := decompose upper x
  omega

theorem recovered : 65 ≤ T 4096 := by
  obtain ⟨n,f,p,u,d⟩ := measurements
  exact combine (by decide) (by omega) n.le u.ge d.le

theorem direct : T 4096 = 70 := by
  classical
  have e : observed 4096 = (band 4096).filter Twins := by
    ext p
    simp only [observed,mem_filter,prime_iff,Twins,band]
  exact (congrArg Finset.card e.symm).trans (show (observed 4096).card = 70 from by decide +kernel)

/-- Exactly the information disclosed to the calculator.
The pair (a,b) selects the first and second summaries. -/
def summaries (a b : Bool) (t n f g d e : ℕ) : Prop :=
  e ≤ d ∧ g ≤ f ∧
  (a = true → 15*f ≤ 7*(t+n+f) ∧ n ≤ 2) ∧
  (b = true → 128 ≤ t+n+g+e ∧ e ≤ 4)

theorem sharp :
    summaries true false 0 0 0 0 0 0 ∧
    summaries false true 0 0 128 128 0 0 ∧
    summaries true true 65 2 57 57 4 4 ∧
    ∀ t n f g d e, summaries true true t n f g d e → 65 ≤ t := by
  refine ⟨by simp [summaries],by simp [summaries],by simp [summaries],?_⟩
  intro t n f g d e h
  simp only [summaries,forall_const] at h
  omega

#print axioms sharp
#print axioms measurements
#print axioms recovered
#print axioms direct
end Calculator.Measured
