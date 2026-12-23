module
public import QuarterAux

@[expose] public section


/-! Shifted primes after a fourth-root sift. No open result is imported as proof. -/
namespace ShiftTest
open Classical ArithmeticFunction Finset
noncomputable section
variable {X p n m : ℕ}

def band (X : ℕ) := Ioc X (2*X)
def primes (X : ℕ) := (band X).filter Nat.Prime
def passes (X p : ℕ) := 2*X+2 < (p+2).minFac^4
def H (X : ℕ) := ((primes X).filter (passes X)).card
def Twins (p : ℕ) := p.Prime ∧ (p+2).Prime
def T (X : ℕ) := ((band X).filter Twins).card

theorem inside : p ∈ band X ↔ X < p ∧ p ≤ 2*X := mem_Ioc

theorem includes (m : X < p) (a : (p+2).Prime) : passes X p := by
  rw [passes,a.minFac_eq]
  exact (by nlinarith : 2*X+2 ≤ (p+2)^2).trans_lt
    (Nat.pow_lt_pow_right a.one_lt (by decide))

/-- Keep exactly the integers whose prime divisors exceed (2X+2)^(1/4). -/
def clean (X n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → 2*X+2 < q^4
def f (X n : ℕ) : ℝ := if clean X n then (-1/3 : ℝ)^cardFactors n else 0
def sum (X : ℕ) := ∑ p ∈ primes X, f X (p+2)
def triple (X p : ℕ) := clean X (p+2) ∧ cardFactors (p+2) = 3
def D (X : ℕ) := ((primes X).filter (triple X)).card

theorem byLeast (h : 2 ≤ n) : clean X n ↔ passes X (n-2) := by
  rw [passes, Nat.sub_add_cancel h]
  refine ⟨fun u => u _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _),?_⟩
  intro a q pr v
  exact a.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pr.two_le v) _)

theorem atShift : clean X (p+2) ↔ passes X p := by
  simpa using (byLeast (X:=X) (n:=p+2) (by omega))

theorem mulClean (X m n : ℕ) : clean X (m*n) ↔ clean X m ∧ clean X n := by
  constructor
  · intro a
    exact ⟨fun q v h => a q v (dvd_mul_of_dvd_left h n),
           fun q v h => a q v (dvd_mul_of_dvd_right h m)⟩
  rintro ⟨l,r⟩ q v h
  exact (v.dvd_mul.mp h).elim (l q v) (r q v)

theorem one (X : ℕ) : f X 1 = 1 := by
  have e : clean X 1 := fun q v h => False.elim (v.ne_one (Nat.eq_one_of_dvd_one h))
  simp [f,e]

theorem mul (X : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) : f X (m*n) = f X m * f X n := by
  by_cases a : clean X m <;> by_cases b : clean X n <;>
    simp [f,mulClean,a,b,cardFactors_mul hm hn,pow_add]

theorem bounded (X n : ℕ) : |f X n| ≤ 1 := by
  unfold f
  split
  · rw [abs_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  simp

theorem localEq (v : p ∈ primes X) :
    27 * f X (p+2) =
    3 * (if passes X p then (1:ℝ) else 0) -
    4 * (if triple X p then (1:ℝ) else 0) -
    12 * (if (p+2).Prime then (1:ℝ) else 0) := by
  obtain ⟨m1,m2⟩ := inside.mp (mem_filter.mp v).1
  by_cases a : (p+2).Prime
  · have b := includes m1 a
    norm_num [f,a,triple,cardFactors_apply_prime a,atShift,b]
  by_cases b : passes X p
  · have h := ShiftParity.countLimit (n:=p+2) (k:=4) (by omega)
      ((by omega : p+2 ≤ 2*X+2).trans_lt b)
    have j := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
    have d : cardFactors (p+2) ≠ 1 := fun e => a (cardFactors_eq_one_iff_prime.mp e)
    rcases (by omega : cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3) with e|e <;>
      norm_num [f,atShift,b,a,triple,e]
  norm_num [f,a,b,atShift,triple]

theorem identity (X : ℕ) : 27 * sum X =
    3 * H X - 4 * (D X:ℝ) - 12 * (T X:ℝ) := by
  have twins : (primes X).filter (fun p => (p+2).Prime) = (band X).filter Twins := by
    ext p
    simp [primes,Twins,and_assoc]
  rw [sum,mul_sum,sum_congr rfl (fun p hp => localEq (p:=p) hp),
    sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,
    ←sum_filter,←sum_filter,←sum_filter,twins]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rfl

open Real

def lower : ℝ := 7/2 * log (9/7)
def upper : ℝ := 4 * ∫ t in (0:ℝ)..log 2, ShiftVolume.integrand t

theorem lower_ok : 0.879 < lower := by
  have a := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (1:ℝ)/8 < 1) 2
  rw [show ((1:ℝ)+1/8)/(1-1/8) = 9/7 by norm_num] at a
  norm_num [sum_range_succ] at a
  unfold lower
  linarith only [a]

theorem upper_ok : upper < 0.590 := by
  unfold upper
  linarith only [RoughLaw.upperCoefficient]

theorem room : 0.277 < 3 * lower - 4 * upper := by
  linarith only [lower_ok,upper_ok]

/-- Normalized lower sieve and upper sieve inputs on the scale M. -/
def Inputs (M : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b, ∀ X ≥ b, 0 < M X ∧
    (lower - ε) * M X ≤ H X ∧ (D X:ℝ) ≤ (upper + ε) * M X

theorem eventual {M : ℕ → ℝ} (h : Inputs M) :
    ∃ b, ∀ X ≥ b, 0 < M X ∧
    0.277 * M X < 27 * sum X + 12 * (T X:ℝ) := by
  obtain ⟨b,k⟩ := h ((3*lower - 4*upper - 0.277)/8) (by linarith only [room])
  refine ⟨b,fun X v => ?_⟩
  obtain ⟨j,a,c⟩ := k X v
  refine ⟨j,?_⟩
  linarith only [a,c,identity X,mul_lt_mul_of_pos_right room j]

theorem force {M : ℕ → ℝ} (h : Inputs M) (sign : ∀ b : ℕ, ∃ X ≥ b, sum X ≤ 0) :
    ∀ b : ℕ, ∃ X ≥ b, 0 < M X ∧ 0.023 * M X < T X := by
  intro b
  obtain ⟨a,u⟩ := eventual h
  obtain ⟨X,v,w⟩ := sign (max a b)
  obtain ⟨j,k⟩ := u X (le_trans (le_max_left _ _) v)
  exact ⟨X,le_trans (le_max_right _ _) v,j,by linarith only [w,k,j]⟩

theorem toPaperLib {M : ℕ → ℝ} (h : Inputs M) (sign : ∀ b : ℕ, ∃ X ≥ b, sum X ≤ 0) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  intro b
  obtain ⟨X,hX,u,v⟩ := force h sign b
  have a : (0:ℝ) < T X := by linarith only [u,v]
  rw [← Nat.cast_zero (R:=ℝ), Nat.cast_lt, T, card_pos] at a
  obtain ⟨p,m⟩ := a
  obtain ⟨j,k⟩ := mem_filter.mp m
  exact ⟨p,hX.trans_lt (inside.mp j).1,k⟩

theorem positiveTail {M : ℕ → ℝ} (h : Inputs M)
    (last : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    ∃ b, ∀ X ≥ b, 0 < M X ∧ 0.277 * M X < 27 * sum X := by
  rw [TwinSpecification.unbounded] at last
  push Not at last
  obtain ⟨b,l⟩ := last
  obtain ⟨n,v⟩ := eventual h
  refine ⟨max n b,fun X u => ?_⟩
  have a : T X = 0 := by
    rw [T,card_eq_zero]
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p,m⟩
    obtain ⟨j,hp,hp'⟩ := mem_filter.mp m
    exact l p ((le_trans (le_max_right n b) u).trans_lt (inside.mp j).1) hp hp'
  simpa only [a,Nat.cast_zero,mul_zero,add_zero] using v X ((le_max_left n b).trans u)

/-- It would even suffice to beat the positive lower limit along one subsequence. -/
theorem oneSided {M : ℕ → ℝ} (h : Inputs M)
    (dip : ∀ b, ∃ X ≥ b, 27 * sum X ≤ 0.277 * M X) :
    PaperLib.Nat.TwinPrimeConjecture := by
  by_contra last
  obtain ⟨b,w⟩ := positiveTail h last
  obtain ⟨X,v,f⟩ := dip b
  exact (w X v).2.not_ge f

#print axioms mul
#print axioms identity
#print axioms room
#print axioms eventual
#print axioms force
#print axioms toPaperLib
#print axioms positiveTail
#print axioms oneSided
end
end ShiftTest
