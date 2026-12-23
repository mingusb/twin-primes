module
public import ShiftTest

@[expose] public section


/-! The imaginary component removes every even factor count, including squares.
The fourth-root cutoff leaves only one- and three-factor terms. -/
namespace ShiftTest
open Classical ArithmeticFunction Finset
noncomputable section

def phase (r : ℝ) : ℂ := ⟨0,r⟩
def twist (X : ℕ) (r : ℝ) (n : ℕ) : ℂ :=
  if clean X n then phase r ^ cardFactors n else 0
def signal (X : ℕ) (r : ℝ) : ℝ := (∑ p ∈ primes X, twist X r (p+2)).im

theorem twist_mul (X : ℕ) (r : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    twist X r (a*b) = twist X r a * twist X r b := by
  by_cases h : clean X a <;> by_cases k : clean X b <;>
    simp [twist,mulClean,h,k,cardFactors_mul ha hb,pow_add]

theorem even_vanish (X : ℕ) (r : ℝ) {n k : ℕ} (a : cardFactors n = 2*k) :
    (twist X r n).im = 0 := by
  have e : phase r ^ 2 = ((-(r^2):ℝ) : ℂ) := by
    apply Complex.ext <;> simp [phase,pow_two,Complex.mul_im,Complex.mul_re]
  unfold twist
  split
  · rw [a,pow_mul,e,←Complex.ofReal_pow,Complex.ofReal_im]
  rfl

theorem local_turn {X p : ℕ} (r : ℝ) (v : p ∈ primes X) :
    (twist X r (p+2)).im =
      r * (if (p+2).Prime then (1:ℝ) else 0) -
      r^3 * (if triple X p then (1:ℝ) else 0) := by
  obtain ⟨m1,m2⟩ := inside.mp (mem_filter.mp v).1
  by_cases a : (p+2).Prime
  · have b := includes m1 a
    simp [twist,phase,a,triple,cardFactors_apply_prime a,atShift,b]
  by_cases b : passes X p
  · have h := ShiftParity.countLimit (n:=p+2) (k:=4) (by omega)
      ((by omega : p+2 ≤ 2*X+2).trans_lt b)
    have j := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
    have d : cardFactors (p+2) ≠ 1 := fun e => a (cardFactors_eq_one_iff_prime.mp e)
    rcases (by omega : cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3) with e|e
    · rw [even_vanish (k:=1) X r e]
      simp [triple,e,a]
    norm_num [twist,phase,atShift,b,a,triple,e,pow_succ,Complex.mul_im,Complex.mul_re]
  simp [twist,a,b,atShift,triple]

theorem turn_identity (X : ℕ) (r : ℝ) :
    signal X r = r * T X - r^3 * (D X:ℝ) := by
  have twins : (primes X).filter (fun p => (p+2).Prime) = (band X).filter Twins := by
    ext p
    simp [primes,Twins,and_assoc]
  rw [signal,Complex.im_sum,sum_congr rfl (fun p hp => local_turn r hp),
     sum_sub_distrib,←mul_sum,←mul_sum,sum_boole,sum_boole,twins]
  rfl

theorem triple_le (X : ℕ) : D X ≤ X := by
  have e : (band X).card = X := by rw [band,Nat.card_Ioc]; omega
  exact (card_filter_le _ _).trans ((card_filter_le _ _).trans e.le)

theorem sign_iff {X : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < signal X r ↔ r^2 * D X < (T X:ℝ) := by
  rw [turn_identity,show r^3 = r*r^2 by ring,mul_assoc r (r^2),←mul_sub]
  exact (mul_pos_iff_of_pos_left hr).trans sub_pos

/-- A radius chosen from X alone. This is an exact encoding of existence,
not an estimate for the sign. -/
def radius (X : ℕ) : ℝ := 1 / Real.sqrt ((X:ℝ)+1)

theorem exact_sign (X : ℕ) : 0 < signal X (radius X) ↔ 0 < T X := by
  have p : 0 < (X:ℝ)+1 := by positivity
  have hr : 0 < radius X := by unfold radius; positivity
  rw [sign_iff hr]
  have lo : 0 ≤ radius X^2 * D X := by positivity
  have hi : radius X^2 * D X < 1 := by
    rw [radius, div_pow, one_pow, Real.sq_sqrt p.le, one_div, inv_mul_lt_iff₀ p, mul_one]
    exact lt_of_le_of_lt (by exact_mod_cast triple_le X : (D X:ℝ) ≤ X) (by linarith)
  exact ⟨fun h => by exact_mod_cast lo.trans_lt h,
    fun h => hi.trans_le (by exact_mod_cast (show 1 ≤ T X from h))⟩

theorem count_pos (X : ℕ) :
    0 < T X ↔ ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime := by
  rw [T,card_pos]
  simp only [Finset.Nonempty,mem_filter,inside,Twins,and_assoc]

theorem turn_iff :
    PaperLib.Nat.TwinPrimeConjecture ↔ ∀ b : ℕ, ∃ X > b, 0 < signal X (radius X) := by
  rw [TwinSpecification.unbounded]
  simp only [exact_sign,count_pos]
  constructor
  · intro h b
    obtain ⟨p,hp,t⟩ := h (b+1)
    exact ⟨p-1,by omega,p,by omega,by omega,t⟩
  rintro h b
  obtain ⟨X,v,p,w,_,t⟩ := h b
  exact ⟨p,v.trans w,t⟩

#print axioms even_vanish
#print axioms turn_identity
#print axioms exact_sign
#print axioms turn_iff
end
end ShiftTest
