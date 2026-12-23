module
public import ShiftIdentity

@[expose] public section


/-! Split an integer into its unique smooth and rough parts, and restrict
Dirichlet convolution by a predicate on each prime factor. A general
predicate also permits splitting into any two disjoint prime alphabets. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section
open scoped ArithmeticFunction.zeta

def onlyPrimes (P : ℕ → Prop) (n : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ n → P p

variable {P : ℕ → Prop} {a b c d : ℕ}

theorem only_one (P : ℕ → Prop) : onlyPrimes P 1 :=
  fun _ hp dv => (hp.not_dvd_one dv).elim

theorem only_mul : onlyPrimes P (a*b) ↔ onlyPrimes P a ∧ onlyPrimes P b := by
  refine ⟨fun h => ⟨fun p hp dv => h p hp (dvd_mul_of_dvd_left dv b),
    fun p hp dv => h p hp (dvd_mul_of_dvd_right dv a)⟩,?_⟩
  rintro ⟨l,r⟩ p hp hd
  exact (hp.dvd_mul.mp hd).elim (l p hp) (r p hp)

theorem only_prime (ha : Nat.Prime a) (hp : P a) : onlyPrimes P a := by
  intro p h d
  rwa [((Nat.prime_dvd_prime_iff_eq h ha).mp d)]

theorem separate (P : ℕ → Prop) (n : ℕ) (h : n ≠ 0) :
    ∃ a b, a*b = n ∧ onlyPrimes P a ∧ onlyPrimes (fun i => ¬P i) b := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ho : n = 1
    · exact ⟨1,1,by simp [ho],only_one _,only_one _⟩
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd ho
    obtain ⟨a,b,e,l,r⟩ := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero h) hp.one_lt)
      (by exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hpn) hp.pos).ne')
    have f : p*(a*b) = n := by rw [e,Nat.mul_div_cancel' hpn]
    by_cases u : P p
    · exact ⟨p*a,b,by rw [mul_assoc,f],only_mul.mpr ⟨only_prime hp u,l⟩,r⟩
    · exact ⟨a,p*b,by rw [mul_left_comm,f],l,
        only_mul.mpr ⟨only_prime (P:=fun k => ¬P k) hp u,r⟩⟩

theorem only_disjoint (l : onlyPrimes P a) (r : onlyPrimes (fun i => ¬P i) b) :
    a.Coprime b := Nat.coprime_of_dvd fun p h i j => r p h j (l p h i)

theorem unique_parts (l : onlyPrimes P a) (r : onlyPrimes (fun i => ¬P i) b)
    (u : onlyPrimes P c) (v : onlyPrimes (fun i => ¬P i) d)
    (eq : a*b = c*d) : a = c ∧ b = d := by
  have i : a ∣ c*d := eq ▸ dvd_mul_right a b
  have j : c ∣ a*b := eq.symm ▸ dvd_mul_right c d
  have k : b ∣ c*d := eq ▸ dvd_mul_left b a
  have m : d ∣ a*b := eq.symm ▸ dvd_mul_left d c
  exact ⟨Nat.dvd_antisymm ((only_disjoint l v).dvd_of_dvd_mul_right i)
      ((only_disjoint u r).dvd_of_dvd_mul_right j),
    Nat.dvd_antisymm ((only_disjoint u r).symm.dvd_of_dvd_mul_left k)
      ((only_disjoint l v).symm.dvd_of_dvd_mul_left m)⟩

open Classical in
def keep (P : ℕ → Prop) (f : AF) : AF :=
  ⟨fun x => if onlyPrimes P x then f x else 0,by simp⟩

open Classical in
theorem keep_apply (P : ℕ → Prop) (f : AF) (n : ℕ) :
    keep P f n = if onlyPrimes P n then f n else 0 := rfl

theorem keep_one : keep P 1 = 1 := by
  ext n
  by_cases h : n = 1
  · simp [h,keep_apply,only_one]
  · simp [keep_apply,ArithmeticFunction.one_apply_ne h]

theorem keep_mul (P : ℕ → Prop) (f g : AF) :
    keep P (f*g) = keep P f * keep P g := by
  classical
  ext n
  rw [keep_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  split_ifs with hn
  · refine sum_congr rfl fun z hz => ?_
    rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1,only_mul] at hn
    simp [keep_apply,hn.1,hn.2]
  · symm
    refine sum_eq_zero fun z hz => ?_
    rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1,only_mul] at hn
    by_cases i : onlyPrimes P z.1
    · have v : ¬onlyPrimes P z.2 := fun j => hn ⟨i,j⟩
      simp [keep_apply,v]
    · simp [keep_apply,i]

#print axioms separate
#print axioms unique_parts
#print axioms keep_mul


end
end PrimeWindows.FixedShift
