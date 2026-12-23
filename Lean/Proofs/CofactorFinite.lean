module
public import CofactorMain

@[expose] public section


/-! Apply the lower weights to the quotient itself. Multiplication by
Q sends each supporting modulus to a distinct modulus in the original
prime interval, even if Q and the modulus are not coprime. -/
namespace GapTwo.Cof
open Strip Strip.Survivor Finset Real Filter Classical GapTwo.Left
noncomputable section

def rows (Q X : ℕ) :=
  (primes X).filter (fun p => Q ∣ p+2 ∧ pass (Quad.cut X) ((p+2)/Q))

variable {X p Q : ℕ}

theorem long (h : 0 < Q) (l : 2*Q ≤ X) (k : X < p) : 2 ≤ (p+2)/Q :=
  (Nat.le_div_iff_mul_le h).mpr (by omega)

theorem raw (h : 0 < Q) (x : 2*Q ≤ X) :
    (∑ s ∈ sets (Quad.cut X) (D X), sign s * classSize X (Q * modulus s)) ≤
      ((rows Q X).card:ℝ) := by
  simp only [classSize,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,rows,←sum_boole]
  apply sum_le_sum
  intro p hp
  obtain ⟨b,pr⟩ := mem_filter.mp hp
  have a := (mem_Ioc.mp b).1
  by_cases g : Q ∣ p+2
  · have l := long h x a
    have e := Nat.mul_div_cancel' g
    have v (s : Finset ℕ) : Q * modulus s ∣ p+2 ↔ modulus s ∣ (p+2)/Q := by
      conv_rhs => rw [←Nat.mul_dvd_mul_iff_left h,e]
    have o : Odd ((p+2)/Q) := by
      apply Nat.not_even_iff_odd.mp
      intro z
      have t := z.mul_left Q
      rw [e] at t
      exact Nat.not_even_iff_odd.mpr ((pr.odd_of_ne_two (by omega)).add_even (by decide)) t
    have j : Odd ((p+2)/Q-2) := by
      obtain ⟨i,t⟩ := o
      exact ⟨i-1,by omega⟩
    have w := row' (t:=Quad.cut X) (D:=D X) j
    rw [Survivor.active,keep,Nat.sub_add_cancel l] at w
    simp only [v,g,true_and,←sum_filter]
    exact w
  have z (s : Finset ℕ) : ¬Q * modulus s ∣ p+2 :=
    fun m => g ((dvd_mul_right _ _).trans m)
  simp [z,g]

def noise (Q X : ℕ) :=
  ∑ s ∈ sets (Quad.cut X) (D X), sign s * remainder X (Q * modulus s)

theorem normalized (h : 0 < Q) (x : 2*Q ≤ X) :
    density Q (Quad.cut X) (D X) * (primes X).card / Q.totient + noise Q X ≤
      ((rows Q X).card:ℝ) := by
  apply le_trans (le_of_eq ?_) (raw h x)
  rw [expected,noise,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [←mul_add,remainder,add_sub_cancel]

#print axioms normalized
end
end GapTwo.Cof
