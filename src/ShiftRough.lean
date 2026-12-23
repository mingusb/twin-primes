import ShiftMask

/-! The two exact convolution identities used for the Siegel-Walfisz
condition in the medium case and the inclusion-exclusion step in the
three large cases. Select small primes with P p := p ≤ z. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section
open scoped ArithmeticFunction.zeta

local notation "mob" => (ArithmeticFunction.moebius : AF)

theorem split_ones (P : ℕ → Prop) :
    keep P ζ * keep (fun i => ¬P i) ζ = (ζ : AF) := by
  classical
  ext n
  by_cases hn : n = 0
  · rw [hn]
    exact (ArithmeticFunction.map_zero).trans ArithmeticFunction.map_zero.symm
  obtain ⟨a,b,e,l,r⟩ := separate P n hn
  have ab : a*b ≠ 0 := e ▸ hn
  rw [ArithmeticFunction.mul_apply,sum_eq_single_of_mem (a,b)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨e,hn⟩)]
  · simp [keep_apply,l,r,ArithmeticFunction.zeta_apply_ne (left_ne_zero_of_mul ab),
      ArithmeticFunction.zeta_apply_ne (right_ne_zero_of_mul ab),ArithmeticFunction.zeta_apply_ne hn]
  · rintro ⟨c,d⟩ hz ne
    by_cases u : onlyPrimes P c
    · by_cases v : onlyPrimes (fun i => ¬P i) d
      · obtain ⟨rfl,rfl⟩ := unique_parts l r u v
          (e.trans (Nat.mem_divisorsAntidiagonal.mp hz).1.symm)
        exact (ne rfl).elim
      · simp [keep_apply,v]
    · simp [keep_apply,u]

theorem inverse_keep (P : ℕ → Prop) : keep P mob * keep P ζ = 1 := by
  rw [← keep_mul,ArithmeticFunction.coe_moebius_mul_coe_zeta,keep_one]

theorem rough_one (P : ℕ → Prop) :
    keep (fun i => ¬P i) ζ = keep P mob * (ζ : AF) := by
  have a := congrArg (fun f : AF => keep P mob * f) (split_ones P)
  rwa [← mul_assoc,inverse_keep,one_mul] at a

theorem rough_mob (P : ℕ → Prop) :
    keep (fun i => ¬P i) mob = keep P ζ * mob := by
  let Q i := ¬P i
  calc
    keep Q mob = keep Q mob * (ζ : AF) * mob := by
      rw [mul_assoc,ArithmeticFunction.coe_zeta_mul_coe_moebius,mul_one]
    _ = keep Q mob * (keep P ζ * keep Q ζ) * mob := by rw [show keep P ζ * keep Q ζ =
        (ζ : AF) from split_ones P]
    _ = _ := by rw [mul_left_comm,inverse_keep,mul_one]

theorem rough_sum (P : ℕ → Prop) {n : ℕ} (hn : n ≠ 0) :
    letI := Classical.propDecidable
    (if onlyPrimes (fun i => ¬P i) n then (1:ℝ) else 0) =
      ∑ i ∈ n.divisors, if onlyPrimes P i then mob i else 0 := by
  classical
  have a := congrArg (fun f : AF => f n) (rough_one P)
  rw [ArithmeticFunction.coe_mul_zeta_apply] at a
  simpa [keep_apply,ArithmeticFunction.zeta_apply_ne hn] using a

#print axioms rough_one
#print axioms rough_mob
#print axioms rough_sum


end
end PrimeWindows.FixedShift
