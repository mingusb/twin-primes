module
public import Strip.SurvivorFactor
public import MathlibNt.SieveTheory.LiLiuGoldbachOrdinaryLowerDensity

@[expose] public section


/-! The complete ordinary lower-sieve main term for the actual shift.
The upstream theorem of goldbach-lean supplies the power-saving error
in the Jurkat–Richert approximation to the lower Rosser density. It
does not control progression remainders above the square root. -/
namespace Strip.Survivor.Ordinary
open Finset Real Filter Classical
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

variable {α θ ε : ℝ}

theorem rosser (a : 6/11 < α) (b : α ≤ 5/8) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop,
      Barrier.W (endpoint X) * (jr1965f (ratio X α)-correction X α B) ≤
        density X (power X α) := by
  obtain ⟨C,c,k⟩ := dimension
  obtain ⟨A,_,h⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  refine ⟨A * exp (√C),?_⟩
  have p : 0 < α := by linarith
  have u := ratio_limit p
  have m := height_log p
  filter_upwards [eventually_ge_atTop (3^9),(height_limit p).eventually (eventually_ge_atTop 2),
    u.eventually (lt_mem_nhds (by linarith : 2 < α/(3/11))),
    u.eventually (gt_mem_nhds (by linarith : α/(3/11) < 4)),
    m.eventually (eventually_ge_atTop ((4:ℝ)^13)),
    m.eventually (eventually_ge_atTop (exp 1))] with X x d l r g j
  have z : 0 < endpoint X := by unfold endpoint; positivity
  have pr (q : ℕ) (mq : q ∈ (sieve X).prodPrimes.primeFactors) : (q:ℝ) < endpoint X+1 := by
    rw [active_primes,small_eq,Barrier.head_iff z.le] at mq
    linarith [mq.2.1]
  have t := h (sieve X) C c (k X) (height X α) (endpoint X+1) d
    (by linarith) pr l.le ((pow_le_pow_left₀ (by linarith) r.le 13).trans g) j
  rw [match_density x (by linarith) b,V_eq] at t
  exact t

theorem main (a : 6/11 < α) (b : α ≤ 5/8) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (coefficient α-ε)*forecast X ≤
      density X (power X α) * (primes X).card := by
  obtain ⟨B,r⟩ := rosser a b
  have g : 2*c₂*(coefficient α-ε) < 2*c₂*coefficient α :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos (by norm_num) positive_c₂)
  filter_upwards [r,(main_limit a b B).eventually (lt_mem_nhds g),
    eventually_gt_atTop 1] with X t m x
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h := mul_le_mul_of_nonneg_right m.le (by positivity : 0 ≤ (X:ℝ)/(log X)^2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _))
  unfold forecast
  convert h using 1 <;> field_simp



#print axioms rosser
#print axioms main
end
end Strip.Survivor.Ordinary
