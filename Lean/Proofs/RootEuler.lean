module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import RootLog

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


open Real

def mass (P : Finset ℕ) := ∑ t ∈ P.powerset, (1:ℝ)/num t
def weighted (P : Finset ℕ) := ∑ t ∈ P.powerset, log (num t)/num t

theorem expand (P : Finset ℕ) : (∏ p ∈ P, (1+(1:ℝ)/p)) = mass P := by
  rw [prod_one_add]
  simp [mass,num,one_div,prod_inv_distrib]

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P :=
  sum_nonneg fun t _ => by positivity

theorem logmoment (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) :
    weighted P ≤ mass P * ∑ p ∈ P, log p/(p:ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp [weighted,num]
  | @insert p P hp ih =>
    have pri := pr p (mem_insert_self ..)
    have pp : (0:ℝ) < p := by exact_mod_cast pri.pos
    have lp : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast pri.pos)
    have upr := fun i (u : i ∈ P) => pr i (mem_insert_of_mem u)
    have r : weighted (insert p P) = weighted P +
        log p/(p:ℝ)*mass P + 1/(p:ℝ)*weighted P := by
      rw [add_assoc]
      unfold weighted mass
      rw [sum_powerset_insert hp,mul_sum,mul_sum]
      congr 1
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      have t0 : p ∉ t := fun z => hp ((mem_powerset.mp ht) z)
      have tp : (0:ℝ) < num t := Nat.cast_pos.mpr
        (prod_pos fun i z => (upr i (mem_powerset.mp ht z)).pos)
      rw [show num (insert p t)=p*num t from prod_insert t0,Nat.cast_mul,
        Real.log_mul pp.ne' tp.ne']
      ring
    rw [r,← expand (insert p P),prod_insert hp,expand,sum_insert hp]
    have i := ih upr
    have z := mul_le_mul_of_nonneg_left i (show 0 ≤ (1:ℝ)/p by positivity)
    have a := mul_nonneg (mul_nonneg (div_nonneg lp pp.le) (mass_nonneg P))
      (show 0 ≤ (1:ℝ)/p by positivity)
    linarith only [i,z,a]

theorem short {x : ℕ} (xh : 1 ≤ x) :
    (∑ t ∈ x.primesLE.powerset with num t ≤ x^4, (1:ℝ)/num t) ≤ 1+4*log x := by
  let P := x.primesLE.powerset.filter (fun t => num t ≤ x^4)
  have p (t : Finset ℕ) (ht : t ∈ P) : ∀ q ∈ t, Nat.Prime q :=
    fun q h => (Nat.mem_primesLE.mp (mem_powerset.mp (mem_filter.mp ht).1 h)).2
  have inj : Set.InjOn num P := by
    intro s hs t ht eq
    have e := congrArg Nat.primeFactors eq
    unfold num at e
    rwa [Nat.primeFactors_prod (p s hs),Nat.primeFactors_prod (p t ht)] at e
  have sub : P.image num ⊆ Icc 1 (x^4) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨prod_pos fun q h => (p t ht q h).pos,(mem_filter.mp ht).2⟩
  have j := harmonic_rough (m:=x^4) (by exact Nat.one_le_pow 4 x xh)
  rw [Nat.cast_pow,Real.log_pow] at j
  norm_num at j
  refine le_trans ?_ j
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (1:ℝ)/n)
    sub (fun _ _ _ => by positivity)
  rw [sum_image inj] at a
  simpa only [one_div] using a

theorem elementary {x : ℕ} (hx : 1 < x) :
    (∏ p ∈ x.primesLE, (1+(1:ℝ)/p)) ≤ 2+8*log x := by
  have xp : 0 < log x := Real.log_pos (by exact_mod_cast hx)
  have z := (logmoment x.primesLE (fun _ i => (Nat.mem_primesLE.mp i).2)).trans
    (mul_le_mul_of_nonneg_left (logweight (x:=x) (by omega)) (mass_nonneg _))
  let t := fun s => (1:ℝ)/num s
  have b : 4*log x * mass x.primesLE - weighted x.primesLE ≤
      4*log x*(∑ s ∈ x.primesLE.powerset with num s ≤ x^4, t s) := by
    unfold weighted mass
    rw [sum_filter,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro s hs
    have hn : (0:ℝ)<num s := Nat.cast_pos.mpr
      (prod_pos fun p h => (Nat.mem_primesLE.mp (mem_powerset.mp hs h)).2.pos)
    split
    · simp only [t]
      exact sub_le_self _ (div_nonneg (Real.log_nonneg (by exact_mod_cast
        (show 1 ≤ num s from Nat.cast_pos.mp hn))) hn.le)
    · rename_i h
      have g := Real.log_le_log (show 0<(x:ℝ)^4 by positivity)
        (show (x:ℝ)^4 ≤ num s by exact_mod_cast (le_of_not_ge h))
      rw [Real.log_pow] at g
      norm_num at g
      rw [mul_zero,sub_nonpos,mul_one_div]
      exact div_le_div_of_nonneg_right g hn.le
  rw [expand]
  have a := b.trans (mul_le_mul_of_nonneg_left (short hx.le) (by positivity))
  apply le_of_mul_le_mul_left _ xp
  linarith only [a,z]
#print axioms elementary

end
end PrimeWindows.Gap.RootBasis
