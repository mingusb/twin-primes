import FactorTarget
import FactorRange
import WindowBarrier
import PopulationExchange

/-!
Use one band for all counts. Every test below is a conditional
implication. The three analytic estimates are explicit premises.
-/
namespace Calculator.Strategy
open ShiftTest Finset ArithmeticFunction
noncomputable section
open Classical

/-- Signed sum of the Liouville function on just the survivors. -/
def signed (X : ℕ) : ℝ :=
  ∑ p ∈ primes X, if passes X p then (-1:ℝ)^cardFactors (p+2) else 0

theorem signed_eq (X : ℕ) :
    signed X = (H X:ℝ) - 2*(D X:ℝ) - 2*(T X:ℝ) := by
  have localEq (p : ℕ) (hp : p ∈ primes X) :
      (if passes X p then (-1:ℝ)^cardFactors (p+2) else 0) =
      (if passes X p then (1:ℝ) else 0) -
      2*(if triple X p then (1:ℝ) else 0) -
      2*(if (p+2).Prime then (1:ℝ) else 0) := by
    obtain ⟨lo,hi⟩ := inside.mp (mem_filter.mp hp).1
    by_cases a : (p+2).Prime
    · have b := includes lo a
      norm_num [a,triple,cardFactors_apply_prime a,atShift,b]
    by_cases b : passes X p
    · have h := ShiftParity.countLimit (n:=p+2) (k:=4) (by omega)
        ((by omega : p+2 ≤ 2*X+2).trans_lt b)
      have o := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
      have d : cardFactors (p+2) ≠ 1 := fun e => a (cardFactors_eq_one_iff_prime.mp e)
      rcases (by omega : cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3) with e|e <;>
        norm_num [atShift,b,a,triple,e]
    norm_num [a,b,triple,atShift]
  have twins : (primes X).filter (fun p => (p+2).Prime) = (band X).filter Twins := by
    ext p
    simp [primes,Twins,and_assoc]
  rw [signed,sum_congr rfl localEq,sum_sub_distrib,sum_sub_distrib,
    ←mul_sum,←mul_sum,←sum_filter,←sum_filter,←sum_filter,twins]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- The same nonnegative counts drive all three objectives. -/
def farFloor (h d n f : ℝ) := (1-f)*(h-d)-n
def parityFloor (h d s : ℝ) := (1-s)*h/2-d
def momentFloor (h d w : ℝ) := (3*h-4*d-w)/12

structure Input (X : ℕ) (M h d n f s w : ℝ) : Prop where
  scale : 0 < M
  lower : h*M ≤ (H X : ℝ)
  triples : (D X : ℝ) ≤ d*M
  close : (nearCount X : ℝ) ≤ n*M
  far : (farCount X : ℝ) ≤ f*(pool X : ℝ)
  odd : signed X ≤ s*(H X : ℝ)
  weight : 27*ShiftTest.sum X ≤ w*M
  fhi : f ≤ 1
  shi : s ≤ 1

theorem joint {X : ℕ} {M h d n f s w : ℝ} (c : Input X M h d n f s w) :
    max (farFloor h d n f) (max (parityFloor h d s) (momentFloor h d w))*M ≤ (T X:ℝ) := by
  rw [max_mul_of_nonneg _ _ c.scale.le,max_mul_of_nonneg _ _ c.scale.le]
  have base : (pool X:ℝ)+(D X:ℝ) = H X := by
    exact_mod_cast (show pool X+D X = H X by rw [pool_eq];exact by_size X)
  have poolLow : (h-d)*M ≤ (pool X:ℝ) := by linarith only [base,c.lower,c.triples]
  have parts : (pool X:ℝ) = T X + (nearCount X:ℝ) + farCount X := by
    exact_mod_cast pool_eq X
  refine max_le ?_ (max_le ?_ ?_)
  · have scaled := mul_le_mul_of_nonneg_left poolLow (sub_nonneg.mpr c.fhi)
    unfold farFloor
    linarith only [scaled,parts,c.far,c.close]
  · have scaled := mul_le_mul_of_nonneg_left c.lower (sub_nonneg.mpr c.shi)
    unfold parityFloor
    linarith only [scaled,signed_eq X,c.odd,c.triples]
  · unfold momentFloor
    linarith only [ShiftTest.identity X,c.lower,c.triples,c.weight]

/-- Each certificate can use its own unbounded sequence. There is no
need to assume estimates on disjoint sequences hold simultaneously. -/
theorem sufficient (blocks : ∀ k : ℕ, ∃ X ≥ k, ∃ M h d n f s w : ℝ,
    Input X M h d n f s w ∧
    0 < max (farFloor h d n f) (max (parityFloor h d s) (momentFloor h d w))) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  intro k
  obtain ⟨X,hX,_,_,_,_,_,_,_,row,pos⟩ := blocks k
  have a : (0:ℝ) < T X := (mul_pos pos row.scale).trans_le (joint row)
  rw [← Nat.cast_zero (R:=ℝ), Nat.cast_lt, T, card_pos] at a
  obtain ⟨p,hp⟩ := a
  obtain ⟨mem,t⟩ := mem_filter.mp hp
  exact ⟨p,hX.trans_lt (inside.mp mem).1,t⟩

/-- A feasible abstract table without twins. This is a converse about
the information in these inequalities, not about the primes. -/
theorem zero_table {h d n f s w : ℝ} (hd : d ≤ h) (dp : 0 ≤ d) (fp : 0 ≤ f) (fq : f ≤ 1)
    (bad : max (farFloor h d n f) (max (parityFloor h d s) (momentFloor h d w)) ≤ 0) :
    ∃ D N F : ℝ, 0 ≤ D ∧ D ≤ d ∧ 0 ≤ N ∧ N ≤ n ∧ 0 ≤ F ∧
      F ≤ f*(h-D) ∧ h = N+F+D ∧ h-2*D ≤ s*h ∧ 3*h-4*D ≤ w := by
  rw [max_le_iff,max_le_iff,farFloor,parityFloor,momentFloor] at bad
  exact ⟨d,(1-f)*(h-d),f*(h-d),dp,le_rfl,
    mul_nonneg (sub_nonneg.mpr fq) (sub_nonneg.mpr hd),by linarith only [bad.1],
    mul_nonneg fp (sub_nonneg.mpr hd),le_rfl,by ring,
    by linarith only [bad.2.1],by linarith only [bad.2.2]⟩


/-- Eliminate the unknown survivor count once more. If the signed moment
is negative, nonnegativity of the two-factor count supplies another floor
on H. The extra inequalities matter for simultaneous stress tests. -/
def mixedFar (d n f w : ℝ) := ((1-f)*(-w-d)-n)/(1+8*(1-f))
def mixedSign (d s w : ℝ) := (-(1-s)*w-2*d)/(2+8*(1-s))
def mixedWeight (d w : ℝ) := (-w-d)/9

theorem mixed {X : ℕ} {M h d n f s w : ℝ} (c : Input X M h d n f s w) :
    max (mixedFar d n f w) (max (mixedSign d s w) (mixedWeight d w))*M ≤ (T X:ℝ) := by
  have hf := sub_nonneg.mpr c.fhi
  have hs := sub_nonneg.mpr c.shi
  have nonneg : (D X:ℝ) + T X ≤ H X := by
    exact_mod_cast (show D X + T X ≤ H X by have := exact_partition X; omega)
  have shifted : -w*M-8*T X ≤ (H X:ℝ) := by
    linarith only [nonneg,ShiftTest.identity X,c.weight]
  have base : (pool X:ℝ)+(D X:ℝ) = H X := by
    exact_mod_cast (show pool X+D X = H X by rw [pool_eq];exact by_size X)
  have parts : (pool X:ℝ) = T X + (nearCount X:ℝ) + farCount X := by
    exact_mod_cast pool_eq X
  have poolLow : -w*M-8*T X-d*M ≤ (pool X:ℝ) := by
    linarith only [base,shifted,c.triples]
  rw [max_mul_of_nonneg _ _ c.scale.le,max_mul_of_nonneg _ _ c.scale.le]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [mixedFar,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left poolLow hf,parts,c.far,c.close]
  · rw [mixedSign,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left shifted hs,signed_eq X,c.odd,c.triples]
  · unfold mixedWeight
    linarith only [ShiftTest.identity X,shifted,c.triples,c.weight]

open PrimeWindows.Benchmark Filter

theorem band_ceiling {a ε : ℝ} (top : CountLimit a) (nn : 0 ≤ a) (p : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (T X : ℝ) ≤ (2*a+ε)*forecast X := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (top _ (half_pos p))
  filter_upwards [eventually_ge_atTop b,eventually_gt_atTop 1] with X hx xp
  have included : (band X).filter Twins ⊆ FactorRange.twins (2*X) := by
    intro p hp
    obtain ⟨i,t⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := inside.mp i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,r⟩,t⟩
  have le : (T X:ℝ) ≤ primeCount (2*X) := by
    unfold T primeCount
    exact_mod_cast card_le_card included
  have ratio : forecast (2*X) ≤ 2*forecast X := by
    have hh := rate_drops xp (show X ≤ 2*X by omega)
    push_cast at hh
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < X by exact_mod_cast show 0 < X by omega)
    linarith only [hh]
  apply le_trans (le.trans (hb _ (by omega)))
  linarith only [mul_le_mul_of_nonneg_left ratio (show 0 ≤ a+ε/2 by positivity)]

#print axioms mixed
#print axioms band_ceiling
#print axioms signed_eq
#print axioms joint
#print axioms sufficient
#print axioms zero_table
end
end Calculator.Strategy
