module
public import Strip.SurvivorObstruction
public import AnalyticNumberTheory.Sieve.GoldbachDensity
public import MathlibNt.SieveTheory.LinearSieve.FiniteWeights
public import MathlibNt.SieveTheory.Switching.SuzukiPrimeSums

@[expose] public section


/-! Exact main-term interface to the lower Rosser theorem of
[subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean/tree/9d4c3a4010d42aedd9e7231bf94386019cfffccc).
The integer level is one past the real power's floor because the upstream
cube and modulus tests are strict. The actual support is the positive
shift of the prime band, with no primality condition dropped. -/
namespace Strip.Survivor.Ordinary
open Finset Real Filter Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.MertensTheorem
open AnalyticNumberTheory.Sieve (goldbachNu goldbachNu_apply_prime goldbachNu_isMultiplicative
  goldbachNu_pos_of_prime goldbachNu_lt_one_of_prime sieveProductPrimeFactors)
noncomputable section

def power (X : ℕ) (α : ℝ) (_ : Finset ℕ) := (X:ℝ)^α
def height (X : ℕ) (α : ℝ) := ⌊(X:ℝ)^α⌋₊ + 1
def endpoint (X : ℕ) := (2*(X:ℝ)+2) ^ (3/11:ℝ)
def ratio (X : ℕ) (α : ℝ) := log (height X α) / log (endpoint X+1)

variable {X p : ℕ} {s : Finset ℕ} {α : ℝ}

theorem factor_prime (m : p ∈ small X) : p.Prime := (mem_filter.mp m).2.1

theorem all_factors (X : ℕ) : (modulus (small X)).primeFactors = small X :=
  Nat.primeFactors_prod (fun _ h => factor_prime h)

theorem squarefree (X : ℕ) : Squarefree (modulus (small X)) :=
  (arithmetic (fun _ h => factor_prime h)).1

def sieve (X : ℕ) : BoundingSieve where
  support := (primes X).image (· + 2)
  prodPrimes := modulus (small X)
  prodPrimes_squarefree := squarefree X
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (primes X).card
  nu := goldbachNu
  nu_mult := goldbachNu_isMultiplicative
  nu_pos_of_prime := fun _ h _ => goldbachNu_pos_of_prime h
  nu_lt_one_of_prime := by
    intro p pr dv
    have m := Nat.mem_primeFactors.mpr ⟨pr,dv,(squarefree X).ne_zero⟩
    rw [all_factors] at m
    exact goldbachNu_lt_one_of_prime pr (Barrier.lower3 m)

theorem active_primes (X : ℕ) : (sieve X).prodPrimes.primeFactors = small X :=
  all_factors X

theorem dimension :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ X : ℕ, HasDimensionOneLocalProductBound (sieve X) C := by
  obtain ⟨c,hc,h⟩ := exists_goldbach_inverse_interval_bound
  refine ⟨c+1,by linarith,?_⟩
  intro X a b p q
  rw [active_primes]
  let P := (small X).filter fun r : ℕ => a ≤ (r:ℝ) ∧ (r:ℝ) < b
  have sub : P ⊆ small X := filter_subset _ _
  have e := h P (fun _ m => ⟨factor_prime (sub m),Barrier.lower3 (sub m)⟩) a b p q
    (fun _ m => (mem_filter.mp m).2)
  refine le_trans (le_of_eq ?_) (e.trans ?_)
  · apply prod_congr rfl
    intro r mr
    change (1-goldbachNu r)⁻¹ = _
    rw [goldbachNu_apply_prime (factor_prime (sub mr))]
  · have l := Real.log_pos (by linarith : 1 < a)
    have k := Real.log_pos (by linarith : 1 < b)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) l.le)) (by positivity)

theorem small_eq (X : ℕ) : small X = Barrier.head (endpoint X) := by
  ext p
  have a : 1 ≤ 2*(X:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) X]
  have b : endpoint X ≤ 2*(X:ℝ)+2 := by
    simpa [endpoint] using Real.rpow_le_rpow_of_exponent_le a (by norm_num : (3:ℝ)/11 ≤ 1)
  have e : (p:ℝ) ≤ endpoint X ↔ p^11 ≤ (2*X+2)^3 := by
    rw [endpoint,←pow_le_pow_iff_left₀ (by positivity) (by positivity)
        (by decide : (11:ℕ) ≠ 0),←Real.rpow_mul_natCast (by positivity),
      show 3/11 * ((11:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_cast
  rw [small,mem_filter,mem_Icc,Barrier.head_iff (by unfold endpoint; positivity),e]
  exact ⟨fun h => ⟨h.1.1,h.2.2,h.2.1⟩,fun h =>
    ⟨⟨h.1,by exact_mod_cast (e.mpr h.2.1).trans b⟩,h.2.2,h.2.1⟩⟩

theorem V_eq (X : ℕ) : sieveProductPrimeFactors (sieve X) = Barrier.W (endpoint X) := by
  rw [sieveProductPrimeFactors,active_primes,Barrier.W,Barrier.V,←small_eq]
  apply prod_congr rfl
  intro p m
  change 1-goldbachNu p = _
  rw [goldbachNu_apply_prime (factor_prime m),one_div,Barrier.g]

theorem at_height (X d : ℕ) (α : ℝ) :
    d < height X α ↔ (d:ℝ) ≤ (X:ℝ)^α := by
  rw [height,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity)]

theorem no_cap (x : 1 ≤ X) (u : α ≤ 5/8) {d : ℕ} (h : (d:ℝ) ≤ (X:ℝ)^α) :
    d^8 ≤ (2*X+2)^5 := by
  have t : (1:ℝ) ≤ X := by exact_mod_cast x
  have l := h.trans (Real.rpow_le_rpow_of_exponent_le t u)
  have k := pow_le_pow_left₀ (Nat.cast_nonneg d) l 8
  rw [←Real.rpow_mul_natCast (by positivity),
    show 5/8 * ((8:ℕ):ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at k
  exact (show d^8 ≤ X^5 by exact_mod_cast k).trans (Nat.pow_le_pow_left (by omega) _)

theorem eligible (x : 1 ≤ X) (u : α ≤ 5/8) :
    valid X (power X α) s ↔ LowerRosserAdmissibleSet (height X α) s := by
  constructor
  · intro h p m e
    exact (at_height X _ α).mpr (h p m e).2
  · intro h p m e
    have k := (at_height X _ α).mp (h p m e)
    exact ⟨no_cap x u k,k⟩

theorem match_weight (x : 3^9 ≤ X) (l : 1/3 ≤ α) (u : α ≤ 5/8) (m : s ⊆ small X) :
    Barrier.coef X (power X α) s = lowerRosserSetWeight (height X α) s := by
  have e := eligible (s:=s) (by omega : 1 ≤ X) u
  have eq : s.prod id < height X α ∧ LowerRosserAdmissibleSet (height X α) s ↔
      valid X (power X α) s := by
    refine ⟨fun h => e.mpr h.2,fun h => ⟨?_,e.mp h⟩⟩
    apply (at_height _ _ _).mpr
    exact Barrier.support x l (D:=power X α) (fun _ => le_rfl)
      (mem_filter.mpr ⟨mem_powerset.mpr m,h⟩)
  rw [Barrier.coef,lowerRosserSetWeight,if_congr eq rfl rfl]
  rfl

theorem match_density (x : 3^9 ≤ X) (l : 1/3 ≤ α) (u : α ≤ 5/8) :
    (sieve X).mainSum (lowerRosserWeight (sieve X).prodPrimes (height X α)) =
      density X (power X α) := by
  rw [mainSum_lowerRosserWeight_eq_setDensitySum,active_primes,Barrier.signed_density]
  apply sum_congr rfl
  intro s m
  have sub := mem_powerset.mp m
  rw [match_weight x l u sub]
  congr 1
  apply prod_congr rfl
  intro p hp
  change goldbachNu p = _
  rw [goldbachNu_apply_prime (factor_prime (sub hp)),one_div,Barrier.g]

#print axioms match_density
#print axioms dimension
end
end Strip.Survivor.Ordinary
