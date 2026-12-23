import CofactorCount
import QuadCover
import DriftCenter

/-! For fixed j, write p+2 = 3^j q m. In each family q is fixed.
Roughness forces 1 ≤ Ω(m) ≤ 4, and separates all the families
indexed by a fixed finite set of distinct primes once X is large. -/
namespace GapTwo.Miss
open Strip Strip.Triple GapTwo.Left GapTwo.Cof Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def part (j q : ℕ) := 3^j*q
def family (X j q : ℕ) := Cof.rows (part j q) X
def band (X j : ℕ) := (primes X).filter fun p =>
  j+2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ j+5

variable {X j q r p : ℕ}

theorem pos (j : ℕ) (a : q.Prime) : 0 < part j q :=
  Nat.mul_pos (by positivity) a.pos

theorem quotient {m : ℕ} (u : 2 ≤ m) (v : m ≤ Y X)
    (l : (Y X:ℝ)^(0.218:ℝ) < m.minFac) : 1 ≤ cardFactors m ∧ cardFactors m ≤ 4 := by
  have y := yp X
  have t := (Real.rpow_le_rpow_of_exponent_le y.le
    (by norm_num : (1:ℝ)/5 ≤ 0.218)).trans_lt l
  have a := pow_lt_pow_left₀ t (by positivity) (by norm_num : (5:ℕ)≠0)
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/5*((5:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at a
  have h : Y X < m.minFac^5 := by exact_mod_cast a
  exact ⟨cardFactors_pos_iff_one_lt.mpr u,Nat.le_of_lt_succ
    (Joint.countLimit u (v.trans_lt h))⟩

theorem inside (j : ℕ) (a : q.Prime) :
    ∀ᶠ X : ℕ in atTop, family X j q ⊆ band X j := by
  filter_upwards [Quad.big_min,eventually_ge_atTop (2 * part j q)] with X b t
  intro p m
  obtain ⟨i,d,z⟩ := mem_filter.mp m
  obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp i).1
  have v := long (pos j a) t l
  have w : (p+2) / part j q ≤ Y X := (Nat.div_le_self _ _).trans (by unfold Y;omega)
  obtain ⟨g,k⟩ := quotient v w (b _ z)
  apply mem_filter.mpr
  refine ⟨i,?_⟩
  have e : cardFactors (p+2) = j + 1 + cardFactors ((p+2) / part j q) := by
    have o := cardFactors_mul (pos j a).ne' (show (p+2)/part j q ≠ 0 by omega)
    rw [Nat.mul_div_cancel' d] at o
    rw [o]
    congr 1
    rw [part,cardFactors_mul (by positivity) a.ne_zero,cardFactors_apply_prime a,
      cardFactors_apply_prime_pow (by decide : Nat.Prime 3)]
  omega

theorem separate (j n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q r : ℕ, q.Prime → r.Prime → q ≤ n →
      q ≠ r → Disjoint (family X j q) (family X j r) := by
  filter_upwards [Quad.big_min,((tendsto_power
    (by norm_num : (0:ℝ)<0.218)).comp y_top).eventually (eventually_ge_atTop (n:ℝ))]
      with X b v
  intro q r a d l h
  rw [disjoint_left]
  intro p m w
  obtain ⟨_,s,_⟩ := mem_filter.mp m
  obtain ⟨_,u,k⟩ := mem_filter.mp w
  let z := (p+2)/part j r
  have e : 3^j * (r * z) = p+2 := by
    rw [←mul_assoc]
    exact Nat.mul_div_cancel' u
  have f : q ∣ r * z := by
    rw [←Nat.mul_dvd_mul_iff_left (by positivity : 0 < (3:ℕ)^j),e]
    exact s
  have y : q ∣ z := (a.dvd_mul.mp f).resolve_left (fun i => h ((Nat.prime_dvd_prime_iff_eq
    a d).mp i))
  have t : z.minFac ≤ q := Nat.minFac_le_of_dvd a.two_le y
  exact (b _ k).not_ge ((Nat.cast_le.mpr (t.trans l)).trans v)

#print axioms inside
#print axioms separate
end
end GapTwo.Miss
