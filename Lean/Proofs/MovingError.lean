module
public import MovingPanel

@[expose] public section


/-! Sum the sieve remainders only after collecting equal moduli.
A modulus d can be charged at most (# prime divisors of d)^k times. -/
namespace GapTwo.Moving
open Strip Strip.Survivor Finset Filter Real Classical GapTwo.Left
noncomputable section

def divisors (Q X : ℕ) := (low X 0.499999).filter fun d => Q ∣ d

theorem local_error : ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 0 < Q → Odd Q →
    (Q:ℝ) ≤ (X:ℝ)^(0.00002:ℝ) →
      |Cof.noise Q X| ≤ ∑ d ∈ divisors Q X, |remainder X d| := by
  filter_upwards [below_level (r:=0.801) (a:=0.624) (θ:=0.4999)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop 1] with X u x
  intro Q h o v
  let P := sets (Quad.cut X) (Cof.D X)
  let f := fun s => Q * modulus s
  have i : Set.InjOn f ↑P := by
    intro s a t b k
    exact Survivor.unique _ _ a b (Nat.eq_of_mul_eq_mul_left h k)
  have incl : P.image f ⊆ divisors Q X := by
    intro d m
    obtain ⟨s,w,rfl⟩ := mem_image.mp m
    have t := u (mem_image.mpr ⟨s,w,rfl⟩)
    obtain ⟨a,b,c⟩ := mem_filter.mp t
    have j : (f s:ℝ) ≤ (X:ℝ)^(0.499999:ℝ) := by
      rw [show f s = Q * modulus s by rfl,Nat.cast_mul]
      refine (mul_le_mul v c (by positivity) (by positivity)).trans ?_
      rw [←Real.rpow_add (by exact_mod_cast (show 0 < X by omega) : 0 < (X:ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr x) (by norm_num)
    have l : f s ≤ X := Nat.cast_le.mp (j.trans (Real.rpow_le_self_of_one_le
      (Nat.one_le_cast.mpr x) (by norm_num)))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h (mem_Icc.mp a).1,l⟩,
      o.mul b,j⟩,dvd_mul_right _ _⟩
  have z : (∑ d ∈ P.image f, |remainder X d|) ≤ ∑ d ∈ divisors Q X, |remainder X d| :=
    sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => abs_nonneg _)
  rw [sum_image i] at z
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ z)
  apply sum_le_sum
  intro s _
  unfold f
  rw [abs_mul,sign]
  split <;> simp

theorem tally (k X : ℕ) :
    (∑ v ∈ choices k X, ∑ d ∈ divisors (joint v) X, |remainder X d|) ≤
    (log X / log 2)^k * smallError X 0.499999 := by
  simp only [divisors, sum_filter]
  rw [sum_comm,smallError,Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨l,h⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have b : (((choices k X).filter fun v => joint v ∣ d).card:ℝ) ≤ (log X / log 2)^k :=
    (Nat.cast_le.mpr (multiplicity (good k X) k (by omega : d ≠ 0))).trans (by
      rw [Nat.cast_pow];exact pow_le_pow_left₀ (by positivity) (bits l h) k)
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

theorem pay (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (∑ v ∈ choices k X, |Cof.noise (joint v) X|) ≤ forecast X := by
  have a := Real.log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [local_error,short k,distribution (θ:=0.499999) (by norm_num) (by norm_num)
    k (show 0 < (log 2)^k by positivity)] with X r b g
  refine (sum_le_sum (s:=choices k X) (fun v h =>
    r (joint v) (product (good k X) h).1 (product (good k X) h).2.1 (b v h).1)).trans
      ((tally k X).trans ?_)
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (forecast X)]
  exact g

#print axioms local_error
#print axioms tally
#print axioms pay
end
end GapTwo.Moving
