module
public import MarkedLocal
public import MovingError

@[expose] public section


namespace GapTwo.Ford
open Strip Strip.Survivor Filter Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve
noncomputable section

variable {P S : Finset ℕ} {X D : ℕ}

theorem major (h : Tail.Good P) (l : S ⊆ P) (d : 1 < D) (u : ∀ q ∈ P, q < D)
    (w : upperRosserSetDensitySum (Thin.unit 0) D (P \ S) ≤ Thin.C * Thin.density (P \ S) 0) :
    ((cell P S X).card:ℝ) ≤
      Thin.C * Barrier.V P * (primes X).card * cost S + err X D P S := by
  rw [cell,←sum_boole]
  refine (sum_le_sum (fun p _ => point h l d u (by omega : 0 < p+2))).trans ?_
  rw [sum_comm]
  let G := ∏ q ∈ S, Barrier.g q
  have t : 0 ≤ G := prod_nonneg (fun _ m => (Barrier.g_pos (h _ (l m)).1).1)
  have a := mul_le_mul_of_nonneg_right w (mul_nonneg t (Nat.cast_nonneg (α:=ℝ) (primes X).card))
  have e : Thin.C * Thin.density (P \ S) 0 * (G * (primes X).card) =
      Thin.C * Barrier.V P * (primes X).card * cost S := by
    rw [←mul_assoc,mul_assoc Thin.C,show G = _ from rfl,algebra h l]
    ring
  rw [e] at a
  refine le_trans (le_of_eq ?_) (add_le_add a le_rfl)
  rw [upperRosserSetDensitySum,sum_mul,err,←sum_add_distrib]
  apply sum_congr rfl
  intro s i
  have g := center h l (mem_powerset.mp i)
  rw [←Finset.mul_sum,remainder,classSize,mean,g]
  simp only [Thin.coeff,sub_zero,one_pow,mul_one]
  unfold G
  ring

theorem bound_err (x : 1 ≤ X) (h : Tail.Good P) (l : S ⊆ P)
    (c : (modulus S:ℝ) ≤ (X:ℝ)^(0.00002:ℝ))
    (e : ∀ s : Finset ℕ, modulus s < D → (modulus s:ℝ) ≤ (X:ℝ)^(0.4999:ℝ)) :
    err X D P S ≤ ∑ d ∈ Moving.divisors (modulus S) X, |remainder X d| := by
  let A := (P \ S).powerset.filter fun s => modulus s < D
  let f := fun s => modulus (S ∪ s)
  have prod (s : Finset ℕ) (t : s ∈ A) : f s = modulus S * modulus s :=
    prod_union (sep (mem_powerset.mp (mem_filter.mp t).1))
  have ps := Tail.positive (h.sub l)
  have hs := h.sub (show P \ S ⊆ P from sdiff_subset)
  have i : Set.InjOn f ↑A := by
    intro s a t b k
    rw [prod s a,prod t b] at k
    exact Tail.distinct hs (mem_filter.mp a).1 (mem_filter.mp b).1 (Nat.eq_of_mul_eq_mul_left ps k)
  have inc : A.image f ⊆ Moving.divisors (modulus S) X := by
    intro d m
    obtain ⟨s,w,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_filter.mp w
    have u := hs.sub (mem_powerset.mp a)
    have j : (f s:ℝ) ≤ (X:ℝ)^(0.499999:ℝ) := by
      rw [prod s w,Nat.cast_mul]
      refine (mul_le_mul c (e s b) (by positivity) (by positivity)).trans ?_
      rw [←Real.rpow_add (by exact_mod_cast (show 0 < X by omega) : 0 < (X:ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr x) (by norm_num)
    have y : f s ≤ X := Nat.cast_le.mp (j.trans (Real.rpow_le_self_of_one_le
      (Nat.one_le_cast.mpr x) (by norm_num)))
    rw [prod s w] at j y ⊢
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ps (Tail.positive u),y⟩,
      (Tail.odd_number (h.sub l)).mul (Tail.odd_number u),j⟩,dvd_mul_right _ _⟩
  have v : (∑ d ∈ A.image f, |remainder X d|) ≤
      ∑ d ∈ Moving.divisors (modulus S) X, |remainder X d| :=
    sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => abs_nonneg _)
  rw [sum_image i] at v
  refine le_trans ?_ v
  rw [show A = _ from rfl, sum_filter]
  apply sum_le_sum
  intro s _
  split
  next _ =>
    have q : |upperRosserSetWeight D s| ≤ 1 := by unfold upperRosserSetWeight;split_ifs <;> norm_num
    refine (le_abs_self _).trans ?_
    rw [abs_mul,Thin.coeff,sub_zero,one_pow,mul_one]
    exact mul_le_of_le_one_left (abs_nonneg _) q
  next v =>
    have q : ¬(∏ i ∈ s, i) < D := v
    simp [Thin.coeff,upperRosserSetWeight,q]

#print axioms major
#print axioms bound_err
end
end GapTwo.Ford
