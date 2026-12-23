module
public import ThinError

@[expose] public section


namespace GapTwo.Thin
open Strip Strip.Survivor Filter Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve
noncomputable section

variable {r z : ℝ} {X : ℕ}

theorem billAt (x : 1 ≤ X) (z0 : 0 ≤ z) (u : z^2 ≤ (X:ℝ)^(0.4999:ℝ))
    (a : 0 ≤ r) (b : r ≤ 1) :
    (∑ s ∈ (Barrier.head z).powerset, coeff (level z) r s * remainder X (modulus s)) ≤
      smallError X (0.4999) := by
  let P := Barrier.head z
  let A := P.powerset.filter fun s => modulus s < level z
  have h := good z0
  have i : A.image modulus ⊆ low X (0.4999) := by
    intro d m
    obtain ⟨s,j,rfl⟩ := mem_image.mp m
    obtain ⟨y,k⟩ := mem_filter.mp j
    have p := h.sub (mem_powerset.mp y)
    have v : (modulus s:ℝ) ≤ (X:ℝ)^(0.4999:ℝ) :=
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ k)).trans (Nat.floor_le (sq_nonneg z))).trans u
    have w : modulus s ≤ X := Nat.cast_le.mp (v.trans (Real.rpow_le_self_of_one_le
      (Nat.one_le_cast.mpr x) (by norm_num)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Tail.positive p,w⟩,Tail.odd_number p,v⟩
  have j : Set.InjOn modulus ↑A := fun _ m _ t =>
    Tail.distinct h (mem_filter.mp m).1 (mem_filter.mp t).1
  have l : (∑ d ∈ A.image modulus, |remainder X d|) ≤ smallError X (0.4999) :=
    sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => abs_nonneg _)
  rw [sum_image j] at l
  refine le_trans ?_ l
  rw [show A = _ from rfl,sum_filter]
  apply sum_le_sum
  intro s _
  split
  next _ =>
    have c : |upperRosserSetWeight (level z) s| ≤ 1 := by
      unfold upperRosserSetWeight
      split_ifs <;> norm_num
    refine (le_abs_self _).trans ?_
    rw [abs_mul,coeff,abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr b)]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ c (by positivity)
      (pow_le_one₀ (by linarith) (by linarith)))
  next v =>
    have q : ¬(∏ i ∈ s, i) < level z := v
    simp [coeff,upperRosserSetWeight,q]

theorem fullAt : ∃ z₀ : ℝ, ∀ᶠ X : ℕ in atTop, ∀ z ≥ z₀, 2 ≤ z →
    z^2 ≤ (X:ℝ)^(0.4999:ℝ) → ∀ r : ℝ, 0 ≤ r → r < 1 →
    (∑ p ∈ primes X, factor (Barrier.head z) r (p+2)) ≤
      C * density (Barrier.head z) r * (primes X).card + 0.001 * forecast X := by
  obtain ⟨z₀,w⟩ := estimate
  refine ⟨z₀,?_⟩
  filter_upwards [distribution (θ:=0.4999) (by norm_num) (by norm_num) 0 (show (0:ℝ) < 0.001 by norm_num),
    eventually_ge_atTop 1] with X h x
  rw [pow_zero,one_mul] at h
  intro z l y t r a b
  have p : 0 ≤ z := by linarith
  have f : z^2 < (level z:ℝ) := by unfold level;push_cast;exact Nat.lt_floor_add_one _
  have d : 1 < level z := by
    have u : 1 < (level z:ℝ) := by nlinarith
    exact_mod_cast u
  have k (q : ℕ) (m : q ∈ Barrier.head z) : q < level z := by
    have o := ((Barrier.head_iff p).mp m).2.1
    exact_mod_cast (show (q:ℝ) < level z by nlinarith)
  exact (total (good p) d k a b.le X).trans
    (add_le_add (mul_le_mul_of_nonneg_right (w z l y r a b) (Nat.cast_nonneg _))
      ((billAt x p t a b.le).trans h))

#print axioms fullAt
end
end GapTwo.Thin
