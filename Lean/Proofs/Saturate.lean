module
public import WideReal

@[expose] public section


/-! Place the available logarithmic mass at the smallest integers before
Abel summation. Retain the local Euler price of large prime divisors.
No estimates about primes in progressions enter this argument. -/
namespace SingleBase.Pom.Saturate
open Finset Real
noncomputable section
set_option maxHeartbeats 2000000

theorem theta (n : ℕ) :
    (∑ k ∈ Icc 1 n, if k.Prime then log k else 0) ≤ (n:ℝ)*1.39 := by
  have eq : (Icc 1 n).filter Nat.Prime = n.primesLE := by
    ext k
    rw [mem_filter,mem_Icc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [← sum_filter,eq,← log_prod (fun k h =>
    Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp h).2.ne_zero),← Nat.cast_prod,
    ← primorial_eq_prod_primesLE]
  apply (log_le_log (by exact_mod_cast primorial_pos n)
    (show (primorial n:ℝ) ≤ (4:ℝ)^n by exact_mod_cast primorial_le_four_pow n)).trans
  rw [log_pow]
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  linarith only [log_two_lt_d9]

theorem price {c : ℕ → ℝ} {r : ℝ} (hr : r ≤ 1/2) {s t : Finset ℕ}
    (prime : ∀ p ∈ s, Nat.Prime p)
    (cost : ∀ p ∈ s, 1 ≤ (1-(p:ℝ)^(r-1)) * (c p+1))
    (support : ∀ n ∈ t, n ≠ 0 ∧ n.primeFactors ⊆ s) :
    ∑ n ∈ t, (n:ℝ)^(r-1) ≤ exp (∑ p ∈ s, c p) := by
  classical
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)^(r-1)
    map_one' := by simp
    map_mul' := fun a b => by
      simp only [Nat.cast_mul]
      exact mul_rpow (by positivity) (by positivity) }
  have fp (n : ℕ) : 0 ≤ f n := rpow_nonneg (by positivity) _
  have small {p : ℕ} (h : p.Prime) : ‖f p‖ < 1 := by
    rw [Real.norm_of_nonneg (fp p)]
    exact (prime_discount h hr).trans_lt (by norm_num)
  have ser := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) small s).2
  have sub {n : ℕ} (h : n ∈ t) : n ∈ Nat.factoredNumbers s :=
    Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨(support n h).1,
      fun p _ hp hd => (support n h).2
        (Nat.mem_primeFactors.mpr ⟨hp,hd,(support n h).1⟩)⟩
  let g : {n // n ∈ t} → Nat.factoredNumbers s := fun n => ⟨n.val,sub n.property⟩
  have inj : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers s => x.val) h)
  have b := ser.summable.sum_le_tsum (t.attach.image g) (fun i _ => fp i.val)
  rw [ser.tsum_eq, sum_image (inj.injOn),filter_true_of_mem prime] at b
  rw [← sum_attach t (fun n => (n:ℝ)^(r-1))]
  apply b.trans
  rw [exp_sum]
  apply Finset.prod_le_prod₀
  · intro p h
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr ((prime_discount (prime p h) hr).trans (by norm_num))
  intro p h
  have le : f p ≤ 3/4 := prime_discount (prime p h) hr
  apply le_trans _ (add_one_le_exp (c p))
  exact (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - f p)).mpr (by rw [mul_comm]; exact cost p h)

def half (p : ℕ) := (p:ℝ)^((1:ℝ)/2-1)

theorem log_mass {A : ℕ} (pos : 0 < A) {S : Finset ℕ} (inc : S ⊆ A.primeFactors) :
    ∑ p ∈ S, log p ≤ log A := by
  apply (sum_le_sum_of_subset_of_nonneg inc (fun p hp _ =>
    log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))).trans
  have z : 0 < ∏ p ∈ A.primeFactors, p :=
    prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  rw [← log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero),
    ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast z)
    (Nat.cast_le.mpr (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd A)))

theorem front {A N : ℕ} (pos : 0 < A) {S : Finset ℕ}
    (inc : S ⊆ A.primeFactors) (space : log A ≤ N * (1.39:ℝ)) :
    ∑ p ∈ S, log p * half p ≤ 2.78 * √(N:ℝ) := by
  let f := fun p : ℕ => if p ∈ S then log p else 0
  let g := fun p : ℕ => if p ≤ N then (1.39:ℝ) else 0
  have inside : S ⊆ Icc 1 A := by
    intro p hp
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp (inc hp)
    exact mem_Icc.mpr ⟨a.one_le,Nat.le_of_dvd pos b⟩
  have mass (n : ℕ) : ∑ p ∈ Icc 1 n, f p ≤ ∑ p ∈ Icc 1 n, g p := by
    have eq : (Icc 1 n).filter (fun p => p ≤ N) = Icc 1 (min n N) := by
      ext j
      simp only [mem_filter,mem_Icc,le_min_iff,and_assoc]
    simp only [g,← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    by_cases b : n ≤ N
    · rw [min_eq_left b]
      apply le_trans _ (theta n)
      apply sum_le_sum
      intro p hp
      have h : 0 ≤ log p := log_nonneg (by exact_mod_cast (mem_Icc.mp hp).1)
      unfold f
      split
      · rename_i m
        rw [ite_eq_left (Nat.mem_primeFactors.mp (inc m)).1]
      · split <;> first | exact h | exact le_rfl
    · rw [min_eq_right (le_of_not_ge b)]
      unfold f
      rw [← sum_filter]
      refine le_trans ?_ ((log_mass pos inc).trans space)
      apply sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      exact fun p hp _ => log_nonneg (by exact_mod_cast (mem_Icc.mp (inside hp)).1)
  have down (p : ℕ) (hp : 1 ≤ p) : half (p+1) ≤ half p := by
    unfold half
    exact rpow_le_rpow_of_nonpos (by exact_mod_cast hp : 0 < (p:ℝ)) (by simp) (by norm_num)
  have cmp := weigh f g half mass down (fun p _ => by unfold half; positivity) A
  have left : (Icc 1 A).filter (· ∈ S) = S := by
    ext p
    simp only [mem_filter,and_iff_right_of_imp (show p ∈ S → p ∈ Icc 1 A from @inside p)]
  have right : (Icc 1 A).filter (· ≤ N) ⊆ Icc 1 N := fun p hp =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  simp only [f,g,ite_mul,zero_mul,← sum_filter,left] at cmp
  apply cmp.trans
  apply (sum_le_sum_of_subset_of_nonneg right (fun p _ _ => by unfold half; positivity)).trans
  rw [← mul_sum]
  unfold half
  rw [sqrt_eq_rpow]
  linarith only [powers (by norm_num : (0:ℝ)<1/2) (by norm_num) N]

#print axioms theta
#print axioms price
#print axioms front
end
end SingleBase.Pom.Saturate
