import ThinMass

/-! In a fixed multiplicity band, at least one prime factor of the
neighbour lies outside a sufficiently short panel. This saves a
full power of log log X in the estimate. -/
namespace GapTwo.Thin
open Strip Strip.Survivor Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

theorem capped {z : ℝ} (y : 0 ≤ z) {m : ℕ} (a : 0 < m)
    (u : ∀ q ∈ m.primeFactors, (q:ℝ) ≤ z) : (m:ℝ) ≤ z^cardFactors m := by
  have t (l : List ℕ) (h : ∀ q ∈ l, (q:ℝ) ≤ z) : (l.prod:ℝ) ≤ z^l.length := by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.prod_cons,Nat.cast_mul,List.length_cons,pow_succ']
      exact mul_le_mul (h n List.mem_cons_self) (ih (fun q b =>
        h _ (List.mem_cons_of_mem _ b))) (by positivity) y
  rw [←Nat.toFinset_factors] at u
  have e := t m.primeFactorsList (fun q b => u _ (List.mem_toFinset.mpr b))
  rw [Nat.prod_primeFactorsList a.ne'] at e
  exact e

theorem omitted {k n X : ℕ} {e : ℝ} (x : 1 < X) (ek : e*k ≤ 1)
    (h : 0 < e) (l : X < n) (b : cardFactors n ≤ k) :
    (Tail.hit (panel e X) n).card < cardFactors n := by
  by_contra! a
  have p : 0 < n := by omega
  have j : 1 ≤ (X:ℝ) := by exact_mod_cast x.le
  have z : 1 ≤ cutoff e X := Real.one_le_rpow j h.le
  have s : Tail.hit (panel e X) n ⊆ n.primeFactors := by
    intro q m
    obtain ⟨u,i⟩ := mem_filter.mp m
    exact Nat.mem_primeFactors.mpr ⟨(panel_good _ _ q u).2,i,p.ne'⟩
  have eq := eq_of_subset_of_card_le s ((Moving.forgotten n).trans a)
  have v : (n:ℝ) ≤ (cutoff e X)^cardFactors n := by
    apply capped (by linarith : 0 ≤ cutoff e X) p
    intro q m
    rw [←eq] at m
    exact ((Barrier.head_iff (by linarith : 0 ≤ cutoff e X)).mp (mem_filter.mp m).1).2.1
  have w := v.trans (pow_le_pow_right₀ z b)
  rw [cutoff,←Real.rpow_mul_natCast (by positivity)] at w
  exact l.not_ge (Nat.cast_le.mp (w.trans (Real.rpow_le_self_of_one_le j ek)))

theorem limited {e : ℝ} (h : 0 < e) (u : e ≤ 1/8) {k : ℕ} (ek : e*k ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ((Tail.few X k).card:ℝ) ≤
      budget e * forecast X * (Drift.scale X)^(k-1) := by
  filter_upwards [sieve h u,Drift.scale_limit.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with X w v x
  have r : 0 < Drift.scale X := by linarith
  have a : 0 ≤ discount X := inv_nonneg.mpr r.le
  have b : discount X ≤ 1 := (inv_lt_one_of_one_lt₀ v).le
  have t : ((Tail.few X k).card:ℝ) * discount X ^ (k-1) ≤ budget e * forecast X := by
    rw [←nsmul_eq_mul,←sum_const]
    refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => pow_nonneg a _)).trans w)
    intro p m
    obtain ⟨i,d⟩ := mem_filter.mp m
    have f := (mem_Ioc.mp (mem_filter.mp i).1).1
    have z := omitted x ek h (by omega : X < p+2) d
    exact pow_le_pow_of_le_one a b (show (Tail.hit (panel e X) (p+2)).card ≤ k-1 by omega)
  rwa [discount,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at t

#print axioms omitted
#print axioms limited
end
end GapTwo.Thin
