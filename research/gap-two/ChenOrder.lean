import ChenSupply

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

theorem arrangements {k X Q : ℕ} (i : Q ∈ Pool.pool k X) :
    ((Pool.tuples k X).filter fun v => Moving.joint v = Q).card ≤ k.factorial := by
  have sub : Set.MapsTo (List.ofFn : (Fin k → ℕ) → List ℕ) ↑((Pool.tuples k X).filter fun v => Moving.joint v = Q)
      ↑(Q.primeFactorsList.permutations.toFinset) := by
    intro v h
    obtain ⟨m,e⟩ := mem_filter.mp h
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    apply Nat.primeFactorsList_unique (List.prod_ofFn.trans e)
    intro p w
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp w
    exact (Moving.good k X _ (Fintype.mem_piFinset.mp (Pool.tuples_sub m) j)).2
  have t := (card_le_card_of_injOn _ sub List.ofFn_injective.injOn).trans
    (List.toFinset_card_le _)
  have n := (Pool.good i).2.2
  rw [cardFactors_apply] at n
  rwa [List.length_permutations,n] at t

def poolSum (k X : ℕ) : ℝ := ∑ q ∈ Pool.panel k X, 1/(q:ℝ)

theorem unordered (k X : ℕ) : poolSum k X ^ k ≤ k.factorial * volume k X := by
  rw [poolSum,←Moving.mass,volume,Finset.mul_sum]
  have i : ∀ v ∈ Moving.tuples (Pool.panel k X) k, Moving.joint v ∈ Pool.pool k X :=
    fun _ h => mem_image_of_mem _ h
  rw [←sum_fiberwise_of_maps_to' i (fun q => 1/(q:ℝ))]
  apply sum_le_sum
  intro Q h
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul (Nat.cast_le.mpr (arrangements h))
    (price_ge (goodQ h) (Pool.good h).1) (by positivity) (by positivity)

theorem all_but_constant (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, Drift.scale X + C ≤ poolSum k X := by
  obtain ⟨B,A,h⟩ := mertens_second_theorem
  let E := ∑ q ∈ range (k+3), 1/(q:ℝ)
  refine ⟨log (Moving.exponent k/2)+B-2-E,?_⟩
  have a := Moving.expo k
  have yinf : Tendsto (Moving.H k) atTop atTop := height_limit a
  have g := (tendsto_const_nhds (x:=A)).div_atTop (logX.comp yinf)
  filter_upwards [yinf.eventually (eventually_ge_atTop 2),
    g.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    (height_ratio a).eventually (lt_mem_nhds (half_lt_self a)),eventually_gt_atTop 1]
    with X y b r x
  have xl := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have e : log (Moving.exponent k/2) + Drift.scale X ≤ log (log (Moving.H k X)) := by
    rw [Drift.scale,←Real.log_mul (by positivity) xl.ne']
    exact Real.log_le_log (by positivity) ((lt_div_iff₀ xl).mp r).le
  have u := (abs_le.mp (h _ y)).1
  change A / log (Moving.H k X) < 1 at b
  have z : (Moving.panel k X).filter (fun q => ¬ k+3 ≤ q) ⊆ range (k+3) :=
    fun _ m => mem_range.mpr (lt_of_not_ge (mem_filter.mp m).2)
  have t : (∑ q ∈ (Moving.panel k X).filter (fun q => ¬ k+3 ≤ q), 1/(q:ℝ)) ≤ E :=
    sum_le_sum_of_subset_of_nonneg z (fun _ _ _ => by positivity)
  have w := sum_filter_add_sum_filter_not (Moving.panel k X) (fun q => k+3 ≤ q) (fun q => 1/(q:ℝ))
  have l := Moving.odd_sum k X y
  rw [Moving.weight] at l
  rw [poolSum,Pool.panel]
  linarith only [b,e,t,u,l,w]

theorem rich (k : ℕ) {c : ℝ} (l : c < 1) :
    ∀ᶠ X : ℕ in atTop, c * Drift.scale X ^ k ≤ k.factorial * volume k X := by
  obtain ⟨C,g⟩ := all_but_constant k
  have h := ((tendsto_const_nhds (x:=C)).div_atTop Drift.scale_limit).const_add 1
  rw [add_zero] at h
  have t := h.pow k
  rw [one_pow] at t
  filter_upwards [g,t.eventually (lt_mem_nhds l),h.eventually (lt_mem_nhds zero_lt_one),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X b v y s
  refine (mul_le_mul_of_nonneg_right v.le (by positivity)).trans (le_trans ?_ (unordered k X))
  change 0 < 1+C/Drift.scale X at y
  rw [←mul_pow,add_mul,one_mul,div_mul_cancel₀ _ s.ne']
  exact pow_le_pow_left₀ (by linarith only [mul_pos y s,div_mul_cancel₀ C s.ne']) b k

#print axioms arrangements
#print axioms unordered
#print axioms rich
end
end GapTwo.Chen
