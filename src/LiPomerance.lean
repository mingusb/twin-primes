import OrderComparison

/-! Uniformity for the base and the real cutoff. Our handling
of the gcd in FactorOverlap replaces the appeal to Wigert's theorem
in the published proof, §3. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open Filter

/-- The definition P_a(x) used by Li and Pomerance includes even
composites and also includes noncoprime bases. -/
def count (A : ℕ) (x : ℝ) := (rejects A ⌊x⌋₊).card

theorem wider {x y : ℝ} (h : Large x) (xy : x ≤ y) :
    bitRange x ≤ bitRange y := by
  have inc := (change h xy).2.2
  obtain ⟨_,lx,ux⟩ := triple h
  unfold bitRange
  apply exp_le_exp.mpr
  apply pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
  convert div_le_div_of_nonneg_right inc (by norm_num : (0:ℝ) ≤ 512) using 1 <;> ring

theorem full {x : ℝ} (hx : Large x) {A : ℕ} (ha : 2 ≤ A) (hi : (A:ℝ) ≤ bitRange x) :
    25*(count A x:ℝ) < limitLine x (saving (third x)) := by
  have step := (change hx (Nat.le_ceil x)).1
  have an := hi.trans (wider hx (Nat.le_ceil _))
  have n := (uniform_base ha an step).trans_le (enlarge hx)
  have k : (count A x:ℝ) ≤ (rejects A ⌈x⌉₊).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,
      (mem_Icc.mp a).2.trans (Nat.floor_le_ceil x)⟩,b⟩
  unfold limitLine
  linarith only [k,n]

/-- Li and Pomerance (Acta Arith. 222, 2026), Theorem 1.
The cutoff is independent of the base. -/
theorem theorem_one :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ A : ℕ, 2 ≤ A → (A:ℝ) ≤ x →
      (count A x:ℝ) ≤ x ^ (1-log (log (log x))/(2*log (log x))) := by
  obtain ⟨x₀,h⟩ := eventually_atTop.mp eventually_large
  refine ⟨x₀,fun x hx A ha hi => ?_⟩
  have big : Large x := h x hx
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) big.1
  have s : third x ≤ saving (third x) :=
    (by linarith : third x ≤ third x+1/2).trans (le_max_left _ _)
  rw [as_exp xp]
  apply le_trans _ (discount big s)
  linarith only [full big ha (hi.trans (le_range big)), Nat.cast_nonneg (α:=ℝ) (count A x)]

/-- In particular the extra saving can be taken uniformly over all
choices of A in the enlarged range. -/
theorem secondary (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ A : ℕ, 2 ≤ A → (A:ℝ) ≤ bitRange x →
      (count A x:ℝ) < x ^ (1-(third x+c)/(2*log (log x))) := by
  have t : Tendsto (fun x => log (third x)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_log_atTop))
  filter_upwards [eventually_large,t.eventually (eventually_ge_atTop (c+25/2))]
    with x h big
  intro A ha hi
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) h.1
  have s : third x+c ≤ saving (third x) := by
    apply le_trans _ (le_max_right _ _)
    linarith only [show c+25/2 ≤ log (third x) from big]
  rw [as_exp xp]
  apply lt_of_lt_of_le _ (discount h s)
  linarith only [full h ha hi, Nat.cast_nonneg (α:=ℝ) (count A x)]

/-- The range eventually contains every fixed polynomial in x.
The threshold may depend on the exponent R and the desired bonus c. -/
theorem powers_allowed (R c : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ A : ℕ, 2 ≤ A → (A:ℝ) ≤ x^R →
      (count A x:ℝ) < x ^ (1-(third x+c)/(2*log (log x))) := by
  have t : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_large,t.eventually (eventually_ge_atTop (4*R)),secondary c]
    with x h high apply_bound
  intro A ha hi
  obtain ⟨px,lx,_⟩ := triple h
  have e := grow (high_second h) (show 4*R ≤ log (log x) from high)
  rw [exp_log (by linarith : 0 < log x)] at e
  rw [rpow_def_of_pos (by linarith : 0 < x)] at hi
  exact apply_bound _ ha (hi.trans (exp_le_exp.mpr e))

#print axioms powers_allowed
#print axioms full
#print axioms theorem_one
#print axioms secondary

end
end SingleBase.Pom
