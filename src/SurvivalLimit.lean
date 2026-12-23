import TwoCutoffs

/-! Limiting the two-cutoff test. Empty windows have survival zero.
A tail supremum has a limit even when the window fractions oscillate. -/
namespace ShiftTest
open Filter Topology Finset
noncomputable section

def survival (X : ℕ) : ℝ :=
  ((strictRows X).card:ℝ) / (looseRows X).card

theorem survival_nonneg (X : ℕ) : 0 ≤ survival X := by
  unfold survival
  positivity

theorem survival_le_one (X : ℕ) : survival X ≤ 1 := by
  have h : ((strictRows X).card:ℝ) ≤ (looseRows X).card := by
    exact_mod_cast Finset.card_le_card (strict_subset X)
  by_cases e : (looseRows X).card = 0
  · simp [survival,e]
  rw [survival,div_le_iff₀ (by positivity),one_mul]
  exact h

def tailRate (b : ℕ) : ℝ := ⨆ j : ℕ, survival (b+j)

theorem tail_limit : Tendsto tailRate atTop (𝓝 (limsup survival atTop)) := by
  have lo := isCoboundedUnder_le_of_le (atTop : Filter ℕ) survival_nonneg
  have hi := isBoundedUnder_of_eventually_le (f:=atTop) (Eventually.of_forall survival_le_one)
  apply tendsto_order.mpr
  constructor
  · intro a h
    apply Eventually.of_forall
    intro b
    obtain ⟨n,hb,hv⟩ := frequently_atTop.mp (frequently_lt_of_lt_limsup lo h) b
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hb
    have bound : BddAbove (Set.range (fun j : ℕ => survival (b+j))) :=
      ⟨1,by rintro _ ⟨j,rfl⟩; exact survival_le_one _⟩
    exact hv.trans_le (le_ciSup bound i)
  · intro a h
    obtain ⟨y,hy,ha⟩ := exists_between h
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((limsup_le_iff' lo hi).mp le_rfl y hy)
    exact eventually_atTop.mpr ⟨k,fun b hb =>
      lt_of_le_of_lt (ciSup_le fun j : ℕ => hk (b+j) (by omega)) ha⟩

/-- If twins stop, every strict survivor far enough out is a close product. -/
theorem no_twins_tail (last : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    ∀ᶠ X in atTop, (strictRows X).card = nearCount X := by
  rw [TwinSpecification.unbounded] at last
  push Not at last
  obtain ⟨b,hb⟩ := last
  apply eventually_atTop.mpr
  refine ⟨b,fun X hx => ?_⟩
  have zero : T X = 0 := by
    by_contra! e
    obtain ⟨p,v,_,hp,hp'⟩ := (count_pos X).mp (Nat.pos_of_ne_zero e)
    exact hb p (hx.trans_lt v) hp hp'
  rw [strict_count,zero,zero_add]

/-- This parameter accommodates both the fixed coefficient from FifthInput
and sharper lower estimates with arbitrarily small errors. -/
def LowerRate (M : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, 0 < M X ∧
    (a-ε) * M X ≤ ((looseRows X).card:ℝ)

theorem lower_from_fifth {M : ℕ → ℝ} (h : FifthInput M) : LowerRate M 1.62 := by
  obtain ⟨b,hb⟩ := h
  intro ε he
  apply eventually_atTop.mpr
  refine ⟨b,fun X v => ?_⟩
  obtain ⟨m,t⟩ := hb X v
  exact ⟨m,(mul_le_mul_of_nonneg_right (sub_le_self _ he.le) m.le).trans t⟩

theorem limit_cap {M : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (l : LowerRate M a)
    (c : CloseInput M) (last : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    limsup survival atTop ≤ balancedCoefficient / a := by
  have lo := isCoboundedUnder_le_of_le (atTop : Filter ℕ) survival_nonneg
  have hi := isBoundedUnder_of_eventually_le (f:=atTop) (Eventually.of_forall survival_le_one)
  apply (limsup_le_iff' lo hi).mpr
  intro y hy
  have pos : 0 < balancedCoefficient := by
    unfold balancedCoefficient
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have yp := (div_pos pos ha).trans hy
  rw [div_lt_iff₀ ha] at hy
  let ε := (y*a - balancedCoefficient) / (y+1)
  have he : 0 < ε := div_pos (sub_pos.mpr hy) (by positivity)
  have bal : balancedCoefficient + ε = y*(a-ε) := by
    have eq : ε * (y+1) = y*a - balancedCoefficient :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have ap : 0 < a-ε := pos_of_mul_pos_right (bal ▸ add_pos pos he) yp.le
  obtain ⟨b,hb⟩ := c ε he
  filter_upwards [l ε he, no_twins_tail last, eventually_ge_atTop b] with X hx hx' hb'
  have d := (mul_pos ap hx.1).trans_le hx.2
  rw [survival, hx', div_le_iff₀ d]
  apply (hb X hb').trans
  rw [bal,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx.2 yp.le

theorem five_percent {M : ℕ → ℝ} (f : FifthInput M) (c : CloseInput M)
    (rate : 1/20 ≤ limsup survival atTop) : PaperLib.Nat.TwinPrimeConjecture := by
  by_contra last
  have h := rate.trans (limit_cap (by norm_num) (lower_from_fifth f) c last)
  rw [le_div_iff₀ (by norm_num)] at h
  linarith only [h,coefficient]

#print axioms tail_limit
#print axioms limit_cap
#print axioms five_percent
end
end ShiftTest
