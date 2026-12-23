module
public import WideBase

@[expose] public section


/-! Transfer the wider base range and the stronger saving to real cutoffs
and to the screen-dependent lower bound for prime pairs. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section
open SieveKit ShiftTransfer SieveFusion ShiftTest Filter

theorem strongSaving_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    strongSaving x ≤ strongSaving y := by
  unfold strongSaving
  exact sub_le_sub (add_le_add h (log_le_log (by positivity)
    (div_le_div_of_nonneg_right h (by norm_num)))) le_rfl

theorem wide_enlarge {x : ℝ} (big : Large x) :
    ceiling ⌈x⌉₊ (strongSaving (third ↑⌈x⌉₊)) ≤
      2 * (x * exp (-(log x/log (log x))*strongSaving (third x)/2)) := by
  obtain ⟨px,lx,ux⟩ := triple big
  have xp : 0 < x := by linarith
  have z : 0 < third x := by linarith [big.2]
  obtain ⟨_,inc,rate⟩ := change big (Nat.le_ceil x)
  have n1 := Nat.le_ceil x
  have n2 := Nat.ceil_lt_add_one xp.le
  have ly : 0 < log ↑⌈x⌉₊ := log_pos (px.trans_le n1)
  have uy := log_le_log (by linarith : 0 < log x) (log_le_log xp n1)
  have sp : 0 < strongSaving (third x) := lt_of_lt_of_le (by linarith : 0 < third x+1/2)
    ((le_max_left ..).trans (saving_improved big.2).le)
  have den := mul_le_mul rate (strongSaving_mono z inc) sp.le
    (div_nonneg ly.le (by linarith))
  rw [ceiling,as_exp (xp.trans_le n1),← mul_assoc]
  exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith only [den]))
    (exp_pos _).le (by positivity)

theorem wide_corrected {x : ℝ} (hx : Large x) :
    25*((pseudoprimes x).card:ℝ) < limitLine x (strongSaving (third x)) := by
  have step := (change hx (Nat.le_ceil x)).1
  have n := (wide_fixed_base just_two step).trans_le (wide_enlarge hx)
  have k : ((pseudoprimes x).card:ℝ) ≤ (errs (fermat 2) ⌈x⌉₊).card :=
    Nat.cast_le.mpr (card_le_card (fits x))
  unfold limitLine
  linarith only [k,n]


theorem wide_mono {x y : ℝ} (h : Large x) (xy : x ≤ y) :
    wideRange x ≤ wideRange y := by
  obtain ⟨a,b,_⟩ := triple h
  unfold wideRange
  exact exp_le_exp.mpr (pow_le_pow_left₀ (div_nonneg (by linarith) (by norm_num))
    (div_le_div_of_nonneg_right (log_le_log (by linarith) xy) (by norm_num)) _)

theorem wide_full {x : ℝ} (hx : Large x) {A : ℕ} (ha : 2 ≤ A) (hi : (A:ℝ) ≤ wideRange x) :
    25*(count A x:ℝ) < limitLine x (strongSaving (third x)) := by
  have step := (change hx (Nat.le_ceil x)).1
  have an := hi.trans (wide_mono hx (Nat.le_ceil _))
  have n := (wide_uniform_base ha an step).trans_le (wide_enlarge hx)
  have k : (count A x:ℝ) ≤ (rejects A ⌈x⌉₊).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,
      (mem_Icc.mp a).2.trans (Nat.floor_le_ceil x)⟩,b⟩
  unfold limitLine
  linarith only [k,n]

def strongBudget (X : ℕ) := ceiling (2*X+2) (strongSaving (third ↑(2*X+2:ℕ)))


theorem strongBudget_lt {X : ℕ} (big : Large ↑(2*X+2:ℕ)) :
    strongBudget X < budget X := by
  obtain ⟨a,_,c⟩ := triple big
  apply rpow_lt_rpow_of_exponent_lt a
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_right (saving_improved big.2) (by linarith)

theorem wide_errors {s : Screen} {A N : ℕ} (big : Large N)
    (lo : 2 ≤ A) (hi : (A:ℝ) ≤ wideRange N) (h : sees s A) :
    50*((errs s N).card:ℝ) < ceiling N (strongSaving (third N)) :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (screens h)))
    (by norm_num : (0:ℝ) ≤ 50)).trans_lt (wide_uniform_base lo hi big)

theorem wide_any_base {s : Screen} {A X : ℕ} (hx : 3 ≤ X) (big : Large ↑(2*X+2:ℕ))
    (lo : 2 ≤ A) (hi : (A:ℝ) ≤ wideRange ↑(2*X+2:ℕ)) (h : sees s A) :
    25*((pairCount X s - T X : ℕ):ℝ) < strongBudget X ∧
      (skipsThree s → 50*((pairCount X s - T X : ℕ):ℝ) < strongBudget X) := by
  have a := wide_uniform_base lo hi big
  have b : ((errs s (2*X+2)).card:ℝ) ≤ (rejects A (2*X+2)).card :=
    Nat.cast_le.mpr (card_le_card (screens h))
  unfold strongBudget
  constructor
  · have c : ((pairCount X s - T X : ℕ):ℝ) ≤ 2*((errs s (2*X+2)).card:ℝ) := by
      exact_mod_cast (Nat.sub_le_iff_le_add'.mpr (pair_bounds hx s).2)
    linarith only [a,b,c]
  · intro skip
    have c : ((pairCount X s - T X : ℕ):ℝ) ≤ (errs s (2*X+2)).card :=
      Nat.cast_le.mpr (unique_count hx s skip)
    linarith only [a,b,c]

theorem convert_strong_supply (s : ℕ → Screen) (c : ℕ → ℝ)
    (proof : ∀ X, 3 ≤ X → Large ↑(2*X+2:ℕ) →
      c X * (((pairCount X (s X) - T X : ℕ)):ℝ) < strongBudget X)
    (supply : ∀ b : ℕ, ∃ X > b, strongBudget X ≤ c X * pairCount X (s X)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro b
  obtain ⟨K,hK⟩ := eventually_atTop.1 eventually_big
  obtain ⟨X,high,large⟩ := supply (max b (max 3 K))
  have x := max_lt_iff.mp high
  have y := max_lt_iff.mp x.2
  refine ⟨X,x.1,(TwinClosure.gap_iff X).mpr (Nat.pos_of_ne_zero ?_)⟩
  intro e
  have f := proof X y.1.le (hK X y.2.le)
  rw [e,Nat.sub_zero] at f
  exact f.not_ge large

/-- Supply lower bounds need only hold along an unbounded sequence. -/
theorem close_wide_variable {s : ℕ → Screen} {A : ℕ → ℕ}
    (screens : ∀ X, 3 ≤ X → Large ↑(2*X+2:ℕ) →
      2 ≤ A X ∧ (A X:ℝ) ≤ wideRange ↑(2*X+2:ℕ) ∧ sees (s X) (A X) ∧ skipsThree (s X))
    (supply : ∀ b : ℕ, ∃ X > b, strongBudget X ≤ 50 * pairCount X (s X)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply convert_strong_supply s (fun _ => 50) _ supply
  intro X hx big
  obtain ⟨l,r,a,b⟩ := screens X hx big
  exact (wide_any_base hx big l r a).2 b

#print axioms wide_corrected
#print axioms wide_full
#print axioms strongBudget_lt
#print axioms wide_any_base
#print axioms close_wide_variable

end
end SingleBase.Pom
