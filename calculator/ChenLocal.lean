import ChenCosts
/-! Separate the contributions of the two finite grids, the independent
prime product boxes, and the thin strip at exponent 1/2. See chen.md.
This file does not postulate global axioms for the analytic estimates. -/
namespace Calculator.ChenBridge.Local
open ShiftTest PrimeWindows.Benchmark Finset ArithmeticFunction Filter
open Classical
noncomputable section

def first (X : ℕ) := (primes X).filter fun p => 2*X+2 < (p+2).minFac^7
def removed (X : ℕ) := (first X).filter fun p => ¬ Nested.keep strict X p

theorem first_split (X : ℕ) :
    (Nested.rows strict X).card + (removed X).card = (first X).card := by
  have sub : Nested.rows strict X ⊆ first X := by
    intro p hp
    obtain ⟨pr,h⟩ := mem_filter.mp hp
    change (2*X+2)^3 < (p+2).minFac^11 at h
    have pos := (Nat.minFac_prime (show p+2 ≠ 1 by omega)).pos
    refine mem_filter.mpr ⟨pr,?_⟩
    apply (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    rw [←pow_mul]
    exact h.trans_le (Nat.pow_le_pow_right pos (by decide))
  have eq : (first X).filter (Nested.keep strict X) = Nested.rows strict X := by
    ext p
    exact ⟨fun e => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp e).1).1,(mem_filter.mp e).2⟩,
      fun e => mem_filter.mpr ⟨sub e,(mem_filter.mp e).2⟩⟩
  rw [←eq]
  exact card_filter_add_card_filter_not (s:=first X) (Nested.keep strict X)

def startPrice : ℝ :=
  7/2 * Real.log 3 + (ChenGrid.initialSum 896:ℝ) / ChenGrid.scale

def removalPrice : ℝ :=
  4*Real.log 2 + 2*Real.log (9/7) - (ChenGrid.quotientSum 896:ℝ) / ChenGrid.scale

theorem accounting : startPrice - removalPrice = survivorPrice := by
  unfold startPrice removalPrice survivorPrice gridGain
  rw [Nat.cast_add]
  ring

/-- Two disjoint parts of the close strip. The second starts at 1/2 - 1/k.
The definition compares powers of the actual product. -/
def edge (k p : ℕ) := (p+2)^(k-2) ≤ (p+2).minFac^(2*k)
def strip (X : ℕ) := (semiRows X).filter fun p => closeFactors (p+2)
def thin (k X : ℕ) := ((strip X).filter (edge k)).card
def inner (k X : ℕ) := ((strip X).filter fun p => ¬ edge k p).card

theorem strip_split (k X : ℕ) : thin k X + inner k X = nearCount X :=
  card_filter_add_card_filter_not (s:=strip X) (edge k)

/-- In a prime-product box select the distinguished exponent w. At
level d-50ε choose Q₁ with exponent w-2ε, Q₂ with exponent d-w-48ε
and Q₃=1. These are exactly the margins in Pascadi (4.15). -/
theorem box {w d ε : ℝ} (pos : 0 < ε) (slot : w + 50*ε < d) (size : 2*ε < w)
    (a : d ≤ 1-w) (b : d ≤ (2+3*w)/5) :
    let u := w-2*ε
    let v := d-w-48*ε
    0 < u ∧ 0 < v ∧ u ≤ w-ε ∧ u+v = d-50*ε ∧
    2*w+v ≤ 1-15*ε ∧ 2*w+5*v ≤ 2-40*ε := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- On the interior strip use level 1/2 - η/2. -/
theorem inner_level {w η : ℝ} (p : 0 < η) (low : (99:ℝ)/200 ≤ w)
    (high : w ≤ 1/2-η) :
    w < 1/2-η/2 ∧ 1/2-η/2 ≤ 1-w ∧ 1/2-η/2 ≤ (2+3*w)/5 := by
  constructor
  · linarith
  · constructor <;> linarith

/-- Each statement below is an external analytic estimate, with
arbitrarily small slack. K must be independent of the edge width. -/
structure Estimates : Prop where
  initial : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (startPrice-ε)*forecast X ≤ (first X).card
  loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((removed X).card:ℝ) ≤ (removalPrice+ε)*forecast X
  products : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (Nested.count strict X 3:ℝ) ≤ ((triplePrice:ℝ)+ε)*forecast X
  interior : ∀ k : ℕ, 201 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (inner k X:ℝ) ≤ ((4+8/(k:ℝ))*Real.log (101/99)+ε)*forecast X
  edgeBound : ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, 201 ≤ k →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, (thin k X:ℝ) ≤ (K/k+ε)*forecast X

theorem treatment (a : Estimates) : Inputs := by
  refine ⟨?_,a.products,?_⟩
  · intro ε ep
    filter_upwards [a.initial _ (half_pos ep),a.loss _ (half_pos ep)] with X hi hl
    have id : ((Nested.rows strict X).card:ℝ) + (removed X).card = (first X).card := by
      exact_mod_cast first_split X
    rw [← accounting]
    linarith only [id,hi,hl]
  · intro ε ep
    obtain ⟨K,_,hk⟩ := a.edgeBound
    obtain ⟨k,h⟩ := exists_nat_gt (max 201 ((K+8*Real.log (101/99))/(ε/2)))
    obtain ⟨t,q⟩ := max_lt_iff.mp h
    have w : 201 < k := by exact_mod_cast t
    have g : 0 < (k:ℝ) := by linarith only [t]
    rw [div_lt_iff₀ (half_pos ep),mul_comm (k:ℝ)] at q
    have l : (K+8*Real.log (101/99))/k < ε/2 := (div_lt_iff₀ g).mpr q
    have u : K/k + ε/4 + ((4+8/(k:ℝ))*Real.log (101/99)+ε/4)
          ≤ 4*Real.log (101/99)+ε := by
      rw [add_div,mul_div_right_comm] at l
      linarith only [l]
    have pos : 0 < ε/4 := by positivity
    filter_upwards [a.interior k w.le _ pos,hk k w.le _ pos] with X i e
    have id : (thin k X:ℝ) + inner k X = nearCount X := by exact_mod_cast strip_split k X
    linarith only [i,e,id,mul_le_mul_of_nonneg_right u (forecast_ge X)]

#print axioms first_split
#print axioms box
#print axioms treatment
end
end Calculator.ChenBridge.Local
