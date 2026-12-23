module
public import TwoSided

@[expose] public section


/-! Taking limits commutes with substitution of the two-sided test
at every fixed logarithmic normalization. This preserves a limiting
claim in either direction. It does not establish that a limit exists. -/
namespace ShiftTransfer
open Filter Topology ShiftTest ShiftTest.Facts Products
noncomputable section

theorem polylog {X m : ℕ} (hx : 2^(2^(m+8)) ≤ X) : (Nat.log 2 X)^m ≤ X := by
  let t := Nat.log 2 X
  let u := Nat.log 2 t
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have ht : 2^(m+8) ≤ t := Nat.le_log_of_pow_le (by decide) hx
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hu : m+8 ≤ u := Nat.le_log_of_pow_le (by decide) ht
  have w : (u+1)*m ≤ t := by
    apply le_trans _ ((Sparse.enough (show 8 ≤ u by omega)).trans (Nat.pow_log_le_self 2 ht'.ne'))
    nlinarith
  calc
    _ ≤ (2^(u+1))^m := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) t).le m
    _ ≤ 2^t := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) w
    _ ≤ _ := Nat.pow_log_le_self _ hx'.ne'

theorem poly_slack (c m : ℕ) :
    ∃ B : ℕ, ∀ X ≥ B, c*(Nat.log 2 X)^m < X := by
  refine ⟨max (2^(c+1)) (2^(2^(m+1+8))), fun X h => ?_⟩
  obtain ⟨l,r⟩ := max_le_iff.mp h
  have j := Nat.le_log_of_pow_le (by decide : 1 < 2) l
  have pos : 0 < Nat.log 2 X := Nat.lt_of_le_of_lt (Nat.zero_le _) j
  apply lt_of_lt_of_le _ (ShiftTransfer.polylog r)
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right j (pow_pos pos _)

def margin (c : ℕ) := 6*(41*52*c)

theorem power_saving {X a c : ℕ} (hx : 3 ≤ X) (loss : a ≤ 2*(exceptions23 X).card)
    (huge : 2^(margin c) ≤ X) : (c*a)^3 < X^2 := by
  have lower : 2^(margin c) ≤ 2*X+2 := huge.trans (by omega)
  have step : 41*52*c ≤ Fixed.height 2 (2*X+2) := by
    have l := Nat.le_log_of_pow_le (by decide : 1 < 2) lower
    unfold margin at l
    unfold Fixed.height
    omega
  have u := (Nat.pow_le_pow_left (Nat.mul_le_mul_right a step) 3).trans
    (aggregate loss)
  rw [mul_assoc (41*52) c, mul_pow] at u
  apply Nat.lt_of_mul_lt_mul_left (a:=(41*52)^3)
  apply u.trans_lt
  calc
    _ ≤ 52^3 * (256 * X)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (52^3 * 256^2) * X^2 := by rw [mul_pow,mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

def onset (c m : ℕ) := max 3 (max (2^margin c) (2^(2^(m*3+8))))

theorem scaled_loss {X a c m : ℕ} (large : onset c m ≤ X) (loss : a ≤ 2*(exceptions23 X).card) :
    (Nat.log 2 X)^m * a * c < X := by
  obtain ⟨hx,h⟩ := max_le_iff.mp large
  have t := power_saving hx loss (max_le_iff.mp h).1
  have w := polylog (max_le_iff.mp h).2
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_assoc,mul_comm a,mul_pow,← pow_mul]
  exact (Nat.mul_le_mul_right _ w).trans_lt (by
    rw [show X^3 = X * X^2 by ring]
    exact Nat.mul_lt_mul_of_pos_left t (by omega))

theorem scaled {X b c m : ℕ} (large : onset c m ≤ X) (big : 2*X+2 < (b+1)^3) :
    (Nat.log 2 X)^m * (count X b - T X) * c < X :=
  scaled_loss large (excess (max_le_iff.mp large).1 big).2

def normalized (m : ℕ) (f : ℕ → ℕ) (X : ℕ) : ℝ :=
  ((Nat.log 2 X : ℕ) : ℝ)^m * (f X : ℝ) / (X : ℝ)

def model (b : ℕ → ℕ) (X : ℕ) := count X (b X)

theorem negligible (b : ℕ → ℕ) (ok : ∀ᶠ X in atTop, 2*X+2 < (b X+1)^3) (m : ℕ) :
    Tendsto (fun X => normalized m (model b) X - normalized m T X) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ep
  filter_upwards [ok,eventually_ge_atTop (onset (n+1) m)] with X big lg
  have hx := (max_le_iff.mp lg).1
  have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have cap := (excess hx big).1
  have small := scaled lg big
  have rel : normalized m (model b) X - normalized m T X =
      ((Nat.log 2 X : ℕ) : ℝ)^m * ((count X (b X)-T X : ℕ) : ℝ) / (X:ℝ) := by
    rw [Nat.cast_sub cap]
    unfold normalized model
    ring
  rw [Real.dist_eq, sub_zero, rel, abs_of_nonneg (by positivity)]
  apply lt_trans _ hn
  rw [div_lt_div_iff₀ xp (by positivity),one_mul]
  exact_mod_cast small

theorem limit_iff (b : ℕ → ℕ) (ok : ∀ᶠ X in atTop, 2*X+2 < (b X+1)^3)
    (m : ℕ) (L : ℝ) :
    Tendsto (normalized m (model b)) atTop (𝓝 L) ↔
    Tendsto (normalized m T) atTop (𝓝 L) := by
  have err := negligible b ok m
  constructor
  · intro h
    simpa using h.sub err
  · intro h
    simpa using err.add h

theorem from_scale (c m : ℕ)
    (h : ∀ B : ℕ, ∃ X > B, ∃ b : ℕ, 2*X+2 < (b+1)^3 ∧
      X ≤ (Nat.log 2 X)^m * count X b * c) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro B
  obtain ⟨X,hx,b,ok,lower⟩ := h (max B (onset c m))
  obtain ⟨hb,lg⟩ := max_lt_iff.mp hx
  refine ⟨X,hb,(TwinClosure.gap_iff X).mpr ?_⟩
  by_contra! zero
  have e := scaled lg.le ok
  rw [Nat.eq_zero_of_le_zero zero,Nat.sub_zero] at e
  exact lower.not_gt e

theorem positive_limit (b : ℕ → ℕ) (ok : ∀ᶠ X in atTop, 2*X+2 < (b X+1)^3)
    (m : ℕ) {L : ℝ} (hl : 0 < L)
    (fit : Tendsto (normalized m (model b)) atTop (𝓝 L)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  have h := (limit_iff b ok m L).mp fit
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((tendsto_order.mp h).1 0 hl)
  apply TwinClosure.close
  intro B
  let X := a + B + 1
  refine ⟨X,by unfold X; omega,(TwinClosure.gap_iff X).mpr ?_⟩
  have v := ha X (by unfold X; omega)
  by_contra! z
  simp [normalized, Nat.eq_zero_of_le_zero z] at v

#print axioms positive_limit
#print axioms scaled
#print axioms limit_iff
#print axioms from_scale
end
end ShiftTransfer
