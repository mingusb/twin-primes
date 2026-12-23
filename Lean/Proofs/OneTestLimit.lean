module
public import SingleFermat
public import TransferLimit

@[expose] public section


/-! Uniform loss for a list selected afresh in each window.
At every fixed logarithmic scale a single base suffices. No assumption
is made that there is a positive density of the survivors. -/
namespace SingleBase
open ShiftTransfer ShiftTest SieveKit SieveFusion Filter Topology
noncomputable section

theorem choose_height (c m : ℕ) :
    ∃ J, ∀ j : ℕ, J ≤ j → ∃ a : ℕ, a+3*a*a ≤ j ∧ 64*c*j^(m+1) < 2^a := by
  let k := c+6+2*(m+1)
  obtain ⟨b,hb⟩ := poly_slack (k+3*k^2) 2
  refine ⟨max b 2, fun j h => ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp h
  let t := Nat.log 2 j
  let a := c+6+(m+1)*(t+1)
  have p : 1 ≤ t := Nat.le_log_of_pow_le (by decide) hi
  have h1 : a ≤ k*t := by
    have first := Nat.le_mul_of_pos_right (c+6) p
    have more := Nat.mul_le_mul_left (m+1) (show t+1 ≤ 2*t by omega)
    unfold a k
    linarith only [first,more]
  refine ⟨a,?_,?_⟩
  · apply le_trans _ (hb j lo).le
    have h2 : a ≤ k*t^2 := h1.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    have h3 := Nat.pow_le_pow_left h1 2
    change a + 3*a*a ≤ (k+3*k^2)*t^2
    linarith only [h2,h3]
  · have first : 64*c < 2^(c+6) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n:=c)) (by decide)
    have extra : j ≤ 2^(t+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    unfold a
    rw [pow_add _ (c+6),mul_comm (m+1),pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right first (pow_pos (by omega : 0 < j) _)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left extra _))

/-- The quantifier over screens comes after the threshold. -/
theorem uniform_errors (c m : ℕ) :
    ∃ B, ∀ X ≥ B, ∀ s, usesTwo s →
      (Nat.log 2 X)^m * (2*(errs s (2*X+2)).card) * c < X := by
  obtain ⟨J,h⟩ := choose_height c m
  refine ⟨max 4 (2^J),fun X hx s test => ?_⟩
  obtain ⟨xl,xj⟩ := max_le_iff.mp hx
  let j := Nat.log 2 X
  have jp : 2 ≤ j := Nat.le_log_of_pow_le (by decide) xl
  obtain ⟨a,room,gain⟩ := h j (Nat.le_log_of_pow_le (by decide) xj)
  have small : 2^(a+3*a*a) ≤ 2*X+2 := (Nat.pow_le_pow_right (by decide : 0 < 2) room).trans
    ((Nat.pow_log_le_self _ (by omega : X ≠ 0)).trans (by omega))
  have big : 2*X+2 ≤ 2^(j+2) := by
    have q : X < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ _ (j+1)]; omega
  have cert : 2^a*(2*(errs s (2*X+2)).card) ≤ (4*(j+2)+8)*(2*X+2) := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (bound test small big)).trans_eq (by ring)
  have cost : 2^a*(2*(errs s (2*X+2)).card) ≤ 64*j*X := by
    apply cert.trans
    apply (Nat.mul_le_mul (show 4*(j+2)+8 ≤ 16*j by omega) (show 2*X+2 ≤ 4*X by omega)).trans
    exact le_of_eq (by ring)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
  calc
    _ = j^m * (2^a*(2*(errs s (2*X+2)).card)) * c := by unfold j; ring
    _ ≤ j^m * (64*j*X) * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost)
    _ = 64*c*j^(m+1)*X := by rw [pow_succ]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right gain (by omega)

theorem uniform (c m : ℕ) :
    ∃ B, ∀ X ≥ B, ∀ s, usesTwo s →
      (Nat.log 2 X)^m * (pairCount X s - T X) * c < X := by
  obtain ⟨b,h⟩ := uniform_errors c m
  refine ⟨max b 3,fun X hx s ht => ?_⟩
  obtain ⟨r,l⟩ := max_le_iff.mp hx
  exact lt_of_le_of_lt (Nat.mul_le_mul_right c (Nat.mul_le_mul_left _
    (Nat.sub_le_iff_le_add'.mpr (pair_bounds l s).2))) (h X r s ht)

def measured (s : ℕ → Screen) (X : ℕ) := pairCount X (s X)

theorem equivalent (s : ℕ → Screen) (ok : ∀ᶠ X in atTop, usesTwo (s X))
    (m : ℕ) (L : ℝ) :
    Tendsto (normalized m (measured s)) atTop (𝓝 L) ↔
    Tendsto (normalized m T) atTop (𝓝 L) := by
  have err : Tendsto (fun X => normalized m (measured s) X - normalized m T X)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε ep
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt ep
    obtain ⟨B,h⟩ := uniform (n+1) m
    filter_upwards [ok,eventually_ge_atTop B,eventually_ge_atTop 3] with X ht hb hx
    have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
    have cap := (pair_bounds hx (s X)).1
    have rel : normalized m (measured s) X - normalized m T X =
        ((Nat.log 2 X : ℕ) : ℝ)^m * ((pairCount X (s X)-T X : ℕ) : ℝ) / (X:ℝ) := by
      rw [Nat.cast_sub cap]
      unfold normalized measured
      ring
    rw [Real.dist_eq, sub_zero, rel, abs_of_nonneg (by positivity)]
    apply lt_trans _ hn
    rw [div_lt_div_iff₀ xp (by positivity),one_mul]
    exact_mod_cast h X hb _ ht
  constructor
  · intro u
    simpa using u.sub err
  · intro u
    simpa using err.add u

theorem finish (c m : ℕ) (many : ∀ B : ℕ, ∃ X > B, ∃ s : Screen,
    usesTwo s ∧ X ≤ (Nat.log 2 X)^m * pairCount X s * c) :
    PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨b,h⟩ := uniform c m
  apply TwinClosure.close
  intro B
  obtain ⟨X,hx,s,ht,lower⟩ := many (max B b)
  obtain ⟨hb,lg⟩ := max_lt_iff.mp hx
  refine ⟨X,hb,(TwinClosure.gap_iff X).mpr ?_⟩
  by_contra! zero
  have e := h X lg.le s ht
  rw [Nat.eq_zero_of_le_zero zero,Nat.sub_zero] at e
  exact lower.not_gt e

theorem plain (c m : ℕ) (many : ∀ B : ℕ, ∃ X > B,
    X ≤ (Nat.log 2 X)^m * pairCount X (fermat 2) * c) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply finish c m
  intro B
  obtain ⟨X,hx,h⟩ := many B
  exact ⟨X,hx,fermat 2,just_two,h⟩

#print axioms uniform
#print axioms equivalent
#print axioms plain
end
end SingleBase
