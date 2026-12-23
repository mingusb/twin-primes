import ProductScale

/-! For any positive s, testing the prime bases through floor(log₂ X)^(4s+4)
leaves fewer than X^((s+1)/(2s+1)) false positives for sufficiently large X.
The exponent approaches one half. The proof bounds only the error.
It does not supply a lower bound for the number of survivors. -/
namespace ShiftTest.Facts.Products
noncomputable section
variable {s X : ℕ}

theorem Scale.exp_ge (z : Scale s X) : 2 ≤ z.exponent := by
  have a : 2 ≤ degree s-2 := by unfold degree; omega
  have mt := z.mlo
  have tt : 0 < z.t := lt_of_lt_of_le (by unfold depth; omega) z.tlo
  exact (a.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < z.m))).trans
    (Nat.le_mul_of_pos_right _ tt)

def Scale.D (z : Scale s X) := 2^(z.exponent-2)

theorem Scale.exactD (z : Scale s X) : 4*z.D = 2^z.exponent := by
  unfold D
  rw [show (4:ℕ) = 2^2 by decide,← pow_add,Nat.add_sub_of_le z.exp_ge]

def Scale.certificate (z : Scale s X) : Certificate X (table s X) where
  D := z.D
  K := z.K
  positive := by unfold D; positivity
  enough := by
    have : 0 < z.D := by unfold D; positivity
    exact lt_of_lt_of_le (by rw [← z.exactD]; omega) z.growth
  fits := by
    have big : 2*X+2 ≤ 2*2^z.K := by have := z.cover; omega
    have sqr : 2^z.K ≤ (2^z.K)^2 := Nat.le_self_pow (by decide) _
    have four : 2 < (2*(z.D+1))^2 := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_left (by omega) _)
    exact big.trans_lt ((Nat.mul_lt_mul_of_pos_right four (by positivity : 0 < 2^z.K)).trans_le
      (Nat.mul_le_mul_left _ sqr))

theorem Scale.exponent_room (z : Scale s X) :
    2*z.m*depth s + (2*degree s*z.m*(z.t+1))*s ≤ z.exponent*depth s := by
  have enough := Nat.mul_le_mul_left (2*z.m) z.tlo
  have eq : degree s - 2 = 4*s+2 := by unfold degree; omega
  unfold exponent
  rw [eq]
  unfold degree depth at *
  linarith only [enough]

theorem Scale.cost_power (z : Scale s X) (hs : 0 < s) (hx : 0 < X) :
    z.certificate.cost^(depth s) < X^(s+1) := by
  have cm : 2^z.exponent * z.certificate.cost ≤ 2^(2*z.m) * X := by
    rw [← z.exactD]
    change 4*z.D * (z.K*(2*X+2)/(4*z.D)) ≤ _
    calc
      _ ≤ z.K*(2*X+2) := Nat.mul_div_le _ _
      _ ≤ z.K*(4*X) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*z.K*X := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ z.overhead
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(z.exponent*depth s))
  calc
    _ = (2^z.exponent*z.certificate.cost)^depth s := by rw [mul_pow,pow_mul]
    _ ≤ (2^(2*z.m)*X)^depth s := Nat.pow_le_pow_left cm _
    _ = 2^(2*z.m*depth s) * X^s * X^(s+1) := by
      rw [mul_pow,← pow_mul,mul_assoc _ (X^s),← pow_add,show s+(s+1)=depth s by unfold depth;omega]
    _ < 2^(2*z.m*depth s) * (2^(2*degree s*z.m*(z.t+1)))^s * X^(s+1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left z.hi hs.ne') (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) z.exponent_room)

theorem large_interval {s X : ℕ} (hx : cutoff s ≤ X) :
    3 ≤ X := by
  have g : 2 ≤ 2^(2*degree s) := by
    exact Nat.one_lt_pow (by unfold degree; omega) (by decide)
  exact (show 3 ≤ 2^2 by decide).trans ((Nat.pow_le_pow_right (by decide) g).trans hx)

/-- Uniform in X. The evaluator may add arbitrary extra bases. -/
theorem error_power (hs : 0 < s) (hx : cutoff s ≤ X) {bs : List ℕ}
    (covers : (table s X).toFinset ⊆ bs.toFinset) :
    (mistakes X bs).card^(2*s+1) < X^(s+1) := by
  obtain ⟨z⟩ := scale_exists hs hx
  have x := large_interval hx
  have upper := (z.certificate.extend covers).limit x
  exact (Nat.pow_le_pow_left upper _).trans_lt (z.cost_power hs (by omega))

theorem two_thirds (hx : cutoff 1 ≤ X) :
    (mistakes X (table 1 X)).card^3 < X^2 :=
  error_power (s:=1) (by decide) hx (Finset.Subset.refl _)

/-- This is the missing distribution statement, with no external error hypothesis. -/
theorem from_many (s : ℕ) (hs : 0 < s)
    (h : ∀ B, ∃ X > B, X^(s+1) ≤ (passes X (table s X)).card^(2*s+1)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro B
  obtain ⟨X,lo,high⟩ := h (max B (cutoff s))
  have e := error_power hs (show cutoff s ≤ X by omega) (Finset.Subset.refl _)
  refine ⟨X,by omega,(TwinClosure.gap_iff X).mpr ?_⟩
  by_contra! zero
  have eq := balance X (table s X)
  rw [show T X = 0 by omega,zero_add] at eq
  rw [eq] at e
  exact e.not_ge high

#print axioms error_power
#print axioms two_thirds
#print axioms from_many
end
end ShiftTest.Facts.Products
