import BrunSample

namespace PrimeWindows.Brun.Sample
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19 Compensated
/-- Keep the compensation model but allow four layers. Two suffice
for a collection of buckets followed by a single total. -/
def Four : Prop := ∃ (xs : List ℝ) (k : ℕ) (y : ℝ),
    xs.Perm (pairs (10^17)) ∧ k ≤ 4 ∧ Layer k xs y ∧
    |y-1.8347006694414| ≤ 1/10^13

private theorem printed {t y : ℝ} (r : |y-1.8347006694414| ≤ 1/10^13)
    (g : |y-t| ≤ 53/10^15*t) :
    1.8347006694412 < t ∧ t < 1.8347006694416 := by
  constructor <;> linarith only [abs_le.mp r,abs_le.mp g]

theorem accurate (h : Four) :
    1.8347006694412 < partialSum (10^17) ∧ partialSum (10^17) < 1.8347006694416 := by
  obtain ⟨xs,k,y,perm,n,p,r⟩ := h
  have d := stable p (by omega)
  rw [perm.sum_eq,pairs_sum] at d
  have z : allowance k ≤ 53/10^15 := by
    unfold allowance
    linarith only [show (k:ℝ) ≤ 4 by exact_mod_cast n]
  exact printed r (d.2.trans (mul_le_mul_of_nonneg_right z d.1))

def oneSided (s : Book) (m : ℕ) : Prop :=
  ∃ f : Pick, Uses f (expand s) ∧ sumOf f (expand s) ≤ m

theorem segment_bound {s : Book} {u v a b l h m : ℕ}
    (c : Checked u v s a b l h) (g : 0 < u) (z : oneSided s m) :
    (l:ℝ) ≤ K*((u:ℝ)^2 * (partialSum b-partialSum a) + m) := by
  obtain ⟨f,q,t⟩ := z
  exact (payment c q g).trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (Nat.cast_le.mpr t)) (Nat.cast_nonneg _))

def enough (r : ℝ) (a b : ℕ) : Prop :=
  (10:ℝ)^30*r +
    ((first.lowCharge:ℝ)-K*a)/(first.u:ℝ)^2 +
    ((second.lowCharge:ℝ)-K*b)/(second.u:ℝ)^2 >
    1841801697048960000000000000000

private theorem settle {p a b t i j s w u v : ℝ}
    (low : t ≤ p) (U : 0 < u) (V : 0 < v)
    (h : s ≤ 10^30*(u^2*(a-p)+i)) (k : w ≤ 10^30*(v^2*(b-a)+j))
    (g : 10^30*t + (s-10^30*i)/u^2 + (w-10^30*j)/v^2 >
      1841801697048960000000000000000) :
    1.84180169704896 < b := by
  have H : (s-10^30*i)/u^2 ≤ 10^30*(a-p) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h]
  have J : (w-10^30*j)/v^2 ≤ 10^30*(b-a) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [k]
  linarith only [low,H,J,g]

theorem below {s t : Book} (v : FirstVerified s) (w : SecondVerified t)
    {r : ℝ} {a b : ℕ} (low : r ≤ partialSum (10^17))
    (x : oneSided s a) (y : oneSided t b) (pay : enough r a b) :
    1.84180169704896 < brun :=
  by
    have ext := includes (10^19)
    have l := segment_bound v (by decide) x
    have h := segment_bound w (by decide) y
    simp only [enough,first,second,K,Nat.cast_pow,Nat.cast_ofNat] at l h pay
    generalize partialSum (10^17) = X at low l
    generalize partialSum (10^18) = Y at l h
    generalize partialSum (10^19) = Z at h ext
    generalize brun = B at ext ⊢
    exact (settle low (by norm_num) (by norm_num) l h pay).trans_le ext

theorem ten_digits (p : Four)
    (x : oneSided dFull0 (7790106476*10^23)) (y : oneSided dFull1 (6982857338*10^25)) :
    1.84180169704896 < brun :=
  by
    have h := accurate p
    have z : 1.8347006694412 ≤ partialSum (10^17) := by
      generalize partialSum (10^17) = A at h ⊢
      exact h.1.le
    exact @below dFull0 dFull1 okFull0 okFull1 1.8347006694412 _ _ z x y
      (by norm_num [enough,first,second,K])

theorem twelve_digits (p : Prefix17)
    (x : oneSided dFull0 (779010647594*10^21)) (y : oneSided dFull1 (698285733749*10^23)) :
    1.84180169704896 < brun :=
  @below dFull0 dFull1 okFull0 okFull1 (1834700669441/10^12) _ _ p.1 x y (by norm_num [enough,first,second,K])

#print axioms below
#print axioms ten_digits
#print axioms twelve_digits

end
end PrimeWindows.Brun.Sample
