import ChenUpperFactor

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
noncomputable section

variable {a : ℝ} {X Q q : ℕ}

def hits (X Q q : ℕ) :=
  (rows X Q (base X)).filter (fun p => q ∣ (p+2)/Q)

theorem hits_sub (w : a ≤ 0.1) :
    hits X Q q ⊆ rows X (Q*q) (cutoff X a) := by
  intro p m
  obtain ⟨j,t⟩ := mem_filter.mp m
  obtain ⟨hp,d,v⟩ := mem_filter.mp j
  have e : Q*q ∣ p+2 := by
    have y := mul_dvd_mul_left Q t
    rwa [Nat.mul_div_cancel' d] at y
  refine mem_filter.mpr ⟨hp,e,?_⟩
  rw [←Nat.div_div_eq_div_mul]
  apply Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd t)
  rw [modulus,Nat.coprime_prod_left_iff] at v ⊢
  intro b i
  obtain ⟨g,l,r⟩ := (Barrier.head_iff (ep X a).le).mp i
  exact v b ((Barrier.head_iff (ep X 0.1).le).mpr
    ⟨g,l.trans (Real.rpow_le_rpow_of_exponent_le (yp X).le w),r⟩)

def charge (X q : ℕ) := profile (atLog X q) / q

theorem unit_bill : ∀ᶠ X : ℕ in atTop, ∀ q ∈ medium X,
    ∀ Q : ℕ, 0 < Q → Odd Q → small Q X →
    ((hits X Q q).card:ℝ) ≤
      1.00018 * multiplier * forecast X * price Q * charge X q + bill X (Q*q) := by
  let a : ℝ := 0.1
  have w : 0.00002 ≤ a := by norm_num [a]
  have b : a ≤ 0.1 := le_rfl
  have wp : 0 < a := by norm_num [a]
  filter_upwards [upper_rosser wp,factor_price,support,eventually_gt_atTop 1,
    (growth (by norm_num : (0:ℝ)<0.1)).eventually (eventually_ge_atTop 1000001)]
    with X t k e x y
  intro q m Q u o v
  obtain ⟨pr,m1,m2⟩ := band_mem.mp m
  have pf := profile_pos m1.le m2
  have l : 1.5 ≤ depth X q a := by unfold H at m2;rw [depth,le_div_iff₀ wp];unfold a;linarith
  have r : depth X q a ≤ 4 := by rw [depth,div_le_iff₀ wp];unfold a;linarith
  have i := inside w (by omega) o v
  have h := good X a
  have bq := (lt_log pr.pos).mp m1
  have hl : (1000001:ℝ) < q := y.trans_lt bq
  have j : q ∉ cutoff X a := fun g => not_lt.mpr
    (((Barrier.head_iff (ep X a).le).mp g).2.1.trans (Real.rpow_le_rpow_of_exponent_le
      (yp X).le b)) bq
  have qua : Odd q := pr.odd_of_ne_two (by intro a;rw [a] at hl; norm_num at hl)
  have fij (d : ℕ) (a1 : d < cap X q) : ((Q*q:ℕ):ℝ)*d ≤ (X:ℝ)^(0.499999:ℝ) := by
    have z := (Nat.cast_le.mpr (Nat.le_of_lt_succ a1)).trans
      (Nat.floor_le (div_nonneg (ep X 0.499975).le (Nat.cast_nonneg q)))
    rw [Nat.cast_mul,mul_assoc,mul_comm (q:ℝ)]
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ (Nat.cast_pos.mpr pr.pos)).mp z)
      (Nat.cast_nonneg _)).trans (e Q v)
  have np : 0 < Q*q := Nat.mul_pos u pr.pos
  have err : |noise X (Q*q) (cutoff X a) (pos X q a)| ≤ bill X (Q*q) :=
    local_error h np (o.mul qua) (by omega) fij (upperRosserWeight_hasUpperLevelSupport _ _)
      (abs_upperRosserWeight_le_one _ _)
  obtain ⟨c,g⟩ := cap_cut pr.pos wp l
  have y1 := upper X np h c g
  rw [expansion h] at y1
  refine (Nat.cast_le.mpr (card_le_card (hits_sub b))).trans (y1.trans
    (add_le_add ?_ ((le_abs_self _).trans err)))
  have ub := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (t q pr.pos l r (Q*q)) (Nat.cast_nonneg (α:=ℝ) (primes X).card))
    (Nat.cast_nonneg (α:=ℝ) (Q*q).totient)
  refine ub.trans ?_
  have v1 : 0 ≤ price Q := (by positivity : (0:ℝ) ≤ 1 / Q).trans (price_ge (h.sub i) u)
  have f : 0 < (q:ℝ)-1 := by linarith
  have p : 0 < (q:ℝ) := by linarith
  have mp : 0 < multiplier := by unfold multiplier;positivity
  have fp := Moving.positive x
  rw [show ∀ t b c d : ℝ, t*b*c/d = t*(b/d)*c by intros;ring,euler_extra h u i pr j]
  let s := depth X q a
  calc
    _ = factor s * mass X a * price Q / (q-1) := by
      unfold mass Barrier.W cutoff s
      ring
    _ ≤ 1.00017 * multiplier * profile (atLog X q) * forecast X * price Q / (q-1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (k q m) v1) f.le
    _ = 1.00017/(q-1) * (multiplier * forecast X * price Q * profile (atLog X q)) := by ring
    _ ≤ 1.00018/q * (multiplier * forecast X * price Q * profile (atLog X q)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_div_iff₀ f p]
      linarith
    _ = _ := by unfold charge;ring

#print axioms hits_sub
#print axioms unit_bill
end
end GapTwo.Chen
