module
public import Strip.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Factor a candidate and locate the smaller prime on the logarithmic
scale. The cover deliberately permits q > r near the upper boundary. -/
namespace Strip
open Finset ArithmeticFunction Real Filter Classical
noncomputable section

def a : ℝ := 99/200
def factors (X : ℕ) (b : ℝ) := (Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊).filter Nat.Prime
def bot (X m : ℕ) := ((X:ℝ)+2)/m
def top (X m : ℕ) := (2*(X:ℝ)+2)/m
def slice (X m : ℕ) := (Ioc ⌊bot X m⌋₊ ⌊top X m⌋₊).filter Nat.Prime

theorem extract_pair {n : ℕ} (hn : 2 ≤ n) (h : cardFactors n = 2) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ q = n.minFac ∧ q*r = n := by
  let q := n.minFac
  let r := n/q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have mul : q*r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hr : r ≠ 0 := by intro e; rw [e,mul_zero] at mul; omega
  have prime : r.Prime := by
    rw [← mul,cardFactors_mul hq.ne_zero hr,cardFactors_apply_prime hq] at h
    exact cardFactors_eq_one_iff_prime.mp (by omega)
  exact ⟨q,r,hq,prime,Nat.minFac_le_of_dvd prime.two_le ⟨q,(mul_comm r q).trans mul |>.symm⟩,
    rfl,mul⟩

theorem tendsto_power {d : ℝ} (p : 0 < d) :
    Tendsto (fun X : ℕ => (X:ℝ)^d) atTop atTop :=
  (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop

theorem power_gap {s t C : ℝ} (st : s < t) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^s ≤ (X:ℝ)^t := by
  filter_upwards [(tendsto_power (sub_pos.mpr st)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with X h x
  rw [Real.rpow_sub (by positivity)] at h
  exact (le_div_iff₀ (by positivity)).mp h

variable {X m p r : ℕ} {b : ℝ}

theorem factor_iff : m ∈ factors X b ↔
    (X:ℝ)^a < m ∧ (m:ℝ) ≤ (X:ℝ)^b ∧ m.Prime := by
  rw [factors,mem_filter,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity),
    and_assoc]

theorem slice_iff (hm : 0 < m) : r ∈ slice X m ↔
    X+2 < m*r ∧ m*r ≤ 2*X+2 ∧ r.Prime := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have hb : 0 ≤ bot X m := by unfold bot; positivity
  have ht : 0 ≤ top X m := by unfold top; positivity
  rw [slice,mem_filter,mem_Ioc,Nat.floor_lt hb,Nat.le_floor_iff ht,bot,top,
    div_lt_iff₀' h,le_div_iff₀' h,and_assoc]
  norm_cast

theorem smaller {n : ℕ} (h : X < n) (p : n^99 ≤ m^200) :
    (X:ℝ)^a < m := by
  have h' : X^99 < m^200 := (Nat.pow_lt_pow_left h (by decide : 99 ≠ 0)).trans_le p
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (200:ℕ) ≠ 0)).mp
  rw [←Real.rpow_mul_natCast (by positivity), show a * ((200:ℕ):ℝ) = ((99:ℕ):ℝ) by
    norm_num [a], Real.rpow_natCast]
  exact_mod_cast h'

theorem upper (hb : 1/2 < b) : ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, m^2 ≤ 2*X+2 → (m:ℝ) ≤ (X:ℝ)^b := by
  have d : (1:ℝ) < b*↑(2:ℕ) := by push_cast; linarith
  filter_upwards [power_gap (C:=3) d,eventually_ge_atTop 2] with X h x
  intro m m2
  rw [Real.rpow_one,Real.rpow_mul_natCast (by positivity)] at h
  have h' : (m:ℝ)^2 ≤ 3*X := by exact_mod_cast (by omega : m^2 ≤ 3*X)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    (h'.trans h)

theorem covered (hb : 1/2 < b) : ∀ᶠ X : ℕ in atTop,
    ∀ p ∈ rows X, ∃ m ∈ factors X b, ∃ r ∈ slice X m, m*r = p+2 := by
  filter_upwards [upper hb] with X u
  intro p h
  obtain ⟨s,hc⟩ := mem_filter.mp h
  obtain ⟨ip,_,k⟩ := mem_filter.mp s
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp ip).1
  obtain ⟨m,r,pm,pr,le,key,eq⟩ := extract_pair (by omega : 2 ≤ p+2) k
  have mm : m^2 ≤ 2*X+2 :=
    calc m^2 = m*m := sq _
         _ ≤ m*r := Nat.mul_le_mul_left _ le
         _ ≤ _ := by omega
  change (p+2)^99 ≤ (p+2).minFac^200 at hc
  rw [←key] at hc
  exact ⟨m,factor_iff.mpr ⟨smaller (by omega : X < p+2) hc,u m mm,pm⟩,r,
    (slice_iff pm.pos).mpr ⟨by omega,by omega,pr⟩,eq⟩

#print axioms covered
end
end Strip
