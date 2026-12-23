module
public import GapSlotLimit
public import BrunWidth
public import RegionCompare
public import Lean

@[expose] public section


/-! Export closed arithmetic expressions. No evaluation of propositions and
no proof objects are needed by the static site. Unknown operations fail closed. -/
open Lean Elab Command
open PrimeWindows PrimeWindows.Gap PrimeWindows.Gap.Progression
namespace Calculator
noncomputable section

def score (p d : ℝ) := 10^6 * ((p-Bare.ε)/(d+Bare.ε)-1)
def margin (p d c : ℝ) := 10^6 * ((p-d-2*Bare.ε)/c-6*Flanks.tol)
def originalLoss (ppm : ℝ) := 1 - ppm / (10^6 * 0.815157)
def headroom (m cap kept : ℝ) := m*(1024/1025)^2*kept-cap-0.00001
def upper (k pair : ℝ) := (27.4829+0.016609302)/(5*1.781072415)+k*0.195422655864/5
  -2/5*(0.02495757+0.0384326128+0.008069424+pair)+1/10^10
def pool (k six layer : ℝ) := (9.071562649+0.00809441231+six-k*(3.964504662/3.26566)+layer)/4
def keep (pool k toll : ℝ) := pool-k*toll
def pair := (0.0175:ℝ)/0.008639*(0.264-0.24589)*(0.163-0.12313)
def width (lo hi : ℝ) := hi-lo
def full (hi overlap tail : ℝ) := hi-overlap+tail
def density (D r : ℕ) := D/(r-1)
def openSlots (c n k : ℕ) := c + n*k
def reserve (c n k : ℕ) := c + 2*n*k-1
def spectrum (D start : ℕ) := start+3*((D-252)/210)+((D-252)%210)/156
def relaxed (m t : ℝ) := m*18730/18731-18731*t
def weighted (paid b slots : ℝ) := min paid (b*slots)
def falsePartners (j : ℕ) := (5:ℝ)*2^(13*j)/(16*j)
def floorRatio (cost budget : ℝ) := cost/budget
def six (a d : ℕ) := 6*a*d
def check2 : ℝ := 4/(5*2^64)
def packed (E D : ℝ) := E*D


/-- Inverse bounds for the window comparison, in units of forecast y. -/
def gain (m : ℝ) := m*(1024/1025)^2
def needSupply (m a r : ℝ) := (a+0.00001+r)/gain m
def needScale (a c r : ℝ) := (a+0.00001+r)/((1024/1025)^2*c)
def needCap (m c r : ℝ) := gain m*c-0.00001-r
def stripDebit (k : ℝ) := k*0.287682073
def fromPool (l k : ℝ) := l-stripDebit k

section Targets
open PrimeWindows.Benchmark Real Filter

theorem supply_iff {m a c r : ℝ} (pos : 0 < m) :
    r < headroom m a c ↔ needSupply m a r < c := by
  rw [needSupply, div_lt_iff₀ (show 0 < gain m by unfold gain; positivity)]
  unfold headroom gain
  constructor <;> intro h <;> linarith

theorem scale_iff {m a c r : ℝ} (pos : 0 < c) :
    r < headroom m a c ↔ needScale a c r < m := by
  rw [needScale, div_lt_iff₀ (by positivity)]
  unfold headroom
  constructor <;> intro h <;> linarith

theorem cap_iff {m a c r : ℝ} :
    r < headroom m a c ↔ a < needCap m c r := by
  unfold headroom needCap gain
  constructor <;> intro h <;> linarith

theorem from_pool {l k c : ℝ} (s : LargePool l) (fee : StripPrice 3 4 k)
    (pos : 0 < k) (le : c ≤ fromPool l k) : SmallPool c := by
  apply PrimeWindows.PairBand.pool_bound s fee
  unfold fromPool stripDebit at le
  linarith only [le, mul_lt_mul_of_pos_left PrimeWindows.Benchmark.ratio34 pos]

/-- A crude but uniform lower estimate. No empirical approximation of H is needed. -/
theorem dyadic {k y : ℕ} (hy : 1 < y) (lo : (2^21)^k ≤ y)
    (hi : y < (2^21)^(k+1)) : (2^k:ℝ)^19 / 441 ≤ forecast y := by
  have h : (1:ℝ) < y := by exact_mod_cast hy
  have u : (y:ℝ) ≤ ((2:ℝ)^21)^(k+1) := by exact_mod_cast hi.le
  have l : ((2:ℝ)^21)^k ≤ (y:ℝ) := by exact_mod_cast lo
  have p := Real.log_pos h
  have t : ((k:ℝ)+1) ≤ (2:ℝ)^k := by
    exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  have b := Real.log_le_log (by linarith : 0 < (y:ℝ)) u
  rw [Real.log_pow, Real.log_pow] at b
  push_cast at b
  have lb : Real.log y ≤ 21 * (2:ℝ)^k := by
    have cheap := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) (by positivity : 0 ≤ (k:ℝ)+1)
    linarith only [b,t,cheap]
  apply le_trans _ (PrimeWindows.Benchmark.scale y)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2^k:ℝ)^19 / 441 * (21 * (2:ℝ)^k)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le lb 2) (by positivity)
    _ = ((2:ℝ)^21)^k := by rw [← pow_mul (2:ℝ) 21 k, mul_comm 21 k, pow_mul]; ring
    _ ≤ _ := l

/-- At all sufficiently large y we can pay the *positive* explicit I15
    bound out of any fixed positive fraction of H(y), even for x = 16y. -/
theorem small_errors {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ y : ℕ in atTop, ∃ j : ℕ, 15 ≤ j ∧ 16*y+2 ≤ (2^j)^21 ∧
      5*(2^j:ℝ)^13/(16*j) < δ * forecast y := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((441*5*(4:ℝ)^13)/δ)
  rw [div_lt_iff₀ pos] at hn
  filter_upwards [eventually_ge_atTop ((2^21:ℕ)^(n+15)),eventually_gt_atTop 1] with y hy hb
  let k := Nat.log (2^21) y
  have hk : n+15 ≤ k := Nat.le_log_of_pow_le (by decide) hy
  have lo : (2^21)^k ≤ y := Nat.pow_log_le_self _ (by omega)
  have hi : y < (2^21)^(k+1) := Nat.lt_pow_succ_log_self (by decide) y
  refine ⟨k+2,by omega,?_,?_⟩
  · rw [← pow_mul, mul_comm (k+2) 21, pow_mul, show k+2 = (k+1)+1 by omega,pow_succ]
    change y < 2097152^(k+1) at hi
    change 16*y+2 ≤ 2097152^(k+1)*2097152
    omega
  have nk : (n:ℝ) ≤ ((2:ℝ)^k)^6 := by
    have a : (n:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show n ≤ 2^k by
      have l : k < 2^k := Nat.lt_two_pow_self
      omega)
    exact a.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 6 ≠ 0))
  calc
    _ ≤ 5*((2:ℝ)^(k+2))^13 :=
      div_le_self (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
    _ = (441*5*(4:ℝ)^13) * ((2^k:ℝ)^13/441) := by rw [pow_add]; ring
    _ < ((2^k:ℝ)^6 * δ) * ((2^k:ℝ)^13/441) := by
      exact mul_lt_mul_of_pos_right (hn.trans_le (mul_le_mul_of_nonneg_right nk pos.le)) (by positivity)
    _ = δ * ((2^k:ℝ)^19/441) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic hb lo hi) pos.le

/-- A target is an estimate that still requires a proof on arbitrarily
    late windows. Algebraic feasibility alone does not supply it. -/
def Rejections (m : ℕ) (r : ℝ) : Prop :=
  ∀ B : ℕ, ∃ y > B, (eliminated (m*y) [2,3] : ℝ) ≤ r * forecast y

set_option exponentiation.threshold 8192 in
theorem window {m : ℕ} {a c r : ℝ} (lo : 2 ≤ m) (hi : m ≤ 16)
    (top : CountLimit a) (supply : SmallPool c) (hc : 0 ≤ c)
    (room : r < headroom m a c) (rejected : Rejections m r) :
    PaperLib.Nat.TwinPrimeConjecture := by
  refine solve_quarter top supply (by norm_num : (0:ℝ) < 0.00001) ?_
  intro B
  obtain ⟨n,hn⟩ := eventually_atTop.mp (small_errors (sub_pos.mpr room))
  obtain ⟨y,hy,few⟩ := rejected (max B (max n (2^4096)))
  have big : 2^4096 ≤ y := le_trans (le_max_right _ _) ((le_max_right _ _).trans hy.le)
  obtain ⟨j,hj,cap,cheap⟩ := hn y (le_trans (le_max_left _ _) ((le_max_right _ _).trans hy.le))
  have hy' : 0 < y := Nat.zero_lt_of_lt hy
  have diff : y < m*y := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < m from lo) hy'
  refine ⟨m*y,y,j,(le_max_left _ _).trans_lt hy,diff,hj,
    (Nat.add_le_add_right (Nat.mul_le_mul_right y hi) _).trans cap,?_⟩
  have ratio := mul_le_mul_of_nonneg_left (rate16 big (by omega : 1 ≤ m) hi) hc
  rw [div_eq_mul_inv (m:ℝ), ← inv_pow, inv_div] at ratio
  unfold headroom at cheap
  apply lt_of_lt_of_le _ ratio
  linarith only [cheap,few]

/-- No multiplier or twin-count ceiling is needed if the rejected
    fraction can be controlled directly in units of H(x). -/
theorem direct {c r : ℝ} (supply : SmallPool c)
    (room : r < c) (rejected : Rejections 1 r) :
    PaperLib.Nat.TwinPrimeConjecture := by
  let δ := (c-r)/2
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨n,hn⟩ := eventually_atTop.mp (small_errors pos)
  obtain ⟨b,hb⟩ := eventually_atTop.mp supply
  rw [TwinSpecification.unbounded]
  intro B
  obtain ⟨d,hd⟩ := exists_nat_gt (441 * primeCount B / δ)
  rw [div_lt_iff₀ pos] at hd
  obtain ⟨x,hx,few⟩ := rejected (max (n+b+2) ((2^21)^d))
  rw [one_mul] at few
  have left := (le_max_left _ _).trans_lt hx
  obtain ⟨j,hj,cap,cheap⟩ := hn x (by omega)
  let k := Nat.log (2^21) x
  have dk : d ≤ k := Nat.le_log_of_pow_le (by decide) ((le_max_right _ _).trans hx.le)
  have lo : (2^21)^k ≤ x := Nat.pow_log_le_self _ (by omega)
  have hi : x < (2^21)^(k+1) := Nat.lt_pow_succ_log_self (by decide) x
  have dw : (d:ℝ) ≤ ((2:ℝ)^k)^19 := by
    have a : (d:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show d ≤ 2^k by
      have l : k < 2^k := Nat.lt_two_pow_self
      omega)
    exact a.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 19 ≠ 0))
  have large : primeCount B < δ*forecast x := by
    have h := mul_le_mul_of_nonneg_left (dyadic (by omega) lo hi) pos.le
    have e := mul_le_mul_of_nonneg_right dw pos.le
    linarith only [hd,e,h]
  have low := combine_quarter hj (x:=x) (by omega) (bs:=[2,3]) (by simp) (by simp)
    few (hb x (by omega))
  obtain ⟨p,inside,gt⟩ := extract low (le_refl (primeCount B))
    (by unfold δ at large cheap; linarith only [cheap,large])
  exact ⟨p,gt,(Finset.mem_filter.mp inside).2⟩

/-- Convert a lower rate for rejections through x into a constraint on
a proposed budget at x=my, using the actual asymptotic ratio H(my)/H(y). -/
theorem rejection_rate {m : ℕ} {r t : ℝ} (lo : 1 ≤ m) (hr : 0 ≤ r)
    (rejected : Rejections m r)
    (floor : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (t-η)*forecast x ≤ (eliminated x [2,3] : ℝ)) : m*t ≤ r := by
  have mp : (0:ℝ) < m := by exact_mod_cast lo
  by_contra! deficit
  let δ := (m * (t) - r)/((m:ℝ)+1)
  have dp : 0 < δ := div_pos (sub_pos.mpr deficit) (by positivity)
  let η := δ/2
  have ep : 0 < η := by unfold η; positivity
  have more : r+η < m*(t-η) := by
    have e : δ*((m:ℝ)+1) = m*(t)-r := div_mul_cancel₀ _ (by positivity)
    unfold η
    linarith only [e,deficit]
  let z := m*(t-η)/(r+η)
  have hz : 1 < z := (one_lt_div (by positivity)).mpr more
  have sq : (√z)^2 = z := Real.sq_sqrt (by linarith)
  have ht : 1 < √z := by nlinarith only [Real.sqrt_nonneg z,sq,hz]
  have rt : 0 < t-η := pos_of_mul_pos_right (by linarith only [more,hr,ep] :
    0 < (m:ℝ)*(t-η)) mp.le
  have logged : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := eventually_atTop.mp (logged.eventually
    (eventually_ge_atTop (Real.log m/(√z-1))))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (floor η ep)
  obtain ⟨y,hy,few⟩ := rejected (n+b+1)
  have yp : 1 < y := by omega
  have yp' : (0:ℝ) < y := by exact_mod_cast show 0 < y by omega
  have xy : y ≤ m*y := by simpa using Nat.mul_le_mul_right y lo
  have logs : Real.log ((m*y:ℕ):ℝ) ≤ √z*Real.log y := by
    rw [Nat.cast_mul,Real.log_mul mp.ne' yp'.ne']
    linarith only [(div_le_iff₀ (sub_pos.mpr ht)).mp (hn y (by omega))]
  have ratio := rate_floor (yp.trans_le xy) yp (Nat.cast_mul m y)
    (zero_lt_one.trans ht) logs
  rw [sq] at ratio
  have cancel : (t-η)*((m:ℝ)/z) = r+η := by
    unfold z
    field_simp
  have rl := mul_le_mul_of_nonneg_left ratio rt.le
  rw [← mul_assoc,cancel] at rl
  have pos := mul_pos ep (forecast_gt yp)
  linarith only [rl, hb (m*y) (by omega), few, pos]

/-- Do not suggest mutually inconsistent estimates. A ceiling below the
retained supply forces at least this many rejections. -/
theorem compatible {m : ℕ} {a c r : ℝ} (lo : 1 ≤ m)
    (top : CountLimit a) (supply : SmallPool c) (hr : 0 ≤ r)
    (rejected : Rejections m r) : m * (c-a) ≤ r := by
  apply rejection_rate lo hr rejected
  intro η ep
  have e := half_pos ep
  filter_upwards [supply,top _ e,small_errors e] with x hs ht he
  obtain ⟨j,hj,cap,cheap⟩ := he
  have low := combine_quarter hj (x:=x) (by omega)
    (bs:=[2,3]) (by simp) (by simp) (le_refl _) hs
  linarith only [low,ht,cheap]


/-- Every allowed start p = 3q - 2 with q prime, q ≥ 5, fails the
base-2 test. No estimate for the frequency of such starts is assumed. -/
theorem three_rejected {q x : ℕ} (large : 5 ≤ q) (prime : q.Prime)
    (start : (3*q-2).Prime) (bound : 3*q-2 ≤ x) :
    3*q-2 ∈ FactorRange.pool 3 4 x \ FactorRange.survivors 3 4 x [2,3] := by
  classical
  have eq : 3*q-2+2 = 3*q := by omega
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,bound⟩,
    start,3,q,Or.inr (by decide),prime,eq.symm,?_⟩,?_⟩
  · exact (show 3^4 ≤ 5^3 by decide).trans (Nat.pow_le_pow_left large 3)
  intro h
  have pass := (Finset.mem_filter.mp h).2 2 (by simp)
  rw [eq] at pass
  rcases pass with dvd | test
  · have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have modq := ShiftTest.Facts.lower_mod (by decide : Nat.Prime 3) prime test
  have d : q ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 q).mp
    rw [show ((3:ℕ):ZMod q) = (2:ZMod q)^(3-1:ℕ)-1 by norm_num]
    simpa using sub_eq_zero.mpr modq
  have := Nat.le_of_dvd (by decide : 0 < 3) d
  omega

def tripleStarts (x : ℕ) :=
  (Finset.Icc 5 ((x+2)/3)).filter fun q => q.Prime ∧ (3*q-2).Prime

theorem triple_floor (x : ℕ) : (tripleStarts x).card ≤ eliminated x [2,3] := by
  have inj : Set.InjOn (fun q => 3*q-2) (tripleStarts x) := by
    intro u hu v hv same
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
    dsimp at same
    omega
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨inside,pr,start⟩ := Finset.mem_filter.mp hq
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp inside
  exact three_rejected lo pr start (by omega)

theorem rejection_positive {m : ℕ} {r : ℝ} (lo : 1 ≤ m)
    (rejected : Rejections m r) : 0 < r := by
  obtain ⟨y,hy,few⟩ := rejected 13
  have bound := Nat.le_mul_of_pos_left y lo
  have p : 0 < eliminated (m*y) [2,3] :=
    Finset.card_pos.mpr ⟨_,three_rejected (q:=5) le_rfl (by decide) (by decide) (by omega)⟩
  by_contra! h
  exact (not_lt_of_ge (few.trans (mul_nonpos_of_nonpos_of_nonneg h (forecast_ge y))))
    (by exact_mod_cast p)

/-- Even if the user pins a weaker retained floor, the original supply
and the strip estimate imply their own rejection constraint. The decimal
used in the calculator strictly exceeds log(4/3). -/
theorem compatible_pool {m : ℕ} {l k a r : ℝ} (lo : 1 ≤ m)
    (top : CountLimit a) (s : LargePool l) (fee : StripPrice 3 4 k)
    (pos : 0 < k) (rejected : Rejections m r) : m * (fromPool l k-a) < r := by
  let d := (fromPool l k + (l-k*Real.log (4/3)))/2
  have strict : fromPool l k < l-k*Real.log (4/3) := by
    unfold fromPool stripDebit
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left PrimeWindows.Benchmark.ratio34 pos) l
  have higher : SmallPool d := PrimeWindows.PairBand.pool_bound s fee
    (by unfold d; linarith only [strict])
  have h := compatible lo top higher (rejection_positive lo rejected).le rejected
  exact (mul_lt_mul_of_pos_left (show fromPool l k-a < d-a by
    unfold d; linarith only [strict]) (show (0:ℝ) < m by exact_mod_cast lo)).trans_le h

/-- Stress test only. The frequency hypothesis about q and 3q-2 is
unproved. It is never used to reject an input as contradictory. -/
theorem triple_test {m : ℕ} {r : ℝ} (lo : 1 ≤ m) (rejected : Rejections m r)
    (predicted : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (2/3-η)*forecast x ≤ ((tripleStarts x).card : ℝ)) : (m:ℝ)*(2/3) ≤ r := by
  apply rejection_rate lo (rejection_positive lo rejected).le rejected
  intro η ep
  filter_upwards [predicted η ep] with x floor
  exact floor.trans (by exact_mod_cast triple_floor x)

/-- A rational enclosure for the actual price. The upper endpoint
supports the supply floor. The lower endpoint is used for a conservative
test of compatibility. No decimal approximation of log enters the proof. -/
def debitLo : ℝ := 0.935164318741556446120617323902
def debitHi : ℝ := 0.935164318741556446120617323903

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem certified_debit :
    debitLo < SieveDigits.K * Real.log (4/3) ∧ SieveDigits.K * Real.log (4/3) < debitHi := by
  have lower := Real.sum_range_le_log_div (show (0:ℝ) ≤ 1/7 by norm_num)
    (show (1:ℝ)/7 < 1 by norm_num) 19
  rw [show ((1:ℝ)+1/7)/(1-1/7) = 4/3 by norm_num] at lower
  have upper : Real.log (4/3) < 0.28768207245178092743921900599383 := by
    apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 4/3)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 25)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  norm_num [Finset.sum_range_succ] at lower
  constructor <;> norm_num [SieveDigits.K,debitHi,debitLo] <;> linarith only [lower,upper]

set_option maxRecDepth 8000 in
theorem certified_floor {l c : ℝ} (s : LargePool l) (fee : StripPrice 3 4 SieveDigits.K)
    (le : c ≤ l-debitHi) : SmallPool c :=
  by
    apply PrimeWindows.PairBand.pool_bound s fee
    apply le.trans_lt
    exact sub_lt_sub_left certified_debit.2 l

/-- The exact constraint. This also supplies the necessary, rounded
outer test used when no conservative interior solution exists. -/
theorem exact_compatibility {m : ℕ} {l k a r : ℝ} (lo : 1 ≤ m)
    (top : CountLimit a) (s : LargePool l) (fee : StripPrice 3 4 k)
    (rejected : Rejections m r) : m * (l-k*Real.log (4/3)-a) ≤ r := by
  by_contra! bad
  have mp : (0:ℝ) < m := by exact_mod_cast lo
  have lt : r / m < l-k*Real.log (4/3)-a := (div_lt_iff₀ mp).mpr (by rwa [mul_comm])
  let w := (r/m+a+(l-k*Real.log (4/3)))/2
  have supply : SmallPool w := PrimeWindows.PairBand.pool_bound s fee
    (by unfold w; linarith only [lt])
  have needed := compatible lo top supply (rejection_positive lo rejected).le rejected
  have win : r/m < w-a := by unfold w; linarith only [lt]
  exact (not_lt_of_ge needed) ((div_lt_iff₀ mp).mp win |>.trans_eq (mul_comm _ _))
end Targets

example : 10^6 * Schur.newRate < score Schur.floorP Schur.capNew := by
  norm_num [score,Schur.newRate,Schur.capNew,Schur.floorP,Bare.ε]
example : 10^6 * Schur.newMass < margin Schur.floorP Schur.capNew Schur.price := by
  norm_num [margin,Schur.newMass,Schur.floorP,Schur.capNew,Schur.price,Bare.ε,Flanks.tol]
example : reserve 75276 591387840 1 = 1182850955 := by decide
example : spectrum 1000000 6 = 14286 := by decide
example : density 1000000 181 = 5555 := by decide
end

partial def tree (env : Environment) (e : Expr) : Except String Json := do
  let e := e.consumeMData
  if e.isBVar then return toJson #["arg", toString e.bvarIdx!]
  if let some n := e.rawNatLit? then return toJson #["num", toString n]
  if let .letE _ _ v body _ := e then return ← tree env (body.instantiate1 v)
  let some c := e.getAppFn.constName? | throw s!"unsupported head {e}"
  let args := e.getAppArgs
  if c == ``OfNat.ofNat then return ← tree env args[1]!
  if c == ``OfScientific.ofScientific then
    let some m := args[2]!.rawNatLit? | throw s!"bad mantissa {e}"
    let some p := args[4]!.rawNatLit? | throw s!"bad exponent {e}"
    return toJson #["decimal", toString m, (if args[3]!.isConstOf ``Bool.true then "-" else "") ++ toString p]
  if c == ``Nat.cast || c == ``NatCast.natCast then return ← tree env args.back!
  let op := match c with
    | ``HAdd.hAdd => "+"
    | ``HSub.hSub => if args[2]!.isConstOf ``Nat then "monus" else "-"
    | ``HMul.hMul => "*"
    | ``HDiv.hDiv => if args[2]!.isConstOf ``Nat then "floorDiv" else "/"
    | ``HMod.hMod => "%"
    | ``HPow.hPow => "^"
    | ``Min.min => "min"
    | ``Max.max => "max"
    | _ => ""
  if op != "" then
    return Json.arr #[toJson op, ← tree env args[args.size-2]!, ← tree env args.back!]
  if let some (.defnInfo decl) := env.find? c then
    if !c.toString.startsWith "PrimeWindows." && c != ``gain && c != ``stripDebit then
      throw s!"unapproved {c}"
    return ← tree env (mkAppN decl.value args).headBeta
  throw s!"unhandled operator {c}"

def exportOne (env : Environment) (n : Name) : Except String (String × Json) := do
  let some (.defnInfo decl) := env.find? n | throw s!"not a definition {n}"
  let mut e := decl.value
  let mut args := #[]
  while e.isLambda do
    args := args.push e.bindingName!.toString
    e := e.bindingBody!
  return (n.toString, Json.mkObj [("args",toJson args),("body",← tree env e)])

run_cmd do
  let names := [``Brun.left19, ``Brun.right19, ``Brun.oldLeft, ``Brun.oldRight,
    ``Benchmark.SieveDigits.K, ``Schur.floorP, ``Schur.capOld, ``Schur.capNew,
    ``Schur.oldRate, ``Schur.newRate, ``Schur.newMass, ``Schur.oldMass, ``Schur.price, ``Flanks.tol, ``Bare.ε,
    ``Flanks.smoothBudget, ``Flanks.qstep, ``Flanks.period34, ``Flanks.survivors34, ``Flanks.finiteFee, ``Flanks.leading, ``six,
    ``Bands.repeatRoom, ``Bands.room156, ``Flanks.seats, ``Flanks.room, ``Flanks.ceiling,
    ``relaxed, ``score, ``margin, ``originalLoss, ``headroom, ``upper, ``pool, ``keep, ``pair, ``width,
    ``full, ``density, ``openSlots, ``reserve, ``spectrum, ``weighted, ``falsePartners,
    ``floorRatio, ``check2, ``packed, ``gain, ``needSupply, ``needScale, ``needCap,
    ``stripDebit, ``fromPool, ``debitLo, ``debitHi]
  let env ← getEnv
  match names.mapM (exportOne env) with
  | .ok fs => IO.println (Json.mkObj fs).compress
  | .error s => throwError "{s}"
end Calculator
