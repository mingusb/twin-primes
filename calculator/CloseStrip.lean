import Nested
import StripTransfer

/-! Relate the discarded part of a Chen count to the shared two-factor
population in the nested filters. The analytic estimates remain hypotheses. -/
namespace Calculator.CloseStrip
open ShiftTest PrimeWindows.Benchmark Finset ArithmeticFunction
open Classical Filter
noncomputable section

def lost (X : ℕ) := chenSet X \ FactorRange.pool 99 101 X

theorem amount (X : ℕ) : excludedCount 99 101 X = ((lost X).card : ℝ) := by
  have incl : FactorRange.pool 99 101 X ⊆ chenSet X := by
    intro p hp
    obtain ⟨b,a,r,q,t,u,e,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨b,a,r,q,t,u,e⟩
  unfold lost excludedCount chenCount
  rw [card_sdiff_of_subset incl,Nat.cast_sub (card_le_card incl)]

theorem strict {n : ℕ} (low : 2 ≤ n) (fac : cardFactors n = 2) (a : closeFactors n) :
    n^99 < n.minFac^200 := by
  apply lt_of_le_of_ne a
  obtain ⟨r,q,pr,pq,_,m,e⟩ := extract_pair low fac
  intro eq
  rw [←m,←e,mul_pow,show (200:ℕ) = 99+101 by decide,pow_add] at eq
  have eq' : q^99 = r^101 := Nat.eq_of_mul_eq_mul_left (pow_pos pr.pos _) eq
  have dv : r ∣ q^99 := eq'.symm ▸ dvd_pow_self _ (by decide : 101 ≠ 0)
  have same := (Nat.prime_dvd_prime_iff_eq pr pq).mp (pr.dvd_of_dvd_pow dv)
  rw [←same] at eq'
  exact (Nat.pow_lt_pow_right pr.one_lt (by decide : 99 < 101)).ne eq'

theorem lost_iff (Y p : ℕ) :
    p ∈ lost Y ↔ (1 ≤ p ∧ p ≤ Y) ∧ p.Prime ∧
      cardFactors (p+2) = 2 ∧ closeFactors (p+2) := by
  constructor
  · intro h
    obtain ⟨good,bad⟩ := mem_sdiff.mp h
    obtain ⟨loc,pr,r,q,hr,hq,prod⟩ := mem_filter.mp good
    have no : ¬ FactorRange.row 99 101 p := fun y => bad (mem_filter.mpr ⟨loc,y⟩)
    have factors : cardFactors (p+2) = 2 := by
      rcases hr with rfl|hr
      · exact (no ⟨pr,1,q,Or.inl rfl,hq,prod,by rw [one_pow]; exact Nat.one_le_pow _ _ hq.pos⟩).elim
      · rw [←prod,cardFactors_mul hr.ne_zero hq.ne_zero,cardFactors_apply_prime hr,
          cardFactors_apply_prime hq]
    obtain ⟨s,t,hs,ht,_,m,e⟩ := extract_pair (by omega : 2 ≤ p+2) factors
    have gt : t^99 < s^101 :=
      lt_of_not_ge fun g => no ⟨pr,s,t,Or.inr hs,ht,e,g⟩
    refine ⟨mem_Icc.mp loc,pr,factors,?_⟩
    unfold closeFactors
    rw [←m,←e,mul_pow,show (200:ℕ) = 99+101 by decide,pow_add]
    exact Nat.mul_le_mul_left _ gt.le
  · rintro ⟨loc,pr,fac,near⟩
    obtain ⟨s,t,hs,ht,_,_,e⟩ := extract_pair (by omega : 2 ≤ p+2) fac
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr loc,pr,s,t,Or.inr hs,ht,e⟩,?_⟩
    intro row
    obtain ⟨_,_,r,q,hr,hq,prod,bound⟩ := mem_filter.mp row
    rcases hr with rfl|hr
    · rw [←prod,one_mul,cardFactors_apply_prime hq] at fac
      exact (by decide : (1:ℕ) ≠ 2) fac
    have small := Nat.minFac_le_of_dvd hr.two_le (show r ∣ p+2 from ⟨q,prod.symm⟩)
    have sep : r^200 ≤ (p+2)^99 := FactorRange.smaller (u:=99) (v:=101) prod bound
    exact ((strict (n:=p+2) (by omega) fac near).trans_le
      (Nat.pow_le_pow_left small 200)).not_ge sep

theorem increment {X : ℕ} (big : 5 ≤ X) :
    (nearCount X : ℝ) = excludedCount 99 101 (2*X) - excludedCount 99 101 X := by
  have sub : lost X ⊆ lost (2*X) := by
    intro p hp
    obtain ⟨⟨i,j⟩,a⟩ := (lost_iff _ _).mp hp
    exact (lost_iff _ _).mpr ⟨⟨i,by omega⟩,a⟩
  rw [amount,amount,←Nat.cast_sub (card_le_card sub),←card_sdiff_of_subset sub,
      ←Nested.common big Nested.base]
  unfold Nested.close
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply congrArg Finset.card
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff, lost_iff, lost_iff]
  simp only [Nested.rows,primes,mem_filter,inside]
  constructor
  · rintro ⟨⟨⟨⟨l,r⟩,pr⟩,_⟩,two,cl⟩
    exact ⟨⟨⟨by omega,r⟩,pr,two,cl⟩,fun h => l.not_ge h.1.2⟩
  · rintro ⟨⟨⟨i,r⟩,pr,two,cl⟩,neg⟩
    have l : X < p := lt_of_not_ge (fun h => neg ⟨⟨i,h⟩,pr,two,cl⟩)
    exact ⟨⟨⟨⟨l,r⟩,pr⟩,Nested.keep_near _ big l cl⟩,two,cl⟩

private theorem doubling {X : ℕ} (big : 1 < X) : forecast (2*X) ≤ 2*forecast X := by
  have h := rate_drops big (show X ≤ 2*X by omega)
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X by exact_mod_cast show 0 < X by omega)
  linarith only [h]

/-- A cumulative upper estimate pays for the same coefficient on
arbitrarily late doubled intervals. No subtraction of two upper bounds.
The strict slack is essential. -/
theorem arbitrarily_late {p n : ℝ} (p0 : 0 ≤ p) (gap : p < n)
    (cap : ∀ᶠ x : ℕ in atTop, excludedCount 99 101 x ≤ p * forecast x)
    (k : ℕ) : ∃ x ≥ k, (nearCount x:ℝ) ≤ n*forecast x := by
  by_contra fail
  push Not at fail
  obtain ⟨b,hb⟩ := eventually_atTop.mp cap
  let L := max k (max 5 b)
  let slack (x : ℕ) := p*forecast x - excludedCount 99 101 x
  let δ := (n-p)/n
  have n0 : 0 < n := lt_of_le_of_lt p0 gap
  have dp : 0 < δ := div_pos (sub_pos.mpr gap) n0
  have step (x : ℕ) (hx : L ≤ x) : slack (2*x) + δ ≤ slack x := by
    have big : 5 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have more := fail x ((le_max_left _ _).trans hx)
    have nx : 0 < (nearCount x:ℝ) := lt_of_le_of_lt (mul_nonneg n0.le (forecast_ge x)) more
    have one : (1:ℝ) ≤ nearCount x := by
      have h : 0 < nearCount x := by exact_mod_cast nx
      exact_mod_cast Nat.succ_le_of_lt h
    have lose : δ ≤ (nearCount x:ℝ) - p*forecast x := by
      apply (div_le_iff₀ n0).mpr
      linarith only [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr gap.le),
        mul_le_mul_of_nonneg_left more.le p0]
    unfold slack
    rw [increment big] at lose
    linarith only [lose,mul_le_mul_of_nonneg_left (doubling (by omega : 1 < x)) p0]
  have iterate (j : ℕ) : ∃ x ≥ L, slack x + j*δ ≤ slack L := by
    induction j with
    | zero => exact ⟨L,le_rfl,by simp⟩
    | succ j ih =>
      obtain ⟨x,hx,s⟩ := ih
      refine ⟨2*x,by omega,?_⟩
      push_cast
      linarith only [s,step x hx]
  obtain ⟨j,hj⟩ := exists_nat_gt (slack L/δ)
  obtain ⟨x,hx,s⟩ := iterate j
  have nonneg : 0 ≤ slack x :=
    sub_nonneg.mpr (hb x ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  linarith only [s,nonneg,(div_lt_iff₀ dp).mp hj]

/-- Explicit numerical input at the new cutoff. A price at 3/4 does
not imply this price at 99/101. -/
theorem transfer {K n : ℝ} (p : 0 ≤ K) (cap : StripPrice 99 101 K)
    (room : K*Real.log (101/99) < n) :
    ∀ k : ℕ, ∃ x ≥ k, (nearCount x:ℝ) ≤ n*forecast x := by
  let δ := (n-K*Real.log (101/99))/2
  have pos : 0 < δ := by unfold δ; linarith only [room]
  have lp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 101/99)
  apply arbitrarily_late (p:=K*Real.log (101/99)+δ) (by positivity)
  · unfold δ
    linarith only [room]
  · simpa using cap δ pos

theorem proposed (cap : StripPrice 99 101 3.246034) :
    ∀ k : ℕ, ∃ x ≥ k, (nearCount x:ℝ) ≤ 0.064922845*forecast x := by
  apply transfer (by norm_num) cap
  have log : Real.log (101/99) < 0.02000066671 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.02000066671) 7)
    norm_num [sum_range_succ,Nat.factorial]
  linarith only [log]

/-- A conditional use of the E22/E23 pricing method on a *different*
strip. Each of the remaining premises must apply on the selected bands.
Eventual estimates suffice for this. -/
theorem example83 (strip : StripPrice 99 101 3.246034)
    (inputs : ∀ᶠ x : ℕ in atTop,
      0.707911174*forecast x ≤ (Nested.rows Nested.marked x).card ∧
      (Nested.count Nested.marked x 3:ℝ) ≤ 0.307181752*forecast x ∧
      (Nested.far Nested.base x:ℝ) ≤ 0.83*Nested.pool Nested.base x) :
    (∀ k : ℕ, ∃ x ≥ k, 5 ≤ x ∧ 0.00320115674*forecast x ≤ T x) ∧
      PaperLib.Nat.TwinPrimeConjecture := by
  have floor (k : ℕ) : ∃ x ≥ k, 5 ≤ x ∧ 0.00320115674*forecast x ≤ T x := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp inputs
    obtain ⟨x,hx,cap⟩ := proposed strip (max k (max b 5))
    have big : 5 ≤ x := by omega
    obtain ⟨mass,triples,share⟩ := hb x (by omega)
    have ab : Nested.before Nested.base Nested.marked :=
      by norm_num [Nested.before,Nested.base,Nested.marked]
    have low := Nested.far_transfer ab big (Nested.supply mass triples) cap share (by norm_num)
    exact ⟨x,by omega,big,by linarith only [low]⟩
  refine ⟨floor,TwinSpecification.unbounded.mpr ?_⟩
  intro k
  obtain ⟨x,hx,big,low⟩ := floor k
  have h : 0 < forecast x := forecast_gt (by omega)
  have t : (0:ℝ) < T x := lt_of_lt_of_le (by positivity) low
  rw [← Nat.cast_zero (R:=ℝ),Nat.cast_lt,T,card_pos] at t
  obtain ⟨p,hp⟩ := t
  obtain ⟨mem,tw⟩ := mem_filter.mp hp
  exact ⟨p,hx.trans_lt (inside.mp mem).1,tw⟩

#print axioms example83
#print axioms transfer
#print axioms proposed

#print axioms increment
end
end Calculator.CloseStrip
