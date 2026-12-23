import CloseStrip
import Export

/-! Keep the partner identities over a whole run of doubling intervals.
A cumulative sieve can now be used at just the last endpoint. -/
namespace Calculator.Aggregate
open ShiftTest PrimeWindows.Benchmark Finset ArithmeticFunction Filter
open Classical
noncomputable section

/-- There are j intervals starting at 8. The last one ends at endAt j. -/
def endAt (j : ℕ) := 8 * 2^j

theorem start (j : ℕ) : 8 ≤ endAt j := by
  unfold endAt
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem twice (j : ℕ) : endAt (j+1) = 2 * endAt j := by
  simp only [endAt,pow_succ]
  ring

/-- Recompute the threshold in every interval and add raw counts. -/
def bandTotal (g : ℕ → ℕ) (j : ℕ) : ℝ := ∑ i ∈ range j, (g (endAt i):ℝ)

def left (j : ℕ) := bandTotal (Nested.pool Nested.base) j
def far (j : ℕ) := bandTotal (Nested.far Nested.base) j

/-- All strata telescope, including the close products. No limiting
estimates and no forecasts enter this identity. -/
theorem telescope (j : ℕ) :
    left j - far j =
    (primeCount (endAt j) - primeCount 8) +
    (excludedCount 99 101 (endAt j) - excludedCount 99 101 8) := by
  induction j with
  | zero => simp [left,far,bandTotal,endAt]
  | succ j ih =>
    have big : 5 ≤ endAt j := by have := start j; omega
    have split : (T (endAt j):ℝ) + nearCount (endAt j) +
        Nested.far Nested.base (endAt j) = Nested.pool Nested.base (endAt j) := by
      exact_mod_cast Nested.split_pool big Nested.base
    unfold left far bandTotal at ih ⊢
    rw [sum_range_succ,sum_range_succ,twice,PrimeWindows.Benchmark.window]
    linarith only [split,CloseStrip.increment big,ih]

/-- A single cutoff, chosen at the final endpoint Y, on prime starts in
(8,Y]. The stricter of the two cutoffs can be used for the supply. -/
def retained (c : Nested.Cut) (Y : ℕ) := (Ioc 8 Y).filter fun p =>
  p.Prime ∧ (Y+2)^c.u < (p+2).minFac^c.v

def triples (c : Nested.Cut) (Y : ℕ) :=
  ((retained c Y).filter fun p => cardFactors (p+2) = 3).card

def eligible (c : Nested.Cut) (Y : ℕ) :=
  (retained c Y).filter fun p => cardFactors (p+2) ≠ 3

theorem split (c : Nested.Cut) (Y : ℕ) :
    triples c Y + (eligible c Y).card = (retained c Y).card :=
  card_filter_add_card_filter_not (s:=retained c Y) (fun p => cardFactors (p+2) = 3)

theorem insert (c : Nested.Cut) (X : ℕ) :
    (eligible c (2*X)).card ≤ (eligible c X).card + Nested.pool c X := by
  let S := (Nested.rows c X).filter fun p => cardFactors (p+2) ≠ 3
  have sub : eligible c (2*X) ⊆ eligible c X ∪ S := by
    intro p hp
    obtain ⟨hp,fac⟩ := mem_filter.mp hp
    obtain ⟨loc,pr,sift⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp loc
    rcases le_or_gt p X with small|large
    · have ok := lt_of_le_of_lt
        (Nat.pow_le_pow_left (show X+2 ≤ 2*X+2 by omega) c.u) sift
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨lo,small⟩,pr,ok⟩,fac⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨inside.mpr ⟨large,hi⟩,pr⟩,sift⟩,fac⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem supply (c : Nested.Cut) (j : ℕ) :
    ((retained c (endAt j)).card:ℝ) - triples c (endAt j) ≤ left j := by
  rw [← split,Nat.cast_add,add_sub_cancel_left]
  have ab : Nested.before Nested.base c := by
    simpa [Nested.before,Nested.base,mul_comm] using c.lo
  induction j with
  | zero => simp [eligible,retained,endAt,left,bandTotal]
  | succ j ih =>
    unfold left bandTotal at ih ⊢
    rw [sum_range_succ,twice]
    exact (Nat.cast_le (α:=ℝ)).mpr (insert c (endAt j)) |>.trans
      (by rw [Nat.cast_add]; exact add_le_add ih (Nat.cast_le.mpr (Nested.pool_mono ab _)))

/-- Only the combined shortfall matters. A poor interval may be offset
by another, including when no single interval passes all four tests. -/
theorem budget (c : Nested.Cut) (j : ℕ) {f : ℝ} (hf : f ≤ 1) :
    (1-f)*(((retained c (endAt j)).card:ℝ) - triples c (endAt j)) -
    excludedCount 99 101 (endAt j) - (far j - f*left j) ≤ primeCount (endAt j) := by
  have pc : 0 ≤ primeCount 8 := Nat.cast_nonneg _
  have ec : 0 ≤ excludedCount 99 101 8 := by
    rw [CloseStrip.amount]
    positivity
  linarith only [pc,ec,telescope j,mul_le_mul_of_nonneg_left (supply c j) (sub_nonneg.mpr hf)]

/-- A fixed positive fraction of the forecast eventually beats any
finite number of early pairs. -/
theorem diverges {δ : ℝ} (positive : 0 < δ) (M : ℝ) :
    ∃ N : ℕ, ∀ j ≥ N, M < δ * forecast (endAt j) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (441*M/δ)
  rw [div_lt_iff₀ positive] at hd
  refine ⟨(2^21)^d,fun j hj => ?_⟩
  let x := endAt j
  have big : 1 < x := by have h := start j; unfold x; omega
  have larger : j ≤ x := by
    unfold x endAt
    have hs : j < 2^j := Nat.lt_two_pow_self
    omega
  let k := Nat.log (2^21) x
  have dk : d ≤ k := Nat.le_log_of_pow_le (by decide) (hj.trans larger)
  have lo : (2^21)^k ≤ x := Nat.pow_log_le_self _ (by omega)
  have hi : x < (2^21)^(k+1) := Nat.lt_pow_succ_log_self (by decide) x
  have dw : (d:ℝ) ≤ ((2:ℝ)^k)^19 := by
    have a : (d:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show d ≤ 2^k by
      have l : k < 2^k := Nat.lt_two_pow_self
      omega)
    exact a.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 19 ≠ 0))
  have h := mul_le_mul_of_nonneg_left (Calculator.dyadic big lo hi) positive.le
  have e := mul_le_mul_of_nonneg_right dw positive.le
  change M < δ*forecast x
  linarith only [hd,e,h]

theorem implies_twins {δ : ℝ} (positive : 0 < δ)
    (gain : ∀ k, ∃ j ≥ k, δ*forecast (endAt j) ≤ primeCount (endAt j)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  intro b
  obtain ⟨N,hn⟩ := diverges positive (primeCount b)
  obtain ⟨j,hj,h⟩ := gain N
  obtain ⟨p,hp,lt⟩ := extract h (le_refl (primeCount b)) (hn j hj)
  exact ⟨p,lt,(mem_filter.mp hp).2⟩

/-- E is an allowed additive excess over the share target. The sum is
taken before the positive part, so opposite signs in different intervals
can pay for one another. -/
def share (f E : ℝ) : Prop := ∀ k, ∃ j ≥ k,
  far j - f*left j ≤ E*forecast (endAt j)

/-- These are external analytic inputs, for one common cutoff at Y. -/
def raw (c : Nested.Cut) (h d n : ℝ) : Prop := ∀ᶠ Y : ℕ in atTop,
    h*forecast Y ≤ (retained c Y).card ∧
    (triples c Y : ℝ) ≤ d*forecast Y ∧
    excludedCount 99 101 Y ≤ n*forecast Y

theorem combine {c : Nested.Cut} {h d n f E : ℝ} (hf : f ≤ 1)
    (counts : raw c h d n) (avg : share f E) :
    ∀ k, ∃ j ≥ k, ((1-f)*(h-d)-n-E)*forecast (endAt j) ≤ primeCount (endAt j) := by
  intro k
  obtain ⟨y,hy⟩ := eventually_atTop.mp counts
  obtain ⟨j,hj,good⟩ := avg (max y k)
  have big : y ≤ endAt j := by
    unfold endAt
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  obtain ⟨a,b,t⟩ := hy (endAt j) big
  refine ⟨j,by omega,?_⟩
  have low := mul_le_mul_of_nonneg_left (sub_le_sub a b) (sub_nonneg.mpr hf)
  linarith only [budget c j hf,low,t,good]

theorem sufficient {c : Nested.Cut} {h d n f E : ℝ} (hf : f ≤ 1)
    (counts : raw c h d n) (avg : share f E) (room : n+E < (1-f)*(h-d)) :
    PaperLib.Nat.TwinPrimeConjecture :=
  implies_twins (by linarith only [room]) (combine hf counts avg)

theorem original79 (counts : raw Nested.marked 0.7079 0.309 0.08001)
    (avg : share 0.79 0) :
    (∀ k, ∃ j ≥ k, 0.003759*forecast (endAt j) ≤ primeCount (endAt j)) ∧
    PaperLib.Nat.TwinPrimeConjecture := by
  have h := combine (by norm_num) counts avg
  rw [show ((1:ℝ)-0.79)*(0.7079-0.309)-0.08001-0 = 0.003759 by norm_num] at h
  exact ⟨h,implies_twins (by norm_num : (0:ℝ) < 0.003759) h⟩

/-- Avoid the marked distribution hypothesis. Even a small excess over
79 percent is affordable, provided the three cumulative estimates hold. -/
theorem single79 (counts : raw Nested.base 0.87960 0.494754 0.08001)
    (avg : share 0.79 0.0008) : PaperLib.Nat.TwinPrimeConjecture :=
  sufficient (by norm_num) counts avg (by norm_num)

#print axioms telescope
#print axioms sufficient
#print axioms original79
#print axioms single79

#print axioms budget
end
end Calculator.Aggregate
