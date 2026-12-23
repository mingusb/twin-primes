import FactProfiles

/-! Infer the number of prime factors with multiplicity by testing one
candidate and at most two residuals. Each residual obeys the same bound
as the original candidate. -/
namespace ShiftTest.Facts
open Finset Classical ArithmeticFunction
noncomputable section

def readFactors (bases : List ℕ) : ℕ → ℕ → ℕ
  | 0,n => if keep bases n then 1 else 2
  | k+1,n => if keep bases n then 1 else if n < n.minFac^3 then 2
    else 1 + readFactors bases k (n/n.minFac)

theorem count_correct {X n k : ℕ} {bases : List ℕ} (ok : largeEnough X bases)
    (hn : 1 < n) (hn' : n ≤ 2*X+2) (cap : cardFactors n ≤ k+2) :
    readFactors bases k n = cardFactors n := by
  induction k generalizing n with
  | zero =>
    rw [readFactors,exact_test ok hn hn',← cardFactors_eq_one_iff_prime]
    have j := cardFactors_pos_iff_one_lt.mpr hn
    split <;> omega
  | succ k ih =>
    rw [readFactors,exact_test ok hn hn']
    split
    · exact (cardFactors_apply_prime ‹_›).symm
    rename_i composite
    have j := cardFactors_pos_iff_one_lt.mpr hn
    have neq : cardFactors n ≠ 1 := fun z => composite (cardFactors_eq_one_iff_prime.mp z)
    split
    · rename_i e
      have := ShiftParity.countLimit (k:=3) hn e
      omega
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have big := hp.one_lt.trans_le (Nat.minFac_le_div (by omega) composite)
    have step : cardFactors n = 1 + cardFactors (n/n.minFac) := by
      have e := cardFactors_mul hp.ne_zero (by omega : n/n.minFac ≠ 0)
      rwa [Nat.mul_div_cancel' (Nat.minFac_dvd n),cardFactors_apply_prime hp] at e
    rw [ih big ((Nat.div_le_self ..).trans hn') (by omega), ← step]

/-- The numbers 0 through 4 mean prime, close pair, wide pair, triple
and quadruple. Factors are counted with repetitions. -/
def category (n k : ℕ) : ℕ :=
  if k = 1 then 0 else if k = 2 then if closeFactors n then 1 else 2 else k

def label (n : ℕ) := category n (cardFactors n)
def readType (bases : List ℕ) (n : ℕ) := category n (readFactors bases 2 n)

theorem type_correct {X p : ℕ} {bases : List ℕ} (ok : largeEnough X bases)
    (u : p ∈ looseRows X) : readType bases (p+2) = label (p+2) := by
  obtain ⟨mem,cut⟩ := mem_filter.mp u
  have inside' := (inside.mp (mem_filter.mp mem).1).2
  have j := ShiftParity.countLimit (k:=5) (n:=p+2) (by omega)
    ((by omega : p+2 ≤ 2*X+2).trans_lt cut)
  rw [readType,label,count_correct ok (by omega) (by omega) (by omega)]

def population (X i : ℕ) :=
  (looseRows X).filter fun p => label (p+2) = i

theorem five_separate {X i j : ℕ} {bases : List ℕ} (ok : largeEnough X bases)
    (hne : i ≠ j) (extra : List Reading) (u v : ℕ) :
    overlap (readType bases :: extra) (population X i) (population X j) u v = 0 := by
  let fs := readType bases :: extra
  let pick := fun key : List ℕ => key.head? = some i
  have loss0 : loss fs (population X i) (population X j) u v pick = 0 := by
    have clean (k : ℕ) (f : List ℕ → Prop) (h : ∀ rest, ¬ f (k :: rest)) :
        tally fs (population X k) f = 0 := by
      rw [tally,card_eq_zero,eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨mem,a⟩ := mem_filter.mp hp
      obtain ⟨row,e⟩ := mem_filter.mp mem
      have correct := (type_correct ok row).trans e
      simp only [profile,fs,List.map_cons,correct] at a
      exact h _ a
    rw [loss,clean i _ (by simp [pick]),clean j pick (by simp [pick,Ne.symm hne])]
    simp
  exact Nat.eq_zero_of_le_zero ((overlap_le_loss _ _ _ _ _ pick).trans loss0.le)

#print axioms count_correct
#print axioms type_correct
#print axioms five_separate
end
end ShiftTest.Facts
