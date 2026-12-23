module
public import Nested
public import StripTransfer

@[expose] public section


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







#print axioms increment
end
end Calculator.CloseStrip
