module
public import Strip.JointSpec
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite partition shared by the analytic build and the calculator.
The minimum-factor argument is the one in QuarterAux.lean. -/
namespace Strip.Joint
open Filter Finset ArithmeticFunction Classical
noncomputable section
variable {X p : ℕ}

theorem list_lower (ps : List ℕ) (k : ℕ) (h : ∀ p ∈ ps, k ≤ p) :
    k^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

theorem countLimit {n k : ℕ} (a : 2 ≤ n) (v : n < n.minFac^k) : cardFactors n < k := by
  have u : n.minFac ^ cardFactors n ≤ n := by
    rw [cardFactors_apply]
    have h := list_lower n.primeFactorsList n.minFac (by
      intro p b
      obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp b
      exact Nat.minFac_le_of_dvd pr.two_le d)
    rwa [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at h
  by_contra! h
  exact Nat.not_le.mpr v ((Nat.pow_le_pow_right
    (Nat.minFac_prime (by omega : n ≠ 1)).pos h).trans u)

theorem choices (h : p ∈ base X) :
    cardFactors (p+2) = 1 ∨ cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3 := by
  obtain ⟨pr,f⟩ := mem_filter.mp h
  have hi := (mem_Ioc.mp (mem_filter.mp pr).1).2
  have z := countLimit (n:=p+2) (k:=4) (by omega)
    ((show p+2 ≤ 2*X+2 by omega).trans_lt f)
  have := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  omega

theorem decompose (X : ℕ) :
    possible X + (Triple.target X).card = (Survivor.rows X).card := by
  have h : Triple.target X =
      (Survivor.rows X).filter (fun p => cardFactors (p+2) = 3) := by
    ext p
    unfold Triple.target Survivor.rows
    rw [mem_filter,mem_filter,mem_filter,mem_filter]
    rfl
  rw [h,add_comm]
  exact card_filter_add_card_filter_not (fun p => cardFactors (p+2) = 3)

theorem contain (X : ℕ) : possible X ≤ pool X := by
  apply card_le_card
  intro p hp
  obtain ⟨h,k⟩ := mem_filter.mp hp
  obtain ⟨pr,t⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨pr,?_⟩,k⟩
  have p := (Nat.minFac_prime (show p+2 ≠ 1 by omega)).pos
  apply (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  rw [← pow_mul]
  exact lt_of_lt_of_le t (Nat.pow_le_pow_right p (by decide))

theorem twin_eq (X : ℕ) :
    ((base X).filter fun p => cardFactors (p+2) = 1) = twinSet X := by
  ext p
  simp only [base,primes,twinSet,mem_filter,cardFactors_eq_one_iff_prime]
  refine ⟨fun ⟨⟨⟨s,a⟩,_⟩,b⟩ => ⟨s,a,b⟩,?_⟩
  rintro ⟨s,a,b⟩
  refine ⟨⟨⟨s,a⟩,?_⟩,b⟩
  have := (mem_Ioc.mp s).1
  rw [b.minFac_eq]
  exact (by nlinarith : 2*X+2 ≤ (p+2)^2).trans_lt
    (Nat.pow_lt_pow_right b.one_lt (by decide))

theorem near_eq (X : ℕ) :
    ((base X).filter fun p => cardFactors (p+2) = 2 ∧ closeFactors (p+2)) = rows X := by
  ext p
  have h : clean X (p+2) ↔ 2*X+2 < (p+2).minFac^4 := by
    refine ⟨fun u => u _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _),?_⟩
    intro a q pr v
    exact a.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pr.two_le v) _)
  simp only [base,rows,semiRows,mem_filter,h]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,b,c⟩,d⟩,fun ⟨⟨a,b,c⟩,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem partition (X : ℕ) : (twinSet X).card + (rows X).card + far X = pool X := by
  have point (p : ℕ) (hp : p ∈ base X) :
      (if cardFactors (p+2) = 1 then 1 else 0) +
      (if cardFactors (p+2) = 2 ∧ closeFactors (p+2) then 1 else 0) +
      (if cardFactors (p+2) = 2 ∧ ¬closeFactors (p+2) then 1 else 0) =
      (if cardFactors (p+2) ≠ 3 then (1:ℕ) else 0) := by
    rcases choices hp with h|h|h <;> by_cases y : closeFactors (p+2) <;> simp [h,y]
  have s := sum_congr (s₁:=base X) rfl point
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,twin_eq,near_eq] at s
  exact s

#print axioms partition
end
end Strip.Joint
