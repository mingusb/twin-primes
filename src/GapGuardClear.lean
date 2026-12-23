import GapFlankJoint

/-! Sieve the translation index inside a given residue class. Every
marked integer must avoid all primes through Z. This is an upper bound
on exactly the starts retained by the mass argument. -/
namespace PrimeWindows.Gap.Guard
open Finset Classical Flanks Progression ShiftTest.Facts.Sieve
noncomputable section

def translateMask (H : Finset ℕ) (a q : ℕ) : Mask :=
  fun p => H.image fun h : ℕ => -((a:ZMod p)+h) * (q:ZMod p)⁻¹

variable {H S : Finset ℕ} {a q p Z M L : ℕ}

theorem size_mask (fit : Fit H) (pr : Nat.Prime p) (large : 156 < p)
    (unitQ : ¬ p ∣ q) : (translateMask H a q p).card = 34 := by
  let : Fact (Nat.Prime p) := ⟨pr⟩
  have u : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp unitQ
  refine Eq.trans (card_image_of_injOn ?_) fit.1
  intro i hi j hj e
  have b := add_left_cancel (neg_inj.mp (mul_right_cancel₀ (inv_ne_zero u) e))
  exact ((ZMod.natCast_eq_natCast_iff i j p).mp b).eq_of_lt_of_lt
      ((fit.2.2 i hi).1.trans_lt large) ((fit.2.2 j hj).1.trans_lt large)

theorem free_mask {i : ℕ} (clear : Clear H Z (a+q*i)) (pr : Nat.Prime p)
    (cap : p ≤ Z) (unitQ : ¬ p ∣ q) :
    (i:ZMod p) ∉ translateMask H a q p := by
  let : Fact (Nat.Prime p) := ⟨pr⟩
  have u : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp unitQ
  intro m
  obtain ⟨h,hH,e⟩ := mem_image.mp m
  apply clear h hH p pr cap
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_add,Nat.cast_mul,←e]
  field_simp
  ring

theorem marked_local (fit : Fit H) (pr : Nat.Prime p) (large : 156 < p)
    (unitQ : ¬ p ∣ q) :
    1 ≤ (1+odds (translateMask H a q) p) * (1-1/(p:ℝ))^34 := by
  have pos : (156:ℝ) < p := by exact_mod_cast large
  have z : 0 < (p:ℝ) := by linarith
  have l : 0 < (p:ℝ)-34 := by linarith
  have e : 1+odds (translateMask H a q) p = (p:ℝ)/(p-34) := by
    rw [odds,size_mask fit pr large unitQ]
    push_cast
    field_simp
    ring
  rw [e]
  have b := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/p:ℝ) from by
    have h : 1/(p:ℝ) ≤ 2 := (div_le_iff₀ z).mpr (by linarith)
    linarith) 34
  push_cast at b
  rw [←sub_eq_add_neg] at b
  apply le_trans _ (mul_le_mul_of_nonneg_left b (div_nonneg z.le l.le))
  field_simp
  linarith

def cost34 (L Z M : ℕ) :=
  2*(L:ℝ)*left (sectionPrimes 156 Z)^34 + 4*(M:ℝ)^4

theorem marked_count (fit : Fit H) (z : 1 < Z) (cut : Z^280 ≤ M)
    (cop : ∀ p, Nat.Prime p → 156 < p → ¬ p ∣ q)
    (sub : S ⊆ range L) (clear : ∀ i ∈ S, Clear H Z (a+q*i)) :
    (S.card:ℝ) ≤ cost34 L Z M := by
  let P := sectionPrimes 156 Z
  let A := translateMask H a q
  have pr (p) (m : p ∈ P) := (prime_limits m).1
  have big (p) (m : p ∈ P) := (prime_limits m).2.1
  have size (p) (m : p ∈ P) : (A p).card = 34 :=
    size_mask fit (pr p m) (big p m) (cop p (pr p m) (big p m))
  have safe : Safe A P :=
    ⟨fun p m => ⟨pr p m,by have := big p m; omega,Nat.coprime_one_left _⟩,
       fun p m => by have := size p m; have := big p m; omega⟩
  have keep (i) (h : i ∈ S) : eligible A P i := fun p m =>
    free_mask (clear i h) (pr p m) (prime_limits m).2.2 (cop p (pr p m) (big p m))
  have u := upper safe z (fun _ m => (prime_limits m).2.2)
    (fun p m => by rw [size p m]; decide) cut sub keep
  have l : 1 ≤ full A P * left P ^ 34 := by
    unfold full left
    rw [←prod_pow,←prod_mul_distrib]
    exact one_le_prod₀ fun p m => marked_local fit (pr p m) (big p m) (cop p (pr p m) (big p m))
  apply u.trans
  unfold cost34
  apply add_le_add_left
  have pos : 0 < full A P := zero_lt_one.trans_le (unit safe)
  rw [div_le_iff₀ pos,mul_assoc,mul_comm _ (full _ _)]
  exact le_mul_of_one_le_right (by positivity) l

theorem decay {D : ℕ} (level : D ≤ Z) (z : 1 < Z) :
    2*(L:ℝ)*left (sectionPrimes D Z)^34 + 4*(M:ℝ)^4 ≤
      2*(L:ℝ)*((left (Nat.primesLE D))⁻¹/Real.log Z)^34 + 4*(M:ℝ)^4 := by
  have pr (p : ℕ) (m : p ∈ Nat.primesLE D) := (Nat.mem_primesLE.mp m).2
  have sub : Nat.primesLE D ⊆ Z.primesLE := fun _ m =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp m).1.trans level,(Nat.mem_primesLE.mp m).2⟩
  have eq : left (sectionPrimes D Z) * left (Nat.primesLE D) = left Z.primesLE :=
    prod_sdiff sub
  have h : left (sectionPrimes D Z) ≤ (left (Nat.primesLE D))⁻¹ / Real.log Z := by
    rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast z)),←one_div,
        le_div_iff₀ (tone pr),mul_right_comm,eq]
    exact full_euler Z (by omega)
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (tone (P:=sectionPrimes D Z) (fun _ m => (prime_limits m).1)).le h 34) (by positivity)

#print axioms decay
#print axioms marked_count
end
end PrimeWindows.Gap.Guard
