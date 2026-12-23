module
public import ErrorPlug
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section


/-! A growing list of prime bases with an explicit square-root scale
error bound. All logarithms are floor logarithms. No distribution
assumption on the primes in the shifted window is used. -/
namespace ShiftTest.Facts.Products.Sparse
open Finset Fixed
noncomputable section

def rank (N : ℕ) := (Nat.log 2 N / 2).sqrt
def first (k : ℕ) := List.ofFn fun i : Fin k => Nat.nth Nat.Prime i.val

theorem rank_bounds {N : ℕ} (hn : 0 < N) :
    2^(2*(rank N * rank N)) ≤ N ∧ N < (2^(rank N+1))^(2*rank N+2) := by
  let k := rank N
  have a : k*k ≤ Nat.log 2 N / 2 := Nat.sqrt_le _
  have b : Nat.log 2 N / 2 < (k+1)*(k+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp b
  rw [← pow_mul]
  constructor
  · apply (Nat.le_log_iff_pow_le (by decide) hn.ne').mp
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp a
    rw [mul_comm]
    exact this
  · apply (Nat.log_lt_iff_lt_pow (by decide) hn.ne').mp
    convert h using 1
    change (k+1)*(2*k+2) = _
    ring

theorem eight {N : ℕ} (hn : 2^128 ≤ N) : 8 ≤ rank N := by
  have n : 0 < N := lt_of_lt_of_le (by positivity) hn
  have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) n.ne').mpr hn
  exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide)).mpr this)

variable {k : ℕ}

theorem enough (hk : 8 ≤ k) : 2*k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

theorem size (hk : 8 ≤ k) (i : Fin k) : Nat.nth Nat.Prime i.val ≤ 2^k := by
  have h : k ≤ Nat.count Nat.Prime (2^k+1) := by
    rw [Nat.count_eq_card_filter_range]
    exact Nat.le_of_mul_le_mul_left ((enough hk).trans (many_primes (by omega))) (by omega)
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (i.isLt.trans_le h))

def primes (hk : 8 ≤ k) : Basis k where
  b i := Nat.nth Nat.Prime i.val
  prime i := Nat.prime_nth_prime _
  unique _ _ e := Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime e)
  bits := k*k
  bound := by
    apply (prod_le_pow_card univ _ (2^k) (fun i _ => size hk i)).trans
    simp [pow_mul]

theorem cost (hk : 8 ≤ k) : totalCost (primes hk) ≤ 2^(k+2) := by
  have a := enough hk
  have b : 2^8 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  change 1+5*(k*k+2) ≤ 2^(k+2)
  rw [pow_add]
  rw [show 2*k*k = 2*(k*k) by ring] at a
  omega

def tests (X : ℕ) := first (rank (2*X+2))

theorem raw {N : ℕ} (hn : 2^128 ≤ N) :
    (possible (primes (eight hn)) N).card^2 ≤ N * 2^(8*(rank N+1)) := by
  let k := rank N
  let A := primes (eight hn)
  have hk : 8 ≤ k := eight hn
  obtain ⟨lo,hi⟩ := rank_bounds (N:=N) (by omega)
  have main : (possible A N).card ≤ 2^(k+2) * (2^(k+1))^(k+2) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans
      ((power_bound A (by omega) (Nat.succ_pos k) hi.le).trans
        (Nat.mul_le_mul_right _ (cost hk)))
  apply (Nat.pow_le_pow_left main 2).trans
  rw [← pow_mul, ← pow_add, ← pow_mul,
    show (k+2+(k+1)*(k+2))*2 = 2*(k*k)+8*(k+1) by ring, pow_add]
  exact Nat.mul_le_mul_right _ lo

theorem estimate {X : ℕ} {bs : List ℕ} (hn : 2^128 ≤ 2*X+2)
    (full : (tests X).toFinset ⊆ bs.toFinset) :
    (mistakes X bs).card^2 ≤ (2*X+2) * 2^(8*(rank (2*X+2)+1)) := by
  let A := primes (eight hn)
  have all : ∀ i, A.b i ∈ bs := fun i =>
    List.mem_toFinset.mp (full (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have sub := (card_le_card (contained (X:=X) A all)).trans card_image_le
  exact (Nat.pow_le_pow_left sub _).trans (raw hn)

def cap {X : ℕ} {bs : List ℕ} (hn : 2^128 ≤ 2*X+2)
    (full : (tests X).toFinset ⊆ bs.toFinset) : Cap X bs where
  value := ((2*X+2) * 2^(8*(rank (2*X+2)+1))).sqrt
  valid := Nat.le_sqrt.mpr (by rw [← sq]; exact estimate hn full)

theorem gap {X E : ℕ} {bs : List ℕ}
    (a : (mistakes X bs).card^2 ≤ E) (b : E < (passes X bs).card^2) :
    0 < ShiftTest.T X := by
  have h := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (a.trans_lt b)
  have := balance X bs
  omega

theorem from_sparse
    (h : ∀ B : ℕ, ∃ X > B, 2^128 ≤ 2*X+2 ∧
      (2*X+2) * 2^(8*(rank (2*X+2)+1)) < (passes X (tests X)).card^2) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro B
  obtain ⟨X,g,hn,low⟩ := h B
  refine ⟨X,g,(TwinClosure.gap_iff X).mpr ?_⟩
  apply gap (bs:=tests X) _ low
  exact estimate hn (Subset.refl _)

#print axioms estimate
#print axioms from_sparse
end
end ShiftTest.Facts.Products.Sparse
