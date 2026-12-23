module
public import FactTwoBases
public import Mathlib.NumberTheory.Primorial

@[expose] public section


/-! A fixed family of prime bases. The least common multiple of their
multiplicative orders modulo r is the spacing between possible exponents.
The order may be zero for a nonunit. Such a period never divides a
positive exponent, and is excluded from all the counting sets below. -/
namespace ShiftTest.Facts.Fixed
open Finset
noncomputable section

structure Basis (k : ℕ) where
  b : Fin k → ℕ
  prime : ∀ i, (b i).Prime
  unique : Function.Injective b
  bits : ℕ
  bound : (∏ i, b i) ≤ 2^bits

variable {k : ℕ} (A : Basis k)

def period (r : ℕ) := univ.lcm fun i => orderOf (A.b i : ZMod r)

def word (x : Fin k → ℕ) := ∏ i, A.b i ^ x i

def grid (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => range (D+1)

theorem grid_mem {x : Fin k → ℕ} {D : ℕ} : x ∈ grid k D ↔ ∀ i, x i ≤ D := by
  simp [grid]

theorem grid_size (k D : ℕ) : (grid k D).card = (D+1)^k := by
  simp [grid,Fintype.card_piFinset]

theorem word_factor (x : Fin k → ℕ) (i : Fin k) :
    (word A x).factorization (A.b i) = x i := by
  unfold word
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (A.prime j).ne_zero),
      Finsupp.finsetSum_apply, sum_eq_single i]
  · simp [(A.prime i).factorization_pow]
  · intro j _ ne
    rw [(A.prime j).factorization_pow]
    exact Finsupp.single_eq_of_ne (fun e => ne (A.unique e.symm))
  · simp

theorem word_unique : Function.Injective (word A) := by
  intro x y e
  funext i
  rw [← word_factor A x i, e, word_factor]

theorem word_mul (x y : Fin k → ℕ) : word A (x+y) = word A x * word A y := by
  simp [word,pow_add,prod_mul_distrib]

theorem word_size {x : Fin k → ℕ} {D : ℕ} (h : x ∈ grid k D) :
    word A x ≤ 2^(A.bits * D) := by
  calc
    _ ≤ ∏ i, A.b i ^ D := prod_le_prod fun i _ =>
      Nat.pow_le_pow_right (A.prime i).pos (grid_mem.mp h i)
    _ = (∏ i, A.b i)^D := prod_pow _ _ _
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left A.bound _

theorem period_dvd {r d : ℕ} (h : ∀ i, (A.b i : ZMod r)^d = 1) :
    period A r ∣ d :=
  lcm_dvd fun i _ => orderOf_dvd_of_pow_eq_one (h i)

theorem word_root (r : ℕ) (x : Fin k → ℕ) :
    (word A x : ZMod r)^(period A r) = 1 := by
  unfold word
  rw [Nat.cast_prod,← prod_pow]
  apply prod_eq_one
  intro i _
  rw [Nat.cast_pow,← pow_mul,mul_comm,pow_mul]
  have u : (A.b i : ZMod r)^(period A r) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_lcm (mem_univ i))
  rw [u,one_pow]

/-- A short period forces a collision among distinct ordinary integers. -/
theorem collision {r D : ℕ} (hk : 0 < k) (hr : r.Prime)
    (hp : 0 < period A r) (low : period A r ≤ D^k) :
    ∃ x ∈ grid k D, ∃ y ∈ grid k D, x ≠ y ∧
      (word A x : ZMod r) = (word A y : ZMod r) := by
  let : Fact r.Prime := ⟨hr⟩
  let : DecidableEq (ZMod r) := Classical.decEq _
  let roots := Polynomial.nthRootsFinset (period A r) (1 : ZMod r)
  have cnt : roots.card ≤ period A r :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have lt : roots.card < (grid k D).card := by
    rw [grid_size]
    exact (cnt.trans low).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hk.ne')
  exact exists_ne_map_eq_of_card_lt_of_maps_to (f:=fun x => (word A x : ZMod r)) lt
    fun x _ => (Polynomial.mem_nthRootsFinset hp _).mpr (word_root A r x)

/-- Shift the two exponents by the same nonnegative vector. With one
endpoint fixed at the center, only (2D+1)^k differences must be counted. -/
theorem centered {r D : ℕ} (hk : 0 < k) (hr : r.Prime)
    (hp : 0 < period A r) (low : period A r ≤ D^k) :
    ∃ z ∈ grid k (2*D), word A z ≠ word A (fun _ => D) ∧
      word A z ≡ word A (fun _ => D) [MOD r] := by
  obtain ⟨x,hx,y,hy,ne,e⟩ := collision A hk hr hp low
  let v (i : Fin k) := D - y i
  have eq : y + v = fun _ => D := by
    funext i
    exact Nat.add_sub_of_le (grid_mem.mp hy i)
  refine ⟨x+v, grid_mem.mpr fun i => ?_, ?_, ?_⟩
  · change x i + (D-y i) ≤ 2*D
    have := grid_mem.mp hx i
    omega
  · rw [← eq]
    exact fun u => ne (add_right_cancel (word_unique A u))
  · rw [← eq,word_mul,word_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ r).mp
    rw [Nat.cast_mul,Nat.cast_mul,e]

#print axioms centered
end
end ShiftTest.Facts.Fixed
