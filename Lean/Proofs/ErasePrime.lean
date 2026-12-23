module
public import GramBound
public import Localize

@[expose] public section


namespace PrimeWindows.Gap.Erase
open Progression Finset Form Localize Published Bare.Price Filter
noncomputable section
set_option maxHeartbeats 1600000

/-! On a prime at a mark, erase every allowed squarefree insertion
in that coordinate. Root labels are arbitrary. Summing over labels
avoids any injectivity assumption on the projected tuples. -/
def factor (p m : ℕ) : ℝ :=
  (1 - if p ∣ m then (p:ℝ) else 0) / ((p:ℝ)-1)
def column (q m : ℕ) := ∏ p ∈ q.primeFactors, factor p m

theorem erase_at_prime {q m : ℕ} (sf : Squarefree q)
    (small : ∀ p ∈ q.primeFactors, p < m) (hp : Nat.Prime m) :
    column q m = (q.totient:ℝ)⁻¹ := by
  have nm (p : ℕ) (pa : p ∈ q.primeFactors) : ¬p ∣ m := by
    intro hd
    exact (hp.eq_one_or_self_of_dvd p hd).elim
      (Nat.prime_of_mem_primeFactors pa).ne_one (small p pa).ne
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
    Nat.div_self (Nat.pos_of_ne_zero sf.ne_zero),one_mul,Nat.cast_prod,← prod_inv_distrib]
  apply prod_congr rfl
  intro p pa
  simp only [factor,nm p pa,ite_false,sub_zero,one_div,
    Nat.cast_sub (Nat.prime_of_mem_primeFactors pa).one_lt.le,Nat.cast_one]

structure Roots (H : Finset ℕ) (x : ℕ) where
  labels : Finset ℕ
  atMark : ℕ → ℕ → ℕ
  free : ∀ r ∈ labels, ∀ h ∈ H, Squarefree (atMark r h)
  cap : ∀ r ∈ labels, ∀ h ∈ H, ∀ p ∈ (atMark r h).primeFactors, p ≤ x

def scale (x : ℕ) : ℝ :=
  let W := wheel (cutoff x)
  ((Nat.totient W:ℝ) * Real.log x) / W

variable {H : Finset ℕ} {x : ℕ}
def full (R : Roots H x) (n : ℕ) (f : Vec) :=
  (scale x)⁻¹^34 * ∑ r ∈ R.labels, f r * ∏ h ∈ H, column (R.atMark r h) (n+h)

def reduced (R : Roots H x) (n i : ℕ) (f : Vec) :=
  (scale x)⁻¹^33 * ∑ r ∈ R.labels,
    (f r * ((scale x) * (R.atMark r i).totient)⁻¹) *
      ∏ h ∈ H.erase i, column (R.atMark r h) (n+h)

theorem erase_column (R : Roots H x) {n i : ℕ} (hn : x < n) (hi : i ∈ hits H n)
    (f : Vec) : full R n f = reduced R n i f := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hi
  rw [full,reduced,mul_sum,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [← prod_erase_mul H (fun h => column (R.atMark r h) (n+h)) hm,
    erase_at_prime (R.free r hr i hm) (fun p pa =>
      lt_of_le_of_lt (R.cap r hr i hm p pa) (by omega)) hp, mul_inv_rev]
  ring

theorem subtract (R : Roots H x) (n : ℕ) (f g : Vec) :
    full R n (f-g) = full R n f - full R n g := by
  simp only [full,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]

#print axioms erase_column
