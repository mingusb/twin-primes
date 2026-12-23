module
public import PartnerGrid

@[expose] public section


/-! For two exponents, cancel all common factors before asking how many
large primes can divide a difference. Average the resulting costs on a
rectangle. No estimate for the frequency of primes in residue classes. -/
namespace PrimeWindows.Benchmark.Rectangle
open Finset RemainderPairs ShiftTest.Facts.Fixed
noncomputable section

abbrev Pt := ℕ × ℕ
def index (z : Pt) (i : Fin 2) := if i = 0 then z.1 else z.2
def val (z : Pt) : ℕ := 2^z.1 * 3^z.2
def grid2 (a b : ℕ) := range a ×ˢ range b
def dict (a b : ℕ) := (grid2 a b).image val
def charge (z y : Pt) := 5*delta z.1 y.1 + 8*delta z.2 y.2
def small (z y : Pt) : Pt := (z.1-y.1,z.2-y.2)
def common (z y : Pt) : Pt := (min z.1 y.1,min z.2 y.2)

theorem asWord (z : Pt) : val z = word pair (index z) := by
  rw [word,Fin.prod_univ_two]
  rfl

theorem inject : Function.Injective val := by
  intro z y h
  rw [asWord,asWord] at h
  have eq := word_unique pair h
  exact Prod.ext (congrFun eq 0) (congrFun eq 1)

theorem dict_card (a b : ℕ) : (dict a b).card = a*b := by
  rw [dict,card_image_of_injective _ inject,grid2,card_product,card_range,card_range]

theorem reduced (z y : Pt) : val z = val (common z y) * val (small z y) := by
  have h (i j : ℕ) : min i j + (i-j) = i := by omega
  simp only [val,common,small]
  rw [mul_mul_mul_comm, ←pow_add,←pow_add,h,h]

theorem clear_common {p : ℕ} (hp : p.Prime) (hi : 3 < p) {z y : Pt}
    (e : val z ≡ val y [MOD p]) : val (small z y) ≡ val (small y z) [MOD p] := by
  have ok : Nat.Coprime p (val (common z y)) :=
    ((Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).pow_right _).mul_right
      ((Nat.coprime_of_lt_prime (by decide : 3 ≠ 0) hi hp).pow_right _)
  have h : common y z = common z y := by simp [common,min_comm]
  rw [reduced z y,reduced y z,h] at e
  exact Nat.ModEq.cancel_left_of_coprime ok e

theorem short_power (z y : Pt) :
    val (small z y)^5 ≤ 2^(charge z y) := by
  unfold val small charge delta
  rw [mul_pow,←pow_mul,←pow_mul,pow_add]
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right (by decide)
    simp only
    omega
  calc
    _ = (3^5)^(z.2-y.2) := by rw [←pow_mul,mul_comm]
    _ ≤ (2^8)^(z.2-y.2) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem reduced_delta {z y : Pt} {p L : ℕ} (hp : p.Prime) (big : 2^L ≤ p)
    (hi : 3 < p) (ne : val z ≠ val y) (e : val z ≡ val y [MOD p]) :
    p ∈ largeFactors L (delta (val (small z y)) (val (small y z))) := by
  apply delta_mem hp big _ (clear_common hp hi e)
  intro q
  have h : common y z = common z y := by simp [common,min_comm]
  exact ne (by rw [reduced z y,reduced y z,q,h])

theorem power_cost (z y : Pt) (L : ℕ) :
    5*(L*(largeFactors L (delta (val (small z y)) (val (small y z)))).card) ≤
    charge z y := by
  let n := delta (val (small z y)) (val (small y z))
  have b : n^5 ≤ 2^(charge z y) := by
    rcases le_total (val (small z y)) (val (small y z)) with h|h
    · apply (Nat.pow_le_pow_left (show n ≤ val (small y z) by unfold n delta; omega) 5).trans
      simpa [charge,delta,add_comm] using short_power y z
    exact (Nat.pow_le_pow_left (show n ≤ val (small z y) by unfold n delta; omega) 5).trans
      (short_power z y)
  by_cases hn : n = 0
  · change 5*(L*(largeFactors L n).card) ≤ _
    simp [hn,largeFactors]
  have dvd : (∏ p ∈ largeFactors L n, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have bound := (pow_card_le_prod (largeFactors L n) id (2^L)
    (fun _ h => (mem_filter.mp h).2)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dvd)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 5, pow_mul, pow_mul]
  exact (Nat.pow_le_pow_left bound 5).trans b

#print axioms inject
#print axioms clear_common
#print axioms power_cost
end
end PrimeWindows.Benchmark.Rectangle
