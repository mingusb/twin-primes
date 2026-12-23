module
public import GapMeanFee

@[expose] public section


/-! A single forbidden offset h can overlap the 34 original residues
for many primes. Summing its full cost over h costs only a constant per
position, with no logarithmic loss and no uniformity assumption on h. -/
namespace PrimeWindows.Gap.Flanks
open Finset Classical
noncomputable section

variable {H P : Finset ℕ} {h : ℤ}

def delta (a : ℕ) (h : ℤ) : ℕ := (h-a).natAbs
def collision (H : Finset ℕ) (h : ℤ) (p : ℕ) : Prop := ∃ a ∈ H, p ∣ delta a h
def factor (H P : Finset ℕ) (h : ℤ) : ℝ :=
  ∏ p ∈ P, if collision H h p then fee p else 1
def single (P : Finset ℕ) (h : ℤ) (a : ℕ) : ℝ :=
  ∏ p ∈ P, if p ∣ delta a h then fee p else 1

theorem at_least_one (big : ∀ p ∈ P, 140 < p) (a : ℕ) (j : ℤ) :
    1 ≤ single P j a := by
  apply one_le_prod₀
  intro p hp
  split
  · exact (one_fee (big p hp)).1
  · exact le_rfl

theorem infl_nn (P : Finset ℕ) (n : ℕ) : 0 ≤ inflation P n := by
  apply prod_nonneg
  intro p _
  split <;> positivity

theorem at_most_sum (big : ∀ p ∈ P, 140 < p) (size : H.card = 34) (j : ℤ) :
    factor H P j ≤ ∑ a ∈ H, inflation P (delta a j) := by
  have f : factor H P j ≤ ∏ a ∈ H, single P j a := by
    unfold factor single
    rw [prod_comm (s := H) (t := P)]
    apply prod_le_prod₀
    · intro p hp
      split
      · exact zero_le_one.trans (one_fee (big p hp)).1
      · exact zero_le_one
    intro p hp
    have good (a : ℕ) (_m : a ∈ H) : 1 ≤ if p ∣ delta a j then fee p else 1 := by
      split
      · exact (one_fee (big p hp)).1
      · exact le_rfl
    split
    next u =>
      obtain ⟨a,m,v⟩ := u
      rw [← prod_erase_mul _ _ m]
      have r := one_le_prod₀ (s := H.erase a) (fun i o => good i (mem_of_mem_erase o))
      rw [ite_eq_left v]
      exact le_mul_of_one_le_left (zero_le_one.trans (one_fee (big p hp)).1) r
    next => exact one_le_prod₀ good
  obtain ⟨a,ha,high⟩ := exists_max_image H (single P j) (card_pos.mp (by omega))
  have v := prod_le_prod₀ (fun i (_ : i ∈ H) => zero_le_one.trans (at_least_one big i j)) high
  rw [prod_const,size] at v
  refine (f.trans v).trans (le_trans ?_ (single_le_sum
    (f := fun i => inflation P (delta i j)) (fun _ _ => infl_nn ..) ha))
  unfold single inflation
  rw [←prod_pow]
  apply prod_le_prod₀
  · intro p hp
    exact Even.pow_nonneg (by decide : Even 34) _
  intro p hp
  split
  · exact (one_fee (big p hp)).2
  · simp

theorem one_side {S : Finset ℤ} (pr : ∀ p ∈ P, Nat.Prime p)
    (large : ∀ p ∈ P, 140 < p) (a N : ℕ)
    (inside : ∀ j ∈ S, 0 < delta a j ∧ delta a j ≤ N)
    (inj : Set.InjOn (delta a) S) :
    (∑ j ∈ S, inflation P (delta a j)) ≤ (N:ℝ)*2 := by
  have sub : S.image (delta a) ⊆ Ioc 0 N := by
    intro n hn
    obtain ⟨j,m,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr (inside j m)
  have t := (sum_le_sum_of_subset_of_nonneg (f := inflation P) sub
    (fun _ _ _ => infl_nn ..)).trans (average pr large N)
  rwa [sum_image inj] at t

theorem for_one_mark {G : Finset ℤ} (pr : ∀ p ∈ P, Nat.Prime p)
    (big : ∀ p ∈ P, 140 < p) {a D R : ℕ} (small : a ≤ D)
    (bounds : ∀ j ∈ G, -(R:ℤ) ≤ j ∧ j ≤ (D:ℤ)+R ∧ j ≠ a) :
    (∑ j ∈ G, inflation P (delta a j)) ≤ ((D:ℝ)+R)*4 := by
  have all (j) (m : j ∈ G) : 0 < delta a j ∧ delta a j ≤ D+R := by
    have := bounds j m
    unfold delta
    omega
  have l := one_side (S := G.filter (fun j => j < a)) pr big a (D+R)
    (fun _ m => all _ (mem_filter.mp m).1) (by
      intro i hi j hj eq
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      unfold delta at eq
      omega)
  have r := one_side (S := G.filter (fun j => ¬j < a)) pr big a (D+R)
    (fun _ m => all _ (mem_filter.mp m).1) (by
      intro i hi j hj eq
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      unfold delta at eq
      omega)
  have k := add_le_add l r
  rw [sum_filter_add_sum_filter_not, Nat.cast_add] at k
  linarith only [k]

theorem total_factor {G : Finset ℤ} (pr : ∀ p ∈ P, Nat.Prime p)
    (big : ∀ p ∈ P, 140 < p) {D R : ℕ} (size : H.card = 34)
    (small : ∀ a ∈ H, a ≤ D)
    (bounds : ∀ j ∈ G, -(R:ℤ) ≤ j ∧ j ≤ (D:ℤ)+R ∧ ∀ a ∈ H, j ≠ a) :
    (∑ j ∈ G, factor H P j) ≤ 136 * ((D:ℝ)+R) := by
  apply le_trans (sum_le_sum (s := G) fun j _ => at_most_sum big size j)
  rw [sum_comm]
  have t := sum_le_sum (s := H) fun a m => for_one_mark (G := G) (R := R)
    pr big (small a m) (fun j hj =>
      ⟨(bounds j hj).1,(bounds j hj).2.1,(bounds j hj).2.2 a m⟩)
  rw [sum_const,nsmul_eq_mul,size] at t
  exact t.trans (by norm_num; linarith)

#print axioms at_most_sum
#print axioms total_factor
end
end PrimeWindows.Gap.Flanks
