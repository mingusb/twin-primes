module
public import FactSieveSquare
public import GapFlankMean

@[expose] public section


/-! An upper sieve for general finite sets of prohibited residues, using
the complete-period identity from the two-residue test. No information
on the distribution of primes in progressions enters this module. -/
namespace PrimeWindows.Gap.Guard
open Finset Classical ShiftTest.Facts.Sieve
noncomputable section

abbrev Mask := (p : ℕ) → Finset (ZMod p)
def Safe (A : Mask) (P : Finset ℕ) := ShiftTest.Facts.Sieve.admissible 1 P ∧ ∀ p ∈ P, 2 * (A p).card ≤ p

def odds (A : Mask) (p : ℕ) : ℝ := (A p).card / ((p:ℝ)-(A p).card)
def cell (A : Mask) (p : ℕ) (x : ZMod p) : ℝ := if x ∈ A p then -1 else odds A p
def volume (A : Mask) (S : Finset ℕ) : ℝ := ∏ p ∈ S, odds A p
def row (A : Mask) (S : Finset ℕ) (r : ℕ) := ∏ p ∈ S, cell A p r
def cross (A : Mask) (S T : Finset ℕ) (p : ℕ) (x : ZMod p) :=
  (if p ∈ S then cell A p x else 1) * (if p ∈ T then cell A p x else 1)
def diag (A : Mask) (S T : Finset ℕ) := if S=T then volume A S else 0

variable {A : Mask} {P S T : Finset ℕ} {p : ℕ}

theorem Safe.restrict (s : Safe A P) (u : S ⊆ P) : Safe A S :=
  ⟨fun i h => s.1 i (u h), fun i h => s.2 i (u h)⟩

theorem bounds (s : Safe A S) (m : p ∈ S) :
    0 < (p:ℝ)-(A p).card ∧ 0 ≤ odds A p ∧ odds A p ≤ 1 := by
  have u := (s.1 p m).2.1
  have h := s.2 p m
  have l : ((A p).card:ℝ) < p := by exact_mod_cast (show (A p).card < p by omega)
  have e : ((A p).card:ℝ) + (A p).card ≤ p := by
    exact_mod_cast (show (A p).card + (A p).card ≤ p by omega)
  have r := sub_pos.mpr l
  exact ⟨r,div_nonneg (Nat.cast_nonneg _) r.le,(div_le_one r).mpr (by linarith)⟩

theorem moments (s : Safe A S) (m : p ∈ S) [NeZero p] :
    (∑ x : ZMod p, cell A p x) = 0 ∧
    (∑ x : ZMod p, cell A p x * cell A p x) = p * odds A p := by
  have calc_sum (a b : ℝ) :
      (∑ x : ZMod p, if x ∈ A p then a else b) =
      (A p).card * a + ((p:ℝ)-(A p).card) * b := by
    rw [← sum_filter_add_sum_filter_not _ (fun x => x ∈ A p)]
    have u : univ.filter (fun x => x ∈ A p) = A p := by ext; simp
    have v : univ.filter (fun x => x ∉ A p) = univ \ A p := by ext; simp
    simp only [u,v]
    rw [sum_congr (s₁ := A p) rfl (g := fun _ => a)
      (fun _ h => ite_eq_left h),sum_congr (s₁ := univ \ A p) rfl (g := fun _ => b)
      (fun _ h => ite_eq_right (mem_sdiff.mp h).2)]
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),
      card_univ, Nat.cast_sub (card_le_univ _),ZMod.card]
  have g := (bounds s m).1
  have t (x : ZMod p) :
      cell A p x * cell A p x = if x ∈ A p then 1 else odds A p * odds A p := by
    simp only [cell]; split <;> simp
  simp_rw [t]
  unfold cell
  rw [calc_sum,calc_sum]
  unfold odds
  constructor <;> field_simp <;> ring

theorem complete (a : Safe A S) (b : Safe A T) :
    (∑ n ∈ range (modulus (S ∪ T)), row A S n * row A T n) =
      (modulus (S ∪ T):ℝ) * diag A S T := by
  have c : Safe A (S ∪ T) := ⟨admissible_union a.1 b.1,
    fun i h => (mem_union.mp h).elim (a.2 i) (b.2 i)⟩
  have f (n : ℕ) : row A S n * row A T n = ∏ l ∈ S ∪ T, cross A S T l (↑(1*n)) := by
    have i : (S ∪ T).filter (· ∈ S) = S := by ext; simp
    have j : (S ∪ T).filter (· ∈ T) = T := by ext; simp
    unfold cross
    rw [one_mul,prod_mul_distrib,←prod_filter,←prod_filter,i,j]
    rfl
  simp only [f]
  rw [residue_sum c.1 (cross A S T),diag]
  by_cases eq : S=T
  · subst T
    rw [ite_eq_left rfl,union_idempotent,modulus,volume,Nat.cast_prod,←prod_mul_distrib]
    apply prod_congr rfl
    intro l hl
    let : NeZero l := ⟨(a.1 l hl).1.ne_zero⟩
    rw [to_field]
    simpa only [cross,ite_eq_left hl] using (moments a hl).2
  rw [ite_eq_right eq,mul_zero]
  obtain ⟨l,hl⟩ := not_forall.mp (mt Finset.ext eq)
  have hm : l ∈ S ∪ T := mem_union.mpr (by tauto)
  let : NeZero l := ⟨(c.1 l hm).1.ne_zero⟩
  apply prod_eq_zero hm
  rw [to_field]
  by_cases u : l ∈ S
  · have v : l ∉ T := by tauto
    simpa only [cross,ite_eq_left u,ite_eq_right v,mul_one] using (moments c hm).1
  have v : l ∈ T := by tauto
  simpa only [cross,ite_eq_right u,ite_eq_left v,one_mul] using (moments c hm).1

theorem periodic {r Q : ℕ} (a : ∀ l ∈ S, l ∣ Q) :
    row A S (Q+r) = row A S r := by
  apply prod_congr rfl
  intro l hl
  have z : (Q : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (a l hl)
  simp only [Nat.cast_add,z,zero_add]

theorem tall (a : Safe A S) (r : ℕ) : |row A S r| ≤ 1 := by
  unfold row
  rw [Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i h => ?_)
  unfold cell
  split
  · simp
  rw [abs_of_nonneg (bounds a h).2.1]
  exact (bounds a h).2.2

#print axioms complete
end
end PrimeWindows.Gap.Guard
