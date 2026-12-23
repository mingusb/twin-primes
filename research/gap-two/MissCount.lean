import MissFamilies

/-! Each four consecutive composite multiplicities, counted together,
eventually outnumber any constant multiple of the twin-prime scale.
This says nothing about the relative sizes of the four individual
classes. The set of test primes is finite and chosen before X. -/
namespace GapTwo.Miss
open Strip Finset Filter Real Classical
noncomputable section

def rate (j q : ℕ) := (1:ℝ) / (2 * part j q)

theorem unbounded (j : ℕ) (C : ℝ) : ∃ n : ℕ, C < ∑ q ∈ Drift.panel n, rate j q := by
  let A := 4 * (3:ℝ)^j
  have a : 0 < A := by unfold A;positivity
  obtain ⟨n,h⟩ := (Drift.mu_limit.eventually (eventually_gt_atTop (A*C))).exists
  have b : Drift.mu n ≤ A * ∑ q ∈ Drift.panel n, rate j q := by
    rw [Drift.mu,Drift.center,Finset.mul_sum]
    apply sum_le_sum
    intro q m
    have d : (3:ℝ) ≤ q := by exact_mod_cast (Drift.panel_ok n q m).1
    have v : 0 < (q:ℝ) := by linarith
    unfold rate part A Strip.Survivor.Barrier.g
    push_cast
    rw [←one_div,mul_one_div,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ (3:ℝ)^j by positivity),
      show 0 ≤ (3:ℝ)^j by positivity]
  exact ⟨n,lt_of_mul_lt_mul_left (h.trans_le b) a.le⟩

theorem aggregate (j n : ℕ) : ∀ᶠ X : ℕ in atTop,
    (∑ q ∈ Drift.panel n, rate j q) * forecast X ≤ ((band X j).card:ℝ) := by
  let P := Drift.panel n
  have u : ∀ᶠ X : ℕ in atTop, ∀ q ∈ P, family X j q ⊆ band X j ∧
      rate j q * forecast X < ((family X j q).card:ℝ) := by
    apply (eventually_all_finset P).mpr
    intro q m
    obtain ⟨l,p⟩ := Drift.panel_ok n q m
    have o : Odd (part j q) :=
      ((by decide : Odd (3:ℕ)).pow).mul (p.odd_of_ne_two (by omega))
    exact (inside j p).and (Cof.supply (pos j p) o)
  filter_upwards [u,separate j (Drift.Y n)] with X b sep
  have i : P.biUnion (family X j) ⊆ band X j := by
    intro p m
    obtain ⟨q,g,v⟩ := mem_biUnion.mp m
    exact (b q g).1 v
  have d : Set.PairwiseDisjoint (↑P : Set ℕ) (family X j) := by
    intro q h r k ne
    have l : q ≤ Drift.Y n := by
      change q ∈ Strip.Survivor.Barrier.head (Drift.Y n:ℝ) at h
      exact Nat.cast_le.mp ((Strip.Survivor.Barrier.head_iff (Nat.cast_nonneg _)).mp h).2.1
    exact sep q r (Drift.panel_ok n q h).2 (Drift.panel_ok n r k).2 l ne
  have y : ((P.biUnion (family X j)).card:ℝ) ≤ (band X j).card := Nat.cast_le.mpr (card_le_card i)
  rw [card_biUnion d,Nat.cast_sum] at y
  rw [sum_mul]
  exact (sum_le_sum (fun q h => (b q h).2.le)).trans y

theorem abundant (j : ℕ) (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    C * forecast X < ((band X j).card:ℝ) := by
  obtain ⟨n,h⟩ := unbounded j C
  filter_upwards [aggregate j n,eventually_gt_atTop 1] with X b x
  have c := positive_c₂
  have p : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  exact (mul_lt_mul_of_pos_right h (by unfold forecast;positivity : 0 < forecast X)).trans_le b

#print axioms unbounded
#print axioms aggregate
#print axioms abundant
end
end GapTwo.Miss
