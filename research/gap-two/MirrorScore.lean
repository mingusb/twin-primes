import MirrorScale

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- The long divisor sum uses only the primality of the starting p.
This score replaces the entire short sum by its finite model. -/
def score (D X : ℕ) := (log D * (primes X).card - right D X) / total D

theorem margin {θ ε : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ (X:ℝ)^θ →
      (log X)^j * |score D X - jackpot X| ≤ ε * forecast X := by
  filter_upwards [uniform t s j (half_pos e),small_powers j (half_pos e),
      eventually_gt_atTop 1] with X u v x D h d
  have a : (log X)^j * |score D X - capital X| ≤ ε/2 * forecast X := u D h d
  have l := log_pos (by exact_mod_cast x : (1:ℝ) < X)
  have b : score D X - jackpot X = score D X - capital X + extras X := by
    rw [separated];ring
  rw [b]
  have k := abs_add_le (score D X - capital X) (extras X)
  rw [abs_of_nonneg (extras_pos X)] at k
  have r := mul_le_mul_of_nonneg_left k (pow_nonneg l.le j)
  rw [mul_add] at r
  linarith only [a,r,v]

theorem surrogate {θ ε : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) (e : 0 < ε)
    (u : ∀ N : ℕ, ∃ X ≥ N, ∃ D : ℕ, 1 ≤ D ∧ (D:ℝ) ≤ (X:ℝ)^θ ∧
      ε * forecast X ≤ (log X)^j * score D X) : Shared.Goal := by
  obtain ⟨M,b⟩ := eventually_atTop.1 (margin t s j (half_pos e))
  intro N
  obtain ⟨X,l,D,h,d,a⟩ := u (M+N+2)
  have g := b X (by omega) D h d
  have w : 1 < X := by omega
  have r := mul_le_mul_of_nonneg_left (le_abs_self (score D X - jackpot X))
    (pow_nonneg (log_pos (Nat.one_lt_cast.mpr w)).le j)
  have p : 0 < jackpot X := by
    have q := mul_pos e (Moving.positive w)
    apply pos_of_mul_pos_right _ (pow_nonneg (log_pos (Nat.one_lt_cast.mpr w)).le j)
    linarith only [g,q,r,a]
  have k := (compare (X:=X) (by omega)).2
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (Soft.twins X).card from
    Nat.cast_pos.mp (pos_of_mul_pos_right (p.trans_le k)
      (add_nonneg (log_pos (Nat.one_lt_cast.mpr w)).le (log_nonneg (by norm_num)))))
  obtain ⟨f,y⟩ := mem_filter.mp m
  obtain ⟨z,q⟩ := mem_filter.mp f
  exact ⟨i,lt_of_le_of_lt (by omega) (mem_Ioc.mp z).1,q,y⟩

#print axioms margin
#print axioms surrogate
end
end GapTwo.Mirror
