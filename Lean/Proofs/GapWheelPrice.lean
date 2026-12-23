module
public import GapResidueCap

@[expose] public section


/-! Periodic thinning and the large-prime sieve operate on disjoint
primes. The cost of finite endpoints is retained for every class. -/
namespace PrimeWindows.Gap.Flanks
open Guard Finset Classical Bare Progression Bands Benchmark ShiftTransfer ShiftTest SieveKit
noncomputable section
variable {H S : Finset ℕ} {z : Trial H} {Z R M x a q r : ℕ}

def lengthAt (x q : ℕ) := (x-1)/q+1

theorem same_period (pos : 0 < q) (sub : S ⊆ band x) (modulo : ∀ n ∈ S, n%q = a)
    (ne : S.Nonempty) :
    ∃ b f, (∀ i ∈ S, i = b+q*f i) ∧ (S.image f) ⊆ range (lengthAt x q) := by
  let b := S.min' ne
  let f (i : ℕ) := i/q - b/q
  have low : b ∈ S := min'_mem _ ne
  have split (i : ℕ) (hi : i ∈ S) : i = b+q*f i := by
    have h : b ≤ i := min'_le _ _ hi
    have r := Nat.mod_add_div i q
    have s := Nat.mod_add_div b q
    rw [modulo i hi] at r
    rw [modulo b low] at s
    unfold f
    rw [Nat.mul_sub]
    omega
  refine ⟨b,f,split,?_⟩
  intro y m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  have h := (inside.mp (sub hi)).2
  have t := (inside.mp (sub low)).1
  have k := split i hi
  have bound : f i * q ≤ x-1 := by rw [mul_comm]; omega
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le
    pos).mpr bound))

theorem period_price (w : WheelCap H Z q r) (fit : Fit H) (sub : S ⊆ band x)
    (modulo : ∀ n ∈ S, n%q = a) (hz : 1 < Z)
    (cut : Z^280 ≤ M) (ok : ∀ n ∈ S, Clear H Z n) :
    (S.card:ℝ) ≤ min (lengthAt x q : ℝ) (cost34 (lengthAt x q) Z M) := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,cost34]; exact le_min (by positivity) (by positivity)
  obtain ⟨b,f,split,lim⟩ := same_period w.pos sub modulo h
  have co (i) (m : i ∈ S.image f) : Clear H Z (b+q*i) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp m
    rw [←split n hn]
    exact ok n hn
  have bound := marked_count fit hz cut w.safe lim co
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    exact (split i hi).trans ((congrArg (fun n => b+q*n) e).trans (split j hj).symm)
  have size := card_le_card lim
  rw [card_image_of_injOn inj,card_range] at size
  rw [card_image_of_injOn inj] at bound
  exact le_min (by exact_mod_cast size) bound

def periodic (x q r : ℕ) (rough : ℝ) := (r:ℝ)*min (lengthAt x q : ℝ) rough

theorem multiple_periods (w : WheelCap H Z q r) (fit : Fit H) (sub : S ⊆ band x)
    (modulo : ∀ n ∈ S, n%qstep = a) (hz : 1 < Z) (cut : Z^280 ≤ M)
    (ok : ∀ n ∈ S, Clear H Z n) :
    (S.card:ℝ) ≤ periodic x q r (cost34 (lengthAt x q) Z M) := by
  let T := residues S q
  let c := min (lengthAt x q:ℝ) (cost34 (lengthAt x q) Z M)
  have pc : 0 ≤ c := by unfold c cost34; exact le_min (by positivity) (by positivity)
  have aux (j) (_ : j ∈ T) : ((S.filter (fun i => i%q = j)).card:ℝ) ≤ c := by
    exact period_price w fit ((filter_subset _ _).trans sub) (fun n h => (mem_filter.mp h).2)
      hz cut (fun n h => ok n (mem_filter.mp h).1)
  have sum := sum_le_sum aux
  have total := card_eq_sum_card_fiberwise (s:=S) (t:=T) (f:=(· % q))
    (fun n h => mem_image_of_mem _ h)
  rw [sum_const,nsmul_eq_mul] at sum
  rw [total,Nat.cast_sum]
  exact sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w.bound S ok a modulo) pc)

#print axioms multiple_periods
end
end PrimeWindows.Gap.Flanks
