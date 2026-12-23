import Interval

/-!
Partition each progression into blocks of n consecutive positions.
The first survivor in a nonempty block determines an admissible phase.
The same verified table therefore bounds every block, for arbitrary x.
-/
namespace Calculator.Interval
open PrimeWindows PrimeWindows.Gap Flanks Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400000

theorem blocks_one_class {S : Finset ℕ} {Z q n k a x lim : ℕ} {ps : List ℕ}
    (pos : 0 < q) (np : 0 < n) (small : n < 16383)
    (sub : S ⊆ ShiftTest.band x) (ok : ∀ i ∈ S, Clear h34 Z i)
    (modulo : ∀ i ∈ S, i%q=a)
    (valid : ∀ p ∈ ps, Nat.Prime p ∧ p ≤ Z ∧ n ≤ p*2^k)
    (check : verify lim (menu q k ps) (lane n) = true) :
    S.card ≤ lim * lengthAt x (q*n) := by
  rcases S.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  obtain ⟨b,f,split,inside⟩ := same_period pos sub modulo ne
  let block := fun i => f i / n
  have into (i) (hi : i ∈ S) : block i ∈ range (lengthAt x (q*n)) := by
    have atMost := mem_range.mp (inside (mem_image_of_mem f hi))
    rw [mem_range,lengthAt,← Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ atMost))
  conv_rhs => rw [← card_range (lengthAt x (q*n))]
  apply card_le_mul_card_image_of_maps_to into
  intro t _
  let A := S.filter fun i => block i = t
  change A.card ≤ lim
  rcases A.eq_empty_or_nonempty with empty|ha
  · simp [empty]
  have subset : A ⊆ S := filter_subset _ _
  let u := (A.image f).min' (ha.image f)
  have hu : u ∈ A.image f := min'_mem _ _
  obtain ⟨i,hi,ru⟩ := mem_image.mp hu
  let g : ℕ → ℕ := fun j => f j-u
  have row (j) (hj : j ∈ A) : j = i+q*g j := by
    have le : u ≤ f j := min'_le _ _ (mem_image_of_mem f hj)
    change j = i+q*(f j-u)
    rw [split i (subset hi),ru,add_assoc,← mul_add,Nat.add_sub_of_le le]
    exact split j (subset hj)
  have gsub : A.image g ⊆ range n := by
    intro t' ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have eq : f j / n = f i / n := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
    have lt := Nat.lt_div_mul_add (a:=f j) np
    rw [eq] at lt
    have le := Nat.div_mul_le_self (f i) n
    rw [mem_range]
    unfold g
    omega
  have gok (t') (ht : t' ∈ A.image g) : Clear h34 Z (i+q*t') := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rw [← row j hj]
    exact ok _ (subset hj)
  have inj : Set.InjOn g A := by
    intro j hj r hr same
    exact (row j hj).trans ((congrArg (fun v => i+q*v) same).trans (row r hr).symm)
  rw [← card_image_of_injOn inj]
  have init : (2^(14*n)-1) &&& lane n = lane n := by
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lane_lt n)]
  apply sound (acc:=2^(14*n)-1) small (ok i (subset hi)) gok gsub valid (by rw [init];exact check)
  intro t' ht
  have ht' := mem_range.mp (gsub ht)
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

/-- The wheel controls the number of progressions. The verified phase
table controls every block in each progression. -/
theorem blocks_cap {S : Finset ℕ} {Z q r n k a x lim : ℕ} {ps : List ℕ}
    (w : WheelCap h34 Z q r) (np : 0 < n) (small : n < 16383)
    (sub : S ⊆ ShiftTest.band x) (ok : ∀ i ∈ S, Clear h34 Z i)
    (modulo : ∀ i ∈ S, i%qstep=a)
    (valid : ∀ p ∈ ps, Nat.Prime p ∧ p ≤ Z ∧ n ≤ p*2^k)
    (check : verify lim (menu q k ps) (lane n) = true) :
    S.card ≤ lim * lengthAt x (q*n) * r := by
  apply le_trans _ (Nat.mul_le_mul_left _ (w.bound S ok a modulo))
  apply Finset.card_le_mul_card_image_of_maps_to (f:=(·%q)) (fun _ h => mem_image_of_mem _ h)
  intro b _
  exact blocks_one_class w.pos np small ((filter_subset _ _).trans sub)
    (fun i hi => ok i (mem_filter.mp hi).1) (fun _ m => (mem_filter.mp m).2) valid check

end Calculator.Interval
