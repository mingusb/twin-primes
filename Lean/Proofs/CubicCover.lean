module
public import CubicSum

@[expose] public section


/-! One count over all large factors. The cost of a smaller factor at
prime p is proportional to max(D³,p). No truncation at a large prime
and no overlapping box charges. -/
namespace PrimeWindows.Benchmark.Rectangle
open Finset ShiftTest.Facts ShiftTest.Facts.Fixed Classical
noncomputable section

def wedge (L N D T : ℕ) :=
  (sieve pair L (T^3)).biUnion (fun p => line pair (N / max (D^3) p) p)

theorem wedge_price {L D : ℕ} (l : 3 < 2^L) (d : 0 < D) (N T : ℕ)
    (last : D ≤ T) : 2*D^3 * (5*L*(wedge L N D T).card) ≤ 11*N*(3*D+2) := by
  let S (t : ℕ) := sieve pair L (t^3)
  let f (p : ℕ) := (line pair (N / max (D^3) p) p).card
  let g (p : ℕ) := max (D^3) p * f p
  let u (t : ℕ) := 5*L*(∑ p ∈ S t, f p)
  let v (t : ℕ) := 5*L*(∑ p ∈ S t, g p)
  have init : D^3 * u D ≤ v D := by
    unfold u v
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    rw [mul_sum]
    exact sum_le_sum fun p _ => Nat.mul_le_mul_right (f p) (le_max_left _ _)
  have inc (t : ℕ) (_ht : D ≤ t) : t^3*u (t+1)+v t ≤ t^3*u t+v (t+1) := by
    have sub : S t ⊆ S (t+1) := by
      intro p hp
      obtain ⟨z,h⟩ := mem_filter.mp hp
      obtain ⟨z,pr⟩ := Nat.mem_primesLE.mp z
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨z.trans (Nat.pow_le_pow_left (Nat.le_succ _) _),pr⟩,h⟩
    have fresh : t^3*(∑ p ∈ S (t+1) \ S t, f p) ≤ ∑ p ∈ S (t+1) \ S t, g p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨m,n⟩ := mem_sdiff.mp hp
      have z : t^3 < p := by
        by_contra! le
        exact n (mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨le,(sieved pair _ m).1⟩,(mem_filter.mp m).2⟩)
      exact Nat.mul_le_mul_right _ (z.le.trans (le_max_right _ _))
    unfold u v
    rw [← sum_sdiff sub (f:=f), ← sum_sdiff sub (f:=g)]
    nlinarith only [Nat.mul_le_mul_left (5*L) fresh]
  have paid (t : ℕ) (ht : D ≤ t) : v t ≤ 11*N*t := by
    unfold v S
    rw [mul_assoc, mul_right_comm 11]
    apply quota l (d.trans_le ht)
    intro p _
    have b : period pair p * f p ≤ N / max (D^3) p := by
      apply (Nat.mul_le_mul_left _ (show f p ≤ (N / max (D^3) p) / period pair p by
        apply card_image_le.trans
        rw [Nat.card_Icc,Nat.add_sub_cancel])).trans
      exact Nat.mul_div_le _ _
    unfold g
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ b).trans (Nat.mul_div_le _ _)
  apply le_trans _ (sum_cubes d init inc paid T last)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)

theorem wedge_mem {L D N p r : ℕ} (pr : p.Prime) (l : 2^L ≤ p)
    (first : 1 < r) (high : r*p ≤ N) (low : r*D^3 ≤ N)
    (dvd : period pair p ∣ r-1) : r*p ∈ wedge L N D N := by
  have pos := Nat.pos_of_dvd_of_pos dvd (Nat.sub_pos_of_lt first)
  have pp : p ≤ N^3 := ((Nat.le_mul_of_pos_left p (by omega : 0 < r)).trans high).trans
    (Nat.le_self_pow (by decide) _)
  have mem : p ∈ sieve pair L (N^3) :=
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨pp,pr⟩,l,pos⟩
  have u : r ≤ N / max (D^3) p := by
    rw [Nat.le_div_iff_mul_le (pr.pos.trans_le (le_max_right _ _))]
    rcases le_total (D^3) p with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  apply mem_biUnion.mpr
  refine ⟨p,mem,mem_image.mpr ⟨(r-1)/period pair p,mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) dvd) pos
  · exact Nat.div_le_div_right (by omega)
  · rw [Nat.div_mul_cancel dvd,Nat.sub_add_cancel (by omega)]

#print axioms wedge_mem
#print axioms wedge_price

end
end PrimeWindows.Benchmark.Rectangle
