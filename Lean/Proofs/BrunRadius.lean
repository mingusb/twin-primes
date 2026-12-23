module
public import BrunOneSided

@[expose] public section


namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- The five occupancy lines all have slope at most 38 in count. -/
theorem delta {n m d : ℕ} (h : n ≤ m+d) :
    radial lanes n ≤ radial lanes m + 38*d := by
  rw [radial,radial,same_table]
  suffices lipschitz : ∀ xs : List Line, (∀ x ∈ xs, 6000000000000 ≤ 76*x.rate) →
      best xs n ≤ best xs m+38*d from lipschitz table (by decide)
  intro xs z
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at z
    have v := ih z.2
    change max (inset x n) (best xs n) ≤ max (inset x m) (best xs m)+38*d
    have y : inset x n ≤ inset x m + 38*d := by
      unfold inset
      have p : 0 < 2*x.rate := by omega
      have f : M*(n-2*x.cost) ≤ M*(m-2*x.cost)+38*d*(2*x.rate) := by
        calc
          _ ≤ M*((m-2*x.cost)+d) := Nat.mul_le_mul_left _ (by omega)
          _ = M*(m-2*x.cost)+6000000000000*d := by rw [Nat.mul_add];rfl
          _ ≤ _ := Nat.add_le_add_left (by
            rw [show 38*d*(2*x.rate) = 76*x.rate*d by ring]
            exact Nat.mul_le_mul_right _ z.1) _
      have k := Nat.div_le_div_right (c:=2*x.rate) f
      rw [Nat.add_mul_div_right _ _ p] at k
      omega
    omega

theorem radius {n : ℕ} : radial lanes n ≤ 38*n := by
  have v := delta (n:=n) (m:=0) (d:=n) (by omega)
  rw [show radial lanes 0 = 0 by rw [radial,same_table];decide,zero_add] at v
  exact v
#print axioms radius
end
end PrimeWindows.Brun.Repair
