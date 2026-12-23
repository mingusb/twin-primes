module
public import MirrorWeights

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def box (D : ℕ) := (odds D ×ˢ odds D).filter fun a => a.1*a.2 ≤ D

theorem inside {D : ℕ} {a : ℕ × ℕ} (m : a ∈ box D) : a.1*a.2 ∈ odds D := by
  obtain ⟨u,v⟩ := mem_filter.mp m
  obtain ⟨j,k⟩ := mem_product.mp u
  obtain ⟨p,_,f⟩ := odds_iff.mp j
  obtain ⟨q,_,g⟩ := odds_iff.mp k
  exact odds_iff.mpr ⟨Nat.mul_pos p q,v,f.mul g⟩

theorem slice {D n : ℕ} (m : n ∈ odds D) :
    ((box D).filter fun a => a.1*a.2 = n) = n.divisorsAntidiagonal := by
  obtain ⟨u,v,o⟩ := odds_iff.mp m
  ext a
  rw [mem_filter,Nat.mem_divisorsAntidiagonal]
  refine ⟨fun h => ⟨h.2,u.ne'⟩,fun h => ⟨?_,h.1⟩⟩
  have dv {d : ℕ} (z : d ∣ n) : d ∈ odds D :=
    odds_iff.mpr ⟨Nat.pos_of_dvd_of_pos z u,(Nat.le_of_dvd u z).trans v,o.of_dvd_nat z⟩
  rw [box,mem_filter,mem_product,h.1]
  exact ⟨⟨dv ⟨_,h.1.symm⟩,dv ⟨_,h.1.symm.trans (mul_comm _ _)⟩⟩,v⟩

/-- Exact cancellation for any real function of the product. The only
surviving product is one. -/
theorem cancel {D : ℕ} (h : 1 ≤ D) (f : ℕ → ℝ) :
    ∑ a ∈ box D, (moebius a.1 : ℝ) * wt (a.1*a.2) * f (a.1*a.2) = f 1 := by
  rw [← sum_fiberwise_of_maps_to (s := box D) (t := odds D)
    (g := fun a => a.1*a.2) (fun _ m => inside m)]
  have g (n) (m : n ∈ odds D) :
      ∑ a ∈ box D with a.1*a.2 = n, (moebius a.1 : ℝ) * wt (a.1*a.2) * f (a.1*a.2) =
        (∑ d ∈ n.divisors, (moebius d : ℝ)) * wt n * f n := by
    rw [slice m, sum_congr (g := fun a => (moebius a.1:ℝ) * wt n * f n) rfl
      (fun a i => by rw [(Nat.mem_divisorsAntidiagonal.mp i).1]),
      Nat.sum_divisorsAntidiagonal (fun d _ => (moebius d:ℝ) * wt n * f n), ←sum_mul, ←sum_mul]
  rw [sum_congr rfl g, sum_eq_single_of_mem 1 (odds_iff.mpr ⟨by decide,h,odd_one⟩)]
  · simp [one]
  · intro n m e
    rw [zero_mass (lt_of_le_of_ne (odds_iff.mp m).1 (Ne.symm e)),zero_mul,zero_mul]


end
end GapTwo.Mirror
