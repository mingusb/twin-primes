import ScreenSpread

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {X h : ℕ}

/-- An average on a rotated grid. Neither a total nor the zero
frequency is needed. -/
def tilted (X h : ℕ) :=
  (∑ a ∈ range h, phase X (span X) (2*h) (2*a+1)) / (h:ℝ)

def folded (X m : ℕ) :=
  (∑ a ∈ range m, phase X (span X) (4*m) (2*a+1)) / (m:ℝ)

def shadow (X h : ℕ) := ((aliases X (span X) h).card:ℝ)

theorem full_sum (X k : ℕ) (u : 0 < h) :
    ∑ a ∈ range h, phase X k h a = (h:ℝ)*(tied X k h).card := by
  rw [←projection u,subtotal,sum_erase_eq_sub (mem_range.mpr u)]
  have e : phase X k h 0 = ((rough X k).card:ℝ) := by simp [phase,wave]
  rw [e]
  ring

theorem tilt_id (u : 0 < h) (s : corn X ⊆ Barrier.head X) :
    tilted X h = (Soft.twins X).card + 2*shadow X (2*h) - shadow X h := by
  have v : 0 < (h:ℝ) := Nat.cast_pos.mpr u
  have r := full_sum X (span X) (by omega : 0 < 2*h)
  have q := retain s
  have i (a : ℕ) : phase X (span X) (2*h) (2*a) = phase X (span X) h a := by
    refine sum_congr rfl fun p _ => ?_
    rw [wave,wave,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    field_simp
  rw [even_odd] at r
  simp only [i,full_sum X (span X) u,primary (span X) (2*h) X q,
    primary (span X) h X q,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at r
  rw [tilted,div_eq_iff v.ne',shadow,shadow]
  linarith only [r]

theorem fold_id (X m : ℕ) : folded X m = tilted X (2*m) := by
  let f := fun a => phase X (span X) (4*m) (2*a+1)
  have i : ∑ a ∈ range m, f (m+a) = ∑ a ∈ range m, f a := by
    rw [←sum_range_reflect f m]
    refine sum_congr rfl fun a l => ?_
    have o := mem_range.mp l
    change phase X (span X) (4*m) (2*(m+a)+1) =
      phase X (span X) (4*m) (2*(m-1-a)+1)
    rw [show 2*(m+a)+1 = 4*m-(2*(m-1-a)+1) by omega]
    exact sum_congr rfl (fun p _ => reflected (by omega) (by omega) _)
  rw [tilted,show 2*(2*m)=4*m by omega,Nat.cast_mul,Nat.cast_ofNat]
  change folded X m = (∑ a ∈ range (2*m), f a)/(2*m)
  rw [two_mul m,sum_range_add,i,←two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem shadow_mono (X h : ℕ) : shadow X (2*h) ≤ shadow X h := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p m
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨c,d⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨c,dvd_trans (dvd_mul_left _ _) d⟩,b⟩

#print axioms full_sum
#print axioms tilt_id
#print axioms fold_id
#print axioms shadow_mono
end
end GapTwo.Screen
