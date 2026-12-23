import ScreenPriceLaw

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m q : ℕ} {c : ℝ}

theorem Stride.price_ok (s : Stride m) : s.readings.capped (s.len-1) s.fine := by
  intro i a l
  have e : ¬ s.len ∣ i := fun h => by
    have v := Nat.le_of_dvd a h
    have := s.len_pos
    omega
  have u : 0 ≤ s.fine := by unfold Stride.fine; positivity
  rw [s.points_at,if_neg e]
  split <;> constructor <;> linarith only [u]

theorem fine_min (a : Mix m) (h : 0 < q) (v : 0 ≤ c) (z : a.capped (2*m+q-1) c) :
    (q:ℝ)/(2*m) ≤ c := by
  have b := a.price_law v z
  rw [Nat.cast_sub (by omega)] at b
  push_cast at b
  rw [div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr a.count_pos))]
  linarith only [b]

theorem price_exact (p : 0 < m) (h : 0 < q) :
    (∃ a : Mix m, a.capped (2*m+q-1) ((q:ℝ)/(2*m))) ↔ q ∣ 2*m := by
  constructor
  · rintro ⟨a,v⟩
    let c := (q:ℝ)/(2*m)
    let N := 2*m+q-1
    have u : 0 < c := by unfold c; positivity
    have e : (N+1:ℝ) = 2*m*(1+c) := by
      rw [←Nat.cast_succ,show N.succ=2*m+q by unfold N;omega]
      push_cast
      unfold c
      field_simp
    have f := a.tight_sum (a.tight u v e).1
    let S := (range N).filter fun i => a.atIndex (i+1) ≠ 0
    have b : ∑ i ∈ range N, a.atIndex (i+1) = (S.card:ℝ)*(-c) := by
      rw [← nsmul_eq_mul,←sum_const]
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun i w => ?_
      split
      · exact (a.tight_points u v e _ (Nat.succ_pos _) (mem_range.mp w)).resolve_left
          (by assumption)
      · exact not_ne_iff.mp (by assumption)
    rw [sum_range_succ',a.first,b] at f
    have i : (2*m:ℝ) = q*S.card := by
      unfold c at f
      field_simp at f
      linarith only [f]
    exact ⟨S.card,by exact_mod_cast i⟩
  · intro r
    let s : Stride m := ⟨p,q,h,r⟩
    exact ⟨s.readings,s.price_ok⟩

#print axioms Stride.price_ok
#print axioms fine_min
#print axioms price_exact
end
end GapTwo.Screen
