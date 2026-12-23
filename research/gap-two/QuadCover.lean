import Quad

namespace GapTwo.Quad
open Strip Strip.Triple GapTwo.Left GapTwo.Shared
open Real Finset Filter Classical
noncomputable section

theorem big_min : ∀ᶠ X : ℕ in atTop, ∀ n, pass (cut X) n →
    (Y X:ℝ)^((0.218):ℝ) < n.minFac := by
  filter_upwards [power_gap (C:=(4:ℝ)^(0.218:ℝ))
    (by norm_num : (0.218:ℝ) < 0.801*(3/11)),eventually_ge_atTop 1] with X h x
  intro n g
  have v : (Y X:ℝ) ≤ 4*X := by exact_mod_cast (show Y X ≤ 4*X by unfold Y;omega)
  have u : (X:ℝ) ≤ 2*X := by linarith only [Nat.cast_nonneg (α:=ℝ) X]
  apply lt_of_le_of_lt _ (threshold (r:=0.801) (by norm_num) x g)
  refine (Real.rpow_le_rpow (by positivity) v (by norm_num : (0:ℝ) ≤ 0.218)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  exact h.trans (Real.rpow_le_rpow (by positivity) u (by norm_num))

theorem cover : ∀ᶠ X : ℕ in atTop, ∀ n ∈ bad X, X < n ∧ (n+2).Prime ∧
    ∃ m ∈ group X, ∃ t ∈ slice X m, m*t = n := by
  filter_upwards [big_min] with X b
  intro n h
  obtain ⟨u,c,l⟩ := mem_filter.mp h
  obtain ⟨w,z⟩ := mem_filter.mp u
  obtain ⟨a,e⟩ := mem_filter.mp w
  obtain ⟨x,y⟩ := mem_Ioc.mp a
  obtain ⟨q,r,s,t,pq,pr,ps,pt,f,g,j,m,d⟩ := extract4 (by omega : 2 ≤ n) c
  have i : 0.218 < atLog X q := (lt_log pq.pos).mpr (m.symm ▸ b n z)
  have qr := increasing (X:=X) pq.pos f
  have rs := increasing (X:=X) pr.pos g
  have st := increasing (X:=X) ps.pos j
  have v := Nat.mul_pos (Nat.mul_pos pq.pos pr.pos) ps.pos
  have mass : atLog X q + atLog X r + atLog X s + atLog X t ≤ 1 := by
    rw [←mass_pair pq.pos pr.pos,←mass_pair (Nat.mul_pos pq.pos pr.pos) ps.pos,
      ←mass_pair v pt.pos,Triple.log_le (Nat.mul_pos v pt.pos),Real.rpow_one,d]
    exact_mod_cast (show n ≤ Y X by unfold Y;omega)
  have a1 : q ∈ band X 0.218 0.25 :=
    band_mem.mpr ⟨pq,i,by linarith only [mass,qr,rs,st]⟩
  have a2 : r ∈ band X 0.218 0.261 :=
    band_mem.mpr ⟨pr,i.trans_le qr,by linarith only [mass,i,rs,st]⟩
  have a3 : s ∈ band X 0.218 0.282 :=
    band_mem.mpr ⟨ps,(i.trans_le qr).trans_le rs,by linarith only [mass,i,qr,st]⟩
  have a4 : atLog X (q*r*s) ≤ 3/4 := by
    rw [mass_pair (Nat.mul_pos pq.pos pr.pos) ps.pos,mass_pair pq.pos pr.pos]
    linarith only [mass,qr,rs,st]
  have a5 : q*r*s ∈ group X :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(q,r,s),mem_product.mpr
      ⟨a1,mem_product.mpr ⟨a2,a3⟩⟩,rfl⟩,a4⟩
  exact ⟨x,e,_,a5,t,(slice_iff v).mpr ⟨by omega,by omega,pt⟩,d⟩

#print axioms cover
end
end GapTwo.Quad
