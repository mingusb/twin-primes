module
public import QuadCover

@[expose] public section


namespace GapTwo.Quad
open Strip Strip.Triple GapTwo.Left GapTwo.Shared
open Real Finset Filter Classical
noncomputable section

theorem ready : Packet.ready group := by
  filter_upwards [halfslot,eventually_gt_atTop 1] with X s x
  intro m h
  obtain ⟨a,u⟩ := mem_filter.mp h
  obtain ⟨⟨p,q,r⟩,j,rfl⟩ := mem_image.mp a
  obtain ⟨jp,jq,jr⟩ := (show p ∈ band X 0.218 0.25 ∧
      q ∈ band X 0.218 0.261 ∧ r ∈ band X 0.218 0.282 by
    simpa only [box,mem_product] using j)
  obtain ⟨pp,l,_⟩ := band_mem.mp jp
  obtain ⟨pq,i,_⟩ := band_mem.mp jq
  obtain ⟨pr,t,_⟩ := band_mem.mp jr
  have v := Nat.mul_pos (Nat.mul_pos pp.pos pq.pos) pr.pos
  have lo : Strip.a < atLog X (joint (p,q,r)) := by
    change Strip.a < atLog X (p*q*r)
    rw [mass_pair (Nat.mul_pos pp.pos pq.pos) pr.pos,mass_pair pp.pos pq.pos]
    unfold Strip.a
    linarith only [l,i,t]
  have k : (X:ℝ) ≤ Y X := by exact_mod_cast (show X ≤ Y X by unfold Y;omega)
  have w : (Y X:ℝ) ≤ scale X := Nat.cast_le.mpr (by unfold Y scale;omega)
  refine ⟨v,?_,?_⟩
  · exact s.trans ((Real.rpow_le_rpow (by positivity) k (by norm_num [Strip.a])).trans
      ((lt_log v).mp lo).le)
  · exact ((Triple.log_le v).mp u).trans (Real.rpow_le_rpow (by positivity)
      w (by norm_num) |>.trans_eq (by norm_num))



end
end GapTwo.Quad
