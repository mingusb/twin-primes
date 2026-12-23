import QuadCover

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

theorem clean : Packet.clean group 0.064 := by
  filter_upwards [eventually_ge_atTop 1] with X x
  intro m h d e
  have t : (radius X 0.064:ℝ) ≤ (Y X:ℝ)^(0.218:ℝ) := by
    have u : (aux X:ℝ) ≤ Y X := Nat.cast_le.mpr (by unfold Y;have := twice x;omega)
    have z : (radius X 0.064:ℝ) ≤ (aux X:ℝ)^(1/4-0.064/2:ℝ) :=
      Nat.floor_le (by positivity)
    norm_num at z ⊢
    exact z.trans (Real.rpow_le_rpow (by positivity) u (by norm_num))
  have free {q : ℕ} {b : ℝ} (l : q ∈ band X 0.218 b) : q.Coprime d := by
    obtain ⟨p,v,_⟩ := band_mem.mp l
    exact no_small_factor p (Nat.cast_lt.mp (t.trans_lt ((lt_log p.pos).mp v))) e
  obtain ⟨⟨p,q,r⟩,j,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  simp only [box,mem_product] at j
  exact ((free j.1).mul_left (free j.2.1)).mul_left (free j.2.2)

theorem charge {ε : ℝ} (e : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    ((bad X).card:ℝ) ≤ factor X 0.064 * Packet.products X group + ε*forecast X :=
  Plus.sieve e ready cover clean (by norm_num) (by norm_num)

#print axioms charge
end
end GapTwo.Quad
