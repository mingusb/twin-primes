import Shared
import Strip.TripleSeries

/-! The same ordered factor region as Strip.Triple.cover, this time
before imposing primality on the starting integer. -/
namespace GapTwo.Shared
open Strip Strip.Triple Real Finset Filter Classical
open scoped Topology
noncomputable section

theorem cover_all (X p : ℕ) (hp : p ∈ negatives X) :
    ∃ m ∈ grouped X, ∃ s ∈ slice X m, m*s=p+2 := by
  obtain ⟨mem,limit,count⟩ := mem_filter.mp hp
  obtain ⟨u,v⟩ := mem_Ioc.mp mem
  obtain ⟨q,r,s,pq,pr,ps,f,g,eq,key⟩ := extract (by omega : 2 ≤ p+2) count
  rw [←eq] at limit
  have py : 0 < (Y X:ℝ) := by have := yp X; linarith
  have qq : 0 < (q:ℝ) := Nat.cast_pos.mpr pq.pos
  have aq : L < atLog X q := by
    have h : (Y X:ℝ)^3 < (q:ℝ)^11 := by exact_mod_cast limit
    have hh := Real.log_lt_log (by positivity) h
    rw [Real.log_pow,Real.log_pow] at hh
    rw [atLog,lt_div_iff₀ (yl X),L]
    push_cast at hh
    linarith
  have bound : atLog X q + atLog X r + atLog X s ≤ 1 := by
    rw [← mass_pair pq.pos pr.pos,← mass_pair (Nat.mul_pos pq.pos pr.pos) ps.pos,
      log_le (Nat.mul_pos (Nat.mul_pos pq.pos pr.pos) ps.pos),Real.rpow_one,key]
    exact_mod_cast (show p+2 ≤ Y X by unfold Y; omega)
  have qr := increasing (X:=X) pq.pos f
  have rs := increasing (X:=X) pr.pos g
  have ok : (⟨q,r⟩ : Strip.Pair) ∈ indexes X :=
    mem_sigma.mpr ⟨band_mem.mpr ⟨pq,aq,by change atLog X q ≤ 1/3;linarith⟩,
      inner_mem.mpr ⟨pr,f,by change atLog X r ≤ (1-atLog X q)/2;linarith⟩⟩
  exact ⟨q*r,mem_image.mpr ⟨_,ok,rfl⟩,s,(slice_iff (Nat.mul_pos pq.pos pr.pos)).mpr
    ⟨by omega,by omega,ps⟩,key⟩

theorem triple_coverage (X : ℕ) :
    ((negatives X).card:ℝ) ≤ Packet.products X grouped := by
  have sub : negatives X ⊆ (Packet.pairs X grouped).image candidate := by
    intro p hp
    obtain ⟨m,hm,s,hs,key⟩ := cover_all X p hp
    exact mem_image.mpr ⟨⟨m,s⟩,mem_sigma.mpr ⟨hm,hs⟩,by simp [candidate,key]⟩
  have k := (card_le_card sub).trans card_image_le
  rw [Packet.pairs,card_sigma] at k
  have q := Nat.cast_le (α := ℝ) |>.mpr k
  rw [Nat.cast_sum] at q
  exact q

theorem model_pos {X : ℕ} (h : 1 < X) : 0 < model X := by
  have y : 1 < (X:ℝ) := by exact_mod_cast h
  exact div_pos (by linarith) (Real.log_pos y)

theorem triple_price {a : ℝ} (p : mass < a) :
    ∀ᶠ X : ℕ in atTop, ((negatives X).card:ℝ) < a * model X := by
  have lim : ContinuousAt (fun t : ℝ => (1+5*t) * estimate t) 0 := by
    unfold estimate
    fun_prop
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), (1+5*t) * estimate t < a :=
    (lim.continuousWithinAt (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa [estimate] using p))
  have v : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨η,h,k⟩ := (v.and u).exists
  filter_upwards [eventually_ge_atTop 2,Packet.products_upper h ready,total_upper h] with X x r s
  have l := model_pos (show 1 < X by omega)
  apply ((triple_coverage X).trans r).trans_lt
  change (1+5*η)*model X*Packet.total X grouped < a*model X
  rw [mul_right_comm]
  have w := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 1+5*η)
  exact mul_lt_mul_of_pos_right (w.trans_lt k) l

#print axioms cover_all
#print axioms triple_coverage
#print axioms triple_price
end
end GapTwo.Shared
