import RoughSquare

/-! The cost of triples with a second, simultaneous cutoff on the start.
Both the upper and lower estimates keep the same dyadic interval. -/
namespace GapTwo.Left
open Strip Strip.Triple Finset Real Filter Classical
open scoped Topology
noncomputable section

variable {r δ τ ε b : ℝ}

theorem sieve_triples (ur : r ≤ 1) (p : 0 < δ) (q : δ < 1/2)
    (l : 1/4-δ/2 ≤ r*(3/11)) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((minus X (auxSize X r)).card:ℝ) ≤
      factor X δ * Packet.products X grouped + ε*forecast X := by
  filter_upwards [Packet.distribution e ready p q,ready,Triple.clean p q,
    Packet.min_size ready 2,eventually_ge_atTop 2] with X d w c v x
  refine (filtered_majorant ur (by omega : 1 ≤ X) q l).trans ?_
  rw [Packet.main_error w c (fun m hm => (endpoints x (w m hm).1 (v m hm)).2.1)]
  exact add_le_add le_rfl ((Packet.weighted_le q X grouped).trans d)

def bill (τ ε : ℝ) := (8+τ)/2 * ((1+5*ε)*(estimate ε)) + ε

theorem small_bill (h : (8+τ)/2 * mass < b) :
    ∃ ε : ℝ, 0 < ε ∧ bill τ ε < b := by
  have c : ContinuousAt (bill τ) 0 := by unfold bill estimate; fun_prop
  have p : ∀ᶠ ε in 𝓝[>] (0:ℝ), bill τ ε < b :=
    (c.continuousWithinAt (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa [bill,estimate] using h))
  have t : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact (t.and p).exists

theorem upper_minus (ur : r ≤ 1) (p : 0 < δ) (q : δ < 1/2)
    (l : 1/4-δ/2 ≤ r*(3/11)) (v : 0 < τ) (room : δ < τ/(2*(8+τ)))
    (h : (8+τ)/2 * mass < b) :
    ∀ᶠ X : ℕ in atTop, ((minus X (auxSize X r)).card:ℝ) < b * forecast X := by
  obtain ⟨η,e,k⟩ := small_bill h
  filter_upwards [sieve_triples ur p q l e,sharp v q room,Packet.products_upper e ready,
    total_upper e,eventually_gt_atTop 1] with X z s tu w x
  have lx := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have cp := positive_c₂
  have t := tu.trans (mul_le_mul_of_nonneg_left w (by positivity))
  have m : 0 < forecast X := by unfold forecast; positivity
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right k m)
  refine z.trans ((add_le_add (mul_le_mul s t (Packet.products_nn X grouped)
    (by positivity)) (le_refl _)).trans_eq ?_)
  unfold bill forecast
  ring

theorem triple_bound : ∀ᶠ X : ℕ in atTop,
    ((minus X (cut X)).card:ℝ) < 0.31754 * forecast X := by
  apply upper_minus (r:=22/25) (δ:=1/50) (τ:=0.334) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [enclosed.2]

#print axioms sieve_triples
#print axioms upper_minus
#print axioms triple_bound
end
end GapTwo.Left
