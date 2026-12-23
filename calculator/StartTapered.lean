import StripModel

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {i j : ℕ} {z u v δ : ℝ} {P : Finset ℕ}

open TrialBounds
variable {d : Data H x} {D : ∀ t, Data H t} {β : ℝ}

theorem one_strip (h : Late x) (m : Profile d K) (c : H.card=34)
    (a : (1:ℝ)/20 ≤ z) (g : 0 < δ) (s : 2/log x ≤ δ) :
    ∑ i ∈ d.roots.labels, strip x (RootBasis.assign d.roots i) z δ ≤ 40 * stripPrice * δ := by
  have e := scale_strip h c (visible m.legal) m.down z g.le
  have nonneg : 0 ≤ ∑ i ∈ d.roots.labels, strip x (RootBasis.assign d.roots i) z δ :=
    sum_nonneg fun i _ => div_nonneg (spend_pos _ _ _ _) (by positivity)
  have k := (mul_le_mul_of_nonneg_right a nonneg).trans e
  have b : 0 ≤ stripPrice := by unfold stripPrice;positivity
  linarith only [k,mul_le_mul_of_nonneg_left s b]

theorem both_strips (h : Late x) (m : Profile d K) (c : H.card=34)
    (g : 0 < δ) (s : 2/log x ≤ δ) (a : δ ≤ 1/100) :
    pair d (d.V-truncatedV d δ) (d.V-truncatedV d δ) ≤ 80*K^2*stripPrice*δ := by
  have u := one_strip h m c (show (1:ℝ)/20 ≤ loEdge by norm_num [loEdge]) g s
  have v := one_strip h m c (show (1:ℝ)/20 ≤ hiEdge-δ by unfold hiEdge; linarith) g s
  refine (sum_le_sum (fun i hi => price_point m i hi h g)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add u v) (sq_nonneg K)).trans_eq (by ring)

def RegularV (D : ∀ t, Data H t) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop, Profile (D x) K

theorem remove_approx {η : ℝ} (ηpos : 0 < η) (c : H.card=34) (v : RegularV D) :
    ∃ K : ℝ, ∀ β : ℝ, 0 < β → β ≤ 1/2240 → Approx η D K β := by
  obtain ⟨K,k,t⟩ := v
  let M := 80*K^2*stripPrice
  have p : 0 < M := by unfold M stripPrice; positivity
  have a : 0 < η/16 := by positivity
  let δ := min ((1:ℝ)/100) (η/16/M)
  have r : 0 < δ := lt_min (by norm_num) (div_pos a p)
  have y : M*δ ≤ η/16 := by
    rw [mul_comm,← le_div_iff₀ p]
    exact min_le_right _ _
  have b : Tendsto (fun x : ℕ => 2 / log x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨slope K δ,?_⟩
  intro β _ hb
  filter_upwards [RootBasis.late,t,b.eventually (ge_mem_nhds r)] with x h m s
  exact ⟨_,build_model h m r hb,(both_strips h m c r s (min_le_left _ _)).trans y⟩

theorem shared (adm : Admissible H) (w : Narrow φ) (a : Common φ D) (v : RegularV D) :
    Meets Follows H := joint adm w a (remove_approx (by norm_num [reserve1]) a.1.1 v)

theorem shared_rows (source : ∀ H : Finset ℕ, H.card = 34 → Admissible H →
    ∃ (φ : Test) (D : ∀ t, Data H t), Narrow φ ∧ Common φ D ∧ RegularV D) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  apply frequency_rows
  intro H c adm
  obtain ⟨φ,D,w,a,v⟩ := source H c adm
  exact ⟨φ,D,w,a,remove_approx (by norm_num [reserve1]) c v⟩
#print axioms both_strips
#print axioms remove_approx
#print axioms shared_rows

end
end PrimeWindows.Gap.Frequency
