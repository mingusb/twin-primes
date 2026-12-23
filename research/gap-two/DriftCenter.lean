import DriftError

namespace GapTwo.Drift
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical Tail
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def scale (X : ℕ) := log (log X)

theorem scale_limit : Tendsto scale atTop atTop := Real.tendsto_log_atTop.comp logX

theorem floor (X : ℕ) (y : 2 ≤ Y X) : primeReciprocalSum (Y X) ≤ 1/2 + mu X := by
  have a : (range (Y X+1)).filter Nat.Prime = insert 2 (panel X) := by
    ext p
    rw [panel,Barrier.head,Nat.floor_natCast,mem_filter,mem_range,mem_insert,
      mem_filter,mem_Icc]
    constructor
    · rintro ⟨s,b⟩
      have v := b.two_le
      by_cases e : p = 2
      · exact .inl e
      exact .inr ⟨⟨by omega,by omega⟩,b⟩
    · rintro (rfl | ⟨u,b⟩)
      · exact ⟨by omega,Nat.prime_two⟩
      exact ⟨by omega,b⟩
  have n : 2 ∉ panel X := fun u => (by decide : ¬ 3 ≤ (2:ℕ)) ((panel_ok X) 2 u).1
  rw [primeReciprocalSum,a,sum_insert n,Nat.cast_ofNat]
  apply add_le_add le_rfl
  exact sum_le_sum (fun q m => (Barrier.g_pos (panel_ok X q m).1).2.2)

theorem shift : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, scale X - C ≤ mu X := by
  obtain ⟨B,A,h⟩ := mertens_second_theorem
  refine ⟨2 - B - log (1/32),?_⟩
  have yinf : Tendsto Y atTop atTop := height_limit (by norm_num : (0:ℝ)<1/16)
  have g := (tendsto_const_nhds (x:=A)).div_atTop (logX.comp yinf)
  filter_upwards [yinf.eventually (eventually_ge_atTop 2),
    g.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    (height_ratio (by norm_num : (0:ℝ)<1/16)).eventually
      (lt_mem_nhds (show (1:ℝ)/32 < 1/16 by norm_num)),eventually_gt_atTop 1] with X y b r x
  have xl := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have e : log (1/32) + scale X ≤ log (log (Y X)) := by
    rw [scale,←Real.log_mul (by norm_num) xl.ne']
    exact Real.log_le_log (by positivity) ((lt_div_iff₀ xl).mp r).le
  have t := (abs_le.mp (h _ y)).1
  change A / log (Y X) < 1 at b
  linarith only [b,e,t,floor X y]

theorem mu_limit : Tendsto mu atTop atTop := by
  obtain ⟨C,u⟩ := shift
  apply tendsto_atTop.2
  intro b
  filter_upwards [u,scale_limit.eventually (eventually_ge_atTop (b+C))] with X t x
  linarith only [x,t]

#print axioms shift
#print axioms mu_limit
end
end GapTwo.Drift
