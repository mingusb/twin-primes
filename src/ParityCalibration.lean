import ParityLimits

/-! Check the local density correction and the two numerical margins used
for the even comparison population. This does not assume p is prime. -/
namespace ShiftTest.ParityRows
open Filter Topology Real
noncomputable section

theorem local_adjustment {q : ℝ} (hq : 2 < q) :
    ((q-1)/(q-2)) / (q * (1+1/(q*(q-2)))) = 1/(q-1) := by
  have a : 0 < q := by linarith
  have b : 0 < q-2 := by linarith
  have c : 0 < q-1 := by linarith
  have d : 0 < 1+1/(q*(q-2)) := by positivity
  field_simp
  ring

theorem local_product {q : ℝ} (hq : 2 < q) :
    (1+1/(q*(q-2))) * (1-1/(q-1)^2) = 1 := by
  have a : 0 < q := by linarith
  have b : 0 < q-2 := by linarith
  have c : 0 < q-1 := by linarith
  field_simp
  ring

/-- M = 2 C₂ X / log² X. Multiplying weights by 4 C₂ / log X
normalizes each raw category to twice its mass divided by X/log X.
The even comparison fits the two one-sided bounds with room to spare. -/
theorem same_bounds {g : ℕ → ℝ} {v₃ v₄ : ℝ} (v : Volumes g v₃ v₄) :
    ∀ᶠ X in atTop, 1.62 ≤ 2 * (loose g 0 X / unit X) ∧
        2 * (strict g 0 X / unit X) ≤ balancedCoefficient ∧
        points g 0 X < -0.711 := by
  have l : Tendsto (fun X => 2 * (loose g 0 X / unit X)) atTop
      (𝓝 (2 * (log 4+v₄))) := by
    simp only [loose_even,add_div]
    exact (v.pair.add v.four).const_mul 2
  have u : Tendsto (fun X => 2 * (strict g 0 X / unit X)) atTop
      (𝓝 (2 * log (101/99))) := by
    simp only [strict_even]
    exact v.close.const_mul 2
  have lv : 1.62 < 2 * (log 4+v₄) := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith only [v.four_nonneg,log_two_gt_d9]
  have uv : 2 * log (101/99) < balancedCoefficient := by
    unfold balancedCoefficient
    linarith only [log_pos (by norm_num : (1:ℝ)<101/99)]
  have z := (opposite v).1
  rw [(even_limit v).limsup_eq] at z
  exact (l.eventually_const_le lv).and ((u.eventually_le_const uv).and
    ((even_limit v).eventually (gt_mem_nhds z)))

#print axioms local_adjustment
#print axioms local_product
#print axioms same_bounds
end
end ShiftTest.ParityRows
