module
public import GapRoundSample

@[expose] public section


/-! Cover every threshold in the low range. Rounding is outward.
The last menu entry is valid simultaneously for 92 different cuts. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section


def cut (j : ℕ) : ℝ := 0.007*(25/27)^j
def group (i : ℕ) := min i 15
def band (i : ℕ) := limits[group i]?.getD (0,0)

theorem cut_pos (j : ℕ) : 0 < cut j := by unfold cut; positivity

theorem locate (n : ℕ) {x : ℝ} (l : cut n ≤ x) (u : x < 0.007) :
    ∃ i < n, cut (i+1) ≤ x ∧ x < 1.08*cut (i+1) := by
  induction n with
  | zero =>
    norm_num [cut] at l
    linarith
  | succ j ih =>
    by_cases b : cut j ≤ x
    · obtain ⟨i,hi,h⟩ := ih b
      exact ⟨i,by omega,h⟩
    refine ⟨j,by omega,l,?_⟩
    unfold cut at *
    rw [pow_succ]
    linarith only [b]

theorem coverage {x : ℝ} (l : 0.000002 ≤ x) (u : x < 0.007) :
    ∃ i < 107, cut (i+1) ≤ x ∧ x < 1.08*cut (i+1) :=
  locate _ (le_trans (show cut 107 ≤ 0.000002 by norm_num [cut]) l) u

def brackets (i : ℕ) : Bool :=
  let a := (band i).1
  let b := (band i).2
  decide (0 < a ∧ a ≤ 7000000 ∧
    b * 27^(i+1) ≤ 7000000*25^(i+1) ∧ 7000000*25^(i+1) ≤ a * 27^(i+1))

set_option maxHeartbeats 2400000 in
theorem bracket_ok : (List.range 107).all brackets = true := by decide +kernel

theorem cover_band {i : ℕ} (h : i < 107) :
    0 < (band i).1 ∧ (band i).1 ≤ 7000000 ∧
    (band i).2 ≤ (T:ℝ)*cut (i+1) ∧ (T:ℝ)*cut (i+1) ≤ (band i).1 := by
  have a := List.all_eq_true.mp bracket_ok i (List.mem_range.mpr h)
  simp only [brackets,decide_eq_true_eq] at a
  have id : (T:ℝ)*cut (i+1) = 7000000*25^(i+1)/27^(i+1) := by
    unfold cut T
    rw [div_pow]
    push_cast
    ring
  rw [id,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨a.1,a.2.1,by exact_mod_cast a.2.2.1,by exact_mod_cast a.2.2.2⟩

#print axioms coverage
#print axioms bracket_ok
#print axioms cover_band

end
end PrimeWindows.Gap.Renewal
