import GapLowColumns

/-! Aggregate all 107 low thresholds. At the input one needs the
one-coordinate hypotheses and the application of the triangle inequality
to the actual sieve. At the output the numerical upper bounds are proven. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

open Knots

def normSum (M : Line → ℕ → ℝ) (f : Line → ℕ) :=
  ((List.range 107).map (fun i => mass M f i lines ^ 2)).sum

def cost (M : Line → ℕ → ℝ) (f : Line → ℕ) :=
  10^6*(34*1.04*exp 21.3375839) * normSum M f

theorem cast_sum (l : List ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ)
    (h : ∀ i ∈ l, f i ≤ (g i:ℝ) / 10^78) :
    (l.map f).sum ≤ ((l.map g).sum:ℝ) / 10^78 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add (h _ (List.mem_cons_self ..)) (ih fun j a => h j (List.mem_cons_of_mem _ a))

def ValidInput (M : Line → ℕ → ℝ) :=
  ∀ i < 107, ∀ a ∈ lines, Evidence (poly a) i (M a i)

theorem sum_order {M : Line → ℕ → ℝ} (h : ValidInput M) (f : Line → ℕ) :
    normSum M f ≤ (((List.range 16).map (contribution f)).sum:ℝ)/10^78 := by
  rw [←total_tail]
  exact cast_sum _ _ _ fun i hi => column_charge f (List.mem_range.mp hi)
    (h i (List.mem_range.mp hi))

theorem norm_nonneg (M : Line → ℕ → ℝ) (f : Line → ℕ) : 0 ≤ normSum M f := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact sq_nonneg _

theorem unit_cost {x : ℝ} {m n : ℕ} (pos : 0 ≤ x)
    (h : x ≤ (m:ℝ) / 10^78) (limit : m*65360000000*10^17 ≤ n*10^78) :
    10^6 * (34*1.04*exp 21.3375839) * x ≤ (n:ℝ) / 10^11 := by
  have f := mul_le_mul_of_nonneg_right cap_exp pos
  have b : (m:ℝ)*65360000000*10^17 ≤ (n:ℝ)*10^78 := by exact_mod_cast limit
  linarith only [f,b,h]

theorem compare {M : Line → ℕ → ℝ} (ok : ValidInput M) (f : Line → ℕ) {n : ℕ}
    (t : totalCost f ≤ n*10^78) :
    0 ≤ cost M f ∧ cost M f ≤ (n:ℝ)/10^11 :=
  ⟨mul_nonneg (by positivity) (norm_nonneg M f),
    unit_cost (norm_nonneg M f) (sum_order ok f) t⟩

theorem cap_first {M : Line → ℕ → ℝ} (ok : ValidInput M) :
    (0 ≤ cost M Line.v ∧ cost M Line.v ≤ 0.00140741907) ∧
    (0 ≤ cost M Line.u ∧ cost M Line.u ≤ 0.00111962366) ∧
    cost M delta ≤ 0.00139660189 := by
  have a := compare ok Line.v (n := 140741907) row_cap.1
  have b := compare ok Line.u (n := 111962366) row_cap.2.1
  have c := (compare ok delta (n := 139660189) row_cap.2.2).2
  exact ⟨⟨a.1,a.2.trans (by norm_num)⟩,⟨b.1,b.2.trans (by norm_num)⟩,
    c.trans (by norm_num)⟩

def envelope (M : Line → ℕ → ℝ) {ι : Type*} (s : Finset ι)
    (w : ι → Slot → ℝ) : Split.Row :=
  ⟨cost M Line.v,cost M Line.u,cost M delta,sumSq s w topV,sumSq s w topU⟩

theorem transfer_all {M : Line → ℕ → ℝ} (ok : ValidInput M)
    {ι : Type*} {s : Finset ι} {w : ι → Slot → ℝ}
    (nn : ∀ i ∈ s, ∀ j, 0 ≤ w i j)
    (v : sumSq s w refV ≤ 0.26317547635) (u : sumSq s w refU ≤ 0.15876768854)
    {P W : ℝ} {m : Projection.LossData P W}
    (used : Split.Bounds m (envelope M s w) Split.grid) :
    Split.Bounds m lowCut Split.grid ∧ (1+allowanceRate)*W < P := by
  obtain ⟨a,b,c⟩ := cap_first ok
  obtain ⟨p,q⟩ := projected_rows nn v u
  have r : Refines (envelope M s w) lowCut :=
    ⟨a,b,c,⟨nonnegative _ _ _,p⟩,⟨nonnegative _ _ _,q⟩⟩
  have t := transfers r used
  exact ⟨t,Split.implies_margin t (by norm_num [allowanceRate]) revised_comparison.1⟩

#print axioms compare
#print axioms cap_first
#print axioms transfer_all

end
end PrimeWindows.Gap.Renewal
