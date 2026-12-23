module
public import GroupWindow

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.Overlap PrimeWindows.Benchmark.SieveDigits
open Calculator.TwinCharge Calculator.Switching Filter Real
attribute [local irreducible] trial SieveDigits.area TwinCharge.normal PairBand.saving DoubleSieve.credit total

def weightAt (x : V 3) := x 0*x 1*x 2*rest x
def cumulative (f : V 3 → ℝ) (ts : List Tag) :=
  (ts.map (fun g => (g.mult:ℝ)*(∫ x in g.chamber, f x/weightAt x))).sum

def charges (f : V 3 → ℝ) : Prop :=
  IntegrableOn (fun x => f x/weightAt x) room volume ∧
  ∀ x ∈ room, f x ≤ li ∧
    ∀ i ≤ 3, 0 < slope (eval (group i) x) → f x ≤ 2/depth (eval (group i) x)

theorem finiteMass : IntegrableOn (fun x => 1/weightAt x) room volume := by
  apply ContinuousOn.integrableOn_compact compact_room
  apply ContinuousOn.div (f:=fun _ : V 3 => 1) (g:=weightAt) continuousOn_const
  · unfold weightAt rest
    fun_prop
  · intro x hx
    obtain ⟨a,b,c,d⟩ := pos_all hx
    unfold weightAt
    positivity

theorem saving {f : V 3 → ℝ} (h : charges f) {x : V 3} (hx : x ∈ room) :
    f x/weightAt x + price x ≤ li*(1/weightAt x) := by
  have k := h.2 x hx
  obtain ⟨a,b,c,d⟩ := pos_all hx
  have v : 0 < weightAt x := by unfold weightAt; positivity
  change f x/weightAt x + chosen x/weightAt x ≤ _
  rw [← add_div,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ v.le
  rcases le_or_gt (chosen x) 0 with l|l
  · linarith only [k.1,l]
  · obtain ⟨i,y,p,q⟩ := selected l
    linarith only [k.2 i y p,q]

theorem integrate {f : V 3 → ℝ} (h : charges f) (g : Tag) :
    (∫ x in g.chamber, f x/weightAt x) + (∫ x in g.chamber, price x) ≤
       li * (∫ x in g.chamber, 1/weightAt x) := by
  have u := h.1.mono_set (in_room g)
  have v := integrable.mono_set (in_room g)
  rw [← integral_add u v,← integral_const_mul]
  apply integral_mono_ae (u.add v) ((finiteMass.mono_set (in_room g)).const_mul li)
  exact (ae_restrict_of_ae_restrict_of_subset (in_room g)
    (ae_restrict_mem compact_room.measurableSet)).mono fun _ hx => saving h hx

theorem sum_prices {f : V 3 → ℝ} (h : charges f) (ts : List Tag) :
    cumulative f ts + (ts.map charge).sum ≤ li * cumulative (fun _ => 1) ts := by
  induction ts with
  | nil => simp [cumulative]
  | cons t ts ih =>
    have a := mul_le_mul_of_nonneg_left (integrate h t) (Nat.cast_nonneg t.mult)
    simp only [cumulative,List.map_cons,List.sum_cons,charge] at ih ⊢
    linarith only [ih,a]


end
end Calculator.GroupPrice
