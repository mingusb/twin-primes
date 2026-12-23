module
public import FanFloat

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open MeasureTheory
def mass (x : V 5) := value (bary x)
def price (x : V 5) := 16 / 5 * mass x

def disc (p : Xs) := det5 (shift (p 1) (p 0)) (shift (p 2) (p 0)) (shift (p 3) (p 0))
      (shift (p 4) (p 0)) (shift (p 5) (p 0))

theorem scale_disc (L : ℕ) (p : Xs) :
    |(columns (castSix L p)).det| = (disc p : ℝ)/(L:ℝ)^5 := by
  have hz := scaleDet (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) L
  rw [show ![p 0,p 1,p 2,p 3,p 4,p 5] = p by funext i; fin_cases i <;> rfl] at hz
  exact hz

theorem adjusted {p : Xs} {L : ℕ} (hl : 0 < L) (e : ∀ i, good L (p i)) :
    (credit L (List.ofFn p) : ℝ)/(scale:ℝ) ≤
    16/5 * (|(columns (castSix L p)).det| *
      (value (centre (fun i => bary (castSix L p i)))/((Nat.factorial 5):ℝ))) := by
  rw [mean,tot_mean hl e, scale_disc]
  exact less (v:=disc p) hl (tot_pos p Point.a (fun i => (e i).1))
    (tot_pos p Point.b (fun i => (e i).2.1)) (tot_pos p Point.c (fun i => (e i).2.2.1))
    (tot_pos p Point.d (fun i => (e i).2.2.2.1))
    (tot_pos p Point.e (fun i => (e i).2.2.2.2.1)) (residual e)

theorem piece {p : Xs} {L : ℕ} (hl : 0 < L) (a : regular L (List.ofFn p) = true)
    (hi : IntegrableOn mass (cell (castSix L p)) volume) :
    MeasurableSet (cell (castSix L p)) ∧
    (credit L (List.ofFn p) : ℝ)/(scale:ℝ) ≤ ∫ x in cell (castSix L p), price x := by
  obtain ⟨e,d⟩ := rigid a
  have h : (columns (castSix L p)).det ≠ 0 := by
    apply abs_pos.mp
    rw [scale_disc]
    have : 0 < disc p := d
    positivity
  refine ⟨Cone.measurable h, (adjusted hl e).trans ?_⟩
  unfold price
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Cone.floor mass h hi (fun i => xpos (e i))
  intro v _
  rw [shift_mean]
  exact le_rfl
