module
public import PoleSquare
public import PoleTarget

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

open Filter Topology

def Supports (b : ℝ) (f : ℕ → ℕ → ℝ) (p : ℕ) : Prop :=
  if V ≤ log p then
    let t := log p - V
    ∃ G S : ℝ, (V+t+eta)/4-edge*exp (-t/8) ≤ G/b ∧
      (G-leak*b*exp (-t/8))^2 ≤ S ∧
      Tendsto (fun k => f k p) atTop (𝓝 (paidAt p * (scale b t*S)))
  else ∀ k, f k p = 0

theorem pays {b : ℝ} {f : ℕ → ℕ → ℝ} {p : ℕ} (hb : 0 < b)
    (a : Supports b f p) :
    ∃ y : ℝ, Tendsto (fun k => f k p) atTop (𝓝 y) ∧ paidAt p ≤ y := by
  unfold Supports at a
  split at a
  · rename_i he
    obtain ⟨G,S,hg,hs,lim⟩ := a
    exact ⟨_,lim, le_mul_of_one_le_right (paid_nonneg p)
      (unit_price (sub_nonneg.mpr he) hb hg hs)⟩
  · rename_i he
    have z : stage (log p) = 0 := by
      apply max_eq_left
      apply le_trans (min_le_right _ _)
      have r : log p < 43.399 := lt_of_not_ge he
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r.le) (by norm_num)
    refine ⟨0,?_,by norm_num [paidAt,ramp,z,cubic]⟩
    simpa only [a] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop : Filter ℕ)))

def RawCover (b : ℝ) (w : Columns) :=
  ∀ x, TwinsAt x → Supports b w.smaller (x-1) ∧ Supports b w.larger (x+1)

theorem cover {b : ℝ} {w : Columns} (hb : minB ≤ b)
    (raw : RawCover b w) : w.Covers := by
  intro x hx
  have hn : 0 < b := lt_of_lt_of_le (by norm_num [minB,C,delta]) hb
  obtain ⟨a,ha,pa⟩ := pays hn (raw x hx).1
  obtain ⟨c,hc,pc⟩ := pays hn (raw x hx).2
  exact ⟨a+c,ha.add hc,add_le_add pa pc⟩

theorem from_weights {b : ℝ} (hb : minB ≤ b) (w : Columns)
    (raw : RawCover b w) (spec : ∀ k, Spectral b (w.total k)) :
    common ≤ 0.23443714806741 :=
  series w (cover hb raw) hb spec

#print axioms from_weights

end
end PrimeWindows.Brun.Pole
