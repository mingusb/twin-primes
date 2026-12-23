module
public import RightSegments
public import PoleTarget

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

attribute [local irreducible] partialSum brun common
def width : ℕ := 3*10^12
def recorded (ns : List ℕ) := floors width (10^19) ns
def exactTotal (ns : List ℕ) : ℕ := lowerRows width (10^19) ns

theorem segment {ns : List ℕ} (h : recorded ns) (n : ns.length = 20) :
    ns.sum ≤ nPairs ∧ partialSum (10^19)+(exactTotal ns:ℝ)/10^30 ≤ partialSum stop := by
  have t := credits h (by norm_num)
  rw [n,show 10^19+width*20 = stop by decide] at t
  refine ⟨t.1,?_⟩
  have v := t.2
  simp only [K,Nat.cast_pow,Nat.cast_ofNat] at v
  unfold exactTotal
  rw [← le_sub_iff_add_le', div_le_iff₀' (by norm_num : (0:ℝ) < 10^30)]
  exact v

theorem add_counts {ns : List ℕ} (h : recorded ns) (n : ns.length = 20)
    (u : 1.834700669441 ≤ partialSum (10^17)) {d e : ℝ}
    (s : Over (10^17) dFull0 d) (t : Over (10^18) dFull1 e) :
    1.834700669441+coarse+(exactTotal ns:ℝ)/10^30-2*(10*d+e)/10^18 ≤ partialSum stop := by
  have q := from_reports s t
  unfold interval totalCost at q
  linarith only [q,u,(segment h n).2]

theorem add_moments {ns : List ℕ} (h : recorded ns) (n : ns.length = 20)
    (u : 1.834700669441 ≤ partialSum (10^17)) (m : Positions)
    (s : Census (expand dFull0)) (t : Census (expand dFull1)) :
    1.841801697048966723398140312167 + (exactTotal ns:ℝ)/10^30 ≤ partialSum stop := by
  linarith only [u,(block_estimate okFull0 okFull1 m s t).1,(segment h n).2]

theorem reserve_both {ns : List ℕ} (h : recorded ns) (n : ns.length = 20)
    (p : Prefix17) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (x : Margin (10^17) dFull0 d) (y : Margin (10^18) dFull1 e)
    (r : common ≤ 0.23443714806741) :
    1.834700669441 + coarse + (exactTotal ns:ℝ)/10^30 - 2*(10*d+e)/10^18 ≤ brun ∧
    brun ≤ 2.075996113596356209851500326200 + 2*(10*d+e)/999999999999999990 := by
  have a := abs_bound x hd
  have b := abs_bound y he
  exact ⟨(add_counts h n (p.1.trans' (by norm_num)) a.1 b.1).trans (includes _),
     Pole.allowance (p.2.trans (by norm_num)) r he (from_counts a.2 b.2)⟩

#print axioms add_counts
#print axioms add_moments
#print axioms reserve_both
end
end PrimeWindows.Brun.Running.Extra
