module
public import GroupGain
public import SwitchAtoms
public import PairGamma

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Calculator.Switching

variable {w u z r : ℝ} {L : List ℝ}

/-- There is room for dyadic rounding, a further factor of length at
most z/2, and a positive margin in all three size conditions. -/
theorem packing (g : 0 < slope w) (p : 0 < z) (q : z ≤ 1/100000)
    (s : w ≤ u) (t : u ≤ w+z/2) (a : Squares L (depth w-4*z)) :
    Switching.Fits L u z := by
  obtain ⟨i,j,v,_⟩ := active g
  have e : depth w ≤ 1-w := min_le_left ..
  have f : depth w ≤ (2+3*w)/5 := min_le_right ..
  have m : 0 ≤ w-z := by linarith
  have n : 0 ≤ depth w-w-3*z := by linarith
  have c := fillAB (a.weaken (show depth w-4*z ≤ w-z+(depth w-w-3*z) by linarith)) m n
  exact ⟨_,_,_,m,n,le_rfl,c,by linarith,by linarith,by linarith⟩

theorem packed (g : 0 < slope w) (p : 0 < z) (q : z ≤ 1/100000)
    (s : w ≤ u) (t : u ≤ w+z/2) (a : Squares L (depth w-4*z))
    (brun : 0 ≤ r) (cap : r ≤ z/2) : CanUse (r::L) u (z/40) :=
  attach (packing g p q s t a) brun cap

theorem pick_one (x : V 3) :
    ∃ i : ℕ, i ≤ 3 ∧ chosen x = rebate (eval (group i) x) := by
  let f := fun i => rebate (eval (group i) x)
  have z : chosen x = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by simp [chosen,f,group]
  rw [z]
  rcases max_choice (max (f 0) (f 1)) (max (f 2) (f 3)) with p|p
  · rcases max_choice (f 0) (f 1) with q|q
    · exact ⟨0,by decide,p.trans q⟩
    · exact ⟨1,by decide,p.trans q⟩
  · rcases max_choice (f 2) (f 3) with q|q
    · exact ⟨2,by decide,p.trans q⟩
    · exact ⟨3,by decide,p.trans q⟩

theorem selected {x : V 3} (h : 0 < chosen x) :
    ∃ i : ℕ, i ≤ 3 ∧ 0 < slope (eval (group i) x) ∧
      2/depth (eval (group i) x) ≤ TwinCharge.li-chosen x := by
  obtain ⟨i,a,b⟩ := pick_one x
  rw [b] at h ⊢
  have d : 0 < slope (eval (group i) x) := by
    by_contra! e
    rw [rebate,max_eq_left e,mul_zero] at h
    exact h.false
  exact ⟨i,a,d,direct (by linarith only [TwinCharge.Ceiling.price.1]) d⟩



end
end Calculator.GroupPrice
