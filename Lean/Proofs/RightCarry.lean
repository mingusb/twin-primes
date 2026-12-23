module
public import RightFloor

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {d : ℝ} {f : ℕ → ℝ}

/-- The price at a shared boundary cancels across successive blocks. -/
theorem run (w a : ℕ) (ns : List ℕ) (big : 0<a) (k : Safe f d (runRows w a ns)) :
    (lowerRows w a ns : ℝ) ≤ balance d f (a+w*ns.length)-balance d f a ∧
    (0 ≤ d+f a → 0 ≤ d+f (a+w*ns.length)) := by
  induction ns generalizing a with
  | nil => simp [lowerRows]
  | cons n t ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm]
    have r := ih (a+w) (by omega) (fun q m => k q (List.mem_cons_of_mem _ m))
    have v := k ⟨a,a+w,n⟩ (List.mem_cons_self ..)
    have h := passage big (Nat.le_add_right a w) v.1 v.2.1
    rw [lowerRows,Nat.cast_add]
    exact ⟨by linarith only [h,r.1],fun _ => r.2 v.2.2⟩

theorem ledger {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (k : Safe f d (expand s)) :
    (rightPrice s:ℝ) ≤ balance d f b-balance d f a ∧ (0 ≤ d+f a → 0 ≤ d+f b) := by
  induction e with
  | run _ big => exact run _ _ _ (by omega) k
  | join left right ih it =>
    have r := ih (fun q m => k q (List.mem_append_left _ m))
    have z := it (fun q m => k q (List.mem_append_right _ m))
    rw [rightPrice,Nat.cast_add]
    exact ⟨by linarith only [r.1,z.1],fun h => z.2 (r.2 h)⟩

def Over (a : ℕ) (s : Book) (d : ℝ) : Prop := 0 ≤ d ∧
  ∃ f : ℕ → ℝ, f a = 0 ∧ Safe f d (expand s)

theorem lower_balance {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (m : Over a s d) :
    (rightPrice s:ℝ) ≤ (K:ℝ)*(partialSum b-partialSum a+d*price a) := by
  obtain ⟨p,f,start,k⟩ := m
  obtain ⟨r,w⟩ := ledger e k
  have z := w (by simpa [start] using p)
  have u := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K)
    (mul_nonneg z (show 0 ≤ price b by unfold price; positivity))
  unfold balance at r
  rw [start] at r
  linarith only [r,u]

theorem abs_bound {a : ℕ} {s : Book} (h : Margin a s d) (p : 0 ≤ d) :
    Over a s d ∧ Under a s d := by
  obtain ⟨f,g,t⟩ := h
  constructor
  · refine ⟨p,f,g,fun q m => ?_⟩
    obtain ⟨w,k,l⟩ := t q m
    exact ⟨w,by linarith only [(abs_le.mp k).1],by linarith only [(abs_le.mp l).1]⟩
  exact ⟨p,f,g,fun q m => ⟨(t q m).1,(abs_le.mp (t q m).2.2).2⟩⟩

theorem accurate {a : ℕ} {s : Book} (k : Census (expand s)) :
    Over a s 0 ∧ Under a s 0 := abs_bound ⟨_,rfl,tracks_exact k⟩ le_rfl

#print axioms lower_balance
#print axioms accurate

end
end PrimeWindows.Brun.Running.Extra
