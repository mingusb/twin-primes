module
public import BrunCenters

@[expose] public section


namespace PrimeWindows.Brun.Compensated
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

/-- A single rounded operation with a relative error allowing binary64
round-to-nearest, provided overflow and underflow are excluded. -/
def R (a b : ℝ) : Prop := |b-a| ≤ (12/10^17)*|a|

theorem R.tight {a b m : ℝ} (p : R a b) (h : |a| ≤ m) :
    |b-a| ≤ (12/10^17)*m :=
  p.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- Four separate rounding steps in compensated summation. -/
def Step (s c x S C : ℝ) :=
  ∃ y z : ℝ, R (x-c) y ∧ R (s+y) S ∧ R (S-s) z ∧ R (z-y) C

private theorem band {x m : ℝ} (h : |x| ≤ m) : -m ≤ x ∧ x ≤ m := abs_le.mp h

theorem local_error {a s c x S C : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x)
    (s0 : |s| ≤ 2*a) (c0 : |c| ≤ (1/10^15)*a) (p : Step s c x S C) :
    |C| ≤ (1/10^15)*(a+x) ∧
    |S-C-(s-c+x)| ≤ (1/10^15)*x + (1/10^30)*a := by
  obtain ⟨y,z,b,d,f,h⟩ := p
  have sc := band c0
  have sy := band s0
  have e1 := band (b.tight (show |x-c| ≤ x + (1/10^15)*a by
    rw [abs_le]; constructor <;> linarith only [x0,sc]))
  have Y : |y| ≤ 2*x + (2/10^15)*a := by
    rw [abs_le]; constructor <;> linarith only [x0,a0,e1,sc]
  have e2 := band (d.tight (show |s+y| ≤ 3*(a+x) by
    rw [abs_le]; constructor <;> linarith only [a0,x0,sy,band Y]))
  have e3 := band (f.tight (show |S-s| ≤ 3*x+(3/10^15)*a by
    rw [abs_le]; constructor <;> linarith only [a0,x0,e2,band Y]))
  have e4 := band (h.tight (show |z-y| ≤ (8/10^16)*(a+x) by
    rw [abs_le]; constructor <;> linarith only [a0,x0,e2,e3]))
  constructor
  · rw [abs_le]; constructor <;> linarith only [a0,x0,e2,e3,e4]
  · rw [abs_le]; constructor <;> linarith only [a0,x0,e1,e3,e4]

/-- A run takes the given inputs in their summation order. -/
inductive Run : List ℝ → ℝ → ℝ → Prop
  | zero : Run [] 0 0
  | add {w s c x S C} : Run w s c → Step s c x S C → Run (x::w) S C

def cost (n : ℕ) := (1:ℝ)/10^15 + n * (1/10^30)

theorem invariant {w : List ℝ} {s c : ℝ} (r : Run w s c)
    (n : w.length ≤ 10^16) (ok : ∀ x ∈ w, 0 ≤ x) :
    0 ≤ w.sum ∧ |c| ≤ (1/10^15)*w.sum ∧
    |s-c-w.sum| ≤ cost w.length*w.sum := by
  induction r with
  | zero => simp
  | @add w s c x S C _ h ih =>
    simp only [List.length_cons] at n
    obtain ⟨a,u,v⟩ := ih (by omega) (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    have p := ok x (List.mem_cons_self ..)
    have k : cost w.length ≤ 11/10^15 := by
      have t : (w.length:ℝ) ≤ 10^16 := by exact_mod_cast (show w.length ≤ 10^16 by omega)
      unfold cost
      linarith only [t]
    have g : |s| ≤ 2*w.sum := by
      rw [abs_le]
      constructor <;> linarith only [a,band u,band v,mul_le_mul_of_nonneg_right k a]
    have e := local_error a p g u h
    simp only [List.sum_cons,List.length_cons]
    refine ⟨add_nonneg p a,by rw [add_comm]; exact e.1,?_⟩
    have m : 1/10^15 ≤ cost (w.length+1) := le_add_of_nonneg_right (by positivity)
    have q : cost (w.length + 1) = cost w.length + 1/10^30 := by
      unfold cost; push_cast; ring
    have l : cost (w.length+1)*(x+w.sum) =
        cost (w.length+1)*x + cost w.length*w.sum + 1/10^30*w.sum := by rw [q]; ring
    rw [abs_le,l]
    constructor <;> linarith only [band v,band e.2,mul_le_mul_of_nonneg_right m p]

theorem run_error {w : List ℝ} {s c : ℝ} (r : Run w s c)
    (n : w.length ≤ 10^16) (ok : ∀ x ∈ w, 0 ≤ x) :
    |s-w.sum| ≤ (12/10^15)*w.sum := by
  obtain ⟨a,u,v⟩ := invariant r n ok
  have t : (w.length:ℝ) ≤ 10^16 := by exact_mod_cast n
  have g : cost w.length ≤ 11/10^15 := by unfold cost; linarith only [t]
  rw [abs_le]
  constructor <;> linarith only [band u,band v,mul_le_mul_of_nonneg_right g a]

#print axioms run_error

end
end PrimeWindows.Brun.Compensated
