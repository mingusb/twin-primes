import PairedCrossover

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge
open GapTwo.Lift hiding charge
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- The drop between the last two inputs to the m-th step.
At step 1 this is simply F(t) − F(t/2). -/
def dropAt (F : ℝ → ℝ) (m : ℕ) (r : ℝ) :=
  (extrapolate F (m-1) r - extrapolate F (m-1) (r/2)) / (2^m-1)

theorem adjust (F : ℝ → ℝ) {m : ℕ} (p : 0 < m) (r : ℝ) :
    joined F m r = extrapolate F m r - r * dropAt F m r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have g : 0 < (2:ℝ)^(n+1)-1 := (by positivity : 0 < (2:ℝ)^n).trans_le (Lift.step n)
  rw [Nat.succ_eq_add_one,identity,dropAt,Nat.add_sub_cancel]
  simp only [extrapolate]
  field_simp
  ring

def bonus (m : ℕ) (a v : ℝ) :=
  max 0 (0.34325 * Chen.term m a m - a*v)

theorem enabled {a v : ℝ} (p : 0 < a) (m : ℕ) :
    0 < bonus m a v ↔ v < 0.34325 * Chen.term m a m / a := by
  rw [bonus,lt_max_iff,lt_self_iff_false,false_or,sub_pos,lt_div_iff₀ p,mul_comm v]

theorem selection (d : ℕ) {a b v : ℝ} (p : 0 < a) (u : b < 0.34325*full (2*d+1) a) :
    ∀ᶠ X : ℕ in atTop, dropAt (fun r => Soft.mass r X) (2*d+1) (a/Drift.scale X) ≤ v*forecast X →
      Lift.estimate (2*d+1) (a/Drift.scale X) X + (b+bonus (2*d+1) a v)*resolution X <
      (Soft.twins X).card := by
  let m := 2*d+1
  have z : b + 0.34325 * Chen.term m a m < 0.34325 * generator m a :=
    (add_lt_add_left u _).trans_eq (coefficient m a).symm
  filter_upwards [Chen.bound p.le d u,adjusted d p z,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h g x
  intro q
  rw [bonus]
  rcases le_total (0.34325 * Chen.term m a m - a*v) 0 with e|e
  · rw [max_eq_left e,add_zero]
    exact h
  rw [max_eq_right e]
  rw [adjust _ (by omega)] at g
  have y := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ a/Drift.scale X)
  rw [show a / Drift.scale X * (v * forecast X) = a*v*resolution X by unfold resolution;ring] at y
  unfold Lift.estimate
  unfold m at *
  linarith only [g,y]

theorem worksheet (d n : ℕ) {a b v : ℝ} (p : 0 < a)
    (u : b ≤ 0.34325 * account (2*d+1) a n + bonus (2*d+1) a v)
    (w : arbitrarily fun X =>
      -Lift.estimate (2*d+1) (a/Drift.scale X) X ≤ b*resolution X ∧
       dropAt (fun r => Soft.mass r X) (2*d+1) (a/Drift.scale X) ≤ v*forecast X) :
    Shared.Goal := by
  have h := selection (v:=v) d p (mul_lt_mul_of_pos_left (below_full p _ n) (by norm_num))
  obtain ⟨m,g⟩ := eventually_atTop.mp (h.and (long.eventually (eventually_gt_atTop 0)))
  intro N
  obtain ⟨X,x,a₁,b₁⟩ := w (m+N)
  obtain ⟨y,z⟩ := g X (by omega)
  have s : 0 < (Soft.twins X).card := (Nat.cast_pos (α:=ℝ)).mp
    (by linarith only [a₁,y b₁,mul_le_mul_of_nonneg_right u z.le])
  obtain ⟨q,r⟩ := card_pos.mp s
  obtain ⟨i,j⟩ := mem_filter.mp r
  obtain ⟨k,l⟩ := mem_filter.mp i
  exact ⟨q,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,l,j⟩

#print axioms adjust
#print axioms enabled
#print axioms selection
#print axioms worksheet
end
end GapTwo.Paired
