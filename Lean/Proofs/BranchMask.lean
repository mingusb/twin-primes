module
public import BranchRefund

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

theorem live_append (g : ℕ → ℝ) (a b : List ℕ) :
    live g (a++b) = live g a * live g b := by
  induction a with
  | nil => simp [live]
  | cons i a ih => rw [List.cons_append,live,live,ih,mul_assoc]

structure Mask (h g d : ℕ → ℝ) : Prop where
  old : Good g
  newval : Good h
  loss : Good d
  keep : ∀ p, h p ≤ g p
  gone : ∀ p, (1-d p)*(1-h p) ≤ 1-g p

namespace Mask
variable {h g d : ℕ → ℝ} (c : Mask h g d)

include c
theorem down (s : List ℕ) : live g s ≤ live h s := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih =>
    rw [live,live]
    exact mul_le_mul (sub_le_sub_left (c.keep _) _) ih
      (live_good c.old _).1 (sub_nonneg.mpr (c.newval i).2)

theorem paid (s : List ℕ) : live d s*live h s ≤ live g s := by
  induction s with
  | nil => simp [live]
  | cons i s ih =>
    rw [live,live,live,mul_mul_mul_comm]
    exact mul_le_mul (c.gone _) ih
      (mul_nonneg (live_good c.loss _).1 (live_good c.newval _).1)
      (sub_nonneg.mpr (c.old i).2)

theorem charge {a b : ℝ} {s : List ℕ} (p : ℕ) (x : 0 ≤ a)
    (v : live d s*a ≤ b) : live d (p::s)*(h p*a) ≤ g p*b := by
  rw [live,mul_mul_mul_comm]
  exact mul_le_mul ((mul_le_of_le_one_left (c.newval p).1
    (sub_le_self _ (c.loss p).1)).trans (c.keep p)) v
    (mul_nonneg (live_good c.loss _).1 x) (c.old _).1

theorem skip {a b : ℝ} {s : List ℕ} (p : ℕ) (x : 0 ≤ a)
    (v : live d s*a ≤ b) : live d (p::s)*a ≤ b := by
  rw [live,mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (live_good c.loss _).1 x)
    (sub_le_self _ (c.loss p).1)).trans v

theorem first_exits (r : Rule) (u : Bool) (a s : List ℕ) :
    live d s * exits r h u a s ≤ exits r g u a s := by
  induction s generalizing a u with
  | nil => simp [exits]
  | cons i s ih =>
    rw [exits,exits,mul_add]
    refine add_le_add (c.skip i (positive _ c.newval ..) (ih ..)) ?_
    split
    · exact c.charge i (live_good c.newval _).1 (c.paid _)
    · exact c.charge i (positive _ c.newval ..) (ih ..)

theorem later (r : ℕ → Rule) (a b : List ℕ) :
    live d (a++b)*residue r h b a ≤ residue r g b a := by
  induction a with
  | nil => simp [residue]
  | cons i a ih =>
    rw [List.cons_append,residue,residue,mul_add]
    exact add_le_add (c.skip i (spare r c.newval ..) ih)
      (c.charge i (positive _ c.newval ..) (c.first_exits ..))

end Mask

end
end Calculator.Branch
