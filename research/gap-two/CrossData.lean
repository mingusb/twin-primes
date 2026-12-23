import CrossSmall

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

open GapTwo.Multi

structure Row where
  index : ℕ
  scale : ℝ
  deficit : ℝ
  cap : Option ℝ

def Row.m (i : Row) := 2*i.index+1

def Row.positive (i : Row) := 0 < i.scale ∧ ∀ v ∈ i.cap, 0 < v

def Row.accepts (i : Row) (X : ℕ) (tag : ℕ → ℕ) :=
  -extrapolate (sample X tag) i.m (i.scale/Drift.scale X) ≤ i.deficit * resolution X ∧
    ∀ v ∈ i.cap, dropAt (sample X tag) i.m (i.scale/Drift.scale X) ≤ v * forecast X

def passes (R : Set Row) (X : ℕ) (tag : ℕ → ℕ) := ∀ i ∈ R, i.accepts X tag

def requires (R : Set Row) (y : ℝ) :=
  ∀ s, checks s 0.343248 → ∀ᶠ X : ℕ in atTop,
    passes R X (s X) → y*resolution X < bin X (s X) 0

theorem stocked : checks (tableAt 0.343248 0) 0.343248 := by
  have p : (0:ℝ) ≤ 0.343248 := by norm_num
  exact ⟨adjacent p le_rfl,similar p le_rfl,by simpa using two_base p le_rfl⟩

theorem ample {a b : ℝ} (p : 0 < b) : ∀ᶠ X : ℕ in atTop, a*resolution X < b*forecast X := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop (a/b)),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X h l x
  rw [div_lt_iff₀ p,mul_comm] at h
  rw [resolution,←mul_div_assoc,div_lt_iff₀ l,mul_right_comm b]
  exact mul_lt_mul_of_pos_right h (Moving.positive x)

theorem can_pass (i : Row) (h : i.positive) :
    ∀ᶠ X : ℕ in atTop, i.accepts X (tableAt 0.343248 0 X) := by
  let v := i.cap.getD 1
  have u : 0 < v := by
    unfold v
    cases e:i.cap with
    | none => exact zero_lt_one
    | some b => exact h.2 b (by simp [e])
  let c := 2*critical i.scale 0
  have p : (0:ℝ) ≤ 0.343248 := by norm_num
  filter_upwards [simultaneous p le_rfl h.1 le_rfl,ample (a:=c) u,
    ample (a:=c-i.deficit+1) (show (0:ℝ)<0.343248 by norm_num),
    feasible p le_rfl,long.eventually (eventually_ge_atTop 1),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X e g b r l y
  obtain ⟨o,d⟩ := both_small X i.index (tableAt 0.343248 0 X) h.1 y
  have w : 2*observed X (tableAt 0.343248 0 X) i.scale < c*resolution X := by
    rw [show c=2*critical i.scale 0 from rfl,mul_assoc]
    exact mul_lt_mul_of_pos_left (e i.scale ⟨le_rfl,le_rfl⟩) (by norm_num)
  constructor
  · have j := Nat.lt_floor_add_one (0.343248*forecast X)
    rw [omitted,contents r.1 (Nat.zero_le _),stock,Multi.whole] at o
    unfold Row.m
    linarith only [o,w,l,j,b]
  intro z s
  have eq : v = z := by
    unfold v
    rw [Option.mem_def.mp s]
    rfl
  rw [←eq]
  exact d.trans (w.le.trans g.le)

theorem compatible_rows {R : Set Row} (f : R.Finite) (u : ∀ i ∈ R, Row.positive i) :
    ∃ s, checks s 0.343248 ∧ ∀ᶠ X : ℕ in atTop, passes R X (s X) := by
  refine ⟨_,stocked,?_⟩
  exact (eventually_all_finite f).mpr fun i a => can_pass i (u i a)

#print axioms stocked
#print axioms ample
#print axioms can_pass
#print axioms compatible_rows
end
end GapTwo.Cross
