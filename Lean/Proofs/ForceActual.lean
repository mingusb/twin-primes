module
public import ForceSaving

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


def limitOne (x p : ℕ) (K L : ℝ) :=
  ((33*K)*surcharge x p)^2 * (meshCost x L + costConst/p)

theorem one_site (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (c : H.card = 34) (b : ℕ → ℕ) (v : Visible (allPrimes x) R F)
    (z : ∀ i ∈ R, (↑(num (occupied (allPrimes x) (F i))):ℝ) ≤ ceiling x)
    (early : err (cutoff x) ≤ 1) (hf : p ∈ allPrimes x) (d : ↥H)
    (f : Vec) (k : 0 ≤ K) (t : ∀ i ∈ R, |f i| ≤ K)
    (a : Down x p R F) (smooth : Moves x p R F f K) :
    TrialBounds.avg x φ b (fun n => mark p d.val n * (wave x R F f n)^2) ≤ limitOne x p K L := by
  have vf : Visible (allPrimes x) (base R F p) F :=
    fun i hi j hj => v i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have val (n : ℕ) :
      mark p d.val n * (wave x R F f n)^2 =
      mark p d.val n * (wave x (base R F p) F (collapseAt x p R F f d) n)^2 := by
    by_cases e : p ∣ n+d.val
    · rw [fold_wave u hf v a d e]
    · simp [mark,e]
  simp_rw [val]
  exact forced h l u c b vf (fun i hi => z i (mem_filter.mp hi).1) early hf d
    (fun _ i => (mem_filter.mp i).2) _ (collapse_small h c hf v k t smooth d)

variable {β : ℝ}
def tested (x : ℕ) (β : ℝ) := rough (cutoff x) (depth β x)

structure Model (R : Roots H x) (f : Vec) (K β : ℝ) : Prop where
  legal : Legal R
  pos : 0 < K
  bounded : ∀ i ∈ R.labels, |f i| ≤ K
  insert : ∀ p ∈ tested x β, Down x p R.labels (RootBasis.assign R) ∧
    Moves x p R.labels (RootBasis.assign R) f K

theorem measured_one (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (c : H.card = 34) (b : ℕ → ℕ) (early : err (cutoff x) ≤ 1)
    {T : Roots H x} {f : Vec} (s : Model T f K β) (hf : p ∈ tested x β)
    (hb : β ≤ 1) (d : ↥H) :
    TrialBounds.avg x φ b (fun n => mark p d.val n * (Erase.full T n f)^2) ≤
      limitOne x p K L := by
  let V := RootBasis.assign T
  have e (n : ℕ) : Erase.full T n f = wave x T.labels V f n := by
    unfold Erase.full wave
    congr 1
    exact sum_congr rfl fun _ hi => congrArg (_ * ·) (coords (routing s.legal) hi n)
  have cap : depth β x ≤ x := by
    have j : (1:ℝ) ≤ x := by exact_mod_cast h.pos
    have a : (depth β x:ℝ) ≤ (x:ℝ)^β := Nat.floor_le (by positivity)
    exact Nat.cast_le.mp (a.trans ((Real.rpow_le_rpow_of_exponent_le j hb).trans_eq
      (Real.rpow_one _)))
  have r : p ∈ allPrimes x := mem_sdiff.mpr
    ⟨Nat.primesLE_mono cap (mem_sdiff.mp hf).1,(mem_sdiff.mp hf).2⟩
  have y (i : ℕ) (hi : i ∈ T.labels) :
      (↑(num (occupied (allPrimes x) (V i))):ℝ) ≤ ceiling x := by
    unfold V
    rw [← number (routing s.legal) hi]
    exact s.legal.small _ hi
  simp_rw [e]
  exact one_site h l u c b (visible s.legal) y early r d f s.pos.le
    s.bounded (s.insert p hf).1 (s.insert p hf).2

#print axioms measured_one

end
end PrimeWindows.Gap.Frequency
