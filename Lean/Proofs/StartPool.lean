module
public import StartDensity

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


def activeSet (H : Finset ℕ) (φ : Test) (x : ℕ) :=
  (Ioc x (2*x)).filter fun n => n % wheel (cutoff x) ∈ samples H x ∧ φ.g (point x n) ≠ 0

def densityAt (H : Finset ℕ) (φ : Test) (x n : ℕ) :=
  Localize.normalize φ x n / (samples H x).card

theorem density_pos (H : Finset ℕ) (φ : Test) (x n : ℕ) :
    0 ≤ densityAt H φ x n := div_nonneg (Localize.nonnegative _ _ _) (by positivity)

theorem pooled (H : Finset ℕ) (φ : Test) (x : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ activeSet H φ x, densityAt H φ x n * f n =
    (∑ a ∈ samples H x, TrialBounds.avg x φ (fun _ => a) f) / (samples H x).card := by
  have single (n : ℕ) :
      (∑ a ∈ samples H x, if n ≡ a [MOD wheel (cutoff x)] then
        Localize.normalize φ x n * f n else 0) =
      if n % wheel (cutoff x) ∈ samples H x ∧ φ.g (point x n) ≠ 0 then
        Localize.normalize φ x n * f n else 0 := by
    by_cases z : φ.g (point x n) = 0
    · simp only [Localize.normalize,point] at *
      simp [z]
    have eq (a) (ha : a ∈ samples H x) :
        n ≡ a [MOD wheel (cutoff x)] ↔ n % wheel (cutoff x) = a := by
      change n % wheel (cutoff x) = a % wheel (cutoff x) ↔ _
      rw [Nat.mod_eq_of_lt (show a < wheel (cutoff x) from mem_range.mp (mem_filter.mp ha).1)]
    calc
      _ = ∑ a ∈ samples H x, if n % wheel (cutoff x) = a then Localize.normalize φ x n*f n else 0 := by
        exact sum_congr rfl fun a ha => by simp only [eq a ha]
      _ = _ := by simp [z]
  simp only [TrialBounds.avg,Localize.band,activeSet,sum_filter,densityAt,div_mul_eq_mul_div]
  rw [sum_comm (s:=samples H x)]
  simp_rw [single]
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem pooled_upper {f : ℕ → ℝ} {b : ℝ} (adm : Admissible H)
    (a : ∀ i ∈ samples H x, TrialBounds.avg x φ (fun _ => i) f ≤ b) :
    ∑ n ∈ activeSet H φ x, densityAt H φ x n * f n ≤ b := by
  rw [pooled,div_le_iff₀ (Nat.cast_pos.mpr (count_samples x adm))]
  have q := sum_le_sum a
  rwa [sum_const,nsmul_eq_mul,mul_comm] at q

theorem pooled_lower {f : ℕ → ℝ} {b : ℝ} (adm : Admissible H)
    (a : ∀ i ∈ samples H x, b ≤ TrialBounds.avg x φ (fun _ => i) f) :
    b ≤ ∑ n ∈ activeSet H φ x, densityAt H φ x n * f n := by
  rw [pooled,le_div_iff₀ (Nat.cast_pos.mpr (count_samples x adm))]
  have q := sum_le_sum a
  rwa [sum_const,nsmul_eq_mul,mul_comm] at q

theorem pooled_cost (h : Late x) (g : 34 ≤ cutoff x) (l : Lip φ L)
    (c : H.card=34) (adm : Admissible H) {n : ℕ} (m : n ∈ activeSet H φ x) :
    densityAt H φ x n ≤ (tariff * L) * Bare.logWeight x / x := by
  have r := average_weight (fun _ i => (Nat.mem_primesLE.mp i).2)
    (sum_density g c adm) (count_samples x adm) h.pos
  have b : Bare.volume (cutoff x).primesLE = wheel (cutoff x) := by
    rw [wheel,Nat.cast_prod];rfl
  rw [b] at r
  have u := φ.inside (subset_tsupport φ.g (mem_filter.mp m).2.2)
  have t := l.2 (point x n) ⟨u.1.le,u.2.le⟩ 1 (by norm_num)
  rw [(ends φ).1,sub_zero,abs_of_nonneg (φ.nonneg _),abs_of_nonneg (sub_nonneg.mpr u.1.le)] at t
  have a := t.trans (mul_le_of_le_one_right l.1 (show point x n - 1 ≤ 1 by linarith [u.2]))
  let C := (wheel (cutoff x):ℝ)*Erase.scale x^34/x/(samples H x).card
  have e : densityAt H φ x n = C*φ.g (point x n) := by
    unfold densityAt C Localize.normalize Erase.scale point
    dsimp;ring
  have z : C ≤ tariff * Bare.logWeight x / x := by
    unfold C samples
    rw [← same_norm]
    refine le_trans (le_of_eq ?_) r
    ring
  rw [e]
  have cl := (positive_scale h.lg).le
  exact (mul_le_mul z a (φ.nonneg _) ((show 0 ≤ C by unfold C;positivity).trans z)).trans_eq (by ring)
#print axioms pooled_cost
#print axioms pooled

end
end PrimeWindows.Gap.Frequency
