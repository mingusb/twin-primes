module
public import RootGram

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


variable {H : Finset ℕ} {x : ℕ} {φ : Test} {L : ℝ}

abbrev allPrimes (x : ℕ) := rough (cutoff x) x
def moment (φ : Test) (x a : ℕ) (i j : ℕ → Site H) :=
  (wheel (cutoff x):ℝ) * sample (Ioc x (2*x)) (wt φ x) (wheel (cutoff x)) a
    (fun n => channel (allPrimes x) i n*channel (allPrimes x) j n)

theorem after {p : ℕ} (site : Site H) (u : ∀ h ∈ H, h ≤ cutoff x)
    (hp : p ∈ allPrimes x) (h : ℕ) (he : plain site = some h) : h < p := by
  cases site with
  | none => cases he
  | some s =>
    simp [plain] at he
    exact he ▸ lt_of_le_of_lt (u s.val s.property) (ends_rough hp).1

theorem window (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x) (a : ℕ)
    (i j : ℕ → Site H) :
    |moment φ x a i j - avgChannel (allPrimes x) i j| ≤
      fee x L*(cost (allPrimes x) i*cost (allPrimes x) j) := by
  let A := occupied (allPrimes x) i
  let B := occupied (allPrimes x) j
  let W := wheel (cutoff x)
  have w : 0 < W := wheel_pos _
  have wp : (0:ℝ)<W := by positivity
  have sel (p : ℕ) (hp : p ∈ A ∪ B) : p ∈ allPrimes x := sub hp
  have pr := fun p hp => (ends_rough (sel p hp)).2.2
  have cop (p : ℕ) (hp : p ∈ A ∪ B) : W.Coprime p := by
    apply Nat.Coprime.prod_left
    intro q hq
    have qr := Nat.mem_primesLE.mp hq
    exact (Nat.coprime_primes qr.2 (pr p hp)).mpr
      (lt_of_le_of_lt qr.1 (ends_rough (sel p hp)).1).ne
  have m := localize (Ioc x (2*x)) (wt φ x) (discrepancy h.pos l)
    (A ∪ B) (fun p n => val p (plain (i p)) n*val p (plain (j p)) n)
    (fun p => mean p (plain (i p)) (plain (j p)))
    (fun p hp => ⟨pr p hp,atom _ _ (pr p hp).two_le
      (after _ u (sel p hp)) (after _ u (sel p hp))⟩)
    W a w cop
  have b : (8:ℝ)^(A ∪ B).card ≤ cost (allPrimes x) i*cost (allPrimes x) j := by
    unfold cost
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (card_union_le A B)
  have q := mul_le_mul_of_nonneg_left (m.trans
    (mul_le_mul_of_nonneg_right b (div_nonneg (mul_nonneg (by norm_num) l.1)
      (Nat.cast_nonneg _)))) wp.le
  conv_lhs at q => lhs; rw [← abs_of_pos wp]
  rw [← abs_mul] at q
  rw [mul_sub,mul_div_cancel₀ _ wp.ne'] at q
  unfold moment fee
  simp only [cut_down]
  rw [shorten i j]
  exact q.trans_eq (by ring)
#print axioms window

end
end PrimeWindows.Gap.RootBasis
