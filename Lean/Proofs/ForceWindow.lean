module
public import StartPeak

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Erase Localize
variable {H : Finset ℕ} {x : ℕ} {φ : Test} {L : ℝ}
def conditioned (φ : Test) (x a p d : ℕ) (i j : ℕ → Site H) :=
  (wheel (cutoff x):ℝ) * sample (Ioc x (2*x)) (wt φ x) (wheel (cutoff x)) a
    (fun n => mark p d n*(channel (allPrimes x) i n*channel (allPrimes x) j n))

theorem forced_window (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x) (a : ℕ)
    (i j : ℕ → Site H) {f : ℕ} (hf : f ∈ allPrimes x) (d : ℕ)
    (ni : i f = none) (nj : j f = none) :
    |conditioned φ x a f d i j - avgChannel (allPrimes x) i j/f| ≤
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
  have fp := (ends_rough hf).2.2
  have z : W.Coprime f := by
    apply Nat.Coprime.prod_left
    intro q hq
    have qr := Nat.mem_primesLE.mp hq
    exact (Nat.coprime_primes qr.2 fp).mpr
      (lt_of_le_of_lt qr.1 (ends_rough hf).1).ne
  obtain ⟨r,eval⟩ := crt (Ioc x (2*x)) (wt φ x) z fp.pos a d
    (fun n => channel (allPrimes x) i n*channel (allPrimes x) j n)
  have extra (p : ℕ) (hp : p ∈ A ∪ B) : (W*f).Coprime p := by
    have miss : f ∉ A ∪ B := by simp [A,B,occupied,ni,nj]
    exact Nat.coprime_mul_iff_left.mpr ⟨cop p hp,
      (Nat.coprime_primes fp (pr p hp)).mpr (fun eq => miss (eq.symm ▸ hp))⟩
  have m := RootBasis.localize (Ioc x (2*x)) (wt φ x) (discrepancy h.pos l)
    (A ∪ B) (fun p n => RootBasis.val p (plain (i p)) n*RootBasis.val p (plain (j p)) n)
    (fun p => mean p (plain (i p)) (plain (j p)))
    (fun p hp => ⟨pr p hp,atom _ _ (pr p hp).two_le
      (RootBasis.after _ u (sel p hp)) (RootBasis.after _ u (sel p hp))⟩)
    (W*f) r (Nat.mul_pos w fp.pos) extra
  have b : (8:ℝ)^(A ∪ B).card ≤ cost (allPrimes x) i*cost (allPrimes x) j := by
    unfold cost
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (card_union_le A B)
  have q := mul_le_mul_of_nonneg_left (m.trans
    (mul_le_mul_of_nonneg_right b (div_nonneg (mul_nonneg (by norm_num) l.1)
      (Nat.cast_nonneg _)))) wp.le
  conv_lhs at q => lhs; rw [← abs_of_pos wp]
  rw [← abs_mul] at q
  rw [mul_sub,Nat.cast_mul,mul_comm (W:ℝ) (f:ℝ),← div_div,
    mul_div_cancel₀ _ wp.ne'] at q
  unfold conditioned RootBasis.fee
  rw [eval]
  simp only [cut_down]
  rw [RootBasis.shorten i j]
  exact q.trans_eq (by ring)
#print axioms forced_window

end
end PrimeWindows.Gap.Frequency
