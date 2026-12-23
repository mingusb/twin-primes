import ScreenRound

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

def resolves (n P : ℕ) (δ : ℝ) : Prop :=
  ∃ f : (ℝ → ℝ) → ℕ, ∀ (c : ℕ → ℕ) (v : ℝ → ℝ), (∑ i ∈ range n, c i) = P →
    (∀ t, |v t - readNat n c t| ≤ δ) → f v = c 0

def sampleTwo (i j d : ℕ) := (if d=0 then i else 0) + (if d=1 then j else 0)

theorem two_bins {n : ℕ} (x : 2 ≤ n) (i j : ℕ) :
    (∑ d ∈ range n, sampleTwo i j d) = i+j ∧
      ∀ t, readNat n (sampleTwo i j) t = (i:ℝ)+j*cos t := by
  have a : 0 < n := by omega
  have b : 1 < n := by omega
  constructor
  · simp [sampleTwo,sum_add_distrib,a,b]
  · intro t
    simp [sampleTwo,readNat,cosRead,add_mul,sum_add_distrib,ite_mul,a,b]

/-- At error one, no choice of angles suffices. This holds even for a
nonlinear rule given every real reading and the exact total. -/
theorem threshold {n P : ℕ} (x : 2 ≤ n) (p : 0 < P) (δ : ℝ) : resolves n P δ ↔ δ < 1 := by
  constructor
  · rintro ⟨f,h⟩
    by_contra! b
    let v := fun t => (1 + (P-1:ℕ)*cos t + P*cos t)/2
    have g : (↑(P-1:ℕ):ℝ) = P-1 := by rw [Nat.cast_sub p,Nat.cast_one]
    have l := h (sampleTwo 1 (P-1)) v (by rw [(two_bins x _ _).1];omega) (by
      intro t
      unfold v
      rw [(two_bins x _ _).2,g,Nat.cast_one,abs_le]
      constructor <;> linarith only [cos_le_one t,neg_one_le_cos t,b])
    have u := h (sampleTwo 0 P) v (by rw [(two_bins x _ _).1,zero_add]) (by
      intro t
      unfold v
      rw [(two_bins x _ _).2,g,Nat.cast_zero,abs_le]
      constructor <;> linarith only [cos_le_one t,neg_one_le_cos t,b])
    simpa [sampleTwo] using l.symm.trans u
  · exact fun h => ⟨decode n P, fun c _ s a => decode_correct c (by omega) s.symm
      (fun _ _ _ _ => (a _).trans_lt h)⟩

#print axioms two_bins
#print axioms threshold
end
end GapTwo.Screen
