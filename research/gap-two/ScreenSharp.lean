import ScreenRealize

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- j=0 tests odd versus even multiplicity. On later rows only
multiplicities congruent to 1 modulo 2^j contribute. -/
def track (n : ℕ) (c : ℕ → ℕ) (j : ℕ) := bucket n (2^j) c
def signAt (n : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℤ :=
  2*(track n c (j+1):ℤ) - track n c j
def obeys (n : ℕ) (s : Span) (b : ℕ → Span) (c : ℕ → ℕ) :=
  s.has (∑ i ∈ range n, c i : ℕ) ∧ ∀ j < Nat.clog 2 n, (b j).has (signAt n c j)

variable {s : Span} {b : ℕ → Span} {n : ℕ}

theorem sign_mean (n j : ℕ) (c : ℕ → ℕ) :
    (signAt n c j:ℝ) = oddMean (2^j) (readNat n c) := by
  rw [signAt,track,track,pow_succ',odd_value (by positivity)]
  push_cast
  rfl

theorem obeys_path (n : ℕ) (s : Span) (b : ℕ → Span) (c : ℕ → ℕ) :
    obeys n s b c ↔ path s b (Nat.clog 2 n) (track n c) := by
  have h : track n c 0 = ∑ i ∈ range n, c i := by rw [track,pow_zero,first_bucket]
  rw [path,obeys,h]
  exact and_congr_right fun _ => ⟨fun i j a =>
    ⟨by rw [track,track,pow_succ']; exact split_le _ _ _,i j a⟩,fun i j a => (i j a).2⟩

theorem exact_range (p : 0 < n) (s : Span) (b : ℕ → Span) (x : ℕ) :
    (run s b (Nat.clog 2 n)).has x ↔
      ∃ c : ℕ → ℕ, obeys n s b c ∧ c 0 = x := by
  rw [paths]
  have f (c : ℕ → ℕ) : track n c (Nat.clog 2 n) = c 0 :=
    final_bucket p (Nat.le_pow_clog (by decide) _) c
  constructor
  · rintro ⟨g,u,rfl⟩
    let c := realize g (Nat.clog 2 n)
    have y (j : ℕ) (i : j ≤ Nat.clog 2 n) : track n c j = g j := realize_path p le_rfl u i
    refine ⟨c,(obeys_path _ _ _ _).mpr ⟨by rw [y _ (Nat.zero_le _)];exact u.1,?_⟩,
      (f c).symm.trans (y _ le_rfl)⟩
    intro i k
    rw [y _ k,y _ k.le]
    exact u.2 i k
  rintro ⟨c,h,rfl⟩
  exact ⟨_,(obeys_path _ _ _ _).mp h,f c⟩

theorem twin_range {X k : ℕ} (x : 2 ≤ X) (q : 2 ≤ k)
    (t : ((rough X k).filter fun p => (p+2).Prime) = Soft.twins X)
    (a : s.has (rough X k).card) (h : ∀ i < Nat.clog 2 (k-1),
      (b i).has (signAt (k-1) (counts X k) i)) :
    (run s b (Nat.clog 2 (k-1))).has (Soft.twins X).card :=
  (exact_range (by omega : 0 < k-1) _ _ _).mpr
    ⟨counts X k,⟨by rwa [count_sum x q],h⟩,first_bin t⟩

#print axioms sign_mean
#print axioms obeys_path
#print axioms exact_range
#print axioms twin_range
end
end GapTwo.Screen
