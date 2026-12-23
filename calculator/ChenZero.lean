import Surface
import JointMatch

/-! A barrier to parameter tuning in the count relaxation. Even exact
estimates of the surviving population, triples and close products
cannot by themselves distinguish a twin from a far product. This does
not construct an interval of primes with no twins. -/
namespace Calculator.ChenBridge.Zero
open Calculator.Surface
noncomputable section

/-- With no external far share, parity or weighted-score bound, forgetting
all twins leaves the SAME values of N,P,D and of the total P+D. -/
theorem erase {a : Input ℝ} {t n p d : ℝ}
    (free : a.f = 1 ∧ a.s = 1 ∧ a.w = none)
    (ht : 0 ≤ t) (hn : 0 ≤ n) (h : row a t n p d) : row a 0 n p d := by
  obtain ⟨hd,hd',sup,room,_,_,_⟩ := h
  refine ⟨hd,hd',sup,by linarith only [ht,room],?_,?_,?_⟩
  · rw [free.1,one_mul]
    linarith only [hn]
  · rw [free.2.1,one_mul]
    linarith only [hd]
  · simp [free.2.2]

/-- An arbitrary family of filters can keep all inputs, nested counts
and common N simultaneously. No finiteness or discretisation needed. -/
theorem together {ι : Type} {a : ι → Input ℝ} {t n : ℝ} {p d : ι → ℝ}
    (free : ∀ i, (a i).f = 1 ∧ (a i).s = 1 ∧ (a i).w = none)
    (ht : 0 ≤ t) (hn : 0 ≤ n)
    (h : ∀ i, row (a i) t n (p i) (d i)) :
    ∀ i, row (a i) 0 n (p i) (d i) :=
  fun i => erase (free i) ht hn (h i)

/-- Exact relabelling invariance of the *actual form* of the signed
sieve comparisons. A whole family of levels, errors, prices and
coefficients can be enforced simultaneously on this abstraction. -/
def admits {ι : Type} (b n f : ι → ℝ) (T F P : ℝ) :=
  ∀ i, (1-f i)*b i - n i - (F-f i*P) ≤ T

theorem all_prices {ι : Type} (b n f : ι → ℝ) (T F P : ℝ) :
    admits b n f T F P ↔ admits b n f 0 (F+T) P := by
  unfold admits
  exact forall_congr' fun i => by constructor <;> intro h <;> linarith only [h]

theorem exact_count {T F P N : ℕ} (h : T+N+F=P) : 0+N+(F+T)=P := by omega

theorem movable {X : ℕ} (h : ∀ θ f D, 0 ≤ θ → θ < 1/2 → 0 ≤ f → f ≤ 1 →
    Strip.Joint.score X θ f D ≤ ((Strip.Joint.twinSet X).card:ℝ)) :
    ∀ θ f D, 0 ≤ θ → θ < 1/2 → 0 ≤ f → f ≤ 1 →
    (1-f)*(Strip.Joint.signedSupply X θ D - 0.304805786602*Strip.forecast X)
    - 0.08000266684*Strip.forecast X -
    (((Strip.Joint.far X + (Strip.Joint.twinSet X).card:ℕ):ℝ) - f*Strip.Joint.pool X) ≤ 0 := by
  intro θ f D u v l m
  specialize h θ f D u v l m
  unfold Strip.Joint.score at h
  push_cast
  linarith only [h]

#print axioms together
#print axioms all_prices
#print axioms movable
end
end Calculator.ChenBridge.Zero
