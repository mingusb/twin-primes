import LiftSharpBound

namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

def capacity (m : ℕ) := (2:ℕ)^tri (m+1)

theorem limits {d X : ℕ} {r δ P : ℝ} {f : ℝ → ℝ} (a : 0 ≤ r)
    (h : r ≤ 1/2) (p : ((primes X).card:ℝ) ≤ P) (e : accurate X (2*d+1) r δ f) :
    extrapolate f (2*d+1) r - sensitivity (2*d+1) * δ ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤
       (extrapolate f (2*d+1) r + sensitivity (2*d+1) * δ + miss (2*d+1) r * P) /
         (1 + miss (2*d+1) r) := by
  have v := charge_starts a h d X
  have b : 0 ≤ miss (2*d+1) r := by unfold miss;positivity
  have g := (faithful (d:=d) (X:=X) a (by linarith : r ≤ 1)).1
  obtain ⟨l,u⟩ := abs_le.mp (propagated f (fun t => Soft.mass t X) (2*d+1) r δ e)
  unfold estimate at g v
  rw [le_div_iff₀ (by positivity)]
  constructor <;> linarith only [l,u,v,g,mul_le_mul_of_nonneg_left p b]

theorem safe {X d : ℕ} {r : ℝ} (a : 0 ≤ r) (h : r ≤ 1/2)
    (p : X ≤ capacity (2*d+1)) :
    0 < estimate (2*d+1) r X ↔ 0 < (Soft.twins X).card := by
  have v := x_limit a h d X
  have q : (X:ℝ) ≤ 2^tri (2*d+2) := by unfold capacity at p;exact_mod_cast p
  rw [le_div_iff₀ (by positivity)] at v
  have g := (faithful (d:=d) (X:=X) a (by linarith : r ≤ 1)).1
  constructor
  · intro t
    exact (Nat.cast_pos (α:=ℝ)).mp (t.trans_le (sub_nonneg.mp g))
  intro t
  have w : 1 ≤ ((Soft.twins X).card:ℝ) := Nat.one_le_cast.mpr t
  apply pos_of_mul_pos_left _ (by positivity : (0:ℝ) ≤ 2^tri (2*d+2))
  linarith only [w,mul_le_mul_of_nonneg_right w
    (by positivity : (0:ℝ) ≤ 2^tri (2*d+2)),v,q]

theorem enough (X : ℕ) : ∃ d, X ≤ capacity (2*d+1) := by
  refine ⟨X,?_⟩
  have t : X ≤ tri (2*X+1+1) := by rw [tri];omega
  exact (Nat.lt_two_pow_self (n:=X)).le.trans (Nat.pow_le_pow_right (by decide) t)

def choose (X : ℕ) := Nat.find (enough X)

theorem least (X : ℕ) : X ≤ capacity (2*choose X+1) ∧
    ∀ d < choose X, capacity (2*d+1) < X :=
  ⟨Nat.find_spec (enough X),fun _ l => lt_of_not_ge (Nat.find_min (enough X) l)⟩

def testAt (X : ℕ) := 0 < estimate (2*choose X+1) (ratioRate X) X

theorem single {X : ℕ} (x : 16 ≤ X) :
    testAt X ↔ 0 < (Soft.twins X).card :=
  safe (half_rate x).1.le (half_rate x).2 (least X).1

theorem unbounded : arbitrarily testAt ↔ Shared.Goal := by
  rw [←goal]
  have e (X : ℕ) (l : 16 ≤ X) : testAt X ↔ succeeds X := by
    rw [single l,succeeds,decision (half_rate l).1.le (by linarith only [(half_rate l).2])]
  constructor
  · intro w N
    obtain ⟨X,t,p⟩ := w (16+N)
    exact ⟨X,by omega,(e X (by omega)).mp p⟩
  intro w N
  obtain ⟨X,t,p⟩ := w (16+N)
  exact ⟨X,by omega,(e X (by omega)).mpr p⟩

#print axioms limits
#print axioms safe
#print axioms least
#print axioms single
#print axioms unbounded
end
end GapTwo.Lift
