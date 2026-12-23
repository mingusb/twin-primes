module
public import TrialScores

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

/-- Only the off-diagonal products of kept and discarded roots have
to disappear in the limiting comparison. Retain them exactly here. -/
def cross (b : Border) (n : ℕ) :=
  let a := d.y₁ n - d.v₁ n
  let z := d.y₂ n - d.v₂ n
  2*((b.a*a+b.c*z)*d.v₁ n+(b.b*a+b.d*z)*d.v₂ n)

def second (n : ℕ) := d.v₁ n - d.v₂ n
def innerAll (n : ℕ) := d.y₁ n - d.y₂ n

theorem old (n : ℕ) : d.W n =
    d.firstBlock n + cross d source n +
    unaltered ((d.v₁ n)^2) ((second d n)^2) ((d.v₂ n)^2) := by
  rw [d.split_mass]
  unfold Data.lastBlock cross border source unaltered second
  ring
theorem revised (n : ℕ) : changed d n =
    d.firstBlock n + cross d fresh n +
    Schur.principal ((d.y₁ n)^2) (d.y₁ n*innerAll d n) ((innerAll d n)^2) +
    discarded ((d.v₁ n)^2) ((second d n)^2) ((d.v₂ n)^2) := by
  unfold changed weight cross border fresh change Head.eval Schur.principal discarded second innerAll
  ring

def sq (φ : Test) (c : ℕ → ℕ) (x : ℕ) (f : ℕ → ℝ) := avg x φ c fun n => f n ^ 2
def form (φ : Test) (c : ℕ → ℕ) (x : ℕ) (f g : ℕ → ℝ) := avg x φ c fun n => f n * g n

theorem add (x : ℕ) (u v : ℕ → ℝ) :
    avg x φ c (fun n => u n+v n) = avg x φ c u+avg x φ c v := by
  simp only [avg,mul_add,sum_add_distrib]
theorem sub (x : ℕ) (u v : ℕ → ℝ) :
    avg x φ c (fun n => u n-v n) = avg x φ c u-avg x φ c v := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem mul (x : ℕ) (a : ℝ) (u : ℕ → ℝ) :
    avg x φ c (fun n => a*u n) = a*avg x φ c u := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def remainder (b : Border) := avg x φ c d.firstBlock + avg x φ c (cross d b)
theorem old_avg : avg x φ c d.W =
    remainder d φ c source + unaltered (sq φ c x d.v₁)
      (sq φ c x (second d)) (sq φ c x d.v₂) := by
  rw [show d.W = _ from funext (old d)]
  unfold remainder sq unaltered
  rw [add,add,add,add,mul,mul,mul]

theorem new_avg : avg x φ c (changed d) =
    remainder d φ c fresh + Schur.principal (sq φ c x d.y₁)
      (form φ c x d.y₁ (innerAll d)) (sq φ c x (innerAll d)) +
    discarded (sq φ c x d.v₁) (sq φ c x (second d)) (sq φ c x d.v₂) := by
  rw [show changed d = _ from funext (revised d)]
  unfold remainder sq form Schur.principal discarded
  rw [add,add,add,add,sub,mul,mul,mul,add,add,mul,mul,mul]
#print axioms old_avg
#print axioms new_avg

end
end PrimeWindows.Gap.TrialBounds
