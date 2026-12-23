module
public import ErasePrime

@[expose] public section


namespace PrimeWindows.Gap.Erase
open Progression Finset Form Localize Published Bare.Price Filter
noncomputable section
set_option maxHeartbeats 1600000

structure Data (H : Finset ℕ) (x : ℕ) where
  roots : Roots H x
  U : Vec
  V : Vec
  discarded : Finset ℕ
  probe : ℕ → Vec
  first : ∀ n, probe n 0 = 1

def cut (s : Finset ℕ) (f : Vec) (j : ℕ) : ℝ := if j ∈ s then f j else 0
def keep (s : Finset ℕ) (f : Vec) := f - cut s f

variable {H : Finset ℕ} {x : ℕ}
namespace Data
variable (d : Data H x)

def y₁ (n : ℕ) := full d.roots n d.V
def y₂ (n : ℕ) := full d.roots n (d.V - d.U)
def v₁ (n : ℕ) := full d.roots n (cut d.discarded d.V)
def v₂ (n : ℕ) := full d.roots n (cut d.discarded d.V - cut d.discarded d.U)
def T (n : ℕ) := signed (d.y₁ n) (d.y₂ n) (d.v₁ n) (d.v₂ n)
def W (n : ℕ) := Form.whole (vector (d.probe n) (d.y₁ n) (d.y₂ n) (d.v₁ n) (d.v₂ n))
def value (f : Vec) (n i : ℕ) := reduced d.roots n i (keep d.discarded f)

theorem positive (n : ℕ) : 0 ≤ d.W n ∧ d.T n ≤ d.W n :=
  positive_table (d.first n) _ _ _ _

theorem erase_hit {n i : ℕ} (hn : x < n) (hi : i ∈ hits H n) :
    d.T n = 2*(d.value d.U n i * d.value d.V n i) - (d.value d.U n i)^2 := by
  simp only [value,← erase_column d.roots hn hi,keep,T,y₁,y₂,v₁,v₂,signed,subtract]
  ring
end Data

def productSum (φ : Test) (c : ℕ → ℕ) (d : Data H x) (f g : Vec) :=
  ∑ n ∈ band x c, normalize φ x n *
    ∑ i ∈ hits H n, d.value f n i * d.value g n i
def charge (φ : Test) (c : ℕ → ℕ) (d : Data H x) :=
  2*productSum φ c d d.U d.V - productSum φ c d d.U d.U

theorem erase_average (φ : Test) (c : ℕ → ℕ) (d : (r : ℕ) → Data H r) (r : ℕ) :
    primeSum H φ c (fun t => (d t).T) r = charge φ c (d r) := by
  simp only [primeSum,charge,productSum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  rw [mul_comm _ (↑(hits H n).card : ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  have p : r < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
  rw [(d r).erase_hit p hi]
  ring

#print axioms erase_average
