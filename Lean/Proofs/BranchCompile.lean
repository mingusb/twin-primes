module
public import BranchResults

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge
/-- The compiled sieve acts on a function of a single modulus.
The two children differ by multiplication of that modulus by p. -/
def block (r : Rule) (u : Bool) (a : List ℕ) (f : ℕ → ℝ) : List ℕ → ℝ
| [] => f 1
| p::s => block r u a f s -
    (if u && !r a p then 0 else block r (!u) (p::a) (fun d => f (p*d)) s)

def offsets (r : ℕ → Rule) (f : ℕ → ℝ) (b : List ℕ) : List ℕ → ℝ
| [] => 0
| p::s => offsets r f b s + block (r p) false [] (fun d => f (p*d)) (s++b)

def Tree.run (t : Tree) (f : ℕ → ℝ) :=
  block t.upper true [] f t.base - offsets t.lower f (t.bridge++t.base) t.top

theorem block_sub (r : Rule) (u : Bool) (a : List ℕ) (f g : ℕ → ℝ) (s : List ℕ) :
    block r u a (fun d => f d - g d) s = block r u a f s - block r u a g s := by
  induction s generalizing u a f g with
  | nil => rfl
  | cons p s ih =>
    rw [block,block,block,ih]
    split
    · ring
    · rw [ih (f:=fun d => f (p*d)) (g:=fun d => g (p*d))]
      ring

theorem offsets_sub (r : ℕ → Rule) (f g : ℕ → ℝ) (b s : List ℕ) :
    offsets r (fun d => f d - g d) b s = offsets r f b s - offsets r g b s := by
  induction s with
  | nil => simp [offsets]
  | cons p s ih =>
    rw [offsets,offsets,offsets,ih,block_sub (f:=fun d => f (p*d)) (g:=fun d => g (p*d))]
    ring

theorem Tree.sub (t : Tree) (f g : ℕ → ℝ) :
    t.run (fun d => f d - g d) = t.run f - t.run g := by
  unfold Tree.run
  rw [block_sub,offsets_sub]
  ring

def Links (g f : ℕ → ℝ) (s : List ℕ) :=
  ∀ p ∈ s, ∀ d, Nat.Coprime p d → f (p*d) = g p * f d

theorem extend_links {g f : ℕ → ℝ} {s : List ℕ} {p : ℕ} (k : Links g f (p::s))
    (h : (p::s).Nodup) (a : ∀ q ∈ p::s, Nat.Prime q) :
    Links g (fun d => f (p*d)) s := by
  intro q hq d hd
  have c := (Nat.coprime_primes (a q (List.mem_cons_of_mem _ hq))
    (a p (List.mem_cons_self ..))).mpr (show q ≠ p from
      fun k => (List.nodup_cons.mp h).1 (k ▸ hq))
  change f (p*(q*d)) = g q*f (p*d)
  rw [mul_left_comm p q d]
  exact k q (List.mem_cons_of_mem _ hq) _ (Nat.coprime_mul_iff_right.mpr ⟨c,hd⟩)

theorem applied {g f : ℕ → ℝ} (r : Rule) (u : Bool) (a s : List ℕ)
    (k : Links g f s) (h : s.Nodup) (m : ∀ p ∈ s, Nat.Prime p) :
    block r u a f s = f 1*walk r g u a s := by
  induction s generalizing f u a with
  | nil => simp [block,walk]
  | cons p s ih =>
    have h' := (List.nodup_cons.mp h).2
    have m' : ∀ q ∈ s, Nat.Prime q := fun q v => m q (List.mem_cons_of_mem _ v)
    have k' : Links g f s := fun q v => k q (List.mem_cons_of_mem _ v)
    rw [block,walk,ih _ _ k' h' m']
    split
    · ring
    · rw [ih _ _ (extend_links k h m) h' m',k p (List.mem_cons_self ..) 1 (Nat.coprime_one_right _)]
      ring


end
end Calculator.Branch
