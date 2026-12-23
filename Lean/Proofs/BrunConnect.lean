module
public import BrunCertificate
public import BrunKernel

@[expose] public section


/-! The base-2^32 data packets checked in Std are exactly the mathematical rows used in the two inequalities. Adjacency is checked by the constructor, and only census counts remain empirical. -/
namespace PrimeWindows.Brun
open Finset

open checks

def runRows (w : ℕ) : ℕ → List ℕ → List Row
  | _, [] => []
  | a, n::ns => ⟨a,a+w,n⟩ :: runRows w (a+w) ns

def expand : Book → List Row
  | .run a w ns => runRows w a ns
  | .join s t => expand s ++ expand t

def Census (qs : List Row) : Prop :=
  ∀ q ∈ qs, q.count = (centers q.start q.stop).card

theorem run_cover (w a : ℕ) (ns : List ℕ) (big : 402 ≤ a)
    (h : Census (runRows w a ns)) :
    Covers a (a+w*ns.length) (runRows w a ns) := by
  induction ns generalizing a with
  | nil => simp [runRows, Covers]
  | cons n ns ih =>
    have hq := h ⟨a,a+w,n⟩ (by simp [runRows])
    have ht := ih (a+w) (by omega) (fun q e => h q (by simp [runRows,e]))
    rw [List.length_cons, Nat.mul_succ, ←Nat.add_assoc, add_right_comm]
    exact ⟨rfl,⟨big,Nat.le_add_right _ _,hq⟩,ht⟩

theorem concat {a b c : ℕ} {xs ys : List Row} (h : Covers a b xs)
    (k : Covers b c ys) : Covers a c (xs ++ ys) := by
  induction xs generalizing a with
  | nil =>
    change a = b at h
    subst a
    exact k
  | cons x xs ih =>
    simp only [Covers] at h
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem certified_coverage {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (data : Census (expand s)) : Covers a b (expand s) := by
  induction e with
  | run _ big => exact run_cover _ _ _ big data
  | join _ _ x y =>
    apply concat
    · exact x (fun q hq => data q (List.mem_append_left _ hq))
    · exact y (fun q hq => data q (List.mem_append_right _ hq))

private theorem generic_distance (n a b c d e f g h i j : ℕ) :
    best [⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,⟨i,j⟩] n =
      max (6000000000000*(n-2*b)/(2*a)-1) (
      max (6000000000000*(n-2*d)/(2*c)-1) (
      max (6000000000000*(n-2*f)/(2*e)-1) (
      max (6000000000000*(n-2*h)/(2*g)-1) (
      max (6000000000000*(n-2*j)/(2*i)-1) 0)))) := by
  simp only [best,List.foldr_cons,List.foldr_nil,inset, show M = 6000000000000 by decide]

theorem radius_eq (n : ℕ) : checks.radius n = distance n := by
  exact (generic_distance n 94605261916 6386907 90757122990 12018139
    86979313432 23292529 83517415066 44456649 80587606526 79824171).symm

theorem price_eq (u v a b n : ℕ) :
    checks.price u v a b n = bills u v ⟨a,b,n⟩ := by
  simp only [checks.price,bills,charge,anchor,overcharge,divisor,far,K,radius_eq]
  rfl

theorem block_eq (u v w a : ℕ) (ns : List ℕ) :
    checks.block u v w a ns =
      (score lanes u (runRows w a ns), upper lanes v (runRows w a ns)) := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih =>
    rw [checks.block,price_eq,identical,ih]
    simp only [runRows, score, upper, List.map_cons, List.sum_cons]

theorem paid_book {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h) :
    score lanes u (expand s) = l ∧ upper lanes v (expand s) = h := by
  induction e with
  | run eq _ =>
    rw [block_eq,Prod.mk.injEq] at eq
    exact eq
  | join _ _ x y =>
    simp only [expand,score,upper,List.map_append,List.sum_append]
    exact ⟨congrArg₂ (· + ·) x.1 y.1,congrArg₂ (· + ·) x.2 y.2⟩

#print axioms certified_coverage
#print axioms paid_book

end PrimeWindows.Brun
