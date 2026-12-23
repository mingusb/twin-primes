module
public import GapBorder

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


/-! Rounded factorization certificate. The check computes integer dot
products. All presuppositions about the condition number and the
method that produced the factor disappear from the comparison. -/
abbrev Row := List ℤ
abbrev Rows := ℕ → Row
abbrev IntM := ℕ → ℕ → ℤ
def item (r : Row) (i : ℕ) : ℤ := r[i]?.getD 0

def dot : ℕ → Row → Row → ℤ
  | 0, _, _ => 0
  | _+1, [], _ => 0
  | _+1, _::_, [] => 0
  | n+1, a::as, b::bs => a*b + dot n as bs

theorem dot_sum {n : ℕ} (r s : Row) :
    (dot n r s : ℝ) = ∑ k ∈ range n, (item r k : ℝ) * item s k := by
  induction n generalizing r s with
  | zero => simp [dot]
  | succ n ih =>
    cases r with
    | nil => simp [dot,item]
    | cons a r =>
      cases s with
      | nil => simp [dot,item]
      | cons b s =>
        rw [dot,Int.cast_add,Int.cast_mul,ih,sum_range_succ']
        simp [item,add_comm]

def residualEntry (Q : IntM) (R : Rows) (i j : ℕ) : ℤ :=
  (Q i j - if i = j then 3000 else 0) * 10^16 - dot 96 (R i) (R j)
def tests (Q : IntM) (R : Rows) (i : ℕ) : Bool :=
  (List.range 96).all fun j => decide ((residualEntry Q R i j).natAbs ≤ 5*10^16)
def batch (Q : IntM) (R : Rows) (k n : ℕ) :=
  (List.range' k n).all (tests Q R)

def head (a b c : ℤ) (i j : ℕ) :=
  if i=0 then (if j=0 then a else if j=48 then b else 0)
  else if i=48 then (if j=0 then b else if j=48 then c else 0) else 0
def skew (s : Rows) (i j : ℕ) : ℤ :=
  if i < 48 then (if j < 48 then 0 else item (s i) (j-48))
  else if j < 48 then item (s j) (i-48) else 0
def plain (m : Rows) (i j : ℕ) : ℤ := item (m i) j
def A (m : Rows) (i j : ℕ) :=
  plain m i j - head 1313748015995 (-431575693772) 151058326153 i j
def B (m s : Rows) (i j : ℕ) :=
  plain m i j - skew s i j - head (10^14+3781761672) 51204396354 (754561247393-10^14) i j
