import TableArithmetic

/-! Formal observations for every family in facts.toml and base20.toml.
A rule that removes a factor abstains if no divisor through the cube root
is available. In particular, an abstention is not a negative answer. -/
namespace ShiftTest.Facts.Table
open Classical
noncomputable section

inductive Remainder where
  | fermat (base : ℕ)
  | strong (base : ℕ)
  | small
  | divisor (q : ℕ)
  deriving DecidableEq

inductive Feature where
  | strict
  | square
  | cube
  | small
  | after (count : ℕ) (test : Remainder)
  | divisor (q : ℕ)
  | repeatDiv (q : ℕ)
  | four (q : ℕ)
  | triple (q : ℕ)
  | fermat (a : ℕ)
  | strong (a : ℕ)
  | euler (a : ℕ)
  | lucas (a : ℕ)
  deriving DecidableEq

def answer (p : Prop) : ℕ := if p then 1 else 2
def hasSmall (n : ℕ) := n.minFac^3 ≤ n

def remove : ℕ → ℕ → Option ℕ
  | 0, n => some n
  | k+1, n => if hasSmall n then remove k (n/n.minFac) else none

def readRest (n : ℕ) : Remainder → ℕ
  | .fermat a => fermat n a
  | .strong a => strong n a
  | .small => answer (hasSmall n)
  | .divisor q => answer (q < n ∧ q ∣ n)

def read : Feature → Reading
  | .strict => cutRead
  | .square => squareRead
  | .cube => fun n => answer (∃ d : ℕ, d^3 = n)
  | .small => fun n => answer (hasSmall n)
  | .after k f => fun n => match remove k n with
    | some r => readRest r f
    | none => 0
  | .divisor q => fun n => answer (q^3 ≤ n ∧ q ∣ n)
  | .repeatDiv q => fun n => answer (q^2 < n ∧ q^2 ∣ n)
  | .four q => fun n => answer (q^4 ≤ n ∧ q ∣ n)
  | .triple q => fun n => answer (q^3 < n ∧ q^3 ∣ n)
  | .fermat a => fun n => fermat n a
  | .strong a => fun n => strong n a
  | .euler a => fun n => if closeFactors n ∧ n%2 = 1 then euler n a else 0
  | .lucas a => fun n => if closeFactors n ∧ n%2 = 1 then lucas n a else 0

def supported : Feature → Bool
  | .strict | .square | .cube | .small => true
  | .after k _ => decide (0 < k)
  | .divisor q | .repeatDiv q | .four q | .triple q => decide (2 ≤ q ∧ q ≤ 269)
  | .fermat a => decide (a ∈ fb)
  | .strong a => decide (a ∈ sb)
  | .euler a => decide (a ∈ eb)
  | .lucas a => decide (a ∈ lb)

def expected : Feature → ℕ
  | .after _ _ => 0
  | .square | .cube | .small | .divisor _ | .repeatDiv _ | .four _ | .triple _ => 2
  | _ => 1

structure Shape (n : ℕ) : Prop where
  big : 1 < n
  odd : n%2 = 1
  strict : closeFactors n
  rough : 269 < n.minFac
  square : n.sqrt^2 ≠ n

theorem no_cube {n : ℕ} (h : Shape n) : ¬ ∃ d : ℕ, d^3 = n := by
  rintro ⟨d,e⟩
  have lo : 2 ≤ d := by
    by_contra! u
    have v := Nat.pow_le_pow_left (show d ≤ 1 by omega) 3
    rw [one_pow,e] at v
    exact h.big.not_ge v
  have dvd : d ∣ n := e ▸ dvd_pow_self d (by decide : 3 ≠ 0)
  exact (close_cube h.big h.strict).not_ge
    ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd lo dvd) _).trans e.le)

theorem normal {n : ℕ} (h : Shape n) (z : Residues n)
    (c : Feature) (ok : supported c = true) : read c n = expected c := by
  have hs : ¬hasSmall n := (close_cube h.big h.strict).not_ge
  have no {q : ℕ} (hq : 2 ≤ q ∧ q ≤ 269) : ¬ q ∣ n := fun u =>
    h.rough.not_ge ((Nat.minFac_le_of_dvd hq.1 u).trans hq.2)
  cases c with
  | strict => simp [read,expected,cutRead,h.strict]
  | square => simp [read,expected,squareRead,h.square]
  | cube => simp [read,expected,answer,no_cube h]
  | small => simp [read,expected,answer,hs]
  | after k f =>
    cases k with
    | zero => simp [supported] at ok
    | succ k => simp [read,expected,remove,hs]
  | divisor q | four q =>
    simp only [supported,decide_eq_true_eq] at ok
    simp [read,expected,answer,no ok]
  | repeatDiv q =>
    simp only [supported,decide_eq_true_eq] at ok
    have t : ¬ q^2 ∣ n := fun e => no ok ((dvd_pow_self q (by decide : 2 ≠ 0)).trans e)
    simp [read,expected,answer,t]
  | triple q =>
    simp only [supported,decide_eq_true_eq] at ok
    have t : ¬ q^3 ∣ n := fun e => no ok ((dvd_pow_self q (by decide : 3 ≠ 0)).trans e)
    simp [read,expected,answer,t]
  | fermat a => exact z.f a (of_decide_eq_true ok)
  | strong a => exact z.s a (of_decide_eq_true ok)
  | euler a => simp [read,expected,h.strict,h.odd,z.e a (of_decide_eq_true ok)]
  | lucas a => simp [read,expected,h.strict,h.odd,z.l a (of_decide_eq_true ok)]

def entries (fs : List Feature) (n : ℕ) := fs.map (fun f => read f n)

theorem same {n m : ℕ} (hn : Shape n) (hm : Shape m) (rn : Residues n)
    (rm : Residues m) {fs : List Feature} (legal : fs.all supported = true) :
    entries fs n = entries fs m := by
  apply List.map_congr_left
  intro c hc
  have ok := List.all_eq_true.mp legal c hc
  exact (normal hn rn c ok).trans (normal hm rm c ok).symm

#print axioms normal
#print axioms same
end
end ShiftTest.Facts.Table
