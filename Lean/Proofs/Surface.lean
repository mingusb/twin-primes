module
public import Nested

@[expose] public section


/-!
Exact elimination of the nonnegative real counts used in the two nested
filters. The proofs hold over any linearly ordered field. There is no
restriction to a mesh of tested inputs. The existence assertion concerns
counts in the relaxation, not the existence of a set of primes.
-/
namespace Calculator.Surface
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Input (K : Type) where
  h : K
  d : K
  f : K
  s : K
  w : Option K

variable (a b : Input K) (n t : K)

def domain (a : Input K) : Prop :=
  0 ≤ a.h ∧ 0 ≤ a.d ∧ 0 ≤ a.f ∧ a.f ≤ 1 ∧ -1 ≤ a.s ∧ a.s ≤ 1

/-- P excludes three-factor partners, D counts precisely those.
N is common to both filters. The remaining P-T-N partners are the far ones. -/
def row (a : Input K) (t N P D : K) : Prop :=
  0 ≤ D ∧ D ≤ a.d ∧ a.h ≤ P+D ∧ t+N ≤ P ∧
  P-(t+N) ≤ a.f*P ∧ P-D-2*t ≤ a.s*(P+D) ∧
  (∀ w, a.w = some w → 3*P-D-12*t ≤ w)


def r (a : Input K) := 1 - a.f
def left := a.h - a.d

def sums (a : Input K) (t p d : K) : Prop :=
  (1-a.s)*p ≤ 2*t+(1+a.s)*d ∧ (∀ w, a.w = some w → 3*p ≤ 12*t+d+w)


variable {a b n t}

theorem share (ha : domain a) : 0 ≤ r a ∧ r a ≤ 1 :=
  ⟨sub_nonneg.mpr ha.2.2.2.1, sub_le_self _ ha.2.2.1⟩

theorem scores {p d P D N : K} (ha : domain a) (hp : p ≤ P) (hd : D ≤ d)
    (h : row a t N P D) : sums a t p d := by
  obtain ⟨_,_,_,_,_,s,w⟩ := h
  have m := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ha.2.2.2.2.2)
  have k := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 1+a.s by linarith only [ha.2.2.2.2.1])
  exact ⟨by linarith only [m,k,s],fun x hx => by linarith only [w x hx,hp,hd]⟩


theorem shortfall {p x : K} (ha : domain a) (xp : x ≤ p) (p0 : 0 ≤ p) :
    r a*x ≤ p :=
  (mul_le_mul_of_nonneg_left xp (share ha).1).trans (mul_le_of_le_one_left p0 (share ha).2)


/-- Lower bounds on T are kept before any truncation at zero. -/
def F (i : Input K) (n p : K) := r i*p - n
def S (i : Input K) (p d : K) := ((1-i.s)*p-(1+i.s)*d)/2
def W (i : Input K) (p d : K) :=
  match i.w with
  | none => 0
  | some w => (3*p-d-w)/12
def W0 (i : Input K) (d : K) :=
  match i.w with
  | none => 0
  | some w => (-d-w)/9

def cross (a b : Input K) := b.h-a.d
def carry (a : Input K) := r a*left a

def forms (a b : Input K) (n : K) : List K := [
  F a n (left a), F a n (cross a b), F a n (left b), F b n (cross a b), F b n (left b),
  S a (left a) a.d, S a (cross a b) a.d, S a (left b) a.d,
  S b (cross a b) a.d, S b (left b) b.d, S b (carry a) a.d, S b (carry a) b.d,
  W0 a a.d, W a (left a) a.d, W a (cross a b) a.d, W a (left b) a.d,
  W0 b a.d, W0 b b.d, W b (cross a b) a.d, W b (left b) b.d,
  W b (carry a) a.d, W b (carry a) b.d]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem length (a b : Input K) (n : K) : (forms a b n).length = 22 := rfl

omit [Field K] [IsStrictOrderedRing K] in
private theorem split {g : K → K} (hg : Monotone g) (x y t : K) :
    g (max x y) ≤ t ↔ g x ≤ t ∧ g y ≤ t := by rw [hg.map_max,max_le_iff]

omit [Field K] [IsStrictOrderedRing K] in
private theorem along {g : K → K → K}
    (hg : ∀ d, Monotone (fun p => g p d)) (hd : ∀ p, Antitone (g p))
    {x y u v : K} (h : x ≤ y) (k : v ≤ u) :
    g x u ≤ g y v := (hg u h).trans (hd y k)


omit [Field K] [IsStrictOrderedRing K] in
private theorem turn {g : K → K} (hg : Antitone g) (d e t : K) :
    g (min d e) ≤ t ↔ g d ≤ t ∧ g e ≤ t := by rw [hg.map_min,max_le_iff]














end Calculator.Surface
