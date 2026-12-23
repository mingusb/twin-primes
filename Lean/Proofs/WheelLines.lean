module
public import WheelCounts

@[expose] public section


/-! Integer affine estimates on every interval. With fixed denominator D
the error is in units of counts, never in units of the main density.
At a split an upper bound consumes two lower bounds and conversely. -/
namespace PrimeWindows.Brun
open Finset

def D : ℕ := 10^12

structure Line where
  rate : ℕ
  cost : ℕ
deriving Repr, DecidableEq

def Fits (ps : List ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ q ∈ ps, d.Coprime q

def High (ps : List ℕ) (h : Line) : Prop :=
  ∀ d, Fits ps d → ∀ r a b : ℕ, a ≤ b →
    D*d*(rows ps d r a b).card ≤ h.rate*(b-a) + D*d*h.cost

def Low (ps : List ℕ) (l : Line) : Prop :=
  ∀ d, Fits ps d → ∀ r a b : ℕ, a ≤ b →
    l.rate*(b-a) ≤ D*d*((rows ps d r a b).card+l.cost)

theorem initial : High [] ⟨D,1⟩ ∧ Low [] ⟨D,1⟩ := by
  constructor
  · intro d hd r a b hab
    change D*d*_ ≤ D*(b-a) + D*d*1
    linarith only [Nat.mul_le_mul_left D (start hab hd.1 r).1]
  · intro d hd r a b hab
    change D*(b-a) ≤ D*d*(_+1)
    linarith only [Nat.mul_le_mul_left D (start hab hd.1 r).2]

theorem zero (ps : List ℕ) : Low ps ⟨0,0⟩ := by
  intro d hd r a b hab
  exact (zero_mul _).le.trans (Nat.zero_le _)

def Fresh (ps : List ℕ) (p : ℕ) : Prop := 2 < p ∧ ∀ q ∈ ps, p.Coprime q

theorem Fit {ps : List ℕ} {d p : ℕ} (f : Fresh ps p) (hd : Fits (p::ps) d) :
    Fits ps d ∧ d.Coprime p ∧ Fits ps (d*p) := by
  have pd := hd.1
  have pp := f.1
  have back := fun q (h : q ∈ ps) => hd.2 q (List.mem_cons_of_mem p h)
  exact ⟨⟨pd,back⟩,hd.2 p List.mem_cons_self,Nat.mul_pos pd (by omega),
    fun q k => (back q k).mul_left (f.2 q k)⟩

def highNext (h l : Line) (p : ℕ) : Line :=
  ⟨h.rate - 2*(l.rate/p), h.cost + 2*l.cost⟩

def lowNext (l h : Line) (p : ℕ) : Line :=
  ⟨l.rate - 2*((h.rate+(p-1))/p), l.cost + 2*h.cost⟩

theorem reduced {p c w x e z : ℕ} (pos : 0 < p)
    (h : x*w ≤ D*(c*p)*(z+e)) :
    (x/p)*w ≤ D*c*(z+e) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [Nat.mul_le_mul_right w (Nat.mul_div_le x p),h]

theorem raised {p c w x e z : ℕ} (pos : 0 < p)
    (h : D*(c*p)*z ≤ x*w + D*(c*p)*e) :
    D*c*z ≤ ((x+(p-1))/p)*w + D*c*e := by
  have t : x ≤ p*((x+(p-1))/p) := by
    have eq := Nat.mod_add_div (x+(p-1)) p
    have r := Nat.mod_lt (x+(p-1)) pos
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [Nat.mul_le_mul_right w t,h]

theorem trim {ps : List ℕ} {p : ℕ} {h : Line} (f : Fresh ps p)
    (old : High ps h) : High (p::ps) h := by
  intro d hd r a b hab
  obtain ⟨lo,cp,_⟩ := Fit f hd
  have e := old d lo r a b hab
  rw [split_rows f.1 cp] at e
  exact (Nat.mul_le_mul_left _ (by omega : (rows (p::ps) d r a b).card ≤
    (rows (p::ps) d r a b).card +
    (rows ps (d*p) (Nat.chineseRemainder cp r 1) a b).card +
    (rows ps (d*p) (Nat.chineseRemainder cp r (p-1)) a b).card)).trans e

theorem improve_high {ps : List ℕ} {p : ℕ} {h l : Line} (f : Fresh ps p)
    (old : High ps h) (extra : Low ps l) : High (p::ps) (highNext h l p) := by
  intro d hd r a b hab
  obtain ⟨lo,cp,hi⟩ := Fit f hd
  have e := old d lo r a b hab
  rw [split_rows f.1 cp] at e
  have pp : 0 < p := lt_trans (by decide) f.1
  have v (t : ℕ) := reduced pp (extra _ hi (Nat.chineseRemainder cp r t) a b hab)
  have k : h.rate ≤ h.rate - 2*(l.rate/p) + 2*(l.rate/p) := by omega
  simp only [highNext]
  linarith only [e,v 1,v (p-1),Nat.mul_le_mul_right (b-a) k]

theorem improve_low {ps : List ℕ} {p : ℕ} {l h : Line} (f : Fresh ps p)
    (old : Low ps l) (extra : High ps h) : Low (p::ps) (lowNext l h p) := by
  intro d hd r a b hab
  obtain ⟨lo,cp,hi⟩ := Fit f hd
  have e := old d lo r a b hab
  rw [split_rows f.1 cp] at e
  have pp : 0 < p := lt_trans (by decide) f.1
  have v (t : ℕ) := raised pp (extra _ hi (Nat.chineseRemainder cp r t) a b hab)
  simp only [lowNext]
  by_cases ok : 2*((h.rate+(p-1))/p) ≤ l.rate
  · have w := Nat.sub_add_cancel ok
    linarith only [e,v 1,v (p-1),congrArg (· * (b-a)) w]
  · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    exact Nat.zero_le _

#print axioms improve_low
#print axioms improve_high

end PrimeWindows.Brun
