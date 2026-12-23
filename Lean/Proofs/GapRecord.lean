module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.WellFounded

@[expose] public section


/-! The external input is the prime-tuple assertion of Song and Yue,
arXiv:2612.03693, Theorem 4.1. The finite and order arguments are local. -/
namespace PrimeWindows.Gap
open Finset

def Admissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ h ∈ s, h % p ≠ r

def TwoIn (s : Finset ℕ) : Prop :=
  ∀ B : ℕ, ∃ n > B, ∃ a ∈ s, ∃ b ∈ s, a < b ∧ (n+a).Prime ∧ (n+b).Prime

def DHL (k : ℕ) := ∀ s : Finset ℕ, s.card = k → Admissible s → TwoIn s

def Consecutive (p q : ℕ) :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬Nat.Prime r

def RecursWithin (d : ℕ) :=
  ∀ B, ∃ p > B, ∃ q, Consecutive p q ∧ q - p ≤ d

theorem misses_large {s : Finset ℕ} {p : ℕ} (hp : s.card < p) :
    ∃ r < p, ∀ h ∈ s, h % p ≠ r := by
  by_contra! fail
  have sub : range p ⊆ s.image (· % p) := by
    intro r hr
    obtain ⟨h,hh,eq⟩ := fail r (mem_range.mp hr)
    exact mem_image.mpr ⟨h,hh,eq⟩
  exact hp.not_ge ((card_range p).symm.le.trans ((card_le_card sub).trans card_image_le))

theorem lift_check (s : Finset ℕ)
    (small : ∀ p ∈ range (s.card+1), Nat.Prime p → ∃ r ∈ range p, ∀ h ∈ s, h % p ≠ r) :
    Admissible s := by
  intro p hp
  by_cases h : s.card < p
  · exact misses_large h
  obtain ⟨r,hr,w⟩ := small p (mem_range.mpr (by omega)) hp
  exact ⟨r,mem_range.mp hr,w⟩

theorem shorten {p q : ℕ} (a : p.Prime) (b : q.Prime) (less : p < q) :
    ∃ t ≤ q, Consecutive p t := by
  classical
  have h : ∃ t : ℕ, p < t ∧ t.Prime := ⟨q,less,b⟩
  obtain ⟨lt,pr⟩ := Nat.find_spec h
  exact ⟨Nat.find h,Nat.find_min' h ⟨less,b⟩,a,pr,lt,fun r hr ht u =>
    Nat.find_min h ht ⟨hr,u⟩⟩

theorem within {s : Finset ℕ} {d : ℕ} (hits : TwoIn s)
    (width : ∀ i ∈ s, ∀ j ∈ s, j-i ≤ d) : RecursWithin d := by
  intro B
  obtain ⟨n,h,a,ha,b,hb,ab,pr,qr⟩ := hits B
  obtain ⟨q,l,c⟩ := shorten pr qr (by omega)
  have := width a ha b hb
  exact ⟨n+a,by omega,q,c,by omega⟩

def offsets : Finset ℕ :=
  [0,6,8,14,18,20,24,30,36,38,44,50,56,60,66,74,78,84,86,90,98,104,108,116,
   120,126,128,134,140,144,146,150,156,164,168,170,174,176].toFinset

set_option maxHeartbeats 1600000 in
theorem admissible : Admissible offsets := by
  apply lift_check
  decide +kernel

theorem gap176 (songYue : DHL 38) : RecursWithin 176 := by
  apply within (songYue offsets (by decide +kernel) admissible)
  have m : ∀ h ∈ offsets, h ≤ 176 := by decide +kernel
  exact fun _ _ j hj => (Nat.sub_le ..).trans (m j hj)

#print axioms admissible
#print axioms gap176
end PrimeWindows.Gap
