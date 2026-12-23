import LucasReading
import FactProfiles

/-! Arithmetic part of the fact table. As in FactProfiles, answers are
0 (no observation), 1 (yes) and 2 (no). A positive reading from any
one of these tests is not itself a certificate of primality. -/
namespace ShiftTest.Facts.Table
open Mathlib.Tactic.Primality
noncomputable section

def twos (m : ℕ) : ℕ × ℕ :=
  if m = 0 ∨ m%2 = 1 then (m,0) else
    let v := twos (m/2)
    (v.1,v.2+1)
termination_by m

theorem decomposition (m : ℕ) (hm : 0 < m) :
    (twos m).1 % 2 = 1 ∧ (twos m).1 * 2^(twos m).2 = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [twos]
    split
    · rename_i h
      exact ⟨by dsimp; omega,by simp⟩
    · rename_i h
      obtain ⟨u,v⟩ := ih (m/2) (by omega) (by omega)
      refine ⟨u,?_⟩
      dsimp
      rw [pow_succ,← mul_assoc,v]
      omega

def fermat (n a : ℕ) : ℕ :=
  if a%n = 0 then 0 else if powMod a (n-1) n = 1 then 1 else 2

theorem agrees {n : ℕ} (hn : 1 < n) (a : ℕ) : fermat n a = baseRead a n := by
  simp only [fermat, baseRead, ← Nat.dvd_iff_mod_eq_zero, powMod_def, Nat.ModEq,
    Nat.mod_eq_of_lt hn]

def strong (n a : ℕ) : ℕ :=
  if a%n = 0 then 0 else
  if n%2 = 0 then if n=2 then 1 else 2 else
  let v := twos (n-1)
  if powMod a v.1 n = 1 ∨ (List.range v.2).any
    (fun j => powMod a (v.1*2^j) n == n-1) then 1 else 2

def euler (n a : ℕ) : ℕ :=
  let sig := jacobiSym (a : ℤ) n
  if sig = 0 then 0 else
    if powMod a ((n-1)/2) n = (if sig=1 then 1 else n-1) then 1 else 2

def lucas (n P : ℕ) : ℕ :=
  let sig := jacobiSym ((P : ℤ)^2 + 4) n
  if sig = 0 then 0 else
    if (TableLucas.fast n P (if sig=1 then n-1 else n+1)).2 = 0 then 1 else 2

def fb := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
def sb := [2,3]
def eb := [2,3,4,5,6,7,8,9,10,11,12,13]
def lb := [1,2,3,4,5,6]

structure Residues (n : ℕ) : Prop where
  f : ∀ a ∈ fb, fermat n a = 1
  s : ∀ a ∈ sb, strong n a = 1
  e : ∀ a ∈ eb, euler n a = 1
  l : ∀ a ∈ lb, lucas n a = 1

#print axioms decomposition
#print axioms agrees
end
end ShiftTest.Facts.Table
