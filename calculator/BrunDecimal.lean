import BrunWidth

namespace PrimeWindows.Brun.Impossible
open Finset
noncomputable section
set_option maxHeartbeats 1200000

/-! The prime 3 occurs exactly once. Every other denominator
is a unit modulo 3. This excludes the zero-width projection even
before the tabulated prime counts or moments are considered. -/

def away (x : ℝ) : Prop := ∃ a b : ℕ, ¬3 ∣ b ∧ x = (a:ℝ) / b

theorem plus {x y : ℝ} (h : away x) (k : away y) : away (x+y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := k
  have b0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero 3)
  have d0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero 3)
  refine ⟨a*d+c*b,b*d,fun g => ((Nat.prime_three.dvd_mul.mp g).elim hb hd),?_⟩
  push_cast
  field_simp

theorem reciprocal {q : ℕ} (p : Nat.Prime q) (h : 3 < q) :
    away (1/(q:ℝ)) := by
  refine ⟨1,q,fun a => ?_,by simp⟩
  exact (p.eq_one_or_self_of_dvd 3 a).elim (by decide) h.ne

theorem later {x : ℕ} (h : 5 ≤ x) : away (term x) := by
  rw [term]
  split
  next a =>
    have g := plus (reciprocal a.1 (by omega)) (reciprocal a.2 (by omega))
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_add,Nat.cast_one] at g
    exact g
  next => exact ⟨0,1,by decide,by simp⟩

theorem split_first {b : ℕ} (h : 5 ≤ b) : ∃ x, away x ∧ partialSum b = 1/3+x := by
  induction b, h using Nat.le_induction with
  | base =>
    refine ⟨1/5,⟨1,5,by decide,by simp⟩,?_⟩
    simp only [partialSum,show 5=0+1+1+1+1+1 from rfl,sum_range_succ,sum_range_zero]
    norm_num [term,weight,TwinsAt,Nat.prime_two,Nat.prime_three,show ¬Nat.Prime 0 by decide,
      show ¬Nat.Prime 1 by decide,show ¬Nat.Prime 4 by decide,show Nat.Prime 5 by decide]
  | succ n h ih =>
    obtain ⟨x,a,b⟩ := ih
    refine ⟨x+term n,plus a (later h),?_⟩
    rw [partialSum,sum_range_succ,← partialSum,b,add_assoc]

theorem obstruction {b : ℕ} (h : 5 ≤ b) (k D : ℕ) (ok : ¬3 ∣ D) :
    partialSum b ≠ (k:ℝ)/D := by
  obtain ⟨_,⟨a,v,hv,rfl⟩,eq⟩ := split_first h
  have v0 : v ≠ 0 := by rintro rfl; exact hv (dvd_zero 3)
  have D0 : D ≠ 0 := by rintro rfl; exact ok (dvd_zero 3)
  intro e
  rw [e] at eq
  have t : v*D+3*(a*D) = 3*(k*v) := by
    have s : (v:ℝ)*D+3*(a*D) = 3*(k*v) := by
      field_simp at eq
      linarith only [eq]
    exact_mod_cast s
  have div : 3 ∣ v * D := by
    have r : 3 ∣ v*D+3*(a*D) := by rw [t]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr r
  exact (Nat.prime_three.dvd_mul.mp div).elim hv ok

theorem no_decimal {b : ℕ} (h : 5 ≤ b) (k j : ℕ) :
    partialSum b ≠ (k:ℝ)/10^j := by
  have a := obstruction h k (10^j) (fun e =>
    (show ¬ (3:ℕ) ∣ 10 by decide) (Nat.prime_three.dvd_of_dvd_pow e))
  push_cast at a
  exact a

theorem left_impossible : partialSum (10^19) ≠ left19 := by
  have q := no_decimal (by decide : 5 ≤ (10:ℕ)^19) 1841801697048966723398140312167 30
  simpa only [left19,Nat.cast_ofNat] using q

theorem positive_width : partialSum (10^19) ∉ Set.Icc left19 left19 := by
  simpa using left_impossible

#print axioms no_decimal
#print axioms positive_width
