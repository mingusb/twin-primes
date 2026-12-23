module
public import RootEuler

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! A finite telescoping majorant for disagreements at a prime. -/
def star (p : ℕ) : ℝ := 1+1/((p:ℝ)^2-1)
def eu (p : ℕ) : ℝ := 1+1/((p:ℝ)-1)

theorem less {α : Type} {P : Finset α} {f g : α → ℝ}
    (a : ∀ p ∈ P, 0 ≤ f p) (b : ∀ p ∈ P, f p ≤ g p) :
    (∏ p ∈ P, f p) ≤ ∏ p ∈ P, g p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have u := fun j (h : j ∈ P) => a j (mem_insert_of_mem h)
    have v := fun j (h : j ∈ P) => b j (mem_insert_of_mem h)
    exact mul_le_mul (b i (mem_insert_self ..)) (ih u v) (prod_nonneg u)
      ((a i (mem_insert_self ..)).trans (b i (mem_insert_self ..)))

theorem prod1 {α : Type} {P : Finset α} {f : α → ℝ} (b : ∀ p ∈ P, 1 ≤ f p) :
    1 ≤ ∏ p ∈ P, f p := by
  simpa using less (f:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one) b

theorem subproduct {α : Type} [DecidableEq α] {P Q : Finset α} (f : α → ℝ)
    (h : P ⊆ Q) (a : ∀ p ∈ Q, 1 ≤ f p) : (∏ p ∈ P, f p) ≤ ∏ p ∈ Q, f p := by
  rw [← prod_sdiff h]
  exact le_mul_of_one_le_left (prod_nonneg fun p i => zero_le_one.trans (a p (h i)))
    (prod1 fun p i => a p (mem_sdiff.mp i).1)

theorem stars (p : ℕ) (h : 2 ≤ p) : 1 ≤ star p := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast h
  exact le_add_of_nonneg_right (one_div_nonneg.mpr (by nlinarith))

theorem tail {w n : ℕ} (h : 0 < w) (a : w ≤ n) :
    (∏ p ∈ Ioc w n, star p) = (1+1/(w:ℝ))*(n:ℝ)/(n+1) := by
  have wp : (0:ℝ) < w := by positivity
  induction n, a using Nat.le_induction with
  | base => rw [Ioc_eq_empty_of_le le_rfl,prod_empty]; field_simp
  | succ n k ih =>
    have v : Ioc w (n+1) = insert (n+1) (Ioc w n) := by
      ext p
      simp only [mem_Ioc,mem_insert]; omega
    have np : (0:ℝ) < n := by exact_mod_cast (h.trans_le k)
    rw [v,prod_insert (by simp),ih,star,Nat.cast_add,Nat.cast_one]
    have m : (0:ℝ) < ((n:ℝ)+1)^2-1 := by nlinarith
    field_simp
    ring

def rough (w x : ℕ) := x.primesLE \ w.primesLE

theorem ends_rough {p w x : ℕ} (h : p ∈ rough w x) :
    w < p ∧ p ≤ x ∧ Nat.Prime p := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  have k := Nat.mem_primesLE.mp a
  exact ⟨lt_of_not_ge (fun z => b (Nat.mem_primesLE.mpr ⟨z,k.2⟩)),k⟩

theorem sparse {w x : ℕ} (u : 0 < w) (v : w ≤ x) :
    (∏ p ∈ rough w x, star p) ≤ 1+1/(w:ℝ) := by
  have r : rough w x ⊆ Ioc w x := fun _ h =>
    mem_Ioc.mpr ⟨(ends_rough h).1,(ends_rough h).2.1⟩
  refine (subproduct star r (fun p i => stars p (by have := (mem_Ioc.mp i).1; omega))).trans ?_
  rw [tail u v,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem elementary_eu {x : ℕ} (hx : 1 < x) :
    (∏ p ∈ x.primesLE, eu p) ≤ 4+16*Real.log x := by
  have h : rough 1 x = x.primesLE := by
    ext p
    exact ⟨fun h => (mem_sdiff.mp h).1,fun v => mem_sdiff.mpr
      ⟨v,fun z => ((Nat.mem_primesLE.mp v).2.one_lt.not_ge (Nat.mem_primesLE.mp z).1)⟩⟩
  have z := sparse (w:=1) (by decide) hx.le
  rw [h] at z
  norm_num at z
  have l : (∏ p ∈ x.primesLE, eu p) =
      (∏ p ∈ x.primesLE, (1+(1:ℝ)/p))*(∏ p ∈ x.primesLE, star p) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have a : 0 < (p:ℝ)^2-1 := by nlinarith
    have b : 0 < (p:ℝ)-1 := by linarith
    have c : (0:ℝ) < p := by linarith
    unfold eu star
    field_simp; ring
  rw [l]
  exact (mul_le_mul (elementary hx) z
    (prod_nonneg fun p i => zero_le_one.trans (stars p (Nat.mem_primesLE.mp i).2.two_le))
    ((prod_nonneg fun _ _ => by positivity).trans (elementary hx))).trans_eq (by ring)
#print axioms elementary_eu

end
end PrimeWindows.Gap.RootBasis
