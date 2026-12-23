module
public import GapGuardSite
public import EulerMass

@[expose] public section


/-! A uniform bound for the wall needs only the harmonic series.
No prime number theorem and no new distribution conjecture are used. -/
namespace PrimeWindows.Gap.Guard
open Finset Real
noncomputable section

def left (P : Finset ℕ) := ∏ p ∈ P, (1 - 1/(p:ℝ))
def sectionPrimes (D Z : ℕ) := Z.primesLE \ D.primesLE

theorem harmonic (N : ℕ) :
    Real.log ((N:ℝ)+1) ≤ ∑ n ∈ Ioc 0 N, (n:ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le N),sum_insert (by simp)]
    have p : 0 < (N:ℝ)+1 := by positivity
    have t := Real.log_le_sub_one_of_pos (show 0 < ((N:ℝ)+1+1)/(N+1) by positivity)
    rw [Real.log_div (by positivity) p.ne'] at t
    have e : ((N:ℝ)+1+1)/(N+1) - 1 = ((N:ℝ)+1)⁻¹ := by field_simp; ring
    rw [Nat.cast_succ, Nat.cast_add,Nat.cast_one]
    linarith only [t,e,ih]

theorem tone {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p) : 0 < left P := by
  apply prod_pos
  intro p hp
  have t : (1:ℝ) < p := by exact_mod_cast (pr p hp).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p:ℝ))).mpr t)

theorem wall_eq (P : Finset ℕ) : wall P = left P ^ 35 := by
  rw [wall,left,prod_pow]

theorem full_euler (Z : ℕ) (hz : 0 < Z) : left Z.primesLE * Real.log Z ≤ 1 := by
  let P := Z.primesLE
  let T : Finset ℕ := Ioc 0 Z
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
  have pr (p : ℕ) (m : p ∈ P) := (Nat.mem_primesLE.mp m).2
  have small {p : ℕ} (h : Nat.Prime p) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have ser := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) small P).2
  have sub {n : ℕ} (m : n ∈ T) : n ∈ Nat.factoredNumbers P :=
    Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨(mem_Ioc.mp m).1.ne',
      fun p _ hp hd => Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (mem_Ioc.mp m).1 hd).trans (mem_Ioc.mp m).2,hp⟩⟩
  let g : {n // n ∈ T} → Nat.factoredNumbers P := fun n => ⟨n.val,sub n.property⟩
  have inj : Function.Injective g := fun a b h => Subtype.ext
    (congrArg (fun x : Nat.factoredNumbers P => x.val) h)
  have nn (n : ℕ) : 0 ≤ f n := by change 0 ≤ (n:ℝ)⁻¹; positivity
  have b := ser.summable.sum_le_tsum (T.attach.image g) (fun i _ => nn i.val)
  rw [ser.tsum_eq, sum_image inj.injOn,filter_true_of_mem pr] at b
  have k := harmonic Z
  rw [←sum_attach T (fun n => (n:ℝ)⁻¹)] at k
  have t := (Real.log_le_log (show 0 < (Z:ℝ) by exact_mod_cast hz)
    (show (Z:ℝ) ≤ (Z:ℝ)+1 by linarith)).trans (k.trans b)
  rw [prod_inv_distrib] at t
  have u : Real.log Z ≤ (left P)⁻¹ := by simp only [left,one_div]; exact t
  exact (mul_le_mul_of_nonneg_left u (tone pr).le).trans_eq (mul_inv_cancel₀ (tone pr).ne')

theorem log_cost {D Z : ℕ} (z : 1 < Z) (le : D ≤ Z) :
    wall (sectionPrimes D Z) * Real.log Z ^ 35 ≤ (left D.primesLE)⁻¹ ^ 35 := by
  have pr (p : ℕ) (m : p ∈ D.primesLE) := (Nat.mem_primesLE.mp m).2
  have sub : D.primesLE ⊆ Z.primesLE := fun _ m =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp m).1.trans le,(Nat.mem_primesLE.mp m).2⟩
  have eq : left (sectionPrimes D Z) * left D.primesLE = left Z.primesLE :=
    prod_sdiff sub
  have h : left (sectionPrimes D Z) * Real.log Z ≤ (left D.primesLE)⁻¹ := by
    rw [←one_div,le_div_iff₀ (tone pr),mul_right_comm,eq]
    exact full_euler Z (by omega)
  rw [wall_eq,←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (tone (P:=sectionPrimes D Z)
    (fun p m => (Nat.mem_primesLE.mp (mem_sdiff.mp m).1).2)).le
      (Real.log_pos (by exact_mod_cast z : (1:ℝ)<Z)).le) h 35

#print axioms log_cost
end
end PrimeWindows.Gap.Guard
