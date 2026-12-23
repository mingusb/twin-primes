import SiftTotal

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

theorem singleton (X : ℕ) : Pool.pool 0 X = {1} := by
  ext Q
  constructor
  · intro h
    obtain ⟨v,_,e⟩ := mem_image.mp h
    simpa [Moving.joint] using congrArg id e.symm
  intro h
  have a : Q=1 := mem_singleton.mp h
  subst Q
  exact mem_image.mpr ⟨fun _ => 1,
    Fintype.mem_piFinset.mpr (fun i => Fin.elim0 i),by simp [Moving.joint]⟩

def rough (X p : ℕ) := (modulus (base X)).Coprime (p+2)

theorem at_base {X p : ℕ} : p ∈ group 0 X ↔ p ∈ primes X ∧ rough X p := by
  simp [group,singleton,Chen.rows,rough]

theorem small_edge {X p : ℕ} (m : p ∈ primes X) : edge X H < (p+2:ℕ) := by
  have b := (mem_Ioc.mp (mem_filter.mp m).1).1
  have c : Y X < (p+2)^2 := by unfold Y;nlinarith
  rw [edge]
  refine (Real.rpow_le_rpow_of_exponent_le (yp X).le (by norm_num [H] : H ≤ 1/2)).trans_lt ?_
  rw [←Real.sqrt_eq_rpow,Real.sqrt_lt' (by positivity)]
  exact_mod_cast c

theorem prime_clear {X p : ℕ} (m : p ∈ Soft.twins X) : rough X p ∧ ¬hit X p := by
  obtain ⟨a,b⟩ := mem_filter.mp m
  have t := small_edge a
  constructor
  · rw [rough,modulus,Nat.coprime_prod_left_iff]
    intro q h
    obtain ⟨_,w,r⟩ := (Barrier.head_iff (ep X 0.1).le).mp h
    have k : (q:ℝ) < (p+2:ℕ) := (w.trans (Real.rpow_le_rpow_of_exponent_le
      (yp X).le (by norm_num [H] : (0.1:ℝ) ≤ H))).trans_lt t
    exact (Nat.coprime_primes r b).mpr (Nat.cast_lt.mp k).ne
  rintro ⟨q,r,d⟩
  obtain ⟨y,_,w⟩ := band_mem.mp r
  have u : (q:ℝ) ≤ edge X H := (Triple.log_le y.pos).mp w
  exact (Nat.cast_lt.mp (u.trans_lt t)).ne ((Nat.prime_dvd_prime_iff_eq y b).mp d)

theorem twin_mark {X p : ℕ} (h : p ∈ Soft.twins X) : p ∈ marked 0 X ∧ weight X p = 1 := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  have v := prime_clear h
  refine ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨a,?_⟩,at_base.mpr ⟨a,v.1⟩⟩,if_neg v.2⟩
  rw [cardFactors_apply_prime b]
  omega

#print axioms singleton
#print axioms at_base
#print axioms small_edge
#print axioms prime_clear
#print axioms twin_mark
end
end GapTwo.Sift
