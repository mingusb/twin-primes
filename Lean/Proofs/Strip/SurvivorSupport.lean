module
public import Strip.SurvivorRosser

@[expose] public section


/-! The Rosser terms have distinct odd squarefree moduli below the
5/8 ceiling. Each local mean is a product of reciprocal prime totients. -/
namespace Strip.Survivor
open Finset Real Filter Classical
noncomputable section

variable {X : ℕ} {D : Finset ℕ → ℝ} {s : Finset ℕ}

theorem arithmetic (h : ∀ q ∈ s, Nat.Prime q) :
    Squarefree (modulus s) ∧ (modulus s).totient = ∏ q ∈ s, (q-1) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q s hq ih =>
    have pr := h q (mem_insert_self _ _)
    have sub : ∀ p ∈ s, Nat.Prime p := fun p hp => h _ (mem_insert_of_mem hp)
    have cp : q.Coprime (modulus s) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro e
      have nz : 0 < modulus s := prod_pos (fun p hp => (sub p hp).pos)
      have mem := Nat.mem_primeFactors.mpr ⟨pr,e,nz.ne'⟩
      unfold modulus at mem
      rw [Nat.primeFactors_prod sub] at mem
      exact hq mem
    obtain ⟨sf,eq⟩ := ih sub
    have d : modulus (insert q s) = q * modulus s := prod_insert hq
    rw [d,Nat.squarefree_mul cp,Nat.totient_mul cp,Nat.totient_prime pr,eq,prod_insert hq]
    exact ⟨⟨pr.prime.squarefree,sf⟩,rfl⟩

theorem bound (m : s ∈ sets X D) : modulus s ^ 8 ≤ (2*X+2)^5 := by
  have y : 0 < 2*X+2 := by omega
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp only [modulus,prod_empty,one_pow]
    exact Nat.one_le_pow _ _ y
  let r := s.min' ne
  have mem : r ∈ s := min'_mem s ne
  have least : ∀ q ∈ s, r ≤ q := fun q hq => min'_le _ _ hq
  by_cases e : Even s.card
  · have test := (mem_filter.mp m).2 r mem
    rw [whole least] at test
    refine le_trans (Nat.pow_le_pow_left ?_ 8) (test e).1
    exact Nat.le_mul_of_pos_right _ (pow_pos (prime m mem).pos _)
  rcases (s.erase r).eq_empty_or_nonempty with empty | more
  · have eq : s = {r} := by rw [←insert_erase mem,empty]; rfl
    have a := (mem_filter.mp (part m mem)).2.2
    have b := (prime m mem).pos
    have d : modulus s = r := by rw [eq,modulus,prod_singleton]
    rw [d]
    exact (Nat.pow_le_pow_right b (by decide : 8 ≤ 11)).trans
      (a.trans (Nat.pow_le_pow_right y (by decide)))
  let q := (s.erase r).min' more
  have mq : q ∈ s.erase r := min'_mem _ _
  have test := (mem_filter.mp (erase_valid m least)).2 q mq
  rw [whole (show ∀ p ∈ s.erase r, q ≤ p from fun p hp => min'_le _ _ hp)] at test
  have ev : Even (s.erase r).card := by
    rwa [← not_not (a:=Even _),← Nat.even_add_one,card_erase_add_one mem]
  apply le_trans (Nat.pow_le_pow_left _ 8) (test ev).1
  have eq : modulus (s.erase r) * r = modulus s := prod_erase_mul _ (fun i => i) mem
  rw [←eq]
  exact Nat.mul_le_mul_left _ ((least q (mem_erase.mp mq).2).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))

theorem below (m : s ∈ sets X D) (h : 8 ≤ X) : modulus s ≤ X := by
  apply (Nat.pow_le_pow_iff_left (by decide : (8:ℕ) ≠ 0)).mp
  calc
    _ ≤ (2*X+2)^5 := bound m
    _ ≤ (3*X)^5 := Nat.pow_le_pow_left (by omega) _
    _ = 3^5 * X^5 := mul_pow _ _ _
    _ ≤ X^3 * X^5 := Nat.mul_le_mul_right _
      ((show 3^5 ≤ (8:ℕ)^3 by decide).trans (Nat.pow_le_pow_left h _))
    _ = X^8 := (pow_add X 3 5).symm

theorem unique (X : ℕ) (D : Finset ℕ → ℝ) :
    Set.InjOn modulus ↑(sets X D) := by
  intro s m t n e
  exact (factors m).symm.trans ((congrArg Nat.primeFactors e).trans (factors n))

theorem product (m : s ∈ sets X D) :
    mean X (modulus s) = (∏ q ∈ s, ((q:ℝ)-1)⁻¹) * (primes X).card := by
  have t := (arithmetic (s:=s) (fun _ h => prime m h)).2
  rw [mean,t,Nat.cast_prod,prod_inv_distrib]
  congr 2
  apply prod_congr rfl
  intro q hq
  rw [Nat.cast_sub (prime m hq).one_le,Nat.cast_one]

#print axioms bound
#print axioms product
end
end Strip.Survivor
