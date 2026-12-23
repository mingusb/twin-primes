module
public import FactSieveLocal
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-! Complete periods of different squarefree supports are orthogonal by CRT. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def localSum (l : ℕ) (f : ZMod l → ℝ) := ∑ i ∈ range l, f (i:ZMod l)

lemma bij_cast (l : ℕ) [NeZero l] :
    Function.Bijective (fun i : Fin l => (i.val : ZMod l)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun i j t => Fin.ext ?_, by rw [Fintype.card_fin,ZMod.card]⟩
  have e := congrArg ZMod.val t
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using e

lemma to_field (l : ℕ) [NeZero l] (f : ZMod l → ℝ) :
    localSum l f = ∑ x : ZMod l, f x := by
  rw [localSum,← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_bijective _ (bij_cast l) _ f (fun _ => rfl)

theorem residue_sum {q : ℕ} {S : Finset ℕ} (a : admissible q S)
    (g : (l : ℕ) → ZMod l → ℝ) :
    (∑ n ∈ range (modulus S), ∏ l ∈ S, g l (↑(q*n))) = ∏ l ∈ S, localSum l (g l) := by
  let m : S → ℕ := fun p => p.val
  let : ∀ p : S, NeZero (m p) := fun p => ⟨(a p p.property).1.ne_zero⟩
  have cop : Pairwise (Function.onFun Nat.Coprime m) := by
    intro i j hij
    exact (Nat.coprime_primes (a i i.property).1 (a j j.property).1).mpr
      (fun e => hij (Subtype.ext e))
  have hm : modulus S = ∏ i : S, m i := (prod_coe_sort S (fun x => x)).symm
  have hc : q.Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => (a p hp).2.2)
  have hp := modulus_pos a
  rw [hm] at hc hp ⊢
  let D := ∏ i : S, m i
  let : NeZero D := ⟨hp.ne'⟩
  let e : Fin D ≃ (∀ i : S, ZMod (m i)) :=
    ((Equiv.ofBijective _ (bij_cast D)).trans
      (Units.mulLeft (ZMod.unitOfCoprime q hc))).trans (ZMod.prodEquivPi m cop).toEquiv
  have right : (∏ l ∈ S, localSum l (g l)) =
      ∏ l : S, ∑ x : ZMod (m l), g (m l) x := by
    rw [← prod_coe_sort S (fun i => localSum i (g i))]
    exact prod_congr rfl (fun i _ => to_field (m i) (g (m i)))
  rw [right,Fintype.prod_sum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv e
  intro i
  rw [← prod_coe_sort S (fun l => g l (↑(q*i.val)))]
  apply prod_congr rfl
  intro j _
  have y : e i j = ↑(q*i.val) := by
    change (ZMod.prodEquivPi m cop (↑(ZMod.unitOfCoprime q hc) * ↑i.val)) j = _
    rw [ZMod.coe_unitOfCoprime,← Nat.cast_mul,map_natCast,Pi.natCast_apply]
  exact congrArg (g (m j)) y.symm


def pairFn (S T : Finset ℕ) (l : ℕ) (x : ZMod l) : ℝ :=
  (if l ∈ S then weight l x else 1) * (if l ∈ T then weight l x else 1)

lemma pair_at (q r : ℕ) (S T : Finset ℕ) :
    term q S r * term q T r = ∏ l ∈ S ∪ T, pairFn S T l (↑(q*r)) := by
  have s : (S ∪ T).filter (· ∈ S) = S := by ext; simp
  have t : (S ∪ T).filter (· ∈ T) = T := by ext; simp
  unfold pairFn
  rw [prod_mul_distrib,← prod_filter,← prod_filter,s,t]
  rfl

lemma admissible_union {q : ℕ} {S T : Finset ℕ} (a : admissible q S) (b : admissible q T) :
    admissible q (S ∪ T) := fun p hp => (mem_union.mp hp).elim (a p) (b p)

def diagonal (S T : Finset ℕ) := if S = T then density S else 0

theorem orthogonal {q : ℕ} {S T : Finset ℕ} (a : admissible q S) (b : admissible q T) :
    (∑ n ∈ range (modulus (S ∪ T)), term q S n * term q T n) =
      (modulus (S ∪ T):ℝ) * diagonal S T := by
  have c := admissible_union a b
  simp only [pair_at]
  rw [residue_sum c (pairFn S T),diagonal]
  by_cases eq : S=T
  · subst T
    rw [ite_eq_left rfl,union_idempotent,modulus,density,Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro l hl
    let : NeZero l := ⟨(a l hl).1.ne_zero⟩
    rw [to_field]
    simpa only [pairFn,ite_eq_left hl] using mean_product (a l hl).2.1
  rw [ite_eq_right eq,mul_zero]
  obtain ⟨l,hl⟩ := not_forall.mp (mt Finset.ext eq)
  have hm : l ∈ S ∪ T := mem_union.mpr (by tauto)
  let : NeZero l := ⟨(c l hm).1.ne_zero⟩
  apply prod_eq_zero hm
  rw [to_field]
  by_cases u : l ∈ S
  · have v : l ∉ T := by tauto
    simpa only [pairFn,ite_eq_left u,ite_eq_right v,mul_one] using mean_zero (c l hm).2.1
  have v : l ∈ T := by tauto
  simpa only [pairFn,ite_eq_right u,ite_eq_left v,one_mul] using mean_zero (c l hm).2.1

lemma shift {q r P : ℕ} {S : Finset ℕ} (a : ∀ l ∈ S, l ∣ P) :
    term q S (P+r) = term q S r := by
  apply prod_congr rfl
  intro l hl
  have z : (P : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (a l hl)
  simp only [Nat.cast_mul,Nat.cast_add,z,zero_add]

#print axioms orthogonal

end
end ShiftTest.Facts.Sieve
