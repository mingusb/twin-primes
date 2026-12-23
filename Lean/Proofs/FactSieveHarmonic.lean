module
public import FactSieveSquare

@[expose] public section


/-! Compare the sieve mass with a square of harmonic sums. Dividing one
coordinate by a prime removes that prime from the support or leaves it
in place. One bit records which coordinate was divided. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

abbrev Pair := ℕ × ℕ
def box (U : ℕ) := Icc 1 U ×ˢ Icc 1 U
def supp (v : Pair) := (v.1*v.2).primeFactors
def block (U : ℕ) (S : Finset ℕ) := (box U).filter (fun v => supp v = S)
def worth (v : Pair) : ℝ := 1 / ((v.1:ℝ)*v.2)
def total (U : ℕ) (S : Finset ℕ) := ∑ v ∈ block U S, worth v

def peel (p : ℕ) (v : Pair) : Bool × Pair :=
  if p ∣ v.1 then (true,v.1/p,v.2) else (false,v.2/p,v.1)
def restore (p : ℕ) (v : Bool × Pair) : Pair :=
  if v.1 then (p*v.2.1,v.2.2) else (v.2.2,p*v.2.1)

lemma peel_inverse {v : Pair} {p : ℕ} (hp : p ∈ supp v) :
    restore p (peel p v) = v := by
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases h : p ∣ v.1
  · simp [peel,restore,h,Nat.mul_div_cancel' h]
  simp [peel,restore,h,Nat.mul_div_cancel' ((pr.dvd_mul.mp d).resolve_left h)]

lemma peeled_box {U p : ℕ} {v : Bool × Pair} (a : restore p v ∈ box U) :
    v.2 ∈ box U := by
  rcases v with ⟨b,x,y⟩
  have fact (e : 1 ≤ p*x ∧ p*x ≤ U) : 1 ≤ x ∧ x ≤ U := by
    have hp := Nat.pos_of_mul_pos_right e.1
    exact ⟨Nat.pos_of_mul_pos_left e.1,(Nat.le_mul_of_pos_left x hp).trans e.2⟩
  cases b <;> simp only [restore,Bool.false_eq_true,↓reduceIte,box,mem_product,mem_Icc] at *
  · exact ⟨fact a.2,a.1⟩
  · exact ⟨fact a.1,a.2⟩

lemma restored_product (p : ℕ) (v : Bool × Pair) :
    (restore p v).1 * (restore p v).2 = p * (v.2.1*v.2.2) := by
  rcases v with ⟨b,x,y⟩
  cases b <;> simp [restore] <;> ring

lemma peeled_supp {p U : ℕ} {v : Bool × Pair} (pr : p.Prime)
    (a : restore p v ∈ box U) :
    supp (restore p v) = insert p (supp v.2) := by
  have pos := mem_product.mp (peeled_box a)
  have h := Nat.mul_pos (mem_Icc.mp pos.1).1 (mem_Icc.mp pos.2).1
  rw [supp,restored_product,Nat.primeFactors_mul pr.ne_zero h.ne',pr.primeFactors,
    singleton_union]
  rfl

lemma worth_peel {p : ℕ} (pr : p.Prime) (v : Bool × Pair) :
    p * worth (restore p v) = worth v.2 := by
  have h : (p:ℝ) ≠ 0 := by exact_mod_cast pr.ne_zero
  unfold worth
  rw [← Nat.cast_mul,restored_product,Nat.cast_mul,Nat.cast_mul]
  rw [← mul_div_assoc,mul_div_mul_left _ _ h]

lemma total_step {p U : ℕ} {S : Finset ℕ} (pr : p.Prime) (hp : p ∈ S) :
    p * total U S ≤ 2 * (total U S + total U (S.erase p)) := by
  let B := block U S
  let V := block U S ∪ block U (S.erase p)
  have prime_mem (v : Pair) (hv : v ∈ B) : p ∈ supp v :=
    (mem_filter.mp hv).2.symm ▸ hp
  have inv (v : Pair) (hv : v ∈ B) := peel_inverse (prime_mem v hv)
  have inj : Set.InjOn (peel p) ↑B := by
    intro u hu v hv e
    exact (inv u hu).symm.trans ((congrArg (restore p) e).trans (inv v hv))
  have sub : B.image (peel p) ⊆ (univ : Finset Bool) ×ˢ V := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have hv' : restore p (peel p v) ∈ box U := (inv v hv).symm ▸ (mem_filter.mp hv).1
    have e := peeled_supp pr hv'
    rw [inv v hv,(mem_filter.mp hv).2] at e
    have box' := peeled_box hv'
    refine mem_product.mpr ⟨mem_univ _,?_⟩
    by_cases t : p ∈ supp (peel p v).2
    · rw [insert_eq_self.mpr t] at e
      exact mem_union_left _ (mem_filter.mpr ⟨box',e.symm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨box',by rw [e,erase_insert t]⟩)
  have dis : Disjoint (block U S) (block U (S.erase p)) := by
    refine disjoint_left.mpr (fun v hv hw => ?_)
    have e := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    exact notMem_erase p S (e ▸ hp)
  calc
    _ = ∑ v ∈ B.image (peel p), worth v.2 := by
      rw [sum_image inj,total,mul_sum]
      apply sum_congr rfl
      intro v hv
      have e := worth_peel pr (peel p v)
      rwa [inv v hv] at e
    _ ≤ ∑ v ∈ (univ : Finset Bool) ×ˢ V, worth v.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold worth; positivity)
    _ = _ := by
      rw [sum_product,Fintype.sum_bool,two_mul]
      simp only [V,sum_union dis,total]

theorem block_upper {U q : ℕ} {S : Finset ℕ} (a : admissible q S) :
    total U S ≤ density S := by
  induction S using Finset.induction_on with
  | empty =>
    have sub : block U ∅ ⊆ {(1,1)} := by
      intro v hv
      obtain ⟨b,s⟩ := mem_filter.mp hv
      obtain ⟨i,j⟩ := mem_product.mp b
      have t := Nat.mul_pos (mem_Icc.mp i).1 (mem_Icc.mp j).1
      have e := (Nat.primeFactors_eq_empty.mp s).resolve_left t.ne'
      exact mem_singleton.mpr (Prod.ext (Nat.eq_one_of_mul_eq_one_right e)
        (Nat.eq_one_of_mul_eq_one_left e))
    have h := sum_le_sum_of_subset_of_nonneg (f:=worth) sub
      (fun _ _ _ => by unfold worth; positivity)
    simpa [total,density,worth] using h
  | @insert l S hl ih =>
    have v := a l (mem_insert_self ..)
    have e := total_step (U:=U) v.1 (mem_insert_self l S)
    rw [erase_insert hl] at e
    have t := ih (fun p hp => a p (mem_insert_of_mem hp))
    have lt : (2:ℝ) < l := by exact_mod_cast v.2.1
    rw [density,prod_insert hl,h,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    unfold density at t
    linarith

#print axioms block_upper
end
end ShiftTest.Facts.Sieve
