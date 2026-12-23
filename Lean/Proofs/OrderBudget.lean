module
public import DivisorBudget

@[expose] public section


/-! Adapt the multiplicative-order split in the classical study of
pseudoprimes (Erdős 1956). No prime number theorem, density assumption
or conditional theorem on orders is required. -/
namespace SingleBase
open ShiftTransfer ShiftTest.Facts Finset
noncomputable section

def ord (p : ℕ) := orderOf (2 : ZMod p)
def short (H : ℕ) := (Icc 1 H).biUnion factorsAt
def firstPower (H p : ℕ) := p^Nat.clog p (H^3)
def shortSet (N H : ℕ) := (short H).biUnion fun p => multiples N (firstPower H p)
def stepSet (N H p : ℕ) :=
  (Icc 1 (N/p/H)).image fun i => (ord p*i+1)*p
def longSet (N H j : ℕ) := (Icc 1 (2^j)).biUnion (stepSet N H)

theorem short_cost (N H : ℕ) : H*(shortSet N H).card ≤ N := by
  apply union_cost (B:=H^2) (f:=firstPower H)
  · apply (card_biUnion_le_card_mul _ _ H (fun i h => (factor_budget i).trans
      (mem_Icc.mp h).2)).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel,sq]
  intro p hp
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
  have hp := (Nat.mem_primeFactors.mp h).1
  rw [← pow_succ']
  exact Nat.le_pow_clog hp.one_lt _

theorem long_cost (N H j : ℕ) : H*(longSet N H j).card ≤ (j+1)*N := by
  unfold longSet
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans _ (block N j)
  refine sum_le_sum fun p _ => ?_
  apply (Nat.mul_le_mul_left _ (card_image_le (f:=fun i => (ord p*i+1)*p))).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.mul_div_le _ _

theorem large_power {j N n p H : ℕ} (size : N ≤ 2^j) (pos : 0 < H)
    (low : 3 < n) (high : n ≤ N) (test : baseTwo n) (bad : ¬ n.Prime)
    (hp : p ∈ n.primeFactors) (big : H^3 ≤ p^n.factorization p) :
    n ∈ shortSet N H ∪ longSet N H j := by
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  have top := Nat.le_of_dvd (show 0 < n by omega) dv
  obtain ⟨q,eq⟩ := dv
  rw [mul_comm] at eq
  have qpos : 1 < q := by
    have := Nat.pos_of_mul_pos_right (show 0 < q*p by omega)
    have h : q ≠ 1 := by
      intro e
      rw [e,one_mul] at eq
      exact bad (eq.symm ▸ pr)
    omega
  have order : ord p ∣ q-1 :=
    orderOf_dvd_of_pow_eq_one (lower_mod_factor (a:=2) qpos pr (eq ▸ test))
  have op := Nat.pos_of_dvd_of_pos order (show 0 < q-1 by omega)
  rcases le_total (ord p) H with e|e
  · apply mem_union_left
    have hit : firstPower H p ∣ n :=
      (pow_dvd_pow p (Nat.clog_le_of_le_pow big)).trans (Nat.ordProj_dvd n p)
    refine mem_biUnion.mpr ⟨p,?_,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,high⟩,hit⟩⟩
    refine mem_biUnion.mpr ⟨ord p,mem_Icc.mpr ⟨op,e⟩,?_⟩
    have one : (1:ℕ) ≡ 2^ord p [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      push_cast
      exact (pow_orderOf_eq_one _).symm
    have gt : 1 < 2^ord p := one_lt_pow₀ (by decide) op.ne'
    exact Nat.mem_primeFactors.mpr ⟨pr,(Nat.modEq_iff_dvd' gt.le).mp one,by omega⟩
  apply mem_union_right
  refine mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨pr.pos,top.trans (high.trans size)⟩,?_⟩
  have last : q ≤ N/p := (Nat.le_div_iff_mul_le pr.pos).mpr (eq.symm.le.trans high)
  have sub : N/p/ord p ≤ N/p/H := Nat.div_le_div_left e pos
  refine mem_image.mpr ⟨(q-1)/ord p,mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd (by omega) order) op,?_⟩,?_⟩
  · exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans last)).trans sub
  rw [Nat.mul_div_cancel' order,Nat.sub_add_cancel (by omega : 1 ≤ q),← eq]

#print axioms large_power
end
end SingleBase
