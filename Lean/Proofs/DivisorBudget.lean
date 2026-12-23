module
public import ShiftTransfer

@[expose] public section


/-! Elementary charges for an order sieve. An integer with many
divisors is paid for by the divisor sum. The proof uses only integer
harmonic blocks and double counting, with no asymptotic estimates. -/
namespace SingleBase
open Finset
noncomputable section

theorem block (N j : ℕ) :
    (∑ d ∈ Icc 1 (2^j), N/d) ≤ (j+1)*N := by
  induction j with
  | zero => simp
  | succ j ih =>
    have inc : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have pos := Nat.two_pow_pos j
    have split : Icc 1 (2^(j+1)) = Icc 1 (2^j) ∪ Ioc (2^j) (2^(j+1)) := by
      ext x
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    have dis : Disjoint (Icc 1 (2^j)) (Ioc (2^j) (2^(j+1))) := by
      simp only [disjoint_left,mem_Icc,mem_Ioc]
      omega
    have cost : (∑ d ∈ Ioc (2^j) (2^(j+1)), N/d) ≤ N := by
      apply (sum_le_card_nsmul _ _ (N/2^j) (fun d h =>
        Nat.div_le_div_left (mem_Ioc.mp h).1.le pos)).trans
      rw [Nat.card_Ioc,smul_eq_mul, pow_succ, show 2^j*2-2^j=2^j by omega]
      exact Nat.mul_div_le _ _
    rw [split,sum_union dis,add_mul (j+1) 1,one_mul]
    exact Nat.add_le_add ih cost

def multiples (N d : ℕ) := (Icc 1 N).filter fun n => d ∣ n

theorem cost (N d : ℕ) : (multiples N d).card ≤ N/d := by
  have sub : multiples N d ⊆ (Icc 1 (N/d)).image (d * ·) := by
    intro n hn
    obtain ⟨w,a,rfl⟩ := mem_filter.mp hn
    obtain ⟨l,r⟩ := mem_Icc.mp w
    have dp := Nat.pos_of_mul_pos_right l
    exact mem_image.mpr ⟨a,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left l,
      (Nat.le_div_iff_mul_le dp).mpr ((mul_comm ..).le.trans r)⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rw [Nat.card_Icc,Nat.add_sub_cancel]))

theorem union_cost {N H B : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (card : S.card ≤ B) (large : ∀ p ∈ S, H*B ≤ f p) :
    H*(S.biUnion fun p => multiples N (f p)).card ≤ N := by
  by_cases z : H = 0
  · simp [z]
  have u : (S.biUnion fun p => multiples N (f p)).card ≤ S.card*(N/(H*B)) := by
    apply card_biUnion_le_card_mul
    intro p hp
    have hb := (card_pos.mpr ⟨_,hp⟩).trans_le card
    exact (cost ..).trans (Nat.div_le_div_left (large _ hp) (Nat.mul_pos (Nat.pos_of_ne_zero z) hb))
  apply (Nat.mul_le_mul_left H (u.trans (Nat.mul_le_mul_right _ card))).trans
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

theorem rich {n : ℕ} (pos : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn fun s : Finset ℕ => ∏ p ∈ s, p
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd n),pos.ne'⟩
  intro s hs t ht eq
  have back (a : Finset ℕ) (ha : a ∈ n.primeFactors.powerset) :
      (∏ p ∈ a, p).primeFactors = a :=
    Nat.primeFactors_prod fun _ i => (Nat.mem_primeFactors.mp (mem_powerset.mp ha i)).1
  exact (back s hs).symm.trans ((congrArg Nat.primeFactors eq).trans (back t ht))

def crowded (N H : ℕ) := (Icc 1 N).filter fun n => H ≤ n.divisors.card

theorem crowded_cost {N H j : ℕ} (size : N ≤ 2^j) :
    H*(crowded N H).card ≤ (j+1)*N := by
  have cards (n : ℕ) (hn : n ∈ Icc 1 N) :
      n.divisors = (Icc 1 (2^j)).filter fun d => d ∣ n := by
    obtain ⟨l,r⟩ := mem_Icc.mp hn
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun t => ⟨⟨Nat.pos_of_dvd_of_pos t.1 l,(Nat.le_of_dvd l t.1).trans
      (r.trans size)⟩,t.1⟩,fun h => ⟨h.2,by omega⟩⟩
  calc
    _ = ∑ _n ∈ crowded N H, H := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ n ∈ Icc 1 N, n.divisors.card := by
      apply (sum_le_sum (s:=crowded N H) (g:=fun n : ℕ => n.divisors.card)
        (fun _ h => (mem_filter.mp h).2)).trans
      exact sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ d ∈ Icc 1 (2^j), (multiples N d).card := by
      rw [sum_congr rfl (fun n hn => congrArg card (cards n hn))]
      simp only [multiples,card_filter]
      rw [sum_comm]
    _ ≤ _ := (sum_le_sum (fun d _ => cost N d)).trans (block N j)

#print axioms crowded_cost
end
end SingleBase
