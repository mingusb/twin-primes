module
public import PrimeTickets

@[expose] public section


/-! Group a prime p > 2^a into shells of ratio eight. The order cutoff
doubles with each shell, so both parts of the order estimate form
geometric series. -/
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer ShiftTest ShiftTest.Facts
noncomputable section

def heavy (a d : ℕ) := (Pom.factors 2 d).filter (fun p => 2^a < p)

theorem heavy_count {a d : ℕ} (p : 0 < d) : a*(heavy a d).card ≤ d := by
  have gt : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) p.ne'
  have h : heavy a d ⊆ ((2:ℕ)^d-1).primeFactors := filter_subset .. 
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  calc
    _ = ∏ _ ∈ heavy a d, 2^a := (prod_const _).symm
    _ ≤ ∏ p ∈ heavy a d, p := prod_le_prod (fun _ hp => (mem_filter.mp hp).2.le)
    _ ≤ 2^d-1 := Nat.le_of_dvd (by omega)
      ((prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ 2^d := Nat.sub_le ..

def early (N a K : ℕ) :=
  ((Icc 1 K).biUnion (heavy a)).biUnion (multiples N)

theorem early_price {N a K : ℕ} (scale : K^3 ≤ 2*2^a) :
    a*K*(early N a K).card ≤ 2*N := by
  let S := (Icc 1 K).biUnion (heavy a)
  have c : a*S.card ≤ K*K := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_card_nsmul _ _ K (fun d h =>
      (heavy_count (mem_Icc.mp h).1).trans (mem_Icc.mp h).2)).trans_eq
    rw [smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have e : (early N a K).card ≤ S.card*(N/2^a) := by
    apply card_biUnion_le_card_mul
    intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    exact (cost ..).trans (Nat.div_le_div_left (mem_filter.mp h).2.le (Nat.two_pow_pos a))
  apply (Nat.mul_le_mul_left (a*K) e).trans
  calc
    _ = (a*S.card)*K*(N/2^a) := by ring
    _ ≤ K^3*(N/2^a) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right K c).trans_eq (by ring))
    _ ≤ _ := (Nat.mul_le_mul_right _ scale).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..))

theorem late_price (N a K : ℕ) :
    a*K*(large N K a (a+3)).card ≤ 6*N := by
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (price ..)).trans
  exact (several N (show a ≤ a+3 by omega)).trans_eq (by rw [Nat.add_sub_cancel_left];ring)

def shells (N : ℕ) : ℕ → ℕ → ℕ → Finset ℕ
  | _,_,0 => ∅
  | a,K,t+1 => (early N a K ∪ large N K a (a+3)) ∪ shells N (a+3) (2*K) t

theorem shells_price {N a K : ℕ} (scale : K^3 ≤ 2*2^a) (t : ℕ) :
    a*K*(shells N a K t).card ≤ 16*N := by
  induction t generalizing a K with
  | zero => simp [shells]
  | succ t ih =>
    have s : (2*K)^3 ≤ 2*2^(a+3) := by
      rw [pow_add]
      linarith only [scale]
    have b : a*K*(shells N (a+3) (2*K) t).card ≤ 8*N := by
      have r := ih s
      have m : 2*(a*K) ≤ (a+3)*(2*K) := by nlinarith
      have l := (Nat.mul_le_mul_right _ m).trans r
      rw [mul_assoc] at l
      omega
    rw [shells]
    apply (Nat.mul_le_mul_left _ ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))).trans
    rw [mul_add,mul_add]
    exact (Nat.add_le_add (Nat.add_le_add (early_price scale) (late_price ..)) b).trans_eq
      (by ring)

theorem catch_prime {N n p a K t : ℕ} (size : N ≤ 2^(a+3*t)) (cut : 0 < K)
    (low : 3 < n) (high : n ≤ N) (test : baseTwo n) (bad : ¬ n.Prime)
    (pr : p.Prime) (div : p ∣ n) (above : 2^a < p) :
    n ∈ shells N a K t := by
  have top := Nat.le_of_dvd (show 0 < n by omega) div
  induction t generalizing a K with
  | zero => simp at size;omega
  | succ t ih =>
    rw [shells]
    by_cases u : 2^(a+3) < p
    · apply mem_union_right
      exact ih (by rwa [show a+3+3*t = a+3*(t+1) by ring]) (by omega) u
    apply mem_union_left
    have dv := div
    obtain ⟨q,eq⟩ := div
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
    have o : Pom.period 2 p = ord p := by simp [Pom.period,ord]
    rcases le_total (ord p) K with e|e
    · apply mem_union_left
      have fac := (Pom.ord_factor (by decide : 1 < 2) pr op o).1
      exact mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨ord p,mem_Icc.mpr ⟨op,e⟩,
        mem_filter.mpr ⟨fac,above⟩⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,high⟩,dv⟩⟩
    apply mem_union_right
    have last : q ≤ N/p := (Nat.le_div_iff_mul_le pr.pos).mpr (eq.symm.le.trans high)
    have sub : N/p/ord p ≤ N/p/K := Nat.div_le_div_left e cut
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,by omega⟩,pr⟩,?_⟩
    refine mem_image.mpr ⟨(q-1)/ord p,mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) order) op,?_⟩,?_⟩
    · exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans last)).trans sub
    rw [Nat.mul_div_cancel' order,Nat.sub_add_cancel (by omega : 1 ≤ q),← eq]

#print axioms shells_price
#print axioms catch_prime
end
end SingleBase.PrimeTickets
