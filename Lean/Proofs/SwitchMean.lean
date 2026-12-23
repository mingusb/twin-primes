module
public import SwitchDist

@[expose] public section


/-! The variables in m can include small primes. Remove exactly
those primes from the local density. The same upper Rosser weights
on the original panel still apply to every arithmetic progression. -/
namespace GapTwo.Switch
open Strip Strip.Survivor Finset Filter Real Classical
open MathlibNt.SieveTheory.LinearSieve Wu2004MeanValue
noncomputable section

variable {X m d D : ℕ} {s : Packet.Family} {P : Finset ℕ}

def panel (P : Finset ℕ) (m : ℕ) := P.filter m.Coprime

theorem restriction (h : Tail.Good P) (m D : ℕ) :
    upperRosserSetDensitySum (Thin.unit 0) D (panel P m) =
      ∑ v ∈ P.powerset, Thin.coeff D 0 v *
        (if m.Coprime (modulus v) then ((modulus v).totient:ℝ)⁻¹ else 0) := by
  have g : P.powerset.filter (fun v => m.Coprime (modulus v)) = (panel P m).powerset := by
    ext v
    rw [mem_filter,mem_powerset,mem_powerset,modulus,Nat.coprime_prod_right_iff]
    exact ⟨fun ⟨l,a⟩ q i => mem_filter.mpr ⟨l i,a q i⟩,fun b =>
      ⟨fun _ i => (mem_filter.mp (b i)).1,fun _ i => (mem_filter.mp (b i)).2⟩⟩
  simp only [mul_ite,mul_zero,←sum_filter,g]
  apply sum_congr rfl
  intro v u
  have t := h.sub ((mem_powerset.mp u).trans (filter_subset _ _))
  have j := (arithmetic (s:=v) (fun _ i => (t _ i).2)).2
  rw [j,Nat.cast_prod,←prod_inv_distrib,Thin.coeff,sub_zero,one_pow,mul_one]
  congr 1
  apply prod_congr rfl
  intro q b
  rw [Thin.unit,sub_zero,one_mul,Barrier.g,Nat.cast_sub (t _ b).2.one_le,Nat.cast_one]

theorem blocked (mp : 0 < m) (o : Odd d) (e : ¬m.Coprime d) :
    (∑ r ∈ slice X m, if d ∣ m*r-2 then (1:ℝ) else 0) = 0 := by
  apply sum_eq_zero
  intro r b
  apply if_neg
  intro v
  have z := (slice_iff mp).mp b
  refine e (Nat.coprime_of_dvd fun q a i j => ?_)
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left i r) (j.trans v)
  rw [Nat.sub_sub_self (by omega : 2 ≤ m*r)] at h
  have u := (Nat.prime_dvd_prime_iff_eq a Nat.prime_two).mp h
  subst q
  exact Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr j)

def mainRow (X m d : ℕ) := (if m.Coprime d then (d.totient:ℝ)⁻¹ else 0) *
  (slice X m).card

theorem expansion (o : Odd d) (good : ∀ m ∈ s X, 0 < m)
    (hl : ∀ m ∈ s X, bot X m ≤ top X m) :
    Packet.count X s d = (∑ m ∈ s X, mainRow X m d) + Packet.residual X s d := by
  have t : Strip.residue d = 2 := if_pos (Nat.coprime_two_left.mpr o)
  unfold Packet.count Packet.residual Packet.drift primeCenteredAPSum
  rw [t,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m h
  by_cases c : m.Coprime d
  · rw [count_difference (good _ h) (hl _ h),mainRow,slice_card (hl _ h)]
    simp only [if_pos c]
    ring
  simp only [blocked (X:=X) (good _ h) o c,mainRow,if_neg c,zero_mul,sub_zero,add_zero]

#print axioms expansion
#print axioms restriction
end
end GapTwo.Switch
