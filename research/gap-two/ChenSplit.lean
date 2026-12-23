import ChenSquares

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
noncomputable section

variable {X n : ℕ}

theorem at_most_two (h : 2 ≤ n) (u : n ≤ Y X) (g : H < atLog X n.minFac) :
    cardFactors n < 3 := by
  have p := (Nat.minFac_prime (n:=n) (by omega)).pos
  have a := pow_lt_pow_left₀ ((lt_log p).mp g) (ep X H).le (by decide : (3:ℕ) ≠ 0)
  rw [←Real.rpow_mul_natCast (yp0 X).le,show H*((3:ℕ):ℝ)=1 by norm_num [H],
      Real.rpow_one] at a
  exact Joint.countLimit h (u.trans_lt (by exact_mod_cast a : Y X < n.minFac^3))

theorem least (h : 2 ≤ n) (u : n ≤ Y X) (o : Odd n)
    (w : (modulus (base X)).Coprime n) (c : 3 ≤ cardFactors n) :
    n.minFac ∈ medium X := by
  have p := Nat.minFac_prime (n:=n) (by omega)
  have t := Nat.minFac_dvd n
  have j : n.minFac ≠ 2 := by
    intro a
    rw [a] at t
    exact Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr t)
  refine band_mem.mpr ⟨p,?_,le_of_not_gt (fun g => (at_most_two h u g).not_ge c)⟩
  apply lt_of_not_ge
  intro v
  have i : n.minFac ∈ base X := (Barrier.head_iff (ep X 0.1).le).mpr
    ⟨by have := p.two_le;omega,(Triple.log_le p.pos).mp v,p⟩
  exact p.ne_one ((Nat.Coprime.of_dvd_left (dvd_prod_of_mem (fun q => q) i) w).eq_one_of_dvd t)

def lone (X n : ℕ) : Prop := ∃ b ∈ tails X, ∃ s : ℕ, Nat.Prime s ∧ Triple.join b * s = n

/-- An exact alternative for the partner after deleting the marked factors.
The only triple requiring switching has just one medium prime. -/
theorem cases_three (h : 2 ≤ n) (u : n ≤ Y X) (o : Odd n)
    (w : (modulus (base X)).Coprime n) (c : 3 ≤ cardFactors n) :
    ∃ q ∈ medium X, q ∣ n ∧ (q*q ∣ n ∨ lone X n ∨
      ∃ r ∈ medium X, r ∣ n ∧ q ≠ r) := by
  let q := n.minFac
  let m := n/q
  have i : q ∈ medium X := least h u o w c
  have p := (band_mem.mp i).1
  have e : q*m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have z : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < q*m)
  have k : 2 ≤ cardFactors m := by
    have v := cardFactors_mul p.ne_zero z.ne'
    rw [e,cardFactors_apply_prime p] at v
    omega
  have a : 2 ≤ m := cardFactors_pos_iff_one_lt.mp (by omega)
  let r := m.minFac
  have b : Nat.Prime r := Nat.minFac_prime (by omega)
  have mr : r ∣ m := Nat.minFac_dvd _
  have rd : r ∣ n := mr.trans ⟨q,e.symm.trans (mul_comm _ _)⟩
  have qr : q ≤ r := Nat.minFac_le_of_dvd b.two_le rd
  refine ⟨q,i,⟨m,e.symm⟩,?_⟩
  by_cases f : q = r
  · left
    rw [←f] at mr
    exact (mul_dvd_mul_left _ mr).trans (dvd_of_eq e)
  right
  by_cases y : atLog X r ≤ H
  · exact .inr ⟨r,band_mem.mpr ⟨b,(band_mem.mp i).2.1.trans_le (increasing p.pos qr),y⟩,rd,f⟩
  have v := at_most_two a ((Nat.div_le_self _ _).trans u) (lt_of_not_ge y)
  let s := m/r
  have j : r*s = m := Nat.mul_div_cancel' mr
  have ps : Nat.Prime s := by
    have sp : 0 < s := Nat.pos_of_mul_pos_left (by omega : 0 < r*s)
    have t := cardFactors_mul b.ne_zero sp.ne'
    rw [j,cardFactors_apply_prime b] at t
    exact cardFactors_eq_one_iff_prime.mp (by omega)
  have rs : r ≤ s := Nat.minFac_le_of_dvd ps.two_le ⟨r,j.symm.trans (mul_comm _ _)⟩
  have eq : q*r*s = n := by rw [mul_assoc,j,e]
  have bd : atLog X q + atLog X r + atLog X s ≤ 1 := by
    have d := Nat.mul_pos p.pos b.pos
    rw [←mass_pair p.pos b.pos,←mass_pair d ps.pos,Triple.log_le (Nat.mul_pos d ps.pos),
      Real.rpow_one,eq]
    exact_mod_cast u
  have i2 : r ∈ nextBand X q :=
    band_mem.mpr ⟨b,lt_of_not_ge y,by unfold maxU;linarith only [bd,increasing (X:=X) b.pos rs]⟩
  exact .inl ⟨⟨q,r⟩,mem_sigma.mpr ⟨i,i2⟩,s,ps,eq⟩

#print axioms least
#print axioms cases_three
end
end GapTwo.Chen
