module
public import ChenRisk

@[expose] public section


namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
noncomputable section

variable {X k Q q r : ℕ}

theorem goodQ (j : Q ∈ Pool.pool k X) : Tail.Good Q.primeFactors := by
  intro p m
  obtain ⟨p1,p2,_⟩ := Nat.mem_primeFactors.mp m
  exact ⟨by have := Pool.tall j p1 p2;omega,p1⟩

theorem price_pos (j : Q ∈ Pool.pool k X) : 0 < price Q :=
  (div_pos zero_lt_one (Nat.cast_pos.mpr (Pool.good j).1)).trans_le
    (price_ge (goodQ j) (Pool.good j).1)

theorem density_cost (j : Q ∈ Pool.pool k X) (hq : q ∈ medium X) (hr : r ∈ nextBand X q)
    (y : 1000002 ≤ edge X 0.1) :
    Thin.density (Switch.panel (panel X) (Q*(q*r))) 0 * Barrier.V Q.primeFactors ≤
      1.000001 * Barrier.W (z X) := by
  let m := Q*(q*r)
  let P := Switch.panel (panel X) m
  let S := (panel X).filter fun b => ¬m.Coprime b
  have a : 0 ≤ z X := by unfold z; positivity
  have d := goodQ j
  obtain ⟨pq,l,_⟩ := band_mem.mp hq
  obtain ⟨pr,v,_⟩ := band_mem.mp hr
  have g : (1000002:ℝ) < q := y.trans_lt ((lt_log pq.pos).mp l)
  have q3 : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith)
  have w : z X < (r:ℝ) := by
    refine lt_of_le_of_lt ?_ ((lt_log pr.pos).mp v)
    exact (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (show X ≤ Y X by unfold Y;omega)) (by norm_num : (0:ℝ) ≤ 0.249999)).trans
        (Real.rpow_le_rpow_of_exponent_le (yp X).le (by norm_num [H]))
  have sub : S ⊆ insert q Q.primeFactors := by
    intro b t
    obtain ⟨u,h⟩ := mem_filter.mp t
    obtain ⟨_,c,pb⟩ := (Barrier.head_iff a).mp u
    have dm : b ∣ m := by
      by_contra n
      exact h (pb.coprime_iff_not_dvd.mpr n).symm
    rcases pb.dvd_mul.mp dm with t|t
    · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨pb,t,(Pool.good j).1.ne'⟩)
    rcases pb.dvd_mul.mp t with t|t
    · rw [(Nat.prime_dvd_prime_iff_eq pb pq).mp t];exact mem_insert_self _ _
    have e := (Nat.prime_dvd_prime_iff_eq pb pr).mp t
    exact False.elim ((c.trans_lt w).ne (by rw [e]))
  have b3 (b : ℕ) (i : b ∈ insert q Q.primeFactors) : 3 ≤ b := by
    rcases mem_insert.mp i with rfl|t
    · exact q3
    exact (d _ t).1
  have o : Barrier.V (insert q Q.primeFactors) ≤ Barrier.V S :=
    prod_le_prod_of_subset_of_le_one₀ sub (fun b i => sub_nonneg.mpr (Cof.g_lt (b3 b i)).le)
      (fun b i _ => sub_le_self _ (Barrier.g_pos (b3 b i)).1)
  have z1 : (1-Barrier.g q)*Barrier.V Q.primeFactors ≤ Barrier.V S := by
    apply le_trans _ o
    by_cases i : q ∈ Q.primeFactors
    · rw [insert_eq_of_mem i]
      exact mul_le_of_le_one_left (cost_pos d).le (sub_le_self _ (Barrier.g_pos q3).1)
    rw [Barrier.V,Barrier.V,prod_insert i]
  have c1 : 1 ≤ 1.000001*(1-Barrier.g q) := by
    rw [Barrier.g]
    have b : 0 < (q:ℝ)-1 := by linarith
    field_simp
    linarith
  have e : Barrier.V Q.primeFactors ≤ 1.000001 * Barrier.V S := by
    linarith only [mul_le_mul_of_nonneg_right c1 (cost_pos d).le,z1]
  have n : 0 ≤ Barrier.V P := Barrier.V_pos (fun b i => (Thin.good a b (mem_filter.mp i).1).1)
  have t : Barrier.W (z X) = Barrier.V P * Barrier.V S :=
    (prod_filter_mul_prod_filter_not (panel X) m.Coprime (fun b => 1-Barrier.g b)).symm
  change Thin.density P 0 * _ ≤ _
  rw [show Thin.density P 0 = Barrier.V P by simp [Thin.density,Thin.unit,Barrier.V],t]
  linarith only [mul_le_mul_of_nonneg_left e n]

#print axioms price_pos

end
end GapTwo.Chen
