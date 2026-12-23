module
public import FactSieveCharge

@[expose] public section


/-! Sieving an arithmetic progression instead of an entire prefix. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

lemma mod_period {P : ℕ} {f : ℕ → ℝ} (per : ∀ r, f (P+r) = f r) (n : ℕ) :
    f n = f (n%P) := by
  have e (t : ℕ) : f (P*t+n%P) = f (n%P) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,add_comm (P*t),add_assoc,per,ih]
  simpa only [Nat.div_add_mod] using e (n/P)

lemma full_progression {P d : ℕ} (hp : 0 < P) (hc : d.Coprime P)
    (f : ℕ → ℝ) (per : ∀ r, f (P+r) = f r) (a : ℕ) :
    (∑ r ∈ range P, f (a+d*r)) = ∑ r ∈ range P, f r := by
  let g := fun r : Fin P => (⟨(a+d*r.val)%P,Nat.mod_lt _ hp⟩ : Fin P)
  have inj : Function.Injective g := by
    intro u v e
    have eq : a+d*u.val ≡ a+d*v.val [MOD P] := congrArg Fin.val e
    have t := Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_left_cancel' a eq)
    exact Fin.ext (t.eq_of_lt_of_lt u.isLt v.isLt)
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_bijective g bij _ _ (fun _ => mod_period per _)

lemma prog_bound {P d : ℕ} (hp : 0 < P) (hc : d.Coprime P)
    (f : ℕ → ℝ) (per : ∀ r, f (P+r) = f r) (a L : ℕ)
    {u v : ℝ} (nn : 0 ≤ u) (full : ∑ r ∈ range P, f r = P*u)
    (cap : ∑ r ∈ range P, |f r| ≤ v) :
    ∑ r ∈ range L, f (a+d*r) ≤ L*u + v := by
  have e : ∀ r, f (a+d*(P+r)) = f (a+d*r) := by
    intro r
    have i : a+d*(P+r) = P*d+(a+d*r) := by ring
    rw [i,mod_period per, Nat.mul_add_mod,← mod_period per]
  have b := full_progression hp hc (fun r => |f r|) (fun r => congrArg abs (per r)) a
  exact incomplete_abs (fun n => f (a+d*n)) hp nn
    ((full_progression hp hc f per a).trans full) e (b.le.trans cap) L

lemma odd_period {q : ℕ} {S : Finset ℕ} (hs : admissible q S) : Nat.Coprime 2 (modulus S) :=
  Nat.coprime_prod_right_iff.mpr (fun l hl =>
    (Nat.coprime_primes Nat.prime_two (hs l hl).1).mpr (hs l hl).2.1.ne)

#print axioms prog_bound
theorem pair_prog {q : ℕ} {S T : Finset ℕ} (a : admissible q S) (b : admissible q T)
    (i L : ℕ) :
    ∑ r ∈ range L, term q S (i+2*r) * term q T (i+2*r) ≤ L * diagonal S T + charge S * charge T := by
  let P := modulus (S ∪ T)
  have per (r : ℕ) : term q S (P+r) * term q T (P+r) = term q S r * term q T r := by
    have hs : ∀ l ∈ S, l ∣ P :=
      fun l hl => dvd_prod_of_mem (fun i => i) (mem_union_left T hl)
    have ht : ∀ l ∈ T, l ∣ P :=
      fun l hl => dvd_prod_of_mem (fun i => i) (mem_union_right S hl)
    rw [shift hs,shift ht]
  have pos : 0 ≤ diagonal S T := by
    unfold diagonal
    split
    · exact (density_pos a).le
    · exact le_rfl
  have adm := admissible_union a b
  exact prog_bound (modulus_pos adm) (odd_period adm) (fun r => term q S r * term q T r)
    per i L pos (orthogonal a b) (total_abs a b)

theorem square_prog {q : ℕ} {F : Finset (Finset ℕ)}
    (a : ∀ S ∈ F, admissible q S) (i L : ℕ) :
    ∑ r ∈ range L, (score q F (i+2*r))^2 ≤ L * mass F + (∑ S ∈ F, charge S)^2 := by
  have eq : (∑ r ∈ range L, (score q F (i+2*r))^2) =
      ∑ S ∈ F, ∑ T ∈ F, ∑ r ∈ range L, term q S (i+2*r) * term q T (i+2*r) := by
    simp only [score,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [eq]
  calc
    _ ≤ ∑ S ∈ F, ∑ T ∈ F, ((L:ℝ) * diagonal S T + charge S * charge T) :=
      sum_le_sum (fun S hs => sum_le_sum (fun T ht =>
        pair_prog (a S hs) (a T ht) i L))
    _ = _ := by simp only [sum_add_distrib,← mul_sum,diagonal_total,← sum_mul,sq]

theorem sieve_prog {q i L U : ℕ} {good : Finset ℕ} (hq : q.Prime)
    (sub : good ⊆ (range L).image (fun n => i+2*n))
    (ok : ∀ r ∈ good, avoids q r (family U q)) :
    good.card * mass (family U q)^2 ≤ L * mass (family U q) + error U := by
  let F := family U q
  have le := pow_le_pow_left₀ (sum_nonneg (s:=F) (f:=charge)
    (fun _ _ => by unfold charge; positivity)) charge_sum 2
  have err : (∑ S ∈ F, charge S)^2 ≤ error U := le.trans_eq (by unfold error; ring)
  calc
    _ = ∑ _r ∈ good, (mass F)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ r ∈ good, (score q F r)^2 :=
      sum_congr rfl (fun r hr => by rw [score_good (ok r hr)])
    _ ≤ ∑ r ∈ (range L).image (fun n => i+2*n), (score q F r)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ r ∈ range L, (score q F (i+2*r))^2 := by
      rw [sum_image (by intro a _ b _ eq; dsimp at eq; omega)]
    _ ≤ _ := (square_prog (valid hq) i L).trans (add_le_add_right err _)

#print axioms sieve_prog

end
end ShiftTest.Facts.Sieve
