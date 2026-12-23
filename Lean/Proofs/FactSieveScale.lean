module
public import FactSieveMass

@[expose] public section


/-! A common lower bound on the mass, independent of the first prime q. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def odds (U : ℕ) := (Icc 1 U).filter (fun x => ¬ 2 ∣ x)
def H (U : ℕ) := harmonic (Icc 1 U)

lemma harmonic_nonneg (A : Finset ℕ) : 0 ≤ harmonic A :=
  sum_nonneg (fun _ _ => by positivity)

lemma multipliers {d k : ℕ} {A : Finset ℕ} (pos : 0 < d) (le : k ≤ d)
    (closed : ∀ x ∈ A, d ∣ x → x/d ∈ A) :
    k * harmonic (A.filter (d ∣ ·)) ≤ harmonic A := by
  let B := A.filter (d ∣ ·)
  have inv (x : ℕ) (hx : x ∈ B) : d*(x/d) = x := Nat.mul_div_cancel' (mem_filter.mp hx).2
  have inj : Set.InjOn (fun x => x/d) ↑B := by
    intro x hx y hy e
    exact (inv x hx).symm.trans ((congrArg (d*·) e).trans (inv y hy))
  have sub : B.image (fun x => x/d) ⊆ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact closed x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  calc
    _ ≤ (d:ℝ) * harmonic B := mul_le_mul_of_nonneg_right
      (by exact_mod_cast le) (harmonic_nonneg B)
    _ = harmonic (B.image (fun x => x/d)) := by
      rw [harmonic,harmonic,sum_image inj,mul_sum]
      apply sum_congr rfl
      intro x hx
      have e : (d:ℝ) * ↑(x/d) = x := by exact_mod_cast inv x hx
      have hd : (d:ℝ) ≠ 0 := by positivity
      rw [← e,← mul_div_assoc,mul_div_mul_left _ _ hd]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

lemma div_range {U d x : ℕ} (hx : x ∈ Icc 1 U) (pos : 0 < d) (hd : d ∣ x) :
    x/d ∈ Icc 1 U :=
  mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hx).1 hd) pos,
    (Nat.div_le_self ..).trans (mem_Icc.mp hx).2⟩

lemma odds_lower (U : ℕ) : H U ≤ 2 * harmonic (odds U) := by
  have le := multipliers (A:=Icc 1 U) (d:=2) (k:=2) (by decide) le_rfl
    (fun _ hx hd => div_range hx (by decide) hd)
  have split : harmonic ((Icc 1 U).filter (2 ∣ ·)) + harmonic (odds U) = H U :=
    sum_filter_add_sum_filter_not (Icc 1 U) (2 ∣ ·) _
  push_cast at le
  change 2 * harmonic _ ≤ H U at le
  linarith

lemma odds_eq {U q : ℕ} (h : q=2 ∨ U < q) : nodes U q = odds U := by
  ext x
  simp only [nodes,odds,mem_filter,mem_Icc]
  refine ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,?_⟩⟩
  rcases h with rfl | h
  · exact a.2
  exact Nat.not_dvd_of_pos_of_lt a.1.1 (a.1.2.trans_lt h)

theorem harmonic_lower {q : ℕ} (hq : q.Prime) (U : ℕ) :
    H U ≤ 3 * harmonic (nodes U q) := by
  by_cases e : q=2
  · rw [odds_eq (Or.inl e)]
    linarith [odds_lower U,harmonic_nonneg (odds U)]
  have t := hq.two_le
  have le := multipliers (A:=odds U) hq.pos (show 3 ≤ q by omega) (by
    intro x hx hd
    obtain ⟨ha,b⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨div_range ha hq.pos hd,fun h => b ?_⟩
    exact dvd_trans h (Nat.div_dvd_of_dvd hd))
  have eq : (odds U).filter (fun x => ¬ q ∣ x) = nodes U q := by
    ext x; simp [odds,nodes,and_assoc]
  have split : harmonic ((odds U).filter (q ∣ ·)) +
      harmonic ((odds U).filter (fun x => ¬ q ∣ x)) = harmonic (odds U) :=
    sum_filter_add_sum_filter_not (odds U) (q ∣ ·) _
  rw [eq] at split
  push_cast at le
  linarith [odds_lower U]

theorem group_bound {q U L : ℕ} (hq : q.Prime) (hu : 1 ≤ U)
    {good : Finset ℕ} (sub : good ⊆ range L) (ok : ∀ r ∈ good, avoids q r (family U q)) :
    good.card * harmonic (nodes U q)^2 ≤ (L:ℝ) + (U:ℝ)^12 := by
  let W := mass (family U q)
  have one : 1 ≤ harmonic (nodes U q) := by
    have i : 1 ∈ nodes U q := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hu⟩,
      Nat.prime_two.not_dvd_one,hq.not_dvd_one⟩
    simpa only [Nat.cast_one,div_one,harmonic] using single_le_sum
      (f:=fun x : ℕ => 1/(x:ℝ)) (fun _ _ => by positivity) i
  have hw : 1 ≤ W := (one_le_pow₀ one).trans (mass_lower hq U)
  have e := upper_sieve (valid hq) size sub ok
  have j : ((family U q).card:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast count U q
  have err : ((family U q).card:ℝ)^2 * ((↑(U^2):ℝ))^4 ≤ (U:ℝ)^12 * W := by
    push_cast
    calc
      _ ≤ ((U:ℝ)^2)^2 * ((U:ℝ)^2)^4 := by gcongr
      _ = (U:ℝ)^12 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hw
  refine (mul_le_mul_of_nonneg_left (mass_lower hq U) (by positivity : (0:ℝ) ≤ good.card)).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < W by linarith)
  rw [mul_assoc,← sq,add_mul]
  exact e.trans (add_le_add_right err _)

#print axioms harmonic_lower
#print axioms group_bound
end
end ShiftTest.Facts.Sieve
