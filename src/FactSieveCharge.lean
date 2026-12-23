import FactSieveRemainder

/-! Sum the remainders by assigning one of four colours to every prime in
the support. At each step the primes of one colour form a unique divisor. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def supports (M : ℕ) := (Icc 1 M).image Nat.primeFactors
def colour (M b : ℕ) : ℝ := ∑ S ∈ supports M, (b:ℝ)^S.card

lemma supports_iff {M : ℕ} {S : Finset ℕ} :
    S ∈ supports M ↔ (∀ l ∈ S, l.Prime) ∧ modulus S ≤ M := by
  constructor
  · intro h
    obtain ⟨n,mem,rfl⟩ := mem_image.mp h
    obtain ⟨i,j⟩ := mem_Icc.mp mem
    exact ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
      (Nat.le_of_dvd i (Nat.prod_primeFactors_dvd n)).trans j⟩
  rintro ⟨a,t⟩
  exact mem_image.mpr ⟨modulus S,mem_Icc.mpr ⟨prod_pos (fun l hl => (a l hl).pos),t⟩,
    Nat.primeFactors_prod a⟩

abbrev Split := Σ _ : Finset ℕ, Finset ℕ
abbrev Part := Σ _ : ℕ, Finset ℕ

def splitBox (M : ℕ) : Finset Split := (supports M).sigma (fun S => S.powerset)
def parts (M : ℕ) : Finset Part := (Icc 1 M).sigma (fun k => supports (M/k))
def separate (v : Split) : Part := ⟨modulus (v.1 \ v.2),v.2⟩
def joinParts (v : Part) : Split := ⟨v.1.primeFactors ∪ v.2,v.2⟩

lemma split_valid {M : ℕ} {v : Split} (h : v ∈ splitBox M) :
    separate v ∈ parts M ∧ joinParts (separate v) = v := by
  rcases v with ⟨S,T⟩
  obtain ⟨a,b⟩ := mem_sigma.mp h
  have sub : T ⊆ S := mem_powerset.mp b
  obtain ⟨pr,hi⟩ := supports_iff.mp a
  have pl : ∀ l ∈ S \ T, l.Prime := fun l hl => pr l (mem_sdiff.mp hl).1
  have pt : ∀ l ∈ T, l.Prime := fun l hl => pr l (sub hl)
  have t : 0 < modulus T := prod_pos (fun l hl => (pt l hl).pos)
  have k : 0 < modulus (S \ T) := prod_pos (fun l hl => (pl l hl).pos)
  have e : modulus (S \ T) * modulus T ≤ M := (prod_sdiff (f:=fun x => x) sub).le.trans hi
  constructor
  · refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨k,(Nat.le_mul_of_pos_right _ t).trans e⟩,?_⟩
    exact supports_iff.mpr ⟨pt,(Nat.le_div_iff_mul_le k).mpr (by rwa [mul_comm])⟩
  change (⟨(modulus (S \ T)).primeFactors ∪ T,T⟩ : Split) = ⟨S,T⟩
  rw [modulus,Nat.primeFactors_prod pl,sdiff_union_of_subset sub]

lemma split_sum (M b : ℕ) :
    colour M (b+1) ≤ ∑ k ∈ Icc 1 M, colour (M/k) b := by
  let f := fun v : Part => (b:ℝ)^v.2.card
  have inj : Set.InjOn separate ↑(splitBox M) := by
    intro x hx y hy e
    exact (split_valid hx).2.symm.trans ((congrArg joinParts e).trans (split_valid hy).2)
  have sub : (splitBox M).image separate ⊆ parts M := by
    intro w h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (split_valid hv).1
  calc
    _ = ∑ v ∈ (splitBox M).image separate, f v := by
      rw [sum_image inj,splitBox,sum_sigma]
      apply sum_congr rfl
      intro S _
      have e := prod_one_add (f:=fun _ : ℕ => (b:ℝ)) S
      simpa only [f,separate,prod_const,Nat.cast_add,Nat.cast_one,add_comm (b:ℝ)] using e
    _ ≤ ∑ v ∈ parts M, f v :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold f; positivity)
    _ = _ := by rw [parts,sum_sigma]; rfl

lemma harmonic_mono {u v : ℕ} (le : u ≤ v) : H u ≤ H v :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (le_refl 1) le) (fun _ _ _ => by positivity)

theorem colour_bound (M b : ℕ) : colour M (b+1) ≤ M * (H M)^b := by
  induction b generalizing M with
  | zero =>
    have le : (supports M).card ≤ M := card_image_le.trans (by rw [Nat.card_Icc,Nat.add_sub_cancel])
    simpa [colour] using (show ((supports M).card:ℝ) ≤ M by exact_mod_cast le)
  | succ b ih =>
    refine (split_sum M (b+1)).trans ?_
    calc
      _ ≤ ∑ k ∈ Icc 1 M, ((M:ℝ) * (1/(k:ℝ)) * (H M)^b) := by
        refine sum_le_sum (fun k _ => (ih (M/k)).trans ?_)
        rw [← mul_div_assoc,mul_one]
        have nn : 0 ≤ H (M/k) := harmonic_nonneg _
        exact mul_le_mul Nat.cast_div_le
          (pow_le_pow_left₀ nn (harmonic_mono (Nat.div_le_self ..)) b)
          (pow_nonneg nn b) (by positivity)
      _ = M * H M ^ (b+1) := by
        rw [← sum_mul,← mul_sum, pow_succ']
        unfold H harmonic
        ring

#print axioms colour_bound

lemma charge_sum {U q : ℕ} :
    ∑ S ∈ family U q, charge S ≤ (U:ℝ)^2 * H (U^2)^3 := by
  have sub : family U q ⊆ supports (U^2) := by
    intro S hs
    exact supports_iff.mpr ⟨fun _ hl => (factors hs hl).1,size S hs⟩
  have e := sum_le_sum_of_subset_of_nonneg (f:=charge) sub
    (fun _ _ _ => by unfold charge; positivity)
  apply e.trans
  rw [← Nat.cast_pow]
  simpa only [colour,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,charge,
    show (3:ℝ)+1=4 by norm_num] using colour_bound (U^2) 3

def error (U : ℕ) : ℝ := (U:ℝ)^4 * H (U^2)^6

theorem reduced_error {U q L : ℕ} (hq : q.Prime)
    {good : Finset ℕ} (sub : good ⊆ range L) (ok : ∀ r ∈ good, avoids q r (family U q)) :
    good.card * mass (family U q)^2 ≤ L * mass (family U q) + error U := by
  refine (charged_sieve (valid hq) sub ok).trans (add_le_add_right ?_ _)
  have le := pow_le_pow_left₀ (sum_nonneg (s:=family U q) (f:=charge)
    (fun _ _ => by unfold charge; positivity)) charge_sum 2
  exact le.trans_eq (by unfold error; ring)

#print axioms reduced_error

end
end ShiftTest.Facts.Sieve
