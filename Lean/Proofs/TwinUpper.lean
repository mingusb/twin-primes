module
public import FactSieveWindow

@[expose] public section


/-! Apply the same certified square weights directly at distance two.
The supports exclude 2, and the multiplier in the residue test is 1.
All constants are explicit. They are not optimized. -/
namespace TwinUpper
open ShiftTest (T band Twins inside)
open ShiftTest.Facts.Sieve Finset Classical
noncomputable section

theorem doubling {v : ℕ} (hv : 0 < v) :
    H v + 1/2 ≤ H (2*v) ∧ H (2*v) ≤ H v + 1 := by
  have hi : v ≤ 2*v := by omega
  have pos : (0:ℝ) < v := by positivity
  have s : H (2*v) = H v + ∑ i ∈ Ioc v (2*v), 1/(i:ℝ) := by
    rw [H,H,harmonic,harmonic,← sum_union (by
      exact disjoint_left.mpr fun i a b => (mem_Ioc.mp b).1.not_ge (mem_Icc.mp a).2)]
    congr 1
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have a : ∀ i ∈ Ioc v (2*v), (1:ℝ)/(2*v) ≤ 1/i := by
    intro i h
    have ⟨g,t⟩ := mem_Ioc.mp h
    exact one_div_le_one_div_of_le (by exact_mod_cast hv.trans g) (by exact_mod_cast t)
  have b : ∀ i ∈ Ioc v (2*v), (1:ℝ)/i ≤ 1/v :=
    fun _ h => one_div_le_one_div_of_le pos (by exact_mod_cast (mem_Ioc.mp h).1.le)
  have e : (Ioc v (2*v)).card = v := by rw [Nat.card_Ioc]; omega
  have l := sum_le_sum a
  have u := sum_le_sum b
  rw [sum_const,e,nsmul_eq_mul,show (v:ℝ)*(1/(2*v)) = 1/2 by field_simp] at l
  rw [sum_const,e,nsmul_eq_mul,show (v:ℝ)*(1/v) = 1 by field_simp] at u
  rw [s]
  exact ⟨add_le_add_right l _,add_le_add_right u _⟩

theorem harmonic_bounds (j : ℕ) :
    ((j:ℝ)+2)/2 ≤ H (2^j) ∧ H (2^j) ≤ (j:ℝ)+1 := by
  induction j with
  | zero => norm_num [H,harmonic]
  | succ j ih =>
    rw [pow_succ',Nat.cast_succ]
    have := doubling (v:=2^j) (by positivity)
    constructor <;> linarith

theorem room {m : ℕ} (h : 40 ≤ m) : (2*m+1)^6 ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have e := Nat.pow_le_pow_left (show 20*(2*(m+1)+1) ≤ 21*(2*m+1) by omega) 6
    rw [mul_pow,mul_pow] at e
    rw [pow_succ 2 m]
    linarith only [e,ih,Nat.zero_le (2^m)]

theorem cost {m : ℕ} (h : 40 ≤ m) : error (2^m) ≤ (2:ℝ)^(5*m) := by
  unfold error
  rw [← pow_mul]
  push_cast
  have h₀ := harmonic_nonneg (Icc 1 (2^(m*2)))
  change 0 ≤ H (2^(m*2)) at h₀
  have u : H (2^(m*2)) ≤ ((2*m+1:ℕ):ℝ) := by
    convert (harmonic_bounds (m*2)).2 using 1
    push_cast
    ring
  have e : (((2*m+1:ℕ):ℝ))^6 ≤ 2^m := by exact_mod_cast room h
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h₀ u 6).trans e) (by positivity :
    0 ≤ ((2:ℝ)^m)^4)).trans_eq
  rw [← pow_mul,← pow_add,show m*4+m = 5*m by omega]

/-- A twin start at p maps to the right endpoint p+2. -/
def ends (X : ℕ) := ((band X).filter Twins).image (·+2)

theorem valid_one {U : ℕ} : ∀ S ∈ family U 2, admissible 1 S := by
  intro S hs l hl
  have t := factors hs hl
  exact ⟨t.1,t.2.2.1,Nat.coprime_one_left _⟩

theorem regular {X U : ℕ} (lim : U ≤ X) :
    ∀ r ∈ ends X, avoids 1 r (family U 2) := by
  intro r hr S hs l hl
  obtain ⟨p,good,rfl⟩ := mem_image.mp hr
  obtain ⟨w,pr,pr'⟩ := mem_filter.mp good
  obtain ⟨prime,small,_,_⟩ := factors hs hl
  have lt := small.trans_lt (lim.trans_lt (inside.mp w).1)
  have bad {n : ℕ} (a : n.Prime) (b : l < n) : (n : ZMod l) ≠ 0 :=
    fun h => b.ne ((Nat.prime_dvd_prime_iff_eq prime a).mp ((ZMod.natCast_eq_zero_iff ..).mp h))
  rw [one_mul]
  refine ⟨bad pr' (by omega),fun h => bad pr ?_ ?_⟩
  · exact lt
  simpa using h

theorem simple {X U : ℕ} (hx : 2 ≤ X) (ev : X%2 = 0)
    (hu : 1 ≤ U) (lim : U ≤ X) :
    (T X:ℝ)*harmonic (nodes U 2)^2 ≤ (↑(X/2):ℝ) + error U := by
  let F := family U 2
  let i := X+3
  let L := X/2
  have sub : ends X ⊆ (range L).image (fun n => i+2*n) := by
    intro r hr
    obtain ⟨p,h,rfl⟩ := mem_image.mp hr
    obtain ⟨w,pr,_⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := inside.mp w
    have odd := pr.eq_two_or_odd
    refine mem_image.mpr ⟨(p-X-1)/2,mem_range.mpr ?_,?_⟩
    · unfold L; omega
    unfold i; omega
  have equal : (ends X).card = T X := card_image_of_injOn
    (by intro a _ b _ e; dsimp at e; omega)
  have le := pow_le_pow_left₀ (sum_nonneg (s:=F) (f:=charge)
    (fun _ _ => by unfold charge; positivity)) charge_sum 2
  have err : (∑ S ∈ F, charge S)^2 ≤ error U := le.trans_eq (by unfold error; ring)
  have bound : (T X:ℝ) * (mass F)^2 ≤ L * mass F + error U := by
    calc
      _ = ∑ _r ∈ ends X, (mass F)^2 := by rw [sum_const,nsmul_eq_mul,equal]
      _ = ∑ r ∈ ends X, (score 1 F r)^2 :=
        sum_congr rfl (fun r hr => by rw [score_good (regular lim r hr)])
      _ ≤ ∑ r ∈ (range L).image (fun n => i+2*n), (score 1 F r)^2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
      _ = ∑ r ∈ range L, (score 1 F (i+2*r))^2 := by
        rw [sum_image (by intro a _ b _ eq; dsimp at eq; omega)]
      _ ≤ _ := (square_prog valid_one i L).trans (add_le_add_right err _)
  have hw : 1 ≤ mass F := unit_mass hu Nat.prime_two
  have pos : 0 ≤ error U := by unfold error; positivity
  apply (mul_le_mul_of_nonneg_left (mass_lower Nat.prime_two U)
    (by positivity : (0:ℝ) ≤ T X)).trans
  apply le_of_mul_le_mul_right _ (show 0 < mass F by linarith)
  rw [mul_assoc,← sq,add_mul]
  exact bound.trans (add_le_add_right (le_mul_of_one_le_right pos hw) _)

#print axioms simple
end
end TwinUpper
