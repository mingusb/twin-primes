module
public import MovingTuples

@[expose] public section


namespace GapTwo.Moving
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def exponent (k : ℕ) : ℝ := 0.00001 / ((k:ℝ)+1)
def H (k X : ℕ) := height X (exponent k)
def panel (k X : ℕ) := Barrier.head (H k X)
def weight (k X : ℕ) := ∑ q ∈ panel k X, 1 / (q:ℝ)
def choices (k X : ℕ) := tuples (panel k X) k

theorem expo (k : ℕ) : 0 < exponent k := by unfold exponent; positivity

theorem good (k X : ℕ) : Tail.Good (panel k X) := by
  intro q m
  have d := (Barrier.head_iff (by positivity : 0 ≤ (H k X:ℝ))).mp m
  exact ⟨d.1,d.2.2⟩

theorem odd_sum (k X : ℕ) (y : 2 ≤ H k X) :
    primeReciprocalSum (H k X) = 1/2 + weight k X := by
  have a : (range (H k X+1)).filter Nat.Prime = insert 2 (panel k X) := by
    ext p
    rw [panel,Barrier.head,Nat.floor_natCast,mem_filter,mem_range,mem_insert,mem_filter,mem_Icc]
    constructor
    · rintro ⟨s,b⟩
      have v := b.two_le
      by_cases e : p = 2
      · exact .inl e
      exact .inr ⟨⟨by omega,by omega⟩,b⟩
    · rintro (rfl | ⟨u,b⟩)
      · exact ⟨by omega,Nat.prime_two⟩
      exact ⟨by omega,b⟩
  have n : 2 ∉ panel k X := fun u => (by decide : ¬ 3 ≤ (2:ℕ)) (good k X 2 u).1
  rw [primeReciprocalSum,a,sum_insert n,Nat.cast_ofNat,weight]

theorem large (k : ℕ) : ∀ᶠ X : ℕ in atTop, Drift.scale X / 2 ≤ weight k X := by
  obtain ⟨B,A,h⟩ := mertens_second_theorem
  have a := expo k
  have yinf : Tendsto (H k) atTop atTop := height_limit a
  have g := (tendsto_const_nhds (x:=A)).div_atTop (logX.comp yinf)
  filter_upwards [yinf.eventually (eventually_ge_atTop 2),
    g.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    (height_ratio a).eventually (lt_mem_nhds (half_lt_self a)),eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_ge_atTop (4-2*B-2*log (exponent k/2)))]
    with X y b r x t
  have xl := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have e : log (exponent k/2) + Drift.scale X ≤ log (log (H k X)) := by
    rw [Drift.scale,←Real.log_mul (by positivity) xl.ne']
    exact Real.log_le_log (by positivity) ((lt_div_iff₀ xl).mp r).le
  have u := (abs_le.mp (h _ y)).1
  change A / log (H k X) < 1 at b
  linarith only [b,e,t,u,odd_sum k X y]

theorem short (k : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ v ∈ choices k X,
    (joint v:ℝ) ≤ (X:ℝ)^(0.00002:ℝ) ∧ 2*joint v ≤ X := by
  have a := expo k
  have c : 2*exponent k * k ≤ 0.00002 := by
    unfold exponent
    field_simp
    linarith
  filter_upwards [(height_ratio a).eventually (gt_mem_nhds (show exponent k < 2*exponent k
    by linarith)),power_gap (C:=2) (by norm_num : (0.00002:ℝ)<1),eventually_gt_atTop 1]
    with X g t x
  have xl : 1 < (X:ℝ) := by exact_mod_cast x
  have xp : 0 < (X:ℝ) := by linarith
  have z : (H k X:ℝ) ≤ (X:ℝ)^(2*exponent k) := by
    have y : 0 < (H k X:ℝ) := by unfold H height;positivity
    rw [←Real.log_le_log_iff y (by positivity),Real.log_rpow xp]
    exact ((div_lt_iff₀ (Real.log_pos xl)).mp g).le
  intro v b
  have q : (joint v:ℝ) ≤ (X:ℝ)^(0.00002:ℝ) := calc
    _ ≤ ∏ _ : Fin k, (H k X:ℝ) := by
      rw [joint,Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
        ((Barrier.head_iff (by positivity : 0 ≤ (H k X:ℝ))).mp (Fintype.mem_piFinset.mp b i)).2.1)
    _ = (H k X:ℝ)^k := by simp
    _ ≤ ((X:ℝ)^(2*exponent k))^k := pow_le_pow_left₀ (by positivity) z k
    _ ≤ (X:ℝ)^(0.00002:ℝ) := by
      rw [←Real.rpow_mul_natCast xp.le]
      exact Real.rpow_le_rpow_of_exponent_le xl.le c
  rw [Real.rpow_one] at t
  exact ⟨q,by exact_mod_cast (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)).trans t⟩

#print axioms large
#print axioms short
end
end GapTwo.Moving
