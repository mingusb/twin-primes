import ShapeFigures

namespace GapTwo.Shape
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

variable {X p : ℕ} {a : ℝ}

/-- The first line of the displayed sum takes precedence over the other two. -/
def skip (X : ℕ) (a : ℝ) (p : ℕ) : Prop :=
  ∃ q ∈ (p+2).primeFactors, (q:ℝ) ≤ (Y X:ℝ) ^ (1/(4+a))

def net (X : ℕ) (a d : ℝ) : ℝ :=
  ∑ p ∈ primes X, if skip X a p then 0
    else if cardFactors (p+2) = 1 ∨ cardFactors (p+2) = 4 then 1-d
    else if cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3 then -d
    else 0

theorem included (x : 2 ≤ X) (m : p ∈ primes X) :
    p ∈ kept X (4+a) ↔ ¬skip X a p := by
  constructor
  · rintro h ⟨q,i,b⟩
    exact not_lt_of_ge b (above_real x h i)
  · intro h
    have z : Tail.Good (baseSet X (4+a)) := Chen.good X _
    refine mem_filter.mpr ⟨m,(Screen.allowed z _).mpr ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro q i
    obtain ⟨f,w⟩ := mem_filter.mp i
    obtain ⟨_,l,r⟩ := (Barrier.head_iff (Chen.ep _ _).le).mp f
    exact h ⟨q,Nat.mem_primeFactors.mpr ⟨r,w,by omega⟩,l⟩

theorem net_eq (x : 2 ≤ X) (t : 0 < a) (h : a ≤ 1) (d : ℝ) :
    net X a d = hits a X - d * crowd a X := by
  have e : hits a X - d * crowd a X =
      ∑ p ∈ kept X (4+a), ((if cardFactors (p+2) % 3 = 1 then (1:ℝ) else 0) - d) := by
    rw [sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_comm d]
    rfl
  rw [e,net,kept,admitted,sum_filter]
  refine sum_congr rfl fun p m => ?_
  by_cases k : skip X a p
  · have b : ¬ (p+2).Coprime (modulus (baseSet X (4+a))) :=
      fun j => (included x m).mp (mem_filter.mpr ⟨m,j⟩) k
    rw [if_pos k,if_neg b]
  · have u := (included x m).mpr k
    rw [if_neg k,if_pos (mem_filter.mp u).2]
    obtain ⟨l,r⟩ := Quartic.short t h x u
    by_cases g : cardFactors (p+2) % 3 = 1
    · rw [if_pos g,if_pos (by omega : cardFactors (p+2) = 1 ∨ cardFactors (p+2) = 4)]
    · rw [if_neg g,if_neg (by omega : ¬(cardFactors (p+2) = 1 ∨ cardFactors (p+2) = 4)),
        if_pos (by omega : cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3),zero_sub]

/-- The exponent is written with the reciprocal fourth root, as on the page. -/
def displayed (X : ℕ) :=
  net X (1 / (log X) ^ (1/4:ℝ)) (0.0556 / √(log X))

theorem below :
    ∀ᶠ X in atTop, displayed X < ((Soft.twins X).card:ℝ) := by
  have m := Slide.power_motion (r:=1/4) (by norm_num) (by norm_num)
  have f := Slide.power_window (r:=1/4) (c:=0.0556) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [f,m.small,eventually_ge_atTop 2] with X u a x
  obtain ⟨z,l,_⟩ := u
  have b : 0 ≤ log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have e : 1 / (log X) ^ (1/4:ℝ) = Slide.profile (1/4) X := by
    rw [Slide.profile,Real.rpow_neg b,one_div]
  rw [displayed,e,net_eq x a.1 a.2]
  rw [show (2:ℝ)*(1/4)=1/2 by norm_num,←Real.sqrt_eq_rpow,Quartic.rate,lt_div_iff₀ z,
    sub_mul,div_mul_cancel₀ _ z.ne'] at l
  exact l

theorem from_sum (g : ∀ N : ℕ, ∃ X ≥ N, 0 ≤ displayed X) : Shared.Goal := by
  obtain ⟨m,t⟩ := eventually_atTop.mp below
  intro N
  obtain ⟨X,x,p⟩ := g (N+m+1)
  exact Screen.force (by omega) (p.trans_lt (t X (by omega)))

theorem fixed_case {h b u : ℝ} (t : 0 < a) (e : a ≤ 1) (p : 0 ≤ h)
    (l : limit a < u) (v : b < h * Slide.row a - bill a) :
    ∀ᶠ X in atTop, ((candidates a X).card:ℝ) < u * crowd a X ∧
      (h ≤ Quartic.rate a X → b * forecast X < ((Soft.twins X).card:ℝ)) := by
  have m := Quartic.constant t e
  filter_upwards [sheet m,score m,eventually_ge_atTop 4] with X f r x
  obtain ⟨z,i,_⟩ := f
  change 0 < crowd a X at z
  constructor
  · change Quartic.rate a X - limit a < ((Soft.twins X).card:ℝ) / crowd a X at i
    rw [Quartic.rate,lt_div_iff₀ z,sub_mul,div_mul_cancel₀ _ z.ne',decompose t e x] at i
    apply lt_trans _ (mul_lt_mul_of_pos_right l z)
    linarith only [i]
  · intro w
    exact (mul_lt_mul_of_pos_right v (Moving.positive (show 1 < X by omega))).trans (r h p w)

theorem six_per_million :
    ∀ᶠ X in atTop, ((candidates 0.01 X).card:ℝ) < 5.52836 / 1000000 * crowd 0.01 X ∧
      (6 / 1000000 ≤ Quartic.rate 0.01 X →
        0.000000009409 * forecast X < ((Soft.twins X).card:ℝ)) :=
  fixed_case (by norm_num) (by norm_num) (by norm_num)
    percent.2.2.2.2.1 percent.2.2.2.2.2

theorem four_percent :
    ∀ᶠ X in atTop, ((candidates 1 X).card:ℝ) < 0.0371943 * crowd 1 X ∧
      (0.04 ≤ Quartic.rate 1 X → 0.00455 * forecast X < ((Soft.twins X).card:ℝ)) :=
  fixed_case (by norm_num) (by norm_num) (by norm_num)
    benchmark.2.2.2.2.1 benchmark.2.2.2.2.2.2.2

#print axioms fixed_case
#print axioms six_per_million
#print axioms four_percent
#print axioms included
#print axioms net_eq
#print axioms below
#print axioms from_sum
end
end GapTwo.Shape
