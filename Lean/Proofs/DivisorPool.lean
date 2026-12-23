module
public import SwitchPrice

@[expose] public section


/-! Choose k small prime factors of p+2. Each is at least k+3
to keep the cost of omitted local factors bounded independently of k.
Use distinct products for the sieve, ordered tuples for the volume. -/
namespace GapTwo.Pool
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def panel (k X : ℕ) := (Moving.panel k X).filter fun q => k+3 ≤ q
def tuples (k X : ℕ) := Moving.tuples (panel k X) k
def pool (k X : ℕ) := (tuples k X).image Moving.joint
def mass (k X : ℕ) := ∑ Q ∈ pool k X, 1 / (Q:ℝ)
def combined (k X : ℕ) := (pool k X).biUnion fun Q => Cof.rows Q X

variable {k Q X : ℕ}

theorem sub : panel k X ⊆ Moving.panel k X := filter_subset _ _
theorem tuples_sub : tuples k X ⊆ Moving.choices k X :=
  fun _ h => Fintype.mem_piFinset.mpr (fun i => sub (Fintype.mem_piFinset.mp h i))

theorem good (h : Q ∈ pool k X) : 0 < Q ∧ Odd Q ∧ cardFactors Q = k := by
  obtain ⟨v,b,rfl⟩ := mem_image.mp h
  exact Moving.product (Moving.good k X) (tuples_sub b)

theorem tall (h : Q ∈ pool k X) {q : ℕ} (p : q.Prime) (d : q ∣ Q) : k+3 ≤ q := by
  obtain ⟨v,b,rfl⟩ := mem_image.mp h
  obtain ⟨i,_,u⟩ := (p.prime.dvd_finsetProd_iff (g:=v) (S:=univ)).mp d
  have l := Fintype.mem_piFinset.mp b i
  have g := (Moving.good k X _ (sub l)).2
  rw [(Nat.prime_dvd_prime_iff_eq p g).mp u]
  exact (mem_filter.mp l).2

theorem short (k : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ Q ∈ pool k X,
    (Q:ℝ) ≤ (X:ℝ)^(0.00002:ℝ) ∧ 2*Q ≤ X := by
  filter_upwards [Moving.short k] with X b
  intro Q h
  obtain ⟨v,m,rfl⟩ := mem_image.mp h
  exact b v (tuples_sub m)

theorem first (k : ℕ) : ∀ᶠ X : ℕ in atTop, Drift.scale X/4 ≤ ∑ q ∈ panel k X, 1/(q:ℝ) := by
  let A := ∑ q ∈ range (k+3), 1/(q:ℝ)
  filter_upwards [Moving.large k,Drift.scale_limit.eventually (eventually_ge_atTop (4*A))]
    with X t l
  have z : (Moving.panel k X).filter (fun q => ¬ k+3 ≤ q) ⊆ range (k+3) :=
    fun _ m => mem_range.mpr (lt_of_not_ge (mem_filter.mp m).2)
  have u : (∑ q ∈ (Moving.panel k X).filter (fun q => ¬ k+3 ≤ q), 1/(q:ℝ)) ≤ A :=
    sum_le_sum_of_subset_of_nonneg z (fun _ _ _ => by positivity)
  have w := sum_filter_add_sum_filter_not (Moving.panel k X) (fun q => k+3 ≤ q)
    (fun q => 1/(q:ℝ))
  rw [Moving.weight] at t
  rw [panel]
  linarith only [w,u,t,l]

theorem rich (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (Drift.scale X/4)^k ≤ (k:ℝ)^k * mass k X := by
  filter_upwards [first k,Drift.scale_limit.eventually (eventually_ge_atTop 0)]
    with X u l
  refine (pow_le_pow_left₀ (by positivity) u k).trans ?_
  rw [←Moving.mass,mass,Finset.mul_sum]
  have i : ∀ v ∈ Moving.tuples (panel k X) k, Moving.joint v ∈ pool k X :=
    fun _ h => mem_image_of_mem _ h
  rw [←sum_fiberwise_of_maps_to' i (fun q => 1/(q:ℝ))]
  apply sum_le_sum
  intro Q h
  rw [sum_const,nsmul_eq_mul]
  have a := good h
  have b : (tuples k X).filter (fun v => Moving.joint v = Q) ⊆
      (Moving.choices k X).filter (fun v => Moving.joint v ∣ Q) :=
    fun _ m => mem_filter.mpr ⟨tuples_sub (mem_filter.mp m).1,dvd_of_eq (mem_filter.mp m).2⟩
  have g := (card_le_card b).trans ((Moving.multiplicity (Moving.good k X) k a.1.ne').trans
    (Nat.pow_le_pow_left ((Moving.forgotten Q).trans_eq a.2.2) k))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast g) (by positivity)

#print axioms rich
#print axioms tall
end
end GapTwo.Pool
