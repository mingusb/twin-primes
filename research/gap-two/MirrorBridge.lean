import MirrorUniform

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

/-- The cutoff can depend on the interval. The lower bound is required
arbitrarily far out, not on a prescribed finite collection of intervals. -/
theorem implication {θ a : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) (i : 0 < a)
    (g : ∀ N : ℕ, ∃ X ≥ N, ∃ D : ℕ, 1 ≤ D ∧ (D:ℝ) ≤ (X:ℝ)^θ ∧
      a*forecast X ≤ (log X)^j * surplus D X) : Shared.Goal := by
  obtain ⟨X₀,k⟩ := eventually_atTop.1 (exact_exchange t s j i)
  intro N
  obtain ⟨X,l,D,_,d,w⟩ := g (X₀+N+1)
  have a := (k X (by omega) D d).1 w
  rw [zero_mul] at a
  obtain ⟨p,m⟩ := card_pos.mp (Nat.cast_pos.mp
    (pos_of_mul_pos_right a (pow_nonneg (log_natCast_nonneg X) j)))
  obtain ⟨u,y⟩ := mem_filter.mp m
  obtain ⟨z,r⟩ := mem_filter.mp u
  exact ⟨p,lt_of_le_of_lt (by omega) (mem_Ioc.mp z).1,r,y⟩

theorem stable {θ ε : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D E : ℕ, (D:ℝ) ≤ (X:ℝ)^θ → (E:ℝ) ≤ (X:ℝ)^θ →
      (log X)^j * |surplus D X - surplus E X| ≤ ε * forecast X := by
  filter_upwards [below t s j (half_pos e)] with X h D E v w
  have a := abs_sub_le (surplus D X) (↑(Soft.twins X).card) (surplus E X)
  rw [abs_sub_comm (↑(Soft.twins X).card) (surplus E X)] at a
  linarith only [mul_le_mul_of_nonneg_left a (pow_nonneg (log_natCast_nonneg X) j),h D v,h E w]

def moment0 (D : ℕ) := ∑ d ∈ odds D, (moebius d:ℝ) * (d.totient:ℝ)⁻¹
def moment1 (D : ℕ) := ∑ d ∈ odds D, (moebius d:ℝ) * (d.totient:ℝ)⁻¹ * log d
def exposure (X : ℕ) := ∑ p ∈ primes X, (log ((p+2:ℕ):ℝ))⁻¹

theorem two_totals (D X : ℕ) :
    funds D X = moment0 D * (primes X).card - moment1 D * exposure X := by
  rw [funds,moment0,moment1,Finset.sum_mul,Finset.sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [shareOf,div_eq_mul_inv,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ←Finset.mul_sum,exposure]
  ring

theorem direct (D X : ℕ) :
    longBill D X + reserve X < shortBill D X ↔ 0 < (Soft.twins X).card := by
  have h := precise D X
  rw [←Nat.cast_pos (α := ℝ)]
  constructor <;> intro g <;> linarith only [h,g]

#print axioms implication
#print axioms stable
#print axioms two_totals
#print axioms direct
end
end GapTwo.Mirror
