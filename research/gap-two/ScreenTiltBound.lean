import ScreenOffset

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {X m : ℕ}

def upperCost (X r : ℕ) := ((span X:ℝ)^2 / 2^r + 1/log X)
def excess (X m : ℕ) := upperCost X ((4*m+1)/3)
def loss (X m : ℕ) := upperCost X ((2*m+1)/3)
def netRead (X m : ℕ) := folded X m / forecast X

theorem fold_bounds : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m →
    netRead X m - excess X m ≤ (Soft.twins X).card / forecast X ∧
    (Soft.twins X).card / forecast X ≤ netRead X m + loss X m := by
  filter_upwards [subset_root,relative,eventually_gt_atTop 1] with X s u x m a
  have y : shadow X (2*m) ≤ loss X m * forecast X := u _ _ (by omega)
  have z : shadow X (2*(2*m)) ≤ excess X m * forecast X := u _ _ (by omega)
  have o : 0 ≤ shadow X (2*(2*m)) := by unfold shadow;positivity
  have f := Moving.positive x
  rw [netRead,fold_id,tilt_id (by omega) s]
  have j := shadow_mono X (2*m)
  constructor
  · rw [le_div_iff₀ f,sub_mul,div_mul_cancel₀ _ f.ne']
    linarith only [j,z]
  rw [div_le_iff₀ f,add_mul,div_mul_cancel₀ _ f.ne']
  linarith only [o,y]

theorem grade (g : ∀ N : ℕ, ∃ X ≥ N, ∃ m : ℕ, 0 < m ∧ excess X m < netRead X m) :
    Shared.Goal := by
  obtain ⟨t,h⟩ := eventually_atTop.mp fold_bounds
  intro N
  obtain ⟨X,x,m,a,e⟩ := g (N+t+2)
  have b := (sub_pos.mpr e).trans_le (h X (by omega) m a).1
  rw [lt_div_iff₀ (Moving.positive (by omega : 1 < X)),zero_mul] at b
  exact force (by omega : N ≤ X) b

def loadBits (k b : ℕ) := Nat.clog 2 (k^2 * 2^b)
def toCertify (k b : ℕ) := (3*loadBits k b+2)/4
def toMeasure (k b : ℕ) := (3*loadBits k b)/2
def tolerance (b : ℕ) := 1 / (2:ℝ)^b

theorem cost_iff (k b r : ℕ) :
    ((k:ℝ)^2 / 2^r ≤ tolerance b) ↔ loadBits k b ≤ r := by
  rw [loadBits,Nat.clog_le_iff_le_pow (by decide : 1 < 2),tolerance,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Iff.rfl

theorem fewest (k b m : ℕ) :
    ((k:ℝ)^2 / 2^((4*m+1)/3) ≤ tolerance b ↔ toCertify k b ≤ m) ∧
    ((k:ℝ)^2 / 2^((2*m+1)/3) ≤ tolerance b ↔ toMeasure k b ≤ m) := by
  rw [cost_iff,cost_iff,toCertify,toMeasure]
  omega

#print axioms fold_bounds
#print axioms grade
#print axioms cost_iff
#print axioms fewest
end
end GapTwo.Screen
