module
public import GapSystem154

@[expose] public section


/-! Use finite certificates even in ranges where no asymptotic
forecast has a certified starting point. Band errors are type-indexed
by the test and the whole interval, through the rightmost endpoint. -/
namespace PrimeWindows.Benchmark
open ShiftTest ShiftTransfer Finset SieveKit
noncomputable section

variable {x : ℕ}

structure FiniteFeeds (x : ℕ) where
  sum : Bounds Brun.brun
  before : Bounds (Brun.partialSum (x+2))
  after : Bounds (rest (2*x+2))
  tail : Bounds (rest (x+2))
  left : List (Report x)
  right : List (Report (2*x))
  methods : List Method
  updates : List (Window x)
  large : 3 ≤ x

def Table.measured (v : Table x) (a : FiniteFeeds x) : Table x :=
  let u := { v with
    brun := v.brun.merge a.sum
    partialB := v.partialB.merge a.before
    tail := v.tail.merge a.after }
  let w := u.reports a.left a.right a.updates
  let best := Gap.collect w.early w.late w.mass a.large (floorOf w.twins) a.methods a.updates
  let z := w.tails a.tail [best]
  z.reports (a.left.map (Report.feed z.early.few))
    (a.right.map (Report.feed z.late.few)) [best]

theorem Table.measured_retains (v : Table x) (a : FiniteFeeds x) :
    (v.measured a).Retains v := by
  unfold measured
  dsimp only
  apply (Table.retain_reports _ _ _ _).comp
  apply (Table.retain_tails _ _ _).comp
  apply (Table.retain_reports _ _ _ _).comp
  exact ⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,Table.retain_merge _ _⟩

def Table.integrate (v : Table x) (a : FiniteFeeds x) (p : Option (Feeds x)) : Table x :=
  let z := v.measured a
  match p with
  | none => z
  | some f => (z.sweep f).measured a

theorem Table.integrated (v : Table x) (a : FiniteFeeds x) (p : Option (Feeds x)) :
    (v.integrate a p).Retains v := by
  cases p with
  | none => exact v.measured_retains a
  | some f =>
    exact (Table.measured_retains _ a).comp ((Table.sweep_tighter _ f).comp (v.measured_retains a))

#print axioms Table.measured_retains
#print axioms Table.integrated

end
end PrimeWindows.Benchmark

namespace PrimeWindows.Gap.Progression.Pool
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark SingleBase
noncomputable section

variable {x N : ℕ} {t : Screen}

def rate64 (large : 3 ≤ x) (low : 2^4095 ≤ N) (high : N+154 ≤ 2^4097)
    (test : usesTwo t) : Bill ((bandErrors t x (N+154)).card:ℝ) := by
  have inc : bandErrors t x (N+154) ⊆ errs t (N+154) := by
    intro n hn
    obtain ⟨i,h⟩ := mem_filter.mp hn
    have := mem_Ioc.mp i
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),h⟩
  have h : 5*(2:ℝ)^64*((bandErrors t x (N+154)).card:ℝ) ≤ 4*N := by
    exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card inc)).trans
      (PrimeTickets.margin64 test low high)
  exact ⟨N*(4/(5*2^64)),by linarith only [h]⟩

def generalRate {A : ℕ} (large : 3 ≤ x) (high : Pom.Large N)
    (l : 2 ≤ A) (r : (A:ℝ) ≤ Pom.wideRange N) (test : Pom.sees t A) :
    Bill ((bandErrors t x N).card:ℝ) :=
  ⟨Pom.ceiling N (Pom.strongSaving (Pom.third N))/50,
    (le_div_iff₀' (by norm_num)).mpr (wide_band large high l r test).le⟩

def combined {s : Finset ℕ} (v : Table x) (a : FiniteFeeds x) (p : Option (Feeds x))
    (f : ℕ → ℝ) (sub : s ⊆ band x) (top : 2*x+156 ≤ N)
    (skip : Pom.skipsThree t) (sm : Bounds ((near 155 x).card:ℝ)) (rates : Rates)
    (error : Bill ((bandErrors t x N).card:ℝ)) (ts : List Screen)
    (more : List (Bill (charge s f))) : Portion s :=
  ⟨f,offer (v.integrate a p) f a.large sub top skip sm rates error.valid ts more⟩

#print axioms rate64
#print axioms generalRate
#print axioms combined

end
end PrimeWindows.Gap.Progression.Pool
