module
public import GapSchur

@[expose] public section


/-! All numbers in the new border and the change to the first
principal block are exact decimals. The three comparisons hold for
every choice of the original probes, including signed ones. -/
namespace PrimeWindows.Gap.Schur
open Bare.Price
noncomputable section

def change : Head :=
  ⟨-0.00000023207485,-0.00000299065489,0.00001020643568⟩

def fresh : Border :=
  ⟨-0.96457477361645,-0.06495518595152,0.25183210018004,0.12726129342133,
    112.97512396165612,-63.63667133683568,111.32950908279616⟩

def minus (m : Border) (j : ℝ) : Border :=
  ⟨m.a+j,m.b,m.c,m.d-j,m.e-j,m.f,m.g+j⟩

def guard : ℝ := 0.000000000000001
def price : ℝ := 1.013366659

def pays (m n : Border) (h : Head) :=
  good m ∧ good n ∧
  (residual n (plus h ⟨(scaled m).a/det m,(scaled m).b/det m,(scaled m).c/det m⟩)).safe

theorem zero_check : pays source fresh (plus change ⟨-guard,0,0⟩) := by
  norm_num [pays,good,residual,Head.safe,plus,change,guard,scaled,det,source,fresh]

theorem single_check : pays (minus source 1) (minus fresh 1) change := by
  norm_num [pays,good,residual,Head.safe,plus,change,scaled,det,minus,source,fresh]

theorem pair_check : pays (minus source 1) (minus fresh 2)
    (plus change ⟨price-1,0,1⟩) := by
  norm_num [pays,good,residual,Head.safe,plus,change,scaled,det,minus,price,source,fresh]

def Base (w x y : ℝ) :=
  (∀ u v, 0 ≤ w+border source x y u v) ∧
    ∀ u v, signed x y u v ≤ w+border source x y u v

def weight (w x y u v : ℝ) := w+change.eval x y+border fresh x y u v

theorem signed_base {w x y : ℝ} (ok : Base w x y) :
    ∀ u v, 0 ≤ w-(x^2-y^2)+border (minus source 1) x y u v := by
  intro u v
  have s := ok.2 u v
  simp only [border,minus,signed] at s ⊢
  linarith only [s]

theorem compare {w x y : ℝ} (ok : Base w x y) (u v : ℝ) :
    guard*x^2 ≤ weight w x y u v ∧
    signed x y u v ≤ weight w x y u v ∧
    2*signed x y u v-weight w x y u v ≤ price*x^2 := by
  obtain ⟨a,b,c⟩ := zero_check
  obtain ⟨d,e,f⟩ := single_check
  obtain ⟨i,j,k⟩ := pair_check
  have r := transfer a b c ok.1 u v
  have s := transfer d e f (signed_base ok) u v
  have t := transfer i j k (signed_base ok) u v
  simp only [weight,border,minus,Head.eval,plus,signed] at r s t ⊢
  exact ⟨by linarith only [r],by linarith only [s],by linarith only [t]⟩

#print axioms zero_check
#print axioms single_check
#print axioms pair_check
#print axioms compare
end
end PrimeWindows.Gap.Schur
