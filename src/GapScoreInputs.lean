import GapRetainedLoss

/-! Interface from the two limiting measures and the signed
comparisons to the finite translate tests. All scalar upper bounds
are charged once. The cited analytic estimates are inputs. -/
namespace PrimeWindows.Gap.Schur
open Finset Bare Split Progression
noncomputable section

structure Piece (cap : Row) where
  v : ℝ
  u : ℝ
  f : ℝ
  p : ℝ
  q : ℝ
  x : ℝ
  y : ℝ
  hv : v ∈ Set.Icc 0 cap.v
  hu : u ∈ Set.Icc 0 cap.u
  hf : f ∈ Set.Icc 0 cap.f
  hp : p ∈ Set.Icc 0 cap.p
  hq : q ∈ Set.Icc 0 cap.q
  hx : x^2 ≤ 34*v*p
  hy : y^2 ≤ 34*u*q

theorem linear_term {c : Row} (a : Piece c) : 2*(a.x+a.y) ≤ linear c :=
  mul_le_mul_of_nonneg_left (add_le_add
    (cap a.hv.1 a.hp.1 a.hv.2 a.hp.2 a.hx)
    (cap a.hu.1 a.hq.1 a.hu.2 a.hq.2 a.hy)) (by norm_num)

def join (a : Piece lowRow) (b : Piece grid) : Losses where
  v := a.v+b.v
  u := a.u+b.u
  f := a.f+b.f
  l := 2*(a.x+a.y)+2*(b.x+b.y)
  q := Projection.loss (a.v+b.v) (a.u+b.u) (a.f+b.f)
  v0 := add_nonneg a.hv.1 b.hv.1
  u0 := add_nonneg a.hu.1 b.hu.1
  f0 := add_nonneg a.hf.1 b.hf.1
  vl := add_le_add a.hv.2 b.hv.2
  ul := add_le_add a.hu.2 b.hu.2
  fl := add_le_add a.hf.2 b.hf.2
  lc := add_le_add (linear_term a) (linear_term b)
  qc := le_rfl

structure SourceTerms where
  a : Piece lowRow
  b : Piece grid
  j : ℝ
  vv : ℝ
  vu : ℝ
  uu : ℝ
  finite : ℝ
  sum : ℝ
  err : ℝ
  tail : ℝ
  decomp : 10^6*j ≤ finite+tail
  range : finite ≤ sum+err
  upper : sum ≤ FiniteRows.signed
  pos : 0 ≤ err
  inflation : 0.999999*err ≤ FiniteRows.fees
  rem : tail ≤ FiniteRows.tails
  hvv : vv ≤ 0.9999996643091280721933950
  hvu : 1.0371186296614240941626450 ≤ vu
  huu : uu ≤ 1.2087457078396161907206750

def SourceTerms.mass (t : SourceTerms) : ℝ :=
  let s := join t.a t.b
  t.j+principal t.vv t.vu t.uu+discarded s.v s.u s.f/10^6

def SourceTerms.original (t : SourceTerms) : ℝ :=
  let s := join t.a t.b
  t.j+unaltered s.v s.u s.f/10^6

theorem SourceTerms.prices (t : SourceTerms) :
    t.original ≤ capOld ∧ t.mass ≤ capNew :=
  denominators (join t.a t.b) (FiniteRows.outward t.decomp t.range t.upper t.pos
    t.inflation t.rem) t.hvv t.hvu t.huu

theorem route {H : Finset ℕ} (t : SourceTerms) (s r : Trial H)
    (old : Price.Linked s Price.source) (new : Uses r)
    (p : charged (join t.a t.b)-ε ≤ s.prime) (u : s.total ≤ t.original+ε)
    (q : charged (join t.a t.b)-ε ≤ r.prime) (v : r.total ≤ t.mass+ε) :
    (1+oldRate)*s.total < actual s ∧ (1+newRate)*r.total < actual r ∧
      Price.Forces s oldMass ∧ Price.Forces r newMass := by
  have g : floorP-ε ≤ s.prime := by linarith only [numerator (join t.a t.b),p]
  have h : floorP-ε ≤ r.prime := by linarith only [numerator (join t.a t.b),q]
  have k : s.total ≤ capOld+ε := by linarith only [u,t.prices.1]
  have l : r.total ≤ capNew+ε := by linarith only [v,t.prices.2]
  obtain ⟨m,n⟩ := both_scores g h k l
  exact ⟨m,n,fixed old g k,required ⟨new,h,l⟩⟩

#print axioms linear_term
#print axioms route
end
end PrimeWindows.Gap.Schur
