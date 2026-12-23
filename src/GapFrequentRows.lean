import GapFrequent

/-! A single interface ties a distributional input to the size, density,
six-multiple and smoothness results. The input does not assume a theorem
on the number of successful translates or on their spacing. -/
namespace PrimeWindows.Gap.Flanks
open Bare Guard Finset Classical Progression Extract
noncomputable section

def pointCap (q : Scale) := cap q.k q.A q.G
def radius (D : ℕ) (K : ℝ) (q : Scale) :=
  width D K (pointCap q) (Price.freeMass/16)

theorem radius_pos (D : ℕ) {K : ℝ} (k : 0 < K) (q : Scale) : 0 < radius D K q :=
  width_pos D k (cap_pos q.coef q.weight _) (by norm_num [Price.freeMass])

/-- All choices other than x, the truncation levels and the samples
are fixed in advance. No bound on the number of extra primes is assumed. -/
def Samples (H : Finset ℕ) : Prop :=
  ∃ (D : ℕ) (K : ℝ) (q : Scale), 0 < K ∧
    ∀ B, ∃ x : ℕ, B < x ∧ 1 < x ∧
      (D:ℝ)+1 ≤ radius D K q * Real.log x ∧
      ∃ (Z M L : ℕ) (z : Trial H) (v : Price.FullSample q x z),
        Setup z v.loss.removed D ⌊radius D K q * Real.log x⌋₊ Z M L ∧
        max 140 D ≤ Z ∧ Real.log x ≤ K*Real.log Z ∧
        L ≤ 3*x ∧ (M:ℝ)^4 * Real.log x ^ 35 ≤ x ∧
        (∀ n ∈ z.s, x < n ∧ n+D ≤ 2*x) ∧
        3*(2*v.loss.C*v.loss.L^2)*q.η^2 + v.loss.E ≤ Price.freeMass/16

def Universal : Prop := ∀ H : Finset ℕ, H.card = 34 → Admissible H → Samples H

theorem frequent {H : Finset ℕ} (size : H.card = 34) (s : Samples H) :
    Meets Follows H := by
  obtain ⟨D,K,q,k,h⟩ := s
  let c := radius D K q
  have u : 0 < c := radius_pos D k q
  let b := Price.fullRate q
  have p : 0 < b := Price.fullRate_pos q
  let goal := fun (a : ℕ × ℕ) (x : ℕ) =>
      AtRate (b/1156) x (before (a.2-a.1) x ⌊c * Real.log x⌋₊).card
  have r (B : ℕ) : ∃ x > B, ∃ a ∈ pairs H, goal a x := by
    obtain ⟨x,w,hx,l,Z,M,L,z,v,a,cut,comp,span,tail,span',half⟩ := h B
    let R := ⌊c * Real.log x⌋₊
    have bound : (R:ℝ) ≤ c * Real.log x :=
      Nat.floor_le (mul_nonneg u.le (Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x)).le)
    have g := Guard.fits a.depth cut k hx comp span tail (cap_pos q.coef q.weight q.k)
      (by norm_num [Price.freeMass] : 0 < Price.freeMass/16) l bound
    have m := Setup.isolated_count v a hx half g
    refine ⟨x,w,choose (R:=R) size a.small ?_ m p (by omega)⟩
    intro n hn
    obtain ⟨pa,_,t⟩ := mem_filter.mp hn
    obtain ⟨ns,two⟩ := mem_filter.mp pa
    have z0 := a.depth
    have lo : Z+R < n := a.late n ns
    exact ⟨(span' n ns).1,(span' n ns).2,by omega,two,t⟩
  obtain ⟨a,m,v⟩ := infinite_choice _ _ r
  obtain ⟨s',lt⟩ := mem_filter.mp m
  obtain ⟨i,j⟩ := mem_product.mp s'
  exact ⟨_,i,_,j,lt,c,u,b/1156,by positivity,v⟩

theorem capture (s : Universal) : Captures Follows :=
  fun H size a => frequent size (s H size a)

theorem package (s : Universal) :
    Star Follows 181 ∧ 5555 ≤ Tally Follows 0 1000000 ∧
    (∀ q : ℕ, 0 < q → ∃ j ∈ Icc 1 54, Follows (q*(6*j))) ∧
    (∀ r D, Smooth.Fits r D → ∃ d ≤ D, Smooth.Regular r d ∧ Follows d) := by
  have c := capture s
  refine ⟨transfer c,(many_multiples c 1000000).1,fun _ t => cover_six c t,?_⟩
  rintro r D ⟨H,m⟩
  obtain ⟨a,ha,b,hb,lt,y⟩ := c H m.size m.misses
  have e := Smooth.condition m ha hb lt
  exact ⟨_,e.1,e.2,y⟩

#print axioms frequent
#print axioms package
end
end PrimeWindows.Gap.Flanks
