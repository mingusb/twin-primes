import GapRate

/-! Convert the number of good translates to distinct prime starts.
There are at most 34 choices for the location of the first prime. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section
open Benchmark

theorem translate_data {n m x : ℕ} {H : Finset ℕ} {R : ℕ → Prop}
    (h : n ∈ translates H m x R) :
    n ∈ Ioc x (2*x) ∧ interval m x n ∧ R n ∧ 1 < (hits H n).card :=
  mem_filter.mp h

theorem starts_ratio {x : ℕ} (hx : 312 ≤ x) (R : ℕ → Prop) :
    (translates h34 2 x R).card ≤ 34*(near 156 x).card := by
  let f := fun i : ℕ => (near 156 x).image fun p => p-i
  have sub : translates h34 2 x R ⊆ h34.biUnion f := by
    intro n hn
    obtain ⟨_,w,_,h⟩ := mem_filter.mp hn
    obtain ⟨i,mi,j,mj,lt,p,q⟩ := two_hits h
    have u := data34.2.2.2.1 _ mj
    obtain ⟨low,high⟩ := w
    have m : n+i ∈ near 156 x := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,p,n+j,by omega,by omega,q⟩
    exact mem_biUnion.mpr ⟨i,mi,mem_image.mpr ⟨n+i,m,by omega⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ i ∈ h34, (f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ h34, (near 156 x).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by rw [sum_const,smul_eq_mul,data34.1]

theorem prime_starts {R : ℕ → Prop} (src : Family h34 2 R) :
    ∃ c > (0:ℝ), ∃ k, ∀ x ≥ k, AtRate c x (near 156 x).card := by
  obtain ⟨c,pos,k,h⟩ := translate_count src data34.1 (by decide)
  refine ⟨c/34,by positivity,max 312 k,fun x hx => ?_⟩
  have z := (h x (by omega)).mono (starts_ratio (by omega : 312 ≤ x) R)
  unfold AtRate at *
  push_cast at z
  linarith only [z]

theorem each_fiber {H : Finset ℕ} {m p a : ℕ} (pos : 0 < m) (fit : Fit H)
    (src : Family H m (fun n => n ≡ a [MOD p])) (no : ¬RecursWithin 154) :
    ∃ c > (0:ℝ), ∃ k, ∀ x ≥ k, AtRate c x (fiber m x p a).card := by
  obtain ⟨c,l,k,h⟩ := translate_count src fit.1 pos
  obtain ⟨b,hb⟩ := separation no
  refine ⟨c,l,max k b,fun x hx => ?_⟩
  apply (h x (by omega)).mono
  apply card_le_card
  intro n hn
  obtain ⟨i,w,r,z⟩ := translate_data hn
  have g := endpoints fit hb ((le_of_max_le_right hx).trans_lt w.1) z
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨i,w,g⟩,r⟩

def AllClasses : Prop := ∀ H, Fit H → ∀ p a, Nat.Prime p → good H p a →
  ∀ m, 0 < m → Family H m (fun n => n ≡ a [MOD p])

theorem rate_or_short (src : AllClasses) {p a m : ℕ}
    (hp : p.Prime) (big : 73 ≤ p) (lo : ¬p ∣ a) (hi : ¬p ∣ a+156)
    (pos : 0 < m)
    (cheap : ∀ c > (0:ℝ), ∀ k, ∃ x ≥ k, ((fiber m x p a).card:ℝ)*logWeight x < c*x) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨H,fit,tag⟩ := Progression.cover hp big lo hi
  obtain ⟨c,l,k,h⟩ := each_fiber pos fit (src H fit p a hp tag m pos) no
  obtain ⟨x,hx,v⟩ := cheap c l k
  exact v.not_ge (h x hx)

#print axioms prime_starts
#print axioms each_fiber
#print axioms rate_or_short
end
end PrimeWindows.Gap.Bare
