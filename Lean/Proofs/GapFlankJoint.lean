module
public import GapFrequentRows
public import GapRightFlow

@[expose] public section


/-! The new test admits all old upper bounds, and also accepts bounds
that apply only to isolated starts. Spacing, the joint count and the
finite table compete on the very same subset. -/
namespace PrimeWindows.Gap.Flanks
open Finset Classical Bare Progression Bands Benchmark ShiftTransfer ShiftTest SieveKit
noncomputable section

variable {H S : Finset ℕ} {z : Trial H} {Z R x : ℕ} {p : Policy} {δ ε : ℝ}

def starts (z : Trial H) (Z R : ℕ) :=
  z.s.filter fun n => Clear H Z n ∧ Isolated R n

theorem cheaper (z : Trial H) (Z R : ℕ) : charge z Z R ≤ paid z := by
  apply energy_mono (fun n h => z.measure n (mem_filter.mp h).1)
  intro n hn
  obtain ⟨m,_,t,_⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨m,t⟩

theorem separated {a b : ℕ} (u : Isolated R a) (v : Isolated R b)
    (lt : a < b) (large : 156 ≤ R) : a+(157+R) ≤ b := by
  by_contra bad
  rcases u.2 b v.1.1 (by omega) (by omega) with e|e
  · omega
  have j := u.2 (b+156) v.1.2.1 (by omega) (by omega)
  omega

def seats (x R : ℕ) := (x-1)/(157+R)+1

theorem capacity (sub : S ⊆ band x) (iso : ∀ n ∈ S, Isolated R n)
    (large : 156 ≤ R) : S.card ≤ seats x R := by
  let f := fun n : ℕ => (n-(x+1))/(157+R)
  have inj : Set.InjOn f S := by
    have ord (a : ℕ) (i : a ∈ S) (b : ℕ) (j : b ∈ S) (lt : a < b) : f a < f b := by
      have k := separated (iso a i) (iso b j) lt large
      have l := (inside.mp (sub i)).1
      have t := Nat.div_le_div_right
        (c := 157+R) (show (a-(x+1))+(157+R) ≤ b-(x+1) by omega)
      rw [Nat.add_div_right _ (by omega : 0 < 157+R)] at t
      exact t
    intro a i b j eq
    rcases lt_trichotomy a b with l|e|l
    · exact ((ord a i b j l).ne eq).elim
    · exact e
    exact ((ord b j a i l).ne eq.symm).elim
  have fit : S.image f ⊆ range (seats x R) := by
    intro n hn
    obtain ⟨a,h,rfl⟩ := mem_image.mp hn
    have m := inside.mp (sub h)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show a-(x+1) ≤ x-1 by omega)))
  simpa only [card_image_of_injOn inj,card_range] using card_le_card fit

theorem same (S : Finset ℕ) (h : ∀ n ∈ S, Isolated R n) :
    PrimeWindows.Gap.charge S (fun _ => 1) = S.card := by
  unfold PrimeWindows.Gap.charge
  have t (i) (m : i ∈ S) : (1:ℝ)*toll i = 1 := by rw [toll,ite_eq_left (h i m).1,one_mul]
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul,mul_one]

def load (T P V : ℝ) (x R : ℕ) := min (room156 T P V) (seats x R:ℝ)

theorem combine (r : Measured p δ ε x)
    (sub : z.s ⊆ band x) {a : ℕ} (modulo : ∀ n ∈ z.s, n%14640915779490 = a)
    (large : 3 ≤ x) (v : Table x) (u : Bounds ((primes x).card:ℝ))
    (t : Bounds ((near 1000000 x).card:ℝ)) (wide : 156 ≤ R)
    {B : ℝ} (pos : 0 ≤ B) (cap : ∀ n ∈ starts z Z R, z.ρ n*z.y n^2 ≤ B) :
    charge z Z R ≤ min (paid z) (B*load t.hi u.hi v.twins.lo x R) := by
  have s : starts z Z R ⊆ z.s := filter_subset _ _
  have k (n) (h : n ∈ starts z Z R) := (mem_filter.mp h).2.2
  have a1 := r.one_cost (s.trans sub) (fun n h => modulo n (s h))
    (B:=1) (f:=fun _ => 1) zero_le_one (fun _ _ => le_rfl) large v u t
  rw [same _ k,one_mul] at a1
  have price : ((starts z Z R).card:ℝ) ≤ load t.hi u.hi v.twins.lo x R :=
    le_min a1 (by exact_mod_cast capacity (s.trans sub) k wide)
  refine le_min (cheaper ..) ?_
  have bill := price_bad (ρ:=z.ρ) (d:=z.y) cap
  rw [mul_comm B]
  exact bill.trans (mul_le_mul_of_nonneg_right price pos)

structure Witness (z : Trial H) (Z R : ℕ) where
  M : ℕ
  L : ℕ
  B : Finset ℕ
  g : ℕ → ℝ
  U : ℝ
  ok : Setup z B 156 R Z M L
  score : Schur.Ready z
  incl : B ⊆ z.s
  approx : energy z.s z.ρ (fun n => z.y n-g n) ≤ tol
  small : energy B z.ρ g ≤ tol
  pos : 0 ≤ U
  cap : ∀ n ∈ z.s, n ∉ B → z.ρ n * g n ^ 2 ≤ U
  loss : Guard.waste 156 R Z M L * U ≤ tol

theorem solve (src : LocalScores) (fit : Fit H)
    (policy : Policy) (d : 0 < δ) (e : 0 < ε)
    (supply : ∀ k, ∃ x ≥ k, Measured policy δ ε x →
      ∃ (z : Trial H) (Z R : ℕ), Nonempty (Witness z Z R) ∧
      z.s ⊆ band x ∧ charge z Z R ≤ Schur.newMass) : RecursWithin 154 := by
  by_contra no
  obtain ⟨b,sep⟩ := separation no
  obtain ⟨t,m⟩ := measured src no policy d e
  obtain ⟨x,l,a⟩ := supply (t+b)
  obtain ⟨w,Y,r,⟨i⟩,s,c⟩ := a (m x (by omega))
  have high : ∀ n ∈ w.s, b < n :=
    fun n h => (show b ≤ x by omega).trans_lt (inside.mp (s h)).1
  exact (i.ok.local_mass fit sep high i.score i.g i.incl i.approx i.small
    i.pos i.cap i.loss).not_ge c

#print axioms cheaper
#print axioms capacity
#print axioms combine
#print axioms solve
end
end PrimeWindows.Gap.Flanks
