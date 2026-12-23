module
public import FactFlow
public import FactSharpFailure

@[expose] public section


namespace TwinPipeline
open FactFlow ShiftTest ShiftTest.Facts Finset

def pool (X : ℕ) := ((Ioc X (2*X)).filter Nat.Prime).filter fun p =>
  (p+2).primeFactorsList.length ≤ 2

def debris (X : ℕ) (L : List ℕ) := ((Ioc X (2*X)).filter fun p =>
  ((p+2).primeFactorsList.length ≤ 2 ∧ ¬ (p+2).Prime) ∧
  p < p.minFac^3 ∧ p.sqrt^2 ≠ p ∧ 2^(p-1) ≡ 1 [MOD p] ∧
  3^(p-1) ≡ 1 [MOD p]).filter fun p =>
    ∀ a ∈ L, p ∣ a ∨ a^(p-1) ≡ 1 [MOD p]

theorem pool_eq (X : ℕ) : pool X = pool23 X := by
  classical
  ext p
  rw [pool, pool23, primes, band, mem_filter]
  conv_rhs => rw [mem_filter]
  rfl

theorem debris_eq (X : ℕ) (L : List ℕ) :
    debris X L = refineAt X L (fun _ => True) := by
  ext p
  simp only [debris, refineAt, productSet, product_iff, atMostTwo, predecessorTest,
    cubeCut, twoBases, passesList, passesBase, band, mem_filter, true_and]
  rfl

def floorCount (X : ℕ) (L : List ℕ) := (pool X).card - (debris X L).card

theorem floor_le {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) : floorCount X L ≤ T X := by
  rw [floorCount, pool_eq, debris_eq]
  have := twin_floor hx L
  omega

theorem floor_complete {X b : ℕ} (hx : 3 ≤ X) (cap : 2*X ≤ b^3) :
    floorCount X (List.range (b+1)) = T X := by
  have c : Covers (List.range (b+1)) b :=
    fun _ _ ha => List.mem_range.mpr (Nat.lt_succ_of_le ha)
  rw [floorCount, pool_eq, debris_eq, refine_exact hx cap c, measured_balance,
      Nat.add_sub_cancel]

def rate (X n : ℕ) : ℚ := (n : ℚ) / X

theorem rate_mono {X a b : ℕ} (h : a ≤ b) : rate X a ≤ rate X b := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

noncomputable def truth (X : ℕ) := rate X (T X)
noncomputable def mix (X : ℕ) : Profile := fun i =>
  rate (looseRows X).card (population X i.val).card

def initial : Report := ⟨0,1,0,fun _ => 1/5⟩

def lower (X : ℕ) (L : List ℕ) (bs : List Offer) :=
  max (run initial bs).lo (rate X (floorCount X L))

def hit (X : ℕ) (L : List ℕ) (bs : List Offer) : Bool :=
  decide (0 < lower X L bs)

def Checked (X : ℕ) (bs : List Offer) := ∀ b ∈ bs, Valid (truth X) (mix X) b

theorem start {X : ℕ} (hx : 3 ≤ X) : Sound (truth X) initial := by
  classical
  have e : (band X).card = X := by rw [band,Nat.card_Ioc]; omega
  have h : T X ≤ X := (card_filter_le _ _).trans e.le
  have pos : 0 < (X : ℚ) := by exact_mod_cast (by omega : 0 < X)
  change 0 ≤ (T X : ℚ) / X ∧ (T X : ℚ) / X ≤ 1
  exact ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast h)⟩

theorem sound {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) {bs : List Offer}
    (ok : Checked X bs) : lower X L bs ≤ truth X := by
  exact max_le (batch (start hx) ok).1.1 (rate_mono (floor_le hx L))

theorem witness {X : ℕ} (hx : 3 ≤ X) {L : List ℕ} {bs : List Offer}
    (ok : Checked X bs) (yes : hit X L bs = true) :
    ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime := by
  have pos := lt_of_lt_of_le (of_decide_eq_true yes) (sound hx L ok)
  apply (count_pos X).mp
  by_contra! h
  simp [truth,rate,Nat.eq_zero_of_le_zero h] at pos

theorem end_to_end {X : ℕ} (hx : 3 ≤ X) (fs gs : List Reading)
    (A B : Finset ℕ) (u v : ℕ) (L M : List ℕ) {bs cs : List Offer}
    (ok : Checked X (bs ++ cs)) :
    overlap (fs ++ gs) A B u v ≤ overlap fs A B u v ∧
    (debris X (L ++ M)).card ≤ (debris X L).card ∧
    Better (truth X) (mix X) (run initial bs) (run initial (bs ++ cs)) ∧
    lower X L bs ≤ lower X (L ++ M) (bs ++ cs) ∧
    lower X (L ++ M) (bs ++ cs) ≤ truth X ∧
    (hit X (L ++ M) (bs ++ cs) = true →
      ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime) := by
  have old := batch (bs := bs) (p := mix X) (start hx)
    (fun b hb => ok b (List.mem_append_left cs hb))
  have next := batch (bs := cs) (p := mix X) old.1
    (fun c hc => ok c (List.mem_append_right bs hc))
  have h : (debris X (L ++ M)).card ≤ (debris X L).card := by
    rw [debris_eq, debris_eq]
    exact card_le_card (sharpen (fun _ ha => List.mem_append_left M ha) _)
  have m : floorCount X L ≤ floorCount X (L ++ M) := Nat.sub_le_sub_left h _
  have app : run initial (bs ++ cs) = run (run initial bs) cs := List.foldl_append
  refine ⟨more_facts fs gs A B u v, h, app.symm ▸ next, ?_, sound hx _ ok, witness hx ok⟩
  rw [lower,lower,app]
  exact max_le_max next.2.1 (rate_mono m)

theorem exact_hit {X b : ℕ} (hx : 3 ≤ X) (cap : 2*X ≤ b^3)
    {bs : List Offer} (ok : Checked X bs) :
    hit X (List.range (b+1)) bs = true ↔
      ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime := by
  refine ⟨witness hx ok, fun pair => decide_eq_true ?_⟩
  have t := (count_pos X).mpr pair
  rw [lower, floor_complete hx cap]
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast t : 0 < (T X : ℚ))
    (by exact_mod_cast (by omega : 0 < X) : 0 < (X : ℚ))) (le_max_right _ _)

def certified (X b : ℕ) (hx : 3 ≤ X) (cap : 2*X ≤ b^3)
    (bs : List Offer) (ok : Checked X bs) :
    {yes : Bool // yes = true ↔
      ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime} :=
  ⟨hit X (List.range (b+1)) bs, exact_hit hx cap ok⟩

def scan (X b : ℕ) (hx : 3 ≤ X) (cap : 2*X ≤ b^3) :=
  certified X b hx cap [] (by simp [Checked])

example : (scan 25 4 (by decide) (by decide)).val = true := by decide +kernel
example : (scan 5 3 (by decide) (by decide)).val = false := by decide +kernel

theorem finish (h : ∀ b : ℕ, ∃ X > b, ∃ L bs, Checked X bs ∧ hit X L bs = true) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  intro b
  obtain ⟨X,hx,L,bs,ok,yes⟩ := h (b+3)
  obtain ⟨p,hp,_,pair⟩ := witness (by omega : 3 ≤ X) ok yes
  exact ⟨p,by omega,pair⟩

#print axioms end_to_end
#print axioms exact_hit
#print axioms finish
end TwinPipeline
