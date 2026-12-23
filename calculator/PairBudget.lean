import PairedResidues

namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600

/-- For a fixed lower bound on each off-centre bin the obstruction is
quadratic in the first class size. Concavity reduces 47 cases to two. -/
theorem endpoints {n m t j : ℤ} (small : 3*t ≤ m) (lo : 2 ≤ j) (hi : j ≤ 48)
    (p : 9025*m < 188*n + 8839*t) (q : 2401*m < 50*n + 2353*t) :
    (97-j)^2*m < (2*(97-j)-j)*n + ((97-j)^2-j*(97-j)+j^2)*t := by
  have r := mul_nonneg (sub_nonneg.mpr small)
    (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
  have u := mul_le_mul_of_nonneg_left (show 1 ≤ 188*n + 8839*t-9025*m by omega)
    (sub_nonneg.mpr hi)
  have v := mul_le_mul_of_nonneg_left (show 1 ≤ 50*n + 2353*t-2401*m by omega)
    (sub_nonneg.mpr lo)
  linarith only [u,v,r]

theorem crowded {n m t a u v b c : ℕ} (sm : a+u+v ≤ m) (low : t ≤ u)
    (asc : u ≤ v) (small : 3*t ≤ m) (p : 9025*m < 188*n + 8839*t)
    (q : 2401*m < 50*n + 2353*t) (cost : 96*m+1 < 2*n + 94*t)
    (cap : b+c ≤ 97) (nonempty : 1 ≤ b)
    (left : n ≤ b*a+c*v) (right : n ≤ b*u+c*a) :
    b = 1 ∧ 0 < c ∧ c ≤ 96 := by
  have dense : 49 ≤ c := by
    by_contra! e
    rcases le_total u a with h|h
    · have f := Nat.mul_le_mul_right u cap
      have g := Nat.mul_le_mul_right (a-u) e
      rw [Nat.mul_sub,Nat.mul_sub] at g
      nlinarith
    · have f := Nat.mul_le_mul_right a cap
      have g := Nat.mul_le_mul_right (v-a) e
      rw [Nat.mul_sub,Nat.mul_sub] at g
      nlinarith
  have one : b = 1 := by
    by_contra! ne
    have y : (n:ℤ) ≤ (b:ℤ)*a+(97-b:ℤ)*v := by
      have l : (n:ℤ) ≤ (b:ℤ)*a+c*v := by exact_mod_cast left
      exact l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by omega) (by positivity)))
    have x : (n:ℤ) ≤ (b:ℤ)*u+(97-b:ℤ)*a := by
      have l : (n:ℤ) ≤ (b:ℤ)*u+c*a := by exact_mod_cast right
      exact l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by omega) (by positivity)))
    have l := mul_le_mul_of_nonneg_left y (show 0 ≤ (97-b:ℤ) by omega)
    have r := mul_le_mul_of_nonneg_left x (show 0 ≤ (97-b:ℤ)-b by omega)
    have f : 0 ≤ (97-b:ℤ)^2-b*(97-b:ℤ)+(b:ℤ)^2 := by
      nlinarith [sq_nonneg (97-2*(b:ℤ)),sq_nonneg (b:ℤ)]
    have g := mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ u by omega) f
    have s := mul_le_mul_of_nonneg_left (show (a:ℤ)+u+v ≤ m by omega) (sq_nonneg (97-b:ℤ))
    have bad := endpoints (j:=(b:ℤ)) (m:=m) (n:=n) (t:=t) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    linarith only [bad,l,r,g,s]
  omega

theorem no_cover {n m t : ℕ} {F : Finset ℕ} {r : Z3} (hr : r ≠ 0)
    (zero : 0 ∈ F) (safe : SafePair (range (3*n)) F r)
    (total : (part F 0).card + (part F r).card + (part F (-r)).card ≤ m)
    (low : t ≤ (part F r).card) (asc : (part F r).card ≤ (part F (-r)).card)
    (small : 3*t ≤ m) (p : 9025*m < 188*n + 8839*t)
    (q : 2401*m < 50*n + 2353*t) (cost : 96*m+1 < 2*n + 94*t) :
    False := by
  have pos : 0 < n := by omega
  let I := range (3*n)
  let J := part I 0 ∪ part I r
  obtain ⟨B,bs,hb,cover⟩ := greedy J F zero
  have cap := safe B bs hb
  have pair : (part B 0).card+(part B r).card ≤ 97 := by
    rw [← card_union_of_disjoint (apart hr.symm), ← pair_split bs]
    exact cap
  have zn : 0 ∈ J := mem_union_left _ (mem_part.mpr ⟨mem_range.mpr (by omega),Nat.cast_zero⟩)
  have zb : 0 ∈ part B 0 := by
    obtain ⟨⟨b,d⟩,m,e⟩ := mem_image.mp (cover zn)
    change b+d=0 at e
    have t : b=0 := by omega
    exact mem_part.mpr ⟨t ▸ (mem_product.mp m).1,Nat.cast_zero⟩
  have cy := split_cover bs 0 (subset_union_left.trans cover)
  have cx := split_cover bs r (subset_union_right.trans cover)
  rw [zero_sub] at cy
  rw [sub_self] at cx
  have d := (plenty n 0).trans (budget_sums cy)
  have f := (plenty n r).trans (budget_sums cx)
  obtain ⟨b,c,lim⟩ := crowded total low asc small p q cost pair (card_pos.mpr ⟨0,zb⟩) d f
  have eq : part B 0 = {0} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr zb) (by rw [b,card_singleton])
  rw [eq,sums_zero] at cy cx
  have sub : part B r ⊆ part I r := by
    intro i hi
    have k := (union_subset (part_le I 0) (part_le I r)) (bs (mem_part.mp hi).1)
    exact mem_part.mpr ⟨k,(mem_part.mp hi).2⟩
  have z := reflect_y hr pos zero safe sub (card_pos.mp c) cx cy (by omega)
  have w := Nat.mul_le_mul_right (part F (-r)).card lim
  omega

theorem by_bins {E : ℕ → Prop} (input : Counts.MeetsAll 50 E)
    {L n m t : ℕ} (fit : 6*n ≤ L+2)
    (credits : (allowed E L).card ≤ m → ∀ r : Z3, r ≠ 0 → t ≤ (part (allowed E L) r).card)
    (small : 3*t ≤ m) (p : 9025*m < 188*n + 8839*t)
    (q : 2401*m < 50*n + 2353*t) (cost : 96*m+1 < 2*n + 94*t) :
    m ≤ Tally E 0 L := by
  by_contra! h
  let D := allowed E L
  have bd : D.card ≤ m := (restrict L).trans h
  obtain ⟨r,nz,apart',le,join⟩ := choose_side D
  have low := credits bd r nz
  refine no_cover nz (mem_insert_self 0 _) ?_ (join.le.trans bd) low le small p q cost
  intro B inside free
  have e := avoiding fit (inside.trans (union_subset
    (part_le (range (3*n)) 0) (part_le (range (3*n)) r))) free
  have g : B ⊆ B.filter fun i : ℕ => (i:Z3) ≠ -r := by
    intro i hi
    refine mem_filter.mpr ⟨hi,?_⟩
    rcases mem_union.mp (inside hi) with v|v
    · rw [(mem_part.mp v).2]
      exact (neg_ne_zero.mpr nz).symm
    · rw [(mem_part.mp v).2]
      exact apart'
  exact (card_le_card g).trans (capped input e (-r))


theorem paired_bound {E : ℕ → Prop} (input : Counts.MeetsAll 50 E)
    {L n m t : ℕ} (fit : 6*n ≤ L+2) (room : 141*m ≤ L/2)
    (credits : t ≤ bins (L/2-141*m) (L/2-138*m))
    (small : 3*t ≤ m) (p : 9025*m < 188*n + 8839*t)
    (q : 2401*m < 50*n + 2353*t) (cost : 96*m+1 < 2*n + 94*t) :
    m ≤ Tally E 0 L := by
  apply by_bins input fit _ small p q cost
  exact fun bd _ nz => credits.trans (occupied input bd room nz)

/-- The same four lists can be used at every larger cutoff. -/
theorem paired_million {E : ℕ → Prop} (input : Counts.MeetsAll 50 E)
    {L : ℕ} (large : 1000000 ≤ L) : 3507 ≤ Tally E 0 L := by
  have p : 3507 ≤ Tally E 0 1000000 :=
    paired_bound input (n:=166667) (t:=37) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  apply p.trans
  apply card_le_card
  intro i hi
  obtain ⟨m,e⟩ := mem_filter.mp hi
  obtain ⟨l,r⟩ := mem_Ioc.mp m
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,e⟩

/-- A linear lower bound on the number of occupied entries in each bin.
The loss here pays for all seven floor roundings. -/
theorem rounded_bins {L m : ℕ} (room : 141*m ≤ L/2) :
    81*L ≤ 30030*bins (L/2-141*m) (L/2-138*m) + 22764*m + 140029 := by
  have aux (a b : ℕ) :
      68*a+13*b ≤ 15015*bins a b + 69974 := by
    unfold bins
    omega
  have h := aux (L/2-141*m) (L/2-138*m)
  omega

def floor50 (L : ℕ) := (500*L-376000)/142529

theorem all_paired {E : ℕ → Prop} (input : Counts.MeetsAll 50 E) (L : ℕ) :
    floor50 L ≤ Tally E 0 L := by
  let m := floor50 L
  by_cases h : m = 0
  · exact h.le.trans (Nat.zero_le _)
  have goal : 142529*m + 376000 ≤ 500*L := by unfold m floor50 at *;omega
  have room : 141*m ≤ L/2 := by omega
  let t := min (m/3) (bins (L/2-141*m) (L/2-138*m))
  have ep := rounded_bins room
  apply paired_bound input (n:=(L+2)/6) (m:=m) (t:=t) (by omega) room (min_le_right ..)
  · exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans (Nat.mul_div_le m 3)
  all_goals unfold t; omega


section
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
/-- Lists already forced at m = 3509. Membership can be checked by
divisibility tests with no assumption that a given gap occurs. -/
def inSeed (i : ℕ) : Prop := ¬3 ∣ i ∧
    ((i ≤ 5231 ∧ (77 ∣ i ∨ 455 ∣ i ∨ 715 ∣ i)) ∨ (i ≤ 15758 ∧ 385 ∣ i))

instance (i : ℕ) : Decidable (inSeed i) := by unfold inSeed; infer_instance

variable {E : ℕ → Prop} (input : Counts.MeetsAll 50 E)
  (cost : (allowed E 1000000).card ≤ 3509)
include input cost

theorem seed_mem {i : ℕ} (good : inSeed i) : i ∈ allowed E 1000000 := by
  rcases good with ⟨off,⟨le,d|d|d⟩|⟨le,d⟩⟩
  · exact shift77 input off d (by omega)
  · exact shift455 input off d (by omega)
  · exact shift715 input off d (by omega)
  · exact shift385 input off d (by omega)

theorem extra77 {i : ℕ} (U : Finset ℕ) (old : ∀ u ∈ U, inSeed u)
    (fit : 141*(3509 + price i U) + i ≤ 500000 + 141*U.card)
    (off : ¬3 ∣ i) (dv : 77 ∣ i) : i ∈ allowed E 1000000 := by
  have h := smaller_price (t:=i) (D:=allowed E 1000000) (U:=U)
      (fun j hj => seed_mem input cost (old j hj))
  apply net77 input off dv
  omega

theorem forced_more {i : ℕ} (ok : inSeed i ∨ i = 5236 ∨ i = 5467 ∨ i = 5698 ∨ i = 5621) :
    i ∈ allowed E 1000000 := by
  rcases ok with h|rfl|rfl|rfl|rfl
  · exact seed_mem input cost h
  · exact extra77 input cost [308, 10780].toFinset (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact extra77 input cost [154, 10780, 1001, 11935].toFinset (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact extra77 input cost [539, 11935, 616, 10780, 1694, 13090, 1771, 9625].toFinset (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact extra77 input cost [77, 11165, 1078, 12320, 1232, 10010].toFinset (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem new_bin (r : Z3) (nz : r ≠ 0) : 39 ≤ (part (allowed E 1000000) r).card := by
  have enough (S : Finset ℕ) (cnt : 39 ≤ S.card)
      (ok : ∀ i ∈ S, (i : Z3) = r ∧ (inSeed i ∨ i = 5236 ∨ i = 5467 ∨ i = 5698 ∨ i = 5621)) :
      39 ≤ (part (allowed E 1000000) r).card := by
    apply cnt.trans
    exact card_le_card (fun i hi =>
      mem_part.mpr ⟨forced_more input cost (ok _ hi).2,(ok _ hi).1⟩)
  rcases (show ∀ t : Z3, t ≠ 0 → t = 1 ∨ t = 2 from by decide) r nz with rfl|rfl
  · exact enough [154, 385, 616, 715, 847, 910, 1078, 1309, 1540, 1771, 2002, 2233, 2275, 2464, 2695, 2860, 2926, 3157, 3388, 3619, 3640, 3850, 4081, 4312, 4543, 4774, 5005, 5236, 5467, 5698, 6160, 7315, 8470, 9625, 10780, 11935, 13090, 14245, 15400].toFinset (by decide +kernel) (by decide +kernel)
  · exact enough [77, 308, 455, 539, 770, 1001, 1232, 1430, 1463, 1694, 1820, 1925, 2156, 2387, 2618, 2849, 3080, 3185, 3311, 3542, 3575, 3773, 4004, 4235, 4466, 4550, 4697, 4928, 5159, 5390, 5621, 6545, 7700, 8855, 10010, 11165, 12320, 13475, 14630].toFinset (by decide +kernel) (by decide +kernel)

omit cost in
theorem net_count : 3509 ≤ Tally E 0 1000000 := by
  exact by_bins input (n:=166667) (t:=39) (by decide)
    (fun bd r nr => new_bin input bd r nr) (by decide) (by decide) (by decide) (by decide)

omit cost in
theorem net_million {L : ℕ} (large : 1000000 ≤ L) : 3509 ≤ Tally E 0 L := by
  apply (net_count input).trans
  apply card_le_card
  intro i hi
  obtain ⟨m,e⟩ := mem_filter.mp hi
  obtain ⟨l,r⟩ := mem_Ioc.mp m
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,e⟩

end
#print axioms net_million
#print axioms paired_million
#print axioms all_paired
end
end PrimeWindows.Gap.Extract.Modular.Triad
