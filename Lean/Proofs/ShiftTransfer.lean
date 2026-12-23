module
public import SieveFusion
public import ErrorPlug

@[expose] public section


/-! A method that survives prime inputs can be used on every translate.
A charge for one erroneous integer pays for at most one start per offset.
No independence of the events at different offsets is required. -/
namespace ShiftTransfer
open SieveKit SieveFusion Finset ShiftTest ShiftTest.Facts

def trial (b : ℕ) : Screen where
  keep n := (List.range (b+1)).all fun d => (divisor d).keep n
  safe p h hp := List.all_eq_true.mpr fun d _ => (divisor d).safe p h hp

def nonsquare : Screen where
  keep n := decide (n.sqrt^2 ≠ n)
  safe _ _ hp := decide_eq_true (keep_prime hp []).2.1

def requireAll (rs : List Screen) : Screen where
  keep n := rs.all fun t => t.keep n
  safe p h hp := List.all_eq_true.mpr fun t _ => t.safe p h hp

/-- A bounded divisibility screen, a square check, and modular powers.
It uses neither a primality oracle nor the label of a nearby number. -/
def cheap (b : ℕ) (bs : List ℕ) : Screen :=
  requireAll (trial b :: nonsquare :: bs.map fermat)

theorem test {b n : ℕ} {bs : List ℕ} :
    (cheap b bs).keep n = true ↔
    (trial b).keep n = true ∧ n.sqrt^2 ≠ n ∧ passesList bs n := by
  simp [cheap,requireAll,nonsquare,List.all_eq_true,passesList,same_test]

theorem thin {n b : ℕ} (lo : 1 < n) (hi : n < (b+1)^3) (non : ¬n.Prime)
    (pass : (trial b).keep n = true) : atMostTwo n := by
  have lb : b < n.minFac := by
    by_contra! small
    have w := List.all_eq_true.mp pass n.minFac (List.mem_range.mpr (by omega))
    have d := Nat.minFac_dvd n
    have h := (Nat.minFac_prime lo.ne').ne_one
    have e : n.minFac ≠ n := fun eq => non (eq ▸ Nat.minFac_prime lo.ne')
    simp [divisor,e,h,d] at w
  exact cube_implies_two lo (hi.trans_le (Nat.pow_le_pow_left lb _))

def errs (s : Screen) (N : ℕ) :=
  (Ioc 3 N).filter fun n => s.keep n = true ∧ ¬n.Prime

def recorded (X : ℕ) (H : Finset ℕ) (f : ℕ → Screen) :=
  (Ioc X (2*X)).filter fun p => ∀ h ∈ H, (f h).keep (p+h) = true

def genuine (X : ℕ) (H : Finset ℕ) :=
  (Ioc X (2*X)).filter fun p => ∀ h ∈ H, (p+h).Prime

theorem preserves {X : ℕ} (hx : 3 ≤ X) (H : Finset ℕ) (f : ℕ → Screen) :
    genuine X H ⊆ recorded X H f := by
  intro p hp
  obtain ⟨w,ok⟩ := mem_filter.mp hp
  have := (mem_Ioc.mp w).1
  exact mem_filter.mpr ⟨w,fun h hm => (f h).safe _ (by omega) (ok h hm)⟩

theorem transfer {X N : ℕ} (hx : 3 ≤ X) {H : Finset ℕ}
    (extent : ∀ h ∈ H, 2*X+h ≤ N) (f : ℕ → Screen) :
    (recorded X H f).card ≤ (genuine X H).card + ∑ h ∈ H, (errs (f h) N).card := by
  let bad := fun h => (errs (f h) N).image fun n => n-h
  have cover : recorded X H f ⊆ genuine X H ∪ H.biUnion bad := by
    intro p hp
    obtain ⟨w,ok⟩ := mem_filter.mp hp
    by_cases good : ∀ h ∈ H, (p+h).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨w,good⟩)
    push Not at good
    obtain ⟨h,hm,he⟩ := good
    have := mem_Ioc.mp w
    have := extent h hm
    exact mem_union_right _ (mem_biUnion.mpr ⟨h,hm,mem_image.mpr
      ⟨p+h,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),ok h hm,he⟩,Nat.add_sub_cancel ..⟩⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (card_biUnion_le).trans (sum_le_sum fun i _ => card_image_le)

def pairCount (X : ℕ) (s : Screen) :=
  (recorded X {0,2} fun _ => s).card

theorem pair_bounds {X : ℕ} (hx : 3 ≤ X) (s : Screen) :
    T X ≤ pairCount X s ∧ pairCount X s ≤ T X + 2*(errs s (2*X+2)).card := by
  have eq : T X = (genuine X {0,2}).card := by
    unfold T genuine
    congr 1
    ext p
    simp [band,Twins]
  rw [eq]
  refine ⟨card_le_card (preserves hx _ _),?_⟩
  have v := transfer (N:=2*X+2) hx (H:={0,2}) (by simp) (fun _ => s)
  simpa [pairCount,two_mul] using v

theorem false_pairs {N b k : ℕ} {bs : List ℕ} (hi : N < (b+1)^3)
    (A : Fixed.Basis k) (covers : ∀ i, A.b i ∈ bs) :
    errs (cheap b bs) N ⊆ Fixed.possible A N := by
  classical
  intro n hm
  obtain ⟨w,ok,bad⟩ := mem_filter.mp hm
  obtain ⟨l,u⟩ := mem_Ioc.mp w
  obtain ⟨f,ns,h⟩ := test.mp ok
  have few := thin (by omega : 1<n) (u.trans_lt hi) bad f
  obtain ⟨q,r,hq,hr,le,eq⟩ := (product_iff (n-2)).mpr
    (by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]; exact ⟨few,bad⟩)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at eq
  have lt := le.lt_of_ne fun e => ns (by rw [← eq,e,Nat.sqrt_eq,sq])
  refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),q,r,hq.one_lt,lt,hr,eq,
    Fixed.period_dvd A (fun i => ?_)⟩
  apply lower_mod hq hr
  rw [eq]
  rcases h (A.b i) (covers i) with d|d
  · rcases (A.prime i).eq_one_or_self_of_dvd _ d with one|pr
    · omega
    exact False.elim (bad (pr.symm ▸ A.prime i))
  exact d

#print axioms pair_bounds
#print axioms transfer
#print axioms false_pairs
end ShiftTransfer
