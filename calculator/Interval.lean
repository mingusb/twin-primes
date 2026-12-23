import GapSlotLimit
import GapWheel34

/-!
A finite count in one residue class. We count together the tests on
positions n₀ + q i. Each prime has a small set of admissible phases.
The arithmetic verifier keeps a bit at position 14i for a possible i.
Taking the integer modulo 16383 counts those bits when fewer than
16383 positions are considered. No native-decide oracle is used.
-/
namespace Calculator.Interval
open PrimeWindows PrimeWindows.Gap Flanks Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400000

def lane (n : ℕ) := (2^(14*n)-1)/16383

theorem lane_add (n : ℕ) : lane (n+1) = 2^(14*n) + lane n := by
  have h : 0 < (2:ℕ)^(14*n) := by positivity
  unfold lane
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  rw [show (2:ℕ)^(14*n) * 2^14 - 1 =
        2^(14*n) - 1 + 16383 * 2^(14*n) by omega, Nat.add_mul_div_left _ _ (by decide)]
  exact Nat.add_comm ..

theorem lane_lt (n : ℕ) : lane n < 2^(14*n) :=
  (Nat.div_le_self ..).trans_lt (Nat.sub_lt (by positivity) (by decide))

theorem high_bit {a n : ℕ} (lo : a < 2^n) :
    2^n + a = 2^n ||| a := by
  simpa using Nat.two_pow_add_eq_or_of_lt lo 1

theorem one_bit (a n : ℕ) :
    a &&& (2^n) = if a.testBit n then 2^n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : n = i
  · subst i; cases e : a.testBit n <;> simp [e]
  · split <;> simp [h]

def visible (a n : ℕ) := (Finset.range n).filter fun i => a.testBit (14*i) = true

theorem count_bits (a n : ℕ) :
    (a &&& lane n) % 16383 = (visible a n).card % 16383 := by
  induction n with
  | zero => norm_num [lane,visible]
  | succ n ih =>
    rw [lane_add, high_bit (lane_lt n), Nat.and_or_distrib_left, one_bit]
    unfold visible at *
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases bit : a.testBit (14*n) = true
    · rw [ite_eq_left bit,ite_eq_left bit,← high_bit (Nat.and_le_right.trans_lt (lane_lt n)),
        Finset.card_insert_of_notMem (by simp)]
      have one : (2:ℕ)^(14*n) % 16383 = 1 := by
        rw [pow_mul,Nat.pow_mod]
        norm_num
      rw [Nat.add_mod,one,ih,Nat.add_comm 1,← Nat.add_mod_mod]
      simp [Nat.add_mod]
    · simpa [bit] using ih

theorem count_cap {s : Finset ℕ} {a n : ℕ} (hn : n < 16383)
    (inside : s ⊆ range n) (kept : ∀ t ∈ s, a.testBit (14*t) = true) :
    s.card ≤ (a &&& lane n) % 16383 := by
  have high : (visible a n).card < 16383 := by
    apply lt_of_le_of_lt (Finset.card_le_card (filter_subset _ _))
    simpa using hn
  rw [count_bits,Nat.mod_eq_of_lt high]
  exact Finset.card_le_card fun t h => mem_filter.mpr ⟨inside h,kept t h⟩

def spread : List ℕ → ℕ
  | [] => 0
  | i::xs => (1 <<< (14*i)) ||| spread xs

theorem spread_keeps {i : ℕ} {v : List ℕ} (hi : i ∈ v) :
    (spread v).testBit (14*i) = true := by
  induction v with
  | nil => simp at hi
  | cons j tail ih =>
    rw [spread,Nat.testBit_or]
    rcases List.mem_cons.mp hi with h|h
    · subst i; simp [Nat.shiftLeft_eq]
    · simp [ih h]

def tile (p a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 =>
    let b := tile p a k
    b ||| (b <<< (14*(p*2^k)))

theorem tile_keeps {p a k i : ℕ} (lo : i < p*2^k)
    (ok : a.testBit (14*(i%p)) = true) : (tile p a k).testBit (14*i) = true := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,mul_one] at lo
    simpa only [tile,Nat.mod_eq_of_lt lo] using ok
  | succ k ih =>
    rw [pow_succ,← mul_assoc] at lo
    simp only [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : i < p*2^k
    · simp [ih h ok]
    have sub : i-p*2^k < p*2^k := by omega
    have eq : (i-p*2^k)%p = i%p := by
      conv => rhs; rw [← Nat.sub_add_cancel (Nat.le_of_not_lt h)]
      simp
    have v := ih sub (by rw [eq];exact ok)
    rw [Nat.mul_sub] at v
    simp [v, show 14*i ≥ 14*(p*2^k) by omega]

def marks := [0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,
   110,116,122,126,132,140,144,146,150,152,156]

def clearAt (p b : ℕ) : Bool := marks.all fun h => (b+h)%p != 0
def phases (p : ℕ) := (List.range p).filter (clearAt p)
def baseBits (q p b : ℕ) :=
  spread ((List.range p).filter fun t => clearAt p (b+q*t))
def masks (q p k : ℕ) := (phases p).map fun b => tile p (baseBits q p b) k

theorem base_keeps {Z b q i p : ℕ} (pr : p.Prime) (small : p ≤ Z)
    (ok : Clear h34 Z (b+q*i)) :
    (baseBits q p (b%p)).testBit (14*(i%p)) = true := by
  apply spread_keeps
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt i pr.pos),?_⟩
  apply List.all_eq_true.mpr
  intro h hh
  have pass : (b%p+q*(i%p)+h)%p = (b+q*i+h)%p := by
    rw [← Nat.mod_add_mod (b%p+q*(i%p)),Nat.mod_add_mod b,← Nat.add_mod_mod b,
      Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  simp only [bne_iff_ne,ne_eq,pass]
  exact fun eq => ok h (List.mem_toFinset.mpr hh) p pr small (Nat.dvd_of_mod_eq_zero eq)

theorem matching {Z b q n p k : ℕ} (pr : p.Prime) (small : p ≤ Z)
    (width : n ≤ p*2^k) (first : Clear h34 Z b) :
    ∃ a ∈ masks q p k, ∀ i < n, Clear h34 Z (b+q*i) → a.testBit (14*i) = true := by
  have h : b%p ∈ phases p := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ pr.pos),List.all_eq_true.mpr ?_⟩
    intro t ht
    simp only [bne_iff_ne,ne_eq,Nat.mod_add_mod]
    exact fun eq => first t (List.mem_toFinset.mpr ht) p pr small (Nat.dvd_of_mod_eq_zero eq)
  exact ⟨_, List.mem_map_of_mem (f:=fun x => tile p (baseBits q p x) k) h,
    fun i hi ho => tile_keeps (hi.trans_le width) (base_keeps pr small ho)⟩

/-- One test per choice of admissible phases. The accumulator starts
at lane n, and each intersection only clears bits. -/
def verify (limit : ℕ) : List (List ℕ) → ℕ → Bool
  | [], acc => decide (acc % 16383 ≤ limit)
  | xs::xss, acc => xs.all fun x => verify limit xss (acc &&& x)

def menu (q k : ℕ) (ps : List ℕ) := ps.map fun p => masks q p k

theorem sound {Z b q n k lim acc : ℕ} {ps : List ℕ} {s : Finset ℕ}
    (small : n < 16383) (start : Clear h34 Z b)
    (ok : ∀ t ∈ s, Clear h34 Z (b+q*t)) (sub : s ⊆ range n)
    (valid : ∀ p ∈ ps, Nat.Prime p ∧ p ≤ Z ∧ n ≤ p*2^k)
    (check : verify lim (menu q k ps) (acc &&& lane n) = true)
    (kept : ∀ t ∈ s, acc.testBit (14*t) = true) :
    s.card ≤ lim := by
  induction ps generalizing acc with
  | nil =>
    have cap : (acc &&& lane n) % 16383 ≤ lim := of_decide_eq_true check
    exact (count_cap small sub kept).trans cap
  | cons p ps ih =>
    obtain ⟨pr,bound,len⟩ := valid p (by simp)
    obtain ⟨mask,mem,pass⟩ := matching (q:=q) pr bound len start
    have h : verify lim (menu q k ps) ((acc &&& lane n) &&& mask) = true :=
      List.all_eq_true.mp (show (masks q p k).all
        (fun a => verify lim (menu q k ps) ((acc &&& lane n) &&& a)) = true from check) _ mem
    rw [Nat.and_assoc,Nat.and_comm (lane n),← Nat.and_assoc] at h
    apply ih (acc:=acc &&& mask) (fun p m => valid p (List.mem_cons_of_mem _ m)) h
    intro t ht
    simp only [Nat.testBit_and,kept t ht,pass t (Finset.mem_range.mp (sub ht)) (ok t ht),Bool.and_self]

theorem in_class {S : Finset ℕ} {Z q n k a x lim : ℕ} {ps : List ℕ}
    (pos : 0 < q) (small : n < 16383) (wide : lengthAt x q ≤ n)
    (sub : S ⊆ ShiftTest.band x) (ok : ∀ i ∈ S, Clear h34 Z i)
    (modulo : ∀ i ∈ S, i%q=a)
    (valid : ∀ p ∈ ps, Nat.Prime p ∧ p ≤ Z ∧ n ≤ p*2^k)
    (check : verify lim (menu q k ps) (lane n) = true) :
    S.card ≤ lim := by
  rcases S.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  obtain ⟨b,f,split,inside⟩ := same_period pos sub modulo ne
  -- same_period need not choose an element as origin. Shift to the
  -- smallest index in the actual image, which is an admitted phase.
  let u := (S.image f).min' (ne.image f)
  have hu : u ∈ S.image f := Finset.min'_mem _ _
  obtain ⟨i,hi,ru⟩ := Finset.mem_image.mp hu
  let g : ℕ → ℕ := fun j => f j-u
  have row (j) (hj : j ∈ S) : j = i+q*g j := by
    have le : u ≤ f j := Finset.min'_le _ _ (Finset.mem_image_of_mem f hj)
    change j = i+q*(f j-u)
    rw [split i hi,ru,add_assoc,← mul_add,Nat.add_sub_of_le le]
    exact split j hj
  have gsub : S.image g ⊆ range n := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _)
      ((mem_range.mp (inside (mem_image_of_mem f hj))).trans_le wide))
  have gok (t) (ht : t ∈ S.image g) : Clear h34 Z (i+q*t) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rw [← row j hj]
    exact ok _ hj
  have inj : Set.InjOn g S := by
    intro j hj t ht same
    exact (row j hj).trans ((congrArg (fun r => i+q*r) same).trans (row t ht).symm)
  rw [← Finset.card_image_of_injOn inj]
  have init : (2^(14*n)-1) &&& lane n = lane n := by
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lane_lt n)]
  apply sound (acc:=2^(14*n)-1) small (ok i hi) gok gsub valid (by rw [init];exact check)
  intro t ht
  have ht' := mem_range.mp (gsub ht)
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

theorem mask_cap {S : Finset ℕ} {Z q r n k a x lim : ℕ} {ps : List ℕ}
    (w : WheelCap h34 Z q r) (small : n < 16383) (wide : lengthAt x q ≤ n)
    (sub : S ⊆ ShiftTest.band x) (ok : ∀ i ∈ S, Clear h34 Z i)
    (modulo : ∀ i ∈ S, i%qstep=a)
    (valid : ∀ p ∈ ps, Nat.Prime p ∧ p ≤ Z ∧ n ≤ p*2^k)
    (check : verify lim (menu q k ps) (lane n) = true) :
    S.card ≤ lim*r := by
  apply le_trans _ (Nat.mul_le_mul_left lim (w.bound S ok a modulo))
  apply Finset.card_le_mul_card_image_of_maps_to (f:=(·%q)) (fun _ h => mem_image_of_mem _ h)
  intro b _
  exact in_class w.pos small wide ((filter_subset _ _).trans sub)
    (fun i hi => ok i (mem_filter.mp hi).1) (fun _ m => (mem_filter.mp m).2) valid check

end Calculator.Interval
