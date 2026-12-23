module
public import PairPrice

@[expose] public section


namespace Calculator.TwinCharge
open Filter Finset Real PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.SieveDigits PrimeWindows.Benchmark.Overlap
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 2400000


/-! The two cuts of Ibarra, Section 10. These use the printed middle
exponent .211, outside the range of the earlier TwinBins.scales. -/
structure Change where
  orig : Cuts
  next : Cuts
  lower : next.a = orig.a
  mid : next.b = orig.b
  high : next.c = orig.c
  last : next.e = orig.e
  higher : orig.d ≤ next.d

def trial (x : ℕ) : Change :=
  let t := max 1 (x:ℝ)
  have p : 1 ≤ t := le_max_left ..
  have mono {a b : ℝ} : a ≤ b → t^a ≤ t^b := rpow_le_rpow_of_exponent_le p
  let a := t^(0.12313:ℝ)
  let b := t^(0.163:ℝ)
  let c := t^(0.211:ℝ)
  let d := t^(0.24589:ℝ)
  let f := t^(0.264:ℝ)
  let e := t^(0.275:ℝ)
  ⟨⟨a,b,c,d,e,mono (by norm_num),mono (by norm_num),mono (by norm_num),mono (by norm_num)⟩,
   ⟨a,b,c,f,e,mono (by norm_num),mono (by norm_num),mono (by norm_num),mono (by norm_num)⟩,
   rfl,rfl,rfl,rfl,mono (by norm_num)⟩

theorem split_count (m : ℕ) {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    TwinBins.count a c m = TwinBins.count a b m + TwinBins.count b c m := by
  let part (l h : ℝ) := m.primeFactors.filter fun q : ℕ => l ≤ (q:ℝ) ∧ (q:ℝ) < h
  change (part a c).card = (part a b).card + (part b c).card
  have e : part a c = part a b ∪ part b c := by
    ext q
    simp only [part,mem_filter,mem_union]
    constructor
    · rintro ⟨hm,u,v⟩
      rcases lt_or_ge (q:ℝ) b with h | h
      · exact Or.inl ⟨hm,u,h⟩
      · exact Or.inr ⟨hm,h,v⟩
    · rintro (⟨hm,u,v⟩|⟨hm,u,v⟩)
      · exact ⟨hm,u,v.trans_le bc⟩
      · exact ⟨hm,ab.trans u,v⟩
  rw [e,card_union_of_disjoint]
  refine disjoint_left.mpr (fun q h k => ?_)
  exact (mem_filter.mp h).2.2.not_ge (mem_filter.mp k).2.1

theorem change_raw (a b c d k : ℕ) :
    raw a b (c+k) d = raw a b c (k+d) - (k:ℤ) + a*k := by
  unfold raw
  push_cast
  ring

def delta (o r : Cuts) (m : ℕ) :=
  if ∀ q ∈ m.primeFactors, o.a ≤ q then TwinBins.count o.d r.d m else 0

theorem adj (o r : Cuts) (a : r.a = o.a) (b : r.b = o.b) (c : r.c = o.c)
    (e : r.e = o.e) (s : o.d ≤ r.d) (m : ℕ) :
    weight r m = weight o m - (delta o r m:ℤ) +
      TwinBins.count o.a o.b m * delta o r m := by
  unfold weight delta
  rw [a,b,c,e]
  split
  · rw [split_count m o.cd s,split_count m s (r.de.trans_eq e)]
    exact change_raw ..
  · simp


namespace Change
def singles (v : Change) (x : ℕ) :=
  ∑ p ∈ starts x, (delta v.orig v.next (p+2):ℝ)
def pairs (v : Change) (x : ℕ) :=
  ∑ p ∈ starts x, (TwinBins.count v.orig.a v.orig.b (p+2):ℝ) * delta v.orig v.next (p+2)

theorem separate (v : Change) (x : ℕ) :
    signed v.next x = signed v.orig x - v.singles x + v.pairs x := by
  unfold signed singles pairs
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun p _ => ?_)
  rw [adj v.orig v.next v.lower v.mid v.high v.last v.higher]
  push_cast
  rfl

end Change

theorem last (x : ℕ) (h : 1 ≤ x) : (trial x).next.e = (x:ℝ)^(0.275:ℝ) := by
  have g : (1:ℝ) ≤ x := by exact_mod_cast h
  simp only [trial,max_eq_right g]

#print axioms adj
#print axioms Change.separate
