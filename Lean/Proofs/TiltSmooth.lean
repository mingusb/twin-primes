module
public import TiltOptimal

@[expose] public section


/-! If a panel misses no prime factor at all, remove one factor.
Every factor it could remove is at most X^(1/4.001). The quotient
must still have a prime factor outside a shorter panel. -/
namespace GapTwo.Tilt
open Strip Strip.Survivor Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def full (X n : ℕ) := cardFactors n ≤ (Tail.hit (sample 4.001 X) n).card
def smooth (X : ℕ) := (primes X).filter (fun p => full X (p+2))
def atoms (X j : ℕ) := (smooth X).filter (fun p => cardFactors (p+2) = j+2)
def width (j : ℕ) := 2*((j:ℝ)+4)

theorem sub {m : ℝ} {X n : ℕ} (p : 0 < n) :
    Tail.hit (sample m X) n ⊆ n.primeFactors := by
  intro q h
  obtain ⟨u,i⟩ := mem_filter.mp h
  exact Nat.mem_primeFactors.mpr ⟨(Thin.panel_good _ _ q u).2,i,p.ne'⟩

theorem cap {m : ℝ} {X n q : ℕ} (p : q ∈ Tail.hit (sample m X) n) :
    (q:ℝ) ≤ height m X := by
  have a : 0 ≤ height m X := by unfold height Thin.cutoff;positivity
  exact ((Barrier.head_iff a).mp (mem_filter.mp p).1).2.1

theorem twice {X n j : ℕ} (x : 1 < X) (y : X < n)
    (h : full X n) (k : cardFactors n = j+2) :
    (Tail.hit (sample (width j) X) n).card ≤ j := by
  have p : 0 < n := by omega
  have eq : Tail.hit (sample 4.001 X) n = n.primeFactors :=
    eq_of_subset_of_card_le (sub p) ((Moving.forgotten n).trans h)
  have a : 0 < width j := by unfold width;positivity
  have b : 1/width j * ((j+2:ℕ):ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ a]
    unfold width
    push_cast
    linarith
  have v := Thin.omitted x b (by positivity) y k.le
  have e : ¬ n.primeFactors ⊆ Tail.hit (sample (width j) X) n := by
    intro f
    exact v.not_ge (h.trans ((card_le_card (subset_of_eq eq)).trans (card_le_card f)))
  obtain ⟨q,i,t⟩ := not_subset.mp e
  have g := cap (eq.symm ▸ i : q ∈ Tail.hit (sample 4.001 X) n)
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp i
  have z := Nat.mul_div_cancel' d
  have u : 0 < n/q := Nat.div_pos (Nat.le_of_dvd p d) pr.pos
  have w : Tail.hit (sample (width j) X) n ⊆ (n/q).primeFactors := by
    intro l c
    obtain ⟨o,f⟩ := mem_filter.mp c
    have r := (Thin.panel_good _ _ l o).2
    have neq : l ≠ q := by rintro rfl;exact t c
    exact Nat.mem_primeFactors.mpr ⟨r,(r.dvd_mul.mp (z.symm ▸ f : l ∣ q * (n/q))).resolve_left
      (fun hq => neq ((Nat.prime_dvd_prime_iff_eq r pr).mp hq)),u.ne'⟩
  have j0 := cardFactors_mul pr.pos.ne' u.ne'
  rw [z,k,cardFactors_eq_one_iff_prime.mpr pr] at j0
  by_contra! c
  have f := eq_of_subset_of_card_le w ((Moving.forgotten _).trans (by omega))
  have bound : ((n/q:ℕ):ℝ) ≤ (height (width j) X)^(cardFactors (n/q)) := by
    apply Thin.capped (by unfold height Thin.cutoff;positivity) u
    intro r hr
    rw [←f] at hr
    exact cap hr
  have xp : 1 ≤ (X:ℝ) := by exact_mod_cast x.le
  have xp' : 0 ≤ (X:ℝ) := by positivity
  have m := mul_le_mul g bound (Nat.cast_nonneg _) (by unfold height Thin.cutoff; positivity)
  rw [←Nat.cast_mul,z,height,height,Thin.cutoff,Thin.cutoff,←Real.rpow_mul_natCast xp',
    ←Real.rpow_add (by linarith : 0 < (X:ℝ))] at m
  refine y.not_ge (Nat.cast_le.mp (m.trans (Real.rpow_le_self_of_one_le xp ?_)))
  rw [show cardFactors (n/q) = j+1 by omega]
  have wj : 1/width j * ((j+1:ℕ):ℝ) ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ a]
    unfold width
    push_cast
    linarith
  linarith only [wj]

#print axioms twice
end
end GapTwo.Tilt
