module
public import BrunUpper

@[expose] public section


/-! Keys to the certificate. The partition check starts at the left
boundary, moves to each right boundary, and terminates at the requested
cutoff. The table counts and its first moment are empirical inputs. -/
namespace PrimeWindows.Brun
open Finset

def Covers : ℕ → ℕ → List Row → Prop
  | a,b,[] => a = b
  | a,b,q::qs => q.start = a ∧ Accurate q ∧ Covers q.stop b qs

def moment (qs : List Row) := (qs.map Row.moment).sum
def score (ks : List ℕ) (t : ℕ) (qs : List Row) := (qs.map (Row.score ks t)).sum
def upper (ks : List ℕ) (t : ℕ) (qs : List Row) := (qs.map (Row.upper ks t)).sum

theorem interval_bound {a b : ℕ} {qs : List Row} (h : Covers a b qs)
    (ks : List ℕ) {t : ℕ} (ht : 0 < t) :
    (score ks t qs:ℝ) ≤ (K:ℝ)*((t:ℝ)^2 *
        (partialSum b-partialSum a) + moment qs) ∧
      (K:ℝ)*((t:ℝ)^2 * (partialSum b-partialSum a) + moment qs) ≤ upper ks t qs := by
  induction qs generalizing a with
  | nil =>
    change a = b at h
    subst b
    simp [score,moment,upper]
  | cons q qs ih =>
    obtain ⟨first,accurate,tail⟩ := (show q.start = a ∧ Accurate q ∧ Covers q.stop b qs from h)
    subst a
    obtain ⟨lo,hi⟩ := ih tail
    have w := add_le_add (row_lower accurate ht ks) lo
    have u := add_le_add (row_upper accurate t ks) hi
    simp only [score,moment,upper,List.map_cons,List.sum_cons,Nat.cast_add] at w u ⊢
    constructor <;> linarith only [w,u]

theorem lower_check {a b : ℕ} {qs : List Row} (h : Covers a b qs)
    {ks : List ℕ} {t m c : ℕ} (ht : 0 < t) (hm : moment qs ≤ m)
    (hc : K*m + t^2*c ≤ score ks t qs) :
    (c:ℝ) ≤ K*(partialSum b - partialSum a) := by
  have y : (K:ℝ)*m+(t:ℝ)^2*c ≤ score ks t qs := by exact_mod_cast hc
  have k : (K:ℝ)*moment qs ≤ (K:ℝ)*m :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg K)
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^2 by positivity)
  linarith only [y,k,(interval_bound h ks ht).1]

theorem upper_check {a b : ℕ} {qs : List Row} (h : Covers a b qs)
    {ks : List ℕ} {t m c : ℕ} (ht : 0 < t) (hm : m ≤ moment qs)
    (hc : upper ks t qs ≤ K*m + t^2*c) :
    (K:ℝ)*(partialSum b - partialSum a) ≤ c := by
  have y : (upper ks t qs:ℝ) ≤ (K:ℝ)*m+(t:ℝ)^2*c := by exact_mod_cast hc
  have k : (K:ℝ)*m ≤ (K:ℝ)*moment qs :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg K)
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^2 by positivity)
  linarith only [y,k,(interval_bound h ks ht).2]

#print axioms interval_bound
#print axioms lower_check
#print axioms upper_check

end PrimeWindows.Brun
