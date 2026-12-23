module
public import BrunFlowEntries

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def deposit (t : ℕ) (d : ℝ) (f : ℕ → ℝ) (x : ℕ) :=
  (K:ℝ)*((d+f x)*down t x-(d-f x)*up t x)
def value (t x : ℕ) := (K:ℝ)*((t:ℝ)^2*partialSum x+bothPrimes x)

private theorem pay {r n d a b j k u v t s c : ℝ} (pos : 0≤c)
    (step : a+r=b+n) (la : |a| ≤ d) (lb : |b| ≤ d) (f : k ≤ j) (g : u ≤ v)
    (bills : t ≤ c*(s+(n-r)*(j+v)) ∨ t+c*((r-n)*(k+u)) ≤ c*s) :
    t+c*((d+b)*k-(d-b)*v) ≤ c*s+c*((d+a)*j-(d-a)*u) := by
  have e : r-n=b-a := by linarith only [step]
  have z : n-r=a-b := by linarith only [step]
  rcases bills with p|p
  · rw [z] at p
    have A : 0 ≤ d+b := by linarith only [abs_le.mp lb]
    have B := sub_nonneg.mpr (abs_le.mp la).2
    linarith only [p,mul_le_mul_of_nonneg_left f (mul_nonneg pos A),
      mul_le_mul_of_nonneg_left g (mul_nonneg pos B)]
  · rw [e] at p
    have A : 0 ≤ d+a := by linarith only [abs_le.mp la]
    have B := sub_nonneg.mpr (abs_le.mp lb).2
    linarith only [p,mul_le_mul_of_nonneg_left f (mul_nonneg pos A),
      mul_le_mul_of_nonneg_left g (mul_nonneg pos B)]

variable {f : ℕ → ℝ} {d : ℝ}

theorem flow {a n t w : ℕ} (big : 402 ≤ a) (ht : 0<t) (fit : 160*n ≤ w)
    (h : Step f ⟨a,a+w,n⟩) (l : |f a| ≤ d) (r : |f (a+w)| ≤ d) :
    chargeAt t a (a+w) n + deposit t d f (a+w) ≤
      value t (a+w)-value t a + deposit t d f a := by
  have p := monotone ht (show 0<a by omega) (Nat.le_add_right a w)
  have e : value t (a+w)-value t a =
      (K:ℝ)*∑ c ∈ centers a (a+w), earned t c := by
    have u := congrArg (Nat.cast (R:=ℝ)) (payment_step (Nat.le_add_right a w) n)
    rw [Nat.cast_add,Row.moment,Nat.cast_mul,Nat.cast_ofNat] at u
    dsimp only at u
    rw [value,value,earned_sum,←add_block (Nat.le_add_right a w),← u]
    ring
  rw [e]
  apply pay (Nat.cast_nonneg K) h l r p.1 p.2
  rcases le_total (centers a (a+w)).card n with y|y
  · exact Or.inl (too_many big ht fit y)
  · exact Or.inr (too_few big ht y)

theorem add_rows {t : ℕ} (w a : ℕ) (ns : List ℕ) (big : 402 ≤ a) (ht : 0<t)
    (k : Tracks f d (runRows w a ns)) (fit : ∀ n ∈ ns, 160*n ≤ w) :
    (score lanes t (runRows w a ns):ℝ) + deposit t d f (a+w*ns.length) ≤
      value t (a+w*ns.length)-value t a+deposit t d f a := by
  induction ns generalizing a with
  | nil => simp [runRows,score]
  | cons n tail ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm]
    have x := ih (a+w) (by omega) (fun q m => k q (List.mem_cons_of_mem _ m))
      (fun i m => fit i (List.mem_cons_of_mem _ m))
    have u := k ⟨a,a+w,n⟩ (List.mem_cons_self ..)
    have v := flow big ht (fit n (List.mem_cons_self ..)) u.1 u.2.1 u.2.2
    simp only [runRows,score,List.map_cons,List.sum_cons,Nat.cast_add,chargeAt] at x v ⊢
    linarith only [x,v]

theorem telescope {a b t u l h : ℕ} {s : Book} (e : Checked t u s a b l h)
    (ht : 0<t) (k : Tracks f d (expand s)) (fit : Room s) :
    (l:ℝ) + deposit t d f b ≤ value t b - value t a + deposit t d f a := by
  induction e with
  | run eq big =>
    rw [← (paid_book (Checked.run eq big)).1]
    exact add_rows _ _ _ big ht k fit.2
  | join _ _ u v =>
    rw [Nat.cast_add]
    rw [expand] at k
    linarith only [u k.part.1 fit.1,v k.part.2 fit.2]



end
end PrimeWindows.Brun.Running
