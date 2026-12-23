module
public import BrunFlowTelescopes

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- The last discrepancy has a separate one-sided bound b. Set b
to zero if the census is known to be exact at the decade endpoint. -/
def Budget (a : ℕ) (s : Book) (d b : ℝ) : Prop :=
  0 ≤ d ∧ 0 ≤ b ∧ ∃ f : ℕ → ℝ, f a = 0 ∧ Tracks f d (expand s) ∧ -b ≤ f (10*a)

theorem Budget.hi {a : ℕ} {s : Book} {d b : ℝ} (h : Budget a s d b) :
    Under a s d := by
  obtain ⟨p,_,f,i,w,_⟩ := h
  exact Margin.under ⟨f,i,w⟩ p

theorem Budget.of_exact {a : ℕ} {s : Book} (k : Census (expand s)) : Budget a s 0 0 :=
  ⟨le_rfl,le_rfl,fun _ => 0,rfl,tracks_exact k,by simp⟩

theorem finish {u v a b l h : ℕ} {s : Book} {f : ℕ → ℝ} {d : ℝ}
    (e : Checked u v s a b l h) (start : |f a| ≤ d) (k : Tracks f d (expand s)) : |f b| ≤ d := by
  induction e with
  | @run a w l h ns _ _ =>
    clear * - start k
    induction ns generalizing a with
    | nil => simpa using start
    | cons n t ih =>
      rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm]
      exact ih (a:=a+w) (k _ (List.mem_cons_self ..)).2.2 (fun q m => k q (List.mem_cons_of_mem _ m))
  | join left right ih it =>
    rw [expand] at k
    exact it (ih start k.part.1) k.part.2

theorem Budget.of_margin {u v a l h : ℕ} {s : Book} {d : ℝ}
    (e : Checked u v s a (10*a) l h) (z : 0 ≤ d) (k : Margin a s d) : Budget a s d d := by
  obtain ⟨f,p,m⟩ := k
  exact ⟨z,z,f,p,m,(abs_le.mp (finish e (by simpa only [p,abs_zero] using z) m)).1⟩

def weightFee (a : ℕ) (d b : ℝ) := (1.473*d+0.886*b)/(a:ℝ)

def Differences (a t : ℕ) : Prop :=
  down t a-up t a-(down t (10*a)-up t (10*a)) ≤ (t:ℝ)^2*(1.473/a) ∧
  0 ≤ down t (10*a) + up t (10*a) ∧
  down t (10*a) + up t (10*a) ≤ (t:ℝ)^2*(0.886/a)

theorem constants : Differences (10^17) first.u ∧ Differences (10^18) second.u := by
  norm_num [Differences,first,second,down,up,level,min_def,max_def]

theorem impact {a t : ℕ} {d b : ℝ} {f : ℕ → ℝ} (start : f a=0) (e : -b ≤ f (10*a))
    (p : 0≤d) (q : 0≤b) (c : Differences a t) :
    deposit t d f a - deposit t d f (10*a) ≤ (K:ℝ)*((t:ℝ)^2 * weightFee a d b) := by
  unfold deposit
  rw [start,←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold weightFee
  rw [add_div,mul_div_right_comm 1.473,mul_div_right_comm 0.886]
  linarith only [mul_le_mul_of_nonneg_right c.1 p,mul_le_mul_of_nonneg_right c.2.2 q,
    mul_le_mul_of_nonneg_right e c.2.1]

theorem invoice_low {a t u l h : ℕ} {s : Book} {d b : ℝ}
    (e : Checked t u s a (10*a) l h)
    (ht : 0<t) (c : Differences a t) (fit : Room s) (budget : Budget a s d b) :
    (l:ℝ) ≤ K*((t:ℝ)^2 * (partialSum (10*a) - partialSum a + weightFee a d b) +
      (↑(bothPrimes (10*a)):ℝ) - bothPrimes a) := by
  obtain ⟨p,q,f,i,k,v⟩ := budget
  have h := telescope e ht k fit
  unfold value at h
  linarith only [h,impact i v p q c]
#print axioms constants


end
end PrimeWindows.Brun.Running
