module
public import StartTrial

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


variable {A : ℕ} {β : ℝ} {d : Data H x} {f : Vec}

def Narrow (φ : Test) := ∀ u, φ.g u ≠ 0 → 2 * (u-1) < 1

theorem narrow_exists : ∃ φ, Narrow φ := by
  obtain ⟨φ,h⟩ := Localize.bump (show 0 < 2 by decide)
  exact ⟨φ,fun u h' => by simpa using (h u h').2⟩

theorem limits (h : Late x) (t : 2*A ≤ x) (w : Narrow φ)
    {n : ℕ} (m : n ∈ activeSet H φ x) : x < n ∧ n+A ≤ 2*x := by
  have r := w (point x n) (mem_filter.mp m).2.2
  have p := h.pos
  have v : (n:ℝ)/x < 3/2 := by unfold point at r;linarith
  have a := (div_lt_iff₀ (by positivity : (0:ℝ)<x)).mp v
  have b : 2*n < 3*x := by exact_mod_cast (show (2:ℝ)*n < 3*x by linarith)
  exact ⟨(mem_Ioc.mp (mem_filter.mp m).1).1,by omega⟩

def bad (H : Finset ℕ) (φ : Test) (x : ℕ) (β : ℝ) :=
  (activeSet H φ x).filter (Reject H x β)

theorem outside {n : ℕ} (a : n ∈ activeSet H φ x) (m : n ∉ bad H φ x β) :
    Clear H (depth β x) n :=
  clear_survivor (shift_clear (mem_filter.mp a).2.1) (fun r => m (mem_filter.mpr ⟨a,r⟩))

theorem rare (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (c : H.card=34) (adm : Admissible H) (early : err (cutoff x) ≤ 1)
    {T : Roots H x} (s : Model T f K β)
    (j : 0 < depth β x) (r : 0 < β) (hb : β ≤ 1/6) :
    energy (bad H φ x β) (densityAt H φ x) (fun n => Erase.full T n f) ≤ 34*boundOne x K L β := by
  have p := pooled_upper (x:=x) (φ:=φ) (f:=fine H x β (fun n => Erase.full T n f))
    adm (fun i _ => eliminate h l u c (fun _ => i) early s j r hb)
  unfold bad energy
  rw [sum_filter]
  simpa only [fine,mul_ite,mul_zero] using p

def scaleCost (K L β : ℝ) := tariff * L * spike K β ^ 2 + 1

theorem scale_pos (K β : ℝ) (a : 0 ≤ L) : 0 < scaleCost K L β :=
  add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg tariff_pos.le a) (sq_nonneg _)) one_pos

theorem control_peak (h : Late x) (hx : 1 < x) (l : Lip φ L)
    (u : ∀ i ∈ H, i ≤ cutoff x) (g : 34 ≤ cutoff x) (size : H.card=34)
    (adm : Admissible H) (t : 2*A ≤ x) (small : ∀ i ∈ H, i ≤ A) (w : Narrow φ)
    {T : Roots H x} (s : Model T f K β) (r : 0 < β)
    (n : ℕ) (m : n ∈ activeSet H φ x) (a : n ∉ bad H φ x β) :
    densityAt H φ x n * (Erase.full T n f)^2 ≤ scaleCost K L β * logWeight x / x := by
  obtain ⟨lt,hi⟩ := limits h t w m
  have e := peak T s.legal h hx size u (h.pos.trans lt)
    (fun i hi' => (Nat.add_le_add_left (small i hi') _).trans hi) r (outside m a)
    f s.bounded s.pos.le
  have q := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at q
  refine (mul_le_mul_of_nonneg_left q (density_pos H φ x n)).trans
    ((mul_le_mul_of_nonneg_right (pooled_cost h g l size adm m) (sq_nonneg _)).trans ?_)
  rw [show tariff * L * logWeight x / x * spike K β ^ 2 =
    tariff * L * spike K β ^ 2 * logWeight x / x by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by unfold logWeight;positivity)) (by positivity)
#print axioms control_peak
#print axioms rare

end
end PrimeWindows.Gap.Frequency
