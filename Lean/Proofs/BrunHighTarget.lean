module
public import BrunFlowHigh

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open Table19
def Under (a : ℕ) (s : Book) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ f : ℕ → ℝ, f a = 0 ∧ Ahead f d (expand s)

theorem Margin.under {a : ℕ} {s : Book} {d : ℝ} (h : Margin a s d) (z : 0 ≤ d) :
    Under a s d := by
  obtain ⟨f,u,w⟩ := h
  exact ⟨z,f,u,fun q m => ⟨(w q m).1,(abs_le.mp (w q m).2.2).2⟩⟩

def billHigh (s : ℝ) (d e : ℝ) :=
  s + 0.006858296086946209851500326200 +
    2*d/99999999999999999 + 2*e/999999999999999999

private theorem arithmetic {a b c v d e : ℝ}
    (h : 10^30*(b-a)+ (0:ℝ) ≤ 3747791477692434876522459814 +
      d*(10^30*(2/99999999999999999)))
    (k : 10^30*(c-b)+242767641135786986578131721 ≤
      3353272250389561961555998107+e*(10^30*(2/999999999999999999)))
    (l : a ≤ v) : c ≤ billHigh v d e := by
  unfold billHigh;linarith only [h,k,l]

theorem upper_statement {s t : Book} {d e : ℝ}
    (hs : FirstVerified s) (ht : SecondVerified t)
    (X : direct s = (3747791477692434876522459814,0))
    (Yp : direct t = (3353272250389561961555998107,242767641135786986578131721))
    (x : Under (10^17) s d) (y : Under (10^18) t e) :
    brun ≤ common + billHigh (partialSum (10^17)) d e := by
  obtain ⟨p,f,i,u⟩ := x
  obtain ⟨v,g,j,w⟩ := y
  have h := upper_balance hs (by decide) i p u
  have k := upper_balance ht le_rfl j v w
  rw [X] at h
  rw [Yp] at k
  simp only [K,Nat.cast_pow,Nat.cast_zero,Nat.cast_ofNat,ceilingAt] at h k
  have z := arithmetic h k (sub_le_self _ (prefix_nonneg _))
  change finiteRemainder ≤ _ at z
  rw [common,smooth_sum.tsum_eq,smoothPart]
  exact (show ∀ a b c : ℝ, b ≤ c → a ≤ a-b+c by intros;linarith) _ _ _ z

theorem from_counts {d e : ℝ} (x : Under (10^17) dFull0 d) (y : Under (10^18) dFull1 e) :
    brun ≤ common + billHigh (partialSum (10^17)) d e :=
  upper_statement okFull0 okFull1 endpointFull0 endpointFull1 x y

theorem headroom {u v r d e : ℝ} (x : u ≤ 1.834700669442) (z : v ≤ 0.2344526767)
    (c : 0 ≤ e) (b : r ≤ v + billHigh u d e) :
    (10*d+e ≤ 1485526895 → r < 2.0760116452) ∧
    (10*d+e ≤ 526895 → r < 2.07601164223) := by
  unfold billHigh at b
  constructor <;> intro k <;> linarith only [x,z,c,b,k]

theorem upper_target {d e : ℝ} (x : Under (10^17) dFull0 d) (y : Under (10^18) dFull1 e)
    (s : highStart) (t : smoothHi) :
    (10*d+e ≤ 1485526895 → brun < 2.0760116452) ∧
    (10*d+e ≤ 526895 → brun < 2.07601164223) :=
  @headroom (partialSum (10^17)) common brun d e s t y.1 (from_counts x y)
#print axioms upper_target

end
end PrimeWindows.Brun.Running
