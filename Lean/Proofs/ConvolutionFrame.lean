module
public import ConvolutionResidue

@[expose] public section


namespace Calculator.Convolution
open Finset Real Calculator.Switching
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200

/-- Upper endpoints U and V may cut smaller intervals. The product
is cut to (N/2,N] after the two prime variables have been chosen. -/
structure Window where
  U : ℕ
  V : ℕ
  N : ℕ
  P : Finset ℕ
  Q : Finset ℕ
  small : ∀ p ∈ P, p.Prime ∧ U < 2*p ∧ p ≤ U
  large : ∀ r ∈ Q, r.Prime ∧ V < 2*r ∧ r ≤ V
  height : U*V ≤ 4*N

namespace Window
variable (w : Window)

def keep (b : ℕ × ℕ) := b.1 < b.2 ∧ w.N < 2*compress b ∧ compress b ≤ w.N

instance (b : ℕ × ℕ) : Decidable (w.keep b) := by unfold keep;infer_instance

def frames := (w.P ×ˢ w.Q).filter w.keep
def targets := w.frames.image compress
def low (p : ℕ) := max p (w.N/(2*p))
def high (p : ℕ) := w.N/p
def slice (p : ℕ) := w.Q ∩ Ioc (w.low p) (w.high p)

theorem lawful {b : ℕ × ℕ} (h : b ∈ w.frames) : Ordered b := by
  obtain ⟨e,f⟩ := mem_filter.mp h
  obtain ⟨s,t⟩ := mem_product.mp e
  exact ⟨(w.small _ s).1,(w.large _ t).1,f.1⟩

theorem valid {p : ℕ} (hp : p ∈ w.P) (r : ℕ) :
    w.keep (p,r) ↔ r ∈ Ioc (w.low p) (w.high p) := by
  have t := (w.small p hp).1.pos
  simp only [keep,compress,mem_Ioc,low,high,max_lt_iff,
    Nat.div_lt_iff_lt_mul (show 0 < 2*p by positivity),Nat.le_div_iff_mul_le t]
  rw [show r*(2*p)=2*(p*r) by ring,mul_comm r p,and_assoc]

theorem partition (f : ℕ → ℝ) :
    ∑ m ∈ w.targets, f m = ∑ p ∈ w.P, ∑ r ∈ w.slice p, f (p*r) := by
  rw [targets,← sum_pairs w.frames (fun _ => w.lawful) f,frames,sum_filter,sum_product]
  refine sum_congr rfl fun p hp => ?_
  have s : w.slice p = w.Q.filter (fun r => r ∈ Ioc (w.low p) (w.high p)) := by
    ext; simp [slice]
  rw [s,sum_filter]
  exact sum_congr rfl fun r _ => by simp only [w.valid hp,compress]

theorem count : w.P.card ≤ w.U := by
  have h : w.P ⊆ Ioc 0 w.U := by
    intro p hp
    exact mem_Ioc.mpr ⟨(w.small p hp).1.pos,(w.small p hp).2.2⟩
  simpa using card_le_card h

theorem product {m : ℕ} (h : m ∈ w.targets) :
    w.N < 2*m ∧ m ≤ w.N ∧ ∀ l : ℕ, l.Prime → l ∣ m → w.U < 2*l := by
  obtain ⟨⟨p,r⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨a,b,c⟩ := (mem_filter.mp hp).2
  have e := (w.small _ (mem_product.mp (mem_filter.mp hp).1).1).2.1
  have v := w.lawful hp
  refine ⟨b,c,fun l hl hd => ?_⟩
  rcases hl.dvd_mul.mp hd with f|f
  · rw [(Nat.prime_dvd_prime_iff_eq hl v.1).mp f]; exact e
  · rw [(Nat.prime_dvd_prime_iff_eq hl v.2.1).mp f]
    exact e.trans (Nat.mul_lt_mul_of_pos_left a (by decide))



end Window
end
end Calculator.Convolution
