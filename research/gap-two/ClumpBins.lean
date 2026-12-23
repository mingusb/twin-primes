import ClumpPayment

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open Strip.Triple (atLog band band_mem)
variable {X m q j n v : ℕ}

def endpt (v j n : ℕ) : ℝ := (j:ℝ)/8 + (n:ℝ)/(8*v)
def window (X v i : ℕ) := band X (endpt v 1 i) (endpt v 1 (i+1))
def batch (X v j n : ℕ) := stock X j (endpt v j n)

theorem window_mem {x : ℝ} (a : 1/8 < x) (b : x ≤ endpt v 1 n) :
    ∃ i < n, endpt v 1 i < x ∧ x ≤ endpt v 1 (i+1) := by
  induction n with
  | zero => simp [endpt] at a b; exact (a.not_ge b).elim
  | succ n ih =>
    by_cases d : x ≤ endpt v 1 n
    · obtain ⟨i,u,w⟩ := ih d
      exact ⟨i,by omega,w⟩
    · exact ⟨n,by omega,lt_of_not_ge d,b⟩

theorem peel (h : m ∈ batch X v (j+1) n) (a : q ∈ m.primeFactors) :
    ∃ i < n, q ∈ window X v i ∧ m/q ∈ batch X v j (n-i) := by
  obtain ⟨u,s,t,d,e⟩ := mem_filter.mp h
  obtain ⟨r,p,l,b,_,z,w,y⟩ := factor s t a
  have k : cardFactors (m/q) = j := by omega
  have g := log_low p b
  rw [k] at g
  have l1 : atLog X q ≤ endpt v 1 n := by
    unfold endpt at e ⊢
    push_cast at e ⊢
    linarith only [e,g,w]
  obtain ⟨i,lt,L,R⟩ := window_mem y l1
  refine ⟨i,lt,band_mem.mpr ⟨r,L,R⟩,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨p,(Nat.div_le_self _ _).trans (mem_Icc.mp u).2⟩,l,b,k,?_⟩⟩
  unfold endpt at L e ⊢
  rw [Nat.cast_sub lt.le,sub_div]
  push_cast at L e
  linarith only [L,w,e]

def cut (X v j n : ℕ) := (range n).sigma fun i => window X v i ×ˢ batch X v j (n-i)

def marks (X v j n : ℕ) := (batch X v (j+1) n).sigma Nat.primeFactors

theorem action (X v j n : ℕ) :
    ∃ k : Strip.Pair → (Σ _ : ℕ, ℕ × ℕ), ∀ b ∈ marks X v j n, k b ∈ cut X v j n ∧
      (k b).2.1 = b.2 ∧ (k b).2.1 * (k b).2.2 = b.1 := by
  have a : ∀ b ∈ marks X v j n, ∃ i ∈ cut X v j n,
      i.2.1 = b.2 ∧ i.2.1 * i.2.2 = b.1 := by
    rintro ⟨m,q⟩ h
    obtain ⟨t,f⟩ := mem_sigma.mp h
    obtain ⟨i,u,b,z⟩ := peel t f
    exact ⟨⟨i,(q,m/q)⟩,mem_sigma.mpr ⟨mem_range.mpr u,mem_product.mpr ⟨b,z⟩⟩,
      rfl,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp f).2.1⟩
  choose! k p using a
  exact ⟨k,p⟩

#print axioms window_mem
#print axioms peel
#print axioms action
end
end GapTwo.Clump
