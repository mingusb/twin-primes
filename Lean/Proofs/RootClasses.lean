module
public import RootAtom

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Error propagation for products of local factors. The single residue
class estimate is used for every modulus, including the original one. -/
variable (s : Finset ℕ) (w : ℕ → ℝ)

def sample (m a : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ s with n ≡ a [MOD m], w n * f n

theorem split {p : ℕ} {y : ℕ → ℝ} {m : ℝ} (h : Row p y m)
    (M a : ℕ) (f : ℕ → ℝ) :
    ∃ i j : ℕ, ∃ A B C : ℝ,
    sample s w M a (fun n => y n * f n) =
      A*sample s w M a f + B*sample s w M a (fun n => mark p i n * f n) +
      C*sample s w M a (fun n => mark p j n * f n) ∧
      m = A+B/p+C/p ∧ |A|+|B|+|C| ≤ 8 := by
  obtain ⟨i,j,A,B,C,hv,u,z⟩ := h
  refine ⟨i,j,A,B,C,?_,u,z⟩
  simp only [sample,hv,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

theorem crt {M p : ℕ} (h : M.Coprime p) (hp : 1 ≤ p)
    (a i : ℕ) (f : ℕ → ℝ) :
    ∃ b, sample s w M a (fun n => mark p i n * f n) =
      sample s w (M*p) b f := by
  let r := p*i-i
  have z : r+i ≡ 0 [MOD p] := by
    have l : i ≤ p*i := Nat.le_mul_of_pos_left _ hp
    rw [show r+i = p*i from Nat.sub_add_cancel l]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨b,u,v⟩ := Nat.chineseRemainder h a r
  refine ⟨b,?_⟩
  simp only [sample,sum_filter]
  apply sum_congr rfl
  intro n _
  have e : n ≡ b [MOD M*p] ↔ n ≡ a [MOD M] ∧ p ∣ n+i := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul h,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun t => ⟨t.1.trans u,((t.2.trans v).add_right i).trans z⟩,
      fun t => ⟨t.1.trans u.symm,
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl i) (t.2.trans z.symm)).trans v.symm⟩⟩
  by_cases q : n ≡ a [MOD M] <;> by_cases t : p ∣ n+i <;> simp [mark,e,q,t]

theorem combine {A B C u v z X Q : ℝ} (p M : ℕ)
    (t : |A|+|B|+|C| ≤ 8)
    (e : |u-X/M| ≤ Q) (g : |v-X/(↑M*↑p)| ≤ Q) (k : |z-X/(↑M*↑p)| ≤ Q) :
    |A*u+B*v+C*z - (A+B/p+C/p)*X/M| ≤ 8*Q := by
  rw [show A*u+B*v+C*z - (A+B/p+C/p)*X/M =
    A*(u-X/M)+B*(v-X/(↑M*↑p))+C*(z-X/(↑M*↑p)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ |A| * Q+|B| * Q+|C| * Q := by gcongr
    _ = (|A|+|B|+|C|)*Q := by ring
    _ ≤ 8*Q := mul_le_mul_of_nonneg_right t ((abs_nonneg _).trans e)

theorem localize {E : ℝ} (d : ∀ M : ℕ, 0 < M → ∀ a, |sample s w M a (fun _ => 1)-1/M| ≤ E)
    (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (H : ∀ p ∈ P, p.Prime ∧ Row p (f p) (m p))
    (M a : ℕ) (h : 0 < M) (c : ∀ p ∈ P, M.Coprime p) :
    |sample s w M a (fun n => ∏ p ∈ P, f p n) - (∏ p ∈ P, m p)/M| ≤ 8^P.card*E := by
  induction P using Finset.induction_on generalizing M a with
  | empty => simpa using d M h a
  | @insert p P np ih =>
    obtain ⟨hp,l⟩ := H p (mem_insert_self ..)
    have v := c p (mem_insert_self ..)
    have r := fun q (u : q ∈ P) => H q (mem_insert_of_mem u)
    have cp := fun q (u : q ∈ P) => c q (mem_insert_of_mem u)
    have cq (q : ℕ) (u : q ∈ P) : (M*p).Coprime q :=
      Nat.coprime_mul_iff_left.mpr ⟨cp q u,(Nat.coprime_primes hp (r q u).1).mpr
        (fun e => np (e.symm ▸ u))⟩
    simp only [prod_insert np,card_insert_of_notMem np,pow_succ']
    rw [mul_assoc 8]
    obtain ⟨i,j,A,B,C,z,me,k⟩ := split s w l M a (fun n => ∏ q ∈ P, f q n)
    obtain ⟨b,b1⟩ := crt s w v hp.pos a i (fun n => ∏ q ∈ P, f q n)
    obtain ⟨t,t1⟩ := crt s w v hp.pos a j (fun n => ∏ q ∈ P, f q n)
    rw [z,me,b1,t1]
    have y := fun u => ih r (M*p) u (Nat.mul_pos h hp.pos) cq
    simp only [Nat.cast_mul] at y
    exact combine p M k (ih r M a h cp) (y b) (y t)
#print axioms localize

end
end PrimeWindows.Gap.RootBasis
