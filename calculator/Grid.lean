import Mathlib.Logic.Equiv.Fin.Basic

/-!
An enumeration of Cartesian grids. A digit is an index in the arithmetic
progression of values on its control. The last coordinate varies fastest.
The select predicate can encode any further validation or pin restriction.
-/
namespace Calculator.Grid

def size : List ℕ → ℕ
  | [] => 1
  | n :: ns => n * size ns

def Point : List ℕ → Type
  | [] => Unit
  | n :: ns => Fin n × Point ns

def index : (ns : List ℕ) → Point ns ≃ Fin (size ns)
  | [] => show Unit ≃ Fin 1 from
      ⟨fun _ => 0, fun _ => (),fun _ => rfl,fun i => Subsingleton.elim _ i⟩
  | n::ns => show Fin n × Point ns ≃ Fin (n * size ns) from
      (Equiv.prodCongr (Equiv.refl _) (index ns)).trans finProdFinEquiv

theorem step (n : ℕ) (ns : List ℕ) (i : Fin n) (s : Point ns) :
    ((index (n::ns)) (show Point (n::ns) from (i,s))).val =
      ((index ns) s).val + size ns*i.val := by
  exact finProdFinEquiv_apply_val (i,index ns s)

theorem complete {ns : List ℕ} (p : Point ns) : (index ns).symm (index ns p) = p :=
  (index ns).symm_apply_apply _

theorem unique {ns : List ℕ} (i : Fin (size ns)) : index ns ((index ns).symm i) = i :=
  (index ns).apply_symm_apply _

theorem filtered {ns : List ℕ} (accept : Point ns → Prop) (p : Point ns) (ok : accept p) :
    ∃! i : Fin (size ns), (index ns).symm i = p ∧ accept ((index ns).symm i) := by
  refine ⟨index ns p,⟨complete p,by rwa [complete]⟩,?_⟩
  exact fun i h => (unique i).symm.trans (congrArg (index ns) h.1)

-- Generated widths checked against TwinScenario.axes at each sweep.
def sliders : List ℕ :=
  [67,25,40,12,20,20,31,121,121,101,101,121,15,141,200,101,101,2000,134,9,100,86,1000,1000,481]

theorem slider_count : size sliders = 7756763289881415286189672776960000000000000000000 := by decide +kernel

-- The compact audit keeps a distinct cell for each subset of inputs.
-- Blank inputs may make different cells evaluate to the same model.
theorem audit_count : size (List.replicate 11 2) + size (16::List.replicate 4 2) = 2304 :=
  by decide +kernel

/-- The compact text index reserves zero for an empty optional entry.
The digits 0 through 12 stand for 0..9, dot, slash and minus sign. -/
def word : List (Fin 13) → ℕ
  | [] => 0
  | d::rest => 1 + (d.val + 13*word rest)

def read : ℕ → ℕ → List (Fin 13)
  | 0,_ => []
  | _+1,0 => []
  | b+1,i+1 => ⟨i % 13,Nat.mod_lt _ (by decide)⟩ :: read b (i / 13)

def words : ℕ → ℕ
  | 0 => 1
  | b+1 => 1 + 13*words b

theorem bounded (s : List (Fin 13)) (b : ℕ) (h : s.length ≤ b) : word s < words b := by
  induction b generalizing s with
  | zero => cases s <;> simp_all [word,words]
  | succ b ih =>
    cases s with
    | nil => rw [word,words]; omega
    | cons d s =>
      have small := ih s (Nat.le_of_succ_le_succ h)
      rw [word,words]
      have := d.isLt
      omega

theorem read_word (s : List (Fin 13)) (b : ℕ) (h : s.length ≤ b) : read b (word s) = s := by
  induction b generalizing s with
  | zero => cases s <;> simp_all [read]
  | succ b ih =>
    cases s with
    | nil => rfl
    | cons d s =>
      have rem : (d.val + 13*word s) % 13 = d.val := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt d.isLt]
      have div : (d.val + 13*word s) / 13 = word s := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 13),Nat.div_eq_of_lt d.isLt,Nat.zero_add]
      rw [word,Nat.add_comm 1,read]
      simp only [div,ih s (Nat.le_of_succ_le_succ h),List.cons.injEq,and_true]
      exact Fin.ext rem

#print axioms filtered
#print axioms slider_count
#print axioms read_word
end Calculator.Grid
