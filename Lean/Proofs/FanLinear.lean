module
public import FanAccess

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


abbrev WallForm := V 5 → ℝ
def flat (f : WallForm) :=
  ∀ (T : Fin 6 → V 5) (x : V 5), f (vector T x) = mix (fun i => f (T i)) x

theorem fixed (a : ℝ) : flat (fun _ => a) := by
  intro T x
  simp only [mix,← Finset.sum_mul,weights,one_mul]
theorem coord (i : Fin 5) : flat (fun t => t i) := fun _ _ => rfl

theorem plus {f g} (p : flat f) (q : flat g) : flat (f+g) := by
  intro T x
  rw [Pi.add_apply,p,q]
  simp [mix,mul_add,Finset.sum_add_distrib]

theorem minus {f g} (p : flat f) (q : flat g) : flat (f-g) := by
  intro T x
  rw [Pi.sub_apply,p,q]
  simp [mix,mul_sub,Finset.sum_sub_distrib]

theorem times (n : ℝ) {f} (p : flat f) : flat ((fun _ => n)*f) := by
  intro T x
  rw [Pi.mul_apply,p]
  simp only [mix,Pi.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem multiple (n : ℕ) [Nat.AtLeastTwo n] {f} (p : flat f) :
    flat ((ofNat(n) : WallForm)*f) := times ofNat(n) p

theorem coordinate {L : ℕ} (i : Fin 5) : flat (fun t => L*t i) :=
  times L (coord i)

def forms {R : Type} [Ring R] (three : Bool) (b : ℕ) (L r s t d y : R) : List R :=
  let S := r+s+t+d
  let z := L-S-y
  let A := 500*S+539*s
  let box := [12*r-L,s-r,t-s,5*L-36*t,
    36*d-5*L,2*L-7*d,17*L-42*(t+d),7*z-2*L,L-3*z]
  let last := if three then [36*y-5*L,d-y] else [y-s,t-y]
  let half := 2*A-500*(L+d)
  let low := 32*A-19*500*L
  box ++ last ++ match b with
    | 0 => [L-4*d,4*(s+t)-L,low,half,2*A-1000*L+1500*(s+t)]
    | 1 => [L-4*d,L-4*(s+t),4*(s+d)-L,low,half,
        2*A-500*(L+s+t),2*A-1000*L+1500*(s+d)]
    | _ => [4*d-L,2*A-1000*L+1500*d]

def walls (three : Bool) (b L : ℕ) : List WallForm :=
  forms three b (fun _ => L) (fun t => L*t 0) (fun t => L*t 1) (fun t => L*t 2)
    (fun t => L*t 3) (fun t => L*t 4)

theorem flat_forms {r s t d y l : WallForm} (pr : flat r) (ps : flat s)
    (pt : flat t) (pd : flat d) (py : flat y) (pl : flat l)
    (three : Bool) (b : ℕ) :
    ∀ f ∈ forms three b l r s t d y, flat f := by
  have A := plus (multiple 500 (plus (plus (plus pr ps) pt) pd)) (multiple 539 ps)
  have H := minus (multiple 2 A) (multiple 500 (plus pl pd))
  have Z := minus (minus pl (plus (plus (plus pr ps) pt) pd)) py
  have Q : flat (32*(500*(r+s+t+d)+539*s) - 19*500*l) := by
    rw [mul_assoc]
    exact minus (multiple _ A) (multiple _ (multiple _ pl))
  unfold forms
  dsimp only
  simp only [List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    repeat' first | assumption | constructor | apply minus | apply plus | apply multiple
  · cases three <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.forall_mem_cons,
      List.not_mem_nil,false_implies,forall_const,and_true]
    all_goals repeat' first | assumption | constructor | apply minus | apply multiple
  split <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  all_goals repeat' first | assumption | constructor | apply minus | apply plus | apply multiple
