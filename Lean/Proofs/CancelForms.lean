module
public import CancelCells
public import CutChart

@[expose] public section


namespace Calculator.Added
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set
noncomputable section
set_option maxHeartbeats 2000000


def forms {R : Type} [Ring R] (k : ℕ) (b : ℕ) (L r s t d y : R) : List R :=
  let S := r+s+t+d
  let z := L-S-y
  let A := 500*S+539*s
  let box := [12*r-L,s-r,t-s,5*L-36*t,
    36*d-5*L,2*L-7*d,17*L-42*(t+d)]
  let edge := if k == 5 then [7*z-2*L,L-3*z] else [z-d,2*L-7*z]
  let last := if k == 3 then [36*y-5*L,d-y] else [y-t,5*L-36*y]
  let extra := if k == 5 then 42*(y+d)-17*L else 42*(s+z)-17*L
  let half := 2*A-500*(L+d)
  let low := 32*A-19*500*L
  box ++ edge ++ last ++ (match b with
    | 0 => [L-4*d,4*(s+t)-L,low,half,2*A-1000*L+1500*(s+t)]
    | 1 => [L-4*d,L-4*(s+t),4*(s+d)-L,low,half,
        2*A-500*(L+s+t),2*A-1000*L+1500*(s+d)]
    | _ => [4*d-L,2*A-1000*L+1500*d]) ++ [extra]

def walls (k : ℕ) (b L : ℕ) : List WallForm :=
  forms k b (fun _ => L) (fun t => L*t 0) (fun t => L*t 1) (fun t => L*t 2)
    (fun t => L*t 3) (fun t => L*t 4)

theorem flat_forms {r s t d y l : WallForm} (pr : flat r) (ps : flat s)
    (pt : flat t) (pd : flat d) (py : flat y) (pl : flat l)
    (k : ℕ) (b : ℕ) :
    ∀ f ∈ forms k b l r s t d y, flat f := by
  have A := plus (multiple 500 (plus (plus (plus pr ps) pt) pd)) (multiple 539 ps)
  have H := minus (multiple 2 A) (multiple 500 (plus pl pd))
  have Z := minus (minus pl (plus (plus (plus pr ps) pt) pd)) py
  have Q : flat (32*(500*(r+s+t+d)+539*s) - 19*500*l) := by
    rw [mul_assoc]
    exact minus (multiple _ A) (multiple _ (multiple _ pl))
  unfold forms
  dsimp only
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  all_goals try split
  all_goals simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  all_goals repeat' first | assumption | apply And.intro | apply minus | apply plus | apply multiple
