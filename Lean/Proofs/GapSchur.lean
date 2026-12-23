module
public import GapOmitted

@[expose] public section


/-! Eliminate two coordinates of the original comparison at each point.
The block above them is arbitrary. The transfer needs no eigenvalue
estimate of the other 94 coordinates. -/
namespace PrimeWindows.Gap.Schur
open Bare.Price
noncomputable section

structure Head where
  a : ℝ
  b : ℝ
  c : ℝ

def Head.eval (h : Head) (x y : ℝ) := h.a*x^2+2*h.b*x*y+h.c*y^2
def Head.safe (h : Head) := 0 < h.a ∧ h.b^2 ≤ h.a*h.c
def plus (h k : Head) : Head := ⟨h.a+k.a,h.b+k.b,h.c+k.c⟩

theorem Head.pos {h : Head} (p : h.safe) (x y : ℝ) : 0 ≤ h.eval x y := by
  have e : h.a*h.eval x y = (h.a*x+h.b*y)^2+(h.a*h.c-h.b^2)*y^2 := by
    unfold Head.eval
    ring
  apply nonneg_of_mul_nonneg_right _ p.1
  rw [e]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr p.2) (sq_nonneg _))

def det (m : Border) := m.e*m.g-m.f^2
def good (m : Border) := 0 < m.e ∧ 0 < det m
def border (m : Border) (x y u v : ℝ) :=
  2*((m.a*x+m.c*y)*u+(m.b*x+m.d*y)*v)+m.e*u^2+2*m.f*u*v+m.g*v^2

def scaled (m : Border) : Head :=
  ⟨m.g*m.a^2-2*m.f*m.a*m.b+m.e*m.b^2,
    m.g*m.a*m.c-m.f*(m.a*m.d+m.b*m.c)+m.e*m.b*m.d,
    m.g*m.c^2-2*m.f*m.c*m.d+m.e*m.d^2⟩

def residual (m : Border) (h : Head) : Head :=
  ⟨det m*h.a-(scaled m).a,det m*h.b-(scaled m).b,det m*h.c-(scaled m).c⟩

theorem exact_min {e f g w a b : ℝ} (hd : 0 < e*g-f^2)
    (h : ∀ u v : ℝ, 0 ≤ w+ (2*(a*u+b*v)+e*u^2+2*f*u*v+g*v^2)) :
    g*a^2-2*f*a*b+e*b^2 ≤ (e*g-f^2)*w := by
  let u := (f*b-g*a)/(e*g-f^2)
  let v := (f*a-e*b)/(e*g-f^2)
  have r : u*(e*g-f^2) = f*b-g*a := div_mul_cancel₀ _ hd.ne'
  have s : v*(e*g-f^2) = f*a-e*b := div_mul_cancel₀ _ hd.ne'
  have i : e*u+f*v = -a := by
    apply mul_right_cancel₀ hd.ne'
    linarith only [congrArg (fun t => e*t) r,congrArg (fun t => f*t) s]
  have j : f*u+g*v = -b := by
    apply mul_right_cancel₀ hd.ne'
    linarith only [congrArg (fun t => f*t) r,congrArg (fun t => g*t) s]
  have z : 0 ≤ w+a*u+b*v := by
    linarith only [h u v,congrArg (fun t => u*t) i,congrArg (fun t => v*t) j]
  linarith only [mul_nonneg hd.le z,congrArg (fun t => a*t) r,congrArg (fun t => b*t) s]

theorem pay {m : Border} {w x y : ℝ} (p : good m)
    (h : ∀ u v, 0 ≤ w+border m x y u v) :
    (scaled m).eval x y ≤ det m*w := by
  have q := exact_min (a := m.a*x+m.c*y) (b := m.b*x+m.d*y)
    (w := w) (e := m.e) (f := m.f) (g := m.g) p.2 h
  unfold scaled Head.eval det
  dsimp
  linarith only [q]

theorem complete {e f g a b : ℝ} (he : 0 < e) (hd : 0 < e*g-f^2) (u v : ℝ) :
    0 ≤ g*a^2-2*f*a*b+e*b^2+(e*g-f^2)*(2*(a*u+b*v)+e*u^2+2*f*u*v+g*v^2) := by
  apply nonneg_of_mul_nonneg_right _ he
  have h : 0 ≤ (e*g-f^2)*(e*u+f*v+a)^2+((e*g-f^2)*v+e*b-f*a)^2 :=
    add_nonneg (mul_nonneg hd.le (sq_nonneg _)) (sq_nonneg _)
  linarith only [h]

theorem transfer {m n : Border} {h : Head} {w x y : ℝ}
    (p : good m) (q : good n)
    (excess : (residual n
      (plus h ⟨(scaled m).a/det m,(scaled m).b/det m,(scaled m).c/det m⟩)).safe)
    (base : ∀ u v, 0 ≤ w+border m x y u v) (u v : ℝ) :
    0 ≤ w+h.eval x y+border n x y u v := by
  let k : Head := ⟨(scaled m).a/det m,(scaled m).b/det m,(scaled m).c/det m⟩
  have l : k.eval x y ≤ w := by
    have e : k.eval x y = (scaled m).eval x y / det m := by
      simp only [k,Head.eval]
      ring
    rw [e]
    exact (div_le_iff₀ p.2).mpr ((pay p base).trans_eq (mul_comm ..))
  have r : 0 ≤ (residual n (plus h k)).eval x y := Head.pos excess x y
  have s : (residual n (plus h k)).eval x y =
      det n*(h.eval x y+k.eval x y)-(scaled n).eval x y := by
    simp only [Head.eval,residual,plus]
    ring
  rw [s] at r
  have z : 0 ≤ (scaled n).eval x y + det n*border n x y u v := by
    have c := complete (e := n.e) (f := n.f) (g := n.g)
      (a := n.a*x+n.c*y) (b := n.b*x+n.d*y) q.1 q.2 u v
    simp only [scaled,Head.eval,det,border]
    linarith only [c]
  apply nonneg_of_mul_nonneg_right _ q.2
  linarith only [r,z,mul_le_mul_of_nonneg_left l q.2.le]

#print axioms transfer
end
end PrimeWindows.Gap.Schur
