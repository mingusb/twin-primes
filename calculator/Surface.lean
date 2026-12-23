import Nested

/-!
Exact elimination of the nonnegative real counts used in the two nested
filters. The proofs hold over any linearly ordered field. There is no
restriction to a mesh of tested inputs. The existence assertion concerns
counts in the relaxation, not the existence of a set of primes.
-/
namespace Calculator.Surface
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Input (K : Type) where
  h : K
  d : K
  f : K
  s : K
  w : Option K

variable (a b : Input K) (n t : K)

def domain (a : Input K) : Prop :=
  0 ≤ a.h ∧ 0 ≤ a.d ∧ 0 ≤ a.f ∧ a.f ≤ 1 ∧ -1 ≤ a.s ∧ a.s ≤ 1

/-- P excludes three-factor partners, D counts precisely those.
N is common to both filters. The remaining P-T-N partners are the far ones. -/
def row (a : Input K) (t N P D : K) : Prop :=
  0 ≤ D ∧ D ≤ a.d ∧ a.h ≤ P+D ∧ t+N ≤ P ∧
  P-(t+N) ≤ a.f*P ∧ P-D-2*t ≤ a.s*(P+D) ∧
  (∀ w, a.w = some w → 3*P-D-12*t ≤ w)

def table : Prop :=
  ∃ N P Q D E : K, 0 ≤ N ∧ N ≤ n ∧ Q ≤ P ∧ E ≤ D ∧
    row a t N P D ∧ row b t N Q E

def r (a : Input K) := 1 - a.f
def da := min a.d b.d
def left := a.h - a.d
def right := b.h - da a b
def X := max t (max (left a) (right a b))
def Y := max t (max (r a * left a) (right a b))
def Z := max t (max (r a * X a b t) (r b * Y a b t))

def sums (a : Input K) (t p d : K) : Prop :=
  (1-a.s)*p ≤ 2*t+(1+a.s)*d ∧ (∀ w, a.w = some w → 3*p ≤ 12*t+d+w)

def checks : Prop :=
  r a*X a b t ≤ t+n ∧ r b*Y a b t ≤ t+n ∧
  sums a t (X a b t) a.d ∧ sums b t (Y a b t) (da a b)

variable {a b n t}

theorem share (ha : domain a) : 0 ≤ r a ∧ r a ≤ 1 :=
  ⟨sub_nonneg.mpr ha.2.2.2.1, sub_le_self _ ha.2.2.1⟩

theorem scores {p d P D N : K} (ha : domain a) (hp : p ≤ P) (hd : D ≤ d)
    (h : row a t N P D) : sums a t p d := by
  obtain ⟨_,_,_,_,_,s,w⟩ := h
  have m := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ha.2.2.2.2.2)
  have k := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 1+a.s by linarith only [ha.2.2.2.2.1])
  exact ⟨by linarith only [m,k,s],fun x hx => by linarith only [w x hx,hp,hd]⟩

theorem necessary (ha : domain a) (hb : domain b) (h : table a b n t) :
    checks a b n t := by
  obtain ⟨N,P,Q,D,E,n0,n1,pq,de,A,B⟩ := h
  have dl : E ≤ da a b := le_min (de.trans A.2.1) B.2.1
  have pl : left a ≤ P := by unfold left; linarith only [A.2.2.1,A.2.1]
  have ql : right a b ≤ Q := by unfold right; linarith only [B.2.2.1,dl]
  have tl : t ≤ Q := by linarith only [B.2.2.2.1,n0]
  have pa : r a*P ≤ t+N := by unfold r; linarith only [A.2.2.2.2.1]
  have pb : r b*Q ≤ t+N := by unfold r; linarith only [B.2.2.2.2.1]
  have xx : X a b t ≤ P := max_le (tl.trans pq) (max_le pl (ql.trans pq))
  have yy : Y a b t ≤ Q := max_le tl (max_le
    ((mul_le_mul_of_nonneg_left pl (share ha).1).trans (pa.trans B.2.2.2.1)) ql)
  exact ⟨(mul_le_mul_of_nonneg_left xx (share ha).1).trans (pa.trans (by gcongr)),
    (mul_le_mul_of_nonneg_left yy (share hb).1).trans (pb.trans (by gcongr)),
    scores ha xx A.2.1 A,scores hb yy dl B⟩

theorem shortfall {p x : K} (ha : domain a) (xp : x ≤ p) (p0 : 0 ≤ p) :
    r a*x ≤ p :=
  (mul_le_mul_of_nonneg_left xp (share ha).1).trans (mul_le_of_le_one_left p0 (share ha).2)

theorem sufficient (ha : domain a) (hb : domain b) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (h : checks a b n t) : table a b n t := by
  obtain ⟨fa,fb,⟨sa,wa⟩,sb,wb⟩ := h
  have tx : t ≤ X a b t := le_max_left _ _
  have ty : t ≤ Y a b t := le_max_left _ _
  have lx : left a ≤ X a b t := (le_max_left _ _).trans (le_max_right _ _)
  have rx : right a b ≤ X a b t := (le_max_right _ _).trans (le_max_right _ _)
  have ry : right a b ≤ Y a b t := (le_max_right _ _).trans (le_max_right _ _)
  have yx : Y a b t ≤ X a b t := max_le tx (max_le (shortfall ha lx (ht.trans tx)) rx)
  have ax : r a*X a b t ≤ Y a b t := by
    unfold X
    rcases max_choice t (max (left a) (right a b)) with u|u <;> rw [u]
    · exact shortfall ha ty (ht.trans ty)
    rcases max_choice (left a) (right a b) with u|u <;> rw [u]
    · exact (le_max_left _ _).trans (le_max_right _ _)
    exact shortfall ha ry (ht.trans ty)
  have zy : Z a b t ≤ Y a b t := max_le ty (max_le ax (shortfall hb le_rfl (ht.trans ty)))
  have zt : t ≤ Z a b t := le_max_left _ _
  have za : r a*X a b t ≤ Z a b t := (le_max_left _ _).trans (le_max_right _ _)
  have zb : r b*Y a b t ≤ Z a b t := (le_max_right _ _).trans (le_max_right _ _)
  have zn : Z a b t ≤ t+n := max_le (le_add_of_nonneg_right hn) (max_le fa fb)
  unfold r at za zb
  unfold left at lx
  unfold right at ry
  refine ⟨Z a b t-t,X a b t,Y a b t,a.d,da a b,sub_nonneg.mpr zt,?_,yx,min_le_left _ _,
    ⟨ha.2.1,le_rfl,?_,?_,?_,?_,?_⟩,le_min ha.2.1 hb.2.1,min_le_right _ _,?_,?_,?_,?_,?_⟩
  · linarith only [zn]
  · linarith only [lx]
  · linarith only [zy,yx]
  · linarith only [za]
  · linarith only [sa]
  · exact fun w hw => by linarith only [wa w hw]
  · linarith only [ry]
  · linarith only [zy]
  · linarith only [zb]
  · linarith only [sb]
  · exact fun w hw => by linarith only [wb w hw]

/-- Lower bounds on T are kept before any truncation at zero. -/
def F (i : Input K) (n p : K) := r i*p - n
def S (i : Input K) (p d : K) := ((1-i.s)*p-(1+i.s)*d)/2
def W (i : Input K) (p d : K) :=
  match i.w with
  | none => 0
  | some w => (3*p-d-w)/12
def W0 (i : Input K) (d : K) :=
  match i.w with
  | none => 0
  | some w => (-d-w)/9

def cross (a b : Input K) := b.h-a.d
def carry (a : Input K) := r a*left a

def forms (a b : Input K) (n : K) : List K := [
  F a n (left a), F a n (cross a b), F a n (left b), F b n (cross a b), F b n (left b),
  S a (left a) a.d, S a (cross a b) a.d, S a (left b) a.d,
  S b (cross a b) a.d, S b (left b) b.d, S b (carry a) a.d, S b (carry a) b.d,
  W0 a a.d, W a (left a) a.d, W a (cross a b) a.d, W a (left b) a.d,
  W0 b a.d, W0 b b.d, W b (cross a b) a.d, W b (left b) b.d,
  W b (carry a) a.d, W b (carry a) b.d]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem length (a b : Input K) (n : K) : (forms a b n).length = 22 := rfl

omit [Field K] [IsStrictOrderedRing K] in
private theorem split {g : K → K} (hg : Monotone g) (x y t : K) :
    g (max x y) ≤ t ↔ g x ≤ t ∧ g y ≤ t := by rw [hg.map_max,max_le_iff]

omit [Field K] [IsStrictOrderedRing K] in
private theorem along {g : K → K → K}
    (hg : ∀ d, Monotone (fun p => g p d)) (hd : ∀ p, Antitone (g p))
    {x y u v : K} (h : x ≤ y) (k : v ≤ u) :
    g x u ≤ g y v := (hg u h).trans (hd y k)

private theorem diagonal {g : K → K → K}
    (hg : ∀ d, Monotone (fun p => g p d)) (hd : ∀ p, Antitone (g p)) (a b : Input K) (t : K) :
    g (right a b) (da a b) ≤ t ↔
      g (cross a b) a.d ≤ t ∧ g (left b) b.d ≤ t := by
  unfold right cross left da
  constructor
  · intro h
    exact ⟨(along hg hd (sub_le_sub_left (min_le_left _ _) _) (min_le_left _ _)).trans h,
      (along hg hd (sub_le_sub_left (min_le_right _ _) _) (min_le_right _ _)).trans h⟩
  · rintro ⟨x,y⟩
    rcases min_choice a.d b.d with h|h <;> rw [h]
    · exact x
    · exact y

omit [Field K] [IsStrictOrderedRing K] in
private theorem turn {g : K → K} (hg : Antitone g) (d e t : K) :
    g (min d e) ≤ t ↔ g d ≤ t ∧ g e ≤ t := by rw [hg.map_min,max_le_iff]

private theorem rightEq (a b : Input K) : right a b = max (cross a b) (left b) := by
  unfold right cross left da
  exact (show Antitone (fun x => b.h-x) from fun x y h => sub_le_sub_left h _).map_min

theorem shares (ha : domain a) (hb : domain b) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    (r a*X a b t ≤ t+n ∧ r b*Y a b t ≤ t+n) ↔
    F a n (left a) ≤ t ∧ F a n (cross a b) ≤ t ∧ F a n (left b) ≤ t ∧
      F b n (cross a b) ≤ t ∧ F b n (left b) ≤ t := by
  have turnF (i : Input K) (hi : domain i) : Monotone (F i n) :=
    fun _ _ k => sub_le_sub (mul_le_mul_of_nonneg_left k (share hi).1) le_rfl
  have easy (i : Input K) (hi : domain i) : F i n t ≤ t :=
    (sub_le_self _ hn).trans (shortfall hi le_rfl ht)
  have transfer (u : F a n (left a) ≤ t) : F b n (r a*left a) ≤ t := by
    unfold F at *
    rw [sub_le_iff_le_add] at u ⊢
    exact shortfall hb u (add_nonneg ht hn)
  change (r a*X a b t ≤ t+n ∧ r b*Y a b t ≤ t+n) ↔ _
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add]
  change (F a n (X a b t) ≤ t ∧ F b n (Y a b t) ≤ t) ↔ _
  unfold X Y
  rw [rightEq]
  simp only [split (turnF a ha),split (turnF b hb),easy a ha,easy b hb,true_and]
  exact ⟨fun ⟨⟨x,y,z⟩,_,l,m⟩ => ⟨x,y,z,l,m⟩,
    fun ⟨x,y,z,l,m⟩ => ⟨⟨x,y,z⟩,transfer x,l,m⟩⟩

private theorem sign_up (ha : domain a) (d : K) : Monotone (fun p => S a p d) := by
  intro x y h
  unfold S
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha.2.2.2.2.2)]

private theorem sign_down (ha : domain a) (p : K) : Antitone (S a p) := by
  intro x y h
  unfold S
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1+a.s by linarith only [ha.2.2.2.2.1])]

private theorem easyS (ha : domain a) (ht : 0 ≤ t) {d : K} (hd : 0 ≤ d) : S a t d ≤ t := by
  have k : 0 ≤ 1+a.s := by linarith only [ha.2.2.2.2.1]
  unfold S
  linarith only [mul_nonneg k (add_nonneg ht hd)]

private theorem score_up (a : Input K) (d : K) : Monotone (fun p => W a p d) := by
  intro x y h
  unfold W
  cases a.w <;> dsimp only <;> linarith

private theorem score_down (a : Input K) (p : K) : Antitone (W a p) := by
  intro x y h
  unfold W
  cases a.w <;> dsimp only <;> linarith

private theorem easyW (a : Input K) (t d : K) : W a t d ≤ t ↔ W0 a d ≤ t := by
  unfold W W0
  cases a.w
  · rfl
  · dsimp only
    constructor <;> intro h <;> linarith only [h]

private theorem flat (a : Input K) (p d : K) (ht : 0 ≤ t) :
    sums a t p d ↔ S a p d ≤ t ∧ W a p d ≤ t := by
  unfold sums S W
  apply and_congr
  · constructor <;> intro h <;> linarith only [h]
  · cases h : a.w
    · simp [ht]
    · simp only [Option.some.injEq,forall_eq']
      constructor <;> intro h <;> linarith only [h]

theorem list_iff (ha : domain a) (hb : domain b) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    checks a b n t ↔ ∀ value ∈ forms a b n, value ≤ t := by
  have shareEq := shares ha hb hn ht
  have ax : S a (X a b t) a.d ≤ t ↔
      S a (left a) a.d ≤ t ∧ S a (cross a b) a.d ≤ t ∧ S a (left b) a.d ≤ t := by
    unfold X
    rw [rightEq]
    simp only [split (sign_up ha a.d),easyS ha ht ha.2.1,true_and]
  have bx : S b (Y a b t) (da a b) ≤ t ↔
      (S b (carry a) a.d ≤ t ∧ S b (carry a) b.d ≤ t) ∧
      (S b (cross a b) a.d ≤ t ∧ S b (left b) b.d ≤ t) := by
    unfold Y
    rw [split (sign_up hb (da a b)),and_iff_right (easyS hb ht (d:=da a b) (le_min ha.2.1 hb.2.1)),
      split (sign_up hb (da a b)),diagonal (sign_up hb) (sign_down hb),
      da,turn (sign_down hb (r a * left a))]
    rfl
  have aw : W a (X a b t) a.d ≤ t ↔ W0 a a.d ≤ t ∧
      W a (left a) a.d ≤ t ∧ W a (cross a b) a.d ≤ t ∧ W a (left b) a.d ≤ t := by
    unfold X
    rw [rightEq]
    simp only [split (score_up a a.d),easyW]
  have bw : W b (Y a b t) (da a b) ≤ t ↔
      (W0 b a.d ≤ t ∧ W0 b b.d ≤ t) ∧
      (W b (carry a) a.d ≤ t ∧ W b (carry a) b.d ≤ t) ∧
      (W b (cross a b) a.d ≤ t ∧ W b (left b) b.d ≤ t) := by
    unfold Y
    rw [split (score_up b (da a b)),split (score_up b (da a b)),
      diagonal (score_up b) (score_down b), da,turn (score_down b (r a * left a)),
      turn (score_down b t),easyW,easyW]
    rfl
  unfold checks
  rw [←and_assoc,shareEq,flat _ _ _ ht,flat _ _ _ ht,ax,bx,aw,bw]
  simp only [forms,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    forall_const,and_true]
  constructor
  · rintro ⟨⟨p,q,r₁,u,v⟩,⟨⟨j,k,l⟩,m,o,g,h⟩,⟨⟨e,f⟩,i,y⟩,⟨a₁,a₂⟩,⟨b₁,b₂⟩,c₁,c₂⟩
    exact ⟨p,q,r₁,u,v,j,k,l,i,y,e,f,m,o,g,h,a₁,a₂,c₁,c₂,b₁,b₂⟩
  · rintro ⟨p,q,r₁,u,v,j,k,l,i,y,e,f,m,o,g,h,a₁,a₂,c₁,c₂,b₁,b₂⟩
    exact ⟨⟨p,q,r₁,u,v⟩,⟨⟨j,k,l⟩,m,o,g,h⟩,⟨⟨e,f⟩,i,y⟩,⟨a₁,a₂⟩,⟨b₁,b₂⟩,c₁,c₂⟩

/-- Every feasible value, including zero, and only those values. -/
theorem complete (ha : domain a) (hb : domain b) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    table a b n t ↔ ∀ value ∈ forms a b n, value ≤ t :=
  (show table a b n t ↔ checks a b n t from
    ⟨necessary ha hb,sufficient ha hb hn ht⟩).trans (list_iff ha hb hn ht)

theorem excludes_zero (ha : domain a) (hb : domain b) (hn : 0 ≤ n) :
    ¬table a b n 0 ↔ ∃ value ∈ forms a b n, 0 < value := by
  rw [complete ha hb hn le_rfl]
  simp only [not_forall,exists_prop,not_le]

/-- An upper bound must be checked as well. Contradictory inputs do not
count as a conditional success. -/
theorem classifies {cap : K} (ha : domain a) (hb : domain b) (hn : 0 ≤ n) (hc : 0 ≤ cap) :
    ((∃ t, 0 ≤ t ∧ t ≤ cap ∧ table a b n t) ∧ ¬table a b n 0) ↔
    (∀ value ∈ forms a b n, value ≤ cap) ∧ (∃ value ∈ forms a b n, 0 < value) := by
  rw [excludes_zero ha hb hn]
  apply and_congr_left'
  exact ⟨fun ⟨t,ht,tc,h⟩ v hv => ((complete ha hb hn ht).mp h v hv).trans tc,
    fun h => ⟨cap,hc,le_rfl,(complete ha hb hn hc).mpr h⟩⟩

#print axioms complete
#print axioms excludes_zero
#print axioms classifies
end Calculator.Surface
