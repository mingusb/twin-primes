module
public import TriadResult

@[expose] public section


/-!
Suppose an allowed half-difference t is missing. On a grid with spacing
three, use two copies of the same marks, displaced by t. When 3 ∤ t each
forbidden positive distance rules out at most one distance on the grid.
At primes dividing t both copies preserve the same omitted residue.
-/
namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def foldDist (t d : ℕ) :=
  if 3 ∣ d then d/3 else
  if 3 ∣ d+t then (d+t)/3 else (d-t+(t-d))/3

theorem folded {t a b e f : ℕ} (off : ¬ 3 ∣ t) (base : a < b)
    (l : e = 0 ∨ e = t) (r : f = 0 ∨ f = t) :
    foldDist t ((3*b+f-(3*a+e)) + (3*a+e-(3*b+f))) = b-a := by
  rcases l with rfl | rfl <;> rcases r with rfl | rfl <;>
    unfold foldDist <;> split_ifs <;> omega

def paired (S : Finset ℕ) (t : ℕ) := S ∪ S.image (· + t)

theorem unpair {A H : Finset ℕ} {y t : ℕ} (sub : H ⊆ A.image (3*·))
    (hy : y ∈ paired H t) :
    ∃ i ∈ A, ∃ e, (e = 0 ∨ e = t) ∧ 3*i+e = y := by
  rcases mem_union.mp hy with m|m
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub m)
    exact ⟨i,hi,0,Or.inl rfl,rfl⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hz)
  exact ⟨i,hi,t,Or.inr rfl,rfl⟩

theorem paired_free {A H D : Finset ℕ} {t : ℕ} (off : ¬ 3 ∣ t) (nt : t ∉ D)
    (sub : H ⊆ A.image (3*·)) (free : ¬Meets (· ∈ D.image (foldDist t)) A) :
    ¬Meets (· ∈ D) (paired H t) := by
  rintro ⟨x,hx,y,hy,xy,v⟩
  obtain ⟨i,hi,e,l,rfl⟩ := unpair sub hx
  obtain ⟨j,hj,f,r,rfl⟩ := unpair sub hy
  rcases lt_trichotomy i j with lt|eq|gt
  · have k := folded off lt l r
    rw [Nat.sub_eq_zero_of_le xy.le,add_zero] at k
    exact free ⟨i,hi,j,hj,lt,mem_image.mpr ⟨_,v,k⟩⟩
  · have eq' : 3*j+f-(3*i+e)=t := by omega
    exact nt (eq' ▸ v)
  · have k := folded off gt r l
    rw [Nat.sub_eq_zero_of_le xy.le,zero_add] at k
    exact free ⟨j,hj,i,hi,gt,mem_image.mpr ⟨_,v,k⟩⟩

theorem paired_miss {H : Finset ℕ} {t p : ℕ} (s : misses H p) (div : p ∣ t) :
    misses (paired H t) p := by
  obtain ⟨r,u,m⟩ := s
  refine ⟨r,u,fun x hx => ?_⟩
  rcases mem_union.mp hx with h|h
  · exact m x h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,add_zero,Nat.mod_mod]
  exact m _ hz


/-- The first 47 choices fit before the last block of the cover. -/
theorem early {F : Finset ℕ} {m : ℕ} (zero : 0 ∈ F) (cost : F.card ≤ m) :
    ∃ A : Finset ℕ, ∃ z : ℕ, 48 ≤ A.card ∧ ¬Meets (· ∈ F) A ∧
      (∀ i ∈ A, i ≤ 47*m) ∧ ∀ i ∈ A, i = z ∨ i ≤ 46*m := by
  obtain ⟨B,sub,free,cov⟩ := greedy (range (47*m+1)) F zero
  have big : 48 ≤ B.card := by
    by_contra! small
    have c := ((card_le_card cov).trans (card_sums ..)).trans
      (Nat.mul_le_mul (show B.card ≤ 47 by omega) cost)
    rw [card_range] at c
    omega
  let U := B.filter fun i => i ≤ 46*m
  have many : 47 ≤ U.card := by
    have v : range (46*m+1) ⊆ sums U F := by
      intro x mx
      have a := mem_range.mp mx
      obtain ⟨⟨i,d⟩,w,rfl⟩ := mem_image.mp (cov (mem_range.mpr (by omega) : x ∈ range (47*m+1)))
      change i+d < 46*m+1 at a
      exact mem_image.mpr ⟨(i,d),mem_product.mpr
        ⟨mem_filter.mpr ⟨(mem_product.mp w).1,by omega⟩,(mem_product.mp w).2⟩,rfl⟩
    by_contra! small
    have c := ((card_le_card v).trans (card_sums ..)).trans
      (Nat.mul_le_mul (show U.card ≤ 46 by omega) cost)
    rw [card_range] at c
    omega
  obtain ⟨K,sK,hK⟩ := exists_subset_card_eq many
  obtain ⟨z,mz⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ K from fun u => by
    have := card_le_card u;omega)
  obtain ⟨bz,nz⟩ := mem_sdiff.mp mz
  have r : insert z K ⊆ B := insert_subset bz (sK.trans (filter_subset ..))
  refine ⟨insert z K,z,by rw [card_insert_of_notMem nz,hK],
    fun h => free (h.enlarge r),fun i hi => Nat.le_of_lt_succ (mem_range.mp (sub (r hi))),?_⟩
  exact fun i hi => (mem_insert.mp hi).imp_right fun w => (mem_filter.mp (sK w)).2

/-- Count distinct separations. Every duplicate visible in a subset
remains a saving when the rest of the distances are added. -/
def price (t : ℕ) (D : Finset ℕ) := (D.image (foldDist t)).card

theorem smaller_price {t : ℕ} {U D : Finset ℕ} (sub : U ⊆ D) :
    price t D + U.card ≤ D.card + price t U := by
  have h : (D.image (foldDist t)).card ≤ (D \ U).card + (U.image (foldDist t)).card := by
    have c := card_union_le ((D \ U).image (foldDist t)) (U.image (foldDist t))
    rw [← image_union,sdiff_union_of_subset sub] at c
    exact c.trans (Nat.add_le_add_right card_image_le _)
  unfold price
  have g := card_sdiff_add_card_eq_card sub
  omega

/-- When we have one extra mark, the last point of the second copy
may fall outside the interval. -/
theorem force_net {E : ℕ → Prop} (input : Counts.MeetsAll 50 E)
    {P Q : Finset ℕ} {k u t L : ℕ}
    (off : ¬ 3 ∣ t) (pre : Wins k P 48) (post : Wins 50 Q u)
    (cover : ∀ p ∈ range 51, Nat.Prime p → p ∣ 2 ∨ p=3 ∨ p ∈ P ∨ p ∈ Q)
    (share : ∀ p ∈ P, p ∣ t)
    (room : (141*(price t (allowed E L))+t ≤ L/2 ∧ u ≤ 2*k) ∨
      (141*(price t (allowed E L)) ≤ L/2 ∧ 138*(price t (allowed E L))+t ≤ L/2 ∧ u < 2*k)) :
    t ∈ allowed E L := by
  let D := allowed E L
  by_contra nt
  have zero : 0 ∈ D.image (foldDist t) :=
    mem_image.mpr ⟨0,mem_insert_self ..,by simp [foldDist]⟩
  obtain ⟨A,z,large,free,allA,earlyA⟩ := early zero (le_refl (price t D))
  have scaled : 48 ≤ (A.image (3*·)).card := by
    rwa [card_image_of_injective _ (fun i j h => by change 3*i=3*j at h;omega)]
  obtain ⟨H,inside,sz,ok⟩ := pre _ scaled
  have dis : Disjoint H (H.image (· + t)) := by
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨y,m,rfl⟩ := mem_image.mp v
    obtain ⟨i,_,rfl⟩ := mem_image.mp (inside m)
    obtain ⟨j,_,e⟩ := mem_image.mp (inside u)
    change 3*j=3*i+t at e
    omega

  let V := (paired H t).filter fun x => x ≤ L/2
  have whole : (paired H t).card=2*k := by
    rw [paired,card_union_of_disjoint dis,card_image_of_injective _ (fun i j h =>
      Nat.add_right_cancel h),sz,two_mul]
  have count : u ≤ V.card := by
    rcases room with ⟨w,hu⟩|⟨w,v,hu⟩
    · have incl : paired H t ⊆ V := by
        intro y my
        refine mem_filter.mpr ⟨my,?_⟩
        obtain ⟨i,mi,e,l,rfl⟩ := unpair inside my
        have h := allA i mi
        change 141*price t D+t ≤ L/2 at w
        omega
      exact hu.trans (whole ▸ card_le_card incl : 2*k ≤ V.card)
    · have incl : paired H t ⊆ insert (3*z+t) V := by
        intro y my
        apply mem_insert.mpr
        refine or_iff_not_imp_left.mpr fun ne => mem_filter.mpr ⟨my,?_⟩
        obtain ⟨i,mi,e,l,rfl⟩ := unpair inside my
        have h := allA i mi
        have g := earlyA i mi
        change 141*price t D ≤ L/2 at w
        change 138*price t D+t ≤ L/2 at v
        omega
      have h := (card_le_card incl).trans (card_insert_le ..)
      omega
  have skip : misses (paired H t) 3 := by
    refine ⟨3-t%3,by omega,fun x hx => ?_⟩
    obtain ⟨i,_,e,l,rfl⟩ := unpair inside hx
    omega

  obtain ⟨G,subV,gsize,gmiss⟩ := post V count
  have gsub : G ⊆ paired H t := subV.trans (filter_subset ..)
  have good : ∀ p : ℕ, p.Prime → p ∣ 2 ∨ misses G p := by
    intro p pr
    by_cases h : p < 51
    · rcases cover p (mem_range.mpr h) pr with dv|rfl|mem|mem
      · exact Or.inl dv
      · exact Or.inr (skip.sub gsub)
      · exact Or.inr ((paired_miss (ok _ mem) (share _ mem)).sub gsub)
      · exact Or.inr (gmiss _ mem)
    exact Or.inr (misses_large (by omega))
  have size : (G.image (fun x => 2*x+0)).card = 50 := by
    rw [card_image_of_injective _ (fun i j e => by omega),gsize]
  obtain ⟨x,hx,y,hy,l,r⟩ := input _ size (affine good)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have up : j ≤ L/2 := (mem_filter.mp (subV hj)).2
  apply paired_free off nt inside free
  exact ⟨i,gsub hi,j,gsub hj,by omega,mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by simpa only [Nat.mul_sub,add_zero] using r⟩)⟩

theorem net77 {E : ℕ → Prop} (input : Counts.MeetsAll 50 E) {t L : ℕ}
    (off : ¬ 3 ∣ t) (dvd : 77 ∣ t)
    (room : 141*(price t (allowed E L))+t ≤ L/2) :
    t ∈ allowed E L := by
  have before : Wins 39 {7,11} 48 := by
    apply step (p:=7) (n:=42) (by decide) (by decide)
    rw [show ({7,11} : Finset ℕ).erase 7 = {11} by decide]
    apply step (p:=11) (n:=39) (by decide) (by decide)
    rw [show ({11} : Finset ℕ).erase 11 = ∅ by decide]
    exact done 39
  have after : Wins 50 {5,13,17,19,23,29,31,37,41,43,47} 78 := Weighted50.state32740
  apply force_net input off before after (by decide +kernel)
  · intro q h
    exact dvd_trans (show q ∣ 77 from (by decide : ∀ a ∈ ({7,11} : Finset ℕ), a ∣ 77) q h) dvd
  · exact Or.inl ⟨room,by decide⟩

theorem force {E : ℕ → Prop} (input : Counts.MeetsAll 50 E)
    {P Q : Finset ℕ} {k u t L : ℕ}
    (off : ¬ 3 ∣ t) (pre : Wins k P 48) (post : Wins 50 Q u)
    (cover : ∀ p ∈ range 51, Nat.Prime p → p ∣ 2 ∨ p=3 ∨ p ∈ P ∨ p ∈ Q)
    (share : ∀ p ∈ P, p ∣ t)
    (room : (141*(allowed E L).card+t ≤ L/2 ∧ u ≤ 2*k) ∨
      (141*(allowed E L).card ≤ L/2 ∧ 138*(allowed E L).card+t ≤ L/2 ∧ u < 2*k)) :
    t ∈ allowed E L := by
  have p : price t (allowed E L) ≤ (allowed E L).card := card_image_le
  apply force_net input off pre post cover share
  rcases room with ⟨le,h⟩|⟨le,le',h⟩
  · exact Or.inl ⟨by omega,h⟩
  · exact Or.inr ⟨by omega,by omega,h⟩

theorem shift77 {E : ℕ → Prop} (input : Counts.MeetsAll 50 E) {t L : ℕ}
    (off : ¬ 3 ∣ t) (dvd : 77 ∣ t)
    (room : 141*(allowed E L).card+t ≤ L/2) :
    t ∈ allowed E L := by
  have p : price t (allowed E L) ≤ (allowed E L).card := card_image_le
  exact net77 input off dvd (by omega)

theorem shift385 {E : ℕ → Prop} (input : Counts.MeetsAll 50 E) {t L : ℕ}
    (off : ¬ 3 ∣ t) (dvd : 385 ∣ t)
    (room : 141*(allowed E L).card ≤ L/2 ∧ 138*(allowed E L).card+t ≤ L/2) :
    t ∈ allowed E L := by
  have before : Wins 32 {5,7,11} 48 := by
    apply step (p:=7) (n:=42) (by decide) (by decide)
    rw [show ({5,7,11} : Finset ℕ).erase 7 = {5,11} by decide]
    apply step (p:=11) (n:=39) (by decide) (by decide)
    rw [show ({5,11} : Finset ℕ).erase 11 = {5} by decide]
    apply step (p:=5) (n:=32) (by decide) (by decide)
    rw [show ({5} : Finset ℕ).erase 5 = ∅ by decide]
    exact done 32
  have after : Wins 50 {13,17,19,23,29,31,37,41,43,47} 63 := Weighted50.state32736
  apply force input off before after (by decide +kernel)
  · intro q h
    exact dvd_trans (show q ∣ 385 from (by decide : ∀ a ∈ ({5,7,11} : Finset ℕ), a ∣ 385) q h) dvd
  · exact Or.inr ⟨room.1,room.2,by decide⟩

theorem shift455 {E : ℕ → Prop} (input : Counts.MeetsAll 50 E) {t L : ℕ}
    (off : ¬ 3 ∣ t) (dvd : 455 ∣ t)
    (room : 141*(allowed E L).card+t ≤ L/2) :
    t ∈ allowed E L := by
  have before : Wins 32 {5,7,13} 48 := by
    apply step (p:=5) (n:=39) (by decide) (by decide)
    rw [show ({5,7,13} : Finset ℕ).erase 5 = {7,13} by decide]
    apply step (p:=7) (n:=34) (by decide) (by decide)
    rw [show ({7,13} : Finset ℕ).erase 7 = {13} by decide]
    apply step (p:=13) (n:=32) (by decide) (by decide)
    rw [show ({13} : Finset ℕ).erase 13 = ∅ by decide]
    exact done 32
  have after : Wins 50 {11,17,19,23,29,31,37,41,43,47} 64 := by
    apply step (p:=11) (n:=59) (by decide) (by decide)
    rw [show ({11,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 11 = {17,19,23,29,31,37,41,43,47} by decide]
    exact Weighted50.state32704
  apply force input off before after (by decide +kernel)
  · intro q h
    exact dvd_trans (show q ∣ 455 from (by decide : ∀ a ∈ ({5,7,13} : Finset ℕ), a ∣ 455) q h) dvd
  · exact Or.inl ⟨room,by decide⟩

theorem shift715 {E : ℕ → Prop} (input : Counts.MeetsAll 50 E) {t L : ℕ}
    (off : ¬ 3 ∣ t) (dvd : 715 ∣ t)
    (room : 141*(allowed E L).card+t ≤ L/2) :
    t ∈ allowed E L := by
  have before : Wins 34 {5,11,13} 48 := by
    apply step (p:=5) (n:=39) (by decide) (by decide)
    rw [show ({5,11,13} : Finset ℕ).erase 5 = {11,13} by decide]
    apply step (p:=11) (n:=36) (by decide) (by decide)
    rw [show ({11,13} : Finset ℕ).erase 11 = {13} by decide]
    apply step (p:=13) (n:=34) (by decide) (by decide)
    rw [show ({13} : Finset ℕ).erase 13 = ∅ by decide]
    exact done 34
  have after : Wins 50 {7,17,19,23,29,31,37,41,43,47} 68 := by
    apply step (p:=7) (n:=59) (by decide) (by decide)
    rw [show ({7,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 7 = {17,19,23,29,31,37,41,43,47} by decide]
    exact Weighted50.state32704
  apply force input off before after (by decide +kernel)
  · intro q h
    exact dvd_trans (show q ∣ 715 from (by decide : ∀ a ∈ ({5,11,13} : Finset ℕ), a ∣ 715) q h) dvd
  · exact Or.inl ⟨room,by decide⟩


end
end PrimeWindows.Gap.Extract.Modular.Triad
