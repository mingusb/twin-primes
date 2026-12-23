module
public import Interval
public import GapExtract34

@[expose] public section


/-!
A concrete obstruction to universal selection. Branch over one omitted
residue for each prime. Stop as soon as at most 33 elements survive.
-/
namespace Calculator.Selection
open PrimeWindows.Gap Finset Calculator.Interval
set_option maxHeartbeats 40000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

def sample : List ℕ :=
  [29422914090,129703159155,259858727386,360138972451,413163367217,513443612282,
   643516742028,743796987093,897315437479,997595682544,1027276437920,1127556682985,
   1229622424146,1329902669211,1409291931757,1509572176822,1669991103728,1770271348793,
   1821441398214,1921721643279,2035746863545,2136027108610,2297130413171,2397410658236,
   2422051696272,2522331941337,2636344963408,2736625208473,2890339882964,2990620128029,
   3058793036775,3159073281840,3266185991341,3366466236406,3481477570607,3581757815672,
   3652515861963,3752796107028,3814460009449,3914740254514,4018312474280,4118592719345,
   4292382054906,4392662299971,4445420315527,4545700560592,4698890847368,4799171092433,
   4900173808014,5000454053079,5065376075200,5165656320265,5237886093686,5338166338751,
   5491999357692,5592279602757,5681861957728,5782142202793,5838880009154,5939160254219,
   6101364084675,6201644329740,6300825375451,6401105620516,6487720529972,6588000775037,
   6660333205038,6760613450103,6853023728449,6953303973514,7081854393155,7182134638220,
   7260264583131,7360544828196,7447232112712,7547512357777,7655116146188,7755396391253,
   7875495982479,7975776227544,8073491627065,8173771872130,8273041845791,8373322090856,
   8484502980747,8584783225812,8654076413863,8754356658928,8866069736594,8966349981659,
   9029908400805,9130188645870,9276376179451,9376656424516,9472473171497,9572753416562,
   9696983944113,9797264189178,9871678840234,9971959085299,10049250298550,10149530543615,
   10228711592466,10328991837531,10439226581242,10539506826307,10702150745483,10802430990548,
   10877642560044,10977922805109,11112079730950,11212359976015,11256284659841,11356564904906,
   11508410523882,11608690768947,11667535522063,11767815767128,11862773365874,11963053610939,
   12051619555200,12151899800265,12254048620171,12354328865236,12481074545102,12581354790167,
   12700345243803,12800625488868,12851944455949,12952224701014,13037956242530,13138236487595,
   13265959355511,13366239600576,13487977569592,13588257814657,13730601179783,13830881424848,
   13905775986564,14006056231629,14059158083920,14159438328985,14308728454286,14409008699351,
   14517410812377,14617691057442,14686933029433,14787213274498,14874233048939,14974513294004,
   15106076527110,15206356772175,15317507777296,15417788022361,15480803644787,15581083889852,
   15724176873018,15824457118083,15851298265399,15951578510464,16050851138375,16151131383440,
   16312266452991,16412546698056,16508221737307,16608501982372]

def skip (L : List ℕ) (p r : ℕ) :=
  spread ((List.range L.length).filter fun i => L[i]?.getD 0 % p != r)

def allSmall (L : List ℕ) : List ℕ → ℕ → Bool
  | [], acc => decide ((acc &&& lane L.length) % 16383 ≤ 33)
  | p::ps, acc => decide ((acc &&& lane L.length) % 16383 ≤ 33) ||
      (List.range p).all fun r => allSmall L ps (acc &&& skip L p r)

theorem sound {L : List ℕ} {ps : List ℕ} {acc : ℕ} {S : Finset ℕ}
    (small : L.length < 16383) (pr : ∀ p ∈ ps, Nat.Prime p)
    (adm : Admissible S) (sub : S ⊆ L.toFinset)
    (kept : ∀ x ∈ S, acc.testBit (14 * L.idxOf x) = true)
    (table : allSmall L ps acc = true) : S.card ≤ 33 := by
  have atIndex (x) (hx : x ∈ S) : L[L.idxOf x]?.getD 0 = x := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (sub hx)))]
    simp
  have close {a : ℕ} (pass : ∀ x ∈ S, a.testBit (14 * L.idxOf x) = true)
      (stop : (a &&& lane L.length) % 16383 ≤ 33) : S.card ≤ 33 := by
    have inj : Set.InjOn (fun x => L.idxOf x) S := by
      intro i hi j hj eq
      rw [← atIndex i hi,← atIndex j hj,show L.idxOf i = L.idxOf j from eq]
    rw [←card_image_of_injOn inj]
    apply le_trans _ stop
    apply count_cap small
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (sub hj)))
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact pass j hj
  induction ps generalizing acc with
  | nil => exact close kept (of_decide_eq_true table)
  | cons p ps ih =>
    rw [allSmall,Bool.or_eq_true] at table
    rcases table with stop | cont
    · exact close kept (of_decide_eq_true stop)
    obtain ⟨r,lt,missing⟩ := adm p (pr p (List.mem_cons_self ..))
    apply ih (acc:=acc &&& skip L p r) (fun p m => pr p (List.mem_cons_of_mem _ m))
      _ (List.all_eq_true.mp cont r (List.mem_range.mpr lt))
    intro x hx
    rw [Nat.testBit_and,kept x hx,Bool.true_and]
    apply spread_keeps
    refine List.mem_filter.mpr ⟨List.mem_range.mpr
      (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (sub hx))),?_⟩
    simpa [atIndex x hx] using missing x hx

theorem size : sample.toFinset.card = 166 := by decide +kernel

def pl : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

theorem sample_check : allSmall sample pl (spread (List.range sample.length)) = true := by decide +kernel

theorem obstruction {S : Finset ℕ} (sub : S ⊆ sample.toFinset)
    (adm : Admissible S) : S.card ≤ 33 := by
  apply sound (ps:=pl) (acc:=spread (List.range sample.length))
    (by decide +kernel) (by decide +kernel) adm sub
  · intro x hx
    exact spread_keeps (List.mem_range.mpr
      (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (sub hx))))
  · exact sample_check

theorem range_of_cutoffs {k : ℕ}
    (univ : ∀ S : Finset ℕ, k ≤ S.card → ∃ H ⊆ S, H.card = 34 ∧ Admissible H) :
    167 ≤ k := by
  by_contra! h
  obtain ⟨H,sub,eq,adm⟩ := univ sample.toFinset (by rw [size];omega)
  have := obstruction sub adm
  omega

theorem upper : ∀ S : Finset ℕ, 181 ≤ S.card → ∃ H ⊆ S, H.card = 34 ∧ Admissible H :=
  Extract.Sites34.select


end Calculator.Selection
