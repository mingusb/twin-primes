import SinglePrice
namespace PrimeWindows.Regions.SinglePrice
open PrimeWindows.Regions.UnionPrice

set_option maxRecDepth 8000
set_option maxHeartbeats 30000000

theorem split (a b c q : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    total a c q = total a b q + total b c q := by
  have e : List.range' a (b-a) ++ List.range' b (c-b) = List.range' a (c-a) := by
    have h := List.range'_append_1 (s:=a) (m:=b-a) (n:=c-b)
    rwa [show a+(b-a) = b by omega,show b-a+(c-b) = c-a by omega] at h
  unfold total
  rw [← e,List.map_append,List.sum_append]



theorem piece {a b c q v w z : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (f : total a b q = v) (g : total b c q = w) (e : v + w = z) :
    total a c q = z :=
  (split a b c q ab bc).trans ((congrArg₂ Nat.add f g).trans e)


theorem p12_420_429 : total 420 429 1680 = 681815433 := by decide +kernel
theorem p12_429_439 : total 429 439 1680 = 743593901 := by decide +kernel
theorem p12_420_439 : total 420 439 1680 = 1425409334 := 
  @piece 420 429 439 1680 681815433 743593901 1425409334 (by decide) (by decide) p12_420_429 p12_429_439 (by decide)
theorem p12_439_449 : total 439 449 1680 = 729538212 := by decide +kernel
theorem p12_449_459 : total 449 459 1680 = 716120428 := by decide +kernel
theorem p12_439_459 : total 439 459 1680 = 1445658640 := 
  @piece 439 449 459 1680 729538212 716120428 1445658640 (by decide) (by decide) p12_439_449 p12_449_459 (by decide)
theorem p12_420_459 : total 420 459 1680 = 2871067974 := 
  @piece 420 439 459 1680 1425409334 1445658640 2871067974 (by decide) (by decide) p12_420_439 p12_439_459 (by decide)
theorem p12_459_468 : total 459 468 1680 = 633530347 := by decide +kernel
theorem p12_468_478 : total 468 478 1680 = 692240094 := by decide +kernel
theorem p12_459_478 : total 459 478 1680 = 1325770441 := 
  @piece 459 468 478 1680 633530347 692240094 1325770441 (by decide) (by decide) p12_459_468 p12_468_478 (by decide)
theorem p12_478_488 : total 478 488 1680 = 680452514 := by decide +kernel
theorem p12_488_498 : total 488 498 1680 = 669161308 := by decide +kernel
theorem p12_478_498 : total 478 498 1680 = 1349613822 := 
  @piece 478 488 498 1680 680452514 669161308 1349613822 (by decide) (by decide) p12_478_488 p12_488_498 (by decide)
theorem p12_459_498 : total 459 498 1680 = 2675384263 := 
  @piece 459 478 498 1680 1325770441 1349613822 2675384263 (by decide) (by decide) p12_459_478 p12_478_498 (by decide)
theorem p12_420_498 : total 420 498 1680 = 5546452237 := 
  @piece 420 459 498 1680 2871067974 2675384263 5546452237 (by decide) (by decide) p12_420_459 p12_459_498 (by decide)
theorem p12_498_507 : total 498 507 1680 = 592977713 := by decide +kernel
theorem p12_507_517 : total 507 517 1680 = 648972101 := by decide +kernel
theorem p12_498_517 : total 498 517 1680 = 1241949814 := 
  @piece 498 507 517 1680 592977713 648972101 1241949814 (by decide) (by decide) p12_498_507 p12_507_517 (by decide)
theorem p12_517_527 : total 517 527 1680 = 638962197 := by decide +kernel
theorem p12_527_537 : total 527 537 1680 = 629346308 := by decide +kernel
theorem p12_517_537 : total 517 537 1680 = 1268308505 := 
  @piece 517 527 537 1680 638962197 629346308 1268308505 (by decide) (by decide) p12_517_527 p12_527_537 (by decide)
theorem p12_498_537 : total 498 537 1680 = 2510258319 := 
  @piece 498 517 537 1680 1241949814 1268308505 2510258319 (by decide) (by decide) p12_498_517 p12_517_537 (by decide)
theorem p12_537_547 : total 537 547 1680 = 620102809 := by decide +kernel
theorem p12_547_557 : total 547 557 1680 = 611211701 := by decide +kernel
theorem p12_537_557 : total 537 557 1680 = 1231314510 := 
  @piece 537 547 557 1680 620102809 611211701 1231314510 (by decide) (by decide) p12_537_547 p12_547_557 (by decide)
theorem p12_557_567 : total 557 567 1680 = 602654363 := by decide +kernel
theorem p12_567_577 : total 567 577 1680 = 594413538 := by decide +kernel
theorem p12_557_577 : total 557 577 1680 = 1197067901 := 
  @piece 557 567 577 1680 602654363 594413538 1197067901 (by decide) (by decide) p12_557_567 p12_567_577 (by decide)
theorem p12_537_577 : total 537 577 1680 = 2428382411 := 
  @piece 537 557 577 1680 1231314510 1197067901 2428382411 (by decide) (by decide) p12_537_557 p12_557_577 (by decide)
theorem p12_498_577 : total 498 577 1680 = 4938640730 := 
  @piece 498 537 577 1680 2510258319 2428382411 4938640730 (by decide) (by decide) p12_498_537 p12_537_577 (by decide)
theorem p12_420_577 : total 420 577 1680 = 10485092967 := 
  @piece 420 498 577 1680 5546452237 4938640730 10485092967 (by decide) (by decide) p12_420_498 p12_498_577 (by decide)
theorem p12_577_586 : total 577 586 1680 = 528174858 := by decide +kernel
theorem p12_586_596 : total 586 596 1680 = 579571075 := by decide +kernel
theorem p12_577_596 : total 577 596 1680 = 1107745933 := 
  @piece 577 586 596 1680 528174858 579571075 1107745933 (by decide) (by decide) p12_577_586 p12_586_596 (by decide)
theorem p12_596_606 : total 596 606 1680 = 572160852 := by decide +kernel
theorem p12_606_616 : total 606 616 1680 = 565010173 := by decide +kernel
theorem p12_596_616 : total 596 616 1680 = 1137171025 := 
  @piece 596 606 616 1680 572160852 565010173 1137171025 (by decide) (by decide) p12_596_606 p12_606_616 (by decide)
theorem p12_577_616 : total 577 616 1680 = 2244916958 := 
  @piece 577 596 616 1680 1107745933 1137171025 2244916958 (by decide) (by decide) p12_577_596 p12_596_616 (by decide)
theorem p12_616_626 : total 616 626 1680 = 558106725 := by decide +kernel
theorem p12_626_636 : total 626 636 1680 = 551438916 := by decide +kernel
theorem p12_616_636 : total 616 636 1680 = 1109545641 := 
  @piece 616 626 636 1680 558106725 551438916 1109545641 (by decide) (by decide) p12_616_626 p12_626_636 (by decide)
theorem p12_636_646 : total 636 646 1680 = 544995967 := by decide +kernel
theorem p12_646_656 : total 646 656 1680 = 538767724 := by decide +kernel
theorem p12_636_656 : total 636 656 1680 = 1083763691 := 
  @piece 636 646 656 1680 544995967 538767724 1083763691 (by decide) (by decide) p12_636_646 p12_646_656 (by decide)
theorem p12_616_656 : total 616 656 1680 = 2193309332 := 
  @piece 616 636 656 1680 1109545641 1083763691 2193309332 (by decide) (by decide) p12_616_636 p12_636_656 (by decide)
theorem p12_577_656 : total 577 656 1680 = 4438226290 := 
  @piece 577 616 656 1680 2244916958 2193309332 4438226290 (by decide) (by decide) p12_577_616 p12_616_656 (by decide)
theorem p12_656_665 : total 656 665 1680 = 479735525 := by decide +kernel
theorem p12_665_675 : total 665 675 1680 = 527491823 := by decide +kernel
theorem p12_656_675 : total 656 675 1680 = 1007227348 := 
  @piece 656 665 675 1680 479735525 527491823 1007227348 (by decide) (by decide) p12_656_665 p12_665_675 (by decide)
theorem p12_675_685 : total 675 685 1680 = 521834231 := by decide +kernel
theorem p12_685_695 : total 685 695 1680 = 516357234 := by decide +kernel
theorem p12_675_695 : total 675 695 1680 = 1038191465 := 
  @piece 675 685 695 1680 521834231 516357234 1038191465 (by decide) (by decide) p12_675_685 p12_685_695 (by decide)
theorem p12_656_695 : total 656 695 1680 = 2045418813 := 
  @piece 656 675 695 1680 1007227348 1038191465 2045418813 (by decide) (by decide) p12_656_675 p12_675_695 (by decide)
theorem p12_695_705 : total 695 705 1680 = 511053299 := by decide +kernel
theorem p12_705_715 : total 705 715 1680 = 505915273 := by decide +kernel
theorem p12_695_715 : total 695 715 1680 = 1016968572 := 
  @piece 695 705 715 1680 511053299 505915273 1016968572 (by decide) (by decide) p12_695_705 p12_705_715 (by decide)
theorem p12_715_725 : total 715 725 1680 = 500936505 := by decide +kernel
theorem p12_725_735 : total 725 735 1680 = 496110635 := by decide +kernel
theorem p12_715_735 : total 715 735 1680 = 997047140 := 
  @piece 715 725 735 1680 500936505 496110635 997047140 (by decide) (by decide) p12_715_725 p12_725_735 (by decide)
theorem p12_695_735 : total 695 735 1680 = 2014015712 := 
  @piece 695 715 735 1680 1016968572 997047140 2014015712 (by decide) (by decide) p12_695_715 p12_715_735 (by decide)
theorem p12_656_735 : total 656 735 1680 = 4059434525 := 
  @piece 656 695 735 1680 2045418813 2014015712 4059434525 (by decide) (by decide) p12_656_695 p12_695_735 (by decide)
theorem p12_577_735 : total 577 735 1680 = 8497660815 := 
  @piece 577 656 735 1680 4438226290 4059434525 8497660815 (by decide) (by decide) p12_577_656 p12_656_735 (by decide)
theorem p12_420_735 : total 420 735 1680 = 18982753782 := 
  @piece 420 577 735 1680 10485092967 8497660815 18982753782 (by decide) (by decide) p12_420_577 p12_577_735 (by decide)
theorem p12_735_744 : total 735 744 1680 = 442494982 := by decide +kernel
theorem p12_744_754 : total 744 754 1680 = 487341482 := by decide +kernel
theorem p12_735_754 : total 735 754 1680 = 929836464 := 
  @piece 735 744 754 1680 442494982 487341482 929836464 (by decide) (by decide) p12_735_744 p12_744_754 (by decide)
theorem p12_754_764 : total 754 764 1680 = 482926261 := by decide +kernel
theorem p12_764_774 : total 764 774 1680 = 478642303 := by decide +kernel
theorem p12_754_774 : total 754 774 1680 = 961568564 := 
  @piece 754 764 774 1680 482926261 478642303 961568564 (by decide) (by decide) p12_754_764 p12_764_774 (by decide)
theorem p12_735_774 : total 735 774 1680 = 1891405028 := 
  @piece 735 754 774 1680 929836464 961568564 1891405028 (by decide) (by decide) p12_735_754 p12_754_774 (by decide)
theorem p12_774_783 : total 774 783 1680 = 427219862 := by decide +kernel
theorem p12_783_793 : total 783 793 1680 = 470847273 := by decide +kernel
theorem p12_774_793 : total 774 793 1680 = 898067135 := 
  @piece 774 783 793 1680 427219862 470847273 898067135 (by decide) (by decide) p12_774_783 p12_783_793 (by decide)
theorem p12_793_803 : total 793 803 1680 = 466917500 := by decide +kernel
theorem p12_803_813 : total 803 813 1680 = 463101443 := by decide +kernel
theorem p12_793_813 : total 793 813 1680 = 930018943 := 
  @piece 793 803 813 1680 466917500 463101443 930018943 (by decide) (by decide) p12_793_803 p12_803_813 (by decide)
theorem p12_774_813 : total 774 813 1680 = 1828086078 := 
  @piece 774 793 813 1680 898067135 930018943 1828086078 (by decide) (by decide) p12_774_793 p12_793_813 (by decide)
theorem p12_735_813 : total 735 813 1680 = 3719491106 := 
  @piece 735 774 813 1680 1891405028 1828086078 3719491106 (by decide) (by decide) p12_735_774 p12_774_813 (by decide)
theorem p12_813_822 : total 813 822 1680 = 413619355 := by decide +kernel
theorem p12_822_832 : total 822 832 1680 = 456150219 := by decide +kernel
theorem p12_813_832 : total 813 832 1680 = 869769574 := 
  @piece 813 822 832 1680 413619355 456150219 869769574 (by decide) (by decide) p12_813_822 p12_822_832 (by decide)
theorem p12_832_842 : total 832 842 1680 = 452642227 := by decide +kernel
theorem p12_842_852 : total 842 852 1680 = 449233604 := by decide +kernel
theorem p12_832_852 : total 832 852 1680 = 901875831 := 
  @piece 832 842 852 1680 452642227 449233604 901875831 (by decide) (by decide) p12_832_842 p12_842_852 (by decide)
theorem p12_813_852 : total 813 852 1680 = 1771645405 := 
  @piece 813 832 852 1680 869769574 901875831 1771645405 (by decide) (by decide) p12_813_832 p12_832_852 (by decide)
theorem p12_852_862 : total 852 862 1680 = 445921068 := by decide +kernel
theorem p12_862_872 : total 862 872 1680 = 442701507 := by decide +kernel
theorem p12_852_872 : total 852 872 1680 = 888622575 := 
  @piece 852 862 872 1680 445921068 442701507 888622575 (by decide) (by decide) p12_852_862 p12_862_872 (by decide)
theorem p12_872_882 : total 872 882 1680 = 439571948 := by decide +kernel
theorem p12_882_892 : total 882 892 1680 = 436529552 := by decide +kernel
theorem p12_872_892 : total 872 892 1680 = 876101500 := 
  @piece 872 882 892 1680 439571948 436529552 876101500 (by decide) (by decide) p12_872_882 p12_882_892 (by decide)
theorem p12_852_892 : total 852 892 1680 = 1764724075 := 
  @piece 852 872 892 1680 888622575 876101500 1764724075 (by decide) (by decide) p12_852_872 p12_872_892 (by decide)
theorem p12_813_892 : total 813 892 1680 = 3536369480 := 
  @piece 813 852 892 1680 1771645405 1764724075 3536369480 (by decide) (by decide) p12_813_852 p12_852_892 (by decide)
theorem p12_735_892 : total 735 892 1680 = 7255860586 := 
  @piece 735 813 892 1680 3719491106 3536369480 7255860586 (by decide) (by decide) p12_735_813 p12_813_892 (by decide)
theorem p12_892_901 : total 892 901 1680 = 390345252 := by decide +kernel
theorem p12_901_911 : total 901 911 1680 = 430979677 := by decide +kernel
theorem p12_892_911 : total 892 911 1680 = 821324929 := 
  @piece 892 901 911 1680 390345252 430979677 821324929 (by decide) (by decide) p12_892_901 p12_901_911 (by decide)
theorem p12_911_921 : total 911 921 1680 = 428175296 := by decide +kernel
theorem p12_921_931 : total 921 931 1680 = 425448287 := by decide +kernel
theorem p12_911_931 : total 911 931 1680 = 853623583 := 
  @piece 911 921 931 1680 428175296 425448287 853623583 (by decide) (by decide) p12_911_921 p12_921_931 (by decide)
theorem p12_892_931 : total 892 931 1680 = 1674948512 := 
  @piece 892 911 931 1680 821324929 853623583 1674948512 (by decide) (by decide) p12_892_911 p12_911_931 (by decide)
theorem p12_931_941 : total 931 941 1680 = 422796327 := by decide +kernel
theorem p12_941_951 : total 941 951 1680 = 420217305 := by decide +kernel
theorem p12_931_951 : total 931 951 1680 = 843013632 := 
  @piece 931 941 951 1680 422796327 420217305 843013632 (by decide) (by decide) p12_931_941 p12_941_951 (by decide)
theorem p12_951_961 : total 951 961 1680 = 417709184 := by decide +kernel
theorem p12_961_971 : total 961 971 1680 = 415269934 := by decide +kernel
theorem p12_951_971 : total 951 971 1680 = 832979118 := 
  @piece 951 961 971 1680 417709184 415269934 832979118 (by decide) (by decide) p12_951_961 p12_961_971 (by decide)
theorem p12_931_971 : total 931 971 1680 = 1675992750 := 
  @piece 931 951 971 1680 843013632 832979118 1675992750 (by decide) (by decide) p12_931_951 p12_951_971 (by decide)
theorem p12_892_971 : total 892 971 1680 = 3350941262 := 
  @piece 892 931 971 1680 1674948512 1675992750 3350941262 (by decide) (by decide) p12_892_931 p12_931_971 (by decide)
theorem p12_971_980 : total 971 980 1680 = 371712828 := by decide +kernel
theorem p12_980_990 : total 980 990 1680 = 410818527 := by decide +kernel
theorem p12_971_990 : total 971 990 1680 = 782531355 := 
  @piece 971 980 990 1680 371712828 410818527 782531355 (by decide) (by decide) p12_971_980 p12_980_990 (by decide)
theorem p12_990_1000 : total 990 1000 1680 = 408568711 := by decide +kernel
theorem p12_1000_1010 : total 1000 1010 1680 = 406380885 := by decide +kernel
theorem p12_990_1010 : total 990 1010 1680 = 814949596 := 
  @piece 990 1000 1010 1680 408568711 406380885 814949596 (by decide) (by decide) p12_990_1000 p12_1000_1010 (by decide)
theorem p12_971_1010 : total 971 1010 1680 = 1597480951 := 
  @piece 971 990 1010 1680 782531355 814949596 1597480951 (by decide) (by decide) p12_971_990 p12_990_1010 (by decide)
theorem p12_1010_1020 : total 1010 1020 1680 = 404253451 := by decide +kernel
theorem p12_1020_1030 : total 1020 1030 1680 = 402184903 := by decide +kernel
theorem p12_1010_1030 : total 1010 1030 1680 = 806438354 := 
  @piece 1010 1020 1030 1680 404253451 402184903 806438354 (by decide) (by decide) p12_1010_1020 p12_1020_1030 (by decide)
theorem p12_1030_1040 : total 1030 1040 1680 = 400173762 := by decide +kernel
theorem p12_1040_1050 : total 1040 1050 1680 = 398218586 := by decide +kernel
theorem p12_1030_1050 : total 1030 1050 1680 = 798392348 := 
  @piece 1030 1040 1050 1680 400173762 398218586 798392348 (by decide) (by decide) p12_1030_1040 p12_1040_1050 (by decide)
theorem p12_1010_1050 : total 1010 1050 1680 = 1604830702 := 
  @piece 1010 1030 1050 1680 806438354 798392348 1604830702 (by decide) (by decide) p12_1010_1030 p12_1030_1050 (by decide)
theorem p12_971_1050 : total 971 1050 1680 = 3202311653 := 
  @piece 971 1010 1050 1680 1597480951 1604830702 3202311653 (by decide) (by decide) p12_971_1010 p12_1010_1050 (by decide)
theorem p12_892_1050 : total 892 1050 1680 = 6553252915 := 
  @piece 892 971 1050 1680 3350941262 3202311653 6553252915 (by decide) (by decide) p12_892_971 p12_971_1050 (by decide)
theorem p12_735_1050 : total 735 1050 1680 = 13809113501 := 
  @piece 735 892 1050 1680 7255860586 6553252915 13809113501 (by decide) (by decide) p12_735_892 p12_892_1050 (by decide)
theorem p12_420_1050 : total 420 1050 1680 = 32791867283 := 
  @piece 420 735 1050 1680 18982753782 13809113501 32791867283 (by decide) (by decide) p12_420_735 p12_735_1050 (by decide)
theorem p12_1050_1059 : total 1050 1059 1680 = 356770294 := by decide +kernel
theorem p12_1059_1069 : total 1059 1069 1680 = 394653360 := by decide +kernel
theorem p12_1050_1069 : total 1050 1069 1680 = 751423654 := 
  @piece 1050 1059 1069 1680 356770294 394653360 751423654 (by decide) (by decide) p12_1050_1059 p12_1059_1069 (by decide)
theorem p12_1069_1079 : total 1069 1079 1680 = 392853191 := by decide +kernel
theorem p12_1079_1089 : total 1079 1089 1680 = 391104122 := by decide +kernel
theorem p12_1069_1089 : total 1069 1089 1680 = 783957313 := 
  @piece 1069 1079 1089 1680 392853191 391104122 783957313 (by decide) (by decide) p12_1069_1079 p12_1079_1089 (by decide)
theorem p12_1050_1089 : total 1050 1089 1680 = 1535380967 := 
  @piece 1050 1069 1089 1680 751423654 783957313 1535380967 (by decide) (by decide) p12_1050_1069 p12_1069_1089 (by decide)
theorem p12_1089_1098 : total 1089 1098 1680 = 350539517 := by decide +kernel
theorem p12_1098_1108 : total 1098 1108 1680 = 387917451 := by decide +kernel
theorem p12_1089_1108 : total 1089 1108 1680 = 738456968 := 
  @piece 1089 1098 1108 1680 350539517 387917451 738456968 (by decide) (by decide) p12_1089_1098 p12_1098_1108 (by decide)
theorem p12_1108_1118 : total 1108 1118 1680 = 386310169 := by decide +kernel
theorem p12_1118_1128 : total 1118 1128 1680 = 384749721 := by decide +kernel
theorem p12_1108_1128 : total 1108 1128 1680 = 771059890 := 
  @piece 1108 1118 1128 1680 386310169 384749721 771059890 (by decide) (by decide) p12_1108_1118 p12_1118_1128 (by decide)
theorem p12_1089_1128 : total 1089 1128 1680 = 1509516858 := 
  @piece 1089 1108 1128 1680 738456968 771059890 1509516858 (by decide) (by decide) p12_1089_1108 p12_1108_1128 (by decide)
theorem p12_1050_1128 : total 1050 1128 1680 = 3044897825 := 
  @piece 1050 1089 1128 1680 1535380967 1509516858 3044897825 (by decide) (by decide) p12_1050_1089 p12_1089_1128 (by decide)
theorem p12_1128_1137 : total 1128 1137 1680 = 344978539 := by decide +kernel
theorem p12_1137_1147 : total 1137 1147 1680 = 381910555 := by decide +kernel
theorem p12_1128_1147 : total 1128 1147 1680 = 726889094 := 
  @piece 1128 1137 1147 1680 344978539 381910555 726889094 (by decide) (by decide) p12_1128_1137 p12_1137_1147 (by decide)
theorem p12_1147_1157 : total 1147 1157 1680 = 380480639 := by decide +kernel
theorem p12_1157_1167 : total 1157 1167 1680 = 379021082 := by decide +kernel
theorem p12_1147_1167 : total 1147 1167 1680 = 759501721 := 
  @piece 1147 1157 1167 1680 380480639 379021082 759501721 (by decide) (by decide) p12_1147_1157 p12_1157_1167 (by decide)
theorem p12_1128_1167 : total 1128 1167 1680 = 1486390815 := 
  @piece 1128 1147 1167 1680 726889094 759501721 1486390815 (by decide) (by decide) p12_1128_1147 p12_1147_1167 (by decide)
theorem p12_1167_1177 : total 1167 1177 1680 = 376050458 := by decide +kernel
theorem p12_1177_1187 : total 1177 1187 1680 = 370196972 := by decide +kernel
theorem p12_1167_1187 : total 1167 1187 1680 = 746247430 := 
  @piece 1167 1177 1187 1680 376050458 370196972 746247430 (by decide) (by decide) p12_1167_1177 p12_1177_1187 (by decide)
theorem p12_1187_1197 : total 1187 1197 1680 = 361443029 := by decide +kernel
theorem p12_1197_1207 : total 1197 1207 1680 = 349824056 := by decide +kernel
theorem p12_1187_1207 : total 1187 1207 1680 = 711267085 := 
  @piece 1187 1197 1207 1680 361443029 349824056 711267085 (by decide) (by decide) p12_1187_1197 p12_1197_1207 (by decide)
theorem p12_1167_1207 : total 1167 1207 1680 = 1457514515 := 
  @piece 1167 1187 1207 1680 746247430 711267085 1457514515 (by decide) (by decide) p12_1167_1187 p12_1187_1207 (by decide)
theorem p12_1128_1207 : total 1128 1207 1680 = 2943905330 := 
  @piece 1128 1167 1207 1680 1486390815 1457514515 2943905330 (by decide) (by decide) p12_1128_1167 p12_1167_1207 (by decide)
theorem p12_1050_1207 : total 1050 1207 1680 = 5988803155 := 
  @piece 1050 1128 1207 1680 3044897825 2943905330 5988803155 (by decide) (by decide) p12_1050_1128 p12_1128_1207 (by decide)
theorem p12_1207_1216 : total 1207 1216 1680 = 302646372 := by decide +kernel
theorem p12_1216_1226 : total 1216 1226 1680 = 319988125 := by decide +kernel
theorem p12_1207_1226 : total 1207 1226 1680 = 622634497 := 
  @piece 1207 1216 1226 1680 302646372 319988125 622634497 (by decide) (by decide) p12_1207_1216 p12_1216_1226 (by decide)
theorem p12_1226_1236 : total 1226 1236 1680 = 300244450 := by decide +kernel
theorem p12_1236_1246 : total 1236 1246 1680 = 277757349 := by decide +kernel
theorem p12_1226_1246 : total 1226 1246 1680 = 578001799 := 
  @piece 1226 1236 1246 1680 300244450 277757349 578001799 (by decide) (by decide) p12_1226_1236 p12_1236_1246 (by decide)
theorem p12_1207_1246 : total 1207 1246 1680 = 1200636296 := 
  @piece 1207 1226 1246 1680 622634497 578001799 1200636296 (by decide) (by decide) p12_1207_1226 p12_1226_1246 (by decide)
theorem p12_1246_1256 : total 1246 1256 1680 = 252554118 := by decide +kernel
theorem p12_1256_1266 : total 1256 1266 1680 = 225167122 := by decide +kernel
theorem p12_1246_1266 : total 1246 1266 1680 = 477721240 := 
  @piece 1246 1256 1266 1680 252554118 225167122 477721240 (by decide) (by decide) p12_1246_1256 p12_1256_1266 (by decide)
theorem p12_1266_1276 : total 1266 1276 1680 = 204793047 := by decide +kernel
theorem p12_1276_1286 : total 1276 1286 1680 = 199668033 := by decide +kernel
theorem p12_1266_1286 : total 1266 1286 1680 = 404461080 := 
  @piece 1266 1276 1286 1680 204793047 199668033 404461080 (by decide) (by decide) p12_1266_1276 p12_1276_1286 (by decide)
theorem p12_1246_1286 : total 1246 1286 1680 = 882182320 := 
  @piece 1246 1266 1286 1680 477721240 404461080 882182320 (by decide) (by decide) p12_1246_1266 p12_1266_1286 (by decide)
theorem p12_1207_1286 : total 1207 1286 1680 = 2082818616 := 
  @piece 1207 1246 1286 1680 1200636296 882182320 2082818616 (by decide) (by decide) p12_1207_1246 p12_1246_1286 (by decide)
theorem p12_1286_1295 : total 1286 1295 1680 = 188085143 := by decide +kernel
theorem p12_1295_1305 : total 1295 1305 1680 = 228252309 := by decide +kernel
theorem p12_1286_1305 : total 1286 1305 1680 = 416337452 := 
  @piece 1286 1295 1305 1680 188085143 228252309 416337452 (by decide) (by decide) p12_1286_1295 p12_1295_1305 (by decide)
theorem p12_1305_1315 : total 1305 1315 1680 = 247966683 := by decide +kernel
theorem p12_1315_1325 : total 1315 1325 1680 = 265915997 := by decide +kernel
theorem p12_1305_1325 : total 1305 1325 1680 = 513882680 := 
  @piece 1305 1315 1325 1680 247966683 265915997 513882680 (by decide) (by decide) p12_1305_1315 p12_1315_1325 (by decide)
theorem p12_1286_1325 : total 1286 1325 1680 = 930220132 := 
  @piece 1286 1305 1325 1680 416337452 513882680 930220132 (by decide) (by decide) p12_1286_1305 p12_1305_1325 (by decide)
theorem p12_1325_1335 : total 1325 1335 1680 = 282112651 := by decide +kernel
theorem p12_1335_1345 : total 1335 1345 1680 = 296568195 := by decide +kernel
theorem p12_1325_1345 : total 1325 1345 1680 = 578680846 := 
  @piece 1325 1335 1345 1680 282112651 296568195 578680846 (by decide) (by decide) p12_1325_1335 p12_1335_1345 (by decide)
theorem p12_1345_1355 : total 1345 1355 1680 = 309293320 := by decide +kernel
theorem p12_1355_1365 : total 1355 1365 1680 = 320297903 := by decide +kernel
theorem p12_1345_1365 : total 1345 1365 1680 = 629591223 := 
  @piece 1345 1355 1365 1680 309293320 320297903 629591223 (by decide) (by decide) p12_1345_1355 p12_1355_1365 (by decide)
theorem p12_1325_1365 : total 1325 1365 1680 = 1208272069 := 
  @piece 1325 1345 1365 1680 578680846 629591223 1208272069 (by decide) (by decide) p12_1325_1345 p12_1345_1365 (by decide)
theorem p12_1286_1365 : total 1286 1365 1680 = 2138492201 := 
  @piece 1286 1325 1365 1680 930220132 1208272069 2138492201 (by decide) (by decide) p12_1286_1325 p12_1325_1365 (by decide)
theorem p12_1207_1365 : total 1207 1365 1680 = 4221310817 := 
  @piece 1207 1286 1365 1680 2082818616 2138492201 4221310817 (by decide) (by decide) p12_1207_1286 p12_1286_1365 (by decide)
theorem p12_1050_1365 : total 1050 1365 1680 = 10210113972 := 
  @piece 1050 1207 1365 1680 5988803155 4221310817 10210113972 (by decide) (by decide) p12_1050_1207 p12_1207_1365 (by decide)
theorem p12_1365_1374 : total 1365 1374 1680 = 296303946 := by decide +kernel
theorem p12_1374_1384 : total 1374 1384 1680 = 336489956 := by decide +kernel
theorem p12_1365_1384 : total 1365 1384 1680 = 632793902 := 
  @piece 1365 1374 1384 1680 296303946 336489956 632793902 (by decide) (by decide) p12_1365_1374 p12_1374_1384 (by decide)
theorem p12_1384_1394 : total 1384 1394 1680 = 342553713 := by decide +kernel
theorem p12_1394_1404 : total 1394 1404 1680 = 346928051 := by decide +kernel
theorem p12_1384_1404 : total 1384 1404 1680 = 689481764 := 
  @piece 1384 1394 1404 1680 342553713 346928051 689481764 (by decide) (by decide) p12_1384_1394 p12_1394_1404 (by decide)
theorem p12_1365_1404 : total 1365 1404 1680 = 1322275666 := 
  @piece 1365 1384 1404 1680 632793902 689481764 1322275666 (by decide) (by decide) p12_1365_1384 p12_1384_1404 (by decide)
theorem p12_1404_1413 : total 1404 1413 1680 = 314575712 := by decide +kernel
theorem p12_1413_1423 : total 1413 1423 1680 = 350613624 := by decide +kernel
theorem p12_1404_1423 : total 1404 1423 1680 = 665189336 := 
  @piece 1404 1413 1423 1680 314575712 350613624 665189336 (by decide) (by decide) p12_1404_1413 p12_1413_1423 (by decide)
theorem p12_1423_1433 : total 1423 1433 1680 = 347836299 := by decide +kernel
theorem p12_1433_1443 : total 1433 1443 1680 = 334836065 := by decide +kernel
theorem p12_1423_1443 : total 1423 1443 1680 = 682672364 := 
  @piece 1423 1433 1443 1680 347836299 334836065 682672364 (by decide) (by decide) p12_1423_1433 p12_1433_1443 (by decide)
theorem p12_1404_1443 : total 1404 1443 1680 = 1347861700 := 
  @piece 1404 1423 1443 1680 665189336 682672364 1347861700 (by decide) (by decide) p12_1404_1423 p12_1423_1443 (by decide)
theorem p12_1365_1443 : total 1365 1443 1680 = 2670137366 := 
  @piece 1365 1404 1443 1680 1322275666 1347861700 2670137366 (by decide) (by decide) p12_1365_1404 p12_1404_1443 (by decide)
theorem p12_1443_1452 : total 1443 1452 1680 = 281001984 := by decide +kernel
theorem p12_1452_1462 : total 1452 1462 1680 = 279455398 := by decide +kernel
theorem p12_1443_1462 : total 1443 1462 1680 = 560457382 := 
  @piece 1443 1452 1462 1680 281001984 279455398 560457382 (by decide) (by decide) p12_1443_1452 p12_1452_1462 (by decide)
theorem p12_1462_1472 : total 1462 1472 1680 = 234387011 := by decide +kernel
theorem p12_1472_1482 : total 1472 1482 1680 = 183146665 := by decide +kernel
theorem p12_1462_1482 : total 1462 1482 1680 = 417533676 := 
  @piece 1462 1472 1482 1680 234387011 183146665 417533676 (by decide) (by decide) p12_1462_1472 p12_1472_1482 (by decide)
theorem p12_1443_1482 : total 1443 1482 1680 = 977991058 := 
  @piece 1443 1462 1482 1680 560457382 417533676 977991058 (by decide) (by decide) p12_1443_1462 p12_1462_1482 (by decide)
theorem p12_1482_1492 : total 1482 1492 1680 = 136987830 := by decide +kernel
theorem p12_1492_1502 : total 1492 1502 1680 = 97535478 := by decide +kernel
theorem p12_1482_1502 : total 1482 1502 1680 = 234523308 := 
  @piece 1482 1492 1502 1680 136987830 97535478 234523308 (by decide) (by decide) p12_1482_1492 p12_1492_1502 (by decide)
theorem p12_1502_1512 : total 1502 1512 1680 = 64784038 := by decide +kernel
theorem p12_1512_1522 : total 1512 1522 1680 = 38730824 := by decide +kernel
theorem p12_1502_1522 : total 1502 1522 1680 = 103514862 := 
  @piece 1502 1512 1522 1680 64784038 38730824 103514862 (by decide) (by decide) p12_1502_1512 p12_1512_1522 (by decide)
theorem p12_1482_1522 : total 1482 1522 1680 = 338038170 := 
  @piece 1482 1502 1522 1680 234523308 103514862 338038170 (by decide) (by decide) p12_1482_1502 p12_1502_1522 (by decide)
theorem p12_1443_1522 : total 1443 1522 1680 = 1316029228 := 
  @piece 1443 1482 1522 1680 977991058 338038170 1316029228 (by decide) (by decide) p12_1443_1482 p12_1482_1522 (by decide)
theorem p12_1365_1522 : total 1365 1522 1680 = 3986166594 := 
  @piece 1365 1443 1522 1680 2670137366 1316029228 3986166594 (by decide) (by decide) p12_1365_1443 p12_1443_1522 (by decide)
theorem p12_1522_1531 : total 1522 1531 1680 = 18118202 := by decide +kernel
theorem p12_1531_1541 : total 1531 1541 1680 = 7685201 := by decide +kernel
theorem p12_1522_1541 : total 1522 1541 1680 = 25803403 := 
  @piece 1522 1531 1541 1680 18118202 7685201 25803403 (by decide) (by decide) p12_1522_1531 p12_1531_1541 (by decide)
theorem p12_1541_1551 : total 1541 1551 1680 = 1066085 := by decide +kernel
theorem p12_1551_1561 : total 1551 1561 1680 = 0 := by decide +kernel
theorem p12_1541_1561 : total 1541 1561 1680 = 1066085 := 
  @piece 1541 1551 1561 1680 1066085 0 1066085 (by decide) (by decide) p12_1541_1551 p12_1551_1561 (by decide)
theorem p12_1522_1561 : total 1522 1561 1680 = 26869488 := 
  @piece 1522 1541 1561 1680 25803403 1066085 26869488 (by decide) (by decide) p12_1522_1541 p12_1541_1561 (by decide)
theorem p12_1561_1571 : total 1561 1571 1680 = 0 := by decide +kernel
theorem p12_1571_1581 : total 1571 1581 1680 = 0 := by decide +kernel
theorem p12_1561_1581 : total 1561 1581 1680 = 0 := 
  @piece 1561 1571 1581 1680 0 0 0 (by decide) (by decide) p12_1561_1571 p12_1571_1581 (by decide)
theorem p12_1581_1591 : total 1581 1591 1680 = 0 := by decide +kernel
theorem p12_1591_1601 : total 1591 1601 1680 = 0 := by decide +kernel
theorem p12_1581_1601 : total 1581 1601 1680 = 0 := 
  @piece 1581 1591 1601 1680 0 0 0 (by decide) (by decide) p12_1581_1591 p12_1591_1601 (by decide)
theorem p12_1561_1601 : total 1561 1601 1680 = 0 := 
  @piece 1561 1581 1601 1680 0 0 0 (by decide) (by decide) p12_1561_1581 p12_1581_1601 (by decide)
theorem p12_1522_1601 : total 1522 1601 1680 = 26869488 := 
  @piece 1522 1561 1601 1680 26869488 0 26869488 (by decide) (by decide) p12_1522_1561 p12_1561_1601 (by decide)
theorem p12_1601_1610 : total 1601 1610 1680 = 0 := by decide +kernel
theorem p12_1610_1620 : total 1610 1620 1680 = 0 := by decide +kernel
theorem p12_1601_1620 : total 1601 1620 1680 = 0 := 
  @piece 1601 1610 1620 1680 0 0 0 (by decide) (by decide) p12_1601_1610 p12_1610_1620 (by decide)
theorem p12_1620_1630 : total 1620 1630 1680 = 0 := by decide +kernel
theorem p12_1630_1640 : total 1630 1640 1680 = 0 := by decide +kernel
theorem p12_1620_1640 : total 1620 1640 1680 = 0 := 
  @piece 1620 1630 1640 1680 0 0 0 (by decide) (by decide) p12_1620_1630 p12_1630_1640 (by decide)
theorem p12_1601_1640 : total 1601 1640 1680 = 0 := 
  @piece 1601 1620 1640 1680 0 0 0 (by decide) (by decide) p12_1601_1620 p12_1620_1640 (by decide)
theorem p12_1640_1650 : total 1640 1650 1680 = 0 := by decide +kernel
theorem p12_1650_1660 : total 1650 1660 1680 = 0 := by decide +kernel
theorem p12_1640_1660 : total 1640 1660 1680 = 0 := 
  @piece 1640 1650 1660 1680 0 0 0 (by decide) (by decide) p12_1640_1650 p12_1650_1660 (by decide)
theorem p12_1660_1670 : total 1660 1670 1680 = 0 := by decide +kernel
theorem p12_1670_1680 : total 1670 1680 1680 = 0 := by decide +kernel
theorem p12_1660_1680 : total 1660 1680 1680 = 0 := 
  @piece 1660 1670 1680 1680 0 0 0 (by decide) (by decide) p12_1660_1670 p12_1670_1680 (by decide)
theorem p12_1640_1680 : total 1640 1680 1680 = 0 := 
  @piece 1640 1660 1680 1680 0 0 0 (by decide) (by decide) p12_1640_1660 p12_1660_1680 (by decide)
theorem p12_1601_1680 : total 1601 1680 1680 = 0 := 
  @piece 1601 1640 1680 1680 0 0 0 (by decide) (by decide) p12_1601_1640 p12_1640_1680 (by decide)
theorem p12_1522_1680 : total 1522 1680 1680 = 26869488 := 
  @piece 1522 1601 1680 1680 26869488 0 26869488 (by decide) (by decide) p12_1522_1601 p12_1601_1680 (by decide)
theorem p12_1365_1680 : total 1365 1680 1680 = 4013036082 := 
  @piece 1365 1522 1680 1680 3986166594 26869488 4013036082 (by decide) (by decide) p12_1365_1522 p12_1522_1680 (by decide)
theorem p12_1050_1680 : total 1050 1680 1680 = 14223150054 := 
  @piece 1050 1365 1680 1680 10210113972 4013036082 14223150054 (by decide) (by decide) p12_1050_1365 p12_1365_1680 (by decide)
theorem p12_420_1680 : total 420 1680 1680 = 47015017337 := 
  @piece 420 1050 1680 1680 32791867283 14223150054 47015017337 (by decide) (by decide) p12_420_1050 p12_1050_1680 (by decide)
theorem row12 : total 420 1680 1680 = 47015017337 := p12_420_1680
#print axioms row12
theorem p13_700_711 : total 700 711 1440 = 559029578 := by decide +kernel
theorem p13_711_723 : total 711 723 1440 = 602899969 := by decide +kernel
theorem p13_700_723 : total 700 723 1440 = 1161929547 := 
  @piece 700 711 723 1440 559029578 602899969 1161929547 (by decide) (by decide) p13_700_711 p13_711_723 (by decide)
theorem p13_723_734 : total 723 734 1440 = 546508931 := by decide +kernel
theorem p13_734_746 : total 734 746 1440 = 589721091 := by decide +kernel
theorem p13_723_746 : total 723 746 1440 = 1136230022 := 
  @piece 723 734 746 1440 546508931 589721091 1136230022 (by decide) (by decide) p13_723_734 p13_734_746 (by decide)
theorem p13_700_746 : total 700 746 1440 = 2298159569 := 
  @piece 700 723 746 1440 1161929547 1136230022 2298159569 (by decide) (by decide) p13_700_723 p13_723_746 (by decide)
theorem p13_746_757 : total 746 757 1440 = 534848914 := by decide +kernel
theorem p13_757_769 : total 757 769 1440 = 577439475 := by decide +kernel
theorem p13_746_769 : total 746 769 1440 = 1112288389 := 
  @piece 746 757 769 1440 534848914 577439475 1112288389 (by decide) (by decide) p13_746_757 p13_757_769 (by decide)
theorem p13_769_780 : total 769 780 1440 = 523975532 := by decide +kernel
theorem p13_780_792 : total 780 792 1440 = 565979308 := by decide +kernel
theorem p13_769_792 : total 769 792 1440 = 1089954840 := 
  @piece 769 780 792 1440 523975532 565979308 1089954840 (by decide) (by decide) p13_769_780 p13_780_792 (by decide)
theorem p13_746_792 : total 746 792 1440 = 2202243229 := 
  @piece 746 769 792 1440 1112288389 1089954840 2202243229 (by decide) (by decide) p13_746_769 p13_769_792 (by decide)
theorem p13_700_792 : total 700 792 1440 = 4500402798 := 
  @piece 700 746 792 1440 2298159569 2202243229 4500402798 (by decide) (by decide) p13_700_746 p13_746_792 (by decide)
theorem p13_792_803 : total 792 803 1440 = 513823470 := by decide +kernel
theorem p13_803_815 : total 803 815 1440 = 555273531 := by decide +kernel
theorem p13_792_815 : total 792 815 1440 = 1069097001 := 
  @piece 792 803 815 1440 513823470 555273531 1069097001 (by decide) (by decide) p13_792_803 p13_803_815 (by decide)
theorem p13_815_826 : total 815 826 1440 = 504334813 := by decide +kernel
theorem p13_826_838 : total 826 838 1440 = 545262526 := by decide +kernel
theorem p13_815_838 : total 815 838 1440 = 1049597339 := 
  @piece 815 826 838 1440 504334813 545262526 1049597339 (by decide) (by decide) p13_815_826 p13_826_838 (by decide)
theorem p13_792_838 : total 792 838 1440 = 2118694340 := 
  @piece 792 815 838 1440 1069097001 1049597339 2118694340 (by decide) (by decide) p13_792_815 p13_815_838 (by decide)
theorem p13_838_849 : total 838 849 1440 = 495458033 := by decide +kernel
theorem p13_849_861 : total 849 861 1440 = 535893298 := by decide +kernel
theorem p13_838_861 : total 838 861 1440 = 1031351331 := 
  @piece 838 849 861 1440 495458033 535893298 1031351331 (by decide) (by decide) p13_838_849 p13_849_861 (by decide)
theorem p13_861_873 : total 861 873 1440 = 531243791 := by decide +kernel
theorem p13_873_885 : total 873 885 1440 = 526749807 := by decide +kernel
theorem p13_861_885 : total 861 885 1440 = 1057993598 := 
  @piece 861 873 885 1440 531243791 526749807 1057993598 (by decide) (by decide) p13_861_873 p13_873_885 (by decide)
theorem p13_838_885 : total 838 885 1440 = 2089344929 := 
  @piece 838 861 885 1440 1031351331 1057993598 2089344929 (by decide) (by decide) p13_838_861 p13_861_885 (by decide)
theorem p13_792_885 : total 792 885 1440 = 4208039269 := 
  @piece 792 838 885 1440 2118694340 2089344929 4208039269 (by decide) (by decide) p13_792_838 p13_838_885 (by decide)
theorem p13_700_885 : total 700 885 1440 = 8708442067 := 
  @piece 700 792 885 1440 4500402798 4208039269 8708442067 (by decide) (by decide) p13_700_792 p13_792_885 (by decide)
theorem p13_885_896 : total 885 896 1440 = 479034100 := by decide +kernel
theorem p13_896_908 : total 896 908 1440 = 518550086 := by decide +kernel
theorem p13_885_908 : total 885 908 1440 = 997584186 := 
  @piece 885 896 908 1440 479034100 518550086 997584186 (by decide) (by decide) p13_885_896 p13_896_908 (by decide)
theorem p13_908_919 : total 908 919 1440 = 471756706 := by decide +kernel
theorem p13_919_931 : total 919 931 1440 = 510862744 := by decide +kernel
theorem p13_908_931 : total 908 931 1440 = 982619450 := 
  @piece 908 919 931 1440 471756706 510862744 982619450 (by decide) (by decide) p13_908_919 p13_919_931 (by decide)
theorem p13_885_931 : total 885 931 1440 = 1980203636 := 
  @piece 885 908 931 1440 997584186 982619450 1980203636 (by decide) (by decide) p13_885_908 p13_908_931 (by decide)
theorem p13_931_942 : total 931 942 1440 = 464932923 := by decide +kernel
theorem p13_942_954 : total 942 954 1440 = 503653653 := by decide +kernel
theorem p13_931_954 : total 931 954 1440 = 968586576 := 
  @piece 931 942 954 1440 464932923 503653653 968586576 (by decide) (by decide) p13_931_942 p13_942_954 (by decide)
theorem p13_954_965 : total 954 965 1440 = 458533127 := by decide +kernel
theorem p13_965_977 : total 965 977 1440 = 496892133 := by decide +kernel
theorem p13_954_977 : total 954 977 1440 = 955425260 := 
  @piece 954 965 977 1440 458533127 496892133 955425260 (by decide) (by decide) p13_954_965 p13_965_977 (by decide)
theorem p13_931_977 : total 931 977 1440 = 1924011836 := 
  @piece 931 954 977 1440 968586576 955425260 1924011836 (by decide) (by decide) p13_931_954 p13_954_977 (by decide)
theorem p13_885_977 : total 885 977 1440 = 3904215472 := 
  @piece 885 931 977 1440 1980203636 1924011836 3904215472 (by decide) (by decide) p13_885_931 p13_931_977 (by decide)
theorem p13_977_988 : total 977 988 1440 = 452530563 := by decide +kernel
theorem p13_988_1000 : total 988 1000 1440 = 490550417 := by decide +kernel
theorem p13_977_1000 : total 977 1000 1440 = 943080980 := 
  @piece 977 988 1000 1440 452530563 490550417 943080980 (by decide) (by decide) p13_977_988 p13_988_1000 (by decide)
theorem p13_1000_1011 : total 1000 1011 1440 = 446900978 := by decide +kernel
theorem p13_1011_1023 : total 1011 1023 1440 = 484603387 := by decide +kernel
theorem p13_1000_1023 : total 1000 1023 1440 = 931504365 := 
  @piece 1000 1011 1023 1440 446900978 484603387 931504365 (by decide) (by decide) p13_1000_1011 p13_1011_1023 (by decide)
theorem p13_977_1023 : total 977 1023 1440 = 1874585345 := 
  @piece 977 1000 1023 1440 943080980 931504365 1874585345 (by decide) (by decide) p13_977_1000 p13_1000_1023 (by decide)
theorem p13_1023_1034 : total 1023 1034 1440 = 441622555 := by decide +kernel
theorem p13_1034_1046 : total 1034 1046 1440 = 479028326 := by decide +kernel
theorem p13_1023_1046 : total 1023 1046 1440 = 920650881 := 
  @piece 1023 1034 1046 1440 441622555 479028326 920650881 (by decide) (by decide) p13_1023_1034 p13_1034_1046 (by decide)
theorem p13_1046_1058 : total 1046 1058 1440 = 476260294 := by decide +kernel
theorem p13_1058_1070 : total 1058 1070 1440 = 473585176 := by decide +kernel
theorem p13_1046_1070 : total 1046 1070 1440 = 949845470 := 
  @piece 1046 1058 1070 1440 476260294 473585176 949845470 (by decide) (by decide) p13_1046_1058 p13_1058_1070 (by decide)
theorem p13_1023_1070 : total 1023 1070 1440 = 1870496351 := 
  @piece 1023 1046 1070 1440 920650881 949845470 1870496351 (by decide) (by decide) p13_1023_1046 p13_1046_1070 (by decide)
theorem p13_977_1070 : total 977 1070 1440 = 3745081696 := 
  @piece 977 1023 1070 1440 1874585345 1870496351 3745081696 (by decide) (by decide) p13_977_1023 p13_1023_1070 (by decide)
theorem p13_885_1070 : total 885 1070 1440 = 7649297168 := 
  @piece 885 977 1070 1440 3904215472 3745081696 7649297168 (by decide) (by decide) p13_885_977 p13_977_1070 (by decide)
theorem p13_700_1070 : total 700 1070 1440 = 16357739235 := 
  @piece 700 885 1070 1440 8708442067 7649297168 16357739235 (by decide) (by decide) p13_700_885 p13_885_1070 (by decide)
theorem p13_1070_1081 : total 1070 1081 1440 = 431846860 := by decide +kernel
theorem p13_1081_1093 : total 1081 1093 1440 = 468708098 := by decide +kernel
theorem p13_1070_1093 : total 1070 1093 1440 = 900554958 := 
  @piece 1070 1081 1093 1440 431846860 468708098 900554958 (by decide) (by decide) p13_1070_1081 p13_1081_1093 (by decide)
theorem p13_1093_1104 : total 1093 1104 1440 = 427522399 := by decide +kernel
theorem p13_1104_1116 : total 1104 1116 1440 = 464145902 := by decide +kernel
theorem p13_1093_1116 : total 1093 1116 1440 = 891668301 := 
  @piece 1093 1104 1116 1440 427522399 464145902 891668301 (by decide) (by decide) p13_1093_1104 p13_1104_1116 (by decide)
theorem p13_1070_1116 : total 1070 1116 1440 = 1792223259 := 
  @piece 1070 1093 1116 1440 900554958 891668301 1792223259 (by decide) (by decide) p13_1070_1093 p13_1093_1116 (by decide)
theorem p13_1116_1127 : total 1116 1127 1440 = 423479370 := by decide +kernel
theorem p13_1127_1139 : total 1127 1139 1440 = 459883213 := by decide +kernel
theorem p13_1116_1139 : total 1116 1139 1440 = 883362583 := 
  @piece 1116 1127 1139 1440 423479370 459883213 883362583 (by decide) (by decide) p13_1116_1127 p13_1127_1139 (by decide)
theorem p13_1139_1150 : total 1139 1150 1440 = 419704295 := by decide +kernel
theorem p13_1150_1162 : total 1150 1162 1440 = 455905967 := by decide +kernel
theorem p13_1139_1162 : total 1139 1162 1440 = 875610262 := 
  @piece 1139 1150 1162 1440 419704295 455905967 875610262 (by decide) (by decide) p13_1139_1150 p13_1150_1162 (by decide)
theorem p13_1116_1162 : total 1116 1162 1440 = 1758972845 := 
  @piece 1116 1139 1162 1440 883362583 875610262 1758972845 (by decide) (by decide) p13_1116_1139 p13_1139_1162 (by decide)
theorem p13_1070_1162 : total 1070 1162 1440 = 3551196104 := 
  @piece 1070 1116 1162 1440 1792223259 1758972845 3551196104 (by decide) (by decide) p13_1070_1116 p13_1116_1162 (by decide)
theorem p13_1162_1173 : total 1162 1173 1440 = 415472437 := by decide +kernel
theorem p13_1173_1185 : total 1173 1185 1440 = 446647021 := by decide +kernel
theorem p13_1162_1185 : total 1162 1185 1440 = 862119458 := 
  @piece 1162 1173 1185 1440 415472437 446647021 862119458 (by decide) (by decide) p13_1162_1173 p13_1173_1185 (by decide)
theorem p13_1185_1196 : total 1185 1196 1440 = 399256788 := by decide +kernel
theorem p13_1196_1208 : total 1196 1208 1440 = 419744001 := by decide +kernel
theorem p13_1185_1208 : total 1185 1208 1440 = 819000789 := 
  @piece 1185 1196 1208 1440 399256788 419744001 819000789 (by decide) (by decide) p13_1185_1196 p13_1196_1208 (by decide)
theorem p13_1162_1208 : total 1162 1208 1440 = 1681120247 := 
  @piece 1162 1185 1208 1440 862119458 819000789 1681120247 (by decide) (by decide) p13_1162_1185 p13_1185_1208 (by decide)
theorem p13_1208_1219 : total 1208 1219 1440 = 366165118 := by decide +kernel
theorem p13_1219_1231 : total 1219 1231 1440 = 374828200 := by decide +kernel
theorem p13_1208_1231 : total 1208 1231 1440 = 740993318 := 
  @piece 1208 1219 1231 1440 366165118 374828200 740993318 (by decide) (by decide) p13_1208_1219 p13_1219_1231 (by decide)
theorem p13_1231_1243 : total 1231 1243 1440 = 344418652 := by decide +kernel
theorem p13_1243_1255 : total 1243 1255 1440 = 309296925 := by decide +kernel
theorem p13_1231_1255 : total 1231 1255 1440 = 653715577 := 
  @piece 1231 1243 1255 1440 344418652 309296925 653715577 (by decide) (by decide) p13_1231_1243 p13_1243_1255 (by decide)
theorem p13_1208_1255 : total 1208 1255 1440 = 1394708895 := 
  @piece 1208 1231 1255 1440 740993318 653715577 1394708895 (by decide) (by decide) p13_1208_1231 p13_1231_1255 (by decide)
theorem p13_1162_1255 : total 1162 1255 1440 = 3075829142 := 
  @piece 1162 1208 1255 1440 1681120247 1394708895 3075829142 (by decide) (by decide) p13_1162_1208 p13_1208_1255 (by decide)
theorem p13_1070_1255 : total 1070 1255 1440 = 6627025246 := 
  @piece 1070 1162 1255 1440 3551196104 3075829142 6627025246 (by decide) (by decide) p13_1070_1162 p13_1162_1255 (by decide)
theorem p13_1255_1266 : total 1255 1266 1440 = 249346316 := by decide +kernel
theorem p13_1266_1278 : total 1266 1278 1440 = 244638302 := by decide +kernel
theorem p13_1255_1278 : total 1255 1278 1440 = 493984618 := 
  @piece 1255 1266 1278 1440 249346316 244638302 493984618 (by decide) (by decide) p13_1255_1266 p13_1266_1278 (by decide)
theorem p13_1278_1289 : total 1278 1289 1440 = 220938694 := by decide +kernel
theorem p13_1289_1301 : total 1289 1301 1440 = 261455606 := by decide +kernel
theorem p13_1278_1301 : total 1278 1301 1440 = 482394300 := 
  @piece 1278 1289 1301 1440 220938694 261455606 482394300 (by decide) (by decide) p13_1278_1289 p13_1289_1301 (by decide)
theorem p13_1255_1301 : total 1255 1301 1440 = 976378918 := 
  @piece 1255 1278 1301 1440 493984618 482394300 976378918 (by decide) (by decide) p13_1255_1278 p13_1278_1301 (by decide)
theorem p13_1301_1312 : total 1301 1312 1440 = 265472985 := by decide +kernel
theorem p13_1312_1324 : total 1312 1324 1440 = 314911029 := by decide +kernel
theorem p13_1301_1324 : total 1301 1324 1440 = 580384014 := 
  @piece 1301 1312 1324 1440 265472985 314911029 580384014 (by decide) (by decide) p13_1301_1312 p13_1312_1324 (by decide)
theorem p13_1324_1335 : total 1324 1335 1440 = 309377247 := by decide +kernel
theorem p13_1335_1347 : total 1335 1347 1440 = 357464041 := by decide +kernel
theorem p13_1324_1347 : total 1324 1347 1440 = 666841288 := 
  @piece 1324 1335 1347 1440 309377247 357464041 666841288 (by decide) (by decide) p13_1324_1335 p13_1335_1347 (by decide)
theorem p13_1301_1347 : total 1301 1347 1440 = 1247225302 := 
  @piece 1301 1324 1347 1440 580384014 666841288 1247225302 (by decide) (by decide) p13_1301_1324 p13_1324_1347 (by decide)
theorem p13_1255_1347 : total 1255 1347 1440 = 2223604220 := 
  @piece 1255 1301 1347 1440 976378918 1247225302 2223604220 (by decide) (by decide) p13_1255_1301 p13_1301_1347 (by decide)
theorem p13_1347_1358 : total 1347 1358 1440 = 343464710 := by decide +kernel
theorem p13_1358_1370 : total 1358 1370 1440 = 389016193 := by decide +kernel
theorem p13_1347_1370 : total 1347 1370 1440 = 732480903 := 
  @piece 1347 1358 1370 1440 343464710 389016193 732480903 (by decide) (by decide) p13_1347_1358 p13_1358_1370 (by decide)
theorem p13_1370_1381 : total 1370 1381 1440 = 367312068 := by decide +kernel
theorem p13_1381_1393 : total 1381 1393 1440 = 409744654 := by decide +kernel
theorem p13_1370_1393 : total 1370 1393 1440 = 777056722 := 
  @piece 1370 1381 1393 1440 367312068 409744654 777056722 (by decide) (by decide) p13_1370_1381 p13_1381_1393 (by decide)
theorem p13_1347_1393 : total 1347 1393 1440 = 1509537625 := 
  @piece 1347 1370 1393 1440 732480903 777056722 1509537625 (by decide) (by decide) p13_1347_1370 p13_1370_1393 (by decide)
theorem p13_1393_1404 : total 1393 1404 1440 = 381433418 := by decide +kernel
theorem p13_1404_1416 : total 1404 1416 1440 = 419718162 := by decide +kernel
theorem p13_1393_1416 : total 1393 1416 1440 = 801151580 := 
  @piece 1393 1404 1416 1440 381433418 419718162 801151580 (by decide) (by decide) p13_1393_1404 p13_1404_1416 (by decide)
theorem p13_1416_1428 : total 1416 1428 1440 = 420737664 := by decide +kernel
theorem p13_1428_1440 : total 1428 1440 1440 = 420203613 := by decide +kernel
theorem p13_1416_1440 : total 1416 1440 1440 = 840941277 := 
  @piece 1416 1428 1440 1440 420737664 420203613 840941277 (by decide) (by decide) p13_1416_1428 p13_1428_1440 (by decide)
theorem p13_1393_1440 : total 1393 1440 1440 = 1642092857 := 
  @piece 1393 1416 1440 1440 801151580 840941277 1642092857 (by decide) (by decide) p13_1393_1416 p13_1416_1440 (by decide)
theorem p13_1347_1440 : total 1347 1440 1440 = 3151630482 := 
  @piece 1347 1393 1440 1440 1509537625 1642092857 3151630482 (by decide) (by decide) p13_1347_1393 p13_1393_1440 (by decide)
theorem p13_1255_1440 : total 1255 1440 1440 = 5375234702 := 
  @piece 1255 1347 1440 1440 2223604220 3151630482 5375234702 (by decide) (by decide) p13_1255_1347 p13_1347_1440 (by decide)
theorem p13_1070_1440 : total 1070 1440 1440 = 12002259948 := 
  @piece 1070 1255 1440 1440 6627025246 5375234702 12002259948 (by decide) (by decide) p13_1070_1255 p13_1255_1440 (by decide)
theorem p13_700_1440 : total 700 1440 1440 = 28359999183 := 
  @piece 700 1070 1440 1440 16357739235 12002259948 28359999183 (by decide) (by decide) p13_700_1070 p13_1070_1440 (by decide)
theorem row13 : total 700 1440 1440 = 28359999183 := p13_700_1440
#print axioms row13
theorem p14_1440_1455 : total 1440 1455 0 = 524458392 := by decide +kernel
theorem p14_1455_1470 : total 1455 1470 0 = 523665135 := by decide +kernel
theorem p14_1440_1470 : total 1440 1470 0 = 1048123527 := 
  @piece 1440 1455 1470 0 524458392 523665135 1048123527 (by decide) (by decide) p14_1440_1455 p14_1455_1470 (by decide)
theorem p14_1470_1485 : total 1470 1485 0 = 522968827 := by decide +kernel
theorem p14_1485_1500 : total 1485 1500 0 = 522368730 := by decide +kernel
theorem p14_1470_1500 : total 1470 1500 0 = 1045337557 := 
  @piece 1470 1485 1500 0 522968827 522368730 1045337557 (by decide) (by decide) p14_1470_1485 p14_1485_1500 (by decide)
theorem p14_1440_1500 : total 1440 1500 0 = 2093461084 := 
  @piece 1440 1470 1500 0 1048123527 1045337557 2093461084 (by decide) (by decide) p14_1440_1470 p14_1470_1500 (by decide)
theorem p14_1500_1515 : total 1500 1515 0 = 521864178 := by decide +kernel
theorem p14_1515_1530 : total 1515 1530 0 = 521454715 := by decide +kernel
theorem p14_1500_1530 : total 1500 1530 0 = 1043318893 := 
  @piece 1500 1515 1530 0 521864178 521454715 1043318893 (by decide) (by decide) p14_1500_1515 p14_1515_1530 (by decide)
theorem p14_1530_1545 : total 1530 1545 0 = 521139742 := by decide +kernel
theorem p14_1545_1560 : total 1545 1560 0 = 514882208 := by decide +kernel
theorem p14_1530_1560 : total 1530 1560 0 = 1036021950 := 
  @piece 1530 1545 1560 0 521139742 514882208 1036021950 (by decide) (by decide) p14_1530_1545 p14_1545_1560 (by decide)
theorem p14_1500_1560 : total 1500 1560 0 = 2079340843 := 
  @piece 1500 1530 1560 0 1043318893 1036021950 2079340843 (by decide) (by decide) p14_1500_1530 p14_1530_1560 (by decide)
theorem p14_1440_1560 : total 1440 1560 0 = 4172801927 := 
  @piece 1440 1500 1560 0 2093461084 2079340843 4172801927 (by decide) (by decide) p14_1440_1500 p14_1500_1560 (by decide)
theorem p14_1560_1575 : total 1560 1575 0 = 419652154 := by decide +kernel
theorem p14_1575_1590 : total 1575 1590 0 = 217541673 := by decide +kernel
theorem p14_1560_1590 : total 1560 1590 0 = 637193827 := 
  @piece 1560 1575 1590 0 419652154 217541673 637193827 (by decide) (by decide) p14_1560_1575 p14_1575_1590 (by decide)
theorem p14_1590_1605 : total 1590 1605 0 = 66440785 := by decide +kernel
theorem p14_1605_1620 : total 1605 1620 0 = 4696439 := by decide +kernel
theorem p14_1590_1620 : total 1590 1620 0 = 71137224 := 
  @piece 1590 1605 1620 0 66440785 4696439 71137224 (by decide) (by decide) p14_1590_1605 p14_1605_1620 (by decide)
theorem p14_1560_1620 : total 1560 1620 0 = 708331051 := 
  @piece 1560 1590 1620 0 637193827 71137224 708331051 (by decide) (by decide) p14_1560_1590 p14_1590_1620 (by decide)
theorem p14_1620_1635 : total 1620 1635 0 = 0 := by decide +kernel
theorem p14_1635_1650 : total 1635 1650 0 = 0 := by decide +kernel
theorem p14_1620_1650 : total 1620 1650 0 = 0 := 
  @piece 1620 1635 1650 0 0 0 0 (by decide) (by decide) p14_1620_1635 p14_1635_1650 (by decide)
theorem p14_1650_1665 : total 1650 1665 0 = 0 := by decide +kernel
theorem p14_1665_1680 : total 1665 1680 0 = 0 := by decide +kernel
theorem p14_1650_1680 : total 1650 1680 0 = 0 := 
  @piece 1650 1665 1680 0 0 0 0 (by decide) (by decide) p14_1650_1665 p14_1665_1680 (by decide)
theorem p14_1620_1680 : total 1620 1680 0 = 0 := 
  @piece 1620 1650 1680 0 0 0 0 (by decide) (by decide) p14_1620_1650 p14_1650_1680 (by decide)
theorem p14_1560_1680 : total 1560 1680 0 = 708331051 := 
  @piece 1560 1620 1680 0 708331051 0 708331051 (by decide) (by decide) p14_1560_1620 p14_1620_1680 (by decide)
theorem p14_1440_1680 : total 1440 1680 0 = 4881132978 := 
  @piece 1440 1560 1680 0 4172801927 708331051 4881132978 (by decide) (by decide) p14_1440_1560 p14_1560_1680 (by decide)
theorem row14 : total 1440 1680 0 = 4881132978 := p14_1440_1680
#print axioms row14
end PrimeWindows.Regions.SinglePrice
