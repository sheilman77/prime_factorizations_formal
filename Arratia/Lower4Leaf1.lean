module

public import Arratia.Lower4Verify

@[expose] public section

namespace Arratia.Lower4.Table
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000

theorem row2_2 : Span 2 2 1000000000 0 0 1000000000 0 0 :=
  verified 0 2 1000000000 0 0 (by decide) (by decide) (by decide +kernel)

theorem row6_3 : Span 3 3 500000001 0 1 500000001 0 1 :=
  verified 0 3 500000001 0 1 (by decide) (by decide) (by decide +kernel)

theorem row10_5 : Span 5 6 333333335 0 2 266666669 200000001 3 :=
  verified 1 5 333333335 0 2 (by decide) (by decide) (by decide +kernel)

theorem row14_9 : Span 9 11 228571431 0 4 228571431 0 4 :=
  verified 2 9 228571431 0 4 (by decide) (by decide) (by decide +kernel)

theorem row18_17 : Span 17 19 191808195 0 6 180525361 58823530 7 :=
  verified 2 17 191808195 0 6 (by decide) (by decide) (by decide +kernel)

theorem row22_30 : Span 30 35 157947228 0 10 152852157 32258065 11 :=
  verified 5 30 157947228 0 10 (by decide) (by decide) (by decide +kernel)

theorem row26_56 : Span 56 65 136087042 0 16 131587360 33342596 18 :=
  verified 9 56 136087042 0 16 (by decide) (by decide) (by decide +kernel)

theorem row30_102 : Span 102 119 119126040 0 26 114770054 37078403 30 :=
  verified 17 102 119126040 0 26 (by decide) (by decide) (by decide +kernel)

theorem row34_189 : Span 189 221 106054010 0 42 103402267 25257557 47 :=
  verified 32 189 106054010 0 42 (by decide) (by decide) (by decide +kernel)

theorem row38_350 : Span 350 409 95090750 0 70 92846077 23856983 79 :=
  verified 59 350 95090750 0 70 (by decide) (by decide) (by decide +kernel)

theorem row42_649 : Span 649 757 86113992 0 118 84286561 21434203 133 :=
  verified 108 649 86113992 0 118 (by decide) (by decide) (by decide +kernel)

theorem row46_1202 : Span 1202 1402 78845746 0 197 77333223 19362350 222 :=
  verified 200 1202 78845746 0 197 (by decide) (by decide) (by decide +kernel)

theorem row50_2226 : Span 2226 2596 72698041 0 331 71285619 19616009 378 :=
  verified 370 2226 72698041 0 331 (by decide) (by decide) (by decide +kernel)

theorem row54_4123 : Span 4123 4810 67324160 0 566 66111050 18181861 647 :=
  verified 687 4123 67324160 0 566 (by decide) (by decide) (by decide +kernel)

theorem row58_7637 : Span 7637 8910 62724722 0 968 61670818 16944914 1108 :=
  verified 1273 7637 62724722 0 968 (by decide) (by decide) (by decide +kernel)

theorem row62_14149 : Span 14149 16507 58707769 0 1664 57763213 16221639 1912 :=
  verified 2358 14149 58707769 0 1664 (by decide) (by decide) (by decide +kernel)

theorem row64_21658 : Span 21658 22467 56205257 12139093 2431 55999238 15812075 2512 :=
  verified 809 21658 56205257 12139093 2431 (by decide) (by decide) (by decide +kernel)

theorem row66_28612 : Span 28612 30580 54687543 8504521 3114 54342765 14830819 3301 :=
  verified 1968 28612 54687543 8504521 3114 (by decide) (by decide) (by decide +kernel)

theorem row68_35677 : Span 35677 38077 53538317 0 3794 53208266 6186011 4022 :=
  verified 2400 35677 53538317 0 3794 (by decide) (by decide) (by decide +kernel)

theorem row69_44023 : Span 44023 46423 52487680 5307574 4581 52237444 10088614 4797 :=
  verified 2400 44023 52487680 5307574 4581 (by decide) (by decide) (by decide +kernel)

theorem row70_53360 : Span 53360 55760 51565579 8780910 5442 51362843 12722439 5657 :=
  verified 2400 53360 51565579 8780910 5442 (by decide) (by decide) (by decide +kernel)

theorem row71_61453 : Span 61453 63853 50905673 7415380 6180 50724962 10973976 6403 :=
  verified 2400 61453 50905673 7415380 6180 (by decide) (by decide) (by decide +kernel)

theorem row72_70896 : Span 70896 73296 50263325 6134531 7019 50110155 9188658 7239 :=
  verified 2400 70896 50263325 6134531 7019 (by decide) (by decide) (by decide +kernel)

theorem row73_79511 : Span 79511 81911 49750651 2708730 7789 49615919 5422867 8008 :=
  verified 2400 79511 49750651 2708730 7789 (by decide) (by decide) (by decide +kernel)

theorem row73_89111 : Span 89111 89963 49255143 12727379 8632 49212843 13587370 8709 :=
  verified 852 89111 49255143 12727379 8632 (by decide) (by decide) (by decide +kernel)

theorem row74_97163 : Span 97163 99563 48877438 6845637 9349 48776792 8909136 9552 :=
  verified 2400 97163 48877438 6845637 9349 (by decide) (by decide) (by decide +kernel)

theorem row75_104957 : Span 104957 107357 48554253 0 10020 48459790 1949661 10227 :=
  verified 2400 104957 48554253 0 10020 (by decide) (by decide) (by decide +kernel)

theorem row75_114557 : Span 114557 116957 48196465 7404757 10832 48110032 9202165 11040 :=
  verified 2400 114557 48196465 7404757 10832 (by decide) (by decide) (by decide +kernel)

theorem row76_122450 : Span 122450 124850 47918938 0 11517 47838891 1674018 11724 :=
  verified 2400 122450 47918938 0 11517 (by decide) (by decide) (by decide +kernel)

theorem row76_132050 : Span 132050 134450 47613621 6400884 12331 47540181 7946929 12537 :=
  verified 2400 132050 47613621 6400884 12331 (by decide) (by decide) (by decide +kernel)

theorem row76_141650 : Span 141650 142858 47329476 12395565 13151 47295926 13105800 13252 :=
  verified 1208 141650 47329476 12395565 13151 (by decide) (by decide) (by decide +kernel)

theorem row77_150058 : Span 150058 152458 47102902 4096025 13852 47037347 5491094 14063 :=
  verified 2400 150058 47102902 4096025 13852 (by decide) (by decide) (by decide +kernel)

theorem row77_159658 : Span 159658 162058 46860387 9266859 14652 46801088 10535316 14856 :=
  verified 2400 159658 46860387 9266859 14652 (by decide) (by decide) (by decide +kernel)

theorem row78_169067 : Span 169067 171467 46643280 1138346 15416 46588069 2325099 15618 :=
  verified 2400 169067 46643280 1138346 15416 (by decide) (by decide) (by decide +kernel)

theorem row78_178667 : Span 178667 181067 46428925 5753625 16218 46376892 6877221 16420 :=
  verified 2400 178667 46428925 5753625 16218 (by decide) (by decide) (by decide +kernel)

theorem row78_188267 : Span 188267 190667 46227470 10111136 17017 46178788 11167047 17217 :=
  verified 2400 188267 46227470 10111136 17017 (by decide) (by decide) (by decide +kernel)

theorem row79_196845 : Span 196845 199245 46058555 991731 17723 46012624 1991743 17921 :=
  verified 2400 196845 46058555 991731 17723 (by decide) (by decide) (by decide +kernel)

theorem row79_206445 : Span 206445 208845 45880423 4875897 18506 45836138 5843903 18707 :=
  verified 2400 206445 45880423 4875897 18506 (by decide) (by decide) (by decide +kernel)

end Arratia.Lower4.Table
