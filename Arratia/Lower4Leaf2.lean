module

public import Arratia.Lower4Verify

@[expose] public section

namespace Arratia.Lower4.Table
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000

theorem row3_2 : Span 2 2 1000000000 0 0 1000000000 0 0 :=
  verified 0 2 1000000000 0 0 (by decide) (by decide) (by decide +kernel)

theorem row7_3 : Span 3 4 500000001 0 1 333333335 333333334 2 :=
  verified 1 3 500000001 0 1 (by decide) (by decide) (by decide +kernel)

theorem row11_6 : Span 6 7 266666669 0 3 266666669 0 3 :=
  verified 1 6 266666669 0 3 (by decide) (by decide) (by decide +kernel)

theorem row15_11 : Span 11 12 228571431 0 4 207792211 90909091 5 :=
  verified 1 11 228571431 0 4 (by decide) (by decide) (by decide +kernel)

theorem row19_19 : Span 19 22 180525361 0 7 171024027 52631579 8 :=
  verified 3 19 180525361 0 7 (by decide) (by decide) (by decide +kernel)

theorem row23_35 : Span 35 41 152852157 0 11 148721018 27027028 12 :=
  verified 6 35 152852157 0 11 (by decide) (by decide) (by decide +kernel)

theorem row27_65 : Span 65 75 131587360 0 18 126047036 42708513 21 :=
  verified 10 65 131587360 0 18 (by decide) (by decide) (by decide +kernel)

theorem row31_119 : Span 119 139 114770054 0 30 112172349 22806875 33 :=
  verified 20 119 114770054 0 30 (by decide) (by decide) (by decide +kernel)

theorem row35_221 : Span 221 258 103402267 0 47 99962839 33756845 55 :=
  verified 37 221 103402267 0 47 (by decide) (by decide) (by decide +kernel)

theorem row39_409 : Span 409 477 92846077 0 79 90346703 27257527 91 :=
  verified 68 409 92846077 0 79 (by decide) (by decide) (by decide +kernel)

theorem row43_757 : Span 757 883 84286561 0 133 82352340 23201480 152 :=
  verified 126 757 84286561 0 133 (by decide) (by decide) (by decide +kernel)

theorem row47_1402 : Span 1402 1635 77333223 0 222 75519579 23724079 258 :=
  verified 233 1402 77333223 0 222 (by decide) (by decide) (by decide +kernel)

theorem row51_2596 : Span 2596 3029 71285619 0 378 69873118 20010441 434 :=
  verified 433 2596 71285619 0 378 (by decide) (by decide) (by decide +kernel)

theorem row55_4810 : Span 4810 5611 66111050 0 647 64964568 17492925 738 :=
  verified 801 4810 66111050 0 647 (by decide) (by decide) (by decide +kernel)

theorem row59_8910 : Span 8910 10395 61670818 0 1108 60623069 17135923 1273 :=
  verified 1485 8910 61670818 0 1108 (by decide) (by decide) (by decide +kernel)

theorem row63_16507 : Span 16507 18907 57763213 0 1912 56990042 13477392 2150 :=
  verified 2400 16507 57763213 0 1912 (by decide) (by decide) (by decide +kernel)

theorem row65_22467 : Span 22467 24867 55999238 0 2512 55440172 10035544 2749 :=
  verified 2400 22467 55999238 0 2512 (by decide) (by decide) (by decide +kernel)

theorem row67_30580 : Span 30580 32980 54342765 0 3301 53945893 7332096 3534 :=
  verified 2400 30580 54342765 0 3301 (by decide) (by decide) (by decide +kernel)

theorem row68_38077 : Span 38077 40477 53208266 6186011 4022 52910968 11791209 4242 :=
  verified 2400 38077 53208266 6186011 4022 (by decide) (by decide) (by decide +kernel)

theorem row69_46423 : Span 46423 48560 52237444 10088614 4797 52020135 14259247 4995 :=
  verified 2137 46423 52237444 10088614 4797 (by decide) (by decide) (by decide +kernel)

theorem row70_55760 : Span 55760 56653 51362843 12722439 5657 51284333 14252952 5743 :=
  verified 893 55760 51362843 12722439 5657 (by decide) (by decide) (by decide +kernel)

theorem row71_63853 : Span 63853 66096 50724962 10973976 6403 50572392 13988292 6599 :=
  verified 2243 63853 50724962 10973976 6403 (by decide) (by decide) (by decide +kernel)

theorem row72_73296 : Span 73296 75696 50110155 9188658 7239 49963842 12115080 7457 :=
  verified 2400 73296 50110155 9188658 7239 (by decide) (by decide) (by decide +kernel)

theorem row73_81911 : Span 81911 84311 49615919 5422867 8008 49491344 7939047 8217 :=
  verified 2400 81911 49615919 5422867 8008 (by decide) (by decide) (by decide +kernel)

theorem row74_89963 : Span 89963 92363 49212843 0 8709 49099673 2304470 8919 :=
  verified 2400 89963 49212843 0 8709 (by decide) (by decide) (by decide +kernel)

theorem row74_99563 : Span 99563 101963 48776792 8909136 9552 48675359 10993165 9762 :=
  verified 2400 99563 48776792 8909136 9552 (by decide) (by decide) (by decide +kernel)

theorem row75_107357 : Span 107357 109757 48459790 1949661 10227 48368947 3828170 10431 :=
  verified 2400 107357 48459790 1949661 10227 (by decide) (by decide) (by decide +kernel)

theorem row75_116957 : Span 116957 119357 48110032 9202165 11040 48027119 10929178 11244 :=
  verified 2400 116957 48110032 9202165 11040 (by decide) (by decide) (by decide +kernel)

theorem row76_124850 : Span 124850 127250 47838891 1674018 11724 47764652 3229276 11920 :=
  verified 2400 124850 47838891 1674018 11724 (by decide) (by decide) (by decide +kernel)

theorem row76_134450 : Span 134450 136850 47540181 7946929 12537 47467471 9479779 12745 :=
  verified 2400 134450 47540181 7946929 12537 (by decide) (by decide) (by decide +kernel)

theorem row77_142858 : Span 142858 145258 47295926 0 13252 47234008 1312104 13441 :=
  verified 2400 142858 47295926 0 13252 (by decide) (by decide) (by decide +kernel)

theorem row77_152458 : Span 152458 154858 47037347 5491094 14063 46976871 6779775 14261 :=
  verified 2400 152458 47037347 5491094 14063 (by decide) (by decide) (by decide +kernel)

theorem row77_162058 : Span 162058 164458 46801088 10535316 14856 46743619 11766255 15057 :=
  verified 2400 162058 46801088 10535316 14856 (by decide) (by decide) (by decide +kernel)

theorem row78_171467 : Span 171467 173867 46588069 2325099 15618 46533150 3506921 15822 :=
  verified 2400 171467 46588069 2325099 15618 (by decide) (by decide) (by decide +kernel)

theorem row78_181067 : Span 181067 183467 46376892 6877221 16420 46326396 7968982 16619 :=
  verified 2400 181067 46376892 6877221 16420 (by decide) (by decide) (by decide +kernel)

theorem row78_190667 : Span 190667 193067 46178788 11167047 17217 46129575 12235462 17422 :=
  verified 2400 190667 46178788 11167047 17217 (by decide) (by decide) (by decide +kernel)

theorem row79_199245 : Span 199245 201645 46012624 1991743 17921 45969120 2939841 18111 :=
  verified 2400 199245 46012624 1991743 17921 (by decide) (by decide) (by decide +kernel)

theorem row79_208845 : Span 208845 211245 45836138 5843903 18707 45791093 6829489 18914 :=
  verified 2400 208845 45836138 5843903 18707 (by decide) (by decide) (by decide +kernel)

end Arratia.Lower4.Table
