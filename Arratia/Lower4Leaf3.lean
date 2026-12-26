module

public import Arratia.Lower4Verify

@[expose] public section

namespace Arratia.Lower4.Table
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000

theorem row4_2 : Span 2 3 1000000000 0 0 500000001 500000001 1 :=
  verified 1 2 1000000000 0 0 (by decide) (by decide) (by decide +kernel)

theorem row8_4 : Span 4 5 333333335 0 2 333333335 0 2 :=
  verified 1 4 333333335 0 2 (by decide) (by decide) (by decide +kernel)

theorem row12_7 : Span 7 8 266666669 0 3 228571431 142857143 4 :=
  verified 1 7 266666669 0 3 (by decide) (by decide) (by decide +kernel)

theorem row16_12 : Span 12 14 207792211 0 5 191808195 76923077 6 :=
  verified 2 12 207792211 0 5 (by decide) (by decide) (by decide +kernel)

theorem row20_22 : Span 22 26 171024027 0 8 163588200 43478261 9 :=
  verified 4 22 171024027 0 8 (by decide) (by decide) (by decide +kernel)

theorem row24_41 : Span 41 48 148721018 0 12 138704100 68922654 15 :=
  verified 7 41 148721018 0 12 (by decide) (by decide) (by decide +kernel)

theorem row28_75 : Span 75 88 126047036 0 21 122952089 24706421 23 :=
  verified 13 75 126047036 0 21 (by decide) (by decide) (by decide +kernel)

theorem row32_139 : Span 139 162 112172349 0 33 109185461 26897599 37 :=
  verified 23 139 112172349 0 33 (by decide) (by decide) (by decide +kernel)

theorem row36_258 : Span 258 300 99962839 0 55 97458575 25325159 62 :=
  verified 42 258 99962839 0 55 (by decide) (by decide) (by decide +kernel)

theorem row40_477 : Span 477 556 90346703 0 91 88587678 19642465 101 :=
  verified 79 477 90346703 0 91 (by decide) (by decide) (by decide +kernel)

theorem row44_883 : Span 883 1030 82352340 0 152 80646883 20915875 172 :=
  verified 147 883 82352340 0 152 (by decide) (by decide) (by decide +kernel)

theorem row48_1635 : Span 1635 1908 75519579 0 258 74085686 19164457 292 :=
  verified 273 1635 75519579 0 258 (by decide) (by decide) (by decide +kernel)

theorem row52_3029 : Span 3029 3534 69873118 0 434 68608403 18263706 494 :=
  verified 505 3029 69873118 0 434 (by decide) (by decide) (by decide +kernel)

theorem row56_5611 : Span 5611 6546 64964568 0 738 63835297 17535126 844 :=
  verified 935 5611 64964568 0 738 (by decide) (by decide) (by decide +kernel)

theorem row60_10395 : Span 10395 12128 60623069 0 1273 59666400 15907385 1452 :=
  verified 1733 10395 60623069 0 1273 (by decide) (by decide) (by decide +kernel)

theorem row63_18907 : Span 18907 19258 56990042 13477392 2150 56891581 15206853 2183 :=
  verified 351 18907 56990042 13477392 2150 (by decide) (by decide) (by decide +kernel)

theorem row65_24867 : Span 24867 26212 55440172 10035544 2749 55154496 15202895 2881 :=
  verified 1345 24867 55440172 10035544 2749 (by decide) (by decide) (by decide +kernel)

theorem row67_32980 : Span 32980 35380 53945893 7332096 3534 53579030 14158015 3767 :=
  verified 2400 32980 53945893 7332096 3534 (by decide) (by decide) (by decide +kernel)

theorem row68_40477 : Span 40477 41623 52910968 11791209 4242 52766886 14519121 4354 :=
  verified 1146 40477 52910968 11791209 4242 (by decide) (by decide) (by decide +kernel)

theorem row70_48560 : Span 48560 50960 52020135 0 4995 51787459 4485028 5218 :=
  verified 2400 48560 52020135 0 4995 (by decide) (by decide) (by decide +kernel)

theorem row71_56653 : Span 56653 59053 51284333 0 5743 51084334 3909661 5969 :=
  verified 2400 56653 51284333 0 5743 (by decide) (by decide) (by decide +kernel)

theorem row72_66096 : Span 66096 68496 50572392 0 6599 50413432 3150350 6811 :=
  verified 2400 66096 50572392 0 6599 (by decide) (by decide) (by decide +kernel)

theorem row72_75696 : Span 75696 77111 49963842 12115080 7457 49885484 13685860 7577 :=
  verified 1415 75696 49963842 12115080 7457 (by decide) (by decide) (by decide +kernel)

theorem row73_84311 : Span 84311 86711 49491344 7939047 8217 49370604 10383835 8426 :=
  verified 2400 84311 49491344 7939047 8217 (by decide) (by decide) (by decide +kernel)

theorem row74_92363 : Span 92363 94763 49099673 2304470 8919 48986496 4614520 9135 :=
  verified 2400 92363 49099673 2304470 8919 (by decide) (by decide) (by decide +kernel)

theorem row74_101963 : Span 101963 104363 48675359 10993165 9762 48579743 12961623 9965 :=
  verified 2400 101963 48675359 10993165 9762 (by decide) (by decide) (by decide +kernel)

theorem row75_109757 : Span 109757 112157 48368947 3828170 10431 48281080 5648544 10633 :=
  verified 2400 109757 48368947 3828170 10431 (by decide) (by decide) (by decide +kernel)

theorem row75_119357 : Span 119357 121757 48027119 10929178 11244 47942457 12695853 11457 :=
  verified 2400 119357 48027119 10929178 11244 (by decide) (by decide) (by decide +kernel)

theorem row76_127250 : Span 127250 129650 47764652 3229276 11920 47684521 4910722 12136 :=
  verified 2400 127250 47764652 3229276 11920 (by decide) (by decide) (by decide +kernel)

theorem row76_136850 : Span 136850 139250 47467471 9479779 12745 47400206 10900051 12941 :=
  verified 2400 136850 47467471 9479779 12745 (by decide) (by decide) (by decide +kernel)

theorem row77_145258 : Span 145258 147658 47234008 1312104 13441 47167712 2718936 13647 :=
  verified 2400 145258 47234008 1312104 13441 (by decide) (by decide) (by decide +kernel)

theorem row77_154858 : Span 154858 157258 46976871 6779775 14261 46917109 8055015 14460 :=
  verified 2400 154858 46976871 6779775 14261 (by decide) (by decide) (by decide +kernel)

theorem row77_164458 : Span 164458 166667 46743619 11766255 15057 46696304 12780894 15225 :=
  verified 2209 164458 46743619 11766255 15057 (by decide) (by decide) (by decide +kernel)

theorem row78_173867 : Span 173867 176267 46533150 3506921 15822 46481448 4620791 16017 :=
  verified 2400 173867 46533150 3506921 15822 (by decide) (by decide) (by decide +kernel)

theorem row78_183467 : Span 183467 185867 46326396 7968982 16619 46275598 9068245 16822 :=
  verified 2400 183467 46326396 7968982 16619 (by decide) (by decide) (by decide +kernel)

theorem row78_193067 : Span 193067 194445 46129575 12235462 17422 46104161 12787803 17529 :=
  verified 1378 193067 46129575 12235462 17422 (by decide) (by decide) (by decide +kernel)

theorem row79_201645 : Span 201645 204045 45969120 2939841 18111 45924593 3911283 18308 :=
  verified 2400 201645 45969120 2939841 18111 (by decide) (by decide) (by decide +kernel)

theorem row79_211245 : Span 211245 213645 45791093 6829489 18914 45750898 7709761 19101 :=
  verified 2400 211245 45791093 6829489 18914 (by decide) (by decide) (by decide +kernel)

end Arratia.Lower4.Table
