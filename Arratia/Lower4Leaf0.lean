module

public import Arratia.Lower4Verify

@[expose] public section

namespace Arratia.Lower4.Table
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000

theorem row1_2 : Span 2 2 1000000000 0 0 1000000000 0 0 :=
  verified 0 2 1000000000 0 0 (by decide) (by decide) (by decide +kernel)

theorem row5_3 : Span 3 3 500000001 0 1 500000001 0 1 :=
  verified 0 3 500000001 0 1 (by decide) (by decide) (by decide +kernel)

theorem row9_5 : Span 5 5 333333335 0 2 333333335 0 2 :=
  verified 0 5 333333335 0 2 (by decide) (by decide) (by decide +kernel)

theorem row13_8 : Span 8 9 228571431 0 4 228571431 0 4 :=
  verified 1 8 228571431 0 4 (by decide) (by decide) (by decide +kernel)

theorem row17_14 : Span 14 17 191808195 0 6 191808195 0 6 :=
  verified 3 14 191808195 0 6 (by decide) (by decide) (by decide +kernel)

theorem row21_26 : Span 26 30 163588200 0 9 157947228 34482759 10 :=
  verified 4 26 163588200 0 9 (by decide) (by decide) (by decide +kernel)

theorem row25_48 : Span 48 56 138704100 0 15 136087042 18867925 16 :=
  verified 8 48 138704100 0 15 (by decide) (by decide) (by decide +kernel)

theorem row29_88 : Span 88 102 122952089 0 23 119126040 31446226 26 :=
  verified 14 88 122952089 0 23 (by decide) (by decide) (by decide +kernel)

theorem row33_162 : Span 162 189 109185461 0 37 106054010 29014796 42 :=
  verified 27 162 109185461 0 37 (by decide) (by decide) (by decide +kernel)

theorem row37_300 : Span 300 350 97458575 0 62 95090750 24557912 70 :=
  verified 50 300 97458575 0 62 (by decide) (by decide) (by decide +kernel)

theorem row41_556 : Span 556 649 88587678 0 101 86113992 28297362 118 :=
  verified 93 556 88587678 0 101 (by decide) (by decide) (by decide +kernel)

theorem row45_1030 : Span 1030 1202 80646883 0 172 78845746 22576754 197 :=
  verified 172 1030 80646883 0 172 (by decide) (by decide) (by decide +kernel)

theorem row49_1908 : Span 1908 2226 74085686 0 292 72698041 18903629 331 :=
  verified 318 1908 74085686 0 292 (by decide) (by decide) (by decide +kernel)

theorem row53_3534 : Span 3534 4123 68608403 0 494 67324160 18893941 566 :=
  verified 589 3534 68608403 0 494 (by decide) (by decide) (by decide +kernel)

theorem row57_6546 : Span 6546 7637 63835297 0 844 62724722 17550340 968 :=
  verified 1091 6546 63835297 0 844 (by decide) (by decide) (by decide +kernel)

theorem row61_12128 : Span 12128 14149 59666400 0 1452 58707769 16198305 1664 :=
  verified 2021 12128 59666400 0 1452 (by decide) (by decide) (by decide +kernel)

theorem row64_19258 : Span 19258 21658 56891581 0 2183 56205257 12139093 2431 :=
  verified 2400 19258 56891581 0 2183 (by decide) (by decide) (by decide +kernel)

theorem row66_26212 : Span 26212 28612 55154496 0 2881 54687543 8504521 3114 :=
  verified 2400 26212 55154496 0 2881 (by decide) (by decide) (by decide +kernel)

theorem row67_35380 : Span 35380 35677 53579030 14158015 3767 53538317 14918412 3794 :=
  verified 297 35380 53579030 14158015 3767 (by decide) (by decide) (by decide +kernel)

theorem row69_41623 : Span 41623 44023 52766886 0 4354 52487680 5307574 4581 :=
  verified 2400 41623 52766886 0 4354 (by decide) (by decide) (by decide +kernel)

theorem row70_50960 : Span 50960 53360 51787459 4485028 5218 51565579 8780910 5442 :=
  verified 2400 50960 51787459 4485028 5218 (by decide) (by decide) (by decide +kernel)

theorem row71_59053 : Span 59053 61453 51084334 3909661 5969 50905673 7415380 6180 :=
  verified 2400 59053 51084334 3909661 5969 (by decide) (by decide) (by decide +kernel)

theorem row72_68496 : Span 68496 70896 50413432 3150350 6811 50263325 6134531 7019 :=
  verified 2400 68496 50413432 3150350 6811 (by decide) (by decide) (by decide +kernel)

theorem row73_77111 : Span 77111 79511 49885484 0 7577 49750651 2708730 7789 :=
  verified 2400 77111 49885484 0 7577 (by decide) (by decide) (by decide +kernel)

theorem row73_86711 : Span 86711 89111 49370604 10383835 8426 49255143 12727379 8632 :=
  verified 2400 86711 49370604 10383835 8426 (by decide) (by decide) (by decide +kernel)

theorem row74_94763 : Span 94763 97163 48986496 4614520 9135 48877438 6845637 9349 :=
  verified 2400 94763 48986496 4614520 9135 (by decide) (by decide) (by decide +kernel)

theorem row74_104363 : Span 104363 104957 48579743 12961623 9965 48554253 13487123 10020 :=
  verified 594 104363 48579743 12961623 9965 (by decide) (by decide) (by decide +kernel)

theorem row75_112157 : Span 112157 114557 48281080 5648544 10633 48196465 7404757 10832 :=
  verified 2400 112157 48281080 5648544 10633 (by decide) (by decide) (by decide +kernel)

theorem row75_121757 : Span 121757 122450 47942457 12695853 11457 47918938 13187214 11517 :=
  verified 693 121757 47942457 12695853 11457 (by decide) (by decide) (by decide +kernel)

theorem row76_129650 : Span 129650 132050 47684521 4910722 12136 47613621 6400884 12331 :=
  verified 2400 129650 47684521 4910722 12136 (by decide) (by decide) (by decide +kernel)

theorem row76_139250 : Span 139250 141650 47400206 10900051 12941 47329476 12395565 13151 :=
  verified 2400 139250 47400206 10900051 12941 (by decide) (by decide) (by decide +kernel)

theorem row77_147658 : Span 147658 150058 47167712 2718936 13647 47102902 4096025 13852 :=
  verified 2400 147658 47167712 2718936 13647 (by decide) (by decide) (by decide +kernel)

theorem row77_157258 : Span 157258 159658 46917109 8055015 14460 46860387 9266859 14652 :=
  verified 2400 157258 46917109 8055015 14460 (by decide) (by decide) (by decide +kernel)

theorem row78_166667 : Span 166667 169067 46696304 0 15225 46643280 1138346 15416 :=
  verified 2400 166667 46696304 0 15225 (by decide) (by decide) (by decide +kernel)

theorem row78_176267 : Span 176267 178667 46481448 4620791 16017 46428925 5753625 16218 :=
  verified 2400 176267 46481448 4620791 16017 (by decide) (by decide) (by decide +kernel)

theorem row78_185867 : Span 185867 188267 46275598 9068245 16822 46227470 10111136 17017 :=
  verified 2400 185867 46275598 9068245 16822 (by decide) (by decide) (by decide +kernel)

theorem row79_194445 : Span 194445 196845 46104161 0 17529 46058555 991731 17723 :=
  verified 2400 194445 46104161 0 17529 (by decide) (by decide) (by decide +kernel)

theorem row79_204045 : Span 204045 206445 45924593 3911283 18308 45880423 4875897 18506 :=
  verified 2400 204045 45924593 3911283 18308 (by decide) (by decide) (by decide +kernel)

theorem row79_213645 : Span 213645 216000 45750898 7709761 19101 45711401 8575738 19287 :=
  verified 2355 213645 45750898 7709761 19101 (by decide) (by decide) (by decide +kernel)

end Arratia.Lower4.Table
