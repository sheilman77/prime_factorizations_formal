module

public import Arratia.Lower4Data
public import Arratia.Lower4Leaf0
public import Arratia.Lower4Leaf1
public import Arratia.Lower4Leaf2
public import Arratia.Lower4Leaf3

@[expose] public section

namespace Arratia.Lower4
open Arithmetic
namespace Table
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem valid1 : Valid A W B P 1 2 :=
  single A W B P (i:=1) row1_2 (by decide +kernel)

theorem valid2 : Valid A W B P 2 3 :=
  single A W B P (i:=2) row2_2 (by decide +kernel)

theorem valid3 : Valid A W B P 3 4 :=
  single A W B P (i:=3) row3_2 (by decide +kernel)

theorem valid4 : Valid A W B P 4 5 :=
  single A W B P (i:=4) row4_2 (by decide +kernel)

theorem valid5 : Valid A W B P 5 6 :=
  single A W B P (i:=5) row5_3 (by decide +kernel)

theorem valid6 : Valid A W B P 6 7 :=
  single A W B P (i:=6) row6_3 (by decide +kernel)

theorem valid7 : Valid A W B P 7 8 :=
  single A W B P (i:=7) row7_3 (by decide +kernel)

theorem valid8 : Valid A W B P 8 9 :=
  single A W B P (i:=8) row8_4 (by decide +kernel)

theorem valid9 : Valid A W B P 9 10 :=
  single A W B P (i:=9) row9_5 (by decide +kernel)

theorem valid10 : Valid A W B P 10 11 :=
  single A W B P (i:=10) row10_5 (by decide +kernel)

theorem valid11 : Valid A W B P 11 12 :=
  single A W B P (i:=11) row11_6 (by decide +kernel)

theorem valid12 : Valid A W B P 12 13 :=
  single A W B P (i:=12) row12_7 (by decide +kernel)

theorem valid13 : Valid A W B P 13 14 :=
  single A W B P (i:=13) row13_8 (by decide +kernel)

theorem valid14 : Valid A W B P 14 15 :=
  single A W B P (i:=14) row14_9 (by decide +kernel)

theorem valid15 : Valid A W B P 15 16 :=
  single A W B P (i:=15) row15_11 (by decide +kernel)

theorem valid16 : Valid A W B P 16 17 :=
  single A W B P (i:=16) row16_12 (by decide +kernel)

theorem valid17 : Valid A W B P 17 18 :=
  single A W B P (i:=17) row17_14 (by decide +kernel)

theorem valid18 : Valid A W B P 18 19 :=
  single A W B P (i:=18) row18_17 (by decide +kernel)

theorem valid19 : Valid A W B P 19 20 :=
  single A W B P (i:=19) row19_19 (by decide +kernel)

theorem valid20 : Valid A W B P 20 21 :=
  single A W B P (i:=20) row20_22 (by decide +kernel)

theorem valid21 : Valid A W B P 21 22 :=
  single A W B P (i:=21) row21_26 (by decide +kernel)

theorem valid22 : Valid A W B P 22 23 :=
  single A W B P (i:=22) row22_30 (by decide +kernel)

theorem valid23 : Valid A W B P 23 24 :=
  single A W B P (i:=23) row23_35 (by decide +kernel)

theorem valid24 : Valid A W B P 24 25 :=
  single A W B P (i:=24) row24_41 (by decide +kernel)

theorem valid25 : Valid A W B P 25 26 :=
  single A W B P (i:=25) row25_48 (by decide +kernel)

theorem valid26 : Valid A W B P 26 27 :=
  single A W B P (i:=26) row26_56 (by decide +kernel)

theorem valid27 : Valid A W B P 27 28 :=
  single A W B P (i:=27) row27_65 (by decide +kernel)

theorem valid28 : Valid A W B P 28 29 :=
  single A W B P (i:=28) row28_75 (by decide +kernel)

theorem valid29 : Valid A W B P 29 30 :=
  single A W B P (i:=29) row29_88 (by decide +kernel)

theorem valid30 : Valid A W B P 30 31 :=
  single A W B P (i:=30) row30_102 (by decide +kernel)

theorem valid31 : Valid A W B P 31 32 :=
  single A W B P (i:=31) row31_119 (by decide +kernel)

theorem valid32 : Valid A W B P 32 33 :=
  single A W B P (i:=32) row32_139 (by decide +kernel)

theorem valid33 : Valid A W B P 33 34 :=
  single A W B P (i:=33) row33_162 (by decide +kernel)

theorem valid34 : Valid A W B P 34 35 :=
  single A W B P (i:=34) row34_189 (by decide +kernel)

theorem valid35 : Valid A W B P 35 36 :=
  single A W B P (i:=35) row35_221 (by decide +kernel)

theorem valid36 : Valid A W B P 36 37 :=
  single A W B P (i:=36) row36_258 (by decide +kernel)

theorem valid37 : Valid A W B P 37 38 :=
  single A W B P (i:=37) row37_300 (by decide +kernel)

theorem valid38 : Valid A W B P 38 39 :=
  single A W B P (i:=38) row38_350 (by decide +kernel)

theorem valid39 : Valid A W B P 39 40 :=
  single A W B P (i:=39) row39_409 (by decide +kernel)

theorem valid40 : Valid A W B P 40 41 :=
  single A W B P (i:=40) row40_477 (by decide +kernel)

theorem valid41 : Valid A W B P 41 42 :=
  single A W B P (i:=41) row41_556 (by decide +kernel)

theorem valid42 : Valid A W B P 42 43 :=
  single A W B P (i:=42) row42_649 (by decide +kernel)

theorem valid43 : Valid A W B P 43 44 :=
  single A W B P (i:=43) row43_757 (by decide +kernel)

theorem valid44 : Valid A W B P 44 45 :=
  single A W B P (i:=44) row44_883 (by decide +kernel)

theorem valid45 : Valid A W B P 45 46 :=
  single A W B P (i:=45) row45_1030 (by decide +kernel)

theorem valid46 : Valid A W B P 46 47 :=
  single A W B P (i:=46) row46_1202 (by decide +kernel)

theorem valid47 : Valid A W B P 47 48 :=
  single A W B P (i:=47) row47_1402 (by decide +kernel)

theorem valid48 : Valid A W B P 48 49 :=
  single A W B P (i:=48) row48_1635 (by decide +kernel)

theorem valid49 : Valid A W B P 49 50 :=
  single A W B P (i:=49) row49_1908 (by decide +kernel)

theorem valid50 : Valid A W B P 50 51 :=
  single A W B P (i:=50) row50_2226 (by decide +kernel)

theorem valid51 : Valid A W B P 51 52 :=
  single A W B P (i:=51) row51_2596 (by decide +kernel)

theorem valid52 : Valid A W B P 52 53 :=
  single A W B P (i:=52) row52_3029 (by decide +kernel)

theorem valid53 : Valid A W B P 53 54 :=
  single A W B P (i:=53) row53_3534 (by decide +kernel)

theorem valid54 : Valid A W B P 54 55 :=
  single A W B P (i:=54) row54_4123 (by decide +kernel)

theorem valid55 : Valid A W B P 55 56 :=
  single A W B P (i:=55) row55_4810 (by decide +kernel)

theorem valid56 : Valid A W B P 56 57 :=
  single A W B P (i:=56) row56_5611 (by decide +kernel)

theorem valid57 : Valid A W B P 57 58 :=
  single A W B P (i:=57) row57_6546 (by decide +kernel)

theorem valid58 : Valid A W B P 58 59 :=
  single A W B P (i:=58) row58_7637 (by decide +kernel)

theorem valid59 : Valid A W B P 59 60 :=
  single A W B P (i:=59) row59_8910 (by decide +kernel)

theorem valid60 : Valid A W B P 60 61 :=
  single A W B P (i:=60) row60_10395 (by decide +kernel)

theorem valid61 : Valid A W B P 61 62 :=
  single A W B P (i:=61) row61_12128 (by decide +kernel)

theorem valid62 : Valid A W B P 62 63 :=
  single A W B P (i:=62) row62_14149 (by decide +kernel)

theorem valid63 : Valid A W B P 63 64 :=
  single A W B P (i:=63) (join (by decide)
      row63_16507
      row63_18907) (by decide +kernel)

theorem valid64 : Valid A W B P 64 65 :=
  single A W B P (i:=64) (join (by decide)
      row64_19258
      row64_21658) (by decide +kernel)

theorem valid65 : Valid A W B P 65 66 :=
  single A W B P (i:=65) (join (by decide)
      row65_22467
      row65_24867) (by decide +kernel)

theorem valid66 : Valid A W B P 66 67 :=
  single A W B P (i:=66) (join (by decide)
      row66_26212
      row66_28612) (by decide +kernel)

theorem valid67 : Valid A W B P 67 68 :=
  single A W B P (i:=67) (join (by decide)
      row67_30580
      (join (by decide)
      row67_32980
      row67_35380)) (by decide +kernel)

theorem valid68 : Valid A W B P 68 69 :=
  single A W B P (i:=68) (join (by decide)
      row68_35677
      (join (by decide)
      row68_38077
      row68_40477)) (by decide +kernel)

theorem valid69 : Valid A W B P 69 70 :=
  single A W B P (i:=69) (join (by decide)
      row69_41623
      (join (by decide)
      row69_44023
      row69_46423)) (by decide +kernel)

theorem valid70 : Valid A W B P 70 71 :=
  single A W B P (i:=70) (join (by decide)
      (join (by decide)
      row70_48560
      row70_50960)
      (join (by decide)
      row70_53360
      row70_55760)) (by decide +kernel)

theorem valid71 : Valid A W B P 71 72 :=
  single A W B P (i:=71) (join (by decide)
      (join (by decide)
      row71_56653
      row71_59053)
      (join (by decide)
      row71_61453
      row71_63853)) (by decide +kernel)

theorem valid72 : Valid A W B P 72 73 :=
  single A W B P (i:=72) (join (by decide)
      (join (by decide)
      row72_66096
      row72_68496)
      (join (by decide)
      row72_70896
      (join (by decide)
      row72_73296
      row72_75696))) (by decide +kernel)

theorem valid73 : Valid A W B P 73 74 :=
  single A W B P (i:=73) (join (by decide)
      (join (by decide)
      row73_77111
      (join (by decide)
      row73_79511
      row73_81911))
      (join (by decide)
      row73_84311
      (join (by decide)
      row73_86711
      row73_89111))) (by decide +kernel)

theorem valid74 : Valid A W B P 74 75 :=
  single A W B P (i:=74) (join (by decide)
      (join (by decide)
      row74_89963
      (join (by decide)
      row74_92363
      row74_94763))
      (join (by decide)
      (join (by decide)
      row74_97163
      row74_99563)
      (join (by decide)
      row74_101963
      row74_104363))) (by decide +kernel)

theorem valid75 : Valid A W B P 75 76 :=
  single A W B P (i:=75) (join (by decide)
      (join (by decide)
      (join (by decide)
      row75_104957
      row75_107357)
      (join (by decide)
      row75_109757
      row75_112157))
      (join (by decide)
      (join (by decide)
      row75_114557
      row75_116957)
      (join (by decide)
      row75_119357
      row75_121757))) (by decide +kernel)

theorem valid76 : Valid A W B P 76 77 :=
  single A W B P (i:=76) (join (by decide)
      (join (by decide)
      (join (by decide)
      row76_122450
      row76_124850)
      (join (by decide)
      row76_127250
      row76_129650))
      (join (by decide)
      (join (by decide)
      row76_132050
      row76_134450)
      (join (by decide)
      row76_136850
      (join (by decide)
      row76_139250
      row76_141650)))) (by decide +kernel)

theorem valid77 : Valid A W B P 77 78 :=
  single A W B P (i:=77) (join (by decide)
      (join (by decide)
      (join (by decide)
      row77_142858
      row77_145258)
      (join (by decide)
      row77_147658
      (join (by decide)
      row77_150058
      row77_152458)))
      (join (by decide)
      (join (by decide)
      row77_154858
      row77_157258)
      (join (by decide)
      row77_159658
      (join (by decide)
      row77_162058
      row77_164458)))) (by decide +kernel)

theorem valid78 : Valid A W B P 78 79 :=
  single A W B P (i:=78) (join (by decide)
      (join (by decide)
      (join (by decide)
      row78_166667
      (join (by decide)
      row78_169067
      row78_171467))
      (join (by decide)
      row78_173867
      (join (by decide)
      row78_176267
      row78_178667)))
      (join (by decide)
      (join (by decide)
      row78_181067
      (join (by decide)
      row78_183467
      row78_185867))
      (join (by decide)
      row78_188267
      (join (by decide)
      row78_190667
      row78_193067)))) (by decide +kernel)

theorem valid79 : Valid A W B P 79 80 :=
  single A W B P (i:=79) (join (by decide)
      (join (by decide)
      (join (by decide)
      row79_194445
      row79_196845)
      (join (by decide)
      row79_199245
      row79_201645))
      (join (by decide)
      (join (by decide)
      row79_204045
      row79_206445)
      (join (by decide)
      row79_208845
      (join (by decide)
      row79_211245
      row79_213645)))) (by decide +kernel)

theorem all_rows : Valid A W B P 1 80 :=
  (glue A W B P
      (glue A W B P
      (glue A W B P
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid1
      valid2)
      (glue A W B P
      valid3
      valid4))
      (glue A W B P
      (glue A W B P
      valid5
      valid6)
      (glue A W B P
      valid7
      (glue A W B P
      valid8
      valid9))))
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid10
      valid11)
      (glue A W B P
      valid12
      (glue A W B P
      valid13
      valid14)))
      (glue A W B P
      (glue A W B P
      valid15
      valid16)
      (glue A W B P
      valid17
      (glue A W B P
      valid18
      valid19)))))
      (glue A W B P
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid20
      valid21)
      (glue A W B P
      valid22
      (glue A W B P
      valid23
      valid24)))
      (glue A W B P
      (glue A W B P
      valid25
      valid26)
      (glue A W B P
      valid27
      (glue A W B P
      valid28
      valid29))))
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid30
      valid31)
      (glue A W B P
      valid32
      (glue A W B P
      valid33
      valid34)))
      (glue A W B P
      (glue A W B P
      valid35
      valid36)
      (glue A W B P
      valid37
      (glue A W B P
      valid38
      valid39))))))
      (glue A W B P
      (glue A W B P
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid40
      valid41)
      (glue A W B P
      valid42
      (glue A W B P
      valid43
      valid44)))
      (glue A W B P
      (glue A W B P
      valid45
      valid46)
      (glue A W B P
      valid47
      (glue A W B P
      valid48
      valid49))))
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid50
      valid51)
      (glue A W B P
      valid52
      (glue A W B P
      valid53
      valid54)))
      (glue A W B P
      (glue A W B P
      valid55
      valid56)
      (glue A W B P
      valid57
      (glue A W B P
      valid58
      valid59)))))
      (glue A W B P
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid60
      valid61)
      (glue A W B P
      valid62
      (glue A W B P
      valid63
      valid64)))
      (glue A W B P
      (glue A W B P
      valid65
      valid66)
      (glue A W B P
      valid67
      (glue A W B P
      valid68
      valid69))))
      (glue A W B P
      (glue A W B P
      (glue A W B P
      valid70
      valid71)
      (glue A W B P
      valid72
      (glue A W B P
      valid73
      valid74)))
      (glue A W B P
      (glue A W B P
      valid75
      valid76)
      (glue A W B P
      valid77
      (glue A W B P
      valid78
      valid79)))))))

theorem first : Marker A P 1 := by
  have h : primesBelow (edge 1) = ∅ := by decide +kernel
  have ha : alpha (edge 1) = 1 := by simp [alpha,h]
  have hA : A 1 = D := by decide +kernel
  have hP : P 1 = 0 := by decide +kernel
  constructor
  · rw [ha,hA,mul_one]
  · rw [h,hP,Finset.card_empty]

end Table

theorem cells (k : ℕ) (hl : 19 ≤ k) (hu : k < 80) :
    Cell k (A k) (W k) (B k) (P k) :=
  (Table.all_rows Table.first).2 k (by omega) hu

theorem before_all (k : ℕ) (hk : k < 80) :
    (primesBelow (edge k)).card = P k := by
  by_cases h : 1 ≤ k
  · exact ((Table.all_rows Table.first).2 k h hk).before
  obtain rfl : k = 0 := by omega
  decide +kernel

end Arratia.Lower4
