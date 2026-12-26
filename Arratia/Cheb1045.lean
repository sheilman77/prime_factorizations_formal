module

public import Arratia.ChebSegments

@[expose] public section

/-! # Integer coefficients and floor comparisons for the upper bound -/

namespace Arratia.Cheb.U1045

def P : Table :=
  [(1, 999999999), (6, 166666667), (10, 100000000), (14, 49060117), (15, 66666667),
   (21, 29035643), (22, 45454545), (26, 26416986), (28, 11184227), (33, 10426606),
   (34, 26761745), (35, 28571429), (38, 5997442), (39, 2463957), (46, 9013145),
   (51, 6627650), (54, 2381243), (55, 5003290), (57, 5732660), (58, 12804149),
   (77, 1651186), (80, 899283), (82, 3735622), (85, 4262171), (87, 1677396),
   (88, 3593229), (90, 5354455), (92, 1205375), (93, 2136053), (94, 440458),
   (95, 4932114), (96, 1579585), (98, 418602), (109, 652018), (115, 659454),
   (129, 109816), (133, 835633), (161, 716258), (177, 971618), (203, 716332),
   (210, 923782), (219, 1965078), (221, 846825), (222, 123455), (236, 136038)]

def M : Table :=
  [(2, 500000000), (3, 333333333), (5, 200000000), (7, 142857143), (11, 90909091),
   (13, 52833972), (17, 58823529), (19, 32092027), (23, 34032518), (24, 9052171),
   (29, 25608298), (30, 41911978), (31, 8192817), (37, 740730), (41, 17339175),
   (42, 13944856), (43, 4617294), (44, 2359721), (45, 7321897), (47, 2107097),
   (50, 434490), (53, 1390325), (56, 840964), (59, 1384344), (60, 307378),
   (61, 2249544), (62, 2793418), (63, 16462), (66, 4800572), (67, 2128462),
   (68, 173304), (70, 8737717), (72, 2598417), (73, 2952114), (76, 2279574),
   (78, 1231979), (81, 1259673), (100, 502181), (102, 2209216), (110, 731196),
   (114, 2005103), (116, 1610275), (119, 379282), (121, 225126), (125, 865371),
   (126, 222132), (131, 1461896), (135, 1339977), (147, 1490174), (149, 1123090),
   (151, 84620), (153, 894725), (154, 81439), (162, 1670054), (165, 1980021),
   (170, 2394155), (174, 838698), (178, 2192424), (182, 114213), (187, 410913),
   (189, 3046645), (190, 1296592), (192, 124945), (193, 42914), (196, 602727),
   (206, 1601537), (213, 649183), (224, 2460573), (227, 21288), (229, 927408),
   (238, 1553526)]

def T : ℕ := 999999640
def K : ℕ := 3000
def B : ℕ := 15849360454

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

theorem chunk_0 : upperSpan P M T 0 120 = true := by decide +kernel

theorem through_120 : upperCheck P M T 120 = true :=
  upperSpan_append (a:=0) (b:=120) rfl chunk_0

theorem chunk_120 : upperSpan P M T 120 120 = true := by decide +kernel

theorem through_240 : upperCheck P M T 240 = true :=
  upperSpan_append (a:=120) (b:=120) through_120 chunk_120

theorem chunk_240 : upperSpan P M T 240 120 = true := by decide +kernel

theorem through_360 : upperCheck P M T 360 = true :=
  upperSpan_append (a:=240) (b:=120) through_240 chunk_240

theorem chunk_360 : upperSpan P M T 360 120 = true := by decide +kernel

theorem through_480 : upperCheck P M T 480 = true :=
  upperSpan_append (a:=360) (b:=120) through_360 chunk_360

theorem chunk_480 : upperSpan P M T 480 120 = true := by decide +kernel

theorem through_600 : upperCheck P M T 600 = true :=
  upperSpan_append (a:=480) (b:=120) through_480 chunk_480

theorem chunk_600 : upperSpan P M T 600 120 = true := by decide +kernel

theorem through_720 : upperCheck P M T 720 = true :=
  upperSpan_append (a:=600) (b:=120) through_600 chunk_600

theorem chunk_720 : upperSpan P M T 720 120 = true := by decide +kernel

theorem through_840 : upperCheck P M T 840 = true :=
  upperSpan_append (a:=720) (b:=120) through_720 chunk_720

theorem chunk_840 : upperSpan P M T 840 120 = true := by decide +kernel

theorem through_960 : upperCheck P M T 960 = true :=
  upperSpan_append (a:=840) (b:=120) through_840 chunk_840

theorem chunk_960 : upperSpan P M T 960 120 = true := by decide +kernel

theorem through_1080 : upperCheck P M T 1080 = true :=
  upperSpan_append (a:=960) (b:=120) through_960 chunk_960

theorem chunk_1080 : upperSpan P M T 1080 120 = true := by decide +kernel

theorem through_1200 : upperCheck P M T 1200 = true :=
  upperSpan_append (a:=1080) (b:=120) through_1080 chunk_1080

theorem chunk_1200 : upperSpan P M T 1200 120 = true := by decide +kernel

theorem through_1320 : upperCheck P M T 1320 = true :=
  upperSpan_append (a:=1200) (b:=120) through_1200 chunk_1200

theorem chunk_1320 : upperSpan P M T 1320 120 = true := by decide +kernel

theorem through_1440 : upperCheck P M T 1440 = true :=
  upperSpan_append (a:=1320) (b:=120) through_1320 chunk_1320

theorem chunk_1440 : upperSpan P M T 1440 120 = true := by decide +kernel

theorem through_1560 : upperCheck P M T 1560 = true :=
  upperSpan_append (a:=1440) (b:=120) through_1440 chunk_1440

theorem chunk_1560 : upperSpan P M T 1560 120 = true := by decide +kernel

theorem through_1680 : upperCheck P M T 1680 = true :=
  upperSpan_append (a:=1560) (b:=120) through_1560 chunk_1560

theorem chunk_1680 : upperSpan P M T 1680 120 = true := by decide +kernel

theorem through_1800 : upperCheck P M T 1800 = true :=
  upperSpan_append (a:=1680) (b:=120) through_1680 chunk_1680

theorem chunk_1800 : upperSpan P M T 1800 120 = true := by decide +kernel

theorem through_1920 : upperCheck P M T 1920 = true :=
  upperSpan_append (a:=1800) (b:=120) through_1800 chunk_1800

theorem chunk_1920 : upperSpan P M T 1920 120 = true := by decide +kernel

theorem through_2040 : upperCheck P M T 2040 = true :=
  upperSpan_append (a:=1920) (b:=120) through_1920 chunk_1920

theorem chunk_2040 : upperSpan P M T 2040 120 = true := by decide +kernel

theorem through_2160 : upperCheck P M T 2160 = true :=
  upperSpan_append (a:=2040) (b:=120) through_2040 chunk_2040

theorem chunk_2160 : upperSpan P M T 2160 120 = true := by decide +kernel

theorem through_2280 : upperCheck P M T 2280 = true :=
  upperSpan_append (a:=2160) (b:=120) through_2160 chunk_2160

theorem chunk_2280 : upperSpan P M T 2280 120 = true := by decide +kernel

theorem through_2400 : upperCheck P M T 2400 = true :=
  upperSpan_append (a:=2280) (b:=120) through_2280 chunk_2280

theorem chunk_2400 : upperSpan P M T 2400 120 = true := by decide +kernel

theorem through_2520 : upperCheck P M T 2520 = true :=
  upperSpan_append (a:=2400) (b:=120) through_2400 chunk_2400

theorem chunk_2520 : upperSpan P M T 2520 120 = true := by decide +kernel

theorem through_2640 : upperCheck P M T 2640 = true :=
  upperSpan_append (a:=2520) (b:=120) through_2520 chunk_2520

theorem chunk_2640 : upperSpan P M T 2640 120 = true := by decide +kernel

theorem through_2760 : upperCheck P M T 2760 = true :=
  upperSpan_append (a:=2640) (b:=120) through_2640 chunk_2640

theorem chunk_2760 : upperSpan P M T 2760 120 = true := by decide +kernel

theorem through_2880 : upperCheck P M T 2880 = true :=
  upperSpan_append (a:=2760) (b:=120) through_2760 chunk_2760

theorem chunk_2880 : upperSpan P M T 2880 120 = true := by decide +kernel

theorem through_3000 : upperCheck P M T 3000 = true :=
  upperSpan_append (a:=2880) (b:=120) through_2880 chunk_2880

theorem floor_test : upperCheck P M T K = true := through_3000

theorem okP : valid P = true := by decide +kernel
theorem okM : valid M = true := by decide +kernel
theorem same : units P = units M := by decide +kernel
theorem tail : T + remMax P ≤ B := by decide +kernel

end Arratia.Cheb.U1045
