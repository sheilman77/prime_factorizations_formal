module

public import Arratia.ChebSegments

@[expose] public section

/-! # Integer coefficients and floor comparisons for the lower bound -/

namespace Arratia.Cheb.L953

def P : Table :=
  [(1, 999999997), (6, 166666667), (10, 100000000), (14, 71428571), (15, 66666667),
   (21, 40443716), (22, 22774499), (26, 33861571), (27, 4429598), (32, 4813707),
   (33, 30126716), (34, 25052345), (35, 7508392), (38, 14387699), (39, 7181149),
   (44, 9017854), (46, 4028223), (49, 3143646), (51, 2440041), (55, 8724197),
   (56, 2095354), (57, 10633470), (58, 586738), (62, 5009788), (63, 2353953),
   (84, 4847056), (86, 4699847), (95, 1839384), (100, 313443), (101, 1016976),
   (106, 1266080), (111, 1610159), (115, 2529190), (119, 153919), (124, 2581519),
   (126, 1762470), (129, 1324513), (131, 1760052), (136, 1089855), (137, 999762),
   (142, 1000653), (145, 54249), (146, 204402), (150, 920304), (155, 2771341),
   (159, 155202), (160, 1720901), (166, 1014252), (169, 765372), (174, 115966),
   (180, 2173794), (187, 178339), (194, 29740), (197, 173606), (203, 549414),
   (209, 2891394), (210, 291506), (217, 33330), (221, 462663), (225, 1849849),
   (235, 329279), (236, 482785)]

def M : Table :=
  [(2, 500000000), (3, 333333333), (5, 200000000), (7, 142857143), (11, 90909091),
   (13, 76923077), (16, 9627415), (17, 49762433), (18, 9353658), (19, 43770218),
   (23, 15232914), (28, 18744669), (29, 16384457), (30, 38853306), (31, 26916155),
   (37, 2552104), (40, 783607), (42, 19360404), (43, 23255814), (45, 9442211),
   (47, 6550347), (53, 2997766), (59, 3242529), (65, 1726046), (66, 11493898),
   (67, 1533053), (70, 3754196), (71, 2001305), (72, 4729747), (75, 1142346),
   (76, 230033), (77, 1811972), (78, 5049583), (80, 951880), (81, 32768),
   (98, 2197356), (99, 1122491), (104, 1490442), (105, 251769), (110, 4578364),
   (114, 2817598), (185, 337934), (206, 1231692)]

def T : ℕ := 1000000037
def K : ℕ := 3000
def B : ℕ := 15766152647

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

theorem chunk_0 : lowerSpan P M T 0 120 = true := by decide +kernel

theorem through_120 : lowerCheck P M T 120 = true :=
  lowerSpan_append (a:=0) (b:=120) rfl chunk_0

theorem chunk_120 : lowerSpan P M T 120 120 = true := by decide +kernel

theorem through_240 : lowerCheck P M T 240 = true :=
  lowerSpan_append (a:=120) (b:=120) through_120 chunk_120

theorem chunk_240 : lowerSpan P M T 240 120 = true := by decide +kernel

theorem through_360 : lowerCheck P M T 360 = true :=
  lowerSpan_append (a:=240) (b:=120) through_240 chunk_240

theorem chunk_360 : lowerSpan P M T 360 120 = true := by decide +kernel

theorem through_480 : lowerCheck P M T 480 = true :=
  lowerSpan_append (a:=360) (b:=120) through_360 chunk_360

theorem chunk_480 : lowerSpan P M T 480 120 = true := by decide +kernel

theorem through_600 : lowerCheck P M T 600 = true :=
  lowerSpan_append (a:=480) (b:=120) through_480 chunk_480

theorem chunk_600 : lowerSpan P M T 600 120 = true := by decide +kernel

theorem through_720 : lowerCheck P M T 720 = true :=
  lowerSpan_append (a:=600) (b:=120) through_600 chunk_600

theorem chunk_720 : lowerSpan P M T 720 120 = true := by decide +kernel

theorem through_840 : lowerCheck P M T 840 = true :=
  lowerSpan_append (a:=720) (b:=120) through_720 chunk_720

theorem chunk_840 : lowerSpan P M T 840 120 = true := by decide +kernel

theorem through_960 : lowerCheck P M T 960 = true :=
  lowerSpan_append (a:=840) (b:=120) through_840 chunk_840

theorem chunk_960 : lowerSpan P M T 960 120 = true := by decide +kernel

theorem through_1080 : lowerCheck P M T 1080 = true :=
  lowerSpan_append (a:=960) (b:=120) through_960 chunk_960

theorem chunk_1080 : lowerSpan P M T 1080 120 = true := by decide +kernel

theorem through_1200 : lowerCheck P M T 1200 = true :=
  lowerSpan_append (a:=1080) (b:=120) through_1080 chunk_1080

theorem chunk_1200 : lowerSpan P M T 1200 120 = true := by decide +kernel

theorem through_1320 : lowerCheck P M T 1320 = true :=
  lowerSpan_append (a:=1200) (b:=120) through_1200 chunk_1200

theorem chunk_1320 : lowerSpan P M T 1320 120 = true := by decide +kernel

theorem through_1440 : lowerCheck P M T 1440 = true :=
  lowerSpan_append (a:=1320) (b:=120) through_1320 chunk_1320

theorem chunk_1440 : lowerSpan P M T 1440 120 = true := by decide +kernel

theorem through_1560 : lowerCheck P M T 1560 = true :=
  lowerSpan_append (a:=1440) (b:=120) through_1440 chunk_1440

theorem chunk_1560 : lowerSpan P M T 1560 120 = true := by decide +kernel

theorem through_1680 : lowerCheck P M T 1680 = true :=
  lowerSpan_append (a:=1560) (b:=120) through_1560 chunk_1560

theorem chunk_1680 : lowerSpan P M T 1680 120 = true := by decide +kernel

theorem through_1800 : lowerCheck P M T 1800 = true :=
  lowerSpan_append (a:=1680) (b:=120) through_1680 chunk_1680

theorem chunk_1800 : lowerSpan P M T 1800 120 = true := by decide +kernel

theorem through_1920 : lowerCheck P M T 1920 = true :=
  lowerSpan_append (a:=1800) (b:=120) through_1800 chunk_1800

theorem chunk_1920 : lowerSpan P M T 1920 120 = true := by decide +kernel

theorem through_2040 : lowerCheck P M T 2040 = true :=
  lowerSpan_append (a:=1920) (b:=120) through_1920 chunk_1920

theorem chunk_2040 : lowerSpan P M T 2040 120 = true := by decide +kernel

theorem through_2160 : lowerCheck P M T 2160 = true :=
  lowerSpan_append (a:=2040) (b:=120) through_2040 chunk_2040

theorem chunk_2160 : lowerSpan P M T 2160 120 = true := by decide +kernel

theorem through_2280 : lowerCheck P M T 2280 = true :=
  lowerSpan_append (a:=2160) (b:=120) through_2160 chunk_2160

theorem chunk_2280 : lowerSpan P M T 2280 120 = true := by decide +kernel

theorem through_2400 : lowerCheck P M T 2400 = true :=
  lowerSpan_append (a:=2280) (b:=120) through_2280 chunk_2280

theorem chunk_2400 : lowerSpan P M T 2400 120 = true := by decide +kernel

theorem through_2520 : lowerCheck P M T 2520 = true :=
  lowerSpan_append (a:=2400) (b:=120) through_2400 chunk_2400

theorem chunk_2520 : lowerSpan P M T 2520 120 = true := by decide +kernel

theorem through_2640 : lowerCheck P M T 2640 = true :=
  lowerSpan_append (a:=2520) (b:=120) through_2520 chunk_2520

theorem chunk_2640 : lowerSpan P M T 2640 120 = true := by decide +kernel

theorem through_2760 : lowerCheck P M T 2760 = true :=
  lowerSpan_append (a:=2640) (b:=120) through_2640 chunk_2640

theorem chunk_2760 : lowerSpan P M T 2760 120 = true := by decide +kernel

theorem through_2880 : lowerCheck P M T 2880 = true :=
  lowerSpan_append (a:=2760) (b:=120) through_2760 chunk_2760

theorem chunk_2880 : lowerSpan P M T 2880 120 = true := by decide +kernel

theorem through_3000 : lowerCheck P M T 3000 = true :=
  lowerSpan_append (a:=2880) (b:=120) through_2880 chunk_2880

theorem floor_test : lowerCheck P M T K = true := through_3000

theorem okP : valid P = true := by decide +kernel
theorem okM : valid M = true := by decide +kernel
theorem same : units P = units M := by decide +kernel
theorem tail : remMax M ≤ T+B := by decide +kernel

end Arratia.Cheb.L953
