/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card

/-!
# Challenge

Self-contained problem specification for the ten exported theorems of `DytBoNT`.
Imports only Mathlib (no `DytBoNT.*` modules).
-/

@[expose] public section

namespace DytBoNT

def nMuscles : Nat := 28
def nDofs : Nat := 6
def hyoidForceCap10 : Int := 14704
def all72ForceCap10 : Int := 62329

def forceCap10 : List Int := [998, 998, 1068, 1068, 900, 900, 970, 970, 634, 634, 3723, 3723, 1389, 1389, 1779, 1779, 1793, 1793, 897, 897, 1386, 1386, 693, 693, 1219, 1219, 6364, 6364]
def doseCost10 : List Int := [249, 249, 267, 267, 225, 225, 242, 242, 159, 159, 931, 931, 347, 347, 445, 445, 448, 448, 224, 224, 347, 347, 173, 173, 305, 305, 1591, 1591]
def dysCost10 : List Int := [0, 0, 0, 0, 562, 562, 606, 606, 0, 0, 931, 931, 434, 434, 334, 334, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def emgSafeIdx : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
def sup8Idx : List Nat := [2, 3, 10, 11, 20, 21, 26, 27]
def extCapFlexP1 : List Int := [1311, 1311, 0, 0, 0, 0, 0, 0, 201, 201, 1218, 1218, 0, 0, 0, 0, 10154, 10154, 0, 0, 6529, 6529, 0, 0, 3161, 3161, 4375, 4375]
def extCapFlexP2 : List Int := [1585, 1585, 3694, 3694, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5210, 5210, 3293, 3293, 5723, 5723, 1414, 1414, 0, 0, 565, 565]

def M0 : List (List Int) := [
    [1377, 1377, 0, 0, -1169, -1169, -416, -416, 185, 185, 2580, 2580, 0, 0, 0, 0, 10895, 10895, 0, 0, 6799, 6799, 0, 0, 3148, 3148, 5186, 5186],
    [-2156, 2156, 0, 0, -811, 811, -150, 150, -634, 634, -21757, 21757, 0, 0, 0, 0, -2901, 2901, 0, 0, -5364, 5364, 0, 0, -1234, 1234, -2798, 2798],
    [209, -209, 0, 0, 663, -663, 200, -200, 1684, -1684, -5619, 5619, 0, 0, 0, 0, -2530, 2530, 0, 0, 3198, -3198, 0, 0, 515, -515, -4872, 4872],
    [1636, 1636, 3959, 3959, 2, 2, -497, -497, 0, 0, -6902, -6902, -1034, -1034, 269, 269, 5330, 5330, 3406, 3406, 6176, 6176, 1676, 1676, 0, 0, 1204, 1204],
    [-1805, 1805, -4055, 4055, -746, 746, -756, 756, 0, 0, -17019, 17019, -2677, 2677, -4097, 4097, -3621, 3621, -792, 792, -2198, 2198, -959, 959, 0, 0, -7563, 7563],
    [491, -491, 449, -449, 289, -289, 187, -187, 0, 0, -5997, 5997, -183, 183, -875, 875, -1909, 1909, -910, 910, 2590, -2590, 647, -647, 0, 0, -6348, 6348]
  ]
def rank6Cols : List Nat := [11, 10, 21, 20, 9, 3]

-- Safety posture 0: Neutral (u_cap = 1/10)
def safetyM0 : List (List Int) := [
    [1377, 1377, 0, 0, -1169, -1169, -416, -416, 185, 185, 2580, 2580, 0, 0, 0, 0, 10895, 10895, 0, 0, 6799, 6799, 0, 0, 3148, 3148, 5186, 5186],
    [-2156, 2156, 0, 0, -811, 811, -150, 150, -634, 634, -21757, 21757, 0, 0, 0, 0, -2901, 2901, 0, 0, -5364, 5364, 0, 0, -1234, 1234, -2798, 2798],
    [209, -209, 0, 0, 663, -663, 200, -200, 1684, -1684, -5619, 5619, 0, 0, 0, 0, -2530, 2530, 0, 0, 3198, -3198, 0, 0, 515, -515, -4872, 4872],
    [1636, 1636, 3959, 3959, 2, 2, -497, -497, 0, 0, -6902, -6902, -1034, -1034, 269, 269, 5330, 5330, 3406, 3406, 6176, 6176, 1676, 1676, 0, 0, 1204, 1204],
    [-1805, 1805, -4055, 4055, -746, 746, -756, 756, 0, 0, -17019, 17019, -2677, 2677, -4097, 4097, -3621, 3621, -792, 792, -2198, 2198, -959, 959, 0, 0, -7563, 7563],
    [491, -491, 449, -449, 289, -289, 187, -187, 0, 0, -5997, 5997, -183, 183, -875, 875, -1909, 1909, -910, 910, 2590, -2590, 647, -647, 0, 0, -6348, 6348]
  ]
def safetyTau0 : List Int := [-7, 0, 0, 190, 0, 0]
def safetyUCapNum0 : Nat := 1
def safetyUCapDen0 : Nat := 10

-- Safety posture 1: Flex_20deg (u_cap = 3/20)
def safetyM1 : List (List Int) := [
    [1311, 1311, 0, 0, -1199, -1199, -420, -420, 201, 201, 1218, 1218, 0, 0, 0, 0, 10154, 10154, 0, 0, 6529, 6529, 0, 0, 3161, 3161, 4375, 4375],
    [-2130, 2130, 0, 0, -820, 820, -151, 151, -688, 688, -20270, 20270, 0, 0, 0, 0, -2854, 2854, 0, 0, -5534, 5534, 0, 0, -1247, 1247, -2842, 2842],
    [11, -11, 0, 0, 651, -651, 194, -194, 1598, -1598, -8886, 8886, 0, 0, 0, 0, -2366, 2366, 0, 0, 2140, -2140, 0, 0, 399, -399, -4690, 4690],
    [1585, 1585, 3694, 3694, 7, 7, -502, -502, 0, 0, -9461, -9461, -1242, -1242, -18, -18, 5210, 5210, 3293, 3293, 5723, 5723, 1414, 1414, 0, 0, 565, 565],
    [-1823, 1823, -4043, 4043, -744, 744, -756, 756, 0, 0, -16729, 16729, -2669, 2669, -4104, 4104, -3701, 3701, -789, 789, -2306, 2306, -1000, 1000, 0, 0, -8204, 8204],
    [504, -504, 547, -547, 293, -293, 185, -185, 0, 0, -6428, 6428, -228, 228, -865, 865, -1388, 1388, -811, 811, 2180, -2180, 520, -520, 0, 0, -5405, 5405]
  ]
def safetyTau1 : List Int := [390, 0, 0, 908, 0, 0]
def safetyUCapNum1 : Nat := 3
def safetyUCapDen1 : Nat := 20

-- Safety posture 2: Ext_15deg (u_cap = 1/4)
def safetyM2 : List (List Int) := [
    [1407, 1407, 0, 0, -1146, -1146, -413, -413, 172, 172, 3553, 3553, 0, 0, 0, 0, 11322, 11322, 0, 0, 6820, 6820, 0, 0, 3106, 3106, 5716, 5716],
    [-2156, 2156, 0, 0, -803, 803, -149, 149, -591, 591, -22380, 22380, 0, 0, 0, 0, -2927, 2927, 0, 0, -5093, 5093, 0, 0, -1216, 1216, -2759, 2759],
    [362, -362, 0, 0, 673, -673, 204, -204, 1744, -1744, -3010, 3010, 0, 0, 0, 0, -2707, 2707, 0, 0, 4039, -4039, 0, 0, 619, -619, -5033, 5033],
    [1661, 1661, 4116, 4116, -1, -1, -493, -493, 0, 0, -4924, -4924, -873, -873, 482, 482, 5276, 5276, 3461, 3461, 6378, 6378, 1857, 1857, 0, 0, 1656, 1656],
    [-1787, 1787, -4056, 4056, -748, 748, -756, 756, 0, 0, -17189, 17189, -2678, 2678, -4085, 4085, -3525, 3525, -793, 793, -2087, 2087, -919, 919, 0, 0, -7010, 7010],
    [483, -483, 358, -358, 286, -286, 189, -189, 0, 0, -5626, 5626, -147, 147, -879, 879, -2332, 2332, -995, 995, 2948, -2948, 742, -742, 0, 0, -6976, 6976]
  ]
def safetyTau2 : List Int := [-311, 0, 0, -358, 0, 0]
def safetyUCapNum2 : Nat := 1
def safetyUCapDen2 : Nat := 4

-- Safety posture 3: RTilt_15deg (u_cap = 3/20)
def safetyM3 : List (List Int) := [
    [1362, 1390, 0, 0, -1164, -1174, -415, -417, 213, 156, 2393, 2742, 0, 0, 0, 0, 11038, 10714, 0, 0, 6727, 6849, 0, 0, 3156, 3138, 5798, 4439],
    [-2079, 2216, 0, 0, -807, 813, -150, 150, -630, 638, -20341, 22720, 0, 0, 0, 0, -2568, 3191, 0, 0, -4887, 5777, 0, 0, -1225, 1240, -2481, 3019],
    [282, -138, 0, 0, 605, -722, 171, -229, 1675, -1694, -4750, 6611, 0, 0, 0, 0, -1685, 3324, 0, 0, 3552, -2835, 0, 0, 555, -474, -3886, 5755],
    [1656, 1605, 3940, 3949, 0, 5, -497, -497, 0, 0, -7318, -6334, -1037, -1028, 280, 257, 5285, 5332, 3401, 3405, 6392, 5891, 1716, 1629, 0, 0, 1401, 995],
    [-1784, 1801, -3883, 4164, -751, 739, -751, 760, 0, 0, -14796, 18875, -2565, 2777, -3923, 4245, -3304, 3867, -699, 881, -1714, 2643, -770, 1135, 0, 0, -6892, 8094],
    [428, -558, 287, -631, 278, -301, 175, -200, 0, 0, -4830, 7227, -167, 199, -775, 977, -2038, 1759, -785, 1032, 2187, -2974, 624, -670, 0, 0, -5839, 6893]
  ]
def safetyTau3 : List Int := [-7, -455, -3, 190, -531, 10]
def safetyUCapNum3 : Nat := 3
def safetyUCapDen3 : Nat := 20

-- Safety posture 4: LTilt_15deg (u_cap = 3/20)
def safetyM4 : List (List Int) := [
    [1390, 1362, 0, 0, -1174, -1164, -417, -415, 156, 213, 2742, 2393, 0, 0, 0, 0, 10714, 11038, 0, 0, 6849, 6727, 0, 0, 3138, 3156, 4439, 5798],
    [-2216, 2079, 0, 0, -813, 807, -150, 150, -638, 630, -22720, 20341, 0, 0, 0, 0, -3191, 2568, 0, 0, -5777, 4887, 0, 0, -1240, 1225, -3019, 2481],
    [138, -282, 0, 0, 722, -605, 229, -171, 1694, -1675, -6611, 4750, 0, 0, 0, 0, -3324, 1685, 0, 0, 2835, -3552, 0, 0, 474, -555, -5755, 3886],
    [1605, 1656, 3949, 3940, 5, 0, -497, -497, 0, 0, -6334, -7318, -1028, -1037, 257, 280, 5332, 5285, 3405, 3401, 5891, 6392, 1629, 1716, 0, 0, 995, 1401],
    [-1801, 1784, -4164, 3883, -739, 751, -760, 751, 0, 0, -18875, 14796, -2777, 2565, -4245, 3923, -3867, 3304, -881, 699, -2643, 1714, -1135, 770, 0, 0, -8094, 6892],
    [558, -428, 631, -287, 301, -278, 200, -175, 0, 0, -7227, 4830, -199, 167, -977, 775, -1759, 2038, -1032, 785, 2974, -2187, 670, -624, 0, 0, -6893, 5839]
  ]
def safetyTau4 : List Int := [-7, 455, 3, 190, 531, -10]
def safetyUCapNum4 : Nat := 3
def safetyUCapDen4 : Nat := 20

-- Phenotype: R_Torticollis
def torticollisM : List (List Int) := [
    [1089, 1565, 0, 0, -1162, -1099, -407, -383, 44, 357, 542, 4479, 0, 0, 0, 0, 11127, 9862, 0, 0, 5453, 7742, 0, 0, 2856, 3301, 6414, 4117],
    [-2164, 1967, 0, 0, -599, 1014, -43, 252, -589, 655, -23103, 19408, 0, 0, 0, 0, -3824, 1797, 0, 0, -5108, 5268, 0, 0, -1349, 1048, -3856, 1697],
    [632, 268, 0, 0, 936, -225, 363, -10, 1614, -1676, -2937, 6378, 0, 0, 0, 0, -193, 4009, 0, 0, 4122, -1224, 0, 0, 956, 81, -4469, 4033],
    [1539, 1675, 4053, 3778, 7, -3, -499, -494, 0, 0, -10436, -3697, -1087, -971, 272, 254, 5527, 4698, 3491, 3232, 4982, 7056, 1510, 1824, 0, 0, 1691, 577],
    [-1727, 1779, -3777, 4239, -730, 762, -738, 773, 0, 0, -18224, 14115, -2683, 2640, -4207, 3935, -4031, 3019, -954, 622, -2043, 2032, -918, 980, 0, 0, -9240, 6114],
    [891, -43, 1012, 145, 313, -262, 241, -131, 0, 0, -3243, 6746, 43, 396, -523, 1167, -67, 3034, -417, 1309, 3278, -1039, 696, -562, 0, 0, -5998, 5470]
  ]
def torticollisTau : List Int := [793, 2, -3020, 690, -10, -2614]
def torticollisTauExtra : List Int := [800, 0, -2200, 500, 0, -2000]
def torticollisWNorm : List Int := [3523, 3516, 5632, 5680, 1793, 1713, 1073, 1034, 1719, 1835, 31531, 26378, 2895, 2841, 4248, 4112, 13611, 12528, 3643, 3542, 10609, 12008, 1899, 2146, 3300, 3464, 14149, 10185]
def torticollisECap : Int := 6774
def torticollisR : List (List Int) := [
    [0, 0, 0, 0, 0, -1099, 0, -383, 0, 284, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1977, 0],
    [0, 0, 0, 0, 0, 1014, 0, 252, 0, 520, -596, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1189, 0],
    [0, 0, 0, 0, 0, -225, 0, -10, 0, -1332, -76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1378, 0],
    [0, 0, 0, 0, 0, -3, 0, -494, 0, 0, -269, 0, -135, -518, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1579, 0, 0, 521, 0],
    [0, 0, 0, 0, 0, 762, 0, 773, 0, 0, -470, 0, -334, 1408, -149, 0, 0, 0, 0, 0, 0, 0, 0, 848, 0, 0, -2849, 0],
    [0, 0, 0, 0, 0, -262, 0, -131, 0, 0, -84, 0, 5, 211, -18, 0, 0, 0, 0, 0, 0, 0, 0, -486, 0, 0, -1849, 0]
  ]

-- Phenotype: Anterocollis
def anterocollisM : List (List Int) := [
    [1311, 1311, 0, 0, -1199, -1199, -420, -420, 201, 201, 1218, 1218, 0, 0, 0, 0, 10154, 10154, 0, 0, 6529, 6529, 0, 0, 3161, 3161, 4375, 4375],
    [-2130, 2130, 0, 0, -820, 820, -151, 151, -688, 688, -20270, 20270, 0, 0, 0, 0, -2854, 2854, 0, 0, -5534, 5534, 0, 0, -1247, 1247, -2842, 2842],
    [11, -11, 0, 0, 651, -651, 194, -194, 1598, -1598, -8886, 8886, 0, 0, 0, 0, -2366, 2366, 0, 0, 2140, -2140, 0, 0, 399, -399, -4690, 4690],
    [1585, 1585, 3694, 3694, 7, 7, -502, -502, 0, 0, -9461, -9461, -1242, -1242, -18, -18, 5210, 5210, 3293, 3293, 5723, 5723, 1414, 1414, 0, 0, 565, 565],
    [-1823, 1823, -4043, 4043, -744, 744, -756, 756, 0, 0, -16729, 16729, -2669, 2669, -4104, 4104, -3701, 3701, -789, 789, -2306, 2306, -1000, 1000, 0, 0, -8204, 8204],
    [504, -504, 547, -547, 293, -293, 185, -185, 0, 0, -6428, 6428, -228, 228, -865, 865, -1388, 1388, -811, 811, 2180, -2180, 520, -520, 0, 0, -5405, 5405]
  ]
def anterocollisTau : List Int := [-1610, 0, 0, -3092, 0, 0]
def anterocollisTauExtra : List Int := [-2000, 0, 0, -4000, 0, 0]
def anterocollisWNorm : List Int := [3514, 3514, 5504, 5504, 1781, 1781, 1046, 1046, 1751, 1751, 30033, 30033, 2953, 2953, 4194, 4194, 12634, 12634, 3482, 3482, 10984, 10984, 1808, 1808, 3421, 3421, 12085, 12085]
def anterocollisECap : Int := 3140
def anterocollisR : List (List Int) := [
    [0, 0, 0, 0, -817, -817, -141, -141, 0, 0, 153, 153, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -559, 559, -51, 51, 0, 0, -2544, 2544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 443, -443, 65, -65, 0, 0, -1115, 1115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 5, -169, -169, 0, 0, -1188, -1188, -195, -195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -507, 507, -254, 254, 0, 0, -2100, 2100, -418, 418, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 200, -200, 62, -62, 0, 0, -807, 807, -36, 36, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

-- Phenotype: Mixed_Torti_Latero
def mixedM : List (List Int) := [
    [1110, 1586, 0, 0, -1156, -1090, -409, -385, 22, 361, 1041, 4877, 0, 0, 0, 0, 11275, 10643, 0, 0, 5639, 7746, 0, 0, 2818, 3299, 5607, 5404],
    [-2235, 1944, 0, 0, -613, 988, -50, 245, -573, 630, -24118, 18901, 0, 0, 0, 0, -4164, 1503, 0, 0, -5544, 4727, 0, 0, -1335, 1055, -3947, 1446],
    [663, -8, 0, 0, 969, -233, 376, -7, 1660, -1714, -2261, 3666, 0, 0, 0, 0, -1247, 3135, 0, 0, 4344, -2504, 0, 0, 978, -31, -5781, 3466],
    [1515, 1705, 4077, 3884, 7, -5, -497, -494, 0, 0, -8945, -3611, -1000, -924, 349, 373, 5404, 4728, 3502, 3315, 4810, 7173, 1588, 1901, 0, 0, 1522, 1252],
    [-1729, 1737, -3955, 3996, -728, 762, -748, 762, 0, 0, -20264, 12623, -2795, 2535, -4334, 3802, -4183, 2573, -993, 576, -2553, 1486, -1105, 759, 0, 0, -9199, 5263],
    [929, -89, 1064, 129, 317, -258, 239, -138, 0, 0, -4477, 5087, -19, 278, -727, 948, -248, 3198, -734, 1101, 3865, -1096, 766, -615, 0, 0, -7148, 5481]
  ]
def mixedTau : List Int := [245, -542, -3259, 1481, -2427, -2424]
def mixedTauExtra : List Int := [500, -1000, -2500, 1500, -3000, -2000]
def mixedWNorm : List Int := [3580, 3497, 5779, 5574, 1812, 1693, 1084, 1026, 1756, 1861, 33145, 24346, 2969, 2712, 4408, 3936, 13885, 12828, 3713, 3540, 11225, 11978, 2081, 2137, 3268, 3464, 14781, 10130]
def mixedECap : Int := 4752
def mixedR : List (List Int) := [
    [0, 0, 0, 0, 0, -1090, 0, -223, 0, 361, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1132, 0],
    [0, 0, 0, 0, 0, 988, 0, 142, 0, 630, -1505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -797, 0],
    [0, 0, 0, 0, 0, -233, 0, -4, 0, -1714, -141, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1167, 0],
    [0, 0, 276, 141, 0, -5, 0, -286, 0, 0, -558, 0, -11, 0, 22, 0, 0, 0, 1057, 0, 0, 0, 0, 538, 0, 0, 307, 0],
    [0, 0, -268, 145, 0, 762, 0, 441, 0, 0, -1265, 0, -32, 0, -268, 0, 0, 0, -300, 0, 0, 0, 0, 215, 0, 0, -1857, 0],
    [0, 0, 72, 5, 0, -258, 0, -80, 0, 0, -279, 0, 0, 0, -45, 0, 0, 0, -222, 0, 0, 0, 0, -174, 0, 0, -1443, 0]
  ]

-- Phenotype: R_Laterocollis_Shoulder
def laterocollisM : List (List Int) := [
    [1274, 1469, 0, 0, -1169, -1162, -417, -410, 163, 210, 1825, 3406, 0, 0, 0, 0, 11208, 10258, 0, 0, 6240, 7253, 0, 0, 3072, 3212, 6399, 3715],
    [-2082, 2167, 0, 0, -735, 887, -114, 186, -617, 649, -20482, 22257, 0, 0, 0, 0, -2835, 2883, 0, 0, -4651, 5815, 0, 0, -1270, 1184, -2740, 2715],
    [431, 62, 0, 0, 715, -592, 230, -166, 1657, -1699, -3917, 7517, 0, 0, 0, 0, -782, 4157, 0, 0, 4081, -2144, 0, 0, 716, -282, -3492, 5768],
    [1647, 1619, 4015, 3927, 0, 3, -496, -495, 0, 0, -8073, -4548, -1018, -969, 338, 294, 5421, 5165, 3454, 3368, 6197, 6249, 1725, 1698, 0, 0, 1723, 734],
    [-1762, 1794, -3722, 4271, -748, 741, -743, 767, 0, 0, -14427, 18692, -2515, 2810, -3875, 4250, -3388, 3795, -715, 865, -1480, 2740, -662, 1209, 0, 0, -7130, 7762],
    [530, -415, 364, -469, 280, -297, 187, -187, 0, 0, -3878, 8276, -90, 283, -638, 1149, -1605, 2283, -589, 1254, 2417, -2678, 647, -669, 0, 0, -5752, 6992]
  ]
def laterocollisTau : List Int := [-31, 305, -778, 1616, 3328, -1192]
def laterocollisTauExtra : List Int := [0, 1000, -500, 1500, 4000, -1000]
def laterocollisWNorm : List Int := [3499, 3587, 5487, 5821, 1748, 1768, 1036, 1048, 1776, 1831, 26954, 31655, 2715, 2986, 3942, 4412, 13331, 13308, 3576, 3697, 11120, 12031, 1958, 2189, 3400, 3435, 12147, 12811]
def laterocollisECap : Int := 2962

-- Phenotype: Retrocollis
def retrocollisM : List (List Int) := [
    [1413, 1413, 0, 0, -1137, -1137, -411, -411, 168, 168, 3862, 3862, 0, 0, 0, 0, 11438, 11438, 0, 0, 6788, 6788, 0, 0, 3084, 3084, 5874, 5874],
    [-2151, 2151, 0, 0, -800, 800, -149, 149, -576, 576, -22488, 22488, 0, 0, 0, 0, -2934, 2934, 0, 0, -4973, 4973, 0, 0, -1208, 1208, -2743, 2743],
    [415, -415, 0, 0, 677, -677, 206, -206, 1763, -1763, -2116, 2116, 0, 0, 0, 0, -2780, 2780, 0, 0, 4328, -4328, 0, 0, 658, -658, -5092, 5092],
    [1667, 1667, 4160, 4160, -3, -3, -492, -492, 0, 0, -4259, -4259, -819, -819, 553, 553, 5228, 5228, 3474, 3474, 6416, 6416, 1914, 1914, 0, 0, 1799, 1799],
    [-1781, 1781, -4055, 4055, -749, 749, -756, 756, 0, 0, -17237, 17237, -2678, 2678, -4079, 4079, -3485, 3485, -793, 793, -2042, 2042, -904, 904, 0, 0, -6813, 6813],
    [481, -481, 324, -324, 285, -285, 189, -189, 0, 0, -5492, 5492, -135, 135, -879, 879, -2481, 2481, -1026, 1026, 3079, -3079, 773, -773, 0, 0, -7168, 7168]
  ]
def retrocollisTau : List Int := [2596, 0, 0, 4469, 0, 0]
def retrocollisTauExtra : List Int := [3000, 0, 0, 5000, 0, 0]
def retrocollisWNorm : List Int := [3602, 3602, 5818, 5818, 1742, 1742, 1041, 1041, 1862, 1862, 29505, 29505, 2804, 2804, 4209, 4209, 13885, 13885, 3708, 3708, 12015, 12015, 2253, 2253, 3377, 3377, 13000, 13000]
def retrocollisECap : Int := 1205
def retrocollisR : List (List Int) := [
    [74, 74, 0, 0, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 526, 526, 0, 0, 695, 695, 0, 0, 0, 0, 7, 7],
    [-112, 112, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -135, 135, 0, 0, -509, 509, 0, 0, 0, 0, -3, 3],
    [22, -22, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -128, 128, 0, 0, 443, -443, 0, 0, 0, 0, -6, 6],
    [87, 87, 500, 500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 240, 240, 494, 494, 657, 657, 251, 251, 0, 0, 2, 2],
    [-93, 93, -487, 487, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, -23, 23, -160, 160, -113, 113, -209, 209, -119, 119, 0, 0, -8, 8],
    [25, -25, 39, -39, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, -114, 114, -146, 146, 315, -315, 101, -101, 0, 0, -8, 8]
  ]

def latOpt2Idx : List Nat := [3, 10]
def latGreedy2Idx : List Nat := [21, 23]
def latClin4Idx : List Nat := [3, 11, 21, 27]
def tortiOpt3Idx : List Nat := [12, 14, 26]

/-- Exact rational inner product of an integer coefficient list against a `Fin 28 → ℚ` vector. -/
def dotQ (c : List Int) (x : Fin 28 → ℚ) : ℚ :=
  ∑ i : Fin 28, (c.getD i.1 0 : ℚ) * x i

/-- Unconstrained static-equilibrium feasibility (`0 ≤ a ≤ 1`, `M a = tau`). -/
def FeasibleUncon (M : List (List Int)) (tau : List Int) (a : Fin 28 → ℚ) : Prop :=
  (∀ i : Fin 28, 0 ≤ a i ∧ a i ≤ 1) ∧
  (∀ r : Fin 6, dotQ (M.getD r.1 []) a = (tau.getD r.1 0 : ℚ))

/-- Effort-bounded static-equilibrium feasibility (`0 ≤ a ≤ 1`, `M a = tau`, `F^T a ≤ eCap`). -/
def FeasibleAct (M : List (List Int)) (tau : List Int) (F : List Int) (eCap : Int)
    (a : Fin 28 → ℚ) : Prop :=
  FeasibleUncon M tau a ∧ dotQ F a ≤ (eCap : ℚ)

/-- Two activation vectors agree exactly on every motor-pool index listed in `S`
(idealized sensor observation model in which each sensor reports the exact activation of one motor pool). -/
def AgreeOn (S : List Nat) (a a' : Fin 28 → ℚ) : Prop :=
  ∀ i : Fin 28, i.1 ∈ S → a i = a' i

/-- Post-weakening voluntary anti-gravity equilibrium at posture `(M, tau)` with effort cap `uCap`:
there exists `u ∈ [0, uCap]^28` satisfying `∑_i M_{r,i} (1 - w_i) u_i = tau_r` for all 6 DOFs. -/
def PostWeakeningEquil (M : List (List Int)) (tau : List Int) (uCap : ℚ)
    (w : Fin 28 → ℚ) : Prop :=
  ∃ u : Fin 28 → ℚ,
    (∀ i : Fin 28, 0 ≤ u i ∧ u i ≤ uCap) ∧
    (∀ r : Fin 6,
      ∑ i : Fin 28, ((M.getD r.1 []).getD i.1 0 : ℚ) * (1 - w i) * u i = (tau.getD r.1 0 : ℚ))

/-- L1 norm of the residual dystonic torque `‖tauExtra - R w‖_1` across all 6 cervical DOFs. -/
def L1Residual (R : List (List Int)) (tauExtra : List Int) (w : Fin 28 → ℚ) : ℚ :=
  ∑ r : Fin 6, |(tauExtra.getD r.1 0 : ℚ) - dotQ (R.getD r.1 []) w|

/-- Sparsity predicate: at most `K` motor-pool entries of `w` are nonzero. -/
def SparsityAtMost (K : Nat) (w : Fin 28 → ℚ) : Prop :=
  (Finset.univ.filter (fun i : Fin 28 => w i ≠ 0)).card ≤ K

/-- Certified benchmark safety specification for a sparse cervical virtual-weakening vector `w`:
1. Per-motor-pool weakening bound `0 ≤ w_i ≤ 7/10` (≤ 70% isometric capacity attenuation),
2. Motor-pool support cap `‖w‖_0 ≤ 4` nonzero motor-pool entries,
3. Benchmark total-weakening proxy cap `dotQ doseCost10 w ≤ 1500` (`0.1`-scale benchmark proxy units; not clinical administered dose),
4. Benchmark anterior-exposure proxy cap `dotQ dysCost10 w ≤ 400` (`0.1`-scale benchmark proxy units; not clinical dysphagia exposure),
5. Anti-gravity extensor torque reserve `≥ 75%` of baseline in `Flex_20deg` (both Caput and Collis),
6. Exact post-weakening voluntary anti-gravity equilibrium across all 5 functional postures
   (`Neutral`, `Flex_20deg`, `Ext_15deg`, `RTilt_15deg`, `LTilt_15deg`). -/
def CertifiedSafeBoNT (w : Fin 28 → ℚ) : Prop :=
  (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) ∧
  SparsityAtMost 4 w ∧
  dotQ doseCost10 w ≤ 1500 ∧
  dotQ dysCost10 w ≤ 400 ∧
  4 * (∑ i : Fin 28, (extCapFlexP1.getD i.1 0 : ℚ) * (1 - w i)) ≥ 3 * (extCapFlexP1.sum : ℚ) ∧
  4 * (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ) * (1 - w i)) ≥ 3 * (extCapFlexP2.sum : ℚ) ∧
  PostWeakeningEquil safetyM0 safetyTau0 ((1 : ℚ) / 10) w ∧
  PostWeakeningEquil safetyM1 safetyTau1 ((3 : ℚ) / 20) w ∧
  PostWeakeningEquil safetyM2 safetyTau2 ((1 : ℚ) / 4) w ∧
  PostWeakeningEquil safetyM3 safetyTau3 ((3 : ℚ) / 20) w ∧
  PostWeakeningEquil safetyM4 safetyTau4 ((3 : ℚ) / 20) w

theorem lp_farkas_identifiability_soundness_thm :
    (∀ {m n : Nat} (M : Fin m → Fin n → ℚ) (F c : Fin n → ℚ) (tau : Fin m → ℚ) (E : ℚ)
       (y : Fin m → ℚ) (lam : ℚ) (mu : Fin n → ℚ),
      0 ≤ lam →
      (∀ i, 0 ≤ mu i) →
      (∀ i, c i ≤ (∑ r, y r * M r i) + lam * F i + mu i) →
      ∀ a : Fin n → ℚ,
        (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
        (∀ r, ∑ i, M r i * a i = tau r) →
        (∑ i, F i * a i) ≤ E →
        (∑ i, c i * a i) ≤ (∑ r, y r * tau r) + lam * E + ∑ i, mu i) ∧
    (∀ {m n : Nat} (M : Fin m → Fin n → ℚ) (F c1 c2 : Fin n → ℚ) (tau : Fin m → ℚ) (E : ℚ)
       (P : Fin n → Prop)
       (y1 y2 : Fin m → ℚ) (lam1 lam2 : ℚ) (nu mu1 mu2 : Fin n → ℚ),
      0 ≤ lam1 → 0 ≤ lam2 →
      (∀ i, 0 ≤ mu1 i) → (∀ i, 0 ≤ mu2 i) →
      (∀ i, ¬ P i → nu i = 0) →
      (∀ i, c1 i ≤ (∑ r, y1 r * M r i) + lam1 * F i + nu i + mu1 i) →
      (∀ i, c2 i ≤ (∑ r, y2 r * M r i) + lam2 * F i - nu i + mu2 i) →
      ∀ a a' : Fin n → ℚ,
        (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
        (∀ i, 0 ≤ a' i ∧ a' i ≤ 1) →
        (∀ r, ∑ i, M r i * a i = tau r) →
        (∀ r, ∑ i, M r i * a' i = tau r) →
        (∑ i, F i * a i) ≤ E →
        (∑ i, F i * a' i) ≤ E →
        (∀ i, P i → a i = a' i) →
        (∑ i, c1 i * a i) + (∑ i, c2 i * a' i) ≤
          (∑ r, (y1 r + y2 r) * tau r) + (lam1 + lam2) * E + ∑ i, (mu1 i + mu2 i)) :=
  by sorry

theorem hitting_set_minimax_emg_lower_bound_soundness_thm :
    ∀ {n : Nat} (A : (Fin n → ℚ) → Prop) (w : Fin n → ℚ) (E : Finset (Fin n))
      (k : Nat) (theta : ℚ) (W : List (Fin n × (Fin n → ℚ) × (Fin n → ℚ))),
      (∀ p ∈ W, A p.2.1 ∧ A p.2.2 ∧ w p.1 * (p.2.1 p.1 - p.2.2 p.1) ≥ theta) →
      (∀ S : Finset (Fin n), S ⊆ E → S.card ≤ k →
        ∃ p ∈ W, ∀ i ∈ S, p.2.1 i = p.2.2 i) →
      ∀ S : Finset (Fin n), S ⊆ E → S.card ≤ k →
        ∃ j : Fin n, ∃ a1 a2 : Fin n → ℚ,
          A a1 ∧ A a2 ∧ (∀ i ∈ S, a1 i = a2 i) ∧ w j * (a1 j - a2 j) ≥ theta :=
  by sorry

theorem post_weakening_antigravity_and_safety_soundness_thm :
    (∀ {m n : Nat} (M : Fin m → Fin n → ℚ) (tau : Fin m → ℚ) (uCap : ℚ) (w : Fin n → ℚ),
      (∀ i, 0 ≤ w i ∧ w i < 1) →
      0 ≤ uCap →
      ((∃ v : Fin n → ℚ, (∀ i, 0 ≤ v i ∧ v i ≤ uCap * (1 - w i)) ∧ (∀ r, ∑ i, M r i * v i = tau r)) ↔
       (∃ u : Fin n → ℚ, (∀ i, 0 ≤ u i ∧ u i ≤ uCap) ∧ (∀ r, ∑ i, M r i * (1 - w i) * u i = tau r)))) ∧
    (∀ {m n : Nat} (R : Fin m → Fin n → ℚ) (tau : Fin m → ℚ) (dys : Fin n → ℚ)
       (G wMax : ℚ) (u : Fin m → ℚ) (gamma : ℚ) (beta : Fin n → ℚ),
      0 ≤ wMax →
      (∀ r, -1 ≤ u r ∧ u r ≤ 1) →
      0 ≤ gamma →
      (∀ i, 0 ≤ beta i) →
      (∀ i, (∑ r, u r * R r i) ≤ gamma * dys i + beta i) →
      ∀ w : Fin n → ℚ,
        (∀ i, 0 ≤ w i ∧ w i ≤ wMax) →
        (∑ i, dys i * w i) ≤ G →
        (∑ r, |tau r - ∑ i, R r i * w i|) ≥
          (∑ r, u r * tau r) - gamma * G - wMax * (∑ i, beta i)) :=
  by sorry

theorem hyoid_model_exact_anatomical_invariants_thm :
    forceCap10.sum = 47626 ∧
    forceCap10.sum + hyoidForceCap10 = 62330 ∧
    (∀ i : Fin 28, 0 < forceCap10.getD i.1 0) ∧
    (∃ B : Fin 28 → Fin 6 → ℚ, ∀ r c : Fin 6,
      (∑ i : Fin 28, ((M0.getD r.1 []).getD i.1 0 : ℚ) * B i c) = if r = c then 1 else 0) ∧
    ((M0.getD 2 []).getD 9 0 < 0 ∧
      (M0.getD 3 []).getD 9 0 = 0 ∧ (M0.getD 4 []).getD 9 0 = 0 ∧ (M0.getD 5 []).getD 9 0 = 0) ∧
    ((M0.getD 0 []).getD 3 0 = 0 ∧ (M0.getD 1 []).getD 3 0 = 0 ∧ (M0.getD 2 []).getD 3 0 = 0 ∧
      (M0.getD 3 []).getD 3 0 > 0 ∧ (M0.getD 4 []).getD 3 0 > 0) ∧
    extCapFlexP1.sum = 53898 ∧
    extCapFlexP2.sum = 42982 :=
  by sorry

theorem torticollis_and_anterocollis_farkas_identifiability_thm :
    (∀ a : Fin 28 → ℚ, FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a →
      a ⟨9, by decide⟩ ≥ (79 : ℚ) / 100 ∧
      a ⟨5, by decide⟩ ≥ (92 : ℚ) / 100 ∧
      (28 : ℚ) / 100 ≤ a ⟨26, by decide⟩ ∧ a ⟨26, by decide⟩ ≤ (40 : ℚ) / 100) ∧
    (∀ a : Fin 28 → ℚ, FeasibleAct anterocollisM anterocollisTau forceCap10 anterocollisECap a →
      a ⟨4, by decide⟩ ≥ (54 : ℚ) / 100 ∧
      a ⟨5, by decide⟩ ≥ (54 : ℚ) / 100 ∧
      (12 : ℚ) / 100 ≤ a ⟨10, by decide⟩ ∧ a ⟨10, by decide⟩ ≤ (20 : ℚ) / 100 ∧
      (12 : ℚ) / 100 ≤ a ⟨11, by decide⟩ ∧ a ⟨11, by decide⟩ ≤ (20 : ℚ) / 100) ∧
    (∃ aLo aHi : Fin 28 → ℚ,
      FeasibleUncon anterocollisM anterocollisTau aLo ∧
      FeasibleUncon anterocollisM anterocollisTau aHi ∧
      aHi ⟨11, by decide⟩ - aLo ⟨11, by decide⟩ ≥ (66 : ℚ) / 100) :=
  by sorry

theorem superficial_emg_identifiability_barrier_thm :
    ∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct mixedM mixedTau forceCap10 mixedECap a1 ∧
      FeasibleAct mixedM mixedTau forceCap10 mixedECap a2 ∧
      AgreeOn sup8Idx a1 a2 ∧
      (mixedWNorm.getD 18 0 : ℚ) * (a1 ⟨18, by decide⟩ - a2 ⟨18, by decide⟩) ≥ 2400 :=
  by sorry

theorem laterocollis_k2_minimax_emg_bracket_thm :
    (∀ a1 a2 : Fin 28 → ℚ,
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 →
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 →
      AgreeOn latOpt2Idx a1 a2 →
      ∀ j : Fin 28, (laterocollisWNorm.getD j.1 0 : ℚ) * (a1 j - a2 j) ≤ 2080) ∧
    (∀ S : Finset (Fin 28), (∀ i ∈ S, i.1 ∈ emgSafeIdx) → S.card ≤ 2 →
      ∃ j : Fin 28, ∃ a1 a2 : Fin 28 → ℚ,
        FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 ∧
        FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 ∧
        (∀ i ∈ S, a1 i = a2 i) ∧
        (laterocollisWNorm.getD j.1 0 : ℚ) * (a1 j - a2 j) ≥ 2060) ∧
    (∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 ∧
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 ∧
      AgreeOn latGreedy2Idx a1 a2 ∧
      (laterocollisWNorm.getD 10 0 : ℚ) * (a1 ⟨10, by decide⟩ - a2 ⟨10, by decide⟩) ≥ 2480) ∧
    (∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 ∧
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 ∧
      AgreeOn latClin4Idx a1 a2 ∧
      (laterocollisWNorm.getD 10 0 : ℚ) * (a1 ⟨10, by decide⟩ - a2 ⟨10, by decide⟩) ≥ 2330) :=
  by sorry

theorem torticollis_k3_beats_all8_superficial_emg_thm :
    (∀ a1 a2 : Fin 28 → ℚ,
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a1 →
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a2 →
      AgreeOn tortiOpt3Idx a1 a2 →
      ∀ j : Fin 28, (torticollisWNorm.getD j.1 0 : ℚ) * (a1 j - a2 j) ≤ 750) ∧
    (∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a1 ∧
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a2 ∧
      AgreeOn sup8Idx a1 a2 ∧
      (torticollisWNorm.getD 14 0 : ℚ) * (a1 ⟨14, by decide⟩ - a2 ⟨14, by decide⟩) ≥ 1420) :=
  by sorry

theorem certified_safe_bont_allocations_four_phenotypes_thm :
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual retrocollisR retrocollisTauExtra w ≤ 5700) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual anterocollisR anterocollisTauExtra w ≤ 5425) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual torticollisR torticollisTauExtra w ≤ 2020) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual mixedR mixedTauExtra w ≤ 4450) :=
  by sorry

theorem unsafe_bont_failure_witnesses_and_pareto_wall_thm :
    (∃ w : Fin 28 → ℚ,
      (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) ∧
      dotQ doseCost10 w ≤ 1500 ∧
      L1Residual retrocollisR retrocollisTauExtra w ≤ 4340 ∧
      100 * (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ) * (1 - w i)) < 53 * (extCapFlexP2.sum : ℚ)) ∧
    (∃ w : Fin 28 → ℚ,
      (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) ∧
      SparsityAtMost 4 w ∧
      dotQ doseCost10 w ≤ 1500 ∧
      L1Residual anterocollisR anterocollisTauExtra w ≤ 3550 ∧
      dotQ dysCost10 w ≥ 1970) ∧
    (∀ w : Fin 28 → ℚ,
      (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) →
      dotQ dysCost10 w ≤ 400 →
      L1Residual anterocollisR anterocollisTauExtra w ≥ 5422) :=
  by sorry

end DytBoNT
