module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Nordic32Cert
public import Papers.arxiv_2601_19775.Nordic32Forts
public import Papers.arxiv_2601_19775.Nordic32Cert5P1
public import Papers.arxiv_2601_19775.Nordic32Cert5P2
public import Papers.arxiv_2601_19775.Nordic32Cert5P3
public import Papers.arxiv_2601_19775.Nordic32Cert5P4
public import Papers.arxiv_2601_19775.Nordic32Cert5P5
public import Papers.arxiv_2601_19775.Nordic32Cert5P6
public import Papers.arxiv_2601_19775.Nordic32Cert5P7
public import Papers.arxiv_2601_19775.Nordic32Cert5P8
public import Papers.arxiv_2601_19775.Nordic32Cert5P9
public import Papers.arxiv_2601_19775.Nordic32Cert5P10
public import Papers.arxiv_2601_19775.Nordic32Cert5P11
public import Papers.arxiv_2601_19775.Nordic32Cert5P12
public import Papers.arxiv_2601_19775.Nordic32Cert5P13
public import Papers.arxiv_2601_19775.Nordic32Cert5P14
public import Papers.arxiv_2601_19775.Nordic32Cert5P15

/-!
# Nordic32 Maximum Observance Certificate for `k = 5`

Verifies `nordic32Graph.powerDomMaxObs 5 ≤ 41` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_19775

private def c_k5top0_0 : Cert :=
  .r1 [48, 32]
    [([48, 32], 72387449673744384), ([224, 10, 4, 5], 8589934592),
      ([10, 4, 5, 7, 0, 1], 562984313159680), ([32, 4], 18485539241984),
      ([224, 10, 4, 1], 1099511627776), ([48, 10], 211106232532992), ([48, 224], 10133099161583616),
      ([10, 4, 2, 5, 7, 1], 288230376151711744), ([32, 224], 576460752303423488)]

private lemma b_k5top0_0 : CoreObsBound 19 1 54043196618964992 948005361476960256 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_0) (by decide) (by decide)

private def c_k5top0_1 : Cert :=
  .r1 [583]
    [([583], 72070790324944896), ([37, 7], 8589934592), ([10, 4, 6, 7, 0, 1], 562984313159680),
      ([224, 10, 4, 1], 281543696187392), ([571], 576461027181330432), ([967], 53326313947136),
      ([569], 10344205394116608), ([10, 4, 2, 6, 7, 1], 288230376151711744)]

private lemma b_k5top0_1 : CoreObsBound 19 1 54044296113815552 948004261965332480 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_1) (by decide) (by decide)

private def c_k5top0_2 : Cert :=
  .b 36
    (.lp 1 6
      [(0, [80, 81]), (1, [83, 276]), (2, [67, 99]), (4, [64, 66, 73, 87]), (5, [74, 77, 104]),
        (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (32, [97]), (125, [65, 98]), (224, [68])])
    (.b 53
      (.r1 [942]
        [([942], 73337427720142848), ([125, 15], 8589934592), ([189, 7, 4], 562984313159680),
          ([125, 189], 274877906944), ([569], 18141941858304), ([1081], 288335929267978240),
          ([48, 125], 281474976710656), ([189, 224], 576460752303423488)])
      (.b 50
        (.r1 [957]
          [([957], 72070790324944896), ([125, 15], 8589934592), ([189, 7, 4], 562984313159680),
            ([125, 189], 274877906944), ([569], 18141941858304), ([1081], 288335929267978240),
            ([942], 140737488355328), ([48, 125], 281474976710656),
            ([189, 224], 576460752303423488)])
        (.lp 1 4
          [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (4, [64, 66, 73, 87]),
            (5, [74, 77, 104]), (6, [65, 72, 112]), (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]),
            (32, [97]), (189, [82])])))

private lemma b_k5top0_2 : CoreObsBound 19 2 54043196602187776 948004261965332480 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_2) (by decide) (by decide)

private lemma b_k5top0_3 : CoreObsBound 19 2 54043196602187776 948005361476960256 :=
  coreObsBound_branch (v := 40) (by decide) b_k5top0_1 b_k5top0_2

private lemma b_k5top0_4 : CoreObsBound 19 2 54043196602187776 948005361493737472 :=
  coreObsBound_branch (v := 24) (by decide) b_k5top0_0 b_k5top0_3

private def c_k5top0_5 : Cert :=
  .b 40
    (.b 53
      (.lp 1 11
        [(0, [80, 81]), (1, [275, 84]), (2, [67, 68, 99]), (4, [64, 66, 73, 151]),
          (6, [65, 72, 112]), (7, [71, 75, 90]), (53, [78, 79]), (93, [88, 94, 121]),
          (168, [82, 97, 98]), (229, [108, 109]), (589, [91, 102, 113])])
      (.b 50
        (.lp 1 11
          [(0, [80, 81]), (1, [275, 84]), (2, [67, 68, 99]), (4, [64, 66, 73, 151]),
            (6, [65, 72, 112]), (7, [71, 75, 90]), (53, [78, 79]), (93, [88, 94, 121]),
            (168, [82, 97, 98]), (229, [108, 109]), (589, [91, 102, 113])])
        (.lp 1 5
          [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (4, [64, 66, 73, 87]),
            (6, [65, 72, 112]), (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (53, [78, 79]),
            (76, [108, 109]), (93, [88, 94]), (504, [82])])))
    (.b 36
      (.b 33
        (.lp 1 5
          [(0, [80, 81]), (2, [67, 99]), (4, [64, 66, 73, 87]), (5, [74, 77, 104]),
            (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (53, [78, 79]), (91, [68, 94]),
            (125, [98])])
        (.lp 1 6
          [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (4, [64, 66, 73, 87]),
            (5, [74, 77, 104]), (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (53, [78, 79]),
            (91, [94]), (118, [82, 97, 103]), (214, [108]), (1030, [98, 116])]))
      (.lp 2 8
        [(0, [144, 145]), (1, [147, 276]), (2, [131, 132, 163]), (4, [128, 130, 137, 151]),
          (5, [138, 141, 168]), (6, [129, 136, 176]), (7, [135, 139, 154]),
          (10, [134, 153, 178, 179]), (53, [142, 143]), (74, [133, 165, 173]), (91, [94]),
          (118, [82]), (189, [82]), (233, [98])]))

private lemma b_k5top0_5 : CoreObsBound 19 3 54043195528445952 948005361493737472 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_5) (by decide) (by decide)

private lemma b_k5top0_6 : CoreObsBound 19 3 54043195528445952 948005362567479296 :=
  coreObsBound_branch (v := 30) (by decide) b_k5top0_4 b_k5top0_5

private def c_k5top0_7 : Cert :=
  .r1 [14, 183]
    [([14, 183], 72475960359780352), ([183, 201], 8589934592), ([325, 4], 562984313159680),
      ([201, 4], 68719476736), ([325, 201], 274877906944), ([14, 10], 140737488355328),
      ([14, 4], 10133099161583616), ([10, 4, 2, 3, 7, 1], 288230376151711744),
      ([201, 10], 576460752303423488)]

private lemma b_k5top0_7 : CoreObsBound 19 1 36029897621110784 948004261965332480 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_7) (by decide) (by decide)

private def c_k5top0_8 : Cert :=
  .b 50
    (.r1 [720]
      [([720], 72070798914879488), ([42, 433], 34359738368), ([574], 281818574094336),
        ([573], 288354071209836544), ([719], 9147936743096320), ([42, 4], 562949953421312),
        ([42, 2], 576460752303423488)])
    (.b 48
      (.r1 [574]
        [([574], 81342765723549696), ([183, 30], 8589934592), ([325, 4], 562984313159680),
          ([30, 1], 288230376151711744), ([201, 10], 576460752303423488)])
      (.b 53
        (.r1 [719]
          [([719], 72211536403234816), ([42, 433], 34359738368), ([574], 343597383680),
            ([573], 288354071209836544), ([42, 4], 562949953421312), ([42, 2], 576460752303423488)])
        (.lp 1 4
          [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]),
            (4, [64, 66, 73, 87]), (6, [65, 72, 112]), (7, [71, 75, 90]),
            (10, [69, 70, 89, 114, 115]), (42, [97]), (201, [82])])))

private lemma b_k5top0_8 : CoreObsBound 19 2 36029897604333568 948004261965332480 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_8) (by decide) (by decide)

private lemma b_k5top0_9 : CoreObsBound 19 2 36029897604333568 948004261982109696 :=
  coreObsBound_branch (v := 24) (by decide) b_k5top0_7 b_k5top0_8

private def c_k5top0_10 : Cert :=
  .b 33
    (.lp 3 15
      [(0, [208, 209]), (2, [195, 196]), (3, [213, 214, 220]), (4, [192, 194, 201, 215]),
        (5, [202, 205, 232]), (6, [193, 200, 240]), (7, [199, 203, 218]),
        (10, [197, 198, 217, 242, 243]), (125, [98]), (224, [227]), (268, [98]), (786, [216, 91]),
        (1105, [91])])
    (.b 36
      (.lp 1 5
        [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]), (4, [64, 66, 73, 87]),
          (5, [74, 77, 104]), (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (328, [82, 97]),
          (955, [91]), (1083, [65])])
      (.lp 1 5
        [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]), (4, [64, 66, 73, 87]),
          (5, [74, 77, 104]), (6, [65, 72, 112]), (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]),
          (42, [98]), (268, [118]), (301, [101, 108]), (328, [82, 97])]))

private lemma b_k5top0_10 : CoreObsBound 19 3 36028798092705792 948004261982109696 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_10) (by decide) (by decide)

private lemma b_k5top0_11 : CoreObsBound 19 3 36028798092705792 948005361493737472 :=
  coreObsBound_branch (v := 40) (by decide) b_k5top0_9 b_k5top0_10

private def c_k5top0_12 : Cert :=
  .b 33
    (.b 49
      (.r1 [801]
        [([740], 16777216), ([801], 576755732804796416), ([220, 10], 123695058124800),
          ([10, 4, 3, 7, 0, 53], 1099511627776), ([108], 10273836649938944),
          ([10, 4, 3, 5, 7, 0], 72057594037927936), ([10, 4, 3, 5, 7, 53], 288230376151711744)])
      (.b 35
        (.r1 [801]
          [([740], 16777216), ([801], 576755698445058048), ([220, 10], 123695058124800),
            ([10, 4, 3, 7, 0, 53], 1099511627776), ([108], 10273836649938944),
            ([10, 4, 3, 5, 7, 0], 72057594037927936), ([10, 4, 3, 5, 7, 53], 288230376151711744)])
        (.lp 1 5
          [(0, [80, 81]), (2, [67, 68, 99]), (3, [85, 86, 92]), (4, [64, 66, 73, 87]),
            (5, [74, 77, 104]), (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (53, [78, 79]),
            (91, [94, 121]), (796, [91]), (1089, [65])])))
    (.b 40
      (.lp 1 5
        [(0, [80, 81]), (2, [67, 68, 99]), (4, [64, 66, 73, 87]), (10, [69, 70, 89, 114, 115]),
          (54, [71, 75, 78, 79, 82, 83, 84, 85, 86, 90, 92, 97]), (91, [94, 121]), (511, [65])])
      (.lp 1 4
        [(0, [80, 81]), (2, [67, 68, 99]), (4, [64, 66, 73, 87]), (5, [74, 77, 104]),
          (10, [69, 70, 89, 114]), (54, [71, 75, 78, 79, 82, 83, 84, 85, 86, 90, 92, 97]),
          (118, [108, 109]), (750, [103])]))

private lemma b_k5top0_12 : CoreObsBound 19 3 36028865738440704 948005292774260736 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_12) (by decide) (by decide)

private def c_k5top0_13 : Cert :=
  .b 40
    (.b 24
      (.lp 1 5
        [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]), (4, [64, 66, 73, 87]),
          (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (53, [78, 79]), (54, [82, 97]),
          (91, [94, 121]), (92, [72])])
      (.b 48
        (.lp 1 5
          [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]),
            (4, [64, 66, 73, 87]), (7, [71, 75, 90]), (10, [69, 70, 89, 114, 115]), (53, [78, 79]),
            (54, [82, 97]), (91, [94, 121]), (92, [72])])
        (.lp 1 5
          [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]),
            (4, [64, 66, 73, 87]), (6, [65, 72, 112]), (7, [71, 75, 90]),
            (10, [69, 70, 89, 114, 115]), (53, [78, 79]), (54, [82, 97]), (58, [74]),
            (93, [88, 94, 121]), (229, [98, 120])])))
    (.lp 1 4
      [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]), (4, [64, 66, 73, 87]),
        (5, [74, 77, 104]), (6, [65, 72, 112]), (7, [71, 75, 90]), (10, [70, 89, 114, 115]),
        (53, [78, 79]), (54, [82]), (74, [69, 101, 109]), (233, [98]), (328, [97])])

private lemma b_k5top0_13 : CoreObsBound 19 4 36028797018963968 948005292774260736 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top0_13) (by decide) (by decide)

private lemma b_k5top0_14 : CoreObsBound 19 4 36028797018963968 948005361493737472 :=
  coreObsBound_branch (v := 36) (by decide) b_k5top0_12 b_k5top0_13

private lemma b_k5top0_15 : CoreObsBound 19 4 36028797018963968 948005362567479296 :=
  coreObsBound_branch (v := 30) (by decide) b_k5top0_11 b_k5top0_14

private lemma b_k5top0_16 : CoreObsBound 19 4 36028797018963968 966019761076961280 :=
  coreObsBound_branch (v := 54) (by decide) b_k5top0_6 b_k5top0_15

private def c_k5top1_0 : Cert :=
  .b 40
    (.lp 3 15
      [(0, [208, 209]), (1, [211, 404]), (2, [195, 196, 227]), (3, [213, 214, 220]),
        (6, [193, 200, 240]), (8, [204, 210, 223]), (9, [682, 235]),
        (10, [197, 198, 217, 242, 243]), (53, [206, 207]), (55, [121]), (91, [222]), (234, [98]),
        (448, [121]), (489, [121, 250])])
    (.b 29
      (.lp 3 15
        [(0, [208, 209]), (1, [403, 212]), (2, [195, 196, 227]), (3, [213, 214, 220]),
          (6, [193, 200, 240]), (8, [204, 210, 223]), (9, [234, 235]),
          (10, [197, 198, 217, 242, 243]), (53, [206, 207]), (55, [97]), (91, [222]), (234, [66]),
          (448, [97]), (489, [192, 66])])
      (.lp 12 63
        [(0, [784, 785]), (1, [787, 788]), (2, [771, 772, 803]), (3, [789, 790, 796]),
          (5, [778, 781, 808]), (6, [769, 776, 816]), (8, [780, 786, 799]), (9, [810, 1643]),
          (10, [773, 774, 793, 818, 819]), (11, [800, 826]), (53, [782, 783]), (71, [295, 812]),
          (74, [101]), (91, [286]), (229, [704, 258]), (234, [546]), (752, [64]), (783, [66]),
          (785, [66])]))

private lemma b_k5top1_0 : CoreObsBound 19 3 576460752437641216 396314408852127744 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top1_0) (by decide) (by decide)

private def c_k5top1_1 : Cert :=
  .b 33
    (.lp 4 23
      [(0, [272, 273]), (3, [277, 278, 284]), (5, [266, 269, 296]), (6, [257, 264, 304]),
        (7, [263, 267, 282]), (8, [268, 274, 287]), (9, [618, 299]),
        (10, [261, 262, 281, 306, 307]), (53, [270, 271]), (74, [101]), (93, [194, 216]),
        (216, [300]), (336, [162]), (783, [120]), (784, [88]), (785, [122])])
    (.b 26
      (.lp 2 12
        [(0, [144, 145]), (1, [147, 148]), (3, [149, 150, 156]), (5, [138, 141, 168]),
          (6, [129, 136, 176]), (8, [140, 146, 159]), (9, [298, 171]),
          (10, [133, 134, 153, 178, 179]), (11, [160]), (53, [142, 143]), (71, [167, 108]),
          (180, [66, 94]), (189, [64]), (256, [66, 152])])
      (.b 54
        (.lp 2 10
          [(0, [144, 145]), (1, [147, 148]), (5, [138, 141, 168]), (6, [129, 136, 176]),
            (7, [135, 139, 154]), (8, [140, 146, 159]), (9, [170, 427]),
            (10, [133, 134, 153, 178, 179]), (11, [96]), (53, [142, 143]), (56, [101]),
            (93, [130, 88]), (130, [96, 119])])
        (.lp 2 8
          [(0, [144, 145]), (1, [147, 148]), (3, [149, 150, 156]), (5, [138, 141, 168]),
            (6, [129, 136, 176]), (7, [135, 139, 154]), (8, [140, 146, 159]), (9, [298, 171]),
            (10, [133, 134, 153, 178]), (11, [96]), (42, [128]), (53, [142, 143]), (54, [161]),
            (310, [94]), (339, [94])])))

private lemma b_k5top1_1 : CoreObsBound 19 3 577023702256844800 395751458898706432 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top1_1) (by decide) (by decide)

private def c_k5top1_2 : Cert :=
  .b 26
    (.b 40
      (.lp 3 15
        [(0, [208, 209]), (1, [211, 404]), (2, [195, 196, 227]), (3, [213, 214, 220]),
          (6, [193, 200, 240]), (8, [204, 210, 223]), (9, [682, 235]),
          (10, [197, 198, 217, 242, 243]), (53, [206, 207]), (55, [121]), (91, [222]), (234, [98]),
          (448, [121]), (489, [121, 250])])
      (.b 29
        (.lp 3 15
          [(0, [208, 209]), (1, [403, 212]), (2, [195, 196, 227]), (3, [213, 214, 220]),
            (6, [193, 200, 240]), (8, [204, 210, 223]), (9, [234, 235]),
            (10, [197, 198, 217, 242, 243]), (53, [206, 207]), (55, [97]), (91, [222]), (234, [66]),
            (448, [97]), (489, [192, 66])])
        (.lp 12 63
          [(0, [784, 785]), (1, [787, 788]), (2, [771, 772, 803]), (3, [789, 790, 796]),
            (5, [778, 781, 808]), (6, [769, 776, 816]), (8, [780, 786, 799]), (9, [810, 1643]),
            (10, [773, 774, 793, 818, 819]), (11, [800, 826]), (53, [782, 783]), (71, [295, 812]),
            (74, [101]), (91, [286]), (229, [704, 258]), (234, [546]), (752, [64]), (783, [66]),
            (785, [66])])))
    (.b 30
      (.lp 3 13
        [(0, [208, 209]), (1, [211, 212]), (2, [195, 196, 163]), (3, [213, 214, 220]),
          (5, [202, 205, 232]), (6, [193, 200, 240]), (7, [199, 203, 218]), (8, [204, 210, 223]),
          (9, [426, 235]), (10, [197, 198, 217, 242, 115]), (11, [186]), (31, [155]),
          (42, [128, 66]), (224, [99]), (327, [64]), (703, [91])])
      (.b 31
        (.lp 2 10
          [(0, [144, 145]), (1, [147, 148]), (2, [131, 132, 163]), (3, [149, 150, 156]),
            (5, [138, 141, 168]), (6, [129, 136, 176]), (7, [135, 139, 154]), (9, [362, 171]),
            (10, [133, 134, 153, 178, 179]), (31, [91, 172]), (53, [142, 143]), (54, [146, 161]),
            (91, [94]), (93, [130, 152]), (118, [103])])
        (.b 35
          (.lp 2 10
            [(0, [144, 145]), (1, [147, 148]), (3, [149, 150, 156]), (5, [138, 141, 168]),
              (6, [129, 136, 176]), (7, [135, 139, 154]), (8, [140, 146, 159]), (9, [170, 171]),
              (10, [133, 134, 153, 178, 179]), (53, [142, 143]), (54, [97]), (62, [97, 167]),
              (93, [130, 152]), (216, [108]), (310, [158])])
          (.lp 1 4
            [(0, [80, 81]), (1, [83, 84]), (2, [67, 68, 99]), (3, [85, 86, 92]), (5, [74, 77, 104]),
              (6, [65, 72, 112]), (7, [71, 75, 90]), (8, [76, 82, 95]), (9, [106, 107]),
              (10, [69, 70, 89, 114]), (31, [91]), (53, [78, 79]), (54, [97]), (91, [94, 121]),
              (327, [98])]))))

private lemma b_k5top1_2 : CoreObsBound 19 4 576460752303423488 395751458898706432 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top1_2) (by decide) (by decide)

private lemma b_k5top1_3 : CoreObsBound 19 4 576460752303423488 396314408852127744 :=
  coreObsBound_branch (v := 49) (by decide) b_k5top1_1 b_k5top1_2

private lemma b_k5top1_4 : CoreObsBound 19 4 576460752303423488 396314408986345472 :=
  coreObsBound_branch (v := 27) (by decide) b_k5top1_0 b_k5top1_3

private def c_k5top1_5 : Cert :=
  .b 31
    (.lp 6 21
      [(0, [400, 401]), (1, [403, 404]), (2, [387, 388, 419]), (3, [405, 406, 412]),
        (4, [384, 386, 393, 407]), (5, [394, 397, 424]), (6, [385, 392, 432]), (7, [391, 395, 410]),
        (9, [426, 875]), (10, [389, 390, 409, 242]), (53, [398, 399]), (91, [222]), (92, [182]),
        (118, [146]), (212, [94]), (220, [94]), (238, [98])])
    (.lp 8 26
      [(0, [528, 529]), (1, [531, 532]), (2, [515, 516, 547]), (3, [533, 534, 540]),
        (4, [512, 514, 521, 535]), (5, [522, 525, 552]), (6, [513, 456, 560]), (7, [519, 523, 538]),
        (8, [524, 530, 543]), (9, [554, 555]), (10, [517, 518, 537, 178]), (11, [96]),
        (53, [526, 527]), (56, [72]), (92, [118]), (190, [226]), (227, [158]), (262, [94]),
        (1075, [155])])

private lemma b_k5top1_5 : CoreObsBound 19 5 0 396314408986345472 :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k5top1_5) (by decide) (by decide)

private lemma b_k5top1_6 : CoreObsBound 19 5 0 972775161289768960 :=
  coreObsBound_branch (v := 59) (by decide) b_k5top1_4 b_k5top1_5

private lemma b_k5_top_0 : CoreObsBound 19 3 68727865344 1008806247794737152 :=
  coreObsBound_branch (v := 41) (by decide) nordic32Cert5_p1_0 nordic32Cert5_p1_1

private lemma b_k5_top_1 : CoreObsBound 19 4 8388608 963770251521032192 :=
  coreObsBound_branch (v := 41) (by decide) nordic32Cert5_p3_0 nordic32Cert5_p3_1

private lemma b_k5_top_2 : CoreObsBound 19 4 8388608 972777450775773184 :=
  coreObsBound_branch (v := 53) (by decide) nordic32Cert5_p2_1 b_k5_top_1

private lemma b_k5_top_3 : CoreObsBound 19 4 8388608 1008806247794737152 :=
  coreObsBound_branch (v := 55) (by decide) nordic32Cert5_p2_0 b_k5_top_2

private lemma b_k5_top_4 : CoreObsBound 19 4 8388608 1008806316514213888 :=
  coreObsBound_branch (v := 36) (by decide) b_k5_top_0 b_k5_top_3

private lemma b_k5_top_5 : CoreObsBound 19 3 17448304640 1008806294770941952 :=
  coreObsBound_branch (v := 55) (by decide) nordic32Cert5_p3_3 nordic32Cert5_p4_0

private lemma b_k5_top_6 : CoreObsBound 19 4 268435456 1008804095747686400 :=
  coreObsBound_branch (v := 59) (by decide) nordic32Cert5_p4_2 nordic32Cert5_p5_0

private lemma b_k5_top_7 : CoreObsBound 19 4 268435456 1008806294770941952 :=
  coreObsBound_branch (v := 41) (by decide) nordic32Cert5_p4_1 b_k5_top_6

private lemma b_k5_top_8 : CoreObsBound 19 4 268435456 1008806311950811136 :=
  coreObsBound_branch (v := 34) (by decide) b_k5_top_5 b_k5_top_7

private lemma b_k5_top_9 : CoreObsBound 19 4 268435456 1008806316245778432 :=
  coreObsBound_branch (v := 32) (by decide) nordic32Cert5_p3_2 b_k5_top_8

private lemma b_k5_top_10 : CoreObsBound 19 3 2203318222848 432343360624132096 :=
  coreObsBound_branch (v := 52) (by decide) nordic32Cert5_p5_2 nordic32Cert5_p6_0

private lemma b_k5_top_11 : CoreObsBound 19 3 2203318222848 1008804112927555584 :=
  coreObsBound_branch (v := 59) (by decide) nordic32Cert5_p5_1 b_k5_top_10

private lemma b_k5_top_12 : CoreObsBound 19 4 4294967296 1008804112927555584 :=
  coreObsBound_branch (v := 29) (by decide) nordic32Cert5_p6_1 nordic32Cert5_p7_0

private lemma b_k5_top_13 : CoreObsBound 19 4 4294967296 1008806311950811136 :=
  coreObsBound_branch (v := 41) (by decide) b_k5_top_11 b_k5_top_12

private lemma b_k5_top_14 : CoreObsBound 19 4 137438953472 430093622394748928 :=
  coreObsBound_branch (v := 34) (by decide) nordic32Cert5_p8_1 nordic32Cert5_p9_0

private lemma b_k5_top_15 : CoreObsBound 19 4 137438953472 432345422208434176 :=
  coreObsBound_branch (v := 51) (by decide) nordic32Cert5_p8_0 b_k5_top_14

private lemma b_k5_top_16 : CoreObsBound 19 4 137438953472 1008806174511857664 :=
  coreObsBound_branch (v := 59) (by decide) nordic32Cert5_p7_1 b_k5_top_15

private lemma b_k5_top_17 : CoreObsBound 19 3 2216203124736 1008803958308732928 :=
  coreObsBound_branch (v := 29) (by decide) nordic32Cert5_p9_1 nordic32Cert5_p10_0

private lemma b_k5_top_18 : CoreObsBound 19 3 36028814198833152 972775161289768960 :=
  coreObsBound_branch (v := 30) (by decide) nordic32Cert5_p10_1 nordic32Cert5_p11_0

private lemma b_k5_top_19 : CoreObsBound 19 4 17179869184 1008803958308732928 :=
  coreObsBound_branch (v := 55) (by decide) b_k5_top_18 nordic32Cert5_p11_1

private lemma b_k5_top_20 : CoreObsBound 19 4 17179869184 1008806157331988480 :=
  coreObsBound_branch (v := 41) (by decide) b_k5_top_17 b_k5_top_19

private lemma b_k5_top_21 : CoreObsBound 19 4 2199023255552 396314408986345472 :=
  coreObsBound_branch (v := 31) (by decide) nordic32Cert5_p13_0 nordic32Cert5_p13_1

private lemma b_k5_top_22 : CoreObsBound 19 4 2199023255552 432343206005309440 :=
  coreObsBound_branch (v := 55) (by decide) nordic32Cert5_p12_1 b_k5_top_21

private lemma b_k5_top_23 : CoreObsBound 19 4 2199023255552 1008803958308732928 :=
  coreObsBound_branch (v := 59) (by decide) nordic32Cert5_p12_0 b_k5_top_22

private lemma b_k5_top_24 : CoreObsBound 19 4 36028797018963968 966019761144070144 :=
  coreObsBound_branch (v := 26) (by decide) nordic32Cert5_p15_2 b_k5top0_16

private lemma b_k5_top_25 : CoreObsBound 19 4 36028797018963968 966019761177624576 :=
  coreObsBound_branch (v := 25) (by decide) nordic32Cert5_p15_1 b_k5_top_24

private lemma b_k5_top_26 : CoreObsBound 19 4 36028797018963968 968271560991309824 :=
  coreObsBound_branch (v := 51) (by decide) nordic32Cert5_p15_0 b_k5_top_25

private lemma b_k5_top_27 : CoreObsBound 19 4 36028797018963968 968271561528180736 :=
  coreObsBound_branch (v := 29) (by decide) nordic32Cert5_p14_2 b_k5_top_26

private lemma b_k5_top_28 : CoreObsBound 19 4 36028797018963968 968271561662398464 :=
  coreObsBound_branch (v := 27) (by decide) nordic32Cert5_p14_1 b_k5_top_27

private lemma b_k5_top_29 : CoreObsBound 19 4 36028797018963968 972775161289768960 :=
  coreObsBound_branch (v := 52) (by decide) nordic32Cert5_p14_0 b_k5_top_28

private lemma b_k5_top_30 : CoreObsBound 19 5 0 1008803958308732928 :=
  coreObsBound_branch (v := 55) (by decide) b_k5_top_29 b_k5top1_6

private lemma b_k5_top_31 : CoreObsBound 19 5 0 1008806157331988480 :=
  coreObsBound_branch (v := 41) (by decide) b_k5_top_23 b_k5_top_30

private lemma b_k5_top_32 : CoreObsBound 19 5 0 1008806174511857664 :=
  coreObsBound_branch (v := 34) (by decide) b_k5_top_20 b_k5_top_31

private lemma b_k5_top_33 : CoreObsBound 19 5 0 1008806311950811136 :=
  coreObsBound_branch (v := 37) (by decide) b_k5_top_16 b_k5_top_32

private lemma b_k5_top_34 : CoreObsBound 19 5 0 1008806316245778432 :=
  coreObsBound_branch (v := 32) (by decide) b_k5_top_13 b_k5_top_33

private lemma b_k5_top_35 : CoreObsBound 19 5 0 1008806316514213888 :=
  coreObsBound_branch (v := 28) (by decide) b_k5_top_9 b_k5_top_34

private lemma b_k5_top_36 : CoreObsBound 19 5 0 1008806316522602496 :=
  coreObsBound_branch (v := 23) (by decide) b_k5_top_4 b_k5_top_35

/-- Upper bound `nordic32Graph.powerDomMaxObs 5 ≤ 41`. -/
theorem nordic32_powerDomMaxObs_five_le :
    nordic32Graph.powerDomMaxObs 5 ≤ 41 :=
  maxObs_le_of_coreObsBound (by decide) b_k5_top_36

end Papers.arxiv_2601_19775
