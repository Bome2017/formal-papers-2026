module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19872.CoveringCode684Table

/-!
# Covering Verification Branches 2 and 3 for $K_6(8, 4) \le 166$

Kernel-verified prefix-branching witness trees proving that every word `y : Fin 8 → Fin 6` with
first coordinate `2` or `3` lies within Hamming distance `4` of `code684`.

## Main declarations
- `code684_covers_of_head_eq_two`, `code684_covers_of_head_eq_three`: covering
  witnesses for first coordinates `2` and `3`.

## Source correspondence
- `main.tex` (`\label{app:code}`),
  `appendix_code.tex`.
-/

public section

namespace Papers.arxiv_2608_19872

private def covBranch2 : CovTree684 :=
  .node (.node (.node (.node (.leaf 0x20b7dafaf5443f) (.leaf 0x20a871fb9c601b) (.cov 86) (.leaf
  0x187250bd000843c147e0c) (.cov 20) (.cov 44)) (.cov 86) (.node (.cov 116) (.cov 8) (.cov 86)
  (.leaf 0xb7a6089da82d7de61b) (.leaf 0x765a0af281de2c5fafc166a1b) (.leaf 0x10f5f28d403612))
  (.node (.leaf 0x27821301adce49e654) (.leaf 0x579d656bcb21cc9894c15e61b) (.cov 86) (.cov 80)
  (.leaf 0xd728a6428105379b79683f) (.leaf 0xdc178e97179c15aa87)) (.node (.cov 133) (.leaf
  0x142942023f92829d4ae1b) (.cov 86) (.cov 38) (.leaf 0x232480e73d8ea3f) (.leaf
  0x3c8ad0570b550e75)) (.node (.leaf 0xd6f99288d7e0a09) (.leaf 0x654ef7788e920a09) (.cov 2)
  (.leaf 0x260772f82bccea09) (.leaf 0x2e74660829e07e09) (.leaf 0x322d582ae90e09))) (.node (.node
  (.cov 62) (.leaf 0x3d461955ea1cae0c) (.leaf 0x3431105db2f50e0c) (.cov 3) (.leaf
  0x1ec87c4af47e0c) (.cov 44)) (.node (.leaf 0x56912861a85ea42c6b9f62d7c2b416bebd) (.leaf
  0x178741686cac152657) (.cov 86) (.leaf 0x1e4980b0420e56a55120a0c) (.leaf
  0x544c24d1f48b288682d362ef6) (.leaf 0xe028699247491b550e42)) (.node (.cov 116) (.leaf
  0x490bdea1dcad7cae1b) (.cov 140) (.leaf 0x671b85c203d692113ae9e100c) (.leaf
  0xc4219bb07f1e9ebef6) (.leaf 0x3808887d3d7ca212)) (.node (.leaf 0x6b9aa51b9afd4d7a1e) (.leaf
  0x20995bd4a4ae1e) (.cov 9) (.leaf 0x20e1fdc525ba750f265e60c) (.leaf 0x8e058f9ed285a3784e1e)
  (.leaf 0x1d0acf26a09b295243dc6701e)) (.node (.leaf 0x17b5f9dbd8ea57) (.cov 28) (.leaf
  0xca4eb05a73abd8ae1e) (.cov 38) (.cov 81) (.leaf 0x328e17b21cea57)) (.node (.leaf
  0x1ae1d431125c565457d7a2d) (.cov 134) (.leaf 0x2c82e8d1182e9c3c09) (.leaf
  0x3c8ed4e5667e56d00c) (.leaf 0xf753ebd0c2342655ec60) (.leaf 0xc6c116a5f3d1d1ea5605ec32a87)))
  (.node (.cov 44) (.node (.leaf 0x380bc448b27717afc150e45) (.leaf 0x52728c08bc155687) (.cov 86)
  (.leaf 0x41a94482c5d0e75) (.cov 92) (.cov 44)) (.node (.cov 22) (.leaf
  0x1043a1a190500897d2d2522a1d561b) (.cov 49) (.leaf 0x208756da590e45) (.leaf
  0xceb764a11302590e45) (.cov 44)) (.node (.leaf 0xf24adc1302cafced0e45) (.leaf
  0x1e8b559c29307494b255687) (.leaf 0x6b8845b528f82a1d2c1e) (.leaf
  0x9d429542b824a040954cea90e75) (.leaf 0x2aa510b6f2d10e60) (.cov 44)) (.node (.cov 104) (.leaf
  0x3d45f569da1cea57) (.leaf 0x1ea569da590e75) (.cov 38) (.leaf 0x12a759dbd90e60) (.cov 44))
  (.node (.leaf 0x2bf3b3021c8a2d) (.leaf 0x13ad18bc590455e550e60) (.leaf 0x20a963021cb409)
  (.leaf 0x11067aa8113ae08ed2a2c979d50e60) (.cov 31) (.cov 44))) (.node (.node (.cov 126) (.leaf
  0x10eab37df4c630) (.leaf 0x21c5e08db5f60a63) (.leaf 0xaa4452458634ca1c960c) (.leaf
  0x154078b2cf9c2f6f5f4c63f) (.cov 32)) (.node (.leaf 0x1b859111f617bea2abe2d) (.leaf
  0x14344bb292624c1590d5b238465305) (.cov 86) (.leaf 0x1166a2a7ad05cda668875) (.leaf
  0x5251305e75362ede) (.leaf 0x22cd5ae4150e12)) (.node (.cov 116) (.leaf 0x6e2807209d7afca43612)
  (.leaf 0x5183ba782b0d2c12) (.leaf 0x39ac2b6d260e2c4cd7cea12) (.leaf 0x3afce6f5babe12) (.cov
  5)) (.node (.leaf 0x410897d6f57d322d) (.cov 98) (.leaf 0x8818811054cca5bc1e) (.cov 50) (.cov
  73) (.leaf 0x5c566de4cca50e12)) (.node (.leaf 0x3257dafcecea2d) (.leaf 0xd045eadde74a4ea57)
  (.leaf 0xc8a54d5466ecae503882b339c75) (.cov 38) (.cov 153) (.leaf 0x3af0e70a1cea12)) (.node
  (.cov 14) (.leaf 0x1882247e69593086caca67c2d) (.leaf 0x1d0c42d88d1e0a09) (.leaf
  0xb608940ec46cf97a64ea2d) (.leaf 0x106dee71805a24) (.leaf 0x3ae63d821c5a12))) (.node (.node
  (.cov 116) (.cov 15) (.cov 145) (.leaf 0x19f4a186d90e0c) (.leaf
  0x327047ae2292b3be17c29b6afa1c7e30) (.cov 44)) (.node (.cov 116) (.leaf 0xcb5fa5415da30) (.cov
  86) (.cov 109) (.leaf 0x3b0cb4aafc5e0a4e) (.leaf 0x1d0aa500885394ec82b85aa87)) (.cov 116)
  (.node (.cov 116) (.leaf 0x4c2310c74dab743504389583a02b8ca6be30) (.leaf 0x36d05b8d7ce41e)
  (.leaf 0x67b1d60f34cd298c75) (.leaf 0x7917c7c1db8d7dbcb4) (.cov 122)) (.node (.cov 116) (.leaf
  0xf5aaa6d0c38709d4ae30) (.leaf 0x20ae1afed8ea39) (.cov 38) (.leaf 0xe757c705670bd93875) (.cov
  74)) (.node (.cov 116) (.leaf 0x1a8817f6056afe559e30) (.leaf 0x6c25d05afed99e09) (.cov 68)
  (.leaf 0x640865220b3d857d9e60) (.cov 143))) (.node (.node (.leaf 0x6476b5fdce850e75) (.leaf
  0x3406e1584e099455a1cea30) (.leaf 0x30eb34a859a208f66d90e75) (.cov 38) (.leaf
  0x16eb443b48ea3f) (.cov 44)) (.node (.leaf 0x60865b982d10ea18) (.leaf
  0x7638a0268029586417a6c168875) (.cov 86) (.cov 38) (.cov 110) (.leaf 0x5e4475ea415aa51))
  (.node (.cov 116) (.leaf 0x941100b8328d7cd21b) (.cov 128) (.cov 38) (.leaf
  0xaf2260edbd6a6add6851) (.cov 26)) (.node (.cov 146) (.leaf 0x3210d625a6e65275) (.leaf
  0x287b9c1ad1201e) (.cov 38) (.cov 59) (.leaf 0x46c37143e3d6851)) (.cov 38) (.node (.leaf
  0x9d279fd5f97b90ea2d) (.leaf 0xbb4414c8b4327a082f041a0ac3b02cbf2a75) (.leaf
  0x4bf4d4682e0cea09) (.cov 38) (.leaf 0xb0ef4d97add6860) (.leaf 0x32808c73516db097a1d3e51))))
  (.node (.node (.node (.leaf 0xa62e459325ea88c63f) (.leaf 0x6f1423f73aacc61b) (.leaf
  0x299455c8b930778298c7e09) (.leaf 0x12810f34cc50c63f) (.cov 20) (.cov 32)) (.node (.leaf
  0x1307d261182e08c8c58ee32a6c151436) (.leaf 0x560f88fbccae029a1b) (.cov 86) (.leaf
  0x915cd24c408a6c15e699) (.cov 110) (.leaf 0x45810ba70b554a63)) (.node (.leaf
  0x41059bcafb626a1b) (.cov 8) (.leaf 0x41fb21bd3cd60a09) (.leaf 0x8227da843cd321b) (.cov 102)
  (.leaf 0x282a0ba28cd4c61b)) (.node (.leaf 0x1ac11b979a64a803) (.leaf 0x10424022f39594bcd321b)
  (.leaf 0xc46c82bcd3209) (.cov 50) (.leaf 0x1b88518a64084cd34f03f) (.leaf 0x6394a0879b853263))
  (.node (.leaf 0x2850053100b268089de49c2a5) (.leaf 0x26346e6c8dfe69bccab854a1b) (.leaf
  0x310fa69a6b2b854a09) (.leaf 0xb8a54ca04ea21) (.leaf 0x11f29ab84f03f) (.cov 54)) (.node (.leaf
  0xb4a24e6029a262983e16ae8f009) (.cov 134) (.cov 2) (.leaf 0x1e6cf5d264f009) (.cov 39) (.cov
  61))) (.node (.node (.cov 62) (.cov 134) (.leaf 0x6a278f811bfd3c517a63) (.cov 91) (.leaf
  0x29b898a2f4c63f) (.cov 32)) (.node (.leaf 0x6698a0f4dcab617a8a) (.cov 134) (.leaf
  0x1073ce564492a6c15d433) (.leaf 0x4195b5c521099) (.cov 110) (.leaf 0x29ae1ca98e4642)) (.node
  (.cov 71) (.cov 134) (.cov 140) (.cov 87) (.leaf 0xc5e3cacd610d8) (.leaf 0x269a784384c651))
  (.node (.leaf 0x2277253dfd4d3203) (.cov 134) (.cov 148) (.cov 50) (.leaf 0x5e615bfa6e553227)
  (.leaf 0x24538dfb853263)) (.node (.leaf 0x33459b8a915abc20cacedb0bd) (.cov 134) (.leaf
  0xe4c3debbfd3f832ae1) (.leaf 0x149954c9d4ba21) (.leaf 0x7dcea6e55ece1) (.cov 74)) (.cov 134))
  (.node (.node (.leaf 0x260593b43af55663) (.cov 56) (.leaf 0x116683806408cc2ad0e5a) (.leaf
  0xc687b5c513221) (.leaf 0x1327a3450ebc8bd34c63f) (.cov 32)) (.node (.leaf
  0xbf1603bd13bb5c5d147e) (.leaf 0x20917cae0180ab) (.leaf 0x3aff6b8bd34b433) (.cov 120) (.cov
  92) (.leaf 0x194448aee14d8ba1dc263)) (.node (.leaf 0x3c7d15f9dc99b045) (.leaf
  0x1dc310829847644953068de655561b) (.leaf 0x5bd841c2841f2e44d3e0d2c5a) (.leaf
  0xca44cb295845ad3221) (.leaf 0xaa254c52543428ee590d5366b17) (.leaf 0xd3459b4f943b84c651))
  (.node (.leaf 0x1288916579e447dcced3203) (.leaf 0x52964aad3248) (.leaf
  0x220d652012ab04e0106fd325a) (.cov 50) (.leaf 0x79374ee02a6c5e1699) (.leaf 0x2e2f943b853263))
  (.node (.cov 104) (.leaf 0x291315655e55c221) (.leaf 0x58256aa14a91309519384b421) (.cov 10)
  (.leaf 0x39d3b8bd35c221) (.cov 74)) (.node (.leaf 0x110bf3b2d7a5f22d) (.cov 134) (.cov 29)
  (.leaf 0x19f6b7ca64b421) (.leaf 0x9a021074d7c9e0c05a) (.cov 82))) (.node (.cov 32) (.node
  (.cov 45) (.leaf 0x2086394a651448) (.leaf 0x41a51054ca28c633) (.cov 50) (.cov 110) (.cov 32))
  (.node (.leaf 0x68088d845264c62d) (.leaf 0xb1124894a64c61b) (.leaf 0x32e0fa761e0d3263) (.cov
  50) (.leaf 0x83941c11a9adb93263) (.cov 32)) (.cov 50) (.node (.leaf 0x11ee68a70a64c62d) (.leaf
  0x448b0412931b853248) (.leaf 0xd60e0642c70b313263) (.cov 50) (.cov 153) (.cov 32)) (.node
  (.cov 14) (.cov 134) (.leaf 0x32f0463a3a64b409) (.cov 50) (.leaf 0x1c195e72645a24) (.cov 32)))
  (.node (.node (.leaf 0x196f8bd70e84c603) (.leaf 0x86278f804e1caaacc630) (.leaf
  0x38190bc11c8db505c263) (.leaf 0x72a931467b853263) (.leaf 0xf450053404da6b84c63f) (.cov 32))
  (.node (.leaf 0x26c59d9803357d1403) (.cov 127) (.leaf 0x12138da8cb05a6e01c233) (.leaf
  0x19700c5a53859e99) (.cov 110) (.cov 74)) (.node (.cov 116) (.leaf 0x2bf9570e011a1b) (.leaf
  0xb841cb24c67260e208d3e0ebee1) (.leaf 0x82935f70b3d6299) (.leaf 0x8b135181a0167b296da6d7e6ae1)
  (.cov 74)) (.node (.cov 0) (.leaf 0x2c58094a649003) (.leaf 0x5c6bdbf70a64e403) (.cov 50)
  (.leaf 0x4c71791888f71a6b853203) (.cov 74)) (.cov 74) (.node (.leaf 0x5319ee1e5e55fe03) (.cov
  134) (.leaf 0x7f657049867b84b409) (.cov 68) (.leaf 0x19f95a6f2dc278) (.cov 74))) (.node (.node
  (.cov 138) (.leaf 0xbcd102cad355663) (.leaf 0x6fa8b0433b457983d0d34c633) (.leaf
  0x792187c4ad0c513263) (.cov 110) (.cov 32)) (.cov 110) (.node (.leaf
  0x1c64483e0e9abc6c6e6be51) (.leaf 0xc5bcb1534d21b) (.cov 128) (.leaf 0x1614d4c9d61051) (.cov
  110) (.cov 26)) (.node (.cov 146) (.cov 117) (.leaf 0x13362486e69a33) (.cov 50) (.cov 110)
  (.leaf 0x8f8fb1384c651)) (.node (.leaf 0x6e6c31fd0dd27675) (.leaf 0x280829b9590588ea06) (.leaf
  0x1be15ee2c8f0c1b84ea33) (.cov 38) (.cov 110) (.cov 74)) (.node (.leaf
  0x5851cbc191d004fecad35c82d) (.cov 134) (.leaf 0x4f0ee8d9519d34b409) (.leaf
  0x7bf949967e54ea3c) (.cov 110) (.leaf 0x4c19f1d955d27cc651)))) (.node (.node (.node (.cov 62)
  (.leaf 0xa125716c8051fb9d561b) (.leaf 0x3ca8183b2c147e09) (.leaf 0x209c55ef68963f) (.cov 20)
  (.cov 150)) (.node (.cov 17) (.leaf 0x416fef2d245c6c1b) (.cov 86) (.leaf
  0x182ae82286d482c5de636) (.cov 92) (.leaf 0x2a12382c5daa36)) (.node (.leaf
  0x8c043ca2c2c5ed7c6c1b) (.cov 8) (.cov 128) (.cov 157) (.leaf 0x14ddab74d62e1b) (.cov 111))
  (.node (.leaf 0x238d7b92a3cd7a36) (.leaf 0x232f498d23cd921b) (.leaf 0x60d1f6536415e609) (.cov
  80) (.leaf 0x1314c590a6358bbce163f) (.leaf 0x765a835e2dc670f3)) (.node (.leaf
  0x11cd29a9f04f2b2e497a36) (.leaf 0x176a78207056d25943606) (.cov 118) (.leaf
  0xd58202d3e2c20b2bcd0275) (.leaf 0x861d071f28bf3aca3f) (.leaf 0xd4148e30408a8595c2a5)) (.node
  (.leaf 0x1dc7cbd16e906c09) (.cov 139) (.cov 2) (.leaf 0x7129fdad23cd9e09) (.leaf
  0xb241106351f9e04809) (.leaf 0x671e949c5d25417409))) (.node (.cov 62) (.node (.cov 62) (.leaf
  0x1069995bd48d7a93) (.leaf 0x490d43b8382c5dd4bd) (.leaf 0x248c3131ade6864105c8e2ebd) (.cov 92)
  (.cov 96)) (.node (.cov 62) (.leaf 0xc1debb2055ee9d1a1b) (.cov 128) (.leaf 0x14fdad3e0e10bd)
  (.leaf 0x3b2a7c1dba2ebd) (.leaf 0x5798b0738a848d7a51)) (.node (.cov 62) (.cov 125) (.leaf
  0x9423ce383bd4e17a1e) (.leaf 0x15283b2251385ede9e699) (.leaf 0x3282379322501d5ece21627) (.cov
  103)) (.node (.cov 62) (.leaf 0x34795bd2f4ae06) (.leaf 0x1d00be0d3e0eca39) (.leaf
  0x69ac84a9bc1de49b2b708ea5d) (.leaf 0x43047ce7b45d7a9c) (.leaf 0x2f61a6291ce1c27b)) (.node
  (.cov 55) (.cov 134) (.leaf 0x338b2a85ee9f0609) (.leaf 0x1182e2d95b433d7aa8) (.leaf
  0x19d958baa10824) (.leaf 0x1cf472354656707b))) (.node (.node (.cov 62) (.cov 56) (.cov 135)
  (.leaf 0x19dd1e12ad0e4b) (.cov 92) (.cov 44)) (.cov 92) (.node (.leaf 0x5b74d3b5ee0e4c45)
  (.leaf 0x2ff82ab8bb251a1b) (.cov 128) (.leaf 0x862570ba16dc1c5fb4db) (.cov 92) (.leaf
  0x4952a11b698aa0bcc1a1e2e51)) (.node (.leaf 0x94218faf285c5d92bd) (.cov 66) (.leaf
  0x1e598c1c5e16c9) (.leaf 0x26f1785bcd9299) (.cov 88) (.leaf 0x1388d992517164c5e1687)) (.node
  (.cov 104) (.leaf 0x22ec9e15595606) (.leaf 0x10d98c1d962e39) (.cov 149) (.cov 92) (.leaf
  0x554711743f09c22a)) (.node (.leaf 0x3ecedc8235445d7a2d) (.leaf 0xce1a1665f48bfcac5d92ab)
  (.leaf 0x10d17cc60cb409) (.leaf 0x10c3b2574329826470a2ecf) (.cov 92) (.leaf
  0xb3c15cb20f42c7ce322e87))) (.node (.node (.cov 62) (.leaf 0x17a6f7e2acc64b) (.leaf
  0x5b45998c1bf0c64b) (.cov 24) (.leaf 0x8b9e85863e73f09624) (.cov 32)) (.node (.leaf
  0x334238baf46c2d) (.leaf 0x2c7228037124733388c2005162f208625fa248f7f1a86a5317) (.leaf
  0xa33086b6d5e18930388bc1706ae) (.leaf 0x424594c310d512238be6d324b) (.cov 92) (.leaf
  0x13716411a8bcae48e2e63)) (.node (.leaf 0x6e06b6e7e57d7a2d) (.leaf 0x1d9b73093062c1ca51a1b)
  (.cov 128) (.leaf 0x1d85dab760d324b) (.cov 121) (.leaf 0x3ae63b7540a212)) (.node (.leaf
  0x3cb9bb994af5322d) (.cov 98) (.leaf 0xe68b04bb86411e08620460e5299) (.cov 50) (.leaf
  0x950be73793224) (.leaf 0x9d23af2e3229c4a53263)) (.node (.leaf 0x43447ce7e4ed7a2d) (.leaf
  0x2f2eb5e2b1364711cf458fbe09d2c8560d73a5206) (.leaf 0x15b83e75959839) (.leaf
  0x32d165cb220385823af39324b) (.cov 153) (.leaf 0x55adcddf67ae7439c263)) (.node (.cov 14)
  (.leaf 0x25afb5f735909894cf85a24) (.leaf 0x1044c0d14f8316d1c4809) (.leaf 0x650c4cf25a645a24)
  (.cov 11) (.leaf 0x45a7a50d7bedc6e04c18c5a24))) (.node (.node (.cov 62) (.leaf
  0xdc3e1c501d814643990c6255af51a30) (.leaf 0x22cbde460e8239) (.leaf
  0x226a60ff662c0be0ed5549b1f2f59e4b) (.leaf 0x33ae51c5b698ce8ba717a3f) (.leaf
  0x11887709ecc615)) (.node (.cov 33) (.leaf 0x9b1776e011a66) (.leaf 0x268d53740c1c5e0a39)
  (.leaf 0x5fe9835a545d9e66) (.cov 92) (.leaf 0x182af26cc52370dc62e66)) (.node (.cov 116) (.cov
  46) (.cov 128) (.leaf 0x29e74ceaf2be98c1b3d628d) (.leaf 0x1cd796e8be79388d) (.leaf
  0xafaf07183a83851a51)) (.node (.leaf 0x2f46bb9335c6be03) (.leaf 0x2c298399948f7a94dc5928d)
  (.leaf 0x3b9907347c119c1db89cb0639) (.leaf 0xc8251c5789bb8b3d8c99) (.leaf
  0xf2015b69865b8c5e169c) (.cov 122)) (.node (.leaf 0x459c6bdafb853839) (.leaf
  0x4b994ac744e2347206) (.cov 18) (.leaf 0x2618ae167a70ea39) (.cov 51) (.cov 74)) (.node (.leaf
  0x3ed36a87257d7a2d) (.leaf 0x821ede6e0650d5d9fca7d233f2a8d) (.leaf 0x2ea82e3d91fce01ce0d9e09)
  (.cov 68) (.leaf 0x5e29d063867c5d3824) (.leaf 0x218fa7c3ae2c504674f289be5dc5c2cf))) (.node
  (.node (.cov 62) (.leaf 0x5a8afa6e6812f55606) (.cov 128) (.leaf 0x5394c6202f1227b85e9d7064b)
  (.leaf 0x2da2e62a6b497a3f) (.leaf 0x10fd4c1af4c651)) (.node (.leaf 0x59d4a6b90cc18) (.leaf
  0x6e3297f4905d78748bf530606) (.cov 128) (.leaf 0x339302f4dc1d122e75) (.cov 92) (.cov 155))
  (.cov 128) (.node (.cov 146) (.leaf 0x6a5274dcdeac406) (.cov 128) (.leaf 0x852980b834cee5e675)
  (.leaf 0x26edb8385d362eb4) (.leaf 0xc84f0161583b8f531e51)) (.node (.leaf 0xb3a6bddcdd0ea06)
  (.cov 1) (.cov 128) (.cov 38) (.leaf 0x71835ba70ea06) (.leaf 0x38ec9833af50a206)) (.node (.cov
  75) (.leaf 0x12e74281a077a4726570606) (.cov 128) (.leaf 0x33d3def97b90ea3c) (.leaf
  0x60ec6833b8ed362ca6c5dc824) (.leaf 0xb1858c583ea3913e51)))) (.node (.node (.node (.leaf
  0x156bd514ec7e09) (.cov 56) (.cov 2) (.leaf 0x5c076f3c339c7e09) (.cov 20) (.leaf
  0x1cf711f98c2a09)) (.node (.leaf 0xe68fb4cf2829f86c09) (.leaf 0x45b4ced55c158009) (.cov 2)
  (.leaf 0x19a0b1f7b23bc3415e609) (.leaf 0x29bf2274147e09) (.leaf 0x3986a1479290c43eb8b560a09))
  (.node (.leaf 0xd1a70dd7e7609) (.cov 8) (.cov 2) (.leaf 0x761bed619e609) (.leaf
  0x37358d7387e09) (.leaf 0xf8c97b3a7b886ea009)) (.node (.leaf 0x239869dbcca809) (.leaf
  0x2e2e70de19e609) (.cov 2) (.cov 80) (.leaf 0x1e7f2b8f387e09) (.cov 122)) (.node (.cov 104)
  (.leaf 0x615cfce5586e7609) (.cov 2) (.leaf 0x77869dbccea09) (.cov 153) (.leaf
  0x2e30ef93854a09)) (.cov 2)) (.node (.node (.cov 62) (.cov 56) (.cov 140) (.leaf
  0x2d11455e9d7a0c) (.leaf 0x7369c17cec4af47e27) (.leaf 0x13cab439ecc615)) (.node (.leaf
  0x488113bd3d4d7a7e) (.leaf 0x209a7cab015693) (.cov 140) (.leaf
  0x220774c7633ae15289c889a41058234f68) (.leaf 0x1a71f105eb528bd349c27) (.leaf
  0x73053517850d3dc64642)) (.cov 140) (.node (.cov 112) (.leaf 0x6143b7ab8d4e5227) (.cov 140)
  (.leaf 0x30d68a9bcd3227) (.cov 12) (.cov 122)) (.node (.cov 104) (.leaf
  0x4f0d2adea74e76567657) (.cov 140) (.leaf 0xb4021ebce9de9cea5d) (.cov 153) (.leaf
  0x39d3bd3dc61ce1)) (.node (.leaf 0x2d1535ee9e7609) (.cov 134) (.cov 2) (.cov 119) (.leaf
  0x16047ceb469d0809) (.leaf 0x310299d71b469d3e09))) (.node (.cov 56) (.node (.cov 41) (.cov 56)
  (.leaf 0x156c0d3c14fc09) (.leaf 0x5c2873b8bb02d67e) (.cov 92) (.leaf 0xc00a62e2f719daad0e7e))
  (.node (.cov 97) (.cov 56) (.cov 140) (.leaf 0x35e6d3cee4cab) (.leaf 0x2097f3b9369e34ab)
  (.leaf 0x2e326d3ced5651)) (.node (.cov 104) (.cov 56) (.leaf 0xdc57fa79daad2009) (.leaf
  0x59ce97179ced5699) (.leaf 0x39d1755cee1627) (.cov 122)) (.cov 104) (.node (.cov 104) (.cov
  56) (.cov 2) (.leaf 0x34d689db3c7809) (.leaf 0x1674196459ce559827609) (.leaf
  0x17c293b7ca7d0e09))) (.node (.node (.leaf 0x276fc5eaacc62d) (.cov 56) (.leaf
  0x199ced3aacc609) (.leaf 0xb011ce55a64c64b) (.cov 153) (.cov 32)) (.node (.leaf
  0xe64d76022329845738fc2d) (.leaf 0x3411c9aade74a580ab) (.leaf 0x4e9d9ce666cd5c09) (.leaf
  0xf248da9d8cb164649408e76cf3699) (.cov 144) (.leaf 0x3675ce75c61c63)) (.node (.leaf
  0x6bb2d54989df3a342d) (.leaf 0x1851ad3aacd21b) (.cov 140) (.leaf 0x304cb28022ceaad3f3a3499)
  (.cov 93) (.leaf 0x3afce8d69ca212)) (.node (.leaf 0x3ec11cea9ced322d) (.cov 98) (.leaf
  0xb1bacc4cf392009) (.cov 50) (.cov 153) (.cov 122)) (.cov 153) (.node (.cov 14) (.leaf
  0x732fd30ab16f3a5209) (.cov 2) (.leaf 0x2785a99b433c7809) (.cov 153) (.leaf 0x5b718727cc609)))
  (.node (.node (.leaf 0x2189f5f9daf55615) (.cov 56) (.cov 151) (.leaf 0x2cfc867dc55615) (.leaf
  0x398fc4dc8b8aac9c15) (.cov 6)) (.node (.leaf 0x2095f769f8cc4e) (.cov 78) (.leaf
  0x2a8faed2769e0a09) (.leaf 0x30ae0a669ae265a533dda4e) (.cov 25) (.cov 122)) (.node (.cov 116)
  (.leaf 0x2e2edd3aacd21b) (.cov 140) (.leaf 0xaa4e9d035a7b8d7d9eb1) (.leaf 0x98351ad3e7abe4e)
  (.cov 122)) (.cov 122) (.node (.cov 104) (.leaf 0x4ac2971e73b5c2ab) (.leaf 0x43680cce469dc209)
  (.leaf 0x7a3b959734caab8b3e7675) (.cov 153) (.cov 74)) (.node (.leaf 0x1f4042d9dbfd9e09)
  (.leaf 0x4f06b4d7176aad9e09) (.cov 2) (.cov 68) (.leaf 0xca1904614a63b1063ee75c59e09) (.cov
  122))) (.node (.node (.leaf 0x5f0d0621f1d10c14d0ced7aab) (.cov 56) (.leaf 0x32fa7e460d2009)
  (.leaf 0x11011f1430b3af32acea3c) (.leaf 0x3a18b70b3e7535a43f) (.leaf 0xd0ab4f98ca215)) (.node
  (.leaf 0x15ea90ca4a7426a3e86653f6e69a18) (.leaf 0x4a0c2083a652868fa6b015669) (.leaf
  0x29ba7c1c152009) (.leaf 0x12e8b6e065e6a6d10ea3c) (.cov 110) (.leaf
  0x1a86826988118eb8f513e51)) (.node (.leaf 0x89a7afcecd251) (.cov 34) (.cov 128) (.cov 161)
  (.leaf 0x4d4dd3c68d251) (.cov 26)) (.node (.cov 146) (.leaf 0x7404141901a94aad2069) (.cov 47)
  (.leaf 0xe371c33ccea3c) (.leaf 0xf9e5b95a5352027) (.cov 122)) (.node (.cov 104) (.leaf
  0x6b292034aacea06) (.leaf 0xd1a7c1cecea09) (.cov 38) (.cov 153) (.leaf 0x950216dce9dc393e51))
  (.node (.leaf 0x1d0a13b16a7c7809) (.leaf 0x1411f9534a7c7809) (.cov 2) (.cov 19) (.leaf
  0x194972db9c8fa6a7c7809) (.cov 52)))) (.node (.node (.cov 20) (.node (.leaf
  0xaf0220ae91b2887e18) (.leaf 0x17e61cd5fdd8e6828fe521b) (.cov 86) (.leaf
  0x299164c05c119b82b3d023f) (.cov 20) (.leaf 0xa114a19726228c15aa3f)) (.node (.leaf
  0x2e511fd7d441b) (.cov 8) (.leaf 0xd851d3c147e09) (.leaf 0x57a5081288fd9e1b) (.cov 20) (.cov
  26)) (.node (.leaf 0x1006c8ea88a83f) (.cov 98) (.cov 35) (.cov 80) (.cov 20) (.leaf
  0x50a004a1a045c6086279946523f)) (.node (.leaf 0x1743a141fd929da89023f) (.leaf
  0x182085247dcd56408fe521b) (.leaf 0xd9e0b2bc07e09) (.cov 42) (.cov 20) (.leaf
  0x77da83f70a04a22a)) (.node (.leaf 0x4e86a2d7fb3c7e09) (.leaf 0x1fd7794b3c7e09) (.cov 2) (.cov
  68) (.cov 20) (.leaf 0x53dfc5167ae87e09))) (.node (.node (.cov 62) (.leaf 0x2499c6fc4ca57a3f)
  (.leaf 0x6102d5a1dc4ba97a3f) (.leaf 0x3a54ccfc4af47e0c) (.cov 20) (.leaf 0x286515928af4c63f))
  (.node (.leaf 0x35d9c3556a24a0a11f2f5d418) (.leaf 0x1d8ad4b9b8cebc2b4897f041f655d493) (.cov
  77) (.leaf 0x24910803c9407c072e77e450420af22c980be6dd4cf) (.leaf 0x24a9a4df1e25d43f) (.leaf
  0x5685d24bc91ba8a242)) (.node (.leaf 0x54a0fe3d3d7d7a51) (.leaf 0x682b0a32be3d3946521b) (.cov
  140) (.leaf 0x17353e38469d9e51) (.cov 160) (.cov 26)) (.node (.leaf 0x5e54f1ddcd4e52bd) (.cov
  98) (.leaf 0x2c6ad135497871d3ba8d81e) (.leaf 0x1903972f226d54a59e99) (.leaf
  0x1520eacd070af1ca47e27) (.leaf 0x5e274e041a95605226b8ce25251)) (.node (.leaf
  0xac53e985829ba78276bd) (.leaf 0x5e63fe0cad5a5257) (.cov 159) (.leaf 0xac507aa607c2067a04ea5d)
  (.leaf 0x179e0e7625ec3f) (.leaf 0xbc313d74c80f0384a22a)) (.node (.leaf 0x7c2877f103e67aa17a2d)
  (.cov 134) (.leaf 0x4ed9d07a7caba99e09) (.cov 68) (.leaf 0x14f95c4b3d083f) (.leaf
  0x1157c29cf43e12f7dc0fe4f6559e51))) (.node (.node (.leaf 0x2aca0879daf5443f) (.cov 56) (.leaf
  0x128159ad0e5955e62b23f) (.leaf 0x2812841aa55f459e3f) (.cov 20) (.cov 44)) (.node (.leaf
  0x5601d6a92c7058299dc5cfc18) (.leaf 0x15849652fec88bd5980ab) (.leaf 0x9832042ff52508bc15d4ae)
  (.leaf 0x7428561014ccdeaa2ecf) (.cov 92) (.leaf 0x6a05eaa87acc5ca22a)) (.node (.leaf
  0xbc14a564cda9dd7ca245) (.leaf 0x67320d1dd94945561b) (.leaf 0x51608166769cb244c1b0d2c51)
  (.leaf 0x55650200d3092a44d536d9e51) (.leaf 0x6a4980eaf21a32958b947c63f) (.cov 26)) (.node
  (.leaf 0xfe1f4a61486dceaa771d) (.cov 98) (.leaf 0x238c25021811048b561dead0eca7546c) (.cov 141)
  (.leaf 0x78b9b17d54a6163f) (.leaf 0x6390faaacca4a22a)) (.node (.cov 104) (.cov 113) (.leaf
  0x2256f0f055a762a) (.leaf 0x19f3b3aa045421) (.leaf 0xe75cf823f9dd5a2e2a) (.cov 13)) (.node
  (.leaf 0x7d1f1427aaa67cedfe2d) (.leaf 0xa62fcf9fc5094e559eab) (.leaf
  0x52d0c5faac595504d33e32ee91f33cb409) (.cov 68) (.leaf 0x3d15807735fd948b9819e3f) (.leaf
  0x19e87c63e4a22a))) (.node (.node (.leaf 0x1446f5e98c7e2d) (.cov 36) (.leaf
  0x65d78a161ca4c63f) (.leaf 0x4f4decf4c98c963f) (.cov 20) (.cov 32)) (.node (.leaf
  0x4a67aae4566c5a18) (.cov 98) (.cov 57) (.cov 136) (.leaf 0x2609b175773a523f) (.leaf
  0x448467b9b574a4c651)) (.node (.leaf 0x1423e5e4f4232961946be2d) (.cov 98) (.cov 64) (.leaf
  0x467ac34cca59e51) (.leaf 0xa36e94c69863f) (.cov 26)) (.cov 98) (.node (.leaf
  0x65a607c74e75d2762d) (.cov 98) (.leaf 0x78101ce94b3186ae) (.leaf 0x30841294ce6d0275) (.cov
  153) (.leaf 0x9eab5310e31b84a22a)) (.node (.cov 14) (.cov 98) (.leaf 0x1407d4761ca55c09) (.cov
  68) (.leaf 0x20c2c3fe74f85a24) (.leaf 0x278232928cf8c62d))) (.node (.node (.leaf
  0xdd1dafaf5443f) (.leaf 0x252ab37b3c7e30) (.leaf 0x3bee0e05e3a45e08a0f219e3f) (.cov 68) (.cov
  20) (.leaf 0x7f597098ca215)) (.node (.leaf 0x57e931d7fb3ccc18) (.leaf 0x371947c1ac04a5dacf)
  (.leaf 0x2e03e389402e0867c15d4ae) (.cov 68) (.leaf 0x1d1767d349c3f) (.leaf
  0x6a2a4fe650a459d8e9b8b859e51)) (.node (.cov 116) (.leaf 0x145fd2967e791a1b) (.leaf
  0xd059c071c1e9d9e51) (.cov 68) (.cov 137) (.cov 26)) (.node (.cov 94) (.cov 98) (.leaf
  0xfa52fe8eb3ce46c) (.cov 68) (.leaf 0x26e5271b8c759e3f) (.cov 122)) (.node (.leaf
  0x676771dba3fdc2cf) (.leaf 0x1a84d9400e560d4aefeec1f4a5c2cf) (.leaf 0x1372cf03859e39) (.cov
  68) (.leaf 0x5cfbf9e4e3859e3f) (.cov 74)) (.cov 68)) (.node (.node (.leaf 0x2bcbd28a887e18)
  (.leaf 0x10c4637cf5de6881146523f) (.leaf 0x1a27fdc5614217c1945e03f) (.leaf 0x200c45167fbcea3f)
  (.cov 20) (.cov 26)) (.node (.cov 7) (.leaf 0x47e2caa3a33a7aada6ca4a218) (.leaf
  0x3065182ba86618) (.leaf 0x458eb4da233ca218) (.cov 110) (.cov 26)) (.cov 26) (.node (.cov 146)
  (.cov 98) (.leaf 0x37d83786e52051) (.leaf 0x13275d54a59e51) (.leaf 0x39a51dcca5683f) (.cov
  26)) (.node (.cov 123) (.leaf 0x6e0ad2094bc0a206) (.cov 79) (.cov 38) (.leaf
  0x2dc2e51ba738ea3f) (.cov 26)) (.node (.leaf 0x893cff28b905a18) (.leaf 0xfb2afe9f4a59e51)
  (.leaf 0xa3ef7860d9e09) (.cov 68) (.leaf 0x18812acc7608f7d359e3f) (.cov 26)))) (.node (.node
  (.node (.leaf 0x372a21f9505a1b) (.cov 8) (.leaf 0x3114e8cf3a0c147e09) (.cov 80) (.cov 20)
  (.leaf 0x1a82c29e3ae15b1fbccc61b)) (.node (.leaf 0x22cf32a0d85a1b) (.cov 8) (.cov 86) (.cov
  80) (.leaf 0x20b1779d34360f) (.leaf 0x2481cd5ae3cc841b)) (.cov 8) (.cov 80) (.node (.leaf
  0x6af3c91505a1b) (.cov 8) (.leaf 0x1913a14eca1b96415e609) (.cov 80) (.leaf
  0x63699169a021ea3ff9739e61b) (.leaf 0x2d459c4b247f1c6252b85e61b)) (.node (.cov 14) (.cov 8)
  (.cov 2) (.cov 80) (.leaf 0x2e7462d421e07e09) (.leaf 0x14c5af30dddd7409))) (.node (.node (.cov
  62) (.leaf 0x43106ecbdcaaad261b) (.leaf 0x1e8b9881624b04aa20e9e82bd) (.leaf
  0x1a60fd9d0d888a3cd7a0c) (.leaf 0xe682e805cc4b49083f) (.leaf 0x2b6d131e20280b5ea1cf642))
  (.node (.leaf 0xf2429f5afb9499097a2d) (.cov 48) (.leaf 0xdf07645a782ba92642) (.leaf
  0x250d2601c832ebcd2642) (.leaf 0xf8351749a10840f) (.cov 21)) (.node (.leaf
  0x83bc97bb96c57c5a1b) (.cov 8) (.cov 140) (.leaf 0x125082eb6d621b) (.leaf
  0x6771119794d20e92f1a134e1b) (.leaf 0x17008d7a450728e9c841b)) (.node (.cov 146) (.leaf
  0x13053dcbcd261b) (.leaf 0xa323cd7bf79ee74e1e) (.cov 80) (.leaf 0x2510a8b069245cdca11e627)
  (.leaf 0x3178f9c5c5e642)) (.node (.leaf 0x276748fbcb22d7dcaf4ba2d) (.leaf 0x32a5d9024cae1b)
  (.leaf 0x151a34e8e841a060b5892967834e5d) (.cov 30) (.leaf 0xf8c5b103ee73d9085d) (.leaf
  0x106743107d487a8f95b4c5014b84ba42)) (.node (.cov 14) (.cov 134) (.leaf 0x657042da3e9d0809)
  (.leaf 0xd36558b6867a10ba2d) (.cov 43) (.leaf 0x69b1d151ec89f086c6109082d))) (.node (.node
  (.leaf 0x2813b5eaad0e2d) (.cov 56) (.leaf 0x3445941e8e615687) (.cov 154) (.leaf
  0xdc20cc4d243f45560f) (.cov 44)) (.node (.leaf 0xd6d42df4ee4fc0f) (.leaf 0x82c055a4c360f)
  (.leaf 0xb53683597c5d03d1825fc5e0a0f) (.leaf 0x7d208b17edbe8c5ed60f) (.cov 4) (.leaf
  0x1a887c6570840f)) (.node (.leaf 0x8b5f9db6c5a1b) (.cov 8) (.leaf
  0x1044891370c2045027459d3a59b61b) (.cov 72) (.leaf 0x13f8cf8a99258bb6c360f) (.leaf
  0x7c639604143945b61b)) (.node (.cov 146) (.leaf 0x6e5309279b25561b) (.leaf
  0x182a03b9be1d074af2e6b855c1308f2986b72f3) (.cov 80) (.leaf 0x531071779ee6160f) (.leaf
  0x26082f3c7e32e287)) (.node (.cov 104) (.leaf 0xe9569dc81561b) (.leaf
  0x1b8793bd54592783bbe2c431d3055514882772c) (.leaf 0x276f36d9d4ba21) (.leaf
  0x42954742617382298beb6760f) (.leaf 0x639b45ee0ee21a2cc621dc22a)) (.node (.cov 14) (.leaf
  0xb3e9bbaac5a1b) (.leaf 0x5207633057616d1cb409) (.leaf 0x1605f104bba2f867e31b62d) (.leaf
  0x9d0f84717f48b5080f) (.cov 131))) (.node (.node (.cov 14) (.leaf 0x130ab3798c5a1b) (.leaf
  0x5b046d5541aa0d1cc62d) (.leaf 0x96f3e8a64c62d) (.leaf 0xbc418b955ade718c7e2d) (.cov 32))
  (.node (.cov 14) (.leaf 0x1549808735131fae24c5a1b) (.leaf 0x3106b055c82aba8e2d) (.leaf
  0xc441e824ab85c79e6d322d) (.leaf 0x62080b4464d8beb69a0f) (.cov 115)) (.node (.cov 14) (.cov 8)
  (.leaf 0xad989318361d1c5a1b) (.leaf 0x2bcf358a645a1b) (.leaf 0xa64d22c988d7385a1b) (.leaf
  0x1c15c318b43612)) (.node (.cov 14) (.cov 98) (.leaf 0x3114c35b994bcd322d) (.cov 50) (.leaf
  0x35b296f739322d) (.leaf 0x352979a64c62d)) (.node (.cov 14) (.leaf 0x1017598aec5694c805a1b)
  (.leaf 0x6b4e947e74b1982d) (.leaf 0x2c0c4f34c9d4ba2d) (.cov 142) (.leaf 0x2a8f657ce87384c62d))
  (.cov 14)) (.node (.node (.leaf 0x1b47db9afd057a2d) (.leaf 0x17f370b2041455d04601b) (.cov 106)
  (.leaf 0xb813d0c98e8b3d8cb1) (.leaf 0x71cc54c550be63b85e505a43f) (.leaf 0x1557143b84c615))
  (.node (.leaf 0x3597ce03e8d6564ddc99abe2d) (.leaf 0x176550b082f2c03b5261b) (.leaf
  0x4d1c4580e495ff04c5585065905) (.leaf 0xbf839c098a533d8cb1) (.leaf 0x3e06520a487dac8bd349c0f)
  (.leaf 0x39462268f656c56a3c90c0eb8b86b842)) (.node (.cov 116) (.cov 8) (.leaf
  0x233b5f96505621b) (.cov 58) (.leaf 0x1402f369184dcf57d621b) (.leaf 0x790519cda28d7d621b))
  (.node (.cov 146) (.leaf 0x57aedb979dc58c1b) (.leaf 0x96008a7b9a0dc5e672) (.cov 65) (.leaf
  0x25683132601c1adcbcee2c6) (.cov 122)) (.node (.leaf 0x3c947b9afcb1c22d) (.leaf
  0x8624a02ce3a3b1542c96386401b) (.cov 99) (.leaf 0x8258cf632c4ea5d) (.leaf
  0x676b50c790b280c5d6cb1c29c) (.cov 74)) (.node (.cov 14) (.leaf 0x2305f9567ddc5a1b) (.leaf
  0x58268a41ae3d0704e016cb19e09) (.cov 68) (.leaf 0x33af75806b2976a64598a9b1f33d082d) (.leaf
  0x7f18b975b4314318c5b8b3dc22d))) (.node (.node (.cov 146) (.cov 85) (.leaf
  0x1a677caf06bcdcd0604d2) (.leaf 0x77d1dcc09a475) (.cov 69) (.leaf 0x56179026963cc651)) (.node
  (.cov 146) (.leaf 0x1db9a6c81261b) (.leaf 0x1830747de492dcd360a33) (.leaf 0x5c654da26e5e675)
  (.cov 110) (.leaf 0x13c921405e3f8bc7f50a242)) (.node (.cov 146) (.cov 8) (.cov 128) (.leaf
  0x3cebdb928b6d621b) (.leaf 0x7903a3edadcd35a41b) (.cov 26)) (.cov 146) (.node (.cov 146) (.cov
  95) (.leaf 0x1a32cdce0e4075) (.cov 38) (.leaf 0x7d4ddcc81a475) (.leaf 0x959fde475c7c81c251))
  (.node (.cov 14) (.leaf 0x25102bbc805a1b) (.leaf 0xdcdd9de7416e0e8e09) (.leaf
  0x6e6ed2f799d4782d) (.leaf 0x1a4770d2d99c3edcd35082d) (.leaf 0x51a3f8fc61453e2d))))

private def covBranch3 : CovTree684 :=
  .node (.node (.node (.node (.leaf 0x3ec7d7d2a0c1440c) (.cov 15) (.leaf 0xe22541077184460a0c)
  (.cov 3) (.leaf 0x311327b1e07e0c) (.leaf 0x7c113d105aa14e28c10e0c)) (.node (.leaf
  0x20a54c9354cc36) (.leaf 0x7c15a8932f5a86566ac158030) (.cov 86) (.leaf 0xd49560f4a6ad120a0c)
  (.leaf 0x1164dfc4be3e7b415aa78) (.cov 70)) (.node (.leaf 0x2852a1171c42f8f5ebe48a845) (.cov
  147) (.leaf 0x15bd7de4452c1e) (.leaf 0x52621bcebe1a100c) (.leaf 0xbf35de469ec78) (.cov 156))
  (.node (.cov 27) (.leaf 0xe60d11ca8ddde588601e) (.cov 9) (.cov 129) (.leaf 0x30cf62a379681e)
  (.leaf 0x1ca326ee206bc375daa1e)) (.node (.cov 133) (.leaf 0xee1ac926d001dde3d8ae30) (.leaf
  0x1dfad2c88e49ec1e) (.leaf 0x2920e75c33d9020c) (.cov 81) (.leaf 0x274c8f6ebe49aaa5)) (.node
  (.leaf 0x410d5ea78c9445c854) (.leaf 0xb1779f444f030) (.cov 90) (.leaf 0xbe7b2fc3444f00c) (.cov
  39) (.leaf 0x72e085f5d445aa78))) (.node (.cov 3) (.node (.leaf 0x35cac1e7b198840c) (.leaf
  0x19686c01815c840c) (.cov 9) (.cov 3) (.cov 81) (.cov 21)) (.node (.leaf 0x3aed80f3d88a0c)
  (.leaf 0x3afbc0f3d8ae0c) (.cov 9) (.cov 3) (.cov 81) (.cov 156)) (.cov 9) (.cov 81) (.node
  (.leaf 0x1915c442ce657b391500c) (.leaf 0x27c1ecabd8ae0c) (.cov 9) (.cov 3) (.cov 81) (.leaf
  0x1949bcf797d7d83d8840c))) (.node (.node (.leaf 0xdace9137d1821c8a0c) (.cov 15) (.cov 135)
  (.cov 3) (.leaf 0xd4c648198303490e0c) (.cov 44)) (.node (.leaf 0x57a30d40705d5a7e333011445)
  (.cov 63) (.leaf 0x44913acc0cc2b92c1e) (.leaf 0x6162d6b606aa880c) (.leaf
  0xb34ada913198bbd9800f) (.leaf 0x72ad5d7ea3550e42)) (.node (.cov 22) (.leaf
  0x184441588b254b75d8030) (.cov 49) (.leaf 0x421ebd74b36c8a0c) (.leaf 0x430a03bd7303d92c45)
  (.cov 156)) (.node (.leaf 0xfa015864b0a2a6a88a1e) (.leaf 0x1557a911810a64d88601e) (.cov 9)
  (.cov 141) (.leaf 0x12b0b30379681e) (.leaf 0x62ec3547ab411d372202e1495eba1f541e)) (.node
  (.leaf 0x2f9929ddd1ec45) (.leaf 0x461ecc8ab300ae30) (.leaf 0xeb1653798963d92c1e) (.leaf
  0x219001dc8cae0ef63aea8420c) (.cov 81) (.leaf 0x3232b0ec35c09543f5dec2a)) (.node (.leaf
  0x449f7ad5e32c40b25316183d245) (.leaf 0x2c2777af2990599f300c030) (.leaf 0x3306088a58b41e)
  (.leaf 0x551ea44d7d0fa07797983540c) (.cov 31) (.leaf 0x83cb7ce310e60))) (.node (.node (.cov
  126) (.cov 15) (.leaf 0x3ed5d7d1875f6c0c) (.cov 3) (.leaf 0x46b6a30ebb79a40c) (.cov 156))
  (.node (.cov 45) (.leaf 0x2873e602b91430) (.cov 57) (.leaf 0x2c895d75766d140c) (.leaf
  0x24f5ded7c8d6cd5c8a) (.cov 156)) (.cov 156) (.node (.leaf 0x7de45664445151bc1e) (.leaf
  0x91629f378601e) (.cov 9) (.leaf 0x50c95d74c879bc0c) (.cov 73) (.cov 156)) (.node (.leaf
  0x1edd7c95f6e88a) (.leaf 0x3bd79f3d8ae30) (.leaf 0xbd2bd77b3315c1e) (.leaf
  0x33591be4acac1d3af5dec0c) (.cov 81) (.cov 156)) (.node (.leaf 0x226445f7deba29c82d) (.cov
  105) (.leaf 0xef479f4455c1e) (.leaf 0xb01dc9411c2a268c2cebcbe7c0c) (.leaf 0x27cf66f1e0c024)
  (.cov 156))) (.node (.cov 15) (.node (.cov 33) (.cov 15) (.leaf 0xe34a57198601e) (.cov 109)
  (.leaf 0xbef627270cc30) (.leaf 0x3bd4a51988430)) (.node (.cov 116) (.cov 15) (.leaf
  0x2bfec4b75c601e) (.leaf 0x78b0a3084529620c) (.leaf 0x74bfe38d6793830) (.cov 156)) (.node
  (.leaf 0xe35f330c03c03) (.cov 15) (.cov 9) (.leaf 0x32894601ed561a940c) (.leaf
  0x2c2f65a270601e) (.leaf 0x959942802ebf2c601e)) (.node (.leaf 0x3b2c7b270cc30) (.cov 15) (.cov
  99) (.leaf 0x2b074ca30963d9380c) (.cov 51) (.leaf 0x3612c70f2d3830)) (.node (.leaf
  0x1025dcb7fb90cc30) (.cov 15) (.leaf 0x10477197ac5996444601e) (.leaf 0x772ab3fac65186c2940c)
  (.leaf 0x3609ce59e0c030) (.cov 143))) (.node (.node (.leaf 0x1032014f6b7418391a40c) (.cov 15)
  (.leaf 0x759c7eccc6d9a40c) (.cov 3) (.cov 69) (.leaf 0x6d53c30ebb490e0c)) (.node (.leaf
  0x15b7445390cc18) (.leaf 0x8c1d27a41b15118030) (.leaf 0xeb7b20a1757510661e) (.cov 107) (.leaf
  0xeb2fdc69ba6b496eb4) (.cov 155)) (.node (.leaf 0xcb2e2835d1211f6392be45) (.leaf
  0xee464a1bc34f5ec430) (.cov 163) (.leaf 0x615b47597d12100c) (.leaf 0x3becebb496eb4) (.cov
  156)) (.node (.leaf 0x1a254dcd89681e) (.cov 117) (.cov 9) (.leaf 0x3d2fc3511680c) (.cov 59)
  (.leaf 0x1a3d7c7d89681e)) (.node (.cov 123) (.leaf 0x137747b1d4ae06) (.leaf
  0xb0b47acf6785d16e1e) (.cov 38) (.cov 60) (.leaf 0xbd7ea5d1ec75)) (.node (.cov 75) (.leaf
  0x50deb3eb14bdc830) (.leaf 0x1a22fe9bbe5e8ff6392221e) (.cov 100) (.leaf 0x8e5ed25bad0f060)
  (.leaf 0x5fcbea4bdc89f)))) (.node (.node (.node (.leaf 0xd5afa1de2294454) (.cov 147) (.leaf
  0x2260be5440b232996f33078) (.leaf 0x400fb41a9de618f00c) (.cov 39) (.leaf 0x4c9a814e5ef14a63))
  (.node (.cov 45) (.cov 147) (.leaf 0x32eaede228f033) (.leaf 0x6a0d5000bc36f11478) (.cov 39)
  (.leaf 0x65cbde354f042)) (.cov 147) (.node (.cov 27) (.cov 117) (.leaf 0x1c4b3bc2a588d81e)
  (.cov 129) (.cov 39) (.leaf 0x37986e5ae94a54)) (.node (.leaf 0x3d501bc456494a54) (.cov 147)
  (.leaf 0x4d1136552ef25878) (.leaf 0x269bcc32950221) (.cov 39) (.cov 54)) (.cov 39)) (.node
  (.node (.leaf 0x328d8842f5140c) (.leaf 0xc2f3958a58a100c) (.leaf 0x2f1003d1886598dfc52100c)
  (.cov 3) (.leaf 0x7d32c4bd8f00c) (.leaf 0x188517863841ec840c)) (.node (.cov 45) (.leaf
  0x21180b13012642) (.leaf 0x2108a213a8661e) (.cov 87) (.leaf 0x78c6508a6a28f042) (.cov 21))
  (.cov 87) (.node (.leaf 0x37f082a54c3c03) (.cov 117) (.cov 9) (.cov 87) (.leaf
  0x37f08b13d84e1e) (.leaf 0x299084dbf8472e701e)) (.node (.leaf 0x77184ef747b421b08a) (.leaf
  0x4d94817bc84655ec57) (.leaf 0x2e6cb19729de9bdfc21ec1e) (.cov 87) (.cov 81) (.leaf
  0xf62e1de112b70f2d4a42)) (.node (.leaf 0x3d4b308723611478) (.cov 134) (.leaf 0x32bcb841e0b41e)
  (.cov 87) (.cov 39) (.cov 152))) (.node (.node (.leaf 0x3211383a1826d101188fa772ce87308a)
  (.leaf 0xc8239891259de5898030) (.cov 135) (.leaf 0x22908e8ea8420c) (.leaf
  0x1f05f8caa8b23e9934b3078) (.leaf 0x29cbcc565f263)) (.node (.cov 45) (.cov 63) (.leaf
  0x60080fa77cc228b433) (.cov 120) (.leaf 0x3d49b6b8bb01140f) (.leaf 0x114f9ea5ad8042)) (.node
  (.leaf 0xe329ea52a77933611445) (.cov 147) (.leaf 0x3086489cc4212c5a) (.cov 87) (.leaf
  0x17fe3de4d63478) (.leaf 0x161a7b69afbc8475f96f9)) (.node (.leaf 0x38c8e8ad5588a803) (.cov
  117) (.leaf 0x6fdf020cc588b41e) (.cov 141) (.leaf 0x18d3e6ee9802b16aa1678) (.leaf
  0x83b83761de5eaac4f9)) (.node (.leaf 0x1dcb2f56b8a72f55455d27621) (.leaf 0x652e7bcb15598021)
  (.leaf 0x9544c1c52f8cc4b0b421) (.cov 10) (.leaf 0x95c29f0895b5aa98e07b270f021) (.leaf
  0x7f09905f32b52b845421)) (.node (.leaf 0x32ee47ca28f05a) (.leaf 0x181629f3e4f05a) (.cov 29)
  (.leaf 0x615316b3c3e4b421) (.cov 39) (.cov 82))) (.node (.node (.cov 45) (.leaf
  0xdf3e31a289030) (.leaf 0x13d190bf7d07576611463) (.leaf 0x2109931a28960c) (.leaf
  0x8d2b4dd1305a61f62f991e11463) (.cov 32)) (.cov 45) (.node (.cov 45) (.cov 147) (.leaf
  0x6ba572ec38d4215c8a) (.cov 87) (.cov 93) (.cov 156)) (.node (.cov 45) (.cov 23) (.leaf
  0xa60235f5b7699dfa295c1e) (.cov 50) (.leaf 0x20e786f2651448) (.leaf 0x25002eba651448)) (.node
  (.cov 45) (.leaf 0xf54c5cc5e9bb16f11448) (.leaf 0x1eeb8524353677963315c8a) (.leaf
  0x5c89c675880842293221) (.leaf 0x868ba0e98d6c691478) (.leaf 0x2b6570e70a951463)) (.node (.cov
  45) (.cov 105) (.leaf 0x3e065479f228f05a) (.leaf 0x1f0599f2651478) (.cov 39) (.cov 152)))
  (.node (.node (.leaf 0x39666d0a286003) (.cov 15) (.leaf 0x5fe632ce46da8230) (.leaf
  0xff49250513630e5c52100c) (.leaf 0x9597829324e72cf030) (.cov 152)) (.node (.cov 33) (.cov 127)
  (.leaf 0x41dd88a57600cc33) (.leaf 0x2d68ac052a1066) (.leaf 0x22dcba6a70cc4e) (.cov 152))
  (.node (.leaf 0x232d8afc211403) (.cov 147) (.leaf 0x2c0a41dc12578e9bde72e5908) (.cov 87)
  (.leaf 0x1399ede4d63478) (.cov 152)) (.node (.cov 0) (.cov 117) (.leaf 0x5fcbb11c83c03) (.leaf
  0x355cb843193203) (.leaf 0x38d305f624e72cf003) (.cov 152)) (.node (.leaf 0x5d148e14e4b11403)
  (.leaf 0x20fcb70d893830) (.cov 99) (.leaf 0x8982cefcb4e4b1c221) (.cov 51) (.cov 74)) (.cov
  152)) (.node (.node (.cov 138) (.cov 117) (.leaf 0x1d8998b4259b1661a433) (.leaf
  0x131310ef43628a421a40c) (.cov 69) (.leaf 0x6700e5e26a4d0d89a463)) (.node (.cov 45) (.cov 117)
  (.cov 16) (.leaf 0x5ed74da24211433) (.cov 110) (.cov 155)) (.node (.leaf 0x75b7174de391b08a)
  (.cov 117) (.leaf 0x759de500e9672ec2f658a1033) (.cov 87) (.leaf 0x3c74dde4d63478) (.leaf
  0x63ae7bcebd8a1051)) (.cov 117) (.node (.cov 123) (.cov 117) (.leaf 0x1ea59a641fbe0596589e033)
  (.leaf 0x3d48108ba588ea21) (.leaf 0x376f64e5356e78) (.leaf 0x107adcbba589c2a5)) (.node (.cov
  75) (.cov 117) (.leaf 0x410bb774ce59e0b433) (.leaf 0x13dcbb14bdc83c) (.cov 39) (.cov 152))))
  (.node (.node (.node (.leaf 0x1a2547e288cc36) (.leaf 0xb21fc0abfee1de03851f715ce30) (.cov 135)
  (.leaf 0x3ec7d98e2e18960c) (.leaf 0xe294c169c69660f03f) (.cov 150)) (.node (.cov 17) (.leaf
  0x6f2ffd460690cc36) (.leaf 0x116191afa808b2ab8cc36) (.leaf 0x382e3d1d260ed4ea618cc36) (.leaf
  0x10a7aab538d43c45ccc36) (.cov 155)) (.node (.leaf 0x6f24b502a390cc36) (.cov 147) (.leaf
  0x71dade60ecb50) (.cov 157) (.leaf 0x13950de4d63478) (.cov 111)) (.node (.cov 27) (.leaf
  0x338748ec9bd6f2c454) (.leaf 0x331862a594d81e) (.cov 129) (.leaf 0x9b2f864e1e21654) (.leaf
  0xd18a03b706a42bb27aea7167054)) (.node (.leaf 0x1ea54c9390cc36) (.leaf 0x58471bcd25953806)
  (.cov 118) (.leaf 0x621960fda4e70b0c81) (.cov 51) (.leaf 0xe568fa965e2d414a9c)) (.node (.cov
  75) (.cov 139) (.leaf 0x3b11d2594f009) (.leaf 0x19621da726930c78) (.cov 39) (.leaf
  0x71575cba83934878))) (.node (.node (.cov 62) (.leaf 0x16c09a308230bd2f4f60c) (.cov 135) (.cov
  3) (.leaf 0x17ad2f1a70f60c) (.cov 40)) (.node (.cov 33) (.leaf 0x2305fd46024ccc42) (.leaf
  0x2487042752b8cc1e) (.leaf 0x293d484198840c) (.leaf 0x13416f64e45ccc42) (.cov 21)) (.node
  (.leaf 0x46416bd723615066) (.leaf 0x1aebc08766c319f1c22f48d) (.leaf 0x2b633988469f061e) (.cov
  87) (.cov 160) (.leaf 0x2f2700bea420f642)) (.node (.leaf 0x2a2a6bd2a4e0cc1e) (.cov 125) (.cov
  9) (.leaf 0x1797ad54e2100c) (.leaf 0x346c30b4e3d84e1e) (.cov 103)) (.node (.leaf
  0x645500b7b3913866) (.leaf 0x5e194700b7b270ae06) (.leaf 0x3bd5be07b270721e) (.leaf
  0xca5d843d9380c) (.cov 51) (.leaf 0x702f0169c91f50f642)) (.node (.cov 55) (.leaf
  0x4195a6f3ecae91c8a8) (.leaf 0x749074c9bca68e6e23cc391501e) (.leaf 0x329066fa9b4391500c)
  (.leaf 0xbea84e210f024) (.leaf 0x2ce0bea390f642))) (.node (.cov 135) (.node (.cov 33) (.cov
  63) (.cov 135) (.leaf 0x5b29105136bd545d8066) (.cov 92) (.cov 155)) (.node (.leaf
  0x26ca6e4cc19a4c45) (.leaf 0x6f2c30acc325808d) (.cov 135) (.leaf 0x9b292312bc2cc76a10db)
  (.leaf 0x4798b745e169c) (.leaf 0x1188628429f029ea75f3150)) (.node (.leaf 0x1f7aa85b90cc54)
  (.cov 66) (.cov 135) (.cov 141) (.cov 88) (.leaf 0x3e3a922cc4e216c9)) (.node (.leaf
  0x24b3be13913866) (.leaf 0x4295456e15593806) (.cov 135) (.cov 149) (.cov 51) (.leaf
  0x8b20dcdf1c2ea661382a)) (.node (.cov 75) (.leaf 0xaf3161d24f992c0) (.cov 135) (.leaf
  0x3dc3bd1f4f0af8e16ab30e4) (.leaf 0x14f984e1e0c024) (.leaf 0x83d4e5e61f2e4))) (.node (.node
  (.cov 83) (.leaf 0x23b98c53e3792df830) (.cov 135) (.cov 24) (.leaf 0x1a56e7e2709624) (.leaf
  0x71483987e1ecc64b)) (.node (.cov 33) (.leaf 0x26c5f3e453015c66) (.cov 57) (.leaf
  0x11969b8c6a0bcdab9144b) (.leaf 0xcc8ab745d3824) (.cov 155)) (.node (.leaf
  0x1974614c5d1a7e229c866) (.leaf 0xdd97b0affae89de5ba348d) (.leaf 0x20f1acc60d86ae) (.leaf
  0x236d227b5d7b7422344b) (.cov 93) (.cov 156)) (.node (.leaf 0x6a6328a7e390cc54) (.leaf
  0x1317a9f4a59248) (.leaf 0x449c4ca6bc175a509b1c6615c1e) (.leaf 0xfb29b8ef247d5619324b) (.leaf
  0xcbc58949885db93824) (.leaf 0x4f614d30894c9489cb91ee0230ef53af38)) (.node (.leaf
  0x2e8fc453913866) (.leaf 0x1c156d861af511cf93806) (.leaf 0xb98662b93839) (.leaf
  0x22cb85502ab70ae311f09384b) (.cov 51) (.leaf 0x232ad1c4ac52f5e5380f405ebf521c9c)) (.node
  (.cov 75) (.cov 105) (.leaf 0x29d374757661c824) (.leaf 0x2c72e166154e9b4c3909624) (.cov 11)
  (.leaf 0x3afcb9f751c824))) (.node (.node (.cov 33) (.cov 15) (.cov 135) (.leaf
  0x8c1c615c66618270960c) (.cov 51) (.leaf 0x1c798e5a706015)) (.cov 33) (.node (.cov 33) (.cov
  46) (.leaf 0x4b20e66cc2711a39) (.leaf 0xe257da842711a66) (.cov 51) (.leaf
  0xcb9305fcba82711a66)) (.node (.cov 33) (.leaf 0xb13948ec946a70cc30) (.leaf 0xbd192c33270721e)
  (.leaf 0x33a15aa636193866) (.cov 51) (.leaf 0x8c29f2dc61d9c5c53866)) (.cov 51) (.node (.cov
  33) (.leaf 0x2edcb72270cc30) (.leaf 0x460be59cb726613839) (.leaf 0xa705e17822f7233d3866) (.cov
  51) (.cov 152))) (.node (.node (.cov 75) (.leaf 0x34816e4ea6620406) (.cov 135) (.leaf
  0xb190202d2ea390960c) (.cov 69) (.cov 155)) (.cov 155) (.node (.cov 75) (.leaf
  0x179286f2338334d891a06) (.cov 128) (.leaf 0x1a3c508ed75306e4) (.leaf 0x3a983f1b91a49c) (.cov
  155)) (.node (.cov 75) (.cov 117) (.leaf 0x2c9d47260d201e) (.leaf 0x2e68f251d2f20bd561ac4e4)
  (.leaf 0x8e996272349689c) (.cov 155)) (.node (.cov 75) (.cov 1) (.leaf 0x15b83cc2707206)
  (.leaf 0x3a9c272270ea06) (.cov 51) (.cov 155)) (.cov 75))) (.node (.node (.node (.leaf
  0xfb528cce97865c339d4454) (.cov 76) (.leaf 0x2a8d6531f0bf907773e630c09) (.cov 129) (.leaf
  0x2845f328d39cf03f) (.leaf 0x46572863d3507c2fc3715ce15)) (.node (.leaf 0x1341054c31f8cc36)
  (.cov 63) (.leaf 0xb832b52c8e982b015c09) (.cov 129) (.leaf 0x237678f96cf0c4e) (.leaf
  0x395bbea3558042)) (.node (.leaf 0x341957f86936f23454) (.cov 147) (.leaf 0x4d17fbcd3c6b0c09)
  (.cov 129) (.cov 93) (.leaf 0x1ca527966850c36f2a11a)) (.cov 129) (.node (.leaf
  0x32ccb32b994986f95d32454) (.leaf 0x4345ee7f96f30cc0) (.leaf 0x17386a93e477c3332ca09) (.cov
  129) (.cov 165) (.leaf 0x6a712e008877cb0ca5)) (.node (.leaf 0x39904650b0d6cf52c31e0a809)
  (.leaf 0xd4278d0c0d25dcf009) (.cov 2) (.cov 129) (.cov 39) (.leaf 0x21b865d27cf009))) (.node
  (.node (.leaf 0xf568a14da7dd32860ea70a54d7a0c) (.leaf 0x2f0dc26ca39c8214602ac600c) (.leaf
  0x3d1a8101ecc7234e0c) (.cov 3) (.leaf 0x747d1a7b3484e0c) (.leaf 0xb3c1d0c26211ec2a0c)) (.node
  (.leaf 0xe3569374c8a601f8cc42) (.cov 63) (.leaf 0x1244d44996ce08213a95c1e) (.leaf
  0x3d68786b4420840c) (.leaf 0x195a31a601388427) (.cov 21)) (.node (.leaf 0x2a7a7f1c6a10d8)
  (.leaf 0x3c6c0de69e3469) (.cov 140) (.cov 87) (.cov 93) (.leaf 0x18105f8c22508d69e1042))
  (.node (.cov 112) (.leaf 0x5f7ab154c4e1e) (.cov 9) (.cov 129) (.cov 12) (.leaf
  0x21b71a9ce04e1e)) (.node (.leaf 0xefe9a1a26a9dd276f6) (.leaf 0x4da4aab0d0589a75192e3d98057)
  (.leaf 0x26fc119d3bd9981e) (.leaf 0x2034d682ec21ec0c) (.cov 81) (.leaf
  0x1a6475ce33074d95ace29133da1c42)) (.node (.leaf 0x7ab5c580bb454dc8a8) (.leaf
  0x1a653a78d05605f2b0a3bb46567cc0) (.leaf 0x5487659d3da03c09) (.cov 119) (.leaf
  0x3c7683c469ec27) (.leaf 0x2545e41e9a1ae31df2ed042))) (.node (.node (.leaf 0x300293b55e624c7e)
  (.cov 56) (.cov 135) (.leaf 0x12841d1606ab0c0c) (.leaf 0x30b988d34980ab) (.leaf
  0x344c559cc2ad0e15)) (.cov 63) (.node (.cov 97) (.cov 63) (.leaf 0x235a7cc4998096) (.leaf
  0x34d8684469b6c0) (.cov 93) (.leaf 0x4e92a14221f5b49eebc9a34c0)) (.node (.leaf
  0x1970c44d54998054) (.cov 63) (.leaf 0x1a6b0c952ac0cc240e41e) (.cov 129) (.leaf
  0xfbaac342d8027) (.leaf 0x943894f1626d561ae2c0)) (.node (.cov 104) (.cov 63) (.leaf
  0x778812b259dcb198c0) (.leaf 0x740b9aac34ed8021) (.leaf 0x3e53b8d301ec9c) (.leaf
  0x32e147ab2e5620604ee1c2a)) (.node (.leaf 0x2f834cbe99dc99c87e) (.cov 63) (.leaf
  0x12a8f1da78fba6cc300b409) (.leaf 0x11aab4619803c) (.leaf 0x30a839d0edea9e60468f060) (.leaf
  0x411df2fac14c63e5809f))) (.node (.node (.leaf 0x5e2a9962f8d5f5f88a) (.leaf 0x1a33e37c698030)
  (.leaf 0x17e76376c9a2c2cc46998ae) (.leaf 0x352aa1d87d139a8d618960c) (.cov 93) (.leaf
  0x1b89486ebdc13c7a8d438c615)) (.node (.cov 45) (.cov 63) (.cov 57) (.leaf 0x95b38d3015c8a)
  (.cov 93) (.leaf 0xb832cfb1a457518042)) (.cov 93) (.node (.leaf 0x4a1c626015c238bfc322a3454)
  (.leaf 0x5c3533e6061a5248) (.leaf 0x30b64ae66240e41e) (.cov 129) (.cov 93) (.leaf
  0x2fd3dd7c35c6350e)) (.node (.leaf 0x4ed5bce6646a1c8a) (.leaf 0xbdebce8746998c0) (.cov 67)
  (.leaf 0x59debcec346a1ccc) (.cov 93) (.cov 89)) (.node (.leaf 0x825fbface3b8d229c82d) (.cov
  105) (.leaf 0xee1b1a6651d5c09) (.leaf 0xb3cb3ec35a2343c) (.cov 93) (.leaf
  0xf85f8539746ebc6a1c9f))) (.node (.node (.leaf 0x1cca14dd0340bfe41986015) (.cov 15) (.cov 151)
  (.leaf 0x1075f9944a1f4d9c55549e40c02a0c) (.leaf 0x65ccad2272706015) (.cov 6)) (.node (.cov 33)
  (.cov 63) (.leaf 0x26f907d76ab8cc4e) (.leaf 0x174ac33b4cc4e) (.cov 25) (.leaf
  0x18042e5bb49c15)) (.node (.leaf 0x13a17c1daebfafc9a3466) (.leaf 0xde69b3a6546c698030) (.leaf
  0x166356097f2c8d7234e72) (.leaf 0x18b9d4d997cc3b8d4230cb1) (.cov 93) (.leaf
  0x86a797fcbebdc63415)) (.node (.leaf 0x23a66b89c8a803) (.leaf 0x3984d86b1300e430) (.cov 37)
  (.cov 129) (.leaf 0x860298b714e6189c27) (.cov 122)) (.node (.leaf 0xbf505d1d9259dcb13866)
  (.leaf 0xe5555ea65963013830) (.cov 99) (.leaf 0x548e0407486f2a0e6505e1a589c) (.cov 51) (.leaf
  0x9b0ee5b853815)) (.node (.leaf 0x4d94f8e7de5bfdc866) (.leaf 0x3f9da14e5cf98030) (.leaf
  0x430ca3b17afece77e5cb39009) (.leaf 0x2c0e3cbc35a19e3c) (.leaf 0x616968b130bfc45f3c72d384e)
  (.cov 152))) (.node (.node (.leaf 0x16192bb91e3be3e5f0b524f5d1c8d2) (.leaf 0x27b8eab73d898030)
  (.leaf 0xb9b8d7eaa697233090) (.leaf 0xb3a7a02e31e619a40c) (.cov 69) (.leaf
  0x65dd7738cafdc60bea3493e15)) (.node (.leaf 0xed5ae445300cc18) (.cov 63) (.leaf
  0x3b0bb2d12ae607512033) (.leaf 0x10771bb2d519a2619803c) (.leaf 0x4584db38d535a44e) (.cov 155))
  (.node (.leaf 0x9d14d12e4f35d23469) (.cov 34) (.leaf 0x3cda78d60d2069) (.cov 161) (.cov 93)
  (.leaf 0x20fd48d27cd251)) (.node (.leaf 0xb813e3986a9b912054) (.cov 117) (.cov 47) (.cov 129)
  (.leaf 0x17f86b12d12027) (.leaf 0x1c57fd4b8e3d3e90)) (.node (.cov 123) (.leaf
  0x240c034dd2c406) (.leaf 0xf2d91ea1d785d19890) (.leaf 0x83b2c41e6ba618ea3c) (.leaf
  0x1d197ceba3496e9c) (.leaf 0x274f520816e068ea5d21c9f)) (.node (.cov 75) (.leaf
  0x23cd362723013e3c) (.leaf 0x794b2bf4fa407809) (.cov 19) (.leaf 0x2d8bf1a723493e3c) (.cov
  52)))) (.node (.node (.node (.cov 53) (.leaf 0x1dca73e73a887e30) (.leaf 0x2b9005336661443f)
  (.leaf 0x1af5531512047e0c) (.cov 20) (.leaf 0x2fcbb45720be2d65443f)) (.node (.leaf
  0xd6ae51198a818) (.leaf 0x17f44ba75253de4f980ae) (.cov 57) (.leaf 0xad02f7786d566d5c81) (.leaf
  0x56a98f503e21a8175778cf03f) (.leaf 0x6b1f6ee445057751aa42)) (.node (.leaf
  0x891a943bba9de5d14454) (.cov 147) (.leaf 0x59256953b8766880de30d5c6c) (.leaf
  0x335dad561a1081) (.cov 160) (.leaf 0x1343bf8da829ebef2a051)) (.node (.cov 27) (.leaf
  0x8faab14f8d854) (.cov 35) (.cov 129) (.leaf 0x35478f19b0a83f) (.leaf 0xac0767b1cc36a8d854))
  (.node (.cov 123) (.leaf 0x8fb99ea29eedd37881) (.leaf 0x52f0f02b9026c) (.cov 42) (.leaf
  0x2e9e340bd8f03f) (.leaf 0x4ad43c4ddd3deae0ba295022a)) (.node (.leaf 0x7c171af28f06b9f3fd4454)
  (.cov 105) (.leaf 0x772f11362b8f009) (.leaf 0x13c17efd561a7c78) (.cov 39) (.leaf
  0x7c3530b765d72e7c78))) (.node (.node (.leaf 0x749954e3ec4af5440c) (.leaf
  0x179b0ba7c701184f8de0c) (.leaf 0x5cc7d987578f120c) (.cov 3) (.cov 130) (.leaf
  0x21ba789ac9ec840c)) (.node (.leaf 0x1428aba2b8cc18) (.leaf 0xad3e753012642) (.cov 57) (.leaf
  0x293aa75420840c) (.cov 160) (.cov 21)) (.cov 160) (.node (.leaf 0x83a844daa8edd2a61e) (.leaf
  0x15baabd4fa521e) (.cov 9) (.cov 141) (.cov 160) (.leaf 0xdf4260f799e82cd6e9f1eaa701e)) (.node
  (.cov 123) (.leaf 0x9b4902c53e3ab5d1ec57) (.cov 159) (.leaf 0x2e9e3843d9020c) (.cov 81) (.leaf
  0x383a7e07b5d0842a)) (.node (.leaf 0x652a5e3ba3fdc8a8) (.cov 105) (.leaf 0x3526b9f3a95c1e)
  (.leaf 0x5a0ef3ef1eaa100c) (.cov 160) (.leaf 0x41ca1d30e82dfcf83bf2e7c42))) (.node (.node
  (.leaf 0x12529bf9a26ed5662e8a2) (.leaf 0x39b555637cf98030) (.cov 135) (.cov 141) (.leaf
  0x1789cc565a43f) (.cov 114)) (.node (.leaf 0xfc8a602b8cc18) (.cov 63) (.cov 57) (.cov 141)
  (.leaf 0x15d17f1ea9800f) (.leaf 0x4582f5960750842a)) (.node (.leaf 0x3b03639e3d55d24c45)
  (.leaf 0xae8be4bddab6aa7cc0) (.leaf 0x20faacc30d5c96) (.cov 141) (.cov 160) (.leaf
  0x74f5495f1f5ca22a)) (.cov 141) (.node (.cov 123) (.cov 113) (.leaf 0x4e9e06bf055a582a) (.cov
  141) (.leaf 0x1b4bf74ab3d9382a) (.cov 13)) (.node (.leaf 0x92a24593ed55d1fee4) (.cov 105)
  (.leaf 0x3e14c1d74ab8ee6bd56627c5a) (.cov 141) (.leaf 0x214f8f1ea8f060) (.leaf
  0x72fa759d54f9f22a))) (.node (.node (.leaf 0x2f0c57d455d1446f) (.cov 36) (.cov 57) (.leaf
  0x27c6fd566c960c) (.leaf 0xbe1dc5f3ef1c69a43f) (.leaf 0x3e869eab250574f8de63)) (.cov 57)
  (.node (.leaf 0x5ef9d7ba4f95c8a) (.cov 105) (.cov 57) (.leaf 0x173ed542186ae) (.cov 93) (.cov
  156)) (.node (.leaf 0xd73ed54755c54) (.cov 98) (.cov 57) (.cov 141) (.leaf 0x14dbc1dd54fa52ae)
  (.leaf 0x143ae1dd54fa52ae)) (.node (.cov 123) (.cov 105) (.cov 57) (.leaf 0x224b9aa9f66d5c81)
  (.leaf 0x21bce7b4f95c9c) (.leaf 0x7a9b8a1d7574fa1c2a)) (.cov 105)) (.node (.node (.leaf
  0x23b747fa88cc30) (.cov 15) (.leaf 0x77b09372cdb5055c30) (.leaf
  0x260d160a6c941f95bfa933d1833f540c) (.leaf 0x13680d24e78c7e30) (.leaf 0x75a389be5d646015))
  (.node (.cov 33) (.leaf 0x112ed602b8cc30) (.cov 57) (.leaf 0xbc17aacdd295c66) (.leaf
  0x3b05f9e57270cc4e) (.leaf 0x1d9226a7517e2fe5ab8cc42)) (.node (.leaf 0x759435fcf5d1fe66)
  (.leaf 0x19c76762ffba9b46e7a7c30) (.leaf 0x41ca06b0ef8fbeb0cf4b186ae) (.leaf
  0x4d942e7aa846799eb1) (.cov 137) (.leaf 0x1584a2c2562fe5f8fae51)) (.node (.cov 94) (.leaf
  0x185bcb219c9bb14fa3a30) (.leaf 0x5f1d571c8d81e) (.cov 141) (.leaf
  0x429162fc4338e2add567a3a9c) (.leaf 0xb9a14e3d6c75626e53e5eaae31d)) (.node (.cov 123) (.leaf
  0xe502e765829ab4f93830) (.cov 99) (.leaf 0x19d9641fbee0d52719e81) (.cov 51) (.leaf
  0x22f970d96385382a)) (.node (.cov 84) (.cov 105) (.leaf 0x6bee71c4d9afdc1de5bfe7cae) (.cov 68)
  (.leaf 0x46ff4e67a7c78) (.cov 152))) (.node (.node (.cov 123) (.leaf 0x779a016d237cfa0430)
  (.leaf 0x5087602f0cc5d1a4ae) (.leaf 0x1d3ac3bf0aa1ba6a9a40c) (.cov 69) (.leaf
  0x9e20f8b537469752b251)) (.node (.cov 7) (.leaf 0x3a9629f3015c18) (.cov 57) (.leaf
  0x1d0cb9bba5115c18) (.leaf 0x4f5c774695355c18) (.cov 155)) (.node (.cov 123) (.leaf
  0x7582f74b14f8d251) (.leaf 0x68c1c2f83ba30d5c51) (.leaf 0x3a774f1eaa1051) (.cov 160) (.cov
  26)) (.node (.cov 123) (.cov 117) (.leaf 0x2e8f0d52b8d81e) (.cov 141) (.leaf
  0x3b87755e3ba589a4b4) (.leaf 0x4f0a6b0efd563ec451)) (.cov 123) (.node (.cov 75) (.cov 105)
  (.leaf 0x440775250787bdc8ae) (.cov 164) (.leaf 0x1191197f53e3ba34a7c78) (.leaf
  0x83efea3913e51)))) (.node (.node (.node (.cov 27) (.leaf 0x4d43022a39c601b) (.leaf
  0x1073101a0cb1a454) (.leaf 0xa9d179e19a40c) (.cov 69) (.leaf 0x7a0d4ae803e2a715a442)) (.node
  (.cov 27) (.leaf 0x2c2c02a24c841b) (.leaf 0x20c89add01e46b829525842) (.leaf
  0x351040bddd6d241ac3151e642) (.leaf 0x32a0c34782a348840f) (.cov 21)) (.node (.cov 27) (.cov 8)
  (.leaf 0x2204168ab7b2f2de4b0a81b) (.leaf 0x3b5086dac4a81b) (.leaf 0x379358d348a81b) (.leaf
  0x3955052141e4dade150841b)) (.cov 27) (.node (.cov 27) (.leaf 0x9220b47e3bcbbc80a81b) (.cov
  99) (.leaf 0xe0eeda274c33cd0254) (.leaf 0xf1f2d6cb1a454) (.leaf 0x3272b76d12a4b14a42)) (.node
  (.cov 27) (.cov 124) (.leaf 0xb0b37788d1ca809) (.leaf 0x1a2805806ace08c35dde654) (.cov 39)
  (.leaf 0xa9cbbbe30f042))) (.node (.node (.leaf 0x509560254692f4840c) (.leaf
  0x8395a7a3081348840c) (.leaf 0x3301e96348840c) (.cov 3) (.cov 69) (.cov 21)) (.cov 21) (.node
  (.leaf 0xbc490b113e32a421b042) (.leaf 0x2982ec2da8424c841b) (.leaf 0xf1a4b05a78410a581e) (.cov
  87) (.cov 160) (.cov 21)) (.node (.cov 27) (.leaf 0x345421589261e) (.cov 9) (.leaf
  0xba54843cc840c) (.leaf 0x5865654213484e1e) (.cov 21)) (.node (.leaf
  0x4920c501d05dd20e657b1525842) (.leaf 0x1065d9024cae42) (.cov 99) (.cov 30) (.cov 81) (.cov
  21)) (.node (.leaf 0xa9249ae4272210a82d) (.leaf 0x5e603959f24d0842) (.leaf
  0x1880b53c41d3474210a581e) (.leaf 0xda2e834596842420840c) (.cov 43) (.cov 21))) (.node (.node
  (.leaf 0xfb5636b7101f4e61a454) (.leaf 0x5603a04d255f458030) (.cov 135) (.cov 154) (.cov 69)
  (.leaf 0x15598c63490e42)) (.node (.leaf 0x11466f49f8840f) (.cov 63) (.leaf
  0xa9449962cae96300840f) (.leaf 0x31440dbb5b00840f) (.cov 4) (.cov 21)) (.node (.leaf
  0x2fd61e99336ca845) (.leaf 0x1908c07494a641de301b61b) (.leaf 0xa01a97eb0eb495850720e61b696)
  (.cov 72) (.leaf 0x17d7edb6978e340f) (.leaf 0x953e2fd6050ebe31b642)) (.node (.cov 27) (.leaf
  0xc75567a92d55898054) (.leaf 0x18e2c8acd798d5152581e) (.cov 141) (.leaf
  0x18e00b484cbf2a6aa160f) (.leaf 0xf80763da2bfd51531842)) (.node (.leaf
  0x1cc882092dd0ca2cf4cee5854) (.leaf 0x8814ce954929055a58c0) (.cov 99) (.leaf
  0x790a57fd1d536cba21) (.leaf 0x712a4380a2fb48b829d6a71ec0f) (.leaf 0xd127c35f020c64b0842a))
  (.node (.cov 162) (.leaf 0x1542f0765059e9c65de7cc0) (.leaf 0x15295070222053cc51e585a) (.leaf
  0x62afc1c0be88b1f020f4eab18db) (.leaf 0xf84d9808223f4b49080f) (.cov 131))) (.node (.node
  (.leaf 0x1a48abebf0a82d) (.leaf 0x8ed237cfa0430) (.leaf 0xa931506025396661a4ae) (.leaf
  0xa34060ead20f5b34da69744960c) (.cov 69) (.leaf 0x95c0422fbae18da442)) (.node (.cov 45) (.leaf
  0xbd140e9f3012642) (.cov 57) (.leaf 0x12b17171144a5766eb842) (.leaf 0x8e8dad8d570840f) (.cov
  21)) (.node (.leaf 0xe341519ae4445468a82d) (.leaf 0x2b64117db65089345d9b42cde46bae1b) (.leaf
  0x15b4ae5f04cb8d51d86ae) (.leaf 0x3a04f05b0b58538d421b6b1) (.cov 93) (.cov 156)) (.node (.cov
  27) (.leaf 0xbf1626252dd9f588a848) (.leaf 0xd4a259747961515c1e) (.leaf
  0x520942c68eb232dd633cd3254) (.leaf 0xf20ea618a838d379a454) (.leaf
  0x26ef24712423ac95e2e8d6123952b842)) (.node (.leaf 0x28d3fdc465c68ad6cb0a82d) (.leaf
  0x11957904450102a4a1a89966b67d20) (.cov 99) (.leaf 0x23ec548a2417078cd6de4b0104b35a5d) (.cov
  142) (.leaf 0x53adae4b21c42)) (.node (.cov 14) (.cov 105) (.cov 108) (.leaf
  0x19a6d2b530614488e5c5305d1e7c2d) (.leaf 0x1a51a3c2105a24) (.leaf 0xe9d71f1cb2151e7c2d)))
  (.node (.node (.leaf 0xb712c2a504cc30) (.cov 15) (.cov 99) (.leaf 0x6933937d1634b1620c) (.cov
  69) (.leaf 0x6789cb215046015)) (.node (.cov 33) (.leaf 0x1da93601988430) (.cov 99) (.leaf
  0x19d4a634b0cc42) (.leaf 0x298d233138840f) (.cov 21)) (.node (.leaf 0x2b48c2780a812558cb0cc54)
  (.leaf 0x9229e76812c58a34601b) (.cov 99) (.cov 58) (.leaf 0x280c5f1cb1a49c) (.leaf
  0xa1d758f2e5842)) (.node (.cov 27) (.leaf 0x124415fd00052c63152c430) (.cov 99) (.cov 65)
  (.leaf 0xa80c64e4b1a454) (.leaf 0x763854b8cb18c42)) (.cov 99) (.node (.leaf
  0x72d36ff33390a82d) (.leaf 0x5fa6c8277e5dde7c30) (.cov 99) (.leaf 0x4d94d07cb9633d8cb1) (.leaf
  0x459045f2c4e72d0878) (.cov 152))) (.node (.cov 69) (.node (.leaf 0x751144272198a818) (.leaf
  0x1c720b13012642) (.leaf 0x2b6ef32e39c72c573488433) (.leaf 0x6d2c98a74b9afed4e305f51a442)
  (.cov 69) (.cov 21)) (.node (.leaf 0x8239b68cad7dcb91a454) (.leaf 0x4602aed2081348d21b) (.leaf
  0x1978cf59de1df660e58d2) (.leaf 0x2e6413a14c340b69421b6b1) (.cov 69) (.leaf
  0x2808b48d18bc7f50a242)) (.node (.cov 27) (.cov 117) (.leaf 0x152032c6963d201e) (.leaf
  0x2cce8f3c36a9a454) (.cov 69) (.cov 132)) (.node (.cov 123) (.cov 95) (.cov 99) (.leaf
  0x106590190348ea5d) (.cov 69) (.leaf 0x27a5874ba481a442)) (.node (.cov 75) (.leaf
  0x63a7d20bbc09c8d2) (.leaf 0x1ab4f0ec14590ecbb04ef20cb1c8d2) (.leaf 0x6d1059c9e97b91a43c)
  (.cov 69) (.leaf 0x31fd44fb91a442))))

private theorem checkCovBranch_two_ok : checkCovBranch 2 covBranch2 = true := rfl

private theorem checkCovBranch_three_ok : checkCovBranch 3 covBranch3 = true := rfl

/-- Every word `y : Fin 8 → Fin 6` with `y 0 = 2` lies within Hamming distance `4` of some
codeword in `code684`. -/
theorem code684_covers_of_head_eq_two (y : Fin 8 → Fin 6) (hy : y 0 = 2) :
    ∃ c ∈ code684, hammingDist c y ≤ 4 :=
  checkCovBranch_sound y covBranch2
    ((congrArg Fin.val hy).symm ▸ checkCovBranch_two_ok)

/-- Every word `y : Fin 8 → Fin 6` with `y 0 = 3` lies within Hamming distance `4` of some
codeword in `code684`. -/
theorem code684_covers_of_head_eq_three (y : Fin 8 → Fin 6) (hy : y 0 = 3) :
    ∃ c ∈ code684, hammingDist c y ≤ 4 :=
  checkCovBranch_sound y covBranch3
    ((congrArg Fin.val hy).symm ▸ checkCovBranch_three_ok)

end Papers.arxiv_2608_19872
