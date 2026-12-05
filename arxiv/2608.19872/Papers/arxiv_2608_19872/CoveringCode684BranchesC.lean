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
# Covering Verification Branches 4 and 5 for $K_6(8, 4) \le 166$

Kernel-verified prefix-branching witness trees proving that every word `y : Fin 8 → Fin 6` with
first coordinate `4` or `5` lies within Hamming distance `4` of `code684`.

## Main declarations
- `code684_covers_of_head_eq_four`, `code684_covers_of_head_eq_five`: covering
  witnesses for first coordinates `4` and `5`.

## Source correspondence
- `main.tex` (`\label{app:code}`),
  `appendix_code.tex`.
-/

public section

namespace Papers.arxiv_2608_19872

private def covBranch4 : CovTree684 :=
  .node (.node (.node (.node (.leaf 0x17d430d6a5925139daa45) (.cov 76) (.leaf
  0xb2eda838888c15ced5) (.leaf 0x35ca11f034942098e15e44473cbdaa0c) (.leaf 0xef899939daa3f) (.cov
  70)) (.cov 70) (.node (.cov 22) (.leaf 0x7591a45739a4ae1b) (.leaf 0x1cd11b2b0d2c45) (.leaf
  0x7961585da58cbdaa45) (.leaf 0x1195b4badac2bb1ddccdd074d5aa45) (.cov 70)) (.node (.leaf
  0x51d6ad4ca845) (.leaf 0x1046e9a25177bd39daa57) (.leaf 0x8f2b036cb1182b54d81e) (.leaf
  0x3a1ac8820c34bde6d5) (.leaf 0x2ec443b9583a0e6ac2dbcb4) (.cov 70)) (.node (.cov 133) (.cov 28)
  (.cov 118) (.leaf 0x8201148d52ba04ea21) (.leaf 0xe595ec77c96b5aa57) (.cov 70)) (.node (.leaf
  0x2865e77bbc45aa45) (.cov 124) (.cov 90) (.cov 100) (.leaf 0x1125f0488b54f060) (.cov 70)))
  (.node (.node (.leaf 0x2a657be9ec8a0c) (.cov 28) (.leaf 0x21a09893defcae0c) (.cov 3) (.cov
  130) (.cov 40)) (.node (.leaf 0x3357c20de6861d2bd4daa45) (.cov 28) (.leaf 0x4b9250575354ae1e)
  (.leaf 0x76092f6ad10ae0c) (.leaf 0x20c3a577b625aa0f) (.cov 70)) (.node (.cov 22) (.cov 28)
  (.leaf 0x2c8c32ba588a1e) (.leaf 0x97bd585085895c8a0c) (.leaf 0x10a950ed7b7c0bc495dec45) (.leaf
  0x342183a7b2bb548a12)) (.node (.cov 112) (.cov 28) (.cov 9) (.leaf 0x4bd661edfde8ae0c) (.leaf
  0x3125785b784e1e) (.leaf 0x23953bd354ae1e)) (.cov 28) (.node (.leaf 0xb01657f4cbd5045) (.cov
  28) (.leaf 0x3b906d42202ec859dfc44ae1e) (.cov 100) (.leaf 0x1f0a705ef9a877c4bd90857) (.leaf
  0x13e7bd84bdaa57))) (.node (.node (.cov 22) (.leaf 0xaaa55904573a1cae30) (.leaf
  0x2c941db2590e45) (.leaf 0x39b52f43f44420c) (.leaf 0x1125502c5f8943c2c8a0f) (.cov 44)) (.node
  (.cov 22) (.leaf 0x4916208576ab008a0f) (.leaf 0x2cd0220bf82b548a0f) (.leaf 0x2096b97b548a0f)
  (.cov 4) (.cov 70)) (.cov 22) (.node (.cov 22) (.leaf 0x9517a317e682bc2d9245) (.leaf
  0x2b03ac8dd85a588a1e) (.leaf 0x792570baa859165e21) (.cov 88) (.leaf
  0x9bc71ba560e845900e85b550e45)) (.node (.cov 22) (.cov 28) (.leaf 0x3a5722d952c21) (.cov 10)
  (.leaf 0xc05785bd88a0f) (.leaf 0x5925c5722b545421)) (.node (.cov 22) (.leaf
  0x1772c8ac40f92bfa65e45) (.leaf 0x10c6088a58b445) (.cov 100) (.cov 31) (.cov 82))) (.node
  (.node (.cov 126) (.leaf 0x6b1ba6fbeb9cae30) (.leaf 0x22ce1ac6a111ba2fbeeda82c3) (.leaf
  0x1849837080f45697e6c960c) (.leaf 0x46140edab518423d6e26fade) (.leaf
  0x13c143d9b8c644beb550e12)) (.node (.leaf 0x15b9bbeb551445) (.leaf
  0x8d9b8572876375cd044966daa57) (.leaf 0x12e57847ad05cdb5586ae) (.cov 136) (.leaf
  0x48d6d13adcdb79aa0f) (.cov 70)) (.node (.cov 22) (.leaf 0x11a5734b0c8a12) (.cov 64) (.leaf
  0xac3402e32b197b0c8a12) (.leaf 0x1bd1ab730c8a12) (.cov 5)) (.node (.leaf
  0xfb4c3096653a9df5bc45) (.leaf 0x2397a94b78ae48) (.leaf 0x5d5208a3cac44dfb0dbc1e) (.leaf
  0x1e4b34e9d0b6c2254a18b0a2266dbc99) (.cov 73) (.leaf 0x4c2388928856be381debb79aa12)) (.node
  (.leaf 0x13a08e49a8c2d695efa45) (.cov 28) (.leaf 0xc8d1a8095d6d958657) (.leaf
  0x6a7b8b99b9795cea21) (.cov 142) (.leaf 0x1910235452c22beb61c12)) (.node (.leaf
  0x7f1594e23f4cbc8a2d) (.leaf 0x941d98447d1d185e2cbbcfa5e57) (.leaf 0x8b164f55a9588d1e5ec3)
  (.cov 100) (.leaf 0x1e8165198477d6b78c024) (.leaf 0xcd564bdaa2ceba7df212))) (.node (.node
  (.leaf 0x4ba9245a0eda3a30) (.cov 15) (.cov 106) (.leaf 0x2304030db529620c) (.leaf
  0xd63463949c4eda8230) (.leaf 0x1ab413da1c6015)) (.node (.leaf 0x4106b4aaf999aa45) (.leaf
  0x3008d76d28ae30) (.leaf 0x1c561b6a55060ad5) (.cov 109) (.leaf
  0x19da8ad8e66558411d8446ad289c0f) (.cov 70)) (.node (.cov 22) (.cov 46) (.leaf
  0x11bb6a0b0d2c45) (.cov 58) (.leaf 0x1499717d1a4d58e7abe45) (.leaf 0x6a850a0b1d857c8a12))
  (.node (.cov 94) (.leaf 0x1c51a47bd474ae30) (.leaf 0xf401506f22fdb474e41e) (.leaf
  0x15e4c66b0ace8ed298cb1) (.leaf 0xa426073175e568ec2dbcb4) (.leaf 0x2bc71a94ddba56b8ec23ad5))
  (.node (.leaf 0x4e89802d7d9292f58e95ebe45) (.cov 28) (.leaf 0x610bd36e0b2d04ae39) (.leaf
  0x339194a2bac4ea21) (.leaf 0x52cb62f1c6be38e05bbd93857) (.leaf 0x1eb64e54b8709bd8385aa57))
  (.node (.leaf 0x59b0afcbdfe45) (.leaf 0x57a853d1bc71cc8dd84bcae30) (.leaf
  0x8e3fa08d42225519b697ec28311) (.cov 100) (.leaf 0x1105b03bdd0a8e579eab311cbf6060) (.cov
  143))) (.node (.node (.leaf 0x224fd17ed6bcb6d0df65e45) (.leaf 0xa1acd3d0234b9cae30) (.leaf
  0x2f03ace8644f65076d2f) (.cov 100) (.leaf 0x4c53d8997b496eb4) (.leaf 0x47110292f6aa7d0e7b))
  (.node (.leaf 0x152342256d2f6a9168818) (.leaf 0x88d5a24bcd257) (.leaf 0x2b112812f6ad120a33)
  (.cov 100) (.leaf 0x158894d5bcbd680f) (.cov 70)) (.node (.cov 22) (.cov 34) (.cov 163) (.cov
  100) (.leaf 0x34585ec5bcbcd245) (.leaf 0x29ed5349448a12)) (.node (.leaf 0x6e4a71da9ad25e45)
  (.leaf 0x5f7a5a4bcd257) (.leaf 0x15a872ff62d1201e) (.cov 100) (.cov 59) (.leaf
  0xd7a1a868fc7cbdaa9f)) (.node (.leaf 0x823e57ba4bd6e45) (.cov 28) (.leaf 0x3c07005f6594ea57)
  (.cov 38) (.cov 60) (.leaf 0x34016869f97b54ea57)) (.cov 100))) (.node (.node (.node (.leaf
  0x1913e4d1723ed0cc9cea2) (.cov 76) (.leaf 0xc42a5f03edfd9664e7) (.leaf
  0x41d307adf2c1003e9939e2821) (.cov 101) (.leaf 0x5264d55d294f663)) (.node (.leaf
  0x4c4faa1c89dc880e01229aa36) (.leaf 0x164802e73477bbef1ced5) (.leaf 0x3984165dfb560a33) (.leaf
  0xbb2001c35cddadaa21) (.leaf 0xd61a86a20b24d710e63c4c9aa0f) (.cov 70)) (.node (.leaf
  0x2c0d152448d77d253bcd5b045) (.cov 147) (.leaf 0x1af65dfef26ac3) (.leaf 0x4230a1aed4d56221)
  (.cov 102) (.leaf 0x1cdbca835574a5)) (.node (.leaf 0x359104098dfd4ca803) (.leaf
  0xd177de5eac448) (.cov 148) (.leaf 0xb52c1f1bfc33cd3221) (.leaf 0x1852f0fb10dd994d61678)
  (.leaf 0xaa620172b0a9e1035574a5)) (.node (.leaf 0x134323810053c95954a21) (.leaf
  0x1a9bc2bd954a21) (.cov 118) (.cov 10) (.leaf 0x1df2994d54a21) (.cov 54)) (.node (.leaf
  0x22022a459f4dddf278) (.cov 124) (.leaf 0x13d777c9e0b409) (.leaf 0xb2352d4787cddd7421) (.cov
  39) (.cov 61))) (.node (.node (.leaf 0xc5bfc4c51b07b) (.leaf 0x5f7acac51ce57) (.cov 148) (.cov
  91) (.cov 130) (.cov 40)) (.node (.leaf 0x8b102f1a844a9efdb08a) (.leaf 0x5322780bd6552657)
  (.cov 148) (.leaf 0x35e1098dfdae2821) (.leaf 0xa924b587adfe269a0f) (.leaf
  0xb535cc523dfbe4f642)) (.node (.cov 71) (.leaf 0x11bbccade8d257) (.cov 148) (.cov 87) (.leaf
  0x18441bff1cd610d8) (.leaf 0x1e246308c441dfc21b07b)) (.cov 148) (.node (.leaf
  0x7c171eae0dfd4db021) (.cov 28) (.cov 148) (.cov 10) (.leaf 0x299892beff5a21) (.leaf
  0x3e6c9bf2bb854a21)) (.node (.leaf 0x4f9dfd4db0a8) (.cov 134) (.cov 148) (.leaf
  0x1ead52f8a655f221) (.leaf 0x5911a9eed0ac4be50878) (.cov 82))) (.node (.node (.leaf
  0x8e44d12346bd481c5922fa5f221) (.leaf 0x3d15589f43286855b9df221) (.leaf 0x36bbfcc3e4b421)
  (.cov 10) (.leaf 0x3d1899942df20f) (.cov 82)) (.node (.leaf 0xb27ef4a288a0f) (.leaf
  0x650b2f910dad800f) (.leaf 0x37f6b10be4b40f) (.cov 10) (.cov 4) (.cov 82)) (.node (.cov 22)
  (.leaf 0x190472ce52ed6122be4d221) (.leaf 0x369afbf22a58b421) (.cov 10) (.leaf
  0x78a98f99ac2c8a0f) (.cov 82)) (.node (.leaf 0x130f9dfd4c4203) (.leaf 0x26004c9b13e49021)
  (.cov 148) (.cov 10) (.cov 88) (.cov 82)) (.cov 10) (.cov 82)) (.node (.node (.leaf
  0x1700a2644bebf11463) (.leaf 0x7a256b1548c7398cde48) (.leaf
  0x15a7a371286513d6261f0cba0b0f7e63) (.leaf 0x336638a2649621) (.leaf 0x1d344c6faf87a996275a63)
  (.cov 32)) (.node (.cov 45) (.leaf 0xca55237bb074a1d88ccde011448) (.leaf
  0x61df043add1931bfcdab91433) (.cov 136) (.leaf 0x622339ba6eb5140f) (.leaf
  0xd65b01d5c7cb551463)) (.node (.leaf 0x34d288c16464d04761b611445) (.leaf 0x58159ae11de30d1a48)
  (.cov 64) (.leaf 0x4611ed4c3cdac53221) (.leaf 0x17889adb74d634c3) (.leaf
  0xdf436dbd731be58612)) (.node (.leaf 0x110411d4ca289003) (.cov 23) (.cov 148) (.cov 50) (.leaf
  0xd908e51ad85b793248) (.leaf 0x2b10278048931be53248)) (.node (.leaf
  0x7c18a75e8df6461a9823a2b5a21) (.leaf 0x17602d92510d2beb49021) (.leaf 0x10d4730d30f8666feca21)
  (.cov 10) (.cov 142) (.leaf 0x1310e31b854a21)) (.node (.leaf 0x12e8e2604062457a5f22d) (.leaf
  0x2ff959f5ddf248) (.leaf 0x19698dfbe5865a) (.leaf 0xb51293d9b97be53221) (.leaf
  0x1768cc29305f7ceb4f024) (.cov 82))) (.node (.node (.leaf 0x3f9607a2918b6a2f8ee868203) (.leaf
  0xca380c831016d77d01c0235ce30) (.cov 106) (.leaf 0x176981e8c4f402a0c516221) (.leaf
  0xdf3e09b0a1f00a687a0a6268332) (.leaf 0x282f9709ecc615)) (.node (.leaf
  0x640655ea95034044c04751403) (.cov 127) (.leaf 0xca40449c5c08cdfe028233) (.leaf
  0x5322780a55ad6221) (.leaf 0x9b2c5ab1002c05349c0f) (.leaf 0xa491051d80e7cf2dc2d5)) (.node
  (.leaf 0x117d0896c57d6203) (.cov 46) (.leaf 0x9a00a5632a0b0d628d) (.cov 58) (.leaf
  0x1dc9b5e8500a80d79ae79628d) (.leaf 0xfd6a25cd0f970f2d628d)) (.node (.cov 0) (.leaf
  0x1908dc05889003) (.cov 148) (.leaf 0x8ec658a644203) (.leaf 0x9829675c09b074d310c5dfc761603)
  (.leaf 0x47440e1e5efee203)) (.node (.leaf 0x15e99fa2a52b8eb844203) (.leaf
  0x7665148474695dc221) (.leaf 0x3e07365a0cb1c221) (.cov 10) (.leaf
  0x10c8525f7cb607502684dd6a71c221) (.cov 74)) (.node (.leaf 0x23be97cf2dfe03) (.leaf
  0x396f9cae02ee8d) (.leaf 0x4f081fd41e5efdf25a) (.leaf 0xf45d93c987cb3d6221) (.leaf
  0x9e279fc02ca5d8b2832ff2df278) (.cov 82))) (.node (.node (.cov 138) (.leaf 0x1663a1b1409ce69)
  (.leaf 0x197c41e8742e98c4ec89edfe868233) (.leaf 0x1ead5a1f7cbe2821) (.leaf
  0xb6a00f8d032c4d3664d2) (.leaf 0x29029a14fbe4f663)) (.node (.leaf 0x334ee3403805a1a6a286618)
  (.leaf 0x5f7780b1534d233) (.cov 16) (.leaf 0xd1efb5d346621) (.cov 110) (.leaf
  0x3946820e3a9af9ea3553e33)) (.node (.leaf 0xc2584d2bd52d0b60d245) (.cov 34) (.leaf
  0x11b39cb96044c1b0cd233) (.leaf 0xf78cad49e97ac4d221) (.leaf
  0x2cd348e284c63220580ca1444074d69a69) (.leaf 0x1a05853c64627ca7cd251)) (.node (.leaf
  0xdfd882e538ee86a603) (.cov 117) (.cov 148) (.leaf 0x93def97efd3221) (.leaf
  0x621bbbf85d8a9ab4) (.leaf 0x280813062c7efdf29f)) (.node (.leaf
  0x69526bada389e3405ec9613a016e821) (.leaf 0x5211ee67434d884206) (.leaf 0x299bf785946621) (.cov
  10) (.leaf 0x161579a2c9bed6d356e21) (.leaf 0x7f310cac8b67ca953e21)) (.node (.leaf
  0x2c8b1fda197be5c89f) (.leaf 0x4177cabe53e69) (.leaf 0xee5e20f7a7cb433) (.cov 100) (.leaf
  0x340cb40b697be53e78) (.cov 52)))) (.node (.node (.node (.leaf 0x347c57e288f636) (.cov 76)
  (.cov 118) (.leaf 0x741f765e2f68f64b) (.leaf 0x21789b2cc9ce3f) (.cov 40)) (.node (.cov 17)
  (.leaf 0xcba46ade91a36) (.cov 118) (.leaf 0x208b197b44ab2e6daa36) (.leaf 0xfb591785b546c0f)
  (.cov 70)) (.node (.leaf 0x3055232c29c67aa82348a36) (.cov 46) (.cov 118) (.cov 157) (.leaf
  0x6bb56e9ad42168d) (.cov 111)) (.node (.leaf 0x35912a7658e9521636) (.cov 125) (.cov 118)
  (.leaf 0x7111986bd59616f3) (.cov 88) (.leaf 0x10b5c81149656af16707b)) (.cov 118) (.node (.leaf
  0xf4cb6554691c836) (.cov 124) (.cov 118) (.leaf 0x71f1011efbbd97492f) (.leaf 0x3490bbbd94f024)
  (.leaf 0x33549c56ad41747b))) (.node (.cov 40) (.node (.leaf 0x2a7235ede8cc36) (.cov 125)
  (.leaf 0x8b2f03b7aa024a0832b2c8dd47b) (.leaf 0xb5459588c3fa4a143507170944105c8f367b) (.leaf
  0x106997a85e24f60f) (.cov 40)) (.node (.leaf 0x17aa846b60f645) (.cov 46) (.leaf
  0x65c8965dfe9d1a7b) (.leaf 0xb9dabd2c51a7b) (.leaf 0x3c76ebd42d1a7b) (.cov 40)) (.cov 125)
  (.node (.leaf 0x1ed862337d7aa9af55057) (.cov 28) (.cov 118) (.leaf 0x1495c22bd94ba21) (.leaf
  0x16d02f7d078985bd93857) (.cov 40)) (.node (.cov 55) (.cov 125) (.leaf
  0x3591c56a059fbef8b2aa37e7b) (.leaf 0x85231c6ce547be5e7b) (.leaf 0x1de6f0bc4aa10824) (.cov
  40))) (.node (.node (.leaf 0x59238524603bd23585bf0f645) (.leaf 0x3e0950b73b251a7b) (.cov 135)
  (.leaf 0x12e7da1a2798859ec9621) (.cov 88) (.cov 40)) (.node (.leaf 0x3d27e859146c0f) (.leaf
  0x32ec985b011a0f) (.leaf 0x48b05988bd96160f) (.leaf 0x460d7376be145e160f) (.cov 4) (.leaf
  0x1046b2385be4f60f)) (.node (.cov 22) (.cov 46) (.leaf 0x21783b2b0d2c45) (.leaf
  0x3850b46b6d6221) (.cov 88) (.leaf 0xb6ac0a10b46d40f645)) (.cov 88) (.node (.leaf
  0xfa652b70acb0b22fa67621) (.leaf 0x3850b2bd584206) (.cov 118) (.cov 10) (.cov 88) (.leaf
  0x3850bb2be45421)) (.node (.cov 162) (.leaf 0x193d3777cc2d928d) (.leaf 0x4f1541de985e61f25a)
  (.leaf 0xbb7be169e97fa5f221) (.cov 88) (.cov 82))) (.node (.node (.cov 83) (.leaf
  0xdee77e234f64b) (.leaf 0x118c3a0bf0f64b) (.cov 24) (.leaf 0x2dd893dbf09624) (.cov 40)) (.node
  (.leaf 0x1f5188acdbf0cc36) (.leaf 0x65b273d732482c0e3d1b846d423996ec4a1ae6ef48d) (.leaf
  0x74b2d184acdd9586ae) (.cov 136) (.leaf 0x1346b1785eb4480f) (.leaf 0xad3112883d4ae357367b))
  (.node (.leaf 0xd51a11b73f18645) (.cov 46) (.cov 64) (.leaf 0x1319bed30d1a4b) (.cov 121)
  (.leaf 0x1d9851135950b730d1a12)) (.node (.leaf 0x28a44025b6508cbd54e3afc) (.cov 125) (.leaf
  0x9847a31977a85efecac3) (.leaf 0x3218a8ccdc2d324b) (.cov 88) (.leaf
  0x30f224f07008f86456e1a4abd42e707b)) (.node (.leaf 0xac44167361489be434462002eb6cafc) (.leaf
  0x35a8dbd594ae06) (.cov 118) (.leaf 0xfb2b260b823cdd949621) (.cov 142) (.leaf
  0x641f7222b0a69e05b2eb61c7b)) (.node (.leaf 0x3d2fc543905a24) (.leaf 0xb34868bd5de7c24) (.leaf
  0xcbdda7afbb2d1d8624) (.leaf 0x2ec9846429f62ccdcbc9624) (.cov 11) (.leaf
  0x230bd6deb2e7a6e37ca7cf624))) (.node (.node (.leaf 0x6a7ba0bf11a66) (.cov 46) (.cov 106)
  (.leaf 0xa72c5f69ba0a34f64b) (.leaf 0x1b6164aa0a711a7b) (.cov 40)) (.node (.cov 33) (.cov 46)
  (.leaf 0x4581d65335051a39) (.leaf 0xa025c6b9b58d291a66) (.leaf 0x2169c332349c0f) (.leaf
  0xd55826c6b23ea1ed1a66)) (.cov 46) (.node (.cov 94) (.cov 46) (.leaf 0x37f6b7ab2d051a39)
  (.leaf 0x18d7a8ec2d628d) (.cov 88) (.leaf 0x1c17a85c751a7b)) (.node (.leaf 0x6440b1d332711a39)
  (.cov 46) (.cov 18) (.leaf 0x1382802994ac39e12356221) (.cov 51) (.leaf 0x2807b70a711a39))
  (.node (.leaf 0x2c25cfff4aa11a66) (.cov 46) (.leaf 0x7c26f6a9eb2d051a39) (.leaf
  0x2ecbb53bf93c7a97b3d628d) (.leaf 0x5f8b4735e8385a353824) (.leaf 0xf958053969b4fec11a7b)))
  (.node (.node (.leaf 0x1d3b2574a40a4654bdc355ebf1c87b) (.leaf 0x813ec957a73a34f606) (.leaf
  0x478cba798c1d96827b) (.leaf 0x89ad519407d817a6e3f7cbcf64b) (.leaf
  0x2d80b2e4deb299316942f127b) (.cov 40)) (.node (.leaf 0xbcc2919d41b390cc18) (.leaf
  0x10132c29cc69ea5e91a06) (.leaf 0x65eb516478d68005ea60eca33) (.leaf
  0x38d648c341d13dd4cdfbe892f) (.leaf 0xd61eb04688bd36160f) (.cov 155)) (.node (.leaf
  0x5053f67a6357260cd245) (.cov 34) (.cov 128) (.leaf 0xa7a79848ded60d6269) (.leaf
  0xa60169f6e46e0e1669) (.leaf 0x3b28dea27cd251)) (.node (.leaf 0x5c0bb9bd54e3ae4) (.cov 125)
  (.leaf 0x23983dfdeaca90) (.leaf 0x26e7a62a313c68bd7be5f0b) (.cov 88) (.leaf 0x3a90bc7a7e707b))
  (.node (.leaf 0xac388574ce865725d2ca06) (.cov 1) (.cov 118) (.leaf 0x25fefb29d44206) (.leaf
  0x53047ad85add3806) (.leaf 0x436e69fb2f50f606)) (.node (.cov 75) (.leaf 0x1c97a4fcbd1a06)
  (.leaf 0x1df65f7cbdc89f) (.cov 100) (.leaf 0x1a077ef4fcbdc824) (.cov 52)))) (.node (.node
  (.cov 76) (.node (.leaf 0x6512b9d420ea9b54fc36) (.cov 76) (.leaf 0x1be192feca0e73b560a09)
  (.leaf 0x7610d3cb0cde19ced5) (.leaf 0x9a09f2d9b9c9c0f) (.cov 70)) (.node (.leaf
  0x1a64a06a9e53a9b9cd245) (.cov 34) (.leaf 0x1af04c373e9cd209) (.leaf 0x1341d911181ac339d6269)
  (.leaf 0x14f1f098880e9ac69ce69) (.leaf 0x161506ab9d3e69)) (.node (.cov 112) (.cov 76) (.leaf
  0x30c6cdfd952009) (.cov 129) (.leaf 0x1273bdc0d70ba9e19ce27) (.leaf 0x853b09ae353c339daa9f))
  (.node (.leaf 0x1ac8e14f9a80040832573a9d9676e7) (.cov 76) (.cov 118) (.leaf
  0x7cacf6573e190221) (.cov 165) (.leaf 0x158296573b554a9f)) (.node (.leaf 0xf75dea67df4b9d3e09)
  (.cov 76) (.cov 2) (.leaf 0x2d18697a7c7809) (.leaf 0x5dec8f873a7cf009) (.cov 52))) (.node
  (.node (.cov 112) (.cov 76) (.leaf 0x37fc8d3e26827b) (.leaf 0x6fb4d898a5a0f60c) (.cov 130)
  (.cov 40)) (.node (.cov 112) (.leaf 0x4f16f297a6024cd257) (.leaf
  0x179411a04c084939acf04d3efea6ea) (.leaf 0x25cd14389958400e05b99a9852e66ed153) (.leaf
  0x7324883b313d4c9c0f) (.leaf 0xa9cdc1c9f91b54f642)) (.node (.cov 112) (.cov 34) (.cov 140)
  (.leaf 0x61420b9a7b454d6269) (.leaf 0x6caf3e3d3c68d227) (.leaf 0x231f07ba9e9d3e69)) (.cov 112)
  (.node (.cov 112) (.cov 28) (.leaf 0x479a984ccf06feca57) (.leaf 0x434d057b454cba21) (.leaf
  0x6b61a57e754dec27) (.leaf 0x149534f9ee1c57)) (.node (.cov 112) (.leaf 0x7795b439cd257) (.leaf
  0xecd168a9e9d3e09) (.cov 119) (.leaf 0x1ee1583b7c9fb4212a627) (.cov 52))) (.node (.node (.leaf
  0x1d3b3f7a5ce45) (.cov 56) (.leaf 0x3e8c41d41cc721ceab) (.leaf 0x25cda3eac0d01473aafa221)
  (.leaf 0x6b0d10bc4b9d560f) (.leaf 0xc4ab4fa1cf615)) (.node (.cov 41) (.cov 63) (.leaf
  0x3c936150438d913c5904300fc0f) (.leaf 0x6a674c010dacfc0f) (.cov 4) (.leaf 0x1064ad56027cfc0f))
  (.node (.cov 22) (.cov 34) (.leaf 0x6097f2661a58d245) (.leaf 0x7992a456dac4d221) (.leaf
  0xa5a78fb1a859a48a0f) (.leaf 0x2c01d267ca7cd245)) (.node (.cov 112) (.leaf 0x4701cc073b255669)
  (.leaf 0x6155468290e84c1d009f72e9e85efd2072) (.leaf 0xf2eaa387d85e1aa621) (.cov 88) (.leaf
  0x25cbc200a2fcd00ea9c2df29f)) (.node (.cov 104) (.leaf 0x2aeacc02bcecd221) (.leaf
  0xe95d017e95b2b327621) (.cov 10) (.leaf 0x86aa89a21d6cee160f) (.leaf 0x352c90e4fbe45421))
  (.node (.cov 162) (.leaf 0x651560e7cb9d3e69) (.leaf 0x1de97ca7cb409) (.leaf 0x30b2ff4be53e21)
  (.leaf 0xd06085be53e0f) (.cov 52))) (.node (.node (.leaf 0x892f1169e3e9a36444bed4df8e7) (.cov
  76) (.leaf 0x1a6943e51894fbe450598c3) (.leaf 0x16e32fb3d0ef8f855566dce4b) (.leaf
  0xf8471ae76b712e7) (.leaf 0xc45610d0e4f9ecc615)) (.node (.leaf 0x7625cd04d223ed5b1ccdd4d147e)
  (.leaf 0x13d248393c6e76ecdce69) (.leaf 0xec579c6c9b3cdb3186ae) (.cov 136) (.cov 144) (.leaf
  0x57a38c414cdd71aa9f)) (.node (.leaf 0x436a6d78d30cd245) (.cov 34) (.cov 64) (.leaf
  0x799979b8d30d6269) (.cov 93) (.leaf 0x3e0891a34c398612)) (.node (.cov 112) (.leaf
  0x1cf5334dea5248) (.leaf 0x6e9a21bbf6630d2072) (.leaf 0x10a104a0e24ac366ea699) (.leaf
  0x3931b3e742dbc27) (.leaf 0x68131c73537a9dc61c9f)) (.node (.leaf 0xf4399f7ced6cee1ccc) (.leaf
  0x275ad8739cd257) (.cov 67) (.leaf 0xb0473313119e76b61c21) (.cov 142) (.cov 89)) (.node (.leaf
  0x435fc5e220edf67da9fa53e2d) (.leaf 0x194975de50f89f39d3e69) (.leaf 0xf8972b61a5961d1d3e09)
  (.leaf 0xc2c659c08f7cbd3e3c) (.leaf 0x1060e04518585f8d73b5a24) (.cov 52))) (.node (.node
  (.leaf 0x3907d38d785f418ed4dce15) (.cov 76) (.cov 106) (.leaf 0x59e9220557413c3ba0ac5ce15)
  (.leaf 0x3649ec4b9c9c15) (.cov 6)) (.node (.leaf 0x448501d25769f8cc4e) (.cov 78) (.leaf
  0x6687032a4994fa0ea0f21da4e) (.leaf 0xc2d499c9ecdbb5624e) (.cov 25) (.leaf 0x1ab7176a7c9c15))
  (.node (.leaf 0xedb5e4d5f8ed4cd245) (.cov 34) (.leaf 0x3054158b0ce469) (.cov 58) (.leaf
  0x8e359371acf2c51a4e) (.leaf 0x1626946dc53e15)) (.node (.cov 94) (.leaf 0x5d91b7a8eb9ce469)
  (.cov 37) (.leaf 0x334c6c35c63a72) (.leaf 0xb0b718ed4c9c27) (.cov 122)) (.node (.leaf
  0x4d9a0ac02b9bf9184d1054e771d) (.leaf 0xd6471c0ed46b9cd257) (.leaf 0x4d9f3912cb2d059839)
  (.leaf 0xcd2325cc52b278774095eb0b9853a1356221) (.leaf 0xec586239d0df96b5384e) (.leaf
  0x4d100a53671875c53e15)) (.node (.leaf 0x8c01020fbe9a9c75fe9f) (.leaf 0x2eeed46b9d3e69) (.leaf
  0x7f3e11e3be45053e09) (.leaf 0x112f67ac53e3c) (.leaf 0xd64311c5811820285f7c2c136e6460393e4e)
  (.cov 52))) (.node (.node (.leaf 0xfb1d852a67dd0b9d3e69) (.cov 34) (.leaf
  0x941902077c873a7d2069) (.leaf 0x683df2f34b9d3e3c) (.leaf 0xc7658973b493e69) (.cov 52)) (.node
  (.leaf 0xec19681cc0e3f1a53e18) (.cov 34) (.leaf 0x50dd8e94827cd233) (.leaf 0xc91f4434cbd3e3c)
  (.leaf 0x3471069a6a7c9c0f) (.cov 52)) (.cov 34) (.node (.cov 112) (.cov 34) (.cov 47) (.leaf
  0x2146997a7d203c) (.leaf 0x4325d0b4fa40d227) (.cov 52)) (.node (.leaf
  0x21a8f2b035cc209ddd13e69) (.cov 34) (.leaf 0x10d193c25c386627d2069) (.leaf 0x25e9ff79d4d221)
  (.leaf 0x3117368c3441f2d6add3e69) (.cov 52)) (.cov 52))) (.node (.node (.node (.cov 53) (.cov
  76) (.leaf 0x203dd6573b0d443f) (.leaf 0x263ef73a89023f) (.cov 20) (.leaf 0x2638973b55443f))
  (.node (.leaf 0xf9139b6ac754418) (.leaf 0x4015b1155bbe6dced5) (.leaf 0x16565287beea61b555c6c)
  (.cov 136) (.leaf 0x66e08e61fe25aa0f) (.cov 70)) (.node (.leaf 0x54a691deea898645) (.cov 158)
  (.cov 64) (.leaf 0x8c34111b5efed66d8681) (.leaf 0x85398efe39ae25863f) (.leaf
  0x78ac8118e285604414d41aa51)) (.node (.cov 94) (.leaf 0xc8d4a86526873f763a6c) (.cov 35) (.leaf
  0xa71d79e19026c) (.leaf 0x6a1dd4253c4c76163f) (.leaf 0x3103ec2d49434f14c75aa6c)) (.node (.leaf
  0x1e585748ee494481) (.leaf 0x173294a23e05ab39d0257) (.cov 118) (.cov 42) (.leaf
  0x5d985f2c4d95023f) (.leaf 0xc4309c020b2a95022a)) (.node (.leaf 0x54a21e9f7c75fea2) (.cov 124)
  (.leaf 0x18711f7ddeca09) (.cov 164) (.leaf 0xb24299cd4bbe24f03f) (.leaf
  0xce281dd84a1bbb55749f))) (.node (.cov 130) (.node (.leaf 0x1db44907139ba9c75d418) (.leaf
  0x5da0bc589cdba92657) (.cov 77) (.cov 136) (.cov 130) (.leaf 0x11c6aa495b9b91ba8f642)) (.node
  (.leaf 0x2f23a68a9b618645) (.leaf 0x3c68dc4b0cd257) (.cov 64) (.leaf 0xee369afeff1c2186b1)
  (.cov 130) (.leaf 0xee3537cc33df8f1251)) (.node (.cov 94) (.cov 125) (.cov 148) (.leaf
  0x26227bfc4deaa71d) (.cov 130) (.leaf 0x1d3bfc4ce23a7b)) (.node (.leaf 0xfe50e25eaa7a9dd23a57)
  (.cov 28) (.cov 159) (.leaf 0x554e99bc495cba21) (.cov 130) (.leaf 0xd627aaa57f01ef122a))
  (.node (.leaf 0x3e1af89f4d4e3aa8) (.leaf 0x338d1efbbe56f457) (.leaf 0xf11593cadf06ff12c3)
  (.cov 164) (.cov 130) (.leaf 0x18bbb3f99defc4a7df27b))) (.node (.node (.leaf
  0x574400e435487de951476b245) (.leaf 0x19159ab39d566f) (.leaf 0x7c0392a3ecc62682c3) (.leaf
  0x338179bf7eaab221) (.cov 130) (.cov 114)) (.node (.leaf 0x42913e93f114300f) (.leaf
  0xec64220dcd4d4a4a14aa0bd59800f) (.leaf 0x197c41102eeacdb0d5c0f) (.cov 136) (.cov 4) (.leaf
  0x22106b7597cb54540f)) (.node (.cov 22) (.leaf 0xe658143528deeb0cd245) (.cov 64) (.leaf
  0x3de45cdb6d6221) (.leaf 0x1899a1a0a1e3cf42c8a0f) (.leaf 0x554d159619448a2a)) (.node (.cov 94)
  (.leaf 0x2adaa94c7616c9) (.leaf 0x56a81170b61eaa3a6c) (.cov 141) (.cov 88) (.leaf
  0x4dc1daa85c75f22a)) (.node (.leaf 0x1fd749dc745421) (.cov 113) (.leaf 0x358c587e0b2d585421)
  (.cov 10) (.leaf 0x3bf0bd6e24540f) (.cov 13)) (.node (.cov 162) (.leaf 0x2c88053e9ab5de7cf9)
  (.leaf 0x113de5ff4be5865a) (.cov 164) (.leaf 0x1653de93042df20f) (.cov 82))) (.node (.node
  (.leaf 0x1eaa4fc61c75446f) (.cov 36) (.cov 64) (.cov 136) (.cov 130) (.leaf
  0x627590dac9ecde63)) (.cov 136) (.cov 64) (.node (.cov 94) (.cov 98) (.cov 64) (.cov 136)
  (.leaf 0x3538985c75bcc3) (.leaf 0x375305523cf55a11cdca63ac3)) (.node (.leaf
  0xa114ab4ac17cddd23ac3) (.leaf 0x731a2c847d6ca58657) (.cov 64) (.cov 136) (.cov 142) (.leaf
  0x37159a988d6c39862a)) (.node (.leaf 0xd2a5efcdcf9fe2d) (.cov 105) (.cov 64) (.cov 136) (.leaf
  0x3f81d9bc4cf98624) (.leaf 0x5811bb4bb36ad9f30df29f))) (.node (.node (.cov 94) (.leaf
  0x283898e9bdce30) (.cov 106) (.leaf 0x1fc2fced63127acdc759eb1) (.cov 130) (.leaf
  0x10d59c4d04f615)) (.node (.cov 94) (.leaf 0x2b4dcedcde023a8d) (.leaf 0x1c42eeacdc7586ae)
  (.cov 136) (.leaf 0x1191dcf6249c0f) (.leaf 0x2791855702b711ca20e6e3ad5)) (.node (.cov 94)
  (.cov 46) (.cov 64) (.cov 58) (.cov 137) (.leaf 0x1dc8e8a5a99e61ac51a51)) (.cov 94) (.node
  (.cov 94) (.leaf 0x2e691351316029400e2fe9b02a363a57) (.leaf 0x1e8a4d6c3f0595e039) (.leaf
  0xadef8eb3d0221) (.leaf 0x4289badc4e7a3a9c) (.leaf 0x38052c85095a3136d410475c22a)) (.node
  (.cov 84) (.leaf 0x5e65d7767c75fe8d) (.leaf 0x440e3ef7fc759ec3) (.cov 68) (.leaf
  0x1f19ec4c75fecf) (.leaf 0x27b1d7fbe59e9f))) (.node (.node (.leaf 0x779e87cc2ba4754418) (.leaf
  0x27bef8139cde69) (.leaf 0x340f864f0f7e2682c3) (.cov 164) (.cov 130) (.leaf
  0x74c29eface253e51)) (.node (.cov 7) (.leaf 0x1dc9ea79cc5634fbf3618) (.leaf
  0x66de0ea5730c6618) (.cov 136) (.leaf 0x3be1589cdd34300f) (.leaf 0xd0d5ea27ca218)) (.node
  (.leaf 0xba5498669f7914a218) (.cov 34) (.cov 64) (.cov 164) (.leaf 0x3bd6def61e24d251) (.cov
  26)) (.node (.cov 94) (.leaf 0x641c08f6294dea3a69) (.leaf 0x619c6c9ef486fde06c) (.cov 164)
  (.leaf 0x13c0ef1477343ef7c2f12b4) (.leaf 0x1fa680bc29deb3f7e3d3e51)) (.node (.cov 123) (.leaf
  0x23869ba3c0ae06) (.cov 79) (.cov 164) (.leaf 0x50029a3df9d78626e8b7) (.leaf
  0xba3c0ad644ffbca22a)) (.cov 164))) (.node (.node (.node (.leaf 0x32069603ef4b9d4454) (.cov
  76) (.cov 106) (.leaf 0x44ca77779f45ceb1) (.leaf 0x4c9a83fd6e25ce0f) (.leaf
  0x10561776af16827b)) (.node (.leaf 0xca2c44eb12444f4b546c0f) (.cov 124) (.leaf
  0x22ca6ba0c15aa0f) (.leaf 0x49083597779ac5aa0f) (.cov 4) (.cov 70)) (.node (.leaf
  0x1164be9bbac4a81b) (.cov 8) (.leaf 0x230ab65a0b0d621b) (.cov 58) (.leaf 0x35b7758cd4360f)
  (.leaf 0xf23d23280e66ad41621b)) (.node (.cov 27) (.cov 124) (.leaf 0x1141b2bccd854) (.cov 80)
  (.leaf 0x20f10f32a6b6160f) (.leaf 0xc5ac0d777c7b55e654)) (.node (.leaf 0xb041e9d6e4aca54)
  (.cov 124) (.cov 118) (.leaf 0x2eef3d6ac4ba21) (.cov 142) (.leaf 0xb0489e841adbbd95aaa5))
  (.cov 124)) (.node (.node (.leaf 0x6b94e260e5ee26827b) (.leaf 0x2a81a89de8f65ca0c092657) (.cov
  106) (.leaf 0x3b3514e8ac4f60c) (.cov 130) (.cov 40)) (.node (.leaf 0xad9f50753f4a4c840f) (.cov
  48) (.leaf 0x1ac3d15b7eeaa0a4c840f) (.leaf 0x159079b2ea4c840f) (.cov 4) (.cov 21)) (.node
  (.leaf 0xa62cf4d4db045) (.leaf 0xb8b1499a4ae1b) (.leaf 0x608d05c221e9181ad3d0586b1) (.cov 58)
  (.leaf 0x54a15e3d6e25080f) (.leaf 0x5760e562203af28cc5f59af400d2c4f642)) (.node (.cov 112)
  (.cov 125) (.cov 148) (.leaf 0x4c19d0753635e9625d) (.leaf 0x2a7adc4c2d080f) (.leaf
  0x2a78f9c6fcf642)) (.node (.leaf 0x59e9a9eb4ba57) (.cov 28) (.leaf 0x71adb2d04ba57) (.cov 30)
  (.cov 142) (.leaf 0x6fa81ad3d974ae42)) (.node (.cov 162) (.cov 124) (.leaf
  0x25c08efe2220f8a0ddf7e84) (.leaf 0x7a071599c2097ac5085d) (.cov 43) (.leaf 0x3d377c63e4f642)))
  (.node (.node (.cov 162) (.leaf 0xd102e8b9d560f) (.cov 106) (.cov 154) (.cov 4) (.leaf
  0x83d1a0be4f60f)) (.cov 4) (.node (.cov 22) (.leaf 0x1b777229a4360f) (.leaf 0x162c34b5048a0f)
  (.cov 58) (.cov 4) (.leaf 0x30a4ab17cfa48a0f)) (.node (.cov 162) (.leaf 0x230897af4b26160f)
  (.leaf 0x802771cf8646b18a44f4d06160f) (.leaf 0x1e7d158c2d8c0f) (.cov 4) (.leaf
  0x1053de9c7c2df20f)) (.node (.cov 162) (.leaf 0x248537710fa75a0f) (.leaf 0xb9ad10d96820f)
  (.cov 10) (.cov 4) (.leaf 0x590838c10be4540f)) (.cov 162)) (.node (.node (.leaf
  0xa944fa71053d6d05f82d) (.leaf 0x942305f41d6c09ce6f) (.cov 106) (.leaf 0x314f5ade8e6e824b)
  (.cov 142) (.leaf 0x7dbe1a86ea0eb4f663)) (.node (.leaf 0x1255cf4eb5140f) (.leaf
  0x34041a977ae6b5260f) (.leaf 0x2b94761eb6820f) (.cov 136) (.cov 4) (.cov 115)) (.node (.leaf
  0x502a5ad61fa48a2d) (.leaf 0x2ee8d61ac4d21b) (.cov 64) (.cov 58) (.cov 142) (.leaf
  0x2335c58eb58612)) (.node (.leaf 0x3ec891df4d4ca82d) (.leaf 0x203adbd5de5248) (.leaf
  0x18bbfa3eb682c3) (.leaf 0x215adcdb196299) (.cov 142) (.leaf
  0x2611c53a93c88376a32c08e110763f5b5c)) (.cov 142) (.node (.cov 14) (.cov 124) (.cov 108)
  (.leaf 0x3dfadbbd1e5e2d) (.cov 142) (.leaf 0xc55cf4be53e2d))) (.node (.cov 106) (.node (.leaf
  0xb119e95899a820f) (.leaf 0x194354176a4d1a0f) (.cov 106) (.cov 58) (.cov 4) (.leaf
  0x3595ca0b54840f)) (.cov 58) (.node (.cov 94) (.leaf 0x23b77bd505628d) (.cov 106) (.cov 58)
  (.leaf 0x23ab1d6c2d8c0f) (.leaf 0x5da6f1db8d058cb1)) (.node (.leaf 0x44158a620d6d0658b1)
  (.leaf 0xb941d6c816257) (.cov 99) (.cov 58) (.cov 142) (.leaf 0x159c220d6d0658b1)) (.node
  (.cov 162) (.cov 124) (.cov 106) (.cov 58) (.leaf 0x67447adf4ac5080f) (.leaf
  0xf83919e97cd05629f))) (.node (.node (.leaf 0x47ca7b9d0d0604d2) (.cov 85) (.cov 106) (.leaf
  0xc71a076208174682b1) (.cov 69) (.leaf 0x1d024fe3e827b)) (.node (.leaf
  0x548fb5b8e1969889f4ee4300f) (.leaf 0x23035778124cd20f) (.leaf
  0x56e99016a1e4d043494131c9e0b8ce820f) (.leaf 0xe86b13d9ba27be5e0f) (.cov 4) (.leaf
  0x3e1249fae354840f)) (.node (.leaf 0x406a49eaf35ca650f4ac4d245) (.cov 34) (.leaf
  0xc83541c1b0d6269) (.cov 58) (.leaf 0x10a1123298d2d6ac4d20f) (.leaf 0x62c1d8f58a7cd251))
  (.node (.cov 146) (.leaf 0x5823c358fbd5de0469) (.leaf 0xb33cee6f29ea0eff1e90) (.leaf
  0x1d3a02007429e6b3c7cbd8cb1) (.leaf 0x3ca81b96963d680f) (.cov 132)) (.node (.leaf
  0x5491c883a15aecd1d6ee6e920) (.cov 95) (.leaf 0x9e107bb04d1b2d0658f0) (.leaf 0x25f20589d4ba21)
  (.cov 142) (.leaf 0x11c0ec5b44e8b0d6e3e409f)) (.node (.cov 162) (.cov 124) (.leaf
  0x5dc1141f7d1e5e9f) (.cov 100) (.leaf 0x3d2d2d6a7d080f) (.cov 52))))

private def covBranch5 : CovTree684 :=
  .node (.node (.node (.node (.cov 53) (.leaf 0x3f845f63e9939d4430) (.leaf
  0x591a8452a0bdb4c9446c) (.leaf 0x358bdf611a24c9440c) (.cov 101) (.leaf 0x435ccd5d82890e12))
  (.node (.cov 17) (.leaf 0xa123aff225682d11aa36) (.cov 86) (.cov 107) (.leaf
  0x458fb05f95116836) (.cov 70)) (.node (.leaf 0x2546ca2afb608a12) (.leaf
  0x2f6954611eaae6de5403612) (.leaf 0x3b5082a58d812) (.leaf 0x95f5c1d421aed5428812) (.leaf
  0x7654677d7a873d509aad26412) (.cov 5)) (.node (.leaf 0x324545a288d836) (.leaf
  0x1046eb1650c850d84a6561aad0d848) (.cov 35) (.leaf 0x3b2f3c3319686c) (.cov 59) (.leaf
  0x360d55a540d812)) (.node (.cov 133) (.leaf 0xee2903435c955a4057) (.leaf 0xe3251ff97820a6c)
  (.leaf 0x1ea6a17143f2c95110275) (.cov 165) (.leaf 0x286ab926ad414a12)) (.node (.leaf
  0x4a1dca6b3c94454436) (.leaf 0x756625908e52aab3d8692ef11) (.cov 90) (.leaf
  0x62f0a086a284b2b3a24bf6111) (.leaf 0x6b115a1e0c024) (.cov 143))) (.node (.node (.leaf
  0xd54f7d6c2f5440c) (.leaf 0x3718f13bcf432955430c0ae0c) (.leaf 0x1e865eb08879666bf03ab6c0c)
  (.cov 3) (.leaf 0x5f07d327b625680c) (.leaf 0xa12b2ccf614d821c240c)) (.node (.leaf
  0x208652348966a16c510fc36) (.leaf 0x410ce3208afc82b30eba92657) (.cov 77) (.cov 107) (.leaf
  0x4891daf6bfc710560ebd9d4b4) (.leaf 0x5d6daed5216c1d412)) (.node (.cov 71) (.leaf
  0xced792bafaaa4bc4e92395db012) (.leaf 0x7523cb3e06c2583c12) (.leaf 0x2d0d8a2420240c) (.leaf
  0xaf3da0ee95a78db012) (.cov 5)) (.node (.leaf 0x5091286e96c54d681e) (.leaf 0x3765048bd2d0ae1e)
  (.cov 9) (.leaf 0x2d0c60f511680c) (.cov 59) (.leaf 0x50dd3b05a4e03c12)) (.node (.leaf
  0x2f8b33fa9dd25cc9361ec57) (.cov 28) (.cov 159) (.leaf 0x1d25db43d8ae0c) (.cov 81) (.leaf
  0x21b16f62bec21c12)) (.node (.leaf 0x7aacc59df2ce504611d85a1b0a8) (.leaf 0x490bdea0bd8656d057)
  (.leaf 0x656888ba8b41e) (.cov 119) (.leaf 0x268eef6d82d0c024) (.cov 143))) (.node (.node
  (.leaf 0x125441f822a2bebf10e45) (.leaf 0x17d155d590e30) (.leaf 0x89b6cc2590e5a) (.cov 154)
  (.leaf 0x9508965a223992d10e60) (.cov 44)) (.node (.cov 41) (.leaf 0x1d8471a9586411ab302887e)
  (.leaf 0x121089f83b4482ba8b433) (.cov 107) (.leaf 0x8208f3a59302d0fc0f) (.leaf
  0xbfb0c6510fc12)) (.node (.cov 22) (.leaf 0x33a5f92d3d7e86ab2588a12) (.cov 49) (.leaf
  0x1af4316784dba22588a12) (.leaf 0x1650d9e302588a12) (.cov 5)) (.node (.leaf
  0x1b4c2582aa8823c951e53be54a86590ead0fc45) (.leaf 0x3e97cd6565a5599248) (.leaf
  0xbeb44b1b0b41e) (.leaf 0xbe47c2a191e1dd55118cb4) (.cov 59) (.leaf 0xc75561a5fd86310e12))
  (.node (.leaf 0x2ad929d9fb8445) (.cov 113) (.leaf 0x14e196bd0c56ab7092c5a) (.cov 149) (.leaf
  0x55b9a7d7b7c96860) (.leaf 0x2adb0c64390e12)) (.node (.leaf 0xb14e7e307a4b445) (.leaf
  0xe09f45f10ab6c0c05a) (.cov 29) (.leaf 0x77b0b4510c05a) (.cov 31) (.cov 131))) (.node (.node
  (.cov 83) (.leaf 0x75942fcbe9bc9012) (.leaf 0x179acc45925759420bdb5f5f812) (.leaf
  0x143447e12c240c) (.leaf 0x3454224becc9f812) (.cov 5)) (.node (.leaf 0x2b542fc1b510fc12)
  (.leaf 0xbf459588635193b2087d375109012) (.leaf 0x51ab6ae82ba86612) (.cov 107) (.leaf
  0x6bcbede5a0928812) (.cov 5)) (.cov 5) (.node (.leaf 0x14335bf0a644beb789012) (.cov 23) (.leaf
  0x759d2de241b03c12) (.leaf 0x168c64cd109012) (.cov 59) (.cov 5)) (.node (.leaf
  0x1031675b9aa1c9439f812) (.leaf 0x3501641562bc389012) (.leaf 0x3755bcd35a3c8ec2193321c12)
  (.leaf 0x3756ca02395b5efb87510ea12) (.leaf 0x1ecb4e74396e12) (.cov 5)) (.node (.leaf
  0x8824d83f05a12) (.leaf 0x2865f883ec5824d84f89012) (.leaf 0x21a32748b27a5f888936012) (.leaf
  0xbfb0125a28812) (.cov 11) (.cov 5))) (.node (.node (.leaf 0x33b7dafbf14430) (.cov 15) (.cov
  145) (.leaf 0x614a636c2880c) (.leaf 0x2f85f05b776db05a67a6430) (.cov 143)) (.node (.leaf
  0x7f2b1434aa21f8cc36) (.leaf 0x10456194adb0a5511da30) (.leaf 0xd42344d8415d433) (.cov 107)
  (.leaf 0x22c14ec5a2d8bfb0a567a884e) (.cov 143)) (.node (.cov 116) (.leaf
  0x1438da55ae1aafec11a12) (.leaf 0x3bfecafec12c12) (.leaf 0x2bf4a636c28812) (.cov 137) (.cov
  5)) (.node (.leaf 0x2bf1d5a6c18c03) (.leaf 0x35827798e3768602d83189030) (.leaf
  0x12ab4481c8d81e) (.cov 65) (.cov 59) (.cov 143)) (.node (.leaf
  0xaaacce056a4a848835e0c7070110164b615f) (.leaf 0x7423ec1d94990558ae30) (.leaf
  0xcb009d13659967836039) (.leaf 0x1eb4ad85118c75) (.leaf 0x21bb0cf2dd689c) (.cov 143)) (.cov
  143)) (.node (.node (.leaf 0x36a2f0b8446a0b7e51168a2) (.leaf 0x371596d205a5120430) (.leaf
  0x77d42b4db2428833) (.cov 107) (.cov 59) (.leaf 0xa12f05017b0a22d10e12)) (.cov 107) (.node
  (.leaf 0x35f5fa23608a12) (.leaf 0x35d1e695a7b28812) (.cov 163) (.cov 107) (.cov 59) (.cov 5))
  (.cov 59) (.node (.leaf 0x4675445bdd24075) (.cov 95) (.leaf 0x2c8440be0a2480ea33) (.cov 38)
  (.cov 59) (.leaf 0x168b7d8510ea12)) (.node (.leaf 0x165c823d85125eb4) (.leaf
  0x45964ac23d85125eb4) (.leaf 0x3beb4d8510b433) (.cov 100) (.cov 59) (.cov 143)))) (.node
  (.node (.cov 101) (.node (.cov 17) (.leaf 0x1d248de6006c33) (.cov 16) (.leaf
  0x83b50faa1b5d106c33) (.cov 101) (.leaf 0x72943326aae86c33)) (.node (.cov 71) (.cov 147)
  (.leaf 0x1486c9acc8b433) (.leaf 0x287da9acca10d8) (.cov 101) (.cov 111)) (.node (.leaf
  0x1b06c2a1206c03) (.cov 23) (.cov 35) (.leaf 0xb33263264d848) (.cov 101) (.leaf
  0x3518b505d4c8d848)) (.node (.leaf 0x682e7f2996494436) (.leaf 0x241bcab2966448) (.leaf
  0x14a6cf04c8b433) (.leaf 0x385f2992950221) (.cov 101) (.cov 54)) (.node (.leaf
  0xf42ea68a26c168f036) (.leaf 0x8e205abbcc97448) (.cov 29) (.leaf 0x9a3153008995a0f05a) (.cov
  39) (.cov 61))) (.node (.node (.cov 71) (.leaf 0x248f59599451b048) (.leaf 0x41cf5e0993a8b433)
  (.cov 91) (.cov 101) (.leaf 0x11e65078a360f663)) (.node (.cov 71) (.leaf 0xb5555b195243a92633)
  (.cov 16) (.leaf 0x13114b5c21d433) (.leaf 0x582092913d60e596c4c9d433) (.leaf
  0x381b09291ba88433)) (.cov 71) (.node (.cov 71) (.cov 23) (.cov 148) (.leaf 0x1d314b43193248)
  (.leaf 0x37f325a3609027) (.leaf 0xf874c1e62c53d3804c11dfce1b048)) (.node (.cov 71) (.leaf
  0xb206c558ae48) (.cov 159) (.leaf 0x7c6d51484360ba21) (.leaf 0xefe0f94c9ecd8) (.leaf
  0x1ca3d16423e06c439c2a5)) (.node (.cov 71) (.cov 134) (.cov 29) (.cov 119) (.leaf
  0x8381d4ed82d210f024) (.leaf 0x1d3cbc66c1b05a))) (.node (.node (.leaf 0x144d8d0cc8fc5a) (.leaf
  0xe6350beacd72d4c95648) (.cov 29) (.cov 154) (.cov 101) (.leaf 0xaa0a705ae7a7cf450e5a)) (.node
  (.cov 41) (.leaf 0x2acc03f600b433) (.cov 16) (.cov 120) (.leaf 0x5fc9b17991f8b40f) (.leaf
  0xada194820b59f8b433)) (.node (.cov 71) (.leaf 0xcec7d9011de559b048) (.cov 29) (.leaf
  0x160dbe8b60b421) (.leaf 0x11f3d079acc9b05a) (.leaf 0xb5507ce31b012)) (.node (.leaf
  0x224405a6c1f89003) (.cov 23) (.cov 29) (.leaf 0x2cec62d2649021) (.leaf
  0x2188fb0cd0fa5f8596a6448) (.leaf 0x19088e0d853020c6169f248)) (.node (.leaf 0xa7d1566c1f8b421)
  (.cov 113) (.cov 29) (.cov 10) (.leaf 0x149f46556e14c8b421) (.leaf 0x645a873845421)) (.cov
  29)) (.node (.node (.cov 83) (.cov 23) (.leaf 0x2605c11efa24d70d244c8b433) (.leaf
  0x112638a2649648) (.cov 101) (.cov 32)) (.node (.cov 45) (.cov 23) (.cov 16) (.leaf
  0x16b629660f444c9211433) (.leaf 0x22cb82c8d4228a244c86624) (.leaf 0x2b88a244386612)) (.node
  (.cov 71) (.cov 23) (.leaf 0x16b770d2430c6612) (.leaf 0x2550e26c2843609012) (.leaf
  0x20f6e993609012) (.cov 5)) (.cov 23) (.node (.leaf 0x9d47dc059100099611873611448) (.cov 23)
  (.leaf 0x1ad844887330b433) (.leaf 0x2c846cee0872649021) (.leaf 0x22af54c083e5ad871226424)
  (.cov 89)) (.node (.leaf 0x59e625a243605a24) (.cov 23) (.cov 29) (.leaf 0x405a245a13224) (.cov
  11) (.leaf 0xc65a873e49012))) (.node (.node (.leaf 0x2bc441032965442f993634203) (.leaf
  0x5519405d814c04c89030) (.leaf 0x1ac5fb6a0cc8b433) (.leaf 0x1caa1a3ace2f6bd016098e8c5264c6)
  (.cov 101) (.leaf 0xc5190be1bb0e5b84c615)) (.node (.leaf 0xcc7e19e006c03) (.cov 127) (.cov 16)
  (.leaf 0x6bc6b80b5d118c33) (.leaf 0x762bcb39ea693a6433) (.leaf 0xa045c3428ece5e01c233)) (.node
  (.cov 71) (.leaf 0x1619ec03611a48) (.leaf 0x2ebfeee0ee96c678b433) (.leaf
  0x1315900ad508cf3618cb1) (.cov 137) (.leaf 0x43519b0e5b85b012)) (.node (.cov 0) (.cov 23)
  (.leaf 0xb433363189003) (.cov 65) (.leaf 0xaf479ae38b4993189003) (.leaf 0x2e428e1b8b189003))
  (.node (.leaf 0x26d127032d7a57f18f8e18a4710385b003) (.leaf 0xec4db154856ab601c248) (.leaf
  0x23e39f0384b433) (.leaf 0x131c338b232e1319c221) (.leaf 0x7aa80eeb6efcae1a4df9679c29c) (.cov
  74)) (.node (.leaf 0xca3618a5ae5ec1fe03) (.leaf 0xcabb1afcbd816b0048) (.cov 29) (.leaf
  0x3b8c931cbd85a18c5a) (.leaf 0x7f17c659e99168f024) (.cov 143))) (.node (.node (.cov 138)
  (.leaf 0x58891a19940a4033) (.cov 16) (.leaf 0x9747c2d014c11cb307995122833) (.cov 101) (.leaf
  0xb0c4d722e0a0463f0dd0cc8c633)) (.cov 16) (.node (.cov 71) (.leaf 0x4829848b16f0d233) (.cov
  16) (.leaf 0x682cdaa26116c5121033) (.leaf 0x19e3441da2596c4d66433) (.leaf
  0x550d0b9479671d07a81446612)) (.node (.leaf 0x14c6ab4d0d889003) (.cov 23) (.cov 16) (.leaf
  0x4816468b4245118c33) (.cov 59) (.leaf 0xa64c521625a1231e33)) (.node (.leaf
  0xe817707c6aa35ba6864033) (.cov 95) (.cov 16) (.leaf 0xf88162744901d46621) (.leaf
  0x81a2b4f95364033) (.leaf 0x7c4405990439c233)) (.node (.leaf 0xee176c7b93c3bd0b90b433) (.leaf
  0xd0017774cb1480b433) (.cov 16) (.leaf 0x6bdc768a21687833) (.leaf 0x3469ab42d1e06624) (.leaf
  0x7cf2f603b5d27cb433)))) (.node (.node (.node (.cov 17) (.leaf 0xf532d23f14436) (.leaf
  0x47327e288d836) (.leaf 0x17c27e2889636) (.cov 101) (.cov 111)) (.cov 17) (.cov 111) (.node
  (.cov 17) (.leaf 0x62aceaba4a81b09036) (.cov 35) (.leaf 0x619675079b18d836) (.leaf
  0x143505a1b06c24) (.cov 111)) (.node (.cov 17) (.leaf 0x34950f970aac06) (.cov 118) (.cov 149)
  (.cov 165) (.cov 111)) (.node (.cov 17) (.cov 139) (.leaf 0xef65360d84809) (.leaf
  0x1dd43c2a85a06c24) (.cov 11) (.cov 111))) (.node (.node (.cov 62) (.leaf
  0x2f7552c0bf10a11aa301605bd2f5f87b) (.leaf 0x8f026214259cc3f1d47b) (.leaf 0x389147e1ec960c)
  (.leaf 0x1eedb327e6257a24) (.cov 40)) (.node (.cov 17) (.leaf 0x4dd783291ba92636) (.cov 77)
  (.leaf 0x2b065c2b448dd436) (.leaf 0x9b8c9ea4d7545c6c24) (.cov 96)) (.node (.cov 71) (.leaf
  0x12211e52aa9202af08e11bd541b08d) (.leaf 0x20e67230e0f48f11af0b211f0541d4d8) (.leaf
  0x3a495dae154210d8) (.leaf 0x67b10b3a85b9b024) (.cov 111)) (.node (.leaf 0xdf284fb53544e17a36)
  (.cov 125) (.leaf 0x59167e0483a8d81e) (.leaf 0x3f8d48f7ab470a70c6) (.leaf
  0x188b68d6161d5a4e04e24) (.cov 103)) (.node (.leaf 0x912840be06c2a17a36) (.leaf
  0x8fc2bd558ae06) (.cov 159) (.cov 149) (.leaf 0x116249707005f03d93824) (.leaf
  0x7c7175091ce21c7b)) (.node (.cov 55) (.leaf 0x13733b8d0656cada15024) (.leaf
  0xcb7de02d5a15024) (.cov 119) (.cov 11) (.leaf 0x47296891ce15024))) (.node (.node (.cov 83)
  (.leaf 0xbc2ab3f192ab) (.cov 135) (.cov 149) (.leaf 0x2ab17e14c9f824) (.leaf
  0x250521bc5a86310e7b)) (.node (.cov 17) (.leaf 0x8fc28bd58fc36) (.leaf 0x331172d3a86c33) (.cov
  149) (.cov 92) (.leaf 0xf5d4c648cfc36)) (.node (.leaf 0x32846a07e933f08a36) (.leaf
  0x2fc8f50ab709928d) (.leaf 0x8983cc5412c5a) (.cov 149) (.leaf 0x1f750e15ba2e24) (.cov 111))
  (.node (.leaf 0xe13f1426564c2cfc36) (.cov 66) (.leaf 0x78a418b0b64e60d85a) (.cov 149) (.cov
  88) (.leaf 0x1af3ec8b18c5e14e216c9)) (.cov 149) (.node (.leaf 0xb4a83f3906c24) (.leaf
  0xc748e3e15599224) (.cov 29) (.cov 149) (.cov 11) (.cov 131))) (.node (.cov 83) (.node (.cov
  17) (.leaf 0x13dadd56fe4a243f06c24) (.leaf 0x45a8cae750d86624) (.leaf 0x2db447e12c6c24) (.cov
  11) (.leaf 0x495091c39f812)) (.node (.cov 83) (.leaf 0x435f84aa82349012) (.leaf
  0x19624b73f18612) (.leaf 0x56add50123f09612) (.cov 11) (.cov 5)) (.node (.cov 83) (.cov 23)
  (.leaf 0x40d964a6465ec83548120d824) (.leaf 0x37591c2242649624) (.cov 11) (.leaf
  0x1ac95509c4389012)) (.node (.cov 83) (.leaf 0x137c2ab3f04806) (.leaf 0xafc665947224) (.cov
  149) (.cov 11) (.cov 89)) (.cov 11)) (.node (.node (.cov 83) (.leaf
  0x1318f8e0479da0321cc651aa35f830) (.leaf 0x3a45fc8cc6da8239) (.leaf 0x187a2cee13f18c4b) (.leaf
  0xb6935439e993f13824) (.leaf 0x280fce2ec0f615)) (.node (.cov 17) (.leaf 0x4711c0a32c0234cc36)
  (.leaf 0x8c2c9375e39751986c33) (.leaf 0xa22399dc263528cc36) (.leaf 0x138668b9386c24) (.leaf
  0x39423b8525a87da848ccc36)) (.node (.leaf 0x6bedf5f7e234cc36) (.cov 46) (.leaf
  0x14508a3f2f40c1d411a39) (.leaf 0x769f6c6e1541628d) (.cov 137) (.cov 111)) (.node (.leaf
  0xfe5391ccd707e3186c03) (.leaf 0xe08bec265bd3251a48) (.leaf 0x23c02642cec81d363192039) (.cov
  65) (.leaf 0x8e23edac6cf2d13824) (.leaf 0x1c0d63847a85c670c6)) (.node (.leaf
  0x50f0b228c4e1987236) (.leaf 0x47c24e2347206) (.cov 18) (.cov 149) (.cov 51) (.leaf
  0x36150873853839)) (.node (.leaf 0x150667fb906c24) (.leaf 0x176b3acb28657df05fc9b1c2376024)
  (.leaf 0x3869b2f0cb2efe2d6c07224) (.leaf 0x9b1a8e18d4f67f0ad024) (.cov 11) (.cov 143))) (.node
  (.node (.cov 83) (.leaf 0x19786555cc8c90409f806) (.leaf 0x1c402f1e86a1c1a433033) (.leaf
  0xc52c7454223a2709f84b) (.leaf 0xd543327e3496824) (.leaf 0x27ea10298847d4a8715f87b)) (.node
  (.cov 17) (.leaf 0xaa99518231b5106606) (.cov 16) (.cov 107) (.leaf 0x1c6b4a20d86624) (.cov
  155)) (.node (.leaf 0x1a0683285c8925a860dc836) (.leaf 0x64c6e320d7948fd9c1c811a06) (.cov 128)
  (.leaf 0x4610dc7c2a876b0744) (.leaf 0x4d8d62c50b75416824) (.cov 111)) (.node (.leaf
  0xc708e86fc722d12036) (.leaf 0xd51848bd5896806) (.cov 47) (.leaf 0x9b8165c35a23196890) (.cov
  59) (.leaf 0x3a938a863d6890)) (.node (.leaf 0x50bbccb741b709f806) (.cov 1) (.leaf
  0x73e0b2bc06606) (.cov 149) (.leaf 0x384b75a2704806) (.leaf 0xb238eaa9e4dfc717c2a84821c06))
  (.node (.cov 75) (.leaf 0x2f361a18caab2e903904806) (.leaf 0xa1e5d4e90721686624) (.leaf
  0x53c7968a24bdc824) (.cov 11) (.leaf 0x2b2cf0572504fd41c824)))) (.node (.node (.node (.cov 53)
  (.cov 76) (.leaf 0x1cff2514c92009) (.leaf 0x3a3f2b44c9cea2) (.cov 101) (.leaf
  0x21df2514c9ce15)) (.node (.cov 17) (.leaf 0x340681b1f197caaaed6039cfc36) (.leaf
  0x1360aea481f86c09) (.leaf 0x209bf2c3510fc36) (.cov 165) (.leaf 0x514350f9354fc36)) (.node
  (.leaf 0x7c8355093288fc36) (.leaf 0x3e5bca839cd21b) (.leaf 0x196821b21a68f95412009) (.leaf
  0x61a6808f376ad150) (.cov 165) (.cov 111)) (.node (.leaf 0x19166902a288d836) (.leaf
  0x14c4ce7f9618d848) (.cov 35) (.cov 129) (.cov 165) (.leaf 0x166a1f95421c6c)) (.cov 165)
  (.node (.leaf 0x1ddfdf2511f86c09) (.leaf 0x869dcd03bf95ded009) (.cov 2) (.cov 119) (.cov 165)
  (.leaf 0x14350872e93e09))) (.node (.node (.leaf 0x14ed8a9af5447e) (.leaf
  0x178473771f291f0a5a1ceab) (.leaf 0x130f5e0b4721d490) (.cov 119) (.leaf
  0x1a2837ac349a14995a3e427) (.leaf 0x3809ab062875a0f615)) (.node (.cov 41) (.leaf
  0x300d0322b106d04d7524dda7e) (.cov 77) (.cov 119) (.leaf 0x1046aeaf91f89c27) (.leaf
  0x137170e7548cfc42)) (.node (.cov 71) (.leaf 0x5b03e7632aad3da1b069) (.cov 140) (.cov 119)
  (.leaf 0x3a6d068cf469b027) (.leaf 0x4603c1e4b68a8439b012)) (.node (.cov 112) (.leaf
  0x891a21b7aa9a409027) (.cov 47) (.cov 119) (.cov 12) (.leaf 0x76e3539c4392027)) (.node (.leaf
  0x3d40fcd5e4394ea1b4362a67e) (.leaf 0x3d4b9f2b44821c57) (.cov 159) (.cov 119) (.cov 165) (.cov
  89)) (.cov 119)) (.node (.node (.cov 41) (.cov 56) (.leaf 0x1d3d155e60fc5a) (.cov 154) (.leaf
  0xd15ff049a1455fca647e) (.leaf 0x47838c55d64fc15)) (.cov 41) (.node (.cov 41) (.leaf
  0x53d9156932acfc69) (.leaf 0x32e11ceaff82cb4b69cfc5a) (.leaf 0x41e6e8c99b67e) (.leaf
  0x1044d2ff944c0e9367a347e) (.leaf 0x3190ea8498fc12)) (.node (.cov 41) (.leaf 0x180abab324fc48)
  (.cov 47) (.leaf 0x7911c41d1e16ab0c7e) (.leaf 0x185aa9357e90f942cfc27) (.leaf
  0x5614026388a59090b8c3b187e)) (.node (.cov 41) (.cov 113) (.leaf 0xe39a90e1330fc5a) (.cov 149)
  (.cov 165) (.cov 89)) (.node (.cov 41) (.leaf 0xab320778c602acfc5a) (.cov 29) (.cov 119)
  (.leaf 0x530ecef8c2d5a0c024) (.cov 131))) (.node (.node (.cov 83) (.leaf
  0x11f08bf0c55573aacde48) (.leaf 0x47984fce44399890) (.leaf 0x1c1732a83e3b119894211e8c39f84b)
  (.leaf 0xf426b4634a1874c9f824) (.cov 89)) (.node (.cov 41) (.leaf 0x2066e089a36689873b4fc48)
  (.leaf 0x21cae483a99833) (.leaf 0x763170b19192b4239bb443a887e) (.cov 144) (.cov 89)) (.node
  (.leaf 0x870979afc6c498fc12) (.leaf 0x1bba7d9d846e34c389012) (.leaf 0x1a064cc8730d2012) (.leaf
  0x14f92c1f0ac28d5a21c12) (.cov 93) (.cov 5)) (.node (.leaf 0x5c12053010b30a26a9c38fc48) (.cov
  23) (.cov 47) (.leaf 0x21d86b43193248) (.leaf 0x21c90243784e24) (.cov 89)) (.cov 89) (.node
  (.leaf 0xea8479b0eb43f05a24) (.leaf 0xdc59167363e68b443a7c24) (.leaf 0x242d10e2d51c4809) (.cov
  119) (.cov 11) (.cov 89))) (.node (.node (.leaf 0x13132dc1ccbce4288fc15) (.leaf
  0x59d7fc855b9c6015) (.cov 151) (.leaf 0x670edcc4de45a18c15) (.leaf 0x2ab3c7df94c89c15) (.cov
  6)) (.node (.cov 41) (.cov 78) (.leaf 0x39090273b5d433) (.leaf 0x33b0ac6a23b4fc4e) (.cov 25)
  (.leaf 0x62ee29e769f89c15)) (.node (.leaf 0x329c49b5fcf3624c7e) (.leaf
  0x15e586991e1a46e79da69) (.leaf 0x19686935afc8d3e792072) (.leaf 0x3691fe6cf5a18cb1) (.cov 137)
  (.leaf 0x5c71750876c02a12)) (.node (.leaf 0x14ee31d63240e403) (.leaf 0x98049076dc58c48) (.cov
  37) (.cov 65) (.leaf 0x18c72cf2409c27) (.cov 122)) (.node (.leaf
  0x7a0943e0238bf9424d9dc3be47e) (.leaf 0x5b958e00a7df955a40ed) (.leaf 0x23f0ee43312039) (.leaf
  0x6bf0b0ef970ad0c6) (.cov 165) (.cov 89)) (.node (.leaf 0x1946b25388b0b208b46c1fe7e) (.leaf
  0x11f29ca7f0eefe230a6c2d0ed) (.leaf 0x3a47690d85a0b409) (.cov 119) (.leaf 0x17c29f2cf5a09c24)
  (.cov 143))) (.node (.node (.leaf 0x43603435985d3c35d0a41447e) (.leaf 0x2ce630273aad2069)
  (.cov 47) (.leaf 0x2868901f3745203c) (.leaf 0xbe551f543f2993496890) (.leaf
  0xc43208c7f4086872413e15)) (.node (.cov 41) (.leaf 0x13c7ea23b4d233) (.cov 16) (.cov 107)
  (.leaf 0x4c4ef95368833) (.leaf 0x104d144484393e33)) (.node (.leaf 0x14c25dc0d7409ef3240fc69)
  (.cov 34) (.cov 47) (.cov 161) (.leaf 0x9b65e65a6792069) (.leaf 0x21c9f34a40a212)) (.cov 47)
  (.node (.leaf 0x287413b877ca407e) (.cov 95) (.cov 47) (.leaf 0x24144f9240ea3c) (.cov 165)
  (.cov 89)) (.node (.leaf 0x25c2c7227d203c) (.leaf 0xca39a5c0834a7d203c) (.cov 47) (.cov 19)
  (.leaf 0xaed09f041a3cbf21e2416824) (.cov 52)))) (.node (.node (.cov 53) (.node (.cov 17)
  (.leaf 0x2addd75288d836) (.cov 35) (.leaf 0xfad48175288d836) (.leaf 0x1666c752887e36) (.leaf
  0x52ea6aa88d836)) (.node (.cov 53) (.cov 158) (.cov 35) (.leaf 0x23daa8289026c) (.cov 137)
  (.cov 111)) (.cov 35) (.node (.cov 53) (.cov 113) (.cov 35) (.cov 42) (.cov 165) (.leaf
  0x145e0a8204d82a)) (.node (.cov 53) (.leaf 0x7f04101a49f5dd446c) (.cov 35) (.leaf
  0x3e11da2ec3b67a89026c) (.leaf 0x7c87f32511e0d824) (.leaf 0x1a8bac6541446c))) (.node (.node
  (.cov 53) (.leaf 0x35b98f589ab3a9446f) (.cov 77) (.leaf 0xf5d1755a1440c) (.cov 130) (.leaf
  0x3c189acba9447b)) (.cov 77) (.node (.cov 71) (.leaf 0x6220fddab679d4d8) (.cov 77) (.leaf
  0x101e3cf421d4d8) (.cov 137) (.leaf 0xa60ed8f1ba8a212)) (.node (.leaf 0x166d8a9ba9446c) (.leaf
  0x15b53e0ab3a8d848) (.cov 35) (.leaf 0xbc291ed01dd53a98c6c) (.leaf 0x78fc0eacf2d0d827) (.leaf
  0x9dc5d608e11f04e1d46c)) (.cov 159) (.node (.leaf 0x5ea5687536150a2) (.leaf
  0x23e560808f3be0ab5a27cea) (.cov 77) (.cov 119) (.leaf 0x2d1e3756250824) (.leaf
  0x7f1e823b0f0632d0ea))) (.node (.node (.cov 53) (.cov 113) (.leaf 0x7d98acba8d85a) (.cov 154)
  (.leaf 0x77f8359c4cc9443f) (.cov 114)) (.node (.cov 41) (.cov 113) (.cov 77) (.leaf
  0x17943d1d55ae887e) (.leaf 0x1172cafc6a4dab678fc0f) (.leaf 0x706b6eaacd58fc2a)) (.node (.leaf
  0x3fbd156cf499b045) (.cov 113) (.leaf 0x23e061a58d85a) (.leaf 0x3a52a29efe6a0e7dd567aacdb)
  (.cov 137) (.leaf 0x3be2aab540a212)) (.node (.leaf 0x7da3c8e53d5475446c) (.cov 113) (.cov 35)
  (.cov 141) (.leaf 0x98bf0bcf559686c) (.leaf 0x53fbfaaacd58d82a)) (.cov 113) (.node (.leaf
  0x14f56513fcfc5a) (.cov 113) (.cov 29) (.leaf 0x31441efe8f0ad05a) (.leaf 0x3b9afd05acf558c024)
  (.cov 131))) (.node (.node (.cov 53) (.cov 36) (.leaf 0x65c22ae37ba9446c) (.leaf
  0x9811e6c220b37bf1444b) (.leaf 0xcf0461b327e288de24) (.leaf 0x1f86387288de12)) (.node (.leaf
  0x6cfc752891418) (.leaf 0x5fc239b9f3a8de48) (.cov 57) (.cov 136) (.leaf
  0x821abaa7a17cf2bb3624) (.leaf 0x4f4dd9bae3a95c12)) (.node (.leaf 0x11250fc6c30d4412) (.leaf
  0x21ac3ab1bc9012) (.cov 64) (.leaf 0x401ccdc2386cf7bead2566d8612) (.cov 137) (.cov 5)) (.node
  (.leaf 0x3f0a61151474d848) (.cov 23) (.cov 35) (.leaf 0x615852963264d848) (.leaf
  0x6e1303530486f2d0d824) (.leaf 0xaa895434f871b09012)) (.node (.leaf 0x6bf885d8411ab439f8a2)
  (.cov 113) (.cov 159) (.leaf 0x8cdde0ab70b3681) (.leaf 0x6e3584567adf073aac24) (.cov 89))
  (.node (.leaf 0x1b86aff513f05a24) (.cov 105) (.leaf 0x3c0c32d4f8d824) (.leaf
  0x610d130cff7e6e7c24) (.cov 11) (.leaf 0x3eca024d84fa1c12))) (.node (.node (.cov 53) (.leaf
  0xe63091e026fab6794430) (.leaf 0x25741db3a9446c) (.leaf 0xd4cb534141f33dfcb0637473ca2) (.cov
  137) (.leaf 0x14022e998c73be62d867ab215)) (.node (.leaf 0x525fe7e1b288cc18) (.leaf
  0x6e3585c8e32ab679daea) (.cov 77) (.leaf 0x7042f9ea55119ec6) (.cov 137) (.leaf
  0x7f1063811aae2d5aec196c33cea)) (.cov 137) (.node (.cov 94) (.leaf 0x3faacc88eb18d848) (.cov
  35) (.cov 65) (.cov 137) (.leaf 0x612c11d1f71d84758c6c)) (.node (.leaf 0x2f9eba475fea2) (.cov
  113) (.cov 159) (.leaf 0x7f1ad36e0e133d8c81) (.cov 137) (.leaf 0xf067a569bab439c22a)) (.node
  (.cov 84) (.leaf 0xef9add928cf4f9fecf) (.leaf 0x27bb07fba8d85a) (.cov 68) (.cov 137) (.cov
  143))) (.node (.node (.cov 53) (.leaf 0x11dcd5690409446f) (.leaf 0x71c2ef0363a94433) (.leaf
  0xe082e023ef7f4688a2) (.leaf 0x6241532692d1443f) (.leaf 0x8ba7550bbbdd28f08d654451)) (.node
  (.cov 7) (.leaf 0x28920ab3a86618) (.cov 16) (.cov 107) (.leaf 0x53568a1cf3a86618) (.leaf
  0x56a853c2928ba86618)) (.node (.leaf 0x361df9eba288a218) (.leaf 0x9405f3d20ab774d251) (.leaf
  0x1a022ea487818633) (.leaf 0x10032672856668a267bde51) (.cov 137) (.cov 26)) (.node (.leaf
  0xd890ba4754418) (.leaf 0xd3bf6290558d848) (.cov 35) (.leaf 0x1a0730b4448319686c) (.cov 59)
  (.leaf 0xa7ba45211c7ad12051)) (.node (.cov 123) (.cov 95) (.cov 79) (.leaf
  0x19d5b017c144ba4810275) (.leaf 0x2f20f06796eb4) (.leaf 0x7800b7490558a22a)) (.node (.leaf
  0xcec70a09e7fdd14418) (.leaf 0x13c5911dda0250ab7be7d20) (.leaf 0x47d3de0363a8b433) (.cov 164)
  (.leaf 0x31077194b9425ff7e796824) (.leaf 0xea845fca1c67bd3e51)))) (.node (.node (.node (.cov
  53) (.leaf 0xbcdd208139d441b) (.leaf 0xc51f041e5d1a0cc9446c) (.cov 154) (.cov 101) (.leaf
  0x2bc5d013d434d611a863264a2)) (.node (.cov 17) (.leaf 0x3a6eec59024c6c1b) (.leaf
  0x1e505363a86c33) (.leaf 0xda470cb0af3e8d118c36) (.leaf 0x3d00ed43ea84d64d997c86c0f) (.leaf
  0x291e58cae541aa36)) (.node (.leaf 0x674d6d82a2886c1b) (.cov 8) (.leaf
  0x792546bdf2ccd280a1089b2a01b) (.leaf 0x1b7daa8319621b) (.leaf 0x1dd439ef95426a1b) (.cov 111))
  (.node (.cov 27) (.leaf 0x37177363cca81b) (.cov 35) (.cov 65) (.leaf 0x18df279ad0d854) (.leaf
  0x25c238fc63ccd854)) (.node (.leaf 0x900b035f22a6494436) (.cov 95) (.leaf 0x2092cf9782406c)
  (.leaf 0xc2c82cec6f9709e65d) (.cov 165) (.leaf 0x7a284d7f287632a0a5)) (.node (.leaf
  0x2eea22a6306c2d) (.cov 124) (.leaf 0xef11bbd1cb409) (.leaf 0x2c8b0778c79dded0c6) (.leaf
  0x1ac11f2bba10f024) (.cov 131))) (.node (.node (.leaf 0x68d49d292e8b617aa2) (.leaf
  0x6b95aabdfe8c820493) (.leaf 0x518823295c04f46bf074682ea) (.cov 154) (.leaf
  0x44d6a461f285f623c4cc9a484) (.leaf 0xa7b44f9886b853bf0d43630f642)) (.node (.leaf
  0x6c48978427524cfc36) (.cov 48) (.cov 77) (.leaf 0x20cbb68753192642) (.leaf
  0x48864c549a10840f) (.cov 21)) (.node (.cov 71) (.leaf 0x460458a416c481261b) (.leaf
  0x256f441e76818ba3107a09208f81d4d8) (.leaf 0xb442124db63361625d) (.leaf
  0x16d8f9704c238cc1dd2b0f1b633c84) (.leaf 0x2c20f5021631b012)) (.node (.leaf
  0x11f8e1af7cb3dcd4db054) (.leaf 0x329559bb5d064149de98c48) (.leaf 0x10566ea48318d81e) (.cov
  65) (.leaf 0xf24911c3b3768a3cd6415a3190827) (.leaf 0x10d74bcae11f9c6318c42)) (.node (.leaf
  0xaf49556a42cf0481b05d) (.cov 95) (.cov 159) (.cov 30) (.leaf 0x6b9581d207b7c9085d) (.leaf
  0x6b9e92456c64821c42)) (.node (.leaf 0x18b8cb42a1082d) (.leaf 0x5a18b77906552684) (.leaf
  0xbb156218ca3ba9085a) (.cov 119) (.cov 43) (.cov 131))) (.node (.cov 154) (.node (.cov 41)
  (.leaf 0x404829360630fc0f) (.leaf 0x62afdb55be89f8b40f) (.cov 154) (.cov 4) (.cov 131)) (.node
  (.leaf 0x39b653f4c99b045) (.leaf 0x569d68cc6113a292ab481b61b) (.leaf
  0x2b4440fd023e6be8b6d2c5a) (.cov 72) (.leaf 0x22edad72c910be7d6de7b180f) (.cov 131)) (.node
  (.leaf 0xb01de93f6e71854) (.leaf 0x2fe406bab3258c48) (.leaf 0x8fa403a0ee8b18d85a) (.cov 65)
  (.leaf 0x5f1adbbd185b19680f) (.cov 131)) (.node (.leaf 0x157858c9dd5a407e) (.cov 95) (.leaf
  0xe2586bf0746405a) (.cov 149) (.leaf 0x480fbf2d6f0b180f) (.cov 131)) (.cov 131)) (.node (.node
  (.cov 83) (.leaf 0xada861a2c90408de48) (.leaf 0x3a58459089898a2ce8d1e82fc) (.cov 154) (.leaf
  0xada0c22a1993f1a424) (.leaf 0x3a35c31c39f812)) (.node (.leaf 0xc5d723e8a7e1f86c2d) (.leaf
  0x8c1dac44d56024149c82b848) (.leaf 0x112aeae51dd433) (.leaf 0x921a8455a98cdf4688c6) (.leaf
  0x5186a4dd6d70480f) (.cov 115)) (.node (.leaf 0xa1a3578a6447e3605a12) (.leaf
  0x15b86a30dc2c901203612) (.leaf 0x317ac1977e1aad0d51d8612) (.leaf 0x56d84db238b334d7632c7a212)
  (.leaf 0x1157d9781dadcf092dc12) (.cov 5)) (.node (.leaf 0x2cc22fc63150902d) (.cov 23) (.leaf
  0x299003b0d748b3a14748318d848) (.cov 65) (.leaf 0x13053479aeb60e243796824) (.leaf
  0x53e6f8cae4389012)) (.node (.leaf 0x4675ad87481f82d) (.cov 95) (.leaf 0x28fad964821ccc)
  (.leaf 0x582451d0e636b6405d) (.cov 142) (.cov 89)) (.node (.cov 14) (.leaf 0x203779f4805a24)
  (.cov 108) (.leaf 0x2d0c6e8d1c5a24) (.cov 11) (.cov 131))) (.node (.node (.leaf
  0x7f34561d1a0b19f8a2) (.leaf 0x3458c14e8d060430) (.cov 106) (.cov 65) (.leaf
  0x71e56fba0cc9a4c6) (.leaf 0x58218c570e8d058c15)) (.node (.leaf 0x2b0642ca0249fc4d631f8cc36)
  (.leaf 0x20d54641a76c818c93) (.leaf 0x6bc832c755058c33) (.cov 65) (.leaf 0xc5a6fe3accf3189c0f)
  (.leaf 0x1db0ae6318c42)) (.node (.leaf 0xbd19eafb618cb1) (.leaf 0x1af9e902c51a1b) (.leaf
  0x359ea0cb18cb1) (.cov 58) (.cov 137) (.leaf 0x6c0a0c658e32a012)) (.cov 65) (.node (.leaf
  0x3516383918e4e85835014b240c6) (.cov 95) (.cov 99) (.cov 65) (.leaf 0x241adcf4b18c9c) (.leaf
  0x3598c87481c2c6)) (.node (.leaf 0x6bb0c63fd8c2d) (.leaf 0x167602cc65de40c6) (.leaf
  0xb39add341d84b18c5a) (.cov 65) (.leaf 0x1ac4d8b3180e636c10824) (.cov 131))) (.node (.node
  (.leaf 0x2ba320813f1a4a2) (.cov 85) (.leaf 0x40f1d4181481a433) (.cov 154) (.cov 69) (.leaf
  0x29f8fc648204d2)) (.node (.leaf 0x9019445b91b5106618) (.cov 95) (.cov 16) (.cov 107) (.leaf
  0x106032069535680f) (.leaf 0x1d38cae4808433)) (.node (.leaf 0x4a1f4c8446294f3b8b68ee640d8)
  (.cov 95) (.leaf 0x3a034f2f7ca1ecc1a424033) (.leaf 0x491b650e8c818cb1) (.leaf
  0x23223dc639aeb6cf481a4b4) (.leaf 0x1618fc6540a212)) (.node (.cov 146) (.cov 95) (.cov 47)
  (.cov 65) (.cov 59) (.cov 132)) (.cov 95) (.node (.leaf 0x2380dd8fa35c6481c82d) (.cov 95)
  (.leaf 0x2ec83628b3be9e48480b433) (.leaf 0x3a3ef636325e3c) (.leaf 0x2db70b4903490824) (.cov
  131))))

private theorem checkCovBranch_four_ok : checkCovBranch 4 covBranch4 = true := rfl

private theorem checkCovBranch_five_ok : checkCovBranch 5 covBranch5 = true := rfl

/-- Every word `y : Fin 8 → Fin 6` with `y 0 = 4` lies within Hamming distance `4` of some
codeword in `code684`. -/
theorem code684_covers_of_head_eq_four (y : Fin 8 → Fin 6) (hy : y 0 = 4) :
    ∃ c ∈ code684, hammingDist c y ≤ 4 :=
  checkCovBranch_sound y covBranch4
    ((congrArg Fin.val hy).symm ▸ checkCovBranch_four_ok)

/-- Every word `y : Fin 8 → Fin 6` with `y 0 = 5` lies within Hamming distance `4` of some
codeword in `code684`. -/
theorem code684_covers_of_head_eq_five (y : Fin 8 → Fin 6) (hy : y 0 = 5) :
    ∃ c ∈ code684, hammingDist c y ≤ 4 :=
  checkCovBranch_sound y covBranch5
    ((congrArg Fin.val hy).symm ▸ checkCovBranch_five_ok)

end Papers.arxiv_2608_19872
