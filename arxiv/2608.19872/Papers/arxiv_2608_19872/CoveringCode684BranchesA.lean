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
# Covering Verification Branches 0 and 1 for $K_6(8, 4) \le 166$

Kernel-verified prefix-branching witness trees proving that every word `y : Fin 8 → Fin 6` with
first coordinate `0` or `1` lies within Hamming distance `4` of `code684`.

## Main declarations
- `code684_covers_of_head_eq_zero`, `code684_covers_of_head_eq_one`: covering
  witnesses for first coordinates `0` and `1`.

## Source correspondence
- `main.tex` (`\label{app:code}`),
  `appendix_code.tex`.
-/

public section

namespace Papers.arxiv_2608_19872

private def covBranch0 : CovTree684 :=
  .node (.node (.node (.node (.cov 126) (.leaf 0x3b38911be9bdce30) (.cov 90) (.leaf
  0xe236b0b7d40c44960c) (.leaf 0x1f11355bdf6643f) (.leaf 0x1bbb3c588b550e15)) (.node (.leaf
  0x2fb05c9445aa36) (.leaf 0x2871182bb5aa93) (.cov 86) (.leaf 0xa245645da6ac460a81) (.leaf
  0x8b201d87782c45aab7) (.cov 70)) (.node (.leaf 0xd7b935bed7e2245) (.leaf 0x5f223ddde76a6a1b)
  (.cov 90) (.cov 157) (.cov 102) (.leaf 0x41089116ad414a12)) (.node (.leaf 0x10111c95f4a803)
  (.leaf 0x4b9b8ce0273200ad8e59eeef8b6238be22c9) (.cov 90) (.leaf 0xc525351e626ed61a2281) (.leaf
  0x3bcd5bc1d5a4456e27) (.leaf 0x1be61c889a9eb9c7c45aaa5)) (.node (.cov 133) (.leaf
  0x47d91925ba950257) (.cov 90) (.cov 42) (.cov 60) (.cov 54)) (.cov 90)) (.node (.node (.cov
  126) (.leaf 0x1900c06f26fbe8c0ae0c) (.leaf 0x2f04db6bef22220c) (.cov 3) (.leaf
  0x16f89bebd84e0c) (.leaf 0x24759439ec2a0c)) (.node (.leaf 0x9b65496a105fc5c015f64693) (.cov
  48) (.leaf 0x6a1c0651182ba9261e) (.leaf 0x529ea932ed12460c) (.leaf 0x7f26905d9b391add2627)
  (.cov 96)) (.node (.leaf 0x5c203d54e11bed7db045) (.leaf 0x6420af8680d0444d940efb12657) (.cov
  163) (.leaf 0x287ec2ec21b60c) (.leaf 0x1888cdf3d81d7b4d56e27) (.leaf
  0x6296c6dbe254880b2e0742892ebc8fd812)) (.node (.leaf 0xfe490b9677d13d4c3c03) (.leaf
  0x173d6c92ba4c4e1e) (.cov 9) (.leaf 0x6a66f107a929bada2e8784e0c) (.cov 12) (.leaf
  0x54a4eb808ef9a89291ce04e1e)) (.node (.leaf 0x2680592bebd8ba57) (.cov 28) (.leaf
  0x1ecb7f615c721e) (.cov 30) (.cov 60) (.leaf 0x2489900b77b294ba57)) (.node (.leaf
  0xdbe35780271d48164488bfefaa8) (.leaf 0x40c4d462e0bd061d88e552657) (.cov 90) (.leaf
  0xec265b33a5efeb4176220c) (.leaf 0xf6ebf285c424456e27) (.leaf
  0x1d06113350838b7f651061405c8f6111))) (.node (.node (.cov 126) (.leaf 0x5656d7d559bd0e30)
  (.leaf 0x223c8db6612c87) (.leaf 0x71c41596da1c960c) (.leaf 0x3685f7dacadd0e60) (.cov 44))
  (.node (.leaf 0xac3d1a8b64485dfcc8b59fafa45) (.leaf 0x76b516c95b5b258093) (.leaf
  0x19086073b28c5fb5c460a96) (.cov 120) (.leaf 0xac45d6e4dd9982d60f) (.leaf
  0xec5c50c295991dadaa87)) (.node (.cov 22) (.leaf 0x3b3ec6db252c45) (.cov 49) (.cov 72) (.leaf
  0x3210c606dadd2c45) (.leaf 0x142b2b64b21c8a12)) (.node (.leaf 0xa925614da22df59203) (.cov 66)
  (.leaf 0x23c89ec64c452c1e) (.leaf 0x158431128620f5e3af9494adadb6c9) (.leaf
  0x85a56f8de64ad16e27) (.leaf 0x2210a5991028b6be5c2d4daacb271e87)) (.node (.leaf
  0xfe6d3d6e7109ddf56e45) (.leaf 0x47dea922e0e1482f5bd599257) (.leaf
  0x17c4197a3320881d4b4456e39) (.leaf 0x10c816d9d4ba21) (.cov 60) (.leaf
  0x1ea389d3e088a55bd650e2a)) (.node (.leaf 0x7afd259bec45fe45) (.leaf 0x952cd1b175517c459260)
  (.cov 90) (.leaf 0x17cd7a54b92f6ddae2260) (.cov 31) (.leaf 0xb3117ce310e60))) (.node (.cov
  126) (.node (.cov 126) (.leaf 0x822c8237d49ecdda6f) (.leaf 0x1c3677d82d1e22ae) (.leaf
  0x3755bb3bedae944b) (.cov 144) (.leaf 0x4a20b555a6ebeeceb812)) (.node (.cov 126) (.leaf
  0x8fd7f65f4de12) (.cov 163) (.leaf 0x464b9d7befb09612) (.leaf 0x1ba3444d9df56e12) (.cov 5))
  (.node (.cov 126) (.leaf 0xc92b046fa2694b78de48) (.leaf 0x5f6ba8f3891d2a26a3c45bc1e) (.leaf
  0x17498850d8a5cbeb79324b) (.cov 73) (.leaf 0x1224aac11fae6e6f63efa12)) (.node (.cov 126)
  (.leaf 0x5f3d400e23fb25b9befa57) (.leaf 0x38feca3b316e39) (.leaf 0x4404081beadcba4b) (.cov 60)
  (.leaf 0xe1c1d7872dd4a12)) (.node (.cov 126) (.leaf 0x309604747becfa226f) (.cov 90) (.leaf
  0x31a6e2f8ed6c5ca3cbe224b) (.leaf 0x2cc4d11a3b78c024) (.leaf 0x62d6dd7d8446fa12))) (.node
  (.node (.cov 126) (.cov 15) (.cov 145) (.leaf 0x762184bb6185282a0c) (.leaf
  0xe42de9226db5f46015) (.cov 6)) (.node (.leaf 0x5f6bf4a333fdda03) (.cov 78) (.leaf
  0xaf249fc2f88c15da39) (.cov 109) (.leaf 0x37e9465d9bb56e4e) (.leaf 0x2d54ad83b5aa15)) (.node
  (.cov 116) (.leaf 0x17c327736a38f657dda30) (.cov 163) (.leaf 0x5e6afd29b6b1) (.leaf
  0x1348838765f16026f667a6ab7) (.leaf 0xbae50d857c2a12)) (.node (.cov 0) (.leaf
  0x495848e3876b246003) (.leaf 0x3d9b6390e43c03) (.leaf 0x673211d7cd7f65fcb00ed298c03) (.leaf
  0x314702fcedf1bc1d5bad04e03) (.leaf 0xec3898423b0c7856e203)) (.node (.leaf 0x15a757dafbfc7203)
  (.leaf 0x32136ed5b95c7230) (.cov 18) (.leaf 0x3f9b456106bd48815b974ea39) (.cov 60) (.leaf
  0x4d95abc111cb854a15)) (.node (.cov 84) (.leaf 0x4f405b07fc45da30) (.cov 90) (.leaf
  0x295b097c45fecf) (.leaf 0x70ff5bec22260) (.cov 143))) (.node (.node (.cov 126) (.leaf
  0xdfa1bec096e30) (.cov 163) (.leaf 0x2fb2f5be84960c) (.cov 60) (.leaf 0x3a0bc23595be850e15))
  (.node (.leaf 0x197d9a1bed116e18) (.leaf 0x9d340156eb3a27b1da93) (.cov 163) (.cov 107) (.cov
  60) (.leaf 0xf605d3d2ea248daab7)) (.cov 163) (.node (.leaf 0x320a6b45be86fa03) (.leaf
  0x3d98fb13256eb4) (.cov 163) (.leaf 0x2dc3b2f5a63e8875) (.cov 59) (.cov 132)) (.cov 60) (.node
  (.leaf 0x35f7d7fc45c8b7) (.leaf 0xa1a78933d8fb8d6605f64be22b7) (.cov 90) (.cov 100) (.cov 60)
  (.leaf 0x223b0c7cbd6e9f)))) (.node (.node (.node (.cov 138) (.leaf 0x38f32d0cd54a6f) (.leaf
  0xddc8d0cd664a5) (.leaf 0xc535d0c514a4b) (.cov 101) (.cov 54)) (.node (.leaf 0x32277d0cd46c03)
  (.leaf 0x587b96b76cd54a93) (.leaf 0x76165731152cd60a33) (.cov 120) (.cov 102) (.cov 54)) (.cov
  102) (.node (.cov 0) (.leaf 0x341629ab249003) (.leaf 0x4789990a5366fe6a03) (.leaf
  0x1ac413579a650203) (.cov 102) (.cov 54)) (.cov 54) (.node (.leaf 0x14abad0cd4f003) (.leaf
  0x595d25de2278) (.cov 90) (.leaf 0x5d0230b6b9af6a2278) (.cov 39) (.cov 54))) (.node (.node
  (.cov 138) (.leaf 0x4790456011e948268a24f2a6f) (.leaf 0x1eb4c6e012f2d4d7e46ff4314) (.cov 91)
  (.leaf 0x35d49a1c4cd62827) (.leaf 0x4d14529ecc615)) (.node (.leaf 0x3f9d2d8d0a4d1403) (.cov
  48) (.leaf 0x3b2d64191ba92633) (.cov 120) (.leaf 0x3b83b29b3a6cd52627) (.cov 96)) (.node (.cov
  71) (.leaf 0x37908cacd5b093) (.leaf 0x3d9bfd3cd610d8) (.cov 87) (.cov 102) (.leaf
  0x2d4a62e0534c92ca788c4416c4226aa5)) (.node (.cov 0) (.leaf 0x2604e93b13249003) (.cov 148)
  (.leaf 0x4f6b84264ba03) (.cov 12) (.leaf 0xb838124a513efe4603)) (.node (.leaf
  0xfe0b202a4d8d0a94ba03) (.leaf 0x98059552a4cba57) (.leaf 0x38196b695d91de59f01754a39) (.cov
  30) (.leaf 0x100f65ba94ba27) (.cov 54)) (.node (.leaf 0x9124a69076c6555003) (.cov 134) (.leaf
  0xefa9c3a26cad1e225a) (.leaf 0x7a0813168cadae105d) (.leaf 0x1ae6d7aad924843c6566a27) (.leaf
  0xfe010532a267cf2d74a5))) (.node (.node (.cov 138) (.leaf 0x3436bacb25566f) (.leaf
  0x4a8c828f8d0e62b25a) (.cov 120) (.leaf 0x5f14802c40fad614ace866b32) (.cov 114)) (.cov 120)
  (.node (.leaf 0x3b57990d822e85b603) (.leaf 0x1e5d049548479aef1b6c9) (.leaf
  0x6a83b094820b5b6d2c5a) (.cov 72) (.cov 102) (.leaf 0xeb050416bacbe5b6a5)) (.node (.cov 0)
  (.cov 66) (.leaf 0x31c8f35be04098b5efd9203) (.cov 120) (.leaf 0x1dc1c279ac2d9203) (.leaf
  0x2b36b7ca959203)) (.node (.leaf 0x3436b52cec4203) (.leaf 0x4d1b56b64d594a21) (.leaf
  0x519c16b1ca94b421) (.cov 10) (.leaf 0x1c0809aadd4a21) (.cov 54)) (.node (.leaf
  0x3d2f92d685fe03) (.leaf 0xbfa90bf6bcab25f25a) (.cov 29) (.cov 120) (.leaf 0x2b1357c9e0c05a)
  (.cov 82))) (.node (.node (.cov 126) (.cov 36) (.leaf 0x3654737e84c64b) (.cov 24) (.leaf
  0x1486fd0cd4c64b) (.cov 32)) (.node (.cov 45) (.leaf 0x3676bc03b4de48) (.leaf
  0x129d9b35751d1433) (.cov 120) (.cov 144) (.leaf 0x6e01129a81491a951463)) (.node (.leaf
  0x1b8c5a19adf51403) (.leaf 0x5f0c42b612900594de4d4de48) (.leaf 0x19698250cbb319f651e6ac3)
  (.leaf 0xa40098535ed421324b) (.cov 102) (.leaf 0x1b86e89254d5c014eb98d4a12)) (.node (.cov 0)
  (.cov 23) (.leaf 0xcb6109b7e89a3a649003) (.cov 50) (.leaf 0x1b8953513a649003) (.leaf
  0x129138f31a649003)) (.node (.leaf 0xc8d19fc62d0df51403) (.leaf
  0x2c70d7622c70802b5feab3410294de48) (.leaf 0x37170c459a3b314a39) (.leaf 0xc4a54c9749621)
  (.leaf 0xc3e809438e74d56ea5) (.cov 54)) (.node (.leaf 0x28fa1bebfd1403) (.leaf
  0x3e22147cacf8de48) (.cov 108) (.leaf 0x803116477109744cb820a3dad324b) (.leaf
  0x14c8c8b2626e2ca267a5fd9d1cf024) (.leaf 0x1306e010527af9e5ae94a63))) (.node (.node (.cov 0)
  (.leaf 0x1bc8f800abb46003) (.cov 151) (.leaf 0xfe4c0bf916b8a0574203) (.leaf 0x281c80ae866a03)
  (.cov 6)) (.node (.cov 0) (.cov 78) (.leaf 0x1c180b5bb47203) (.cov 120) (.leaf
  0x22d809abb49c03) (.leaf 0x2d6e10ae01da03)) (.node (.cov 0) (.leaf 0x7708fbcc04d5da03) (.leaf
  0xd7473fa8107e44d47203) (.leaf 0x80b9da8436d6203) (.cov 102) (.leaf 0x3b1c2a5e58566a03)) (.cov
  0) (.node (.cov 0) (.leaf 0x2d58070bb47203) (.cov 18) (.leaf 0x2d9b4a5409744203) (.leaf
  0x16ea54e4d47203) (.cov 54)) (.node (.cov 0) (.leaf 0xdd95e5bfdda03) (.leaf
  0xa5bb223472d3fc7203) (.leaf 0xf73b1605c67f2dfe03) (.leaf 0x71dd8ffe5cd4f003) (.cov 152)))
  (.node (.cov 138) (.node (.cov 138) (.leaf 0x30162a6bb52633) (.cov 16) (.cov 120) (.cov 110)
  (.leaf 0x5fc2fd4b5d364633)) (.node (.cov 138) (.leaf 0x3b191ecde686c469) (.cov 163) (.cov 161)
  (.cov 102) (.leaf 0x14f47685c062f363e6a51)) (.node (.cov 0) (.cov 117) (.leaf
  0x11e1d261901db16852003) (.leaf 0x2e011916bb16853203) (.leaf 0x2c54d5be866a03) (.cov 132))
  (.node (.cov 138) (.leaf 0x2c52052e856e06) (.leaf 0xe3e86c9ec528e5e033) (.leaf
  0x130a5409d4ba21) (.cov 60) (.cov 54)) (.node (.cov 138) (.leaf
  0x13c82b55188f4cd1a907605016574362) (.leaf 0x1e5d0a79dfec88d1cb433) (.leaf 0x2d8dbe6d0dae5e3c)
  (.leaf 0x1f14dd0cd56e78) (.leaf 0x1fda1c7ae94a9f)))) (.node (.node (.node (.leaf
  0x8b8a7a7e2889636) (.leaf 0xbc3d29143a437b9d924b) (.leaf 0x97da88f16ca39) (.cov 24) (.leaf
  0x38b3599768963f) (.cov 150)) (.node (.cov 17) (.leaf 0x5926cd4e9c13481a64c8d2636) (.leaf
  0x56d9623a382c8c7236) (.cov 157) (.leaf 0x5b471dad9cd62e36) (.cov 96)) (.cov 157) (.node
  (.leaf 0x28b153c995c66b253fa4438ed1506c03) (.cov 66) (.leaf 0x223dab29b19239) (.cov 157)
  (.leaf 0x1da3b92a6ea464cd61627) (.leaf 0x35f16703891e3d92a5)) (.node (.leaf
  0x48b896552e487236) (.leaf 0x94ada452d947206) (.cov 18) (.cov 42) (.leaf 0x94a59aadd3839)
  (.cov 54)) (.node (.leaf 0x5a488bfdc836) (.cov 139) (.cov 90) (.cov 157) (.leaf
  0x14f134c66b16ed444f024) (.leaf 0x38ba488d4174a5))) (.node (.node (.cov 62) (.leaf
  0x5e8166f91b24f64b) (.leaf 0x699d24be46624639) (.cov 24) (.leaf 0x1366e91f1e6e0b5e92cf627)
  (.cov 40)) (.cov 96) (.node (.leaf 0x23095da91b617aa8) (.leaf 0x77035da91b25268d) (.leaf
  0x95a7f676a4639) (.cov 157) (.leaf 0x5e5afe3ed5ba6a27) (.cov 96)) (.node (.leaf
  0x47095535ec8d5003) (.cov 66) (.leaf 0xa323e46c99c0e44e1e) (.leaf 0xf44bed4e0ba27) (.cov 12)
  (.cov 96)) (.node (.leaf 0xa935d6c9b5e9764639) (.leaf 0xa4411ceaa5d6495c7206) (.cov 18) (.cov
  30) (.leaf 0x1ec9c2eadc7227) (.cov 96)) (.node (.cov 55) (.leaf 0x7f231077acac8d9293) (.leaf
  0x764b311a3aa24639) (.leaf 0x26ea8ed48cba4b) (.leaf 0x9b256526f23542104e24) (.cov 96))) (.node
  (.node (.leaf 0x92af555a1bebf1924b) (.cov 66) (.cov 135) (.cov 24) (.leaf
  0xd92187d988bc2d924b) (.cov 114)) (.node (.leaf 0x70615238b9f8cc36) (.cov 66) (.leaf
  0x3d798b5c5d9239) (.cov 120) (.cov 92) (.cov 96)) (.node (.leaf 0x38fb4959336d9245) (.cov 66)
  (.leaf 0x28d98f636d9239) (.cov 72) (.leaf 0x3b517b742db6c9) (.leaf 0x19257adf038ed48db6c9))
  (.cov 66) (.node (.leaf 0x369167d5b48852029df099239) (.cov 66) (.cov 18) (.cov 149) (.leaf
  0x193c28badd3839) (.leaf 0x3852352b24722a)) (.node (.leaf 0x5f2d42c3e928460264bfdc8a8) (.cov
  66) (.leaf 0xbf1164d1cb439) (.leaf 0xf845b8cb8cee136d924b) (.leaf 0x41806db1785b24c024) (.leaf
  0x38214c648df2c9))) (.node (.cov 24) (.node (.leaf 0x59b391bf09636) (.leaf 0xdfb349c8d924b)
  (.leaf 0x6a4bd9c8d5c39) (.cov 24) (.cov 144) (.cov 96)) (.node (.leaf 0x464d14e89b7769f84b)
  (.leaf 0x10f1c5b834daed3251a4b) (.leaf 0x118c3ed60e8e39) (.cov 24) (.cov 121) (.leaf
  0xe3d7da91d409612)) (.node (.leaf 0x224464b7e5f59203) (.cov 66) (.leaf
  0x304cbc72626e2325d1d9239) (.cov 24) (.leaf 0x71310b25b784e24) (.leaf 0x1eb1f0a9c48d924b))
  (.node (.leaf 0x32d165cd959190237e5f49639) (.leaf 0x86a30466f25b247206) (.cov 18) (.cov 24)
  (.leaf 0x148b725a707224) (.leaf 0x1fa11640521c629192d4a39)) (.node (.leaf 0x6a4b7fb905a24)
  (.leaf 0x440df479f3249624) (.cov 108) (.cov 24) (.cov 11) (.leaf 0xdca49bb21f6a7a3c8c9624)))
  (.node (.node (.leaf 0x1985fc8bebfc7203) (.leaf 0x48896ed1cb246015) (.cov 18) (.cov 24) (.leaf
  0x2968c17d024423258e53815) (.cov 6)) (.node (.cov 33) (.cov 78) (.cov 18) (.leaf
  0x1b20a23246fe25dadda39) (.leaf 0x366662745d3839) (.cov 96)) (.node (.leaf 0x198088ded3fc7203)
  (.cov 46) (.cov 18) (.cov 157) (.leaf 0x33dda9aa711a39) (.leaf 0x23495501cf6a4615)) (.node
  (.cov 0) (.cov 66) (.cov 18) (.leaf 0x97da64b187203) (.leaf 0x7f136690b13b247203) (.leaf
  0x3b37191b247203)) (.cov 18) (.node (.cov 84) (.leaf 0x8828c05a47fb251a39) (.cov 18) (.leaf
  0x47da25bfd9e39) (.leaf 0x830138c4daf7fa707224) (.leaf 0x293b3b07f8e64615))) (.node (.node
  (.cov 138) (.leaf 0x68c5e6f25e860406) (.leaf 0x685de4be46630639) (.cov 24) (.leaf
  0x65e3d7c8081699344de856e4b) (.leaf 0x143b24be2d64f615)) (.node (.leaf 0x24bd7d41b390cc18)
  (.leaf 0x34d64650c804d18249f51da06) (.leaf 0x197028d5de17f60e64633) (.leaf 0x638b9d4a276a464b)
  (.leaf 0x1347117d9d3646b7) (.cov 96)) (.node (.leaf 0xa7fb1fc4ad0f6b06e4) (.leaf
  0x3cc69c1f691a06) (.cov 128) (.cov 157) (.leaf 0x1e2d0677b426c1f9a6ab7) (.leaf
  0x2c895dac7d424651)) (.node (.leaf 0x4bd851fa1c7b919203) (.cov 66) (.leaf 0x32f8fc1b252039)
  (.leaf 0x10f188e3ccdaed63d924b) (.leaf 0x4f02f9704d164ad16e27) (.cov 132)) (.node (.leaf
  0x2f02ee4ba2dc7206) (.cov 1) (.cov 18) (.leaf 0x1025d5b9d47206) (.cov 60) (.leaf
  0x23f2352adc7206)) (.node (.cov 75) (.leaf 0x701fc9e417ae5c4a1c1a2c310d23919206) (.leaf
  0x2eaef4f2d990597260e8e39) (.leaf 0x5388d3cb697b90963c) (.leaf 0x580b2e68a9d069b252ddc824)
  (.leaf 0x913d4b97250c7f51c89f)))) (.node (.node (.node (.leaf 0x9a009787de4289ce15) (.cov 76)
  (.cov 151) (.leaf 0x2a877e64092dce15) (.leaf 0x7fc89ab9c4e15) (.cov 6)) (.node (.leaf
  0x1910400a686592da89a14d9bb4fc36) (.cov 78) (.leaf 0x5191f1176ece0a09) (.leaf
  0x2489aedd9e1ad681) (.cov 144) (.leaf 0x6cd3c9276b554a15)) (.node (.leaf
  0x7d041129e1aed79a6b26) (.leaf 0x26bdd76b9cd21b) (.leaf 0xd7dae469e6a09) (.cov 157) (.cov 102)
  (.leaf 0x9811daa84d54a15)) (.node (.leaf 0x4c0461af97013d4ca803) (.leaf
  0xd6680d4d250f264e19ce27) (.leaf 0x4d3cb1113f212009) (.cov 129) (.cov 12) (.leaf
  0x3530d52b8a944e15)) (.node (.leaf 0x1fca1b202268269de494a81) (.leaf
  0x1bb7ea74d05213616686e76b9d4a81) (.leaf 0x77f20728f665954a09) (.cov 42) (.cov 165) (.cov 54))
  (.node (.leaf 0xe65092428029d71ef9a31ac45fe09) (.leaf 0x1d850ee6888e92ee09) (.cov 2) (.leaf
  0xefdac35a07809) (.leaf 0xfaec27f94d4f009) (.leaf 0x76ba52a7c2a09))) (.node (.node (.leaf
  0x1b8fb7d5ed4c4e15) (.leaf 0x2b0ed55a4c4e15) (.cov 151) (.leaf 0xf5682e89c2a0c) (.cov 12)
  (.cov 6)) (.node (.leaf 0x5c26b5c292349d4cfc27) (.cov 48) (.leaf 0x34f23757212627) (.leaf
  0x51dadaf324cba27) (.cov 12) (.cov 96)) (.node (.leaf 0x1f4b9e6a9c99b027) (.leaf
  0x2a8b9a776a4cd227) (.cov 140) (.cov 161) (.cov 12) (.leaf 0x1408367b8465245cf348c4e15)) (.cov
  12) (.node (.leaf 0xd71c3d548149dd4cba27) (.leaf 0xd0ed2ba4cba27) (.leaf 0x5191eccf07207227)
  (.cov 30) (.cov 12) (.leaf 0x9d0a5247a529744e15)) (.node (.leaf 0x2e052f9687faa2a627) (.leaf
  0xac3be3a7ad06876e552627) (.leaf 0x9c1511e469e8e09) (.cov 119) (.cov 12) (.leaf
  0x19476248760a0448f1683b427c4e15))) (.node (.node (.leaf 0x3232f2655d64fc15) (.cov 56) (.cov
  151) (.leaf 0x81cdc825d655615) (.leaf 0x345cdc855d644e15) (.cov 6)) (.node (.cov 41) (.cov 63)
  (.leaf 0x13471b3e45adda7e) (.cov 120) (.cov 144) (.leaf 0x2e16bacbb4fc15)) (.node (.cov 97)
  (.leaf 0x3cd26603255669) (.leaf 0x1104de6e4499b696) (.cov 72) (.leaf 0xfb26f3469b627) (.leaf
  0x86283b0fa269336eb215)) (.node (.leaf 0x4c0a5f1b427931f99203) (.cov 66) (.leaf
  0x1b5975579620bf397212027) (.leaf 0x85008fb6b64f99b627) (.cov 12) (.leaf 0x31ec9b8d644e15))
  (.node (.cov 104) (.leaf 0x5b0e1b492ab32580ab) (.leaf 0x39b0d6d23f64a4e44ed9839) (.leaf
  0x2ab3bf336cba21) (.leaf 0x3d471ced9ced6e27) (.leaf 0x1d098415952cec5415)) (.node (.leaf
  0x8d9904de99dc99fe7e) (.leaf 0x2ceda3402316920a32580ab) (.leaf 0x7974dc888d1cb409) (.leaf
  0x71cb2086df9ad03c) (.leaf 0x340fe08a37c6b1103bc96745926eccc027) (.leaf
  0x170040ef18ecacbe53e15))) (.node (.node (.cov 126) (.cov 36) (.cov 151) (.cov 24) (.cov 144)
  (.cov 6)) (.cov 144) (.node (.leaf 0x449b9b444936cefb1a) (.leaf 0x3cd1ad9bb4de69) (.leaf
  0x29eca3c6998c3) (.cov 161) (.cov 93) (.leaf 0x5c095e68d6cc2a12)) (.node (.leaf
  0x9844ecee06e13df6a603) (.leaf 0x5e6e129769bc9027) (.leaf 0x71b3a3f212027) (.leaf
  0x5488fb3c312d3227) (.cov 12) (.leaf 0x911c42247875c44e15)) (.node (.leaf
  0xfb160e2fab6d9cee1ccc) (.leaf 0x801c2d8d047d9c39986f) (.cov 67) (.leaf 0x7a2056de6d9b30ba4b)
  (.cov 144) (.cov 89)) (.node (.leaf 0x17d04465d89ed9d1dfe2d) (.leaf 0x8c59479f6cdda6f) (.cov
  108) (.leaf 0x760b1969e11c670a08b4798963c) (.cov 144) (.leaf 0x18a1c08d9d1d3e15))) (.node
  (.cov 6) (.cov 78) (.node (.leaf 0x2bfe6933fdda03) (.cov 78) (.cov 151) (.cov 161) (.leaf
  0x26aedcf1384e15) (.cov 6)) (.node (.cov 0) (.cov 78) (.cov 37) (.leaf 0x2ac6f35c4e403) (.cov
  12) (.cov 6)) (.node (.leaf 0x2a53b7fbb47203) (.cov 78) (.cov 18) (.leaf 0x135aacfe61cbb4ba15)
  (.leaf 0x73b3f91384e15) (.cov 6)) (.node (.cov 84) (.cov 78) (.cov 151) (.leaf
  0x390cfb43b47815) (.leaf 0x2473bb3769384e15) (.cov 6))) (.node (.node (.cov 138) (.leaf
  0xdf0234b9d5615) (.cov 151) (.cov 161) (.leaf 0x391b3f33484e15) (.cov 6)) (.node (.leaf
  0x16c9ef36cf4218) (.cov 78) (.leaf 0x8827bcdb3e4241da33) (.cov 161) (.cov 144) (.leaf
  0x1244dd9bb53e15)) (.cov 161) (.node (.leaf 0x4f53f36852003) (.leaf 0xbcdc97f6264a40d227)
  (.cov 47) (.cov 161) (.cov 12) (.cov 132)) (.node (.leaf 0x2784da1f35d276b7) (.leaf
  0x406e7e6903b56e06) (.leaf 0x77e6e43312039) (.cov 161) (.cov 60) (.leaf 0x400eee0b7c7a953e15))
  (.node (.leaf 0x5b1f4048ff33913e3c) (.leaf 0x310a248108f34bb53e3c) (.leaf 0xb3e64fa407809)
  (.cov 19) (.leaf 0x3669f1e7996e27) (.cov 52)))) (.node (.node (.node (.cov 53) (.cov 36)
  (.leaf 0x197054d0deef36289023f) (.cov 42) (.cov 20) (.cov 114)) (.node (.leaf
  0x5aa20ff408d94418) (.leaf 0x6ca08fe3386b353476a4d026f) (.leaf 0x2924505752b9026c) (.cov 42)
  (.leaf 0x761bbb235134114292d9cd5023f) (.leaf 0x772b5255991b554a81)) (.node (.leaf
  0x110d7da9abfd4481) (.cov 158) (.leaf 0x143da61cd5026c) (.cov 42) (.cov 102) (.leaf
  0x10fb4a1a84d50251)) (.node (.leaf 0x1fea236204a803) (.leaf 0x16964a92691c0111d4226949bd026c)
  (.cov 35) (.cov 42) (.leaf 0x2914335362047e27) (.leaf 0x134130a6b2fe52e3d026c)) (.cov 42)
  (.node (.cov 84) (.leaf 0x3493e7fc45026f) (.cov 90) (.cov 42) (.leaf 0x1a34189bc5119aa04f03f)
  (.leaf 0x6727b1cba88bfd4a81))) (.node (.node (.leaf 0xfaa4ffbeaf5446f) (.cov 36) (.leaf
  0x778f8f5e0e4565d46f) (.leaf 0xbc450f46fc4d64960c) (.cov 130) (.cov 114)) (.node (.leaf
  0x78804ff49c8dd418) (.cov 48) (.cov 77) (.leaf 0x5adb59b40c8d265d) (.leaf
  0x7f0fb13e391ba92627) (.cov 96)) (.node (.leaf 0x1a0ced62a4e92e41e4492403ffc6d8) (.leaf
  0x5e600803414191e59a489d8e9eef8d266f) (.leaf 0x561002808767d946f1e9fc0c3) (.leaf
  0x185e3ed421b65d) (.cov 160) (.leaf 0x4d0c214c4249fce9acf8e4651)) (.node (.leaf
  0x1b8b8278ed4dfe03) (.leaf 0x2446723876f4c994a4cde27) (.leaf 0x6ff52ad751b04e1e) (.leaf
  0xdc1d9b82d9c6b40ea8ba27) (.cov 12) (.leaf 0x2a5a9401431e9291d667027)) (.node (.leaf
  0x12485374f0205fe5d) (.leaf 0x3f94881ab24cba57) (.cov 159) (.cov 30) (.leaf 0x148f640adcba27)
  (.leaf 0x703f9eb2352a04ba2a)) (.node (.cov 84) (.leaf 0x3d5df6728e20ffcaa4e7c6f) (.leaf
  0x10377ab4b859f051e22ea) (.leaf 0x77e2081b43fd9e5d) (.leaf 0xb6491dcb958882007c23c4f8d0827)
  (.leaf 0x1d8efcdd06f86705124b92856646ff))) (.node (.cov 114) (.node (.leaf
  0x8e3b24aff3f5aeb218) (.leaf 0x69b2554ed49d59806f) (.leaf 0xcbbb0d617b5d65d4ae) (.cov 120)
  (.leaf 0xe03d02fb38bdaeb20f) (.cov 114)) (.node (.leaf 0x470a0ffacc99b645) (.leaf
  0xeca30a0dbacb26ac6f) (.leaf 0x567b244f636d8696) (.cov 72) (.leaf 0x64767119e9af8eb2db) (.cov
  114)) (.node (.leaf 0x7d3591355598ebfd9203) (.cov 66) (.leaf 0xefe3a38add5565926c) (.cov 141)
  (.leaf 0xd90387d28aceaa1627) (.cov 114)) (.node (.leaf 0x82e9569dbfd022a) (.cov 113) (.leaf
  0x2b4dc8178780722a) (.cov 42) (.leaf 0x4d0d5dfe0ecab220ab2dd022a) (.cov 13)) (.node (.cov 84)
  (.leaf 0x34692882fdfe29ab3267c6f) (.leaf 0x46fbf47acc45fe5a) (.leaf 0x706d6fff7b6d9e81) (.leaf
  0xb534122802cc41f15511bfeb260) (.cov 114))) (.node (.cov 36) (.node (.leaf 0x27bb3beab91418)
  (.cov 36) (.cov 57) (.cov 136) (.cov 144) (.leaf 0x2b35c576ce466f)) (.node (.leaf
  0xb4a8668119efae32027fb0efa6f) (.cov 36) (.cov 64) (.leaf 0x22cb99bed36d864b) (.leaf
  0x3c6c3b74d6346f) (.leaf 0x2b429d7ac9bca212)) (.node (.leaf 0x4a741527fdf4de03) (.cov 36)
  (.leaf 0x98e34794b0d5c6c) (.leaf 0x18e569bf552940e6d324b) (.leaf 0x9a262144794b78de27) (.leaf
  0x471fc2901188a01194d671e6f)) (.node (.leaf 0x29010b1977dba3fd026f) (.cov 36) (.leaf
  0x207654757330de39) (.cov 42) (.leaf 0x15a7aadf3bced9eb5026f) (.leaf 0x1557a759fd8e52a04de2a))
  (.node (.cov 84) (.cov 36) (.cov 108) (.leaf 0x9f1be21ef40bfd9e4b) (.leaf 0x5f059b37fcf8de24)
  (.leaf 0x7c3721a62089405823a3bfe7c6f))) (.node (.node (.cov 84) (.cov 36) (.cov 151) (.leaf
  0x1d8cfa4b15020b7f92eb215) (.leaf 0x280ff1fe26b215) (.cov 6)) (.node (.cov 84) (.cov 78)
  (.leaf 0x6e01488cb46753b55c39) (.leaf 0x172d74a76bfd9e81) (.leaf 0x248092414d9e79da4e) (.leaf
  0x3e00925237fd65da15)) (.node (.cov 84) (.leaf 0x3baffcf3b51a6f) (.leaf
  0x20cef7610f3d40f6721fe39) (.leaf 0x769feb1cf36d9e81) (.cov 137) (.leaf
  0x15e46381619e7fd64a215)) (.node (.cov 0) (.leaf 0x2488f297fbb4de03) (.leaf
  0x629b281c8393fc7203) (.leaf 0x33acf7fb190203) (.leaf 0x1889433a14278ee79fe03) (.leaf
  0xa58b718ed65fe03)) (.node (.cov 84) (.leaf 0x5cc53567fbb4de39) (.cov 18) (.cov 42) (.leaf
  0x623beffcf2dd3839) (.leaf 0x1fea51cb845415)) (.cov 84)) (.node (.node (.cov 138) (.cov 36)
  (.leaf 0x39159f6685e06f) (.leaf 0x3de8137e86b24b) (.leaf 0x4d167895bd65a43f) (.cov 114))
  (.node (.cov 7) (.leaf 0x203e5cd5ceaae976a4cde18) (.leaf 0x880e141e122573a86618) (.leaf
  0xec568c8ddefcddae8818) (.leaf 0xd1326810122d9d356e18) (.leaf 0x15b59ea48ca218)) (.node (.leaf
  0x77913c5e6ba3fca218) (.leaf 0x27b01767b3ccefee9bcd251) (.cov 163) (.cov 161) (.leaf
  0x311e6f1cd56e51) (.cov 26)) (.node (.leaf 0xac14ea51d7fe843003) (.leaf
  0x73342cca047b13271e6f) (.leaf 0xdf6a5001d4863de06c) (.leaf 0xcd321dfeff36ab1e81) (.leaf
  0x19d40560d63e64795a250c7ad16e27) (.cov 132)) (.node (.cov 123) (.leaf 0x90158a174782dd0206)
  (.cov 79) (.cov 42) (.cov 60) (.leaf 0xdcf0c7a04a22a)) (.node (.cov 84) (.leaf
  0xec494059c50f7bfe7c6f) (.leaf 0x4b900fff651e22f0) (.cov 164) (.leaf
  0x6227b10ac4b9c69e283ffdeb7) (.leaf 0x2f59c7bfd3e51)))) (.node (.node (.node (.leaf
  0x5a5781625407223ed0df54454) (.leaf 0xc747ca6a18139cde1b) (.leaf 0x530682071c4a3f228311)
  (.leaf 0x4287e20a1ed36cba4b) (.leaf 0xa0203b2a19acc9a43f) (.leaf 0xb9314d1247aacf154a15))
  (.node (.leaf 0xd0194980e7906942da011512636) (.cov 48) (.leaf 0x38043a5d80ea3c460a93) (.leaf
  0x2d6f340b6d265d) (.leaf 0x1401a26c11d835d9cd5260f) (.leaf 0x1d236aa952642)) (.node (.leaf
  0x58284882ced36ca81b) (.cov 8) (.leaf 0x185eca3f69b61b) (.cov 72) (.cov 102) (.leaf
  0x16150ed63db61b)) (.node (.cov 27) (.leaf 0x1937779a4ca81b) (.leaf 0x4786bb347c7bccd854)
  (.cov 80) (.leaf 0x2487c020d7656c6b9a951e627) (.cov 132)) (.node (.leaf
  0x110653685802c92950254) (.leaf 0xba81bbc81261b) (.leaf 0x3bd972c2ed954a39) (.cov 30) (.leaf
  0x2484d3540add4a5d) (.cov 54)) (.node (.leaf 0x3d37788d1ca82d) (.cov 124) (.cov 90) (.leaf
  0xc71284b1179f69b65d) (.leaf 0x18e5c823b335bbc450878) (.leaf 0x1fd11c7e3174a5))) (.node (.node
  (.leaf 0x35e03a15edf5265d) (.cov 48) (.leaf 0x10125699b426e4505265d) (.cov 30) (.leaf
  0x6b07cd24224cba27) (.leaf 0x418988523499ecba15)) (.cov 48) (.node (.leaf
  0xd363858266db61265d) (.cov 48) (.leaf 0x3bfecd3b6d265d) (.cov 30) (.leaf 0x3c6846da4cba27)
  (.leaf 0x4189835232eb6d2642)) (.node (.leaf 0x35ef85da9a4ca803) (.cov 48) (.leaf
  0x549b58f2ea4c4e1e) (.cov 30) (.cov 12) (.cov 132)) (.cov 30) (.node (.leaf
  0x40244ff49a10ba2d) (.cov 48) (.cov 108) (.cov 30) (.cov 43) (.leaf 0x1fc5d91a4d0842))) (.node
  (.node (.leaf 0x5a8a72564248fa02d0df6b2db) (.leaf 0x3a3598124d566f) (.leaf
  0xaa0fa181d47e8f2282db) (.cov 72) (.leaf 0x6c8be58a0407a38e6db4ab20f) (.cov 114)) (.node
  (.leaf 0x1052635f4dacfc0f) (.cov 48) (.leaf 0x65eb76170836ba3b6d260f) (.cov 72) (.cov 4)
  (.leaf 0x2b98c91a4c840f)) (.cov 72) (.node (.leaf 0xb125e9dcb6ca803) (.cov 66) (.leaf
  0x9235e5f1638a3e3db6c9) (.cov 72) (.leaf 0xa328c04db64e3e160f) (.cov 132)) (.node (.leaf
  0x113836aaa8b04002f4cedb65d) (.leaf 0x148c9ab36d265d) (.leaf 0x149df646b1de59a3975b639) (.cov
  30) (.leaf 0x458beb76deb4ba0f) (.leaf 0x80248e01cdbc7a94ba2a)) (.node (.cov 162) (.leaf
  0x5df1d47c636d9293) (.cov 108) (.cov 72) (.leaf 0x2c8b31cdbc651d080f) (.cov 131))) (.node
  (.node (.cov 126) (.cov 36) (.cov 108) (.cov 24) (.leaf 0x62232d2a39bf664b) (.leaf
  0x20359ae51cc615)) (.node (.leaf 0x1275c456ce8e2d) (.cov 48) (.cov 108) (.leaf
  0x839bae36cba4b) (.cov 144) (.cov 115)) (.node (.leaf 0x2bc5ceb464a61abed1db62d) (.leaf
  0x943b1608ca3a4cde1b) (.cov 108) (.cov 72) (.leaf 0x20eb747d9dba34db) (.leaf
  0x75c34dbc7d1eb812)) (.node (.leaf 0x6d2608fb916d1ca803) (.leaf 0xa3928049364e3cde48) (.cov
  108) (.leaf 0x49187358f63264ba4b) (.leaf 0x56d10b6161b81d0ac7d1dbc27) (.cov 132)) (.node
  (.leaf 0x6e2a2fe30b2d6d7dd6d1cba2d) (.leaf 0x761bd0056d6c81265d) (.cov 108) (.cov 30) (.cov
  142) (.leaf 0xa4c50ec7d1d4a5d)) (.cov 108)) (.node (.node (.leaf 0x2bc8d0d05fe03) (.leaf
  0xdf0249bb46015) (.cov 106) (.leaf 0xa4b6d62c625d04ba15) (.leaf 0x1364d2e00a6826e434a8215)
  (.cov 6)) (.node (.leaf 0xb8667fbb52603) (.cov 48) (.leaf 0x4436493e451dda39) (.leaf
  0x529620276b6d265d) (.leaf 0x19405b376a4c9c0f) (.leaf 0xfe2100b178f91bb52615)) (.node (.leaf
  0xce97281a0afb6d6203) (.leaf 0x3b590b16da4d1a1b) (.leaf 0x10c4bece4505b639) (.cov 58) (.leaf
  0x26d184d0d09a80029ae79b6b1) (.leaf 0xe042972bc38a7942801ac7b6d6215)) (.node (.cov 0) (.leaf
  0xe256ed64b192603) (.leaf 0xe52ca0b187203) (.cov 65) (.leaf
  0x19dbad191c7136839d85cb84ad61401c09d8c03) (.cov 132)) (.node (.leaf
  0x2a34662a4a80ec2ebfc7203) (.leaf 0x15804932ec81da39) (.cov 18) (.cov 30) (.leaf
  0x14662a904d2c2eadd3839) (.leaf 0xc514841363970a94ba15)) (.node (.cov 84) (.leaf
  0x274c81a0a314b802a3bfdda93) (.cov 108) (.leaf 0x44004c66db3d625d) (.leaf
  0x461609b380098a38e3c40b82c11d1dfe84) (.leaf 0x5226883cbc7e328e15))) (.node (.node (.cov 138)
  (.cov 85) (.leaf 0x3bf912bc7d0604d2) (.leaf 0x281a18136cba4b) (.cov 69) (.cov 132)) (.node
  (.leaf 0x23f01be224a632010d4ca0ed0a4f1e18) (.cov 48) (.leaf 0x20264f283a0841a3e3d2633) (.leaf
  0x2898ff336d265d) (.leaf 0x3689bb3c7d35260f) (.cov 132)) (.node (.leaf 0xee2980889b9d0f9b1edb)
  (.leaf 0x2058f6da4cd21b) (.cov 163) (.cov 72) (.leaf 0xc74d4644c1af34d5a4b7) (.cov 132)) (.cov
  132) (.node (.leaf 0x74321250174d0c816e5d) (.cov 95) (.leaf 0x63e02f02ec816e39) (.cov 30)
  (.cov 60) (.cov 132)) (.node (.leaf 0x10139e3e5c9ea3bfdc82d) (.leaf 0x358fbbc820493) (.cov
  108) (.leaf 0x1b7efc79765e3c) (.leaf 0x639720347c7b496e84) (.cov 132))))

private def covBranch1 : CovTree684 :=
  .node (.node (.node (.node (.cov 133) (.leaf 0x143dde2c09ce30) (.cov 145) (.leaf
  0xbe28b9e2eda940c) (.leaf 0x2549adec9182643f) (.cov 150)) (.node (.cov 133) (.leaf
  0x1e2bf5c95b00eca564a0ad5) (.cov 86) (.cov 109) (.leaf 0x256879282b78c04e) (.cov 70)) (.node
  (.cov 133) (.cov 158) (.cov 49) (.leaf 0x53c7611b6bcb8904ed52b2496) (.leaf 0x263929ab792c60)
  (.leaf 0x218a1c5c95412c12)) (.node (.cov 133) (.leaf 0x8d959ccb30ef12fef2d277724de) (.leaf
  0x167924b1c8d81e) (.leaf 0xe202ce83ba5649e6de) (.cov 73) (.leaf 0x443241de2ce1aaba)) (.cov
  133) (.node (.cov 133) (.cov 139) (.cov 90) (.leaf 0x41294ce88ae8c03c) (.cov 31) (.cov 61)))
  (.node (.node (.leaf 0x159bb92beaf5500c) (.leaf 0x1c453a192b028a0c0ae0c) (.cov 145) (.cov 3)
  (.leaf 0x539d92b89426d9bc0c) (.leaf 0x5173c58a21cf60c)) (.node (.leaf
  0x1713225f24465c95295018) (.leaf 0x5b208ec41a54821dc05292657) (.leaf 0x3a82f4adb4152c1e) (.cov
  109) (.leaf 0x8982dd2f642378c04e) (.leaf 0x5ca4b895c9c48daa42)) (.node (.leaf 0x23266c2a12c45)
  (.leaf 0x4943a1a02844175ebcb750692347752c57) (.cov 49) (.leaf 0xec22968a52a100c) (.leaf
  0x2dcf6423792c60) (.leaf 0xd782f221debce12c12)) (.node (.leaf 0x2cd2b5354649bc1e) (.leaf
  0x128492cd2a2fbd378ae1e) (.cov 9) (.leaf 0xf224a0c4d38a5079bc0c) (.cov 73) (.cov 103)) (.node
  (.cov 133) (.cov 28) (.leaf 0x1baf678258ae1e) (.leaf 0x64a874a2ebd8ae0c) (.cov 81) (.leaf
  0x3bce84170255725c9c15dec2a)) (.node (.cov 55) (.leaf 0x1bba4caaa10857) (.leaf
  0xb284304452c1e) (.leaf 0x78b3b283c305a1500c) (.cov 31) (.leaf 0x2c5338422e95060))) (.node
  (.node (.leaf 0x2fb6932590e45) (.leaf 0x24bb64b21cc030) (.cov 49) (.leaf 0x4505e604b6d90e0c)
  (.cov 31) (.cov 44)) (.node (.leaf 0xa50c4593258c018) (.leaf 0xc82c05ed504606012c60) (.cov 49)
  (.cov 109) (.cov 31) (.leaf 0x6bc82d543a58c02a)) (.cov 49) (.node (.leaf 0x7a03b26303792c45)
  (.leaf 0xd4e445e296f3252c60) (.cov 49) (.leaf 0x19074220a43b4ad53792c60) (.cov 31) (.leaf
  0x112e0876f258c02a)) (.node (.cov 133) (.leaf 0x322fe60ab258ae06) (.cov 49) (.leaf
  0x4e9ba75302585421) (.cov 31) (.cov 13)) (.cov 31)) (.node (.node (.cov 126) (.leaf
  0xad91cc53ddb5f5bc30) (.cov 145) (.leaf 0x10d4adb378960c) (.cov 73) (.leaf 0x2fa63db5710e12))
  (.node (.leaf 0x2b9926f5f51418) (.leaf 0x5b450cbd1ed65005a5602b8de) (.leaf 0x768d5c6f3315c96)
  (.cov 109) (.cov 73) (.cov 115)) (.node (.leaf 0x2bf7d932588a12) (.leaf
  0xe53991f23ddebb792c12) (.cov 49) (.leaf 0xbe44b730b2274ebb792c12) (.cov 73) (.cov 5)) (.cov
  73) (.node (.cov 133) (.leaf 0x86e4afe9566378ae06) (.cov 67) (.leaf 0x6687792a5331bc75) (.cov
  73) (.leaf 0x5279ade6664a1c12)) (.node (.leaf 0x47d0dec92a0c02d) (.leaf
  0x762c02db422a79f691bc60) (.leaf 0x14ecca3b792c60) (.leaf 0xf14e88f5e4aa5378c03c) (.cov 31)
  (.leaf 0x18b16ba6f6c0c012))) (.node (.cov 145) (.cov 109) (.node (.cov 116) (.leaf
  0x12d5f46eda9430) (.cov 49) (.cov 109) (.leaf 0x899eafb78c04e) (.leaf 0x3af5fa56c12c12))
  (.node (.leaf 0x2f1ddb57ce403) (.leaf 0x7639806f6d8e430) (.cov 37) (.cov 109) (.cov 73) (.leaf
  0x6dabd1cd85c67072)) (.node (.cov 133) (.leaf 0x7626eab9218528ae06) (.cov 145) (.cov 109)
  (.leaf 0x325b65ba70c04e) (.leaf 0x1161417847ad0dc9529c22a)) (.node (.leaf 0xb0caffc95295060)
  (.leaf 0x180aa19173a4d8528c030) (.cov 145) (.cov 109) (.cov 31) (.cov 143))) (.node (.node
  (.leaf 0x3d6efdb686fa18) (.cov 85) (.cov 145) (.leaf 0x5f21816943c8a512040c) (.leaf
  0x16fb66f3496860) (.leaf 0x5256c143d351a20b817176c87)) (.node (.cov 7) (.leaf
  0x2088b5b1d2945f0c5120406) (.leaf 0x32eb7054b3c06618) (.cov 107) (.leaf 0x2d29ab727510c018)
  (.leaf 0x4f4de0829ae3568818)) (.node (.leaf 0x7b00b9222c992c18) (.leaf 0xa1941de5f34c092c06)
  (.cov 49) (.leaf 0x17f6b2ff3528ea3c) (.leaf 0x6740ab75a3792c60) (.leaf 0x6440beceba58a212))
  (.node (.leaf 0x3c5109529d0c3bb9c93796818) (.leaf 0xa19d0be3bb13796806) (.leaf
  0x12cb4f6240e41e) (.leaf 0x16162ad0be05a2378ea3c) (.cov 59) (.leaf
  0x2791e500e8a686059c63dbcb4)) (.node (.cov 133) (.cov 1) (.cov 79) (.cov 38) (.cov 60) (.leaf
  0x7008d252af0152dcea06)) (.node (.leaf 0x74160053c3c722a0c018) (.leaf 0xaa0ad2ba4811807806)
  (.leaf 0x36cf04b444c03c) (.cov 19) (.cov 31) (.leaf 0x728532f5d27cc03c)))) (.node (.node
  (.node (.leaf 0x229a1c94c974a2) (.leaf 0x30102e2c51ceba) (.leaf 0xdf39810a4db71628ba) (.cov
  91) (.cov 101) (.cov 61)) (.node (.leaf 0x3403250e006c025d6491418) (.cov 127) (.leaf
  0xb553196a4c04157433) (.leaf 0x2b780b5d2a28ba) (.leaf 0xac2f8cb014d9acc9744e) (.cov 61))
  (.node (.leaf 0x3bbbc9ac99b0ba) (.cov 147) (.leaf 0x1747735c954859eecd77896) (.leaf
  0x6b88035da9ac2228ba) (.cov 102) (.cov 61)) (.node (.leaf 0x479a28531a0c92e8a803) (.leaf
  0x349bcb16017448) (.leaf 0x68ec2599a411de9829efce46c) (.leaf 0x23f12922079c517499) (.leaf
  0x2ea145f994d5bc78) (.cov 61)) (.node (.cov 133) (.leaf 0x379925d2970006) (.leaf
  0x3b9657833174a5) (.leaf 0x197928a2950221) (.leaf 0x2e8413252e4a6a78) (.cov 54)) (.cov 61))
  (.node (.cov 91) (.node (.leaf 0x2f37ca88a3611418) (.cov 127) (.leaf 0xef389677ecbc0451d433)
  (.cov 91) (.leaf 0x489ba32075aa2cb9c0212284e) (.leaf 0x5aa29385d6024642)) (.node (.cov 71)
  (.leaf 0x2d395c045210d8) (.leaf 0x1256596669a78a421b096) (.cov 87) (.leaf 0x496336e6c4521084)
  (.leaf 0x18a3120f947a84451b0ba)) (.node (.leaf 0x228d8dfd4d5003) (.leaf 0x9b2a83bd58a2848)
  (.cov 148) (.cov 91) (.leaf 0x4e21514426fdbc27) (.cov 103)) (.node (.leaf
  0x1c41714e5196bcc9451b0a8) (.leaf 0x10714cae00ae06) (.leaf 0xf53564573e0786fe28cc) (.cov 91)
  (.leaf 0x3106e520f91df2e4ac9b14bda2884) (.leaf 0x3d4e1c22052c51742a)) (.node (.cov 55) (.cov
  134) (.leaf 0x44196badfaa1085a) (.cov 91) (.cov 43) (.cov 61))) (.node (.node (.leaf
  0x17c98c05fa6406ed45202cbae5ae860bc9b4314) (.leaf 0xaaafcdd6a4a97d72478a40b00ab) (.leaf
  0x831a90c20db6612c5a) (.cov 91) (.leaf 0x218f30a80b449ab914cca2860) (.leaf
  0xac97cf487e2c51742a)) (.node (.leaf 0x17e2093134be0eb59f91418) (.cov 127) (.leaf
  0x830117f6b4b600b433) (.cov 120) (.leaf 0x1bb17b5d349c0f) (.leaf 0x56083807cd71742a)) (.node
  (.cov 97) (.leaf 0x4057fddc06f24c96) (.cov 49) (.leaf 0x35ed7148436d2c21) (.leaf
  0xb94d5b9f1319ac992c60) (.leaf 0x1c082287129e5f932e92c2a)) (.node (.leaf
  0xedccd529510071304414ae675e838d877c5f2985e4c03) (.leaf 0xddbe15402c05899248) (.leaf
  0x1bec819074057fcbed5306bdf9c92c5a) (.leaf 0x7c1c48eb9b5c513221) (.leaf
  0x1617c20c9a29022e663343bc2dbc60) (.leaf 0x56d650a7026388207cce1742a)) (.node (.leaf
  0x23602f4705ae95934ec5421) (.leaf 0x1014a8c54980155584206) (.leaf 0x644becc2d2585421) (.cov
  10) (.leaf 0x44df04dd64e9c0dd4a9805421) (.cov 13)) (.node (.leaf 0xc9e97caa0c05a) (.leaf
  0x2740b95c03e4c05a) (.cov 29) (.leaf 0x3d16b303e4b421) (.cov 31) (.cov 61))) (.node (.node
  (.leaf 0x9514bebf11463) (.leaf 0x32c9514c0408de48) (.leaf 0x1a89432ade82f946db4519863) (.cov
  91) (.leaf 0x17fd0260bf326f5ba2863) (.cov 32)) (.node (.cov 45) (.cov 127) (.leaf
  0x17380ae2b91433) (.leaf 0x1c1736b8a66d328a) (.leaf 0xb51262d80a6b79144e) (.cov 115)) (.node
  (.leaf 0x1777f4af588817935b9b08a) (.leaf 0x35e03ddb76f30048) (.leaf 0x8e2cb5d7298b73318696)
  (.leaf 0x19a08daa9262b74521099) (.cov 121) (.leaf 0x4a867b8ba31dbab812)) (.node (.leaf
  0x94188a6b94ca289003) (.cov 23) (.leaf 0x250c26f3313248) (.cov 50) (.cov 73) (.leaf
  0x224c75c6f2e93248)) (.node (.leaf 0x11323dfd73730bdb61add52333248a) (.leaf
  0xaaa621add246019806) (.cov 67) (.leaf 0x400157247664513221) (.leaf
  0xadcd1ea472688f2298b7739bccc) (.leaf 0x43930a570d71742a)) (.node (.leaf
  0x1d88dc6d77da0cbe47542e9142d) (.leaf 0x80b76eda49f6017448) (.leaf 0x2205f89be14e325d51d985a)
  (.leaf 0x19a11d2596478a265743c) (.leaf 0x112846f1e0c024) (.cov 61))) (.node (.node (.leaf
  0x45280b9d0edb0003) (.cov 127) (.cov 145) (.cov 91) (.leaf 0x9b3117d7380db4ca284e) (.leaf
  0x7154914c0384c615)) (.cov 127) (.node (.leaf 0xca8926c1d6071c0362be03) (.cov 127) (.leaf
  0x83b8280024b6db0072) (.leaf 0x262d5808452a28b1) (.leaf 0xc846506b06beee6a5fc05bb3c4e) (.leaf
  0x9538b5d488ce5b8700ba)) (.node (.cov 0) (.cov 127) (.cov 37) (.leaf 0x20f8063264e403) (.leaf
  0xd1381728e2f88ac34cc01c89c03) (.leaf 0x1c2bae5dc4e403)) (.node (.leaf
  0x77948cb1c470ca7170e4b0003) (.cov 127) (.leaf 0x9492c783859839) (.leaf
  0x602c0a43a2013029a5451c221) (.leaf 0x2c14c89cd16c5fc0385384e) (.cov 74)) (.node (.leaf
  0x17dc7cb7fae95003) (.cov 127) (.leaf 0x7c28c04ba396db005a) (.leaf 0x316285fa533d743c) (.leaf
  0x44cf002e5ae8c04e) (.cov 61))) (.node (.node (.cov 138) (.cov 85) (.leaf 0x5000ba181451e033)
  (.cov 91) (.leaf 0x29ba19945204d2) (.leaf 0x5225d05025d6862863)) (.node (.cov 7) (.cov 127)
  (.cov 16) (.leaf 0x20f6ba24506618) (.cov 110) (.leaf 0x3bc53d4ae5346618)) (.node (.leaf
  0x1de761dd854e89d0c99b018) (.leaf 0x347bcb16020406) (.leaf 0xa61c4d1072805c0becc1a59e033)
  (.leaf 0x1258c406d432f3452103c) (.leaf 0x75632d14d238be500beef40ef19536dd35) (.leaf
  0x712d5649502d85de9e347131ddc1d8a57451)) (.node (.leaf 0x5308e53d0d883003) (.cov 117) (.leaf
  0x1101d028eeff13df9c9e033) (.leaf 0x5c054947c1ce2474cc52c43c) (.leaf 0x77b444c05b1535bcb4)
  (.leaf 0x1a059bbd305002a7afe47b163e70ba)) (.node (.leaf 0x2c3a10c5d1e006) (.cov 1) (.cov 79)
  (.leaf 0xb0c0500321e1d44206) (.leaf 0x1ead13f85f4101a6bc16e06) (.leaf
  0x3d16c3b196831c2a5d295e006)) (.node (.leaf 0x13c594197ec2021e3915018) (.leaf
  0x3be7b80b14087806) (.leaf 0xa632cbe9e5d1687833) (.cov 19) (.leaf 0xdd1929f94843c2e8c03c)
  (.cov 61)))) (.node (.node (.cov 150) (.node (.cov 17) (.cov 139) (.leaf 0x881947032b2f174836)
  (.leaf 0x6c9366ef2e2e929436) (.leaf 0xfb8ba4b745c9c36) (.cov 150)) (.node (.leaf
  0x34992b77164c36) (.cov 139) (.leaf 0x38ba4c1d96a096) (.cov 157) (.cov 121) (.cov 111)) (.node
  (.leaf 0x131e4a8e2e927036) (.cov 139) (.leaf 0x3c83ba4e2ce0e46c) (.leaf 0x215dae2e9270f3)
  (.leaf 0x271a4b771616de) (.cov 103)) (.node (.cov 133) (.cov 1) (.cov 118) (.leaf
  0x34992e2f090206) (.leaf 0x2ddc5f95953806) (.cov 150)) (.cov 139)) (.node (.node (.cov 55)
  (.leaf 0x205a4e2ce0f606) (.leaf 0x198c41297b409c716287b) (.cov 91) (.leaf 0x2dd3842626287b)
  (.cov 40)) (.node (.cov 55) (.leaf 0x19729a491e027006) (.leaf 0x711abbd0617754e246a8) (.leaf
  0x83ec92a94178a4e246a8) (.leaf 0x247384245d504e) (.cov 96)) (.node (.cov 55) (.leaf
  0xd25ba0283eede91a06) (.leaf 0x1de1683f670683b74e15096) (.leaf 0x41928f495ed4e210a8) (.cov
  121) (.cov 103)) (.cov 103) (.node (.cov 55) (.cov 1) (.leaf 0x106f09c3307206) (.leaf
  0x400a596a82ef0a7006) (.leaf 0x17047387b2710806) (.cov 103)) (.cov 55)) (.node (.node (.leaf
  0x3292af9c5933f17aa8) (.leaf 0x1b84e4afb64e615606) (.cov 135) (.leaf 0x40453d1e2f0a284b)
  (.leaf 0x8b88d909bcc5ba1660) (.cov 150)) (.node (.leaf 0x53173f2a0cc18) (.leaf
  0x324cba48bb030006) (.leaf 0x4000b49642fcb2a714e622e96) (.leaf 0x8983adac8e15ae9517) (.cov 92)
  (.leaf 0x561a95cea4e22e2a)) (.node (.cov 97) (.leaf 0x822f869b52664a591a06) (.cov 49) (.leaf
  0x710896eed499b696) (.cov 121) (.leaf 0x3202326e2ce12c2a)) (.node (.leaf
  0x6a72ea914814fa5ff4470ca4464c2e70a8) (.cov 66) (.leaf 0xb0b4b6627072) (.leaf
  0x45895c2d54e216c9) (.cov 88) (.cov 103)) (.node (.leaf 0x71bed2aa81570a4c06) (.cov 1) (.leaf
  0x330f0b2b307206) (.cov 149) (.leaf 0x556e85a70c006) (.cov 13)) (.node (.cov 55) (.cov 139)
  (.leaf 0xa40b9854258c05a) (.leaf 0x38c52b92559e5d6dd22a0c03c) (.cov 31) (.leaf
  0x106f95d2a0c02a))) (.node (.node (.cov 83) (.leaf 0xbdcd6e81715f806) (.leaf 0x38b6ecc331f84b)
  (.cov 24) (.cov 121) (.cov 150)) (.node (.leaf 0x15b5c7e2a0cc18) (.leaf 0x405f7a4c05bab806)
  (.leaf 0x64054a8d76417b757198ae) (.leaf 0x9808224479bb7572944b) (.cov 121) (.cov 115)) (.cov
  121) (.node (.leaf 0x56e38174c68d9623b73f1bca8) (.leaf 0x32d317a94921bc06) (.leaf
  0x428d63a0ea6346a7b73327072) (.leaf 0x5b853154e23b7379324b) (.cov 73) (.cov 103)) (.node
  (.leaf 0x4346b6e543f19806) (.cov 1) (.cov 67) (.leaf 0xef4008df69bb77099806) (.cov 121) (.leaf
  0x1e8222a9c4399806)) (.node (.cov 55) (.cov 139) (.leaf 0x375f76e6651d5024) (.leaf
  0xfb38374785fb72a09624) (.cov 11) (.leaf 0x20c995c9c2e95024))) (.node (.node (.leaf
  0x92e8e81c55ebf15066) (.leaf 0x12829a4c04091a06) (.cov 145) (.leaf 0x65e81c5db52a284b) (.leaf
  0x39747c5b76d9384e) (.cov 150)) (.node (.cov 33) (.cov 127) (.leaf 0x52b46663913b6c39) (.cov
  109) (.cov 25) (.leaf 0x174780ae4e0cc4e)) (.node (.leaf 0x7102935ae17932a11a66) (.cov 46)
  (.leaf 0xc1e5ddf6e396d91a39) (.leaf 0xce8ed4edaed529628d) (.cov 121) (.leaf
  0x125ec9e823c59c5baa08d)) (.node (.leaf 0x5f231d332a0e403) (.leaf 0xcba4c04e0e406) (.cov 37)
  (.leaf 0x3c99c4d257123805a531a7072) (.leaf 0x52e4e238e014e4659c42d384e) (.cov 103)) (.node
  (.leaf 0x7051992332707206) (.cov 1) (.cov 18) (.leaf 0x67314528ce12707206) (.cov 51) (.leaf
  0x4378b38152707206)) (.node (.cov 55) (.cov 139) (.leaf 0x14000b395083396db4839) (.leaf
  0xb038994be4a545299e3c) (.leaf 0xcaa84e1809c24) (.leaf 0x9bc5d24e174a8))) (.node (.node (.leaf
  0x17c7202a26fc544097a06) (.cov 1) (.leaf 0x5b471c5cc409e006) (.leaf 0x1097dc5017c525c087806)
  (.leaf 0x5f2688c76b6697160406) (.cov 150)) (.node (.cov 7) (.cov 1) (.leaf 0xe2b7830c3c06606)
  (.leaf 0x710e818ea5287806) (.leaf 0x22f0111996dc4ea6863a806) (.cov 155)) (.node (.leaf
  0x2dce40c60e4c06) (.cov 1) (.cov 128) (.leaf 0x1c783b77687806) (.cov 121) (.leaf
  0x8c25423839c714a206)) (.node (.leaf 0xd1c70cae4540627006) (.cov 1) (.leaf 0x65c71839c3c0e406)
  (.leaf 0x12bb3c162c29e47438ce07806) (.leaf 0x63add3885b796806) (.cov 103)) (.cov 1) (.node
  (.cov 55) (.cov 1) (.leaf 0xb92f8e2daf0c1b907806) (.cov 19) (.leaf 0x1c96e1e1804806) (.leaf
  0x150ba4fce07806)))) (.node (.node (.node (.leaf 0x250fa531daa8e301e2e49cea2) (.cov 76) (.leaf
  0xb93593747c8e2b9f6c09) (.leaf 0x16726c05e480e2e19ce3c) (.leaf 0x538ab99939c9c3f) (.cov 150))
  (.node (.leaf 0x12e48ca7e270da4c18) (.leaf 0x1808219035a4eebb5ce4e) (.leaf
  0x2551e32d1b334c7d3913a0a09) (.leaf 0x1e5b3f6596b92761a943c) (.cov 25) (.leaf
  0x4f0a66ed5e2d71744e)) (.node (.cov 97) (.cov 158) (.leaf 0xd64d027952c72933334e09) (.leaf
  0x6bb4cbf37764c3c) (.leaf 0xb70684d1aeecd64c4e) (.leaf 0x9a351484de2d424cba)) (.node (.leaf
  0x519363953c9498e454) (.leaf 0xbf1db2c4cf2d2619ce72) (.cov 37) (.cov 129) (.leaf
  0x8639973f2c33789c27) (.leaf 0x61a1a29e2dc67072)) (.node (.cov 133) (.leaf 0x3e5a4eeb9d9806)
  (.cov 67) (.leaf 0x14992c3331023c) (.cov 165) (.leaf 0x7a0230ad452f15742a)) (.node (.leaf
  0xa34197e20a8932e87809) (.cov 139) (.cov 2) (.cov 19) (.leaf 0x2109df2302e87809) (.cov 61)))
  (.node (.node (.leaf 0x7d0a622f8d78a54d7aa8) (.leaf 0x922f02af34c4d8a409ceab) (.leaf
  0x7a26d9e80e66669e2872) (.cov 91) (.leaf 0x1e87c84c4c509c27) (.leaf 0x18853388a714f615))
  (.node (.leaf 0x6bb2ccb263f1395018) (.leaf 0x550ac2665e9a26e9603b5264e) (.leaf
  0xa4a9d25a7393a9984e) (.leaf 0xaa0bd3549d84eb4452943c) (.cov 25) (.leaf
  0xb91324a46e99c5709c42)) (.node (.cov 97) (.leaf 0x1015fbb2ceaaeec9b4e69) (.cov 140) (.leaf
  0x229a7b449a103c) (.leaf 0x6ca271ad3c989c27) (.leaf 0x435523b0e106264d38a79070708ce34f26))
  (.node (.cov 112) (.leaf 0x3b94076f4053954e7027) (.cov 37) (.leaf 0xf2da37c3c9c54e2827) (.cov
  12) (.cov 103)) (.node (.leaf 0xa32e4ee1a4d9364998a8) (.leaf
  0x1b95289bb0b90dbcbd728e61db30ae06) (.cov 67) (.leaf 0x2fcb14b4175983c) (.leaf
  0x10d3e01722847b7c89c27) (.leaf 0x7a1d93674a7664e21c2a)) (.node (.cov 55) (.leaf
  0x3417cada454656d03c) (.leaf 0x2c8a03a72d3da07809) (.cov 19) (.cov 43) (.leaf
  0xa508089c2e93e3c))) (.node (.node (.cov 97) (.cov 56) (.leaf 0x10c96db6624c72) (.leaf
  0xf29f494bf55f464c3c) (.leaf 0x10c7d2483a753155c98c04e) (.leaf 0x65ee087acf145415)) (.node
  (.cov 41) (.cov 63) (.leaf 0x17ce40e93330fc4e) (.leaf 0xfc4eb5c99803c) (.cov 25) (.leaf
  0x4f1041d2627570fc2a)) (.cov 97) (.node (.cov 97) (.leaf 0xb84a11ec955c998072) (.cov 37)
  (.leaf 0x8dd9de4bfc3498e43c) (.leaf 0x2a8fb0b303789c27) (.leaf 0x4f0ec4d0db8ce0e42a)) (.node
  (.cov 97) (.leaf 0x1347756604995606) (.cov 67) (.leaf 0x14940498becc1e4ec5421) (.leaf
  0x39d26274ecc02a) (.cov 13)) (.node (.cov 97) (.leaf 0x651729e60498c03c) (.leaf
  0x28ccc301687809) (.cov 19) (.cov 31) (.leaf 0x1f29f5d180782a))) (.node (.node (.leaf
  0x4e87617bec99f8cc) (.leaf 0x5b49acc8139d566f) (.cov 67) (.leaf 0xdd5f465f6e68a330963c) (.leaf
  0x5b9cc6ed9b79984e) (.leaf 0x430109b5c87330c615)) (.node (.leaf 0x4355acc276cd1418) (.leaf
  0x2b4dd5c76ecd984e) (.cov 67) (.leaf 0xda4a6e85eb8ad27529983c) (.cov 25) (.cov 115)) (.node
  (.cov 97) (.leaf 0x6ca1b26eec699869) (.cov 67) (.leaf 0xb39b53126b7469983c) (.cov 93) (.leaf
  0x4de9f6e6649a1c12)) (.node (.leaf 0x1a53e85c08984794ef83b6f3324c72) (.leaf
  0x730ed909894b799848) (.cov 37) (.leaf 0xde2511ee09966618e43c) (.cov 73) (.leaf
  0x39accb8ce21c72)) (.cov 67) (.node (.leaf 0xdd5f1f5f72654330782d) (.leaf
  0x172056edd97e2c9f691983c) (.cov 67) (.cov 19) (.leaf 0x173ce6f1809c24) (.leaf
  0x8c9345337ae2e93e3c))) (.node (.node (.leaf 0x8fbb6931c89c15) (.leaf 0x30102739c86015) (.cov
  37) (.leaf 0x12a81b6a51c87815) (.cov 25) (.cov 6)) (.cov 25) (.node (.cov 97) (.leaf
  0x6ed97ddc03b51a4e) (.cov 37) (.leaf 0x32f6ab1f3498e43c) (.cov 25) (.leaf
  0x713030d280eee29e931c89c15)) (.cov 37) (.node (.leaf 0xef250d9dc99984e) (.leaf
  0x23028ed66600e406) (.cov 37) (.leaf 0xc2e44284ea5330e43c) (.cov 25) (.leaf 0x2e30e709c85415))
  (.node (.leaf 0x41d9ccaff27498e43c) (.leaf 0x20201c01393c1476e90e43c) (.cov 37) (.cov 19)
  (.cov 25) (.leaf 0x9d714f9c87815))) (.node (.node (.leaf 0xdaa7af9a1810f24c18) (.cov 85)
  (.leaf 0x13fcbc866240e43c) (.cov 19) (.leaf 0x9e1320d6c5f27409a43c) (.leaf 0xa5cdc58127c7815))
  (.node (.cov 7) (.leaf 0xd24e813b47806) (.leaf 0x56e4a4e1e3306618) (.cov 19) (.cov 25) (.leaf
  0x784eea5713e18)) (.node (.cov 97) (.cov 34) (.leaf 0xd2ccf3240e43c) (.cov 19) (.leaf
  0x598a03d1323d3c5f935ba343c) (.leaf 0x7991e7134a7ca23c)) (.node (.leaf 0xf2a423953390f24c18)
  (.leaf 0x2fdcc69b11c87806) (.cov 37) (.cov 19) (.leaf 0xa6279a23c6f2409c27) (.leaf
  0x21b384fa40e43c)) (.node (.leaf 0x21b74933307806) (.cov 1) (.cov 67) (.cov 19) (.leaf
  0x4d93e1a4e662dc7806) (.leaf 0x5ce6e2a873307806)) (.cov 19))) (.node (.node (.node (.cov 53)
  (.cov 158) (.leaf 0x4aa032fdd363c1443f) (.leaf 0x5dcdc58a289023f) (.cov 20) (.cov 150)) (.node
  (.cov 7) (.cov 158) (.leaf 0x14305363a95c18) (.leaf 0x189a3ada86d481eee6e9418) (.leaf
  0xa620edaad50bbeb6e9ee9387e18) (.leaf 0x1abc5eed705418)) (.cov 158) (.node (.leaf
  0x3246c8ea88a818) (.cov 158) (.cov 35) (.leaf 0xc505471de3b79e19026c) (.leaf
  0xd1c70525f29a0cee26eeb78d83f) (.leaf 0x1a8baeef14d82a)) (.node (.cov 133) (.cov 158) (.cov
  79) (.cov 42) (.leaf 0xeee4bbef5780fd022a) (.cov 13)) (.node (.leaf 0x418fae6bac92a14418)
  (.cov 139) (.leaf 0x51877dd88bc17409) (.leaf 0xb38227a6beeb3d023c) (.leaf 0xc1ddd2210f03f)
  (.cov 61))) (.node (.node (.leaf 0x35c7d145eaa14418) (.leaf 0xbdba54229bff11cc83eec52046f)
  (.leaf 0x15835af3c114786db12ea) (.cov 91) (.cov 130) (.leaf 0x38b383de26282a)) (.node (.cov 7)
  (.leaf 0x13780cf644bf49f75d418) (.cov 77) (.leaf 0xad82e44298a529d418) (.leaf
  0x6747c842778dd418) (.leaf 0x855c9c3a85418)) (.node (.leaf 0x1df4af8c53dd933615018) (.cov 158)
  (.leaf 0x401b26b338a66e17f03c18696) (.leaf 0x669019deca9f5250f1f762908) (.cov 160) (.leaf
  0x621d217f1f74a22a)) (.node (.leaf 0xe3539c4755018) (.leaf 0x26efd490629eedea7129) (.leaf
  0x270f0751c8d81e) (.leaf 0x15a53d24d60b8e41ddfbe134e35514) (.leaf 0x675d23edf42853e3c4a11bc27)
  (.cov 103)) (.node (.leaf 0x2abe0ba2a05418) (.leaf 0x3bbe0ab3c0ae06) (.cov 79) (.leaf
  0x6a0bcddebe078204ba2a) (.leaf 0x770b8f07b625082a) (.cov 13)) (.node (.cov 55) (.leaf
  0x9b8a59c56d26555084) (.leaf 0x37c71881ae6fe0783a95084) (.leaf 0x620bfef545a19e3c) (.cov 43)
  (.leaf 0x27b385d2a1082a))) (.node (.node (.leaf 0x254fa3e06c990d1caca885418) (.leaf
  0x2ff0255d58de2a) (.leaf 0xa12cbc0e26bdb6612c2a) (.leaf 0x7041b49250f8be20e8eaa282a) (.leaf
  0xbf44de8831d03aaa3fc4d64c02a) (.cov 13)) (.node (.cov 7) (.leaf 0x300c0eed585418) (.leaf
  0x2b6f0572585418) (.leaf 0x7497e260eb5d285418) (.leaf 0x377c44e300a8300f) (.cov 13)) (.node
  (.cov 97) (.cov 158) (.cov 49) (.leaf 0x1d0283bc89aa9336d2c2a) (.leaf 0x26a4c17f1a58c02a)
  (.cov 13)) (.node (.leaf 0x1587f17ee653934745418) (.leaf 0xbf97c9fddab4a5922a) (.leaf
  0x2b4bef04b1c8d82a) (.cov 141) (.leaf 0x1e2296a84d2885b78c02a) (.cov 13)) (.cov 13) (.node
  (.leaf 0x4f64c95541805418) (.leaf 0x322ffddd2558c02a) (.leaf 0xd6f02d258c02a) (.leaf
  0x56292cff7980782a) (.cov 31) (.cov 13))) (.node (.node (.leaf 0xa5de6fbebf14418) (.cov 36)
  (.leaf 0x3bf586e85ef89561ab9986f) (.leaf 0xe029a498b535b37e6e284b) (.leaf
  0x84b95843a2688dde8337e26dc3f) (.leaf 0x716275931d70de2a)) (.node (.cov 7) (.leaf
  0xdf29cdcf95c18) (.cov 57) (.cov 136) (.leaf 0x32c464ecdd715c18) (.cov 115)) (.node (.leaf
  0x173ad9424ccbeedb98618) (.cov 158) (.cov 64) (.leaf 0x15b2508a50980bf659611cdf76dcc3) (.cov
  121) (.leaf 0x55d7eedb8a212)) (.node (.leaf 0x509c5fccb23f714e2994b7a3a18) (.cov 98) (.leaf
  0x7652cc61ab8e46c) (.leaf 0x5267baacdca5bc99) (.cov 73) (.leaf 0x4f5df38ae4a5bc2a)) (.node
  (.leaf 0x2245992665d05418) (.leaf 0xdd0bd6e1bddab3c19806) (.cov 67) (.leaf
  0x980bc4f826ecdb31022a) (.leaf 0x419342f6ee7331bc2a) (.cov 13)) (.node (.leaf
  0x17cb98a5fe23544f85a18) (.cov 105) (.leaf 0xefae5ba95a3b3186ae) (.leaf
  0x1a99729cdd9bf7cf99e3c) (.leaf 0x14f6e42378c024) (.leaf 0x891ba6e3bae4f9742a))) (.node (.node
  (.leaf 0x57a92ffdb4754418) (.leaf 0x33a38a1c07760430) (.cov 145) (.leaf
  0x8038f1238178a6da94cf) (.leaf 0xe80544e38efcf6249c3f) (.leaf 0xbca017acf145415)) (.node (.cov
  7) (.cov 127) (.leaf 0xe5b6a53a95c18) (.cov 109) (.cov 25) (.leaf 0x1042980ae5285418)) (.node
  (.leaf 0x535feec9a3a18) (.cov 158) (.leaf 0xce359409bb6782598672) (.leaf
  0xef46473ba3bcf5299eb1) (.cov 137) (.leaf 0x1e2af2c3888c0bf74a22a)) (.node (.cov 94) (.leaf
  0x853dd94e023a72) (.cov 37) (.leaf 0x1b5fd4a634759e72) (.leaf 0x94239de72cf475bc4e) (.leaf
  0xa5719c474e42a)) (.node (.leaf 0x24affba4745418) (.leaf 0xb9bb055ddc0559e006) (.cov 79)
  (.leaf 0x36a97f7647becfa53c1022a) (.leaf 0x3232765f7eaa5fcf139382a) (.cov 13)) (.node (.cov
  84) (.leaf 0x3b20380d24f9fecf) (.leaf 0xefa56386bdb3fd9e72) (.cov 68) (.leaf
  0x7ba1172ff67e78c04e) (.leaf 0xf82fec27a5067bfd742a))) (.node (.node (.cov 7) (.cov 85) (.cov
  79) (.leaf 0x5097b41ef81451e018) (.leaf 0x162789693c07e18) (.leaf 0x2959e29445418)) (.cov 7)
  (.node (.cov 7) (.cov 158) (.cov 79) (.leaf 0x79e6eebc0a218) (.leaf 0x269ddb73c0a218) (.cov
  26)) (.node (.cov 7) (.leaf 0xc714031dd94c09e006) (.cov 79) (.leaf
  0x1e5c71799c7102d270a50d57bde018) (.leaf 0x310534cb0c733a5f5a379e018) (.leaf
  0x270f0c79445418)) (.cov 79) (.node (.cov 7) (.leaf 0x3def09f4087806) (.cov 79) (.cov 19)
  (.leaf 0x19c4d149400b9df7bc0c018) (.leaf 0x2e8be9f1e1445418)))) (.node (.node (.node (.leaf
  0x2f05883c94094454) (.cov 85) (.leaf 0x2e04591a295db7168302) (.leaf 0x14968e45b4e68171628f3)
  (.leaf 0xd1d0205c599349083f) (.cov 150)) (.node (.leaf 0x508b1e41ac9570a818) (.leaf
  0xd23cab980815dd261b) (.leaf 0xcc9aca7b5779c49b016a68de4320b83ab905) (.leaf
  0x89bb9b5d91de4608530bd7294f3) (.leaf 0xdd29c074641425709c0f) (.cov 115)) (.node (.leaf
  0xa141c046af2c9498a81b) (.cov 8) (.leaf 0x711deda61281e56438f66b74692f752c1b) (.leaf
  0x1255022f89dded36d621b) (.leaf 0x1c458496335beedba6a1b) (.leaf 0x9299da829ae541741b)) (.node
  (.cov 27) (.leaf 0x5ff71a4bbbcca81b) (.leaf 0x95bbd1e83799c8d854) (.cov 80) (.leaf
  0x471acbf0a79b790854) (.leaf 0x34f3ae4e17454)) (.node (.cov 133) (.leaf 0xad8af4920bbc083606)
  (.leaf 0xefd6d4992b2bc258cc) (.leaf 0xe0eb1062040e49e65d) (.leaf 0x9a37ad9dcb853f96b72484)
  (.leaf 0x638b992e2d71742a)) (.node (.leaf 0x175e9c9210a82d) (.cov 124) (.leaf
  0x3497788ae90809) (.leaf 0xb0108479ddd743c) (.cov 43) (.cov 61))) (.node (.node (.leaf
  0x68a8722bd8a4095084) (.cov 85) (.leaf 0x56da3b6a0c520484) (.cov 91) (.cov 43) (.leaf
  0xac2e681149c714f642)) (.node (.leaf 0x15c3e995ae4d071712722212115018) (.cov 48) (.leaf
  0x244327524d0842) (.leaf 0x52a440e2ea4d0842) (.cov 43) (.cov 21)) (.node (.leaf
  0x1e2c4dc2c20e95933615084) (.leaf 0x953447d19dd81211261b) (.leaf
  0x9bb2c51b592c1e029220e9d2c84) (.leaf 0x29e4b086dac5085d) (.cov 43) (.leaf
  0x15d495b52a29ae4e10842)) (.node (.leaf 0x41b7ca8a9ce10854) (.leaf 0x11cb97a9c4092684) (.leaf
  0x6294d25bf424e0e41e) (.leaf 0x5498c929c3cd085d) (.cov 43) (.cov 103)) (.node (.leaf
  0x137160a7710154649085d) (.leaf 0x204932ea10ae06) (.leaf 0x16c964055e6a208e00b3778331085d)
  (.cov 30) (.cov 43) (.leaf 0x2b9382ea10842a)) (.cov 43)) (.node (.node (.leaf
  0x95299f4be0ef4f464d02) (.cov 85) (.leaf 0x2b7b6cc5060496) (.cov 154) (.leaf
  0x494c1d169409080f) (.leaf 0x226da208b9721443f46b82a)) (.node (.leaf 0xa7a15c3f498300f) (.leaf
  0x20e02b9d081301260f) (.leaf 0x5f9f4836aa340608290ba5ab80f) (.leaf 0x3a2dbae5ae940f) (.cov 4)
  (.cov 115)) (.node (.cov 97) (.leaf 0x8f97c0b024b499b61b) (.cov 49) (.cov 72) (.leaf
  0x5b960db4b499080f) (.leaf 0x404838c6dd712c2a)) (.node (.leaf 0x700a6f1cdcfa64c54) (.leaf
  0x68eb6bf21815b471c77a2aa924ac9507282f91e04c9) (.leaf
  0x2fccb4294fa029dad191e839bc95deda358752c72) (.leaf 0x5264baa79b6fa2c6) (.leaf
  0x14810a66085b79080f) (.leaf 0x321738fc6572702a)) (.node (.leaf 0x3bd2a833e880be0ef4c9a762a)
  (.leaf 0x2e080be2a9055a0406) (.leaf 0xd55b92c05e13a963312c2a) (.leaf 0x40561d16d9745421)
  (.leaf 0x14b860d6a10540f) (.cov 13)) (.node (.cov 162) (.leaf 0x29c59e9d26320460) (.leaf
  0x4054e84a3a58c05a) (.leaf 0x19c597c2c3a22c6de30c03c) (.cov 31) (.cov 131))) (.node (.node
  (.leaf 0x3235c0bf109453bec09f82d) (.cov 85) (.leaf 0x2545947db40a82cc) (.leaf
  0x18877d1ae452044b) (.leaf 0x1d0314679b5c81379a484) (.cov 115)) (.cov 115) (.node (.leaf
  0xda4aa25067c22407b8fb0b94c3411b749ab82d) (.leaf 0xeb47dd815bab81b) (.leaf 0x376b8ada3b318696)
  (.leaf 0xee61170761ab7571b6b1) (.cov 121) (.cov 115)) (.node (.leaf 0x1969841e468c47ae378a82d)
  (.leaf 0x47ca702ae4a5bc48) (.leaf 0x47834a6deae3328e72) (.leaf 0x7712ba15c79b798c99) (.cov 73)
  (.cov 115)) (.node (.leaf 0x5c0beb7d053ae649982d) (.leaf 0x12b2e11f5b5c904099806) (.cov 67)
  (.leaf 0x6106e463eb0d6d71985d) (.cov 142) (.cov 115)) (.node (.cov 14) (.leaf
  0x14f3ed2409082d) (.cov 108) (.leaf 0x1f58b9e971b501a3a10782d) (.cov 43) (.cov 115))) (.node
  (.node (.leaf 0xa74a22ca649d02f3882f166da8302) (.cov 85) (.cov 106) (.leaf 0x7714a55058cb1)
  (.leaf 0x5058bb642409a44e) (.leaf 0x16eb82fe2d060415)) (.node (.leaf 0x4948380ae528cc18) (.cov
  127) (.leaf 0x32d2a82e9396dab84e) (.cov 109) (.cov 25) (.cov 115)) (.node (.leaf
  0x10138d018bb541b5c9ada0d57e4cb1) (.leaf 0x281ddc02c51a1b) (.leaf 0x524352c4b6da8272) (.cov
  58) (.leaf 0x3abd6e42679624e) (.leaf 0x9d46214b78b62a0c8211af4dc9b4f1486ab8b1)) (.node (.leaf
  0x646e0c68e9c8a803) (.leaf 0x176792c12402a04de38058131b0072) (.cov 37) (.cov 65) (.leaf
  0x1b5475fda20e423798c4e) (.leaf 0xf2298a7895c635c67072)) (.node (.leaf
  0x2e6a3440d23ecb4d81639b816404cb5b2980b252c) (.leaf 0x14086555068cc04b20406) (.cov 99) (.leaf
  0xa4e94a96319625d) (.leaf 0x32205ceb458bad96211384e) (.leaf 0x9bc34289bae4b1c22a)) (.node
  (.leaf 0x7c0bc0722c5f4aa1082d) (.leaf 0x3389b80bbe920484) (.leaf 0x1ea538ee8e2ca0ed90872)
  (.leaf 0x18c84a533d623c) (.cov 43) (.leaf 0x3e26f5cd872d7484))) (.node (.cov 85) (.node (.cov
  7) (.cov 85) (.leaf 0xb62548302ae3c06618) (.leaf 0xcd561d2274aae40a8818) (.leaf
  0x212b90227534300f) (.cov 115)) (.node (.leaf 0x3bd060d4af73ca53dcc0a4c18) (.cov 85) (.leaf
  0x2ea8f41d1ab605f6409e096) (.leaf 0x18e89d264a1af336d623c) (.leaf 0x4a83877dcb7409a484) (.leaf
  0xb04aa3bb8680be2fa6ef02c0b1e51)) (.node (.cov 146) (.cov 85) (.leaf 0x56c3b02c7bc12072)
  (.leaf 0x56e129802f411e74816e5e63c) (.leaf 0x8f83a04b4c7b79a484) (.cov 132)) (.node (.leaf
  0xc90b031b9ba409e006) (.cov 1) (.cov 79) (.leaf 0x158816c5d811d47806) (.leaf 0x31cd2812dd0806)
  (.leaf 0x2578fae409e006)) (.node (.leaf 0x204841e3905a18) (.cov 85) (.leaf
  0x2ec5f2c8c85808a3a12043c) (.cov 19) (.cov 43) (.leaf 0x2058cae2e93e3c))))

private theorem checkCovBranch_zero_ok : checkCovBranch 0 covBranch0 = true := rfl

private theorem checkCovBranch_one_ok : checkCovBranch 1 covBranch1 = true := rfl

/-- Every word `y : Fin 8 → Fin 6` with `y 0 = 0` lies within Hamming distance `4` of some
codeword in `code684`. -/
theorem code684_covers_of_head_eq_zero (y : Fin 8 → Fin 6) (hy : y 0 = 0) :
    ∃ c ∈ code684, hammingDist c y ≤ 4 :=
  checkCovBranch_sound y covBranch0
    ((congrArg Fin.val hy).symm ▸ checkCovBranch_zero_ok)

/-- Every word `y : Fin 8 → Fin 6` with `y 0 = 1` lies within Hamming distance `4` of some
codeword in `code684`. -/
theorem code684_covers_of_head_eq_one (y : Fin 8 → Fin 6) (hy : y 0 = 1) :
    ∃ c ∈ code684, hammingDist c y ≤ 4 :=
  checkCovBranch_sound y covBranch1
    ((congrArg Fin.val hy).symm ▸ checkCovBranch_one_ok)

end Papers.arxiv_2608_19872
