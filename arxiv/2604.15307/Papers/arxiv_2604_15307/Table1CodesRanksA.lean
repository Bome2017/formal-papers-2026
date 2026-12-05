module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.Table1Codes
public import Papers.arxiv_2604_15307.DoublingTower

/-!
# Exact Ranks, Logical Dimensions, and Tanner Girth `8` for `C_2`, `C_3`, and `C_4`

Machine-checked binary parity-check ranks `\mathrm{rank}(H_X) = \mathrm{rank}(H_Z) = 3 P - 2`,
logical qubit dimensions `k = 6 P + 4`, and Tanner-graph girth-`8` certifications (`egirth = 8`
and `girth = 8`) for the Table 1 representative `(3, 12)` APM-LDPC codes `C_2` (`P = 216`),
`C_3` (`P = 240`), and `C_4` (`P = 264`) from Kenta Kasai, *Heuristic Search for
Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`), proved
under standard Lean axioms.

## Main declarations

* `C_2` (`P = 216`): `codeC2_HX_rank`, `codeC2_HZ_rank`, `codeC2_logical_dim`, `codeC2_HX_girth`,
  `codeC2_HZ_girth`.
* `C_3` (`P = 240`): `codeC3_HX_rank`, `codeC3_HZ_rank`, `codeC3_logical_dim`, `codeC3_HX_girth`,
  `codeC3_HZ_girth`.
* `C_4` (`P = 264`): `codeC4_HX_rank`, `codeC4_HZ_rank`, `codeC4_logical_dim`, `codeC4_HX_girth`,
  `codeC4_HZ_girth`.

## Source correspondence

* Section 1 & Section 3 (`ub_en.tex` lines 158--163, 368--391) and Section 7, Tables 1--2
  (`\label{tab:p768-apm-en}`, `ub_en.tex` lines
  1328--1341, 1715--1722): exact `[[2592, 1300]]`, `[[2880, 1444]]`, and `[[3168, 1588]]` code
  parameters and Tanner girth-`8` verification.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Code `C_2` (`P = 216`, `n = 2592`): exact ranks and Tanner girth `8` -/

private def c2AF : Fin 6 → ℕ | 0 => 181 | 1 => 91 | 2 => 37 | 3 => 181 | 4 => 91 | _ => 37
private def c2AFInv : Fin 6 → ℕ | 0 => 37 | 1 => 19 | 2 => 181 | 3 => 37 | 4 => 19 | _ => 181
private def c2BF : Fin 6 → ℕ | 0 => 105 | 1 => 57 | 2 => 192 | 3 => 186 | 4 => 57 | _ => 156
private def c2AG : Fin 6 → ℕ | 0 => 193 | 1 => 97 | 2 => 193 | 3 => 181 | 4 => 97 | _ => 193
private def c2AGInv : Fin 6 → ℕ | 0 => 169 | 1 => 49 | 2 => 169 | 3 => 37 | 4 => 49 | _ => 169
private def c2BG : Fin 6 → ℕ | 0 => 112 | 1 => 116 | 2 => 64 | 3 => 54 | 4 => 44 | _ => 100

private lemma c2_spec : ∀ u : Fin 6,
    (codeC2Family.aF (u.val : ZMod 6) : ZMod 216).val = c2AF u ∧
    (codeC2Family.bF (u.val : ZMod 6)).val = c2BF u ∧
    (codeC2Family.aG (u.val : ZMod 6) : ZMod 216).val = c2AG u ∧
    (codeC2Family.bG (u.val : ZMod 6)).val = c2BG u := fun u ↦ by
  have h := codeC2Family_params u
  fin_cases u <;> exact h

private def c2XCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
    75, 76, 77, 162, 163, 189, 190]

private def c2XInvRows : List ℕ :=
   [0x66c06d00d848f20b2596, 0x44820824104164924124, 0x249000049240001000, 0x66c16902d048f00b2196,
    0x40120120900964104820, 0x1001000200040009000, 0x66c94900d96c62422506, 0x40000000000040000000,
    0x1008249049041200249, 0x66884902d96c72432516, 0x40900904804940824104, 0x1041009048209000249,
    0x64804900904860020104, 0x44104104104860020000, 0x1208209041048000249, 0x66896d90904c720b2196,
    0x44804820904160924104, 0x41209008248000248, 0x64896d80906cf00b0196, 0x40000120024040820000,
    0x40041241249249009, 0x66c049909168f2432506, 0x40900004924944924104, 0x49200009248000200,
    0x66c04d809948f24b2516, 0x44100904804860820004, 0x7a9ce4f4109c42982392,
    0x50048060009840100200, 0x49240009240000200, 0x7894e4f418bc40980392, 0x5484c860909160924304,
    0x200040040040001200, 0x7a9dc06459bc42d02702, 0x5414c14410d860120200, 0x1049040209040009200,
    0x789dc07651bc42d82712, 0x5094884480d940824304, 0x1048209041041200049, 0x7ad4e4645898d2982792,
    0x5004896000d040920200, 0x1041049048209000049, 0x7ad4e0765898c0982392, 0x5484806092d164824304,
    0x1008249001048000049, 0x7ad4c0f411bcd2d12702, 0x5416814402d860920204, 0x1241249248248000048,
    0x7ad5c4f411b8c2d02712, 0x5086884410d944824324, 0x9248001248000040, 0x7adde4f4119842d82792,
    0x5094896480d040920304, 0x48040009000000208, 0x1e5d8df6c8f4b0932204, 0x1414c064109820900200,
    0x40040008000000240, 0x1c14896480d020920204, 0x10048840029004100200, 0x40000000000000,
    0x1c15897488d0309b0204, 0x14148064009820100204, 0x200040040000001200, 0x1c1d89f4c8d0b0d30204,
    0x10068840829000100220, 0x1200040240000008200, 0x1c5d8df6c8d4b2930204, 0x14048060009820100300,
    0x49209240001209049, 0x1e5dadf481d022da2694, 0x1086884410d924824324, 0x49200009248200200,
    0x1c15896480d030930214, 0x10048060009800104200, 0x49240009241000200, 0x1c1d897488d0b0930284,
    0x1414c16410d820120200, 0x49040009200000201, 0x1c5d89f4c8d4b0930604, 0x10048040009000000200]

private def c2ZCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
    73, 74, 75, 76, 77, 78, 79]

private def c2ZInvRows : List ℕ :=
   [0x324772c2ed4b51277e7c, 0x4c35b531367cc49754fe, 0x3edecd331b1487b75bc8, 0xcd1bd78a68931a7020,
    0x4937bc711660cdd794be, 0x2dfa4beb53f891727b50, 0x5db0c902680b72d2808b,
    0x61a3b47016a09dd096bf, 0xa69b64916d92cb6806d, 0x7b73c533807995b587db, 0x6103e55a10a29de082b7,
    0x480c0600c02212011180, 0x6fa1c99dc7fccfa93f54, 0x6511641a28b2946002e7, 0x10182d1180400402031,
    0x6bfba1390039b1b796d9, 0x4d016e3ba812d26400e6, 0x26facb3b5b7491b65b40,
    0x121c1769e5fdc846c8ff, 0xda32e17ac10524c10ea, 0x1265a44952f91e9580ed, 0x49faada6ef4e5ec82987,
    0x28a1af1873ffa4b34f75, 0x96c3606e12293091d82, 0x2d4134965bf6c64cdff, 0x8b5e519337fc4b74cf4,
    0xbb52d493bf3e4772c64, 0x44d9f31b45580ca4ad67, 0x4c6c52024521ba132d82, 0x5e29a258d38104d1bc01,
    0x44598331435a0c84396d, 0x2d4fe24b93da87a4be5b, 0x9a02dd694045b0c90bb, 0x405a82717b4a05c4b93c,
    0x245b64ba4bfc91649beb, 0x4e01e65253c120c3ad09, 0x68428a70fbea47c1ab3d, 0x3008850088c00c06090,
    0x771ff322b6055de36720, 0x68a2ca5cffe8c6e9bf35, 0x44601002010188182c02,
    0x6400e6cdbcb6cfba12d7, 0x6ea04b5320073016e29a, 0x6d6dd24db2da07acb24d,
    0x2797f7223647f9c17624, 0x5eb0415260875232e01b, 0x254be46b53f891a5bbdb,
    0x1bbd3969beb3c055256c, 0x61cffe9a658455e50fae, 0x1b848a5848ec16c36012,
    0x2596fdbcd99002becbfa, 0x64cdff1a45985ca1afee, 0x9d89d20ec4adec0ad81, 0x2d3752bcaad6026d8669,
    0x64cdfd1a36de1ca062f7, 0xcc1bd07526c8058d19, 0x6a9699399e552ba576c2, 0x4cd5f51b327e4ca760f6,
    0x2797f7223647fdc17624, 0x53888c5888cf04c27192, 0x4c35b531367cc49774fe,
    0x60f76f6bc8958376e7c9, 0x409799a6f12296dec91d, 0x4a3734211eeccd17f4ae,
    0x49faad26ef4e5ec82987, 0x3008850088c20c06090, 0x7a273e285e4c8b13f6af, 0x1dc9b002d2ac8c1ad09,
    0x3f2a4602c32399313eb6, 0x455881e05b5e0cc4195c, 0x3f13f52276274fe276a4, 0x10182cee7fbffbfdfce,
    0x405a80717b4a05c4b93c, 0x24977f6dc194027eebcb, 0x2f2252224561bd133bb6,
    0x604e8c703bc855c0babd, 0x68fb2d6908b5b177f649, 0x7abedd351a150faf77ca, 0x60cefc5a1eca55e0a2b7]

/-- Exact binary rank `\mathrm{rank}(H_X) = 646` for `C_2`. -/
theorem codeC2_HX_rank : codeC2.HX.rank = 646 := by
  rw [codeC2_def]
  have hbase := hasConstBlockKer_of_baseInv codeC2Family (m := 8) (Q := 27) rfl
    c2AF c2AFInv c2BF c2AG c2AGInv c2BG c2_spec (by decide) (by decide) false
    c2XCols c2XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC2Family (Q₀ := 27) (s := 3) rfl
    c2AF c2AFInv c2BF c2AG c2AGInv c2BG c2_spec (by decide) (by decide) false
    [2049, 2050] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC2Family c2AF c2AFInv c2BF c2AG c2AGInv c2BG
    c2_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 646` for `C_2`. -/
theorem codeC2_HZ_rank : codeC2.HZ.rank = 646 := by
  rw [codeC2_def]
  have hbase := hasConstBlockKer_of_baseInv codeC2Family (m := 8) (Q := 27) rfl
    c2AF c2AFInv c2BF c2AG c2AGInv c2BG c2_spec (by decide) (by decide) true
    c2ZCols c2ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC2Family (Q₀ := 27) (s := 3) rfl
    c2AF c2AFInv c2BF c2AG c2AGInv c2BG c2_spec (by decide) (by decide) true
    [2049, 2112, 2176] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC2Family c2AF c2AFInv c2BF c2AG c2AGInv c2BG
    c2_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 1300` for `C_2`. -/
theorem codeC2_logical_dim :
    Module.finrank (ZMod 2)
      (codeC2.codeX ⧸ codeC2.codeZ.euclideanDual.comap codeC2.codeX.subtype) = 1300 := by
  rw [codeC2_def]
  exact css_finrank_logical_quotient_eq (codeC2Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC2_def ▸ codeC2_orthog)
    (codeC2_def ▸ codeC2_HX_rank) (codeC2_def ▸ codeC2_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC2.HX`. -/
theorem codeC2_HX_girth :
    (tannerGraph codeC2.HX).egirth = 8 ∧ (tannerGraph codeC2.HX).girth = 8 := by
  rw [codeC2_def]
  let w := mkAff6HXCycle8 codeC2Family c2AF c2BF c2AG c2BG c2_spec
    (mkCoord 216 5 156) (mkActRow 3 216 0 0)
    (mkCoord 216 0 105) (mkActRow 3 216 1 57)
    (mkCoord 216 1 54) (mkActRow 3 216 0 159)
    (mkCoord 216 3 21) (mkActRow 3 216 1 153) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC2Family
    c2AF c2AFInv c2BF c2AG c2AGInv c2BG c2_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC2.HZ`. -/
theorem codeC2_HZ_girth :
    (tannerGraph codeC2.HZ).egirth = 8 ∧ (tannerGraph codeC2.HZ).girth = 8 := by
  rw [codeC2_def]
  let w := mkAff6HZCycle8 codeC2Family c2AF c2BF c2AG c2BG c2_spec
    (mkCoord 216 1 164) (mkActRow 3 216 0 0)
    (mkCoord 216 0 80) (mkActRow 3 216 1 100)
    (mkCoord 216 1 132) (mkActRow 3 216 0 88)
    (mkCoord 216 0 48) (mkActRow 3 216 2 40) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC2Family
    c2AF c2AFInv c2BF c2AG c2AGInv c2BG c2_spec (by decide) (by decide)
    true (by decide) w hw

/-! ### Code `C_3` (`P = 240`, `n = 2880`): exact ranks and Tanner girth `8` -/

private def c3AF : Fin 6 → ℕ | 0 => 1 | 1 => 31 | 2 => 1 | 3 => 31 | 4 => 151 | _ => 1
private def c3AFInv : Fin 6 → ℕ | 0 => 1 | 1 => 31 | 2 => 1 | 3 => 31 | 4 => 151 | _ => 1
private def c3BF : Fin 6 → ℕ | 0 => 54 | 1 => 141 | 2 => 0 | 3 => 153 | 4 => 201 | _ => 96
private def c3AG : Fin 6 → ℕ | 0 => 161 | 1 => 121 | 2 => 121 | 3 => 221 | 4 => 121 | _ => 41
private def c3AGInv : Fin 6 → ℕ | 0 => 161 | 1 => 121 | 2 => 121 | 3 => 101 | 4 => 121 | _ => 41
private def c3BG : Fin 6 → ℕ | 0 => 112 | 1 => 148 | 2 => 180 | 3 => 162 | 4 => 164 | _ => 44

private lemma c3_spec : ∀ u : Fin 6,
    (codeC3Family.aF (u.val : ZMod 6) : ZMod 240).val = c3AF u ∧
    (codeC3Family.bF (u.val : ZMod 6)).val = c3BF u ∧
    (codeC3Family.aG (u.val : ZMod 6) : ZMod 240).val = c3AG u ∧
    (codeC3Family.bG (u.val : ZMod 6)).val = c3BG u := fun u ↦ by
  have h := codeC3Family_params u
  fin_cases u <;> exact h

private def c3XCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 90, 91, 106, 120]

private def c3XInvRows : List ℕ :=
   [0x4eca61a4d16, 0x1fb8f619ead, 0x240240041, 0x4e826524d94, 0x1f28ff19fa9, 0x1041040249,
    0x4cc24124984, 0x1ba8b719789, 0x1209209209, 0x4c8b45b6904, 0x1b3abe3d689, 0x48049008,
    0x4ec36136d06, 0x1faaf73de8d, 0x6d8ed33fb94, 0x610c921b210, 0x241240241, 0x6dc6f7bff16,
    0x619cdb1bb14, 0x1041208200, 0x6f86f72ff94, 0x651cda3ba10, 0x1209049241, 0x6fcff3adf16,
    0x658ed33fb14, 0x48249048, 0x6d87d7adb04, 0x611e9b3f330, 0x48049048, 0x234db209612,
    0x7ea66526d9d, 0x241240041, 0x230c961b600, 0x7e242d02db9, 0x1201049241, 0x21049209200,
    0x7a3425265b9, 0x248009009, 0x230db289690, 0x7e266426c99, 0x1241040249, 0x210c921b210,
    0x7a242502599]

private def c3ZCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45]

private def c3ZInvRows : List ℕ :=
   [0x1921fc75ca3, 0x1c93e67dab1, 0x16c0772829f, 0x203e6b4e782, 0xdaebb0d712, 0x32891506998,
    0x1732d294176, 0x16068bf45f5, 0x10cbfbace59, 0x3d1838cf6d4, 0x34b90c32d33, 0x2d97118fac,
    0x1fdb16cbc7, 0x214b322eb05, 0x4c09a775d39, 0x61da65165bc, 0x4874768ab1, 0x49e00f5923e,
    0x4ac4c72d615, 0x20b683c20c6, 0x66a14e06a02, 0x7f80f2734a1, 0x1355960c83, 0x71159fbabe5,
    0x47ea7c22107, 0xd267381156, 0x5efdc91db26, 0x7b460eaf3c9, 0x49cf1b89a51, 0x6d867987154,
    0x214b322eb01, 0x71119fbabe5, 0x53537010c34, 0x1814a115020, 0x481dbe359b9, 0x5a0f3c818cc,
    0x2d1838cf6d4, 0x7f80b2734a1, 0x7d59836bf0d, 0x1733d294176, 0x512bf4f5c67, 0x47ea7c20107,
    0x399f7fb7c65]

/-- Exact binary rank `\mathrm{rank}(H_X) = 718` for `C_3`. -/
theorem codeC3_HX_rank : codeC3.HX.rank = 718 := by
  rw [codeC3_def]
  have hbase := hasConstBlockKer_of_baseInv codeC3Family (m := 16) (Q := 15) rfl
    c3AF c3AFInv c3BF c3AG c3AGInv c3BG c3_spec (by decide) (by decide) false
    c3XCols c3XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC3Family (Q₀ := 15) (s := 4) rfl
    c3AF c3AFInv c3BF c3AG c3AGInv c3BG c3_spec (by decide) (by decide) false
    [2050, 2049] [513, 2052] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC3Family c3AF c3AFInv c3BF c3AG c3AGInv c3BG
    c3_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 718` for `C_3`. -/
theorem codeC3_HZ_rank : codeC3.HZ.rank = 718 := by
  rw [codeC3_def]
  have hbase := hasConstBlockKer_of_baseInv codeC3Family (m := 16) (Q := 15) rfl
    c3AF c3AFInv c3BF c3AG c3AGInv c3BG c3_spec (by decide) (by decide) true
    c3ZCols c3ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC3Family (Q₀ := 15) (s := 4) rfl
    c3AF c3AFInv c3BF c3AG c3AGInv c3BG c3_spec (by decide) (by decide) true
    [2049, 2176] [6815808, 6816000] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC3Family c3AF c3AFInv c3BF c3AG c3AGInv c3BG
    c3_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 1444` for `C_3`. -/
theorem codeC3_logical_dim :
    Module.finrank (ZMod 2)
      (codeC3.codeX ⧸ codeC3.codeZ.euclideanDual.comap codeC3.codeX.subtype) = 1444 := by
  rw [codeC3_def]
  exact css_finrank_logical_quotient_eq (codeC3Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC3_def ▸ codeC3_orthog)
    (codeC3_def ▸ codeC3_HX_rank) (codeC3_def ▸ codeC3_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC3.HX`. -/
theorem codeC3_HX_girth :
    (tannerGraph codeC3.HX).egirth = 8 ∧ (tannerGraph codeC3.HX).girth = 8 := by
  rw [codeC3_def]
  let w := mkAff6HXCycle8 codeC3Family c3AF c3BF c3AG c3BG c3_spec
    (mkCoord 240 7 148) (mkActRow 3 240 0 0)
    (mkCoord 240 0 54) (mkActRow 3 240 1 198)
    (mkCoord 240 1 12) (mkActRow 3 240 2 156)
    (mkCoord 240 6 80) (mkActRow 3 240 1 36) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC3Family
    c3AF c3AFInv c3BF c3AG c3AGInv c3BG c3_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC3.HZ`. -/
theorem codeC3_HZ_girth :
    (tannerGraph codeC3.HZ).egirth = 8 ∧ (tannerGraph codeC3.HZ).girth = 8 := by
  rw [codeC3_def]
  let w := mkAff6HZCycle8 codeC3Family c3AF c3BF c3AG c3BG c3_spec
    (mkCoord 240 10 0) (mkActRow 3 240 0 0)
    (mkCoord 240 0 208) (mkActRow 3 240 1 116)
    (mkCoord 240 1 164) (mkActRow 3 240 0 48)
    (mkCoord 240 9 105) (mkActRow 3 240 2 201) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC3Family
    c3AF c3AFInv c3BF c3AG c3AGInv c3BG c3_spec (by decide) (by decide)
    true (by decide) w hw

/-! ### Code `C_4` (`P = 264`, `n = 3168`): exact ranks and Tanner girth `8` -/

private def c4AF : Fin 6 → ℕ | 0 => 67 | 1 => 1 | 2 => 1 | 3 => 133 | 4 => 1 | _ => 1
private def c4AFInv : Fin 6 → ℕ | 0 => 67 | 1 => 1 | 2 => 1 | 3 => 133 | 4 => 1 | _ => 1
private def c4BF : Fin 6 → ℕ | 0 => 126 | 1 => 177 | 2 => 126 | 3 => 198 | 4 => 261 | _ => 144
private def c4AG : Fin 6 → ℕ | 0 => 89 | 1 => 1 | 2 => 89 | 3 => 89 | 4 => 1 | _ => 1
private def c4AGInv : Fin 6 → ℕ | 0 => 89 | 1 => 1 | 2 => 89 | 3 => 89 | 4 => 1 | _ => 1
private def c4BG : Fin 6 → ℕ | 0 => 136 | 1 => 248 | 2 => 48 | 3 => 86 | 4 => 32 | _ => 124

private lemma c4_spec : ∀ u : Fin 6,
    (codeC4Family.aF (u.val : ZMod 6) : ZMod 264).val = c4AF u ∧
    (codeC4Family.bF (u.val : ZMod 6)).val = c4BF u ∧
    (codeC4Family.aG (u.val : ZMod 6) : ZMod 264).val = c4AG u ∧
    (codeC4Family.bG (u.val : ZMod 6)).val = c4BG u := fun u ↦ by
  have h := codeC4Family_params u
  fin_cases u <;> exact h

private def c4XCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74,
    75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 198, 199,
    231, 232]

private def c4XInvRows : List ℕ :=
   [0x1a92524b00ffdbb616492449d, 0x1000000200b6da0014000092d, 0x200040000000,
    0x1a92524b00ffdfb61e492449d, 0x1000000200b6d20004000092d, 0x1200040000001,
    0x1a92524b00ffffb61e492449f, 0x1000000200b69200040000929, 0x9200040000009,
    0x1a92524b00feffb61e492448f, 0x1000000200b49200040000909, 0x49200040000049,
    0x1a92524b00f6ffb61e492440f, 0x1000000200a49200040000809, 0x249200040000249,
    0x1a92524b00b6ffb61e492400f, 0x1000000200249200040000009, 0x1249200040001249,
    0x1a92524b02b6ffb61e492600f, 0x1000000204249200040004009, 0x49209240000,
    0x1a92524b00ffdb24576da449d, 0x1000000200b6db2496490092d, 0x49009200000,
    0x1a92524b00ffdb24176d2449d, 0x1000000200b6db2416480092d, 0x48009000000,
    0x1a92524b00ffdb2617692449d, 0x1000000200b6db2016400092d, 0x40008000000,
    0x1a92524b00ffdb3617492449d, 0x1000000200b6db0016000092d, 0x17b6ed8203db492c1136dbff4,
    0x1524b68205000008025b6d240, 0x8001249249249249249, 0x17b6ec8201926dbe581249b66,
    0x1524b4820192492c901249b64, 0x48001249249049249249, 0x17b6e48201926dbe181249b66,
    0x1524a4820192492c101249b64, 0x248001249248049249249, 0x17b6a48201926dbc181249b66,
    0x1524248201924928101249b64, 0x1248001249240049249249, 0x17b4a48201926dac181249b66,
    0x1520248201924908101249b64, 0x9248001249200049249249, 0x17a4a48201926d2c181249b66,
    0x1500248201924808101249b64, 0x49248001249000049249249, 0x1724a4820192692c181249b66,
    0x1400248201924008101249b64, 0x1249248000000000000, 0x17b6eda69192492c1136dbff4,
    0x1524b6cb21920008025b6d240, 0x1241240000000000000, 0x17b6eda68193492c1136dbff4,
    0x1524b6cb01900008025b6d240, 0x1201200000000000000, 0x17b6eda6019b492c1136dbff4,
    0x1524b6ca01800008025b6d240, 0x1001000000000000000, 0x17b6eda201db492c1136dbff4,
    0x1524b6c201000008025b6d240, 0x49248001249200049249249, 0xdb6f6c9016db69a0e5b6dffb,
    0x400248001249208041249249, 0x1249249200040000000, 0xd24bfed916db69a0f7fffb69,
    0x524b6c921249208065b6db6d, 0x1241249200040000001, 0xd24bfed816db69a0f7fffb6b,
    0x524b6c901249208065b6db69, 0x1201249200040000009, 0xd24bfed016db69a0f7fffb7b,
    0x524b6c801249208065b6db49, 0x1001249200040000049, 0xd24bfe9016db69a0f7fffbfb,
    0x524b6c001249208065b6da49, 0x1249200040000249, 0xd24bfc9016db69a0f7fffffb,
    0x524b68001249208065b6d249, 0x8001249200040001249, 0xd24bec9016db69a0f7ffdffb,
    0x524b48001249208065b69249, 0x48001249200040009249, 0xd24b6c9016db69a0f7fedffb,
    0x524a48001249208065b49249, 0x248001249200040049249, 0xd24f6c9016db69a0f7f6dffb,
    0x524248001249208065a49249, 0x1248001249200040249249, 0xd26f6c9016db69a0f7b6dffb,
    0x520248001249208065249249, 0x9248001249200041249249, 0xd36f6c9016db69a0f5b6dffb,
    0x500248001249208061249249]

private def c4ZCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72,
    73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
    97, 99]

private def c4ZInvRows : List ℕ :=
   [0xb411e42ce2bb400a92a41e78, 0x1d45a1e1fa18e3fc38b340dad, 0x9ed8c32353ca0d6bc658f8ee,
    0x2c1ec6d5b9eff2c78815bdf7, 0x1ba8d3446e427958f688d3559, 0xfa57fea4326599c12ff28942,
    0x7e2ef5829cb59b5d86f51750, 0x1a182bdeb3695381551d6bbde, 0xb398c9f8c0e6c36b46334d05,
    0x905090cdb666d7880e0fbd97, 0x1ebb7d4185cffab3c4067793d, 0x1057a874ab03e9c72caf2618,
    0x8e1561d4e0fcb12c92b75d72, 0x157aa40e4f054cd87e97b2705, 0x8e2ca4100bd5435987b3810e,
    0xee73cd87abd07bf6ac1dec83, 0x1a50fc393950ff855850b9fe7, 0xefbde3a70d6017abfbc4f098,
    0x80f0747a0d49d2dc7dda2a2f, 0x1cfdc27d94029a93ee68e58f6, 0x8e81057b38cab03ec312caf2,
    0x995b60f739849b8a2889a997, 0x1f4f5dee416e4dd92de32295f, 0xead0e8f6959f8c9fdeceaf7d,
    0xc64ae0049feed13fa687fd72, 0x13ff333975f708709c0bc12cc, 0xa5e95ffbff366999eb4035da,
    0x4139186bacbc8498290aa5a3, 0x18a72836eec2dac22105f8774, 0x31923cf75586be5363a6a9c6,
    0x7aa6db1e362e29ac5560632d, 0x13436203976c4f575b3d16397, 0xd643b63943997e869da012b1,
    0x12974a444688ae3533186b272, 0x6e795ff637b6729aaa523148, 0xa39b11cdd48279504752a4c2,
    0x15ca685b83782f107d1120205, 0x70057b2b8a05e64b23ae0dd1, 0xf2a1d1936c5a47e36f38e8a6,
    0x10dc875a7303d9c58d5b781be, 0x11ad7958679940cc48dda03b, 0x4882c9caa9bb271d395747d,
    0x1f9400aa90dc6f6ad0f64639d, 0x715bb1a4f4838b0437d2864a, 0x4a383b17636be11836f992a7,
    0x1a2fc0d22e21da10c26048d7d, 0x1b5b2d286c55d54714c60318, 0xd20e5c2ad31685a0390ced54,
    0x100e3ce8c6338e3f56d03fa79, 0x26e91224aae72754d70f9f57, 0x81f4415d50fda06762355be8,
    0x1901dd3f86a12f4373538425c, 0xd931ced7608f4838122ecbf3, 0x61db55134fa48e50440711f2,
    0x185a41cce23424a26d077ca51, 0xd808d6bccc33cca03b246ed0, 0xd152c0bb56dffe1aef8f7fd,
    0x1ba2341ed9638455921663ce5, 0xd1c015eda9d7e867737147c8, 0x6d03fa79cd98d9ddd958ea6,
    0x154508c6e3de83eaf8d7bc066, 0x9f860f6d790931acce27f0f2, 0x58f8a2c6d17a1e7c46fe447f,
    0x14a783b17636be11836f992a7, 0x1b02fc4b3510e78d9190b1be5, 0x1f9e0f2efa389227370cadfa2,
    0xf18bc5def9ca59d84a08ac65, 0x19aec65bca86c203877b5ff77, 0x139230c30c3a90a941d29946a,
    0x83004ddf55d14ecd3c4faa8f, 0x14cf16dcc9c8118c0fdbd241d, 0x1d28a21a83d57b25e56a1830b,
    0xe8a3f2203509f66b71886225, 0x183e6d1b73be8df01520400b0, 0x1e2759600355d8bf32e737126,
    0xd808d6bccc33cca03b246e50, 0x116ede90e00a6e106f4a09305, 0x177c10fd2750c4693cc76a96f,
    0x4f18d6cefa1de50cb529bb26, 0x12cfd0859dad71132e516478f, 0x1482ce5d5887dd26c0735ddff,
    0x65d1f1c94b6ca86de1d559b0, 0x1ee33267af6a76f6ab3cd5504, 0x1a50a91779c0e8a648643cfa3,
    0xb398c9f8c0e6c36b46324d05, 0x115f48c0395249daede787786, 0x1a18fef0f3f944a24569eeb9a,
    0x7e2ef7829cb59b5d86f51750, 0x13436203976c4f475b3d16397, 0x185a41cce23424826d077ca51,
    0xfe29df3b81d0a512a45d8cdf, 0x1ba2341e99638455921663ce5, 0x124fb82cec5f25832e73ec40b,
    0xfe109aff6af95767b11950a3, 0x1ca884f6d6e2233c44b233888, 0x1ae0772ca0f8d276ea2894924,
    0xffdab4dfcc493b3ae4c04cb8]

/-- Exact binary rank `\mathrm{rank}(H_X) = 790` for `C_4`. -/
theorem codeC4_HX_rank : codeC4.HX.rank = 790 := by
  rw [codeC4_def]
  have hbase := hasConstBlockKer_of_baseInv codeC4Family (m := 8) (Q := 33) rfl
    c4AF c4AFInv c4BF c4AG c4AGInv c4BG c4_spec (by decide) (by decide) false
    c4XCols c4XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC4Family (Q₀ := 33) (s := 3) rfl
    c4AF c4AFInv c4BF c4AG c4AGInv c4BG c4_spec (by decide) (by decide) false
    [2050, 2049] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC4Family c4AF c4AFInv c4BF c4AG c4AGInv c4BG
    c4_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 790` for `C_4`. -/
theorem codeC4_HZ_rank : codeC4.HZ.rank = 790 := by
  rw [codeC4_def]
  have hbase := hasConstBlockKer_of_baseInv codeC4Family (m := 8) (Q := 33) rfl
    c4AF c4AFInv c4BF c4AG c4AGInv c4BG c4_spec (by decide) (by decide) true
    c4ZCols c4ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC4Family (Q₀ := 33) (s := 3) rfl
    c4AF c4AFInv c4BF c4AG c4AGInv c4BG c4_spec (by decide) (by decide) true
    [2049, 2112] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC4Family c4AF c4AFInv c4BF c4AG c4AGInv c4BG
    c4_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 1588` for `C_4`. -/
theorem codeC4_logical_dim :
    Module.finrank (ZMod 2)
      (codeC4.codeX ⧸ codeC4.codeZ.euclideanDual.comap codeC4.codeX.subtype) = 1588 := by
  rw [codeC4_def]
  exact css_finrank_logical_quotient_eq (codeC4Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC4_def ▸ codeC4_orthog)
    (codeC4_def ▸ codeC4_HX_rank) (codeC4_def ▸ codeC4_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC4.HX`. -/
theorem codeC4_HX_girth :
    (tannerGraph codeC4.HX).egirth = 8 ∧ (tannerGraph codeC4.HX).girth = 8 := by
  rw [codeC4_def]
  let w := mkAff6HXCycle8 codeC4Family c4AF c4BF c4AG c4BG c4_spec
    (mkCoord 264 6 136) (mkActRow 3 264 0 0)
    (mkCoord 264 0 126) (mkActRow 3 264 1 246)
    (mkCoord 264 1 240) (mkActRow 3 264 0 63)
    (mkCoord 264 2 189) (mkActRow 3 264 1 12) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC4Family
    c4AF c4AFInv c4BF c4AG c4AGInv c4BG c4_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC4.HZ`. -/
theorem codeC4_HZ_girth :
    (tannerGraph codeC4.HZ).egirth = 8 ∧ (tannerGraph codeC4.HZ).girth = 8 := by
  rw [codeC4_def]
  let w := mkAff6HZCycle8 codeC4Family c4AF c4BF c4AG c4BG c4_spec
    (mkCoord 264 9 66) (mkActRow 3 264 0 0)
    (mkCoord 264 0 40) (mkActRow 3 264 1 24)
    (mkCoord 264 2 164) (mkActRow 3 264 0 196)
    (mkCoord 264 5 212) (mkActRow 3 264 2 210) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC4Family
    c4AF c4AFInv c4BF c4AG c4AGInv c4BG c4_spec (by decide) (by decide)
    true (by decide) w hw

end Papers.arxiv_2604_15307

end
