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
# Exact Ranks, Logical Dimensions, and Tanner Girth `8` for `C_5` through `C_8`

Machine-checked binary parity-check ranks `\mathrm{rank}(H_X) = \mathrm{rank}(H_Z) = 3 P - 2`,
logical qubit dimensions `k = 6 P + 4`, and Tanner-graph girth-`8` certifications (`egirth = 8`
and `girth = 8`) for the Table 1 representative `(3, 12)` APM-LDPC codes `C_5` (`P = 288`),
`C_6` (`P = 384`), `C_7` (`P = 384`), and `C_8` (`P = 576`) from Kenta Kasai, *Heuristic Search for
Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`), proved
under standard Lean axioms.

## Main declarations

* `C_5` (`P = 288`): `codeC5_HX_rank`, `codeC5_HZ_rank`, `codeC5_logical_dim`, `codeC5_HX_girth`,
  `codeC5_HZ_girth`.
* `C_6` (`P = 384`): `codeC6_HX_rank`, `codeC6_HZ_rank`, `codeC6_logical_dim`, `codeC6_HX_girth`,
  `codeC6_HZ_girth`.
* `C_7` (`P = 384`): `codeC7_HX_rank`, `codeC7_HZ_rank`, `codeC7_logical_dim`, `codeC7_HX_girth`,
  `codeC7_HZ_girth`.
* `C_8` (`P = 576`): `codeC8_HX_rank`, `codeC8_HZ_rank`, `codeC8_logical_dim`, `codeC8_HX_girth`,
  `codeC8_HZ_girth`.

## Source correspondence

* Section 1 & Section 3 (`ub_en.tex` lines 158--163, 368--391) and Section 7, Tables 1--2
  (`\label{tab:p768-apm-en}`, `ub_en.tex` lines
  1343--1361, 1724--1734): exact `[[3456, 1732]]`, `[[4608, 2308]]`, and `[[6912, 3460]]` code
  parameters and Tanner girth-`8` verification.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Code `C_5` (`P = 288`, `n = 3456`): exact ranks and Tanner girth `8` -/

private def c5AF : Fin 6 → ℕ | 0 => 73 | 1 => 241 | 2 => 241 | 3 => 1 | 4 => 1 | _ => 97
private def c5AFInv : Fin 6 → ℕ | 0 => 217 | 1 => 49 | 2 => 49 | 3 => 1 | 4 => 1 | _ => 193
private def c5BF : Fin 6 → ℕ | 0 => 98 | 1 => 244 | 2 => 36 | 3 => 192 | 4 => 64 | _ => 72
private def c5AG : Fin 6 → ℕ | 0 => 109 | 1 => 217 | 2 => 1 | 3 => 217 | 4 => 217 | _ => 37
private def c5AGInv : Fin 6 → ℕ | 0 => 37 | 1 => 73 | 2 => 1 | 3 => 73 | 4 => 73 | _ => 109
private def c5BG : Fin 6 → ℕ | 0 => 75 | 1 => 186 | 2 => 120 | 3 => 0 | 4 => 126 | _ => 141

private lemma c5_spec : ∀ u : Fin 6,
    (codeC5Family.aF (u.val : ZMod 6) : ZMod 288).val = c5AF u ∧
    (codeC5Family.bF (u.val : ZMod 6)).val = c5BF u ∧
    (codeC5Family.aG (u.val : ZMod 6) : ZMod 288).val = c5AG u ∧
    (codeC5Family.bG (u.val : ZMod 6)).val = c5BG u := fun u ↦ by
  have h := codeC5Family_params u
  fin_cases u <;> exact h

private def c5XCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 27, 28, 29, 31, 36, 37]

private def c5XInvRows : List ℕ :=
   [0x84c69, 0x1d042a, 0x2100, 0x94460, 0x484c79, 0x420, 0xd0428, 0x222100, 0xef6f31, 0x1d05c09,
    0x10008, 0xba2560, 0x1d2d80d, 0x50048, 0xd05809, 0x1d27909, 0xa72148, 0x1d2580d, 0x84460,
    0x981460, 0x1d05809, 0x80420, 0xcd4eb1, 0x1d2d90d, 0x84c68]

private def c5ZCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 54, 55, 81, 82]

private def c5ZInvRows : List ℕ :=
   [0x1414922, 0xb28025, 0x8001, 0x1404920, 0xb08021, 0x48009, 0x1484930, 0xa08001, 0x808249,
    0x1888249, 0x208, 0x808659, 0x1888a69, 0x1248, 0x80a6d9, 0x188cb69, 0x248, 0x1c1cffb,
    0x13a0b4c, 0x9248, 0x1c0effb, 0x1384b4c, 0x48001, 0x1c8cb69, 0x1280268]

/-- Exact binary rank `\mathrm{rank}(H_X) = 862` for `C_5`. -/
theorem codeC5_HX_rank : codeC5.HX.rank = 862 := by
  rw [codeC5_def]
  have hbase := hasConstBlockKer_of_baseInv codeC5Family (m := 32) (Q := 9) rfl
    c5AF c5AFInv c5BF c5AG c5AGInv c5BG c5_spec (by decide) (by decide) false
    c5XCols c5XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC5Family (Q₀ := 9) (s := 5) rfl
    c5AF c5AFInv c5BF c5AG c5AGInv c5BG c5_spec (by decide) (by decide) false
    [2049, 2112] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC5Family c5AF c5AFInv c5BF c5AG c5AGInv c5BG
    c5_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 862` for `C_5`. -/
theorem codeC5_HZ_rank : codeC5.HZ.rank = 862 := by
  rw [codeC5_def]
  have hbase := hasConstBlockKer_of_baseInv codeC5Family (m := 32) (Q := 9) rfl
    c5AF c5AFInv c5BF c5AG c5AGInv c5BG c5_spec (by decide) (by decide) true
    c5ZCols c5ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC5Family (Q₀ := 9) (s := 5) rfl
    c5AF c5AFInv c5BF c5AG c5AGInv c5BG c5_spec (by decide) (by decide) true
    [2049, 2050] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC5Family c5AF c5AFInv c5BF c5AG c5AGInv c5BG
    c5_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 1732` for `C_5`. -/
theorem codeC5_logical_dim :
    Module.finrank (ZMod 2)
      (codeC5.codeX ⧸ codeC5.codeZ.euclideanDual.comap codeC5.codeX.subtype) = 1732 := by
  rw [codeC5_def]
  exact css_finrank_logical_quotient_eq (codeC5Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC5_def ▸ codeC5_orthog)
    (codeC5_def ▸ codeC5_HX_rank) (codeC5_def ▸ codeC5_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC5.HX`. -/
theorem codeC5_HX_girth :
    (tannerGraph codeC5.HX).egirth = 8 ∧ (tannerGraph codeC5.HX).girth = 8 := by
  rw [codeC5_def]
  let w := mkAff6HXCycle8 codeC5Family c5AF c5BF c5AG c5BG c5_spec
    (mkCoord 288 5 72) (mkActRow 3 288 0 0)
    (mkCoord 288 0 98) (mkActRow 3 288 1 122)
    (mkCoord 288 1 76) (mkActRow 3 288 0 120)
    (mkCoord 288 2 156) (mkActRow 3 288 1 8) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC5Family
    c5AF c5AFInv c5BF c5AG c5AGInv c5BG c5_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC5.HZ`. -/
theorem codeC5_HZ_girth :
    (tannerGraph codeC5.HZ).egirth = 8 ∧ (tannerGraph codeC5.HZ).girth = 8 := by
  rw [codeC5_def]
  let w := mkAff6HZCycle8 codeC5Family c5AF c5BF c5AG c5BG c5_spec
    (mkCoord 288 5 246) (mkActRow 3 288 0 0)
    (mkCoord 288 0 105) (mkActRow 3 288 1 219)
    (mkCoord 288 1 144) (mkActRow 3 288 0 285)
    (mkCoord 288 3 69) (mkActRow 3 288 2 102) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC5Family
    c5AF c5AFInv c5BF c5AG c5AGInv c5BG c5_spec (by decide) (by decide)
    true (by decide) w hw

/-! ### Code `C_6` (`P = 384`, `n = 4608`): exact ranks and Tanner girth `8` -/

private def c6AF : Fin 6 → ℕ | 0 => 181 | 1 => 145 | 2 => 233 | 3 => 169 | 4 => 337 | _ => 89
private def c6AFInv : Fin 6 → ℕ | 0 => 157 | 1 => 241 | 2 => 89 | 3 => 25 | 4 => 49 | _ => 233
private def c6BF : Fin 6 → ℕ | 0 => 282 | 1 => 8 | 2 => 180 | 3 => 84 | 4 => 296 | _ => 108
private def c6AG : Fin 6 → ℕ | 0 => 127 | 1 => 157 | 2 => 277 | 3 => 163 | 4 => 13 | _ => 229
private def c6AGInv : Fin 6 → ℕ | 0 => 127 | 1 => 181 | 2 => 61 | 3 => 139 | 4 => 325 | _ => 109
private def c6BG : Fin 6 → ℕ | 0 => 63 | 1 => 366 | 2 => 138 | 3 => 129 | 4 => 294 | _ => 114

private lemma c6_spec : ∀ u : Fin 6,
    (codeC6Family.aF (u.val : ZMod 6) : ZMod 384).val = c6AF u ∧
    (codeC6Family.bF (u.val : ZMod 6)).val = c6BF u ∧
    (codeC6Family.aG (u.val : ZMod 6) : ZMod 384).val = c6AG u ∧
    (codeC6Family.bG (u.val : ZMod 6)).val = c6BG u := fun u ↦ by
  have h := codeC6Family_params u
  fin_cases u <;> exact h

private def c6XCols : List ℕ :=
   [0, 1, 2, 3, 4, 6, 18]

private def c6XInvRows : List ℕ :=
   [0x48, 0x24, 0x60, 0x1e, 0x40, 0x1, 0x54]

private def c6ZCols : List ℕ :=
   [0, 1, 2, 18, 19, 21, 22]

private def c6ZInvRows : List ℕ :=
   [0x30, 0x2d, 0x6c, 0x9, 0x1, 0x5e, 0x20]

/-- Exact binary rank `\mathrm{rank}(H_X) = 1150` for `C_6`. -/
theorem codeC6_HX_rank : codeC6.HX.rank = 1150 := by
  rw [codeC6_def]
  have hbase := hasConstBlockKer_of_baseInv codeC6Family (m := 128) (Q := 3) rfl
    c6AF c6AFInv c6BF c6AG c6AGInv c6BG c6_spec (by decide) (by decide) false
    c6XCols c6XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC6Family (Q₀ := 3) (s := 7) rfl
    c6AF c6AFInv c6BF c6AG c6AGInv c6BG c6_spec (by decide) (by decide) false
    [2112, 2049] [11010049, 11010052] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC6Family c6AF c6AFInv c6BF c6AG c6AGInv c6BG
    c6_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 1150` for `C_6`. -/
theorem codeC6_HZ_rank : codeC6.HZ.rank = 1150 := by
  rw [codeC6_def]
  have hbase := hasConstBlockKer_of_baseInv codeC6Family (m := 128) (Q := 3) rfl
    c6AF c6AFInv c6BF c6AG c6AGInv c6BG c6_spec (by decide) (by decide) true
    c6ZCols c6ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC6Family (Q₀ := 3) (s := 7) rfl
    c6AF c6AFInv c6BF c6AG c6AGInv c6BG c6_spec (by decide) (by decide) true
    [2049, 2050] [8391169, 12583428] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC6Family c6AF c6AFInv c6BF c6AG c6AGInv c6BG
    c6_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 2308` for `C_6`. -/
theorem codeC6_logical_dim :
    Module.finrank (ZMod 2)
      (codeC6.codeX ⧸ codeC6.codeZ.euclideanDual.comap codeC6.codeX.subtype) = 2308 := by
  rw [codeC6_def]
  exact css_finrank_logical_quotient_eq (codeC6Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC6_def ▸ codeC6_orthog)
    (codeC6_def ▸ codeC6_HX_rank) (codeC6_def ▸ codeC6_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC6.HX`. -/
theorem codeC6_HX_girth :
    (tannerGraph codeC6.HX).egirth = 8 ∧ (tannerGraph codeC6.HX).girth = 8 := by
  rw [codeC6_def]
  let w := mkAff6HXCycle8 codeC6Family c6AF c6BF c6AG c6BG c6_spec
    (mkCoord 384 11 114) (mkActRow 3 384 0 0)
    (mkCoord 384 0 282) (mkActRow 3 384 1 222)
    (mkCoord 384 1 144) (mkActRow 3 384 0 136)
    (mkCoord 384 4 48) (mkActRow 3 384 1 252) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC6Family
    c6AF c6AFInv c6BF c6AG c6AGInv c6BG c6_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC6.HZ`. -/
theorem codeC6_HZ_girth :
    (tannerGraph codeC6.HZ).egirth = 8 ∧ (tannerGraph codeC6.HZ).girth = 8 := by
  rw [codeC6_def]
  let w := mkAff6HZCycle8 codeC6Family c6AF c6BF c6AG c6BG c6_spec
    (mkCoord 384 10 108) (mkActRow 3 384 0 0)
    (mkCoord 384 0 63) (mkActRow 3 384 1 273)
    (mkCoord 384 1 174) (mkActRow 3 384 0 24)
    (mkCoord 384 7 12) (mkActRow 3 384 2 212) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC6Family
    c6AF c6AFInv c6BF c6AG c6AGInv c6BG c6_spec (by decide) (by decide)
    true (by decide) w hw

/-! ### Code `C_7` (`P = 384`, `n = 4608`): exact ranks and Tanner girth `8` -/

private def c7AF : Fin 6 → ℕ | 0 => 1 | 1 => 169 | 2 => 121 | 3 => 49 | 4 => 241 | _ => 121
private def c7AFInv : Fin 6 → ℕ | 0 => 1 | 1 => 25 | 2 => 73 | 3 => 337 | 4 => 145 | _ => 73
private def c7BF : Fin 6 → ℕ | 0 => 66 | 1 => 357 | 2 => 183 | 3 => 54 | 4 => 102 | _ => 63
private def c7AG : Fin 6 → ℕ | 0 => 65 | 1 => 1 | 2 => 257 | 3 => 305 | 4 => 193 | _ => 65
private def c7AGInv : Fin 6 → ℕ | 0 => 65 | 1 => 1 | 2 => 257 | 3 => 209 | 4 => 193 | _ => 65
private def c7BG : Fin 6 → ℕ | 0 => 296 | 1 => 96 | 2 => 0 | 3 => 70 | 4 => 120 | _ => 216

private lemma c7_spec : ∀ u : Fin 6,
    (codeC7Family.aF (u.val : ZMod 6) : ZMod 384).val = c7AF u ∧
    (codeC7Family.bF (u.val : ZMod 6)).val = c7BF u ∧
    (codeC7Family.aG (u.val : ZMod 6) : ZMod 384).val = c7AG u ∧
    (codeC7Family.bG (u.val : ZMod 6)).val = c7BG u := fun u ↦ by
  have h := codeC7Family_params u
  fin_cases u <;> exact h

private def c7XCols : List ℕ :=
   [0, 1, 2, 18, 19, 21, 22]

private def c7XInvRows : List ℕ :=
   [0x5f, 0x9, 0x33, 0x21, 0x1, 0x6e, 0x2c]

private def c7ZCols : List ℕ :=
   [0, 1, 2, 3, 4, 6, 9]

private def c7ZInvRows : List ℕ :=
   [0x3f, 0x7e, 0x1d, 0x77, 0x7f, 0x73, 0x20]

/-- Exact binary rank `\mathrm{rank}(H_X) = 1150` for `C_7`. -/
theorem codeC7_HX_rank : codeC7.HX.rank = 1150 := by
  rw [codeC7_def]
  have hbase := hasConstBlockKer_of_baseInv codeC7Family (m := 128) (Q := 3) rfl
    c7AF c7AFInv c7BF c7AG c7AGInv c7BG c7_spec (by decide) (by decide) false
    c7XCols c7XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC7Family (Q₀ := 3) (s := 7) rfl
    c7AF c7AFInv c7BF c7AG c7AGInv c7BG c7_spec (by decide) (by decide) false
    [2049, 2052] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC7Family c7AF c7AFInv c7BF c7AG c7AGInv c7BG
    c7_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 1150` for `C_7`. -/
theorem codeC7_HZ_rank : codeC7.HZ.rank = 1150 := by
  rw [codeC7_def]
  have hbase := hasConstBlockKer_of_baseInv codeC7Family (m := 128) (Q := 3) rfl
    c7AF c7AFInv c7BF c7AG c7AGInv c7BG c7_spec (by decide) (by decide) true
    c7ZCols c7ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC7Family (Q₀ := 3) (s := 7) rfl
    c7AF c7AFInv c7BF c7AG c7AGInv c7BG c7_spec (by decide) (by decide) true
    [2112, 2049] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC7Family c7AF c7AFInv c7BF c7AG c7AGInv c7BG
    c7_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 2308` for `C_7`. -/
theorem codeC7_logical_dim :
    Module.finrank (ZMod 2)
      (codeC7.codeX ⧸ codeC7.codeZ.euclideanDual.comap codeC7.codeX.subtype) = 2308 := by
  rw [codeC7_def]
  exact css_finrank_logical_quotient_eq (codeC7Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC7_def ▸ codeC7_orthog)
    (codeC7_def ▸ codeC7_HX_rank) (codeC7_def ▸ codeC7_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC7.HX`. -/
theorem codeC7_HX_girth :
    (tannerGraph codeC7.HX).egirth = 8 ∧ (tannerGraph codeC7.HX).girth = 8 := by
  rw [codeC7_def]
  let w := mkAff6HXCycle8 codeC7Family c7AF c7BF c7AG c7BG c7_spec
    (mkCoord 384 5 63) (mkActRow 3 384 0 0)
    (mkCoord 384 0 66) (mkActRow 3 384 1 219)
    (mkCoord 384 2 120) (mkActRow 3 384 0 9)
    (mkCoord 384 11 33) (mkActRow 3 384 1 105) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC7Family
    c7AF c7AFInv c7BF c7AG c7AGInv c7BG c7_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC7.HZ`. -/
theorem codeC7_HZ_girth :
    (tannerGraph codeC7.HZ).egirth = 8 ∧ (tannerGraph codeC7.HZ).girth = 8 := by
  rw [codeC7_def]
  let w := mkAff6HZCycle8 codeC7Family c7AF c7BF c7AG c7BG c7_spec
    (mkCoord 384 2 264) (mkActRow 3 384 0 0)
    (mkCoord 384 0 344) (mkActRow 3 384 1 56)
    (mkCoord 384 2 352) (mkActRow 3 384 0 88)
    (mkCoord 384 0 304) (mkActRow 3 384 2 176) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC7Family
    c7AF c7AFInv c7BF c7AG c7AGInv c7BG c7_spec (by decide) (by decide)
    true (by decide) w hw

/-! ### Code `C_8` (`P = 576`, `n = 6912`): exact ranks and Tanner girth `8` -/

private def c8AF : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 325 | 3 => 1 | 4 => 397 | _ => 433
private def c8AFInv : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 397 | 3 => 1 | 4 => 325 | _ => 145
private def c8BF : Fin 6 → ℕ | 0 => 90 | 1 => 408 | 2 => 441 | 3 => 168 | 4 => 195 | _ => 540
private def c8AG : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 97 | 3 => 409 | 4 => 97 | _ => 385
private def c8AGInv : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 481 | 3 => 169 | 4 => 481 | _ => 193
private def c8BG : Fin 6 → ℕ | 0 => 48 | 1 => 392 | 2 => 72 | 3 => 134 | 4 => 328 | _ => 272

private lemma c8_spec : ∀ u : Fin 6,
    (codeC8Family.aF (u.val : ZMod 6) : ZMod 576).val = c8AF u ∧
    (codeC8Family.bF (u.val : ZMod 6)).val = c8BF u ∧
    (codeC8Family.aG (u.val : ZMod 6) : ZMod 576).val = c8AG u ∧
    (codeC8Family.bG (u.val : ZMod 6)).val = c8BG u := fun u ↦ by
  have h := codeC8Family_params u
  fin_cases u <;> exact h

private def c8XCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 54, 55, 63, 64]

private def c8XInvRows : List ℕ :=
   [0x1dc52ce, 0x1328dc0, 0x40001, 0x1d452cc, 0x1228dc4, 0x8040, 0x1dd524e, 0x1308cc0, 0x8906c2,
    0x1990242, 0x1001, 0x8926c0, 0x1994246, 0x240, 0x890242, 0x1990b42, 0x8240, 0x154508c,
    0xa98682, 0x1, 0x155540e, 0xab8f86, 0x41008, 0x15d741c, 0xbbcfa2]

private def c8ZCols : List ℕ :=
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25]

private def c8ZInvRows : List ℕ :=
   [0x109502c, 0xd0c531, 0x175dd88, 0x130a717, 0x80004, 0x12ec5ce, 0xf0ef34, 0x135dda8, 0x1f8ff00,
    0x1e59dd9, 0x1dd959d, 0x1e59999, 0x10572ad, 0xc5328c, 0x10552ac, 0x1f9ff08, 0x70af24,
    0xf0ef24, 0x1355da8, 0xd73ace, 0xd4c531, 0x10d52ac, 0x1e59d99, 0x1f59599, 0xcd2288]

/-- Exact binary rank `\mathrm{rank}(H_X) = 1726` for `C_8`. -/
theorem codeC8_HX_rank : codeC8.HX.rank = 1726 := by
  rw [codeC8_def]
  have hbase := hasConstBlockKer_of_baseInv codeC8Family (m := 64) (Q := 9) rfl
    c8AF c8AFInv c8BF c8AG c8AGInv c8BG c8_spec (by decide) (by decide) false
    c8XCols c8XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC8Family (Q₀ := 9) (s := 6) rfl
    c8AF c8AFInv c8BF c8AG c8AGInv c8BG c8_spec (by decide) (by decide) false
    [2052, 2049] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC8Family c8AF c8AFInv c8BF c8AG c8AGInv c8BG
    c8_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 1726` for `C_8`. -/
theorem codeC8_HZ_rank : codeC8.HZ.rank = 1726 := by
  rw [codeC8_def]
  have hbase := hasConstBlockKer_of_baseInv codeC8Family (m := 64) (Q := 9) rfl
    c8AF c8AFInv c8BF c8AG c8AGInv c8BG c8_spec (by decide) (by decide) true
    c8ZCols c8ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC8Family (Q₀ := 9) (s := 6) rfl
    c8AF c8AFInv c8BF c8AG c8AGInv c8BG c8_spec (by decide) (by decide) true
    [2049, 2112] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC8Family c8AF c8AFInv c8BF c8AG c8AGInv c8BG
    c8_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 3460` for `C_8`. -/
theorem codeC8_logical_dim :
    Module.finrank (ZMod 2)
      (codeC8.codeX ⧸ codeC8.codeZ.euclideanDual.comap codeC8.codeX.subtype) = 3460 := by
  rw [codeC8_def]
  exact css_finrank_logical_quotient_eq (codeC8Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC8_def ▸ codeC8_orthog)
    (codeC8_def ▸ codeC8_HX_rank) (codeC8_def ▸ codeC8_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC8.HX`. -/
theorem codeC8_HX_girth :
    (tannerGraph codeC8.HX).egirth = 8 ∧ (tannerGraph codeC8.HX).girth = 8 := by
  rw [codeC8_def]
  let w := mkAff6HXCycle8 codeC8Family c8AF c8BF c8AG c8BG c8_spec
    (mkCoord 576 7 392) (mkActRow 3 576 0 0)
    (mkCoord 576 0 90) (mkActRow 3 576 1 414)
    (mkCoord 576 1 504) (mkActRow 3 576 0 96)
    (mkCoord 576 8 168) (mkActRow 3 576 2 120) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC8Family
    c8AF c8AFInv c8BF c8AG c8AGInv c8BG c8_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC8.HZ`. -/
theorem codeC8_HZ_girth :
    (tannerGraph codeC8.HZ).egirth = 8 ∧ (tannerGraph codeC8.HZ).girth = 8 := by
  rw [codeC8_def]
  let w := mkAff6HZCycle8 codeC8Family c8AF c8BF c8AG c8BG c8_spec
    (mkCoord 576 2 56) (mkActRow 3 576 0 0)
    (mkCoord 576 0 528) (mkActRow 3 576 1 344)
    (mkCoord 576 3 208) (mkActRow 3 576 2 288)
    (mkCoord 576 1 472) (mkActRow 3 576 1 520) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC8Family
    c8AF c8AFInv c8BF c8AG c8AGInv c8BG c8_spec (by decide) (by decide)
    true (by decide) w hw

end Papers.arxiv_2604_15307

end
