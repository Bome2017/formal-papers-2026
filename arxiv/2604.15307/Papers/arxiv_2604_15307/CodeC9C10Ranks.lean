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

public import Papers.arxiv_2604_15307.CodeC9C10
public import Papers.arxiv_2604_15307.DoublingTower

/-!
# Exact Ranks, Logical Dimensions, and Tanner Girth `8` for `C_9` and `C_{10}`

Machine-checked binary parity-check ranks `\mathrm{rank}(H_X) = \mathrm{rank}(H_Z) = 2302`,
logical qubit dimensions `k = 4612`, Tanner-graph girth-`8` certifications (`egirth = 8` and
`girth = 8`), `C_{10}` Euclidean-dual stabilizer inclusions, and `C_{10}` latent mixed-product
nonvanishing `\Psi_3 \ne 0` for Kenta Kasai, *Heuristic Search for Minimum-Distance Upper-Bound
Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`), proved under standard Lean axioms.

## Main declarations

* `C_9` (`P = 768, n = 9216`): `codeC9_HX_rank`, `codeC9_HZ_rank`, `codeC9_logical_dim`,
  `codeC9_HX_girth`, `codeC9_HZ_girth`.
* `C_{10}` (`P = 768, n = 9216`): `codeC10_codeX_euclideanDual_le_codeZ`,
  `codeC10_codeZ_euclideanDual_le_codeX`, `codeC10_psi_three_ne_zero`, `codeC10_HX_rank`,
  `codeC10_HZ_rank`, `codeC10_logical_dim`, `codeC10_HX_girth`, `codeC10_HZ_girth`.

## Source correspondence

* Section 1 & Section 3 (`ub_en.tex` lines 158--163, 368--391), Section 7 Example 7.1 (`ub_en.tex`
  line 1421: `\mathrm{rank}(H_X) = 2302`), and Tables 1--2 (`\label{tab:p768-apm-en}`,
  `ub_en.tex` lines 1363--1372, 1736--1740): exact
  `[[9216, 4612]]` code parameters and Tanner girth-`8` verification for `C_9` and `C_{10}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Code `C_{9}` (`P = 768`, `n = 9216`): exact ranks and Tanner girth `8` -/

private def c9AF : Fin 6 → ℕ | 0 => 763 | 1 => 679 | 2 => 397 | 3 => 61 | 4 => 697 | _ => 373
private def c9AFInv : Fin 6 → ℕ | 0 => 307 | 1 => 535 | 2 => 325 | 3 => 277 | 4 => 649 | _ => 733
private def c9BF : Fin 6 → ℕ | 0 => 435 | 1 => 69 | 2 => 330 | 3 => 18 | 4 => 612 | _ => 246
private def c9AG : Fin 6 → ℕ | 0 => 289 | 1 => 257 | 2 => 625 | 3 => 41 | 4 => 193 | _ => 449
private def c9AGInv : Fin 6 → ℕ | 0 => 481 | 1 => 257 | 2 => 145 | 3 => 281 | 4 => 577 | _ => 65
private def c9BG : Fin 6 → ℕ | 0 => 496 | 1 => 640 | 2 => 200 | 3 => 524 | 4 => 672 | _ => 672

private lemma c9_spec : ∀ u : Fin 6,
    (codeC9Family.aF (u.val : ZMod 6) : ZMod 768).val = c9AF u ∧
    (codeC9Family.bF (u.val : ZMod 6)).val = c9BF u ∧
    (codeC9Family.aG (u.val : ZMod 6) : ZMod 768).val = c9AG u ∧
    (codeC9Family.bG (u.val : ZMod 6)).val = c9BG u := fun u ↦ by
  have h := codeC9Family_params u
  fin_cases u <;> exact h

private def c9XCols : List ℕ :=
   [0, 1, 2, 18, 19, 21, 22]

private def c9XInvRows : List ℕ :=
   [0x6c, 0x9, 0x33, 0x4d, 0x1, 0x5d, 0x40]

private def c9ZCols : List ℕ :=
   [0, 1, 2, 3, 4, 18, 19]

private def c9ZInvRows : List ℕ :=
   [0x48, 0x22, 0x1e, 0x12, 0x20, 0x16, 0x57]

/-- Exact binary rank `\mathrm{rank}(H_X) = 2302` for `C_{9}`. -/
theorem codeC9_HX_rank : codeC9.HX.rank = 2302 := by
  rw [codeC9_def]
  have hbase := hasConstBlockKer_of_baseInv codeC9Family (m := 256) (Q := 3) rfl
    c9AF c9AFInv c9BF c9AG c9AGInv c9BG c9_spec (by decide) (by decide) false
    c9XCols c9XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC9Family (Q₀ := 3) (s := 8) rfl
    c9AF c9AFInv c9BF c9AG c9AGInv c9BG c9_spec (by decide) (by decide) false
    [2049, 2050] [33, 132] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC9Family c9AF c9AFInv c9BF c9AG c9AGInv c9BG
    c9_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 2302` for `C_{9}`. -/
theorem codeC9_HZ_rank : codeC9.HZ.rank = 2302 := by
  rw [codeC9_def]
  have hbase := hasConstBlockKer_of_baseInv codeC9Family (m := 256) (Q := 3) rfl
    c9AF c9AFInv c9BF c9AG c9AGInv c9BG c9_spec (by decide) (by decide) true
    c9ZCols c9ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC9Family (Q₀ := 3) (s := 8) rfl
    c9AF c9AFInv c9BF c9AG c9AGInv c9BG c9_spec (by decide) (by decide) true
    [2049, 2112] [8404992, 14680065] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC9Family c9AF c9AFInv c9BF c9AG c9AGInv c9BG
    c9_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 4612` for `C_{9}`. -/
theorem codeC9_logical_dim :
    Module.finrank (ZMod 2)
      (codeC9.codeX ⧸ codeC9.codeZ.euclideanDual.comap codeC9.codeX.subtype) = 4612 := by
  rw [codeC9_def]
  exact css_finrank_logical_quotient_eq (codeC9Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC9_def ▸ codeC9_orthog)
    (codeC9_def ▸ codeC9_HX_rank) (codeC9_def ▸ codeC9_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC9.HX`. -/
theorem codeC9_HX_girth :
    (tannerGraph codeC9.HX).egirth = 8 ∧ (tannerGraph codeC9.HX).girth = 8 := by
  rw [codeC9_def]
  let w := mkAff6HXCycle8 codeC9Family c9AF c9BF c9AG c9BG c9_spec
    (mkCoord 768 1 69) (mkActRow 3 768 0 0)
    (mkCoord 768 0 435) (mkActRow 3 768 1 297)
    (mkCoord 768 2 516) (mkActRow 3 768 0 546)
    (mkCoord 768 9 638) (mkActRow 3 768 1 534) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC9Family
    c9AF c9AFInv c9BF c9AG c9AGInv c9BG c9_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC9.HZ`. -/
theorem codeC9_HZ_girth :
    (tannerGraph codeC9.HZ).egirth = 8 ∧ (tannerGraph codeC9.HZ).girth = 8 := by
  rw [codeC9_def]
  let w := mkAff6HZCycle8 codeC9Family c9AF c9BF c9AG c9BG c9_spec
    (mkCoord 768 4 184) (mkActRow 3 768 0 0)
    (mkCoord 768 0 272) (mkActRow 3 768 1 656)
    (mkCoord 768 2 496) (mkActRow 3 768 0 400)
    (mkCoord 768 3 484) (mkActRow 3 768 1 388) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC9Family
    c9AF c9AFInv c9BF c9AG c9AGInv c9BG c9_spec (by decide) (by decide)
    true (by decide) w hw

/-! ### Code `C_{10}` (`P = 768`, `n = 9216`): exact ranks and Tanner girth `8` -/

private def c10AF : Fin 6 → ℕ | 0 => 557 | 1 => 161 | 2 => 385 | 3 => 737 | 4 => 721 | _ => 49
private def c10AFInv : Fin 6 → ℕ | 0 => 677 | 1 => 353 | 2 => 385 | 3 => 545 | 4 => 49 | _ => 721
private def c10BF : Fin 6 → ℕ | 0 => 626 | 1 => 624 | 2 => 704 | 3 => 592 | 4 => 760 | _ => 264
private def c10AG : Fin 6 → ℕ | 0 => 571 | 1 => 55 | 2 => 229 | 3 => 307 | 4 => 637 | _ => 121
private def c10AGInv : Fin 6 → ℕ | 0 => 499 | 1 => 391 | 2 => 493 | 3 => 763 | 4 => 469 | _ => 457
private def c10BG : Fin 6 → ℕ | 0 => 639 | 1 => 681 | 2 => 294 | 3 => 579 | 4 => 234 | _ => 660

private lemma c10_spec : ∀ u : Fin 6,
    (codeC10Family.aF (u.val : ZMod 6) : ZMod 768).val = c10AF u ∧
    (codeC10Family.bF (u.val : ZMod 6)).val = c10BF u ∧
    (codeC10Family.aG (u.val : ZMod 6) : ZMod 768).val = c10AG u ∧
    (codeC10Family.bG (u.val : ZMod 6)).val = c10BG u := fun u ↦ by
  have h := codeC10Family_params u
  fin_cases u <;> exact h

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_{10}`. -/
theorem codeC10_codeX_euclideanDual_le_codeZ :
    codeC10.codeX.euclideanDual ≤ codeC10.codeZ :=
  codeC10.codeX_euclideanDual_le_codeZ_iff.mpr codeC10_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_{10}`. -/
theorem codeC10_codeZ_euclideanDual_le_codeX :
    codeC10.codeZ.euclideanDual ≤ codeC10.codeX :=
  codeC10.codeZ_euclideanDual_le_codeX_iff.mpr codeC10_orthog

/-- The latent mixed product `\Psi_3` of `C_{10}` is nonzero (witnessed at `(0, 569)`). -/
theorem codeC10_psi_three_ne_zero : codeC10Family.toAPMFamily.psi 3 ≠ 0 := by
  have hq1 : codeC10Family.quotient 1 768 (one_mul 768).symm = codeC10Family := by
    ext u <;> simp only [AffineAPMFamily.quotient_aF, AffineAPMFamily.quotient_bF,
      AffineAPMFamily.quotient_aG, AffineAPMFamily.quotient_bG,
      zmod_cast_eq_natCast (m := 1) (Q := 768) (one_mul 768).symm, ZMod.natCast_zmod_val]
  have hev : ∀ (isF : Bool) (u : ZMod 6) (x : Fin 768),
      (evalAff codeC10Family isF u x).val =
        let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
        if isF then (c10AF uf * x.val + c10BF uf) % 768
        else (c10AG uf * x.val + c10BG uf) % 768 := fun isF u x ↦ by
    have h := evalAff_quot_val codeC10Family (one_mul 768).symm
      c10AF c10BF c10AG c10BG c10_spec isF u x
    rwa [hq1] at h
  intro hz
  have hxy := congrFun (congrFun hz 0) 569
  rw [affinePsi_apply, Matrix.zero_apply] at hxy
  have h0 : ∀ u : ZMod 6,
      ((if evalAff codeC10Family false (3 - u) (evalAff codeC10Family true u 0) = 569
          then (1 : ZMod 2) else 0) +
        (if evalAff codeC10Family true u (evalAff codeC10Family false (3 - u) 0) = 569
          then 1 else 0)) =
      let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
      let rmf : Fin 6 := ⟨(3 - u).val, ZMod.val_lt (3 - u)⟩
      ((if (c10AG rmf * ((c10AF uf * 0 + c10BF uf) % 768) + c10BG rmf) % 768 = 569
          then (1 : ZMod 2) else 0) +
        (if (c10AF uf * ((c10AG rmf * 0 + c10BG rmf) % 768) + c10BF uf) % 768 = 569
          then 1 else 0)) := fun u ↦ by
    congr 1
    · refine if_congr ?_ rfl rfl
      rw [Fin.ext_iff, hev, hev]
      rfl
    · refine if_congr ?_ rfl rfl
      rw [Fin.ext_iff, hev, hev]
      rfl
  simp_rw [h0] at hxy
  revert hxy
  decide

private def c10XCols : List ℕ :=
   [0, 1, 2, 3, 4, 7, 10]

private def c10XInvRows : List ℕ :=
   [0x3a, 0x24, 0x55, 0x65, 0x6d, 0x61, 0x25]

private def c10ZCols : List ℕ :=
   [0, 1, 2, 18, 19, 22, 24]

private def c10ZInvRows : List ℕ :=
   [0x1d, 0x55, 0x60, 0xc, 0x1, 0x7f, 0x5d]

/-- Exact binary rank `\mathrm{rank}(H_X) = 2302` for `C_{10}`. -/
theorem codeC10_HX_rank : codeC10.HX.rank = 2302 := by
  rw [codeC10_def]
  have hbase := hasConstBlockKer_of_baseInv codeC10Family (m := 256) (Q := 3) rfl
    c10AF c10AFInv c10BF c10AG c10AGInv c10BG c10_spec (by decide) (by decide) false
    c10XCols c10XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC10Family (Q₀ := 3) (s := 8) rfl
    c10AF c10AFInv c10BF c10AG c10AGInv c10BG c10_spec (by decide) (by decide) false
    [2112, 2049] [6422529, 6422532] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC10Family c10AF c10AFInv c10BF c10AG c10AGInv c10BG
    c10_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 2302` for `C_{10}`. -/
theorem codeC10_HZ_rank : codeC10.HZ.rank = 2302 := by
  rw [codeC10_def]
  have hbase := hasConstBlockKer_of_baseInv codeC10Family (m := 256) (Q := 3) rfl
    c10AF c10AFInv c10BF c10AG c10AGInv c10BG c10_spec (by decide) (by decide) true
    c10ZCols c10ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC10Family (Q₀ := 3) (s := 8) rfl
    c10AF c10AFInv c10BF c10AG c10AGInv c10BG c10_spec (by decide) (by decide) true
    [2050, 2049] [132, 4210688] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC10Family c10AF c10AFInv c10BF c10AG c10AGInv c10BG
    c10_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 4612` for `C_{10}`. -/
theorem codeC10_logical_dim :
    Module.finrank (ZMod 2)
      (codeC10.codeX ⧸ codeC10.codeZ.euclideanDual.comap codeC10.codeX.subtype) = 4612 := by
  rw [codeC10_def]
  exact css_finrank_logical_quotient_eq (codeC10Family.toAPMFamily.toCSSDecomposition 3
    (by decide)) (codeC10_def ▸ codeC10_orthog)
    (codeC10_def ▸ codeC10_HX_rank) (codeC10_def ▸ codeC10_HZ_rank)

/-- Tanner graph extended girth and girth equal `8` for `codeC10.HX`. -/
theorem codeC10_HX_girth :
    (tannerGraph codeC10.HX).egirth = 8 ∧ (tannerGraph codeC10.HX).girth = 8 := by
  rw [codeC10_def]
  let w := mkAff6HXCycle8 codeC10Family c10AF c10BF c10AG c10BG c10_spec
    (mkCoord 768 11 660) (mkActRow 3 768 0 0)
    (mkCoord 768 0 626) (mkActRow 3 768 1 650)
    (mkCoord 768 1 180) (mkActRow 3 768 0 708)
    (mkCoord 768 7 453) (mkActRow 3 768 1 114) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC10Family
    c10AF c10AFInv c10BF c10AG c10AGInv c10BG c10_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC10.HZ`. -/
theorem codeC10_HZ_girth :
    (tannerGraph codeC10.HZ).egirth = 8 ∧ (tannerGraph codeC10.HZ).girth = 8 := by
  rw [codeC10_def]
  let w := mkAff6HZCycle8 codeC10Family c10AF c10BF c10AG c10BG c10_spec
    (mkCoord 768 5 225) (mkActRow 3 768 0 0)
    (mkCoord 768 0 627) (mkActRow 3 768 1 606)
    (mkCoord 768 3 132) (mkActRow 3 768 0 399)
    (mkCoord 768 0 48) (mkActRow 3 768 2 534) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC10Family
    c10AF c10AFInv c10BF c10AG c10AGInv c10BG c10_spec (by decide) (by decide)
    true (by decide) w hw

end Papers.arxiv_2604_15307

end
