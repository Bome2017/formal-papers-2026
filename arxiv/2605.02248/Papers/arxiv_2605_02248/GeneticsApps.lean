module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.BooleanCubeMoments

import Mathlib.Tactic.FinCases

/-!
# Genetics Application: *Entacmaea quadricolor* Gene Network on $\mathbb{Z}_2^{13}$

Formalizes Section 5.2 (`\label{Sec:Genetics_DFT_example}`, lines 804–891) of Matthew A. Herman
and Stephen Doro, *Statistics of a multi-factor function from its Fourier transform*
(`arXiv:2605.02248`), under standard Lean axioms:

1. **Right-to-left encoding and Table 4 (`Tab:Entacmaea_top-10_interactions`)**:
   `BooleanCube 13` ($|\mathbb{Z}_2^{13}| = 8192$) under `lsbBinaryEquiv 13`, bit vectors,
   0-indexed and 1-indexed locus sets, `interactionDeg`, and Fourier coefficients of the top ten
   genetic interactions.
2. **Truncated top-10 gene network and locus-5 exclusion**: `entacmaeaTop10Spec`, its real trait
   `entacmaeaTop10Trait := inverseDFT entacmaeaTop10Spec` ($\mu = 5381 / 10000$), uniqueness of
   locus `5` in mode `280` ($\{4, 5, 9\}$), containment of the remaining 9 modes in the
   tetrahedron $\{4, 9, 11, 12\}$ (`Fig:Tetrahedron`), and exclusion of mode `280` from all
   3-mode annihilating tuples in `entacmaeaNonDCSupp`.
3. **Exact 5-term $\mu_3$ (`Eq:First5terms_mu3_geneticsExample`) and Table 5 (`Tab:mu3_terms`)**:
   exact classification of strictly ordered annihilating triples in `entacmaeaNonDCSupp`,
   symbolic 5-term $\mu_3$ theorem, exact rational evaluation ($58455556512 / 10^{12}$), and
   Table 5 rounding bounds.

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* Section 5.2 (`\label{Sec:Genetics_DFT_example}`, lines 804–891):
  - Encoding & Table 4 (`\label{Tab:Entacmaea_top-10_interactions}`, lines 805–852):
    `entacmaea_card`, `entacmaea_mode_*`, `entacmaeaTop10Spec`, `entacmaeaTop10Trait`,
    `mean_entacmaeaTop10Trait`.
  - Tetrahedron & locus-5 exclusion (`\label{Fig:Tetrahedron}`, lines 854–868):
    `entacmaea_locus5_unique`, `entacmaea_tetrahedron_subset`,
    `entacmaea_mode_280_notMem_annih_three`.
  - Five-term $\mu_3$ (`\label{Eq:First5terms_mu3_geneticsExample}`, lines 856–862) and
    Table 5 (`\label{Tab:mu3_terms}`, lines 870–891):
    `mem_annihStrictTuples_entacmaeaNonDCSupp_iff`,
    `centralMoment_three_eq_of_entacmaeaTop10Supp`, `entacmaeaTop10Trait_mu3_terms`,
    `centralMoment_three_entacmaeaTop10Trait`, `entacmaea_table5_abs_approx`,
    `entacmaea_table5_rel_approx`.

## Formalization Notes

None in this section (Table 5 reports `0.0584` and `0.7177` from unrounded dataset coefficients
with $\mu_3 = 0.0814$; the 4-decimal Table 4 values give exact sum $58455556512 / 10^{12}
\approx 0.05845556$, within $10^{-4}$ of `0.0584` and $5 \times 10^{-4}$ of `0.7177`).
-/

public section

namespace Papers.arxiv_2605_02248

open scoped BigOperators BooleanCubeOrder symmDiff

/-! ### Section 5.2: Right-to-Left Encoding and Table 4 Interactions -/

section Table4Modes

/-- Cardinality of the 13-locus genotype cube: $|\mathbb{Z}_2^{13}| = 2^{13} = 8192$. -/
theorem entacmaea_card : Fintype.card (BooleanCube 13) = 8192 := by
  rw [card_booleanCube]
  norm_num

private lemma lsbBinaryEquiv_lociEquiv_symm {n : ℕ} (S : Finset (Fin n)) :
    ((lsbBinaryEquiv n ((lociEquiv n).symm S) : Fin (2 ^ n)) : ℕ) =
      ∑ ℓ ∈ S, 2 ^ (ℓ : ℕ) := by
  rw [lsbBinaryEquiv_val]
  calc ∑ ℓ : Fin n, ZMod.val ((lociEquiv n).symm S ℓ) * 2 ^ (ℓ : ℕ)
      = ∑ ℓ : Fin n, if ℓ ∈ S then 2 ^ (ℓ : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [lociEquiv_symm_apply]
          split_ifs <;> simp [ZMod.val_one]
    _ = ∑ ℓ ∈ S, 2 ^ (ℓ : ℕ) := by rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma mixedRadixEquiv_lociEquiv_symm {n : ℕ} (S : Finset (Fin n)) :
    ((mixedRadixEquiv (fun _ : Fin n ↦ 2) ((lociEquiv n).symm S) :
        Fin (∏ _ : Fin n, 2)) : ℕ) =
      ∑ ℓ ∈ S, 2 ^ (n - 1 - (ℓ : ℕ)) := by
  rw [mixedRadixEquiv_const_val]
  calc ∑ ℓ : Fin n, ZMod.val ((lociEquiv n).symm S ℓ) * 2 ^ (n - 1 - (ℓ : ℕ))
      = ∑ ℓ : Fin n, if ℓ ∈ S then 2 ^ (n - 1 - (ℓ : ℕ)) else 0 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [lociEquiv_symm_apply]
          split_ifs <;> simp [ZMod.val_one]
    _ = ∑ ℓ ∈ S, 2 ^ (n - 1 - (ℓ : ℕ)) := by rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma lsb_symm_eq_loci_symm_of_sum {k : Fin (2 ^ 13)} {S : Finset (Fin 13)}
    (h : ∑ ℓ ∈ S, 2 ^ (ℓ : ℕ) = (k : ℕ)) :
    (lsbBinaryEquiv 13).symm k = (lociEquiv 13).symm S := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by rw [lsbBinaryEquiv_lociEquiv_symm, h])

private lemma vec_eq_loci_symm (v : BooleanCube 13) (S : Finset (Fin 13))
    (h : ∀ ℓ : Fin 13, v ℓ = if ℓ ∈ S then 1 else 0) :
    v = (lociEquiv 13).symm S := by
  ext ℓ; rw [h ℓ, lociEquiv_symm_apply]

private lemma entacmaea_mode_cert {k : Fin (2 ^ 13)} {v : BooleanCube 13}
    {S : Finset (Fin 13)} {T : Finset ℕ} {d : ℕ}
    (hsum : ∑ ℓ ∈ S, 2 ^ (ℓ : ℕ) = (k : ℕ))
    (hv : ∀ ℓ : Fin 13, v ℓ = if ℓ ∈ S then 1 else 0)
    (hT : S.image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = T)
    (hd : S.card = d) :
    let j := (lsbBinaryEquiv 13).symm k
    j = v ∧ lociEquiv 13 j = S ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = T ∧
      interactionDeg j = d := by
  have hl : (lsbBinaryEquiv 13).symm k = (lociEquiv 13).symm S :=
    lsb_symm_eq_loci_symm_of_sum hsum
  have hv' : v = (lociEquiv 13).symm S := vec_eq_loci_symm v S hv
  have h0 : lociEquiv 13 ((lsbBinaryEquiv 13).symm k) = S := by
    rw [hl, (lociEquiv 13).apply_symm_apply]
  refine ⟨hl.trans hv'.symm, h0, ?_, ?_⟩
  · rw [h0, hT]
  · rw [interactionDeg_def, h0, hd]

/-- Table 4, row 1: $j = 0$, bit vector `[0,...,0]`, 1-indexed loci $\varnothing$, degree $0$. -/
theorem entacmaea_mode_0 :
    let j := (lsbBinaryEquiv 13).symm 0
    j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      lociEquiv 13 j = ∅ ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = ∅ ∧
      interactionDeg j = 0 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 2: $j = 264$, 0-indexed `{3, 8}`, 1-indexed `{4, 9}`, degree $2$. -/
theorem entacmaea_mode_264 :
    let j := (lsbBinaryEquiv 13).symm 264
    j = ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0] ∧
      lociEquiv 13 j = {3, 8} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {4, 9} ∧
      interactionDeg j = 2 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 3: $j = 1280$, 0-indexed `{8, 10}`, 1-indexed `{9, 11}`, degree $2$. -/
theorem entacmaea_mode_1280 :
    let j := (lsbBinaryEquiv 13).symm 1280
    j = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0] ∧
      lociEquiv 13 j = {8, 10} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {9, 11} ∧
      interactionDeg j = 2 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 4: $j = 1032$, 0-indexed `{3, 10}`, 1-indexed `{4, 11}`, degree $2$. -/
theorem entacmaea_mode_1032 :
    let j := (lsbBinaryEquiv 13).symm 1032
    j = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0] ∧
      lociEquiv 13 j = {3, 10} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {4, 11} ∧
      interactionDeg j = 2 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 5: $j = 8$, 0-indexed `{3}`, 1-indexed `{4}`, degree $1$. -/
theorem entacmaea_mode_8 :
    let j := (lsbBinaryEquiv 13).symm 8
    j = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      lociEquiv 13 j = {3} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {4} ∧
      interactionDeg j = 1 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 6: $j = 256$, 0-indexed `{8}`, 1-indexed `{9}`, degree $1$. -/
theorem entacmaea_mode_256 :
    let j := (lsbBinaryEquiv 13).symm 256
    j = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] ∧
      lociEquiv 13 j = {8} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {9} ∧
      interactionDeg j = 1 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 7: $j = 2048$, 0-indexed `{11}`, 1-indexed `{12}`, degree $1$. -/
theorem entacmaea_mode_2048 :
    let j := (lsbBinaryEquiv 13).symm 2048
    j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] ∧
      lociEquiv 13 j = {11} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {12} ∧
      interactionDeg j = 1 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 8: $j = 280$, 0-indexed `{3, 4, 8}`, 1-indexed `{4, 5, 9}`, degree $3$. -/
theorem entacmaea_mode_280 :
    let j := (lsbBinaryEquiv 13).symm 280
    j = ![0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0] ∧
      lociEquiv 13 j = {3, 4, 8} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {4, 5, 9} ∧
      interactionDeg j = 3 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 9: $j = 2312$, 0-indexed `{3, 8, 11}`, 1-indexed `{4, 9, 12}`, degree $3$. -/
theorem entacmaea_mode_2312 :
    let j := (lsbBinaryEquiv 13).symm 2312
    j = ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0] ∧
      lociEquiv 13 j = {3, 8, 11} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {4, 9, 12} ∧
      interactionDeg j = 3 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

/-- Table 4, row 10: $j = 3328$, 0-indexed `{8, 10, 11}`, 1-indexed `{9, 11, 12}`, degree $3$. -/
theorem entacmaea_mode_3328 :
    let j := (lsbBinaryEquiv 13).symm 3328
    j = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0] ∧
      lociEquiv 13 j = {8, 10, 11} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) = {9, 11, 12} ∧
      interactionDeg j = 3 :=
  entacmaea_mode_cert (by decide) (by decide) (by decide) (by decide)

end Table4Modes

/-! ### Truncated Top-10 Gene Network and Trait -/

section Top10Network

/-- Decimal little-endian codes of the 10 Table 4 modes. -/
def entacmaeaTop10Codes : Finset (Fin (2 ^ 13)) :=
  {0, 264, 1280, 1032, 8, 256, 2048, 280, 2312, 3328}

theorem entacmaeaTop10Codes_def :
    entacmaeaTop10Codes = {0, 264, 1280, 1032, 8, 256, 2048, 280, 2312, 3328} := by rfl

/-- Decimal little-endian codes of the 9 non-DC Table 4 modes. -/
def entacmaeaNonDCCodes : Finset (Fin (2 ^ 13)) :=
  {264, 1280, 1032, 8, 256, 2048, 280, 2312, 3328}

theorem entacmaeaNonDCCodes_def :
    entacmaeaNonDCCodes = {264, 1280, 1032, 8, 256, 2048, 280, 2312, 3328} := by rfl

/-- Decimal little-endian codes of the 8 non-DC Table 4 modes on $\{4, 9, 11, 12\}$. -/
def entacmaeaTetCodes : Finset (Fin (2 ^ 13)) :=
  {2048, 256, 1280, 3328, 8, 1032, 264, 2312}

theorem entacmaeaTetCodes_def :
    entacmaeaTetCodes = {2048, 256, 1280, 3328, 8, 1032, 264, 2312} := by rfl

/-- The 10-element frequency support in `BooleanCube 13` of Table 4. -/
def entacmaeaTop10Supp : Finset (BooleanCube 13) :=
  entacmaeaTop10Codes.map (lsbBinaryEquiv 13).symm.toEmbedding

theorem entacmaeaTop10Supp_def :
    entacmaeaTop10Supp = entacmaeaTop10Codes.map (lsbBinaryEquiv 13).symm.toEmbedding := by rfl

/-- The 9-element non-DC frequency support in `BooleanCube 13` of Table 4. -/
def entacmaeaNonDCSupp : Finset (BooleanCube 13) :=
  entacmaeaNonDCCodes.map (lsbBinaryEquiv 13).symm.toEmbedding

theorem entacmaeaNonDCSupp_def :
    entacmaeaNonDCSupp = entacmaeaNonDCCodes.map (lsbBinaryEquiv 13).symm.toEmbedding := by rfl

/-- The 8-element non-DC tetrahedron support in `BooleanCube 13` (excluding mode `280`). -/
def entacmaeaTetSupp : Finset (BooleanCube 13) :=
  entacmaeaTetCodes.map (lsbBinaryEquiv 13).symm.toEmbedding

theorem entacmaeaTetSupp_def :
    entacmaeaTetSupp = entacmaeaTetCodes.map (lsbBinaryEquiv 13).symm.toEmbedding := by rfl

@[simp, grind =]
theorem mem_entacmaeaTop10Supp (j : BooleanCube 13) :
    j ∈ entacmaeaTop10Supp ↔ lsbBinaryEquiv 13 j ∈ entacmaeaTop10Codes := by
  rw [entacmaeaTop10Supp_def, Finset.mem_map]
  exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk,
    fun hk ↦ ⟨lsbBinaryEquiv 13 j, hk, (lsbBinaryEquiv 13).symm_apply_apply j⟩⟩

@[simp, grind =]
theorem mem_entacmaeaNonDCSupp (j : BooleanCube 13) :
    j ∈ entacmaeaNonDCSupp ↔ lsbBinaryEquiv 13 j ∈ entacmaeaNonDCCodes := by
  rw [entacmaeaNonDCSupp_def, Finset.mem_map]
  exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk,
    fun hk ↦ ⟨lsbBinaryEquiv 13 j, hk, (lsbBinaryEquiv 13).symm_apply_apply j⟩⟩

@[simp, grind =]
theorem mem_entacmaeaTetSupp (j : BooleanCube 13) :
    j ∈ entacmaeaTetSupp ↔ lsbBinaryEquiv 13 j ∈ entacmaeaTetCodes := by
  rw [entacmaeaTetSupp_def, Finset.mem_map]
  exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk,
    fun hk ↦ ⟨lsbBinaryEquiv 13 j, hk, (lsbBinaryEquiv 13).symm_apply_apply j⟩⟩

theorem card_entacmaeaTop10Supp : entacmaeaTop10Supp.card = 10 := by
  rw [entacmaeaTop10Supp_def, Finset.card_map, entacmaeaTop10Codes_def]; decide

theorem card_entacmaeaNonDCSupp : entacmaeaNonDCSupp.card = 9 := by
  rw [entacmaeaNonDCSupp_def, Finset.card_map, entacmaeaNonDCCodes_def]; decide

theorem card_entacmaeaTetSupp : entacmaeaTetSupp.card = 8 := by
  rw [entacmaeaTetSupp_def, Finset.card_map, entacmaeaTetCodes_def]; decide

theorem zero_notMem_entacmaeaNonDCSupp : (0 : BooleanCube 13) ∉ entacmaeaNonDCSupp := by
  rw [mem_entacmaeaNonDCSupp, lsbBinaryEquiv_zero, entacmaeaNonDCCodes_def]; decide

/-- Exact Table 4 truncated gene-network spectrum $\hat{\boldsymbol{f}} : \mathbb{Z}_2^{13} \to
\mathbb{C}$ indexed via `lsbBinaryEquiv 13`. -/
noncomputable def entacmaeaTop10Spec (j : BooleanCube 13) : ℂ :=
  let k : ℕ := ((lsbBinaryEquiv 13 j : Fin (2 ^ 13)) : ℕ)
  if k = 0 then 5381 / 10000
  else if k = 264 then 2396 / 10000
  else if k = 1280 then 1778 / 10000
  else if k = 1032 then 1565 / 10000
  else if k = 8 then 1019 / 10000
  else if k = 256 then 934 / 10000
  else if k = 2048 then 401 / 10000
  else if k = 280 then 380 / 10000
  else if k = 2312 then 360 / 10000
  else if k = 3328 then 352 / 10000
  else 0

theorem entacmaeaTop10Spec_def :
    entacmaeaTop10Spec = fun j : BooleanCube 13 ↦
      let k : ℕ := ((lsbBinaryEquiv 13 j : Fin (2 ^ 13)) : ℕ)
      if k = 0 then 5381 / 10000
      else if k = 264 then 2396 / 10000
      else if k = 1280 then 1778 / 10000
      else if k = 1032 then 1565 / 10000
      else if k = 8 then 1019 / 10000
      else if k = 256 then 934 / 10000
      else if k = 2048 then 401 / 10000
      else if k = 280 then 380 / 10000
      else if k = 2312 then 360 / 10000
      else if k = 3328 then 352 / 10000
      else 0 := by rfl

private lemma entacmaeaTop10Spec_eval (k : Fin (2 ^ 13)) :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm k) =
      let m : ℕ := (k : ℕ)
      if m = 0 then 5381 / 10000
      else if m = 264 then 2396 / 10000
      else if m = 1280 then 1778 / 10000
      else if m = 1032 then 1565 / 10000
      else if m = 8 then 1019 / 10000
      else if m = 256 then 934 / 10000
      else if m = 2048 then 401 / 10000
      else if m = 280 then 380 / 10000
      else if m = 2312 then 360 / 10000
      else if m = 3328 then 352 / 10000
      else 0 := by
  rw [entacmaeaTop10Spec_def]; simp

@[simp] theorem entacmaeaTop10Spec_0 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 0) = 5381 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_264 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 264) = 2396 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_1280 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 1280) = 1778 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_1032 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 1032) = 1565 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_8 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 8) = 1019 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_256 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 256) = 934 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_2048 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 2048) = 401 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_280 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 280) = 380 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_2312 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 2312) = 360 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num
@[simp] theorem entacmaeaTop10Spec_3328 :
    entacmaeaTop10Spec ((lsbBinaryEquiv 13).symm 3328) = 352 / 10000 := by
  rw [entacmaeaTop10Spec_eval]; norm_num

theorem entacmaeaTop10Spec_eq_zero_of_notMem {j : BooleanCube 13}
    (hj : j ∉ entacmaeaTop10Supp) : entacmaeaTop10Spec j = 0 := by
  rw [mem_entacmaeaTop10Supp, entacmaeaTop10Codes_def] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [entacmaeaTop10Spec_def]
  dsimp only
  have hk : ∀ m : Fin (2 ^ 13),
      ((lsbBinaryEquiv 13 j : Fin (2 ^ 13)) : ℕ) = (m : ℕ) →
      lsbBinaryEquiv 13 j = m := fun _ hm ↦ Fin.ext hm
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact absurd (hk 0 h0) hj.1
  · exact absurd (hk 264 h1) hj.2.1
  · exact absurd (hk 1280 h2) hj.2.2.1
  · exact absurd (hk 1032 h3) hj.2.2.2.1
  · exact absurd (hk 8 h4) hj.2.2.2.2.1
  · exact absurd (hk 256 h5) hj.2.2.2.2.2.1
  · exact absurd (hk 2048 h6) hj.2.2.2.2.2.2.1
  · exact absurd (hk 280 h7) hj.2.2.2.2.2.2.2.1
  · exact absurd (hk 2312 h8) hj.2.2.2.2.2.2.2.2.1
  · exact absurd (hk 3328 h9) hj.2.2.2.2.2.2.2.2.2
  · rfl

/-- The truncated top-10 *Entacmaea quadricolor* brightness trait synthesized via `inverseDFT`. -/
noncomputable def entacmaeaTop10Trait : BooleanCube 13 → ℂ :=
  inverseDFT entacmaeaTop10Spec

theorem entacmaeaTop10Trait_def : entacmaeaTop10Trait = inverseDFT entacmaeaTop10Spec := by rfl

theorem forwardDFT_entacmaeaTop10Trait :
    forwardDFT entacmaeaTop10Trait = entacmaeaTop10Spec :=
  forwardDFT_inverseDFT entacmaeaTop10Spec

theorem isFourierPair_entacmaeaTop10 :
    IsFourierPair entacmaeaTop10Trait entacmaeaTop10Spec :=
  (isFourierPair_iff entacmaeaTop10Trait entacmaeaTop10Spec).mpr
    forwardDFT_entacmaeaTop10Trait.symm

theorem forwardDFT_entacmaeaTop10Trait_notMem {j : BooleanCube 13}
    (hj : j ∉ entacmaeaTop10Supp) : forwardDFT entacmaeaTop10Trait j = 0 := by
  rw [forwardDFT_entacmaeaTop10Trait]
  exact entacmaeaTop10Spec_eq_zero_of_notMem hj

theorem star_entacmaeaTop10Spec : star entacmaeaTop10Spec = entacmaeaTop10Spec := by
  ext j
  rw [Pi.star_apply, RCLike.star_def, entacmaeaTop10Spec_def]
  dsimp only
  split_ifs <;> simp only [map_div₀, map_ofNat, map_zero]

/-- `entacmaeaTop10Trait` is real-valued ($\overline{\boldsymbol{f}} = \boldsymbol{f}$). -/
theorem star_entacmaeaTop10Trait : star entacmaeaTop10Trait = entacmaeaTop10Trait := by
  have hf : forwardDFT (star entacmaeaTop10Trait) = forwardDFT entacmaeaTop10Trait := by
    rw [forwardDFT_star, forwardDFT_entacmaeaTop10Trait, negOrder_eq_self,
      star_entacmaeaTop10Spec]
  calc star entacmaeaTop10Trait
      = inverseDFT (forwardDFT (star entacmaeaTop10Trait)) := (inverseDFT_forwardDFT _).symm
    _ = inverseDFT (forwardDFT entacmaeaTop10Trait) := by rw [hf]
    _ = entacmaeaTop10Trait := inverseDFT_forwardDFT _

theorem entacmaeaTop10Trait_im_eq_zero (i : BooleanCube 13) :
    (entacmaeaTop10Trait i).im = 0 := by
  have h := congr_fun star_entacmaeaTop10Trait i
  rwa [Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h

/-- Mean of `entacmaeaTop10Trait`: $\mu = \hat{f}_0 = 0.5381 = 5381 / 10000$. -/
theorem mean_entacmaeaTop10Trait : mean entacmaeaTop10Trait = 5381 / 10000 := by
  rw [← forwardDFT_zero_eq_mean, forwardDFT_entacmaeaTop10Trait]
  have h0 : (0 : BooleanCube 13) = (lsbBinaryEquiv 13).symm 0 := by
    rw [← lsbBinaryEquiv_zero 13, (lsbBinaryEquiv 13).symm_apply_apply]
  rw [h0, entacmaeaTop10Spec_0]

end Top10Network

/-! ### Locus-5 Exclusion and Tetrahedron $\{4, 9, 11, 12\}$ -/

section Locus5AndTetrahedron

private lemma mem_entacmaeaTop10Supp_cases {j : BooleanCube 13} (hj : j ∈ entacmaeaTop10Supp) :
    j = (lsbBinaryEquiv 13).symm 0 ∨ j = (lsbBinaryEquiv 13).symm 264 ∨
      j = (lsbBinaryEquiv 13).symm 1280 ∨ j = (lsbBinaryEquiv 13).symm 1032 ∨
      j = (lsbBinaryEquiv 13).symm 8 ∨ j = (lsbBinaryEquiv 13).symm 256 ∨
      j = (lsbBinaryEquiv 13).symm 2048 ∨ j = (lsbBinaryEquiv 13).symm 280 ∨
      j = (lsbBinaryEquiv 13).symm 2312 ∨ j = (lsbBinaryEquiv 13).symm 3328 := by
  rw [mem_entacmaeaTop10Supp, entacmaeaTop10Codes_def] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h <;>
    exact (by simp [← h, (lsbBinaryEquiv 13).symm_apply_apply])

/-- Locus-5 uniqueness (line 861): among the 10 Table 4 modes, 0-indexed locus `4` (1-indexed
locus `5`) belongs to `lociEquiv 13 j` iff $j = 280$ ($\{4, 5, 9\}$). -/
theorem entacmaea_locus5_unique {j : BooleanCube 13} (hj : j ∈ entacmaeaTop10Supp) :
    ((4 : Fin 13) ∈ lociEquiv 13 j ↔ j = (lsbBinaryEquiv 13).symm 280) ∧
      (5 ∈ (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) ↔
        j = (lsbBinaryEquiv 13).symm 280) := by
  have h1 : (4 : Fin 13) ∈ lociEquiv 13 j ↔ j = (lsbBinaryEquiv 13).symm 280 := by
    rcases mem_entacmaeaTop10Supp_cases hj with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [entacmaea_mode_0.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_264.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_1280.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_1032.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_8.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_256.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_2048.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_280.2.1]; simp
    · rw [entacmaea_mode_2312.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
    · rw [entacmaea_mode_3328.2.1, (lsbBinaryEquiv 13).symm.injective.eq_iff]; decide
  refine ⟨h1, ?_⟩
  rw [← h1, Finset.mem_image]
  exact ⟨fun ⟨ℓ, hℓ, hv⟩ ↦ (Fin.ext (by omega) : ℓ = 4) ▸ hℓ, fun h4 ↦ ⟨4, h4, by norm_num⟩⟩

/-- Tetrahedron containment (`Fig:Tetrahedron`, lines 854–855): every Table 4 mode other than
$j = 280$ has locus set contained in $\{4, 9, 11, 12\}$ (0-indexed `{3, 8, 10, 11}`). -/
theorem entacmaea_tetrahedron_subset {j : BooleanCube 13} (hj : j ∈ entacmaeaTop10Supp)
    (hne : j ≠ (lsbBinaryEquiv 13).symm 280) :
    lociEquiv 13 j ⊆ {3, 8, 10, 11} ∧
      (lociEquiv 13 j).image (fun ℓ : Fin 13 ↦ (ℓ : ℕ) + 1) ⊆ {4, 9, 11, 12} := by
  rcases mem_entacmaeaTop10Supp_cases hj with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by rw [entacmaea_mode_0.2.1]; decide, by rw [entacmaea_mode_0.2.2.1]; decide⟩
  · exact ⟨by rw [entacmaea_mode_264.2.1]; decide, by rw [entacmaea_mode_264.2.2.1]; decide⟩
  · exact ⟨by rw [entacmaea_mode_1280.2.1]; decide, by rw [entacmaea_mode_1280.2.2.1]; decide⟩
  · exact ⟨by rw [entacmaea_mode_1032.2.1]; decide, by rw [entacmaea_mode_1032.2.2.1]; decide⟩
  · exact ⟨by rw [entacmaea_mode_8.2.1]; decide, by rw [entacmaea_mode_8.2.2.1]; decide⟩
  · exact ⟨by rw [entacmaea_mode_256.2.1]; decide, by rw [entacmaea_mode_256.2.2.1]; decide⟩
  · exact ⟨by rw [entacmaea_mode_2048.2.1]; decide, by rw [entacmaea_mode_2048.2.2.1]; decide⟩
  · exact absurd rfl hne
  · exact ⟨by rw [entacmaea_mode_2312.2.1]; decide, by rw [entacmaea_mode_2312.2.2.1]; decide⟩
  · exact ⟨by rw [entacmaea_mode_3328.2.1]; decide, by rw [entacmaea_mode_3328.2.2.1]; decide⟩

/-- Mode `280` ($\{4, 5, 9\}$) cannot appear in any annihilating triple inside
`entacmaeaNonDCSupp` (`L861`). -/
theorem entacmaea_mode_280_notMem_annih_three {t : Fin 3 → BooleanCube 13}
    (ht : t ∈ annihTuples 13 3) (hsupp : ∀ i, t i ∈ entacmaeaNonDCSupp) :
    ∀ i, t i ≠ (lsbBinaryEquiv 13).symm 280 := by
  have ht' := (mem_annihTuples t).mp ht
  have hnon_zero : ∀ j ∈ entacmaeaNonDCSupp, j ∈ entacmaeaTop10Supp := fun j hj ↦ by
    rw [mem_entacmaeaNonDCSupp, entacmaeaNonDCCodes_def] at hj
    rw [mem_entacmaeaTop10Supp, entacmaeaTop10Codes_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  let S := Finset.univ.filter fun q : Fin 3 ↦ t q = (lsbBinaryEquiv 13).symm 280
  have hcard_even : Even S.card := by
    have hev := (fin_sum_eq_zero_iff_even_card_loci t).mp ht'.2 4
    have hfilt : (Finset.univ.filter fun q : Fin 3 ↦ (4 : Fin 13) ∈ lociEquiv 13 (t q)) =
        S := by
      ext q; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (entacmaea_locus5_unique (hnon_zero (t q) (hsupp q))).1
    rwa [hfilt] at hev
  have hle : S.card ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
  rcases (by rcases hcard_even with ⟨k, hk⟩; omega : S.card = 0 ∨ S.card = 2) with hc0 | hc2
  · intro i hi
    have hpos : 0 < S.card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    omega
  · exfalso
    have hnot :
        (Finset.univ.filter fun q : Fin 3 ↦ ¬t q = (lsbBinaryEquiv 13).symm 280).card = 1 := by
      have hs := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3))) (p := fun q ↦ t q = (lsbBinaryEquiv 13).symm 280)
      simp only [Finset.card_univ, Fintype.card_fin] at hs
      dsimp only [S] at hc2
      omega
    rcases Finset.card_eq_one.mp hnot with ⟨q₀, hq₀⟩
    have hother : ∀ q : Fin 3, q ≠ q₀ → t q = (lsbBinaryEquiv 13).symm 280 := by
      intro q hne; by_contra hqne
      have hm : q ∈ Finset.univ.filter fun r : Fin 3 ↦ ¬t r = (lsbBinaryEquiv 13).symm 280 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqne⟩
      rw [hq₀, Finset.mem_singleton] at hm; exact hne hm
    have hsum0 : t q₀ = 0 := by
      have h3 : ∑ q : Fin 3, t q = t q₀ + ∑ q ∈ Finset.univ.erase q₀, t q :=
        (Finset.add_sum_erase Finset.univ t (Finset.mem_univ q₀)).symm
      have hc_erase : (Finset.univ.erase q₀ : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, Fintype.card_fin]
      have hsum_erase : ∑ q ∈ Finset.univ.erase q₀, t q = 0 := by
        calc ∑ q ∈ Finset.univ.erase q₀, t q
            = ∑ _q ∈ Finset.univ.erase q₀, (lsbBinaryEquiv 13).symm 280 :=
                Finset.sum_congr rfl fun q hq ↦ hother q (Finset.mem_erase.mp hq).1
          _ = (lsbBinaryEquiv 13).symm 280 + (lsbBinaryEquiv 13).symm 280 := by
                rw [Finset.sum_const, hc_erase, two_nsmul]
          _ = 0 := two_nsmul_eq_zero _
      rw [ht'.2, hsum_erase, add_zero] at h3; exact h3.symm
    exact ht'.1 q₀ hsum0

theorem entacmaea_nonDC_subset_tet_of_ne_280 {j : BooleanCube 13} (hj : j ∈ entacmaeaNonDCSupp)
    (hne : j ≠ (lsbBinaryEquiv 13).symm 280) : j ∈ entacmaeaTetSupp := by
  rw [mem_entacmaeaNonDCSupp, entacmaeaNonDCCodes_def] at hj
  rw [mem_entacmaeaTetSupp, entacmaeaTetCodes_def]
  have h280 : lsbBinaryEquiv 13 j ≠ 280 := fun heq ↦ hne (by
    rw [← heq, (lsbBinaryEquiv 13).symm_apply_apply])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto

end Locus5AndTetrahedron

/-! ### Exact 5-Term Third Central Moment (`Eq:First5terms_mu3_geneticsExample`) -/

section FiveTermMu3

private def tetCodes : Fin 8 → Fin (2 ^ 13)
  | 0 => 2048 | 1 => 256 | 2 => 1280 | 3 => 3328
  | 4 => 8    | 5 => 1032 | 6 => 264  | 7 => 2312

private def tetLoci : Fin 8 → Finset (Fin 13)
  | 0 => {11} | 1 => {8} | 2 => {8, 10} | 3 => {8, 10, 11}
  | 4 => {3}  | 5 => {3, 10} | 6 => {3, 8} | 7 => {3, 8, 11}

private def tetMixedVals : Fin 8 → ℕ
  | 0 => 2   | 1 => 16  | 2 => 20  | 3 => 22
  | 4 => 512 | 5 => 516 | 6 => 528 | 7 => 530

private def tetBits8 : Fin 8 → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
  | 0 => (0, 0, 0, 1) | 1 => (0, 1, 0, 0) | 2 => (0, 1, 1, 0) | 3 => (0, 1, 1, 1)
  | 4 => (1, 0, 0, 0) | 5 => (1, 0, 1, 0) | 6 => (1, 1, 0, 0) | 7 => (1, 1, 0, 1)

private noncomputable def tetMode (i : Fin 8) : BooleanCube 13 :=
  (lsbBinaryEquiv 13).symm (tetCodes i)

private lemma tetMode_eq_loci (i : Fin 8) :
    tetMode i = (lociEquiv 13).symm (tetLoci i) := by
  fin_cases i <;> exact lsb_symm_eq_loci_symm_of_sum (by decide)

private lemma tetMode_mixedRadix_val (i : Fin 8) :
    ((mixedRadixEquiv (fun _ : Fin 13 ↦ 2) (tetMode i) : Fin (∏ _ : Fin 13, 2)) : ℕ) =
      tetMixedVals i := by
  rw [tetMode_eq_loci, mixedRadixEquiv_lociEquiv_symm]
  fin_cases i <;> decide

private lemma tetMode_strictMono : StrictMono tetMode := by
  have hvals : StrictMono tetMixedVals := by decide
  intro a b hab
  rw [booleanCubeLinearOrder_lt_iff, Fin.lt_def, tetMode_mixedRadix_val, tetMode_mixedRadix_val]
  exact hvals hab

private lemma tetMode_proj (i : Fin 8) :
    (tetMode i 3, tetMode i 8, tetMode i 10, tetMode i 11) = tetBits8 i := by
  rw [tetMode_eq_loci]; simp only [lociEquiv_symm_apply]; fin_cases i <;> decide

private lemma tetBits8_annih_triples (a b c : Fin 8) (hab : a < b) (hbc : b < c)
    (hsum : tetBits8 a + tetBits8 b + tetBits8 c = 0) :
    (a, b, c) ∈ ({(0, 2, 3), (0, 6, 7), (1, 4, 6), (2, 5, 6), (3, 5, 7)} :
      Finset (Fin 8 × Fin 8 × Fin 8)) := by
  have hdec : ∀ x y z : Fin 8, (x < y ∧ y < z ∧ tetBits8 x + tetBits8 y + tetBits8 z = 0) →
      (x, y, z) ∈ ({(0, 2, 3), (0, 6, 7), (1, 4, 6), (2, 5, 6), (3, 5, 7)} :
        Finset (Fin 8 × Fin 8 × Fin 8)) := by decide
  exact hdec a b c ⟨hab, hbc, hsum⟩

private lemma mem_entacmaeaTetSupp_iff_exists (j : BooleanCube 13) :
    j ∈ entacmaeaTetSupp ↔ ∃ i : Fin 8, j = tetMode i := by
  constructor
  · intro hj
    rw [mem_entacmaeaTetSupp, entacmaeaTetCodes_def] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h | h | h | h | h | h
    · exact ⟨0, by rw [tetMode, tetCodes]; simp [← h]⟩
    · exact ⟨1, by rw [tetMode, tetCodes]; simp [← h]⟩
    · exact ⟨2, by rw [tetMode, tetCodes]; simp [← h]⟩
    · exact ⟨3, by rw [tetMode, tetCodes]; simp [← h]⟩
    · exact ⟨4, by rw [tetMode, tetCodes]; simp [← h]⟩
    · exact ⟨5, by rw [tetMode, tetCodes]; simp [← h]⟩
    · exact ⟨6, by rw [tetMode, tetCodes]; simp [← h]⟩
    · exact ⟨7, by rw [tetMode, tetCodes]; simp [← h]⟩
  · rintro ⟨i, rfl⟩
    rw [mem_entacmaeaTetSupp, tetMode, (lsbBinaryEquiv 13).apply_symm_apply,
      entacmaeaTetCodes_def]
    fin_cases i <;> decide

/-- Explicit `Fin 3 → BooleanCube 13` triple from three little-endian codes. -/
noncomputable def entacmaeaTriple (a b c : Fin (2 ^ 13)) : Fin 3 → BooleanCube 13 :=
  ![(lsbBinaryEquiv 13).symm a, (lsbBinaryEquiv 13).symm b, (lsbBinaryEquiv 13).symm c]

theorem entacmaeaTriple_def (a b c : Fin (2 ^ 13)) :
    entacmaeaTriple a b c =
      ![(lsbBinaryEquiv 13).symm a, (lsbBinaryEquiv 13).symm b, (lsbBinaryEquiv 13).symm c] := by
  rfl

@[simp] theorem entacmaeaTriple_zero (a b c : Fin (2 ^ 13)) :
    entacmaeaTriple a b c 0 = (lsbBinaryEquiv 13).symm a := by
  rw [entacmaeaTriple_def]; rfl

@[simp] theorem entacmaeaTriple_one (a b c : Fin (2 ^ 13)) :
    entacmaeaTriple a b c 1 = (lsbBinaryEquiv 13).symm b := by
  rw [entacmaeaTriple_def]; rfl

@[simp] theorem entacmaeaTriple_two (a b c : Fin (2 ^ 13)) :
    entacmaeaTriple a b c 2 = (lsbBinaryEquiv 13).symm c := by
  rw [entacmaeaTriple_def]; rfl

/-- The 5 strictly increasing annihilating triples (under `BooleanCubeOrder`) among the
non-DC Table 4 modes. -/
noncomputable def entacmaeaMu3Triples : Finset (Fin 3 → BooleanCube 13) :=
  {entacmaeaTriple 1280 1032 264, entacmaeaTriple 256 8 264,
    entacmaeaTriple 2048 264 2312, entacmaeaTriple 2048 1280 3328,
    entacmaeaTriple 3328 1032 2312}

theorem entacmaeaMu3Triples_def :
    entacmaeaMu3Triples =
      {entacmaeaTriple 1280 1032 264, entacmaeaTriple 256 8 264,
        entacmaeaTriple 2048 264 2312, entacmaeaTriple 2048 1280 3328,
        entacmaeaTriple 3328 1032 2312} := by rfl

private lemma entacmaeaTriple_ne_of_first_ne {a₁ b₁ c₁ a₂ b₂ c₂ : Fin (2 ^ 13)}
    (h : a₁ ≠ a₂) : entacmaeaTriple a₁ b₁ c₁ ≠ entacmaeaTriple a₂ b₂ c₂ := by
  intro heq; have h0 := congr_fun heq 0
  rw [entacmaeaTriple_zero, entacmaeaTriple_zero] at h0
  exact h ((lsbBinaryEquiv 13).symm.injective h0)

private lemma entacmaeaTriple_ne_of_second_ne {a₁ b₁ c₁ a₂ b₂ c₂ : Fin (2 ^ 13)}
    (h : b₁ ≠ b₂) : entacmaeaTriple a₁ b₁ c₁ ≠ entacmaeaTriple a₂ b₂ c₂ := by
  intro heq; have h1 := congr_fun heq 1
  rw [entacmaeaTriple_one, entacmaeaTriple_one] at h1
  exact h ((lsbBinaryEquiv 13).symm.injective h1)

private lemma triple_notMem_4 :
    entacmaeaTriple 2048 1280 3328 ∉ ({entacmaeaTriple 3328 1032 2312} : Finset _) :=
  Finset.notMem_singleton.mpr (entacmaeaTriple_ne_of_first_ne (by decide))

private lemma triple_notMem_3 :
    entacmaeaTriple 2048 264 2312 ∉
      ({entacmaeaTriple 2048 1280 3328, entacmaeaTriple 3328 1032 2312} : Finset _) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨entacmaeaTriple_ne_of_second_ne (by decide), entacmaeaTriple_ne_of_first_ne (by decide)⟩

private lemma triple_notMem_2 :
    entacmaeaTriple 256 8 264 ∉
      ({entacmaeaTriple 2048 264 2312, entacmaeaTriple 2048 1280 3328,
        entacmaeaTriple 3328 1032 2312} : Finset _) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨entacmaeaTriple_ne_of_first_ne (by decide),
    entacmaeaTriple_ne_of_first_ne (by decide), entacmaeaTriple_ne_of_first_ne (by decide)⟩

private lemma triple_notMem_1 :
    entacmaeaTriple 1280 1032 264 ∉
      ({entacmaeaTriple 256 8 264, entacmaeaTriple 2048 264 2312,
        entacmaeaTriple 2048 1280 3328, entacmaeaTriple 3328 1032 2312} : Finset _) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨entacmaeaTriple_ne_of_first_ne (by decide), entacmaeaTriple_ne_of_first_ne (by decide),
    entacmaeaTriple_ne_of_first_ne (by decide), entacmaeaTriple_ne_of_first_ne (by decide)⟩

theorem card_entacmaeaMu3Triples : entacmaeaMu3Triples.card = 5 := by
  rw [entacmaeaMu3Triples_def, Finset.card_insert_of_notMem triple_notMem_1,
    Finset.card_insert_of_notMem triple_notMem_2,
    Finset.card_insert_of_notMem triple_notMem_3,
    Finset.card_insert_of_notMem triple_notMem_4, Finset.card_singleton]

private lemma tetTriple_mem_both (a b c : Fin 8) (hab : a < b) (hbc : b < c)
    (hsym : tetLoci a ∆ tetLoci b ∆ tetLoci c = ∅) :
    ![tetMode a, tetMode b, tetMode c] ∈ annihStrictTuples 13 3 ∧
      ∀ i, ![tetMode a, tetMode b, tetMode c] i ∈ entacmaeaNonDCSupp := by
  have hne : ∀ i : Fin 8, tetMode i ≠ 0 := fun i heq ↦ by
    have h0 := congr_arg (lsbBinaryEquiv 13) heq
    rw [tetMode, (lsbBinaryEquiv 13).apply_symm_apply, lsbBinaryEquiv_zero] at h0
    fin_cases i <;> revert h0 <;> decide
  have hsum : tetMode a + tetMode b + tetMode c = 0 := by
    apply (lociEquiv 13).injective
    rw [lociEquiv_add, lociEquiv_add, lociEquiv_zero, tetMode_eq_loci, tetMode_eq_loci,
      tetMode_eq_loci, (lociEquiv 13).apply_symm_apply, (lociEquiv 13).apply_symm_apply,
      (lociEquiv 13).apply_symm_apply, hsym]
  have hsub : ∀ i : Fin 8, tetMode i ∈ entacmaeaNonDCSupp := fun i ↦ by
    rw [mem_entacmaeaNonDCSupp, tetMode, (lsbBinaryEquiv 13).apply_symm_apply,
      entacmaeaNonDCCodes_def]
    fin_cases i <;> decide
  refine ⟨(mem_annihStrictTuples_three _).mpr
    ⟨hne a, hne b, hne c, tetMode_strictMono hab, tetMode_strictMono hbc, hsum⟩, fun i ↦ ?_⟩
  fin_cases i <;> [exact hsub a; exact hsub b; exact hsub c]

/-- Verification of the set-notation symmetric-difference annihilation condition (`L860–861`)
for all five terms of `Eq:First5terms_mu3_geneticsExample`. -/
theorem entacmaea_mu3_triples_symmDiff :
    (({4, 9} : Finset ℕ) ∆ {4, 11} ∆ {9, 11} = ∅) ∧
      (({4} : Finset ℕ) ∆ {9} ∆ {4, 9} = ∅) ∧
      (({4, 9} : Finset ℕ) ∆ {12} ∆ {4, 9, 12} = ∅) ∧
      (({9, 11} : Finset ℕ) ∆ {12} ∆ {9, 11, 12} = ∅) ∧
      (({4, 11} : Finset ℕ) ∆ {4, 9, 12} ∆ {9, 11, 12} = ∅) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exact classification of all strictly ordered annihilating triples in `entacmaeaNonDCSupp`. -/
theorem mem_annihStrictTuples_entacmaeaNonDCSupp_iff (t : Fin 3 → BooleanCube 13) :
    (t ∈ annihStrictTuples 13 3 ∧ ∀ i, t i ∈ entacmaeaNonDCSupp) ↔
      t ∈ entacmaeaMu3Triples := by
  constructor
  · rintro ⟨ht, hsupp⟩
    have hta : t ∈ annihTuples 13 3 := by
      rw [mem_annihStrictTuples] at ht; rw [mem_annihTuples]; exact ⟨ht.1, ht.2.2⟩
    have hno280 := entacmaea_mode_280_notMem_annih_three hta hsupp
    have htet : ∀ i, t i ∈ entacmaeaTetSupp := fun i ↦
      entacmaea_nonDC_subset_tet_of_ne_280 (hsupp i) (hno280 i)
    obtain ⟨a, ha⟩ := (mem_entacmaeaTetSupp_iff_exists (t 0)).mp (htet 0)
    obtain ⟨b, hb⟩ := (mem_entacmaeaTetSupp_iff_exists (t 1)).mp (htet 1)
    obtain ⟨c, hc⟩ := (mem_entacmaeaTetSupp_iff_exists (t 2)).mp (htet 2)
    rw [mem_annihStrictTuples_three] at ht
    have hab : a < b := tetMode_strictMono.lt_iff_lt.mp (ha ▸ hb ▸ ht.2.2.2.1)
    have hbc : b < c := tetMode_strictMono.lt_iff_lt.mp (hb ▸ hc ▸ ht.2.2.2.2.1)
    have hsum : tetMode a + tetMode b + tetMode c = 0 := ha ▸ hb ▸ hc ▸ ht.2.2.2.2.2
    have hproj : ∀ k : Fin 13, tetMode a k + tetMode b k + tetMode c k = 0 := fun k ↦ by
      simpa using congr_fun hsum k
    have hbits : tetBits8 a + tetBits8 b + tetBits8 c = 0 := by
      rw [← tetMode_proj a, ← tetMode_proj b, ← tetMode_proj c]
      exact Prod.ext (hproj 3) (Prod.ext (hproj 8) (Prod.ext (hproj 10) (hproj 11)))
    have hcases := tetBits8_annih_triples a b c hab hbc hbits
    have ht_eq : t = ![tetMode a, tetMode b, tetMode c] := by
      ext i k; fin_cases i <;> simp [ha, hb, hc]
    rw [ht_eq, entacmaeaMu3Triples_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢
    rcases hcases with h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h <;>
      simp [tetMode, tetCodes, entacmaeaTriple_def]
  · intro ht
    rw [entacmaeaMu3Triples_def] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact tetTriple_mem_both 2 5 6 (by decide) (by decide) (by decide)
    · exact tetTriple_mem_both 1 4 6 (by decide) (by decide) (by decide)
    · exact tetTriple_mem_both 0 6 7 (by decide) (by decide) (by decide)
    · exact tetTriple_mem_both 0 2 3 (by decide) (by decide) (by decide)
    · exact tetTriple_mem_both 3 5 7 (by decide) (by decide) (by decide)

private lemma sum_entacmaeaMu3Triples (F : (Fin 3 → BooleanCube 13) → ℂ) :
    ∑ t ∈ entacmaeaMu3Triples, F t =
      F (entacmaeaTriple 1280 1032 264) + F (entacmaeaTriple 256 8 264) +
        F (entacmaeaTriple 2048 264 2312) + F (entacmaeaTriple 2048 1280 3328) +
        F (entacmaeaTriple 3328 1032 2312) := by
  rw [entacmaeaMu3Triples_def, Finset.sum_insert triple_notMem_1,
    Finset.sum_insert triple_notMem_2, Finset.sum_insert triple_notMem_3,
    Finset.sum_insert triple_notMem_4, Finset.sum_singleton]
  ring

/-- Symbolic five-term third central moment (`Eq:First5terms_mu3_geneticsExample`, lines 856–859)
for any function `f : BooleanCube 13 → ℂ` whose `forwardDFT` vanishes outside
`entacmaeaTop10Supp`. -/
theorem centralMoment_three_eq_of_entacmaeaTop10Supp {f : BooleanCube 13 → ℂ}
    (hsupp : ∀ j ∉ entacmaeaTop10Supp, forwardDFT f j = 0) :
    let fHat := forwardDFT f
    let m (k : Fin (2 ^ 13)) : BooleanCube 13 := (lsbBinaryEquiv 13).symm k
    centralMoment 3 f =
      6 * (fHat (m 264) * fHat (m 1032) * fHat (m 1280) +
           fHat (m 8) * fHat (m 256) * fHat (m 264) +
           fHat (m 264) * fHat (m 2048) * fHat (m 2312) +
           fHat (m 1280) * fHat (m 2048) * fHat (m 3328) +
           fHat (m 1032) * fHat (m 2312) * fHat (m 3328)) := by
  intro fHat m
  rw [centralMoment_three_booleanCube f]
  have hsub : entacmaeaMu3Triples ⊆ annihStrictTuples 13 3 := fun t ht ↦
    ((mem_annihStrictTuples_entacmaeaNonDCSupp_iff t).mpr ht).1
  have hsum_eq :
      (∑ t ∈ annihStrictTuples 13 3, fHat (t 0) * fHat (t 1) * fHat (t 2)) =
        ∑ t ∈ entacmaeaMu3Triples, fHat (t 0) * fHat (t 1) * fHat (t 2) := by
    symm
    refine Finset.sum_subset hsub fun t ht hnot ↦ ?_
    by_contra hnz
    have hf0 : fHat (t 0) ≠ 0 := fun h ↦ hnz (by simp [h])
    have hf1 : fHat (t 1) ≠ 0 := fun h ↦ hnz (by simp [h])
    have hf2 : fHat (t 2) ≠ 0 := fun h ↦ hnz (by simp [h])
    have ht' := (mem_annihStrictTuples t).mp ht
    have hsupp3 : ∀ i : Fin 3, t i ∈ entacmaeaNonDCSupp := fun i ↦ by
      have hi10 : t i ∈ entacmaeaTop10Supp := by
        by_contra hni
        fin_cases i
        · exact hf0 (hsupp _ hni)
        · exact hf1 (hsupp _ hni)
        · exact hf2 (hsupp _ hni)
      rw [mem_entacmaeaTop10Supp, entacmaeaTop10Codes_def] at hi10
      rw [mem_entacmaeaNonDCSupp, entacmaeaNonDCCodes_def]
      have hne0 : lsbBinaryEquiv 13 (t i) ≠ 0 := fun heq ↦ ht'.1 i (by
        rw [← lsbBinaryEquiv_zero 13] at heq; exact (lsbBinaryEquiv 13).injective heq)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi10 ⊢; tauto
    exact hnot ((mem_annihStrictTuples_entacmaeaNonDCSupp_iff t).mp ⟨ht, hsupp3⟩)
  rw [hsum_eq, sum_entacmaeaMu3Triples]
  simp only [entacmaeaTriple_zero, entacmaeaTriple_one, entacmaeaTriple_two, m]
  ring

/-- Fourier-pair form of `centralMoment_three_eq_of_entacmaeaTop10Supp`. -/
theorem IsFourierPair.centralMoment_three_eq_of_entacmaeaTop10Supp
    {f fHat : BooleanCube 13 → ℂ} (hpair : IsFourierPair f fHat)
    (hsupp : ∀ j ∉ entacmaeaTop10Supp, fHat j = 0) :
    let m (k : Fin (2 ^ 13)) : BooleanCube 13 := (lsbBinaryEquiv 13).symm k
    centralMoment 3 f =
      6 * (fHat (m 264) * fHat (m 1032) * fHat (m 1280) +
           fHat (m 8) * fHat (m 256) * fHat (m 264) +
           fHat (m 264) * fHat (m 2048) * fHat (m 2312) +
           fHat (m 1280) * fHat (m 2048) * fHat (m 3328) +
           fHat (m 1032) * fHat (m 2312) * fHat (m 3328)) := by
  rw [(isFourierPair_iff f fHat).mp hpair] at hsupp ⊢
  exact Papers.arxiv_2605_02248.centralMoment_three_eq_of_entacmaeaTop10Supp hsupp

end FiveTermMu3

/-! ### Table 5 Exact Rational Values and Rounding Bounds -/

section Table5Evaluation

/-- Exact rational values of the five Table 5 (`Tab:mu3_terms`) contributions
$6 \hat{f}_{j_1} \hat{f}_{j_2} \hat{f}_{j_3}$ evaluated on `entacmaeaTop10Trait`. -/
theorem entacmaeaTop10Trait_mu3_terms :
    let fHat := forwardDFT entacmaeaTop10Trait
    let m (k : Fin (2 ^ 13)) : BooleanCube 13 := (lsbBinaryEquiv 13).symm k
    6 * fHat (m 264) * fHat (m 1032) * fHat (m 1280) = (40002226320 / 10 ^ 12 : ℂ) ∧
      6 * fHat (m 8) * fHat (m 256) * fHat (m 264) = (13682300496 / 10 ^ 12 : ℂ) ∧
      6 * fHat (m 264) * fHat (m 2048) * fHat (m 2312) = (2075319360 / 10 ^ 12 : ℂ) ∧
      6 * fHat (m 1280) * fHat (m 2048) * fHat (m 3328) = (1505809536 / 10 ^ 12 : ℂ) ∧
      6 * fHat (m 1032) * fHat (m 2312) * fHat (m 3328) = (1189900800 / 10 ^ 12 : ℂ) := by
  simp only [forwardDFT_entacmaeaTop10Trait, entacmaeaTop10Spec_264, entacmaeaTop10Spec_1032,
    entacmaeaTop10Spec_1280, entacmaeaTop10Spec_8, entacmaeaTop10Spec_256,
    entacmaeaTop10Spec_2048, entacmaeaTop10Spec_2312, entacmaeaTop10Spec_3328]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact third central moment of `entacmaeaTop10Trait`:
$\mu_3 = 58455556512 / 10^{12} = 0.058455556512$. -/
theorem centralMoment_three_entacmaeaTop10Trait :
    centralMoment 3 entacmaeaTop10Trait = (58455556512 / 10 ^ 12 : ℂ) := by
  have hcm := centralMoment_three_eq_of_entacmaeaTop10Supp fun _ ↦
    forwardDFT_entacmaeaTop10Trait_notMem
  dsimp only at hcm; rw [hcm]
  simp only [forwardDFT_entacmaeaTop10Trait, entacmaeaTop10Spec_264, entacmaeaTop10Spec_1032,
    entacmaeaTop10Spec_1280, entacmaeaTop10Spec_8, entacmaeaTop10Spec_256,
    entacmaeaTop10Spec_2048, entacmaeaTop10Spec_2312, entacmaeaTop10Spec_3328]
  norm_num

/-- Table 5 (`Tab:mu3_terms`, lines 872–889) 4-decimal rounding bounds for the five absolute
contributions (`0.0400, 0.0137, 0.0021, 0.0015, 0.0012`) and total (`0.0585` within
`0.00005`, `0.0584` within `0.0001`). -/
theorem entacmaea_table5_abs_approx :
    let fHat := forwardDFT entacmaeaTop10Trait
    let m (k : Fin (2 ^ 13)) : BooleanCube 13 := (lsbBinaryEquiv 13).symm k
    let t1 : ℝ := (6 * fHat (m 264) * fHat (m 1032) * fHat (m 1280)).re
    let t2 : ℝ := (6 * fHat (m 8) * fHat (m 256) * fHat (m 264)).re
    let t3 : ℝ := (6 * fHat (m 264) * fHat (m 2048) * fHat (m 2312)).re
    let t4 : ℝ := (6 * fHat (m 1280) * fHat (m 2048) * fHat (m 3328)).re
    let t5 : ℝ := (6 * fHat (m 1032) * fHat (m 2312) * fHat (m 3328)).re
    |t1 - 400 / 10000| < 1 / 20000 ∧
      |t2 - 137 / 10000| < 1 / 20000 ∧
      |t3 - 21 / 10000| < 1 / 20000 ∧
      |t4 - 15 / 10000| < 1 / 20000 ∧
      |t5 - 12 / 10000| < 1 / 20000 ∧
      (centralMoment 3 entacmaeaTop10Trait).im = 0 ∧
      |(centralMoment 3 entacmaeaTop10Trait).re - 585 / 10000| < 1 / 20000 ∧
      |(centralMoment 3 entacmaeaTop10Trait).re - 584 / 10000| < 1 / 10000 := by
  have ht := entacmaeaTop10Trait_mu3_terms
  dsimp only at ht ⊢
  rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2, centralMoment_three_entacmaeaTop10Trait]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Table 5 (`Tab:mu3_terms`, lines 872–889) relative contribution bounds divided by
$\mu_3 = 814 / 10000$ (`0.4910, 0.1681, 0.0255, 0.0185, 0.0146`, total `0.7177`). -/
theorem entacmaea_table5_rel_approx :
    let mu3 : ℝ := 814 / 10000
    let fHat := forwardDFT entacmaeaTop10Trait
    let m (k : Fin (2 ^ 13)) : BooleanCube 13 := (lsbBinaryEquiv 13).symm k
    let t1 : ℝ := (6 * fHat (m 264) * fHat (m 1032) * fHat (m 1280)).re
    let t2 : ℝ := (6 * fHat (m 8) * fHat (m 256) * fHat (m 264)).re
    let t3 : ℝ := (6 * fHat (m 264) * fHat (m 2048) * fHat (m 2312)).re
    let t4 : ℝ := (6 * fHat (m 1280) * fHat (m 2048) * fHat (m 3328)).re
    let t5 : ℝ := (6 * fHat (m 1032) * fHat (m 2312) * fHat (m 3328)).re
    |t1 / mu3 - 4910 / 10000| < 1 / 2000 ∧
      |t2 / mu3 - 1681 / 10000| < 1 / 20000 ∧
      |t3 / mu3 - 255 / 10000| < 1 / 20000 ∧
      |t4 / mu3 - 185 / 10000| < 1 / 20000 ∧
      |t5 / mu3 - 146 / 10000| < 1 / 20000 ∧
      |(centralMoment 3 entacmaeaTop10Trait).re / mu3 - 7177 / 10000| < 1 / 2000 := by
  have ht := entacmaeaTop10Trait_mu3_terms
  dsimp only at ht ⊢
  rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2, centralMoment_three_entacmaeaTop10Trait]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Table5Evaluation

end Papers.arxiv_2605_02248
