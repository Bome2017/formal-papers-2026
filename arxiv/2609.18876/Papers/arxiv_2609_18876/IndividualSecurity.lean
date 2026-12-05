module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18876.IndividualSecurityDefs

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Approximate Individual Security Proofs for Low-Rank Additive Matrix Masking

This module formalizes Theorem 3 and concrete `ZMod 2` intended-domain witnesses for Section 2.4
("Approximate Individual Security") of Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson,
*"Low-Rank Masking for Single-Server Matrix Multiplication"* (`arXiv:2609.18876v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankFactors_rows`,
  `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankBall_rows`,
  `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankFactors_cols`,
  `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankBall_cols`:
  Theorem 3, establishing approximate $T$-individual security for $|T| \le r$
  rows or columns under uniform $n \times n$ inputs.
- `Papers.arxiv_2609_18876.witness_approxIndividualSecurity_zmod_two`,
  `Papers.arxiv_2609_18876.witness_exactIndividualSecurity_empty_zmod_two`:
  concrete intended-domain witnesses over `ZMod 2` (`n = 3`, `r = 2`, `T = {0}` and `T = ∅`).

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.4:
  - `\label{thm:rows}` (lines 174–176, proof lines 236–247):
    `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankFactors_rows`,
    `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankBall_rows`,
    `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankFactors_cols`,
    `Papers.arxiv_2609_18876.approxIndividualSecurity_lowRankBall_cols`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal Matrix

/-! ### Section 1: Approximate Individual Security for Rows and Columns (Theorem 3) -/

section TheoremThree

private lemma card_filter_mul_eq_of_rank_eq_card {T : Type*} [Fintype T] [DecidableEq T]
    {r n : ℕ} {F : Type*} [Field F] [Fintype F] (hTr : Fintype.card T ≤ r)
    (U : Matrix T (Fin r) F) (hU : U.rank = Fintype.card T) (z : Matrix T (Fin n) F)
    [DecidablePred fun V : Matrix (Fin r) (Fin n) F ↦ U * V = z] :
    (Finset.univ.filter fun V : Matrix (Fin r) (Fin n) F ↦ U * V = z).card *
        Fintype.card (Matrix T (Fin n) F) =
      Fintype.card (Matrix (Fin r) (Fin n) F) := by
  classical
  set k : ℕ := Fintype.card T
  let eT : Fin k ≃ T := (Fintype.equivFin T).symm
  let U' : Matrix (Fin k) (Fin r) F := U.submatrix eT id
  have hU' : U'.rank = k := by
    simpa [U'] using (Matrix.rank_submatrix U eT (Equiv.refl (Fin r))).trans hU
  obtain ⟨X, Y, ⟨uX, rfl⟩, ⟨uY, rfl⟩, hXY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm U'
  rw [hU'] at hXY
  let J : Matrix (Fin r) (Fin k) F := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hNJ : Matrix.rankNormalForm F k r k * J = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ l : Fin r, Matrix.rankNormalForm F k r k i l * J l j) =
        if i.1 = j.1 then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hTr⟩]
      · simp [J, i.2]
      · intro l _ hli; simp [show i.1 ≠ l.1 from fun h ↦ hli (Fin.ext h.symm)]
      · intro hi₀; exact absurd (Finset.mem_univ _) hi₀
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  have hU'W' : U' * (uY.val * J * uX.val) = 1 := by
    have h1 : uX.val * (U' * uY.val * J) = 1 := by
      simpa [Matrix.mul_assoc, hNJ] using congrArg (· * J) hXY
    have h2 : U' * uY.val * J = uX⁻¹.val := by
      simpa [Matrix.mul_assoc] using congrArg (uX⁻¹.val * ·) h1
    simpa [Matrix.mul_assoc] using congrArg (· * uX.val) h2
  let W : Matrix (Fin r) T F := (uY.val * J * uX.val).submatrix id eT.symm
  have hUW : U * W = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hmul : (∑ l : Fin r, U i l * W l j) =
        (U' * (uY.val * J * uX.val)) (eT.symm i) (eT.symm j) := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [U', W]
    rw [hmul, hU'W', Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eT.symm.injective.ne]
  have hfiber : ∀ z' : Matrix T (Fin n) F,
      (Finset.univ.filter fun V : Matrix (Fin r) (Fin n) F ↦ U * V = z').card =
        (Finset.univ.filter fun V : Matrix (Fin r) (Fin n) F ↦ U * V = z).card := fun z' ↦
    Finset.card_bij (fun V _ ↦ V + W * (z - z'))
      (fun V hV ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hUW, Matrix.one_mul,
          (Finset.mem_filter.mp hV).2, add_sub_cancel]⟩)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun V' hV' ↦ ⟨V' - W * (z - z'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hUW, Matrix.one_mul,
          (Finset.mem_filter.mp hV').2, sub_sub_cancel]⟩, sub_add_cancel V' _⟩)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Matrix (Fin r) (Fin n) F)))
    (f := fun V ↦ U * V) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  simp_rw [hfiber] at hpart
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hpart
  exact hpart.symm

private lemma uploadProjTvDist_lowRankFactors_rows_le {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    uploadProjTvDist (rowSubmatrix T)
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) (lowRankFactorsPMF n n F r) ≤
      1 - fullRowRankProb T.card r (Fintype.card F) := by
  classical
  rw [uploadProjTvDist_uniform_rows]
  let pFac : PMF (Matrix (Fin n) (Fin n) F) := lowRankFactorsPMF n n F r
  let uT : PMF (Matrix T (Fin n) F) := PMF.uniformFintype (Matrix T (Fin n) F)
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hT_card : Fintype.card T = T.card := Fintype.card_coe T
  refine tvDist_le_one_sub_of_ge_mul (pFac.map (rowSubmatrix T)) uT
    (fullRowRankProb_le_one hq1 hT) fun z ↦ ?_
  let goodU : Finset (Matrix (Fin n) (Fin r) F) :=
    Finset.univ.filter fun U ↦ (rowSubmatrix T U).rank = Fintype.card T
  have hgood_card :
      goodU.card =
        (Matrix.rankFinset T (Fin r) F (Fintype.card T)).card *
          Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin r) F) := by
    rw [← Finset.card_univ (α := Matrix {i : Fin n // i ∉ T} (Fin r) F),
      ← Finset.card_product]
    refine Finset.card_bij
      (fun U _ ↦ (rowSubmatrix T U, (matrixRowSplitEquiv n r F T U).2))
      (fun U hU ↦ Finset.mem_product.mpr ⟨(Matrix.mem_rankFinset (Fintype.card T) _).mpr
        (Finset.mem_filter.mp hU).2, Finset.mem_univ _⟩)
      (fun U₁ _ U₂ _ h ↦ (matrixRowSplitEquiv n r F T).injective h)
      (fun ⟨UT, Ucomp⟩ h ↦ ⟨(matrixRowSplitEquiv n r F T).symm (UT, Ucomp),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hp := (matrixRowSplitEquiv n r F T).apply_symm_apply (UT, Ucomp)
          have hfst : rowSubmatrix T ((matrixRowSplitEquiv n r F T).symm (UT, Ucomp)) = UT :=
            congrArg Prod.fst hp
          rw [hfst]
          exact (Matrix.mem_rankFinset (Fintype.card T) UT).mp (Finset.mem_product.mp h).1⟩,
        (matrixRowSplitEquiv n r F T).apply_symm_apply (UT, Ucomp)⟩)
  let M_prod := Fintype.card (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F)
  have hbind :
      (pFac.map (rowSubmatrix T)) z =
        ∑ U : Matrix (Fin n) (Fin r) F, ∑ V : Matrix (Fin r) (Fin n) F,
          if z = rowSubmatrix T U * V then (M_prod : ℝ≥0∞)⁻¹ else 0 := by
    dsimp only [pFac, M_prod]
    rw [lowRankFactorsPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ by
      simp only [Function.comp_apply, rowSubmatrix_mul, PMF.uniformFintype_apply]
  have hinner : ∀ U ∈ goodU,
      (∑ V : Matrix (Fin r) (Fin n) F,
        if z = rowSubmatrix T U * V then (M_prod : ℝ≥0∞)⁻¹ else 0) *
        (Fintype.card (Matrix T (Fin n) F) : ℝ≥0∞) =
        (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ≥0∞) * (M_prod : ℝ≥0∞)⁻¹ := fun U hU ↦ by
    have hcongr :
        (∑ V : Matrix (Fin r) (Fin n) F,
          if z = rowSubmatrix T U * V then (M_prod : ℝ≥0∞)⁻¹ else 0) =
          ∑ _ ∈ Finset.univ.filter (fun V : Matrix (Fin r) (Fin n) F ↦
            rowSubmatrix T U * V = z), (M_prod : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      by_cases hV : rowSubmatrix T U * V = z
      · rw [ite_eq_left hV.symm, ite_eq_left hV]
      · rw [ite_eq_right (Ne.symm hV), ite_eq_right hV]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm _ (Fintype.card _ : ℝ≥0∞),
      ← mul_assoc, ← Nat.cast_mul, card_filter_mul_eq_of_rank_eq_card (hT_card ▸ hT)
        (rowSubmatrix T U) (Finset.mem_filter.mp hU).2 z]
  have hT_ne0 : (Fintype.card (Matrix T (Fin n) F) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨0⟩)
  have hle_div :
      (goodU.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ≥0∞) * (M_prod : ℝ≥0∞)⁻¹ *
          (Fintype.card (Matrix T (Fin n) F) : ℝ≥0∞)⁻¹ ≤
        (pFac.map (rowSubmatrix T)) z := by
    have hmul_eq :
        (∑ U ∈ goodU, ∑ V : Matrix (Fin r) (Fin n) F,
          if z = rowSubmatrix T U * V then (M_prod : ℝ≥0∞)⁻¹ else 0) *
          (Fintype.card (Matrix T (Fin n) F) : ℝ≥0∞) =
          (goodU.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ≥0∞) *
            (M_prod : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hle_sum :
        (∑ U ∈ goodU, ∑ V : Matrix (Fin r) (Fin n) F,
          if z = rowSubmatrix T U * V then (M_prod : ℝ≥0∞)⁻¹ else 0) ≤
          (pFac.map (rowSubmatrix T)) z :=
      hbind ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ zero_le
    calc _ ≤ (pFac.map (rowSubmatrix T)) z * (Fintype.card (Matrix T (Fin n) F) : ℝ≥0∞) *
            (Fintype.card (Matrix T (Fin n) F) : ℝ≥0∞)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (hmul_eq ▸ mul_le_mul_of_nonneg_right hle_sum zero_le) zero_le
      _ = (pFac.map (rowSubmatrix T)) z := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hT_ne0 (ENNReal.natCast_ne_top _), mul_one]
  have hreal_le := ENNReal.toReal_mono ((pFac.map (rowSubmatrix T)).apply_ne_top z) hle_div
  have hcard_prod : (M_prod : ℝ) =
      (Fintype.card (Matrix T (Fin r) F) : ℝ) *
        (Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin r) F) : ℝ) *
        (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ) := by
    have hnat : M_prod = Fintype.card (Matrix T (Fin r) F) *
        Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin r) F) *
        Fintype.card (Matrix (Fin r) (Fin n) F) := by
      dsimp only [M_prod]
      rw [Fintype.card_prod, Fintype.card_congr (matrixRowSplitEquiv n r F T), Fintype.card_prod]
    exact_mod_cast hnat
  have hcomp_ne0 : (Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin r) F) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨0⟩)
  have hrn_ne0 : (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhs_eq :
      ((goodU.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ≥0∞) * (M_prod : ℝ≥0∞)⁻¹ *
          (Fintype.card (Matrix T (Fin n) F) : ℝ≥0∞)⁻¹).toReal =
        fullRowRankProb T.card r (Fintype.card F) * (uT z).toReal := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hgood_card,
      Nat.cast_mul, hcard_prod, uT, PMF.uniformFintype_apply]
    have hdiv :
        ((Matrix.rankFinset T (Fin r) F (Fintype.card T)).card : ℝ) *
            (Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin r) F) : ℝ) *
            (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ) *
            ((Fintype.card (Matrix T (Fin r) F) : ℝ) *
              (Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin r) F) : ℝ) *
              (Fintype.card (Matrix (Fin r) (Fin n) F) : ℝ))⁻¹ *
            (Fintype.card (Matrix T (Fin n) F) : ℝ)⁻¹ =
          (((Matrix.rankFinset T (Fin r) F (Fintype.card T)).card : ℝ) /
            (Fintype.card (Matrix T (Fin r) F) : ℝ)) *
            (Fintype.card (Matrix T (Fin n) F) : ℝ)⁻¹ := by field_simp
    rw [hdiv, card_rankFinset_fullRowRank_div r (hT_card ▸ hT), hT_card]
  exact hlhs_eq ▸ hreal_le

/-- **Theorem 3 (`\label{thm:rows}`, Low-Rank Factors rows)**: For $1 \le r < n$ and $T \subseteq
[n]$ with $|T| \le r$, when $A$ is uniform over $F^{n \times n}$ and $R$ is sampled via
`lowRankFactorsPMF n n F r`, the upload satisfies $\varepsilon$-approximate $T$-individual security
for rows with $\varepsilon = \frac{q^{|T| - r}}{q - 1}$, where $q = |F|$. -/
theorem approxIndividualSecurity_lowRankFactors_rows {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (_hr1 : 1 ≤ r) (_hrn : r < n) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    SatisfiesApproxRowIndividualSecurity n F T
      (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (lowRankFactorsPMF n n F r)
      ((Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1)) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hε0 : 0 ≤ (Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1) :=
    div_nonneg (zpow_nonneg (zero_le_one.trans hq.le) _) (sub_nonneg.mpr hq.le)
  rw [satisfiesApproxRowIndividualSecurity_iff]
  exact ⟨hε0, (uploadProjTvDist_lowRankFactors_rows_le n r T hT).trans
    (one_sub_fullRowRankProb_le hq hT)⟩

private lemma card_filter_rank_and_rowSubmatrix_eq_of_rank_eq {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (T : Finset (Fin n)) (z₁ z₂ : Matrix T (Fin n) F)
    (hz₁ : z₁.rank = Fintype.card T) (hz₂ : z₂.rank = Fintype.card T)
    [DecidablePred fun M : Matrix (Fin n) (Fin n) F ↦ M.rank = r ∧ rowSubmatrix T M = z₁]
    [DecidablePred fun M : Matrix (Fin n) (Fin n) F ↦ M.rank = r ∧ rowSubmatrix T M = z₂] :
    (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F ↦
        M.rank = r ∧ rowSubmatrix T M = z₁).card =
      (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F ↦
        M.rank = r ∧ rowSubmatrix T M = z₂).card := by
  classical
  have hle : ∀ (w₁ w₂ : Matrix T (Fin n) F)
      [DecidablePred fun M : Matrix (Fin n) (Fin n) F ↦ M.rank = r ∧ rowSubmatrix T M = w₁]
      [DecidablePred fun M : Matrix (Fin n) (Fin n) F ↦ M.rank = r ∧ rowSubmatrix T M = w₂],
      w₁.rank = Fintype.card T → w₂.rank = Fintype.card T →
      (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F ↦
          M.rank = r ∧ rowSubmatrix T M = w₁).card ≤
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F ↦
          M.rank = r ∧ rowSubmatrix T M = w₂).card := fun w₁ w₂ _ _ hw₁ hw₂ ↦ by
    set k : ℕ := Fintype.card T
    let eT : Fin k ≃ T := (Fintype.equivFin T).symm
    let w₁' : Matrix (Fin k) (Fin n) F := w₁.submatrix eT id
    let w₂' : Matrix (Fin k) (Fin n) F := w₂.submatrix eT id
    have hw₁' : w₁'.rank = k := by
      simpa [w₁'] using (Matrix.rank_submatrix w₁ eT (Equiv.refl (Fin n))).trans hw₁
    have hw₂' : w₂'.rank = k := by
      simpa [w₂'] using (Matrix.rank_submatrix w₂ eT (Equiv.refl (Fin n))).trans hw₂
    obtain ⟨X₁, Y₁, ⟨uX₁, rfl⟩, ⟨uY₁, rfl⟩, h₁⟩ :=
      Matrix.exists_isUnit_mul_mul_eq_rankNormalForm w₁'
    obtain ⟨X₂, Y₂, ⟨uX₂, rfl⟩, ⟨uY₂, rfl⟩, h₂⟩ :=
      Matrix.exists_isUnit_mul_mul_eq_rankNormalForm w₂'
    rw [hw₁'] at h₁; rw [hw₂'] at h₂
    let uP' : (Matrix (Fin k) (Fin k) F)ˣ := uX₂⁻¹ * uX₁
    let uQ : (Matrix (Fin n) (Fin n) F)ˣ := uY₁ * uY₂⁻¹
    have hP'Q : uP'.val * w₁' * uQ.val = w₂' := by
      calc uP'.val * w₁' * uQ.val
          = uX₂⁻¹.val * (uX₁.val * w₁' * uY₁.val) * uY₂⁻¹.val := by
            simp only [uP', uQ, Units.val_mul, Matrix.mul_assoc]
        _ = uX₂⁻¹.val * (uX₂.val * w₂' * uY₂.val) * uY₂⁻¹.val := by rw [h₁, h₂]
        _ = w₂' := by
            simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              Matrix.mul_one]
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    let P : Matrix T T F := uP'.val.submatrix eT.symm eT.symm
    let Pinv : Matrix T T F := uP'⁻¹.val.submatrix eT.symm eT.symm
    let uP : (Matrix T T F)ˣ := ⟨P, Pinv,
      by dsimp only [P, Pinv]; rw [Matrix.submatrix_mul_equiv _ _ _ _ eT.symm, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.submatrix_one_equiv],
      by dsimp only [P, Pinv]; rw [Matrix.submatrix_mul_equiv _ _ _ _ eT.symm, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.submatrix_one_equiv]⟩
    have hPQ : P * w₁ * uQ.val = w₂ := by
      ext i j
      have hij := congrFun (congrFun hP'Q (eT.symm i)) j
      simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, w₁', w₂',
        Equiv.apply_symm_apply] at hij ⊢
      simp_rw [← Equiv.sum_comp eT, eT.symm_apply_apply]; exact hij
    let B₁ : Matrix (T ⊕ {i : Fin n // i ∉ T}) (T ⊕ {i : Fin n // i ∉ T}) F :=
      Matrix.fromBlocks P 0 0 1
    let B₂ : Matrix (T ⊕ {i : Fin n // i ∉ T}) (T ⊕ {i : Fin n // i ∉ T}) F :=
      Matrix.fromBlocks Pinv 0 0 1
    let Ptilde : Matrix (Fin n) (Fin n) F :=
      B₁.submatrix (eRowSplit n T).symm (eRowSplit n T).symm
    let PtildeInv : Matrix (Fin n) (Fin n) F :=
      B₂.submatrix (eRowSplit n T).symm (eRowSplit n T).symm
    let uPtilde : (Matrix (Fin n) (Fin n) F)ˣ := ⟨Ptilde, PtildeInv,
      by dsimp only [Ptilde, PtildeInv]
         rw [Matrix.submatrix_mul_equiv _ _ _ _ (eRowSplit n T).symm]
         have hB : B₁ * B₂ = 1 := by
           simp [B₁, B₂, Matrix.fromBlocks_multiply, show P * Pinv = 1 from uP.val_inv]
         rw [hB, Matrix.submatrix_one_equiv],
      by dsimp only [Ptilde, PtildeInv]
         rw [Matrix.submatrix_mul_equiv _ _ _ _ (eRowSplit n T).symm]
         have hB : B₂ * B₁ = 1 := by
           simp [B₁, B₂, Matrix.fromBlocks_multiply, show Pinv * P = 1 from uP.inv_val]
         rw [hB, Matrix.submatrix_one_equiv]⟩
    have hrow_act : ∀ M : Matrix (Fin n) (Fin n) F,
        rowSubmatrix T (Ptilde * M * uQ.val) = P * rowSubmatrix T M * uQ.val := fun M ↦ by
      have hleft : rowSubmatrix T (Ptilde * M) = P * rowSubmatrix T M := by
        ext i m
        rw [rowSubmatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
          ← Equiv.sum_comp (eRowSplit n T)]
        simp only [Fintype.sum_sum_type]
        have hi : (eRowSplit n T).symm i.1 = Sum.inl i :=
          (eRowSplit n T).symm_apply_eq.mpr rfl
        have h0 : (∑ x : {i : Fin n // i ∉ T},
            Ptilde i.1 (eRowSplit n T (Sum.inr x)) * M (eRowSplit n T (Sum.inr x)) m) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [Ptilde, B₁, hi]
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [Ptilde, B₁, eRowSplit_def]
      rw [rowSubmatrix_mul, hleft]
    have hcancel : ∀ M : Matrix (Fin n) (Fin n) F,
        PtildeInv * (Ptilde * M * uQ.val) * uQ⁻¹.val = M := fun M ↦ by
      simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      rw [← Matrix.mul_assoc, show PtildeInv * Ptilde = 1 from uPtilde.inv_val, Matrix.one_mul]
    refine Finset.card_le_card_of_injOn (fun M ↦ Ptilde * M * uQ.val)
      (fun M hM ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Matrix.rank_mul_right_of_isUnit _ uQ.isUnit,
          Matrix.rank_mul_left_of_isUnit uPtilde.isUnit,
          (Finset.mem_filter.mp (Finset.mem_coe.mp hM)).2.1],
        by rw [hrow_act, (Finset.mem_filter.mp (Finset.mem_coe.mp hM)).2.2, hPQ]⟩))
      (fun M₁ _ M₂ _ h ↦ by dsimp only at h; rw [← hcancel M₁, h, hcancel M₂])
  exact le_antisymm (hle z₁ z₂ hz₁ hz₂) (hle z₂ z₁ hz₂ hz₁)

private lemma card_filter_rank_and_rowSubmatrix_canonical {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hrn : r < n) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    ∃ z₀ : Matrix T (Fin n) F, z₀.rank = Fintype.card T ∧
      ∀ [DecidablePred fun M : Matrix (Fin n) (Fin n) F ↦ M.rank = r ∧ rowSubmatrix T M = z₀],
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F ↦
            M.rank = r ∧ rowSubmatrix T M = z₀).card =
          Fintype.card F ^ ((n - T.card) * T.card) *
            (Matrix.rankFinset (Fin (n - T.card)) (Fin (n - T.card)) F (r - T.card)).card := by
  classical
  set k : ℕ := T.card
  have hT_card : Fintype.card T = k := Fintype.card_coe T
  have hkn : k ≤ n := hT.trans hrn.le
  have hcomp_card : Fintype.card {i : Fin n // i ∉ T} = n - k := by
    have hsum := Fintype.card_congr (eRowSplit n T)
    rw [Fintype.card_sum, hT_card, Fintype.card_fin] at hsum; omega
  let eT : Fin k ≃ T := (finCongr hT_card.symm).trans (Fintype.equivFin T).symm
  let eComp : Fin (n - k) ≃ {i : Fin n // i ∉ T} :=
    (finCongr hcomp_card.symm).trans (Fintype.equivFin {i : Fin n // i ∉ T}).symm
  let eRow : Fin k ⊕ Fin (n - k) ≃ Fin n := (eT.sumCongr eComp).trans (eRowSplit n T)
  let eCol : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
  let z₀ : Matrix T (Fin n) F :=
    (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (0 : Matrix (Fin k) (Fin (n - k)) F)).submatrix
      eT.symm eCol.symm
  have hz₀ : z₀.rank = Fintype.card T := by
    dsimp only [z₀]; rw [Matrix.rank_submatrix, hT_card]
    refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin k)) ?_
    calc k = ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F)
            (0 : Matrix (Fin k) (Fin (n - k)) F)).submatrix id Sum.inl).rank :=
          (Matrix.rank_one.trans (Fintype.card_fin k)).symm
      _ ≤ _ := Matrix.rank_submatrix_le _ id Sum.inl
  refine ⟨z₀, hz₀, ?_⟩
  let eBlock : Matrix (Fin n) (Fin n) F ≃
      (Matrix (Fin k) (Fin k) F × Matrix (Fin k) (Fin (n - k)) F) ×
        (Matrix (Fin (n - k)) (Fin k) F × Matrix (Fin (n - k)) (Fin (n - k)) F) :=
    { toFun := fun M ↦
        (((M.submatrix eRow eCol).submatrix Sum.inl Sum.inl,
          (M.submatrix eRow eCol).submatrix Sum.inl Sum.inr),
         ((M.submatrix eRow eCol).submatrix Sum.inr Sum.inl,
          (M.submatrix eRow eCol).submatrix Sum.inr Sum.inr))
      invFun := fun p ↦ (Matrix.fromBlocks p.1.1 p.1.2 p.2.1 p.2.2).submatrix eRow.symm eCol.symm
      left_inv := fun M ↦ by
        ext i j
        rcases hi : eRow.symm i with i₁ | i₂ <;> rcases hj : eCol.symm j with j₁ | j₂ <;>
          simp [(eRow.symm_apply_eq).mp hi, (eCol.symm_apply_eq).mp hj]
      right_inv := fun ⟨⟨A₁₁, A₁₂⟩, ⟨A₂₁, A₂₂⟩⟩ ↦ by ext i j <;> simp }
  have hsub_fromBlocks : ∀ (A₂₁ : Matrix (Fin (n - k)) (Fin k) F)
      (A₂₂ : Matrix (Fin (n - k)) (Fin (n - k)) F),
      (eBlock.symm ((1, 0), (A₂₁, A₂₂))).submatrix eRow eCol =
        Matrix.fromBlocks 1 0 A₂₁ A₂₂ := fun A₂₁ A₂₂ ↦ by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [eBlock]
  have hrow_fromBlocks : ∀ (A₂₁ : Matrix (Fin (n - k)) (Fin k) F)
      (A₂₂ : Matrix (Fin (n - k)) (Fin (n - k)) F),
      rowSubmatrix T (eBlock.symm ((1, 0), (A₂₁, A₂₂))) = z₀ := fun A₂₁ A₂₂ ↦ by
    ext i j
    have hi : (eRowSplit n T).symm i.1 = Sum.inl i := (eRowSplit n T).symm_apply_eq.mpr rfl
    rcases hj : eCol.symm j with j₁ | j₂ <;>
      simp [eBlock, z₀, eRow, hi, (eCol.symm_apply_eq).mp hj]
  have hM_eq_of_row : ∀ M : Matrix (Fin n) (Fin n) F, rowSubmatrix T M = z₀ →
      M = eBlock.symm ((1, 0), ((eBlock M).2.1, (eBlock M).2.2)) := fun M hM_row ↦ by
    have h11 : (eBlock M).1.1 = 1 := by
      ext i j; have hij := congrFun (congrFun hM_row (eT i)) (eCol (Sum.inl j))
      simpa [eBlock, z₀, eRow, eRowSplit_def] using hij
    have h12 : (eBlock M).1.2 = 0 := by
      ext i j; have hij := congrFun (congrFun hM_row (eT i)) (eCol (Sum.inr j))
      simpa [eBlock, z₀, eRow, eRowSplit_def] using hij
    calc M = eBlock.symm (eBlock M) := (eBlock.symm_apply_apply M).symm
      _ = _ := by congr 1; exact Prod.ext (Prod.ext h11 h12) rfl
  intro _
  have hcard_bij :
      (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F ↦
          M.rank = r ∧ rowSubmatrix T M = z₀).card =
        ((Finset.univ : Finset (Matrix (Fin (n - k)) (Fin k) F)) ×ˢ
          Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card := by
    refine Finset.card_bij (fun M _ ↦ ((eBlock M).2.1, (eBlock M).2.2))
      (fun M hM ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
        (Matrix.mem_rankFinset (r - k) _).mpr ?_⟩)
      (fun M₁ hM₁ M₂ hM₂ h ↦ by
        rw [hM_eq_of_row M₁ (Finset.mem_filter.mp hM₁).2.2,
          hM_eq_of_row M₂ (Finset.mem_filter.mp hM₂).2.2, h])
      (fun ⟨A₂₁, A₂₂⟩ h ↦ ⟨eBlock.symm ((1, 0), (A₂₁, A₂₂)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hrow_fromBlocks A₂₁ A₂₂⟩,
        by ext i j <;> simp [eBlock]⟩)
    · have hM_rank : M.rank = r := (Finset.mem_filter.mp hM).2.1
      have hrk : M.rank = k + (eBlock M).2.2.rank := by
        conv_lhs => rw [hM_eq_of_row M (Finset.mem_filter.mp hM).2.2]
        rw [← Matrix.rank_submatrix _ eRow eCol, hsub_fromBlocks,
          Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ 0 _ _ isUnit_one,
          Fintype.card_fin, Matrix.mul_zero, sub_zero]
      dsimp only
      omega
    · have hA₂₂ := (Matrix.mem_rankFinset (r - k) A₂₂).mp (Finset.mem_product.mp h).2
      rw [← Matrix.rank_submatrix _ eRow eCol, hsub_fromBlocks,
        Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ 0 _ _ isUnit_one,
        Fintype.card_fin, Matrix.mul_zero, sub_zero, hA₂₂]
      omega
  rw [hcard_bij, Finset.card_product, Finset.card_univ]
  congr 1
  change Fintype.card (Fin (n - k) → Fin k → F) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

private lemma lowRankBall_topRank_fiber_prob_eq {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hrn : r < n) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    ((Matrix.rankFinset T (Fin n) F T.card).card : ℝ) *
        ((Fintype.card F : ℝ) ^ ((n - T.card) * T.card) *
          ((Matrix.rankFinset (Fin (n - T.card)) (Fin (n - T.card)) F (r - T.card)).card : ℝ)) /
        ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ) =
      fullRowRankProb T.card r (Fintype.card F) / fullRowRankProb T.card n (Fintype.card F) := by
  let k : ℕ := T.card
  let q : ℚ := (Fintype.card F : ℚ)
  have hq : (1 : ℚ) < q := by
    change (1 : ℚ) < (Fintype.card F : ℚ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hkr : k ≤ r := hT
  have hkn : k ≤ n := hT.trans hrn.le
  have hC1 : ((Matrix.rankFinset T (Fin n) F k).card : ℚ) =
      ∏ j ∈ Finset.range k, (q ^ n - q ^ j) := by
    rw [Matrix.card_rankFinset_eq_prod_rat (m := T) (n := Fin n) (F := F) k,
      Fintype.card_coe T, Fintype.card_fin]
    exact Finset.prod_congr rfl fun j hj ↦ mul_div_cancel_left₀ _
      (sub_ne_zero.mpr (pow_lt_pow_right₀ hq (Finset.mem_range.mp hj)).ne')
  have hC2 : ((Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card : ℚ) =
      ∏ i ∈ Finset.range (r - k), (q ^ (n - k) - q ^ i) ^ 2 / (q ^ (r - k) - q ^ i) :=
    Matrix.card_rankFinset_fin_eq_prod_rat (F := F) (n - k) (r - k)
  have hC3 : ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℚ) =
      (∏ j ∈ Finset.range k, (q ^ n - q ^ j) ^ 2 / (q ^ r - q ^ j)) *
        (q ^ (k * (r - k)) *
          ((Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card : ℚ)) := by
    rw [Matrix.card_rankFinset_fin_eq_prod_rat (F := F) n r,
      show r = k + (r - k) from (Nat.add_sub_cancel' hkr).symm, Finset.prod_range_add]
    congr 1
    rw [Nat.add_sub_cancel_left, hC2,
      show q ^ (k * (r - k)) = ∏ _i ∈ Finset.range (r - k), q ^ k by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hqn_pow : q ^ n = q ^ k * q ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hqn : q ^ n - q ^ (k + i) = q ^ k * (q ^ (n - k) - q ^ i) := by
      rw [hqn_pow, pow_add, mul_sub]
    have hqr : q ^ (k + (r - k)) - q ^ (k + i) = q ^ k * (q ^ (r - k) - q ^ i) := by
      rw [pow_add, pow_add, mul_sub]
    have hden0 : q ^ (r - k) - q ^ i ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_pow_right₀ hq (Finset.mem_range.mp hi)).ne'
    have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
    rw [hqn, hqr]; field_simp
  have hC2_ne0 : ((Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card : ℚ) ≠ 0 := by
    have hne : (Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).Nonempty :=
      (Matrix.rankFinset_nonempty_iff (r - k)).mpr (by simpa using Nat.sub_le_sub_right hrn.le k)
    exact Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hpow_split : q ^ ((n - k) * k) = q ^ (k * (n - r)) * q ^ (k * (r - k)) := by
    rw [← pow_add]; congr 1; zify [hkr, hkn, hrn.le]; ring
  have hrat :
      ((Matrix.rankFinset T (Fin n) F k).card : ℚ) *
          (q ^ ((n - k) * k) *
            ((Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card : ℚ)) /
          ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℚ) =
        (∏ j ∈ Finset.range k, (1 - q ^ ((j : ℤ) - (r : ℤ)))) /
          (∏ j ∈ Finset.range k, (1 - q ^ ((j : ℤ) - (n : ℤ)))) := by
    rw [hC1, hC3, hpow_split]
    have hcancel_ne0 : q ^ (k * (r - k)) *
        ((Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hq0) hC2_ne0
    have hassoc :
        (∏ j ∈ Finset.range k, (q ^ n - q ^ j)) *
            (q ^ (k * (n - r)) * q ^ (k * (r - k)) *
              ((Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card : ℚ)) =
          ((∏ j ∈ Finset.range k, (q ^ n - q ^ j)) * q ^ (k * (n - r))) *
            (q ^ (k * (r - k)) *
              ((Matrix.rankFinset (Fin (n - k)) (Fin (n - k)) F (r - k)).card : ℚ)) := by ring
    rw [hassoc, mul_div_mul_right _ _ hcancel_ne0,
      show q ^ (k * (n - r)) = ∏ _j ∈ Finset.range k, q ^ (n - r) by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hqn0 : q ^ n - q ^ j ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_pow_right₀ hq (hj_lt.trans_le hkn)).ne'
    have hqr0 : q ^ r - q ^ j ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_pow_right₀ hq (hj_lt.trans_le hkr)).ne'
    have hqn_split : q ^ n = q ^ r * q ^ (n - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrn.le]
    have hqr_pow0 : q ^ r ≠ 0 := pow_ne_zero r hq0
    have hqn_pow0 : q ^ n ≠ 0 := pow_ne_zero n hq0
    rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, zpow_natCast, hqn_split]
    field_simp
  have hreal := congrArg (Rat.cast (K := ℝ)) hrat
  simpa [k, q, fullRowRankProb_def] using hreal

private noncomputable def unifRankFinsetPMF (n r : ℕ) (F : Type*) [Field F] [Fintype F]
    (hne : (Matrix.rankFinset (Fin n) (Fin n) F r).Nonempty) :
    PMF (Matrix (Fin n) (Fin n) F) := by
  classical
  exact PMF.ofFinset
    (fun M ↦ if M ∈ Matrix.rankFinset (Fin n) (Fin n) F r then
      ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ≥0∞)⁻¹ else 0)
    (Matrix.rankFinset (Fin n) (Fin n) F r)
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ hM ↦ ite_eq_right hM)

private lemma lowRankBall_toReal_comb {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hr1 : 1 ≤ r) (hne_r : (Matrix.rankFinset (Fin n) (Fin n) F r).Nonempty)
    (T : Finset (Fin n)) (z : Matrix T (Fin n) F) :
    (((lowRankBallPMF n n F r).map (rowSubmatrix T)) z).toReal =
      (1 - lowRankBallSubrankProb n r F) *
          (((unifRankFinsetPMF n r F hne_r).map (rowSubmatrix T)) z).toReal +
        lowRankBallSubrankProb n r F *
          (((lowRankBallPMF n n F (r - 1)).map (rowSubmatrix T)) z).toReal := by
  classical
  have hr_pos : 0 < r := hr1
  have hvol_split :
      rankBallVolume n n F r =
        rankBallVolume n n F (r - 1) + (Matrix.rankFinset (Fin n) (Fin n) F r).card := by
    have h1 := rankBallVolume_eq_sum n n F r
    rw [show r = (r - 1) + 1 from (Nat.sub_add_cancel hr1).symm, Finset.sum_range_succ,
      ← rankBallVolume_eq_sum n n F (r - 1), rankBallCount_def, Nat.sub_add_cancel hr1] at h1
    exact h1
  have hVsub_pos : (0 : ℝ) < (rankBallVolume n n F (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (rankBallVolume_pos n n F (r - 1))
  have hC_pos : (0 : ℝ) < ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ) :=
    Nat.cast_pos.mpr hne_r.card_pos
  have h1β : 1 - lowRankBallSubrankProb n r F =
      ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ) / (rankBallVolume n n F r : ℝ) := by
    rw [lowRankBallSubrankProb_of_pos n r F hr_pos]
    have hV_pos : (0 : ℝ) < (rankBallVolume n n F r : ℝ) :=
      Nat.cast_pos.mpr (rankBallVolume_pos n n F r)
    have hsum_real : (rankBallVolume n n F r : ℝ) =
        (rankBallVolume n n F (r - 1) : ℝ) + ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ) :=
      by exact_mod_cast hvol_split
    field_simp; linarith
  have hcomb_M : ∀ M : Matrix (Fin n) (Fin n) F,
      (lowRankBallPMF n n F r M).toReal =
        (1 - lowRankBallSubrankProb n r F) * (unifRankFinsetPMF n r F hne_r M).toReal +
          lowRankBallSubrankProb n r F * (lowRankBallPMF n n F (r - 1) M).toReal := fun M ↦ by
    have hpTop : (unifRankFinsetPMF n r F hne_r M).toReal =
        if M.rank = r then ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ)⁻¹ else 0 := by
      dsimp only [unifRankFinsetPMF]
      simp only [PMF.ofFinset_apply, Matrix.mem_rankFinset]; split_ifs <;> simp
    have hpBall : (lowRankBallPMF n n F r M).toReal =
        if M.rank ≤ r then (rankBallVolume n n F r : ℝ)⁻¹ else 0 := by
      simp only [lowRankBallPMF_apply, mem_rankBall, zero_sub, Matrix.rank_neg]; split_ifs <;> simp
    have hpSub : (lowRankBallPMF n n F (r - 1) M).toReal =
        if M.rank ≤ r - 1 then (rankBallVolume n n F (r - 1) : ℝ)⁻¹ else 0 := by
      simp only [lowRankBallPMF_apply, mem_rankBall, zero_sub, Matrix.rank_neg]; split_ifs <;> simp
    rw [hpBall, hpTop, hpSub]
    rcases lt_trichotomy M.rank r with hlt | heq | hgt
    · rw [ite_eq_left hlt.le, ite_eq_right hlt.ne, ite_eq_left (by omega : M.rank ≤ r - 1),
        mul_zero, zero_add, lowRankBallSubrankProb_of_pos n r F hr_pos, div_eq_mul_inv,
        mul_right_comm, mul_inv_cancel₀ hVsub_pos.ne', one_mul]
    · rw [ite_eq_left heq.le, ite_eq_left heq, ite_eq_right (by omega : ¬ M.rank ≤ r - 1), h1β,
        mul_zero, add_zero, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hC_pos.ne', one_mul]
    · rw [ite_eq_right (by omega : ¬ M.rank ≤ r), ite_eq_right hgt.ne',
        ite_eq_right (by omega : ¬ M.rank ≤ r - 1)]
      ring
  have hmap_real : ∀ p : PMF (Matrix (Fin n) (Fin n) F),
      ((p.map (rowSubmatrix T)) z).toReal =
        ∑ M : Matrix (Fin n) (Fin n) F,
          if z = rowSubmatrix T M then (p M).toReal else 0 := fun p ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun M _ ↦ by
      split_ifs <;> [exact p.apply_ne_top M; exact ENNReal.zero_ne_top])]
    exact Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> simp
  rw [hmap_real, hmap_real, hmap_real, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : z = rowSubmatrix T M
  · rw [ite_eq_left hM, ite_eq_left hM, ite_eq_left hM, hcomb_M M]
  · rw [ite_eq_right hM, ite_eq_right hM, ite_eq_right hM]; ring

private lemma uploadProjTvDist_lowRankBall_rows_le {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    uploadProjTvDist (rowSubmatrix T)
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) (lowRankBallPMF n n F r) ≤
      (Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1) +
        lowRankBallSubrankProb n r F := by
  classical
  rw [uploadProjTvDist_uniform_rows]
  have hr_pos : 0 < r := hr1
  have hne_r : (Matrix.rankFinset (Fin n) (Fin n) F r).Nonempty :=
    (Matrix.rankFinset_nonempty_iff r).mpr (by simpa using hrn.le)
  let pTop : PMF (Matrix (Fin n) (Fin n) F) := unifRankFinsetPMF n r F hne_r
  let uT : PMF (Matrix T (Fin n) F) := PMF.uniformFintype (Matrix T (Fin n) F)
  have hV_pos : (0 : ℝ) < (rankBallVolume n n F r : ℝ) :=
    Nat.cast_pos.mpr (rankBallVolume_pos n n F r)
  have hβ0 : 0 ≤ lowRankBallSubrankProb n r F := by
    rw [lowRankBallSubrankProb_of_pos n r F hr_pos]; positivity
  have hβ1 : lowRankBallSubrankProb n r F ≤ 1 := by
    rw [lowRankBallSubrankProb_of_pos n r F hr_pos, div_le_one hV_pos]
    have hvol_le : rankBallVolume n n F (r - 1) ≤ rankBallVolume n n F r := by
      rw [rankBallVolume_eq_sum n n F r, show r = (r - 1) + 1 from (Nat.sub_add_cancel hr1).symm,
        Finset.sum_range_succ, ← rankBallVolume_eq_sum n n F (r - 1)]
      exact Nat.le_add_right _ _
    exact_mod_cast hvol_le
  have hconv := tvDist_convex_comb_le ((lowRankBallPMF n n F r).map (rowSubmatrix T))
    (pTop.map (rowSubmatrix T)) ((lowRankBallPMF n n F (r - 1)).map (rowSubmatrix T))
    uT hβ0 hβ1 (lowRankBall_toReal_comb n r hr1 hne_r T)
  refine hconv.trans (add_le_add ?_ le_rfl)
  let E : Finset (Matrix T (Fin n) F) := Matrix.rankFinset T (Fin n) F T.card
  have hT_card : Fintype.card T = T.card := Fintype.card_coe T
  have hTn : Fintype.card T ≤ n := hT_card ▸ hT.trans hrn.le
  have hE : E.Nonempty := (Matrix.rankFinset_nonempty_iff T.card).mpr (by simpa [hT_card] using hTn)
  have hpTop_apply : ∀ z : Matrix T (Fin n) F,
      (pTop.map (rowSubmatrix T)) z =
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F ↦
            M.rank = r ∧ rowSubmatrix T M = z).card : ℝ≥0∞) *
          ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ≥0∞)⁻¹ := fun z ↦ by
    rw [PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    dsimp only [pTop, unifRankFinsetPMF]
    simp only [PMF.ofFinset_apply, Matrix.mem_rankFinset]
    by_cases h1 : M.rank = r <;> by_cases h2 : rowSubmatrix T M = z
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hpTop_const : ∀ z₁ ∈ E, ∀ z₂ ∈ E,
      (pTop.map (rowSubmatrix T)) z₁ = (pTop.map (rowSubmatrix T)) z₂ := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [hpTop_apply z₁, hpTop_apply z₂]
    congr 2
    exact card_filter_rank_and_rowSubmatrix_eq_of_rank_eq n r T z₁ z₂
      (hT_card ▸ (Matrix.mem_rankFinset T.card z₁).mp hz₁)
      (hT_card ▸ (Matrix.mem_rankFinset T.card z₂).mp hz₂)
  have huT_const : ∀ z₁ ∈ E, ∀ z₂ ∈ E, uT z₁ = uT z₂ := fun z₁ _ z₂ _ ↦ by
    simp [uT, PMF.uniformFintype_apply]
  have htv_top := tvDist_le_one_sub_min_of_const_on
    (pTop.map (rowSubmatrix T)) uT E hE hpTop_const huT_const
  obtain ⟨z₀, hz₀_rank, hz₀_card⟩ :=
    card_filter_rank_and_rowSubmatrix_canonical (F := F) n r hrn T hT
  have hz₀_mem : z₀ ∈ E := (Matrix.mem_rankFinset T.card z₀).mpr (hz₀_rank.trans hT_card)
  have hα_eq : (∑ z ∈ E, ((pTop.map (rowSubmatrix T)) z).toReal) =
      fullRowRankProb T.card r (Fintype.card F) / fullRowRankProb T.card n (Fintype.card F) := by
    have hcongr : ∑ z ∈ E, ((pTop.map (rowSubmatrix T)) z).toReal =
        ∑ _ ∈ E, ((pTop.map (rowSubmatrix T)) z₀).toReal :=
      Finset.sum_congr rfl fun z hz ↦ congrArg ENNReal.toReal (hpTop_const z hz z₀ hz₀_mem)
    have hfib := lowRankBall_topRank_fiber_prob_eq (F := F) n r hrn T hT
    simp only [E]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hpTop_apply z₀, hz₀_card,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Nat.cast_mul, Nat.cast_pow, ← div_eq_mul_inv, ← mul_div_assoc]
    exact hfib
  have hβ_eq : (∑ z ∈ E, (uT z).toReal) = fullRowRankProb T.card n (Fintype.card F) := by
    have hcongr : ∑ z ∈ E, (uT z).toReal =
        ∑ _ ∈ E, (Fintype.card (Matrix T (Fin n) F) : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun z _ ↦ by simp [uT, PMF.uniformFintype_apply]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    have hcard_div := card_rankFinset_fullRowRank_div (m := T) (F := F) n hTn
    rw [hT_card] at hcard_div
    exact hcard_div
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hpn_pos : 0 < fullRowRankProb T.card n (Fintype.card F) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr
      ((zpow_lt_zpow_right₀ hq (by have := Finset.mem_range.mp hj; omega)).trans_eq (zpow_zero _))
  have hpr_le_α : fullRowRankProb T.card r (Fintype.card F) ≤
      fullRowRankProb T.card r (Fintype.card F) / fullRowRankProb T.card n (Fintype.card F) :=
    (le_div_iff₀ hpn_pos).mpr (mul_le_of_le_one_right (fullRowRankProb_nonneg hq.le hT)
      (fullRowRankProb_le_one hq.le (hT.trans hrn.le)))
  rw [hα_eq, hβ_eq] at htv_top
  exact htv_top.trans ((sub_le_sub_left
    (le_min hpr_le_α (fullRowRankProb_mono_right hq.le hT hrn.le)) 1).trans
    (one_sub_fullRowRankProb_le hq hT))

/-- **Theorem 3 (`\label{thm:rows}`, Low-Rank Ball rows)**: For $1 \le r < n$ and $T \subseteq
[n]$ with $|T| \le r$, when $A$ is uniform over $F^{n \times n}$ and $R$ is sampled via
`lowRankBallPMF n n F r`, the upload satisfies $\varepsilon$-approximate $T$-individual security
for rows with $\varepsilon = \frac{q^{|T| - r}}{q - 1} + \beta_{n,r}$, where $q = |F|$ and
$\beta_{n,r} = \mathrm{lowRankBallSubrankProb}\ n\ r\ F$. -/
theorem approxIndividualSecurity_lowRankBall_rows {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    SatisfiesApproxRowIndividualSecurity n F T
      (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (lowRankBallPMF n n F r)
      ((Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1) +
        lowRankBallSubrankProb n r F) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hε0 : 0 ≤ (Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1) +
      lowRankBallSubrankProb n r F := by
    have h1 : 0 ≤ (Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1) :=
      div_nonneg (zpow_nonneg (zero_le_one.trans hq.le) _) (sub_nonneg.mpr hq.le)
    have h2 : 0 ≤ lowRankBallSubrankProb n r F := by
      rw [lowRankBallSubrankProb_of_pos n r F hr1]; positivity
    linarith
  rw [satisfiesApproxRowIndividualSecurity_iff]
  exact ⟨hε0, uploadProjTvDist_lowRankBall_rows_le n r hr1 hrn T hT⟩

private lemma map_transpose_uniformFintype (n : ℕ) (F : Type*) [Fintype F] [Zero F] :
    (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)).map Matrix.transpose =
      PMF.uniformFintype (Matrix (Fin n) (Fin n) F) := by
  classical
  ext M; rw [PMF.map_apply, tsum_eq_single Mᵀ]
  · simp [PMF.uniformFintype_apply]
  · intro A hA; simp [show M ≠ Aᵀ from fun h ↦ hA (by rw [h, Matrix.transpose_transpose])]

private lemma map_transpose_lowRankFactorsPMF (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    (lowRankFactorsPMF n n F r).map Matrix.transpose = lowRankFactorsPMF n n F r := by
  classical
  let eUV : (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F) ≃
      (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F) :=
    ⟨fun uv ↦ (uv.2ᵀ, uv.1ᵀ), fun uv ↦ (uv.2ᵀ, uv.1ᵀ), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  ext M
  rw [lowRankFactorsPMF_def, PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype,
    tsum_fintype]
  simp only [Function.comp_apply, Matrix.transpose_mul]
  refine Fintype.sum_equiv eUV.symm _ _ fun ⟨U, V⟩ ↦ ?_
  simp [eUV, PMF.uniformFintype_apply]

private lemma map_transpose_lowRankBallPMF (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    (lowRankBallPMF n n F r).map Matrix.transpose = lowRankBallPMF n n F r := by
  classical
  ext M; rw [PMF.map_apply, tsum_eq_single Mᵀ]
  · rw [ite_eq_left (Matrix.transpose_transpose M).symm, lowRankBallPMF_apply,
      lowRankBallPMF_apply]
    have hmem : Mᵀ ∈ rankBall n n F r 0 ↔ M ∈ rankBall n n F r 0 := by simp [mem_rankBall]
    by_cases hM : M ∈ rankBall n n F r 0
    · rw [ite_eq_left (hmem.mpr hM), ite_eq_left hM]
    · rw [ite_eq_right (mt hmem.mp hM), ite_eq_right hM]
  · intro A hA; simp [show M ≠ Aᵀ from fun h ↦ hA (by rw [h, Matrix.transpose_transpose])]

private lemma uploadProjTvDist_colSubmatrix_eq_rowSubmatrix {n : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) :
    uploadProjTvDist (colSubmatrix T) pA pR =
      uploadProjTvDist (rowSubmatrix T)
        (pA.map Matrix.transpose) (pR.map Matrix.transpose) := by
  classical
  let eTrans : Matrix (Fin n) (Fin n) F ≃ Matrix (Fin n) (Fin n) F :=
    ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  let eSubTrans : Matrix (Fin n) T F ≃ Matrix T (Fin n) F :=
    ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  have hmap_apply : ∀ (p : PMF (Matrix (Fin n) (Fin n) F)) (M : Matrix (Fin n) (Fin n) F),
      (p.map Matrix.transpose) Mᵀ = p M := fun p M ↦ by
    rw [PMF.map_apply, tsum_eq_single M]
    · simp
    · intro A hA; simp [show Mᵀ ≠ Aᵀ from fun h ↦ hA (Matrix.transpose_injective h).symm]
  have hcol_iff : ∀ (a : Matrix (Fin n) (Fin n) F) (mT : Matrix (Fin n) T F),
      colSubmatrix T a = mT ↔ rowSubmatrix T aᵀ = mTᵀ := fun a mT ↦ by
    rw [← transpose_colSubmatrix]; exact Matrix.transpose_injective.eq_iff.symm
  have hjoint : ∀ (mT : Matrix (Fin n) T F) (x : Matrix (Fin n) (Fin n) F),
      projUploadJointPMF (colSubmatrix T) pA pR (mT, x) =
        projUploadJointPMF (rowSubmatrix T) (pA.map Matrix.transpose) (pR.map Matrix.transpose)
          (mTᵀ, xᵀ) := fun mT x ↦ by
    rw [projUploadJointPMF_apply, projUploadJointPMF_apply, tsum_fintype, tsum_fintype]
    refine Fintype.sum_equiv eTrans _ _ fun a ↦ ?_
    dsimp only [eTrans, Equiv.coe_fn_mk]
    split_ifs with h1 h2 h2
    · rw [hmap_apply pA a, ← Matrix.transpose_sub, hmap_apply pR (x - a)]
    · exact absurd ((hcol_iff a mT).mp h1) h2
    · exact absurd ((hcol_iff a mT).mpr h2) h1
    · rfl
  have hprod : ∀ (mT : Matrix (Fin n) T F) (x : Matrix (Fin n) (Fin n) F),
      projUploadProdPMF (colSubmatrix T) pA pR (mT, x) =
        projUploadProdPMF (rowSubmatrix T) (pA.map Matrix.transpose) (pR.map Matrix.transpose)
          (mTᵀ, xᵀ) := fun mT x ↦ by
    rw [projUploadProdPMF_apply, projUploadProdPMF_apply]
    have hm1 : (pA.map (colSubmatrix T)) mT =
        ((pA.map Matrix.transpose).map (rowSubmatrix T)) mTᵀ := by
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Fintype.sum_equiv eTrans _ _ fun a ↦ ?_
      dsimp only [eTrans, Equiv.coe_fn_mk]
      have heq : (mT = colSubmatrix T a) ↔ (mTᵀ = rowSubmatrix T aᵀ) := by
        rw [eq_comm, hcol_iff a mT, eq_comm]
      split_ifs with h1 h2 h2
      · rw [hmap_apply pA a]
      · exact absurd (heq.mp h1) h2
      · exact absurd (heq.mpr h2) h1
      · rfl
    have hm2 : ((singleUploadJointPMF pA pR).map Prod.snd) x =
        ((singleUploadJointPMF (pA.map Matrix.transpose) (pR.map Matrix.transpose)).map Prod.snd)
          xᵀ := by
      have hsnd_eq : ∀ (qA qR : PMF (Matrix (Fin n) (Fin n) F)) (y : Matrix (Fin n) (Fin n) F),
          ((singleUploadJointPMF qA qR).map Prod.snd) y =
            ∑ a : Matrix (Fin n) (Fin n) F, qA a * qR (y - a) := fun qA qR y ↦ by
        rw [PMF.map_apply, _root_.tsum_prod']
        calc (∑' a : Matrix (Fin n) (Fin n) F, ∑' y' : Matrix (Fin n) (Fin n) F,
                @ite ℝ≥0∞ (y = y') (Classical.propDecidable _)
                  (singleUploadJointPMF qA qR (a, y')) 0)
            = ∑' a : Matrix (Fin n) (Fin n) F, qA a * qR (y - a) :=
              tsum_congr fun a ↦ (tsum_eq_single y fun y' hy' ↦ ite_eq_right (Ne.symm hy')).trans
                (by rw [ite_eq_left rfl, singleUploadJointPMF_apply])
          _ = ∑ a : Matrix (Fin n) (Fin n) F, qA a * qR (y - a) := tsum_fintype _
      rw [hsnd_eq pA pR x, hsnd_eq (pA.map Matrix.transpose) (pR.map Matrix.transpose) xᵀ]
      refine Fintype.sum_equiv eTrans _ _ fun a ↦ ?_
      dsimp only [eTrans, Equiv.coe_fn_mk]
      rw [hmap_apply pA a, ← Matrix.transpose_sub, hmap_apply pR (x - a)]
    rw [hm1, hm2]
  rw [uploadProjTvDist_def, uploadProjTvDist_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodCongr eSubTrans eTrans) _ _ fun ⟨mT, x⟩ ↦ ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply, eSubTrans, eTrans, Equiv.coe_fn_mk]
  rw [hjoint mT x, hprod mT x]

/-- **Theorem 3 (`\label{thm:rows}`, Low-Rank Factors columns)**: For $1 \le r < n$ and
$T \subseteq [n]$ with $|T| \le r$, when $A$ is uniform over $F^{n \times n}$ and $R$ is sampled via
`lowRankFactorsPMF n n F r`, the upload satisfies $\varepsilon$-approximate $T$-individual security
for columns with $\varepsilon = \frac{q^{|T| - r}}{q - 1}$, where $q = |F|$. -/
theorem approxIndividualSecurity_lowRankFactors_cols {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    SatisfiesApproxColIndividualSecurity n F T
      (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (lowRankFactorsPMF n n F r)
      ((Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1)) := by
  have hrow := approxIndividualSecurity_lowRankFactors_rows (F := F) n r hr1 hrn T hT
  rw [satisfiesApproxRowIndividualSecurity_iff] at hrow
  rw [satisfiesApproxColIndividualSecurity_iff,
    uploadProjTvDist_colSubmatrix_eq_rowSubmatrix (n := n) (F := F) T,
    map_transpose_uniformFintype, map_transpose_lowRankFactorsPMF]
  exact hrow

/-- **Theorem 3 (`\label{thm:rows}`, Low-Rank Ball columns)**: For $1 \le r < n$ and
$T \subseteq [n]$ with $|T| \le r$, when $A$ is uniform over $F^{n \times n}$ and $R$ is sampled via
`lowRankBallPMF n n F r`, the upload satisfies $\varepsilon$-approximate $T$-individual security
for columns with $\varepsilon = \frac{q^{|T| - r}}{q - 1} + \beta_{n,r}$, where $q = |F|$ and
$\beta_{n,r} = \mathrm{lowRankBallSubrankProb}\ n\ r\ F$. -/
theorem approxIndividualSecurity_lowRankBall_cols {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    SatisfiesApproxColIndividualSecurity n F T
      (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (lowRankBallPMF n n F r)
      ((Fintype.card F : ℝ) ^ ((T.card : ℤ) - (r : ℤ)) / ((Fintype.card F : ℝ) - 1) +
        lowRankBallSubrankProb n r F) := by
  have hrow := approxIndividualSecurity_lowRankBall_rows (F := F) n r hr1 hrn T hT
  rw [satisfiesApproxRowIndividualSecurity_iff] at hrow
  rw [satisfiesApproxColIndividualSecurity_iff,
    uploadProjTvDist_colSubmatrix_eq_rowSubmatrix (n := n) (F := F) T,
    map_transpose_uniformFintype, map_transpose_lowRankBallPMF]
  exact hrow

end TheoremThree

/-! ### Section 2: Concrete Intended-Domain Witnesses over `ZMod 2` -/

section Witness

private lemma rankBallCount_three_zmod_two (k : ℕ) :
    ((rankBallCount 3 3 (ZMod 2) k : ℕ) : ℚ) =
      ∏ j ∈ Finset.range k, ((2 : ℚ) ^ 3 - (2 : ℚ) ^ j) ^ 2 / ((2 : ℚ) ^ k - (2 : ℚ) ^ j) := by
  rw [rankBallCount_def]
  have h := Matrix.card_rankFinset_fin_eq_prod_rat (F := ZMod 2) 3 k
  simpa [ZMod.card] using h

private lemma lowRankBallSubrankProb_three_two_zmod_two :
    lowRankBallSubrankProb 3 2 (ZMod 2) = 25 / 172 := by
  have hc0 : rankBallCount 3 3 (ZMod 2) 0 = 1 := by
    have h := rankBallCount_three_zmod_two 0; norm_num at h; exact_mod_cast h
  have hc1 : rankBallCount 3 3 (ZMod 2) 1 = 49 := by
    have h := rankBallCount_three_zmod_two 1
    norm_num [Finset.prod_range_succ] at h; exact_mod_cast h
  have hc2 : rankBallCount 3 3 (ZMod 2) 2 = 294 := by
    have h := rankBallCount_three_zmod_two 2
    norm_num [Finset.prod_range_succ] at h; exact_mod_cast h
  have hv1 : rankBallVolume 3 3 (ZMod 2) 1 = 50 := by
    rw [rankBallVolume_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
  have hv2 : rankBallVolume 3 3 (ZMod 2) 2 = 344 := by
    rw [rankBallVolume_eq_sum, Finset.sum_range_succ, ← rankBallVolume_eq_sum, hv1, hc2]
  rw [lowRankBallSubrankProb_of_pos 3 2 (ZMod 2) (by decide), hv1, hv2]
  norm_num

/-- Concrete intended-domain witness over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ for $n = 3$,
$r = 2$, and $T = \{0\}$: the Theorem 3 hypotheses hold non-vacuously, Low-Rank Factors
achieves $(1 / 2)$-approximate $T$-individual security for both rows and columns, and
Low-Rank Ball has subrank probability $\beta_{3,2} = 25 / 172$ and achieves
$(111 / 172)$-approximate $T$-individual security for both rows and columns. -/
theorem witness_approxIndividualSecurity_zmod_two :
    let T : Finset (Fin 3) := {0}
    let pA := PMF.uniformFintype (Matrix (Fin 3) (Fin 3) (ZMod 2))
    Nontrivial (ZMod 2) ∧ 1 ≤ 2 ∧ 2 < 3 ∧ T.card ≤ 2 ∧
      SatisfiesApproxRowIndividualSecurity 3 (ZMod 2) T pA
        (lowRankFactorsPMF 3 3 (ZMod 2) 2) (1 / 2) ∧
      SatisfiesApproxColIndividualSecurity 3 (ZMod 2) T pA
        (lowRankFactorsPMF 3 3 (ZMod 2) 2) (1 / 2) ∧
      lowRankBallSubrankProb 3 2 (ZMod 2) = 25 / 172 ∧
      SatisfiesApproxRowIndividualSecurity 3 (ZMod 2) T pA
        (lowRankBallPMF 3 3 (ZMod 2) 2) (111 / 172) ∧
      SatisfiesApproxColIndividualSecurity 3 (ZMod 2) T pA
        (lowRankBallPMF 3 3 (ZMod 2) 2) (111 / 172) := by
  intro T pA
  have hT_card : T.card = 1 := Finset.card_singleton 0
  have hbound_fac :
      ((Fintype.card (ZMod 2) : ℝ) ^ ((T.card : ℤ) - ((2 : ℕ) : ℤ)) /
        ((Fintype.card (ZMod 2) : ℝ) - 1)) = 1 / 2 := by
    rw [ZMod.card, hT_card]; norm_num
  have hbound_ball :
      ((Fintype.card (ZMod 2) : ℝ) ^ ((T.card : ℤ) - ((2 : ℕ) : ℤ)) /
        ((Fintype.card (ZMod 2) : ℝ) - 1) + lowRankBallSubrankProb 3 2 (ZMod 2)) = 111 / 172 := by
    rw [hbound_fac, lowRankBallSubrankProb_three_two_zmod_two]; norm_num
  have h1 := approxIndividualSecurity_lowRankFactors_rows (F := ZMod 2) 3 2
    (by decide) (by decide) T (by decide)
  rw [hbound_fac] at h1
  have h2 := approxIndividualSecurity_lowRankFactors_cols (F := ZMod 2) 3 2
    (by decide) (by decide) T (by decide)
  rw [hbound_fac] at h2
  have h3 := approxIndividualSecurity_lowRankBall_rows (F := ZMod 2) 3 2
    (by decide) (by decide) T (by decide)
  rw [hbound_ball] at h3
  have h4 := approxIndividualSecurity_lowRankBall_cols (F := ZMod 2) 3 2
    (by decide) (by decide) T (by decide)
  rw [hbound_ball] at h4
  exact ⟨inferInstance, by decide, by decide, by decide, h1, h2,
    lowRankBallSubrankProb_three_two_zmod_two, h3, h4⟩

/-- Concrete witness for exact individual security (`SatisfiesRowIndividualSecurity` and
`SatisfiesColIndividualSecurity`) when $T = \emptyset$ over $\mathrm{ZMod}\ 2$ ($n = 3$,
$r = 2$). -/
theorem witness_exactIndividualSecurity_empty_zmod_two :
    let pA := PMF.uniformFintype (Matrix (Fin 3) (Fin 3) (ZMod 2))
    SatisfiesRowIndividualSecurity 3 (ZMod 2) ∅ pA (lowRankFactorsPMF 3 3 (ZMod 2) 2) ∧
      SatisfiesColIndividualSecurity 3 (ZMod 2) ∅ pA (lowRankFactorsPMF 3 3 (ZMod 2) 2) := by
  intro pA
  have htv_row : uploadProjTvDist (rowSubmatrix (∅ : Finset (Fin 3))) pA
      (lowRankFactorsPMF 3 3 (ZMod 2) 2) ≤ 0 := by
    have hle := uploadProjTvDist_lowRankFactors_rows_le (F := ZMod 2) 3 2 ∅ (by decide)
    simpa [fullRowRankProb_def] using hle
  have happrox_row : SatisfiesApproxRowIndividualSecurity 3 (ZMod 2) ∅ pA
      (lowRankFactorsPMF 3 3 (ZMod 2) 2) 0 := ⟨le_rfl, htv_row⟩
  have htv_col : uploadProjTvDist (colSubmatrix (∅ : Finset (Fin 3))) pA
      (lowRankFactorsPMF 3 3 (ZMod 2) 2) ≤ 0 := by
    rw [uploadProjTvDist_colSubmatrix_eq_rowSubmatrix, map_transpose_uniformFintype,
      map_transpose_lowRankFactorsPMF]
    exact htv_row
  have happrox_col : SatisfiesApproxColIndividualSecurity 3 (ZMod 2) ∅ pA
      (lowRankFactorsPMF 3 3 (ZMod 2) 2) 0 := ⟨le_rfl, htv_col⟩
  exact ⟨(satisfiesApproxIndividualSecurity_zero_iff _ _ _).mp happrox_row,
    (satisfiesApproxIndividualSecurity_zero_iff _ _ _).mp happrox_col⟩

end Witness

end

end Papers.arxiv_2609_18876
