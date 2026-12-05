module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "CORAL: Constrained Oblique Rotation with Anchored Loadings for
   Fidelity-Constrained Decorrelation", arXiv:2608.15319, https://arxiv.org/abs/2608.15319.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lawrence V. Fulton, Christopher P. Fulton,
Arvind Sharma, and Aleksandar Tomić, "CORAL: Constrained Oblique Rotation with Anchored Loadings
for Fidelity-Constrained Decorrelation", arXiv:2608.15319 (v1), https://arxiv.org/abs/2608.15319.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2608.15319/README.md.
-/

public import Papers.arxiv_2608_15319.ExactTheory
public import Papers.arxiv_2608_15319.SupportTheory

/-!
# Support-Restriction Ablation, Dimension Diagnostics, and Rescaling (`arXiv:2608.15319v1`)

Lean 4 formalization of the correlation-threshold support specification, dimension-count
diagnostics, sparse-PCA unit-variance column rescaling, and support-restriction separation
witnesses from Sections 4.1, 5.3, and Appendix B of Lawrence V. Fulton, Christopher P. Fulton,
Arvind Sharma, and Aleksandar Tomić, *CORAL: Constrained Oblique Rotation with Anchored Loadings
for Fidelity-Constrained Decorrelation* (`arXiv:2608.15319v1`,
`sn-article.tex`).

## Main declarations

- **Correlation-threshold support and dimension-count diagnostics (Sections 4.1 & 5.3)**:
  `Papers.«arxiv-2608.15319».corrThresholdSupport`,
  `Papers.«arxiv-2608.15319».hasDiagSupport_corrThresholdSupport`,
  `Papers.«arxiv-2608.15319».hasAllowedEntryPerCol_corrThresholdSupport`,
  `Papers.«arxiv-2608.15319».corrThresholdSupport_antitone`,
  `Papers.«arxiv-2608.15319».orthDimCount`,
  `Papers.«arxiv-2608.15319».symmEqCount`,
  `Papers.«arxiv-2608.15319».directedOffDiagCount`,
  `Papers.«arxiv-2608.15319».two_mul_orthDimCount`,
  `Papers.«arxiv-2608.15319».orthDimCount_add_symmEqCount`, and
  `Papers.«arxiv-2608.15319».ablation_p18_dimension_counts`.
- **Sparse PCA columnwise $R$-unit-variance rescaling (`sn-article.tex:1076, 1188`)**:
  `Papers.«arxiv-2608.15319».colRescale`,
  `Papers.«arxiv-2608.15319».colRescale_col`,
  `Papers.«arxiv-2608.15319».respectsSupport_colRescale`,
  `Papers.«arxiv-2608.15319».hasUnitTransformedVar_colRescale`,
  `Papers.«arxiv-2608.15319».hasUnitTransformedVar_colRescale_of_posDef`, and
  `Papers.«arxiv-2608.15319».colRescale_mem_supportFeasibleSet_of_posDef`.
- **Intended-domain support witnesses**:
  `Papers.«arxiv-2608.15319».corrThresholdSupport_coralWitnessCorr_four_fifths`,
  `Papers.«arxiv-2608.15319».corrThresholdSupport_coralWitnessCorr_one_half`,
  `Papers.«arxiv-2608.15319».supportDelta2_coralWitnessCorr_diag`,
  `Papers.«arxiv-2608.15319».supportDeltaInf_coralWitnessCorr_diag`,
  `Papers.«arxiv-2608.15319».not_exists_orthogonal_respectsSupport_coralWitnessCorr_diag`,
  `Papers.«arxiv-2608.15319».supportDelta2_coralWitnessCorr_univ`,
  `Papers.«arxiv-2608.15319».supportDeltaInf_coralWitnessCorr_univ`,
  `Papers.«arxiv-2608.15319».special_alignment_support_zero_floor_witness`
  (`sn-article.tex:893, 1028`), and
  `Papers.«arxiv-2608.15319».support_delta2_vs_deltaInf_reversal_witness`
  (`sn-article.tex:1052–1054`).

## Source correspondence

- `arXiv:2608.15319v1` (`sn-article.tex`):
  - Section 4.1 (`\label{sec:simulation}`, lines 891–893):
    `Papers.«arxiv-2608.15319».corrThresholdSupport`,
    `Papers.«arxiv-2608.15319».ablation_p18_dimension_counts`,
    `Papers.«arxiv-2608.15319».special_alignment_support_zero_floor_witness`.
  - Section 5.3 (`\label{sec:support-results}`, lines 1026–1091) & Appendix B (line 1188):
    `Papers.«arxiv-2608.15319».support_delta2_vs_deltaInf_reversal_witness`,
    `Papers.«arxiv-2608.15319».colRescale`.

-/

public section

namespace Papers.arxiv_2608_15319

open Matrix
open scoped Matrix

/-! ### Sections 4.1 & 5.3: Correlation-threshold support and dimension-count diagnostics -/

section AblationDiagnostics

/-- The correlation-threshold support pattern from Section 4.1: all diagonal entries `(i, i)` are
retained, and an off-diagonal entry `(i, j)` is allowed whenever `|R i j| > τ`. -/
def corrThresholdSupport {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (τ : ℝ) :
    Set (Fin p × Fin p) :=
  {ij | ij.1 = ij.2 ∨ τ < |R ij.1 ij.2|}

/-- Definitional equation for `Papers.«arxiv-2608.15319».corrThresholdSupport`. -/
theorem corrThresholdSupport_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (τ : ℝ) :
    corrThresholdSupport R τ = {ij | ij.1 = ij.2 ∨ τ < |R ij.1 ij.2|} := by
  rw [corrThresholdSupport]

@[simp, grind =]
theorem mem_corrThresholdSupport_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} {τ : ℝ}
    {i j : Fin p} :
    (i, j) ∈ corrThresholdSupport R τ ↔ i = j ∨ τ < |R i j| := by
  rw [corrThresholdSupport_def]
  exact Iff.rfl

/-- Every correlation-threshold support pattern retains the full diagonal. -/
theorem hasDiagSupport_corrThresholdSupport {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (τ : ℝ) :
    HasDiagSupport (corrThresholdSupport R τ) :=
  hasDiagSupport_iff.mpr fun _ ↦ mem_corrThresholdSupport_iff.mpr (Or.inl rfl)

/-- Every correlation-threshold support pattern has at least one allowed entry per column. -/
theorem hasAllowedEntryPerCol_corrThresholdSupport {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (τ : ℝ) :
    HasAllowedEntryPerCol (corrThresholdSupport R τ) :=
  (hasDiagSupport_corrThresholdSupport R τ).hasAllowedEntryPerCol

/-- Increasing the correlation threshold `τ` shrinks the allowed support set. -/
theorem corrThresholdSupport_antitone {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) :
    corrThresholdSupport R τ₂ ⊆ corrThresholdSupport R τ₁ := fun ⟨_, _⟩ h ↦ by
  rw [mem_corrThresholdSupport_iff] at h ⊢
  exact h.elim Or.inl fun hlt ↦ Or.inr (lt_of_le_of_lt hτ hlt)

/-- Number of rotational degrees of freedom `\dim O(p) = p(p - 1) / 2` in the exact-decorrelator
family `R^{-1/2} O(p)`. -/
def orthDimCount (p : ℕ) : ℕ :=
  p * (p - 1) / 2

/-- Definitional equation for `Papers.«arxiv-2608.15319».orthDimCount`. -/
theorem orthDimCount_def (p : ℕ) : orthDimCount p = p * (p - 1) / 2 := by
  rw [orthDimCount]

/-- Number of independent symmetric scalar equations `p(p + 1) / 2` imposed by exact decorrelation
`Tᵀ * R * T = 1`. -/
def symmEqCount (p : ℕ) : ℕ :=
  p * (p + 1) / 2

/-- Definitional equation for `Papers.«arxiv-2608.15319».symmEqCount`. -/
theorem symmEqCount_def (p : ℕ) : symmEqCount p = p * (p + 1) / 2 := by
  rw [symmEqCount]

/-- Number of directed off-diagonal entries `p(p - 1)` in a `p × p` transformation matrix. -/
def directedOffDiagCount (p : ℕ) : ℕ :=
  p * (p - 1)

/-- Definitional equation for `Papers.«arxiv-2608.15319».directedOffDiagCount`. -/
theorem directedOffDiagCount_def (p : ℕ) : directedOffDiagCount p = p * (p - 1) := by
  rw [directedOffDiagCount]

/-- The number of directed off-diagonal entries is twice the orthogonal group dimension
`\dim O(p) = p(p - 1) / 2`. -/
theorem two_mul_orthDimCount (p : ℕ) : 2 * orthDimCount p = directedOffDiagCount p := by
  rw [orthDimCount_def, directedOffDiagCount_def]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd

/-- The orthogonal group dimension `p(p - 1) / 2` and the number of independent symmetric equations
`p(p + 1) / 2` sum to the total number of matrix entries `p^2`. -/
theorem orthDimCount_add_symmEqCount (p : ℕ) : orthDimCount p + symmEqCount p = p * p := by
  have h1 : 2 * orthDimCount p = p * (p - 1) := two_mul_orthDimCount p
  have h2 : 2 * symmEqCount p = p * (p + 1) := by
    rw [symmEqCount_def]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self p).two_dvd
  rcases p with _ | p
  · simp [orthDimCount_def, symmEqCount_def]
  · have hsum : 2 * (orthDimCount (p + 1) + symmEqCount (p + 1)) = 2 * ((p + 1) * (p + 1)) := by
      calc 2 * (orthDimCount (p + 1) + symmEqCount (p + 1))
        _ = 2 * orthDimCount (p + 1) + 2 * symmEqCount (p + 1) := by ring
        _ = (p + 1) * p + (p + 1) * (p + 2) := by rw [h1, h2]; rfl
        _ = 2 * ((p + 1) * (p + 1)) := by ring
    omega

/-- Verification of the Section 4.1 / Section 5.3 support-restriction dimension-count diagnostics
for `p = 18`:
- `\dim O(18) = 153` rotational degrees of freedom,
- `171` independent symmetric equations in `Tᵀ * R * T = 1`,
- `306` directed off-diagonal entries,
- `18` diagonal entries plus `92` allowed off-diagonal entries yield `110` free coefficients and
  `214` structural zeros,
- `110 < 171` (fewer free coefficients than exact-decorrelation equations) and `153 < 214`
  (more structural zeros than rotational degrees of freedom). -/
theorem ablation_p18_dimension_counts :
    orthDimCount 18 = 153 ∧
    symmEqCount 18 = 171 ∧
    directedOffDiagCount 18 = 306 ∧
    18 + 92 = 110 ∧
    18 * 18 - 110 = 214 ∧
    110 < symmEqCount 18 ∧
    orthDimCount 18 < 214 := by
  rw [orthDimCount_def, symmEqCount_def, directedOffDiagCount_def]
  decide

end AblationDiagnostics

/-! ### Sparse PCA columnwise $R$-unit-variance rescaling (`sn-article.tex:1076, 1188`) -/

section ColumnRescaling

/-- Columnwise $R$-unit-variance rescaling `t_j ↦ (t_jᵀ R t_j)^{-1/2} t_j` normalizing nonzero
columns to unit $R$-metric variance. -/
noncomputable def colRescale {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  T * Matrix.diagonal fun j ↦ (Real.sqrt (coralTransformedVar R T j))⁻¹

/-- Definitional equation for `Papers.«arxiv-2608.15319».colRescale`. -/
theorem colRescale_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    colRescale R T = T * Matrix.diagonal fun j ↦ (Real.sqrt (coralTransformedVar R T j))⁻¹ := by
  rw [colRescale]

@[simp, grind =]
theorem colRescale_apply {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    colRescale R T i j = T i j * (Real.sqrt (coralTransformedVar R T j))⁻¹ := by
  rw [colRescale_def, Matrix.mul_diagonal]

/-- Each column of `colRescale R T` is a scalar multiple of the corresponding column of `T`. -/
theorem colRescale_col {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    (colRescale R T).col j = (Real.sqrt (coralTransformedVar R T j))⁻¹ • T.col j := by
  ext i
  simp [colRescale_apply, mul_comm]

/-- Columnwise rescaling preserves any support constraint `Ω`. -/
theorem respectsSupport_colRescale {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    {Ω : Set (Fin p × Fin p)} (hT : RespectsSupport Ω T) :
    RespectsSupport Ω (colRescale R T) := by
  rw [respectsSupport_iff] at hT ⊢
  intro i j hij
  rw [colRescale_apply, hT i j hij, zero_mul]

/-- When every column has strictly positive $R$-variance `0 < t_jᵀ R t_j`, `colRescale R T`
satisfies the unit transformed-variance condition `HasUnitTransformedVar R`. -/
theorem hasUnitTransformedVar_colRescale {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hpos : ∀ j : Fin p, 0 < coralTransformedVar R T j) :
    HasUnitTransformedVar R (colRescale R T) := by
  rw [hasUnitTransformedVar_def]
  intro j
  have hv := hpos j
  have hsqrt_ne : Real.sqrt (coralTransformedVar R T j) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [colRescale_col, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← coralTransformedVar_def]
  calc (Real.sqrt (coralTransformedVar R T j))⁻¹ *
        ((Real.sqrt (coralTransformedVar R T j))⁻¹ * coralTransformedVar R T j)
    _ = ((Real.sqrt (coralTransformedVar R T j)) ^ 2)⁻¹ * coralTransformedVar R T j := by ring
    _ = (coralTransformedVar R T j)⁻¹ * coralTransformedVar R T j := by
      rw [Real.sq_sqrt hv.le]
    _ = 1 := inv_mul_cancel₀ hv.ne'

/-- For positive-definite `R`, if every column of `T` is nonzero, then `colRescale R T` satisfies
`HasUnitTransformedVar R`. -/
theorem hasUnitTransformedVar_colRescale_of_posDef {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (hne : ∀ j : Fin p, T.col j ≠ 0) :
    HasUnitTransformedVar R (colRescale R T) := by
  refine hasUnitTransformedVar_colRescale fun j ↦ ?_
  rw [coralTransformedVar_def]
  simpa [star_trivial] using hR.dotProduct_mulVec_pos (hne j)

/-- For positive-definite `R`, any support-respecting `T` with nonzero columns maps under
`colRescale R` into the support-constrained feasible set `supportFeasibleSet R Ω`. -/
theorem colRescale_mem_supportFeasibleSet_of_posDef {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    {Ω : Set (Fin p × Fin p)} (hR : R.PosDef) (hne : ∀ j : Fin p, T.col j ≠ 0)
    (hsupp : RespectsSupport Ω T) :
    colRescale R T ∈ supportFeasibleSet R Ω :=
  mem_supportFeasibleSet_iff.mpr
    ⟨hasUnitTransformedVar_colRescale_of_posDef hR hne, respectsSupport_colRescale hsupp⟩

/-- Rescaling a matrix already satisfying `HasUnitTransformedVar R T` leaves it unchanged. -/
theorem colRescale_eq_self_of_hasUnitTransformedVar {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hT : HasUnitTransformedVar R T) :
    colRescale R T = T := by
  rw [hasUnitTransformedVar_def] at hT
  ext i j
  rw [colRescale_apply, coralTransformedVar_def, hT j, Real.sqrt_one, inv_one, mul_one]

end ColumnRescaling

/-! ### Concrete intended-domain support witnesses (`Fin 2` and `Fin 3`) -/

section Witnesses

/-- At threshold `τ = 4 / 5` (above the off-diagonal correlation `3 / 5`), the correlation-threshold
support of `coralWitnessCorr` reduces to the diagonal support `{ij | ij.1 = ij.2}`. -/
theorem corrThresholdSupport_coralWitnessCorr_four_fifths :
    corrThresholdSupport coralWitnessCorr (4 / 5) = {ij : Fin 2 × Fin 2 | ij.1 = ij.2} := by
  ext ⟨i, j⟩
  rw [mem_corrThresholdSupport_iff]
  change (i = j ∨ (4 / 5 : ℝ) < |coralWitnessCorr i j|) ↔ i = j
  rw [coralWitnessCorr_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, false_or, iff_false, not_lt]
    norm_num

/-- At threshold `τ = 1 / 2` (below the off-diagonal correlation `3 / 5`), the correlation-threshold
support of `coralWitnessCorr` is the full support `Set.univ`. -/
theorem corrThresholdSupport_coralWitnessCorr_one_half :
    corrThresholdSupport coralWitnessCorr (1 / 2) = Set.univ := by
  ext ⟨i, j⟩
  rw [mem_corrThresholdSupport_iff]
  simp only [Set.mem_univ, iff_true, coralWitnessCorr_apply]
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    simp only [hij, ↓reduceIte]
    norm_num

private lemma coralWitnessCorr_diag_support_offDiag_sq_and_abs
    {T : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T ∈ supportFeasibleSet coralWitnessCorr {ij : Fin 2 × Fin 2 | ij.1 = ij.2}) :
    (T.col 0 ⬝ᵥ coralWitnessCorr *ᵥ T.col 1) ^ 2 = 9 / 25 ∧
    |T.col 0 ⬝ᵥ coralWitnessCorr *ᵥ T.col 1| = 3 / 5 := by
  rw [mem_supportFeasibleSet_iff, hasUnitTransformedVar_def, respectsSupport_iff] at hT
  have h01 : T 0 1 = 0 := hT.2 0 1 (by decide)
  have h10 : T 1 0 = 0 := hT.2 1 0 (by decide)
  have hvar0 : (T 0 0) ^ 2 = 1 := by
    have h0 := hT.1 0
    simp only [dotProduct, mulVec, Fin.sum_univ_two, col_apply, coralWitnessCorr_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, h10] at h0
    linarith
  have hvar1 : (T 1 1) ^ 2 = 1 := by
    have h1 := hT.1 1
    simp only [dotProduct, mulVec, Fin.sum_univ_two, col_apply, coralWitnessCorr_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, h01] at h1
    linarith
  have hcov : T.col 0 ⬝ᵥ coralWitnessCorr *ᵥ T.col 1 = (3 / 5 : ℝ) * (T 0 0 * T 1 1) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, col_apply, coralWitnessCorr_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, h01, h10]
    ring
  have hsq : (T.col 0 ⬝ᵥ coralWitnessCorr *ᵥ T.col 1) ^ 2 = 9 / 25 := by
    rw [hcov]
    calc ((3 / 5 : ℝ) * (T 0 0 * T 1 1)) ^ 2
      _ = (9 / 25 : ℝ) * (T 0 0) ^ 2 * (T 1 1) ^ 2 := by ring
      _ = 9 / 25 := by rw [hvar0, hvar1]; ring
  have habs : |T.col 0 ⬝ᵥ coralWitnessCorr *ᵥ T.col 1| = 3 / 5 := by
    have hsq_abs : |T.col 0 ⬝ᵥ coralWitnessCorr *ᵥ T.col 1| ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [sq_abs, hsq]
      norm_num
    nlinarith [abs_nonneg (T.col 0 ⬝ᵥ coralWitnessCorr *ᵥ T.col 1)]
  exact ⟨hsq, habs⟩

private lemma fin2_strictUpperPairs_eq_singleton :
    (Finset.univ : Finset {x : Fin 2 × Fin 2 // x.1 < x.2}) = {⟨(0, 1), by decide⟩} := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, true_iff]
  fin_cases i <;> fin_cases j <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd hij (by decide)

private lemma fin3_strictUpperPairs_eq :
    (Finset.univ : Finset {x : Fin 3 × Fin 3 // x.1 < x.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
    Prod.mk.injEq, true_iff]
  fin_cases i <;> fin_cases j <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | exact absurd hij (by decide)

/-- Every matrix `T` in the diagonal-support feasible set of `coralWitnessCorr` has squared
decorrelation residual `9 / 25`. -/
theorem coralSquaredDecorrelation_coralWitnessCorr_of_mem_diag_support
    {T : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T ∈ supportFeasibleSet coralWitnessCorr {ij : Fin 2 × Fin 2 | ij.1 = ij.2}) :
    coralSquaredDecorrelation coralWitnessCorr T = 9 / 25 := by
  rw [coralSquaredDecorrelation_def, fin2_strictUpperPairs_eq_singleton, Finset.sum_singleton]
  exact (coralWitnessCorr_diag_support_offDiag_sq_and_abs hT).1

/-- Every matrix `T` in the diagonal-support feasible set of `coralWitnessCorr` has worst-pair
off-diagonal residual `3 / 5`. -/
theorem coralMaxOffDiag_coralWitnessCorr_of_mem_diag_support
    {T : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T ∈ supportFeasibleSet coralWitnessCorr {ij : Fin 2 × Fin 2 | ij.1 = ij.2}) :
    coralMaxOffDiag coralWitnessCorr T = 3 / 5 := by
  rw [coralMaxOffDiag_eq_sup' (by decide) coralWitnessCorr T]
  simp only [fin2_strictUpperPairs_eq_singleton, Finset.sup'_singleton]
  exact (coralWitnessCorr_diag_support_offDiag_sq_and_abs hT).2

/-- On `coralWitnessCorr`, restricting support to the diagonal `{ij | ij.1 = ij.2}` induces a
strictly positive squared-decorrelation floor `\delta_{2,\Omega}(R) = 9 / 25`. -/
theorem supportDelta2_coralWitnessCorr_diag :
    supportDelta2 coralWitnessCorr {ij : Fin 2 × Fin 2 | ij.1 = ij.2} = 9 / 25 := by
  obtain ⟨T, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDelta2
    coralWitnessCorr_posDef (hasAllowedEntryPerCol_diag 2)
  rw [← hTeq, coralSquaredDecorrelation_coralWitnessCorr_of_mem_diag_support hT]

/-- On `coralWitnessCorr`, restricting support to the diagonal `{ij | ij.1 = ij.2}` induces a
strictly positive worst-pair residual floor `\delta_{\infty,\Omega}(R) = 3 / 5`. -/
theorem supportDeltaInf_coralWitnessCorr_diag :
    supportDeltaInf coralWitnessCorr {ij : Fin 2 × Fin 2 | ij.1 = ij.2} = 3 / 5 := by
  obtain ⟨T, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDeltaInf
    coralWitnessCorr_posDef (hasAllowedEntryPerCol_diag 2)
  rw [← hTeq, coralMaxOffDiag_coralWitnessCorr_of_mem_diag_support hT]

/-- No orthogonal matrix `Q ∈ O(2)` produces an exact decorrelator `R^{-1/2} Q` of
`coralWitnessCorr` that respects the diagonal support `{ij | ij.1 = ij.2}`. -/
theorem not_exists_orthogonal_respectsSupport_coralWitnessCorr_diag :
    ¬ ∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      RespectsSupport {ij : Fin 2 × Fin 2 | ij.1 = ij.2}
        (posDefInvSqrt coralWitnessCorr * Q) := by
  rw [← supportDelta2_eq_zero_iff_exists_orthogonal_respectsSupport coralWitnessCorr_posDef
    (hasAllowedEntryPerCol_diag 2), supportDelta2_coralWitnessCorr_diag]
  norm_num

/-- Under the full support `Set.univ` (matching `corrThresholdSupport coralWitnessCorr (1 / 2)`),
the squared-decorrelation support floor of `coralWitnessCorr` vanishes. -/
theorem supportDelta2_coralWitnessCorr_univ :
    supportDelta2 coralWitnessCorr Set.univ = 0 :=
  supportDelta2_univ coralWitnessCorr_posDef

/-- Under the full support `Set.univ` (matching `corrThresholdSupport coralWitnessCorr (1 / 2)`),
the worst-pair support floor of `coralWitnessCorr` vanishes. -/
theorem supportDeltaInf_coralWitnessCorr_univ :
    supportDeltaInf coralWitnessCorr Set.univ = 0 :=
  supportDeltaInf_univ coralWitnessCorr_posDef

private lemma blockDiagOne_coralWitnessCorr_apply (i j : Fin 3) :
    Matrix.blockDiagOne 1 coralWitnessCorr i j =
      if i = j then (1 : ℝ) else if i.1 < 2 ∧ j.1 < 2 then 3 / 5 else 0 := by
  fin_cases i <;> fin_cases j
  · exact (Matrix.blockDiagOne_apply_castAdd_castAdd coralWitnessCorr 0 0).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_castAdd_castAdd coralWitnessCorr 0 1).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_castAdd_natAdd coralWitnessCorr 0 0).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_castAdd_castAdd coralWitnessCorr 1 0).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_castAdd_castAdd coralWitnessCorr 1 1).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_castAdd_natAdd coralWitnessCorr 1 0).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_natAdd_castAdd coralWitnessCorr 0 0).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_natAdd_castAdd coralWitnessCorr 0 1).trans (by simp)
  · exact (Matrix.blockDiagOne_apply_natAdd_natAdd coralWitnessCorr 0 0).trans (by simp)

/-- Special-alignment witness (`sn-article.tex:893, 1028`): on `R = blockDiagOne 1 coralWitnessCorr`
and `Ω = corrThresholdSupport R (1 / 2)`, `Ω` has only `5 < symmEqCount 3 = 6` allowed entries
and `4 > orthDimCount 3 = 3` structural zeros, yet ZCA (`Q = 1`) respects `Ω`, so
`supportDelta2 R Ω = 0` and `supportDeltaInf R Ω = 0`. -/
theorem special_alignment_support_zero_floor_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.blockDiagOne 1 coralWitnessCorr
    let Ω : Set (Fin 3 × Fin 3) := corrThresholdSupport R (1 / 2)
    R.PosDef ∧ R.IsStandardized ∧
      5 < symmEqCount 3 ∧ orthDimCount 3 < 4 ∧
      (∀ i j : Fin 3, (i, j) ∈ Ω ↔ i = j ∨ (i.1 < 2 ∧ j.1 < 2)) ∧
      RespectsSupport Ω (posDefInvSqrt R * 1) ∧
      supportDelta2 R Ω = 0 ∧ supportDeltaInf R Ω = 0 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.blockDiagOne 1 coralWitnessCorr
  let Ω : Set (Fin 3 × Fin 3) := corrThresholdSupport R (1 / 2)
  have hR_pd : R.PosDef := posDef_blockDiagOne coralWitnessCorr_posDef
  have hR_std : R.IsStandardized :=
    Matrix.blockDiagOne_isStandardized coralWitnessCorr_isStandardized
  have hΩ_iff : ∀ i j : Fin 3, (i, j) ∈ Ω ↔ i = j ∨ (i.1 < 2 ∧ j.1 < 2) := by
    intro i j
    rw [mem_corrThresholdSupport_iff]
    change (i = j ∨ (1 / 2 : ℝ) < |Matrix.blockDiagOne 1 coralWitnessCorr i j|) ↔
      i = j ∨ (i.1 < 2 ∧ j.1 < 2)
    rw [blockDiagOne_coralWitnessCorr_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hsupp : RespectsSupport Ω (posDefInvSqrt R * 1) := by
    rw [mul_one, respectsSupport_iff]
    intro i j hij
    have hinv : posDefInvSqrt R = Matrix.blockDiagOne 1 (posDefInvSqrt coralWitnessCorr) :=
      posDefInvSqrt_blockDiagOne coralWitnessCorr_posDef
    rw [hΩ_iff] at hij
    rw [hinv]
    induction i using Fin.addCases (m := 2) (n := 1) with
    | left i =>
      induction j using Fin.addCases (m := 2) (n := 1) with
      | left j => exact False.elim (hij (Or.inr ⟨i.isLt, j.isLt⟩))
      | right j => exact Matrix.blockDiagOne_apply_castAdd_natAdd _ i j
    | right i =>
      induction j using Fin.addCases (m := 2) (n := 1) with
      | left j => exact Matrix.blockDiagOne_apply_natAdd_castAdd _ i j
      | right j =>
        exact False.elim (hij (Or.inl (congrArg (Fin.natAdd 2) (Subsingleton.elim i j))))
  have hd2 : supportDelta2 R Ω = 0 :=
    (supportDelta2_eq_zero_iff_exists_orthogonal_respectsSupport hR_pd
      (hasAllowedEntryPerCol_corrThresholdSupport R (1 / 2))).mpr
      ⟨1, (Matrix.orthogonalGroup (Fin 3) ℝ).one_mem, hsupp⟩
  have hdinf : supportDeltaInf R Ω = 0 :=
    (supportDelta2_eq_zero_iff_supportDeltaInf_eq_zero hR_pd
      (hasAllowedEntryPerCol_corrThresholdSupport R (1 / 2))).mp hd2
  refine ⟨hR_pd, hR_std, ?_, ?_, hΩ_iff, hsupp, hd2, hdinf⟩
  · rw [symmEqCount_def]; decide
  · rw [orthDimCount_def]; decide

/-- Criterion-divergence witness under exact support (`sn-article.tex:1052–1054`): on
`R = 1 : Matrix (Fin 3) (Fin 3) ℝ` with upper-row/diagonal support
`Ω = {ij | ij.1 = ij.2 ∨ ij.1 = 0}`,
there exist `T₁, T₂ ∈ supportFeasibleSet 1 Ω` such that `coralSquaredDecorrelation 1 T₁ <
coralSquaredDecorrelation 1 T₂` (`144 / 169 < 1056 / 625`) while
`coralMaxOffDiag 1 T₂ < coralMaxOffDiag 1 T₁` (`4 / 5 < 12 / 13`). -/
theorem support_delta2_vs_deltaInf_reversal_witness :
    let Ω : Set (Fin 3 × Fin 3) := {ij | ij.1 = ij.2 ∨ ij.1 = 0}
    ∃ T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ,
      T₁ ∈ supportFeasibleSet 1 Ω ∧ T₂ ∈ supportFeasibleSet 1 Ω ∧
      coralSquaredDecorrelation 1 T₁ < coralSquaredDecorrelation 1 T₂ ∧
      coralMaxOffDiag 1 T₂ < coralMaxOffDiag 1 T₁ := by
  let Ω : Set (Fin 3 × Fin 3) := {ij | ij.1 = ij.2 ∨ ij.1 = 0}
  let T₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 12 / 13 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 5 / 13  | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0       | 2, 2 => 1
  let T₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 4 / 5 | 0, 2 => 4 / 5
      | 1, 0 => 0 | 1, 1 => 3 / 5 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0     | 2, 2 => 3 / 5
  have hT₁_unit : HasUnitTransformedVar (1 : Matrix (Fin 3) (Fin 3) ℝ) T₁ := by
    rw [hasUnitTransformedVar_def]
    intro j
    fin_cases j <;> simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]; norm_num
  have hT₁_supp : RespectsSupport Ω T₁ := by
    rw [respectsSupport_iff]
    intro i j hij
    change ¬ (i = j ∨ i = 0) at hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [T₁]
  have hT₂_unit : HasUnitTransformedVar (1 : Matrix (Fin 3) (Fin 3) ℝ) T₂ := by
    rw [hasUnitTransformedVar_def]
    intro j
    fin_cases j <;> simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hT₂_supp : RespectsSupport Ω T₂ := by
    rw [respectsSupport_iff]
    intro i j hij
    change ¬ (i = j ∨ i = 0) at hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [T₂]
  have hT₁_01 : T₁.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₁.col 1 = 12 / 13 := by
    simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₁_02 : T₁.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₁.col 2 = 0 := by
    simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₁_12 : T₁.col 1 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₁.col 2 = 0 := by
    simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₂_01 : T₂.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₂.col 1 = 4 / 5 := by
    simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₂_02 : T₂.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₂.col 2 = 4 / 5 := by
    simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₂_12 : T₂.col 1 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₂.col 2 = 16 / 25 := by
    simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap]; norm_num
  have hd2_1 : coralSquaredDecorrelation 1 T₁ = 144 / 169 := by
    rw [coralSquaredDecorrelation_def, fin3_strictUpperPairs_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT₁_01, hT₁_02, hT₁_12]
    norm_num
  have hd2_2 : coralSquaredDecorrelation 1 T₂ = 1056 / 625 := by
    rw [coralSquaredDecorrelation_def, fin3_strictUpperPairs_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT₂_01, hT₂_02, hT₂_12]
    norm_num
  have hinf_1 : coralMaxOffDiag 1 T₁ = 12 / 13 := by
    refine le_antisymm (coralMaxOffDiag_le_iff.mpr ⟨by norm_num, fun i j hij ↦ ?_⟩) ?_
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]
      all_goals norm_num
    · calc (12 / 13 : ℝ)
        _ = |T₁.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₁.col 1| := by
          rw [hT₁_01]; norm_num
        _ ≤ coralMaxOffDiag 1 T₁ := abs_col_dotProduct_le_coralMaxOffDiag 1 T₁ (by decide)
  have hinf_2 : coralMaxOffDiag 1 T₂ = 4 / 5 := by
    refine le_antisymm (coralMaxOffDiag_le_iff.mpr ⟨by norm_num, fun i j hij ↦ ?_⟩) ?_
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap]
      all_goals norm_num
    · calc (4 / 5 : ℝ)
        _ = |T₂.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₂.col 1| := by
          rw [hT₂_01]; norm_num
        _ ≤ coralMaxOffDiag 1 T₂ := abs_col_dotProduct_le_coralMaxOffDiag 1 T₂ (by decide)
  refine ⟨T₁, T₂, mem_supportFeasibleSet_iff.mpr ⟨hT₁_unit, hT₁_supp⟩,
    mem_supportFeasibleSet_iff.mpr ⟨hT₂_unit, hT₂_supp⟩, ?_, ?_⟩
  · rw [hd2_1, hd2_2]; norm_num
  · rw [hinf_1, hinf_2]; norm_num

end Witnesses

end Papers.arxiv_2608_15319
