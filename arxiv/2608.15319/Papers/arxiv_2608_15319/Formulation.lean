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

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SampleSecondMoment

/-!
# CORAL Problem Setup, Data-Matrix Moments, and Exact Decorrelators

Formalization under standard Lean axioms of Section 2.1 (setup, sample data-matrix bridge, source
fidelity, and decorrelation criteria), Section 2.3 feasibility, and Section 3.1 (Proposition 1:
characterization of exact decorrelators) of Lawrence V. Fulton, Christopher P. Fulton, Arvind
Sharma, and Aleksandar Tomić, *CORAL: Constrained Oblique Rotation with Anchored Loadings for
Fidelity-Constrained Decorrelation* (`arXiv:2608.15319v1`, https://arxiv.org/abs/2608.15319).

## Main declarations

- **Section 2.1 — Transformed covariance, source fidelity, and decorrelation criteria**:
  `coralTransformedCov`, `coralTransformedVar`, `HasUnitTransformedVar`, `sourceCorrVec`,
  `sourceFidelity`, `SatisfiesFidelityFloor`, `coralSquaredDecorrelation`,
  `coralSquaredDecorrelation_eq_half_frobenius_sq_sub`, `coralAbsDecorrelation`,
  `coralSquaredDecorrelation_eq_zero_iff_offDiag_zero`,
  `coralSquaredDecorrelation_eq_zero_iff_coralAbsDecorrelation_eq_zero`,
  `coralSquaredDecorrelation_eq_zero_iff_mul_eq_one`,
  `coralAbsDecorrelation_vs_coralSquaredDecorrelation_reversal`.
- **Section 2.1 — Standardized data-matrix bridge (`Matrix.sampleCovariance` &
  `ProbabilityTheory.empiricalCorrelation`)**:
  `sampleCovariance_transpose_mul`, `sampleMean_col_mul_eq_zero`,
  `sampleCovariance_col_eq_matrix_sampleCovariance`,
  `sampleCovariance_col_mul_eq_coralTransformedCov`,
  `sampleVariance_col_mul_eq_coralTransformedVar`,
  `empiricalCorrelation_col_mul_eq_coralTransformedCov`,
  `sampleCovariance_source_col_mul_eq_sourceCorrVec`,
  `empiricalCorrelation_col_mul_source_eq_sourceCorrVec`,
  `empiricalCorrelation_col_mul_self_source_eq_sourceFidelity`.
- **Primal, reparameterization maps, and dual feasibility**:
  `coralPrimalFeasibleSet`, `toOblique`, `ofOblique`, `ofOblique_toOblique`, `toOblique_ofOblique`,
  `transpose_toOblique_mul_self`, `transpose_ofOblique_mul_mul_self`,
  `coralDualFeasibleSet`, `mem_coralDualFeasibleSet_iff_mem_coralPrimalFeasibleSet`,
  `mem_coralDualFeasibleSet_zero_iff`.
- **Section 3.1 — The family of exact decorrelators (Proposition 1)**:
  `exactDecorrelatorSet`, `exactDecorrelatorSet_eq_image_orthogonalGroup`,
  `mem_exactDecorrelatorSet_iff_exists_orthogonal`,
  `mem_exactDecorrelatorSet_iff_existsUnique_orthogonal`,
  `posDefInvSqrt_mem_exactDecorrelatorSet`, `sourceFidelity_posDefInvSqrt_mul`,
  `sourceFidelity_posDefInvSqrt`.
- **Intended-domain correlation and data-matrix witnesses**:
  `coralWitnessCorr`, `coralWitnessCorr_posDef`, `coralWitnessCorr_isStandardized`,
  `covSqrt_coralWitnessCorr`, `coralWitnessData`, and `sampleCovariance_coralWitnessData`.

## Source correspondence

From `sn-article.tex`:

- Section 2.1 (`\label{sec:setup}`, lines 74–106): `\eqref{eq:variance-covariance}`,
  `\eqref{eq:unitvariance}`, `\eqref{eq:fidelity}`, `\eqref{eq:fidelity-floor}`,
  `\eqref{eq:squared-decorrelation}`.
- Section 2.2 (`\label{sec:oblique}`, lines 110–155): `\eqref{eq:primal}`,
  `\eqref{eq:reparameterization}`.
- Section 2.3 (`\label{sec:dual}`, lines 573–587): `\eqref{eq:dual}`.
- Section 3.1 (`\label{sec:exact-family}`, lines 590–621): `\label{prop:exact-decorrelators}`,
  `\eqref{eq:exact-family}`.

-/

public section

namespace Papers.arxiv_2608_15319

open Matrix
open scoped Matrix

/-! ### Section 2.1: Setup, transformed covariance, source fidelity, and decorrelation criteria -/

section Setup

/-- The transformed covariance matrix `Tᵀ * R * T` for a correlation matrix `R` and linear
transformation `T`. -/
def coralTransformedCov {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Tᵀ * R * T

/-- Definitional equation for `coralTransformedCov`. -/
theorem coralTransformedCov_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    coralTransformedCov R T = Tᵀ * R * T := by
  rw [coralTransformedCov]

@[simp, grind =]
theorem coralTransformedCov_apply {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    coralTransformedCov R T i j = T.col i ⬝ᵥ R *ᵥ T.col j := by
  rw [coralTransformedCov, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [transpose_apply, Matrix.mul_apply, dotProduct, mulVec, col_apply]

/-- The transformed variance `t_jᵀ R t_j` of the `j`-th transformed coordinate. -/
def coralTransformedVar {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : ℝ :=
  T.col j ⬝ᵥ R *ᵥ T.col j

/-- Definitional equation for `coralTransformedVar`. -/
theorem coralTransformedVar_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    coralTransformedVar R T j = T.col j ⬝ᵥ R *ᵥ T.col j := by
  rw [coralTransformedVar]

@[simp, grind =]
theorem coralTransformedVar_eq_coralTransformedCov_diag {p : ℕ}
    (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    coralTransformedVar R T j = coralTransformedCov R T j j := by
  rw [coralTransformedVar, coralTransformedCov_apply]

/-- For symmetric `R`, the transformed covariance matrix `Tᵀ * R * T` is symmetric. -/
theorem isSymm_coralTransformedCov {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsSymm)
    (T : Matrix (Fin p) (Fin p) ℝ) : (coralTransformedCov R T).IsSymm := by
  rw [coralTransformedCov, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hR.eq,
    Matrix.mul_assoc]

/-- For positive-semidefinite `R`, the transformed covariance matrix `Tᵀ * R * T` is positive
semidefinite. -/
theorem posSemidef_coralTransformedCov {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (T : Matrix (Fin p) (Fin p) ℝ) :
    (coralTransformedCov R T).PosSemidef := by
  rw [coralTransformedCov_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same T

/-- Predicate asserting that every transformed variable has unit variance under `R`, i.e.,
`t_jᵀ R t_j = 1` for all `j` (`\eqref{eq:unitvariance}`). -/
def HasUnitTransformedVar {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ j : Fin p, T.col j ⬝ᵥ R *ᵥ T.col j = 1

/-- Definitional equivalence for `HasUnitTransformedVar`. -/
theorem hasUnitTransformedVar_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    HasUnitTransformedVar R T ↔ ∀ j : Fin p, T.col j ⬝ᵥ R *ᵥ T.col j = 1 :=
  Iff.rfl

@[simp, grind =]
theorem hasUnitTransformedVar_iff_diag_eq_one {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} :
    HasUnitTransformedVar R T ↔ ∀ j : Fin p, (Tᵀ * R * T) j j = 1 := by
  refine forall_congr' fun j ↦ ?_
  rw [← coralTransformedCov_def, coralTransformedCov_apply]

/-- When `HasUnitTransformedVar R T` holds, `(coralTransformedCov R T).IsStandardized`. -/
theorem isStandardized_coralTransformedCov {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hT : HasUnitTransformedVar R T) : (coralTransformedCov R T).IsStandardized := by
  rw [coralTransformedCov_def]
  exact hasUnitTransformedVar_iff_diag_eq_one.mp hT

/-- When `R` is positive semidefinite and `HasUnitTransformedVar R T` holds, `Tᵀ * R * T` lies in
the correlation-matrix elliptope (`Matrix.elliptope p`, `\eqref{eq:unitvariance}`). -/
theorem coralTransformedCov_mem_elliptope {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (hT : HasUnitTransformedVar R T) :
    coralTransformedCov R T ∈ Matrix.elliptope p :=
  Matrix.mem_elliptope_iff.mpr
    ⟨posSemidef_coralTransformedCov hR T, isStandardized_coralTransformedCov hT⟩

/-- The source-correlation vector `c_j = R t_j` for the `j`-th transformed variable. -/
def sourceCorrVec {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : Fin p → ℝ :=
  R *ᵥ T.col j

/-- Definitional equation for `sourceCorrVec`. -/
theorem sourceCorrVec_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceCorrVec R T j = R *ᵥ T.col j := by
  rw [sourceCorrVec]

@[simp, grind =]
theorem sourceCorrVec_apply {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j i : Fin p) :
    sourceCorrVec R T j i = (R * T) i j := by
  rw [sourceCorrVec, ← col_mul_eq_mulVec_col, col_apply]

/-- The source fidelity `e_jᵀ R t_j` between the `j`-th transformed coordinate and its designated
source coordinate (`\eqref{eq:fidelity}`). -/
def sourceFidelity {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : ℝ :=
  Pi.single j 1 ⬝ᵥ R *ᵥ T.col j

/-- Definitional equation for `sourceFidelity`. -/
theorem sourceFidelity_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceFidelity R T j = Pi.single j 1 ⬝ᵥ R *ᵥ T.col j := by
  rw [sourceFidelity]

@[grind =]
theorem sourceFidelity_eq_sourceCorrVec_apply {p : ℕ}
    (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceFidelity R T j = sourceCorrVec R T j j := by
  rw [sourceFidelity, sourceCorrVec, single_one_dotProduct]

@[simp, grind =]
theorem sourceFidelity_eq_mul_apply {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceFidelity R T j = (R * T) j j := by
  rw [sourceFidelity_eq_sourceCorrVec_apply, sourceCorrVec_apply]

/-- Predicate asserting that every transformed coordinate achieves at least the minimum source
fidelity floor `ρ_min`: `e_jᵀ R t_j ≥ ρ_min` for all `j` (`\eqref{eq:fidelity-floor}`). -/
def SatisfiesFidelityFloor {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) : Prop :=
  ∀ j : Fin p, ρ_min ≤ sourceFidelity R T j

/-- Definitional equivalence for `SatisfiesFidelityFloor`. -/
theorem satisfiesFidelityFloor_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    SatisfiesFidelityFloor R T ρ_min ↔ ∀ j : Fin p, ρ_min ≤ sourceFidelity R T j :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesFidelityFloor_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ} :
    SatisfiesFidelityFloor R T ρ_min ↔ ∀ j : Fin p, ρ_min ≤ (R * T) j j := by
  simp [SatisfiesFidelityFloor]

/-- The smooth squared-decorrelation objective `D_2(T) = ∑_{i < j} (t_iᵀ R t_j)^2`
(`\eqref{eq:squared-decorrelation}`). -/
def coralSquaredDecorrelation {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ ij : {x : Fin p × Fin p // x.1 < x.2}, (T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2) ^ 2

/-- Definitional equation for `coralSquaredDecorrelation`. -/
theorem coralSquaredDecorrelation_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    coralSquaredDecorrelation R T =
      ∑ ij : {x : Fin p × Fin p // x.1 < x.2}, (T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2) ^ 2 := by
  rw [coralSquaredDecorrelation]

/-- The squared-decorrelation criterion is everywhere nonnegative. -/
theorem coralSquaredDecorrelation_nonneg {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ coralSquaredDecorrelation R T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

section FrobeniusIdentity

open scoped Matrix.Norms.Frobenius

/-- For symmetric `R` and unit-variance `T`, the squared-decorrelation criterion equals
`(‖Tᵀ * R * T‖_F ^ 2 - p) / 2` (`\eqref{eq:squared-decorrelation}`). -/
theorem coralSquaredDecorrelation_eq_half_frobenius_sq_sub {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsSymm) (hT : HasUnitTransformedVar R T) :
    coralSquaredDecorrelation R T = (‖Tᵀ * R * T‖ ^ 2 - (p : ℝ)) / 2 := by
  let A : Matrix (Fin p) (Fin p) ℝ := Tᵀ * R * T
  have hAsym : A.IsSymm := isSymm_coralTransformedCov hR T
  have hAdiag : ∀ j : Fin p, A j j = 1 := hasUnitTransformedVar_iff_diag_eq_one.mp hT
  have hnorm : ‖A‖ ^ 2 = ∑ x : Fin p × Fin p, (A x.1 x.2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  let U : Finset (Fin p × Fin p) := Finset.univ.filter fun x ↦ x.1 < x.2
  let D : Finset (Fin p × Fin p) := Finset.univ.filter fun x ↦ x.1 = x.2
  let L : Finset (Fin p × Fin p) := Finset.univ.filter fun x ↦ x.2 < x.1
  have hpart : (Finset.univ : Finset (Fin p × Fin p)) = U ∪ (D ∪ L) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, U, D, L]
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hdisjUDL : Disjoint U (D ∪ L) := by
    rw [Finset.disjoint_left]
    intro x hxU hxDL
    simp only [U, D, L, Finset.mem_filter, Finset.mem_union] at hxU hxDL
    rcases hxDL with h | h <;> lia
  have hdisjDL : Disjoint D L := by
    rw [Finset.disjoint_left]
    intro x hxD hxL
    simp only [D, L, Finset.mem_filter] at hxD hxL
    lia
  have hsumD : ∑ x ∈ D, (A x.1 x.2) ^ 2 = (p : ℝ) := by
    have hD : D = Finset.univ.image (fun j : Fin p ↦ (j, j)) := by
      ext ⟨i, j⟩
      simp [D, eq_comm]
    rw [hD, Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
    simp [hAdiag]
  have hsumU : ∑ x ∈ U, (A x.1 x.2) ^ 2 = coralSquaredDecorrelation R T := by
    rw [coralSquaredDecorrelation_def,
      Finset.sum_subtype U (p := fun x : Fin p × Fin p ↦ x.1 < x.2) (fun _ ↦ by simp [U])]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    dsimp only [A]
    rw [← coralTransformedCov_def, coralTransformedCov_apply]
  have hsumL : ∑ x ∈ L, (A x.1 x.2) ^ 2 = ∑ x ∈ U, (A x.1 x.2) ^ 2 := by
    have hL : L = U.image Prod.swap := by
      ext ⟨i, j⟩
      simp [L, U]
    rw [hL, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [hAsym.apply x.1 x.2]
  have hsplit : ∑ x : Fin p × Fin p, (A x.1 x.2) ^ 2 =
      (p : ℝ) + 2 * coralSquaredDecorrelation R T := by
    rw [hpart, Finset.sum_union hdisjUDL, Finset.sum_union hdisjDL, hsumD, hsumL, hsumU]
    ring
  rw [hnorm, hsplit]
  ring

end FrobeniusIdentity

/-- The absolute-correlation residual criterion `∑_{i < j} |t_iᵀ R t_j|`. -/
def coralAbsDecorrelation {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ ij : {x : Fin p × Fin p // x.1 < x.2}, |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2|

/-- Definitional equation for `coralAbsDecorrelation`. -/
theorem coralAbsDecorrelation_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    coralAbsDecorrelation R T =
      ∑ ij : {x : Fin p × Fin p // x.1 < x.2}, |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2| := by
  rw [coralAbsDecorrelation]

/-- The absolute-correlation criterion is everywhere nonnegative. -/
theorem coralAbsDecorrelation_nonneg {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ coralAbsDecorrelation R T :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The absolute-correlation criterion vanishes if and only if all strict upper-triangular
transformed covariances vanish. -/
private theorem coralAbsDecorrelation_eq_zero_iff_offDiag_zero {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} :
    coralAbsDecorrelation R T = 0 ↔ ∀ i j : Fin p, i < j → T.col i ⬝ᵥ R *ᵥ T.col j = 0 := by
  rw [coralAbsDecorrelation, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, Subtype.forall, Prod.forall]

/-- The squared-decorrelation criterion vanishes if and only if all strict upper-triangular
transformed covariances vanish. -/
theorem coralSquaredDecorrelation_eq_zero_iff_offDiag_zero {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} :
    coralSquaredDecorrelation R T = 0 ↔ ∀ i j : Fin p, i < j → T.col i ⬝ᵥ R *ᵥ T.col j = 0 := by
  rw [coralSquaredDecorrelation, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, Subtype.forall, Prod.forall]

/-- The squared and absolute decorrelation criteria share the exact same zero-residual
solutions (`sn-article.tex:105`). -/
theorem coralSquaredDecorrelation_eq_zero_iff_coralAbsDecorrelation_eq_zero {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} :
    coralSquaredDecorrelation R T = 0 ↔ coralAbsDecorrelation R T = 0 :=
  coralSquaredDecorrelation_eq_zero_iff_offDiag_zero.trans
    coralAbsDecorrelation_eq_zero_iff_offDiag_zero.symm

/-- For symmetric `R` and unit-variance `T`, the squared-decorrelation criterion vanishes if and
only if `Tᵀ * R * T = 1`. -/
theorem coralSquaredDecorrelation_eq_zero_iff_mul_eq_one {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsSymm) (hT : HasUnitTransformedVar R T) :
    coralSquaredDecorrelation R T = 0 ↔ Tᵀ * R * T = 1 := by
  rw [coralSquaredDecorrelation_eq_zero_iff_offDiag_zero]
  have hsym := isSymm_coralTransformedCov hR T
  have hdiag := hasUnitTransformedVar_iff_diag_eq_one.mp hT
  constructor
  · intro hoff
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [one_apply_ne hij.ne, ← coralTransformedCov_def, coralTransformedCov_apply]
      exact hoff i j hij
    · rw [one_apply_eq]
      exact hdiag i
    · rw [one_apply_ne hij.ne']
      have hji : coralTransformedCov R T j i = 0 := by
        rw [coralTransformedCov_apply]
        exact hoff j i hij
      have hij_eq : coralTransformedCov R T i j = coralTransformedCov R T j i :=
        (hsym.apply i j).symm
      rw [coralTransformedCov_def] at hij_eq hji
      exact hij_eq.trans hji
  · intro hmul i j hij
    rw [← coralTransformedCov_apply, coralTransformedCov_def, hmul]
    exact one_apply_ne hij.ne

end Setup

/-! ### Section 2.1: Data-matrix bridge (`\widetilde{X} = X T`) -/

section DataMatrixBridge

/-- For any data matrix `X : Matrix (Fin n) (Fin p) ℝ` and transformation `T`, the sample
covariance matrix of `\widetilde{X} = X * T` is `coralTransformedCov (Matrix.sampleCovariance Xᵀ) T`
(`\eqref{eq:variance-covariance}`). -/
theorem sampleCovariance_transpose_mul {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (T : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.sampleCovariance (X * T)ᵀ = coralTransformedCov (Matrix.sampleCovariance Xᵀ) T := by
  rw [Matrix.sampleCovariance_def, Matrix.sampleCovariance_def, coralTransformedCov_def]
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  calc (1 / (Fintype.card (Fin n) : ℝ)) • (Tᵀ * Xᵀ * (X * T))
    _ = Tᵀ * ((1 / (Fintype.card (Fin n) : ℝ)) • (Xᵀ * X)) * T := by
      simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]

/-- If every column of `X` is centered (`sampleMean (X.col i) = 0`), then every column of the
transformed data matrix `X * T` is also centered. -/
theorem sampleMean_col_mul_eq_zero {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hmean : ∀ i : Fin p, ProbabilityTheory.sampleMean (X.col i) = 0)
    (T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    ProbabilityTheory.sampleMean ((X * T).col j) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ProbabilityTheory.sampleMean_of_isEmpty _
  · have hn' : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
      simp [Nat.pos_iff_ne_zero.mp hn]
    have hsum_col : ∀ i : Fin p, ∑ k : Fin n, X k i = 0 := fun i ↦ by
      have hi := hmean i
      rw [ProbabilityTheory.sampleMean_apply] at hi
      simpa [col_apply] using (div_eq_zero_iff.mp hi).resolve_right hn'
    rw [ProbabilityTheory.sampleMean_apply]
    have hsum : ∑ k : Fin n, (X * T).col j k = 0 := by
      calc ∑ k : Fin n, (X * T).col j k
        _ = ∑ k : Fin n, ∑ i : Fin p, X k i * T i j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Matrix.mul_apply, col_apply]
        _ = ∑ i : Fin p, (∑ k : Fin n, X k i) * T i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
        _ = 0 := by simp [hsum_col]
    rw [hsum, zero_div]

private theorem sampleCovariance_col_eq_div_sum {n : ℕ} {x y : Fin n → ℝ}
    (hx : ProbabilityTheory.sampleMean x = 0) (hy : ProbabilityTheory.sampleMean y = 0) :
    ProbabilityTheory.sampleCovariance x y = (∑ k : Fin n, x k * y k) / (n : ℝ) := by
  have hx' : (∑ i : Fin n, x i) / (n : ℝ) = 0 := by
    simpa [ProbabilityTheory.sampleMean_apply] using hx
  have hy' : (∑ i : Fin n, y i) / (n : ℝ) = 0 := by
    simpa [ProbabilityTheory.sampleMean_apply] using hy
  rw [ProbabilityTheory.sampleCovariance_def]
  simp [hx', hy']

/-- For column-centered `X`, the sample covariance between columns `X.col i` and `X.col j` equals
the `(i, j)` entry of `Matrix.sampleCovariance Xᵀ`. -/
theorem sampleCovariance_col_eq_matrix_sampleCovariance {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hmean : ∀ i : Fin p, ProbabilityTheory.sampleMean (X.col i) = 0) (i j : Fin p) :
    ProbabilityTheory.sampleCovariance (X.col i) (X.col j) = Matrix.sampleCovariance Xᵀ i j := by
  rw [sampleCovariance_col_eq_div_sum (hmean i) (hmean j), Matrix.sampleCovariance_apply]
  simp only [star_trivial, smul_eq_mul, one_div, Fintype.card_fin, transpose_apply, col_apply]
  ring

/-- For column-centered `X` with sample correlation matrix `R = Matrix.sampleCovariance Xᵀ`, the
sample covariance of transformed coordinates `\widetilde{X}_i` and `\widetilde{X}_j` equals
`t_iᵀ R t_j` (`\eqref{eq:variance-covariance}`). -/
theorem sampleCovariance_col_mul_eq_coralTransformedCov {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) (T : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    ProbabilityTheory.sampleCovariance ((X * T).col i) ((X * T).col j) =
      coralTransformedCov R T i j := by
  rw [sampleCovariance_col_eq_matrix_sampleCovariance (sampleMean_col_mul_eq_zero hmean T),
    sampleCovariance_transpose_mul, hcov]

/-- For column-centered `X` with sample correlation matrix `R = Matrix.sampleCovariance Xᵀ`, the
sample variance of `\widetilde{X}_j` equals `t_jᵀ R t_j` (`\eqref{eq:variance-covariance}`). -/
theorem sampleVariance_col_mul_eq_coralTransformedVar {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) (T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    ProbabilityTheory.sampleVariance ((X * T).col j) = coralTransformedVar R T j := by
  rw [← ProbabilityTheory.sampleCovariance_self,
    sampleCovariance_col_mul_eq_coralTransformedCov hmean hcov,
    coralTransformedVar_eq_coralTransformedCov_diag]

/-- Under unit transformed variance (`HasUnitTransformedVar R T`), the empirical Pearson
correlation between `\widetilde{X}_i` and `\widetilde{X}_j` equals `(Tᵀ * R * T) i j`
(`\eqref{eq:unitvariance}`). -/
theorem empiricalCorrelation_col_mul_eq_coralTransformedCov {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) {T : Matrix (Fin p) (Fin p) ℝ}
    (hunit : HasUnitTransformedVar R T) (i j : Fin p) :
    ProbabilityTheory.empiricalCorrelation ((X * T).col i) ((X * T).col j) =
      coralTransformedCov R T i j := by
  have hvar : ∀ k : Fin p, ProbabilityTheory.sampleVariance ((X * T).col k) = 1 := fun k ↦ by
    rw [sampleVariance_col_mul_eq_coralTransformedVar hmean hcov,
      coralTransformedVar_eq_coralTransformedCov_diag,
      isStandardized_coralTransformedCov hunit k]
  have hstd : ∀ k : Fin p, ProbabilityTheory.sampleStdDev ((X * T).col k) = 1 := fun k ↦ by
    rw [ProbabilityTheory.sampleStdDev_def, hvar k, Real.sqrt_one]
  rw [ProbabilityTheory.empiricalCorrelation_def, hstd i, hstd j, mul_one, div_one,
    sampleCovariance_col_mul_eq_coralTransformedCov hmean hcov]

/-- For column-centered `X` with `R = Matrix.sampleCovariance Xᵀ`, the sample covariance between
source coordinate `X_i` and transformed coordinate `\widetilde{X}_j` equals `(R * T) i j =
sourceCorrVec R T j i` (Figure 1(d)). -/
theorem sampleCovariance_source_col_mul_eq_sourceCorrVec {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) (T : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    ProbabilityTheory.sampleCovariance (X.col i) ((X * T).col j) = sourceCorrVec R T j i := by
  rw [sampleCovariance_col_eq_div_sum (hmean i) (sampleMean_col_mul_eq_zero hmean T j),
    sourceCorrVec_apply, hcov, Matrix.sampleCovariance_def]
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, one_div, Fintype.card_fin,
    Matrix.mul_apply, col_apply]
  have hsum : ∑ k : Fin n, X k i * ∑ l : Fin p, X k l * T l j =
      ∑ l : Fin p, (∑ k : Fin n, X k i * X k l) * T l j := by
    calc ∑ k : Fin n, X k i * ∑ l : Fin p, X k l * T l j
      _ = ∑ k : Fin n, ∑ l : Fin p, (X k i * X k l) * T l j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : Fin p, (∑ k : Fin n, X k i * X k l) * T l j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [transpose_apply]
  ring

/-- For standardized data matrix `X` (`sampleMean = 0`, `R = sampleCovariance Xᵀ`,
`R.IsStandardized`) and unit-variance `T`, the empirical correlation between `\widetilde{X}_j`
and `X_i` equals `(R * T) i j = sourceCorrVec R T j i`. -/
theorem empiricalCorrelation_col_mul_source_eq_sourceCorrVec {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) (hstdR : R.IsStandardized)
    {T : Matrix (Fin p) (Fin p) ℝ} (hunit : HasUnitTransformedVar R T) (i j : Fin p) :
    ProbabilityTheory.empiricalCorrelation ((X * T).col j) (X.col i) =
      sourceCorrVec R T j i := by
  have hvarX : ProbabilityTheory.sampleVariance (X.col i) = 1 := by
    rw [← ProbabilityTheory.sampleCovariance_self,
      sampleCovariance_col_eq_matrix_sampleCovariance hmean, ← hcov]
    exact hstdR i
  have hvarXT : ProbabilityTheory.sampleVariance ((X * T).col j) = 1 := by
    rw [sampleVariance_col_mul_eq_coralTransformedVar hmean hcov,
      coralTransformedVar_eq_coralTransformedCov_diag,
      isStandardized_coralTransformedCov hunit j]
  have hstdX : ProbabilityTheory.sampleStdDev (X.col i) = 1 := by
    rw [ProbabilityTheory.sampleStdDev_def, hvarX, Real.sqrt_one]
  have hstdXT : ProbabilityTheory.sampleStdDev ((X * T).col j) = 1 := by
    rw [ProbabilityTheory.sampleStdDev_def, hvarXT, Real.sqrt_one]
  rw [ProbabilityTheory.empiricalCorrelation_comm, ProbabilityTheory.empiricalCorrelation_def,
    hstdX, hstdXT, mul_one, div_one]
  exact sampleCovariance_source_col_mul_eq_sourceCorrVec hmean hcov T i j

/-- Source-fidelity identity `\eqref{eq:fidelity}`: for a standardized data matrix `X` and
unit-variance `T`, the empirical Pearson correlation between `\widetilde{X}_j` and its designated
source coordinate `X_j` equals `e_jᵀ R t_j = sourceFidelity R T j`. -/
theorem empiricalCorrelation_col_mul_self_source_eq_sourceFidelity {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) (hstdR : R.IsStandardized)
    {T : Matrix (Fin p) (Fin p) ℝ} (hunit : HasUnitTransformedVar R T) (j : Fin p) :
    ProbabilityTheory.empiricalCorrelation ((X * T).col j) (X.col j) = sourceFidelity R T j := by
  rw [sourceFidelity_eq_sourceCorrVec_apply]
  exact empiricalCorrelation_col_mul_source_eq_sourceCorrVec hmean hcov hstdR hunit j j

end DataMatrixBridge

/-! ### Primal feasibility, oblique reparameterization maps, and dual feasibility -/

section ReparameterizationMaps

/-- The primal CORAL feasible set
`{T | HasUnitTransformedVar R T ∧ SatisfiesFidelityFloor R T ρ_min}` (`\eqref{eq:primal}`). -/
def coralPrimalFeasibleSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  {T | HasUnitTransformedVar R T ∧ SatisfiesFidelityFloor R T ρ_min}

/-- Definitional equation for `coralPrimalFeasibleSet`. -/
theorem coralPrimalFeasibleSet_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    coralPrimalFeasibleSet R ρ_min =
      {T | HasUnitTransformedVar R T ∧ SatisfiesFidelityFloor R T ρ_min} := by
  rw [coralPrimalFeasibleSet]

@[simp, grind =]
theorem mem_coralPrimalFeasibleSet_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ} :
    T ∈ coralPrimalFeasibleSet R ρ_min ↔
      HasUnitTransformedVar R T ∧ SatisfiesFidelityFloor R T ρ_min :=
  Iff.rfl

/-- Reparameterization map `W = R^{1/2} T` sending primal transformations to oblique-manifold
matrices (`\eqref{eq:reparameterization}`). -/
noncomputable def toOblique {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  covSqrt R * T

/-- Definitional equation for `toOblique`. -/
theorem toOblique_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    toOblique R T = covSqrt R * T := by
  rw [toOblique]

/-- Inverse reparameterization map `T = R^{-1/2} W` recovering primal transformations from
oblique-manifold matrices (`\eqref{eq:reparameterization}`). -/
noncomputable def ofOblique {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  posDefInvSqrt R * W

/-- Definitional equation for `ofOblique`. -/
theorem ofOblique_def {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) :
    ofOblique R W = posDefInvSqrt R * W := by
  rw [ofOblique]

@[simp, grind =]
theorem ofOblique_toOblique {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (T : Matrix (Fin p) (Fin p) ℝ) : ofOblique R (toOblique R T) = T := by
  rw [ofOblique, toOblique, ← Matrix.mul_assoc, hR.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]

@[simp, grind =]
theorem toOblique_ofOblique {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (W : Matrix (Fin p) (Fin p) ℝ) : toOblique R (ofOblique R W) = W := by
  rw [toOblique, ofOblique, ← Matrix.mul_assoc, hR.covSqrt_mul_posDefInvSqrt, Matrix.one_mul]

/-- The Gram matrix `(toOblique R T)ᵀ * toOblique R T` equals `Tᵀ * R * T` for positive-definite
`R`. -/
theorem transpose_toOblique_mul_self {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (T : Matrix (Fin p) (Fin p) ℝ) :
    (toOblique R T)ᵀ * toOblique R T = Tᵀ * R * T := by
  have hsym : (covSqrt R)ᵀ = covSqrt R := isSymm_covSqrt R
  calc (covSqrt R * T)ᵀ * (covSqrt R * T)
    _ = Tᵀ * (covSqrt R * covSqrt R) * T := by
      simp [transpose_mul, hsym, Matrix.mul_assoc]
    _ = Tᵀ * R * T := by rw [hR.posSemidef.covSqrt_mul_self]

/-- For positive-definite `R`, `(ofOblique R W)ᵀ * R * ofOblique R W = Wᵀ * W`. -/
theorem transpose_ofOblique_mul_mul_self {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (W : Matrix (Fin p) (Fin p) ℝ) :
    (ofOblique R W)ᵀ * R * ofOblique R W = Wᵀ * W := by
  calc (ofOblique R W)ᵀ * R * ofOblique R W
    _ = (toOblique R (ofOblique R W))ᵀ * toOblique R (ofOblique R W) :=
      (transpose_toOblique_mul_self hR (ofOblique R W)).symm
    _ = Wᵀ * W := by rw [toOblique_ofOblique hR]

/-- Column-norm reparameterization `w_jᵀ w_j = t_jᵀ R t_j` for positive-definite `R`. -/
theorem col_toOblique_dotProduct_self {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    (toOblique R T).col j ⬝ᵥ (toOblique R T).col j = T.col j ⬝ᵥ R *ᵥ T.col j := by
  have h := congrArg (fun M ↦ M j j) (transpose_toOblique_mul_self hR T)
  rw [← coralTransformedCov_def, coralTransformedCov_apply] at h
  simpa only [Matrix.mul_apply, transpose_apply, dotProduct, col_apply] using h

/-- Fidelity reparameterization `e_jᵀ R t_j = e_jᵀ R^{1/2} (R^{1/2} T)_j` for positive-definite
`R`. -/
theorem sourceFidelity_eq_single_dotProduct_covSqrt_toOblique {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceFidelity R T j = Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ (toOblique R T).col j := by
  rw [sourceFidelity_def, toOblique_def, col_mul_eq_mulVec_col, mulVec_mulVec,
    hR.posSemidef.covSqrt_mul_self]

/-- Source fidelity of `T = R^{-1/2} W` expressed directly in `W`-coordinates:
`e_jᵀ R (R^{-1/2} W)_j = e_jᵀ R^{1/2} w_j`. -/
theorem sourceFidelity_ofOblique {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (W : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceFidelity R (ofOblique R W) j = Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j := by
  rw [sourceFidelity_eq_single_dotProduct_covSqrt_toOblique hR, toOblique_ofOblique hR]

/-- Source-correlation vector identity `c_j = R t_j = R^{1/2} w_j` for `t_j = R^{-1/2} w_j`
(Figure 1(d)). -/
theorem sourceCorrVec_ofOblique {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (W : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceCorrVec R (ofOblique R W) j = covSqrt R *ᵥ W.col j := by
  rw [sourceCorrVec_def, ofOblique_def, col_mul_eq_mulVec_col, mulVec_mulVec]
  congr 1
  calc R * posDefInvSqrt R
    _ = (covSqrt R * covSqrt R) * posDefInvSqrt R := by rw [hR.posSemidef.covSqrt_mul_self]
    _ = covSqrt R * (covSqrt R * posDefInvSqrt R) := Matrix.mul_assoc _ _ _
    _ = covSqrt R := by rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]

/-- The dual CORAL feasible set for residual-correlation budget `ε`, consisting of pairs `(T, γ)`
satisfying unit transformed variance, source-fidelity floor `γ`, and `D_2(T) ≤ ε`
(`\eqref{eq:dual}`). -/
def coralDualFeasibleSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ × ℝ) :=
  {q | HasUnitTransformedVar R q.1 ∧
    SatisfiesFidelityFloor R q.1 q.2 ∧
    coralSquaredDecorrelation R q.1 ≤ ε}

/-- Definitional equation for `coralDualFeasibleSet`. -/
theorem coralDualFeasibleSet_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    coralDualFeasibleSet R ε =
      {q | HasUnitTransformedVar R q.1 ∧
        SatisfiesFidelityFloor R q.1 q.2 ∧
        coralSquaredDecorrelation R q.1 ≤ ε} := by
  rw [coralDualFeasibleSet]

@[simp, grind =]
theorem mem_coralDualFeasibleSet_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} {γ ε : ℝ} :
    (T, γ) ∈ coralDualFeasibleSet R ε ↔
      HasUnitTransformedVar R T ∧
        SatisfiesFidelityFloor R T γ ∧
        coralSquaredDecorrelation R T ≤ ε :=
  Iff.rfl

/-- Primal-dual feasibility bridge: `(T, ρ_min)` is dual-feasible under budget `ε` if and only if
`T` is primal-feasible at floor `ρ_min` with `coralSquaredDecorrelation R T ≤ ε`. -/
theorem mem_coralDualFeasibleSet_iff_mem_coralPrimalFeasibleSet {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} {ρ_min ε : ℝ} :
    (T, ρ_min) ∈ coralDualFeasibleSet R ε ↔
      T ∈ coralPrimalFeasibleSet R ρ_min ∧ coralSquaredDecorrelation R T ≤ ε := by
  rw [mem_coralDualFeasibleSet_iff, mem_coralPrimalFeasibleSet_iff, and_assoc]

/-- Zero-budget specialization: for symmetric `R`, `(T, γ)` is dual-feasible at budget `ε = 0`
if and only if `Tᵀ * R * T = 1` and `T` satisfies the source-fidelity floor `γ`. -/
theorem mem_coralDualFeasibleSet_zero_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsSymm) {γ : ℝ} :
    (T, γ) ∈ coralDualFeasibleSet R 0 ↔ Tᵀ * R * T = 1 ∧ SatisfiesFidelityFloor R T γ := by
  rw [mem_coralDualFeasibleSet_iff]
  constructor
  · rintro ⟨hT, hγ, hle⟩
    have hzero : coralSquaredDecorrelation R T = 0 :=
      le_antisymm hle (coralSquaredDecorrelation_nonneg R T)
    exact ⟨(coralSquaredDecorrelation_eq_zero_iff_mul_eq_one hR hT).mp hzero, hγ⟩
  · rintro ⟨hmul, hγ⟩
    have hT : HasUnitTransformedVar R T :=
      hasUnitTransformedVar_iff_diag_eq_one.mpr fun j ↦ by simp [hmul]
    have hle : coralSquaredDecorrelation R T ≤ 0 :=
      le_of_eq ((coralSquaredDecorrelation_eq_zero_iff_mul_eq_one hR hT).mpr hmul)
    exact ⟨hT, hγ, hle⟩

end ReparameterizationMaps

/-! ### Section 3.1: The family of exact decorrelators (Proposition 1) -/

section ExactDecorrelators

/-- The family `D(R) = {T | Tᵀ * R * T = 1}` of square exact decorrelators of `R`
(`\eqref{eq:exact-family}`). -/
def exactDecorrelatorSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  {T | Tᵀ * R * T = 1}

/-- Definitional equation for `exactDecorrelatorSet`. -/
theorem exactDecorrelatorSet_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    exactDecorrelatorSet R = {T | Tᵀ * R * T = 1} := by
  rw [exactDecorrelatorSet]

@[simp, grind =]
theorem mem_exactDecorrelatorSet_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} :
    T ∈ exactDecorrelatorSet R ↔ Tᵀ * R * T = 1 :=
  Iff.rfl

/-- Bridge to `Matrix.IsWhiteningMatrix`: under the paper's right-multiplication convention
`\widetilde{X} = X T`, `T` is an exact decorrelator of `R` if and only if `Tᵀ` is a left-acting
whitening matrix for `R` (`Tᵀ * R * T = 1`). -/
theorem mem_exactDecorrelatorSet_iff_isWhiteningMatrix_transpose {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} :
    T ∈ exactDecorrelatorSet R ↔ Matrix.IsWhiteningMatrix R Tᵀ := by
  rw [mem_exactDecorrelatorSet_iff, Matrix.isWhiteningMatrix_iff, transpose_transpose]

/-- Every exact decorrelator `T ∈ exactDecorrelatorSet R` is invertible (`IsUnit T`). -/
theorem isUnit_of_mem_exactDecorrelatorSet {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hT : T ∈ exactDecorrelatorSet R) : IsUnit T := by
  have hw := (mem_exactDecorrelatorSet_iff_isWhiteningMatrix_transpose.mp hT).isUnit_left
  rw [isUnit_iff_isUnit_det] at hw ⊢
  simpa [det_transpose] using hw

/-- Every exact decorrelator satisfies the unit transformed-variance constraints. -/
theorem hasUnitTransformedVar_of_mem_exactDecorrelatorSet {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hT : T ∈ exactDecorrelatorSet R) :
    HasUnitTransformedVar R T :=
  hasUnitTransformedVar_iff_diag_eq_one.mpr fun j ↦ by
    rw [mem_exactDecorrelatorSet_iff.mp hT, one_apply_eq]

/-- Every exact decorrelator has zero squared decorrelation residual. -/
theorem coralSquaredDecorrelation_eq_zero_of_mem_exactDecorrelatorSet {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hT : T ∈ exactDecorrelatorSet R) :
    coralSquaredDecorrelation R T = 0 := by
  rw [coralSquaredDecorrelation_eq_zero_iff_offDiag_zero]
  intro i j hij
  rw [← coralTransformedCov_apply, coralTransformedCov_def, mem_exactDecorrelatorSet_iff.mp hT]
  exact one_apply_ne hij.ne

/-- For positive-definite `R` and an exact decorrelator `T`, `toOblique R T = R^{1/2} T` belongs
to the orthogonal group `O(p)`. -/
theorem toOblique_mem_orthogonalGroup_of_mem_exactDecorrelatorSet {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hT : T ∈ exactDecorrelatorSet R) :
    toOblique R T ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  rw [mem_orthogonalGroup_iff', transpose_toOblique_mul_self hR T]
  exact mem_exactDecorrelatorSet_iff.mp hT

/-- For positive-definite `R` and any orthogonal matrix `Q ∈ O(p)`, `ofOblique R Q = R^{-1/2} Q`
is an exact decorrelator of `R`. -/
theorem ofOblique_mem_exactDecorrelatorSet_of_mem_orthogonalGroup {p : ℕ}
    {R Q : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    ofOblique R Q ∈ exactDecorrelatorSet R := by
  rw [mem_exactDecorrelatorSet_iff, transpose_ofOblique_mul_mul_self hR Q]
  exact (mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ

/-- Proposition 1 (`\label{prop:exact-decorrelators}`, `\eqref{eq:exact-family}`): for symmetric
positive-definite `R`, the family of square exact decorrelators equals
`D(R) = {R^{-1/2} Q : Q ∈ O(p)}`. -/
theorem exactDecorrelatorSet_eq_image_orthogonalGroup {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    exactDecorrelatorSet R =
      (fun Q : Matrix (Fin p) (Fin p) ℝ ↦ posDefInvSqrt R * Q) ''
        (Matrix.orthogonalGroup (Fin p) ℝ : Set (Matrix (Fin p) (Fin p) ℝ)) := by
  ext T
  constructor
  · intro hT
    exact ⟨toOblique R T, toOblique_mem_orthogonalGroup_of_mem_exactDecorrelatorSet hR hT,
      ofOblique_toOblique hR T⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ofOblique_mem_exactDecorrelatorSet_of_mem_orthogonalGroup hR hQ

/-- Existential characterization of `exactDecorrelatorSet R` via `O(p)` for positive-definite
`R`. -/
theorem mem_exactDecorrelatorSet_iff_exists_orthogonal {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    T ∈ exactDecorrelatorSet R ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ, T = posDefInvSqrt R * Q := by
  rw [exactDecorrelatorSet_eq_image_orthogonalGroup hR]
  simp only [Set.mem_image, SetLike.mem_coe, eq_comm]

/-- Unique-orthogonal characterization of `exactDecorrelatorSet R`: for positive-definite `R`,
`T ∈ D(R)` if and only if there is a unique `Q ∈ O(p)` with `T = R^{-1/2} Q`. -/
theorem mem_exactDecorrelatorSet_iff_existsUnique_orthogonal {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    T ∈ exactDecorrelatorSet R ↔
      ∃! Q : Matrix (Fin p) (Fin p) ℝ,
        Q ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧ T = posDefInvSqrt R * Q := by
  constructor
  · intro hT
    refine ⟨toOblique R T,
      ⟨toOblique_mem_orthogonalGroup_of_mem_exactDecorrelatorSet hR hT,
        (ofOblique_toOblique hR T).symm⟩, ?_⟩
    rintro Q ⟨_, hTQ⟩
    have hTQ' : T = ofOblique R Q := hTQ
    calc Q = toOblique R (ofOblique R Q) := (toOblique_ofOblique hR Q).symm
      _ = toOblique R T := by rw [← hTQ']
  · rintro ⟨Q, ⟨hQ, rfl⟩, _⟩
    exact ofOblique_mem_exactDecorrelatorSet_of_mem_orthogonalGroup hR hQ

/-- ZCA whitening `R^{-1/2}` (corresponding to `Q = 1`) is an exact decorrelator for
positive-definite `R`. -/
theorem posDefInvSqrt_mem_exactDecorrelatorSet {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    posDefInvSqrt R ∈ exactDecorrelatorSet R := by
  have h1 : (1 : Matrix (Fin p) (Fin p) ℝ) ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    (Matrix.orthogonalGroup (Fin p) ℝ).one_mem
  have hmem := ofOblique_mem_exactDecorrelatorSet_of_mem_orthogonalGroup hR h1
  rwa [ofOblique_def, Matrix.mul_one] at hmem

/-- Source fidelity of an exact decorrelator `T = R^{-1/2} Q` in terms of the matrix product
`R^{1/2} Q`: `sourceFidelity R (R^{-1/2} Q) j = (R^{1/2} Q) j j`. -/
theorem sourceFidelity_posDefInvSqrt_mul_eq_mul_apply {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (Q : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceFidelity R (posDefInvSqrt R * Q) j = (covSqrt R * Q) j j := by
  calc sourceFidelity R (posDefInvSqrt R * Q) j
    _ = (R * (posDefInvSqrt R * Q)) j j := sourceFidelity_eq_mul_apply _ _ _
    _ = ((covSqrt R * covSqrt R) * (posDefInvSqrt R * Q)) j j := by
      rw [hR.posSemidef.covSqrt_mul_self]
    _ = (covSqrt R * (covSqrt R * posDefInvSqrt R) * Q) j j := by
      simp only [Matrix.mul_assoc]
    _ = (covSqrt R * Q) j j := by
      rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]

/-- Source fidelity of an exact decorrelator `T = R^{-1/2} Q`:
`e_jᵀ R (R^{-1/2} Q)_j = e_jᵀ R^{1/2} q_j`. -/
theorem sourceFidelity_posDefInvSqrt_mul {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (Q : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    sourceFidelity R (posDefInvSqrt R * Q) j = Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j := by
  rw [sourceFidelity_posDefInvSqrt_mul_eq_mul_apply hR]
  change (covSqrt R * Q).col j j = _
  rw [col_mul_eq_mulVec_col, single_one_dotProduct]

/-- The source fidelity of the ZCA exact decorrelator `R^{-1/2}` at coordinate `j` equals the
diagonal entry `(R^{1/2})_{jj}`. -/
theorem sourceFidelity_posDefInvSqrt {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (j : Fin p) :
    sourceFidelity R (posDefInvSqrt R) j = covSqrt R j j := by
  have h := sourceFidelity_posDefInvSqrt_mul_eq_mul_apply hR 1 j
  simpa only [Matrix.mul_one] using h

end ExactDecorrelators

/-! ### Non-degenerate `Fin 2` correlation witness and rational `Fin 4 × Fin 2` data matrix -/

section WitnessCorrelation

/-- Non-degenerate `2 × 2` correlation matrix `R = [[1, 3/5], [3/5, 1]]` with eigenvalues `8/5, 2/5`
and exact closed-form square root `R^{1/2} = (1 / √10) * [[3, 1], [1, 3]]`. -/
noncomputable def coralWitnessCorr : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 3 / 5

/-- Definitional equation for `coralWitnessCorr`. -/
theorem coralWitnessCorr_def :
    coralWitnessCorr = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 3 / 5 := by
  rw [coralWitnessCorr]

@[simp, grind =]
theorem coralWitnessCorr_apply (i j : Fin 2) :
    coralWitnessCorr i j = if i = j then (1 : ℝ) else 3 / 5 := by
  rw [coralWitnessCorr_def, Matrix.of_apply]

/-- The witness correlation matrix `coralWitnessCorr` is positive definite. -/
theorem coralWitnessCorr_posDef : coralWitnessCorr.PosDef := by
  have hsym : coralWitnessCorr.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coralWitnessCorr_apply]
  refine PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  have hquad : star x ⬝ᵥ (coralWitnessCorr *ᵥ x) =
      (2 / 5 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (3 / 5 : ℝ) * (x 0 + x 1) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, coralWitnessCorr_apply]
    ring
  rw [hquad]
  have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases hx_ne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg (x 1))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg (x 0)) (sq_pos_of_ne_zero h1)
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- The witness correlation matrix `coralWitnessCorr` is standardized (`IsStandardized`). -/
theorem coralWitnessCorr_isStandardized : coralWitnessCorr.IsStandardized := by
  intro i
  simp [coralWitnessCorr_apply]

/-- The off-diagonal correlation of `coralWitnessCorr` is nonzero and equals `3 / 5`. -/
theorem coralWitnessCorr_offDiag_ne_zero : coralWitnessCorr 0 1 = 3 / 5 := by
  simp [coralWitnessCorr_apply]

/-- Explicit matrix square root of `coralWitnessCorr`: diagonal entries equal `3 / √10` and
off-diagonal entries equal `1 / √10`. -/
theorem covSqrt_coralWitnessCorr :
    covSqrt coralWitnessCorr =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℝ) / Real.sqrt 10 else 1 / Real.sqrt 10 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (3 : ℝ) / Real.sqrt 10 else 1 / Real.sqrt 10
  have hBsym : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hBpsd : B.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hBsym, fun x ↦ ?_⟩
    have hsqrt_pos : 0 < Real.sqrt 10 := by positivity
    have hquad : star x ⬝ᵥ (B *ᵥ x) =
        (Real.sqrt 10)⁻¹ * (2 * (x 0 ^ 2 + x 1 ^ 2) + (x 0 + x 1) ^ 2) := by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    refine mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) ?_
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  have hBsq : B * B = coralWitnessCorr := by
    have hsqrt_ne : Real.sqrt 10 ≠ 0 := by positivity
    have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, coralWitnessCorr_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hsqrt_ne] <;>
      linarith [hsq10]
  exact ((coralWitnessCorr_posDef.posSemidef.eq_covSqrt_iff hBpsd).mpr hBsq).symm

/-- Rational standardized `4 × 2` data matrix realizing `coralWitnessCorr` as its exact sample
correlation matrix `(1 / 4) Xᵀ X`. -/
noncomputable def coralWitnessData : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 7 / 5
    | 1, 0 => 1 | 1, 1 => -1 / 5
    | 2, 0 => -1 | 2, 1 => 1 / 5
    | 3, 0 => -1 | 3, 1 => -7 / 5

/-- Definitional equation for `coralWitnessData`. -/
theorem coralWitnessData_def :
    coralWitnessData = Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 7 / 5
      | 1, 0 => 1 | 1, 1 => -1 / 5
      | 2, 0 => -1 | 2, 1 => 1 / 5
      | 3, 0 => -1 | 3, 1 => -7 / 5 := by
  rw [coralWitnessData]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem coralWitnessData_apply (i : Fin 4) (j : Fin 2) :
    coralWitnessData i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 7 / 5
      | 1, 0 => 1 | 1, 1 => -1 / 5
      | 2, 0 => -1 | 2, 1 => 1 / 5
      | 3, 0 => -1 | 3, 1 => -7 / 5 := by
  rw [coralWitnessData_def, Matrix.of_apply]

/-- Every column of `coralWitnessData` has zero sample mean. -/
theorem sampleMean_coralWitnessData (j : Fin 2) :
    ProbabilityTheory.sampleMean (coralWitnessData.col j) = 0 := by
  rw [ProbabilityTheory.sampleMean_apply]
  fin_cases j <;> simp [col_apply, Fin.sum_univ_four] ; norm_num

/-- `coralWitnessData` has exact sample covariance/correlation matrix `coralWitnessCorr`. -/
theorem sampleCovariance_coralWitnessData :
    Matrix.sampleCovariance coralWitnessDataᵀ = coralWitnessCorr := by
  ext i j
  rw [Matrix.sampleCovariance_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coralWitnessCorr_apply, Fin.sum_univ_four] <;> norm_num

/-- Every column of `coralWitnessData` has unit sample variance. -/
theorem sampleVariance_coralWitnessData (j : Fin 2) :
    ProbabilityTheory.sampleVariance (coralWitnessData.col j) = 1 := by
  rw [← ProbabilityTheory.sampleCovariance_self,
    sampleCovariance_col_eq_matrix_sampleCovariance sampleMean_coralWitnessData,
    sampleCovariance_coralWitnessData]
  exact coralWitnessCorr_isStandardized j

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

/-- Nonzero-residual ranking reversal between `coralAbsDecorrelation` (`D_1`) and
`coralSquaredDecorrelation` (`D_2`) on `R = 1 : Matrix (Fin 3) (Fin 3) ℝ` at fidelity floor
`ρ_min = 5 / 13` (`sn-article.tex:105`): there exist `T₁, T₂ ∈ coralPrimalFeasibleSet 1 (5 / 13)`
with `coralAbsDecorrelation 1 T₁ < coralAbsDecorrelation 1 T₂` (`4 / 5 < 155 / 169`) while
`coralSquaredDecorrelation 1 T₂ < coralSquaredDecorrelation 1 T₁` (`9075 / 28561 < 16 / 25`). -/
theorem coralAbsDecorrelation_vs_coralSquaredDecorrelation_reversal :
    ∃ T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ,
      T₁ ∈ coralPrimalFeasibleSet 1 (5 / 13) ∧
      T₂ ∈ coralPrimalFeasibleSet 1 (5 / 13) ∧
      coralAbsDecorrelation 1 T₁ < coralAbsDecorrelation 1 T₂ ∧
      coralSquaredDecorrelation 1 T₂ < coralSquaredDecorrelation 1 T₁ := by
  let T₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 4 / 5 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 3 / 5 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0     | 2, 2 => 1
  let T₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 5 / 13  | 0, 2 => 5 / 13
      | 1, 0 => 0 | 1, 1 => 12 / 13 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0       | 2, 2 => 12 / 13
  have hT₁_unit : HasUnitTransformedVar (1 : Matrix (Fin 3) (Fin 3) ℝ) T₁ := by
    rw [hasUnitTransformedVar_def]
    intro j
    fin_cases j <;> simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]; norm_num
  have hT₁_fid : SatisfiesFidelityFloor (1 : Matrix (Fin 3) (Fin 3) ℝ) T₁ (5 / 13) := by
    rw [satisfiesFidelityFloor_iff]
    intro j
    fin_cases j <;> simp [T₁] <;> norm_num
  have hT₂_unit : HasUnitTransformedVar (1 : Matrix (Fin 3) (Fin 3) ℝ) T₂ := by
    rw [hasUnitTransformedVar_def]
    intro j
    fin_cases j <;>
      simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hT₂_fid : SatisfiesFidelityFloor (1 : Matrix (Fin 3) (Fin 3) ℝ) T₂ (5 / 13) := by
    rw [satisfiesFidelityFloor_iff]
    intro j
    fin_cases j <;> simp [T₂] <;> norm_num
  have hT₁_01 : T₁.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₁.col 1 = 4 / 5 := by
    simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₁_02 : T₁.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₁.col 2 = 0 := by
    simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₁_12 : T₁.col 1 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₁.col 2 = 0 := by
    simp [T₁, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₂_01 : T₂.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₂.col 1 = 5 / 13 := by
    simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₂_02 : T₂.col 0 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₂.col 2 = 5 / 13 := by
    simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap]
  have hT₂_12 : T₂.col 1 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ T₂.col 2 = 25 / 169 := by
    simp [T₂, dotProduct, Fin.sum_univ_three, Function.swap]; norm_num
  have hd1_1 : coralAbsDecorrelation 1 T₁ = 4 / 5 := by
    rw [coralAbsDecorrelation_def, fin3_strictUpperPairs_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT₁_01, hT₁_02, hT₁_12]
    norm_num
  have hd1_2 : coralAbsDecorrelation 1 T₂ = 155 / 169 := by
    rw [coralAbsDecorrelation_def, fin3_strictUpperPairs_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT₂_01, hT₂_02, hT₂_12]
    norm_num
  have hd2_1 : coralSquaredDecorrelation 1 T₁ = 16 / 25 := by
    rw [coralSquaredDecorrelation_def, fin3_strictUpperPairs_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT₁_01, hT₁_02, hT₁_12]
    norm_num
  have hd2_2 : coralSquaredDecorrelation 1 T₂ = 9075 / 28561 := by
    rw [coralSquaredDecorrelation_def, fin3_strictUpperPairs_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT₂_01, hT₂_02, hT₂_12]
    norm_num
  refine ⟨T₁, T₂, ⟨hT₁_unit, hT₁_fid⟩, ⟨hT₂_unit, hT₂_fid⟩, ?_, ?_⟩
  · rw [hd1_1, hd1_2]; norm_num
  · rw [hd2_1, hd2_2]; norm_num

end WitnessCorrelation

end Papers.arxiv_2608_15319
