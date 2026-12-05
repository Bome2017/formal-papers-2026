module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Papers.arxiv_2610_29466.RowNormSampling

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Joint Leverage Score Sampling and Spectral Characterization for AMM

This module formalizes, under standard Lean axioms, Sections 2.2 and 2.3 of Neophytos
Charalambides, Mert Pilanci, and Alfred O. Hero, *Approximate Matrix Multiplication through Joint
Leverage Score Sampling* (`arXiv:2610.29466v1`,
`latex_version.tex`, lines 419–518).

## Main declarations

- **Section 2.2 — Joint leverage scores, sampling distribution, and Algorithm 1**:
  `Papers.arxiv_2610_29466.jointLeverageScore`, `Papers.arxiv_2610_29466.tauJointScore`,
  `Papers.arxiv_2610_29466.muDimBound`,
  `Papers.arxiv_2610_29466.tauJointScore_le_muDimBound`,
  `Papers.arxiv_2610_29466.jointLeveragePMF`,
  `Papers.arxiv_2610_29466.jlsProductMeasure`,
  `Papers.arxiv_2610_29466.jlsSketch`, `Papers.arxiv_2610_29466.jlsEstimator`.
- **Section 2.3 — Spectral characterization for AMM, Remark 6, and subspace embeddings**:
  `Papers.arxiv_2610_29466.spAmmChar`,
  `Papers.arxiv_2610_29466.isSubspaceEmbedding_range_iff_l2_opNorm_gram`,
  `Papers.arxiv_2610_29466.isSubspaceEmbedding_iff_l2_opNorm_gram`,
  `Papers.arxiv_2610_29466.isCompactSVD_s_le_l2_opNorm`,
  `Papers.arxiv_2610_29466.lem_error`,
  `Papers.arxiv_2610_29466.lem_error_canonicalThinSVD`,
  `Papers.arxiv_2610_29466.remark_self_pmf_eq`,
  `Papers.arxiv_2610_29466.rowNormSq_eq_leverageScore_of_orthonormal`,
  `Papers.arxiv_2610_29466.tauJointScore_eq_rowNormProdSum_of_orthonormal`,
  `Papers.arxiv_2610_29466.remark_orthonormal_eq_crEstimator`,
  `Papers.arxiv_2610_29466.remark_orthonormal_eq_crEstimator_canonicalThinSVD`,
  `Papers.arxiv_2610_29466.prop_amm_se`.

## Source correspondence

- `latex_version.tex`, Subsection `\label{subsec_jls}`,
  `\eqref{sum_jlvg_scores}`, `\eqref{sampling_probs}`, Algorithm 1:
  `jointLeverageScore`, `tauJointScore`, `muDimBound`, `tauJointScore_le_muDimBound`,
  `jointLeveragePMF`, `jlsProductMeasure`, `jlsSketch`, `jlsEstimator`.
- `latex_version.tex`, Subsection `\label{subsec_AMM_char}`,
  Definition 4, `\eqref{sp_AMM_char}`, Lemma 5,
  Remark 6 (lines 506–508), Proposition 7: `spAmmChar`,
  `isSubspaceEmbedding_range_iff_l2_opNorm_gram`, `isSubspaceEmbedding_iff_l2_opNorm_gram`,
  `lem_error`, `lem_error_canonicalThinSVD`, `remark_self_pmf_eq`,
  `rowNormSq_eq_leverageScore_of_orthonormal`, `tauJointScore_eq_rowNormProdSum_of_orthonormal`,
  `remark_orthonormal_eq_crEstimator`, `remark_orthonormal_eq_crEstimator_canonicalThinSVD`,
  `prop_amm_se`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {m n : ℕ}
    {U : Matrix (Fin m) (Fin n) ℝ} (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, Matrix.conjTranspose_eq_transpose_of_trivial,
      hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma l2_opNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

/-! ### 1. Joint Leverage Scores, Sampling Distribution, and Sketching Estimator -/

section JointLeverageScores

/-- Joint leverage score `√(ℓ_A(i) * ℓ_B(j))` for row `i` of `U_A` and row `j` of `U_B`. -/
def jointLeverageScore {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) : ℝ :=
  Real.sqrt (leverageScore U_A i * leverageScore U_B j)

/-- Definitional expansion of `jointLeverageScore`. -/
theorem jointLeverageScore_def {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) :
    jointLeverageScore U_A U_B i j = Real.sqrt (leverageScore U_A i * leverageScore U_B j) := by
  rfl

/-- Every joint leverage score is nonnegative. -/
theorem jointLeverageScore_nonneg {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) :
    0 ≤ jointLeverageScore U_A U_B i j :=
  Real.sqrt_nonneg _

/-- Swapping the two matrices and row indices leaves `jointLeverageScore` invariant. -/
theorem jointLeverageScore_comm {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) :
    jointLeverageScore U_A U_B i j = jointLeverageScore U_B U_A j i := by
  simp only [jointLeverageScore_def, mul_comm]

/-- Product-of-square-roots factorization of `jointLeverageScore`. -/
theorem jointLeverageScore_eq_sqrt_mul_sqrt {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) :
    jointLeverageScore U_A U_B i j =
      Real.sqrt (leverageScore U_A i) * Real.sqrt (leverageScore U_B j) := by
  rw [jointLeverageScore_def, Real.sqrt_mul (leverageScore_nonneg U_A i)]

@[simp, grind =]
theorem jointLeverageScore_zero_left {N L M : ℕ} (U_B : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) :
    jointLeverageScore (0 : Matrix (Fin N) (Fin L) ℝ) U_B i j = 0 := by
  simp [jointLeverageScore_def]

@[simp, grind =]
theorem jointLeverageScore_zero_right {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (i j : Fin N) :
    jointLeverageScore U_A (0 : Matrix (Fin N) (Fin M) ℝ) i j = 0 := by
  simp [jointLeverageScore_def]

@[simp, grind =]
theorem jointLeverageScore_one {N : ℕ} (i j : Fin N) :
    jointLeverageScore (1 : Matrix (Fin N) (Fin N) ℝ) (1 : Matrix (Fin N) (Fin N) ℝ) i j = 1 := by
  simp [jointLeverageScore_def]

/-- When `U_A` and `U_B` have orthonormal columns, every joint leverage score is at most `1`. -/
theorem jointLeverageScore_le_one {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (i j : Fin N) : jointLeverageScore U_A U_B i j ≤ 1 := by
  rw [jointLeverageScore_def]
  have hUA' : U_Aᴴ * U_A = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUA
  have hUB' : U_Bᴴ * U_B = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUB
  have hA := leverageScore_le_one hUA' i
  have hB := leverageScore_le_one hUB' j
  exact Real.sqrt_le_one.mpr
    ((mul_le_mul hA hB (leverageScore_nonneg U_B j) zero_le_one).trans_eq (one_mul 1))

/-- Characterization of vanishing of a joint leverage score. -/
theorem jointLeverageScore_eq_zero_iff {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) :
    jointLeverageScore U_A U_B i j = 0 ↔ leverageScore U_A i = 0 ∨ leverageScore U_B j = 0 := by
  rw [jointLeverageScore_def,
    Real.sqrt_eq_zero (mul_nonneg (leverageScore_nonneg U_A i) (leverageScore_nonneg U_B j)),
    mul_eq_zero]

/-- Normalizing total diagonal joint leverage score `τ = ∑ i, jointLeverageScore U_A U_B i i`. -/
def tauJointScore {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin N, jointLeverageScore U_A U_B i i

/-- Definitional expansion of `tauJointScore`. -/
theorem tauJointScore_def {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    tauJointScore U_A U_B = ∑ i : Fin N, jointLeverageScore U_A U_B i i := by
  rfl

/-- `tauJointScore` is always nonnegative. -/
theorem tauJointScore_nonneg {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ tauJointScore U_A U_B :=
  Finset.sum_nonneg fun i _ ↦ jointLeverageScore_nonneg U_A U_B i i

/-- Symmetry of `tauJointScore` in its two matrix arguments. -/
theorem tauJointScore_comm {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    tauJointScore U_A U_B = tauJointScore U_B U_A := by
  simp only [tauJointScore_def]
  exact Finset.sum_congr rfl fun i _ ↦ jointLeverageScore_comm U_A U_B i i

@[simp, grind =]
theorem tauJointScore_zero_left {N L M : ℕ} (U_B : Matrix (Fin N) (Fin M) ℝ) :
    tauJointScore (0 : Matrix (Fin N) (Fin L) ℝ) U_B = 0 := by
  simp [tauJointScore_def]

@[simp, grind =]
theorem tauJointScore_zero_right {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) :
    tauJointScore U_A (0 : Matrix (Fin N) (Fin M) ℝ) = 0 := by
  simp [tauJointScore_def]

@[simp, grind =]
theorem tauJointScore_one {N : ℕ} :
    tauJointScore (1 : Matrix (Fin N) (Fin N) ℝ) (1 : Matrix (Fin N) (Fin N) ℝ) = (N : ℝ) := by
  simp [tauJointScore_def]

/-- Self-pairing specialization: for `U_Aᵀ * U_A = 1`, `tauJointScore U_A U_A = L`. -/
theorem tauJointScore_self {N L : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ} (hUA : U_Aᵀ * U_A = 1) :
    tauJointScore U_A U_A = (L : ℝ) := by
  have hUA' : U_Aᴴ * U_A = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUA
  have hsum : ∑ i : Fin N, leverageScore U_A i = (L : ℝ) := by
    simpa only [Fintype.card_fin] using sum_leverageScore_eq_card hUA'
  rw [tauJointScore_def, ← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jointLeverageScore_def, ← sq, Real.sqrt_sq (leverageScore_nonneg U_A i)]

/-- Dimension upper bound `μ(L, M) = √(L * M)` for the total joint leverage score `τ`. -/
def muDimBound (L M : ℕ) : ℝ := Real.sqrt ((L : ℝ) * (M : ℝ))

/-- Definitional expansion of `muDimBound`. -/
theorem muDimBound_def (L M : ℕ) : muDimBound L M = Real.sqrt ((L : ℝ) * (M : ℝ)) := by rfl

/-- `muDimBound` is always nonnegative. -/
theorem muDimBound_nonneg (L M : ℕ) : 0 ≤ muDimBound L M := Real.sqrt_nonneg _

/-- Commutativity of `muDimBound`. -/
theorem muDimBound_comm (L M : ℕ) : muDimBound L M = muDimBound M L := by
  simp only [muDimBound_def, mul_comm]

@[simp, grind =]
theorem muDimBound_zero_left (M : ℕ) : muDimBound 0 M = 0 := by
  simp [muDimBound_def]

@[simp, grind =]
theorem muDimBound_zero_right (L : ℕ) : muDimBound L 0 = 0 := by
  simp [muDimBound_def]

@[simp, grind =]
theorem muDimBound_self (L : ℕ) : muDimBound L L = (L : ℝ) := by
  simp [muDimBound_def, Real.sqrt_mul_self (Nat.cast_nonneg L)]

/-- Cauchy–Schwarz upper bound on total joint leverage score: if `U_Aᵀ * U_A = 1` and
`U_Bᵀ * U_B = 1`, then `tauJointScore U_A U_B ≤ muDimBound L M`. -/
theorem tauJointScore_le_muDimBound {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1) :
    tauJointScore U_A U_B ≤ muDimBound L M := by
  rw [tauJointScore_def, muDimBound_def]
  simp_rw [jointLeverageScore_eq_sqrt_mul_sqrt]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin N ↦ Real.sqrt (leverageScore U_A i))
    (fun i : Fin N ↦ Real.sqrt (leverageScore U_B i))
  have hUA' : U_Aᴴ * U_A = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUA
  have hUB' : U_Bᴴ * U_B = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUB
  have hsumA : ∑ i : Fin N, Real.sqrt (leverageScore U_A i) ^ 2 = (L : ℝ) := by
    have hcard : ∑ i : Fin N, leverageScore U_A i = (L : ℝ) := by
      simpa only [Fintype.card_fin] using sum_leverageScore_eq_card hUA'
    rw [← hcard]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (leverageScore_nonneg U_A i)
  have hsumB : ∑ i : Fin N, Real.sqrt (leverageScore U_B i) ^ 2 = (M : ℝ) := by
    have hcard : ∑ i : Fin N, leverageScore U_B i = (M : ℝ) := by
      simpa only [Fintype.card_fin] using sum_leverageScore_eq_card hUB'
    rw [← hcard]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (leverageScore_nonneg U_B i)
  rwa [hsumA, hsumB] at hcs

/-- Normalized joint leverage-score sampling probability mass function on `Fin N`, with weights
`jointLeverageScore U_A U_B i i / tauJointScore U_A U_B`, defined whenever
`0 < tauJointScore U_A U_B`. -/
def jointLeveragePMF {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ} {U_B : Matrix (Fin N) (Fin M) ℝ}
    (hτ : 0 < tauJointScore U_A U_B) : PMF (Fin N) :=
  PMF.ofFintype (fun i : Fin N ↦
    ENNReal.ofReal (jointLeverageScore U_A U_B i i / tauJointScore U_A U_B)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      div_nonneg (jointLeverageScore_nonneg U_A U_B i i) hτ.le), ← Finset.sum_div,
      ← tauJointScore_def, div_self hτ.ne', ENNReal.ofReal_one])

@[simp, grind =]
theorem jointLeveragePMF_apply {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) (i : Fin N) :
    jointLeveragePMF hτ i =
      ENNReal.ofReal (jointLeverageScore U_A U_B i i / tauJointScore U_A U_B) := by
  simp [jointLeveragePMF]

/-- Real-valued probability weight `(jointLeveragePMF hτ i).toReal`. -/
theorem jointLeveragePMF_toReal {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) (i : Fin N) :
    (jointLeveragePMF hτ i).toReal =
      jointLeverageScore U_A U_B i i / tauJointScore U_A U_B := by
  rw [jointLeveragePMF_apply,
    ENNReal.toReal_ofReal (div_nonneg (jointLeverageScore_nonneg U_A U_B i i) hτ.le)]

/-- The i.i.d. product probability measure on `Fin r → Fin N` with marginal
`jointLeveragePMF hτ`. -/
def jlsProductMeasure {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) (r : ℕ) :
    Measure (Fin r → Fin N) :=
  Measure.pi fun _ : Fin r ↦ (jointLeveragePMF hτ).toMeasure

/-- Definitional expansion of `jlsProductMeasure`. -/
theorem jlsProductMeasure_def {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) (r : ℕ) :
    jlsProductMeasure hτ r = Measure.pi fun _ : Fin r ↦ (jointLeveragePMF hτ).toMeasure := by
  rfl

/-- `jlsProductMeasure hτ r` is a probability measure. -/
instance jlsProductMeasure_isProbabilityMeasure {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) (r : ℕ) :
    IsProbabilityMeasure (jlsProductMeasure hτ r) := by
  rw [jlsProductMeasure_def]
  infer_instance

/-- Joint leverage-score row-subsampling sketching matrix `Π̂ ∈ ℝ^{r × N}` constructed from sampled
row indices `idx : Fin r → Fin N` and approximate sampling probabilities `pHat : Fin N → ℝ`,
realized via `Matrix.rowSubsampleSketch`. -/
def jlsSketch {N r : ℕ} (pHat : Fin N → ℝ) (idx : Fin r → Fin N) : Matrix (Fin r) (Fin N) ℝ :=
  rowSubsampleSketch (𝕜 := ℝ) pHat idx

/-- Definitional expansion of `jlsSketch`. -/
theorem jlsSketch_def {N r : ℕ} (pHat : Fin N → ℝ) (idx : Fin r → Fin N) :
    jlsSketch pHat idx = rowSubsampleSketch (𝕜 := ℝ) pHat idx := by
  rfl

@[simp, grind =]
theorem jlsSketch_apply {N r : ℕ} (pHat : Fin N → ℝ) (idx : Fin r → Fin N) (j : Fin r)
    (l : Fin N) :
    jlsSketch pHat idx j l =
      if l = idx j then 1 / Real.sqrt ((r : ℝ) * pHat (idx j)) else 0 := by
  simp [jlsSketch, rowSubsampleSketch_apply]

/-- Sketched matrix-product estimator `Âᵀ * B̂ = (Π̂ * A)ᵀ * (Π̂ * B)` for joint leverage-score
subsampling with probability vector `pHat` and sampled indices `idx`. -/
def jlsEstimator {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (pHat : Fin N → ℝ) (idx : Fin r → Fin N) : Matrix (Fin L) (Fin M) ℝ :=
  (jlsSketch pHat idx * A)ᵀ * (jlsSketch pHat idx * B)

/-- Definitional expansion of `jlsEstimator`. -/
theorem jlsEstimator_def {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (pHat : Fin N → ℝ) (idx : Fin r → Fin N) :
    jlsEstimator A B pHat idx = (jlsSketch pHat idx * A)ᵀ * (jlsSketch pHat idx * B) := by
  rfl

/-- `jlsEstimator` agrees identically with `crEstimator` for the same probability vector `pHat`
and sampled indices `idx`. -/
theorem jlsEstimator_eq_crEstimator {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (pHat : Fin N → ℝ) (idx : Fin r → Fin N) :
    jlsEstimator A B pHat idx = crEstimator A B pHat idx := by
  rw [jlsEstimator_def, jlsSketch_def, crEstimator_def]

end JointLeverageScores

/-! ### 2. Spectral Characterization for AMM -/

section SpectralCharacterization

/-- Spectral characterization condition for approximate matrix multiplication of `(U_A, U_B)` by
sketching matrix `S` at tolerance `ε`: `‖U_Aᵀ * U_B - (S * U_A)ᵀ * (S * U_B)‖ ≤ ε`. -/
def spAmmChar {N L M r : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ)
    (S : Matrix (Fin r) (Fin N) ℝ) (ε : ℝ) : Prop :=
  ‖U_Aᵀ * U_B - (S * U_A)ᵀ * (S * U_B)‖ ≤ ε

/-- Definitional expansion of `spAmmChar`. -/
theorem spAmmChar_def {N L M r : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (S : Matrix (Fin r) (Fin N) ℝ) (ε : ℝ) :
    spAmmChar U_A U_B S ε ↔ ‖U_Aᵀ * U_B - (S * U_A)ᵀ * (S * U_B)‖ ≤ ε := by
  rfl

/-- Simplification characterization of `spAmmChar`. -/
@[simp, grind =]
theorem spAmmChar_iff {N L M r : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (S : Matrix (Fin r) (Fin N) ℝ) (ε : ℝ) :
    spAmmChar U_A U_B S ε ↔ ‖U_Aᵀ * U_B - (S * U_A)ᵀ * (S * U_B)‖ ≤ ε := by
  rfl

/-- The tolerance `ε` in `spAmmChar` is nonnegative. -/
theorem spAmmChar.nonneg {N L M r : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ}
    (h : spAmmChar U_A U_B S ε) : 0 ≤ ε :=
  (norm_nonneg _).trans (spAmmChar_def U_A U_B S ε |>.mp h)

/-- Transpose symmetry of `spAmmChar`: swapping `U_A` and `U_B` preserves the condition. -/
theorem spAmmChar.transpose {N L M r : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ}
    (h : spAmmChar U_A U_B S ε) : spAmmChar U_B U_A S ε := by
  rw [spAmmChar_def] at h ⊢
  have htr : U_Bᵀ * U_A - (S * U_B)ᵀ * (S * U_A) = (U_Aᵀ * U_B - (S * U_A)ᵀ * (S * U_B))ᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rwa [htr, l2_opNorm_transpose]

/-- Equivalence between `S` being an `ε`-subspace embedding (`Matrix.IsSubspaceEmbedding`) for
`range U` (with `Uᵀ * U = 1` and `0 ≤ ε < 1`) and the spectral Gram error bound
`‖1 - (S * U)ᵀ * (S * U)‖ ≤ ε`. -/
theorem isSubspaceEmbedding_range_iff_l2_opNorm_gram {N d r : ℕ} {U : Matrix (Fin N) (Fin d) ℝ}
    {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ} (hU : Uᵀ * U = 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε ↔
      ‖1 - (S * U)ᵀ * (S * U)‖ ≤ ε := by
  let M : Matrix (Fin d) (Fin d) ℝ := 1 - (S * U)ᵀ * (S * U)
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hU_norm (x : EuclideanSpace ℝ (Fin d)) : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial, hU] at h1
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq] using h1
  have hquad (x : EuclideanSpace ℝ (Fin d)) :
      ⟪x, M.toEuclideanLin x⟫_ℝ =
        ‖U.toEuclideanLin x‖ ^ 2 - ‖S.toEuclideanLin (U.toEuclideanLin x)‖ ^ 2 := by
    have hSU := (S * U).inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ) x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial] at hSU
    have hcomp : (S * U).toEuclideanLin x = S.toEuclideanLin (U.toEuclideanLin x) := by
      simp [toEuclideanLin, toLpLin_mul_same]
    rw [hcomp, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq] at hSU
    have hMlin : M.toEuclideanLin x = x - ((S * U)ᵀ * (S * U)).toEuclideanLin x := by
      simp [M, toEuclideanLin, map_sub, toLpLin_one]
    rw [hMlin, inner_sub_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq,
      hU_norm x, hSU]
  constructor
  · intro hS
    change ‖M‖ ≤ ε
    rcases isEmpty_or_nonempty (Fin d) with hd | hd
    · have hM0 : M = 0 := Subsingleton.elim _ _
      simpa [hM0] using hε0
    · rw [hMsymm.norm_le_iff_lambdaMax_le ε, hMsymm.lambdaMax_le_iff_le_smul_one,
        hMsymm.neg.lambdaMax_le_iff_le_smul_one, Matrix.le_iff, Matrix.le_iff]
      constructor
      · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (isHermitian_iff_isSymm.mpr ((isSymm_one.smul ε).sub hMsymm)) fun v ↦ ?_
        let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
        have h1 : star v ⬝ᵥ (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = ε * ‖x‖ ^ 2 := by
          rw [smul_mulVec, one_mulVec, dotProduct_smul, star_trivial, smul_eq_mul,
            EuclideanSpace.norm_sq_eq]
          simp [x, dotProduct, sq]
        have h2 : star v ⬝ᵥ M *ᵥ v = ⟪x, M.toEuclideanLin x⟫_ℝ := by
          simp [x, PiLp.inner_apply, toEuclideanLin, toLpLin_apply, dotProduct, mul_comm]
        rw [sub_mulVec, dotProduct_sub, h1, h2, hquad x, ← hU_norm x]
        have hlo := (isSubspaceEmbedding_iff.mp hS).2.2 (U.toEuclideanLin x) ⟨x, rfl⟩ |>.1
        linarith
      · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (isHermitian_iff_isSymm.mpr ((isSymm_one.smul ε).sub hMsymm.neg)) fun v ↦ ?_
        let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
        have h1 : star v ⬝ᵥ (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = ε * ‖x‖ ^ 2 := by
          rw [smul_mulVec, one_mulVec, dotProduct_smul, star_trivial, smul_eq_mul,
            EuclideanSpace.norm_sq_eq]
          simp [x, dotProduct, sq]
        have h2 : star v ⬝ᵥ (-M) *ᵥ v = -⟪x, M.toEuclideanLin x⟫_ℝ := by
          rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial]
          congr 1
          simp [x, PiLp.inner_apply, toEuclideanLin, toLpLin_apply, dotProduct, mul_comm]
        rw [sub_mulVec, dotProduct_sub, h1, h2, sub_neg_eq_add, hquad x, ← hU_norm x]
        have hhi := (isSubspaceEmbedding_iff.mp hS).2.2 (U.toEuclideanLin x) ⟨x, rfl⟩ |>.2
        linarith
  · intro hM
    rw [isSubspaceEmbedding_iff]
    refine ⟨hε0, hε1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hcs : |⟪x, M.toEuclideanLin x⟫_ℝ| ≤ ε * ‖x‖ ^ 2 := by
      calc |⟪x, M.toEuclideanLin x⟫_ℝ|
          ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := abs_real_inner_le_norm x (M.toEuclideanLin x)
        _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec x) (norm_nonneg x)
        _ = ‖M‖ * ‖x‖ ^ 2 := by ring
        _ ≤ ε * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg ‖x‖)
    rw [hquad x, ← hU_norm x] at hcs
    obtain ⟨hlo, hhi⟩ := abs_le.mp hcs
    exact ⟨by linarith, by linarith⟩

/-- If `U` has orthonormal columns (`Uᵀ * U = 1`), `range A ≤ range U`, `0 ≤ ε < 1`, and
`‖1 - (S * U)ᵀ * (S * U)‖ ≤ ε`, then `S` is an `ε`-subspace embedding for `range A`. -/
theorem isSubspaceEmbedding_iff_l2_opNorm_gram {N d K r : ℕ} {U : Matrix (Fin N) (Fin d) ℝ}
    {A : Matrix (Fin N) (Fin K) ℝ} {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ}
    (hU : Uᵀ * U = 1)
    (hAU : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hgram : ‖1 - (S * U)ᵀ * (S * U)‖ ≤ ε) :
    S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε :=
  ((isSubspaceEmbedding_range_iff_l2_opNorm_gram hU hε0 hε1).mpr hgram).mono hAU

/-- Every singular value of a compact SVD of `A` is bounded above by the Euclidean operator norm
`‖A‖`. -/
theorem isCompactSVD_s_le_l2_opNorm {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) (i : Fin r) : D.s i ≤ ‖A‖ := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ D.V j i)
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ D.U k i)
  have hv : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    have hdot := h.dotProduct_col_V i i
    simp only [↓reduceIte, dotProduct] at hdot
    simpa [v, Real.norm_eq_abs, sq_abs, sq] using hdot
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    have hdot := h.dotProduct_col_U i i
    simp only [↓reduceIte, dotProduct] at hdot
    simpa [u, Real.norm_eq_abs, sq_abs, sq] using hdot
  have hAv : A.toEuclideanLin v = D.s i • u := by
    apply WithLp.ofLp_injective 2
    simpa only [toEuclideanLin, toLpLin_apply, v, u, WithLp.ofLp_smul] using h.mulVec_col_V i
  have hnorm : D.s i = ‖A.toEuclideanLin v‖ := by
    rw [hAv, norm_smul, hu, mul_one, Real.norm_of_nonneg (h.2.2.1 i)]
  rw [hnorm]
  change ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ v.ofLp)‖ ≤ ‖A‖
  simpa only [hv, mul_one] using A.l2_opNorm_mulVec v

/-- **Spectral AMM error bound** from compact SVDs: if `D_A` and `D_B` are compact SVDs of `A`
and `B` and `S` satisfies `spAmmChar D_A.U D_B.U S ε`, then
`‖Aᵀ * B - (S * A)ᵀ * (S * B)‖ ≤ ε * ‖A‖ * ‖B‖`. -/
theorem lem_error {N L M r_A r_B r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L r_A} {D_B : CompactSVD N M r_B}
    {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ} (hA : D_A.IsCompactSVD A) (hB : D_B.IsCompactSVD B)
    (hsp : spAmmChar D_A.U D_B.U S ε) :
    ‖Aᵀ * B - (S * A)ᵀ * (S * B)‖ ≤ ε * ‖A‖ * ‖B‖ := by
  have hA_svd := (CompactSVD.isCompactSVD_iff D_A A).mp hA
  have hB_svd := (CompactSVD.isCompactSVD_iff D_B B).mp hB
  have hAe : A = D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ := by
    simpa only [CompactSVD.eval_def] using hA_svd.2.2.2
  have hBe : B = D_B.U * Matrix.diagonal D_B.s * D_B.Vᵀ := by
    simpa only [CompactSVD.eval_def] using hB_svd.2.2.2
  have hfactor :
      Aᵀ * B - (S * A)ᵀ * (S * B) =
        D_A.V * Matrix.diagonal D_A.s *
          (D_A.Uᵀ * D_B.U - (S * D_A.U)ᵀ * (S * D_B.U)) *
          Matrix.diagonal D_B.s * D_B.Vᵀ := by
    conv_lhs => rw [hAe, hBe]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hVA : ‖D_A.V‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self_eq_one hA_svd.2.1
  have hVB : ‖D_B.Vᵀ‖ ≤ 1 := by
    rw [l2_opNorm_transpose]
    exact l2_opNorm_le_one_of_transpose_mul_self_eq_one hB_svd.2.1
  have hdA : ‖Matrix.diagonal D_A.s‖ ≤ ‖A‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hA_svd.2.2.1 i)]
    exact isCompactSVD_s_le_l2_opNorm hA i
  have hdB : ‖Matrix.diagonal D_B.s‖ ≤ ‖B‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr fun j ↦ ?_
    rw [Real.norm_of_nonneg (hB_svd.2.2.1 j)]
    exact isCompactSVD_s_le_l2_opNorm hB j
  have hε : 0 ≤ ε := hsp.nonneg
  have hsp' : ‖D_A.Uᵀ * D_B.U - (S * D_A.U)ᵀ * (S * D_B.U)‖ ≤ ε :=
    (spAmmChar_iff D_A.U D_B.U S ε).mp hsp
  rw [hfactor]
  calc
    ‖D_A.V * Matrix.diagonal D_A.s * (D_A.Uᵀ * D_B.U - (S * D_A.U)ᵀ * (S * D_B.U)) *
        Matrix.diagonal D_B.s * D_B.Vᵀ‖
        ≤ ‖D_A.V * Matrix.diagonal D_A.s * (D_A.Uᵀ * D_B.U - (S * D_A.U)ᵀ * (S * D_B.U)) *
            Matrix.diagonal D_B.s‖ * ‖D_B.Vᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖D_A.V * Matrix.diagonal D_A.s * (D_A.Uᵀ * D_B.U - (S * D_A.U)ᵀ * (S * D_B.U))‖ *
          ‖Matrix.diagonal D_B.s‖ * ‖D_B.Vᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (‖D_A.V * Matrix.diagonal D_A.s‖ *
            ‖D_A.Uᵀ * D_B.U - (S * D_A.U)ᵀ * (S * D_B.U)‖) *
          ‖Matrix.diagonal D_B.s‖ * ‖D_B.Vᵀ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ((‖D_A.V‖ * ‖Matrix.diagonal D_A.s‖) *
            ‖D_A.Uᵀ * D_B.U - (S * D_A.U)ᵀ * (S * D_B.U)‖) *
          ‖Matrix.diagonal D_B.s‖ * ‖D_B.Vᵀ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ((1 * ‖A‖) * ε) * ‖B‖ * 1 := by gcongr
    _ = ε * ‖A‖ * ‖B‖ := by ring

/-- Specialization of `lem_error` to canonical thin SVDs (`Matrix.canonicalThinSVD`). -/
theorem lem_error_canonicalThinSVD {N L M r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ}
    (hsp : spAmmChar (canonicalThinSVD A).U (canonicalThinSVD B).U S ε) :
    ‖Aᵀ * B - (S * A)ᵀ * (S * B)‖ ≤ ε * ‖A‖ * ‖B‖ :=
  lem_error (isOrderedThinSVD_canonicalThinSVD A).1 (isOrderedThinSVD_canonicalThinSVD B).1 hsp

/-- **Self-pairing specialization (`U_B = U_A`, `L > 0`)**: when `U_Aᵀ * U_A = 1` and `0 < L`,
`jointLeveragePMF` agrees with `Matrix.leverageScorePMF`, `spAmmChar U_A U_A S ε` reduces to the
subspace-embedding Gram condition `‖1 - (S * U_A)ᵀ * (S * U_A)‖ ≤ ε`, and `jlsSketch` coincides
with the standard leverage-score subspace-embedding sketch. -/
theorem remark_self_pmf_eq {N L r : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ} (hUA : U_Aᵀ * U_A = 1)
    (hL : 0 < L) :
    let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    let hUA' : U_Aᴴ * U_A = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUA
    let hτ : 0 < tauJointScore U_A U_A := by
      rw [tauJointScore_self hUA]; exact Nat.cast_pos.mpr hL
    (∀ i : Fin N, (jointLeveragePMF hτ i).toReal = (leverageScorePMF hUA' i).toReal) ∧
      (∀ (S : Matrix (Fin r) (Fin N) ℝ) (ε : ℝ),
        spAmmChar U_A U_A S ε ↔ ‖1 - (S * U_A)ᵀ * (S * U_A)‖ ≤ ε) ∧
      (∀ idx : Fin r → Fin N,
        jlsSketch (fun i ↦ (jointLeveragePMF hτ i).toReal) idx =
          rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hUA' i).toReal) idx) := by
  intro _ hUA' hτ
  have hprob (i : Fin N) : (jointLeveragePMF hτ i).toReal = (leverageScorePMF hUA' i).toReal := by
    rw [jointLeveragePMF_toReal, leverageScorePMF_toReal, Fintype.card_fin,
      tauJointScore_self hUA, jointLeverageScore_def, ← sq,
      Real.sqrt_sq (leverageScore_nonneg U_A i)]
  refine ⟨hprob, fun S ε ↦ by rw [spAmmChar_iff, hUA], fun idx ↦ ?_⟩
  rw [jlsSketch_def, show (fun i ↦ (jointLeveragePMF hτ i).toReal) =
    fun i ↦ (leverageScorePMF hUA' i).toReal from funext hprob]

/-- When `A` has orthonormal columns (`Aᵀ * A = 1`) and compact SVD `D_A : CompactSVD N L L`,
every row squared norm `rowNormSq (A i)` equals the left-singular-basis leverage score
`leverageScore D_A.U i`. -/
theorem rowNormSq_eq_leverageScore_of_orthonormal {N L : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {D_A : CompactSVD N L L} (hDA : D_A.IsCompactSVD A) (hA : Aᵀ * A = 1) (i : Fin N) :
    rowNormSq (A i) = leverageScore D_A.U i := by
  have hDA_parts := (CompactSVD.isCompactSVD_iff D_A A).mp hDA
  rcases hDA_parts with ⟨hU_orth, hV_orth, hs_nn, hA_eq⟩
  have hA_eval : A = D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ := by
    rw [hA_eq, CompactSVD.eval_def]
  have hV_sq : D_A.Vᵀ * D_A.V = 1 := hV_orth
  have hAtA : Aᵀ * A = D_A.V * Matrix.diagonal (fun k ↦ D_A.s k ^ 2) * D_A.Vᵀ := by
    rw [hA_eval]
    calc
      (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ)ᵀ * (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ)
        = D_A.V * (Matrix.diagonal D_A.s * ((D_A.Uᵀ * D_A.U) * Matrix.diagonal D_A.s)) *
            D_A.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = D_A.V * (Matrix.diagonal D_A.s * Matrix.diagonal D_A.s) * D_A.Vᵀ := by
          rw [hU_orth, Matrix.one_mul]
      _ = D_A.V * Matrix.diagonal (fun k ↦ D_A.s k ^ 2) * D_A.Vᵀ := by
          congr 2; ext k j; by_cases hkj : k = j <;> simp [hkj, sq]
  have hdiag_sq : Matrix.diagonal (fun k ↦ D_A.s k ^ 2) = (1 : Matrix (Fin L) (Fin L) ℝ) := by
    calc
      Matrix.diagonal (fun k ↦ D_A.s k ^ 2)
        = (D_A.Vᵀ * D_A.V) * Matrix.diagonal (fun k ↦ D_A.s k ^ 2) * (D_A.Vᵀ * D_A.V) := by
          rw [hV_sq, Matrix.one_mul, Matrix.mul_one]
      _ = D_A.Vᵀ * (D_A.V * Matrix.diagonal (fun k ↦ D_A.s k ^ 2) * D_A.Vᵀ) * D_A.V := by
          simp only [Matrix.mul_assoc]
      _ = D_A.Vᵀ * (Aᵀ * A) * D_A.V := by rw [← hAtA]
      _ = D_A.Vᵀ * D_A.V := by rw [hA, Matrix.mul_one]
      _ = 1 := hV_sq
  have hs_eq : D_A.s = fun _ ↦ (1 : ℝ) := by
    ext k
    have hk2 : D_A.s k ^ 2 = 1 := by
      have h := congrArg (fun M : Matrix (Fin L) (Fin L) ℝ ↦ M k k) hdiag_sq
      simpa using h
    have hmul : (D_A.s k - 1) * (D_A.s k + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · linarith
    · linarith [hs_nn k]
  have hAAt : A * Aᵀ = D_A.U * D_A.Uᵀ := by
    rw [hA_eval, hs_eq]
    have hdiag1 : Matrix.diagonal (fun _ : Fin L ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    rw [hdiag1, Matrix.mul_one]
    calc
      (D_A.U * D_A.Vᵀ) * (D_A.U * D_A.Vᵀ)ᵀ
        = D_A.U * (D_A.Vᵀ * D_A.V) * D_A.Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D_A.U * D_A.Uᵀ := by rw [hV_sq, Matrix.mul_one]
  have hdiag_i : (A * Aᵀ) i i = (D_A.U * D_A.Uᵀ) i i := congrArg (fun M ↦ M i i) hAAt
  rw [rowNormSq_def, leverageScore_def]
  have hLhs : ∑ j : Fin L, A i j ^ 2 = (A * Aᵀ) i i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hRhs : ∑ j : Fin L, ‖D_A.U i j‖ ^ 2 = (D_A.U * D_A.Uᵀ) i i := by
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hLhs, hRhs, hdiag_i]

/-- When `A` and `B` have orthonormal columns (`Aᵀ * A = 1`, `Bᵀ * B = 1`) with compact SVDs
`D_A` and `D_B`, their total joint leverage score `tauJointScore D_A.U D_B.U` equals the `CR-MM`
normalization constant `rowNormProdSum A B`. -/
theorem tauJointScore_eq_rowNormProdSum_of_orthonormal {N L M : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    tauJointScore D_A.U D_B.U = rowNormProdSum A B := by
  rw [tauJointScore_def, rowNormProdSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jointLeverageScore_eq_sqrt_mul_sqrt,
    ← rowNormSq_eq_leverageScore_of_orthonormal hDA hA i,
    ← rowNormSq_eq_leverageScore_of_orthonormal hDB hB i]

/-- **Orthonormal-column specialization (Remark 6)**: when `Aᵀ * A = 1` and `Bᵀ * B = 1` with
compact SVDs `D_A` and `D_B` and positive total joint leverage score `hτ : 0 < tauJointScore D_A.U
D_B.U`, the joint leverage sampling distribution `jointLeveragePMF hτ` coincides with `crPMF` and
Algorithm 1 (`jlsEstimator`) produces the exact same output as `CR-MM` (`crEstimator`). -/
theorem remark_orthonormal_eq_crEstimator {N L M r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hτ : 0 < tauJointScore D_A.U D_B.U) :
    let hφ : 0 < rowNormProdSum A B :=
      (tauJointScore_eq_rowNormProdSum_of_orthonormal hDA hDB hA hB) ▸ hτ
    (∀ i : Fin N, (jointLeveragePMF hτ i).toReal = (crPMF hφ i).toReal) ∧
      (∀ idx : Fin r → Fin N,
        jlsEstimator A B (fun i ↦ (jointLeveragePMF hτ i).toReal) idx =
          crEstimator A B (fun i ↦ (crPMF hφ i).toReal) idx) := by
  intro hφ
  have htau_eq : tauJointScore D_A.U D_B.U = rowNormProdSum A B :=
    tauJointScore_eq_rowNormProdSum_of_orthonormal hDA hDB hA hB
  have hp (i : Fin N) : (jointLeveragePMF hτ i).toReal = (crPMF hφ i).toReal := by
    rw [jointLeveragePMF_toReal, crPMF_toReal, htau_eq, jointLeverageScore_eq_sqrt_mul_sqrt,
      ← rowNormSq_eq_leverageScore_of_orthonormal hDA hA i,
      ← rowNormSq_eq_leverageScore_of_orthonormal hDB hB i]
  refine ⟨hp, fun idx ↦ ?_⟩
  rw [jlsEstimator_eq_crEstimator, show (fun i ↦ (jointLeveragePMF hτ i).toReal) =
    fun i ↦ (crPMF hφ i).toReal from funext hp]

/-- Specialization of `remark_orthonormal_eq_crEstimator` to `Matrix.canonicalThinSVD` for tall
orthonormal matrices (`L ≤ N`, `M ≤ N`). -/
theorem remark_orthonormal_eq_crEstimator_canonicalThinSVD {N L M r : ℕ}
    {A : Matrix (Fin N) (Fin L) ℝ} {B : Matrix (Fin N) (Fin M) ℝ} (hLN : L ≤ N) (hMN : M ≤ N)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hτ : 0 < tauJointScore ((canonicalThinSVD A).castRank (min_eq_right hLN)).U
      ((canonicalThinSVD B).castRank (min_eq_right hMN)).U) :
    let hφ : 0 < rowNormProdSum A B :=
      (tauJointScore_eq_rowNormProdSum_of_orthonormal
        ((isOrderedThinSVD_canonicalThinSVD A).1.castRank (min_eq_right hLN))
        ((isOrderedThinSVD_canonicalThinSVD B).1.castRank (min_eq_right hMN)) hA hB) ▸ hτ
    (∀ i : Fin N, (jointLeveragePMF hτ i).toReal = (crPMF hφ i).toReal) ∧
      (∀ idx : Fin r → Fin N,
        jlsEstimator A B (fun i ↦ (jointLeveragePMF hτ i).toReal) idx =
          crEstimator A B (fun i ↦ (crPMF hφ i).toReal) idx) := by
  intro hφ
  exact remark_orthonormal_eq_crEstimator
    ((isOrderedThinSVD_canonicalThinSVD A).1.castRank (min_eq_right hLN))
    ((isOrderedThinSVD_canonicalThinSVD B).1.castRank (min_eq_right hMN)) hA hB hτ

/-- **Reduction from AMM to subspace embeddings**: any sketching matrix `S` satisfying
`spAmmChar U_A U_A S ε` (with `U_Aᵀ * U_A = 1`, `range A ≤ range U_A`, and `0 ≤ ε < 1`) is an
`ε`-subspace embedding for `range A`. -/
theorem prop_amm_se {N d K r : ℕ} {U_A : Matrix (Fin N) (Fin d) ℝ} {A : Matrix (Fin N) (Fin K) ℝ}
    {S : Matrix (Fin r) (Fin N) ℝ} {ε : ℝ} (hU : U_Aᵀ * U_A = 1)
    (hAU : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U_A.toEuclideanLin)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hsp : spAmmChar U_A U_A S ε) :
    S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε :=
  isSubspaceEmbedding_iff_l2_opNorm_gram hU hAU hε0 hε1
    (by simpa only [spAmmChar_iff, hU] using hsp)

end SpectralCharacterization

end Papers.arxiv_2610_29466

end
