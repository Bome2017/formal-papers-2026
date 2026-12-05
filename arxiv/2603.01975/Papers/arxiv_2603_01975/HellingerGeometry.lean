module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raquel Bosch-Romeu, Antonio Falcó,
   osé-Antonio Rodríguez-Gallego, "Density-Matrix Spectral Embeddings for Categorical Data:
   Operator Structure and Stability", arXiv:2603.01975 (v1), https://arxiv.org/abs/2603.01975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01975.CategoricalData
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Count

/-!
# Class-Normalized Density Operator and Hellinger / Bhattacharyya Kernel Geometry

This module formalizes Subsections 5.1, 5.2, and 5.5 of `arXiv:2603.01975v1`: the class-normalized
profiles `p̂_y`, amplitude profiles `ψ̂_y = √p̂_y`, the class-normalized density operator
`ρ_CN = (1/k) Ψ̂ Ψ̂ᵀ` (with its second-moment and centered covariance variants), the Bhattacharyya
affinity `BC(p, q)` and Hellinger distance `H(p, q)` on `Convexity.StdSimplex ℝ (Fin d)`
connected to `InformationTheory.hellingerAffinity` and `InformationTheory.hellingerSq`, the positive
semidefinite Hellinger kernel `K_Hel`, and the minimal two-class Bhattacharyya example.

## Main declarations

- `classMass`, `totalMass`, `classProfile`, `classProfileSimplex`: class masses `s_y`, total mass
  `S`, and class-normalized categorical profile `p̂_y(i) = F_{i,y} / ∑_j F_{j,y}` in
  `Convexity.StdSimplex ℝ (Fin d)`.
- `amplitudeEmbed`, `amplitudeProfile`, `simplexAmplitudeMatrix`, `amplitudeProfileMatrix`,
  `simplexDensityOp`, `classNormDensityOp`: amplitude profiles `ψ̂_y = √p̂_y`, amplitude matrix
  `Ψ̂`, and class-normalized density operator `ρ_CN`.
- `meanAmplitudeProfile`, `centeredAmplitudeMatrix`, `centeredCovarianceOp`, `secondMomentOp`:
  uncentered second-moment identity `ρ_CN = (1/k) ∑_y ψ̂_y ψ̂_yᵀ` and centered covariance variant.
- `bhattacharyyaAffinity`, `hellingerDist`: Bhattacharyya affinity `BC(p, q) ∈ [0, 1]` and
  Hellinger distance `H(p, q) = (1/√2) ‖√p - √q‖₂ = √(1 - BC(p, q)) ∈ [0, 1]`.
- `pmfOfSimplex`, `bhattacharyyaAffinity_eq_hellingerAffinity`,
  `hellingerDist_sq_eq_half_hellingerSq`: exact bridge to `InformationTheory.hellingerAffinity` and
  `InformationTheory.hellingerSq` via `PMF` on `Fin d`.
- `hellingerGram`, `hellingerGram_eq_kernel`, `hellingerKernel_psd_quad`,
  `hellingerKernel_posSemidef`, `hellingerGram_posSemidef`: `G = Ψ̂ᵀ Ψ̂` as empirical Bhattacharyya
  affinity matrix and PSD kernel proof.
- `bhattacharyya_eq_one_iff`, `bhattacharyya_eq_zero_of_disjoint`, `twoClassWitnessProfiles`,
  `twoClassWitnessProfiles_props`: exact boundary conditions (`G_{12} = 1 ↔ p₁ = p₂`, disjoint
  support implies `G_{12} = 0`) and nontrivial 2-class witness.

## Source correspondence

- `\label{subsec:normalized_population_model}` (`DMM_paper_v1.tex:514-576`):
  - `\label{def:class_normalized_profiles}` -> `classProfile`, `classProfileSimplex`,
    `amplitudeProfile`, `amplitudeProfileMatrix`, `classNormDensityOp`,
    `trace_amplitudeProfileMatrix_mul_transpose`, `classNormDensityOp_eq_inv_card_smul`,
    `classNormDensityOp_isDensityMatrix`, `classNormDensityOp_eq_secondMomentOp`,
    `centeredCovarianceOp`
- `\label{subsec:hellinger_kernel_pca}` (`DMM_paper_v1.tex:578-660`):
  - `\label{def:hellinger_bhattacharyya}` -> `bhattacharyyaAffinity`, `hellingerDist`,
    `hellingerDist_eq_sqrt_one_sub_bc`, `bhattacharyyaAffinity_mem_Icc`, `hellingerDist_mem_Icc`
  - `\label{char:hellinger_kernel}` -> `hellingerGram`, `hellingerGram_eq_kernel`
  - `\label{prop:hellinger_kernel_psd}` -> `hellingerKernel_psd_quad`, `hellingerKernel_posSemidef`,
    `hellingerGram_posSemidef`
- `\label{subsec:toy_example_bhattacharyya}` (`DMM_paper_v1.tex:1022-1035`):
  - `\label{ex:toy_bhattacharyya}` -> `bhattacharyya_eq_one_iff`,
    `bhattacharyya_eq_zero_of_disjoint`, `twoClassWitnessProfiles`,
    `twoClassWitnessProfiles_props`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_01975

open scoped BigOperators Matrix ENNReal

/-! ### Section 5.1: Class-Normalized Profiles and Density Operator `ρ_CN` -/

/-- Total class mass `s_y = ∑ i, F i y` of column `y` of frequency matrix `F`. -/
def classMass {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) : ℝ :=
  ∑ i : Fin d, F i y

/-- Unfolding lemma for `classMass`. -/
theorem classMass_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) :
    classMass F y = ∑ i : Fin d, F i y := rfl

/-- Total mass `S = ∑ y, classMass F y` of frequency matrix `F`. -/
def totalMass {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  ∑ y : Fin k, classMass F y

/-- Unfolding lemma for `totalMass`. -/
theorem totalMass_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    totalMass F = ∑ y : Fin k, classMass F y := rfl

/-- Probability-simplex membership predicate `Δ^{d-1} := {p : Fin d → ℝ | (∀ i, 0 ≤ p i) ∧
∑ i, p i = 1}`. -/
def IsProbSimplex {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 ≤ p i) ∧ ∑ i : Fin d, p i = 1

/-- Unfolding lemma for `IsProbSimplex`. -/
theorem isProbSimplex_def {d : ℕ} (p : Fin d → ℝ) :
    IsProbSimplex p ↔ (∀ i : Fin d, 0 ≤ p i) ∧ ∑ i : Fin d, p i = 1 := Iff.rfl

/-- Every canonical `Convexity.StdSimplex ℝ (Fin d)` satisfies `IsProbSimplex`. -/
theorem isProbSimplex_of_stdSimplex {d : ℕ} (p : Convexity.StdSimplex ℝ (Fin d)) :
    IsProbSimplex (fun i ↦ p.weights i) :=
  ⟨fun i ↦ p.weights_nonneg i, p.total_of_fintype⟩

/-- Class-normalized categorical profile `p̂_y(i) = F i y / ∑_j F j y`. -/
noncomputable def classProfile {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) : Fin d → ℝ :=
  fun i ↦ F i y / classMass F y

/-- Unfolding lemma for `classProfile`. -/
theorem classProfile_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) :
    classProfile F y = fun i ↦ F i y / classMass F y := rfl

/-- Entrywise evaluation of `classProfile`. -/
@[simp, grind =]
theorem classProfile_apply {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) (i : Fin d) :
    classProfile F y i = F i y / classMass F y := rfl

/-- When `F` has nonnegative entries and positive column sums `0 < classMass F y`,
`classProfile F y` satisfies `IsProbSimplex`. -/
theorem classProfile_isProbSimplex {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) {y : Fin k} (hy : 0 < classMass F y) :
    IsProbSimplex (classProfile F y) := by
  refine ⟨fun i ↦ div_nonneg (hF i y) hy.le, ?_⟩
  simp only [classProfile_apply, ← Finset.sum_div, classMass_def]
  exact div_self hy.ne'

/-- Bundled class-normalized profile in `Convexity.StdSimplex ℝ (Fin d)`. -/
noncomputable def classProfileSimplex {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ)
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y)
    (y : Fin k) : Convexity.StdSimplex ℝ (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm (classProfile F y)
  nonneg i := (classProfile_isProbSimplex hF (hy_pos y)).1 i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using (classProfile_isProbSimplex hF (hy_pos y)).2

/-- Entrywise evaluation of `classProfileSimplex`. -/
@[simp, grind =]
theorem classProfileSimplex_apply {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ)
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y)
    (y : Fin k) (i : Fin d) :
    (classProfileSimplex F hF hy_pos y).weights i = classProfile F y i := by
  simp [classProfileSimplex]

/-- Entrywise square-root embedding `Φ(p) = √p : Fin d → ℝ` on probability vectors. -/
noncomputable def amplitudeEmbed {d : ℕ} (p : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.sqrt (p i)

/-- Unfolding lemma for `amplitudeEmbed`. -/
theorem amplitudeEmbed_def {d : ℕ} (p : Fin d → ℝ) :
    amplitudeEmbed p = fun i ↦ Real.sqrt (p i) := rfl

/-- Entrywise evaluation of `amplitudeEmbed`. -/
@[simp, grind =]
theorem amplitudeEmbed_apply {d : ℕ} (p : Fin d → ℝ) (i : Fin d) :
    amplitudeEmbed p i = Real.sqrt (p i) := rfl

/-- For `p` satisfying `IsProbSimplex`, `∑ i, (amplitudeEmbed p i)^2 = 1`. -/
theorem sum_sq_amplitudeEmbed {d : ℕ} {p : Fin d → ℝ} (hp : IsProbSimplex p) :
    ∑ i : Fin d, amplitudeEmbed p i ^ 2 = 1 := by
  have hsq : ∀ i : Fin d, amplitudeEmbed p i ^ 2 = p i := fun i ↦ Real.sq_sqrt (hp.1 i)
  simp_rw [hsq]
  exact hp.2

/-- Euclidean unit-sphere norm of `amplitudeEmbed p` for `p` satisfying `IsProbSimplex`. -/
theorem norm_amplitudeEmbed {d : ℕ} {p : Fin d → ℝ} (hp : IsProbSimplex p) :
    ‖WithLp.toLp 2 (amplitudeEmbed p)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (amplitudeEmbed p)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact sum_sq_amplitudeEmbed hp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Class amplitude profile `ψ̂_y = √p̂_y` for class `y` of frequency matrix `F`. -/
noncomputable def amplitudeProfile {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) :
    Fin d → ℝ :=
  amplitudeEmbed (classProfile F y)

/-- Unfolding lemma for `amplitudeProfile`. -/
theorem amplitudeProfile_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) :
    amplitudeProfile F y = amplitudeEmbed (classProfile F y) := rfl

/-- Entrywise evaluation of `amplitudeProfile`. -/
@[simp, grind =]
theorem amplitudeProfile_apply {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) (i : Fin d) :
    amplitudeProfile F y i = Real.sqrt (classProfile F y i) := rfl

/-- Amplitude matrix `Ψ = [ψ_1 | ... | ψ_k] ∈ ℝ^{d × k}` assembled from simplex profiles
`p : Fin k → Convexity.StdSimplex ℝ (Fin d)`. -/
noncomputable def simplexAmplitudeMatrix {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i y ↦ amplitudeEmbed (fun j ↦ (p y).weights j) i

/-- Unfolding lemma for `simplexAmplitudeMatrix`. -/
theorem simplexAmplitudeMatrix_def {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    simplexAmplitudeMatrix p = Matrix.of fun i y ↦ amplitudeEmbed (fun j ↦ (p y).weights j) i :=
  rfl

/-- Entrywise evaluation of `simplexAmplitudeMatrix`. -/
@[simp, grind =]
theorem simplexAmplitudeMatrix_apply {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (i : Fin d) (y : Fin k) :
    simplexAmplitudeMatrix p i y = Real.sqrt ((p y).weights i) := rfl

/-- Class-normalized amplitude matrix `Ψ̂` constructed from frequency matrix `F`. -/
noncomputable def amplitudeProfileMatrix {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i y ↦ amplitudeProfile F y i

/-- Unfolding lemma for `amplitudeProfileMatrix`. -/
theorem amplitudeProfileMatrix_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    amplitudeProfileMatrix F = Matrix.of fun i y ↦ amplitudeProfile F y i := rfl

/-- Entrywise evaluation of `amplitudeProfileMatrix`. -/
@[simp, grind =]
theorem amplitudeProfileMatrix_apply {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ)
    (i : Fin d) (y : Fin k) :
    amplitudeProfileMatrix F i y = Real.sqrt (classProfile F y i) := rfl

/-- Relation between `amplitudeProfileMatrix F` and `simplexAmplitudeMatrix` when column sums are
strictly positive. -/
theorem amplitudeProfileMatrix_eq_simplexAmplitudeMatrix {d k : ℕ}
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    amplitudeProfileMatrix F = simplexAmplitudeMatrix (classProfileSimplex F hF hy_pos) := by
  ext i y
  simp

/-- `tr(Ψ Ψᵀ) = k` for any family of simplex profiles `p : Fin k → Convexity.StdSimplex ℝ (Fin d)`.
-/
theorem trace_simplexAmplitudeMatrix_mul_transpose {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    (simplexAmplitudeMatrix p * (simplexAmplitudeMatrix p)ᵀ).trace = (k : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    simplexAmplitudeMatrix_apply]
  have hcomm :
      (∑ i : Fin d, ∑ y : Fin k, Real.sqrt ((p y).weights i) * Real.sqrt ((p y).weights i)) =
      ∑ y : Fin k, ∑ i : Fin d, Real.sqrt ((p y).weights i) * Real.sqrt ((p y).weights i) :=
    Finset.sum_comm
  rw [hcomm]
  have hcol : ∀ y : Fin k,
      ∑ i : Fin d, Real.sqrt ((p y).weights i) * Real.sqrt ((p y).weights i) = 1 := fun y ↦ by
    have hsq : ∀ i : Fin d,
        Real.sqrt ((p y).weights i) * Real.sqrt ((p y).weights i) = (p y).weights i := fun i ↦
      Real.mul_self_sqrt ((p y).weights_nonneg i)
    simp_rw [hsq]
    exact (p y).total_of_fintype
  simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- `tr(Ψ̂ Ψ̂ᵀ) = k` for any nonnegative `F` with strictly positive class masses. -/
theorem trace_amplitudeProfileMatrix_mul_transpose {d k : ℕ}
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    (amplitudeProfileMatrix F * (amplitudeProfileMatrix F)ᵀ).trace = (k : ℝ) := by
  rw [amplitudeProfileMatrix_eq_simplexAmplitudeMatrix hF hy_pos]
  exact trace_simplexAmplitudeMatrix_mul_transpose _

/-- Class-normalized density operator `ρ_CN(F) := densityMatrix (amplitudeProfileMatrix F)`. -/
noncomputable def classNormDensityOp {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  densityMatrix (amplitudeProfileMatrix F)

/-- Unfolding lemma for `classNormDensityOp`. -/
theorem classNormDensityOp_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    classNormDensityOp F = densityMatrix (amplitudeProfileMatrix F) := rfl

/-- Normalized second-moment density operator `ρ_★(p) := (1/k) * Ψ Ψᵀ` for simplex profiles
`p : Fin k → Convexity.StdSimplex ℝ (Fin d)`. -/
noncomputable def simplexDensityOp {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((k : ℝ)⁻¹) • (simplexAmplitudeMatrix p * (simplexAmplitudeMatrix p)ᵀ)

/-- Unfolding lemma for `simplexDensityOp`. -/
theorem simplexDensityOp_def {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    simplexDensityOp p = ((k : ℝ)⁻¹) • (simplexAmplitudeMatrix p * (simplexAmplitudeMatrix p)ᵀ) :=
  rfl

/-- Entrywise evaluation of `simplexDensityOp p`. -/
@[simp, grind =]
theorem simplexDensityOp_apply {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (i j : Fin d) :
    simplexDensityOp p i j =
      (k : ℝ)⁻¹ * ∑ y : Fin k, Real.sqrt ((p y).weights i) * Real.sqrt ((p y).weights j) := by
  simp only [simplexDensityOp, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, simplexAmplitudeMatrix_apply]

/-- `simplexDensityOp p` equals `densityMatrix (simplexAmplitudeMatrix p)`. -/
theorem simplexDensityOp_eq_densityMatrix {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    simplexDensityOp p = densityMatrix (simplexAmplitudeMatrix p) := by
  rw [simplexDensityOp_def, densityMatrix_def, trace_simplexAmplitudeMatrix_mul_transpose]

/-- Explicit form `ρ_CN(F) = (1/k) • (Ψ̂ Ψ̂ᵀ)` when class masses are positive. -/
theorem classNormDensityOp_eq_inv_card_smul {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    classNormDensityOp F =
      ((k : ℝ)⁻¹) • (amplitudeProfileMatrix F * (amplitudeProfileMatrix F)ᵀ) := by
  rw [classNormDensityOp_def, densityMatrix_def,
    trace_amplitudeProfileMatrix_mul_transpose hF hy_pos]

/-- Second-moment representation `(1/k) • ∑ y, vecMulVec ψ_y ψ_y`. -/
noncomputable def secondMomentOp {d k : ℕ} (ψ : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((k : ℝ)⁻¹) • ∑ y : Fin k, Matrix.vecMulVec (ψ y) (ψ y)

/-- Unfolding lemma for `secondMomentOp`. -/
theorem secondMomentOp_def {d k : ℕ} (ψ : Fin k → Fin d → ℝ) :
    secondMomentOp ψ = ((k : ℝ)⁻¹) • ∑ y : Fin k, Matrix.vecMulVec (ψ y) (ψ y) := rfl

/-- `simplexDensityOp p` equals `secondMomentOp (fun y ↦ √(p y))`. -/
theorem simplexDensityOp_eq_secondMomentOp {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    simplexDensityOp p = secondMomentOp (fun y ↦ amplitudeEmbed (fun i ↦ (p y).weights i)) := by
  ext i j
  simp only [simplexDensityOp_apply, secondMomentOp, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply, amplitudeEmbed_apply]

/-- `classNormDensityOp F` equals `secondMomentOp (amplitudeProfile F)` under positive column sums.
-/
theorem classNormDensityOp_eq_secondMomentOp {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    classNormDensityOp F = secondMomentOp (amplitudeProfile F) := by
  rw [classNormDensityOp_eq_inv_card_smul hF hy_pos, secondMomentOp_def]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    amplitudeProfileMatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, amplitudeProfile_apply]

/-- When `0 < k`, `simplexDensityOp p` is a density matrix (`Matrix.IsDensityMatrix`). -/
theorem simplexDensityOp_isDensityMatrix {d k : ℕ} (hk : 0 < k)
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    (simplexDensityOp p).IsDensityMatrix := by
  rw [simplexDensityOp_eq_densityMatrix]
  refine densityMatrix_isDensityMatrix ?_
  intro h0
  have htr := trace_simplexAmplitudeMatrix_mul_transpose p
  rw [h0, Matrix.zero_mul, Matrix.trace_zero] at htr
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact hk_ne htr.symm

/-- When `0 < k` and every class has positive mass, `classNormDensityOp F` is a density matrix. -/
theorem classNormDensityOp_isDensityMatrix {d k : ℕ} (hk : 0 < k)
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    (classNormDensityOp F).IsDensityMatrix := by
  rw [classNormDensityOp_def, amplitudeProfileMatrix_eq_simplexAmplitudeMatrix hF hy_pos,
    ← simplexDensityOp_eq_densityMatrix]
  exact simplexDensityOp_isDensityMatrix hk _

/-- Mean amplitude profile `ψ̄ = (1/k) ∑ y, ψ_y`. -/
noncomputable def meanAmplitudeProfile {d k : ℕ} (ψ : Fin k → Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ((k : ℝ)⁻¹) * ∑ y : Fin k, ψ y i

/-- Centered amplitude matrix with columns `ψ_y - ψ̄`. -/
noncomputable def centeredAmplitudeMatrix {d k : ℕ} (ψ : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i y ↦ ψ y i - meanAmplitudeProfile ψ i

/-- Centered covariance density operator `densityMatrix (centeredAmplitudeMatrix ψ)`. -/
noncomputable def centeredCovarianceOp {d k : ℕ} (ψ : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  densityMatrix (centeredAmplitudeMatrix ψ)

/-- Centered covariance operator is symmetric and positive semidefinite. -/
theorem centeredCovarianceOp_posSemidef {d k : ℕ} (ψ : Fin k → Fin d → ℝ) :
    (centeredCovarianceOp ψ).PosSemidef :=
  densityMatrix_posSemidef _

/-- Centered covariance operator is a density matrix whenever amplitude profiles are not all
equal. -/
theorem centeredCovarianceOp_isDensityMatrix {d k : ℕ} {ψ : Fin k → Fin d → ℝ}
    (hne : centeredAmplitudeMatrix ψ ≠ 0) :
    (centeredCovarianceOp ψ).IsDensityMatrix :=
  densityMatrix_isDensityMatrix hne

/-! ### Section 5.2: Hellinger Geometry and Bhattacharyya Kernel -/

/-- Bhattacharyya affinity `BC(p, q) := ∑ i, √(p i * q i)` on `Fin d → ℝ`. -/
noncomputable def bhattacharyyaAffinity {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, Real.sqrt (p i * q i)

/-- Unfolding lemma for `bhattacharyyaAffinity`. -/
theorem bhattacharyyaAffinity_def {d : ℕ} (p q : Fin d → ℝ) :
    bhattacharyyaAffinity p q = ∑ i : Fin d, Real.sqrt (p i * q i) := rfl

/-- `bhattacharyyaAffinity` is symmetric: `BC(p, q) = BC(q, p)`. -/
theorem bhattacharyyaAffinity_comm {d : ℕ} (p q : Fin d → ℝ) :
    bhattacharyyaAffinity p q = bhattacharyyaAffinity q p := by
  simp only [bhattacharyyaAffinity_def, mul_comm]

/-- `bhattacharyyaAffinity` is nonnegative. -/
theorem bhattacharyyaAffinity_nonneg {d : ℕ} (p q : Fin d → ℝ) :
    0 ≤ bhattacharyyaAffinity p q :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Inner-product representation `BC(p, q) = ∑ i, √(p i) * √(q i)` when `0 ≤ p i`. -/
theorem bhattacharyyaAffinity_eq_inner {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ i, 0 ≤ p i) (q : Fin d → ℝ) :
    bhattacharyyaAffinity p q = ∑ i : Fin d, amplitudeEmbed p i * amplitudeEmbed q i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [amplitudeEmbed_apply, amplitudeEmbed_apply, Real.sqrt_mul (hp i)]

/-- Cauchy–Schwarz upper bound `BC(p, q) ≤ 1` for `p, q` satisfying `IsProbSimplex`. -/
theorem bhattacharyyaAffinity_le_one {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbSimplex p) (hq : IsProbSimplex q) :
    bhattacharyyaAffinity p q ≤ 1 := by
  have h2ab : ∀ i : Fin d, 2 * Real.sqrt (p i * q i) ≤ p i + q i := fun i ↦ by
    have hsq : 0 ≤ (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)] at hsq
    have hmul : Real.sqrt (p i * q i) = Real.sqrt (p i) * Real.sqrt (q i) :=
      Real.sqrt_mul (hp.1 i) _
    linarith
  have hsum : 2 * bhattacharyyaAffinity p q ≤ ∑ i : Fin d, (p i + q i) := by
    rw [bhattacharyyaAffinity_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h2ab i
  rw [Finset.sum_add_distrib, hp.2, hq.2] at hsum
  linarith

/-- Range `BC(p, q) ∈ [0, 1]` on the probability simplex. -/
theorem bhattacharyyaAffinity_mem_Icc {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbSimplex p) (hq : IsProbSimplex q) :
    bhattacharyyaAffinity p q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bhattacharyyaAffinity_nonneg p q, bhattacharyyaAffinity_le_one hp hq⟩

/-- Self-affinity `BC(p, p) = 1` for `p` satisfying `IsProbSimplex`. -/
theorem bhattacharyyaAffinity_self {d : ℕ} {p : Fin d → ℝ} (hp : IsProbSimplex p) :
    bhattacharyyaAffinity p p = 1 := by
  rw [bhattacharyyaAffinity_eq_inner hp.1 p]
  have h : ∀ i : Fin d, amplitudeEmbed p i * amplitudeEmbed p i = p i := fun i ↦
    Real.mul_self_sqrt (hp.1 i)
  simp_rw [h]
  exact hp.2

/-- Hellinger distance `H(p, q) := (1 / √2) * ‖√p - √q‖₂` on `Fin d → ℝ`. -/
noncomputable def hellingerDist {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (amplitudeEmbed p) - WithLp.toLp 2 (amplitudeEmbed q)‖

/-- Unfolding lemma for `hellingerDist`. -/
theorem hellingerDist_def {d : ℕ} (p q : Fin d → ℝ) :
    hellingerDist p q =
      (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (amplitudeEmbed p) - WithLp.toLp 2 (amplitudeEmbed q)‖ :=
  rfl

/-- Nonnegativity of `hellingerDist`. -/
theorem hellingerDist_nonneg {d : ℕ} (p q : Fin d → ℝ) : 0 ≤ hellingerDist p q :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) (norm_nonneg _)

/-- Symmetry of `hellingerDist`. -/
theorem hellingerDist_comm {d : ℕ} (p q : Fin d → ℝ) : hellingerDist p q = hellingerDist q p := by
  simp only [hellingerDist_def, norm_sub_rev]

/-- Squared Euclidean distance of amplitude embeddings equals `2 * (1 - BC(p, q))`. -/
theorem norm_sq_amplitudeEmbed_sub {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbSimplex p) (hq : IsProbSimplex q) :
    ‖WithLp.toLp 2 (amplitudeEmbed p) - WithLp.toLp 2 (amplitudeEmbed q)‖ ^ 2 =
      2 * (1 - bhattacharyyaAffinity p q) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin d, (amplitudeEmbed p i - amplitudeEmbed q i) ^ 2 =
      p i + q i - 2 * Real.sqrt (p i * q i) := fun i ↦ by
    rw [sub_sq, amplitudeEmbed_apply, amplitudeEmbed_apply, Real.sq_sqrt (hp.1 i),
      Real.sq_sqrt (hq.1 i)]
    have hmul : Real.sqrt (p i * q i) = Real.sqrt (p i) * Real.sqrt (q i) :=
      Real.sqrt_mul (hp.1 i) _
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2, ← Finset.mul_sum,
    ← bhattacharyyaAffinity_def]
  ring

/-- Identity `H(p, q)^2 = 1 - BC(p, q)` for `p, q` satisfying `IsProbSimplex`. -/
theorem hellingerDist_sq {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbSimplex p) (hq : IsProbSimplex q) :
    hellingerDist p q ^ 2 = 1 - bhattacharyyaAffinity p q := by
  rw [hellingerDist_def, mul_pow, inv_pow, Real.sq_sqrt (by norm_num),
    norm_sq_amplitudeEmbed_sub hp hq]
  ring

/-- Identity `H(p, q) = √(1 - BC(p, q))` for `p, q` satisfying `IsProbSimplex`. -/
theorem hellingerDist_eq_sqrt_one_sub_bc {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbSimplex p) (hq : IsProbSimplex q) :
    hellingerDist p q = Real.sqrt (1 - bhattacharyyaAffinity p q) := by
  rw [← hellingerDist_sq hp hq, Real.sqrt_sq (hellingerDist_nonneg p q)]

/-- Range `H(p, q) ∈ [0, 1]` on the probability simplex. -/
theorem hellingerDist_mem_Icc {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbSimplex p) (hq : IsProbSimplex q) :
    hellingerDist p q ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hellingerDist_nonneg p q, ?_⟩
  rw [hellingerDist_eq_sqrt_one_sub_bc hp hq]
  refine Real.sqrt_le_one.mpr ?_
  linarith [bhattacharyyaAffinity_nonneg p q]

/-- Build a canonical `PMF (Fin d)` from `p : Convexity.StdSimplex ℝ (Fin d)` to bridge to
`InformationTheory` declarations. -/
noncomputable def pmfOfSimplex {d : ℕ} (p : Convexity.StdSimplex ℝ (Fin d)) : PMF (Fin d) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i),
      p.total_of_fintype, ENNReal.ofReal_one])

/-- Evaluation of `pmfOfSimplex`. -/
@[simp]
theorem pmfOfSimplex_apply {d : ℕ} (p : Convexity.StdSimplex ℝ (Fin d)) (i : Fin d) :
    pmfOfSimplex p i = ENNReal.ofReal (p.weights i) := by
  simp [pmfOfSimplex]

/-- Exact agreement of `bhattacharyyaAffinity` with `InformationTheory.bhattacharyyaCoeff` on
`Fin d`. -/
theorem bhattacharyyaAffinity_eq_bhattacharyyaCoeff {d : ℕ}
    (p q : Convexity.StdSimplex ℝ (Fin d)) :
    bhattacharyyaAffinity (fun i ↦ p.weights i) (fun i ↦ q.weights i) =
      InformationTheory.bhattacharyyaCoeff (fun x : Bool ↦ if x then pmfOfSimplex p else
        pmfOfSimplex q) true false := by
  simp only [bhattacharyyaAffinity_def, InformationTheory.bhattacharyyaCoeff_def, ↓reduceIte,
    Bool.false_eq_true, pmfOfSimplex_apply, ENNReal.toReal_ofReal (p.weights_nonneg _),
    ENNReal.toReal_ofReal (q.weights_nonneg _)]

/-- Bridge to `InformationTheory.hellingerAffinity` on `PMF` measures over `Fin d`. -/
theorem bhattacharyyaAffinity_eq_hellingerAffinity {d : ℕ}
    (p q : Convexity.StdSimplex ℝ (Fin d)) :
    bhattacharyyaAffinity (fun i ↦ p.weights i) (fun i ↦ q.weights i) =
      InformationTheory.hellingerAffinity (pmfOfSimplex p).toMeasure
        (pmfOfSimplex q).toMeasure := by
  have hcount_ac : ∀ r : Convexity.StdSimplex ℝ (Fin d),
      MeasureTheory.Measure.AbsolutelyContinuous (pmfOfSimplex r).toMeasure
        MeasureTheory.Measure.count := by
    intro r s hs
    have h0 : s = ∅ := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hi
      have h1 : (1 : ℝ≥0∞) ≤ MeasureTheory.Measure.count s := by
        rw [← MeasureTheory.Measure.count_singleton' (measurableSet_singleton i)]
        exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hi)
      rw [hs] at h1
      norm_num at h1
    subst h0
    simp
  rw [InformationTheory.hellingerAffinity_eq_integral_of_ac (hcount_ac p) (hcount_ac q),
    MeasureTheory.integral_count, bhattacharyyaAffinity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrn : ∀ r : Convexity.StdSimplex ℝ (Fin d),
      ((pmfOfSimplex r).toMeasure.rnDeriv MeasureTheory.Measure.count i).toReal =
        r.weights i := by
    intro r
    have heq : (pmfOfSimplex r).toMeasure.rnDeriv MeasureTheory.Measure.count i =
        (pmfOfSimplex r).toMeasure {i} := by
      have hsub := MeasureTheory.Measure.withDensity_rnDeriv_eq
        (pmfOfSimplex r).toMeasure MeasureTheory.Measure.count (hcount_ac r)
      have hpt := congrArg (fun μ : MeasureTheory.Measure (Fin d) ↦ μ {i}) hsub
      simpa [MeasureTheory.withDensity_apply _ (measurableSet_singleton i),
        MeasureTheory.lintegral_singleton] using hpt
    rw [heq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      pmfOfSimplex_apply, ENNReal.toReal_ofReal (r.weights_nonneg i)]
  rw [hrn p, hrn q]

/-- Bridge between squared Hellinger distance `hellingerDist p q ^ 2` and
`InformationTheory.hellingerSq`: `H(p, q)^2 = (1/2) * hellingerSq μ_p μ_q`. -/
theorem hellingerDist_sq_eq_half_hellingerSq {d : ℕ} (p q : Convexity.StdSimplex ℝ (Fin d)) :
    hellingerDist (fun i ↦ p.weights i) (fun i ↦ q.weights i) ^ 2 =
      2⁻¹ * InformationTheory.hellingerSq
        (pmfOfSimplex p).toMeasure (pmfOfSimplex q).toMeasure := by
  rw [hellingerDist_sq (isProbSimplex_of_stdSimplex p) (isProbSimplex_of_stdSimplex q),
    InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity,
    bhattacharyyaAffinity_eq_hellingerAffinity p q]
  ring

/-- Class-class Gram matrix `G = Ψ̂ᵀ Ψ̂ ∈ ℝ^{k × k}` for simplex amplitude matrix `Ψ̂`. -/
noncomputable def hellingerGram {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    Matrix (Fin k) (Fin k) ℝ :=
  (simplexAmplitudeMatrix p)ᵀ * simplexAmplitudeMatrix p

/-- Unfolding lemma for `hellingerGram`. -/
theorem hellingerGram_def {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    hellingerGram p = (simplexAmplitudeMatrix p)ᵀ * simplexAmplitudeMatrix p := rfl

/-- `hellingerGram p y y'` equals the Bhattacharyya affinity `bhattacharyyaAffinity (p y) (p y')`.
-/
theorem hellingerGram_eq_kernel {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (y y' : Fin k) :
    hellingerGram p y y' =
      bhattacharyyaAffinity (fun i ↦ (p y).weights i) (fun i ↦ (p y').weights i) := by
  simp only [hellingerGram, Matrix.mul_apply, Matrix.transpose_apply, simplexAmplitudeMatrix_apply]
  rw [bhattacharyyaAffinity_eq_inner (fun i ↦ (p y).weights_nonneg i)]
  rfl

/-- Positive-semidefinite quadratic form of `K_Hel`:
`∑ y y', a y * a y' * BC(p y, p y') = ∑ i, (∑ y, a y * √(p y i))^2 ≥ 0`. -/
theorem hellingerKernel_psd_quad {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (a : Fin k → ℝ) :
    ∑ y : Fin k, ∑ y' : Fin k,
        a y * a y' * bhattacharyyaAffinity (fun i ↦ (p y).weights i) (fun i ↦ (p y').weights i) =
      ∑ i : Fin d, (∑ y : Fin k, a y * Real.sqrt ((p y).weights i)) ^ 2 := by
  have hterm : ∀ y y',
      a y * a y' * bhattacharyyaAffinity (fun i ↦ (p y).weights i) (fun i ↦ (p y').weights i) =
      ∑ i : Fin d, (a y * Real.sqrt ((p y).weights i)) * (a y' * Real.sqrt ((p y').weights i)) :=
    fun y y' ↦ by
      rw [bhattacharyyaAffinity_eq_inner (fun i ↦ (p y).weights_nonneg i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [amplitudeEmbed_apply]
      ring
  simp_rw [hterm]
  have hinner : ∀ y : Fin k, (∑ y' : Fin k, ∑ i : Fin d,
      (a y * Real.sqrt ((p y).weights i)) * (a y' * Real.sqrt ((p y').weights i))) =
      ∑ i : Fin d, ∑ y' : Fin k,
        (a y * Real.sqrt ((p y).weights i)) * (a y' * Real.sqrt ((p y').weights i)) :=
    fun y ↦ Finset.sum_comm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]

/-- Nonnegativity of quadratic forms of the Hellinger/Bhattacharyya affinity kernel. -/
theorem hellingerKernel_posSemidef {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d))
    (a : Fin k → ℝ) :
    0 ≤ ∑ y : Fin k, ∑ y' : Fin k,
      a y * a y' * bhattacharyyaAffinity (fun i ↦ (p y).weights i) (fun i ↦ (p y').weights i) := by
  rw [hellingerKernel_psd_quad]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Gram matrix `hellingerGram p = Ψ̂ᵀ Ψ̂` is symmetric and positive semidefinite. -/
theorem hellingerGram_posSemidef {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    (hellingerGram p).PosSemidef := by
  simpa only [hellingerGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (simplexAmplitudeMatrix p)

/-! ### Section 5.5: Minimal Worked Two-Class Bhattacharyya Example -/

/-- Exact characterization `BC(p₁, p₂) = 1 ↔ p₁ = p₂` on `IsProbSimplex`. -/
theorem bhattacharyya_eq_one_iff {d : ℕ} {p₁ p₂ : Fin d → ℝ}
    (hp₁ : IsProbSimplex p₁) (hp₂ : IsProbSimplex p₂) :
    bhattacharyyaAffinity p₁ p₂ = 1 ↔ p₁ = p₂ := by
  constructor
  · intro hbc
    have hnorm :
        ‖WithLp.toLp 2 (amplitudeEmbed p₁) - WithLp.toLp 2 (amplitudeEmbed p₂)‖ ^ 2 = 0 := by
      rw [norm_sq_amplitudeEmbed_sub hp₁ hp₂, hbc]
      norm_num
    have hdiff : WithLp.toLp 2 (amplitudeEmbed p₁) = WithLp.toLp 2 (amplitudeEmbed p₂) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    ext i
    have hi : Real.sqrt (p₁ i) = Real.sqrt (p₂ i) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hdiff
      simpa [amplitudeEmbed_apply] using this
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hi
    simpa [Real.sq_sqrt (hp₁.1 i), Real.sq_sqrt (hp₂.1 i)] using hsq
  · rintro rfl
    exact bhattacharyyaAffinity_self hp₁

/-- When `p₁` and `p₂` have disjoint supports (`∀ i, p₁ i * p₂ i = 0`), their Bhattacharyya
affinity vanishes (`BC(p₁, p₂) = 0`). -/
theorem bhattacharyya_eq_zero_of_disjoint {d : ℕ} {p₁ p₂ : Fin d → ℝ}
    (hdisj : ∀ i : Fin d, p₁ i * p₂ i = 0) :
    bhattacharyyaAffinity p₁ p₂ = 0 := by
  rw [bhattacharyyaAffinity_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hdisj i]

/-- Minimal 2-class witness on `d = 2` (`p₁ = (1, 0)`, `p₂ = (0, 1)`), giving orthogonal amplitude
profiles (`G = I₂`, `BC(p₁, p₂) = 0`, `H(p₁, p₂) = 1`). -/
noncomputable def twoClassWitnessProfiles : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)
  | ⟨0, _⟩ => Convexity.StdSimplex.single 0
  | ⟨1, _⟩ => Convexity.StdSimplex.single 1

/-- Properties of `twoClassWitnessProfiles`: `G_{0,1} = 0`, `G_{0,0} = 1`, `H(p_0, p_1) = 1`,
and `(hellingerGram twoClassWitnessProfiles).PosSemidef`. -/
theorem twoClassWitnessProfiles_props :
    hellingerGram twoClassWitnessProfiles 0 1 = 0 ∧
      hellingerGram twoClassWitnessProfiles 0 0 = 1 ∧
      hellingerDist (fun i ↦ (twoClassWitnessProfiles 0).weights i)
        (fun i ↦ (twoClassWitnessProfiles 1).weights i) = 1 ∧
      (hellingerGram twoClassWitnessProfiles).PosSemidef := by
  have h01 : hellingerGram twoClassWitnessProfiles 0 1 = 0 := by
    rw [hellingerGram_eq_kernel]
    refine bhattacharyya_eq_zero_of_disjoint fun i ↦ ?_
    fin_cases i <;> simp [twoClassWitnessProfiles]
  have h00 : hellingerGram twoClassWitnessProfiles 0 0 = 1 := by
    rw [hellingerGram_eq_kernel]
    exact bhattacharyyaAffinity_self (isProbSimplex_of_stdSimplex (twoClassWitnessProfiles 0))
  have hH : hellingerDist (fun i ↦ (twoClassWitnessProfiles 0).weights i)
      (fun i ↦ (twoClassWitnessProfiles 1).weights i) = 1 := by
    rw [hellingerDist_eq_sqrt_one_sub_bc (isProbSimplex_of_stdSimplex (twoClassWitnessProfiles 0))
      (isProbSimplex_of_stdSimplex (twoClassWitnessProfiles 1))]
    have hb : bhattacharyyaAffinity (fun i ↦ (twoClassWitnessProfiles 0).weights i)
        (fun i ↦ (twoClassWitnessProfiles 1).weights i) = 0 := by
      simpa [hellingerGram_eq_kernel] using h01
    rw [hb]
    norm_num
  exact ⟨h01, h00, hH, hellingerGram_posSemidef twoClassWitnessProfiles⟩

end Papers.arxiv_2603_01975
