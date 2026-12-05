module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen,
   Altti Jääskeläinen, Ville Kolehmainen, "Projections for handling uncertainties and enabling
   domain truncation in diffuse optical tomography", arXiv:2604.26548 (v1),
   https://arxiv.org/abs/2604.26548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FinCases

/-!
# Diffuse Optical Tomography: Optical Parameters, Prior Covariance, and Noise Model

This module formalizes the computational setup, Gaussian spatial prior covariance, sparse
truncation operator, diagonal two-block measurement noise covariance, and $L^2$ reconstruction
error for frequency-domain diffuse optical tomography (DOT) from `arXiv:2604.26548v1`.

## Main declarations

- `Papers.arxiv_2604_26548.TissueType`, `Papers.arxiv_2604_26548.baselineMuA`,
  `Papers.arxiv_2604_26548.baselineMuS`, `Papers.arxiv_2604_26548.baselineAnisotropy`,
  `Papers.arxiv_2604_26548.baselineRefractiveIndex`,
  `Papers.arxiv_2604_26548.case3TrueMuA`, `Papers.arxiv_2604_26548.case3PerturbedGM`,
  `Papers.arxiv_2604_26548.case3PerturbedWM`: segmented neonatal head tissue classes and
  wavelength-adapted optical parameters and Case 3 absorption perturbations.
- `Papers.arxiv_2604_26548.IsAdmissibleOptodePair`,
  `Papers.arxiv_2604_26548.admissibleOptodePairs`, `Papers.arxiv_2604_26548.fovVoxels`:
  distance-thresholded source--detector pair admissibility and 1% sensitivity field-of-view.
- `Papers.arxiv_2604_26548.sqExpCovMatrix`, `Papers.arxiv_2604_26548.sqExpCovMatrix_posSemidef`,
  `Papers.arxiv_2604_26548.sqExpCovMatrix_posDef`: squared-exponential Gaussian spatial prior
  covariance $\Gamma^0_{x_{\mathrm{total}}}$ and unconditional positive semidefiniteness / strict
  positive definiteness proofs via Bochner's representation against `stdGaussian` and linear
  independence of additive characters.
- `Papers.arxiv_2604_26548.truncatedSqExpCovMatrix`,
  `Papers.arxiv_2604_26548.dotTruncatedPriorCov`,
  `Papers.arxiv_2604_26548.truncatedSqExpCovMatrix_gt_iff_norm_sq_lt`,
  `Papers.arxiv_2604_26548.truncatedSqExpCovMatrix_truncationCounterexample_not_posSemidef`,
  `Papers.arxiv_2604_26548.truncatedSqExpCovMatrix_singularCounterexample_det_eq_zero`:
  thresholded sparse prior covariance $\Gamma_{x_{\mathrm{total}}}$, ROI/RONI block restrictions,
  exact Euclidean distance cutoff, and concrete 3D Euclidean witnesses showing that truncation can
  destroy positive definiteness and invertibility.
- `Papers.arxiv_2604_26548.logAmpNoiseStd`, `Papers.arxiv_2604_26548.phaseNoiseStd`,
  `Papers.arxiv_2604_26548.dotNoiseCov`, `Papers.arxiv_2604_26548.dotNoiseCov_posDef_iff`,
  `Papers.arxiv_2604_26548.dotNoiseCov_inv_eq`,
  `Papers.arxiv_2604_26548.dotNoiseCov_commute_fromBlocks`,
  `Papers.arxiv_2604_26548.l2ReconstructionError`: two-block diagonal measurement noise covariance
  $\Gamma_e$ and ROI $L^2$ reconstruction error.

## Source correspondence

- `projection_manuscript_AH_NH_AJ.tex` (`arXiv:2604.26548v1`):
  - Section 5.1 (`\label{sec:experimental}`, lines 368--387) and
    Section 6.3 (`\label{sec:case3}`, lines 521--531): `TissueType`, `baselineMuA`,
    `baselineMuS`, `baselineAnisotropy`, `baselineRefractiveIndex`, `case3TrueMuA`,
    `case3PerturbedGM`, `case3PerturbedWM`.
  - Section 5.2--5.3 (`\label{sec:FOV}`, lines 389--406): `IsAdmissibleOptodePair`,
    `admissibleOptodePairs`, `fovVoxels`.
  - Section 5.4 (`\label{eq:truncation}`, lines 407--428): `sqExpCovMatrix`,
    `truncatedSqExpCovMatrix`, `dotTruncatedPriorCov`, and concrete counterexamples for lines
    426--428.
  - Section 5.4 (lines 428--438) and Section 6 (`\label{sec:numerics}`, lines 442--558):
    `logAmpNoiseStd`, `phaseNoiseStd`, `dotNoiseCov`, `l2ReconstructionError`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_26548

open Complex Matrix MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

/-! ### Segmented neonatal tissue optical parameters -/

/-- The five segmented tissue types in the neonatal head model: combined scalp and skull
(`scalpSkull`), subarachnoid cerebrospinal fluid (`csf1`), sulci and ventricles cerebrospinal
fluid (`csf2`), gray matter (`grayMatter`), and white matter (`whiteMatter`). -/
inductive TissueType : Type
  | scalpSkull
  | csf1
  | csf2
  | grayMatter
  | whiteMatter
  deriving DecidableEq, Repr

instance : Fintype TissueType where
  elems := {.scalpSkull, .csf1, .csf2, .grayMatter, .whiteMatter}
  complete t := by cases t <;> simp

/-- Baseline absorption coefficient $\mu_a$ (in $\mathrm{mm}^{-1}$) at 798\,nm for each tissue
type in the neonatal head model. -/
def baselineMuA : TissueType → ℝ
  | .scalpSkull => 0.015
  | .csf1 => 0.004
  | .csf2 => 0.002
  | .grayMatter => 0.048
  | .whiteMatter => 0.037

theorem baselineMuA_def (t : TissueType) :
    baselineMuA t = match t with
      | .scalpSkull => 0.015 | .csf1 => 0.004 | .csf2 => 0.002
      | .grayMatter => 0.048 | .whiteMatter => 0.037 := by
  cases t <;> rfl

@[simp, grind =] theorem baselineMuA_scalpSkull : baselineMuA .scalpSkull = 0.015 := rfl
@[simp, grind =] theorem baselineMuA_csf1 : baselineMuA .csf1 = 0.004 := rfl
@[simp, grind =] theorem baselineMuA_csf2 : baselineMuA .csf2 = 0.002 := rfl
@[simp, grind =] theorem baselineMuA_grayMatter : baselineMuA .grayMatter = 0.048 := rfl
@[simp, grind =] theorem baselineMuA_whiteMatter : baselineMuA .whiteMatter = 0.037 := rfl

/-- Every baseline tissue absorption coefficient is strictly positive. -/
theorem baselineMuA_pos (t : TissueType) : 0 < baselineMuA t := by cases t <;> norm_num

/-- `csf2` has the smallest baseline absorption coefficient among the five tissue types. -/
theorem baselineMuA_csf2_le (t : TissueType) : baselineMuA .csf2 ≤ baselineMuA t := by
  cases t <;> norm_num

/-- `grayMatter` has the largest baseline absorption coefficient among the five tissue types. -/
theorem baselineMuA_le_grayMatter (t : TissueType) : baselineMuA t ≤ baselineMuA .grayMatter := by
  cases t <;> norm_num

/-- Baseline scattering coefficient $\mu_s$ (in $\mathrm{mm}^{-1}$) at 798\,nm for each tissue
type in the neonatal head model. -/
def baselineMuS : TissueType → ℝ
  | .scalpSkull => 16
  | .csf1 => 1.6
  | .csf2 => 0.4
  | .grayMatter => 5
  | .whiteMatter => 10

theorem baselineMuS_def (t : TissueType) :
    baselineMuS t = match t with
      | .scalpSkull => 16 | .csf1 => 1.6 | .csf2 => 0.4
      | .grayMatter => 5 | .whiteMatter => 10 := by
  cases t <;> rfl

@[simp, grind =] theorem baselineMuS_scalpSkull : baselineMuS .scalpSkull = 16 := rfl
@[simp, grind =] theorem baselineMuS_csf1 : baselineMuS .csf1 = 1.6 := rfl
@[simp, grind =] theorem baselineMuS_csf2 : baselineMuS .csf2 = 0.4 := rfl
@[simp, grind =] theorem baselineMuS_grayMatter : baselineMuS .grayMatter = 5 := rfl
@[simp, grind =] theorem baselineMuS_whiteMatter : baselineMuS .whiteMatter = 10 := rfl

/-- Every baseline tissue scattering coefficient is strictly positive. -/
theorem baselineMuS_pos (t : TissueType) : 0 < baselineMuS t := by cases t <;> norm_num

/-- `csf2` has the smallest baseline scattering coefficient among the five tissue types. -/
theorem baselineMuS_csf2_le (t : TissueType) : baselineMuS .csf2 ≤ baselineMuS t := by
  cases t <;> norm_num

/-- `scalpSkull` has the largest baseline scattering coefficient among the five tissue types. -/
theorem baselineMuS_le_scalpSkull (t : TissueType) : baselineMuS t ≤ baselineMuS .scalpSkull := by
  cases t <;> norm_num

/-- Baseline scattering anisotropy factor $g$ (dimensionless) across all five tissue types. -/
def baselineAnisotropy : TissueType → ℝ := fun _ ↦ 0.9

theorem baselineAnisotropy_def : baselineAnisotropy = fun _ ↦ 0.9 := rfl

@[simp, grind =]
theorem baselineAnisotropy_apply (t : TissueType) : baselineAnisotropy t = 0.9 := rfl

/-- Every baseline anisotropy factor satisfies $0 < g < 1$. -/
theorem baselineAnisotropy_pos (t : TissueType) : 0 < baselineAnisotropy t := by
  simp only [baselineAnisotropy_apply]; norm_num

/-- Every baseline anisotropy factor is strictly less than $1$. -/
theorem baselineAnisotropy_lt_one (t : TissueType) : baselineAnisotropy t < 1 := by
  simp only [baselineAnisotropy_apply]; norm_num

/-- Baseline refractive index $\nu$ (dimensionless) across all five tissue types. -/
def baselineRefractiveIndex : TissueType → ℝ := fun _ ↦ 1.4

theorem baselineRefractiveIndex_def : baselineRefractiveIndex = fun _ ↦ 1.4 := rfl

@[simp, grind =]
theorem baselineRefractiveIndex_apply (t : TissueType) : baselineRefractiveIndex t = 1.4 := rfl

/-- Every baseline refractive index is strictly greater than $1$. -/
theorem one_lt_baselineRefractiveIndex (t : TissueType) : 1 < baselineRefractiveIndex t := by
  simp only [baselineRefractiveIndex_apply]; norm_num

/-- Every baseline refractive index is strictly positive. -/
theorem baselineRefractiveIndex_pos (t : TissueType) : 0 < baselineRefractiveIndex t :=
  zero_lt_one.trans (one_lt_baselineRefractiveIndex t)

/-- True tissue-wise absorption coefficients $\mu_a$ (in $\mathrm{mm}^{-1}$) used to simulate the
difference data in Case 3, with `grayMatter` at $0.014\,\mathrm{mm}^{-1}$, `whiteMatter` at
$0.0032\,\mathrm{mm}^{-1}$, and all other tissues at their baseline values. -/
def case3TrueMuA : TissueType → ℝ
  | .grayMatter => 0.014
  | .whiteMatter => 0.0032
  | t => baselineMuA t

theorem case3TrueMuA_def (t : TissueType) :
    case3TrueMuA t = match t with
      | .grayMatter => 0.014 | .whiteMatter => 0.0032 | t => baselineMuA t := by
  cases t <;> rfl

@[simp, grind =] theorem case3TrueMuA_scalpSkull : case3TrueMuA .scalpSkull = 0.015 := rfl
@[simp, grind =] theorem case3TrueMuA_csf1 : case3TrueMuA .csf1 = 0.004 := rfl
@[simp, grind =] theorem case3TrueMuA_csf2 : case3TrueMuA .csf2 = 0.002 := rfl
@[simp, grind =] theorem case3TrueMuA_grayMatter : case3TrueMuA .grayMatter = 0.014 := rfl
@[simp, grind =] theorem case3TrueMuA_whiteMatter : case3TrueMuA .whiteMatter = 0.0032 := rfl

/-- Every Case 3 true absorption coefficient is strictly positive. -/
theorem case3TrueMuA_pos (t : TissueType) : 0 < case3TrueMuA t := by cases t <;> norm_num

/-- Tissue-wise absorption coefficients $\mu_a$ (in $\mathrm{mm}^{-1}$) for the Case 3 gray-matter
difference Jacobian $\hat{J}_{1,\delta_1}$, with `grayMatter` perturbed by $\delta_1 = -0.017$ to
$0.031\,\mathrm{mm}^{-1}$. -/
def case3PerturbedGM : TissueType → ℝ
  | .grayMatter => 0.031
  | t => baselineMuA t

theorem case3PerturbedGM_def (t : TissueType) :
    case3PerturbedGM t = match t with | .grayMatter => 0.031 | t => baselineMuA t := by
  cases t <;> rfl

@[simp, grind =] theorem case3PerturbedGM_scalpSkull : case3PerturbedGM .scalpSkull = 0.015 := rfl
@[simp, grind =] theorem case3PerturbedGM_csf1 : case3PerturbedGM .csf1 = 0.004 := rfl
@[simp, grind =] theorem case3PerturbedGM_csf2 : case3PerturbedGM .csf2 = 0.002 := rfl
@[simp, grind =] theorem case3PerturbedGM_grayMatter : case3PerturbedGM .grayMatter = 0.031 := rfl
@[simp, grind =] theorem case3PerturbedGM_whiteMatter : case3PerturbedGM .whiteMatter = 0.037 := rfl

/-- Every Case 3 GM-perturbed absorption coefficient is strictly positive. -/
theorem case3PerturbedGM_pos (t : TissueType) : 0 < case3PerturbedGM t := by cases t <;> norm_num

/-- Perturbing the baseline gray-matter absorption $0.048$ by $\delta_1 = -0.017$ equals $0.031$. -/
theorem case3PerturbedGM_grayMatter_eq :
    baselineMuA .grayMatter + (-0.017) = case3PerturbedGM .grayMatter := by norm_num

/-- Tissue-wise absorption coefficients $\mu_a$ (in $\mathrm{mm}^{-1}$) for the Case 3 white-matter
difference Jacobian $\hat{J}_{2,\delta_2}$, with `whiteMatter` perturbed by $\delta_2 = -0.013$ to
$0.024\,\mathrm{mm}^{-1}$. -/
def case3PerturbedWM : TissueType → ℝ
  | .whiteMatter => 0.024
  | t => baselineMuA t

theorem case3PerturbedWM_def (t : TissueType) :
    case3PerturbedWM t = match t with | .whiteMatter => 0.024 | t => baselineMuA t := by
  cases t <;> rfl

@[simp, grind =] theorem case3PerturbedWM_scalpSkull : case3PerturbedWM .scalpSkull = 0.015 := rfl
@[simp, grind =] theorem case3PerturbedWM_csf1 : case3PerturbedWM .csf1 = 0.004 := rfl
@[simp, grind =] theorem case3PerturbedWM_csf2 : case3PerturbedWM .csf2 = 0.002 := rfl
@[simp, grind =] theorem case3PerturbedWM_grayMatter : case3PerturbedWM .grayMatter = 0.048 := rfl
@[simp, grind =] theorem case3PerturbedWM_whiteMatter : case3PerturbedWM .whiteMatter = 0.024 := rfl

/-- Every Case 3 WM-perturbed absorption coefficient is strictly positive. -/
theorem case3PerturbedWM_pos (t : TissueType) : 0 < case3PerturbedWM t := by cases t <;> norm_num

/-- Perturbing the baseline white-matter absorption $0.037$ by $\delta_2 = -0.013$ equals
$0.024$. -/
theorem case3PerturbedWM_whiteMatter_eq :
    baselineMuA .whiteMatter + (-0.013) = case3PerturbedWM .whiteMatter := by norm_num

/-- In Case 3, the perturbed white-matter absorption $0.024$ is strictly closer to the assumed
baseline value $0.037$ than to the true simulation value $0.0032$. -/
theorem case3PerturbedWM_closer_to_baseline :
    |case3PerturbedWM .whiteMatter - baselineMuA .whiteMatter| <
      |case3PerturbedWM .whiteMatter - case3TrueMuA .whiteMatter| := by norm_num

/-- In Case 3, the perturbed gray-matter absorption $0.031$ is equidistant from the assumed baseline
value $0.048$ and the true simulation value $0.014$. -/
theorem case3PerturbedGM_equidistant :
    |case3PerturbedGM .grayMatter - baselineMuA .grayMatter| =
      |case3PerturbedGM .grayMatter - case3TrueMuA .grayMatter| := by norm_num

/-! ### Optode separation selection and field-of-view sensitivity threshold -/

/-- A source--detector pair `(s, d)` is admissible under maximum source--detector separation
threshold `dMax` when `‖srcPos s - detPos d‖ < dMax`. -/
def IsAdmissibleOptodePair {S D E : Type*} [NormedAddCommGroup E]
    (srcPos : S → E) (detPos : D → E) (dMax : ℝ) (s : S) (d : D) : Prop :=
  ‖srcPos s - detPos d‖ < dMax

theorem isAdmissibleOptodePair_def {S D E : Type*} [NormedAddCommGroup E]
    (srcPos : S → E) (detPos : D → E) (dMax : ℝ) (s : S) (d : D) :
    IsAdmissibleOptodePair srcPos detPos dMax s d ↔ ‖srcPos s - detPos d‖ < dMax := Iff.rfl

@[simp, grind =]
theorem isAdmissibleOptodePair_iff {S D E : Type*} [NormedAddCommGroup E]
    (srcPos : S → E) (detPos : D → E) (dMax : ℝ) (s : S) (d : D) :
    IsAdmissibleOptodePair srcPos detPos dMax s d ↔ ‖srcPos s - detPos d‖ < dMax := Iff.rfl

/-- Increasing the maximum source--detector separation threshold preserves admissibility. -/
theorem IsAdmissibleOptodePair.mono {S D E : Type*} [NormedAddCommGroup E]
    {srcPos : S → E} {detPos : D → E} {dMax₁ dMax₂ : ℝ} {s : S} {d : D}
    (h : IsAdmissibleOptodePair srcPos detPos dMax₁ s d) (hle : dMax₁ ≤ dMax₂) :
    IsAdmissibleOptodePair srcPos detPos dMax₂ s d := lt_of_lt_of_le h hle

/-- No source--detector pair is admissible when the separation bound is nonpositive. -/
theorem not_isAdmissibleOptodePair_of_nonpos {S D E : Type*} [NormedAddCommGroup E]
    (srcPos : S → E) (detPos : D → E) {dMax : ℝ} (hd : dMax ≤ 0) (s : S) (d : D) :
    ¬ IsAdmissibleOptodePair srcPos detPos dMax s d := not_lt.mpr (hd.trans (norm_nonneg _))

/-- The finite set of admissible source--detector pairs with separation strictly less than
`dMax`. -/
noncomputable def admissibleOptodePairs {S D E : Type*} [Fintype S] [Fintype D]
    [NormedAddCommGroup E] (srcPos : S → E) (detPos : D → E) (dMax : ℝ) : Finset (S × D) :=
  @Finset.filter (S × D) (fun p ↦ IsAdmissibleOptodePair srcPos detPos dMax p.1 p.2)
    (Classical.decPred _) Finset.univ

theorem admissibleOptodePairs_def {S D E : Type*} [Fintype S] [Fintype D]
    [NormedAddCommGroup E] (srcPos : S → E) (detPos : D → E) (dMax : ℝ) :
    admissibleOptodePairs srcPos detPos dMax =
      @Finset.filter (S × D) (fun p ↦ IsAdmissibleOptodePair srcPos detPos dMax p.1 p.2)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_admissibleOptodePairs {S D E : Type*} [Fintype S] [Fintype D]
    [NormedAddCommGroup E] {srcPos : S → E} {detPos : D → E} {dMax : ℝ} {p : S × D} :
    p ∈ admissibleOptodePairs srcPos detPos dMax ↔
      IsAdmissibleOptodePair srcPos detPos dMax p.1 p.2 := by
  classical
  simp [admissibleOptodePairs]

/-- The number of admissible source--detector pairs is at most `Fintype.card S * Fintype.card D`. -/
theorem card_admissibleOptodePairs_le {S D E : Type*} [Fintype S] [Fintype D]
    [NormedAddCommGroup E] (srcPos : S → E) (detPos : D → E) (dMax : ℝ) :
    (admissibleOptodePairs srcPos detPos dMax).card ≤ Fintype.card S * Fintype.card D := by
  simpa [admissibleOptodePairs, Fintype.card_prod] using
    Finset.card_filter_le (Finset.univ : Finset (S × D)) _

/-- In the experimental setup with 15 sources and 21 detectors, the total number of optode
coupling coefficients is `15 + 21 = 36` and the 210 admissible pairs satisfy `210 ≤ 15 * 21`. -/
theorem experimental_optode_counts : 15 + 21 = 36 ∧ 210 ≤ 15 * 21 := by norm_num

/-- The field-of-view (FOV) voxels: voxels `v : V` for which there exists a measurement `k : K`
whose sensitivity `|sens k v|` exceeds 1% of the maximum brain sensitivity
`B.sup' hB (fun b ↦ |sens k b|)`. -/
noncomputable def fovVoxels {K V : Type*} [Fintype V]
    (sens : K → V → ℝ) (B : Finset V) (hB : B.Nonempty) : Finset V :=
  @Finset.filter V
    (fun v ↦ ∃ k : K, 0.01 * B.sup' hB (fun b ↦ |sens k b|) < |sens k v|)
    (Classical.decPred _) Finset.univ

theorem fovVoxels_def {K V : Type*} [Fintype V]
    (sens : K → V → ℝ) (B : Finset V) (hB : B.Nonempty) :
    fovVoxels sens B hB =
      @Finset.filter V
        (fun v ↦ ∃ k : K, 0.01 * B.sup' hB (fun b ↦ |sens k b|) < |sens k v|)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_fovVoxels {K V : Type*} [Fintype V]
    {sens : K → V → ℝ} {B : Finset V} {hB : B.Nonempty} {v : V} :
    v ∈ fovVoxels sens B hB ↔
      ∃ k : K, 0.01 * B.sup' hB (fun b ↦ |sens k b|) < |sens k v| := by
  classical
  simp [fovVoxels]

/-- Any brain voxel maximizing a positive sensitivity for some measurement belongs to the FOV. -/
theorem mem_fovVoxels_of_sup_eq {K V : Type*} [Fintype V]
    {sens : K → V → ℝ} {B : Finset V} {hB : B.Nonempty} {k : K} {v : V}
    (hmax : |sens k v| = B.sup' hB (fun b ↦ |sens k b|)) (hpos : 0 < |sens k v|) :
    v ∈ fovVoxels sens B hB := by
  rw [mem_fovVoxels]; refine ⟨k, ?_⟩; rw [← hmax]; linarith

/-- Whenever some measurement has nonzero sensitivity on at least one brain voxel, the FOV is
nonempty. -/
theorem fovVoxels_nonempty_of_exists_ne_zero {K V : Type*} [Fintype V]
    {sens : K → V → ℝ} {B : Finset V} (hB : B.Nonempty)
    (hne : ∃ k : K, ∃ b ∈ B, sens k b ≠ 0) :
    (fovVoxels sens B hB).Nonempty := by
  obtain ⟨k, b, hb, hkb⟩ := hne
  obtain ⟨v, _, hvmax⟩ := Finset.exists_mem_eq_sup' hB (fun u ↦ |sens k u|)
  have hsup_pos : 0 < B.sup' hB (fun u ↦ |sens k u|) :=
    lt_of_lt_of_le (abs_pos.mpr hkb) (Finset.le_sup' (fun u ↦ |sens k u|) hb)
  exact ⟨v, mem_fovVoxels_of_sup_eq hvmax.symm (hvmax ▸ hsup_pos)⟩

/-- Every voxel in the FOV has nonzero sensitivity for at least one measurement. -/
theorem exists_sens_ne_zero_of_mem_fovVoxels {K V : Type*} [Fintype V]
    {sens : K → V → ℝ} {B : Finset V} {hB : B.Nonempty} {v : V}
    (hv : v ∈ fovVoxels sens B hB) :
    ∃ k : K, sens k v ≠ 0 := by
  obtain ⟨k, hk⟩ := mem_fovVoxels.mp hv
  have ⟨b, hb⟩ := hB
  have hnonneg : 0 ≤ 0.01 * B.sup' hB (fun b ↦ |sens k b|) :=
    mul_nonneg (by norm_num) (le_trans (abs_nonneg _) (Finset.le_sup' (fun b ↦ |sens k b|) hb))
  exact ⟨k, abs_pos.mp (lt_of_le_of_lt hnonneg hk)⟩

/-! ### Squared-exponential prior covariance and sparse truncation -/

/-- Squared-exponential Gaussian spatial prior covariance matrix
$(\Gamma^0_{x_{\mathrm{total}}})_{i,j} = \sigma^2 \exp(-\|z_i - z_j\|_2^2 / (2 d^2))$. -/
noncomputable def sqExpCovMatrix {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ σ ^ 2 * Real.exp (-‖z i - z j‖ ^ 2 / (2 * d ^ 2))

theorem sqExpCovMatrix_def {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) :
    sqExpCovMatrix σ d z =
      Matrix.of fun i j ↦ σ ^ 2 * Real.exp (-‖z i - z j‖ ^ 2 / (2 * d ^ 2)) := rfl

@[simp, grind =]
theorem sqExpCovMatrix_apply {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) :
    sqExpCovMatrix σ d z i j = σ ^ 2 * Real.exp (-‖z i - z j‖ ^ 2 / (2 * d ^ 2)) := rfl

/-- `sqExpCovMatrix σ d z` is symmetric for all `σ`, `d`, `z`. -/
theorem sqExpCovMatrix_isSymm {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) : (sqExpCovMatrix σ d z).IsSymm := by
  ext i j; simp [norm_sub_rev]

/-- `sqExpCovMatrix σ d z` is Hermitian (symmetric over `ℝ`). -/
theorem sqExpCovMatrix_isHermitian {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) : (sqExpCovMatrix σ d z).IsHermitian :=
  isHermitian_iff_isSymm.mpr (sqExpCovMatrix_isSymm σ d z)

/-- Diagonal entries of `sqExpCovMatrix σ d z` equal `σ ^ 2`. -/
theorem sqExpCovMatrix_diag {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i : V) : sqExpCovMatrix σ d z i i = σ ^ 2 := by simp

/-- All entries of `sqExpCovMatrix σ d z` are nonnegative. -/
theorem sqExpCovMatrix_nonneg {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) : 0 ≤ sqExpCovMatrix σ d z i j := by
  simp only [sqExpCovMatrix_apply]; positivity

/-- All entries of `sqExpCovMatrix σ d z` are at most `σ ^ 2`. -/
theorem sqExpCovMatrix_le_sq {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) : sqExpCovMatrix σ d z i j ≤ σ ^ 2 := by
  simp only [sqExpCovMatrix_apply]
  refine mul_le_of_le_one_right (sq_nonneg σ) ?_
  rw [Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (by positivity)

/-- Principal submatrices of `sqExpCovMatrix` correspond to precomposing the coordinates. -/
@[simp]
theorem sqExpCovMatrix_submatrix {V W : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (e : W → V) :
    (sqExpCovMatrix σ d z).submatrix e e = sqExpCovMatrix σ d (z ∘ e) := by ext i j; simp

/-- Restriction of `sqExpCovMatrix` to the upper-left ROI block `n` on `n ⊕ nTilde`. -/
@[simp]
theorem sqExpCovMatrix_toBlocks₁₁ {n nTilde : Type*} {dim : ℕ} (σ d : ℝ)
    (z : n ⊕ nTilde → EuclideanSpace ℝ (Fin dim)) :
    (sqExpCovMatrix σ d z).toBlocks₁₁ = sqExpCovMatrix σ d (z ∘ Sum.inl) := rfl

/-- Restriction of `sqExpCovMatrix` to the lower-right RONI block `nTilde` on `n ⊕ nTilde`. -/
@[simp]
theorem sqExpCovMatrix_toBlocks₂₂ {n nTilde : Type*} {dim : ℕ} (σ d : ℝ)
    (z : n ⊕ nTilde → EuclideanSpace ℝ (Fin dim)) :
    (sqExpCovMatrix σ d z).toBlocks₂₂ = sqExpCovMatrix σ d (z ∘ Sum.inr) := rfl

private instance isOpenPosMeasure_stdGaussian_euclidean (dim : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin dim))).IsOpenPosMeasure := by
  have _h1 : (gaussianReal (0 : ℝ) 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num)).isOpenPosMeasure
  have _hpi : (Measure.pi fun _ : Fin dim ↦ gaussianReal (0 : ℝ) 1).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : Fin dim ↦ gaussianReal (0 : ℝ) 1)
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin dim ↦ ℝ)).isOpenPosMeasure_map
    (WithLp.equiv 2 (Fin dim → ℝ)).symm.surjective

private lemma sqExpCovMatrix_quadratic_eq_integral {V : Type*} {dim : ℕ} [Fintype V]
    (d : ℝ) (hd : d ≠ 0) (z : V → EuclideanSpace ℝ (Fin dim)) (c : V → ℝ) :
    (∑ i : V, ∑ j : V, c i * Real.exp (-‖z i - z j‖ ^ 2 / (2 * d ^ 2)) * c j) =
      ∫ x, ‖∑ i : V, (c i : ℂ) * cexp (⟪x, d⁻¹ • z i⟫ * I)‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin dim))) := by
  let E := EuclideanSpace ℝ (Fin dim)
  let μ : Measure E := stdGaussian E
  let φ : V → E → ℂ := fun i x ↦ cexp (⟪x, d⁻¹ • z i⟫ * I)
  have hφ_norm (i : V) (x : E) : ‖φ i x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hφ_prod (i j : V) (x : E) :
      φ i x * star (φ j x) = cexp (⟪x, d⁻¹ • (z i - z j)⟫ * I) := by
    simp only [φ]
    rw [star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1; rw [smul_sub, inner_sub_right, Complex.ofReal_sub]; ring
  have hφ_int (i j : V) :
      Integrable (fun x ↦ ((c i * c j : ℝ) : ℂ) * (φ i x * star (φ j x))) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) |c i * c j| ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_star,
      hφ_norm, hφ_norm, mul_one, mul_one]
  have hφ_integral (i j : V) :
      ∫ x, φ i x * star (φ j x) ∂μ = (Real.exp (-‖z i - z j‖ ^ 2 / (2 * d ^ 2)) : ℂ) := by
    simp_rw [hφ_prod]
    rw [← charFun_apply, charFun_stdGaussian, Complex.ofReal_exp]
    congr 1
    have harg : -‖d⁻¹ • (z i - z j)‖ ^ 2 / 2 = -‖z i - z j‖ ^ 2 / (2 * d ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
      field_simp
    rw [← harg]
    push_cast
    rfl
  have hnorm_sq (x : E) :
      ((‖∑ i : V, (c i : ℂ) * φ i x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : V, ∑ j : V, ((c i * c j : ℝ) : ℂ) * (φ i x * star (φ j x)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  apply Complex.ofReal_injective
  change ((∑ i : V, ∑ j : V, c i * Real.exp (-‖z i - z j‖ ^ 2 / (2 * d ^ 2)) * c j : ℝ) : ℂ) =
    (∫ x, ‖∑ i : V, (c i : ℂ) * φ i x‖ ^ 2 ∂μ : ℝ)
  rw [← integral_complex_ofReal]
  have hint_eq :
      (∫ x, ((‖∑ i : V, (c i : ℂ) * φ i x‖ ^ 2 : ℝ) : ℂ) ∂μ) =
        ∫ x, ∑ i : V, ∑ j : V, ((c i * c j : ℝ) : ℂ) * (φ i x * star (φ j x)) ∂μ :=
    integral_congr_ae (ae_of_all _ hnorm_sq)
  rw [hint_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hφ_int i j]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hφ_int i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hφ_integral, ← Complex.ofReal_mul]
  push_cast; ring

/-- `sqExpCovMatrix σ d z` is positive semidefinite for every index type `V`, every `σ : ℝ`,
every `d : ℝ` (including `d = 0`), and every coordinate map `z`. -/
theorem sqExpCovMatrix_posSemidef {V : Type*} {dim : ℕ} (σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) : (sqExpCovMatrix σ d z).PosSemidef := by
  refine ⟨sqExpCovMatrix_isHermitian σ d z, fun c ↦ ?_⟩
  let W := {i : V // i ∈ c.support}
  let c' : W → ℝ := fun i ↦ c i.1
  have hsum : (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * sqExpCovMatrix σ d z i j * cj) =
      σ ^ 2 * ∑ i : W, ∑ j : W,
        c' i * Real.exp (-‖z i.1 - z j.1‖ ^ 2 / (2 * d ^ 2)) * c' j := by
    simp only [Finsupp.sum, star_trivial, sqExpCovMatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c']; ring
  rw [hsum]
  by_cases hd : d = 0
  · subst hd
    have hzero : (∑ i : W, ∑ j : W,
        c' i * Real.exp (-‖z i.1 - z j.1‖ ^ 2 / (2 * (0 : ℝ) ^ 2)) * c' j) =
        (∑ i : W, c' i) ^ 2 := by
      simp only [sq, mul_zero, div_zero, Real.exp_zero, mul_one, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hzero]; positivity
  · rw [sqExpCovMatrix_quadratic_eq_integral d hd (fun i : W ↦ z i.1) c']
    exact mul_nonneg (sq_nonneg σ) (integral_nonneg fun x ↦ sq_nonneg _)

/-- `sqExpCovMatrix σ d z` is strictly positive definite whenever `σ ≠ 0`, `d ≠ 0`, and `z` is
injective. -/
theorem sqExpCovMatrix_posDef {V : Type*} {dim : ℕ} {σ d : ℝ}
    {z : V → EuclideanSpace ℝ (Fin dim)} (hσ : σ ≠ 0) (hd : d ≠ 0) (hz : Function.Injective z) :
    (sqExpCovMatrix σ d z).PosDef := by
  refine ⟨sqExpCovMatrix_isHermitian σ d z, fun c hc ↦ ?_⟩
  have hnonneg : 0 ≤ c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * sqExpCovMatrix σ d z i j * cj :=
    (sqExpCovMatrix_posSemidef σ d z).2 c
  refine lt_of_le_of_ne hnonneg (fun heq ↦ ?_)
  let W := {i : V // i ∈ c.support}
  let c' : W → ℝ := fun i ↦ c i.1
  have hsum : (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * sqExpCovMatrix σ d z i j * cj) =
      σ ^ 2 * ∑ i : W, ∑ j : W,
        c' i * Real.exp (-‖z i.1 - z j.1‖ ^ 2 / (2 * d ^ 2)) * c' j := by
    simp only [Finsupp.sum, star_trivial, sqExpCovMatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c']; ring
  rw [hsum, sqExpCovMatrix_quadratic_eq_integral d hd (fun i : W ↦ z i.1) c'] at heq
  have hint_zero :
      ∫ x, ‖∑ i : W, (c' i : ℂ) * cexp (⟪x, d⁻¹ • z i.1⟫ * I)‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin dim))) = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero 2 hσ)
  let E := EuclideanSpace ℝ (Fin dim)
  let F : E → ℝ := fun x ↦ ‖∑ i : W, (c' i : ℂ) * cexp (⟪x, d⁻¹ • z i.1⟫ * I)‖ ^ 2
  have hF_cont : Continuous F := by fun_prop
  have hF_bound : ∀ x : E, ‖F x‖ ≤ (∑ i : W, |c' i|) ^ 2 := fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      ‖∑ i : W, (c' i : ℂ) * cexp (⟪x, d⁻¹ • z i.1⟫ * I)‖ ≤
          ∑ i : W, ‖(c' i : ℂ) * cexp (⟪x, d⁻¹ • z i.1⟫ * I)‖ := norm_sum_le _ _
      _ = ∑ i : W, |c' i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_int : Integrable F (stdGaussian E) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable ((∑ i : W, |c' i|) ^ 2) (ae_of_all _ hF_bound)
  have hF_eq : F = 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hF_int).mp hint_zero)
    hF_cont continuous_zero
  have hcomb (x : E) : ∑ i : W, (c' i : ℂ) * cexp (⟪x, d⁻¹ • z i.1⟫ * I) = 0 := by
    have hx := congr_fun hF_eq x; simpa [F] using hx
  let χ : W → (Multiplicative E →* ℂ) := fun i ↦
    { toFun := fun x ↦ cexp (⟪Multiplicative.toAdd x, d⁻¹ • z i.1⟫ * I)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add] }
  have hχ_inj : Function.Injective χ := by
    intro i j hij
    by_contra hne
    have hne_z : z i.1 ≠ z j.1 := fun h ↦ hne (Subtype.ext (hz h))
    let u : E := d⁻¹ • (z i.1 - z j.1)
    have hu_sq_pos : 0 < ‖u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero hd) (sub_ne_zero.mpr hne_z)))
    let x : E := (Real.pi / ‖u‖ ^ 2) • u
    have hval := congrArg (fun f : Multiplicative E →* ℂ ↦ f (Multiplicative.ofAdd x)) hij
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hval
    have hinner : ⟪x, d⁻¹ • z i.1⟫ = ⟪x, d⁻¹ • z j.1⟫ + Real.pi := by
      have hdiff : ⟪x, d⁻¹ • z i.1⟫ - ⟪x, d⁻¹ • z j.1⟫ = Real.pi := by
        rw [← inner_sub_right, ← smul_sub]
        change ⟪(Real.pi / ‖u‖ ^ 2) • u, u⟫ = Real.pi
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu_sq_pos.ne']
      linarith
    rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      at hval
    have hexp_zero : cexp (⟪x, d⁻¹ • z j.1⟫ * I) = 0 :=
      (mul_eq_zero.mp (by linear_combination -hval : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)
    exact Complex.exp_ne_zero _ hexp_zero
  have hli : LinearIndependent ℂ (fun (i : W) (x : Multiplicative E) ↦ χ i x) :=
    (linearIndependent_monoidHom (Multiplicative E) ℂ).comp χ hχ_inj
  have hcomb_fn : (∑ i : W, (c' i : ℂ) • (fun x : Multiplicative E ↦ χ i x)) = 0 := by
    ext x; simpa [χ, Finset.sum_apply, smul_eq_mul] using hcomb (Multiplicative.toAdd x)
  have hzero_c' : ∀ i : W, (c' i : ℂ) = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun i ↦ (c' i : ℂ)) hcomb_fn
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc
  exact Finsupp.mem_support_iff.mp hi₀ (Complex.ofReal_eq_zero.mp (hzero_c' ⟨i₀, hi₀⟩))

/-- Sparse thresholded squared-exponential prior covariance matrix $\Gamma_{x_{\mathrm{total}}}$:
entries exceeding $(\tau \sigma)^2$ are retained and smaller entries are set to $0$. -/
noncomputable def truncatedSqExpCovMatrix {V : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if (sqExpCovMatrix σ d z) i j > (τ * σ) ^ 2 then (sqExpCovMatrix σ d z) i j else 0

theorem truncatedSqExpCovMatrix_def {V : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) :
    truncatedSqExpCovMatrix τ σ d z =
      Matrix.of fun i j ↦
        if (sqExpCovMatrix σ d z) i j > (τ * σ) ^ 2 then (sqExpCovMatrix σ d z) i j else 0 := rfl

@[simp, grind =]
theorem truncatedSqExpCovMatrix_apply {V : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) :
    truncatedSqExpCovMatrix τ σ d z i j =
      if (sqExpCovMatrix σ d z) i j > (τ * σ) ^ 2 then (sqExpCovMatrix σ d z) i j else 0 := rfl

/-- `truncatedSqExpCovMatrix τ σ d z` is symmetric for all `τ`, `σ`, `d`, `z`. -/
theorem truncatedSqExpCovMatrix_isSymm {V : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) : (truncatedSqExpCovMatrix τ σ d z).IsSymm := by
  ext i j
  simp only [transpose_apply, truncatedSqExpCovMatrix_apply]
  have hsymm : sqExpCovMatrix σ d z j i = sqExpCovMatrix σ d z i j :=
    congr_fun (congr_fun (sqExpCovMatrix_isSymm σ d z) i) j
  rw [hsymm]

/-- `truncatedSqExpCovMatrix τ σ d z` is Hermitian (symmetric over `ℝ`). -/
theorem truncatedSqExpCovMatrix_isHermitian {V : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) : (truncatedSqExpCovMatrix τ σ d z).IsHermitian :=
  isHermitian_iff_isSymm.mpr (truncatedSqExpCovMatrix_isSymm τ σ d z)

/-- All entries of `truncatedSqExpCovMatrix τ σ d z` are nonnegative. -/
theorem truncatedSqExpCovMatrix_nonneg {V : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) :
    0 ≤ truncatedSqExpCovMatrix τ σ d z i j := by
  simp only [truncatedSqExpCovMatrix_apply]
  split_ifs
  · exact sqExpCovMatrix_nonneg σ d z i j
  · exact le_rfl

/-- Truncation never increases any entry of the squared-exponential covariance matrix. -/
theorem truncatedSqExpCovMatrix_le_sqExpCovMatrix {V : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) :
    truncatedSqExpCovMatrix τ σ d z i j ≤ sqExpCovMatrix σ d z i j := by
  simp only [truncatedSqExpCovMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact sqExpCovMatrix_nonneg σ d z i j

/-- When `0 < σ` and `|τ| < 1`, diagonal entries of `truncatedSqExpCovMatrix τ σ d z` equal
`σ ^ 2`. -/
theorem truncatedSqExpCovMatrix_diag {V : Type*} {dim : ℕ} {τ σ d : ℝ}
    (hσ : 0 < σ) (hτ : |τ| < 1) (z : V → EuclideanSpace ℝ (Fin dim)) (i : V) :
    truncatedSqExpCovMatrix τ σ d z i i = σ ^ 2 := by
  have hτ_sq : τ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg τ]
  have hlt : (τ * σ) ^ 2 < σ ^ 2 := by rw [mul_pow]; nlinarith [sq_pos_of_pos hσ]
  simp [hlt]

/-- Exact Euclidean distance-cutoff equivalence for the covariance truncation threshold: for
`0 < σ`, `0 < d`, and `0 < τ`, `(sqExpCovMatrix σ d z) i j > (τ * σ) ^ 2` holds if and only if
`‖z i - z j‖ ^ 2 < -2 * d ^ 2 * Real.log (τ ^ 2)`. -/
theorem truncatedSqExpCovMatrix_gt_iff_norm_sq_lt {V : Type*} {dim : ℕ} {τ σ d : ℝ}
    (hσ : 0 < σ) (hd : 0 < d) (hτ : 0 < τ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) :
    sqExpCovMatrix σ d z i j > (τ * σ) ^ 2 ↔
      ‖z i - z j‖ ^ 2 < -2 * d ^ 2 * Real.log (τ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hd2 : 0 < 2 * d ^ 2 := by positivity
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  simp only [sqExpCovMatrix_apply, gt_iff_lt]
  rw [mul_pow, mul_comm (τ ^ 2) (σ ^ 2), mul_lt_mul_iff_right₀ hσ2,
    ← Real.log_lt_iff_lt_exp hτ2, lt_div_iff₀ hd2]
  constructor <;> intro h <;> linarith

/-- Principal submatrices of `truncatedSqExpCovMatrix` correspond to precomposing the voxel
coordinates. -/
@[simp]
theorem truncatedSqExpCovMatrix_submatrix {V W : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : V → EuclideanSpace ℝ (Fin dim)) (e : W → V) :
    (truncatedSqExpCovMatrix τ σ d z).submatrix e e =
      truncatedSqExpCovMatrix τ σ d (z ∘ e) := by ext i j; simp

/-- ROI diagonal block restriction of `truncatedSqExpCovMatrix` on `n ⊕ nTilde`. -/
@[simp]
theorem truncatedSqExpCovMatrix_toBlocks₁₁ {n nTilde : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : n ⊕ nTilde → EuclideanSpace ℝ (Fin dim)) :
    (truncatedSqExpCovMatrix τ σ d z).toBlocks₁₁ =
      truncatedSqExpCovMatrix τ σ d (z ∘ Sum.inl) := rfl

/-- RONI diagonal block restriction of `truncatedSqExpCovMatrix` on `n ⊕ nTilde`. -/
@[simp]
theorem truncatedSqExpCovMatrix_toBlocks₂₂ {n nTilde : Type*} {dim : ℕ} (τ σ d : ℝ)
    (z : n ⊕ nTilde → EuclideanSpace ℝ (Fin dim)) :
    (truncatedSqExpCovMatrix τ σ d z).toBlocks₂₂ =
      truncatedSqExpCovMatrix τ σ d (z ∘ Sum.inr) := rfl

/-- Experimental truncated DOT prior covariance matrix with $\tau = 0.01$,
$\sigma = 0.003\,\mathrm{mm}^{-1}$, and correlation length $d = 3\,\mathrm{mm}$. -/
noncomputable def dotTruncatedPriorCov {V : Type*} {dim : ℕ}
    (z : V → EuclideanSpace ℝ (Fin dim)) : Matrix V V ℝ :=
  truncatedSqExpCovMatrix 0.01 0.003 3 z

theorem dotTruncatedPriorCov_def {V : Type*} {dim : ℕ} (z : V → EuclideanSpace ℝ (Fin dim)) :
    dotTruncatedPriorCov z = truncatedSqExpCovMatrix 0.01 0.003 3 z := rfl

@[simp, grind =]
theorem dotTruncatedPriorCov_apply {V : Type*} {dim : ℕ}
    (z : V → EuclideanSpace ℝ (Fin dim)) (i j : V) :
    dotTruncatedPriorCov z i j = truncatedSqExpCovMatrix 0.01 0.003 3 z i j := rfl

/-- `dotTruncatedPriorCov z` is symmetric. -/
theorem dotTruncatedPriorCov_isSymm {V : Type*} {dim : ℕ} (z : V → EuclideanSpace ℝ (Fin dim)) :
    (dotTruncatedPriorCov z).IsSymm := truncatedSqExpCovMatrix_isSymm 0.01 0.003 3 z

/-- Diagonal entries of `dotTruncatedPriorCov z` equal `0.003 ^ 2`. -/
theorem dotTruncatedPriorCov_diag {V : Type*} {dim : ℕ}
    (z : V → EuclideanSpace ℝ (Fin dim)) (i : V) : dotTruncatedPriorCov z i i = 0.003 ^ 2 :=
  truncatedSqExpCovMatrix_diag (by norm_num) (by norm_num) z i

/-- ROI diagonal block restriction of `dotTruncatedPriorCov` on `n ⊕ nTilde`. -/
@[simp]
theorem dotTruncatedPriorCov_toBlocks₁₁ {n nTilde : Type*} {dim : ℕ}
    (z : n ⊕ nTilde → EuclideanSpace ℝ (Fin dim)) :
    (dotTruncatedPriorCov z).toBlocks₁₁ = dotTruncatedPriorCov (z ∘ Sum.inl) := rfl

/-- RONI diagonal block restriction of `dotTruncatedPriorCov` on `n ⊕ nTilde`. -/
@[simp]
theorem dotTruncatedPriorCov_toBlocks₂₂ {n nTilde : Type*} {dim : ℕ}
    (z : n ⊕ nTilde → EuclideanSpace ℝ (Fin dim)) :
    (dotTruncatedPriorCov z).toBlocks₂₂ = dotTruncatedPriorCov (z ∘ Sum.inr) := rfl

/-- Four distinct 3D integer-coordinate voxel centers `(0,0,0)`, `(2,-2,0)`, `(-2,0,2)`, and
`(0,2,-2)` forming an equilateral triangle centered at the origin in the plane `x + y + z = 0`. -/
noncomputable def truncationCounterexampleCoords : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![2, -2, 0]
  | 2 => WithLp.toLp 2 ![-2, 0, 2]
  | 3 => WithLp.toLp 2 ![0, 2, -2]

theorem truncationCounterexampleCoords_def (i : Fin 4) :
    truncationCounterexampleCoords i = match i with
      | 0 => WithLp.toLp 2 ![0, 0, 0] | 1 => WithLp.toLp 2 ![2, -2, 0]
      | 2 => WithLp.toLp 2 ![-2, 0, 2] | 3 => WithLp.toLp 2 ![0, 2, -2] := by
  fin_cases i <;> rfl

@[simp, grind =] theorem truncationCounterexampleCoords_zero :
    truncationCounterexampleCoords 0 = WithLp.toLp 2 ![0, 0, 0] := rfl
@[simp, grind =] theorem truncationCounterexampleCoords_one :
    truncationCounterexampleCoords 1 = WithLp.toLp 2 ![2, -2, 0] := rfl
@[simp, grind =] theorem truncationCounterexampleCoords_two :
    truncationCounterexampleCoords 2 = WithLp.toLp 2 ![-2, 0, 2] := rfl
@[simp, grind =] theorem truncationCounterexampleCoords_three :
    truncationCounterexampleCoords 3 = WithLp.toLp 2 ![0, 2, -2] := rfl

/-- The four 3D voxel coordinates in `truncationCounterexampleCoords` are pairwise distinct. -/
theorem truncationCounterexampleCoords_injective :
    Function.Injective truncationCounterexampleCoords := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have hvec := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 0, v 1)) hij
    dsimp [truncationCounterexampleCoords] at hvec
    simp at hvec

private lemma truncationCounterexampleCoords_norm_sq_zero {j : Fin 4} (hj : j ≠ 0) :
    ‖truncationCounterexampleCoords 0 - truncationCounterexampleCoords j‖ ^ 2 = 8 := by
  fin_cases j
  · exact (hj rfl).elim
  all_goals
    simp only [truncationCounterexampleCoords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num

private lemma truncationCounterexampleCoords_norm_sq_off {i j : Fin 4}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ‖truncationCounterexampleCoords i - truncationCounterexampleCoords j‖ ^ 2 = 24 := by
  fin_cases i <;> fin_cases j
  all_goals try exact (hi rfl).elim
  all_goals try exact (hj rfl).elim
  all_goals try exact (hij rfl).elim
  all_goals
    simp only [truncationCounterexampleCoords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num

/-- Before truncation, `sqExpCovMatrix 0.003 3 truncationCounterexampleCoords` is strictly
positive definite. -/
theorem sqExpCovMatrix_truncationCounterexample_posDef :
    (sqExpCovMatrix 0.003 3 truncationCounterexampleCoords).PosDef :=
  sqExpCovMatrix_posDef (by norm_num) (by norm_num) truncationCounterexampleCoords_injective

/-- After truncation at $\tau = 3/4$, `truncatedSqExpCovMatrix (3 / 4) 0.003 3
truncationCounterexampleCoords` fails to be positive semidefinite, proving that the truncation
operator can destroy positive semidefiniteness on genuine 3D voxel configurations. -/
theorem truncatedSqExpCovMatrix_truncationCounterexample_not_posSemidef :
    ¬ (truncatedSqExpCovMatrix (3 / 4) 0.003 3 truncationCounterexampleCoords).PosSemidef := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp89 : Real.exp (8 / 9) < 3 :=
    (Real.exp_lt_exp.mpr (by norm_num : (8 / 9 : ℝ) < 1)).trans hexp1
  have hexp49 : Real.exp (4 / 9) < 16 / 9 := by
    have hsq : Real.exp (4 / 9) ^ 2 < (16 / 9) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (4 / 9 : ℝ) = 8 / 9 by norm_num]
      exact hexp89.trans (by norm_num)
    nlinarith [Real.exp_pos (4 / 9)]
  have hkeep : Real.exp (-4 / 9) > 9 / 16 := by
    rw [neg_div, Real.exp_neg, gt_iff_lt, lt_inv_comm₀ (by norm_num) (Real.exp_pos (4 / 9))]
    linarith
  have hdrop : Real.exp (-4 / 3) ≤ 9 / 16 := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos (4 / 3)) (by norm_num)]
    have hgt : (16 / 9 : ℝ) < Real.exp (4 / 3) := by
      have := Real.add_one_lt_exp (by norm_num : (4 / 3 : ℝ) ≠ 0); linarith
    linarith
  let T := truncatedSqExpCovMatrix (3 / 4) 0.003 3 truncationCounterexampleCoords
  let a : ℝ := Real.exp (-4 / 9)
  have hT0j {j : Fin 4} (hj : j ≠ 0) : T 0 j = 0.003 ^ 2 * a := by
    have hnorm := truncationCounterexampleCoords_norm_sq_zero hj
    have hval : sqExpCovMatrix 0.003 3 truncationCounterexampleCoords 0 j = 0.003 ^ 2 * a := by
      rw [sqExpCovMatrix_apply, hnorm]; norm_num [a]
    have hgt : sqExpCovMatrix 0.003 3 truncationCounterexampleCoords 0 j > (3 / 4 * 0.003) ^ 2 := by
      rw [hval]; have ha_gt : (9 / 16 : ℝ) < a := hkeep
      nlinarith [show (0 : ℝ) < 0.003 ^ 2 by norm_num]
    change truncatedSqExpCovMatrix (3 / 4) 0.003 3 truncationCounterexampleCoords 0 j =
      0.003 ^ 2 * a
    rw [truncatedSqExpCovMatrix_apply, hval]; split_ifs with hcond
    · rfl
    · exact absurd (hval ▸ hgt) hcond
  have hTj0 {j : Fin 4} (hj : j ≠ 0) : T j 0 = 0.003 ^ 2 * a := by
    have hsymm := congr_fun (congr_fun (truncatedSqExpCovMatrix_isSymm (3 / 4) 0.003 3
      truncationCounterexampleCoords) 0) j
    simpa [T] using hsymm.trans (hT0j hj)
  have hTij {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) : T i j = 0 := by
    have hnorm := truncationCounterexampleCoords_norm_sq_off hi hj hij
    have hval : sqExpCovMatrix 0.003 3 truncationCounterexampleCoords i j =
        0.003 ^ 2 * Real.exp (-4 / 3) := by rw [sqExpCovMatrix_apply, hnorm]; norm_num
    have hle : ¬ sqExpCovMatrix 0.003 3 truncationCounterexampleCoords i j >
        (3 / 4 * 0.003) ^ 2 := by
      rw [hval, not_lt]; nlinarith [hdrop, show (0 : ℝ) < 0.003 ^ 2 by norm_num]
    change truncatedSqExpCovMatrix (3 / 4) 0.003 3 truncationCounterexampleCoords i j = 0
    rw [truncatedSqExpCovMatrix_apply, hval]; split_ifs with hcond
    · exact absurd (hval ▸ hcond) hle
    · rfl
  have hTii (i : Fin 4) : T i i = 0.003 ^ 2 :=
    truncatedSqExpCovMatrix_diag (by norm_num) (by norm_num) truncationCounterexampleCoords i
  let v : Fin 4 → ℝ := ![-3 * a, 1, 1, 1]
  intro hpsd
  have hnonneg : 0 ≤ star v ⬝ᵥ (T *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
  have hquad : star v ⬝ᵥ (T *ᵥ v) = 0.003 ^ 2 * 3 * (1 - 3 * a ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial, v, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hTii 0, hTii 1, hTii 2, hTii 3,
      hT0j (by decide), hT0j (by decide), hT0j (by decide),
      hTj0 (by decide), hTj0 (by decide), hTj0 (by decide),
      hTij (by decide) (by decide) (by decide), hTij (by decide) (by decide) (by decide),
      hTij (by decide) (by decide) (by decide), hTij (by decide) (by decide) (by decide),
      hTij (by decide) (by decide) (by decide), hTij (by decide) (by decide) (by decide)]
    ring
  have ha2 : 1 - 3 * a ^ 2 < 0 := by
    have hasq : a ^ 2 = Real.exp (-8 / 9) := by simp only [a, ← Real.exp_nat_mul]; ring_nf
    rw [hasq, neg_div, Real.exp_neg]
    have hmul : 1 < 3 * (Real.exp (8 / 9))⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div (Real.exp_pos (8 / 9))]; exact hexp89
    linarith
  have hneg : star v ⬝ᵥ (T *ᵥ v) < 0 := by
    rw [hquad]; nlinarith [ha2, show (0 : ℝ) < 0.003 ^ 2 * 3 by norm_num]
  linarith

/-- Consequently, `truncatedSqExpCovMatrix (3 / 4) 0.003 3 truncationCounterexampleCoords` is not
positive definite. -/
theorem truncatedSqExpCovMatrix_truncationCounterexample_not_posDef :
    ¬ (truncatedSqExpCovMatrix (3 / 4) 0.003 3 truncationCounterexampleCoords).PosDef :=
  fun h ↦ truncatedSqExpCovMatrix_truncationCounterexample_not_posSemidef h.posSemidef

/-- Three collinear 3D voxel coordinates `(0,0,0)`, `(1,0,0)`, and `(2,0,0)` used to witness loss
of invertibility under covariance truncation. -/
noncomputable def truncationSingularCoords : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![2, 0, 0]

theorem truncationSingularCoords_def (i : Fin 3) :
    truncationSingularCoords i = match i with
      | 0 => WithLp.toLp 2 ![0, 0, 0] | 1 => WithLp.toLp 2 ![1, 0, 0]
      | 2 => WithLp.toLp 2 ![2, 0, 0] := by fin_cases i <;> rfl

@[simp, grind =] theorem truncationSingularCoords_zero :
    truncationSingularCoords 0 = WithLp.toLp 2 ![0, 0, 0] := rfl
@[simp, grind =] theorem truncationSingularCoords_one :
    truncationSingularCoords 1 = WithLp.toLp 2 ![1, 0, 0] := rfl
@[simp, grind =] theorem truncationSingularCoords_two :
    truncationSingularCoords 2 = WithLp.toLp 2 ![2, 0, 0] := rfl

/-- The three 3D voxel coordinates in `truncationSingularCoords` are pairwise distinct. -/
theorem truncationSingularCoords_injective : Function.Injective truncationSingularCoords := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
    dsimp [truncationSingularCoords] at h0; norm_num at h0

/-- Before truncation, `sqExpCovMatrix 0.003 (Real.sqrt (1 / Real.log 2)) truncationSingularCoords`
is strictly positive definite. -/
theorem sqExpCovMatrix_singularCounterexample_posDef :
    (sqExpCovMatrix 0.003 (Real.sqrt (1 / Real.log 2)) truncationSingularCoords).PosDef := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact sqExpCovMatrix_posDef (by norm_num)
    (Real.sqrt_pos.mpr (one_div_pos.mpr hlog_pos)).ne' truncationSingularCoords_injective

/-- After truncation at $\tau = 1/2$ with correlation length $d = \sqrt{1 / \ln 2}$,
`truncatedSqExpCovMatrix` becomes singular (`det = 0`, hence non-invertible and not positive
definite). -/
theorem truncatedSqExpCovMatrix_singularCounterexample_det_eq_zero :
    let d := Real.sqrt (1 / Real.log 2)
    let T := truncatedSqExpCovMatrix (1 / 2) 0.003 d truncationSingularCoords
    T.det = 0 ∧ ¬ IsUnit T ∧ ¬ T.PosDef := by
  intro d T
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd2 : d ^ 2 = 1 / Real.log 2 := Real.sq_sqrt (one_div_pos.mpr hlog_pos).le
  have hnorm01 : ‖truncationSingularCoords 0 - truncationSingularCoords 1‖ ^ 2 = 1 := by
    simp only [truncationSingularCoords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hnorm12 : ‖truncationSingularCoords 1 - truncationSingularCoords 2‖ ^ 2 = 1 := by
    simp only [truncationSingularCoords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hnorm02 : ‖truncationSingularCoords 0 - truncationSingularCoords 2‖ ^ 2 = 4 := by
    simp only [truncationSingularCoords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hexp1 : Real.exp (-1 / (2 * d ^ 2)) = (Real.sqrt 2)⁻¹ := by
    rw [hd2]
    have harg : -1 / (2 * (1 / Real.log 2)) = Real.log 2 * (-(1 / 2 : ℝ)) := by field_simp
    rw [harg, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
  have hexp4 : Real.exp (-4 / (2 * d ^ 2)) = 1 / 4 := by
    rw [hd2]
    have harg : -4 / (2 * (1 / Real.log 2)) = Real.log 2 * (-2 : ℝ) := by
      rw [div_eq_mul_inv, one_div, mul_inv, inv_inv]; ring
    rw [harg, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have ha_gt : (1 / 2 * 0.003 : ℝ) ^ 2 < 0.003 ^ 2 * (Real.sqrt 2)⁻¹ := by
    have hsqrt2_lt : Real.sqrt 2 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hinv : (1 / 4 : ℝ) < (Real.sqrt 2)⁻¹ := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
        inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      exact hsqrt2_lt
    nlinarith [show (0 : ℝ) < 0.003 ^ 2 by norm_num]
  have hb_le : ¬ (1 / 2 * 0.003 : ℝ) ^ 2 < 0.003 ^ 2 * (1 / 4) := by norm_num
  have hT00 : T 0 0 = 0.003 ^ 2 :=
    truncatedSqExpCovMatrix_diag (by norm_num) (by norm_num) truncationSingularCoords 0
  have hT11 : T 1 1 = 0.003 ^ 2 :=
    truncatedSqExpCovMatrix_diag (by norm_num) (by norm_num) truncationSingularCoords 1
  have hT22 : T 2 2 = 0.003 ^ 2 :=
    truncatedSqExpCovMatrix_diag (by norm_num) (by norm_num) truncationSingularCoords 2
  have hT01 : T 0 1 = 0.003 ^ 2 * (Real.sqrt 2)⁻¹ := by
    have hval : sqExpCovMatrix 0.003 d truncationSingularCoords 0 1 =
        0.003 ^ 2 * (Real.sqrt 2)⁻¹ := by rw [sqExpCovMatrix_apply, hnorm01, hexp1]
    change truncatedSqExpCovMatrix (1 / 2) 0.003 d truncationSingularCoords 0 1 =
      0.003 ^ 2 * (Real.sqrt 2)⁻¹
    rw [truncatedSqExpCovMatrix_apply, hval]; split_ifs with hcond
    · rfl
    · exact absurd (hval ▸ ha_gt) hcond
  have hT12 : T 1 2 = 0.003 ^ 2 * (Real.sqrt 2)⁻¹ := by
    have hval : sqExpCovMatrix 0.003 d truncationSingularCoords 1 2 =
        0.003 ^ 2 * (Real.sqrt 2)⁻¹ := by rw [sqExpCovMatrix_apply, hnorm12, hexp1]
    change truncatedSqExpCovMatrix (1 / 2) 0.003 d truncationSingularCoords 1 2 =
      0.003 ^ 2 * (Real.sqrt 2)⁻¹
    rw [truncatedSqExpCovMatrix_apply, hval]; split_ifs with hcond
    · rfl
    · exact absurd (hval ▸ ha_gt) hcond
  have hT02 : T 0 2 = 0 := by
    have hval : sqExpCovMatrix 0.003 d truncationSingularCoords 0 2 = 0.003 ^ 2 * (1 / 4) := by
      rw [sqExpCovMatrix_apply, hnorm02, hexp4]
    change truncatedSqExpCovMatrix (1 / 2) 0.003 d truncationSingularCoords 0 2 = 0
    rw [truncatedSqExpCovMatrix_apply, hval]; split_ifs with hcond
    · exact absurd (hval ▸ hcond) hb_le
    · rfl
  have hT10 : T 1 0 = 0.003 ^ 2 * (Real.sqrt 2)⁻¹ :=
    (congr_fun (congr_fun (truncatedSqExpCovMatrix_isSymm (1 / 2) 0.003 d
      truncationSingularCoords) 0) 1).trans hT01
  have hT21 : T 2 1 = 0.003 ^ 2 * (Real.sqrt 2)⁻¹ :=
    (congr_fun (congr_fun (truncatedSqExpCovMatrix_isSymm (1 / 2) 0.003 d
      truncationSingularCoords) 1) 2).trans hT12
  have hT20 : T 2 0 = 0 :=
    (congr_fun (congr_fun (truncatedSqExpCovMatrix_isSymm (1 / 2) 0.003 d
      truncationSingularCoords) 0) 2).trans hT02
  let v : Fin 3 → ℝ := ![1, -Real.sqrt 2, 1]
  have hv_ne : v ≠ 0 := by intro h; have h0 := congr_fun h 0; simp [v] at h0
  have hmulVec : T *ᵥ v = 0 := by
    ext i
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, v]
    · simp only [Fin.mk_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hT00, hT01, hT02]; linear_combination 0.003 ^ 2 * (-hsq2)
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hT10, hT11, hT12]; field_simp; linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hT20, hT21, hT22]; linear_combination 0.003 ^ 2 * (-hsq2)
  have hdet : T.det = 0 := by
    by_contra hdet_ne
    exact hv_ne ((Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det T).mpr (Ne.isUnit hdet_ne))) (by simpa using hmulVec))
  have hnot_unit : ¬ IsUnit T := fun hu ↦ ((Matrix.isUnit_iff_isUnit_det T).mp hu).ne_zero hdet
  exact ⟨hdet, hnot_unit, fun hpd ↦ hnot_unit hpd.isUnit⟩

/-! ### Independent two-block diagonal noise model and ROI $L^2$ error -/

/-- Log-amplitude noise standard deviation $\gamma_{\ln A} = 0.01 \max_{j} |y^0_{\mathrm{amp},j}|$
from the noiseless simulated difference data `y0 : M ⊕ M → ℝ`. -/
noncomputable def logAmpNoiseStd {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) : ℝ :=
  0.01 * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y0 (Sum.inl j)|)

theorem logAmpNoiseStd_def {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) :
    logAmpNoiseStd y0 =
      0.01 * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y0 (Sum.inl j)|) := rfl

@[simp, grind =]
theorem logAmpNoiseStd_zero {M : Type*} [Fintype M] [Nonempty M] :
    logAmpNoiseStd (0 : M ⊕ M → ℝ) = 0 := by simp [logAmpNoiseStd]

/-- `logAmpNoiseStd y0` is always nonnegative. -/
theorem logAmpNoiseStd_nonneg {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) :
    0 ≤ logAmpNoiseStd y0 := by
  obtain ⟨j⟩ := ‹Nonempty M›
  exact mul_nonneg (by norm_num)
    (le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |y0 (Sum.inl k)|) (Finset.mem_univ j)))

/-- Every log-amplitude difference component satisfies
`0.01 * |y0 (Sum.inl j)| ≤ logAmpNoiseStd y0`. -/
theorem le_logAmpNoiseStd {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) (j : M) :
    0.01 * |y0 (Sum.inl j)| ≤ logAmpNoiseStd y0 :=
  mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ |y0 (Sum.inl k)|) (Finset.mem_univ j))
    (by norm_num)

/-- `logAmpNoiseStd y0` is strictly positive iff some log-amplitude component is nonzero. -/
theorem logAmpNoiseStd_pos_iff {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) :
    0 < logAmpNoiseStd y0 ↔ ∃ j : M, y0 (Sum.inl j) ≠ 0 := by
  constructor
  · intro h; by_contra hzero; push Not at hzero
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y0 (Sum.inl j)|) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by simp [hzero j]) ?_
      obtain ⟨j⟩ := ‹Nonempty M›
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |y0 (Sum.inl k)|) (Finset.mem_univ j))
    simp [logAmpNoiseStd, hsup] at h
  · rintro ⟨j, hj⟩
    exact lt_of_lt_of_le (mul_pos (by norm_num) (abs_pos.mpr hj)) (le_logAmpNoiseStd y0 j)

/-- Phase noise standard deviation $\gamma_\varphi = 0.01 \max_{j} |y^0_{\mathrm{phase},j}|$ from
the noiseless simulated difference data `y0 : M ⊕ M → ℝ`. -/
noncomputable def phaseNoiseStd {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) : ℝ :=
  0.01 * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y0 (Sum.inr j)|)

theorem phaseNoiseStd_def {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) :
    phaseNoiseStd y0 =
      0.01 * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y0 (Sum.inr j)|) := rfl

@[simp, grind =]
theorem phaseNoiseStd_zero {M : Type*} [Fintype M] [Nonempty M] :
    phaseNoiseStd (0 : M ⊕ M → ℝ) = 0 := by simp [phaseNoiseStd]

/-- `phaseNoiseStd y0` is always nonnegative. -/
theorem phaseNoiseStd_nonneg {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) :
    0 ≤ phaseNoiseStd y0 := by
  obtain ⟨j⟩ := ‹Nonempty M›
  exact mul_nonneg (by norm_num)
    (le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |y0 (Sum.inr k)|) (Finset.mem_univ j)))

/-- Every phase difference component satisfies `0.01 * |y0 (Sum.inr j)| ≤ phaseNoiseStd y0`. -/
theorem le_phaseNoiseStd {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) (j : M) :
    0.01 * |y0 (Sum.inr j)| ≤ phaseNoiseStd y0 :=
  mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ |y0 (Sum.inr k)|) (Finset.mem_univ j))
    (by norm_num)

/-- `phaseNoiseStd y0` is strictly positive iff some phase component is nonzero. -/
theorem phaseNoiseStd_pos_iff {M : Type*} [Fintype M] [Nonempty M] (y0 : M ⊕ M → ℝ) :
    0 < phaseNoiseStd y0 ↔ ∃ j : M, y0 (Sum.inr j) ≠ 0 := by
  constructor
  · intro h; by_contra hzero; push Not at hzero
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y0 (Sum.inr j)|) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by simp [hzero j]) ?_
      obtain ⟨j⟩ := ‹Nonempty M›
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |y0 (Sum.inr k)|) (Finset.mem_univ j))
    simp [phaseNoiseStd, hsup] at h
  · rintro ⟨j, hj⟩
    exact lt_of_lt_of_le (mul_pos (by norm_num) (abs_pos.mpr hj)) (le_phaseNoiseStd y0 j)

/-- Independent two-block diagonal measurement noise covariance matrix
$\Gamma_e = \mathrm{diag}(\gamma_{\ln A}^2 I, \gamma_\varphi^2 I)$. -/
def dotNoiseCov {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) : Matrix (M ⊕ M) (M ⊕ M) ℝ :=
  Matrix.fromBlocks (γAmp ^ 2 • (1 : Matrix M M ℝ)) 0 0 (γPhase ^ 2 • (1 : Matrix M M ℝ))

theorem dotNoiseCov_def {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    dotNoiseCov (M := M) γAmp γPhase =
      Matrix.fromBlocks (γAmp ^ 2 • (1 : Matrix M M ℝ)) 0 0 (γPhase ^ 2 • (1 : Matrix M M ℝ)) :=
  rfl

@[simp, grind =] theorem dotNoiseCov_toBlocks₁₁ {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).toBlocks₁₁ = γAmp ^ 2 • (1 : Matrix M M ℝ) := rfl
@[simp, grind =] theorem dotNoiseCov_toBlocks₁₂ {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).toBlocks₁₂ = 0 := rfl
@[simp, grind =] theorem dotNoiseCov_toBlocks₂₁ {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).toBlocks₂₁ = 0 := rfl
@[simp, grind =] theorem dotNoiseCov_toBlocks₂₂ {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).toBlocks₂₂ = γPhase ^ 2 • (1 : Matrix M M ℝ) := rfl

@[simp, grind =]
theorem dotNoiseCov_inl_inl {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) (i j : M) :
    dotNoiseCov γAmp γPhase (Sum.inl i) (Sum.inl j) = if i = j then γAmp ^ 2 else 0 := by
  simp [dotNoiseCov, Matrix.one_apply]

@[simp, grind =]
theorem dotNoiseCov_inl_inr {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) (i j : M) :
    dotNoiseCov γAmp γPhase (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem dotNoiseCov_inr_inl {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) (i j : M) :
    dotNoiseCov γAmp γPhase (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem dotNoiseCov_inr_inr {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) (i j : M) :
    dotNoiseCov γAmp γPhase (Sum.inr i) (Sum.inr j) = if i = j then γPhase ^ 2 else 0 := by
  simp [dotNoiseCov, Matrix.one_apply]

/-- `dotNoiseCov γAmp γPhase` equals the diagonal matrix with `γAmp ^ 2` on the first block and
`γPhase ^ 2` on the second block. -/
theorem dotNoiseCov_eq_diagonal {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    dotNoiseCov (M := M) γAmp γPhase =
      Matrix.diagonal (Sum.elim (fun _ ↦ γAmp ^ 2) (fun _ ↦ γPhase ^ 2)) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.diagonal]

/-- `dotNoiseCov γAmp γPhase` is symmetric. -/
theorem dotNoiseCov_isSymm {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).IsSymm := by
  rw [dotNoiseCov_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- `dotNoiseCov γAmp γPhase` is Hermitian (symmetric over `ℝ`). -/
theorem dotNoiseCov_isHermitian {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).IsHermitian :=
  isHermitian_iff_isSymm.mpr (dotNoiseCov_isSymm γAmp γPhase)

/-- `dotNoiseCov γAmp γPhase` is positive semidefinite for all `γAmp` and `γPhase`. -/
theorem dotNoiseCov_posSemidef {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).PosSemidef := by
  rw [dotNoiseCov_eq_diagonal]
  exact Matrix.PosSemidef.diagonal fun x ↦ by rcases x with _ | _ <;> exact sq_nonneg _

/-- `dotNoiseCov γAmp γPhase` is strictly positive definite if and only if `M` is empty or both
noise standard deviations are nonzero. -/
theorem dotNoiseCov_posDef_iff {M : Type*} [DecidableEq M] (γAmp γPhase : ℝ) :
    (dotNoiseCov (M := M) γAmp γPhase).PosDef ↔ IsEmpty M ∨ (γAmp ≠ 0 ∧ γPhase ≠ 0) := by
  rw [dotNoiseCov_eq_diagonal, Matrix.posDef_diagonal_iff]
  constructor
  · intro h
    rcases isEmpty_or_nonempty M with hE | ⟨⟨m⟩⟩
    · exact Or.inl hE
    · right
      exact ⟨sq_pos_iff.mp (by simpa using h (Sum.inl m)),
        sq_pos_iff.mp (by simpa using h (Sum.inr m))⟩
  · rintro (hE | ⟨h1, h2⟩) x
    · rcases x with m | m <;> exact isEmptyElim m
    · rcases x with _ | _ <;> exact sq_pos_iff.mpr (by assumption)

/-- Left/right inverse multiplication for `dotNoiseCov γAmp γPhase` when `γAmp ≠ 0` and
`γPhase ≠ 0`. -/
theorem dotNoiseCov_mul_inv {M : Type*} [Fintype M] [DecidableEq M] {γAmp γPhase : ℝ}
    (hAmp : γAmp ≠ 0) (hPhase : γPhase ≠ 0) :
    dotNoiseCov (M := M) γAmp γPhase * dotNoiseCov γAmp⁻¹ γPhase⁻¹ = 1 := by
  simp only [dotNoiseCov, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_zero, smul_smul]
  rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hAmp, inv_mul_cancel₀ hPhase, one_pow,
    one_smul, Matrix.fromBlocks_one]

/-- Left multiplication by `dotNoiseCov γAmp⁻¹ γPhase⁻¹` cancels `dotNoiseCov γAmp γPhase`. -/
theorem dotNoiseCov_inv_mul {M : Type*} [Fintype M] [DecidableEq M] {γAmp γPhase : ℝ}
    (hAmp : γAmp ≠ 0) (hPhase : γPhase ≠ 0) :
    dotNoiseCov (M := M) γAmp⁻¹ γPhase⁻¹ * dotNoiseCov γAmp γPhase = 1 := by
  simpa only [inv_inv] using dotNoiseCov_mul_inv (inv_ne_zero hAmp) (inv_ne_zero hPhase)

/-- Explicit inverse formula `(dotNoiseCov γAmp γPhase)⁻¹ = dotNoiseCov γAmp⁻¹ γPhase⁻¹` for
nonzero noise standard deviations. -/
theorem dotNoiseCov_inv_eq {M : Type*} [Fintype M] [DecidableEq M] {γAmp γPhase : ℝ}
    (hAmp : γAmp ≠ 0) (hPhase : γPhase ≠ 0) :
    (dotNoiseCov (M := M) γAmp γPhase)⁻¹ = dotNoiseCov γAmp⁻¹ γPhase⁻¹ :=
  Matrix.inv_eq_right_inv (dotNoiseCov_mul_inv hAmp hPhase)

/-- Block-matrix form of the inverse of `dotNoiseCov γAmp γPhase` for nonzero noise standard
deviations. -/
theorem dotNoiseCov_inv_eq_fromBlocks {M : Type*} [Fintype M] [DecidableEq M] {γAmp γPhase : ℝ}
    (hAmp : γAmp ≠ 0) (hPhase : γPhase ≠ 0) :
    (dotNoiseCov (M := M) γAmp γPhase)⁻¹ =
      Matrix.fromBlocks ((γAmp ^ 2)⁻¹ • (1 : Matrix M M ℝ)) 0 0
        ((γPhase ^ 2)⁻¹ • (1 : Matrix M M ℝ)) := by
  rw [dotNoiseCov_inv_eq hAmp hPhase, dotNoiseCov_def, inv_pow, inv_pow]

/-- `dotNoiseCov γAmp γPhase` is invertible if and only if `M` is empty or both noise standard
deviations are nonzero. -/
theorem dotNoiseCov_isUnit_iff {M : Type*} [Fintype M] [DecidableEq M] (γAmp γPhase : ℝ) :
    IsUnit (dotNoiseCov (M := M) γAmp γPhase) ↔ IsEmpty M ∨ (γAmp ≠ 0 ∧ γPhase ≠ 0) := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty M with hE | ⟨⟨m⟩⟩
    · exact Or.inl hE
    · right
      have hne : ∀ x : M ⊕ M,
          Sum.elim (fun _ : M ↦ γAmp ^ 2) (fun _ : M ↦ γPhase ^ 2) x ≠ 0 := by
        rw [dotNoiseCov_eq_diagonal] at h
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h
        rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hdet
        exact fun x ↦ hdet x (Finset.mem_univ x)
      exact ⟨fun h0 ↦ hne (Sum.inl m) (by simp [h0]), fun h0 ↦ hne (Sum.inr m) (by simp [h0])⟩
  · rintro (hE | ⟨hAmp, hPhase⟩)
    · rw [Matrix.isUnit_iff_isUnit_det]
      have h1 : dotNoiseCov (M := M) γAmp γPhase = 1 := by
        ext i _; rcases i with m | m <;> exact isEmptyElim m
      simp [h1]
    · exact ((dotNoiseCov_posDef_iff γAmp γPhase).mpr (Or.inr ⟨hAmp, hPhase⟩)).isUnit

/-- `dotNoiseCov γAmp γPhase` commutes with every two-block diagonal matrix
`Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem dotNoiseCov_mul_fromBlocks_eq_fromBlocks_mul {M : Type*} [Fintype M] [DecidableEq M]
    (γAmp γPhase : ℝ) (P₁ P₂ : Matrix M M ℝ) :
    dotNoiseCov γAmp γPhase * Matrix.fromBlocks P₁ 0 0 P₂ =
      Matrix.fromBlocks P₁ 0 0 P₂ * dotNoiseCov γAmp γPhase := by
  simp only [dotNoiseCov, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_zero]

/-- `Commute` formulation of commutation between `dotNoiseCov γAmp γPhase` and
`Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem dotNoiseCov_commute_fromBlocks {M : Type*} [Fintype M] [DecidableEq M]
    (γAmp γPhase : ℝ) (P₁ P₂ : Matrix M M ℝ) :
    Commute (dotNoiseCov γAmp γPhase) (Matrix.fromBlocks P₁ 0 0 P₂) :=
  dotNoiseCov_mul_fromBlocks_eq_fromBlocks_mul γAmp γPhase P₁ P₂

/-- ROI $L^2$ reconstruction error $\| \widehat{x} - x_{\mathrm{true}} \|_2$. -/
noncomputable def l2ReconstructionError {n : Type*} [Fintype n] (xHat xTrue : n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (xHat - xTrue)‖

theorem l2ReconstructionError_def {n : Type*} [Fintype n] (xHat xTrue : n → ℝ) :
    l2ReconstructionError xHat xTrue = ‖WithLp.toLp 2 (xHat - xTrue)‖ := rfl

/-- The $L^2$ reconstruction error of a vector against itself vanishes. -/
@[simp, grind =]
theorem l2ReconstructionError_self {n : Type*} [Fintype n] (x : n → ℝ) :
    l2ReconstructionError x x = 0 := by simp [l2ReconstructionError]

/-- The $L^2$ reconstruction error is always nonnegative. -/
theorem l2ReconstructionError_nonneg {n : Type*} [Fintype n] (xHat xTrue : n → ℝ) :
    0 ≤ l2ReconstructionError xHat xTrue := norm_nonneg _

/-- The $L^2$ reconstruction error is zero if and only if `xHat = xTrue`. -/
theorem l2ReconstructionError_eq_zero_iff {n : Type*} [Fintype n] (xHat xTrue : n → ℝ) :
    l2ReconstructionError xHat xTrue = 0 ↔ xHat = xTrue := by
  simp [l2ReconstructionError, sub_eq_zero]

/-- Symmetry of the $L^2$ reconstruction error. -/
theorem l2ReconstructionError_symm {n : Type*} [Fintype n] (xHat xTrue : n → ℝ) :
    l2ReconstructionError xHat xTrue = l2ReconstructionError xTrue xHat := by
  simp only [l2ReconstructionError]
  rw [← neg_sub xTrue xHat, WithLp.toLp_neg, norm_neg]

/-- Squared $L^2$ reconstruction error as the sum of squared voxelwise errors. -/
theorem l2ReconstructionError_sq {n : Type*} [Fintype n] (xHat xTrue : n → ℝ) :
    l2ReconstructionError xHat xTrue ^ 2 = ∑ i : n, (xHat i - xTrue i) ^ 2 := by
  simp [l2ReconstructionError, PiLp.norm_sq_eq_of_L2]

/-- Explicit square-root formula for the $L^2$ reconstruction error. -/
theorem l2ReconstructionError_eq_sqrt_sum_sq {n : Type*} [Fintype n] (xHat xTrue : n → ℝ) :
    l2ReconstructionError xHat xTrue = Real.sqrt (∑ i : n, (xHat i - xTrue i) ^ 2) := by
  rw [← Real.sqrt_sq (l2ReconstructionError_nonneg xHat xTrue), l2ReconstructionError_sq]

/-- Triangle inequality for the $L^2$ reconstruction error. -/
theorem l2ReconstructionError_triangle {n : Type*} [Fintype n] (x y z : n → ℝ) :
    l2ReconstructionError x z ≤ l2ReconstructionError x y + l2ReconstructionError y z := by
  simp only [l2ReconstructionError]
  have hsub : WithLp.toLp 2 (x - z) = WithLp.toLp 2 (x - y) + WithLp.toLp 2 (y - z) := by
    ext i; simp
  rw [hsub]
  exact norm_add_le _ _

/-- Splitting the squared FOV $L^2$ error over `n ⊕ nTilde` into ROI and RONI contributions. -/
theorem l2ReconstructionError_sum_sq {n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (xHat xTrue : n ⊕ nTilde → ℝ) :
    l2ReconstructionError xHat xTrue ^ 2 =
      l2ReconstructionError (xHat ∘ Sum.inl) (xTrue ∘ Sum.inl) ^ 2 +
        l2ReconstructionError (xHat ∘ Sum.inr) (xTrue ∘ Sum.inr) ^ 2 := by
  simp [l2ReconstructionError_sq, Fintype.sum_sum_type]

/-- The ROI $L^2$ error on `n` is bounded above by the full FOV $L^2$ error on `n ⊕ nTilde`. -/
theorem l2ReconstructionError_inl_le {n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (xHat xTrue : n ⊕ nTilde → ℝ) :
    l2ReconstructionError (xHat ∘ Sum.inl) (xTrue ∘ Sum.inl) ≤
      l2ReconstructionError xHat xTrue := by
  have hsq : l2ReconstructionError (xHat ∘ Sum.inl) (xTrue ∘ Sum.inl) ^ 2 ≤
      l2ReconstructionError xHat xTrue ^ 2 := by
    rw [l2ReconstructionError_sum_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [l2ReconstructionError_nonneg (xHat ∘ Sum.inl) (xTrue ∘ Sum.inl),
    l2ReconstructionError_nonneg xHat xTrue]

end Papers.arxiv_2604_26548
