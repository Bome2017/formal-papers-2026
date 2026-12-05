module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2606_03571.Defs
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Channel Charting and CSI Feature Engineering

Formalization of channel charting (CC), CSI feature engineering, Siamese and triplet objectives,
and the five-layer encoder from Passah, de Lamare, and Chorti (`arXiv:2606.03571v1`), under
standard Lean axioms:

1. **CSI Feature Engineering**: path-loss scaling (`csiScaleExponent`, `csiScalingFactor`,
   `scaleCSI`), raw second-order CSI moment (`csiSecondMoment`) bridged to
   `TauCeti.sampleSecondMoment` (`csiSecondMoment_eq_sampleSecondMoment`,
   `sampleSecondMoment_csi_eq`), unitary beamspace magnitude matrix (`beamspaceMatrix`), and
   vectorized feature extraction (`extractCSIFeatures`).
2. **Siamese and Triplet Objectives**: `samplingDistance`, `siameseChartLoss`, and
   `tripletChartLoss` with nonnegativity, zero-loss characterizations, and isometry invariance.
3. **Encoder Analysis, BN Absorption, and `NeuralNetwork.ANN` Bridges**: continuity,
   measurability, inference-time batch normalization absorption
   (`BatchNormLayer.batchNorm_denseLayer_eq_denseLayer`,
   `ChartEncoder5LayerBN.evalBN_eq_toChartEncoder5Layer_eval`), canonical `NeuralNetwork.ANN`
   realizations (`ChartEncoder5Layer.toANN_realize`, `ChartEncoder5Layer.toANN_realizeAt`,
   `ChartEncoder5LayerBN.toChartEncoder5Layer_toANN_realize`,
   `ChartEncoder5LayerBN.toChartEncoder5Layer_toANN_realizeAt`), and non-vacuity witnesses.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):
- **Section II.A**: `samplingDistance`, `siameseChartLoss` (Eq. (5)),
  `tripletChartLoss` (Eq. (6)).
- **Section III.C**: `csiScaleExponent`, `csiScalingFactor`, `scaleCSI` (Eq. (10)),
  `csiSecondMoment` (Eq. (11)), `beamspaceMatrix` (Eq. (12)),
  `extractCSIFeatures` (Eq. (13)).
- **Section VI.A.2 (`\label{table_encoder}`, Fig. 4 `\label{neural_}`)**: encoder regularity,
  batch normalization absorption, and `NeuralNetwork.ANN` realization bridges.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03571

open ComplexConjugate Matrix
open scoped ComplexOrder

/-! ### 1. CSI Feature Engineering -/

section CSIFeatures

/-- Path-loss-dependent CSI scaling exponent $\beta = 1 + \frac{1}{2\gamma}$. -/
noncomputable def csiScaleExponent (γ : ℝ) : ℝ :=
  1 + 1 / (2 * γ)

/-- Definitional unfolding of `csiScaleExponent`. -/
theorem csiScaleExponent_def (γ : ℝ) : csiScaleExponent γ = 1 + 1 / (2 * γ) := by rfl

/-- Evaluation of `csiScaleExponent` in simp-normal form. -/
@[simp, grind =]
theorem csiScaleExponent_apply (γ : ℝ) : csiScaleExponent γ = 1 + (2 * γ)⁻¹ := by
  simp [csiScaleExponent_def]

/-- Scalar CSI normalization factor $\frac{N^{\beta - 1}}{\|\mathbf{h}\|_2^{\beta}}$ for
$N$-antenna CSI vector $\mathbf{h}$ and path-loss parameter $\gamma$. -/
noncomputable def csiScalingFactor (N : ℕ) (γ : ℝ) (h : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (N : ℝ) ^ (csiScaleExponent γ - 1) / ‖h‖ ^ (csiScaleExponent γ)

/-- Definitional unfolding of `csiScalingFactor`. -/
theorem csiScalingFactor_def (N : ℕ) (γ : ℝ) (h : EuclideanSpace ℂ (Fin N)) :
    csiScalingFactor N γ h = (N : ℝ) ^ (csiScaleExponent γ - 1) / ‖h‖ ^ (csiScaleExponent γ) := by
  rfl

/-- Evaluation of `csiScalingFactor` in simp-normal form. -/
@[simp, grind =]
theorem csiScalingFactor_apply (N : ℕ) (γ : ℝ) (h : EuclideanSpace ℂ (Fin N)) :
    csiScalingFactor N γ h = (N : ℝ) ^ (2 * γ)⁻¹ / ‖h‖ ^ (1 + (2 * γ)⁻¹) := by
  simp [csiScalingFactor_def]

/-- Scaled CSI vector $\bar{\mathbf{h}} = \frac{N^{\beta - 1}}{\|\mathbf{h}\|_2^{\beta}} \mathbf{h}$
used to mitigate path-loss dynamic range before second-moment extraction. -/
noncomputable def scaleCSI (N : ℕ) (γ : ℝ) (h : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  (csiScalingFactor N γ h : ℂ) • h

/-- Definitional unfolding of `scaleCSI`. -/
theorem scaleCSI_def (N : ℕ) (γ : ℝ) (h : EuclideanSpace ℂ (Fin N)) :
    scaleCSI N γ h = (csiScalingFactor N γ h : ℂ) • h := by rfl

/-- Coordinate evaluation of `scaleCSI` in simp-normal form. -/
@[simp, grind =]
theorem scaleCSI_apply (N : ℕ) (γ : ℝ) (h : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    scaleCSI N γ h i =
      (((N : ℝ) ^ (2 * γ)⁻¹ : ℝ) : ℂ) / (((‖h‖ ^ (1 + (2 * γ)⁻¹) : ℝ) : ℂ)) * h i := by
  simp [scaleCSI_def]

private lemma csiScalingFactor_nonneg (N : ℕ) (γ : ℝ) (h : EuclideanSpace ℂ (Fin N)) :
    0 ≤ csiScalingFactor N γ h := by
  rw [csiScalingFactor_def]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg (norm_nonneg h) _)

/-- The Euclidean norm of the scaled CSI vector $\bar{\mathbf{h}}$ equals
$(N / \|\mathbf{h}\|_2)^{1 / (2\gamma)}$ whenever $\mathbf{h} \ne 0$. -/
theorem norm_scaleCSI {N : ℕ} {γ : ℝ} {h : EuclideanSpace ℂ (Fin N)} (hh : h ≠ 0) :
    ‖scaleCSI N γ h‖ = ((N : ℝ) / ‖h‖) ^ (1 / (2 * γ)) := by
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hc_nonneg : 0 ≤ csiScalingFactor N γ h := csiScalingFactor_nonneg N γ h
  rw [scaleCSI_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg,
    csiScalingFactor_def, csiScaleExponent_def]
  have h_sub : (1 + 1 / (2 * γ)) - 1 = 1 / (2 * γ) := by ring
  have h_pow : ‖h‖ ^ (1 + 1 / (2 * γ)) = ‖h‖ * ‖h‖ ^ (1 / (2 * γ)) := by
    rw [Real.rpow_add hh_pos, Real.rpow_one]
  rw [h_sub, h_pow, Real.div_rpow hN_nonneg hh_pos.le]
  field_simp [hh_pos.ne']

/-- Positive radial scaling $\mathbf{h} \mapsto c \mathbf{h}$ ($c > 0$) rescales `scaleCSI`
by $c^{-1 / (2\gamma)}$; in particular, for $\gamma = 1/2$, `scaleCSI` scales inversely as
$c^{-1}$. -/
theorem scaleCSI_smul_pos {N : ℕ} {γ : ℝ} {h : EuclideanSpace ℂ (Fin N)} {c : ℝ} (hc : 0 < c) :
    scaleCSI N γ ((c : ℂ) • h) = ((c ^ (-(1 / (2 * γ))) : ℝ) : ℂ) • scaleCSI N γ h := by
  ext i
  have h_norm : ‖(c : ℂ) • h‖ = c * ‖h‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h_mul : (c * ‖h‖) ^ (1 + (2 * γ)⁻¹) = c ^ (1 + (2 * γ)⁻¹) * ‖h‖ ^ (1 + (2 * γ)⁻¹) :=
    Real.mul_rpow hc.le (norm_nonneg h)
  have h_cadd : c ^ (1 + (2 * γ)⁻¹) = c * c ^ (2 * γ)⁻¹ := by
    rw [Real.rpow_add hc, Real.rpow_one]
  have h_cneg : c ^ (-(1 / (2 * γ))) = (c ^ (2 * γ)⁻¹)⁻¹ := by
    rw [one_div, Real.rpow_neg hc.le]
  simp only [scaleCSI_apply, PiLp.smul_apply, smul_eq_mul, h_norm, h_mul, h_cadd, h_cneg]
  push_cast
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  field_simp [hc_ne]

/-- Raw second-order statistical moment matrix $\mathbf{R} = \mathbf{h} \mathbf{h}^H \in
\mathbb{C}^{N \times N}$ of a complex CSI vector $\mathbf{h}$. -/
def csiSecondMoment {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec h.ofLp (star h.ofLp)

/-- Definitional unfolding of `csiSecondMoment`. -/
theorem csiSecondMoment_def {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    csiSecondMoment h = Matrix.vecMulVec h.ofLp (star h.ofLp) := by rfl

/-- Entrywise evaluation of the raw second-order CSI moment matrix:
$(\mathbf{h}\mathbf{h}^H)_{a,b} = h_a \overline{h_b}$. -/
theorem csiSecondMoment_apply {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (a b : Fin N) :
    csiSecondMoment h a b = h a * star (h b) := by rfl

/-- Simp-normal entrywise evaluation of `csiSecondMoment`. -/
@[simp, grind =]
theorem csiSecondMoment_apply_conj {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (a b : Fin N) :
    csiSecondMoment h a b = h a * starRingEnd ℂ (h b) := by rfl

/-- The raw second-order CSI moment matrix $\mathbf{h} \mathbf{h}^H$ is positive semidefinite. -/
theorem csiSecondMoment_posSemidef {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    (csiSecondMoment h).PosSemidef := by
  rw [csiSecondMoment_def]
  exact Matrix.posSemidef_vecMulVec_self_star h.ofLp

/-- The raw second-order CSI moment matrix $\mathbf{h} \mathbf{h}^H$ is Hermitian. -/
theorem csiSecondMoment_isHermitian {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    (csiSecondMoment h).IsHermitian :=
  (csiSecondMoment_posSemidef h).isHermitian

/-- Global carrier-phase invariance of the raw second-order CSI moment: for any unit-modulus
phase factor $u \in \mathbb{C}$ with $\|u\| = 1$,
$(u\mathbf{h})(u\mathbf{h})^H = \mathbf{h}\mathbf{h}^H$. -/
theorem csiSecondMoment_phase_invariant {N : ℕ} (h : EuclideanSpace ℂ (Fin N))
    {u : ℂ} (hu : ‖u‖ = 1) :
    csiSecondMoment (u • h) = csiSecondMoment h := by
  ext a b
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  simp only [csiSecondMoment_apply, PiLp.smul_apply, smul_eq_mul, star_mul']
  rw [mul_mul_mul_comm, hu_mul, one_mul]

/-- Single-sample bridge identifying `csiSecondMoment h` with `TauCeti.sampleSecondMoment` over
`Fin 1`. -/
theorem csiSecondMoment_eq_sampleSecondMoment {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    csiSecondMoment h = TauCeti.sampleSecondMoment (fun (_ : Fin 1) ↦ h.ofLp) := by
  rw [csiSecondMoment_def, TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum,
    Fintype.card_fin]
  simp

/-- Multi-user average of raw CSI second moments equals `TauCeti.sampleSecondMoment` of the raw
CSI vectors across all $U$ users. -/
theorem sampleSecondMoment_csi_eq {U N : ℕ} (h : Fin U → EuclideanSpace ℂ (Fin N)) :
    TauCeti.sampleSecondMoment (fun i ↦ (h i).ofLp) =
      (1 / (U : ℂ)) • ∑ i : Fin U, csiSecondMoment (h i) := by
  rw [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
    one_div]
  simp_rw [csiSecondMoment_def]

/-- Beamspace magnitude matrix $\mathbf{K} = |\mathbf{T} \mathbf{R} \mathbf{T}^H| \in
\mathbb{R}^{N \times N}$ obtained by entrywise modulus after unitary transformation. -/
noncomputable def beamspaceMatrix {N : ℕ} (T R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ ‖(T * R * Tᴴ) a b‖

/-- Definitional unfolding of `beamspaceMatrix`. -/
theorem beamspaceMatrix_def {N : ℕ} (T R : Matrix (Fin N) (Fin N) ℂ) :
    beamspaceMatrix T R = Matrix.of fun a b ↦ ‖(T * R * Tᴴ) a b‖ := by rfl

/-- Entrywise evaluation of `beamspaceMatrix`. -/
@[simp, grind =]
theorem beamspaceMatrix_apply {N : ℕ} (T R : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    beamspaceMatrix T R a b = ‖(T * R * Tᴴ) a b‖ := by rfl

/-- Every entry of the beamspace magnitude matrix $\mathbf{K}$ is nonnegative. -/
theorem beamspaceMatrix_nonneg {N : ℕ} (T R : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    0 ≤ beamspaceMatrix T R a b := by
  rw [beamspaceMatrix_apply]
  exact norm_nonneg _

/-- If $\mathbf{R}$ is Hermitian, then the beamspace magnitude matrix
$\mathbf{K} = |\mathbf{T} \mathbf{R} \mathbf{T}^H|$ is real symmetric. -/
theorem beamspaceMatrix_isSymm {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) :
    (beamspaceMatrix T R).IsSymm := by
  ext a b
  have h_herm : (T * R * Tᴴ)ᴴ = T * R * Tᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hR.eq, Matrix.mul_assoc]
  have h_entry : (T * R * Tᴴ) b a = star ((T * R * Tᴴ) a b) := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M b a) h_herm.symm
  simp only [Matrix.transpose_apply, beamspaceMatrix_apply, h_entry, norm_star]

/-- Rank-one factorization of the beamspace magnitude matrix of `csiSecondMoment h`:
$|\mathbf{T} (\mathbf{h} \mathbf{h}^H) \mathbf{T}^H|_{a,b} = \|(\mathbf{T}\mathbf{h})_a\| \cdot
\|(\mathbf{T}\mathbf{h})_b\|$. -/
theorem beamspaceMatrix_csiSecondMoment_eq {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) (a b : Fin N) :
    beamspaceMatrix T (csiSecondMoment h) a b =
      ‖(T.toEuclideanLin h) a‖ * ‖(T.toEuclideanLin h) b‖ := by
  have h_entry : (T * csiSecondMoment h * Tᴴ) a b =
      (T.toEuclideanLin h) a * star ((T.toEuclideanLin h) b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, csiSecondMoment_apply,
      Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
    rw [star_sum (R := ℂ)]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul']
    ring
  rw [beamspaceMatrix_apply, h_entry, norm_mul, norm_star]

/-- Phase invariance of the beamspace magnitude matrix of a CSI second moment: for $\|u\| = 1$,
$|\mathbf{T} (u\mathbf{h})(u\mathbf{h})^H \mathbf{T}^H| =
|\mathbf{T} \mathbf{h}\mathbf{h}^H \mathbf{T}^H|$. -/
theorem beamspaceMatrix_csiSecondMoment_phase_invariant {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) {u : ℂ} (hu : ‖u‖ = 1) :
    beamspaceMatrix T (csiSecondMoment (u • h)) = beamspaceMatrix T (csiSecondMoment h) := by
  rw [csiSecondMoment_phase_invariant h hu]

private lemma norm_toEuclideanLin_unitary {N : ℕ} {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin N) ℂ) (h : EuclideanSpace ℂ (Fin N)) :
    ‖T.toEuclideanLin h‖ = ‖h‖ := by
  have h_inner : inner ℂ (T.toEuclideanLin h) (T.toEuclideanLin h) = inner ℂ h h := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.star_eq_conjTranspose, hT.1,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have h_sq : ‖T.toEuclideanLin h‖ ^ 2 = ‖h‖ ^ 2 := by
    simp only [inner_self_eq_norm_sq_to_K] at h_inner
    exact_mod_cast h_inner
  nlinarith [norm_nonneg (T.toEuclideanLin h), norm_nonneg h]

/-- Unitary Frobenius-norm conservation: for any unitary matrix $\mathbf{T} \in U(N)$,
$\sum_{a,b} |\mathbf{T} (\mathbf{h}\mathbf{h}^H) \mathbf{T}^H|_{a,b}^2 = \|\mathbf{h}\|_2^4$. -/
theorem beamspaceMatrix_frobenius_sq {N : ℕ} {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin N) ℂ) (h : EuclideanSpace ℂ (Fin N)) :
    ∑ a : Fin N, ∑ b : Fin N, beamspaceMatrix T (csiSecondMoment h) a b ^ 2 = ‖h‖ ^ 4 := by
  simp_rw [beamspaceMatrix_csiSecondMoment_eq, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
    ← EuclideanSpace.norm_sq_eq, norm_toEuclideanLin_unitary hT h]
  ring

/-- Full CSI feature extraction pipeline mapping an $N$-antenna complex CSI vector $\mathbf{h}$
to a vectorized real beamspace feature $\mathbf{f} = \mathrm{vec}(\mathbf{K}) \in \mathbb{R}^{N^2}$
via CSI scaling, raw second-moment computation, unitary beamspace transformation, and
row-major vectorization `finProdFinEquiv`. -/
noncomputable def extractCSIFeatures (N : ℕ) (γ : ℝ) (T : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℝ (Fin (N * N)) :=
  WithLp.toLp 2 fun k ↦
    beamspaceMatrix T (csiSecondMoment (scaleCSI N γ h))
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `extractCSIFeatures`. -/
theorem extractCSIFeatures_def (N : ℕ) (γ : ℝ) (T : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) :
    extractCSIFeatures N γ T h = WithLp.toLp 2 fun k ↦
      beamspaceMatrix T (csiSecondMoment (scaleCSI N γ h))
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Coordinate evaluation of `extractCSIFeatures` in simp-normal form. -/
@[simp, grind =]
theorem extractCSIFeatures_apply (N : ℕ) (γ : ℝ) (T : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) (k : Fin (N * N)) :
    extractCSIFeatures N γ T h k =
      ‖(T * csiSecondMoment (scaleCSI N γ h) * Tᴴ)
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ := by rfl

/-- All coordinates of the extracted CSI feature vector $\mathbf{f}$ are nonnegative. -/
theorem extractCSIFeatures_nonneg (N : ℕ) (γ : ℝ) (T : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) (k : Fin (N * N)) :
    0 ≤ extractCSIFeatures N γ T h k := by
  rw [extractCSIFeatures_apply]
  exact norm_nonneg _

/-- Global carrier-phase invariance of the full CSI feature extractor: for $\|u\| = 1$,
$\mathrm{extractCSIFeatures}(N, \gamma, \mathbf{T}, u \mathbf{h}) =
\mathrm{extractCSIFeatures}(N, \gamma, \mathbf{T}, \mathbf{h})$. -/
theorem extractCSIFeatures_phase_invariant (N : ℕ) (γ : ℝ) (T : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) {u : ℂ} (hu : ‖u‖ = 1) :
    extractCSIFeatures N γ T (u • h) = extractCSIFeatures N γ T h := by
  have h_scale : scaleCSI N γ (u • h) = u • scaleCSI N γ h := by
    ext i
    have h_norm : ‖u • h‖ = ‖h‖ := by rw [norm_smul, hu, one_mul]
    simp only [scaleCSI_apply, PiLp.smul_apply, smul_eq_mul, h_norm]
    ring
  rw [extractCSIFeatures_def, extractCSIFeatures_def, h_scale,
    beamspaceMatrix_csiSecondMoment_phase_invariant T (scaleCSI N γ h) hu]

/-- Squared Euclidean norm of the extracted CSI feature vector under a unitary beamspace transform:
$\|\mathbf{f}\|_2^2 = (N / \|\mathbf{h}\|_2)^{2/\gamma}$ whenever $\gamma > 0$ and
$\mathbf{h} \ne 0$. -/
theorem norm_sq_extractCSIFeatures {N : ℕ} {γ : ℝ} {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin N) ℂ) {h : EuclideanSpace ℂ (Fin N)}
    (hγ : 0 < γ) (hh : h ≠ 0) :
    ‖extractCSIFeatures N γ T h‖ ^ 2 = ((N : ℝ) / ‖h‖) ^ (2 / γ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h_sum : ∑ k : Fin (N * N), (extractCSIFeatures N γ T h k) ^ 2 =
      ∑ a : Fin N, ∑ b : Fin N,
        beamspaceMatrix T (csiSecondMoment (scaleCSI N γ h)) a b ^ 2 :=
    (Equiv.sum_comp finProdFinEquiv.symm fun p : Fin N × Fin N ↦
      beamspaceMatrix T (csiSecondMoment (scaleCSI N γ h)) p.1 p.2 ^ 2).trans
        (Fintype.sum_prod_type _)
  rw [h_sum, beamspaceMatrix_frobenius_sq hT (scaleCSI N γ h), norm_scaleCSI hh]
  have h_nonneg : 0 ≤ (N : ℝ) / ‖h‖ := div_nonneg (Nat.cast_nonneg N) (norm_nonneg h)
  rw [← Real.rpow_natCast (((N : ℝ) / ‖h‖) ^ (1 / (2 * γ))) 4, ← Real.rpow_mul h_nonneg]
  congr 1
  field_simp [hγ.ne']
  norm_num

end CSIFeatures

/-! ### 2. Siamese and Triplet Channel Charting Objectives -/

section ChartObjectives

/-- Temporal sampling distance proxy $d_s = |i - j| \Delta_d$ between UE sample indices $i$ and
$j$ with average per-sample displacement $\Delta_d$. -/
def samplingDistance (Δd : ℝ) (i j : ℕ) : ℝ := |(i : ℝ) - (j : ℝ)| * Δd

/-- Definitional unfolding of `samplingDistance`. -/
theorem samplingDistance_def (Δd : ℝ) (i j : ℕ) :
    samplingDistance Δd i j = |(i : ℝ) - (j : ℝ)| * Δd := by rfl

/-- Evaluation of `samplingDistance` in simp-normal form. -/
@[simp, grind =]
theorem samplingDistance_apply (Δd : ℝ) (i j : ℕ) :
    samplingDistance Δd i j = |(i : ℝ) - (j : ℝ)| * Δd := by rfl

/-- Symmetry of the sampling distance proxy: $d_s(i, j) = d_s(j, i)$. -/
theorem samplingDistance_symm (Δd : ℝ) (i j : ℕ) :
    samplingDistance Δd i j = samplingDistance Δd j i := by
  rw [samplingDistance_def, samplingDistance_def, abs_sub_comm]

/-- Self-distance vanishes for the sampling distance proxy: $d_s(i, i) = 0$. -/
theorem samplingDistance_self (Δd : ℝ) (i : ℕ) : samplingDistance Δd i i = 0 := by simp

/-- Nonnegativity of the sampling distance proxy when $\Delta_d \ge 0$. -/
theorem samplingDistance_nonneg {Δd : ℝ} (hΔd : 0 ≤ Δd) (i j : ℕ) :
    0 ≤ samplingDistance Δd i j :=
  mul_nonneg (abs_nonneg _) hΔd

/-- Siamese channel charting objective
$\mathcal{C}_s = \frac{1}{|\mathcal{T}_s|} \sum_{(i,j) \in \mathcal{T}_s}
(\|\mathbf{z}_i - \mathbf{z}_j\|_2 - d_s(i, j))^2$. -/
noncomputable def siameseChartLoss {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ) : ℝ :=
  (1 / (pairs.card : ℝ)) * ∑ p ∈ pairs, (‖z p.1 - z p.2‖ - samplingDistance Δd p.1 p.2) ^ 2

/-- Definitional unfolding of `siameseChartLoss`. -/
theorem siameseChartLoss_def {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ) :
    siameseChartLoss z pairs Δd = (1 / (pairs.card : ℝ)) *
      ∑ p ∈ pairs, (‖z p.1 - z p.2‖ - samplingDistance Δd p.1 p.2) ^ 2 := by rfl

/-- Evaluation of `siameseChartLoss` in simp-normal form. -/
@[simp, grind =]
theorem siameseChartLoss_apply {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ) :
    siameseChartLoss z pairs Δd = (pairs.card : ℝ)⁻¹ *
      ∑ p ∈ pairs, (‖z p.1 - z p.2‖ - |(p.1 : ℝ) - (p.2 : ℝ)| * Δd) ^ 2 := by
  simp [siameseChartLoss_def]

/-- Nonnegativity of the Siamese channel charting loss $\mathcal{C}_s \ge 0$. -/
theorem siameseChartLoss_nonneg {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ) :
    0 ≤ siameseChartLoss z pairs Δd := by
  rw [siameseChartLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact zero-loss characterization for the Siamese channel charting objective on a nonempty
pair set: $\mathcal{C}_s = 0$ if and only if every sampled pair $(i, j)$ satisfies
$\|\mathbf{z}_i - \mathbf{z}_j\|_2 = d_s(i, j)$. -/
theorem siameseChartLoss_eq_zero_iff {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    {pairs : Finset (Fin U × Fin U)} (hp : pairs.Nonempty) (Δd : ℝ) :
    siameseChartLoss z pairs Δd = 0 ↔
      ∀ p ∈ pairs, ‖z p.1 - z p.2‖ = samplingDistance Δd p.1 p.2 := by
  rw [siameseChartLoss_def]
  have hcard : (0 : ℝ) < 1 / (pairs.card : ℝ) := by have := hp.card_pos; positivity
  rw [mul_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h p hp_mem ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h p hp_mem)), fun h p hp_mem ↦ ?_⟩
  rw [h p hp_mem, sub_self, sq, mul_zero]

/-- Isometry invariance of the Siamese channel charting loss under any isometry
$f : \mathbb{R}^D \to \mathbb{R}^D$ of the latent chart space. -/
theorem siameseChartLoss_isometry {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hf : Isometry f) :
    siameseChartLoss (f ∘ z) pairs Δd = siameseChartLoss z pairs Δd := by
  rw [siameseChartLoss_def, siameseChartLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Function.comp_apply, ← dist_eq_norm, hf.dist_eq]

/-- Isometry invariance of the Siamese channel charting loss under any bundled isometry
$f$ of the latent chart space $\mathbb{R}^D$. -/
theorem siameseChartLoss_isometry_invariant {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ)
    {F : Type*} [FunLike F (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))]
    [IsometryClass F (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))] (f : F) :
    siameseChartLoss (f ∘ z) pairs Δd = siameseChartLoss z pairs Δd :=
  siameseChartLoss_isometry z pairs Δd (IsometryClass.isometry f)

/-- Margin-based triplet channel charting objective
$\mathcal{C}_t = \frac{1}{|\mathcal{T}_t|} \sum_{(i,j,k) \in \mathcal{T}_t}
\max(0, \|\mathbf{z}_i - \mathbf{z}_j\|_2^2 - \|\mathbf{z}_i - \mathbf{z}_k\|_2^2 + \alpha)$
with anchor $i$, positive neighbor $j$, negative sample $k$, and margin $\alpha$. -/
noncomputable def tripletChartLoss {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ) : ℝ :=
  (1 / (triplets.card : ℝ)) *
    ∑ t ∈ triplets, max 0 (‖z t.1 - z t.2.1‖ ^ 2 - ‖z t.1 - z t.2.2‖ ^ 2 + α)

/-- Definitional unfolding of `tripletChartLoss`. -/
theorem tripletChartLoss_def {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ) :
    tripletChartLoss z triplets α = (1 / (triplets.card : ℝ)) *
      ∑ t ∈ triplets, max 0 (‖z t.1 - z t.2.1‖ ^ 2 - ‖z t.1 - z t.2.2‖ ^ 2 + α) := by rfl

/-- Evaluation of `tripletChartLoss` in simp-normal form. -/
@[simp, grind =]
theorem tripletChartLoss_apply {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ) :
    tripletChartLoss z triplets α = (triplets.card : ℝ)⁻¹ *
      ∑ t ∈ triplets, max 0 (‖z t.1 - z t.2.1‖ ^ 2 - ‖z t.1 - z t.2.2‖ ^ 2 + α) := by
  simp [tripletChartLoss_def]

/-- Nonnegativity of the triplet channel charting loss $\mathcal{C}_t \ge 0$. -/
theorem tripletChartLoss_nonneg {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ) :
    0 ≤ tripletChartLoss z triplets α := by
  rw [tripletChartLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)

/-- Exact zero-loss characterization for the triplet channel charting objective on a nonempty
triplet set: $\mathcal{C}_t = 0$ if and only if every triplet $(i, j, k)$ satisfies the margin
separation inequality $\|\mathbf{z}_i - \mathbf{z}_j\|_2^2 + \alpha \le
\|\mathbf{z}_i - \mathbf{z}_k\|_2^2$. -/
theorem tripletChartLoss_eq_zero_iff {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    {triplets : Finset (Fin U × Fin U × Fin U)} (ht : triplets.Nonempty) (α : ℝ) :
    tripletChartLoss z triplets α = 0 ↔
      ∀ t ∈ triplets, ‖z t.1 - z t.2.1‖ ^ 2 + α ≤ ‖z t.1 - z t.2.2‖ ^ 2 := by
  rw [tripletChartLoss_def]
  have hcard : (0 : ℝ) < 1 / (triplets.card : ℝ) := by have := ht.card_pos; positivity
  rw [mul_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_left 0 _)]
  refine ⟨fun h t ht_mem ↦ ?_, fun h t ht_mem ↦ max_eq_left (by linarith [h t ht_mem])⟩
  linarith [max_eq_left_iff.mp (h t ht_mem)]

/-- Isometry invariance of the triplet channel charting loss under any isometry
$f : \mathbb{R}^D \to \mathbb{R}^D$ of the latent chart space. -/
theorem tripletChartLoss_isometry {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hf : Isometry f) :
    tripletChartLoss (f ∘ z) triplets α = tripletChartLoss z triplets α := by
  rw [tripletChartLoss_def, tripletChartLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Function.comp_apply, ← dist_eq_norm, hf.dist_eq]

/-- Isometry invariance of the triplet channel charting loss under any bundled isometry
$f$ of the latent chart space $\mathbb{R}^D$. -/
theorem tripletChartLoss_isometry_invariant {U D : ℕ} (z : Fin U → EuclideanSpace ℝ (Fin D))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ)
    {F : Type*} [FunLike F (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))]
    [IsometryClass F (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))] (f : F) :
    tripletChartLoss (f ∘ z) triplets α = tripletChartLoss z triplets α :=
  tripletChartLoss_isometry z triplets α (IsometryClass.isometry f)

end ChartObjectives

/-! ### 3. Feedforward Encoder Continuity, Measurability, BN Absorption, and ANN Bridges -/

section ChartEncoder

/-- Continuity of the coordinatewise ReLU map on $\mathbb{R}^d$. -/
theorem continuous_reluVec {d : ℕ} : Continuous (@reluVec d) := by
  have h_eq : (@reluVec d) = fun x ↦ WithLp.toLp 2 fun i ↦ max 0 (x i) :=
    funext fun x ↦ reluVec_def x
  rw [h_eq]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_const.max
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i))

/-- Borel measurability of the coordinatewise ReLU map on $\mathbb{R}^d$. -/
theorem measurable_reluVec {d : ℕ} : Measurable (@reluVec d) :=
  continuous_reluVec.measurable

/-- Continuity of a fully connected dense layer $\mathbf{x} \mapsto \mathbf{W}\mathbf{x} +
\mathbf{b}$. -/
theorem continuous_denseLayer {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : EuclideanSpace ℝ (Fin dOut)) : Continuous (denseLayer W b) := by
  have h_eq : denseLayer W b = fun x ↦ W.toEuclideanLin x + b :=
    funext fun x ↦ denseLayer_def W b x
  rw [h_eq]
  exact W.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const

/-- Borel measurability of a fully connected dense layer $\mathbf{x} \mapsto \mathbf{W}\mathbf{x} +
\mathbf{b}$. -/
theorem measurable_denseLayer {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : EuclideanSpace ℝ (Fin dOut)) : Measurable (denseLayer W b) :=
  (continuous_denseLayer W b).measurable

/-- Continuity of inference-time batch normalization on $\mathbb{R}^d$. -/
theorem continuous_batchNorm {d : ℕ} (L : BatchNormLayer d) : Continuous (batchNorm L) := by
  have h_eq : batchNorm L =
      fun x ↦ WithLp.toLp 2 fun i ↦
        L.gamma i * ((x i - L.mean i) / √(L.var i + L.eps)) + L.beta i :=
    funext fun x ↦ batchNorm_def L x
  rw [h_eq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hx : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i
  exact (continuous_const.mul ((hx.sub continuous_const).div_const _)).add continuous_const

/-- Borel measurability of inference-time batch normalization on $\mathbb{R}^d$. -/
theorem measurable_batchNorm {d : ℕ} (L : BatchNormLayer d) : Measurable (batchNorm L) :=
  (continuous_batchNorm L).measurable

namespace BatchNormLayer

/-- Inference-time batch normalization absorption into a preceding dense layer:
$\mathrm{BN}(\mathbf{W}\mathbf{x} + \mathbf{b}) = \mathbf{W}_{\mathrm{abs}}\mathbf{x} +
\mathbf{b}_{\mathrm{abs}}$. -/
theorem batchNorm_denseLayer_eq_denseLayer {dIn dOut : ℕ} (L : BatchNormLayer dOut)
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : EuclideanSpace ℝ (Fin dOut))
    (x : EuclideanSpace ℝ (Fin dIn)) :
    batchNorm L (denseLayer W b x) = denseLayer (L.absorbWeight W) (L.absorbBias b) x := by
  ext i
  simp only [batchNorm_apply, denseLayer_apply, absorbWeight_apply, absorbBias_apply,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have h_sum : (∑ j : Fin dIn, L.gamma i / √(L.var i + L.eps) * W i j * x.ofLp j) =
      (L.gamma i / √(L.var i + L.eps)) * ∑ j : Fin dIn, W i j * x.ofLp j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_sum]
  ring

end BatchNormLayer

namespace ChartEncoder5Layer

/-- Continuity of the five-layer channel charting encoder forward pass. -/
theorem continuous_eval {inputDim outputDim : ℕ}
    (enc : ChartEncoder5Layer inputDim outputDim) : Continuous enc.eval := by
  have h_eq : enc.eval = denseLayer enc.w5 enc.b5 ∘ reluVec ∘ denseLayer enc.w4 enc.b4 ∘
      reluVec ∘ denseLayer enc.w3 enc.b3 ∘ reluVec ∘ denseLayer enc.w2 enc.b2 ∘ reluVec ∘
      denseLayer enc.w1 enc.b1 := funext fun x ↦ enc.eval_def x
  rw [h_eq]
  exact (continuous_denseLayer _ _).comp <| continuous_reluVec.comp <|
    (continuous_denseLayer _ _).comp <| continuous_reluVec.comp <|
    (continuous_denseLayer _ _).comp <| continuous_reluVec.comp <|
    (continuous_denseLayer _ _).comp <| continuous_reluVec.comp (continuous_denseLayer _ _)

/-- Borel measurability of the five-layer channel charting encoder forward pass. -/
theorem measurable_eval {inputDim outputDim : ℕ}
    (enc : ChartEncoder5Layer inputDim outputDim) : Measurable enc.eval :=
  enc.continuous_eval.measurable

private lemma ofLp_reluVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (reluVec x).ofLp = NeuralNetwork.multidimAct NeuralNetwork.relu x.ofLp := by
  ext i
  change reluVec x i = _
  rw [reluVec_apply, NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def, max_comm]

private lemma ofLp_denseLayer {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : EuclideanSpace ℝ (Fin dOut)) (x : EuclideanSpace ℝ (Fin dIn)) :
    (denseLayer W b x).ofLp =
      (⟨W, b.ofLp⟩ : NeuralNetwork.AffineLayer dIn dOut).eval x.ofLp := by
  ext i
  change denseLayer W b x i = _
  rw [denseLayer_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.toLin'_apply]

private lemma realizeAt_eq_of_eq {Φ Ψ : NeuralNetwork.ANN} (hΦ : Φ = Ψ) (a : ℝ → ℝ)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (hin' : Ψ.inDim = m) (hout' : Ψ.outDim = n) (x : Fin m → ℝ) :
    Φ.realizeAt a hin hout x = Ψ.realizeAt a hin' hout' x := by
  subst hΦ
  rfl

/-- Dimension-transported canonical realization bridge identifying `enc.toANN.realizeAt` under
`NeuralNetwork.relu` with `enc.eval`. -/
theorem toANN_realizeAt {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) :
    enc.toANN.realizeAt NeuralNetwork.relu enc.inDim_toANN enc.outDim_toANN x.ofLp =
      (enc.eval x).ofLp := by
  let c : NeuralNetwork.ANNChain inputDim outputDim :=
    NeuralNetwork.ANNChain.cons ⟨enc.w1, enc.b1.ofLp⟩
      (NeuralNetwork.ANNChain.cons ⟨enc.w2, enc.b2.ofLp⟩
        (NeuralNetwork.ANNChain.cons ⟨enc.w3, enc.b3.ofLp⟩
          (NeuralNetwork.ANNChain.cons ⟨enc.w4, enc.b4.ofLp⟩
            (NeuralNetwork.ANNChain.single ⟨enc.w5, enc.b5.ofLp⟩))))
  have h_ann := realizeAt_eq_of_eq enc.toANN_def NeuralNetwork.relu
    enc.inDim_toANN enc.outDim_toANN
    (rfl : (NeuralNetwork.ANN.mk inputDim outputDim c).inDim = inputDim)
    (rfl : (NeuralNetwork.ANN.mk inputDim outputDim c).outDim = outputDim) x.ofLp
  rw [h_ann, NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk]
  simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    eval_def, ← ofLp_denseLayer, ← ofLp_reluVec]

/-- Canonical `NeuralNetwork.ANN.realize` bridge identifying `enc.toANN.realize` under
`NeuralNetwork.relu` with `enc.eval`. -/
theorem toANN_realize {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) :
    enc.toANN.realize NeuralNetwork.relu (NeuralNetwork.castVec enc.inDim_toANN x.ofLp) =
      NeuralNetwork.castVec enc.outDim_toANN (enc.eval x).ofLp := by
  have h := congrArg (NeuralNetwork.castVec enc.outDim_toANN) (enc.toANN_realizeAt x)
  rw [NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.castVec_castVec,
    NeuralNetwork.castVec_rfl] at h
  exact h

end ChartEncoder5Layer

namespace ChartEncoder5LayerBN

/-- Inference-time batch normalization absorption across all four hidden layers of
`ChartEncoder5LayerBN`: `enc.evalBN x = enc.toChartEncoder5Layer.eval x`. -/
theorem evalBN_eq_toChartEncoder5Layer_eval {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) (x : EuclideanSpace ℝ (Fin inputDim)) :
    enc.evalBN x = enc.toChartEncoder5Layer.eval x := by
  rw [evalBN_def, ChartEncoder5Layer.eval_def]
  simp only [w1_toChartEncoder5Layer, b1_toChartEncoder5Layer, w2_toChartEncoder5Layer,
    b2_toChartEncoder5Layer, w3_toChartEncoder5Layer, b3_toChartEncoder5Layer,
    w4_toChartEncoder5Layer, b4_toChartEncoder5Layer, w5_toChartEncoder5Layer,
    b5_toChartEncoder5Layer, BatchNormLayer.batchNorm_denseLayer_eq_denseLayer]

/-- Continuity of the five-layer channel charting encoder with batch normalization. -/
theorem continuous_evalBN {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) : Continuous enc.evalBN := by
  rw [show enc.evalBN = enc.toChartEncoder5Layer.eval from
    funext enc.evalBN_eq_toChartEncoder5Layer_eval]
  exact enc.toChartEncoder5Layer.continuous_eval

/-- Borel measurability of the five-layer channel charting encoder with batch normalization. -/
theorem measurable_evalBN {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) : Measurable enc.evalBN :=
  enc.continuous_evalBN.measurable

/-- Canonical `NeuralNetwork.ANN.realize` bridge for `ChartEncoder5LayerBN` via inference-time
batch normalization absorption. -/
theorem toChartEncoder5Layer_toANN_realize {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) (x : EuclideanSpace ℝ (Fin inputDim)) :
    enc.toChartEncoder5Layer.toANN.realize NeuralNetwork.relu
        (NeuralNetwork.castVec enc.toChartEncoder5Layer.inDim_toANN x.ofLp) =
      NeuralNetwork.castVec enc.toChartEncoder5Layer.outDim_toANN (enc.evalBN x).ofLp := by
  rw [enc.evalBN_eq_toChartEncoder5Layer_eval, enc.toChartEncoder5Layer.toANN_realize]

/-- Dimension-transported `NeuralNetwork.ANN.realizeAt` bridge for `ChartEncoder5LayerBN` via
inference-time batch normalization absorption. -/
theorem toChartEncoder5Layer_toANN_realizeAt {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) (x : EuclideanSpace ℝ (Fin inputDim)) :
    enc.toChartEncoder5Layer.toANN.realizeAt NeuralNetwork.relu
        enc.toChartEncoder5Layer.inDim_toANN enc.toChartEncoder5Layer.outDim_toANN x.ofLp =
      (enc.evalBN x).ofLp := by
  rw [enc.evalBN_eq_toChartEncoder5Layer_eval, enc.toChartEncoder5Layer.toANN_realizeAt]

end ChartEncoder5LayerBN

/-- Zero Siamese chart loss forces distinct chart embeddings for any sampled pair with distinct
indices when $\Delta_d > 0$. -/
theorem ne_of_siameseChartLoss_eq_zero {U D : ℕ} {z : Fin U → EuclideanSpace ℝ (Fin D)}
    {pairs : Finset (Fin U × Fin U)} (hp : pairs.Nonempty) {Δd : ℝ} (hΔd : 0 < Δd)
    (hloss : siameseChartLoss z pairs Δd = 0) {i j : Fin U} (hij : (i, j) ∈ pairs)
    (hne : i ≠ j) : z i ≠ z j := by
  have hdist := (siameseChartLoss_eq_zero_iff z hp Δd).mp hloss (i, j) hij
  have hij_ne : (i : ℝ) ≠ (j : ℝ) := by
    intro heq
    exact hne (Fin.ext (by exact_mod_cast heq))
  have hpos : 0 < ‖z i - z j‖ := by
    rw [hdist, samplingDistance_def]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hij_ne)) hΔd
  intro heq
  rw [heq, sub_self, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Absorbing inference-time batch normalization in `ChartEncoder5LayerBN` preserves the Siamese
channel charting loss on any feature dataset. -/
theorem siameseChartLoss_evalBN_eq_toChartEncoder5Layer {U inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim)
    (f : Fin U → EuclideanSpace ℝ (Fin inputDim))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ) :
    siameseChartLoss (fun i ↦ enc.evalBN (f i)) pairs Δd =
      siameseChartLoss (fun i ↦ enc.toChartEncoder5Layer.eval (f i)) pairs Δd := by
  have hfun : (fun i ↦ enc.evalBN (f i)) = (fun i ↦ enc.toChartEncoder5Layer.eval (f i)) :=
    funext fun i ↦ enc.evalBN_eq_toChartEncoder5Layer_eval (f i)
  rw [hfun]

/-- Absorbing inference-time batch normalization in `ChartEncoder5LayerBN` preserves the triplet
channel charting loss on any feature dataset. -/
theorem tripletChartLoss_evalBN_eq_toChartEncoder5Layer {U inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim)
    (f : Fin U → EuclideanSpace ℝ (Fin inputDim))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ) :
    tripletChartLoss (fun i ↦ enc.evalBN (f i)) triplets α =
      tripletChartLoss (fun i ↦ enc.toChartEncoder5Layer.eval (f i)) triplets α := by
  have hfun : (fun i ↦ enc.evalBN (f i)) = (fun i ↦ enc.toChartEncoder5Layer.eval (f i)) :=
    funext fun i ↦ enc.evalBN_eq_toChartEncoder5Layer_eval (f i)
  rw [hfun]

/-- Shifting the linear output bias of `ChartEncoder5Layer` by any constant chart vector preserves
the Siamese channel charting loss. -/
theorem siameseChartLoss_add_outputBias {U inputDim outputDim : ℕ}
    (enc : ChartEncoder5Layer inputDim outputDim) (c : EuclideanSpace ℝ (Fin outputDim))
    (f : Fin U → EuclideanSpace ℝ (Fin inputDim))
    (pairs : Finset (Fin U × Fin U)) (Δd : ℝ) :
    let enc' : ChartEncoder5Layer inputDim outputDim :=
      ⟨enc.w1, enc.b1, enc.w2, enc.b2, enc.w3, enc.b3, enc.w4, enc.b4, enc.w5, enc.b5 + c⟩
    siameseChartLoss (fun i ↦ enc'.eval (f i)) pairs Δd =
      siameseChartLoss (fun i ↦ enc.eval (f i)) pairs Δd := by
  have hfun : (fun i ↦ (⟨enc.w1, enc.b1, enc.w2, enc.b2, enc.w3, enc.b3, enc.w4, enc.b4,
      enc.w5, enc.b5 + c⟩ : ChartEncoder5Layer inputDim outputDim).eval (f i)) =
      (fun v ↦ v + c) ∘ (fun i ↦ enc.eval (f i)) := by
    ext i k
    simp [ChartEncoder5Layer.eval_apply]
    ring
  change siameseChartLoss _ pairs Δd = _
  rw [hfun]
  exact siameseChartLoss_isometry _ pairs Δd (isometry_add_right c)

/-- Shifting the linear output bias of `ChartEncoder5Layer` by any constant chart vector preserves
the triplet channel charting loss. -/
theorem tripletChartLoss_add_outputBias {U inputDim outputDim : ℕ}
    (enc : ChartEncoder5Layer inputDim outputDim) (c : EuclideanSpace ℝ (Fin outputDim))
    (f : Fin U → EuclideanSpace ℝ (Fin inputDim))
    (triplets : Finset (Fin U × Fin U × Fin U)) (α : ℝ) :
    let enc' : ChartEncoder5Layer inputDim outputDim :=
      ⟨enc.w1, enc.b1, enc.w2, enc.b2, enc.w3, enc.b3, enc.w4, enc.b4, enc.w5, enc.b5 + c⟩
    tripletChartLoss (fun i ↦ enc'.eval (f i)) triplets α =
      tripletChartLoss (fun i ↦ enc.eval (f i)) triplets α := by
  have hfun : (fun i ↦ (⟨enc.w1, enc.b1, enc.w2, enc.b2, enc.w3, enc.b3, enc.w4, enc.b4,
      enc.w5, enc.b5 + c⟩ : ChartEncoder5Layer inputDim outputDim).eval (f i)) =
      (fun v ↦ v + c) ∘ (fun i ↦ enc.eval (f i)) := by
    ext i k
    simp [ChartEncoder5Layer.eval_apply]
    ring
  change tripletChartLoss _ triplets α = _
  rw [hfun]
  exact tripletChartLoss_isometry _ triplets α (isometry_add_right c)

/-- Inhabitance witness for `ChartEncoder5Layer` across arbitrary input and output dimensions. -/
theorem nonempty_chartEncoder5Layer (inputDim outputDim : ℕ) :
    Nonempty (ChartEncoder5Layer inputDim outputDim) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Inhabitance witness for `ChartEncoder5LayerBN` across arbitrary input and output dimensions. -/
theorem nonempty_chartEncoder5LayerBN (inputDim outputDim : ℕ) :
    Nonempty (ChartEncoder5LayerBN inputDim outputDim) :=
  ⟨⟨0, 0, ⟨0, 0, 0, 0, 1⟩, 0, 0, ⟨0, 0, 0, 0, 1⟩, 0, 0, ⟨0, 0, 0, 0, 1⟩,
    0, 0, ⟨0, 0, 0, 0, 1⟩, 0, 0⟩⟩

private lemma pos_reluVec_bnUnit_dense {m n : ℕ} (hm : 0 < m)
    {y : EuclideanSpace ℝ (Fin m)} (hy : ∀ j, 0 < y j) (i : Fin n) :
    0 < reluVec (batchNorm ⟨WithLp.toLp 2 fun _ ↦ 1, 0, 0, 0, 1⟩
      (denseLayer (Matrix.of fun _ _ ↦ 1) 0 y)) i := by
  have hpos_dense : 0 < denseLayer (Matrix.of fun _ _ ↦ 1) 0 y i := by
    simp only [denseLayer_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, PiLp.zero_apply, add_zero, one_mul]
    exact Finset.sum_pos (fun j _ ↦ hy j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  simp only [reluVec_apply, batchNorm_apply, zero_add, Real.sqrt_one, PiLp.zero_apply,
    sub_zero, div_one, one_mul, add_zero]
  exact lt_max_of_lt_right hpos_dense

private lemma zero_reluVec_bnUnit_dense {m n : ℕ} :
    reluVec (batchNorm ⟨WithLp.toLp 2 fun _ ↦ 1, 0, 0, 0, 1⟩
      (denseLayer (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 (0 : EuclideanSpace ℝ (Fin m)))) =
      (0 : EuclideanSpace ℝ (Fin n)) := by
  ext i
  simp [reluVec_apply, batchNorm_apply, denseLayer_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

/-- Non-vacuity witness: for any positive dimensions `0 < inputDim` and `0 < outputDim`, there
exists an explicit non-constant `ChartEncoder5LayerBN` satisfying `HasValidVar` whose absorbed
`NeuralNetwork.ANN` has strictly positive layer dimensions `HasPosDims`. -/
theorem exists_chartEncoder5LayerBN_hasValidVar {inputDim outputDim : ℕ}
    (hin : 0 < inputDim) (hout : 0 < outputDim) :
    ∃ enc : ChartEncoder5LayerBN inputDim outputDim,
      enc.HasValidVar ∧ enc.toChartEncoder5Layer.toANN.HasPosDims ∧
        enc.evalBN (WithLp.toLp 2 fun _ ↦ 1) ≠ enc.evalBN 0 := by
  let bn (d : ℕ) : BatchNormLayer d := ⟨WithLp.toLp 2 fun _ ↦ 1, 0, 0, 0, 1⟩
  let ones (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  let step {m n : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
    reluVec (batchNorm (bn n) (denseLayer (ones n m) 0 v))
  let enc : ChartEncoder5LayerBN inputDim outputDim :=
    ⟨ones 256 inputDim, 0, bn 256, ones 128 256, 0, bn 128,
      ones 64 128, 0, bn 64, ones 32 64, 0, bn 32, ones outputDim 32, 0⟩
  refine ⟨enc, by simp [enc, bn], enc.toChartEncoder5Layer.hasPosDims_toANN hin hout, ?_⟩
  intro heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin outputDim) ↦ v ⟨0, hout⟩) heq
  have h0 : enc.evalBN 0 ⟨0, hout⟩ = 0 := by
    rw [ChartEncoder5LayerBN.evalBN_def]
    simp only [enc, bn, ones, zero_reluVec_bnUnit_dense]
    simp [denseLayer_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  let h1 := step (m := inputDim) (n := 256) (WithLp.toLp 2 fun _ ↦ 1)
  let h2 := step (n := 128) h1
  let h3 := step (n := 64) h2
  let h4 := step (n := 32) h3
  have h1_pos : ∀ i, 0 < h1 i := pos_reluVec_bnUnit_dense hin (fun _ ↦ one_pos)
  have h2_pos : ∀ i, 0 < h2 i := pos_reluVec_bnUnit_dense (by decide) h1_pos
  have h3_pos : ∀ i, 0 < h3 i := pos_reluVec_bnUnit_dense (by decide) h2_pos
  have h4_pos : ∀ i, 0 < h4 i := pos_reluVec_bnUnit_dense (by decide) h3_pos
  have h_pos : 0 < enc.evalBN (WithLp.toLp 2 fun _ ↦ 1) ⟨0, hout⟩ := by
    rw [ChartEncoder5LayerBN.evalBN_def]
    change 0 < denseLayer (ones outputDim 32) 0 h4 ⟨0, hout⟩
    simp only [denseLayer_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      ones, Matrix.of_apply, PiLp.zero_apply, add_zero, one_mul]
    exact Finset.sum_pos (fun j _ ↦ h4_pos j) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  linarith

end ChartEncoder

end Papers.arxiv_2606_03571
