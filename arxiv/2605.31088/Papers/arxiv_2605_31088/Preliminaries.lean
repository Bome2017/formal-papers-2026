module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.Coupling.PseudoMinorization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Preliminaries for Couplings of Kinetic Langevin Diffusions

Foundational phase and noise spaces, probability-scale total variation distance, Gaussian
total variation identities, and non-coincidental coalescence for `arXiv:2605.31088` (*On
couplings for kinetic Langevin diffusions* by Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven).

## Main declarations

* `PhaseSpace`, `mkPhase`, `posPart`, `velPart`, `blockMatrix`, `NoiseSpace`, `noiseStep`,
  `noiseStepCLM`: $2d$-dimensional Euclidean phase space, block matrices, and $2dn$-dimensional
  noise trajectory space.
* `dTV`, `dTV_eq_iInf_coupling`, `dTV_le_measureReal_compl_diagonal`,
  `dTV_le_measureReal_ne_of_hasLaw`, `dTV_eq_one_sub_integral_min_density`, `dTV_prod_right`,
  `dTV_prod_left`: probability-scale total variation distance and its duality/invariance laws.
* `stdNormalCDF`, `stdNormalPDF`, `dTV_gaussianReal_same_var`, `dTV_multivariateGaussian_eq`,
  `dTV_multivariateGaussian_le_of_posDef`: Gaussian CDF/PDF bounds and total variation formulas.
* `no_coincidental_coalescence`: zero coincidence probability for independent variables.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2605_31088

/-! ### 1. Phase Space, Block Matrices, and Noise Trajectory Space -/

section PhaseAndNoiseSpace

/-- Canonical $2d$-dimensional Euclidean phase space $\mathbb{R}^d \times \mathbb{R}^d$
equipped with the standard $\ell^2$ inner product and norm. -/
abbrev PhaseSpace (d : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin d)

/-- Assemble a phase-space vector $(x, v) \in \mathbb{R}^{2d}$ from position $x$ and velocity
$v$. -/
@[expose] def mkPhase {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) : PhaseSpace d :=
  WithLp.toLp 2 (Sum.elim x v)

/-- Extract the position component $x \in \mathbb{R}^d$ of a phase-space vector $(x, v)$. -/
@[expose] def posPart {d : ℕ} (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ z (Sum.inl i))

/-- Extract the velocity component $v \in \mathbb{R}^d$ of a phase-space vector $(x, v)$. -/
@[expose] def velPart {d : ℕ} (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ z (Sum.inr i))

@[simp] theorem mkPhase_inl {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    mkPhase x v (Sum.inl i) = x i := rfl
@[simp] theorem mkPhase_inr {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    mkPhase x v (Sum.inr i) = v i := rfl
@[simp] theorem posPart_apply {d : ℕ} (z : PhaseSpace d) (i : Fin d) :
    posPart z i = z (Sum.inl i) := rfl
@[simp] theorem velPart_apply {d : ℕ} (z : PhaseSpace d) (i : Fin d) :
    velPart z i = z (Sum.inr i) := rfl
@[simp] theorem posPart_mkPhase {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    posPart (mkPhase x v) = x := by ext i; rfl
@[simp] theorem velPart_mkPhase {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    velPart (mkPhase x v) = v := by ext i; rfl
@[simp] theorem mkPhase_posPart_velPart {d : ℕ} (z : PhaseSpace d) :
    mkPhase (posPart z) (velPart z) = z := by ext s; rcases s with i | i <;> rfl

/-- Extensionality for phase-space vectors in terms of their position and velocity parts. -/
theorem phaseSpace_ext {d : ℕ} {z₁ z₂ : PhaseSpace d}
    (hx : posPart z₁ = posPart z₂) (hv : velPart z₁ = velPart z₂) : z₁ = z₂ := by
  rw [← mkPhase_posPart_velPart z₁, ← mkPhase_posPart_velPart z₂, hx, hv]

@[simp] theorem mkPhase_zero {d : ℕ} : mkPhase (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  ext s; rcases s with i | i <;> rfl
@[simp] theorem posPart_zero {d : ℕ} : posPart (0 : PhaseSpace d) = 0 := by ext i; rfl
@[simp] theorem velPart_zero {d : ℕ} : velPart (0 : PhaseSpace d) = 0 := by ext i; rfl
@[simp] theorem mkPhase_add {d : ℕ} (x₁ v₁ x₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    mkPhase x₁ v₁ + mkPhase x₂ v₂ = mkPhase (x₁ + x₂) (v₁ + v₂) := by
  ext s; rcases s with i | i <;> rfl
@[simp] theorem posPart_add {d : ℕ} (z₁ z₂ : PhaseSpace d) :
    posPart (z₁ + z₂) = posPart z₁ + posPart z₂ := by ext i; rfl
@[simp] theorem velPart_add {d : ℕ} (z₁ z₂ : PhaseSpace d) :
    velPart (z₁ + z₂) = velPart z₁ + velPart z₂ := by ext i; rfl
@[simp] theorem mkPhase_sub {d : ℕ} (x₁ v₁ x₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    mkPhase x₁ v₁ - mkPhase x₂ v₂ = mkPhase (x₁ - x₂) (v₁ - v₂) := by
  ext s; rcases s with i | i <;> rfl
@[simp] theorem posPart_sub {d : ℕ} (z₁ z₂ : PhaseSpace d) :
    posPart (z₁ - z₂) = posPart z₁ - posPart z₂ := by ext i; rfl
@[simp] theorem velPart_sub {d : ℕ} (z₁ z₂ : PhaseSpace d) :
    velPart (z₁ - z₂) = velPart z₁ - velPart z₂ := by ext i; rfl
@[simp] theorem mkPhase_neg {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    -mkPhase x v = mkPhase (-x) (-v) := by ext s; rcases s with i | i <;> rfl
@[simp] theorem posPart_neg {d : ℕ} (z : PhaseSpace d) :
    posPart (-z) = -posPart z := by ext i; rfl
@[simp] theorem velPart_neg {d : ℕ} (z : PhaseSpace d) :
    velPart (-z) = -velPart z := by ext i; rfl
@[simp] theorem mkPhase_smul {d : ℕ} (c : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    c • mkPhase x v = mkPhase (c • x) (c • v) := by ext s; rcases s with i | i <;> rfl
@[simp] theorem posPart_smul {d : ℕ} (c : ℝ) (z : PhaseSpace d) :
    posPart (c • z) = c • posPart z := by ext i; rfl
@[simp] theorem velPart_smul {d : ℕ} (c : ℝ) (z : PhaseSpace d) :
    velPart (c • z) = c • velPart z := by ext i; rfl

/-- Inner product of two phase-space vectors splits into position and velocity inner products. -/
theorem inner_mkPhase {d : ℕ} (x₁ v₁ x₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪mkPhase x₁ v₁, mkPhase x₂ v₂⟫ = ⟪x₁, x₂⟫ + ⟪v₁, v₂⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, mkPhase_inl, mkPhase_inr]

/-- Inner product of two phase-space vectors in terms of `posPart` and `velPart`. -/
theorem inner_phaseSpace {d : ℕ} (z₁ z₂ : PhaseSpace d) :
    ⟪z₁, z₂⟫ = ⟪posPart z₁, posPart z₂⟫ + ⟪velPart z₁, velPart z₂⟫ := by
  conv_lhs => rw [← mkPhase_posPart_velPart z₁, ← mkPhase_posPart_velPart z₂]
  exact inner_mkPhase (posPart z₁) (velPart z₁) (posPart z₂) (velPart z₂)

/-- Squared Euclidean norm of `mkPhase x v` equals `‖x‖ ^ 2 + ‖v‖ ^ 2`. -/
theorem norm_sq_mkPhase {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ‖mkPhase x v‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPhase, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Squared Euclidean norm of a phase-space vector splits into position and velocity parts. -/
theorem norm_sq_phaseSpace {d : ℕ} (z : PhaseSpace d) :
    ‖z‖ ^ 2 = ‖posPart z‖ ^ 2 + ‖velPart z‖ ^ 2 := by
  conv_lhs => rw [← mkPhase_posPart_velPart z]
  exact norm_sq_mkPhase (posPart z) (velPart z)

/-- The position norm is bounded by the full phase-space norm. -/
theorem norm_posPart_le {d : ℕ} (z : PhaseSpace d) : ‖posPart z‖ ≤ ‖z‖ :=
  abs_le_of_sq_le_sq' (by rw [norm_sq_phaseSpace]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg z) |>.2

/-- The velocity norm is bounded by the full phase-space norm. -/
theorem norm_velPart_le {d : ℕ} (z : PhaseSpace d) : ‖velPart z‖ ≤ ‖z‖ :=
  abs_le_of_sq_le_sq' (by rw [norm_sq_phaseSpace]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg z) |>.2

private abbrev posPartCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap ⟨⟨posPart, posPart_add⟩, posPart_smul⟩

private abbrev velPartCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap ⟨⟨velPart, velPart_add⟩, velPart_smul⟩

private abbrev mkPhaseCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] PhaseSpace d :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun p ↦ mkPhase p.1 p.2, fun p q ↦ (mkPhase_add p.1 p.2 q.1 q.2).symm⟩,
      fun c p ↦ (mkPhase_smul c p.1 p.2).symm⟩

@[fun_prop] theorem continuous_posPart {d : ℕ} :
    Continuous (@posPart d) := (posPartCLM d).continuous
@[fun_prop] theorem measurable_posPart {d : ℕ} :
    Measurable (@posPart d) := continuous_posPart.measurable
@[fun_prop] theorem continuous_velPart {d : ℕ} :
    Continuous (@velPart d) := (velPartCLM d).continuous
@[fun_prop] theorem measurable_velPart {d : ℕ} :
    Measurable (@velPart d) := continuous_velPart.measurable
@[fun_prop] theorem continuous_mkPhase {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ mkPhase p.1 p.2) :=
  (mkPhaseCLM d).continuous
@[fun_prop] theorem measurable_mkPhase {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ mkPhase p.1 p.2) :=
  continuous_mkPhase.measurable
@[fun_prop] theorem Continuous.mkPhase {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ mkPhase (f a) (g a)) := continuous_mkPhase.comp (hf.prodMk hg)
@[fun_prop] theorem Measurable.mkPhase {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ mkPhase (f a) (g a)) := measurable_mkPhase.comp (hf.prodMk hg)

/-- Construct a $2d \times 2d$ block matrix from four $d \times d$ blocks. -/
@[expose] def blockMatrix {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks A B C D

@[simp] theorem blockMatrix_apply_inl_inl {d : ℕ}
    (A B C D : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    blockMatrix A B C D (Sum.inl i) (Sum.inl j) = A i j := rfl
@[simp] theorem blockMatrix_apply_inl_inr {d : ℕ}
    (A B C D : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    blockMatrix A B C D (Sum.inl i) (Sum.inr j) = B i j := rfl
@[simp] theorem blockMatrix_apply_inr_inl {d : ℕ}
    (A B C D : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    blockMatrix A B C D (Sum.inr i) (Sum.inl j) = C i j := rfl
@[simp] theorem blockMatrix_apply_inr_inr {d : ℕ}
    (A B C D : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    blockMatrix A B C D (Sum.inr i) (Sum.inr j) = D i j := rfl

/-- Action of a block matrix on `mkPhase x v` via `Matrix.toEuclideanLin`. -/
theorem blockMatrix_toEuclideanLin_mkPhase {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    (blockMatrix A B C D).toEuclideanLin (mkPhase x v) =
      mkPhase (A.toEuclideanLin x + B.toEuclideanLin v)
        (C.toEuclideanLin x + D.toEuclideanLin v) := by
  ext s; rcases s with i | i <;>
    simp [blockMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp] theorem blockMatrix_mul {d : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin d) (Fin d) ℝ) :
    blockMatrix A₁ B₁ C₁ D₁ * blockMatrix A₂ B₂ C₂ D₂ =
      blockMatrix (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) :=
  Matrix.fromBlocks_multiply A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂

@[simp] theorem blockMatrix_transpose {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    (blockMatrix A B C D).transpose = blockMatrix A.transpose C.transpose B.transpose D.transpose :=
  Matrix.fromBlocks_transpose A B C D

@[simp] theorem blockMatrix_one {d : ℕ} :
    blockMatrix (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 = 1 := Matrix.fromBlocks_one

private lemma blockMatrix_scalar_isHermitian {d : ℕ} (a b c : ℝ) :
    (blockMatrix (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (b • 1) (b • 1) (c • 1)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, blockMatrix_transpose]
  simp only [Matrix.transpose_smul, Matrix.transpose_one]

private lemma blockMatrix_scalar_quadForm {d : ℕ} (a b c : ℝ) (z : Fin d ⊕ Fin d → ℝ) :
    star z ⬝ᵥ
        (blockMatrix (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (b • 1) (b • 1) (c • 1)).mulVec z =
      a * ∑ i : Fin d, z (Sum.inl i) ^ 2 +
        2 * b * ∑ i : Fin d, z (Sum.inl i) * z (Sum.inr i) +
        c * ∑ i : Fin d, z (Sum.inr i) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    blockMatrix_apply_inl_inl, blockMatrix_apply_inl_inr, blockMatrix_apply_inr_inl,
    blockMatrix_apply_inr_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma blockMatrix_scalar_mul_quadForm {d : ℕ} (a b c : ℝ) (z : Fin d ⊕ Fin d → ℝ) :
    a * (star z ⬝ᵥ
        (blockMatrix (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (b • 1) (b • 1) (c • 1)).mulVec z) =
      ∑ i : Fin d, (a * z (Sum.inl i) + b * z (Sum.inr i)) ^ 2 +
        (a * c - b ^ 2) * ∑ i : Fin d, z (Sum.inr i) ^ 2 := by
  rw [blockMatrix_scalar_quadForm, mul_add, mul_add]; simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A symmetric $2 \times 2$ scalar block matrix $\begin{pmatrix} a I_d & b I_d \\ b I_d & c I_d
\end{pmatrix}$ is positive semidefinite whenever $a \ge 0$, $c \ge 0$, and $b^2 \le a c$. -/
theorem blockMatrix_posSemidef_of_scalar {d : ℕ} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : b ^ 2 ≤ a * c) :
    (blockMatrix (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (b • 1) (b • 1) (c • 1)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (blockMatrix_scalar_isHermitian a b c)
    fun z ↦ ?_
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb; rw [blockMatrix_scalar_quadForm]; simp only [zero_mul, mul_zero, zero_add]
    exact mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · refine nonneg_of_mul_nonneg_right ?_ ha_pos
    rw [blockMatrix_scalar_mul_quadForm]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hdet) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

/-- A symmetric $2 \times 2$ scalar block matrix $\begin{pmatrix} a I_d & b I_d \\ b I_d & c I_d
\end{pmatrix}$ is positive definite whenever $a > 0$ and $b^2 < a c$. -/
theorem blockMatrix_posDef_of_scalar {d : ℕ} {a b c : ℝ}
    (ha : 0 < a) (hdet : b ^ 2 < a * c) :
    (blockMatrix (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (b • 1) (b • 1) (c • 1)).PosDef := by
  have hpsd := blockMatrix_posSemidef_of_scalar (d := d) ha.le (by nlinarith [sq_nonneg b]) hdet.le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (blockMatrix_scalar_isHermitian a b c)
    fun z hz ↦ lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg z) fun hzero ↦ hz <| by
      have hid := blockMatrix_scalar_mul_quadForm (d := d) a b c z
      rw [← hzero, mul_zero] at hid
      have hs1 : 0 ≤ ∑ i : Fin d, (a * z (Sum.inl i) + b * z (Sum.inr i)) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hs2 : 0 ≤ (a * c - b ^ 2) * ∑ i : Fin d, z (Sum.inr i) ^ 2 :=
        mul_nonneg (sub_pos.mpr hdet).le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hterm2 : (a * c - b ^ 2) * ∑ i : Fin d, z (Sum.inr i) ^ 2 = 0 := by linarith
      have hv : ∀ j : Fin d, z (Sum.inr j) = 0 := fun j ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp
          ((mul_eq_zero.mp hterm2).resolve_left (sub_pos.mpr hdet).ne') j (Finset.mem_univ j)
      ext s; rcases s with i | i
      · have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp
          (by linarith : ∑ i : Fin d, (a * z (Sum.inl i) + b * z (Sum.inr i)) ^ 2 = 0)
          i (Finset.mem_univ i)
        rw [hv i, mul_zero, add_zero] at hsq
        exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left ha.ne'
      · exact hv i

/-- Canonical $2dn$-dimensional Euclidean noise trajectory space $(\mathbb{R}^{2d})^n$. -/
abbrev NoiseSpace (d n : ℕ) := EuclideanSpace ℝ (Fin n × (Fin d ⊕ Fin d))

/-- Extract the $k$-th $2d$-dimensional phase-space noise increment from `ξ : NoiseSpace d n`. -/
@[expose] def noiseStep {d n : ℕ} (ξ : NoiseSpace d n) (k : Fin n) : PhaseSpace d :=
  WithLp.toLp 2 (fun j ↦ ξ (k, j))

/-- Assemble a noise trajectory `NoiseSpace d n` from step increments `Fin n → PhaseSpace d`. -/
@[expose] def ofNoiseSteps {d n : ℕ} (f : Fin n → PhaseSpace d) : NoiseSpace d n :=
  WithLp.toLp 2 (fun p ↦ f p.1 p.2)

@[simp] theorem noiseStep_apply {d n : ℕ} (ξ : NoiseSpace d n) (k : Fin n) (j : Fin d ⊕ Fin d) :
    noiseStep ξ k j = ξ (k, j) := rfl
@[simp] theorem ofNoiseSteps_apply {d n : ℕ}
    (f : Fin n → PhaseSpace d) (p : Fin n × (Fin d ⊕ Fin d)) :
    ofNoiseSteps f p = f p.1 p.2 := rfl
@[simp] theorem noiseStep_ofNoiseSteps {d n : ℕ} (f : Fin n → PhaseSpace d) (k : Fin n) :
    noiseStep (ofNoiseSteps f) k = f k := by ext j; rfl
@[simp] theorem ofNoiseSteps_noiseStep {d n : ℕ} (ξ : NoiseSpace d n) :
    ofNoiseSteps (noiseStep ξ) = ξ := by ext ⟨k, j⟩; rfl

/-- Extensionality for noise trajectories in terms of their step increments. -/
theorem noiseSpace_ext {d n : ℕ} {ξ₁ ξ₂ : NoiseSpace d n}
    (h : ∀ k, noiseStep ξ₁ k = noiseStep ξ₂ k) : ξ₁ = ξ₂ := by
  rw [← ofNoiseSteps_noiseStep ξ₁, ← ofNoiseSteps_noiseStep ξ₂]; congr 1; funext k; exact h k

@[simp] theorem noiseStep_zero {d n : ℕ} (k : Fin n) :
    noiseStep (0 : NoiseSpace d n) k = 0 := by ext j; rfl
@[simp] theorem noiseStep_add {d n : ℕ} (ξ₁ ξ₂ : NoiseSpace d n) (k : Fin n) :
    noiseStep (ξ₁ + ξ₂) k = noiseStep ξ₁ k + noiseStep ξ₂ k := by ext j; rfl
@[simp] theorem noiseStep_sub {d n : ℕ} (ξ₁ ξ₂ : NoiseSpace d n) (k : Fin n) :
    noiseStep (ξ₁ - ξ₂) k = noiseStep ξ₁ k - noiseStep ξ₂ k := by ext j; rfl
@[simp] theorem noiseStep_neg {d n : ℕ} (ξ : NoiseSpace d n) (k : Fin n) :
    noiseStep (-ξ) k = -noiseStep ξ k := by ext j; rfl
@[simp] theorem noiseStep_smul {d n : ℕ} (c : ℝ) (ξ : NoiseSpace d n) (k : Fin n) :
    noiseStep (c • ξ) k = c • noiseStep ξ k := by ext j; rfl

/-- Inner product on `NoiseSpace d n` decomposes as a sum over time steps `k : Fin n`. -/
theorem inner_noiseSpace {d n : ℕ} (ξ₁ ξ₂ : NoiseSpace d n) :
    ⟪ξ₁, ξ₂⟫ = ∑ k : Fin n, ⟪noiseStep ξ₁ k, noiseStep ξ₂ k⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, noiseStep_apply]

/-- Squared Euclidean norm on `NoiseSpace d n` equals the sum of squared step norms. -/
theorem norm_sq_noiseSpace {d n : ℕ} (ξ : NoiseSpace d n) :
    ‖ξ‖ ^ 2 = ∑ k : Fin n, ‖noiseStep ξ k‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_noiseSpace]

/-- The norm of each step increment is bounded by the full noise trajectory norm. -/
theorem norm_noiseStep_le {d n : ℕ} (ξ : NoiseSpace d n) (k : Fin n) :
    ‖noiseStep ξ k‖ ≤ ‖ξ‖ :=
  abs_le_of_sq_le_sq' (by
    rw [norm_sq_noiseSpace]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖noiseStep ξ j‖) (Finset.mem_univ k))
    (norm_nonneg ξ) |>.2

/-- Continuous linear projection onto the $k$-th step increment of `NoiseSpace d n`. -/
@[expose] def noiseStepCLM (d n : ℕ) (k : Fin n) : NoiseSpace d n →L[ℝ] PhaseSpace d :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun ξ ↦ noiseStep ξ k, fun ξ₁ ξ₂ ↦ noiseStep_add ξ₁ ξ₂ k⟩,
      fun c ξ ↦ noiseStep_smul c ξ k⟩

@[simp] theorem noiseStepCLM_apply {d n : ℕ} (k : Fin n) (ξ : NoiseSpace d n) :
    noiseStepCLM d n k ξ = noiseStep ξ k := rfl
@[fun_prop] theorem continuous_noiseStep {d n : ℕ} (k : Fin n) :
    Continuous (fun ξ : NoiseSpace d n ↦ noiseStep ξ k) := (noiseStepCLM d n k).continuous
@[fun_prop] theorem measurable_noiseStep {d n : ℕ} (k : Fin n) :
    Measurable (fun ξ : NoiseSpace d n ↦ noiseStep ξ k) := (continuous_noiseStep k).measurable

end PhaseAndNoiseSpace

/-! ### 2. Probability-Scale Total Variation Distance -/

section TotalVariation

/-- Probability-scale total variation distance
$d_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2} \|\mu - \nu\|_{\mathrm{TV}} \in [0, 1]$. -/
@[expose] def dTV {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  MeasureTheory.tvDist μ ν / 2

theorem dTV_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    dTV μ ν = MeasureTheory.tvDist μ ν / 2 := rfl
@[simp] theorem dTV_nonneg {X : Type*} [MeasurableSpace X] {μ ν : Measure X} :
    0 ≤ dTV μ ν := div_nonneg tvDist_nonneg zero_le_two
theorem dTV_symm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    dTV μ ν = dTV ν μ := by rw [dTV_def, dTV_def, tvDist_comm]
@[simp] theorem dTV_self {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    dTV μ μ = 0 := by simp [dTV_def]

/-- Probability-scale total variation between probability measures is at most `1`. -/
theorem dTV_le_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : dTV μ ν ≤ 1 := by
  have h := tvDist_le_add (μ := μ) (ν := ν); simp only [probReal_univ] at h; rw [dTV_def]; linarith

/-- Eventwise-bound characterization of `dTV` for probability measures. -/
theorem dTV_le_iff {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c) :
    dTV μ ν ≤ c ↔ ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ c :=
  ProbabilityTheory.tvDist_div_two_le_iff (by simp) hc

/-- Supremum-over-events characterization of `dTV` for probability measures. -/
theorem dTV_eq_iSup_abs {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dTV μ ν = ⨆ (A : Set X) (_ : MeasurableSet A), |μ.real A - ν.real A| :=
  ProbabilityTheory.tvDist_div_two_eq_iSup_abs (by simp)

/-- Coupling disagreement upper bound on `dTV` for random variables with given laws. -/
theorem dTV_le_measureReal_ne_of_hasLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableEq E] {P : Measure Ω} [IsFiniteMeasure P] {ξ η : Ω → E} {μ ν : Measure E}
    (hξ : HasLaw ξ μ P) (hη : HasLaw η ν P) : dTV μ ν ≤ P.real {ω | ξ ω ≠ η ω} :=
  ProbabilityTheory.tvDist_div_two_le_measureReal_ne_of_hasLaw hξ hη

/-- Coupling disagreement upper bound on `dTV` for a transport plan `γ`. -/
theorem dTV_le_measureReal_compl_diagonal {X : Type*} [MeasurableSpace X]
    {γ : Measure (X × X)} {μ ν : Measure X} [IsFiniteMeasure μ] (hγ : IsCoupling γ μ ν) :
    dTV μ ν ≤ γ.real (Set.diagonal X)ᶜ :=
  ProbabilityTheory.tvDist_div_two_le_measureReal_compl_diagonal hγ

/-- Exact infimum-over-couplings duality for `dTV`. -/
theorem dTV_eq_iInf_coupling {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ ν : ProbabilityMeasure X) :
    dTV (μ : Measure X) (ν : Measure X) =
      ⨅ γ : Coupling μ ν, (γ.1 : Measure (X × X)).real (Set.diagonal X)ᶜ := by
  rw [dTV_def, ProbabilityTheory.tvDist_eq_two_mul_iInf_coupling]; ring

/-- Existence of a maximal coupling attaining `dTV μ ν = γ.real (Set.diagonal X)ᶜ`. -/
theorem exists_isCoupling_dTV_eq {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (X × X), IsCoupling γ μ ν ∧ dTV μ ν = γ.real (Set.diagonal X)ᶜ := by
  refine ⟨ProbabilityTheory.dobrushinCoupling μ ν,
    ProbabilityTheory.isCoupling_dobrushinCoupling (by simp), ?_⟩
  rw [dTV_def, ← ProbabilityTheory.two_mul_dobrushinCoupling_real_compl_diagonal (by simp)]; ring

/-- Data-processing inequality: measurable pushforwards contract `dTV`. -/
theorem dTV_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Y} (hf : Measurable f) :
    dTV (μ.map f) (ν.map f) ≤ dTV μ ν := by
  have hμf : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hνf : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [dTV_le_iff (μ.map f) (ν.map f) dTV_nonneg]
  intro A hA; simp only [measureReal_def, Measure.map_apply hf hA, dTV_def]
  exact abs_measureReal_sub_le_tvDist_div_two (by simp) (hf hA)

/-- Measurable equivalences preserve `dTV`. -/
theorem dTV_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : X ≃ᵐ Y) :
    dTV (μ.map e) (ν.map e) = dTV μ ν := by
  have hμe : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hνe : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine le_antisymm (dTV_map_le μ ν e.measurable) ?_
  have h := dTV_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- Scheffé's density-overlap identity: for two probability densities $f, g$ with respect to a
reference measure $\rho$, $d_{\mathrm{TV}}(f\rho, g\rho) = 1 - \int \min(f, g)\,d\rho$. -/
theorem dTV_eq_one_sub_integral_min_density {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfi : Integrable f ρ) (hgi : Integrable g ρ)
    (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) :
    dTV (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      1 - ∫ x, min (f x) (g x) ∂ρ := by
  set μ : Measure X := ρ.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν : Measure X := ρ.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0), hf1, ENNReal.ofReal_one]⟩
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0), hg1, ENNReal.ofReal_one]⟩
  have hreal : ∀ {m : Measure X} {φ : X → ℝ}, Integrable φ ρ → (∀ x, 0 ≤ φ x) →
      m = ρ.withDensity (fun x ↦ ENNReal.ofReal (φ x)) →
      ∀ {A : Set X}, MeasurableSet A → m.real A = ∫ x in A, φ x ∂ρ := by
    intro m φ hφi hφ0 hm A hA
    rw [measureReal_def, hm, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hφi.integrableOn (ae_of_all _ hφ0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ hφ0 x)]
  have hmin_int : Integrable (fun x ↦ min (f x) (g x)) ρ :=
    hfi.mono' (hf.min hg).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (hf0 x) (hg0 x))]; exact min_le_left _ _)
  have hnonneg : 0 ≤ 1 - ∫ x, min (f x) (g x) ∂ρ := by
    linarith [integral_mono hmin_int hfi fun x ↦ min_le_left _ _]
  have h_one_side : ∀ {f₁ f₂ : X → ℝ} (hf₁ : Integrable f₁ ρ) (hf₂ : Integrable f₂ ρ)
      (hmin₁₂ : Integrable (fun x ↦ min (f₁ x) (f₂ x)) ρ) (hf₁_one : ∫ x, f₁ x ∂ρ = 1)
      {A : Set X}, MeasurableSet A →
      (∫ x in A, f₁ x ∂ρ) - (∫ x in A, f₂ x ∂ρ) ≤ 1 - ∫ x, min (f₁ x) (f₂ x) ∂ρ := by
    intro f₁ f₂ hf₁ hf₂ hmin₁₂ hf₁_one A _
    rw [← integral_sub hf₁.integrableOn hf₂.integrableOn]
    refine le_trans (integral_mono (hf₁.integrableOn.sub hf₂.integrableOn)
      (hf₁.integrableOn.sub hmin₁₂.integrableOn) fun x ↦ sub_le_sub_left (min_le_right _ _) _) ?_
    exact (setIntegral_le_integral (s := A) (hf₁.sub hmin₁₂)
      (ae_of_all _ fun x ↦ sub_nonneg.mpr (min_le_left _ _))).trans_eq (by
        simpa [Pi.sub_apply, hf₁_one] using integral_sub hf₁ hmin₁₂)
  apply le_antisymm
  · rw [dTV_le_iff μ ν hnonneg]; intro A hA
    rw [hreal (m := μ) hfi hf0 rfl hA, hreal (m := ν) hgi hg0 rfl hA, abs_sub_le_iff]
    refine ⟨h_one_side hfi hgi hmin_int hf1 hA, ?_⟩
    have hmin_comm : (fun x ↦ min (g x) (f x)) = fun x ↦ min (f x) (g x) :=
      funext fun x ↦ min_comm _ _
    simpa [hmin_comm] using h_one_side hgi hfi (hmin_comm ▸ hmin_int) hg1 hA
  · let A : Set X := {x | g x ≤ f x}
    have hA : MeasurableSet A := measurableSet_le hg hf
    have hval : 1 - ∫ x, min (f x) (g x) ∂ρ = μ.real A - ν.real A := by
      have h1 : (∫ x in A, (f x - min (f x) (g x)) ∂ρ) = ∫ x in A, (f x - g x) ∂ρ :=
        setIntegral_congr_fun hA fun x (hx : g x ≤ f x) ↦ by simp [min_eq_right hx]
      have h2 : (∫ x in Aᶜ, (f x - min (f x) (g x)) ∂ρ) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ∈ Aᶜ) ↦ by
          have hgx : ¬ g x ≤ f x := hx; simp [min_eq_left (lt_of_not_ge hgx).le]
      have h3 := integral_add_compl hA (hfi.sub hmin_int)
      change (∫ x in A, (f x - min (f x) (g x)) ∂ρ) +
          (∫ x in Aᶜ, (f x - min (f x) (g x)) ∂ρ) = ∫ x, (f x - min (f x) (g x)) ∂ρ at h3
      rw [h1, h2, add_zero, integral_sub hfi.integrableOn hgi.integrableOn,
        ← hreal (m := μ) hfi hf0 rfl hA, ← hreal (m := ν) hgi hg0 rfl hA] at h3
      rw [← hf1, ← integral_sub hfi hmin_int]; exact h3.symm
    rw [hval]; exact (le_abs_self _).trans ((dTV_le_iff μ ν dTV_nonneg).mp le_rfl A hA)

/-- Product-measure invariance on the right: `dTV (μ.prod ξ) (ν.prod ξ) = dTV μ ν`. -/
theorem dTV_prod_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ξ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    dTV (μ.prod ξ) (ν.prod ξ) = dTV μ ν := by
  apply le_antisymm
  · rw [dTV_le_iff (μ.prod ξ) (ν.prod ξ) dTV_nonneg]; intro S hS
    have hsec : ∀ (ρ : Measure X) [SFinite ρ],
        Measurable (fun y ↦ ρ ((fun x ↦ (x, y)) ⁻¹' S)) :=
      fun ρ _ ↦ measurable_measure_prodMk_left (ν := ρ) (measurable_swap hS)
    let φ₁ : Y → ℝ := fun y ↦ μ.real ((fun x ↦ (x, y)) ⁻¹' S)
    let φ₂ : Y → ℝ := fun y ↦ ν.real ((fun x ↦ (x, y)) ⁻¹' S)
    have hφ₁ : Integrable φ₁ ξ := Integrable.of_bound (hsec μ).ennreal_toReal.aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hφ₂ : Integrable φ₂ ξ := Integrable.of_bound (hsec ν).ennreal_toReal.aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hμp : (μ.prod ξ).real S = ∫ y, φ₁ y ∂ξ := by
      rw [measureReal_def, Measure.prod_apply_symm hS]
      exact (integral_toReal (hsec μ).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top μ _)).symm
    have hνp : (ν.prod ξ).real S = ∫ y, φ₂ y ∂ξ := by
      rw [measureReal_def, Measure.prod_apply_symm hS]
      exact (integral_toReal (hsec ν).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top ν _)).symm
    rw [hμp, hνp, ← integral_sub hφ₁ hφ₂]
    calc
      |∫ y, (φ₁ y - φ₂ y) ∂ξ| ≤ ∫ y, |φ₁ y - φ₂ y| ∂ξ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, dTV μ ν ∂ξ := integral_mono (hφ₁.sub hφ₂).abs (integrable_const _) fun y ↦
          (dTV_le_iff μ ν dTV_nonneg).mp le_rfl _ (measurable_prodMk_right hS)
      _ = dTV μ ν := by simp
  · have hfstμ : (μ.prod ξ).map Prod.fst = μ := by simp
    have hfstν : (ν.prod ξ).map Prod.fst = ν := by simp
    conv_lhs => rw [← hfstμ, ← hfstν]
    exact dTV_map_le (μ.prod ξ) (ν.prod ξ) measurable_fst

/-- Product-measure invariance on the left: `dTV (ξ.prod μ) (ξ.prod ν) = dTV μ ν`. -/
theorem dTV_prod_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ξ : Measure Y) (μ ν : Measure X)
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dTV (ξ.prod μ) (ξ.prod ν) = dTV μ ν := by
  have h1 : (ξ.prod μ).map MeasurableEquiv.prodComm = μ.prod ξ := Measure.prod_swap
  have h2 : (ξ.prod ν).map MeasurableEquiv.prodComm = ν.prod ξ := Measure.prod_swap
  rw [← dTV_prod_right μ ν ξ, ← h1, ← h2]
  exact (dTV_map_measurableEquiv (ξ.prod μ) (ξ.prod ν) MeasurableEquiv.prodComm).symm

end TotalVariation

/-! ### 3. Standard Normal CDF/PDF and Gaussian Total Variation -/

section GaussianTV

/-- Cumulative distribution function $\Phi$ of the one-dimensional standard Gaussian law
$\mathcal{N}(0, 1)$. -/
@[expose] def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Probability density function $\varphi$ of the one-dimensional standard Gaussian law
$\mathcal{N}(0, 1)$. -/
@[expose] def stdNormalPDF (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := rfl
theorem stdNormalPDF_def (x : ℝ) :
    stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl
theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf
theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := gaussianPDFReal_pos 0 1 x one_ne_zero
theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x := (stdNormalPDF_pos x).le
theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp only [stdNormalPDF_eq, neg_sq]

/-- Reflection symmetry $\Phi(-x) = 1 - \Phi(x)$ of the standard normal CDF. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

@[simp] theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
theorem monotone_stdNormalCDF : Monotone stdNormalCDF := strictMono_stdNormalCDF.monotone
@[simp] theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x := cdf_nonneg _ _
@[simp] theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 := cdf_le_one _ _
theorem hasDerivAt_stdNormalCDF (x : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

theorem two_mul_stdNormalCDF_sub_one_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 * stdNormalCDF x - 1 := by
  have h := monotone_stdNormalCDF hx; rw [stdNormalCDF_zero] at h; linarith

theorem two_mul_stdNormalCDF_sub_one_le_one (x : ℝ) : 2 * stdNormalCDF x - 1 ≤ 1 := by
  linarith [stdNormalCDF_le_one x]

/-- Linear upper bound $2\Phi(x) - 1 \le \sqrt{2/\pi}\, x$ for $x \ge 0$. -/
theorem two_mul_stdNormalCDF_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    2 * stdNormalCDF x - 1 ≤ √(2 / π) * x := by
  rw [stdNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one, Real.erf_def,
    show 2 * ((1 + 2 / √π * ∫ t in (0 : ℝ)..(x / √2), Real.exp (-t ^ 2)) / 2) - 1 =
      2 / √π * ∫ t in (0 : ℝ)..(x / √2), Real.exp (-t ^ 2) by ring]
  have hint : (∫ t in (0 : ℝ)..(x / √2), Real.exp (-t ^ 2)) ≤ x / √2 :=
    (intervalIntegral.integral_mono_on (div_nonneg hx (Real.sqrt_nonneg 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (x / √2)) intervalIntegrable_const
      (fun t _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t)))).trans_eq (by simp)
  have hconst : 2 / √π * (x / √2) = √(2 / π) * x := by
    rw [Real.sqrt_div zero_le_two]; field_simp; rw [Real.sq_sqrt zero_le_two, mul_comm]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq hconst

/-- Piecewise-linear lower bound
$\sqrt{\frac{2}{\pi e}} \min(1, x) \le 2\Phi(x) - 1$ for $x \ge 0$. -/
theorem le_two_mul_stdNormalCDF_sub_one {x : ℝ} (hx : 0 ≤ x) :
    √(2 / (π * Real.exp 1)) * min 1 x ≤ 2 * stdNormalCDF x - 1 := by
  set u : ℝ := min 1 x
  have hu0 : 0 ≤ u := le_min zero_le_one hx
  have hu1 : u ≤ 1 := min_le_left 1 x
  have hint : u / √2 * Real.exp (-(1 / 2 : ℝ)) ≤
      ∫ t in (0 : ℝ)..(u / √2), Real.exp (-t ^ 2) := by
    rw [show u / √2 * Real.exp (-(1 / 2 : ℝ)) =
        ∫ _t in (0 : ℝ)..(u / √2), Real.exp (-(1 / 2 : ℝ)) by simp [smul_eq_mul]]
    refine intervalIntegral.integral_mono_on (div_nonneg hu0 (Real.sqrt_nonneg 2))
      intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 (u / √2)) fun t ht ↦ ?_
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have hsq := pow_le_pow_left₀ ht.1
      (ht.2.trans (div_le_div_of_nonneg_right hu1 (Real.sqrt_nonneg 2))) 2
    rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
  have hexp_half : √(Real.exp 1) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, Real.exp_one_rpow, ← Real.exp_add]; norm_num
  have hcoeff : 2 / √π * (u / √2 * Real.exp (-(1 / 2 : ℝ))) =
      √(2 / (π * Real.exp 1)) * u := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le]; field_simp
    rw [Real.sq_sqrt zero_le_two, mul_assoc (2 * u), mul_comm (Real.exp (-(1 / 2 : ℝ))),
      hexp_half, mul_one, mul_comm]
  calc
    √(2 / (π * Real.exp 1)) * u = 2 / √π * (u / √2 * Real.exp (-(1 / 2 : ℝ))) := hcoeff.symm
    _ ≤ 2 / √π * ∫ t in (0 : ℝ)..(u / √2), Real.exp (-t ^ 2) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * stdNormalCDF u - 1 := by
      rw [stdNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one, Real.erf_def]; ring
    _ ≤ 2 * stdNormalCDF x - 1 := by linarith [monotone_stdNormalCDF (min_le_right 1 x)]

private lemma integrable_and_integral_eq_one_of_prob_withDensity {X : Type*} [MeasurableSpace X]
    {ρ μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hμ : μ = ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Integrable f ρ ∧ ∫ x, f x ∂ρ = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ]
    exact measure_ne_top μ Set.univ
  have hfi : Integrable f ρ := ⟨hf.aestronglyMeasurable, by
    simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 _)]
      using hlint.lt_top⟩
  refine ⟨hfi, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) zero_le_one).mp ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)
  rwa [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ, measure_univ,
    ← ENNReal.ofReal_one] at h

private lemma dTV_stdGaussian_shifted_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) :
    dTV (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) (multivariateGaussian m 1) =
      2 * stdNormalCDF (‖m‖ / 2) - 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  let μm := multivariateGaussian m (1 : Matrix ι ι ℝ)
  let c : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
  let φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ c * Real.exp (-‖x‖ ^ 2 / 2)
  let ψ : EuclideanSpace ℝ ι → ℝ := fun x ↦ c * Real.exp (-‖x - m‖ ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  have hμ₀_dens : μ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
    rw [show μ₀ = multivariateGaussian 0 1 from rfl, multivariateGaussian_zero_one,
      stdGaussian_eq_withDensity]
  have hμm_dens : μm = volume.withDensity fun x ↦ ENNReal.ofReal (ψ x) := by
    rw [show μm = multivariateGaussian m 1 from rfl,
      multivariateGaussian_eq_withDensity Matrix.PosDef.one m]
    refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
    rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
    simp only [Matrix.det_one, Real.one_rpow, mul_one, inv_one, c, ψ]
    congr 2; rw [show (1 : Matrix ι ι ℝ).toEuclideanLin (x - m) = x - m by ext i; simp,
      real_inner_self_eq_norm_sq]
  obtain ⟨hφ_int, hφ_one⟩ := integrable_and_integral_eq_one_of_prob_withDensity
    (by fun_prop) (fun x ↦ by positivity) hμ₀_dens
  obtain ⟨hψ_int, hψ_one⟩ := integrable_and_integral_eq_one_of_prob_withDensity
    (by fun_prop) (fun x ↦ by positivity) hμm_dens
  have hscheffe := dTV_eq_one_sub_integral_min_density (by fun_prop) (by fun_prop)
    (fun x ↦ by positivity) (fun x ↦ by positivity) hφ_int hψ_int hφ_one hψ_one
  change dTV μ₀ μm = _; rw [hμ₀_dens, hμm_dens, hscheffe]
  let u : EuclideanSpace ℝ ι := ‖m‖⁻¹ • m
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne']
  have hum : ⟪u, m⟫ = ‖m‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hsub_sq : ∀ x : EuclideanSpace ℝ ι,
      ‖x - m‖ ^ 2 - ‖x‖ ^ 2 = 2 * ‖m‖ * (‖m‖ / 2 - ⟪u, x⟫) := fun x ↦ by
    have hux : ⟪x, m⟫ = ‖m‖ * ⟪u, x⟫ := by
      conv_lhs => rw [show m = ‖m‖ • u by rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul],
        real_inner_smul_right, real_inner_comm]
    rw [norm_sub_sq_real, hux]; ring
  let H : Set (EuclideanSpace ℝ ι) := {x | ⟪u, x⟫ ≤ ‖m‖ / 2}
  have hH : MeasurableSet H :=
    measurableSet_le (continuous_const.inner continuous_id).measurable measurable_const
  have hmin_int : Integrable (fun x ↦ min (φ x) (ψ x)) volume :=
    hφ_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (mul_nonneg hc_pos.le (Real.exp_pos _).le)
        (mul_nonneg hc_pos.le (Real.exp_pos _).le))]
      exact min_le_left _ _)
  have h_on_H : ∫ x in H, min (φ x) (ψ x) ∂volume = ∫ x in H, ψ x ∂volume :=
    setIntegral_congr_fun hH fun x hx ↦ min_eq_right <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [hsub_sq x, mul_nonneg (by positivity : 0 ≤ 2 * ‖m‖) (sub_nonneg.mpr hx)]))
        hc_pos.le
  have h_on_Hc : ∫ x in Hᶜ, min (φ x) (ψ x) ∂volume = ∫ x in Hᶜ, φ x ∂volume :=
    setIntegral_congr_fun hH.compl fun x hx ↦ min_eq_left <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [hsub_sq x, mul_nonneg (by positivity : 0 ≤ 2 * ‖m‖)
          (sub_nonneg.mpr (lt_of_not_ge hx).le)])) hc_pos.le
  have hH_mass_eq : ∀ (ν' : Measure (EuclideanSpace ℝ ι)) (g' : EuclideanSpace ℝ ι → ℝ)
      (m' : EuclideanSpace ℝ ι), Integrable g' volume → (∀ x, 0 ≤ g' x) →
      ν' = volume.withDensity (fun x ↦ ENNReal.ofReal (g' x)) →
      ν' = multivariateGaussian m' (1 : Matrix ι ι ℝ) →
      ∫ x in H, g' x ∂volume = stdNormalCDF (‖m‖ / 2 - ⟪u, m'⟫) :=
    fun ν' g' m' hg'i hg'0 hν'_dens hν'_eq ↦ by
      have hreal : ∫ x in H, g' x ∂volume = ν'.real H := by
        rw [measureReal_def, hν'_dens, withDensity_apply _ hH,
          ← ofReal_integral_eq_lintegral_ofReal hg'i.integrableOn (ae_of_all _ hg'0),
          ENNReal.toReal_ofReal (setIntegral_nonneg hH fun x _ ↦ hg'0 x)]
      have hproj : ν'.map (fun x ↦ ⟪u, x⟫) = gaussianReal ⟪u, m'⟫ 1 := by
        rw [hν'_eq]
        have h := TauCeti.Probability.map_inner_multivariateGaussian m' u Matrix.PosSemidef.one
        have hvar : (⟪u, (1 : Matrix ι ι ℝ).toEuclideanLin u⟫).toNNReal = 1 := by
          ext; simp [hu_norm]
        rwa [hvar] at h
      rw [hreal, show H = (fun x ↦ ⟪u, x⟫) ⁻¹' Set.Iic (‖m‖ / 2) from rfl, measureReal_def,
        ← Measure.map_apply (f := fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫)
          (by fun_prop) measurableSet_Iic, hproj, ← measureReal_def, ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one ⟪u, m'⟫ one_ne_zero, stdNormalCDF_def]
      simp
  have hH_mass : ∫ x in H, ψ x ∂volume = 1 - stdNormalCDF (‖m‖ / 2) := by
    rw [hH_mass_eq μm ψ m hψ_int (fun _ ↦ by positivity) hμm_dens rfl, hum,
      show ‖m‖ / 2 - ‖m‖ = -(‖m‖ / 2) by ring, stdNormalCDF_neg]
  have hHc_mass : ∫ x in Hᶜ, φ x ∂volume = 1 - stdNormalCDF (‖m‖ / 2) := by
    have hH0 := hH_mass_eq μ₀ φ 0 hφ_int (fun _ ↦ by positivity) hμ₀_dens rfl
    rw [inner_zero_right, sub_zero] at hH0
    linarith [integral_add_compl hH hφ_int, hφ_one]
  rw [← integral_add_compl hH hmin_int, h_on_H, h_on_Hc, hH_mass, hHc_mass]; ring

/-- Exact total variation distance between two multivariate Gaussians with common non-singular
covariance $S = B B^\top$:
$$d_{\mathrm{TV}}(\mathcal{N}(\mu_1, S), \mathcal{N}(\mu_2, S))
= 2\Phi\!\left(\frac{\|B^{-1}(\mu_2 - \mu_1)\|}{2}\right) - 1.$$ -/
theorem dTV_multivariateGaussian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S B : Matrix ι ι ℝ}
    (hBB : B * B.transpose = S) (hB : IsUnit B.det) :
    dTV (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      2 * stdNormalCDF (‖B⁻¹.toEuclideanLin (μ₂ - μ₁)‖ / 2) - 1 := by
  have hS : S.PosSemidef := by
    rw [← hBB]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, mul_one] using
      Matrix.PosSemidef.mul_mul_conjTranspose_same Matrix.PosSemidef.one B
  have hBB_inv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have hB_invB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ B⁻¹.toEuclideanLin x + (-B⁻¹.toEuclideanLin μ₁)
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ B.toEuclideanLin y + μ₁
  have hleft : ∀ x, g (f x) = x := fun x ↦ by
    have hmul : ∀ v : EuclideanSpace ℝ ι, B.toEuclideanLin (B⁻¹.toEuclideanLin v) = v := fun v ↦ by
      ext i; change (B.mulVec (B⁻¹.mulVec v.ofLp)) i = v.ofLp i
      rw [Matrix.mulVec_mulVec, hB_invB, Matrix.one_mulVec]
    simp only [f, g, map_add, map_neg, hmul]; abel
  have hright : ∀ y, f (g y) = y := fun y ↦ by
    have hmul : ∀ v : EuclideanSpace ℝ ι, B⁻¹.toEuclideanLin (B.toEuclideanLin v) = v := fun v ↦ by
      ext i; change (B⁻¹.mulVec (B.mulVec v.ofLp)) i = v.ofLp i
      rw [Matrix.mulVec_mulVec, hBB_inv, Matrix.one_mulVec]
    simp only [f, g, map_add, hmul]; abel
  let T : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    ⟨⟨f, g, hleft, hright⟩, show Measurable f by fun_prop, show Measurable g by fun_prop⟩
  have hcov : B⁻¹ * S * (B⁻¹).transpose = 1 := by
    calc
      B⁻¹ * S * (B⁻¹).transpose = B⁻¹ * (B * B.transpose) * (B.transpose)⁻¹ := by
        rw [hBB, Matrix.transpose_nonsing_inv]
      _ = (B⁻¹ * B) * (B.transpose * (B.transpose)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBB_inv, Matrix.mul_nonsing_inv B.transpose (by simpa using hB), mul_one]
  have h1 : (multivariateGaussian μ₁ S).map T =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 := by
    change (multivariateGaussian μ₁ S).map f = _
    rw [TauCeti.Probability.map_affine_multivariateGaussian μ₁ hS B⁻¹ (-B⁻¹.toEuclideanLin μ₁),
      add_neg_cancel, hcov]
  have h2 : (multivariateGaussian μ₂ S).map T =
      multivariateGaussian (B⁻¹.toEuclideanLin (μ₂ - μ₁)) 1 := by
    change (multivariateGaussian μ₂ S).map f = _
    rw [TauCeti.Probability.map_affine_multivariateGaussian μ₂ hS B⁻¹ (-B⁻¹.toEuclideanLin μ₁),
      hcov, map_sub, sub_eq_add_neg]
  rw [← dTV_map_measurableEquiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) T,
    h1, h2, dTV_stdGaussian_shifted_of_nonneg]

/-- Exact total variation distance between two one-dimensional Gaussian distributions with common
positive variance $v > 0$:
$$d_{\mathrm{TV}}(\mathcal{N}(\mu_1, v), \mathcal{N}(\mu_2, v))
= 2\Phi\!\left(\frac{|\mu_2 - \mu_1|}{2\sqrt{v}}\right) - 1.$$ -/
theorem dTV_gaussianReal_same_var {μ₁ μ₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    dTV (gaussianReal μ₁ v) (gaussianReal μ₂ v) =
      2 * stdNormalCDF (|μ₂ - μ₁| / (2 * √(v : ℝ))) - 1 := by
  have hv_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he_0 : (gaussianReal 0 1).map e =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hpi : (gaussianReal 0 1).map (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm =
        Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1 :=
      (measurePreserving_piUnique (fun _ : Fin 1 ↦ gaussianReal 0 1)).symm.map_eq
    rw [show (e : ℝ → EuclideanSpace ℝ (Fin 1)) = (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘
        (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm from rfl,
      ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable
        (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm.measurable, hpi]
    change (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (WithLp.toLp 2) = _
    rw [ProbabilityTheory.map_pi_eq_stdGaussian, multivariateGaussian_zero_one]
  let S : Matrix (Fin 1) (Fin 1) ℝ := (v : ℝ) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := √(v : ℝ) • 1
  have hBB : B * B.transpose = S := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [B, S, Real.mul_self_sqrt (NNReal.coe_nonneg v)]
  have hmap_law : ∀ μ : ℝ, (gaussianReal μ v).map e =
      multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ μ) S := fun μ ↦ by
    have haff : gaussianReal μ v = (gaussianReal 0 1).map (fun x ↦ μ + √(v : ℝ) * x) := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · simp
      · rw [mul_one]; ext; exact (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
    have hcomp : (e ∘ fun x ↦ μ + √(v : ℝ) * x) =
        (fun z : EuclideanSpace ℝ (Fin 1) ↦
          B.toEuclideanLin z + WithLp.toLp 2 fun _ : Fin 1 ↦ μ) ∘ e := by
      ext x i; simp [e, B]; ring
    rw [haff, Measure.map_map e.measurable (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) e.measurable, he_0,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one B
        (WithLp.toLp 2 fun _ : Fin 1 ↦ μ)]
    simp only [map_zero, zero_add, mul_one, hBB]
  have hB : IsUnit B.det := by simpa [B] using hv_pos.ne'.isUnit
  rw [← dTV_map_measurableEquiv (gaussianReal μ₁ v) (gaussianReal μ₂ v) e,
    hmap_law μ₁, hmap_law μ₂, dTV_multivariateGaussian_eq _ _ hBB hB]
  have hBinv : B⁻¹ = (√(v : ℝ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; simp [B, hv_pos.ne'])
  have hnorm : ‖B⁻¹.toEuclideanLin ((WithLp.toLp 2 fun _ : Fin 1 ↦ μ₂) -
      (WithLp.toLp 2 fun _ : Fin 1 ↦ μ₁))‖ = |μ₂ - μ₁| / √(v : ℝ) := by
    rw [hBinv, EuclideanSpace.norm_eq]
    simp [abs_of_pos hv_pos, Real.sqrt_sq (by positivity : 0 ≤ (√(v : ℝ))⁻¹ * |μ₂ - μ₁|),
      div_eq_inv_mul]
  rw [hnorm, div_div, mul_comm (√(v : ℝ)) 2]

/-- Exact total variation distance between two multivariate Gaussians with common positive-definite
covariance $S$:
$$d_{\mathrm{TV}}(\mathcal{N}(\mu_1, S), \mathcal{N}(\mu_2, S))
= 2\Phi\!\left(\frac{\sqrt{\langle \mu_2 - \mu_1, S^{-1}(\mu_2 - \mu_1)\rangle}}{2}\right)
- 1.$$ -/
theorem dTV_multivariateGaussian_eq_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    dTV (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      2 * stdNormalCDF (√⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ / 2) - 1 := by
  have hR : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hBB : CFC.sqrt S * (CFC.sqrt S).transpose = S := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, hR.isHermitian.eq] using hRR
  have hdetR : 0 < (CFC.sqrt S).det := by
    rw [show (CFC.sqrt S).det = √S.det by simpa using hS.posSemidef.det_sqrt]
    exact Real.sqrt_pos.mpr hS.det_pos
  rw [dTV_multivariateGaussian_eq μ₁ μ₂ hBB hdetR.ne'.isUnit]
  have hconj : (CFC.sqrt S)⁻¹.conjTranspose * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    rw [hR.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
  have hsq : ‖(CFC.sqrt S)⁻¹.toEuclideanLin (μ₂ - μ₁)‖ ^ 2 =
      ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hadj : ⟪(CFC.sqrt S)⁻¹.toEuclideanLin (μ₂ - μ₁),
        (CFC.sqrt S)⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ =
        ⟪μ₂ - μ₁, ((CFC.sqrt S)⁻¹).conjTranspose.toEuclideanLin
          ((CFC.sqrt S)⁻¹.toEuclideanLin (μ₂ - μ₁))⟫ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [hadj]; congr 1; ext i
    change (((CFC.sqrt S)⁻¹).conjTranspose.mulVec ((CFC.sqrt S)⁻¹.mulVec (μ₂ - μ₁).ofLp)) i =
      (S⁻¹.mulVec (μ₂ - μ₁).ofLp) i
    rw [Matrix.mulVec_mulVec, hconj]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Linear Pinsker-type upper bound on the total variation distance between two multivariate
Gaussians with common positive-definite covariance $S$:
$$d_{\mathrm{TV}}(\mathcal{N}(\mu_1, S), \mathcal{N}(\mu_2, S))
\le \sqrt{\frac{2}{\pi}}\,
\frac{\sqrt{\langle \mu_2 - \mu_1, S^{-1}(\mu_2 - \mu_1)\rangle}}{2}.$$ -/
theorem dTV_multivariateGaussian_le_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    dTV (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) ≤
      √(2 / π) * (√⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ / 2) := by
  rw [dTV_multivariateGaussian_eq_of_posDef μ₁ μ₂ hS]
  exact two_mul_stdNormalCDF_sub_one_le (div_nonneg (Real.sqrt_nonneg _) zero_le_two)

end GaussianTV

/-! ### 4. Non-Coincidental Coalescence -/

section NoCoincidentalCoalescence

/-- If $X$ and $Y$ are independent random variables, $Y$ is atomless ($\mathbb{P}(Y = y) = 0$ for
all $y$), and $f$ is measurable, then $\mathbb{P}(f(X) = Y) = 0$. -/
theorem no_coincidental_coalescence {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableEq E₂]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E₁} {Y : Ω → E₂}
    (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) (hY_atomless : ∀ y : E₂, P {ω | Y ω = y} = 0)
    {f : E₁ → E₂} (hf : Measurable f) :
    P {ω | f (X ω) = Y ω} = 0 := by
  have hfX : IndepFun (f ∘ X) Y P := hXY.comp hf measurable_id
  have hprod : P.map (fun ω ↦ (f (X ω), Y ω)) = (P.map (f ∘ X)).prod (P.map Y) :=
    hfX.map_prod_eq_prod_map_map (hf.comp hX).aemeasurable hY.aemeasurable
  have hmap : P ((fun ω ↦ (f (X ω), Y ω)) ⁻¹' Set.diagonal E₂) =
      (P.map (fun ω ↦ (f (X ω), Y ω))) (Set.diagonal E₂) :=
    (Measure.map_apply (hf.comp hX |>.prodMk hY) measurableSet_diagonal).symm
  change P ((fun ω ↦ (f (X ω), Y ω)) ⁻¹' Set.diagonal E₂) = 0
  rw [hmap, hprod, Measure.prod_apply measurableSet_diagonal]
  have hsec : ∀ z : E₂, (P.map Y) (Prod.mk z ⁻¹' Set.diagonal E₂) = 0 := fun z ↦ by
    have hset : Prod.mk z ⁻¹' Set.diagonal E₂ = {z} := by ext y; simp [eq_comm]
    rw [hset, Measure.map_apply hY (measurableSet_singleton z)]
    exact hY_atomless z
  simp [hsec]

/-- Real-valued probability version of `no_coincidental_coalescence`. -/
theorem no_coincidental_coalescence_real {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableEq E₂]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E₁} {Y : Ω → E₂}
    (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) (hY_atomless : ∀ y : E₂, P {ω | Y ω = y} = 0)
    {f : E₁ → E₂} (hf : Measurable f) :
    P.real {ω | f (X ω) = Y ω} = 0 := by
  rw [measureReal_def, no_coincidental_coalescence hX hY hXY hY_atomless hf, ENNReal.toReal_zero]

end NoCoincidentalCoalescence

end Papers.arxiv_2605_31088
