module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Elasto-Plastic Matrix Carriers, `W^{1,1}` Paths, and System Setup

Foundational geometric, algebraic, and functional-analytic carriers for Section 2 of
Heiner Olbermann and Hidde Schönberger, *Formation of shear bands through discrete localized
plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

* Symmetric and deviatoric matrices, elasticity tensors, and yield sets:
  `ElastoPlasticity.MatrixSpace`, `ElastoPlasticity.symMatrixSubmodule`,
  `ElastoPlasticity.SymMatrix`, `ElastoPlasticity.symDevSubmodule`,
  `ElastoPlasticity.SymDevMatrix`, `ElastoPlasticity.rankOneSymDev`,
  `ElastoPlasticity.ElasticityTensor`, `ElastoPlasticity.isotropicElasticityTensor`,
  `ElastoPlasticity.YieldSet`, `ElastoPlasticity.supportGauge`,
  `ElastoPlasticity.unitBallYieldSet`.
* `W^{1,1}` time regularity, Sobolev/`L²` strain bridges, and system bundle:
  `ElastoPlasticity.HasW11DerivOn`, `ElastoPlasticity.VectorL2`,
  `ElastoPlasticity.PlasticitySpace`, `ElastoPlasticity.symmStrainLp`,
  `ElastoPlasticity.toSymMatrixLp`, `ElastoPlasticity.ElastoPlasticSystem`.

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`) Section 2
(`\label{sec:setting}`, lines 482--505 and 576--582).

## Formalization notes

None in the carrier definitions (see `SettingBasic.lean` for Erratum 1 on `\eqref{eq:EI}`).

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_37584.ElastoPlasticity

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval NNReal

/-! ### Section 1: Symmetric & Deviatoric Matrices, Elasticity Tensors, and Yield Sets -/

section MatrixAndTensor

/-- Ambient `n × n` real matrix space equipped with the Frobenius Hilbert norm. -/
abbrev MatrixSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n × Fin n)

/-- Construct a `MatrixSpace n` element from its entry function. -/
def MatrixSpace.ofFun {n : ℕ} (f : Fin n × Fin n → ℝ) : MatrixSpace n :=
  WithLp.toLp 2 f

/-- Entrywise evaluation of `MatrixSpace.ofFun`. -/
@[simp]
theorem MatrixSpace.ofFun_apply {n : ℕ} (f : Fin n × Fin n → ℝ) (p : Fin n × Fin n) :
    MatrixSpace.ofFun f p = f p := by rfl

/-- Extensionality for `MatrixSpace n`. -/
theorem MatrixSpace.ext {n : ℕ} {A B : MatrixSpace n} (h : ∀ p, A p = B p) : A = B :=
  PiLp.ext h

/-- Entrywise addition in `MatrixSpace n`. -/
theorem MatrixSpace.add_apply {n : ℕ} (A B : MatrixSpace n) (p : Fin n × Fin n) :
    (A + B) p = A p + B p := by
  simp

/-- Entrywise scalar multiplication in `MatrixSpace n`. -/
theorem MatrixSpace.smul_apply {n : ℕ} (c : ℝ) (A : MatrixSpace n) (p : Fin n × Fin n) :
    (c • A) p = c * A p := by
  simp

/-- Entrywise zero in `MatrixSpace n`. -/
theorem MatrixSpace.zero_apply {n : ℕ} (p : Fin n × Fin n) :
    (0 : MatrixSpace n) p = 0 := by
  simp

/-- The submodule of symmetric `n × n` real matrices inside `MatrixSpace n`. -/
@[expose] def symMatrixSubmodule (n : ℕ) : Submodule ℝ (MatrixSpace n) where
  carrier := {A | ∀ i j : Fin n, A (i, j) = A (j, i)}
  add_mem' ha hb i j := by
    simp only [MatrixSpace.add_apply]
    rw [ha i j, hb i j]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i j := by
    simp only [MatrixSpace.smul_apply]
    rw [ha i j]

/-- Membership characterization in `symMatrixSubmodule n`. -/
@[simp, grind =]
theorem mem_symMatrixSubmodule_iff (n : ℕ) (A : MatrixSpace n) :
    A ∈ symMatrixSubmodule n ↔ ∀ i j : Fin n, A (i, j) = A (j, i) := by rfl

/-- Space of symmetric `n × n` real matrices with the induced Frobenius Hilbert structure. -/
abbrev SymMatrix (n : ℕ) := symMatrixSubmodule n

/-- Symmetry of entries for elements of `SymMatrix n`. -/
theorem SymMatrix.symm {n : ℕ} (A : SymMatrix n) (i j : Fin n) :
    (A : MatrixSpace n) (i, j) = (A : MatrixSpace n) (j, i) :=
  A.property i j

/-- `SymMatrix n` is complete as a finite-dimensional submodule. -/
instance instCompleteSpaceSymMatrix (n : ℕ) : CompleteSpace (SymMatrix n) :=
  (Submodule.isClosed_of_finiteDimensional (symMatrixSubmodule n)).completeSpace_coe

/-- Squared Frobenius norm of a symmetric matrix expressed as an entrywise sum of squares. -/
theorem SymMatrix.norm_sq_eq {n : ℕ} (A : SymMatrix n) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ((A : MatrixSpace n) (i, j)) ^ 2 := by
  let A' : EuclideanSpace ℝ (Fin n × Fin n) := (A : MatrixSpace n)
  change ‖A'‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]

/-- Frobenius inner product of two symmetric matrices expressed entrywise. -/
theorem SymMatrix.inner_eq {n : ℕ} (A B : SymMatrix n) :
    ⟪A, B⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, (A : MatrixSpace n) (i, j) * (B : MatrixSpace n) (i, j) := by
  rw [Submodule.coe_inner]
  let A' : EuclideanSpace ℝ (Fin n × Fin n) := (A : MatrixSpace n)
  let B' : EuclideanSpace ℝ (Fin n × Fin n) := (B : MatrixSpace n)
  change ⟪A', B'⟫_ℝ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The submodule of trace-free symmetric `n × n` real matrices inside `SymMatrix n`. -/
@[expose] def symDevSubmodule (n : ℕ) : Submodule ℝ (SymMatrix n) where
  carrier := {A | ∑ i : Fin n, (A : MatrixSpace n) (i, i) = 0}
  add_mem' ha hb := by
    change ∑ i : Fin n, ((_ + _ : MatrixSpace n)) (i, i) = 0
    simp only [MatrixSpace.add_apply, Finset.sum_add_distrib]
    rw [ha, hb, add_zero]
  zero_mem' := by
    change ∑ i : Fin n, (0 : MatrixSpace n) (i, i) = 0
    simp
  smul_mem' c _ ha := by
    change ∑ i : Fin n, ((c • _ : MatrixSpace n)) (i, i) = 0
    simp only [MatrixSpace.smul_apply, ← Finset.mul_sum]
    rw [ha, mul_zero]

/-- Membership characterization in `symDevSubmodule n`. -/
@[simp, grind =]
theorem mem_symDevSubmodule_iff (n : ℕ) (A : SymMatrix n) :
    A ∈ symDevSubmodule n ↔ ∑ i : Fin n, (A : MatrixSpace n) (i, i) = 0 := by rfl

/-- Space of trace-free symmetric `n × n` real matrices `ℝ^{n × n}_{dev}`. -/
abbrev SymDevMatrix (n : ℕ) := symDevSubmodule n

/-- Vanishing-trace property for elements of `SymDevMatrix n`. -/
theorem SymDevMatrix.trace_eq_zero {n : ℕ} (A : SymDevMatrix n) :
    ∑ i : Fin n, ((A : SymMatrix n) : MatrixSpace n) (i, i) = 0 :=
  A.property

/-- `SymDevMatrix n` is complete as a finite-dimensional submodule. -/
instance instCompleteSpaceSymDevMatrix (n : ℕ) : CompleteSpace (SymDevMatrix n) :=
  (Submodule.isClosed_of_finiteDimensional (symDevSubmodule n)).completeSpace_coe

/-- The deviatoric symmetrized tensor product `dev(μ ⊙ ν) = (1/2)(μ ⊗ ν + ν ⊗ μ) - (⟨μ, ν⟩/n) I`.
When `⟪μ, ν⟫_ℝ = 0`, this coincides with `(1/2)(μ ⊗ ν + ν ⊗ μ)`. -/
def rankOneSymDev {n : ℕ} (μ ν : EuclideanSpace ℝ (Fin n)) : SymDevMatrix n :=
  ⟨⟨MatrixSpace.ofFun (fun p : Fin n × Fin n ↦
      (1 / 2 : ℝ) * (μ p.1 * ν p.2 + ν p.1 * μ p.2) -
        (if p.1 = p.2 then ⟪μ, ν⟫_ℝ / (n : ℝ) else 0)),
    by
      intro i j
      simp only [MatrixSpace.ofFun_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]; ring⟩,
    by
      change ∑ i : Fin n, MatrixSpace.ofFun _ (i, i) = 0
      simp only [MatrixSpace.ofFun_apply, ↓reduceIte]
      have htr : ∑ i : Fin n, (1 / 2 : ℝ) * (μ i * ν i + ν i * μ i) = ⟪μ, ν⟫_ℝ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial]; ring
      rw [Finset.sum_sub_distrib, htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      by_cases hn : n = 0
      · subst hn; simp [PiLp.inner_apply]
      · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp; ring⟩

/-- Entrywise evaluation of `rankOneSymDev`. -/
@[simp, grind =]
theorem rankOneSymDev_apply {n : ℕ} (μ ν : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ((rankOneSymDev μ ν : SymMatrix n) : MatrixSpace n) (i, j) =
      (1 / 2 : ℝ) * (μ i * ν j + ν i * μ j) - (if i = j then ⟪μ, ν⟫_ℝ / (n : ℝ) else 0) := by
  rfl

/-- For orthogonal vectors `⟪μ, ν⟫_ℝ = 0`, `rankOneSymDev μ ν` equals `(1/2)(μ ⊗ ν + ν ⊗ μ)`. -/
theorem rankOneSymDev_apply_of_inner_eq_zero {n : ℕ} {μ ν : EuclideanSpace ℝ (Fin n)}
    (h : ⟪μ, ν⟫_ℝ = 0) (i j : Fin n) :
    ((rankOneSymDev μ ν : SymMatrix n) : MatrixSpace n) (i, j) =
      (1 / 2 : ℝ) * (μ i * ν j + ν i * μ j) := by
  rw [rankOneSymDev_apply, h, zero_div]
  simp

/-- Squared Frobenius norm of `rankOneSymDev μ ν` when `⟪μ, ν⟫_ℝ = 0`. -/
theorem norm_sq_rankOneSymDev_of_inner_eq_zero {n : ℕ} {μ ν : EuclideanSpace ℝ (Fin n)}
    (h : ⟪μ, ν⟫_ℝ = 0) :
    ‖rankOneSymDev μ ν‖ ^ 2 = (1 / 2 : ℝ) * ‖μ‖ ^ 2 * ‖ν‖ ^ 2 := by
  change ‖(rankOneSymDev μ ν : SymMatrix n)‖ ^ 2 = _
  rw [SymMatrix.norm_sq_eq]
  simp_rw [rankOneSymDev_apply_of_inner_eq_zero h]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * (μ i * ν j + ν i * μ j)) ^ 2 =
      (1 / 4 : ℝ) * ((∑ i : Fin n, μ i ^ 2) * (∑ j : Fin n, ν j ^ 2) +
        (∑ i : Fin n, ν i ^ 2) * (∑ j : Fin n, μ j ^ 2)) +
        (1 / 2 : ℝ) * ((∑ i : Fin n, μ i * ν i) * (∑ j : Fin n, μ j * ν j)) := by
    have hsplit : ∀ i j : Fin n, ((1 / 2 : ℝ) * (μ i * ν j + ν i * μ j)) ^ 2 =
        (1 / 4 : ℝ) * (μ i ^ 2 * ν j ^ 2) + (1 / 4 : ℝ) * (ν i ^ 2 * μ j ^ 2) +
          (1 / 2 : ℝ) * ((μ i * ν i) * (μ j * ν j)) := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hμ : ∑ i : Fin n, μ i ^ 2 = ‖μ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hν : ∑ i : Fin n, ν i ^ 2 = ‖ν‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hin : ∑ i : Fin n, μ i * ν i = 0 := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h
  rw [h1, hμ, hν, hin]; ring

/-- A symmetric uniformly coercive linear elasticity tensor `ℂ : SymMatrix n →ₗ SymMatrix n`. -/
@[ext]
structure ElasticityTensor (n : ℕ) where
  /-- Underlying linear endomorphism on symmetric matrices. -/
  toLinearMap : SymMatrix n →ₗ[ℝ] SymMatrix n
  /-- Symmetry with respect to the Frobenius inner product. -/
  symm' : ∀ A B : SymMatrix n, ⟪toLinearMap A, B⟫_ℝ = ⟪A, toLinearMap B⟫_ℝ
  /-- Uniform coercivity on `SymMatrix n`. -/
  coercive' : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : SymMatrix n, c₀ * ‖A‖ ^ 2 ≤ ⟪toLinearMap A, A⟫_ℝ

instance (n : ℕ) : CoeFun (ElasticityTensor n) (fun _ ↦ SymMatrix n → SymMatrix n) where
  coe C A := C.toLinearMap A

/-- Definitional evaluation of `ElasticityTensor`. -/
theorem ElasticityTensor.coe_toLinearMap {n : ℕ} (C : ElasticityTensor n) (A : SymMatrix n) :
    C.toLinearMap A = C A := by rfl

/-- Additivity of `ElasticityTensor`. -/
theorem ElasticityTensor.map_add {n : ℕ} (C : ElasticityTensor n) (A B : SymMatrix n) :
    C (A + B) = C A + C B :=
  C.toLinearMap.map_add A B

/-- Homogeneity of `ElasticityTensor`. -/
theorem ElasticityTensor.map_smul {n : ℕ} (C : ElasticityTensor n) (r : ℝ) (A : SymMatrix n) :
    C (r • A) = r • C A :=
  C.toLinearMap.map_smul r A

/-- Frobenius symmetry of `ElasticityTensor`. -/
theorem ElasticityTensor.symm {n : ℕ} (C : ElasticityTensor n) (A B : SymMatrix n) :
    ⟪C A, B⟫_ℝ = ⟪A, C B⟫_ℝ :=
  C.symm' A B

/-- Uniform coercivity of `ElasticityTensor`. -/
theorem ElasticityTensor.coercive {n : ℕ} (C : ElasticityTensor n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : SymMatrix n, c₀ * ‖A‖ ^ 2 ≤ ⟪C A, A⟫_ℝ :=
  C.coercive'

/-- Continuous linear map induced by an elasticity tensor on `SymMatrix n`. -/
def ElasticityTensor.toContinuousLinearMap {n : ℕ} (C : ElasticityTensor n) :
    SymMatrix n →L[ℝ] SymMatrix n :=
  C.toLinearMap.toContinuousLinearMap

/-- Pointwise evaluation of `ElasticityTensor.toContinuousLinearMap`. -/
theorem ElasticityTensor.toContinuousLinearMap_apply {n : ℕ} (C : ElasticityTensor n)
    (A : SymMatrix n) : C.toContinuousLinearMap A = C A := by rfl

/-- Pointwise `L²` action of an elasticity tensor on `Lp (SymMatrix n) 2 μ`. -/
def ElasticityTensor.compLpL {n : ℕ} (C : ElasticityTensor n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) :
    Lp (SymMatrix n) 2 μ →L[ℝ] Lp (SymMatrix n) 2 μ :=
  C.toContinuousLinearMap.compLpL 2 μ

/-- Additivity of `ElasticityTensor.compLpL`. -/
theorem ElasticityTensor.compLpL_add {n : ℕ} (C : ElasticityTensor n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (M N : Lp (SymMatrix n) 2 μ) :
    C.compLpL μ (M + N) = C.compLpL μ M + C.compLpL μ N := by
  convert _root_.map_add (C.compLpL μ) M N

/-- Subtraction for `ElasticityTensor.compLpL`. -/
theorem ElasticityTensor.compLpL_sub {n : ℕ} (C : ElasticityTensor n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (M N : Lp (SymMatrix n) 2 μ) :
    C.compLpL μ (M - N) = C.compLpL μ M - C.compLpL μ N := by
  convert _root_.map_sub (C.compLpL μ) M N

/-- Homogeneity of `ElasticityTensor.compLpL`. -/
theorem ElasticityTensor.compLpL_smul {n : ℕ} (C : ElasticityTensor n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (r : ℝ) (M : Lp (SymMatrix n) 2 μ) :
    C.compLpL μ (r • M) = r • C.compLpL μ M := by
  convert _root_.map_smul (C.compLpL μ) r M

/-- Almost-everywhere evaluation of `ElasticityTensor.compLpL`. -/
theorem ElasticityTensor.compLpL_apply_ae {n : ℕ} (C : ElasticityTensor n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (M : Lp (SymMatrix n) 2 μ) :
    ∀ᵐ x ∂μ, C.compLpL μ M x = C (M x) := by
  change ∀ᵐ x ∂μ, (C.toContinuousLinearMap.compLpL 2 μ M) x = C.toContinuousLinearMap (M x)
  exact C.toContinuousLinearMap.coeFn_compLpL M

/-- Symmetry of `ElasticityTensor.compLpL` in `L²`. -/
theorem ElasticityTensor.inner_compLpL {n : ℕ} (C : ElasticityTensor n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (M N : Lp (SymMatrix n) 2 μ) :
    ⟪C.compLpL μ M, N⟫_ℝ = ⟪M, C.compLpL μ N⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [C.compLpL_apply_ae μ M, C.compLpL_apply_ae μ N] with x hM hN
  rw [hM, hN]
  exact C.symm' (M x) (N x)

/-- Coercivity of `ElasticityTensor.compLpL` in `L²`. -/
theorem ElasticityTensor.coercive_compLpL {n : ℕ} (C : ElasticityTensor n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ M : Lp (SymMatrix n) 2 μ, c₀ * ‖M‖ ^ 2 ≤ ⟪C.compLpL μ M, M⟫_ℝ := by
  obtain ⟨c₀, hc₀, hcoerc⟩ := C.coercive
  refine ⟨c₀, hc₀, fun M ↦ ?_⟩
  rw [L2.inner_def, ← Lp.integral_norm_sq_eq_norm_sq M, ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp M).norm.integrable_sq.const_mul c₀)
    (L2.integrable_inner (C.compLpL μ M) M) ?_
  filter_upwards [C.compLpL_apply_ae μ M] with x hx
  rw [hx]
  exact hcoerc (M x)

/-- Concrete witness: the isotropic elasticity tensor `ℂ = 2 Id` on `SymMatrix n`. -/
def isotropicElasticityTensor (n : ℕ) : ElasticityTensor n where
  toLinearMap := (2 : ℝ) • LinearMap.id
  symm' A B := by
    change ⟪(2 : ℝ) • A, B⟫_ℝ = ⟪A, (2 : ℝ) • B⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  coercive' := ⟨2, zero_lt_two, fun A ↦ by
    change 2 * ‖A‖ ^ 2 ≤ ⟪(2 : ℝ) • A, A⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]⟩

/-- Evaluation of `isotropicElasticityTensor`. -/
theorem isotropicElasticityTensor_apply (n : ℕ) (A : SymMatrix n) :
    isotropicElasticityTensor n A = (2 : ℝ) • A := by rfl

/-- A yield set `K ⊂ ℝ^{n × n}_{dev}`: nonempty, convex, even, closed, and bounded. -/
@[ext]
structure YieldSet (n : ℕ) where
  /-- Underlying subset of trace-free symmetric matrices. -/
  carrier : Set (SymDevMatrix n)
  /-- Nonemptiness of the yield set. -/
  nonempty' : carrier.Nonempty
  /-- Convexity of the yield set. -/
  convex' : Convex ℝ carrier
  /-- Evenness (`N ∈ K → -N ∈ K`). -/
  even' : ∀ ⦃N⦄, N ∈ carrier → -N ∈ carrier
  /-- Closedness in `SymDevMatrix n`. -/
  isClosed' : IsClosed carrier
  /-- Boundedness in `SymDevMatrix n`. -/
  isBounded' : IsBounded carrier

instance (n : ℕ) : SetLike (YieldSet n) (SymDevMatrix n) where
  coe := YieldSet.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

/-- `0` lies in every yield set by nonemptiness, evenness, and convexity. -/
theorem YieldSet.zero_mem {n : ℕ} (K : YieldSet n) : (0 : SymDevMatrix n) ∈ K := by
  obtain ⟨N, hN⟩ := K.nonempty'
  have hneg : -N ∈ (K : Set (SymDevMatrix n)) := K.even' hN
  have hmid : (1 / 2 : ℝ) • N + (1 / 2 : ℝ) • (-N) ∈ (K : Set (SymDevMatrix n)) :=
    K.convex' hN hneg (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • N + (1 / 2 : ℝ) • (-N) = 0 := by rw [smul_neg, add_neg_cancel]
  rwa [hzero] at hmid

/-- Every yield set is compact in `SymDevMatrix n`. -/
theorem YieldSet.isCompact {n : ℕ} (K : YieldSet n) :
    IsCompact (K : Set (SymDevMatrix n)) :=
  isCompact_of_isClosed_isBounded K.isClosed' K.isBounded'

/-- Support gauge `|M|_K := sup {M : N | N ∈ K}` associated with a yield set `K`. -/
def supportGauge {n : ℕ} (K : YieldSet n) (M : SymDevMatrix n) : ℝ :=
  sSup ((fun N ↦ ⟪M, N⟫_ℝ) '' (K : Set (SymDevMatrix n)))

/-- Definitional unfolding of `supportGauge`. -/
theorem supportGauge_def {n : ℕ} (K : YieldSet n) (M : SymDevMatrix n) :
    supportGauge K M = sSup ((fun N ↦ ⟪M, N⟫_ℝ) '' (K : Set (SymDevMatrix n))) := by rfl

/-- Any pairing `⟪M, N⟫_ℝ` with `N ∈ K` is bounded above by `supportGauge K M`. -/
theorem inner_le_supportGauge {n : ℕ} (K : YieldSet n) (M : SymDevMatrix n)
    {N : SymDevMatrix n} (hN : N ∈ K) : ⟪M, N⟫_ℝ ≤ supportGauge K M :=
  le_csSup (K.isCompact.image (innerSL ℝ M).continuous).bddAbove ⟨N, hN, rfl⟩

/-- Nonnegativity of `supportGauge K M`. -/
theorem supportGauge_nonneg {n : ℕ} (K : YieldSet n) (M : SymDevMatrix n) :
    0 ≤ supportGauge K M := by
  have h0 : ⟪M, (0 : SymDevMatrix n)⟫_ℝ ≤ supportGauge K M :=
    inner_le_supportGauge K M K.zero_mem
  rwa [inner_zero_right] at h0

/-- Upper bound criterion for `supportGauge K M`. -/
theorem supportGauge_le_of_forall {n : ℕ} (K : YieldSet n) (M : SymDevMatrix n) {c : ℝ}
    (hc : ∀ N ∈ K, ⟪M, N⟫_ℝ ≤ c) : supportGauge K M ≤ c :=
  csSup_le (K.nonempty'.image _) (by rintro _ ⟨N, hN, rfl⟩; exact hc N hN)

/-- `supportGauge K 0 = 0`. -/
@[simp]
theorem supportGauge_zero {n : ℕ} (K : YieldSet n) : supportGauge K 0 = 0 :=
  le_antisymm (supportGauge_le_of_forall K 0 fun N _ ↦ by rw [inner_zero_left])
    (supportGauge_nonneg K 0)

/-- Evenness of `supportGauge K`. -/
@[simp]
theorem supportGauge_neg {n : ℕ} (K : YieldSet n) (M : SymDevMatrix n) :
    supportGauge K (-M) = supportGauge K M := by
  refine le_antisymm
    (supportGauge_le_of_forall K (-M) fun N hN ↦ by
      rw [inner_neg_left, ← inner_neg_right]; exact inner_le_supportGauge K M (K.even' hN))
    (supportGauge_le_of_forall K M fun N hN ↦ by
      have h1 : ⟪M, N⟫_ℝ = ⟪-M, -N⟫_ℝ := by rw [inner_neg_left, inner_neg_right, neg_neg]
      rw [h1]
      exact inner_le_supportGauge K (-M) (K.even' hN))

/-- Positive homogeneity of `supportGauge K`. -/
theorem supportGauge_smul {n : ℕ} (K : YieldSet n) {c : ℝ} (hc : 0 ≤ c) (M : SymDevMatrix n) :
    supportGauge K (c • M) = c * supportGauge K M := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rw [zero_smul, supportGauge_zero, zero_mul]
  · refine le_antisymm ?_ ?_
    · refine supportGauge_le_of_forall K (c • M) fun N hN ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left (inner_le_supportGauge K M hN) hc
    · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hpos), ← mul_assoc, inv_mul_cancel₀ hpos.ne',
        one_mul]
      refine supportGauge_le_of_forall K M fun N hN ↦ ?_
      rw [← mul_le_mul_iff_right₀ hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      calc c * ⟪M, N⟫_ℝ = ⟪c • M, N⟫_ℝ := by rw [inner_smul_left, conj_trivial]
        _ ≤ supportGauge K (c • M) := inner_le_supportGauge K (c • M) hN

/-- Subadditivity of `supportGauge K`. -/
theorem supportGauge_add_le {n : ℕ} (K : YieldSet n) (M₁ M₂ : SymDevMatrix n) :
    supportGauge K (M₁ + M₂) ≤ supportGauge K M₁ + supportGauge K M₂ :=
  supportGauge_le_of_forall K (M₁ + M₂) fun N hN ↦ by
    rw [inner_add_left]
    exact add_le_add (inner_le_supportGauge K M₁ hN) (inner_le_supportGauge K M₂ hN)

/-- Linear growth and Lipschitz continuity of `supportGauge K`. -/
theorem supportGauge_lipschitz {n : ℕ} (K : YieldSet n) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ M : SymDevMatrix n, supportGauge K M ≤ R * ‖M‖) ∧
      (∀ M₁ M₂ : SymDevMatrix n, |supportGauge K M₁ - supportGauge K M₂| ≤ R * ‖M₁ - M₂‖) := by
  obtain ⟨R₀, hR₀⟩ := K.isBounded'.subset_closedBall (0 : SymDevMatrix n)
  let R : ℝ := max R₀ 0
  have hbound : ∀ N ∈ K, ‖N‖ ≤ R := fun N hN ↦
    (mem_closedBall_zero_iff.mp (hR₀ hN)).trans (le_max_left R₀ 0)
  have hlin : ∀ M : SymDevMatrix n, supportGauge K M ≤ R * ‖M‖ := fun M ↦
    supportGauge_le_of_forall K M fun N hN ↦
      (le_abs_self _).trans ((abs_real_inner_le_norm M N).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hbound N hN) (norm_nonneg M)))
  refine ⟨R, le_max_right R₀ 0, hlin, fun M₁ M₂ ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have htri : supportGauge K M₁ ≤ supportGauge K (M₁ - M₂) + supportGauge K M₂ := by
      simpa only [sub_add_cancel] using supportGauge_add_le K (M₁ - M₂) M₂
    linarith [hlin (M₁ - M₂)]
  · have htri : supportGauge K M₂ ≤ supportGauge K (M₂ - M₁) + supportGauge K M₁ := by
      simpa only [sub_add_cancel] using supportGauge_add_le K (M₂ - M₁) M₁
    have h1 := hlin (M₂ - M₁)
    rw [norm_sub_rev] at h1
    linarith

/-- Continuity of `supportGauge K`. -/
theorem continuous_supportGauge {n : ℕ} (K : YieldSet n) : Continuous (supportGauge K) := by
  obtain ⟨R, _, _, hLip⟩ := supportGauge_lipschitz K
  rw [Metric.continuous_iff]
  intro M ε hε
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun M' hM' ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hM'
  calc |supportGauge K M' - supportGauge K M| ≤ R * ‖M' - M‖ := hLip M' M
    _ < (R + 1) * (ε / (R + 1)) := by nlinarith [norm_nonneg (M' - M)]
    _ = ε := by field_simp

/-- Concrete yield set witness: the closed unit Frobenius ball in `SymDevMatrix n`. -/
def unitBallYieldSet (n : ℕ) : YieldSet n where
  carrier := Metric.closedBall (0 : SymDevMatrix n) 1
  nonempty' := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  convex' := convex_closedBall (0 : SymDevMatrix n) 1
  even' _ hN := by simpa only [mem_closedBall_zero_iff, norm_neg] using hN
  isClosed' := Metric.isClosed_closedBall
  isBounded' := Metric.isBounded_closedBall

/-- For the unit-ball yield set, `supportGauge (unitBallYieldSet n) M = ‖M‖`. -/
@[simp]
theorem supportGauge_unitBallYieldSet (n : ℕ) (M : SymDevMatrix n) :
    supportGauge (unitBallYieldSet n) M = ‖M‖ := by
  by_cases hM : M = 0
  · subst hM; rw [supportGauge_zero, norm_zero]
  · refine le_antisymm
      (supportGauge_le_of_forall (unitBallYieldSet n) M fun N (hN : N ∈ unitBallYieldSet n) ↦ by
        have hN' : ‖N‖ ≤ 1 := by
          change N ∈ Metric.closedBall (0 : SymDevMatrix n) 1 at hN
          rwa [mem_closedBall_zero_iff] at hN
        exact (le_abs_self _).trans ((abs_real_inner_le_norm M N).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN' (norm_nonneg M)))) ?_
    have hnorm_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM
    let N : SymDevMatrix n := ‖M‖⁻¹ • M
    have hN_mem : N ∈ unitBallYieldSet n := by
      change N ∈ Metric.closedBall (0 : SymDevMatrix n) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hN_inner : ⟪M, N⟫_ℝ = ‖M‖ := by
      dsimp only [N]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    exact hN_inner ▸ inner_le_supportGauge (unitBallYieldSet n) M hN_mem

end MatrixAndTensor

/-! ### Section 2: `W^{1,1}` Time Regularity, Sobolev/`L²` Bridges, and System Setup -/

section SystemSetup

/-- `W^{1,1}([0, T]; E)` path regularity: `x'` is interval integrable on `[0, T]` and
`x(t) = x(0) + ∫_0^t x'(s) ds` for every `t ∈ [0, T]`. -/
def HasW11DerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (x x' : ℝ → E) : Prop :=
  IntervalIntegrable x' volume 0 T ∧ ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, x' s

/-- Definitional unfolding of `HasW11DerivOn`. -/
theorem hasW11DerivOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (x x' : ℝ → E) :
    HasW11DerivOn T x x' =
      (IntervalIntegrable x' volume 0 T ∧
        ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, x' s) := by rfl

/-- Constructor for `HasW11DerivOn`. -/
theorem HasW11DerivOn.mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {x x' : ℝ → E} (hint : IntervalIntegrable x' volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, x' s) : HasW11DerivOn T x x' :=
  ⟨hint, heq⟩

/-- Interval integrability of the derivative on `[0, T]` from `HasW11DerivOn`. -/
theorem HasW11DerivOn.intervalIntegrable_base {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {x x' : ℝ → E} (hx : HasW11DerivOn T x x') :
    IntervalIntegrable x' volume 0 T := hx.1

/-- Integral representation on `[0, T]` from `HasW11DerivOn`. -/
theorem HasW11DerivOn.eq_zero_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {x x' : ℝ → E} (hx : HasW11DerivOn T x x')
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t = x 0 + ∫ s in (0 : ℝ)..t, x' s := hx.2 t ht

/-- Constant paths satisfy `HasW11DerivOn` with derivative `0`. -/
theorem hasW11DerivOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (c : E) : HasW11DerivOn T (fun _ ↦ c) (fun _ ↦ 0) :=
  ⟨IntervalIntegrable.zero, fun _ _ ↦ by simp⟩

/-- `HasW11DerivOn` is preserved under a bounded linear map `L : E → F` (specified without
bundled topology instances to avoid `PiLp`/`Submodule` instance diamonds). -/
theorem HasW11DerivOn.comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {x x' : ℝ → E} (L : E → F)
    (hadd : ∀ a b : E, L (a + b) = L a + L b)
    (hsmul : ∀ (c : ℝ) (a : E), L (c • a) = c • L a)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E, ‖L a‖ ≤ C * ‖a‖)
    (hx : HasW11DerivOn T x x') :
    HasW11DerivOn T (fun t ↦ L (x t)) (fun t ↦ L (x' t)) := by
  obtain ⟨C, hC, hle⟩ := hbdd
  let Lc : E →L[ℝ] F :=
    LinearMap.mkContinuous { toFun := L, map_add' := hadd, map_smul' := hsmul } C hle
  refine ⟨⟨Lc.integrable_comp hx.1.1, Lc.integrable_comp hx.1.2⟩, fun t ht ↦ ?_⟩
  change Lc (x t) = Lc (x 0) + ∫ s in (0 : ℝ)..t, Lc (x' s)
  rw [hx.2 t ht, map_add, Lc.intervalIntegral_comp_comm (hx.1.mono_set (by
    rw [uIcc_of_le (ht.1.trans ht.2), uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2))]

/-- `HasW11DerivOn` is preserved under post-composition with a continuous linear map. -/
theorem HasW11DerivOn.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {x x' : ℝ → E} (L : E →L[ℝ] F) (hx : HasW11DerivOn T x x') :
    HasW11DerivOn T (fun t ↦ L (x t)) (fun t ↦ L (x' t)) :=
  hx.comp_linear L (map_add L) (map_smul L) ⟨‖L‖, norm_nonneg L, L.le_opNorm⟩

/-- Interval integrability on subintervals of `[0, T]` for `HasW11DerivOn`. -/
theorem HasW11DerivOn.intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {x x' : ℝ → E} (hx : HasW11DerivOn T x x')
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    IntervalIntegrable x' volume t₁ t₂ :=
  hx.1.mono_set (by rw [uIcc_of_le (ht₁.1.trans ht₁.2)]; exact uIcc_subset_Icc ht₁ ht₂)

/-- Fundamental difference identity on subintervals of `[0, T]` for `HasW11DerivOn`. -/
theorem HasW11DerivOn.sub_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {x x' : ℝ → E} (hx : HasW11DerivOn T x x')
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    x t₂ - x t₁ = ∫ s in t₁..t₂, x' s := by
  have hi₁ := hx.intervalIntegrable (left_mem_Icc.mpr (ht₁.1.trans ht₁.2)) ht₁
  have hi₂ := hx.intervalIntegrable ht₁ ht₂
  rw [hx.2 t₁ ht₁, hx.2 t₂ ht₂, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  abel

/-- Continuity on `[0, T]` for a path with `HasW11DerivOn`. -/
theorem HasW11DerivOn.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {x x' : ℝ → E} (hx : HasW11DerivOn T x x') :
    ContinuousOn x (Icc 0 T) :=
  (continuousOn_const.add (by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hx.1 left_mem_uIcc)).congr
    fun t ht ↦ hx.2 t ht

/-- Integrability on `(t₁, t₂]` of a continuous bilinear pairing `B (x s) (y' s)` when `x` is
continuous on `[t₁, t₂]` and `y'` is integrable on `(t₁, t₂]`. -/
theorem integrable_bilin_continuousOn_left {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {x : ℝ → E₁} {y' : ℝ → E₂} {t₁ t₂ : ℝ}
    (hxc : ContinuousOn x (Icc t₁ t₂))
    (hy' : Integrable y' (volume.restrict (Ioc t₁ t₂))) :
    Integrable (fun s ↦ B (x s) (y' s)) (volume.restrict (Ioc t₁ t₂)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hxc.norm
  refine (hy'.norm.const_mul (‖B‖ * max M 0)).mono'
    (B.continuous₂.comp_aestronglyMeasurable
      ((hxc.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).prodMk
        hy'.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hxs : ‖x s‖ ≤ max M 0 :=
    (hM ⟨s, Ioc_subset_Icc_self hs, rfl⟩).trans (le_max_left M 0)
  rw [Real.norm_eq_abs]
  exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxs (norm_nonneg B)) (norm_nonneg _))

/-- Bilinear product-rule FTC for two `HasW11DerivOn` paths via Fubini on `[t₁, t₂]²`. -/
theorem HasW11DerivOn.bilinear_sub_eq_integral {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {T : ℝ} (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {x x' : ℝ → E₁} {y y' : ℝ → E₂}
    (hx : HasW11DerivOn T x x') (hy : HasW11DerivOn T y y')
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    B (x t₂) (y t₂) - B (x t₁) (y t₁) =
      ∫ s in t₁..t₂, (B (x' s) (y s) + B (x s) (y' s)) := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · have h := this ht₂ ht₁ (le_of_not_ge hle)
    rw [intervalIntegral.integral_symm, ← neg_eq_iff_eq_neg]; linarith
  let ν : Measure ℝ := volume.restrict (Ioc t₁ t₂)
  have hx_int : Integrable x' ν := (hx.intervalIntegrable ht₁ ht₂).1
  have hy_int : Integrable y' ν := (hy.intervalIntegrable ht₁ ht₂).1
  have hsub : ∀ s ∈ Ioc t₁ t₂, s ∈ Icc 0 T := fun s hs ↦ ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ B (x' p.1) (y' p.2)
  have hF_int : Integrable F (ν.prod ν) := by
    refine ((hx_int.norm.const_mul ‖B‖).mul_prod hy_int.norm).mono'
      (B.continuous₂.comp_aestronglyMeasurable
        ((hx_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).prodMk
          (hy_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact B.le_opNorm₂ (x' p.1) (y' p.2)
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hfull : ∫ p, F p ∂(ν.prod ν) = B (x t₂ - x t₁) (y t₂ - y t₁) := by
    rw [integral_prod F hF_int]
    have hinner (r : ℝ) : ∫ s, F (r, s) ∂ν = B (x' r) (y t₂ - y t₁) := by
      dsimp only [F]
      rw [(B (x' r)).integral_comp_comm hy_int, ← intervalIntegral.integral_of_le hle,
        ← hy.sub_eq_integral ht₁ ht₂]
    simp_rw [hinner]
    have houter := (B.flip (y t₂ - y t₁)).integral_comp_comm hx_int
    simp_rw [ContinuousLinearMap.flip_apply] at houter
    rw [houter, ← intervalIntegral.integral_of_le hle, ← hx.sub_eq_integral ht₁ ht₂]
  have htri₁ : ∫ p, S₁.indicator F p ∂(ν.prod ν) = ∫ s in Ioc t₁ t₂, B (x s - x t₁) (y' s) := by
    rw [integral_prod_symm _ (hF_int.indicator hS₁)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have heq_s : (fun r ↦ S₁.indicator F (r, s)) =
        fun r ↦ (B.flip (y' s)) ((Iic s).indicator x' r) := by
      ext r; by_cases hrs : r ≤ s <;> simp [S₁, hrs, F]
    rw [heq_s, (B.flip (y' s)).integral_comp_comm (hx_int.indicator measurableSet_Iic),
      ContinuousLinearMap.flip_apply, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hs.2,
      ← intervalIntegral.integral_of_le hs.1.le, ← hx.sub_eq_integral ht₁ (hsub s hs)]
  have htri₂ : ∫ p, S₁ᶜ.indicator F p ∂(ν.prod ν) = ∫ r in Ioc t₁ t₂, B (x' r) (y r - y t₁) := by
    rw [integral_prod _ (hF_int.indicator hS₁.compl)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have heq_r : (fun s ↦ S₁ᶜ.indicator F (r, s)) =
        fun s ↦ (B (x' r)) ((Iio r).indicator y' s) := by
      ext s
      by_cases hsr : s < r
      · simp [S₁, hsr, not_le.mpr hsr, F]
      · simp [S₁, hsr, not_lt.mp hsr, F]
    have hio : Iio r ∩ Ioc t₁ t₂ = Ioo t₁ r := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]; constructor <;>
        intro ⟨h1, h2⟩ <;> [exact ⟨h2.1, h1⟩; exact ⟨h2, h1, h2.le.trans hr.2⟩]
    rw [heq_r, (B (x' r)).integral_comp_comm (hy_int.indicator measurableSet_Iio),
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hio, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hr.1.le,
      ← hy.sub_eq_integral ht₁ (hsub r hr)]
  have hpart : ∫ p, F p ∂(ν.prod ν) =
      ∫ p, S₁.indicator F p ∂(ν.prod ν) + ∫ p, S₁ᶜ.indicator F p ∂(ν.prod ν) := by
    rw [← integral_add (hF_int.indicator hS₁) (hF_int.indicator hS₁.compl)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      by_cases hp : p ∈ S₁ <;> simp [hp])
  have h1 : B (x t₂ - x t₁) (y t₁) = ∫ s in Ioc t₁ t₂, B (x' s) (y t₁) := by
    rw [hx.sub_eq_integral ht₁ ht₂, intervalIntegral.integral_of_le hle]
    exact ((B.flip (y t₁)).integral_comp_comm hx_int).symm
  have h2 : B (x t₁) (y t₂ - y t₁) = ∫ s in Ioc t₁ t₂, B (x t₁) (y' s) := by
    rw [hy.sub_eq_integral ht₁ ht₂, intervalIntegral.integral_of_le hle]
    exact ((B (x t₁)).integral_comp_comm hy_int).symm
  have hint_a : Integrable (fun s ↦ B (x' s) (y s)) ν :=
    integrable_bilin_continuousOn_left B.flip
      ((hy.continuousOn (ht₁.1.trans ht₁.2)).mono (Icc_subset_Icc ht₁.1 ht₂.2)) hx_int
  have hint_b : Integrable (fun s ↦ B (x s) (y' s)) ν :=
    integrable_bilin_continuousOn_left B
      ((hx.continuousOn (ht₁.1.trans ht₁.2)).mono (Icc_subset_Icc ht₁.1 ht₂.2)) hy_int
  have hint_x₁ : Integrable (fun s ↦ B (x' s) (y t₁)) ν := (B.flip (y t₁)).integrable_comp hx_int
  have hint_y₁ : Integrable (fun s ↦ B (x t₁) (y' s)) ν := (B (x t₁)).integrable_comp hy_int
  have hint_diff₁ : Integrable (fun s ↦ B (x s - x t₁) (y' s)) ν :=
    (hint_b.sub hint_y₁).congr (Filter.Eventually.of_forall fun s ↦ by simp [map_sub])
  have hint_diff₂ : Integrable (fun r ↦ B (x' r) (y r - y t₁)) ν :=
    (hint_a.sub hint_x₁).congr (Filter.Eventually.of_forall fun r ↦ by simp [map_sub])
  rw [intervalIntegral.integral_of_le hle, integral_add hint_a hint_b]
  have halg : B (x t₂) (y t₂) - B (x t₁) (y t₁) =
      B (x t₂ - x t₁) (y t₁) + B (x t₁) (y t₂ - y t₁) + B (x t₂ - x t₁) (y t₂ - y t₁) := by
    simp only [map_sub, sub_apply]; ring
  rw [halg, ← hfull, hpart, htri₁, htri₂, h1, h2]
  have hsum1 : ∫ s, B (x' s) (y t₁) ∂ν + ∫ s, B (x' s) (y s - y t₁) ∂ν =
      ∫ s, B (x' s) (y s) ∂ν :=
    (integral_add hint_x₁ hint_diff₂).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp [map_sub]))
  have hsum2 : ∫ s, B (x t₁) (y' s) ∂ν + ∫ s, B (x s - x t₁) (y' s) ∂ν =
      ∫ s, B (x s) (y' s) ∂ν :=
    (integral_add hint_y₁ hint_diff₁).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp [map_sub]))
  linarith

/-- Vector-valued `L²(Ω; ℝ^n)` space matching the codomain of `TauCeti.PDE.sobolevH1VecValueL`. -/
abbrev VectorL2 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :=
  PiLp 2 (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Plasticity space `P := L²(Ω; ℝ^{n × n}_{dev})` of square-integrable trace-free symmetric
matrix fields on `Ω`. -/
abbrev PlasticitySpace {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :=
  Lp (SymDevMatrix n) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

private def singleMatrixCLM (n : ℕ) (i j : Fin n) : ℝ →L[ℝ] MatrixSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ MatrixSpace.ofFun (fun p : Fin n × Fin n ↦ if p = (i, j) then r else 0)
      map_add' := fun r₁ r₂ ↦ MatrixSpace.ext fun p ↦ by
        change MatrixSpace.ofFun _ p = (MatrixSpace.ofFun _ p) + (MatrixSpace.ofFun _ p)
        simp only [MatrixSpace.ofFun_apply]
        split_ifs <;> simp
      map_smul' := fun c r ↦ MatrixSpace.ext fun p ↦ by
        change MatrixSpace.ofFun _ p = c * (MatrixSpace.ofFun _ p)
        simp only [MatrixSpace.ofFun_apply]
        split_ifs <;> simp }

private def symmPartMatrixCLM (n : ℕ) : MatrixSpace n →L[ℝ] SymMatrix n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟨MatrixSpace.ofFun (fun p : Fin n × Fin n ↦
        (1 / 2 : ℝ) * (A p + A (p.2, p.1))), by
          intro i j; simp only [MatrixSpace.ofFun_apply]; ring⟩
      map_add' := fun A B ↦ Subtype.ext (MatrixSpace.ext fun p ↦ by
        change MatrixSpace.ofFun _ p = MatrixSpace.ofFun _ p + MatrixSpace.ofFun _ p
        simp only [MatrixSpace.ofFun_apply, MatrixSpace.add_apply]; ring)
      map_smul' := fun c A ↦ Subtype.ext (MatrixSpace.ext fun p ↦ by
        change MatrixSpace.ofFun _ p = c * MatrixSpace.ofFun _ p
        simp only [MatrixSpace.ofFun_apply, MatrixSpace.smul_apply]; ring) }

private lemma symmPartMatrixCLM_apply (n : ℕ) (A : MatrixSpace n) (i j : Fin n) :
    ((symmPartMatrixCLM n A : MatrixSpace n) (i, j)) =
      (1 / 2 : ℝ) * (A (i, j) + A (j, i)) := by rfl

private def matrixArrayToLp (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    PiLp 2 (fun _ : Fin n ↦ PiLp 2 (fun _ : Fin n ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))) →L[ℝ]
      Lp (MatrixSpace n) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ∑ i : Fin n, ∑ j : Fin n,
    ((singleMatrixCLM n i j).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
      ((PiLp.proj 2 (fun _ : Fin n ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) j).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ PiLp 2 (fun _ : Fin n ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))) i))

private lemma coeFn_finsetSum_lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E 2 μ] with x hx; rw [Finset.sum_empty, hx]; rfl
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma matrixArrayToLp_apply_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : PiLp 2 (fun _ : Fin n ↦ PiLp 2 (fun _ : Fin n ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ i j : Fin n, (matrixArrayToLp n Ω A x) (i, j) = A i j x := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let term : Fin n × Fin n → Lp (MatrixSpace n) 2 μ := fun p ↦
    (singleMatrixCLM n p.1 p.2).compLpL 2 μ (A p.1 p.2)
  have hsum_lp : matrixArrayToLp n Ω A = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), term p := by
    have h1 : matrixArrayToLp n Ω A = ∑ i : Fin n, ∑ j : Fin n, term (i, j) := by
      simp only [matrixArrayToLp, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply]
      rfl
    rw [h1]
    exact (Finset.sum_product' Finset.univ Finset.univ (fun i j ↦ term (i, j))).symm
  have hae_comp : ∀ p : Fin n × Fin n,
      ∀ᵐ x ∂μ, term p x = singleMatrixCLM n p.1 p.2 (A p.1 p.2 x) :=
    fun p ↦ (singleMatrixCLM n p.1 p.2).coeFn_compLpL (A p.1 p.2)
  rw [hsum_lp]
  filter_upwards [coeFn_finsetSum_lp Finset.univ term, ae_all_iff.mpr hae_comp] with x hx hcomp
  intro i j
  rw [hx]
  have hcoord : ∀ s : Finset (Fin n × Fin n),
      (∑ p ∈ s, term p x) (i, j) = ∑ p ∈ s, if (i, j) = p then A p.1 p.2 x else 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, MatrixSpace.add_apply, ih, Finset.sum_insert ha, hcomp a]
      simp [singleMatrixCLM]
  rw [hcoord, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp; simp [Ne.symm hp]
  · intro hmem; exact (hmem (Finset.mem_univ (i, j))).elim

/-- Symmetric strain operator `ε : H¹(Ω; ℝ^n) →L[ℝ] L²(Ω; SymMatrix n)`, isometric to
`TauCeti.PDE.sobolevSymmStrainL`. -/
def symmStrainLp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp (SymMatrix n) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((symmPartMatrixCLM n).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
    ((matrixArrayToLp n Ω).comp TauCeti.PDE.sobolevSymmStrainL)

/-- Almost everywhere on `Ω`, the `(i, j)` entry of `symmStrainLp Ω u x` agrees with
`sobolevSymmStrainL u i j x`. -/
theorem symmStrainLp_apply_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ i j : Fin n, ((symmStrainLp Ω u x : MatrixSpace n) (i, j)) =
        TauCeti.PDE.sobolevSymmStrainL u i j x := by
  filter_upwards [(symmPartMatrixCLM n).coeFn_compLpL
      (matrixArrayToLp n Ω (TauCeti.PDE.sobolevSymmStrainL u)),
    matrixArrayToLp_apply_ae Ω (TauCeti.PDE.sobolevSymmStrainL u)] with x hx1 hx2
  intro i j
  have h1 : symmStrainLp Ω u x =
      symmPartMatrixCLM n (matrixArrayToLp n Ω (TauCeti.PDE.sobolevSymmStrainL u) x) := hx1
  have hsymm : TauCeti.PDE.sobolevSymmStrainL u j i x =
      TauCeti.PDE.sobolevSymmStrainL u i j x := by
    rw [TauCeti.PDE.sobolevSymmStrainL_symm]
  rw [h1, symmPartMatrixCLM_apply, hx2 i j, hx2 j i, hsymm]; ring

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hadd_int : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) μ := ha_int.add hs_int
    refine ⟨hadd_int.congr (Filter.Eventually.of_forall fun x ↦ ?_), ?_⟩
    · exact (Finset.sum_insert ha (f := fun i ↦ f i x)).symm
    · calc ∫ x, (∑ i ∈ insert a s, f i x) ∂μ
          = ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Finset.sum_insert ha)
        _ = ∫ x, f a x ∂μ + ∫ x, (∑ i ∈ s, f i x) ∂μ := integral_add ha_int hs_int
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by rw [hs_eq, Finset.sum_insert ha]

private lemma inner_piLp2_lp2_eq_integral {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α)
    (A B : PiLp 2 (fun _ : Fin n ↦ PiLp 2 (fun _ : Fin n ↦ Lp ℝ 2 μ))) :
    ⟪A, B⟫_ℝ = ∫ x, ∑ i : Fin n, ∑ j : Fin n, A i j x * B i j x ∂μ := by
  let f : Fin n → Fin n → α → ℝ := fun i j x ↦ A i j x * B i j x
  let g : Fin n → α → ℝ := fun i x ↦ ∑ j : Fin n, f i j x
  have hint : ∀ i j : Fin n, Integrable (f i j) μ := fun i j ↦
    (L2.integrable_inner (A i j) (B i j)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [f]; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have hrow : ∀ i : Fin n,
      Integrable (g i) μ ∧ ∫ x, g i x ∂μ = ∑ j : Fin n, ∫ x, f i j x ∂μ := fun i ↦
    integrable_and_integral_finset_sum Finset.univ (fun j ↦ f i j) fun j _ ↦ hint i j
  have htot := integrable_and_integral_finset_sum Finset.univ g fun i _ ↦ (hrow i).1
  rw [htot.2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hrow i).2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [f]; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- `symmStrainLp` preserves inner products relative to `TauCeti.PDE.sobolevSymmStrainL`. -/
theorem inner_symmStrainLp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    ⟪symmStrainLp Ω u, symmStrainLp Ω v⟫_ℝ =
      ⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL v⟫_ℝ := by
  rw [L2.inner_def,
    inner_piLp2_lp2_eq_integral (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)]
  refine integral_congr_ae ?_
  filter_upwards [symmStrainLp_apply_ae Ω u, symmStrainLp_apply_ae Ω v] with x hu hv
  rw [real_inner_comm, SymMatrix.inner_eq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hu i j, hv i j, mul_comm]

/-- `symmStrainLp` is isometric to `TauCeti.PDE.sobolevSymmStrainL`. -/
theorem norm_symmStrainLp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖symmStrainLp Ω u‖ = ‖TauCeti.PDE.sobolevSymmStrainL u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact inner_symmStrainLp Ω u u

/-- Additivity of `symmStrainLp`. -/
theorem symmStrainLp_add {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    symmStrainLp Ω (u + v) = symmStrainLp Ω u + symmStrainLp Ω v := by
  convert _root_.map_add (symmStrainLp Ω) u v

/-- Subtraction for `symmStrainLp`. -/
theorem symmStrainLp_sub {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    symmStrainLp Ω (u - v) = symmStrainLp Ω u - symmStrainLp Ω v := by
  convert _root_.map_sub (symmStrainLp Ω) u v

/-- Homogeneity of `symmStrainLp`. -/
theorem symmStrainLp_smul {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    symmStrainLp Ω (c • u) = c • symmStrainLp Ω u := by
  convert _root_.map_smul (symmStrainLp Ω) c u

/-- Canonical isometric embedding `L²(Ω; ℝ^{n × n}_{dev}) →L[ℝ] L²(Ω; ℝ^{n × n}_{sym})`. -/
def toSymMatrixLp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    PlasticitySpace Ω →L[ℝ]
      Lp (SymMatrix n) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (symDevSubmodule n).subtypeL.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

/-- Almost-everywhere evaluation of `toSymMatrixLp`. -/
theorem toSymMatrixLp_apply_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : PlasticitySpace Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      toSymMatrixLp Ω p x = (p x : SymMatrix n) :=
  (symDevSubmodule n).subtypeL.coeFn_compLpL p

/-- `toSymMatrixLp` preserves `L²` inner products. -/
theorem inner_toSymMatrixLp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p q : PlasticitySpace Ω) :
    ⟪toSymMatrixLp Ω p, toSymMatrixLp Ω q⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toSymMatrixLp_apply_ae Ω p, toSymMatrixLp_apply_ae Ω q] with x hp hq
  rw [hp, hq]; rfl

/-- `toSymMatrixLp` is a linear isometry. -/
theorem norm_toSymMatrixLp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : PlasticitySpace Ω) :
    ‖toSymMatrixLp Ω p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact inner_toSymMatrixLp Ω p p

/-- Additivity of `toSymMatrixLp`. -/
theorem toSymMatrixLp_add {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p q : PlasticitySpace Ω) :
    toSymMatrixLp Ω (p + q) = toSymMatrixLp Ω p + toSymMatrixLp Ω q := by
  convert _root_.map_add (toSymMatrixLp Ω) p q

/-- Subtraction for `toSymMatrixLp`. -/
theorem toSymMatrixLp_sub {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p q : PlasticitySpace Ω) :
    toSymMatrixLp Ω (p - q) = toSymMatrixLp Ω p - toSymMatrixLp Ω q := by
  convert _root_.map_sub (toSymMatrixLp Ω) p q

/-- Homogeneity of `toSymMatrixLp`. -/
theorem toSymMatrixLp_smul {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (p : PlasticitySpace Ω) :
    toSymMatrixLp Ω (c • p) = c • toSymMatrixLp Ω p := by
  convert _root_.map_smul (toSymMatrixLp Ω) c p

/-- A constrained rate-independent elasto-plastic system `(Ω, Γ, T, ℂ, K, f, g, I)`. -/
structure ElastoPlasticSystem (n : ℕ) where
  /-- Positive spatial dimension. -/
  hn : 0 < n
  /-- Spatial domain `Ω ⊂ ℝ^n`. -/
  Ω : Opens (EuclideanSpace ℝ (Fin n))
  /-- Bounded Lipschitz regularity of `Ω`. -/
  hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))
  /-- Connectedness of `Ω`. -/
  hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n)))
  /-- Dirichlet boundary part `Γ ⊆ ∂Ω`. -/
  Γ : Set (EuclideanSpace ℝ (Fin n))
  /-- Relative openness of `Γ` in `∂Ω`. -/
  hΓ_rel : ∃ U, IsOpen U ∧ Γ = U ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
  /-- Positive `(n - 1)`-dimensional surface measure of `Γ`. -/
  hΓ_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))) Γ
  /-- Time horizon `T > 0`. -/
  T : ℝ
  /-- Strict positivity of `T`. -/
  hT : 0 < T
  /-- Elasticity tensor `ℂ`. -/
  C : ElasticityTensor n
  /-- Yield set `K`. -/
  K : YieldSet n
  /-- Body force `f : [0, T] → L²(Ω; ℝ^n)`. -/
  f : ℝ → VectorL2 Ω
  /-- Time derivative `f'` of the body force. -/
  f' : ℝ → VectorL2 Ω
  /-- `W^{1,1}` time regularity of `f`. -/
  hf : HasW11DerivOn T f f'
  /-- Prescribed boundary displacement `g : [0, T] → H¹(Ω; ℝ^n)`. -/
  g : ℝ → TauCeti.PDE.SobolevH1Vec Ω
  /-- Time derivative `g'` of the prescribed boundary displacement. -/
  g' : ℝ → TauCeti.PDE.SobolevH1Vec Ω
  /-- `W^{1,1}` time regularity of `g`. -/
  hg : HasW11DerivOn T g g'
  /-- Set of admissible plastic increments `I ⊆ L²(Ω; ℝ^{n × n}_{dev})`. -/
  I : Set (PlasticitySpace Ω)
  /-- `0` is an admissible plastic increment. -/
  hI_zero : (0 : PlasticitySpace Ω) ∈ I

/-- Boundedness of the spatial domain of an `ElastoPlasticSystem`. -/
theorem ElastoPlasticSystem.isBounded {n : ℕ} (S : ElastoPlasticSystem n) :
    IsBounded (S.Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (MeasureTheory.isBoundedLipschitzDomain_iff.mp S.hΩ).1

/-- Finiteness of Lebesgue volume of `S.Ω`. -/
theorem ElastoPlasticSystem.volume_lt_top {n : ℕ} (S : ElastoPlasticSystem n) :
    volume (S.Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
  S.isBounded.measure_lt_top

/-- `IsFiniteMeasure` instance for `volume.restrict S.Ω`. -/
theorem ElastoPlasticSystem.isFiniteMeasure {n : ℕ} (S : ElastoPlasticSystem n) :
    IsFiniteMeasure (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact S.volume_lt_top⟩

/-- Measurability of the Dirichlet boundary part `S.Γ`. -/
theorem ElastoPlasticSystem.measurableSet_dirichlet {n : ℕ} (S : ElastoPlasticSystem n) :
    MeasurableSet S.Γ := by
  obtain ⟨U, hU, hΓ⟩ := S.hΓ_rel
  rw [hΓ]
  exact hU.measurableSet.inter isClosed_frontier.measurableSet

/-- Inclusion `S.Γ ⊆ ∂S.Ω`. -/
theorem ElastoPlasticSystem.dirichlet_subset_frontier {n : ℕ} (S : ElastoPlasticSystem n) :
    S.Γ ⊆ frontier (S.Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨U, _, hΓ⟩ := S.hΓ_rel
  rw [hΓ]
  exact inter_subset_right

end SystemSetup

end Papers.arxiv_2609_37584.ElastoPlasticity
