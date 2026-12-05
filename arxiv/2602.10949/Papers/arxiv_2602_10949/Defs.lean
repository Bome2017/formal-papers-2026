module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Definitions, Measure Assumptions, Ray Space, and Initialization Parameters

Foundational definitions, measure assumptions, ray-space dynamics, and initialization constants
for Constantin Kogler, Tassilo Schwarz, and Samuel Kittle, *Optimal Initialization in Depth:
Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU Networks* (`arXiv:2602.10949v2`),
formalized under standard Lean axioms.

- **Main declarations**: `leakyReLU`, `relu`, `genLeakyReLU`, `applyActivation`, `matAct`,
  `matrixPathMeasure`, `networkActivation`, `linearMatrixWalk`, `euclidOpNorm`, `matrixNormMax`,
  `HasEntryDensities`, `EntryDensityAssumptions`, `gaussianMatrixMeasure`, `uniformMatrixMeasure`,
  `iidGaussianMatrixMeasure`, `scaledOrthogonalSet`, `scaledOrthogonalHaar`,
  `OrthogonalDensityAssumptions`, `IsLeftHaarMeasure`, `haar_exists_unique_and_compact_iff`,
  `IsHaarAbsolutelyContinuous`, `radonNikodym_haar_ennreal`, `radonNikodym_haar_integrable`,
  `not_radonNikodym_haar_integrable_infinite`, `PosHomMap`, `RaySpace`, `homCocycle`,
  `sphereHomeomorphRaySpace`, `genLeakyReLUPosHom`, `lyapunovIntegralGen`, `lyapunovIntegral`,
  `heStdDev`, `asymptoticConst`, `sigmaCrit`, `etaCrit`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{LeakyReLUDef}`,
  `\label{sigmacrit}`.
- **Formalization note**: In `\label{RadonNikodym}` (`LLNandCLTProof.tex:42`,
  `arXiv:2602.10949v2`), an `L¹(G, m_G)` density requires finiteness of `μ`
  (`radonNikodym_haar_integrable`); on `G = ℝˣ` with `μ = m_G = Measure.haar`, no integrable
  density exists (`not_radonNikodym_haar_integrable_infinite`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal Matrix

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ
local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Activations and Random Neural Network Dynamics -/

/-- Leaky ReLU scalar activation `max x (α * x)` with slope parameter `α : ℝ`. -/
@[expose] def leakyReLU (α x : ℝ) : ℝ := max x (α * x)
theorem leakyReLU_def (α : ℝ) : leakyReLU α = fun x ↦ max x (α * x) := rfl
@[simp, grind =] theorem leakyReLU_apply (α x : ℝ) : leakyReLU α x = max x (α * x) := rfl
/-- Standard ReLU scalar activation `max x 0`. -/
@[expose] def relu (x : ℝ) : ℝ := max x 0
theorem relu_def : relu = fun x ↦ max x 0 := rfl
@[simp, grind =] theorem relu_apply (x : ℝ) : relu x = max x 0 := rfl
/-- Generalized Leaky ReLU scalar activation `max (α₁ * x) (α₂ * x)`. -/
@[expose] def genLeakyReLU (α₁ α₂ x : ℝ) : ℝ := max (α₁ * x) (α₂ * x)
theorem genLeakyReLU_def (α₁ α₂ : ℝ) : genLeakyReLU α₁ α₂ = fun x ↦ max (α₁ * x) (α₂ * x) := rfl
@[simp, grind =] theorem genLeakyReLU_apply (α₁ α₂ x : ℝ) :
    genLeakyReLU α₁ α₂ x = max (α₁ * x) (α₂ * x) := rfl
theorem leakyReLU_eq_genLeakyReLU (α : ℝ) : leakyReLU α = genLeakyReLU 1 α := by ext x; simp
theorem genLeakyReLU_zero (α₁ α₂ : ℝ) : genLeakyReLU α₁ α₂ 0 = 0 := by simp
theorem continuous_genLeakyReLU (α₁ α₂ : ℝ) : Continuous (genLeakyReLU α₁ α₂) :=
  (continuous_const.mul continuous_id).max (continuous_const.mul continuous_id)
theorem genLeakyReLU_mul_of_pos (α₁ α₂ : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    genLeakyReLU α₁ α₂ (c * x) = c * genLeakyReLU α₁ α₂ x := by
  simp only [genLeakyReLU_apply, mul_max_of_nonneg _ _ hc.le]; ring_nf
theorem abs_genLeakyReLU_bounds (α₁ α₂ x : ℝ) : min |α₁| |α₂| * |x| ≤ |genLeakyReLU α₁ α₂ x| ∧
    |genLeakyReLU α₁ α₂ x| ≤ max |α₁| |α₂| * |x| := by
  simp only [genLeakyReLU_apply]
  rcases max_choice (α₁ * x) (α₂ * x) with h | h <;> rw [h, abs_mul]
  · exact ⟨by gcongr; exact min_le_left _ _, by gcongr; exact le_max_left _ _⟩
  · exact ⟨by gcongr; exact min_le_right _ _, by gcongr; exact le_max_right _ _⟩
theorem abs_genLeakyReLU_sub_le (α₁ α₂ x y : ℝ) :
    |genLeakyReLU α₁ α₂ x - genLeakyReLU α₁ α₂ y| ≤ max |α₁| |α₂| * |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans_eq ?_; simp only [← mul_sub, abs_mul]
  exact (max_mul_of_nonneg |α₁| |α₂| (abs_nonneg (x - y))).symm
theorem genLeakyReLU_eq_zero_iff {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (x : ℝ) :
    genLeakyReLU α₁ α₂ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := (abs_genLeakyReLU_bounds α₁ α₂ x).1; rw [h, abs_zero] at hle
  exact abs_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hle (lt_min (abs_pos.mpr h₁) (abs_pos.mpr h₂))) (abs_nonneg x))
/-- Componentwise application of `φ : ℝ → ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def applyActivation {d : ℕ} (φ : ℝ → ℝ) (v : Euc[d]) : Euc[d] :=
  WithLp.toLp 2 fun i ↦ φ (v.ofLp i)
theorem applyActivation_def {d : ℕ} (φ : ℝ → ℝ) :
    applyActivation (d := d) φ = fun v ↦ WithLp.toLp 2 (fun i ↦ φ (v.ofLp i)) := rfl
@[simp, grind =] theorem applyActivation_ofLp {d : ℕ} (φ : ℝ → ℝ) (v : Euc[d]) (i : Fin d) :
    (applyActivation φ v).ofLp i = φ (v.ofLp i) := rfl
@[simp] theorem applyActivation_id {d : ℕ} (v : Euc[d]) : applyActivation id v = v := rfl
theorem applyActivation_smul_of_pos {d : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ c : ℝ, 0 < c → ∀ x : ℝ, φ (c * x) = c * φ x) {c : ℝ} (hc : 0 < c) (v : Euc[d]) :
    applyActivation φ (c • v) = c • applyActivation φ v := by ext i; exact hφ c hc (v.ofLp i)
theorem applyActivation_genLeakyReLU_smul_of_pos {d : ℕ} (α₁ α₂ : ℝ) {c : ℝ} (hc : 0 < c)
    (v : Euc[d]) : applyActivation (genLeakyReLU α₁ α₂) (c • v) =
      c • applyActivation (genLeakyReLU α₁ α₂) v :=
  applyActivation_smul_of_pos (fun _ hc' x ↦ genLeakyReLU_mul_of_pos α₁ α₂ hc' x) hc v
theorem continuous_applyActivation {d : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (applyActivation (d := d) φ) := (PiLp.continuous_toLp 2 _).comp
  (continuous_pi fun i ↦ hφ.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))
theorem norm_applyActivation_genLeakyReLU_bounds {d : ℕ} (α₁ α₂ : ℝ) (v : Euc[d]) :
    min |α₁| |α₂| * ‖v‖ ≤ ‖applyActivation (genLeakyReLU α₁ α₂) v‖ ∧
      ‖applyActivation (genLeakyReLU α₁ α₂) v‖ ≤ max |α₁| |α₂| * ‖v‖ := by
  constructor
  · refine (sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg v)) (norm_nonneg _)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [Real.norm_eq_abs, applyActivation_ofLp,
      ← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _))
        (abs_genLeakyReLU_bounds α₁ α₂ (v.ofLp i)).1 2
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg v))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [Real.norm_eq_abs, applyActivation_ofLp,
      ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_genLeakyReLU_bounds α₁ α₂ (v.ofLp i)).2 2
theorem norm_applyActivation_genLeakyReLU_sub_le {d : ℕ} (α₁ α₂ : ℝ) (u v : Euc[d]) :
    ‖applyActivation (genLeakyReLU α₁ α₂) u - applyActivation (genLeakyReLU α₁ α₂) v‖ ≤
      max |α₁| |α₂| * ‖u - v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖genLeakyReLU α₁ α₂ (u.ofLp i) - genLeakyReLU α₁ α₂ (v.ofLp i)‖ ^ 2 ≤
    max |α₁| |α₂| ^ 2 * ‖u.ofLp i - v.ofLp i‖ ^ 2
  simpa only [Real.norm_eq_abs, ← mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_genLeakyReLU_sub_le α₁ α₂ (u.ofLp i) (v.ofLp i)) 2
theorem applyActivation_ne_zero_iff {d : ℕ} {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (v : Euc[d]) :
    applyActivation (genLeakyReLU α₁ α₂) v ≠ 0 ↔ v ≠ 0 := by
  rw [not_iff_not]; refine ⟨fun hv ↦ ?_, fun hv ↦ by subst hv; ext i; simp⟩; ext i
  exact (genLeakyReLU_eq_zero_iff h₁ h₂ _).mp (by simpa using congrArg (fun x ↦ x.ofLp i) hv)
/-- Action of a `d × d` real matrix on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def matAct {d : ℕ} (W : Mat[d]) (x : Euc[d]) : Euc[d] := Matrix.toEuclideanLin W x
theorem matAct_def {d : ℕ} (W : Mat[d]) : matAct W = Matrix.toEuclideanLin W := rfl
@[simp, grind =] theorem matAct_apply {d : ℕ} (W : Mat[d]) (x : Euc[d]) :
    matAct W x = Matrix.toEuclideanLin W x := rfl
theorem matAct_one {d : ℕ} (x : Euc[d]) : matAct (1 : Mat[d]) x = x := by simp
theorem matAct_mul {d : ℕ} (W₁ W₂ : Mat[d]) (x : Euc[d]) :
    matAct (W₁ * W₂) x = matAct W₁ (matAct W₂ x) := by ext i; simp [Matrix.mulVec_mulVec]
theorem matAct_smul {d : ℕ} (W : Mat[d]) (c : ℝ) (x : Euc[d]) :
    matAct W (c • x) = c • matAct W x := (Matrix.toEuclideanLin W).map_smul c x
/-- Path-space product measure `μ^ℕ` on sequences of `d × d` real weight matrices. -/
@[expose] def matrixPathMeasure {d : ℕ} (μ : Measure Mat[d]) : Measure (ℕ → Mat[d]) :=
  Measure.infinitePi fun _ ↦ μ
theorem matrixPathMeasure_def {d : ℕ} (μ : Measure Mat[d]) :
    matrixPathMeasure μ = Measure.infinitePi fun _ ↦ μ := rfl
/-- `matrixPathMeasure μ` is a probability measure whenever `μ` is a probability measure. -/
scoped instance instIsProbabilityMeasureMatrixPathMeasure {d : ℕ} (μ : Measure Mat[d])
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (matrixPathMeasure μ) := by
  rw [matrixPathMeasure_def]; infer_instance
/-- Recursive layer activation sequence of an unbiased network (`ω 0` acts at layer `1`). -/
@[expose] def networkActivation {d : ℕ} (φ : ℝ → ℝ) (x₀ : Euc[d]) (ω : ℕ → Mat[d]) : ℕ → Euc[d]
  | 0 => x₀ | l + 1 => applyActivation φ (matAct (ω l) (networkActivation φ x₀ ω l))
@[simp, grind =] theorem networkActivation_zero {d : ℕ} (φ : ℝ → ℝ) (x₀ : Euc[d])
    (ω : ℕ → Mat[d]) : networkActivation φ x₀ ω 0 = x₀ := rfl
@[simp, grind =] theorem networkActivation_succ {d : ℕ} (φ : ℝ → ℝ) (x₀ : Euc[d])
    (ω : ℕ → Mat[d]) (l : ℕ) : networkActivation φ x₀ ω (l + 1) =
      applyActivation φ (matAct (ω l) (networkActivation φ x₀ ω l)) := rfl
/-- Left-multiplied matrix prefix product `ω (l - 1) * ⋯ * ω 0`. -/
@[expose] def matrixPrefixProd {d : ℕ} (ω : ℕ → Mat[d]) : ℕ → Mat[d]
  | 0 => 1 | l + 1 => ω l * matrixPrefixProd ω l
/-- Linear random matrix walk `Y_l = W_l ⋯ W_1 x₀` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def linearMatrixWalk {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → Mat[d]) (l : ℕ) : Euc[d] :=
  matAct (matrixPrefixProd ω l) x₀
theorem linearMatrixWalk_def {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → Mat[d]) :
    linearMatrixWalk x₀ ω = fun l ↦ matAct (matrixPrefixProd ω l) x₀ := rfl
@[simp, grind =] theorem linearMatrixWalk_apply {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → Mat[d]) (l : ℕ) :
    linearMatrixWalk x₀ ω l = matAct (matrixPrefixProd ω l) x₀ := rfl
theorem networkActivation_id_eq_linearMatrixWalk {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → Mat[d]) (l : ℕ) :
    networkActivation id x₀ ω l = linearMatrixWalk x₀ ω l := by
  induction l with | zero => simp [matrixPrefixProd] | succ _ ih => simp [ih, matrixPrefixProd]
/-- Euclidean operator norm of a `d × d` real matrix acting on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclidOpNorm {d : ℕ} (W : Mat[d]) : ℝ :=
  ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖
theorem euclidOpNorm_def {d : ℕ} (W : Mat[d]) :
    euclidOpNorm W = ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖ := rfl
private lemma euclidOpNorm_eq_norm_clm {d : ℕ} (W : Mat[d]) :
    euclidOpNorm W = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) W‖ := by
  rw [euclidOpNorm_def]; congr 1
theorem euclidOpNorm_nonneg {d : ℕ} (W : Mat[d]) : 0 ≤ euclidOpNorm W := norm_nonneg _
theorem norm_matAct_le {d : ℕ} (W : Mat[d]) (x : Euc[d]) : ‖matAct W x‖ ≤ euclidOpNorm W * ‖x‖ :=
  ((Matrix.toEuclideanLin W).toContinuousLinearMap).le_opNorm x
theorem euclidOpNorm_mul_le {d : ℕ} (W₁ W₂ : Mat[d]) :
    euclidOpNorm (W₁ * W₂) ≤ euclidOpNorm W₁ * euclidOpNorm W₂ := by
  have hcomp : (Matrix.toEuclideanLin (W₁ * W₂)).toContinuousLinearMap =
      ((Matrix.toEuclideanLin W₁).toContinuousLinearMap).comp
        ((Matrix.toEuclideanLin W₂).toContinuousLinearMap) := by
    ext x i; exact congrArg (fun v : Euc[d] ↦ v.ofLp i) (matAct_mul W₁ W₂ x)
  rw [euclidOpNorm_def, hcomp]; exact ContinuousLinearMap.opNorm_comp_le _ _
private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] : Nontrivial Euc[d] :=
  ⟨0, WithLp.toLp 2 fun _ ↦ 1,
    fun h ↦ zero_ne_one (congrArg (fun v ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)⟩
@[simp] theorem euclidOpNorm_one {d : ℕ} [NeZero d] : euclidOpNorm (1 : Mat[d]) = 1 := by
  have _ : Nontrivial Euc[d] := nontrivial_euclideanSpace_of_neZero d
  have hid : (Matrix.toEuclideanLin (1 : Mat[d])).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ Euc[d] := by
    ext x i; exact congrArg (fun v : Euc[d] ↦ v.ofLp i) (matAct_one x)
  rw [euclidOpNorm_def, hid, ContinuousLinearMap.norm_id]
theorem continuous_euclidOpNorm {d : ℕ} : Continuous (euclidOpNorm (d := d)) := by
  change Continuous fun W : Mat[d] ↦ euclidOpNorm W; simp_rw [euclidOpNorm_eq_norm_clm]
  exact continuous_norm.comp (Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ))
/-- Bidirectional Euclidean operator norm `N(W) = max ‖W‖ ‖W⁻¹‖` on `GL_d(ℝ)`. -/
@[expose] def matrixNormMax {d : ℕ} (W : GLMat[d]) : ℝ :=
  max (euclidOpNorm (W : Mat[d])) (euclidOpNorm ((W⁻¹ : GLMat[d]) : Mat[d]))
theorem matrixNormMax_def {d : ℕ} (W : GLMat[d]) : matrixNormMax W =
    max (euclidOpNorm (W : Mat[d])) (euclidOpNorm ((W⁻¹ : GLMat[d]) : Mat[d])) := rfl
theorem one_le_matrixNormMax {d : ℕ} [NeZero d] (W : GLMat[d]) : 1 ≤ matrixNormMax W := by
  have h0 : 0 ≤ matrixNormMax W := (euclidOpNorm_nonneg _).trans (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ matrixNormMax W * matrixNormMax W := calc
    (1 : ℝ) = euclidOpNorm (W.1 * W⁻¹.1) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, euclidOpNorm_one]
    _ ≤ matrixNormMax W * matrixNormMax W := (euclidOpNorm_mul_le _ _).trans
          (mul_le_mul (le_max_left _ _) (le_max_right _ _) (euclidOpNorm_nonneg _) h0)
  nlinarith
theorem log_matrixNormMax_nonneg {d : ℕ} [NeZero d] (W : GLMat[d]) :
    0 ≤ Real.log (matrixNormMax W) := Real.log_nonneg (one_le_matrixNormMax W)
theorem matAct_generalLinearGroup_ne_zero {d : ℕ} (W : GLMat[d]) {x : Euc[d]} (hx : x ≠ 0) :
    matAct (W : Mat[d]) x ≠ 0 := fun h0 ↦ hx <| by
  have hinv := congrArg (matAct W⁻¹.1) h0
  rw [← matAct_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matAct_one] at hinv
  simpa using hinv
/-- Logarithmic distortion bound `|log (‖W x‖ / ‖x‖)| ≤ log N(W)` for `W ∈ GL_d(ℝ)`, `x ≠ 0`. -/
theorem abs_log_norm_matAct_div_le {d : ℕ} (W : GLMat[d]) {x : Euc[d]} (hx : x ≠ 0) :
    |Real.log (‖matAct (W : Mat[d]) x‖ / ‖x‖)| ≤ Real.log (matrixNormMax W) := by
  have _ : NeZero d := ⟨by rintro rfl; exact hx (Subsingleton.elim _ _)⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hWx : 0 < ‖matAct W.1 x‖ := norm_pos_iff.mpr (matAct_generalLinearGroup_ne_zero W hx)
  have hN : 0 < matrixNormMax W := zero_lt_one.trans_le (one_le_matrixNormMax W)
  have hup : ‖matAct W.1 x‖ / ‖x‖ ≤ matrixNormMax W := (div_le_iff₀ hxpos).mpr
    ((norm_matAct_le _ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le))
  have hlo : (matrixNormMax W)⁻¹ ≤ ‖matAct W.1 x‖ / ‖x‖ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hN hxpos, one_mul, mul_comm]
    calc ‖x‖ = ‖matAct W⁻¹.1 (matAct W.1 x)‖ := by
            rw [← matAct_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matAct_one]
      _ ≤ matrixNormMax W * ‖matAct W.1 x‖ := (norm_matAct_le _ _).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hWx.le)
  rw [abs_le, ← Real.log_inv]
  exact ⟨Real.log_le_log (inv_pos.mpr hN) hlo, Real.log_le_log (div_pos hWx hxpos) hup⟩

/-! ### 2. Entrywise and Scaled-Orthogonal Measure Assumptions -/

private def prodToMatrixMeasurableEquiv (d : ℕ) : (Fin d × Fin d → ℝ) ≃ᵐ Mat[d] where
  toFun f := Matrix.of fun i j ↦ f (i, j); invFun W p := W p.1 p.2
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  measurable_invFun := Measurable.of_eval fun p ↦ Matrix.measurable_apply (i := p.1) (j := p.2)
private lemma volume_preserving_prodToMatrixMeasurableEquiv (d : ℕ) :
    MeasurePreserving (prodToMatrixMeasurableEquiv d)
      (Measure.pi fun _ : Fin d × Fin d ↦ (volume : Measure ℝ)) (volume : Measure Mat[d]) := by
  let e : (Fin d × Fin d) ≃ (Σ _ : Fin d, Fin d) := (Equiv.sigmaEquivProd (Fin d) (Fin d)).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin d, Fin d) ↦ (volume : Measure ℝ)) e
  have h2 :=
    TauCeti.measurePreserving_piCurry (fun _ : Fin d ↦ fun _ : Fin d ↦ (volume : Measure ℝ))
  have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ
  simp only [volume_pi] at h3
  refine ((h3.comp h2).comp h1).congr (prodToMatrixMeasurableEquiv d).measurable
    (Filter.Eventually.of_forall fun f ↦ ?_)
  ext i j; simp only [Function.comp_apply, prodToMatrixMeasurableEquiv, MeasurableEquiv.coe_mk,
    Matrix.of_apply, Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry, Sigma.curry, e]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin d, Fin d) ↦ ℝ) e f ⟨i, j⟩).symm
/-- Independent matrix entries with measurable nonnegative unit-integral Lebesgue densities. -/
@[expose] def HasEntryDensities (d : ℕ) (μ : Measure Mat[d]) (p : Fin d → Fin d → ℝ → ℝ) : Prop :=
  (∀ i j, Measurable (p i j) ∧ (∀ u, 0 ≤ p i j u) ∧ ∫ u, p i j u = 1) ∧
    μ = (Measure.pi fun ij : Fin d × Fin d ↦
          volume.withDensity (fun u ↦ ENNReal.ofReal (p ij.1 ij.2 u))).map
        (fun f ↦ Matrix.of fun i j ↦ f (i, j))
theorem hasEntryDensities_iff (d : ℕ) (μ : Measure Mat[d])
    (p : Fin d → Fin d → ℝ → ℝ) : HasEntryDensities d μ p ↔
      (∀ i j, Measurable (p i j) ∧ (∀ u, 0 ≤ p i j u) ∧ ∫ u, p i j u = 1) ∧
        μ = (Measure.pi fun ij : Fin d × Fin d ↦
              volume.withDensity (fun u ↦ ENNReal.ofReal (p ij.1 ij.2 u))).map
            (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := Iff.rfl
/-- Entrywise bounded densities, finite second moments, and local positivity near `0`
(`Assumption \ref{MeasureAssumptions}`, `main.tex:266-276`). -/
@[expose] def EntryDensityAssumptions (d : ℕ) (μ : Measure Mat[d]) : Prop :=
  ∃ p : Fin d → Fin d → ℝ → ℝ, HasEntryDensities d μ p ∧
    (∀ i j, ∃ M ≥ 0, ∀ u, |p i j u| ≤ M) ∧
    (∀ i j, Integrable (fun u : ℝ ↦ u ^ 2 * p i j u) volume) ∧
    (∃ ε > 0, ∀ i j, ∃ δ > 0, ∀ u, |u| ≤ ε → δ ≤ p i j u)
theorem entryDensityAssumptions_iff (d : ℕ) (μ : Measure Mat[d]) :
    EntryDensityAssumptions d μ ↔
      ∃ p : Fin d → Fin d → ℝ → ℝ, HasEntryDensities d μ p ∧
        (∀ i j, ∃ M ≥ 0, ∀ u, |p i j u| ≤ M) ∧
        (∀ i j, Integrable (fun u : ℝ ↦ u ^ 2 * p i j u) volume) ∧
        (∃ ε > 0, ∀ i j, ∃ δ > 0, ∀ u, |u| ≤ ε → δ ≤ p i j u) := Iff.rfl
theorem sInf_image_shift_pos_iff {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < sInf ((fun u ↦ f (a + u)) '' {u : ℝ | |u| ≤ ε}) ↔
      ∃ δ > 0, ∀ u, |u| ≤ ε → δ ≤ f (a + u) := by
  have hb : BddBelow ((fun u ↦ f (a + u)) '' {u : ℝ | |u| ≤ ε}) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact hf (a + u)⟩
  have hne : ((fun u ↦ f (a + u)) '' {u : ℝ | |u| ≤ ε}).Nonempty :=
    ⟨f (a + 0), 0, by simp [hε.le], rfl⟩
  exact ⟨fun hpos ↦ ⟨_, hpos, fun u hu ↦ csInf_le hb ⟨u, hu, rfl⟩⟩, fun ⟨δ, hδ, hle⟩ ↦
    hδ.trans_le (le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact hle u hu))⟩
private lemma HasEntryDensities.isProbabilityMeasure_marginal {d : ℕ} {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p) (ij : Fin d × Fin d) :
    IsProbabilityMeasure (volume.withDensity (fun u ↦ ENNReal.ofReal (p ij.1 ij.2 u))) := by
  have hint : Integrable (p ij.1 ij.2) volume := by
    by_contra hnot; linarith [integral_undef hnot, (hp.1 ij.1 ij.2).2.2]
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hp.1 ij.1 ij.2).2.1),
    (hp.1 ij.1 ij.2).2.2, ENNReal.ofReal_one]
theorem HasEntryDensities.eq_volume_withDensity {d : ℕ} {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p) :
    μ = (volume : Measure Mat[d]).withDensity
      (fun W ↦ ENNReal.ofReal (∏ ij : Fin d × Fin d, p ij.1 ij.2 (W ij.1 ij.2))) := by
  have _ := hp.isProbabilityMeasure_marginal
  have hmeas : ∀ ij : Fin d × Fin d, Measurable (fun u ↦ ENNReal.ofReal (p ij.1 ij.2 u)) :=
    fun ij ↦ (hp.1 ij.1 ij.2).1.ennreal_ofReal
  have hmap : μ = (Measure.pi fun ij : Fin d × Fin d ↦ volume.withDensity
      (fun u ↦ ENNReal.ofReal (p ij.1 ij.2 u))).map (prodToMatrixMeasurableEquiv d) := hp.2
  rw [hmap, TauCeti.pi_withDensity (fun _ ↦ (volume : Measure ℝ)) hmeas,
    MeasurableEquiv.map_withDensity, (volume_preserving_prodToMatrixMeasurableEquiv d).map_eq]
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun W ↦
    (ENNReal.ofReal_prod_of_nonneg fun ij _ ↦ (hp.1 ij.1 ij.2).2.1 _).symm)
theorem HasEntryDensities.isProbabilityMeasure {d : ℕ} {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p) : IsProbabilityMeasure μ := by
  have _ := hp.isProbabilityMeasure_marginal; rw [hp.2]
  exact (Measure.isProbabilityMeasure_map_iff
    (prodToMatrixMeasurableEquiv d).measurable.aemeasurable).2 inferInstance
theorem EntryDensityAssumptions.isProbabilityMeasure {d : ℕ} {μ : Measure Mat[d]}
    (hμ : EntryDensityAssumptions d μ) : IsProbabilityMeasure μ := by
  rcases hμ with ⟨_, hp, -⟩; exact hp.isProbabilityMeasure
/-- `EntryDensityAssumptions` yields `μ ≪ volume` with bounded density positive near `0`. -/
theorem EntryDensityAssumptions.exists_jointDensity_and_absolutelyContinuous {d : ℕ}
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) :
    μ ≪ (volume : Measure Mat[d]) ∧
      ∃ q : Mat[d] → ℝ, Measurable q ∧ (∀ W, 0 ≤ q W) ∧ (∃ B ≥ 0, ∀ W, q W ≤ B) ∧
        μ = (volume : Measure Mat[d]).withDensity (fun W ↦ ENNReal.ofReal (q W)) ∧
        ∃ ε > 0, ∃ δ₀ > 0, ∀ W : Mat[d],
          (∀ i j, |W i j| ≤ ε) → δ₀ ≤ q W := by
  rcases hμ with ⟨p, hp, hbdd, _, ε, hε, hloc⟩
  choose M hM0 hM using fun ij : Fin d × Fin d ↦ hbdd ij.1 ij.2
  choose δ hδ0 hδ using fun ij : Fin d × Fin d ↦ hloc ij.1 ij.2
  have hμq := hp.eq_volume_withDensity
  refine ⟨hμq ▸ withDensity_absolutelyContinuous _ _, _,
    Finset.measurable_prod _ fun ij _ ↦
      (hp.1 ij.1 ij.2).1.comp (Matrix.measurable_apply (i := ij.1) (j := ij.2)),
    fun W ↦ Finset.prod_nonneg fun ij _ ↦ (hp.1 ij.1 ij.2).2.1 _,
    ⟨∏ ij, M ij, Finset.prod_nonneg fun ij _ ↦ hM0 ij, fun W ↦ Finset.prod_le_prod₀
      (fun ij _ ↦ (hp.1 ij.1 ij.2).2.1 _) fun ij _ ↦ (le_abs_self _).trans (hM ij _)⟩,
    hμq, ε, hε, ∏ ij, δ ij, Finset.prod_pos fun ij _ ↦ hδ0 ij, fun W hW ↦
      Finset.prod_le_prod₀ (fun ij _ ↦ (hδ0 ij).le) fun ij _ ↦ hδ ij _ (hW ij.1 ij.2)⟩
theorem EntryDensityAssumptions.absolutelyContinuous_volume {d : ℕ} {μ : Measure Mat[d]}
    (hμ : EntryDensityAssumptions d μ) : μ ≪ (volume : Measure Mat[d]) :=
  hμ.exists_jointDensity_and_absolutelyContinuous.1
/-- Under `EntryDensityAssumptions`, matrices are almost surely invertible (`IsUnit W.det`). -/
theorem EntryDensityAssumptions.ae_isUnit_det {d : ℕ} {μ : Measure Mat[d]}
    (hμ : EntryDensityAssumptions d μ) : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0 := by
  refine hμ.absolutelyContinuous_volume ?_
  have hc : ({W : Mat[d] | IsUnit W.det}ᶜ : Set Mat[d]) = {W | W.det = 0} := by
    ext W; simp [isUnit_iff_ne_zero]
  rw [hc, ← (volume_preserving_prodToMatrixMeasurableEquiv d).measure_preimage_equiv]
  let P : MvPolynomial (Fin d × Fin d) ℝ := (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ).det
  have hpre : (prodToMatrixMeasurableEquiv d ⁻¹' {W : Mat[d] | W.det = 0}) =
      {f : Fin d × Fin d → ℝ | MvPolynomial.eval f P = 0} := by
    ext f; change (Matrix.of fun i j ↦ f (i, j)).det = 0 ↔ MvPolynomial.eval f P = 0
    have hev : (MvPolynomial.eval f).mapMatrix (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ) =
        Matrix.of fun i j ↦ f (i, j) := by ext i j; simp [Matrix.mvPolynomialX]
    rw [← hev, RingHom.map_det]
  rw [hpre]; exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ (volume : Measure ℝ)) P
    (Matrix.det_mvPolynomialX_ne_zero (Fin d) ℝ)
/-- Matrix measure with independent Gaussian entries `𝒩(m i j, (σ i j)^2)`. -/
@[expose] def gaussianMatrixMeasure (d : ℕ) (m σ : Fin d → Fin d → ℝ) : Measure Mat[d] :=
  (Measure.pi fun ij : Fin d × Fin d ↦
    gaussianReal (m ij.1 ij.2) ⟨(σ ij.1 ij.2) ^ 2, sq_nonneg _⟩).map
      (fun f ↦ Matrix.of fun i j ↦ f (i, j))
theorem gaussianMatrixMeasure_def (d : ℕ) (m σ : Fin d → Fin d → ℝ) :
    gaussianMatrixMeasure d m σ = (Measure.pi fun ij : Fin d × Fin d ↦
      gaussianReal (m ij.1 ij.2) ⟨(σ ij.1 ij.2) ^ 2, sq_nonneg _⟩).map
        (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := rfl
/-- `gaussianMatrixMeasure d m σ` is a probability measure. -/
scoped instance instIsProbabilityMeasureGaussianMatrixMeasure (d : ℕ) (m σ : Fin d → Fin d → ℝ) :
    IsProbabilityMeasure (gaussianMatrixMeasure d m σ) := by
  have _ : ∀ ij : Fin d × Fin d, IsProbabilityMeasure
      (gaussianReal (m ij.1 ij.2) ⟨(σ ij.1 ij.2) ^ 2, sq_nonneg _⟩) :=
    fun ij ↦ instIsProbabilityMeasureGaussianReal (m ij.1 ij.2) ⟨(σ ij.1 ij.2) ^ 2, sq_nonneg _⟩
  rw [gaussianMatrixMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff
    (prodToMatrixMeasurableEquiv d).measurable.aemeasurable).2 inferInstance
/-- Centered i.i.d. Gaussian matrix measure with entry variance `σ^2`. -/
@[expose] def iidGaussianMatrixMeasure (d : ℕ) (σ : ℝ) : Measure Mat[d] :=
  gaussianMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ σ)
theorem iidGaussianMatrixMeasure_def (d : ℕ) (σ : ℝ) :
    iidGaussianMatrixMeasure d σ = gaussianMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ σ) := rfl
/-- `iidGaussianMatrixMeasure d σ` is a probability measure. -/
scoped instance instIsProbabilityMeasureIidGaussianMatrixMeasure (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (iidGaussianMatrixMeasure d σ) := by
  rw [iidGaussianMatrixMeasure_def]; infer_instance
theorem iidGaussianMatrixMeasure_one_eq_stdGaussianMatrixMeasure (d : ℕ) :
    iidGaussianMatrixMeasure d 1 = stdGaussianMatrixMeasure d d := by
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  rw [iidGaussianMatrixMeasure_def, gaussianMatrixMeasure_def, stdGaussianMatrixMeasure_def]
  simp_rw [h1]; rfl
/-- `gaussianMatrixMeasure d m σ` (`σ i j > 0`) satisfies `EntryDensityAssumptions`. -/
theorem gaussianMatrixMeasure_entryDensityAssumptions (d : ℕ) (m σ : Fin d → Fin d → ℝ)
    (hσ : ∀ i j, 0 < σ i j) : EntryDensityAssumptions d (gaussianMatrixMeasure d m σ) := by
  let v : Fin d → Fin d → ℝ≥0 := fun i j ↦ ⟨(σ i j) ^ 2, sq_nonneg _⟩
  have hv_pos : ∀ i j, (0 : ℝ) < (v i j : ℝ) := fun i j ↦ sq_pos_of_pos (hσ i j)
  have hv_ne : ∀ i j, v i j ≠ 0 := fun i j h0 ↦ (hv_pos i j).ne' (by simp [h0])
  let p : Fin d → Fin d → ℝ → ℝ := fun i j ↦ gaussianPDFReal (m i j) (v i j)
  refine ⟨p, ⟨fun i j ↦ ⟨by fun_prop, gaussianPDFReal_nonneg (m i j) (v i j),
      integral_gaussianPDFReal_eq_one (m i j) (hv_ne i j)⟩, ?_⟩, ?_, ?_, 1, zero_lt_one, ?_⟩
  · rw [gaussianMatrixMeasure_def]; congr 2; ext ij : 1
    exact gaussianReal_of_var_ne_zero (m ij.1 ij.2) (hv_ne ij.1 ij.2)
  · intro i j; refine ⟨(Real.sqrt (2 * Real.pi * (v i j : ℝ)))⁻¹, by positivity, fun u ↦ ?_⟩
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ u), gaussianPDFReal_def]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  · intro i j; have hg : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal (m i j) (v i j)) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [gaussianReal_of_var_ne_zero (m i j) (hv_ne i j), integrable_withDensity_iff
      (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hg
    simpa [p, mul_comm] using hg
  · intro i j; let R : ℝ := |m i j| + 1
    have h2v : 0 < 2 * (v i j : ℝ) := mul_pos zero_lt_two (hv_pos i j)
    refine ⟨(Real.sqrt (2 * Real.pi * (v i j : ℝ)))⁻¹ * Real.exp (-R ^ 2 / (2 * (v i j : ℝ))),
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (hv_pos i j))))
        (Real.exp_pos _), fun u hu ↦ ?_⟩
    dsimp only [p]; rw [gaussianPDFReal_def]; dsimp only
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hdist : |u - m i j| ≤ R := by
      have h1 : |u - m i j| ≤ |u| + |m i j| := abs_sub u (m i j)
      linarith
    have hsq : (u - m i j) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) h2v.le
theorem iidGaussianMatrixMeasure_entryDensityAssumptions (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    EntryDensityAssumptions d (iidGaussianMatrixMeasure d σ) :=
  gaussianMatrixMeasure_entryDensityAssumptions d _ _ (fun _ _ ↦ hσ)
/-- Independent Lebesgue-uniform matrix measure on `[-a i j, b i j]`. -/
@[expose] def uniformMatrixMeasure (d : ℕ) (a b : Fin d → Fin d → ℝ) : Measure Mat[d] :=
  (Measure.pi fun ij : Fin d × Fin d ↦
    cond (volume : Measure ℝ) (Icc (-a ij.1 ij.2) (b ij.1 ij.2))).map
      (fun f ↦ Matrix.of fun i j ↦ f (i, j))
theorem uniformMatrixMeasure_def (d : ℕ) (a b : Fin d → Fin d → ℝ) :
    uniformMatrixMeasure d a b = (Measure.pi fun ij : Fin d × Fin d ↦
      cond (volume : Measure ℝ) (Icc (-a ij.1 ij.2) (b ij.1 ij.2))).map
        (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := rfl
/-- `uniformMatrixMeasure d a b` satisfies `EntryDensityAssumptions` whenever `a i j > 0` and
`b i j > 0` (`main.tex:278`). -/
theorem uniformMatrixMeasure_entryDensityAssumptions (d : ℕ)
    (a b : Fin d → Fin d → ℝ) (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) :
    EntryDensityAssumptions d (uniformMatrixMeasure d a b) := by
  have hlen : ∀ i j, 0 < b i j + a i j := fun i j ↦ by linarith [ha i j, hb i j]
  let s : Fin d → Fin d → Set ℝ := fun i j ↦ Icc (-a i j) (b i j)
  let p : Fin d → Fin d → ℝ → ℝ := fun i j ↦ (s i j).indicator (fun _ ↦ (b i j + a i j)⁻¹)
  refine ⟨p, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; refine ⟨measurable_const.indicator measurableSet_Icc,
      fun u ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (hlen i j).le) u, ?_⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le]
    · simp only [sub_neg_eq_add, smul_eq_mul]; exact mul_inv_cancel₀ (hlen i j).ne'
    · linarith [hlen i j]
  · rw [uniformMatrixMeasure_def]; congr 2; ext ⟨i, j⟩ : 1; ext A hA
    rw [cond_apply measurableSet_Icc, withDensity_apply _ hA, ← lintegral_indicator hA]
    have hvol : volume (s i j) = ENNReal.ofReal (b i j + a i j) := by
      simp [s, Real.volume_Icc, sub_neg_eq_add]
    have hind : ∀ u : ℝ, A.indicator (fun x ↦ ENNReal.ofReal (p i j x)) u =
        (s i j ∩ A).indicator (fun _ ↦ ENNReal.ofReal (b i j + a i j)⁻¹) u := fun u ↦ by
      by_cases huA : u ∈ A <;> by_cases hus : u ∈ s i j <;> simp [p, huA, hus]
    rw [lintegral_congr hind, lintegral_indicator (measurableSet_Icc.inter hA),
      setLIntegral_const, ENNReal.ofReal_inv_of_pos (hlen i j)]; dsimp only; rw [hvol]
  · intro i j; refine ⟨(b i j + a i j)⁻¹, inv_nonneg.mpr (hlen i j).le, fun u ↦ ?_⟩
    by_cases hu : u ∈ s i j <;> simp [p, hu, abs_of_pos (inv_pos.mpr (hlen i j)), (hlen i j).le]
  · intro i j; have heq : (fun u : ℝ ↦ u ^ 2 * p i j u) =
        (s i j).indicator (fun u : ℝ ↦ u ^ 2 * (b i j + a i j)⁻¹) := by
      ext u; by_cases hu : u ∈ s i j <;> simp [p, hu]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact Continuous.integrableOn_Icc (by fun_prop)
  · by_cases hd : d = 0
    · subst hd; exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
    · have _ : NeZero d := ⟨hd⟩
      have hm_pos : ∀ i j, 0 < min (a i j) (b i j) := fun i j ↦ lt_min (ha i j) (hb i j)
      let r : Fin d × Fin d → ℝ := fun ij ↦ min (a ij.1 ij.2) (b ij.1 ij.2)
      let img := (Finset.univ : Finset (Fin d × Fin d)).image r
      have himg : img.Nonempty := Finset.univ_nonempty.image r
      refine ⟨img.min' himg, (Finset.lt_min'_iff img himg).mpr fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact hm_pos y.1 y.2,
        fun i j ↦ ⟨(b i j + a i j)⁻¹, inv_pos.mpr (hlen i j), fun u hu ↦ ?_⟩⟩
      have hu_r : |u| ≤ r (i, j) :=
        hu.trans (Finset.min'_le img _ (Finset.mem_image_of_mem r (Finset.mem_univ (i, j))))
      rw [abs_le] at hu_r
      have hmem : u ∈ s i j :=
        ⟨by linarith [hu_r.1, min_le_left (a i j) (b i j)],
          hu_r.2.trans (min_le_right (a i j) (b i j))⟩
      simp [p, hmem]
/-- Scaled orthogonal set `η · O(d)` in `Matrix (Fin d) (Fin d) ℝ`. -/
@[expose] def scaledOrthogonalSet (d : ℕ) (η : ℝ) : Set Mat[d] :=
  {W | ∃ Q : Orth[d], W = η • (Q : Mat[d])}
theorem mem_scaledOrthogonalSet_iff (d : ℕ) (η : ℝ) (W : Mat[d]) :
    W ∈ scaledOrthogonalSet d η ↔ ∃ Q : Orth[d], W = η • (Q : Mat[d]) := Iff.rfl
/-- Normalized Haar probability measure `m_{η · O(d)}` on `Matrix (Fin d) (Fin d) ℝ`. -/
@[expose] def scaledOrthogonalHaar (d : ℕ) (η : ℝ) : Measure Mat[d] :=
  (orthogonalHaarProbMeasure d).map (fun Q : Orth[d] ↦ η • (Q : Mat[d]))
theorem scaledOrthogonalHaar_def (d : ℕ) (η : ℝ) : scaledOrthogonalHaar d η =
    (orthogonalHaarProbMeasure d).map (fun Q : Orth[d] ↦ η • (Q : Mat[d])) := rfl
/-- `scaledOrthogonalHaar d η` is a probability measure. -/
scoped instance instIsProbabilityMeasureScaledOrthogonalHaar (d : ℕ) (η : ℝ) :
    IsProbabilityMeasure (scaledOrthogonalHaar d η) := by
  rw [scaledOrthogonalHaar_def]; exact (Measure.isProbabilityMeasure_map_iff
    (continuous_subtype_val.const_smul η).measurable.aemeasurable).2 inferInstance
/-- Homeomorphism between `O(d)` and the subtype `scaledOrthogonalSet d η` for `η ≠ 0`. -/
@[expose] def scaledOrthogonalHomeomorph (d : ℕ) {η : ℝ} (hη : η ≠ 0) :
    Orth[d] ≃ₜ scaledOrthogonalSet d η where
  toFun Q := ⟨η • (Q : Mat[d]), Q, rfl⟩
  invFun W := ⟨η⁻¹ • W.1, by rcases W.2 with ⟨Q, hW⟩; rw [hW, inv_smul_smul₀ hη]; exact Q.2⟩
  left_inv Q := by ext i j; exact inv_mul_cancel_left₀ hη _
  right_inv W := by ext i j; exact mul_inv_cancel_left₀ hη _
  continuous_toFun := (continuous_subtype_val.const_smul η).subtype_mk _
  continuous_invFun := (continuous_subtype_val.const_smul η⁻¹).subtype_mk _
/-- Subtype Haar probability measure on `scaledOrthogonalSet d η` for `η ≠ 0`. -/
@[expose] def scaledOrthogonalSubtypeHaar (d : ℕ) {η : ℝ} (hη : η ≠ 0) :
    Measure (scaledOrthogonalSet d η) :=
  (orthogonalHaarProbMeasure d).map (scaledOrthogonalHomeomorph d hη)
/-- Scaled-orthogonal density assumptions (`η > 0`, unit Haar density, global uniform positivity
on `η · O(d)`, `Assumption \ref{SecondMeasureAssumptions}`, `main.tex:296-298`). -/
@[expose] def OrthogonalDensityAssumptions (d : ℕ) (η : ℝ) (μ : Measure Mat[d]) : Prop :=
  0 < η ∧ ∃ p : Orth[d] → ℝ, Measurable p ∧ (∀ Q, 0 ≤ p Q) ∧
    ∫ Q, p Q ∂(orthogonalHaarProbMeasure d) = 1 ∧
    μ = ((orthogonalHaarProbMeasure d).withDensity (fun Q ↦ ENNReal.ofReal (p Q))).map
        (fun Q : Orth[d] ↦ η • (Q : Mat[d])) ∧
    ∃ δ > 0, ∀ Q : Orth[d], δ ≤ p Q
theorem orthogonalDensityAssumptions_iff (d : ℕ) (η : ℝ) (μ : Measure Mat[d]) :
    OrthogonalDensityAssumptions d η μ ↔
      (0 < η ∧ ∃ p : Orth[d] → ℝ, Measurable p ∧ (∀ Q, 0 ≤ p Q) ∧
        ∫ Q, p Q ∂(orthogonalHaarProbMeasure d) = 1 ∧
        μ = ((orthogonalHaarProbMeasure d).withDensity (fun Q ↦ ENNReal.ofReal (p Q))).map
            (fun Q : Orth[d] ↦ η • (Q : Mat[d])) ∧
        ∃ δ > 0, ∀ Q : Orth[d], δ ≤ p Q) := Iff.rfl
theorem orthogonalDensityAssumptions_iff_subtypeDensity (d : ℕ) {η : ℝ} (hη : 0 < η)
    (μ : Measure Mat[d]) : OrthogonalDensityAssumptions d η μ ↔
      ∃ p' : scaledOrthogonalSet d η → ℝ, Measurable p' ∧ (∀ W, 0 ≤ p' W) ∧
        ∫ W, p' W ∂(scaledOrthogonalSubtypeHaar d hη.ne') = 1 ∧
        μ = ((scaledOrthogonalSubtypeHaar d hη.ne').withDensity
              (fun W ↦ ENNReal.ofReal (p' W))).map Subtype.val ∧
        ∃ δ > 0, ∀ W : scaledOrthogonalSet d η, δ ≤ p' W := by
  let e : Orth[d] ≃ᵐ scaledOrthogonalSet d η :=
    (scaledOrthogonalHomeomorph d hη.ne').toMeasurableEquiv
  have he_coe : ⇑(scaledOrthogonalHomeomorph d hη.ne') = ⇑e := rfl
  have hval_comp : (Subtype.val ∘ ⇑e) = fun Q : Orth[d] ↦ η • (Q : Mat[d]) := rfl
  constructor
  · rintro ⟨_, p, hp_meas, hp_nn, hp_int, hμ, δ, hδ, hpos⟩
    refine ⟨p ∘ e.symm, hp_meas.comp e.symm.measurable, fun _ ↦ hp_nn _, ?_, ?_,
      δ, hδ, fun W ↦ hpos (e.symm W)⟩
    · rw [scaledOrthogonalSubtypeHaar, he_coe, integral_map e.measurable.aemeasurable
        (hp_meas.comp e.symm.measurable).aestronglyMeasurable]; simpa [e] using hp_int
    · rw [scaledOrthogonalSubtypeHaar, he_coe]
      change μ = (((orthogonalHaarProbMeasure d).map e).withDensity
        (fun W ↦ (fun Q ↦ ENNReal.ofReal (p Q)) (e.symm W))).map Subtype.val
      rwa [← MeasurableEquiv.map_withDensity e _ (fun Q ↦ ENNReal.ofReal (p Q)),
        Measure.map_map measurable_subtype_coe e.measurable, hval_comp]
  · rintro ⟨p', hp'_meas, hp'_nn, hp'_int, hμ, δ, hδ, hpos⟩
    refine ⟨hη, p' ∘ e, hp'_meas.comp e.measurable, fun _ ↦ hp'_nn _, ?_, ?_,
      δ, hδ, fun Q ↦ hpos (e Q)⟩
    · rwa [scaledOrthogonalSubtypeHaar, he_coe,
        integral_map e.measurable.aemeasurable hp'_meas.aestronglyMeasurable] at hp'_int
    · rw [scaledOrthogonalSubtypeHaar, he_coe] at hμ
      have heq : (fun W : scaledOrthogonalSet d η ↦ ENNReal.ofReal (p' W)) =
          fun W ↦ (fun Q ↦ ENNReal.ofReal (p' (e Q))) (e.symm W) := by ext W; simp
      rwa [heq, ← MeasurableEquiv.map_withDensity e _ (fun Q ↦ ENNReal.ofReal (p' (e Q))),
        Measure.map_map measurable_subtype_coe e.measurable, hval_comp] at hμ
/-- `scaledOrthogonalHaar d η` (`η > 0`) satisfies `OrthogonalDensityAssumptions`. -/
theorem scaledOrthogonalHaar_orthogonalDensityAssumptions (d : ℕ) {η : ℝ} (hη : 0 < η) :
    OrthogonalDensityAssumptions d η (scaledOrthogonalHaar d η) :=
  ⟨hη, fun _ ↦ 1, measurable_const, fun _ ↦ zero_le_one, by simp,
    by simp [scaledOrthogonalHaar_def], 1, zero_lt_one, fun _ ↦ le_rfl⟩
theorem OrthogonalDensityAssumptions.isProbabilityMeasure {d : ℕ} {η : ℝ} {μ : Measure Mat[d]}
    (hμ : OrthogonalDensityAssumptions d η μ) : IsProbabilityMeasure μ := by
  rcases hμ with ⟨_, p, _, hp_nn, hp_int, rfl, -⟩
  have hint : Integrable p (orthogonalHaarProbMeasure d) := by
    by_contra hnot; linarith [integral_undef hnot]
  have _ : IsProbabilityMeasure
      ((orthogonalHaarProbMeasure d).withDensity (fun Q ↦ ENNReal.ofReal (p Q))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hp_nn),
      hp_int, ENNReal.ofReal_one]⟩
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_subtype_val.const_smul η).measurable.aemeasurable).2 inferInstance

/-! ### 3. Haar Measures and Radon–Nikodym Theorems -/

/-- A regular left Haar Borel measure on a topological group `G`. -/
@[expose] def IsLeftHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (m_G : Measure G) : Prop :=
  IsTopologicalGroup G ∧ BorelSpace G ∧ m_G.IsHaarMeasure ∧ m_G.Regular
theorem isLeftHaarMeasure_iff {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (m_G : Measure G) :
    IsLeftHaarMeasure m_G ↔
      IsTopologicalGroup G ∧ BorelSpace G ∧ m_G.IsHaarMeasure ∧ m_G.Regular := Iff.rfl
theorem isLeftHaarMeasure_iff_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (m_G : Measure G) :
    IsLeftHaarMeasure m_G ↔ m_G.IsHaarMeasure :=
  ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨inferInstance, inferInstance, h, inferInstance⟩⟩
/-- Existence, scalar uniqueness, and compactness criterion for left Haar measures. -/
theorem haar_exists_unique_and_compact_iff (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (∃ m_G : Measure G, IsLeftHaarMeasure m_G) ∧
      (∀ m_G m_G' : Measure G, IsLeftHaarMeasure m_G → IsLeftHaarMeasure m_G' →
        ∃ c : ℝ≥0, 0 < c ∧ m_G = c • m_G') ∧
      (∀ m_G : Measure G, IsLeftHaarMeasure m_G → (m_G univ < ∞ ↔ CompactSpace G)) := by
  refine ⟨⟨Measure.haar, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    fun m_G m_G' ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦
      ⟨Measure.haarScalarFactor m_G m_G', Measure.haarScalarFactor_pos_of_isHaarMeasure m_G m_G',
        Measure.isMulLeftInvariant_eq_smul_of_regular m_G m_G'⟩,
    fun m_G ⟨_, _, _, _⟩ ↦ ⟨fun hfin ↦ ?_, fun _ ↦ isCompact_univ.measure_lt_top⟩⟩
  by_contra hnc; rw [not_compactSpace_iff] at hnc
  exact hfin.ne (measure_univ_of_isMulLeftInvariant m_G)
/-- Absolute continuity of a Borel measure `μ` with respect to a Haar measure `m_G`. -/
@[expose] def IsHaarAbsolutelyContinuous {G : Type*} [MeasurableSpace G]
    (μ m : Measure G) : Prop := μ ≪ m
@[simp, grind =] theorem isHaarAbsolutelyContinuous_iff {G : Type*} [MeasurableSpace G]
    (μ m_G : Measure G) : IsHaarAbsolutelyContinuous μ m_G ↔ μ ≪ m_G := Iff.rfl
/-- `ℝ≥0∞`-valued Radon–Nikodym characterization for `s`-finite `μ` and `σ`-finite `m_G`. -/
theorem radonNikodym_haar_ennreal {G : Type*} [MeasurableSpace G]
    (μ m_G : Measure G) [SFinite μ] [SigmaFinite m_G] : IsHaarAbsolutelyContinuous μ m_G ↔
      ∃ p : G → ℝ≥0∞, Measurable p ∧
        ∀ B : Set G, MeasurableSet B → μ B = ∫⁻ g in B, p g ∂m_G := by
  rw [isHaarAbsolutelyContinuous_iff]; refine ⟨fun h ↦ ⟨μ.rnDeriv m_G,
    Measure.measurable_rnDeriv μ m_G, fun B _ ↦ (Measure.setLIntegral_rnDeriv h B).symm⟩, ?_⟩
  rintro ⟨p, _, hB⟩; have hμ : μ = m_G.withDensity p :=
    Measure.ext fun B hBm ↦ by rw [hB B hBm, withDensity_apply _ hBm]
  exact hμ ▸ withDensity_absolutelyContinuous m_G p
/-- Real `L¹(m_G)` Radon–Nikodym characterization when `μ` is finite and `m_G` is `σ`-finite. -/
theorem radonNikodym_haar_integrable {G : Type*} [MeasurableSpace G]
    (μ m_G : Measure G) [IsFiniteMeasure μ] [SigmaFinite m_G] : IsHaarAbsolutelyContinuous μ m_G ↔
      ∃ p : G → ℝ, Integrable p m_G ∧ (∀ g, 0 ≤ p g) ∧
        ∀ B : Set G, MeasurableSet B → (μ B).toReal = ∫ g in B, p g ∂m_G := by
  rw [isHaarAbsolutelyContinuous_iff]; constructor
  · intro h; refine ⟨fun g ↦ (μ.rnDeriv m_G g).toReal, ?_, fun _ ↦ ENNReal.toReal_nonneg,
      fun B _ ↦ (Measure.setIntegral_toReal_rnDeriv h B).symm⟩
    rw [← integrableOn_univ]; exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ univ)
  · rintro ⟨p, _, _, hB⟩; refine Measure.AbsolutelyContinuous.mk fun B hBm hm0 ↦ ?_
    have h0 : (μ B).toReal = 0 := by
      rw [hB B hBm, Measure.restrict_eq_zero.mpr hm0, integral_zero_measure]
    exact ((ENNReal.toReal_eq_zero_iff (μ B)).mp h0).resolve_right (measure_ne_top μ B)
/-- Scoped Borel measurable space on `ℝˣ`. -/
scoped instance instMeasurableSpaceUnitsReal : MeasurableSpace ℝˣ := borel ℝˣ
/-- Scoped `BorelSpace` instance on `ℝˣ`. -/
scoped instance instBorelSpaceUnitsReal : BorelSpace ℝˣ := ⟨rfl⟩
/-- Infinite-measure `L¹` Radon–Nikodym counterexample on `G = ℝˣ` (`GL₁(ℝ)`). -/
theorem not_radonNikodym_haar_integrable_infinite :
    let m_G : Measure ℝˣ := Measure.haar
    IsLeftHaarMeasure m_G ∧ IsHaarAbsolutelyContinuous m_G m_G ∧
      ¬ (∃ p : ℝˣ → ℝ, Integrable p m_G ∧
          ∀ B : Set ℝˣ, MeasurableSet B → m_G B = ENNReal.ofReal (∫ g in B, p g ∂m_G)) ∧
      ¬ (∃ p : ℝˣ → ℝ, Integrable p m_G ∧
          ∀ B : Set ℝˣ, MeasurableSet B → m_G B = ∫⁻ g in B, ENNReal.ofReal (p g) ∂m_G) := by
  intro m_G; have hnc_not : ¬ CompactSpace ℝˣ := fun _ ↦ by
    rcases (Metric.isBounded_iff_subset_closedBall 0).mp
      (isCompact_range (Units.continuous_val : Continuous fun u : ℝˣ ↦ (u : ℝ))).isBounded with
      ⟨R, hR⟩
    let c : ℝ := max R 0 + 1; have hc : 0 < c := by positivity
    have hmem : c ∈ Metric.closedBall (0 : ℝ) R := hR ⟨Units.mk0 c hc.ne', rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hc.le] at hmem
    linarith [le_max_left R 0]
  have _ : NoncompactSpace ℝˣ := not_compactSpace_iff.mp hnc_not
  have huniv : m_G univ = ∞ := measure_univ_of_isMulLeftInvariant m_G
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    Measure.AbsolutelyContinuous.rfl, ?_, ?_⟩
  · rintro ⟨_, _, hB⟩; have h := hB univ MeasurableSet.univ; rw [huniv] at h
    exact ENNReal.top_ne_ofReal h
  · rintro ⟨p, hp, hB⟩; have h := hB univ MeasurableSet.univ
    rw [huniv, Measure.restrict_univ] at h
    have hle : (∫⁻ g : ℝˣ, ENNReal.ofReal (p g) ∂m_G) ≤ ∫⁻ g : ℝˣ, ‖p g‖ₑ ∂m_G :=
      lintegral_mono fun g ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self (p g))
    exact (hle.trans_lt hp.2).ne h.symm

/-! ### 4. Positively Homogeneous Semigroup, Ray Space, and Initialization Constants -/

/-- Continuous positively homogeneous self-maps `f : ℝ^d → ℝ^d` preserving `ℝ^d \ {0}`. -/
structure PosHomMap (d : ℕ) where
  /-- Underlying map on `EuclideanSpace ℝ (Fin d)`. -/
  toFun : Euc[d] → Euc[d]
  /-- Continuity on `EuclideanSpace ℝ (Fin d)`. -/
  continuous_toFun : Continuous toFun
  /-- Positive homogeneity `f (α • x) = α • f x` for all `α > 0`. -/
  map_pos_smul' : ∀ α : ℝ, 0 < α → ∀ x : Euc[d], toFun (α • x) = α • toFun x
  /-- Non-degeneracy `f x ≠ 0` for all `x ≠ 0`. -/
  map_ne_zero' : ∀ x : Euc[d], x ≠ 0 → toFun x ≠ 0

/-- Function-like coercion for `PosHomMap d`. -/
scoped instance instFunLikePosHomMap (d : ℕ) : FunLike (PosHomMap d) Euc[d] Euc[d] where
  coe := PosHomMap.toFun; coe_injective f g h := by cases f; cases g; congr
namespace PosHomMap
@[ext] theorem ext {d : ℕ} {f g : PosHomMap d} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
theorem continuous {d : ℕ} (f : PosHomMap d) : Continuous f := f.continuous_toFun
theorem map_pos_smul {d : ℕ} (f : PosHomMap d) {α : ℝ} (hα : 0 < α) (x : Euc[d]) :
    f (α • x) = α • f x := f.map_pos_smul' α hα x
theorem map_ne_zero {d : ℕ} (f : PosHomMap d) {x : Euc[d]} (hx : x ≠ 0) : f x ≠ 0 :=
  f.map_ne_zero' x hx
@[simp] theorem map_zero {d : ℕ} (f : PosHomMap d) : f 0 = 0 := by
  have h := f.map_pos_smul zero_lt_two (0 : Euc[d]); simp only [smul_zero] at h
  have hsub : (2 : ℝ) • f 0 - (1 : ℝ) • f 0 = 0 := by rw [one_smul, ← h, sub_self]
  rwa [← sub_smul, show (2 : ℝ) - 1 = 1 by ring, one_smul] at hsub
end PosHomMap
/-- Composition monoid structure on `PosHomMap d` (`1 = id`, `(f * g) x = f (g x)`). -/
scoped instance instMonoidPosHomMap (d : ℕ) : Monoid (PosHomMap d) where
  mul f g := ⟨f ∘ g, f.continuous.comp g.continuous,
    fun _ hα x ↦ by simp only [Function.comp_apply, g.map_pos_smul hα, f.map_pos_smul hα],
    fun _ hx ↦ f.map_ne_zero (g.map_ne_zero hx)⟩
  one := ⟨id, continuous_id, fun _ _ _ ↦ rfl, fun _ hx ↦ hx⟩
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
namespace PosHomMap
@[simp, grind =] theorem one_apply {d : ℕ} (x : Euc[d]) : (1 : PosHomMap d) x = x := rfl
@[simp, grind =] theorem mul_apply {d : ℕ} (f g : PosHomMap d) (x : Euc[d]) :
    (f * g) x = f (g x) := rfl
private lemma bddAbove_sphere_diff {d : ℕ} (f₁ f₂ : PosHomMap d) :
    BddAbove (range fun u : USphere[d] ↦ ‖f₁ u.1 - f₂ u.1‖) := by
  rw [← image_univ]; exact (isCompact_univ.image <| continuous_norm.comp
    ((f₁.continuous.comp continuous_subtype_val).sub
      (f₂.continuous.comp continuous_subtype_val))).bddAbove
private lemma bddAbove_sphere_norm {d : ℕ} (f : PosHomMap d) :
    BddAbove (range fun u : USphere[d] ↦ ‖f u.1‖) := by
  rw [← image_univ]; exact (isCompact_univ.image <| continuous_norm.comp
    (f.continuous.comp continuous_subtype_val)).bddAbove
private lemma norm_sub_le_iSup_mul_norm {d : ℕ} (f₁ f₂ : PosHomMap d) (x : Euc[d]) :
    ‖f₁ x - f₂ x‖ ≤ (⨆ u : USphere[d], ‖f₁ u.1 - f₂ u.1‖) * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : USphere[d] := ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hxpos.ne']⟩
    have hx_eq : x = ‖x‖ • u.1 := by simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
    calc ‖f₁ x - f₂ x‖ = ‖f₁ (‖x‖ • u.1) - f₂ (‖x‖ • u.1)‖ := by rw [← hx_eq]
      _ = ‖f₁ u.1 - f₂ u.1‖ * ‖x‖ := by
          rw [f₁.map_pos_smul hxpos, f₂.map_pos_smul hxpos, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hxpos.le, mul_comm]
      _ ≤ (⨆ v : USphere[d], ‖f₁ v.1 - f₂ v.1‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_ciSup (bddAbove_sphere_diff f₁ f₂) u) hxpos.le
end PosHomMap
/-- Unit-sphere supremum metric `dist f₁ f₂ = ⨆ u ∈ S^{d-1}, ‖f₁ u - f₂ u‖` on `PosHomMap d`. -/
scoped instance instMetricSpacePosHomMap (d : ℕ) : MetricSpace (PosHomMap d) where
  dist f₁ f₂ := ⨆ u : USphere[d], ‖f₁ u.1 - f₂ u.1‖
  dist_self _ := by rcases isEmpty_or_nonempty USphere[d] with _ | _ <;> simp
  dist_comm _ _ := by simp only [norm_sub_rev]
  dist_triangle f₁ f₂ f₃ := by
    rcases isEmpty_or_nonempty USphere[d] with _ | _
    · simp
    · refine ciSup_le fun u ↦ ?_
      have htri : ‖f₁ u.1 - f₃ u.1‖ ≤ ‖f₁ u.1 - f₂ u.1‖ + ‖f₂ u.1 - f₃ u.1‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f₁ u.1) (f₂ u.1) (f₃ u.1)
      exact htri.trans (add_le_add (le_ciSup (PosHomMap.bddAbove_sphere_diff f₁ f₂) u)
        (le_ciSup (PosHomMap.bddAbove_sphere_diff f₂ f₃) u))
  eq_of_dist_eq_zero {f₁ f₂} h0 := PosHomMap.ext fun x ↦ by
    have h := PosHomMap.norm_sub_le_iSup_mul_norm f₁ f₂ x; rw [h0, zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
namespace PosHomMap
theorem dist_eq {d : ℕ} (f₁ f₂ : PosHomMap d) :
    dist f₁ f₂ = ⨆ u : USphere[d], ‖f₁ u.1 - f₂ u.1‖ := rfl
theorem norm_sub_apply_le_dist_mul_norm {d : ℕ} (f₁ f₂ : PosHomMap d) (x : Euc[d]) :
    ‖f₁ x - f₂ x‖ ≤ dist f₁ f₂ * ‖x‖ := norm_sub_le_iSup_mul_norm f₁ f₂ x
theorem dist_le_of_forall {d : ℕ} (f₁ f₂ : PosHomMap d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : USphere[d], ‖f₁ u.1 - f₂ u.1‖ ≤ C) : dist f₁ f₂ ≤ C := by
  rw [dist_eq]; rcases isEmpty_or_nonempty USphere[d] with _ | _
  · simpa using hC
  · exact ciSup_le h
end PosHomMap
/-- Composition makes `PosHomMap d` a topological semigroup (`ContinuousMul`). -/
scoped instance instContinuousMulPosHomMap (d : ℕ) : ContinuousMul (PosHomMap d) where
  continuous_mul := by
    rw [Metric.continuous_iff]; rintro ⟨g₀, h₀⟩ ε hε
    let M : ℝ := max 0 (⨆ u : USphere[d], ‖h₀ u.1‖); have hM_nn : 0 ≤ M := le_max_left 0 _
    have hh₀_le : ∀ u : USphere[d], ‖h₀ u.1‖ ≤ M :=
      fun u ↦ (le_ciSup (PosHomMap.bddAbove_sphere_norm h₀) u).trans (le_max_right 0 _)
    let K : Set Euc[d] := Metric.closedBall 0 (M + 1)
    have hK_uc : UniformContinuousOn g₀ K :=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous g₀.continuous.continuousOn
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hK_uc (ε / 2) (half_pos hε)
    let δ₂ : ℝ := ε / (2 * (M + 1)); have hδ₂_pos : 0 < δ₂ := div_pos hε (by positivity)
    refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos), ?_⟩
    rintro ⟨g, h⟩ hdist; rw [Prod.dist_eq, max_lt_iff] at hdist; rcases hdist with ⟨hg_lt, hh_lt⟩
    have hh_le_one : dist h h₀ ≤ 1 := hh_lt.le.trans (min_le_left _ _)
    have hh_lt_δ₁ : dist h h₀ < δ₁ := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hg_lt_δ₂ : dist g g₀ < δ₂ := hg_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hbound : dist (g * h) (g₀ * h₀) ≤ dist g g₀ * (M + 1) + ε / 2 := by
      refine PosHomMap.dist_le_of_forall (g * h) (g₀ * h₀)
        (add_nonneg (mul_nonneg dist_nonneg (by positivity)) (half_pos hε).le) fun u ↦ ?_
      have hsub_u : ‖h u.1 - h₀ u.1‖ ≤ dist h h₀ := by
        simpa [norm_eq_of_mem_sphere u] using PosHomMap.norm_sub_apply_le_dist_mul_norm h h₀ u.1
      have hhu_norm : ‖h u.1‖ ≤ M + 1 :=
        (norm_le_insert' _ _).trans (add_le_add (hh₀_le u) (hsub_u.trans hh_le_one))
      have hh₀_mem : h₀ u.1 ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [hh₀_le u]
      have hh_mem : h u.1 ∈ K := by rw [Metric.mem_closedBall, dist_zero_right]; exact hhu_norm
      have hterm1 : ‖g (h u.1) - g₀ (h u.1)‖ ≤ dist g g₀ * (M + 1) :=
        (PosHomMap.norm_sub_apply_le_dist_mul_norm g g₀ (h u.1)).trans
          (mul_le_mul_of_nonneg_left hhu_norm dist_nonneg)
      have hlt_u : dist (h u.1) (h₀ u.1) < δ₁ := by
        rw [dist_eq_norm]; exact hsub_u.trans_lt hh_lt_δ₁
      have hterm2 : ‖g₀ (h u.1) - g₀ (h₀ u.1)‖ ≤ ε / 2 := (hδ₁ _ hh_mem _ hh₀_mem hlt_u).le
      have htri : ‖g (h u.1) - g₀ (h₀ u.1)‖ ≤
          ‖g (h u.1) - g₀ (h u.1)‖ + ‖g₀ (h u.1) - g₀ (h₀ u.1)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (g (h u.1)) (g₀ (h u.1)) (g₀ (h₀ u.1))
      exact htri.trans (add_le_add hterm1 hterm2)
    have hprod_lt : dist g g₀ * (M + 1) < ε / 2 := calc
      dist g g₀ * (M + 1) < δ₂ * (M + 1) := mul_lt_mul_of_pos_right hg_lt_δ₂ (by positivity)
      _ = ε / 2 := by dsimp [δ₂]; field_simp
    linarith
/-- Borel measurable space on `PosHomMap d`. -/
scoped instance instMeasurableSpacePosHomMap (d : ℕ) : MeasurableSpace (PosHomMap d) :=
  borel (PosHomMap d)
/-- `PosHomMap d` is a Borel space. -/
scoped instance instBorelSpacePosHomMap (d : ℕ) : BorelSpace (PosHomMap d) := ⟨rfl⟩
namespace PosHomMap
theorem continuous_eval {d : ℕ} : Continuous fun p : PosHomMap d × Euc[d] ↦ p.1 p.2 := by
  rw [Metric.continuous_iff]; rintro ⟨f₀, x₀⟩ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp f₀.continuous x₀ (ε / 2) (half_pos hε)
  let δ₂ : ℝ := ε / (2 * (‖x₀‖ + 1)); have hδ₂_pos : 0 < δ₂ := div_pos hε (by positivity)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos), ?_⟩
  rintro ⟨f, x⟩ hdist; rw [Prod.dist_eq, max_lt_iff] at hdist; rcases hdist with ⟨hf_lt, hx_lt⟩
  have hx_one : dist x x₀ ≤ 1 := hx_lt.le.trans (min_le_left _ _)
  have hx_δ₁ : dist x x₀ < δ₁ := hx_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hf_δ₂ : dist f f₀ < δ₂ := hf_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 :=
    (norm_le_insert' x x₀).trans (add_le_add_right (by simpa [dist_eq_norm] using hx_one) ‖x₀‖)
  have h1 : ‖f x - f₀ x‖ < ε / 2 := calc
    ‖f x - f₀ x‖ ≤ dist f f₀ * (‖x₀‖ + 1) := (norm_sub_apply_le_dist_mul_norm f f₀ x).trans
        (mul_le_mul_of_nonneg_left hx_norm dist_nonneg)
    _ < δ₂ * (‖x₀‖ + 1) := mul_lt_mul_of_pos_right hf_δ₂ (by positivity)
    _ = ε / 2 := by dsimp [δ₂]; field_simp
  have h2 : ‖f₀ x - f₀ x₀‖ < ε / 2 := by simpa [dist_eq_norm] using hδ₁ x hx_δ₁
  have htri : dist (f x) (f₀ x₀) ≤ ‖f x - f₀ x‖ + ‖f₀ x - f₀ x₀‖ := by
    simpa only [dist_eq_norm] using dist_triangle (f x) (f₀ x) (f₀ x₀)
  exact htri.trans_lt (by linarith)
end PosHomMap

/-- Subtype of nonzero vectors in `EuclideanSpace ℝ (Fin d)`. -/
abbrev NonzeroEuclidean (d : ℕ) : Type := {x : Euc[d] // x ≠ 0}
/-- Positive-ray equivalence relation `x ~ y ↔ ∃ c > 0, x = c • y` on `NonzeroEuclidean d`. -/
@[expose] def raySetoid (d : ℕ) : Setoid (NonzeroEuclidean d) where
  r x y := ∃ c : ℝ, 0 < c ∧ x.1 = c • y.1
  iseqv :=
    { refl := fun x ↦ ⟨1, zero_lt_one, (one_smul ℝ x.1).symm⟩
      symm := by
        rintro _ _ ⟨c, hc, h⟩; exact ⟨c⁻¹, inv_pos.mpr hc, by rw [h, inv_smul_smul₀ hc.ne']⟩
      trans := by
        rintro _ _ _ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
        exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, by rw [h₁, h₂, mul_smul]⟩ }
/-- Oriented ray space `X = (ℝ^d \ {0}) / ℝ_{>0}` endowed with the quotient topology. -/
@[expose] def RaySpace (d : ℕ) : Type := Quotient (raySetoid d)
/-- Quotient topology on `RaySpace d`. -/
scoped instance instTopologicalSpaceRaySpace (d : ℕ) : TopologicalSpace (RaySpace d) :=
  instTopologicalSpaceQuotient
/-- Canonical ray projection `(x ≠ 0) ↦ x̄ ∈ RaySpace d`. -/
@[expose] def rayMk {d : ℕ} (x : Euc[d]) (hx : x ≠ 0) : RaySpace d :=
  Quotient.mk (raySetoid d) ⟨x, hx⟩
theorem rayMk_eq_iff {d : ℕ} {x y : Euc[d]} (hx : x ≠ 0) (hy : y ≠ 0) :
    rayMk x hx = rayMk y hy ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := Quotient.eq
@[simp] theorem rayMk_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) {x : Euc[d]} (hx : x ≠ 0) :
    rayMk (c • x) (smul_ne_zero hc.ne' hx) = rayMk x hx := Quotient.sound ⟨c, hc, rfl⟩
/-- Normalization retraction from `NonzeroEuclidean d` onto the unit sphere. -/
@[expose] def normalizeToSphere {d : ℕ} (x : NonzeroEuclidean d) : USphere[d] :=
  ⟨‖x.1‖⁻¹ • x.1, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
theorem normalizeToSphere_respects_ray (d : ℕ) (x y : NonzeroEuclidean d)
    (h : (raySetoid d).r x y) : normalizeToSphere x = normalizeToSphere y := by
  rcases h with ⟨c, hc, hxy⟩; refine Subtype.ext ?_
  simp only [normalizeToSphere, hxy, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
/-- Canonical homeomorphism `S^{d-1} ≃ₜ (ℝ^d \ {0}) / ℝ_{>0}`. -/
@[expose] def sphereHomeomorphRaySpace (d : ℕ) : USphere[d] ≃ₜ RaySpace d where
  toFun u := rayMk u.1 (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero))
  invFun := Quotient.lift normalizeToSphere (normalizeToSphere_respects_ray d)
  left_inv u := Subtype.ext (by
    change ‖u.1‖⁻¹ • u.1 = u.1; rw [norm_eq_of_mem_sphere u, inv_one, one_smul])
  right_inv r := Quotient.inductionOn r fun x ↦
    Quotient.sound ⟨‖x.1‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr x.2), rfl⟩
  continuous_toFun := continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := continuous_coinduced_dom.mpr (((Continuous.inv₀
    continuous_subtype_val.norm (fun x ↦ norm_ne_zero_iff.mpr x.2)).smul
      continuous_subtype_val).subtype_mk _)
@[simp] theorem sphereHomeomorphRaySpace_symm_rayMk {d : ℕ} {x : Euc[d]} (hx : x ≠ 0) :
    ((sphereHomeomorphRaySpace d).symm (rayMk x hx) : Euc[d]) = ‖x‖⁻¹ • x := rfl
/-- `RaySpace d` is compact. -/
scoped instance instCompactSpaceRaySpace (d : ℕ) : CompactSpace (RaySpace d) :=
  (sphereHomeomorphRaySpace d).compactSpace
/-- `RaySpace d` is Hausdorff (`T2Space`). -/
scoped instance instT2SpaceRaySpace (d : ℕ) : T2Space (RaySpace d) :=
  (sphereHomeomorphRaySpace d).symm.isEmbedding.t2Space
/-- `RaySpace d` is second-countable. -/
scoped instance instSecondCountableTopologyRaySpace (d : ℕ) : SecondCountableTopology (RaySpace d)
  :=
  (sphereHomeomorphRaySpace d).symm.isInducing.secondCountableTopology
/-- For `d ≥ 1`, `RaySpace d` is nonempty. -/
scoped instance instNonemptyRaySpace (d : ℕ) [NeZero d] : Nonempty (RaySpace d) :=
  ⟨rayMk (WithLp.toLp 2 fun _ ↦ 1)
    fun h ↦ one_ne_zero (congrArg (fun v ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)⟩
/-- Borel measurable space on `RaySpace d`. -/
scoped instance instMeasurableSpaceRaySpace (d : ℕ) : MeasurableSpace (RaySpace d) :=
  borel (RaySpace d)
/-- `RaySpace d` is a Borel space. -/
scoped instance instBorelSpaceRaySpace (d : ℕ) : BorelSpace (RaySpace d) := ⟨rfl⟩
/-- Natural uniform probability measure on `RaySpace d` pushed forward from `S^{d-1}`. -/
@[expose] def uniformRayMeasure (d : ℕ) : Measure (RaySpace d) :=
  (TauCeti.Probability.uniformSphereMeasure Euc[d]).map (sphereHomeomorphRaySpace d)
theorem uniformRayMeasure_def (d : ℕ) : uniformRayMeasure d =
    (TauCeti.Probability.uniformSphereMeasure Euc[d]).map (sphereHomeomorphRaySpace d) := rfl
/-- For `d ≥ 1`, `uniformRayMeasure d` is a probability measure on `RaySpace d`. -/
scoped instance instIsProbabilityMeasureUniformRayMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (uniformRayMeasure d) := by
  have _ : Nontrivial Euc[d] := nontrivial_euclideanSpace_of_neZero d; rw [uniformRayMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (sphereHomeomorphRaySpace d).continuous.measurable.aemeasurable).2 inferInstance
/-- Continuous multiplicative action of `PosHomMap d` on `RaySpace d`. -/
scoped instance instMulActionPosHomMapRaySpace (d : ℕ) :
    MulAction (PosHomMap d) (RaySpace d) where
  smul f := Quotient.map' (fun x : NonzeroEuclidean d ↦ ⟨f x.1, f.map_ne_zero x.2⟩) (by
    rintro x y ⟨c, hc, hxy⟩; exact ⟨c, hc, by simp [hxy, f.map_pos_smul hc]⟩)
  one_smul r := Quotient.inductionOn r fun _ ↦ rfl
  mul_smul _ _ r := Quotient.inductionOn r fun _ ↦ rfl
@[simp, grind =] theorem posHomMap_smul_rayMk {d : ℕ} (f : PosHomMap d) {x : Euc[d]}
    (hx : x ≠ 0) : f • rayMk x hx = rayMk (f x) (f.map_ne_zero hx) := rfl
private def evalRay {d : ℕ} (p : PosHomMap d × RaySpace d) : Euc[d] :=
  p.1 ((sphereHomeomorphRaySpace d).symm p.2).1
private lemma continuous_evalRay {d : ℕ} : Continuous (evalRay (d := d)) :=
  PosHomMap.continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp
    ((sphereHomeomorphRaySpace d).symm.continuous.comp continuous_snd)))
private lemma evalRay_ne_zero {d : ℕ} (p : PosHomMap d × RaySpace d) : evalRay p ≠ 0 :=
  p.1.map_ne_zero (norm_ne_zero_iff.mp (by
    rw [norm_eq_of_mem_sphere ((sphereHomeomorphRaySpace d).symm p.2)]; exact one_ne_zero))
/-- Joint continuity of the `PosHomMap d` action on `RaySpace d`. -/
scoped instance instContinuousSMulPosHomMapRaySpace (d : ℕ) :
    ContinuousSMul (PosHomMap d) (RaySpace d) where
  continuous_smul := by
    have hact_eq : (fun p : PosHomMap d × RaySpace d ↦ p.1 • p.2) =
        fun p ↦ rayMk (evalRay p) (evalRay_ne_zero p) := by
      ext ⟨f, r⟩ : 1
      obtain ⟨x, rfl⟩ : ∃ x : NonzeroEuclidean d, rayMk x.1 x.2 = r :=
        Quotient.inductionOn r fun x ↦ ⟨x, rfl⟩
      have hxpos : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
      rw [posHomMap_smul_rayMk, rayMk_eq_iff]
      dsimp only [evalRay, sphereHomeomorphRaySpace_symm_rayMk]
      exact ⟨‖x.1‖, hxpos, (f.map_pos_smul (inv_pos.mpr hxpos) x.1).symm ▸
        (smul_inv_smul₀ hxpos.ne' (f x.1)).symm⟩
    rw [hact_eq]
    exact continuous_quotient_mk'.comp (continuous_evalRay.subtype_mk evalRay_ne_zero)
/-- Positively homogeneous norm-growth additive cocycle `c_hom(f, r) = log ‖f (u_r)‖`. -/
@[expose] def homCocycle {d : ℕ} (f : PosHomMap d) (r : RaySpace d) : ℝ :=
  Real.log ‖f ((sphereHomeomorphRaySpace d).symm r).1‖
theorem homCocycle_def {d : ℕ} :
    homCocycle (d := d) = fun f r ↦ Real.log ‖f ((sphereHomeomorphRaySpace d).symm r).1‖ := rfl
@[simp, grind =] theorem homCocycle_sphereHomeomorphRaySpace {d : ℕ} (f : PosHomMap d)
    (u : USphere[d]) : homCocycle f (sphereHomeomorphRaySpace d u) = Real.log ‖f u.1‖ := by
  rw [homCocycle, Homeomorph.symm_apply_apply]
theorem homCocycle_rayMk {d : ℕ} (f : PosHomMap d) {x : Euc[d]} (hx : x ≠ 0) :
    homCocycle f (rayMk x hx) = Real.log (‖f x‖ / ‖x‖) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [homCocycle, sphereHomeomorphRaySpace_symm_rayMk, f.map_pos_smul (inv_pos.mpr hxpos),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_eq_div]
theorem continuous_homCocycle {d : ℕ} :
    Continuous fun p : PosHomMap d × RaySpace d ↦ homCocycle p.1 p.2 :=
  Continuous.log (continuous_norm.comp continuous_evalRay)
    fun p ↦ norm_ne_zero_iff.mpr (evalRay_ne_zero p)
@[simp] theorem homCocycle_one {d : ℕ} (r : RaySpace d) : homCocycle (1 : PosHomMap d) r = 0 := by
  simp [homCocycle, norm_eq_of_mem_sphere ((sphereHomeomorphRaySpace d).symm r)]
/-- Additive cocycle identity `c_hom(f₁ * f₂, r) = c_hom(f₁, f₂ • r) + c_hom(f₂, r)`. -/
theorem homCocycle_mul {d : ℕ} (f₁ f₂ : PosHomMap d) (r : RaySpace d) :
    homCocycle (f₁ * f₂) r = homCocycle f₁ (f₂ • r) + homCocycle f₂ r := by
  refine Quotient.inductionOn r fun x ↦ ?_
  change homCocycle (f₁ * f₂) (rayMk x.1 x.2) =
    homCocycle f₁ (f₂ • rayMk x.1 x.2) + homCocycle f₂ (rayMk x.1 x.2)
  have hx : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2; have hf₂x_ne : f₂ x.1 ≠ 0 := f₂.map_ne_zero x.2
  have hf₂x : 0 < ‖f₂ x.1‖ := norm_pos_iff.mpr hf₂x_ne
  have hf₁₂x : 0 < ‖f₁ (f₂ x.1)‖ := norm_pos_iff.mpr (f₁.map_ne_zero hf₂x_ne)
  rw [posHomMap_smul_rayMk, homCocycle_rayMk, homCocycle_rayMk, homCocycle_rayMk,
    PosHomMap.mul_apply, ← Real.log_mul (div_pos hf₁₂x hf₂x).ne' (div_pos hf₂x hx).ne',
    div_mul_div_cancel₀ hf₂x.ne']
/-- Element of `PosHomMap d` induced by `x ↦ applyActivation (genLeakyReLU α₁ α₂) (W x)`. -/
@[expose] def genLeakyReLUPosHom {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (W : GLMat[d]) : PosHomMap d where
  toFun x := applyActivation (genLeakyReLU α₁ α₂) (matAct (W : Mat[d]) x)
  continuous_toFun := (continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).comp
    ((Matrix.toEuclideanLin (W : Mat[d])).toContinuousLinearMap.continuous)
  map_pos_smul' _ hc x := by rw [matAct_smul, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ hc]
  map_ne_zero' _ hx :=
    (applyActivation_ne_zero_iff h₁ h₂ _).mpr (matAct_generalLinearGroup_ne_zero W hx)
@[simp, grind =] theorem genLeakyReLUPosHom_apply {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (W : GLMat[d]) (x : Euc[d]) : genLeakyReLUPosHom α₁ α₂ h₁ h₂ W x =
      applyActivation (genLeakyReLU α₁ α₂) (matAct (W : Mat[d]) x) := rfl
theorem continuous_genLeakyReLUPosHom {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    Continuous (genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂) := by
  rw [continuous_iff_continuousAt]; intro W₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont_op : Continuous fun W : GLMat[d] ↦ max |α₁| |α₂| * euclidOpNorm (W.1 - W₀.1) :=
    continuous_const.mul
      (continuous_euclidOpNorm.comp (Units.continuous_val.sub continuous_const))
  have htend := (hcont_op.continuousAt (x := W₀)).tendsto
  have h0 : euclidOpNorm (0 : Mat[d]) = 0 := by simp [euclidOpNorm_eq_norm_clm]
  simp only [sub_self, h0, mul_zero] at htend
  filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with W hW
  rw [Real.dist_0_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (euclidOpNorm_nonneg _))] at hW
  refine (PosHomMap.dist_le_of_forall _ _
    (mul_nonneg (by positivity) (euclidOpNorm_nonneg _)) fun u ↦ ?_).trans_lt hW
  calc ‖genLeakyReLUPosHom α₁ α₂ h₁ h₂ W u.1 - genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₀ u.1‖
      ≤ max |α₁| |α₂| * ‖matAct (W.1 - W₀.1) u.1‖ :=
        (norm_applyActivation_genLeakyReLU_sub_le α₁ α₂ _ _).trans_eq (by congr 2; ext i; simp)
    _ ≤ max |α₁| |α₂| * (euclidOpNorm (W.1 - W₀.1) * ‖u.1‖) :=
        mul_le_mul_of_nonneg_left (norm_matAct_le _ u.1) (by positivity)
    _ = max |α₁| |α₂| * euclidOpNorm (W.1 - W₀.1) := by rw [norm_eq_of_mem_sphere u, mul_one]
/-- Uniform bound on `|homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r|` via `matrixNormMax W`. -/
theorem abs_homCocycle_genLeakyReLUPosHom_le {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) (W : GLMat[d]) (r : RaySpace d) :
    |homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r| ≤
      max |Real.log (min |α₁| |α₂|)| |Real.log (max |α₁| |α₂|)| + Real.log (matrixNormMax W) := by
  refine Quotient.inductionOn r fun x ↦ ?_
  change |homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) (rayMk x.1 x.2)| ≤ _
  rw [homCocycle_rayMk, genLeakyReLUPosHom_apply]
  have hxpos : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
  have hWx : 0 < ‖matAct W.1 x.1‖ := norm_pos_iff.mpr (matAct_generalLinearGroup_ne_zero W x.2)
  have hmin : 0 < min |α₁| |α₂| := lt_min (abs_pos.mpr h₁) (abs_pos.mpr h₂)
  have hmax : 0 < max |α₁| |α₂| := hmin.trans_le min_le_max
  have hb := norm_applyActivation_genLeakyReLU_bounds α₁ α₂ (matAct W.1 x.1)
  have hlo : Real.log (min |α₁| |α₂|) + Real.log (‖matAct W.1 x.1‖ / ‖x.1‖) ≤
      Real.log (‖applyActivation (genLeakyReLU α₁ α₂) (matAct W.1 x.1)‖ / ‖x.1‖) := by
    rw [← Real.log_mul hmin.ne' (div_pos hWx hxpos).ne', mul_div_assoc']
    exact Real.log_le_log (div_pos (mul_pos hmin hWx) hxpos)
      (div_le_div_of_nonneg_right hb.1 hxpos.le)
  have hhi : Real.log (‖applyActivation (genLeakyReLU α₁ α₂) (matAct W.1 x.1)‖ / ‖x.1‖) ≤
      Real.log (max |α₁| |α₂|) + Real.log (‖matAct W.1 x.1‖ / ‖x.1‖) := by
    rw [← Real.log_mul hmax.ne' (div_pos hWx hxpos).ne', mul_div_assoc']
    exact Real.log_le_log (div_pos ((mul_pos hmin hWx).trans_le hb.1) hxpos)
      (div_le_div_of_nonneg_right hb.2 hxpos.le)
  have hmat := abs_log_norm_matAct_div_le W x.2; rw [abs_le] at hmat ⊢
  exact ⟨by linarith [neg_abs_le (Real.log (min |α₁| |α₂|)),
      le_max_left |Real.log (min |α₁| |α₂|)| |Real.log (max |α₁| |α₂|)|],
    by linarith [le_abs_self (Real.log (max |α₁| |α₂|)),
      le_max_right |Real.log (min |α₁| |α₂|)| |Real.log (max |α₁| |α₂|)|]⟩
/-- Closed-form integral `I(d, α₁, α₂)` governing the generalized Leaky ReLU Lyapunov exponent. -/
@[expose] def lyapunovIntegralGen (d : ℕ) (α₁ α₂ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
    (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) + 1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t)) ^ d) / (2 * t)
theorem lyapunovIntegralGen_def (d : ℕ) (α₁ α₂ : ℝ) : lyapunovIntegralGen d α₁ α₂ =
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
      (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) +
        1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t)) ^ d) / (2 * t) := rfl
/-- Closed-form integral `I(d, α) = I(d, 1, α)` for Leaky ReLU networks with slope `α`. -/
@[expose] def lyapunovIntegral (d : ℕ) (α : ℝ) : ℝ := lyapunovIntegralGen d 1 α
theorem lyapunovIntegral_def (d : ℕ) (α : ℝ) :
    lyapunovIntegral d α = lyapunovIntegralGen d 1 α := rfl
theorem lyapunovIntegral_eq_integral (d : ℕ) (α : ℝ) :
    lyapunovIntegral d α = ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
      (1 / Real.sqrt (1 + 2 * t) + 1 / Real.sqrt (1 + 2 * α ^ 2 * t)) ^ d) / (2 * t) := by
  simp [lyapunovIntegral_def, lyapunovIntegralGen_def]
/-- He initialization standard deviation `σ_He = √(2 / (d * (1 + α^2)))`. -/
@[expose] def heStdDev (d : ℕ) (α : ℝ) : ℝ := Real.sqrt (2 / ((d : ℝ) * (1 + α ^ 2)))
theorem heStdDev_def (d : ℕ) (α : ℝ) :
    heStdDev d α = Real.sqrt (2 / ((d : ℝ) * (1 + α ^ 2))) := rfl
theorem heStdDev_pos (d : ℕ) [NeZero d] (α : ℝ) : 0 < heStdDev d α :=
  Real.sqrt_pos.mpr (div_pos zero_lt_two
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (by positivity)))
theorem sq_heStdDev (d : ℕ) (α : ℝ) : (heStdDev d α) ^ 2 = 2 / ((d : ℝ) * (1 + α ^ 2)) :=
  Real.sq_sqrt (div_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg d) (by positivity)))
/-- Second-order asymptotic expansion coefficient `C_α = (5 - 2 α^2 + 5 α^4) / (1 + α^2)^2`. -/
@[expose] def asymptoticConst (α : ℝ) : ℝ := (5 - 2 * α ^ 2 + 5 * α ^ 4) / (1 + α ^ 2) ^ 2
theorem asymptoticConst_def (α : ℝ) :
    asymptoticConst α = (5 - 2 * α ^ 2 + 5 * α ^ 4) / (1 + α ^ 2) ^ 2 := rfl
theorem asymptoticConst_pos (α : ℝ) : 0 < asymptoticConst α := by
  rw [asymptoticConst_def]
  exact div_pos (by nlinarith [sq_nonneg (α ^ 2 - 1), sq_nonneg α]) (by positivity)
/-- Critical Lyapunov Gaussian standard deviation `σ_crit = exp (-I(d, α))`. -/
@[expose] def sigmaCrit (d : ℕ) (α : ℝ) : ℝ := Real.exp (-lyapunovIntegral d α)
theorem sigmaCrit_def (d : ℕ) (α : ℝ) : sigmaCrit d α = Real.exp (-lyapunovIntegral d α) := rfl
theorem sigmaCrit_pos (d : ℕ) (α : ℝ) : 0 < sigmaCrit d α := Real.exp_pos _
@[simp] theorem log_sigmaCrit_add_lyapunovIntegral (d : ℕ) (α : ℝ) :
    Real.log (sigmaCrit d α) + lyapunovIntegral d α = 0 := by simp [sigmaCrit_def]
/-- Critical Lyapunov orthogonal scaling factor `η_crit = exp (I(d, 1) - I(d, α))`. -/
@[expose] def etaCrit (d : ℕ) (α : ℝ) : ℝ := Real.exp (lyapunovIntegral d 1 - lyapunovIntegral d α)
theorem etaCrit_def (d : ℕ) (α : ℝ) :
    etaCrit d α = Real.exp (lyapunovIntegral d 1 - lyapunovIntegral d α) := rfl
theorem etaCrit_pos (d : ℕ) (α : ℝ) : 0 < etaCrit d α := Real.exp_pos _
@[simp] theorem log_etaCrit_add_lyapunovIntegral_sub (d : ℕ) (α : ℝ) :
    Real.log (etaCrit d α) + lyapunovIntegral d α - lyapunovIntegral d 1 = 0 := by
  rw [etaCrit_def, Real.log_exp]; ring

end Papers.arxiv_2602_10949

end
