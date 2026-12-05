module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2610_21692.GlobalHard
public import Papers.arxiv_2610_21692.InformationHiding

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Scaled Stochastic Hard Oracle, $p$-BCM Validity, and High-Probability Randomized Hardness

Formalization of the scaled stochastic hard oracle $\mathsf{O}_{f_U}(x; Z) = \nabla F_U(x; Z)$,
its unbiasedness and $p$-th bounded central moment calibration, and the high-probability gradient
lower bound against arbitrary randomized first-order algorithms under uniform Stiefel rotations
from Section 4 (`\label{sec:lower-bound}`) and Appendices B.2–B.3 (`\label{app:oracle-validity}`,
`\label{app:randomized-hardness}`) of Yanpeng Liang and Luo Luo, *On the Complexity of Finding
Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization* (`arXiv:2610.21692v1`),
under standard Lean axioms:

1. **Scaled stochastic objective and oracle**: parametric rescaled stochastic potential
   `scaledStochObj` ($F_U(x; Z)$) and first-order oracle `scaledStochOracle`
   ($\mathsf{O}_{f_U}(x; Z)$), $(L_0, L_1)$-calibrated specializations `hardStochObj` and
   `hardStochOracle`, decode identity, exact noise decomposition, and joint Borel measurability.
2. **Revelation probability calibration and $(p, \sigma)$-BCM oracle validity**: calibrated
   Bernoulli parameter `revelationProb`, reciprocal rate lower bound `inv_revelationProb_ge`, and
   $(p, \sigma)$-BCM oracle certificates `isPBCMOracle_scaledStochOracle` and
   `hardStochOracle_validity`.
3. **Distributional SFO instances and high-probability randomized hardness**: Stiefel-uniform
   distributional problem instances `scaledHardDistSFO`, `hardDistSFO`, and `smoothDistSFO`,
   simulated-oracle Stiefel column-prefix factorization, conditional cap union bound, and
   high-probability query lower bounds `scaledStochOracle_randomized_hardness` and
   `hardStochOracle_randomized_hardness`, together with non-stationarity corollaries on
   `rolloutMeasure`.

## Main declarations

- **Scaled stochastic oracle**: `scaledStochObj`, `scaledStochOracle`, `hardStochObj`,
  `hardStochOracle`, `scaledStochOracle_eq_decode`, `scaledStochOracle_sub_gradient_eq`,
  `measurable_uncurry_gradient_scaledHard`, `continuous_uncurry_scaledStochOracle`,
  `measurable_uncurry_scaledStochOracle`.
- **Oracle validity**: `revelationProb`, `revelationProb_of_zero`, `revelationProb_pos`,
  `revelationProb_le_one`, `inv_revelationProb_ge`, `isPBCMOracle_scaledStochOracle`,
  `hardStochOracle_validity`.
- **Distributional SFO & randomized hardness**: `scaledHardDistSFO`, `hardDistSFO`,
  `smoothDistSFO`, `le_of_rotation_dim_bound`, `scaledStochOracle_randomized_hardness`,
  `hardStochOracle_randomized_hardness`, `not_achievesStationarity_scaledHardDistSFO`,
  `not_achievesStationarity_hardDistSFO`, `not_achievesStationarity_smoothDistSFO`.

## Source correspondence

- `\eqref{eq:hard-stochastic-oracle}`, `\eqref{eq:scaled-stochastic-function}`,
  `\eqref{eq:oracle-noise-exact}`: `scaledStochObj`, `scaledStochOracle`, `hardStochObj`,
  `hardStochOracle`, `scaledStochOracle_eq_decode`, `scaledStochOracle_sub_gradient_eq`.
- `\label{lem:oracle-validity}`, `\eqref{eq:revelation-probability}`, `\eqref{eq:oracle-p-moment}`,
  `\eqref{eq:oracle-noise-pointwise}`, `\eqref{eq:oracle-noise-before-q}`,
  `\eqref{eq:oracle-moment-q-less-one}`, `\eqref{eq:oracle-moment-q-one}`,
  `\eqref{eq:calibrated-q-lower}`: `revelationProb`, `inv_revelationProb_ge`,
  `isPBCMOracle_scaledStochOracle`, `hardStochOracle_validity`.
- `\label{lem:randomized-hardness}`, `\eqref{eq:rotation-dimension}`,
  `\eqref{eq:randomized-gradient-hardness}`: `scaledHardDistSFO`, `hardDistSFO`, `smoothDistSFO`,
  `le_of_rotation_dim_bound`, `scaledStochOracle_randomized_hardness`,
  `hardStochOracle_randomized_hardness`, `not_achievesStationarity_scaledHardDistSFO`,
  `not_achievesStationarity_hardDistSFO`, `not_achievesStationarity_smoothDistSFO`.
-/

public section

namespace Papers.arxiv_2610_21692

open Finset Filter MeasureTheory Optimization Set
open scoped ENNReal Gradient Matrix RealInnerProductSpace Topology

private lemma continuous_sum_finset {X E ι : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_radialCompressionFDeriv_comp {X : Type*} [TopologicalSpace X] {d : ℕ}
    {R : ℝ} (hR : 0 < R) {u w : X → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun p : X ↦ radialCompressionFDeriv R (u p) (w p)) := by
  have hα : Continuous (fun p : X ↦ (Real.sqrt (1 + ‖u p‖ ^ 2 / R ^ 2))⁻¹) :=
    Continuous.inv₀ (Real.continuous_sqrt.comp
      (continuous_const.add ((hu.norm.pow 2).div_const (R ^ 2))))
      (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [funext fun p : X ↦ radialCompressionFDeriv_apply R (u p) (w p)]
  exact (hα.smul hw).sub ((((hα.pow 3).div_const (R ^ 2)).mul (hu.inner hw)).smul hu)

/-! ### 1. Scaled stochastic objective, oracle, and noise decomposition -/

/-- Parametric scaled stochastic objective
$F_U(x; z) = a \bigl(\bar F_T(U^\top \rho_R(x / b); z) + (\mu / 2) \|x / b\|^2\bigr)$ on
`EuclideanSpace ℝ (Fin d)` with $R = \mathrm{globalHardRadius}\; T\; \mu$. -/
noncomputable def scaledStochObj {d T : ℕ} (a b μ q : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) : ℝ :=
  a * (stochChain T q (Matrix.stiefelTransposeVec U
    (radialCompression (globalHardRadius T μ) (b⁻¹ • x))) z + μ / 2 * ‖b⁻¹ • x‖ ^ 2)

/-- Unapplied definitional unfolding of `scaledStochObj`. -/
theorem scaledStochObj_def {d T : ℕ} (a b μ q : ℝ) (U : Matrix.Stiefel d T) :
    scaledStochObj a b μ q U = fun x z ↦
      a * (stochChain T q (Matrix.stiefelTransposeVec U
        (radialCompression (globalHardRadius T μ) (b⁻¹ • x))) z + μ / 2 * ‖b⁻¹ • x‖ ^ 2) := by
  rfl

/-- Pointwise evaluation of `scaledStochObj`. -/
@[simp, grind =]
theorem scaledStochObj_apply {d T : ℕ} (a b μ q : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    scaledStochObj a b μ q U x z =
      a * (stochChain T q (Matrix.stiefelTransposeVec U
        (radialCompression (globalHardRadius T μ) (b⁻¹ • x))) z + μ / 2 * ‖b⁻¹ • x‖ ^ 2) := by
  rfl

/-- Parametric scaled stochastic first-order oracle
$\mathsf{O}_{f_U}(x; z) = \nabla_x F_U(x; z)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaledStochOracle {d T : ℕ} (a b μ q : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun w ↦ scaledStochObj a b μ q U w z) x

/-- Unapplied definitional unfolding of `scaledStochOracle`. -/
theorem scaledStochOracle_def {d T : ℕ} (a b μ q : ℝ) (U : Matrix.Stiefel d T) :
    scaledStochOracle a b μ q U = fun x z ↦ gradient (fun w ↦ scaledStochObj a b μ q U w z) x := by
  rfl

/-- Pointwise evaluation of `scaledStochOracle`. -/
@[simp, grind =]
theorem scaledStochOracle_apply {d T : ℕ} (a b μ q : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    scaledStochOracle a b μ q U x z = gradient (fun w ↦ scaledStochObj a b μ q U w z) x := by
  rfl

/-- Calibrated $(L_0, L_1)$-smooth stochastic objective $F_U(x; z)$ using `hardScaleA L₁ ε`,
`hardScaleB L₁`, and `hardMu L₀ L₁ ε`. -/
noncomputable def hardStochObj {d T : ℕ} (L₀ L₁ ε q : ℝ) (U : Matrix.Stiefel d T) :
    EuclideanSpace ℝ (Fin d) → Bool → ℝ :=
  scaledStochObj (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) q U

/-- Unapplied definitional unfolding of `hardStochObj`. -/
theorem hardStochObj_def {d T : ℕ} (L₀ L₁ ε q : ℝ) (U : Matrix.Stiefel d T) :
    hardStochObj L₀ L₁ ε q U =
      scaledStochObj (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) q U := by
  rfl

/-- Pointwise evaluation of `hardStochObj`. -/
@[simp, grind =]
theorem hardStochObj_apply {d T : ℕ} (L₀ L₁ ε q : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    hardStochObj L₀ L₁ ε q U x z =
      scaledStochObj (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) q U x z := by
  rfl

/-- Calibrated $(L_0, L_1)$-smooth stochastic first-order oracle $\mathsf{O}_{f_U}(x; z)$ using
`hardScaleA L₁ ε`, `hardScaleB L₁`, and `hardMu L₀ L₁ ε`. -/
noncomputable def hardStochOracle {d T : ℕ} (L₀ L₁ ε q : ℝ) (U : Matrix.Stiefel d T) :
    EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d) :=
  scaledStochOracle (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) q U

/-- Unapplied definitional unfolding of `hardStochOracle`. -/
theorem hardStochOracle_def {d T : ℕ} (L₀ L₁ ε q : ℝ) (U : Matrix.Stiefel d T) :
    hardStochOracle L₀ L₁ ε q U =
      scaledStochOracle (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) q U := by
  rfl

/-- Pointwise evaluation of `hardStochOracle`. -/
@[simp, grind =]
theorem hardStochOracle_apply {d T : ℕ} (L₀ L₁ ε q : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    hardStochOracle L₀ L₁ ε q U x z =
      scaledStochOracle (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) q U x z := by
  rfl

private noncomputable def stiefelTransposeCLMRand {d T : ℕ} (U : Matrix.Stiefel d T) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.mkContinuous ⟨⟨Matrix.stiefelTransposeVec U, Matrix.stiefelTransposeVec_add U⟩,
    Matrix.stiefelTransposeVec_smul U⟩ 1
    (fun x ↦ by simpa using Matrix.norm_stiefelTransposeVec_le U x)

/-- Chain-rule decode representation of `scaledStochOracle`:
$\mathsf{O}_{f_U}(x; z) = (a / b) D\rho_R(x / b)\, U\, g_T(U^\top \rho_R(x / b); z) +
(a \mu / b^2) x$. -/
theorem scaledStochOracle_eq_decode {d T : ℕ} (a b : ℝ) {μ : ℝ} (q : ℝ)
    (U : Matrix.Stiefel d T) (hT : 1 ≤ T) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    scaledStochOracle a b μ q U x z =
      (a / b) • radialCompressionFDeriv (globalHardRadius T μ) (b⁻¹ • x)
        (Matrix.stiefelVec U (stochChainGrad T q
          (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) (b⁻¹ • x))) z)) +
      (a * μ / b ^ 2) • x := by
  set R := globalHardRadius T μ
  set y := Matrix.stiefelTransposeVec U (radialCompression R (b⁻¹ • x))
  set gOut := (a / b) • radialCompressionFDeriv R (b⁻¹ • x)
    (Matrix.stiefelVec U (stochChainGrad T q y z)) + (a * μ / b ^ 2) • x
  rw [scaledStochOracle_apply]
  suffices HasGradientAt (fun w ↦ scaledStochObj a b μ q U w z) gOut x from this.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hscale_fd := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul b⁻¹
  have hρ_fd := (hasFDerivAt_radialCompression (globalHardRadius_pos hT hμ) (b⁻¹ • x)).comp x
    hscale_fd
  have hy_fd := (stiefelTransposeCLMRand U).hasFDerivAt.comp x hρ_fd
  have hchain_fd := (hasGradientAt_stochChain T q y z).hasFDerivAt.comp x hy_fd
  have hnorm_fd := ((hasStrictFDerivAt_norm_sq (b⁻¹ • x)).hasFDerivAt.comp x hscale_fd).const_mul
    (μ / 2)
  refine ((hchain_fd.add hnorm_fd).const_mul a).congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  change a * (⟪stochChainGrad T q y z,
      Matrix.stiefelTransposeVec U (radialCompressionFDeriv R (b⁻¹ • x) (b⁻¹ • h))⟫ +
      μ / 2 * (2 * ⟪b⁻¹ • x, b⁻¹ • h⟫)) = ⟪gOut, h⟫
  rw [(radialCompressionFDeriv R (b⁻¹ • x)).map_smul b⁻¹ h, Matrix.stiefelTransposeVec_smul,
    inner_smul_right, ← Matrix.inner_stiefelVec_left, ← inner_radialCompressionFDeriv_left]
  dsimp only [gOut]
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real, div_eq_mul_inv, sq, mul_inv_rev]
  ring

/-- Exact centered noise decomposition of `scaledStochOracle`:
$\mathsf{O}_{f_U}(x; z) - \nabla f_U(x) = (a / b) (z / q - 1) D\rho_R(x / b)\, U\,
\nabla Q_T(U^\top \rho_R(x / b))$. -/
theorem scaledStochOracle_sub_gradient_eq {d T : ℕ} (a b : ℝ) {μ : ℝ} (q : ℝ)
    (U : Matrix.Stiefel d T) (hT : 1 ≤ T) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    scaledStochOracle a b μ q U x z - gradient (scaledHard a b μ U) x =
      (a / b * bernoulliFactor q z) • radialCompressionFDeriv (globalHardRadius T μ) (b⁻¹ • x)
        (Matrix.stiefelVec U (gradient (maskingQ T)
          (Matrix.stiefelTransposeVec U
            (radialCompression (globalHardRadius T μ) (b⁻¹ • x))))) := by
  rw [scaledStochOracle_eq_decode a b q U hT hμ x z, gradient_scaledHard_eq a b U hT hμ x,
    gradient_globalHard_eq U hT hμ (b⁻¹ • x), stochChainGrad_eq,
    Matrix.stiefelVec_add, Matrix.stiefelVec_smul, map_add,
    (radialCompressionFDeriv (globalHardRadius T μ) (b⁻¹ • x)).map_smul,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hreg : (a / b * μ * b⁻¹) • x = (a * μ / b ^ 2) • x := by
    congr 1; simp only [div_eq_mul_inv, sq, mul_inv_rev]; ring
  rw [hreg]
  abel

/-- Joint Borel measurability of `(U, x) ↦ gradient (scaledHard a b μ U) x` on
`Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d)` for `1 ≤ T` and `0 < μ`. -/
theorem measurable_uncurry_gradient_scaledHard {d T : ℕ} (a b : ℝ) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) :
    Measurable (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      gradient (scaledHard a b μ p.1) p.2) :=
  (continuous_uncurry_gradient_scaledHard a b hT hμ).measurable

private lemma continuous_maskNoiseVec {d T : ℕ} (b : ℝ) {μ : ℝ} (hT : 1 ≤ T) (hμ : 0 < μ) :
    Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      radialCompressionFDeriv (globalHardRadius T μ) (b⁻¹ • p.2)
        (Matrix.stiefelVec p.1 (gradient (maskingQ T)
          (Matrix.stiefelTransposeVec p.1
            (radialCompression (globalHardRadius T μ) (b⁻¹ • p.2)))))) := by
  set R := globalHardRadius T μ
  have hR := globalHardRadius_pos hT hμ
  have hbx : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦ b⁻¹ • p.2) :=
    (continuous_const (y := b⁻¹)).smul continuous_snd
  have hρ : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      radialCompression R (b⁻¹ • p.2)) :=
    (contDiff_radialCompression hR).continuous.comp hbx
  have hUt : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelTransposeVec p.1 (radialCompression R (b⁻¹ • p.2))) := by
    rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelTransposeVec_def p.1 (radialCompression R (b⁻¹ • p.2))]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      ((Matrix.continuous_stiefelCol j).comp continuous_fst).inner hρ)
  have hgQ : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      gradient (maskingQ T) (Matrix.stiefelTransposeVec p.1 (radialCompression R (b⁻¹ • p.2)))) :=
    (continuous_gradient_maskingQ T).comp hUt
  have hw : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelVec p.1 (gradient (maskingQ T)
        (Matrix.stiefelTransposeVec p.1 (radialCompression R (b⁻¹ • p.2))))) := by
    rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelVec_def p.1 _]
    exact continuous_sum_finset Finset.univ fun j _ ↦
      ((PiLp.continuous_apply 2 _ j).comp hgQ).smul
        ((Matrix.continuous_stiefelCol j).comp continuous_fst)
  exact continuous_radialCompressionFDeriv_comp hR hbx hw

/-- Joint continuity of `(U, x, z) ↦ scaledStochOracle a b μ q U x z` on
`Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool` for `1 ≤ T` and `0 < μ`. -/
theorem continuous_uncurry_scaledStochOracle {d T : ℕ} (a b : ℝ) {μ : ℝ} (q : ℝ)
    (hT : 1 ≤ T) (hμ : 0 < μ) :
    Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      scaledStochOracle a b μ q p.1 p.2.1 p.2.2) := by
  let gradPart : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun r ↦ gradient (scaledHard a b μ r.1) r.2
  let noisePart : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun r ↦ radialCompressionFDeriv (globalHardRadius T μ) (b⁻¹ • r.2)
      (Matrix.stiefelVec r.1 (gradient (maskingQ T)
        (Matrix.stiefelTransposeVec r.1
          (radialCompression (globalHardRadius T μ) (b⁻¹ • r.2)))))
  let proj : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool →
      Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, p.2.1)
  have heq : (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      scaledStochOracle a b μ q p.1 p.2.1 p.2.2) = fun p ↦
        (gradPart ∘ proj) p +
          ((fun z : Bool ↦ a / b * bernoulliFactor q z) ∘ (Prod.snd ∘ Prod.snd)) p •
            (noisePart ∘ proj) p := by
    ext p i
    have hsub := scaledStochOracle_sub_gradient_eq a b q p.1 hT hμ p.2.1 p.2.2
    dsimp only [Function.comp_apply, gradPart, noisePart, proj]
    rw [eq_add_of_sub_eq hsub, add_comm]
  rw [heq]
  have hproj : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hbf : Continuous
      ((fun z : Bool ↦ a / b * bernoulliFactor q z) ∘ (Prod.snd ∘ Prod.snd) :
        Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool → ℝ) :=
    (continuous_of_discreteTopology (f := fun z : Bool ↦ a / b * bernoulliFactor q z)).comp
      (continuous_snd.comp continuous_snd)
  exact ((continuous_uncurry_gradient_scaledHard a b hT hμ).comp hproj).add
    (hbf.smul ((continuous_maskNoiseVec b hT hμ).comp hproj))

/-- Joint Borel measurability of `(U, x, z) ↦ scaledStochOracle a b μ q U x z` on
`Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool` for `1 ≤ T` and `0 < μ`. -/
theorem measurable_uncurry_scaledStochOracle {d T : ℕ} (a b : ℝ) {μ : ℝ} (q : ℝ)
    (hT : 1 ≤ T) (hμ : 0 < μ) :
    Measurable (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      scaledStochOracle a b μ q p.1 p.2.1 p.2.2) :=
  (continuous_uncurry_scaledStochOracle a b q hT hμ).measurable

/-! ### 2. Calibrated revelation probability and $(p, \sigma)$-BCM oracle validity -/

/-- Calibrated Bernoulli revelation probability $q \in (0, 1]$, equal to $1$ when $\sigma = 0$ and
$\min\{1, (2 (3984 \varepsilon)^p / \sigma^p)^{1 / (p - 1)}\}$ otherwise. -/
noncomputable def revelationProb (p ε σ : ℝ) : ℝ :=
  if σ = 0 then 1 else min 1 ((2 * (3984 * ε) ^ p / σ ^ p) ^ (1 / (p - 1)))

/-- Definitional unfolding of `revelationProb`. -/
theorem revelationProb_def (p ε σ : ℝ) :
    revelationProb p ε σ =
      if σ = 0 then 1 else min 1 ((2 * (3984 * ε) ^ p / σ ^ p) ^ (1 / (p - 1))) := by
  rfl

/-- At zero noise scale $\sigma = 0$, `revelationProb p ε 0 = 1`. -/
@[simp, grind =]
theorem revelationProb_of_zero (p ε : ℝ) : revelationProb p ε 0 = 1 := by
  simp [revelationProb_def]

/-- Strict positivity `0 < revelationProb p ε σ` whenever `0 < ε` and `0 ≤ σ`. -/
theorem revelationProb_pos (p : ℝ) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ) :
    0 < revelationProb p ε σ := by
  rw [revelationProb_def]
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ_pos.ne']
    exact lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)

/-- Upper bound `revelationProb p ε σ ≤ 1` for all `p, ε, σ : ℝ`. -/
theorem revelationProb_le_one (p ε σ : ℝ) : revelationProb p ε σ ≤ 1 := by
  rw [revelationProb_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Reciprocal lower bound on `revelationProb p ε σ` for `1 < p`, `0 < ε`, and `0 ≤ σ`:
$2^{-1/(p-1)} \cdot 3984^{-p/(p-1)} / 2 \cdot ((\sigma / \varepsilon)^{p/(p-1)} + 1) \le 1 / q$. -/
theorem inv_revelationProb_ge {p ε σ : ℝ} (hp : 1 < p) (hε : 0 < ε) (hσ : 0 ≤ σ) :
    (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1))) / 2 *
        (σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) ≤
      1 / revelationProb p ε σ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  set c := (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1)))
  have hc_pos : 0 < c := by positivity
  have hc_le_one : c ≤ 1 := by
    have h2 : (2 : ℝ) ^ (-(1 / (p - 1))) ≤ 1 := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two (by positivity))
    have h3984 : (3984 : ℝ) ^ (-(p / (p - 1))) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3984) (-(p / (p - 1)))]
  set q := revelationProb p ε σ
  have hq_pos : 0 < q := revelationProb_pos p hε hσ
  have hq_le_one : q ≤ 1 := revelationProb_le_one p ε σ
  have h1_le_inv_q : 1 ≤ 1 / q := (one_le_div hq_pos).mpr hq_le_one
  have hc_le_inv_q : c ≤ 1 / q := hc_le_one.trans h1_le_inv_q
  have hterm_le_inv_q : c * (σ ^ (p / (p - 1)) / ε ^ (p / (p - 1))) ≤ 1 / q := by
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [Real.zero_rpow (by positivity : p / (p - 1) ≠ 0), zero_div, mul_zero]
      positivity
    · set A := (2 * (3984 * ε) ^ p / σ ^ p) ^ (1 / (p - 1))
      have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) _
      have hq_le_A : q ≤ A := by
        dsimp only [q]
        rw [revelationProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hσ_pos.ne']
        exact min_le_right 1 A
      have hinv_A_le : 1 / A ≤ 1 / q :=
        one_div_le_one_div_of_le hq_pos hq_le_A
      have hA_eq : A = (2 : ℝ) ^ (1 / (p - 1)) * (3984 : ℝ) ^ (p / (p - 1)) *
          (ε ^ (p / (p - 1)) / σ ^ (p / (p - 1))) := by
        dsimp only [A]
        rw [Real.mul_rpow (by norm_num) hε.le, Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_two (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3984),
          ← Real.rpow_mul hε.le, ← Real.rpow_mul hσ_pos.le,
          show p * (1 / (p - 1)) = p / (p - 1) by ring]
        ring
      have hinv_A_eq : 1 / A = c * (σ ^ (p / (p - 1)) / ε ^ (p / (p - 1))) := by
        rw [hA_eq]
        dsimp only [c]
        rw [Real.rpow_neg zero_le_two, Real.rpow_neg (by norm_num)]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (1 / (p - 1)) := by positivity
        have h3p : (0 : ℝ) < (3984 : ℝ) ^ (p / (p - 1)) := by positivity
        have hεp : (0 : ℝ) < ε ^ (p / (p - 1)) := by positivity
        have hσp : (0 : ℝ) < σ ^ (p / (p - 1)) := by positivity
        field_simp [h2p.ne', h3p.ne', hεp.ne', hσp.ne']
      linarith
  linarith

private lemma norm_scaledStochOracle_sub_gradient_le {d T : ℕ} {a b μ ε : ℝ} (q : ℝ)
    (U : Matrix.Stiefel d T) (hT : 1 ≤ T) (hε : 0 < ε) (hμ : 0 < μ) (hab : a / b = 16 * ε)
    (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    ‖scaledStochOracle a b μ q U x z - gradient (scaledHard a b μ U) x‖ ≤
      3984 * ε * |bernoulliFactor q z| := by
  rw [scaledStochOracle_sub_gradient_eq a b q U hT hμ x z, hab, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : 0 < 16 * ε)]
  set R := globalHardRadius T μ
  set y := Matrix.stiefelTransposeVec U (radialCompression R (b⁻¹ • x))
  set w := radialCompressionFDeriv R (b⁻¹ • x) (Matrix.stiefelVec U (gradient (maskingQ T) y))
  have hw_le : ‖w‖ ≤ 249 := by
    have h1 := (radialCompressionFDeriv R (b⁻¹ • x)).le_opNorm
      (Matrix.stiefelVec U (gradient (maskingQ T) y))
    rw [Matrix.norm_stiefelVec] at h1
    exact h1.trans ((mul_le_mul (norm_radialCompressionFDeriv_le_one
      (globalHardRadius_pos hT hμ) (b⁻¹ • x)) (norm_gradient_maskingQ_le T y)
      (norm_nonneg _) zero_le_one).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hw_le
    (by positivity : 0 ≤ 16 * ε * |bernoulliFactor q z|)).trans_eq (by ring)

private lemma integrable_bernoulliMeasure_real {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (φ : Bool → ℝ) : Integrable φ (bernoulliMeasure q) := by
  have := isProbabilityMeasure_bernoulliMeasure hq₀ hq₁
  exact Integrable.of_finite

private lemma unbiased_scaledStochOracle {d T : ℕ} (a b : ℝ) {μ q : ℝ}
    (U : Matrix.Stiefel d T) (hT : 1 ≤ T) (hμ : 0 < μ) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, scaledStochOracle a b μ q U x z ∂(bernoulliMeasure q) =
      gradient (scaledHard a b μ U) x := by
  rw [integral_bernoulliMeasure hq₀.le hq₁]
  set v := radialCompressionFDeriv (globalHardRadius T μ) (b⁻¹ • x)
    (Matrix.stiefelVec U (gradient (maskingQ T)
      (Matrix.stiefelTransposeVec U
        (radialCompression (globalHardRadius T μ) (b⁻¹ • x)))))
  have hf : scaledStochOracle a b μ q U x false =
      gradient (scaledHard a b μ U) x + (a / b * bernoulliFactor q false) • v :=
    (eq_add_of_sub_eq (scaledStochOracle_sub_gradient_eq a b q U hT hμ x false)).trans
      (add_comm _ _)
  have ht : scaledStochOracle a b μ q U x true =
      gradient (scaledHard a b μ U) x + (a / b * bernoulliFactor q true) • v :=
    (eq_add_of_sub_eq (scaledStochOracle_sub_gradient_eq a b q U hT hμ x true)).trans
      (add_comm _ _)
  rw [hf, ht, smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
  have hsum1 : (1 - q) + q = 1 := sub_add_cancel 1 q
  have hsum0 : (1 - q) * (a / b * bernoulliFactor q false) +
      q * (a / b * bernoulliFactor q true) = 0 := by
    rw [bernoulliFactor_false, bernoulliFactor_true]
    field_simp [hq₀.ne']
    ring
  rw [hsum1, hsum0, one_smul, zero_smul, add_zero]

private lemma integral_norm_scaledStochOracle_sub_rpow_le {d T : ℕ} {a b μ p σ ε : ℝ}
    (U : Matrix.Stiefel d T) (hp₁ : 1 < p) (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hT : 1 ≤ T) (hμ : 0 < μ) (hab : a / b = 16 * ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ‖scaledStochOracle a b μ (revelationProb p ε σ) U x z -
        gradient (scaledHard a b μ U) x‖ ^ p
      ∂(bernoulliMeasure (revelationProb p ε σ)) ≤ σ ^ p := by
  set q := revelationProb p ε σ
  have hq₀ : 0 < q := revelationProb_pos p hε hσ
  have hq₁ : q ≤ 1 := revelationProb_le_one p ε σ
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hpt : ∀ z : Bool,
      ‖scaledStochOracle a b μ q U x z - gradient (scaledHard a b μ U) x‖ ^ p ≤
        (3984 * ε) ^ p * |bernoulliFactor q z| ^ p := fun z ↦ by
    calc ‖scaledStochOracle a b μ q U x z - gradient (scaledHard a b μ U) x‖ ^ p
        ≤ (3984 * ε * |bernoulliFactor q z|) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _)
            (norm_scaledStochOracle_sub_gradient_le q U hT hε hμ hab x z) hp₀.le
      _ = (3984 * ε) ^ p * |bernoulliFactor q z| ^ p :=
          Real.mul_rpow (by positivity) (abs_nonneg _)
  have hint_le :
      ∫ z, ‖scaledStochOracle a b μ q U x z - gradient (scaledHard a b μ U) x‖ ^ p
        ∂(bernoulliMeasure q) ≤
        (3984 * ε) ^ p * ∫ z, |bernoulliFactor q z| ^ p ∂(bernoulliMeasure q) := by
    rw [integral_bernoulliMeasure hq₀.le hq₁, integral_bernoulliMeasure hq₀.le hq₁]
    simp only [smul_eq_mul]
    nlinarith [hpt false, hpt true, sub_nonneg.mpr hq₁]
  rcases eq_or_lt_of_le hq₁ with hq_eq | hq_lt
  · rw [hq_eq] at hint_le ⊢
    rw [integral_abs_bernoulliFactor_one_rpow hp₀, mul_zero] at hint_le
    exact hint_le.trans (Real.rpow_nonneg hσ p)
  · have hσ_ne : σ ≠ 0 := by
      intro h0
      have : q = 1 := by dsimp only [q]; rw [h0, revelationProb_of_zero]
      linarith
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ hσ_ne.symm
    set B := 2 * (3984 * ε) ^ p / σ ^ p
    have hB_pos : 0 < B := by positivity
    have hq_val : q = B ^ (1 / (p - 1)) := by
      have hdef : q = min 1 (B ^ (1 / (p - 1))) := by
        dsimp only [q, B]; rw [revelationProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hσ_ne]
      rw [hdef] at hq_lt ⊢
      exact min_eq_right (le_of_lt (by
        by_contra hnot
        rw [min_eq_left (not_lt.mp hnot)] at hq_lt
        exact lt_irrefl 1 hq_lt))
    have hqp_eq : q ^ (1 - p) = B⁻¹ := by
      have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp₁).ne'
      rw [hq_val, ← Real.rpow_mul hB_pos.le,
        show 1 / (p - 1) * (1 - p) = -1 by field_simp [hp1_ne]; ring,
        Real.rpow_neg_one]
    have hbern := integral_abs_bernoulliFactor_rpow_le hq₀ hq₁ hp₁
    have hprod_le : (3984 * ε) ^ p * (2 * q ^ (1 - p)) = σ ^ p := by
      rw [hqp_eq]
      dsimp only [B]
      have hnum : (0 : ℝ) < (3984 * ε) ^ p := by positivity
      have hden : (0 : ℝ) < σ ^ p := by positivity
      field_simp [hnum.ne', hden.ne']
    exact hint_le.trans ((mul_le_mul_of_nonneg_left hbern (by positivity)).trans_eq hprod_le)

/-- **Parametric $(p, \sigma)$-BCM oracle validity of `scaledStochOracle`** under
`bernoulliMeasure (revelationProb p ε σ)` when `1 < p ≤ 2`, `0 ≤ σ`, `0 < ε`, `1 ≤ T`, `0 < μ`,
and `a / b = 16 * ε`. -/
theorem isPBCMOracle_scaledStochOracle {d T : ℕ} {a b μ p σ ε : ℝ}
    (U : Matrix.Stiefel d T) (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hT : 1 ≤ T) (hμ : 0 < μ) (hab : a / b = 16 * ε) :
    IsPBCMOracle p σ (bernoulliMeasure (revelationProb p ε σ)) (scaledHard a b μ U)
      (scaledStochOracle a b μ (revelationProb p ε σ) U) := by
  let q := revelationProb p ε σ
  have hq₀ : 0 < q := revelationProb_pos p hε hσ
  have hq₁ : q ≤ 1 := revelationProb_le_one p ε σ
  have hmeas_g : Measurable (Function.uncurry (scaledStochOracle a b μ q U)) := by
    have hfun : Function.uncurry (scaledStochOracle a b μ q U) =
        (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
          scaledStochOracle a b μ q p.1 p.2.1 p.2.2) ∘
          (fun r : EuclideanSpace ℝ (Fin d) × Bool ↦ (U, r)) := rfl
    rw [hfun]
    exact (measurable_uncurry_scaledStochOracle a b q hT hμ).comp
      (measurable_const.prodMk measurable_id)
  refine (isPBCMOracle_iff p σ (bernoulliMeasure q) (scaledHard a b μ U)
    (scaledStochOracle a b μ q U)).mpr
    ⟨hp₁, hp₂, hσ, hmeas_g, fun x ↦ integrable_bernoulliMeasure_real hq₀.le hq₁ _,
      unbiased_scaledStochOracle a b U hT hμ hq₀ hq₁,
      integral_norm_scaledStochOracle_sub_rpow_le U hp₁ hσ hε hT hμ hab⟩

/-- **Oracle validity of `hardStochOracle`**: for `1 ≤ T`, `0 < L₀`, `0 < L₁`, `0 < ε`,
`1 < p ≤ 2`, and `0 ≤ σ`, setting `q = revelationProb p ε σ` yields a valid $(p, \sigma)$-BCM
first-order oracle for `hardScaledObj L₀ L₁ ε U`, satisfying unbiasedness and the $p$-th central
moment bound $\mathbb{E}_Z[\|\mathsf{O}_{f_U}(x; Z) - \nabla f_U(x)\|^p] \le \sigma^p$ for all
$x \in \mathbb{R}^d$. -/
theorem hardStochOracle_validity {d T : ℕ} {L₀ L₁ ε p σ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) :
    let q := revelationProb p ε σ
    IsPBCMOracle p σ (bernoulliMeasure q) (hardScaledObj L₀ L₁ ε U)
      (hardStochOracle L₀ L₁ ε q U) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ∫ z, hardStochOracle L₀ L₁ ε q U x z ∂(bernoulliMeasure q) =
        gradient (hardScaledObj L₀ L₁ ε U) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ∫ z, ‖hardStochOracle L₀ L₁ ε q U x z - gradient (hardScaledObj L₀ L₁ ε U) x‖ ^ p
        ∂(bernoulliMeasure q) ≤ σ ^ p) := by
  dsimp only
  have hpbcm : IsPBCMOracle p σ (bernoulliMeasure (revelationProb p ε σ))
      (hardScaledObj L₀ L₁ ε U) (hardStochOracle L₀ L₁ ε (revelationProb p ε σ) U) := by
    rw [hardScaledObj_def, hardStochOracle_def]
    exact isPBCMOracle_scaledStochOracle U hp₁ hp₂ hσ hε hT (hardMu_pos hL₀ hL₁ hε)
      (hardScaleA_div_hardScaleB hL₁.ne' ε)
  exact ⟨hpbcm, hpbcm.integral_eq_gradient, hpbcm.integral_norm_sub_rpow_le⟩

/-! ### 3. Distributional SFO instances and high-probability randomized hardness -/

/-- Parametric Stiefel-uniform distributional SFO problem instance on $\mathbb{R}^d$ over
`Idx := Matrix.Stiefel d T` (`T ≤ d`) and `Sample := Bool` under
`bernoulliMeasure (revelationProb p ε σ)`. -/
noncomputable def scaledHardDistSFO {d T : ℕ} (hTd : T ≤ d) (hT : 1 ≤ T)
    {L₀ L₁ Δ σ p ε a b μ : ℝ}
    (hmem : ∀ U : Matrix.Stiefel d T, scaledHard a b μ U ∈ funcClass d L₀ L₁ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) (hε : 0 < ε) (hμ : 0 < μ)
    (hab : a / b = 16 * ε) :
    DistributionalSFO d L₀ L₁ Δ σ p :=
  have := isProbabilityMeasure_bernoulliMeasure
    (revelationProb_pos p hε hσ).le (revelationProb_le_one p ε σ)
  { Idx := Matrix.Stiefel d T
    idxMeasure := Matrix.stiefelUniformMeasure d T hTd
    Sample := Bool
    sampleMeasure := bernoulliMeasure (revelationProb p ε σ)
    obj := scaledHard a b μ
    obj_mem := hmem
    measurable_grad := measurable_uncurry_gradient_scaledHard a b hT hμ
    oracle := fun U ↦ scaledStochOracle a b μ (revelationProb p ε σ) U
    measurable_oracle :=
      measurable_uncurry_scaledStochOracle a b (revelationProb p ε σ) hT hμ
    isPBCM := fun U ↦ isPBCMOracle_scaledStochOracle U hp₁ hp₂ hσ hε hT hμ hab }

/-- Calibrated $(L_0, L_1)$-smooth Stiefel-uniform distributional SFO instance on $\mathbb{R}^d$
built from `hardScaledObj L₀ L₁ ε` and `hardStochOracle L₀ L₁ ε (revelationProb p ε σ)`. -/
noncomputable def hardDistSFO {d T : ℕ} (hTd : T ≤ d) (hT : 1 ≤ T)
    {L₀ L₁ Δ σ p ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    (hΔ : 2 * hardScaleA L₁ ε * (T : ℝ) ≤ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) :
    DistributionalSFO d L₀ L₁ Δ σ p :=
  scaledHardDistSFO hTd hT
    (a := hardScaleA L₁ ε) (b := hardScaleB L₁) (μ := hardMu L₀ L₁ ε)
    (fun U ↦ hardScaledObj_def L₀ L₁ ε U ▸ hardScaledObj_mem_funcClass U hT hL₀ hL₁ hε hΔ)
    hp₁ hp₂ hσ hε (hardMu_pos hL₀ hL₁ hε) (hardScaleA_div_hardScaleB hL₁.ne' ε)

/-- Definitional unfolding of `hardDistSFO`. -/
theorem hardDistSFO_def {d T : ℕ} (hTd : T ≤ d) (hT : 1 ≤ T)
    {L₀ L₁ Δ σ p ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    (hΔ : 2 * hardScaleA L₁ ε * (T : ℝ) ≤ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) :
    hardDistSFO hTd hT hL₀ hL₁ hε hΔ hp₁ hp₂ hσ =
      scaledHardDistSFO hTd hT
        (a := hardScaleA L₁ ε) (b := hardScaleB L₁) (μ := hardMu L₀ L₁ ε)
        (fun U ↦ hardScaledObj_def L₀ L₁ ε U ▸ hardScaledObj_mem_funcClass U hT hL₀ hL₁ hε hΔ)
        hp₁ hp₂ hσ hε (hardMu_pos hL₀ hL₁ hε) (hardScaleA_div_hardScaleB hL₁.ne' ε) := by
  rfl

/-- Calibrated standard $(L_0, 0)$-smooth Stiefel-uniform distributional SFO instance on
$\mathbb{R}^d$ built from `smoothScaledObj L₀ ε` and
`scaledStochOracle (smoothScaleA L₀ ε) (smoothScaleB L₀ ε) (1 / 100) (revelationProb p ε σ)`. -/
noncomputable def smoothDistSFO {d T : ℕ} (hTd : T ≤ d) (hT : 1 ≤ T)
    {L₀ Δ σ p ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hΔ : 2 * smoothScaleA L₀ ε * (T : ℝ) ≤ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) :
    DistributionalSFO d L₀ 0 Δ σ p :=
  scaledHardDistSFO hTd hT
    (a := smoothScaleA L₀ ε) (b := smoothScaleB L₀ ε) (μ := 1 / 100)
    (fun U ↦ smoothScaledObj_def L₀ ε U ▸ smoothScaledObj_mem_funcClass U hT hL₀ le_rfl hε hΔ)
    hp₁ hp₂ hσ hε (by norm_num) (smoothScaleA_div_smoothScaleB hL₀.ne' hε.ne')

/-- Definitional unfolding of `smoothDistSFO`. -/
theorem smoothDistSFO_def {d T : ℕ} (hTd : T ≤ d) (hT : 1 ≤ T)
    {L₀ Δ σ p ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hΔ : 2 * smoothScaleA L₀ ε * (T : ℝ) ≤ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) :
    smoothDistSFO hTd hT hL₀ hε hΔ hp₁ hp₂ hσ =
      scaledHardDistSFO hTd hT
        (a := smoothScaleA L₀ ε) (b := smoothScaleB L₀ ε) (μ := 1 / 100)
        (fun U ↦ smoothScaledObj_def L₀ ε U ▸
          smoothScaledObj_mem_funcClass U hT hL₀ le_rfl hε hΔ)
        hp₁ hp₂ hσ hε (by norm_num) (smoothScaleA_div_smoothScaleB hL₀.ne' hε.ne') := by
  rfl

/-- The rotation dimension bound `⌈T + 32 R^2 log(2 T^2 / (q δ))⌉ ≤ d` implies `T ≤ d` whenever
`1 ≤ T`, `0 < δ ≤ 1`, and `0 < q ≤ 1`. -/
theorem le_of_rotation_dim_bound {d T : ℕ} {δ q : ℝ} (R : ℝ)
    (hT : 1 ≤ T) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hd : Nat.ceil ((T : ℝ) + 32 * R ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / (q * δ))) ≤ d) :
    T ≤ d := by
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hqd_le_one : q * δ ≤ 1 := (mul_le_mul hq₁ hδ₁ hδ₀.le zero_le_one).trans_eq (one_mul 1)
  have harg_ge_one : 1 ≤ 2 * (T : ℝ) ^ 2 / (q * δ) := by
    rw [le_div_iff₀ (mul_pos hq₀ hδ₀)]
    nlinarith [sq_nonneg ((T : ℝ) - 1)]
  have hlog_nn : 0 ≤ Real.log (2 * (T : ℝ) ^ 2 / (q * δ)) := Real.log_nonneg harg_ge_one
  have hT_le_d : (T : ℝ) ≤ (d : ℝ) := by
    calc (T : ℝ)
        ≤ (T : ℝ) + 32 * R ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / (q * δ)) :=
          le_add_of_nonneg_right (by positivity)
      _ ≤ (Nat.ceil ((T : ℝ) + 32 * R ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / (q * δ))) : ℝ) :=
          Nat.le_ceil _
      _ ≤ (d : ℝ) := by exact_mod_cast hd
  exact_mod_cast hT_le_d

private noncomputable def scaledEncode {d T : ℕ} (R b : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin T) :=
  Matrix.stiefelTransposeVec U (radialCompression R (b⁻¹ • x))

private noncomputable def scaledDecode {d T : ℕ} (a b μ R : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin d) :=
  (a / b) • radialCompressionFDeriv R (b⁻¹ • x) (Matrix.stiefelVec U v) + (a * μ / b ^ 2) • x

private noncomputable def scaledSimOracle {d T N : ℕ} (a b μ q : ℝ) (U : Matrix.Stiefel d T)
    (ξ : Fin N → Bool) (j : Fin N) (x : EuclideanSpace ℝ (Fin d)) (z : Bool) :
    EuclideanSpace ℝ (Fin d) :=
  let R := globalHardRadius T μ
  let m := min T (activeCoinCount ({true} : Set Bool) ξ (j.val + 1))
  scaledDecode a b μ R U x
    (coordTrunc m (stochChainGrad T q (coordTrunc m (scaledEncode R b U x)) z))

private noncomputable def prefixEncode {d k : ℕ} (T : ℕ) (R b : ℝ) (m : ℕ) (hm : m ≤ k)
    (cols : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun i : Fin T ↦
    if hi : i.val < m then ⟪cols ⟨i.val, hi.trans_le hm⟩, radialCompression R (b⁻¹ • x)⟫ else 0)

private noncomputable def prefixVec {d T k : ℕ} (hk : k ≤ T) (m : ℕ)
    (cols : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin k, (if i.val < m then v ⟨i.val, i.isLt.trans_le hk⟩ else 0) • cols i

private noncomputable def prefixSimOracle {d T N k : ℕ} (a b μ q : ℝ) (hk : k ≤ T)
    (ξ : Fin N → Bool) (cols : Fin k → EuclideanSpace ℝ (Fin d))
    (j : Fin N) (x : EuclideanSpace ℝ (Fin d)) (z : Bool) : EuclideanSpace ℝ (Fin d) :=
  let R := globalHardRadius T μ
  let m := min k (min T (activeCoinCount ({true} : Set Bool) ξ (j.val + 1)))
  have hm : m ≤ k := min_le_left _ _
  (a / b) • radialCompressionFDeriv R (b⁻¹ • x)
      (prefixVec hk m cols (stochChainGrad T q (prefixEncode T R b m hm cols x) z)) +
    (a * μ / b ^ 2) • x

private lemma coordTrunc_scaledEncode_eq_prefixEncode {d T k : ℕ} (R b : ℝ) (hk : k ≤ T)
    (m : ℕ) (hm : m ≤ k) (U : Matrix.Stiefel d T) (x : EuclideanSpace ℝ (Fin d)) :
    coordTrunc m (scaledEncode R b U x) =
      prefixEncode T R b m hm
        (fun i : Fin k ↦ Matrix.stiefelCol U ⟨i.val, i.isLt.trans_le hk⟩) x := by
  ext i
  rw [coordTrunc_apply]
  dsimp only [scaledEncode, prefixEncode]
  rw [PiLp.toLp_apply]
  split_ifs with hi
  · rw [Matrix.stiefelTransposeVec_apply]
  · rfl

private lemma stiefelVec_coordTrunc_eq_prefixVec {d T k : ℕ} (hk : k ≤ T) (m : ℕ) (hm : m ≤ k)
    (U : Matrix.Stiefel d T) (v : EuclideanSpace ℝ (Fin T)) :
    Matrix.stiefelVec U (coordTrunc m v) =
      prefixVec hk m (fun i : Fin k ↦ Matrix.stiefelCol U ⟨i.val, i.isLt.trans_le hk⟩) v := by
  rw [Matrix.stiefelVec_def]
  dsimp only [prefixVec]
  let emb : Fin k ↪ Fin T := Fin.castLEEmb hk
  have hmap :
      (∑ i : Fin k, (if i.val < m then v ⟨i.val, i.isLt.trans_le hk⟩ else 0) •
          Matrix.stiefelCol U ⟨i.val, i.isLt.trans_le hk⟩) =
        ∑ j ∈ Finset.univ.map emb, coordTrunc m v j • Matrix.stiefelCol U j := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = coordTrunc m v ⟨i.val, i.isLt.trans_le hk⟩ •
      Matrix.stiefelCol U ⟨i.val, i.isLt.trans_le hk⟩
    rw [coordTrunc_apply]
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
  rw [coordTrunc_apply]
  have hge : k ≤ j.val := by
    by_contra hlt
    exact hj_not (Finset.mem_map.mpr ⟨⟨j.val, not_le.mp hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [ite_eq_right_iff.mpr fun hjm ↦ absurd (hjm.trans_le hm) (not_lt.mpr hge), zero_smul]

private lemma continuous_prefixSimOracle {d T N k : ℕ} (a b : ℝ) {μ : ℝ} (q : ℝ)
    (hT : 1 ≤ T) (hμ : 0 < μ) (hk : k ≤ T) (ξ : Fin N → Bool) (j : Fin N) :
    Continuous (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
      prefixSimOracle a b μ q hk ξ p.1 j p.2.1 p.2.2) := by
  set R := globalHardRadius T μ
  have hR := globalHardRadius_pos hT hμ
  set m := min k (min T (activeCoinCount ({true} : Set Bool) ξ (j.val + 1)))
  have hm : m ≤ k := min_le_left _ _
  have hbx : Continuous
      (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
        b⁻¹ • p.2.1) :=
    (continuous_const (y := b⁻¹)).smul (continuous_fst.comp continuous_snd)
  have hρ : Continuous
      (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
        radialCompression R (b⁻¹ • p.2.1)) :=
    (contDiff_radialCompression hR).continuous.comp hbx
  have hy : Continuous
      (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
        prefixEncode T R b m hm p.1 p.2.1) := by
    dsimp only [prefixEncode]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
      exact ((continuous_apply (⟨i.val, hi.trans_le hm⟩ : Fin k)).comp continuous_fst).inner hρ
    · simp only [hi, ↓reduceDIte]
      exact continuous_const
  have hg : Continuous
      (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
        stochChainGrad T q (prefixEncode T R b m hm p.1 p.2.1) p.2.2) := by
    have heq :
        (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
          stochChainGrad T q (prefixEncode T R b m hm p.1 p.2.1) p.2.2) = fun p ↦
          gradient (hardChain T) (prefixEncode T R b m hm p.1 p.2.1) +
            bernoulliFactor q p.2.2 • gradient (maskingQ T) (prefixEncode T R b m hm p.1 p.2.1) :=
      funext fun p ↦ stochChainGrad_eq T q _ _
    rw [heq]
    have hbf : Continuous
        (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
          bernoulliFactor q p.2.2) :=
      (continuous_of_discreteTopology (f := bernoulliFactor q)).comp
        (continuous_snd.comp continuous_snd)
    exact ((contDiff_one_gradient_hardChain T).continuous.comp hy).add
      (hbf.smul ((continuous_gradient_maskingQ T).comp hy))
  have hw : Continuous
      (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × Bool ↦
        prefixVec hk m p.1 (stochChainGrad T q (prefixEncode T R b m hm p.1 p.2.1) p.2.2)) := by
    dsimp only [prefixVec]
    refine continuous_sum_finset Finset.univ fun i _ ↦ ?_
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceIte]
      exact (((PiLp.continuous_apply 2 _ ⟨i.val, hi.trans_le (hm.trans hk)⟩).comp hg).smul
        ((continuous_apply i).comp continuous_fst))
    · simp only [hi, ↓reduceIte, zero_smul]
      exact continuous_const
  exact ((continuous_const (y := a / b)).smul
      (continuous_radialCompressionFDeriv_comp hR hbx hw)).add
    ((continuous_const (y := a * μ / b ^ 2)).smul (continuous_fst.comp continuous_snd))

private lemma measurable_activeCoinCount {N : ℕ} (m : ℕ) :
    Measurable (fun ξ : Fin N → Bool ↦ activeCoinCount ({true} : Set Bool) ξ m) := by
  classical
  have heq : (fun ξ : Fin N → Bool ↦ activeCoinCount ({true} : Set Bool) ξ m) =
      fun ξ ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val < m),
        if ξ s = true then (1 : ℕ) else 0 := by
    ext ξ; simp [activeCoinCount_def]
  rw [heq]
  exact Finset.measurable_sum _ fun s _ ↦
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply s))
      measurable_const measurable_const

private noncomputable def scaledSimStepAt {d T : ℕ} (a b μ q : ℝ) (m : ℕ)
    (p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool) : EuclideanSpace ℝ (Fin d) :=
  let R := globalHardRadius T μ
  scaledDecode a b μ R p.1 p.2.1
    (coordTrunc m (stochChainGrad T q (coordTrunc m (scaledEncode R b p.1 p.2.1)) p.2.2))

private lemma continuous_scaledSimStepFixed {d T : ℕ} (a b : ℝ) {μ : ℝ} (q : ℝ)
    (hT : 1 ≤ T) (hμ : 0 < μ) (m : ℕ) :
    Continuous (scaledSimStepAt (d := d) (T := T) a b μ q m) := by
  set R := globalHardRadius T μ
  have hR := globalHardRadius_pos hT hμ
  have hbx : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      b⁻¹ • p.2.1) :=
    (continuous_const (y := b⁻¹)).smul (continuous_fst.comp continuous_snd)
  have hρ : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      radialCompression R (b⁻¹ • p.2.1)) :=
    (contDiff_radialCompression hR).continuous.comp hbx
  have hUt : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      scaledEncode R b p.1 p.2.1) := by
    dsimp only [scaledEncode]
    rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      Matrix.stiefelTransposeVec_def p.1 (radialCompression R (b⁻¹ • p.2.1))]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      ((Matrix.continuous_stiefelCol j).comp continuous_fst).inner hρ)
  have hy_m : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      coordTrunc m (scaledEncode R b p.1 p.2.1)) :=
    (continuous_coordTrunc m).comp hUt
  have hg : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      stochChainGrad T q (coordTrunc m (scaledEncode R b p.1 p.2.1)) p.2.2) := by
    have heq :
        (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
          stochChainGrad T q (coordTrunc m (scaledEncode R b p.1 p.2.1)) p.2.2) = fun p ↦
          gradient (hardChain T) (coordTrunc m (scaledEncode R b p.1 p.2.1)) +
            bernoulliFactor q p.2.2 •
              gradient (maskingQ T) (coordTrunc m (scaledEncode R b p.1 p.2.1)) :=
      funext fun p ↦ stochChainGrad_eq T q _ _
    rw [heq]
    have hbf : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
        bernoulliFactor q p.2.2) :=
      (continuous_of_discreteTopology (f := bernoulliFactor q)).comp
        (continuous_snd.comp continuous_snd)
    exact ((contDiff_one_gradient_hardChain T).continuous.comp hy_m).add
      (hbf.smul ((continuous_gradient_maskingQ T).comp hy_m))
  have hg_m : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      coordTrunc m (stochChainGrad T q (coordTrunc m (scaledEncode R b p.1 p.2.1)) p.2.2)) :=
    (continuous_coordTrunc m).comp hg
  have hw : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      Matrix.stiefelVec p.1
        (coordTrunc m
          (stochChainGrad T q (coordTrunc m (scaledEncode R b p.1 p.2.1)) p.2.2))) := by
    rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) × Bool ↦
      Matrix.stiefelVec_def p.1 _]
    exact continuous_sum_finset Finset.univ fun j _ ↦
      ((PiLp.continuous_apply 2 _ j).comp hg_m).smul
        ((Matrix.continuous_stiefelCol j).comp continuous_fst)
  unfold scaledSimStepAt scaledDecode
  exact ((continuous_const (y := a / b)).smul
      (continuous_radialCompressionFDeriv_comp hR hbx hw)).add
    ((continuous_const (y := a * μ / b ^ 2)).smul (continuous_fst.comp continuous_snd))

private lemma measurable_uncurry_nat_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {K : ℕ} {idx : α → ℕ} (hidx : Measurable idx) (hbound : ∀ a, idx a < K)
    {F : ℕ → α → β} (hF : ∀ m < K, Measurable (F m)) :
    Measurable (fun a : α ↦ F (idx a) a) := by
  intro s hs
  have hpre : (fun a : α ↦ F (idx a) a) ⁻¹' s =
      ⋃ m : Fin K, (idx ⁻¹' {m.val}) ∩ (F m.val ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ha ↦ ⟨⟨idx a, hbound a⟩, rfl, ha⟩, fun ⟨m, hm, ha⟩ ↦ ?_⟩
    rw [hm]
    exact ha
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    (hidx (measurableSet_singleton m.val)).inter (hF m.val m.isLt hs)

private lemma measurable_scaledSimOracle {d T N : ℕ} {Seed : Type*} [MeasurableSpace Seed]
    (a b : ℝ) {μ : ℝ} (q : ℝ) (hT : 1 ≤ T) (hμ : 0 < μ) (j : Fin N) :
    Measurable
      (fun p : (Matrix.Stiefel d T × (Seed × (Fin N → Bool))) × EuclideanSpace ℝ (Fin d) × Bool ↦
        scaledSimOracle a b μ q p.1.1 p.1.2.2 j p.2.1 p.2.2) := by
  have hidx : Measurable
      (fun p : (Matrix.Stiefel d T × (Seed × (Fin N → Bool))) × EuclideanSpace ℝ (Fin d) × Bool ↦
        min T (activeCoinCount ({true} : Set Bool) p.1.2.2 (j.val + 1))) :=
    (measurable_const.min (measurable_activeCoinCount (j.val + 1))).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact measurable_uncurry_nat_fin (K := T + 1) hidx
    (fun _ ↦ Nat.lt_succ_of_le (min_le_left _ _))
    (fun m _ ↦ (continuous_scaledSimStepFixed a b q hT hμ m).measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

private lemma stochChainGrad_noStep_prop {T : ℕ} (q : ℝ) :
    ∀ z ∈ (Set.univ : Set Bool) \ ({true} : Set Bool), ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin T)),
      coordProg (1 / 4) y ≤ k →
        coordProg 0 (stochChainGrad T q y z) ≤ k ∧
          stochChainGrad T q y z = coordTrunc k (stochChainGrad T q (coordTrunc k y) z) := by
  intro z hz k y hyk
  have hz_false : z = false := by
    cases z
    · rfl
    · exact False.elim (hz.2 rfl)
  subst hz_false
  by_cases hk : k < T
  · have hy : ∀ i : Fin T, k ≤ i.val → |y i| ≤ 1 / 4 :=
      fun i hi ↦ abs_le_of_coordProg_le hyk hi
    have hprog := coordProg_stochChainGrad_false_le hk q hy
    have htrunc := (stochChainGrad_false_supp_and_trunc hk q hy).2
    refine ⟨hprog, ?_⟩
    rw [← htrunc, coordTrunc_eq_self_of_coordProg_zero_le hprog]
  · have hTk : T ≤ k := not_lt.mp hk
    exact ⟨(coordProg_le 0 _).trans hTk, by rw [coordTrunc_of_ge hTk, coordTrunc_of_ge hTk]⟩

private lemma stochChainGrad_oneStep_prop {T : ℕ} (q : ℝ) :
    ∀ z ∈ (Set.univ : Set Bool), ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin T)),
      coordProg (1 / 4) y ≤ k →
        coordProg 0 (stochChainGrad T q y z) ≤ k + 1 ∧
          stochChainGrad T q y z =
            coordTrunc (min T (k + 1)) (stochChainGrad T q (coordTrunc (min T (k + 1)) y) z) := by
  intro z _ k y hyk
  by_cases hk : k < T
  · have hmin : min T (k + 1) = k + 1 := min_eq_right (Nat.succ_le_of_lt hk)
    rw [hmin]
    have hy : ∀ i : Fin T, k ≤ i.val → |y i| ≤ 1 / 4 :=
      fun i hi ↦ abs_le_of_coordProg_le hyk hi
    cases z
    · have hprog : coordProg 0 (stochChainGrad T q y false) ≤ k + 1 :=
        (coordProg_stochChainGrad_false_le hk q hy).trans (Nat.le_succ k)
      have hy_t1 : ∀ i : Fin T, k ≤ i.val → |coordTrunc (k + 1) y i| ≤ 1 / 4 := fun i hi ↦ by
        rw [coordTrunc_apply]
        split_ifs
        · exact hy i hi
        · norm_num
      have htrunc : stochChainGrad T q y false = stochChainGrad T q (coordTrunc (k + 1) y) false :=
        calc stochChainGrad T q y false
            = stochChainGrad T q (coordTrunc k y) false :=
              (stochChainGrad_false_supp_and_trunc hk q hy).2
          _ = stochChainGrad T q (coordTrunc k (coordTrunc (k + 1) y)) false := by
              rw [coordTrunc_coordTrunc, min_eq_left (Nat.le_succ k)]
          _ = stochChainGrad T q (coordTrunc (k + 1) y) false :=
              (stochChainGrad_false_supp_and_trunc hk q hy_t1).2.symm
      refine ⟨hprog, ?_⟩
      rw [← htrunc, coordTrunc_eq_self_of_coordProg_zero_le hprog]
    · have hprog := coordProg_stochChainGrad_true_le hk q hy
      have htrunc := (stochChainGrad_true_supp_and_trunc hk q hy).2
      refine ⟨hprog, ?_⟩
      rw [← htrunc, coordTrunc_eq_self_of_coordProg_zero_le hprog]
  · have hTk : T ≤ k := not_lt.mp hk
    have hmin : min T (k + 1) = T := min_eq_left (hTk.trans (Nat.le_succ k))
    rw [hmin]
    exact ⟨(coordProg_le 0 _).trans (hTk.trans (Nat.le_succ k)),
      by rw [coordTrunc_of_ge le_rfl, coordTrunc_of_ge le_rfl]⟩

/-- **High-probability randomized gradient lower bound (`scaledStochOracle_randomized_hardness`).**
For `1 ≤ T`, `0 < δ < 1`, `0 < q ≤ 1`, `0 < b`, `0 < ε`, `a / b = 16 * ε`, `0 < μ ≤ 1 / 100`,
dimension `d ≥ ⌈T + 32 R^2 log(2 T^2 / (q δ))⌉` (`R = globalHardRadius T μ`), any randomized
first-order algorithm `alg`, and any query count `N` with `(N : ℝ) ≤ (T - log(2 / δ)) / (2 q)`,
with probability at least `1 - δ` over `(U, r, ξ)` all `N` queries satisfy
`4 * ε ≤ ‖gradient (scaledHard a b μ U) x^{(t)}‖`. -/
theorem scaledStochOracle_randomized_hardness {d T : ℕ} (hT : 1 ≤ T)
    {δ q a b ε μ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hb : 0 < b) (hε : 0 < ε) (hab : a / b = 16 * ε)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100)
    (hd : Nat.ceil
      ((T : ℝ) + 32 * globalHardRadius T μ ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / (q * δ))) ≤ d)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    {N : ℕ} (hN : (N : ℝ) ≤ ((T : ℝ) - Real.log (2 / δ)) / (2 * q)) :
    let hTd : T ≤ d := le_of_rotation_dim_bound (globalHardRadius T μ) hT hδ₀ hδ₁.le hq₀ hq₁ hd
    let μ_joint := (Matrix.stiefelUniformMeasure d T hTd).prod
      (alg.seedMeasure.prod (Measure.pi fun _ : Fin N ↦ bernoulliMeasure q))
    1 - δ ≤ μ_joint.real
      {ω | ∀ t : Fin N,
        4 * ε ≤ ‖gradient (scaledHard a b μ ω.1)
          (algQueryFin alg (scaledStochOracle a b μ q ω.1) ω.2.1 ω.2.2 t)‖} := by
  dsimp only
  have hTd : T ≤ d := le_of_rotation_dim_bound (globalHardRadius T μ) hT hδ₀ hδ₁.le hq₀ hq₁ hd
  have := isProbabilityMeasure_bernoulliMeasure hq₀.le hq₁
  set μ_U := Matrix.stiefelUniformMeasure d T hTd
  set μ_coin := Measure.pi fun _ : Fin N ↦ bernoulliMeasure q
  set μ_alg := alg.seedMeasure.prod μ_coin
  set μ_joint := μ_U.prod μ_alg
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have huniv :
        {ω : Matrix.Stiefel d T × (alg.Seed × (Fin 0 → Bool)) |
          ∀ t : Fin 0, 4 * ε ≤ ‖gradient (scaledHard a b μ ω.1)
            (algQueryFin alg (scaledStochOracle a b μ q ω.1) ω.2.1 ω.2.2 t)‖} = Set.univ := by
      ext ω; simp
    have hprob1 : μ_joint.real Set.univ = 1 := by
      rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [huniv, hprob1]
    linarith
  set R := globalHardRadius T μ
  have hR : 0 < R := globalHardRadius_pos hT hμ₀
  have ha : 0 ≤ a := by
    have ha_eq : a = 16 * ε * b := (div_eq_iff hb.ne').mp hab
    rw [ha_eq]; positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog2δ_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ₀).mpr (by linarith))
  have h2qN_le : 2 * q * (N : ℝ) ≤ (T : ℝ) := by
    have h1 : 2 * q * (N : ℝ) ≤ (T : ℝ) - Real.log (2 / δ) :=
      (le_div_iff₀' (by positivity : 0 < 2 * q)).mp hN
    linarith
  have hqNT_le_half : q * (N : ℝ) / (T : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hT_pos]
    linarith
  let E_coin : Set (Matrix.Stiefel d T × (alg.Seed × (Fin N → Bool))) :=
    {ω | T ≤ activeCoinCount ({true} : Set Bool) ω.2.2 N}
  let E_rot_pair : Fin N → Fin T → Set (Matrix.Stiefel d T × (alg.Seed × (Fin N → Bool))) :=
    fun s j ↦
      {ω | min T (activeCoinCount ({true} : Set Bool) ω.2.2 s.val) ≤ j.val ∧
        1 / 4 < |scaledEncode R b ω.1
          (algSimQueryFin alg (scaledSimOracle a b μ q ω.1 ω.2.2) ω.2.1 ω.2.2 s) j|}
  let E_rot : Set (Matrix.Stiefel d T × (alg.Seed × (Fin N → Bool))) :=
    ⋃ (s : Fin N) (j : Fin T), E_rot_pair s j
  have hE_coin_meas : MeasurableSet E_coin :=
    measurableSet_Ici.preimage
      ((measurable_activeCoinCount N).comp (measurable_snd.comp measurable_snd))
  have hE_coin_le : μ_joint E_coin ≤ ENNReal.ofReal (δ / 2) := by
    let hdec := Classical.decPred (· ∈ ({true} : Set Bool))
    let E_coin_base : Set (Fin N → Bool) :=
      {ξ : Fin N → Bool | T ≤ ∑ s : Fin N, if ξ s ∈ ({true} : Set Bool) then 1 else 0}
    have hE_coin_prod : E_coin = Set.univ ×ˢ (Set.univ ×ˢ E_coin_base) := by
      ext ⟨U, r, ξ⟩
      simp [E_coin, E_coin_base, activeCoinCount_horizon_eq]
    have hbase_real : μ_coin.real E_coin_base ≤ δ / 2 :=
      measureReal_indicator_sum_ge_le (measurableSet_singleton true) hq₀ hq₁
        (bernoulliMeasure_real_singleton_true hq₀.le hq₁).le hδ₀ hδ₁ hN
    have hbase_enn : μ_coin E_coin_base ≤ ENNReal.ofReal (δ / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ_coin E_coin_base), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hbase_real
    rw [hE_coin_prod]
    dsimp only [μ_joint, μ_alg]
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
    exact hbase_enn
  have hE_rot_pair_meas : ∀ (s : Fin N) (j : Fin T), MeasurableSet (E_rot_pair s j) := by
    intro s j
    have h1 : MeasurableSet
        {ω : Matrix.Stiefel d T × (alg.Seed × (Fin N → Bool)) |
          min T (activeCoinCount ({true} : Set Bool) ω.2.2 s.val) ≤ j.val} :=
      measurableSet_Iic.preimage
        ((measurable_const.min (measurable_activeCoinCount s.val)).comp
          (measurable_snd.comp measurable_snd))
    have hsim_q : Measurable
        (fun ω : Matrix.Stiefel d T × (alg.Seed × (Fin N → Bool)) ↦
          algSimQueryFin alg (scaledSimOracle a b μ q ω.1 ω.2.2) ω.2.1 ω.2.2 s) :=
      measurable_algSimQueryFin_comp alg
        (fun j_step ↦ measurable_scaledSimOracle a b q hT hμ₀ j_step)
        (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd) s
    have h2 : MeasurableSet
        {ω : Matrix.Stiefel d T × (alg.Seed × (Fin N → Bool)) |
          (1 / 4 : ℝ) < |scaledEncode R b ω.1
            (algSimQueryFin alg (scaledSimOracle a b μ q ω.1 ω.2.2) ω.2.1 ω.2.2 s) j|} := by
      have hval : Measurable
          (fun ω : Matrix.Stiefel d T × (alg.Seed × (Fin N → Bool)) ↦
            |⟪Matrix.stiefelCol ω.1 j,
              radialCompression R
                (b⁻¹ • algSimQueryFin alg
                  (scaledSimOracle a b μ q ω.1 ω.2.2) ω.2.1 ω.2.2 s)⟫|) :=
        continuous_abs.measurable.comp
          (Continuous.measurable2 continuous_inner
            ((Matrix.measurable_stiefelCol j).comp measurable_fst)
            ((contDiff_radialCompression hR).continuous.measurable.comp
              (hsim_q.const_smul b⁻¹)))
      exact measurableSet_lt measurable_const hval
    exact h1.inter h2
  have hE_rot_pair_le : ∀ (s : Fin N) (j : Fin T),
      μ_joint (E_rot_pair s j) ≤ ENNReal.ofReal (q * δ / (T : ℝ) ^ 2) := by
    intro s j
    have hm_meas := hE_rot_pair_meas s j
    have hswap : μ_joint (E_rot_pair s j) =
        ∫⁻ p : alg.Seed × (Fin N → Bool), μ_U {U | (U, p) ∈ E_rot_pair s j} ∂μ_alg := by
      dsimp only [μ_joint]
      rw [← Measure.prod_swap (μ := μ_alg) (ν := μ_U),
        Measure.map_apply measurable_swap hm_meas,
        Measure.prod_apply (measurable_swap hm_meas)]
      rfl
    rw [hswap]
    calc ∫⁻ p : alg.Seed × (Fin N → Bool), μ_U {U | (U, p) ∈ E_rot_pair s j} ∂μ_alg
        ≤ ∫⁻ _p : alg.Seed × (Fin N → Bool), ENNReal.ofReal (q * δ / (T : ℝ) ^ 2) ∂μ_alg := by
          refine lintegral_mono fun ⟨r, ξ⟩ ↦ ?_
          set k_s := min T (activeCoinCount ({true} : Set Bool) ξ s.val)
          have hkT : k_s ≤ T := min_le_left _ _
          by_cases hkj : k_s ≤ j.val
          · let w : (Fin k_s → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
              fun cols ↦ radialCompression R
                (b⁻¹ • algSimQueryFin alg (prefixSimOracle a b μ q hkT ξ cols) r ξ s)
            have hw_meas : Measurable w :=
              (contDiff_radialCompression hR).continuous.measurable.comp
                ((measurable_algSimQueryFin_comp alg
                  (fun j_step ↦ (continuous_prefixSimOracle a b q hT hμ₀ hkT ξ j_step).measurable)
                  measurable_const measurable_const s).const_smul b⁻¹)
            have hw_norm : ∀ cols, ‖w cols‖ ≤ R := fun _ ↦ norm_radialCompression_le hR _
            have hslice_eq :
                {U : Matrix.Stiefel d T | (U, (r, ξ)) ∈ E_rot_pair s j} =
                {U : Matrix.Stiefel d T |
                  (1 / 4 : ℝ) < |⟪Matrix.stiefelCol U j,
                    w (fun i : Fin k_s ↦
                      Matrix.stiefelCol U
                        ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩)⟫|} := by
              ext U
              dsimp only [E_rot_pair, scaledEncode, w]
              simp only [Set.mem_ofPred_eq, Matrix.stiefelTransposeVec_apply]
              change (k_s ≤ j.val ∧ _) ↔ _
              simp only [hkj, true_and]
              have hcongr_sim :
                  algSimQueryFin alg (scaledSimOracle a b μ q U ξ) r ξ s =
                    algSimQueryFin alg
                      (prefixSimOracle a b μ q hkT ξ
                        (fun i : Fin k_s ↦
                          Matrix.stiefelCol U ⟨i.val, i.isLt.trans_le hkT⟩)) r ξ s := by
                refine algSimQueryFin_congr alg _ _ r ξ s fun j_step hj_lt x ↦ ?_
                have hcnt_le : activeCoinCount ({true} : Set Bool) ξ (j_step.val + 1) ≤
                    activeCoinCount ({true} : Set Bool) ξ s.val :=
                  activeCoinCount_mono _ ξ (Nat.succ_le_of_lt hj_lt)
                set m_j := min T (activeCoinCount ({true} : Set Bool) ξ (j_step.val + 1))
                have hmj_le : m_j ≤ k_s := min_le_min le_rfl hcnt_le
                have hmin_eq : min k_s m_j = m_j := min_eq_right hmj_le
                dsimp only [scaledSimOracle, prefixSimOracle, scaledDecode]
                change (a / b) • radialCompressionFDeriv R (b⁻¹ • x)
                    (Matrix.stiefelVec U (coordTrunc m_j
                      (stochChainGrad T q (coordTrunc m_j (scaledEncode R b U x)) (ξ j_step)))) +
                  (a * μ / b ^ 2) • x =
                  (a / b) • radialCompressionFDeriv R (b⁻¹ • x)
                    (prefixVec hkT (min k_s m_j) _
                      (stochChainGrad T q
                        (prefixEncode T R b (min k_s m_j) (min_le_left k_s m_j) _ x)
                        (ξ j_step))) +
                  (a * μ / b ^ 2) • x
                have hrew : ∀ (m' : ℕ) (hm' : m' ≤ k_s), m' = m_j →
                    prefixVec hkT m'
                      (fun i : Fin k_s ↦ Matrix.stiefelCol U ⟨i.val, i.isLt.trans_le hkT⟩)
                      (stochChainGrad T q
                        (prefixEncode T R b m' hm'
                          (fun i : Fin k_s ↦ Matrix.stiefelCol U ⟨i.val, i.isLt.trans_le hkT⟩) x)
                        (ξ j_step)) =
                    Matrix.stiefelVec U (coordTrunc m_j
                      (stochChainGrad T q (coordTrunc m_j (scaledEncode R b U x)) (ξ j_step))) := by
                  intro m' hm' heq_m
                  subst m'
                  rw [← stiefelVec_coordTrunc_eq_prefixVec hkT m_j hm',
                    ← coordTrunc_scaledEncode_eq_prefixEncode R b hkT m_j hm']
                rw [hrew (min k_s m_j) (min_le_left k_s m_j) hmin_eq]
              rw [hcongr_sim]
            rw [hslice_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ_U _), ← Measure.real_def]
            refine ENNReal.ofReal_le_ofReal ?_
            have hcap := Matrix.stiefelUniformMeasure_abs_inner_col_gt_le hTd j hkj hR
              (by norm_num : (0 : ℝ) < 1 / 4) hw_meas hw_norm
            refine hcap.trans ?_
            have harg_pos : 0 < 2 * (T : ℝ) ^ 2 / (q * δ) := by positivity
            have hd_real : (T : ℝ) + 32 * R ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / (q * δ)) ≤ (d : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast hd)
            have hdk_ge : 32 * R ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / (q * δ)) ≤
                ((d - k_s : ℕ) : ℝ) := by
              have hkd : k_s ≤ d := hkT.trans hTd
              have hk_real : (k_s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hkT
              rw [Nat.cast_sub hkd]
              linarith
            have hexp_arg :
                -((d - k_s : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * R ^ 2) ≤
                  -Real.log (2 * (T : ℝ) ^ 2 / (q * δ)) := by
              have hdiv :
                  Real.log (2 * (T : ℝ) ^ 2 / (q * δ)) ≤
                    ((d - k_s : ℕ) : ℝ) / (32 * R ^ 2) :=
                (le_div_iff₀' (by positivity : 0 < 32 * R ^ 2)).mpr hdk_ge
              have heq_lhs :
                  -((d - k_s : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * R ^ 2) =
                    -(((d - k_s : ℕ) : ℝ) / (32 * R ^ 2)) := by ring
              rw [heq_lhs]
              linarith
            calc 2 * Real.exp (-((d - k_s : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * R ^ 2))
                ≤ 2 * Real.exp (-Real.log (2 * (T : ℝ) ^ 2 / (q * δ))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) zero_le_two
              _ = 2 * (Real.exp (Real.log (2 * (T : ℝ) ^ 2 / (q * δ))))⁻¹ := by
                  rw [Real.exp_neg]
              _ = 2 * (2 * (T : ℝ) ^ 2 / (q * δ))⁻¹ := by rw [Real.exp_log harg_pos]
              _ = q * δ / (T : ℝ) ^ 2 := by
                  field_simp [hT_pos.ne', hq₀.ne', hδ₀.ne']
          · have hempty : {U : Matrix.Stiefel d T | (U, (r, ξ)) ∈ E_rot_pair s j} = ∅ := by
              ext U
              simp only [Set.mem_empty_iff_false, iff_false]
              intro hU
              exact hkj hU.1
            rw [hempty, measure_empty]
            simp
      _ = ENNReal.ofReal (q * δ / (T : ℝ) ^ 2) := by simp
  have hE_rot_meas : MeasurableSet E_rot :=
    MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun j ↦ hE_rot_pair_meas s j
  have hE_rot_le : μ_joint E_rot ≤ ENNReal.ofReal (δ / 2) := by
    calc μ_joint E_rot
        ≤ ∑ s : Fin N, μ_joint (⋃ j : Fin T, E_rot_pair s j) :=
          measure_iUnion_fintype_le μ_joint _
      _ ≤ ∑ s : Fin N, ∑ j : Fin T, μ_joint (E_rot_pair s j) :=
          Finset.sum_le_sum fun s _ ↦ measure_iUnion_fintype_le μ_joint _
      _ ≤ ∑ _s : Fin N, ∑ _j : Fin T, ENNReal.ofReal (q * δ / (T : ℝ) ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦ hE_rot_pair_le s j
      _ = (N : ℝ≥0∞) * ((T : ℝ≥0∞) * ENNReal.ofReal (q * δ / (T : ℝ) ^ 2)) := by
          simp
      _ = ENNReal.ofReal ((N : ℝ) * (T : ℝ) * (q * δ / (T : ℝ) ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast T,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg T))]
      _ = ENNReal.ofReal ((q * (N : ℝ) / (T : ℝ)) * δ) := by
          congr 1; field_simp [hT_pos.ne']
      _ ≤ ENNReal.ofReal (δ / 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  have hbad_meas : MeasurableSet (E_coin ∪ E_rot) := hE_coin_meas.union hE_rot_meas
  have hbad_le : μ_joint (E_coin ∪ E_rot) ≤ ENNReal.ofReal δ := by
    calc μ_joint (E_coin ∪ E_rot)
        ≤ μ_joint E_coin + μ_joint E_rot := measure_union_le E_coin E_rot
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hE_coin_le hE_rot_le
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hbad_real : μ_joint.real (E_coin ∪ E_rot) ≤ δ := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le).trans_eq
      (ENNReal.toReal_ofReal hδ₀.le)
  have hcompl_ge : 1 - δ ≤ μ_joint.real (E_coin ∪ E_rot)ᶜ := by
    have hadd : μ_joint.real (E_coin ∪ E_rot)ᶜ + μ_joint.real (E_coin ∪ E_rot) = 1 := by
      rw [Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (measure_ne_top μ_joint _) (measure_ne_top μ_joint _),
        add_comm, measure_add_measure_compl hbad_meas]
      simp
    linarith
  refine hcompl_ge.trans (measureReal_mono ?_ (measure_ne_top μ_joint _))
  intro ⟨U, r, ξ⟩ hω t
  have hnot_coin : ¬ T ≤ activeCoinCount ({true} : Set Bool) ξ N :=
    fun hc ↦ hω (Or.inl hc)
  have hcnt_lt_T : ∀ s : Fin N, activeCoinCount ({true} : Set Bool) ξ s.val < T := fun s ↦
    (activeCoinCount_mono _ ξ s.isLt.le).trans_lt (not_le.mp hnot_coin)
  have hprog_all : ∀ s : Fin N,
      coordProg (1 / 4)
        (scaledEncode R b U (algSimQueryFin alg (scaledSimOracle a b μ q U ξ) r ξ s)) ≤
        activeCoinCount ({true} : Set Bool) ξ s.val := by
    intro s
    rw [coordProg_le_iff]
    intro j hj
    have hmin_eq : min T (activeCoinCount ({true} : Set Bool) ξ s.val) =
        activeCoinCount ({true} : Set Bool) ξ s.val := min_eq_right (hcnt_lt_T s).le
    by_contra hgt
    refine hω (Or.inr ?_)
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    exact ⟨hmin_eq.trans_le hj, not_le.mp hgt⟩
  have horacle_eq :
      scaledStochOracle a b μ q U = fun x z ↦
        scaledDecode a b μ R U x (stochChainGrad T q (scaledEncode R b U x) z) := by
    ext x z i
    rw [scaledStochOracle_eq_decode a b q U hT hμ₀ x z]
    rfl
  have htraj :
      algQueryFin alg (scaledStochOracle a b μ q U) r ξ t =
        algSimQueryFin alg (scaledSimOracle a b μ q U ξ) r ξ t := by
    rw [horacle_eq]
    exact algQueryFin_eq_simulated_zeroChain alg (scaledEncode R b U) (scaledDecode a b μ R U)
      (stochChainGrad T q) ({true} : Set Bool) Set.univ
      (stochChainGrad_noStep_prop q) (stochChainGrad_oneStep_prop q) r ξ t
      (fun _ _ ↦ trivial) (fun s _ ↦ hprog_all s)
  rw [htraj]
  have hprog_lt : coordProg (1 / 4)
      (scaledEncode R b U (algSimQueryFin alg (scaledSimOracle a b μ q U ξ) r ξ t)) < T :=
    (hprog_all t).trans_lt (hcnt_lt_T t)
  obtain ⟨i, hi⟩ := exists_abs_le_of_coordProg_lt hT hprog_lt
  exact four_mul_le_norm_gradient_scaledHard U hT ha hb hμ₀ hμ₁ hab
    ⟨i, hi.trans (by norm_num)⟩

/-- **High-probability randomized gradient lower bound for `hardScaledObj` and `hardStochOracle`**.
For `1 ≤ T`, `0 < L₀`, `0 < L₁`, `0 < ε`, `0 < δ < 1`, `0 < q ≤ 1`,
`d ≥ ⌈T + 32 R^2 log(2 T^2 / (q δ))⌉` (`R = globalHardRadius T (hardMu L₀ L₁ ε)`), any randomized
first-order algorithm `alg`, and any `N` with `(N : ℝ) ≤ (T - log(2 / δ)) / (2 q)`, with
probability at least `1 - δ` over `(U, r, ξ)` all `N` queries satisfy
`4 * ε ≤ ‖gradient (hardScaledObj L₀ L₁ ε U) x^{(t)}‖`. -/
theorem hardStochOracle_randomized_hardness {d T : ℕ} (hT : 1 ≤ T)
    {L₀ L₁ ε δ q : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hd : Nat.ceil
      ((T : ℝ) + 32 * globalHardRadius T (hardMu L₀ L₁ ε) ^ 2 *
        Real.log (2 * (T : ℝ) ^ 2 / (q * δ))) ≤ d)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    {N : ℕ} (hN : (N : ℝ) ≤ ((T : ℝ) - Real.log (2 / δ)) / (2 * q)) :
    let hTd : T ≤ d :=
      le_of_rotation_dim_bound (globalHardRadius T (hardMu L₀ L₁ ε)) hT hδ₀ hδ₁.le hq₀ hq₁ hd
    let μ_joint := (Matrix.stiefelUniformMeasure d T hTd).prod
      (alg.seedMeasure.prod (Measure.pi fun _ : Fin N ↦ bernoulliMeasure q))
    1 - δ ≤ μ_joint.real
      {ω | ∀ t : Fin N,
        4 * ε ≤ ‖gradient (hardScaledObj L₀ L₁ ε ω.1)
          (algQueryFin alg (hardStochOracle L₀ L₁ ε q ω.1) ω.2.1 ω.2.2 t)‖} := by
  dsimp only
  simp_rw [hardScaledObj_def, hardStochOracle_def]
  exact scaledStochOracle_randomized_hardness hT hδ₀ hδ₁ hq₀ hq₁ (hardScaleB_pos hL₁) hε
    (hardScaleA_div_hardScaleB hL₁.ne' ε) (hardMu_pos hL₀ hL₁ hε)
    (hardMu_le_one_hundredth hL₀ hL₁ hε) hd alg hN

private lemma log_arg_half_eq (T : ℕ) (q : ℝ) :
    2 * (T : ℝ) ^ 2 / (q * (1 / 2)) = 4 * (T : ℝ) ^ 2 / q := by
  ring

/-- **Non-stationarity corollary on `rolloutMeasure` for `scaledHardDistSFO` at $\delta = 1 / 2$.**
When `d ≥ ⌈T + 32 R^2 log(4 T^2 / q)⌉` (`q = revelationProb p ε σ`) and
`(N : ℝ) ≤ (T - log 4) / (2 q)`, no randomized first-order algorithm `alg` achieves
$\varepsilon$-stationarity on `scaledHardDistSFO` at any horizon `t ≤ N`. -/
theorem not_achievesStationarity_scaledHardDistSFO {d T : ℕ} (hT : 1 ≤ T)
    {L₀ L₁ Δ σ p ε a b μ : ℝ}
    (hmem : ∀ U : Matrix.Stiefel d T, scaledHard a b μ U ∈ funcClass d L₀ L₁ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hb : 0 < b) (hab : a / b = 16 * ε) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100)
    (hd : Nat.ceil
      ((T : ℝ) + 32 * globalHardRadius T μ ^ 2 *
        Real.log (4 * (T : ℝ) ^ 2 / revelationProb p ε σ)) ≤ d)
    {N : ℕ} (hN : (N : ℝ) ≤ ((T : ℝ) - Real.log 4) / (2 * revelationProb p ε σ))
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) {t : ℕ} (htN : t ≤ N) :
    let hTd : T ≤ d :=
      le_of_rotation_dim_bound (globalHardRadius T μ) hT (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (revelationProb_pos p hε hσ) (revelationProb_le_one p ε σ)
        (by rwa [log_arg_half_eq])
    ¬ AchievesStationarity
        (scaledHardDistSFO hTd hT hmem hp₁ hp₂ hσ hε hμ₀ hab) alg ε t := by
  dsimp only
  set q := revelationProb p ε σ
  have hq₀ : 0 < q := revelationProb_pos p hε hσ
  have hq₁ : q ≤ 1 := revelationProb_le_one p ε σ
  have := isProbabilityMeasure_bernoulliMeasure hq₀.le hq₁
  have hd_half : Nat.ceil
      ((T : ℝ) + 32 * globalHardRadius T μ ^ 2 *
        Real.log (2 * (T : ℝ) ^ 2 / (q * (1 / 2)))) ≤ d := by
    rwa [log_arg_half_eq]
  have hTd : T ≤ d :=
    le_of_rotation_dim_bound (globalHardRadius T μ) hT (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hq₀ hq₁ hd_half
  let prob := scaledHardDistSFO hTd hT hmem hp₁ hp₂ hσ hε hμ₀ hab
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact not_achievesStationarity_zero prob alg ε
  · have ht_real : (t : ℝ) ≤ ((T : ℝ) - Real.log (2 / (1 / 2 : ℝ))) / (2 * q) := by
      have h1 : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
      have h2 : (2 / (1 / 2 : ℝ)) = 4 := by norm_num
      rw [h2]
      exact h1.trans hN
    have hhard := scaledStochOracle_randomized_hardness hT (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hq₀ hq₁ hb hε hab hμ₀ hμ₁ hd_half alg ht_real
    have hprob_ge : 1 / 2 ≤ (rolloutMeasure prob alg t).real
        {ω | 4 * ε ≤ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg t ht_pos ω)‖} := by
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hhard
      rw [rolloutMeasure_def]
      refine hhard.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
      have hω_last := hω ⟨t - 1, Nat.sub_lt ht_pos zero_lt_one⟩
      simpa only [Set.mem_ofPred, rolloutQuery_apply, prob, scaledHardDistSFO, q] using hω_last
    exact not_achievesStationarity_of_prob_ge prob alg hε ht_pos hprob_ge

/-- **Non-stationarity corollary for `hardDistSFO` at $\delta = 1 / 2$.** -/
theorem not_achievesStationarity_hardDistSFO {d T : ℕ} (hT : 1 ≤ T)
    {L₀ L₁ Δ σ p ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    (hΔ : 2 * hardScaleA L₁ ε * (T : ℝ) ≤ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ)
    (hd : Nat.ceil
      ((T : ℝ) + 32 * globalHardRadius T (hardMu L₀ L₁ ε) ^ 2 *
        Real.log (4 * (T : ℝ) ^ 2 / revelationProb p ε σ)) ≤ d)
    {N : ℕ} (hN : (N : ℝ) ≤ ((T : ℝ) - Real.log 4) / (2 * revelationProb p ε σ))
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) {t : ℕ} (htN : t ≤ N) :
    let hTd : T ≤ d :=
      le_of_rotation_dim_bound (globalHardRadius T (hardMu L₀ L₁ ε)) hT
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        (revelationProb_pos p hε hσ) (revelationProb_le_one p ε σ)
        (by rwa [log_arg_half_eq])
    ¬ AchievesStationarity (hardDistSFO hTd hT hL₀ hL₁ hε hΔ hp₁ hp₂ hσ) alg ε t := by
  dsimp only
  rw [hardDistSFO_def]
  exact not_achievesStationarity_scaledHardDistSFO hT
    (fun U ↦ hardScaledObj_def L₀ L₁ ε U ▸ hardScaledObj_mem_funcClass U hT hL₀ hL₁ hε hΔ)
    hp₁ hp₂ hσ hε (hardScaleB_pos hL₁) (hardScaleA_div_hardScaleB hL₁.ne' ε)
    (hardMu_pos hL₀ hL₁ hε) (hardMu_le_one_hundredth hL₀ hL₁ hε) hd hN alg htN

/-- **Non-stationarity corollary for `smoothDistSFO` at $\delta = 1 / 2$.** -/
theorem not_achievesStationarity_smoothDistSFO {d T : ℕ} (hT : 1 ≤ T)
    {L₀ Δ σ p ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hΔ : 2 * smoothScaleA L₀ ε * (T : ℝ) ≤ Δ)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ)
    (hd : Nat.ceil
      ((T : ℝ) + 32 * globalHardRadius T (1 / 100) ^ 2 *
        Real.log (4 * (T : ℝ) ^ 2 / revelationProb p ε σ)) ≤ d)
    {N : ℕ} (hN : (N : ℝ) ≤ ((T : ℝ) - Real.log 4) / (2 * revelationProb p ε σ))
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) {t : ℕ} (htN : t ≤ N) :
    let hTd : T ≤ d :=
      le_of_rotation_dim_bound (globalHardRadius T (1 / 100)) hT
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        (revelationProb_pos p hε hσ) (revelationProb_le_one p ε σ)
        (by rwa [log_arg_half_eq])
    ¬ AchievesStationarity (smoothDistSFO hTd hT hL₀ hε hΔ hp₁ hp₂ hσ) alg ε t := by
  dsimp only
  rw [smoothDistSFO_def]
  exact not_achievesStationarity_scaledHardDistSFO hT
    (a := smoothScaleA L₀ ε) (b := smoothScaleB L₀ ε) (μ := 1 / 100)
    (fun U ↦ smoothScaledObj_def L₀ ε U ▸ smoothScaledObj_mem_funcClass U hT hL₀ le_rfl hε hΔ)
    hp₁ hp₂ hσ hε (smoothScaleB_pos hL₀ hε) (smoothScaleA_div_smoothScaleB hL₀.ne' hε.ne')
    (by norm_num) le_rfl hd hN alg htN

end Papers.arxiv_2610_21692
