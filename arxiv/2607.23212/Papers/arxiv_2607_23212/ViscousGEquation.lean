module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbo Ma, Luhao Xue, Zhiwen Zhang,
   "Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with
   Applications to G-Equations", arXiv:2607.23212, https://arxiv.org/abs/2607.23212. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.DivergenceFree
public import Papers.arxiv_2607_23212.ProblemSettings

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Periodic Advection–Diffusion Forms and Mean-Free Viscous G-Equation Verification

This module formalizes the periodic zero-mean Gelfand triple setup, the general periodic
advection–diffusion bilinear verification of continuity, coercivity, and parameter continuity,
the incompressible two-dimensional cellular flow $\vec V_0$, and the verification of the
parametric assumptions for the mean-free viscous G-equation under both Markstein-number
perturbation and nonlinear Hölder-type flow-amplitude parameterization.

## Main declarations

- **Zero-mean periodic Gelfand triple**: `PeriodicZeroMeanH1`, `PeriodicZeroMeanL2`,
  `periodicZeroMeanEmbedding`, `norm_sq_periodicZeroMeanEmbedding_le`,
  `denseRange_periodicZeroMeanEmbedding`.
- **General periodic advection–diffusion bilinear form**: `periodicAdvDiffBilin`,
  `isBilinearCont_periodicAdvDiffBilin`, `isBilinearCoercive_periodicAdvDiffBilin`,
  `isBilinearParamCont_periodicAdvDiffBilin`.
- **Two-dimensional cellular flow**: `cellularFlowV0`, `cellularFlowV0_lift_eq`,
  `norm_cellularFlowV0_le`, `contDiff_lift_cellularFlowV0`, `div_lift_cellularFlowV0_eq_zero`,
  `isPeriodicZeroMean_cellularFlowDot`.
- **Mean-free viscous G-equation nonlinear operator and parametric cases**: `viscousGNonlinear`,
  `isCrossSpaceLipschitz_viscousGNonlinear`, `viscousG_markstein_assumptions`,
  `viscousG_markstein_benchmark`, `rpow_sub_abs_le_abs_rpow`, `holderModulus`,
  `nonlinearFlowAmp`, `viscousG_nonlinearAmp_assumptions`, `viscousG_nonlinearAmp_benchmark`.

## Source correspondence

- `ex_article_V5_26pages.tex` (`arXiv:2607.23212`): Example 2
  (`\eqref{eqn:viscous_G}`, `\eqref{meanfree G}`) and Appendix `\label{section: Verification}`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2607_23212

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

local instance instFactOnePosViscousG : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Canonical Zero-Mean Periodic Hilbert Spaces -/
section ZeroMeanSpaces
/-- Zero-mean periodic Sobolev space $\dot{H}^1_{\mathrm{per}}([0, 1]^2)$ on the unit 2-torus. -/
abbrev PeriodicZeroMeanH1 : Type := @UnitAddTorus.periodicZeroMeanSubspace 2 1 ⟨zero_lt_one⟩ 1
/-- Zero-mean periodic square-integrable space $L_0^2([0, 1]^2)$ on the unit 2-torus. -/
abbrev PeriodicZeroMeanL2 : Type := @UnitAddTorus.periodicZeroMeanL2Subspace 2 1 ⟨zero_lt_one⟩
/-- Canonical continuous linear Gelfand embedding
$\dot{H}^1_{\mathrm{per}}([0, 1]^2) \hookrightarrow L_0^2([0, 1]^2)$. -/
def periodicZeroMeanEmbedding : PeriodicZeroMeanH1 →L[ℝ] PeriodicZeroMeanL2 :=
  @UnitAddTorus.periodicZeroMeanToL2 2 1 ⟨zero_lt_one⟩
/-- Defining equality for `Papers.arxiv_2607_23212.periodicZeroMeanEmbedding`. -/
theorem periodicZeroMeanEmbedding_def :
    periodicZeroMeanEmbedding = @UnitAddTorus.periodicZeroMeanToL2 2 1 ⟨zero_lt_one⟩ := by rfl
/-- Coercion of `periodicZeroMeanEmbedding` into $L^2(\mathbb{T}^2)$ recovers `toL2`. -/
@[simp, grind =]
theorem coe_periodicZeroMeanEmbedding (v : PeriodicZeroMeanH1) :
    (periodicZeroMeanEmbedding v : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =
      UnitAddTorus.PeriodicSobolev.toL2 v.1 := by
  rw [periodicZeroMeanEmbedding_def, UnitAddTorus.coe_periodicZeroMeanToL2]
/-- Injectivity of `Papers.arxiv_2607_23212.periodicZeroMeanEmbedding`. -/
theorem periodicZeroMeanEmbedding_injective : Function.Injective periodicZeroMeanEmbedding :=
  @UnitAddTorus.periodicZeroMeanToL2_injective 2 1 ⟨zero_lt_one⟩
/-- Contraction bound $\|\iota v\|_{L^2} \le \|v\|_{H^1}$ for the zero-mean embedding. -/
theorem norm_periodicZeroMeanEmbedding_le (v : PeriodicZeroMeanH1) :
    ‖periodicZeroMeanEmbedding v‖ ≤ ‖v‖ := @UnitAddTorus.norm_periodicZeroMeanToL2_le 2 1 _ v
/-- Squared Gelfand embedding bound $\|\iota v\|_{L^2}^2 \le 1 \cdot \|v\|_{H^1}^2$ ($\alpha=1$). -/
theorem norm_sq_periodicZeroMeanEmbedding_le (v : PeriodicZeroMeanH1) :
    ‖periodicZeroMeanEmbedding v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
  rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_periodicZeroMeanEmbedding_le v) 2
/-- Density of the range of `Papers.arxiv_2607_23212.periodicZeroMeanEmbedding`. -/
theorem denseRange_periodicZeroMeanEmbedding : DenseRange periodicZeroMeanEmbedding :=
  @UnitAddTorus.denseRange_periodicZeroMeanToL2 2 1 ⟨zero_lt_one⟩
end ZeroMeanSpaces

/-! ### General Periodic Advection–Diffusion Bilinear Form -/
section PeriodicBilinear
private lemma exists_torus_vector_bound
    (b : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hb : Continuous b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : UnitAddTorus (Fin 2), ‖b z‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM z (Set.mem_univ z)).trans (le_max_left _ _)⟩
private lemma periodicAdvDiffBilin_bound_aux
    (b : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hb : Continuous b) (dμ : ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hMb : ∀ z : UnitAddTorus (Fin 2), ‖b z‖ ≤ M) (φ ψ : PeriodicZeroMeanH1) :
    |⟪UnitAddTorus.periodicTransportCLM b hb φ.1, UnitAddTorus.PeriodicSobolev.toL2 ψ.1⟫_ℝ +
        dμ * ⟪UnitAddTorus.periodicGradL2 2 1 φ.1, UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ| ≤
      (M + |dμ|) * ‖φ‖ * ‖ψ‖ := by
  have htr : |⟪UnitAddTorus.periodicTransportCLM b hb φ.1,
      UnitAddTorus.PeriodicSobolev.toL2 ψ.1⟫_ℝ| ≤ M * ‖φ‖ * ‖ψ‖ := by
    refine (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (UnitAddTorus.norm_periodicTransportCLM_le hb hMb φ.1)
        (UnitAddTorus.PeriodicSobolev.norm_toL2_le ψ.1) (norm_nonneg _)
        (mul_nonneg hM0 (norm_nonneg _))).trans ?_)
    rw [Submodule.norm_coe ψ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((UnitAddTorus.norm_periodicGradL2_le φ.1).trans_eq (Submodule.norm_coe φ)) hM0)
      (norm_nonneg ψ)
  have hdiff : |dμ * ⟪UnitAddTorus.periodicGradL2 2 1 φ.1,
      UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ| ≤ |dμ| * ‖φ‖ * ‖ψ‖ := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul ((UnitAddTorus.norm_periodicGradL2_le φ.1).trans_eq (Submodule.norm_coe φ))
      ((UnitAddTorus.norm_periodicGradL2_le ψ.1).trans_eq (Submodule.norm_coe ψ))
      (norm_nonneg _) (norm_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add htr hdiff).trans_eq (by ring))
/-- Parameter-dependent continuous periodic advection–diffusion bilinear form
$a(\varphi, \psi; \mu) = \int_{\mathbb{T}^2} (B_\mu \cdot \nabla\varphi)\psi \, d\mathbf{x}
+ D_\mu \int_{\mathbb{T}^2} \nabla\varphi \cdot \nabla\psi \, d\mathbf{x}$ on
$\dot{H}^1_{\mathrm{per}}([0, 1]^2)$. -/
def periodicAdvDiffBilin (B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hB : ∀ μ, Continuous (B μ)) (D : ℝ → ℝ) (μ : ℝ) :
    PeriodicZeroMeanH1 →L[ℝ] PeriodicZeroMeanH1 →L[ℝ] ℝ :=
  let hbd := exists_torus_vector_bound (B μ) (hB μ)
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun φ ψ : PeriodicZeroMeanH1 ↦
        ⟪UnitAddTorus.periodicTransportCLM (B μ) (hB μ) φ.1,
            UnitAddTorus.PeriodicSobolev.toL2 ψ.1⟫_ℝ +
          D μ * ⟪UnitAddTorus.periodicGradL2 2 1 φ.1, UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ)
      (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_left, mul_add]; ring)
      (fun _ _ _ ↦ by
        simp only [SetLike.val_smul, map_smul, real_inner_smul_left, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_right, mul_add]; ring)
      (fun _ _ _ ↦ by
        simp only [SetLike.val_smul, map_smul, real_inner_smul_right, smul_eq_mul]; ring))
    (hbd.choose + |D μ|)
    (periodicAdvDiffBilin_bound_aux (B μ) (hB μ) (D μ) hbd.choose_spec.1 hbd.choose_spec.2)
/-- Defining formula for `Papers.arxiv_2607_23212.periodicAdvDiffBilin`. -/
theorem periodicAdvDiffBilin_def (B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hB : ∀ μ, Continuous (B μ)) (D : ℝ → ℝ) (μ : ℝ) :
    (fun φ ψ : PeriodicZeroMeanH1 ↦ periodicAdvDiffBilin B hB D μ φ ψ) = fun φ ψ ↦
      ⟪UnitAddTorus.periodicTransportCLM (B μ) (hB μ) φ.1,
          UnitAddTorus.PeriodicSobolev.toL2 ψ.1⟫_ℝ +
        D μ * ⟪UnitAddTorus.periodicGradL2 2 1 φ.1,
          UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ := by rfl
/-- Evaluation identity for `Papers.arxiv_2607_23212.periodicAdvDiffBilin`. -/
@[simp, grind =]
theorem periodicAdvDiffBilin_apply (B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hB : ∀ μ, Continuous (B μ)) (D : ℝ → ℝ) (μ : ℝ) (φ ψ : PeriodicZeroMeanH1) :
    periodicAdvDiffBilin B hB D μ φ ψ =
      ⟪UnitAddTorus.periodicTransportCLM (B μ) (hB μ) φ.1,
          UnitAddTorus.PeriodicSobolev.toL2 ψ.1⟫_ℝ +
        D μ * ⟪UnitAddTorus.periodicGradL2 2 1 φ.1,
          UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ := by rfl
/-- Bilinear continuity for `periodicAdvDiffBilin` with bound $\beta(\mu) = M(\mu) + D(\mu)$. -/
theorem isBilinearCont_periodicAdvDiffBilin
    {P : Set ℝ} {B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hB : ∀ μ, Continuous (B μ)) {D M : ℝ → ℝ} (hM_cont : ContinuousOn M P)
    (hD_cont : ContinuousOn D P) (hB_bound : ∀ μ ∈ P, ∀ z : UnitAddTorus (Fin 2), ‖B μ z‖ ≤ M μ)
    (hD_pos : ∀ μ ∈ P, 0 < D μ) :
    IsBilinearCont P (periodicAdvDiffBilin B hB D) (fun μ ↦ M μ + D μ) := by
  rw [isBilinearCont_iff]
  refine ⟨hM_cont.add hD_cont,
    fun μ hμ ↦ add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hB_bound μ hμ 0)) (hD_pos μ hμ),
    fun μ hμ φ ψ ↦ ?_⟩
  rw [periodicAdvDiffBilin_apply]
  simpa only [abs_of_pos (hD_pos μ hμ)] using periodicAdvDiffBilin_bound_aux (B μ) (hB μ) (D μ)
    ((norm_nonneg _).trans (hB_bound μ hμ 0)) (hB_bound μ hμ) φ ψ
/-- Bilinear coercivity for `periodicAdvDiffBilin` for divergence-free periodic velocity fields
with $\kappa(\mu) = D(\mu) / ((2\pi)^{-2} + 1)$. -/
theorem isBilinearCoercive_periodicAdvDiffBilin
    {P : Set ℝ} {B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hB : ∀ μ, Continuous (B μ))
    (hB_diff : ∀ μ ∈ P, ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
      B μ (fun i ↦ ((x i : ℝ) : UnitAddCircle)))
    (hB_div : ∀ μ ∈ P, ∀ x : EuclideanSpace ℝ (Fin 2),
      ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        B μ (fun i ↦ ((y i : ℝ) : UnitAddCircle))) x (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0)
    {D : ℝ → ℝ} (hD_cont : ContinuousOn D P) (hD_pos : ∀ μ ∈ P, 0 < D μ) :
    IsBilinearCoercive P (periodicAdvDiffBilin B hB D)
      (fun μ ↦ D μ / ((2 * Real.pi) ^ (-2 : ℤ) + 1)) := by
  rw [isBilinearCoercive_iff]
  have hden_pos : 0 < (2 * Real.pi) ^ (-2 : ℤ) + 1 := by linarith [zpow_pos Real.two_pi_pos (-2)]
  refine ⟨hD_cont.div_const _, fun μ hμ ↦ div_pos (hD_pos μ hμ) hden_pos, fun μ hμ φ ↦ ?_⟩
  rw [periodicAdvDiffBilin_apply]
  have hskew : ⟪UnitAddTorus.periodicTransportCLM (B μ) (hB μ) φ.1,
      UnitAddTorus.PeriodicSobolev.toL2 φ.1⟫_ℝ = 0 := by
    rw [UnitAddTorus.inner_periodicTransportCLM_toL2]
    exact UnitAddTorus.integral_inner_periodicGradL2_mul_eq_zero (B μ)
      (by simpa only [div_one] using hB_diff μ hμ) (by simpa only [div_one] using hB_div μ hμ) φ.1
  have hpoincare := UnitAddTorus.periodicPoincare_zeroMeanSubspace φ
  have hl2_le : ‖UnitAddTorus.PeriodicSobolev.toL2 φ.1‖ ^ 2 ≤
      (2 * Real.pi) ^ (-2 : ℤ) * ‖UnitAddTorus.periodicGradL2 2 1 φ.1‖ ^ 2 := by
    rw [← Submodule.norm_coe (UnitAddTorus.periodicZeroMeanToL2 2 1 φ),
      UnitAddTorus.coe_periodicZeroMeanToL2, div_one] at hpoincare
    have hpi_sq_pos : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos Real.two_pi_pos
    rw [show (2 * Real.pi) ^ (-2 : ℤ) = ((2 * Real.pi) ^ 2)⁻¹ by norm_num [zpow_neg]]
    refine (le_of_eq (by field_simp [hpi_sq_pos.ne'] :
      ‖UnitAddTorus.PeriodicSobolev.toL2 φ.1‖ ^ 2 = ((2 * Real.pi) ^ 2)⁻¹ *
        ((2 * Real.pi) ^ 2 * ‖UnitAddTorus.PeriodicSobolev.toL2 φ.1‖ ^ 2))).trans
      (mul_le_mul_of_nonneg_left hpoincare (inv_nonneg.mpr hpi_sq_pos.le))
  have hnorm_sq : ‖φ‖ ^ 2 ≤
      ((2 * Real.pi) ^ (-2 : ℤ) + 1) * ‖UnitAddTorus.periodicGradL2 2 1 φ.1‖ ^ 2 := by
    rw [← Submodule.norm_coe φ, UnitAddTorus.norm_sq_one_eq_L2_add_norm_sq_periodicGradL2 φ.1]
    linarith
  rw [hskew, zero_add, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  nlinarith [hD_pos μ hμ]
/-- Parameter continuity for `periodicAdvDiffBilin` governed by any continuity modulus $\omega_a$
bounding $\|B_\mu - B_\nu\|_{L^\infty} + |D_\mu - D_\nu|$. -/
theorem isBilinearParamCont_periodicAdvDiffBilin
    {P : Set ℝ} {B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hB : ∀ μ, Continuous (B μ)) {D ωa : ℝ → ℝ} (hωa : IsContinuityModulus ωa)
    (hBD : ∀ μ ∈ P, ∀ ν ∈ P, ∀ z : UnitAddTorus (Fin 2),
      ‖B μ z - B ν z‖ + |D μ - D ν| ≤ ωa |μ - ν|) :
    IsBilinearParamCont P (periodicAdvDiffBilin B hB D) ωa := by
  rw [isBilinearParamCont_iff]
  refine ⟨hωa, fun μ hμ ν hν φ ψ ↦ ?_⟩
  have hsplit : periodicAdvDiffBilin B hB D μ φ ψ - periodicAdvDiffBilin B hB D ν φ ψ =
      ⟪UnitAddTorus.periodicTransportCLM (fun z ↦ B μ z - B ν z) ((hB μ).sub (hB ν)) φ.1,
          UnitAddTorus.PeriodicSobolev.toL2 ψ.1⟫_ℝ +
        (D μ - D ν) * ⟪UnitAddTorus.periodicGradL2 2 1 φ.1,
          UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ := by
    simp only [periodicAdvDiffBilin_apply]
    rw [UnitAddTorus.periodicTransportCLM_sub (hB μ) (hB ν) φ.1, inner_sub_left]; ring
  rw [hsplit]
  have hMB_bound : ∀ z : UnitAddTorus (Fin 2), ‖B μ z - B ν z‖ ≤ ωa |μ - ν| - |D μ - D ν| :=
    fun z ↦ by linarith [hBD μ hμ ν hν z]
  simpa using periodicAdvDiffBilin_bound_aux (fun z ↦ B μ z - B ν z) ((hB μ).sub (hB ν))
    (D μ - D ν) ((norm_nonneg _).trans (hMB_bound 0)) hMB_bound φ ψ
end PeriodicBilinear

/-! ### Two-Dimensional Cellular Flow -/
section CellularFlow
/-- Two-dimensional cellular flow $\vec V_0(x, y) = (-\sin(2\pi x)\cos(2\pi y),
\cos(2\pi x)\sin(2\pi y))^\top$ defined directly on `UnitAddTorus (Fin 2)` using
trigonometric modes `(1, 1)` and `(1, -1)`. -/
def cellularFlowV0 (z : UnitAddTorus (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(1 / 2 : ℝ) *
          ((UnitAddTorus.mFourier ![1, 1] z).im + (UnitAddTorus.mFourier ![1, -1] z).im),
      (1 / 2 : ℝ) *
          ((UnitAddTorus.mFourier ![1, 1] z).im - (UnitAddTorus.mFourier ![1, -1] z).im)]
/-- Defining formula for `Papers.arxiv_2607_23212.cellularFlowV0`. -/
theorem cellularFlowV0_def : cellularFlowV0 = fun z : UnitAddTorus (Fin 2) ↦
    WithLp.toLp 2
      ![-(1 / 2 : ℝ) *
            ((UnitAddTorus.mFourier ![1, 1] z).im + (UnitAddTorus.mFourier ![1, -1] z).im),
        (1 / 2 : ℝ) *
            ((UnitAddTorus.mFourier ![1, 1] z).im -
              (UnitAddTorus.mFourier ![1, -1] z).im)] := by rfl
/-- Continuity of `Papers.arxiv_2607_23212.cellularFlowV0` on `UnitAddTorus (Fin 2)`. -/
theorem continuous_cellularFlowV0 : Continuous cellularFlowV0 := by
  rw [cellularFlowV0_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul ((Complex.continuous_im.comp
      (UnitAddTorus.mFourier ![1, 1]).continuous).add
      (Complex.continuous_im.comp (UnitAddTorus.mFourier ![1, -1]).continuous))
  · exact continuous_const.mul ((Complex.continuous_im.comp
      (UnitAddTorus.mFourier ![1, 1]).continuous).sub
      (Complex.continuous_im.comp (UnitAddTorus.mFourier ![1, -1]).continuous))
private lemma mFourier_lift_im_two (k : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    (UnitAddTorus.mFourier k (fun i ↦ ((x i : ℝ) : UnitAddCircle))).im =
      Real.sin (2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1)) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  have harg : (2 * ↑Real.pi * I * ∑ i : Fin 2, (k i : ℂ) * ((x i : ℝ) : ℂ)) =
      ((2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1) : ℝ) : ℂ) * I := by
    rw [Fin.sum_univ_two]; push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
/-- Lifting `cellularFlowV0` to `EuclideanSpace ℝ (Fin 2)` recovers
$(-\sin(2\pi x)\cos(2\pi y), \cos(2\pi x)\sin(2\pi y))^\top$. -/
theorem cellularFlowV0_lift_eq (x : EuclideanSpace ℝ (Fin 2)) :
    cellularFlowV0 (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      WithLp.toLp 2 ![-Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1),
        Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)] := by
  have hp : (UnitAddTorus.mFourier ![1, 1] (fun j ↦ ((x j : ℝ) : UnitAddCircle))).im =
      Real.sin (2 * Real.pi * x 0 + 2 * Real.pi * x 1) := by
    rw [mFourier_lift_im_two]; simp; ring_nf
  have hm : (UnitAddTorus.mFourier ![1, -1] (fun j ↦ ((x j : ℝ) : UnitAddCircle))).im =
      Real.sin (2 * Real.pi * x 0 - 2 * Real.pi * x 1) := by
    rw [mFourier_lift_im_two]; simp; ring_nf
  ext i; fin_cases i
  · simp only [cellularFlowV0, PiLp.toLp_apply, Fin.zero_eta, Matrix.cons_val_zero]
    rw [hp, hm, Real.sin_add, Real.sin_sub]; ring
  · simp only [cellularFlowV0, PiLp.toLp_apply, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hp, hm, Real.sin_add, Real.sin_sub]; ring
/-- Uniform Euclidean norm bound $\|\vec V_0(z)\|_2 \le 1$ on `UnitAddTorus (Fin 2)`. -/
theorem norm_cellularFlowV0_le (z : UnitAddTorus (Fin 2)) : ‖cellularFlowV0 z‖ ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (z 0)
  obtain ⟨x₁, hx₁⟩ := QuotientAddGroup.mk_surjective (z 1)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
  have hz : z = fun i ↦ ((x i : ℝ) : UnitAddCircle) := by
    ext i; fin_cases i <;> [exact hx₀.symm; exact hx₁.symm]
  rw [hz, cellularFlowV0_lift_eq]
  have hsq : ‖WithLp.toLp 2 ![-Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1),
      Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)]‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.cos_sq_le_one (2 * Real.pi * x 1), Real.sin_sq_le_one (2 * Real.pi * x 1),
      sq_nonneg (Real.sin (2 * Real.pi * x 0)), sq_nonneg (Real.cos (2 * Real.pi * x 0)),
      Real.sin_sq_add_cos_sq (2 * Real.pi * x 0)]
  nlinarith [norm_nonneg (WithLp.toLp 2
    ![-Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1),
      Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)])]
private lemma cellularFlowV0_lift_eq_sum (x : EuclideanSpace ℝ (Fin 2)) :
    cellularFlowV0 (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      (-Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [cellularFlowV0_lift_eq]; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
/-- Smoothness of the periodic lift of `Papers.arxiv_2607_23212.cellularFlowV0`. -/
theorem contDiff_lift_cellularFlowV0 :
    ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
      cellularFlowV0 (fun i ↦ ((x i : ℝ) : UnitAddCircle)) := by
  rw [funext cellularFlowV0_lift_eq_sum]
  have hp (i : Fin 2) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x i) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (((Real.contDiff_sin.comp (hp 0)).neg.mul (Real.contDiff_cos.comp (hp 1))).smul
    contDiff_const).add (((Real.contDiff_cos.comp (hp 0)).mul (Real.contDiff_sin.comp (hp 1))).smul
      contDiff_const)
private lemma contDiff_lift_smul_cellularFlowV0 (c : ℝ) :
    ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
      c • cellularFlowV0 (fun i ↦ ((x i : ℝ) : UnitAddCircle)) :=
  contDiff_lift_cellularFlowV0.const_smul c
/-- Pointwise divergence-free property $\nabla \cdot \vec V_0 = 0$ on the lift. -/
theorem div_lift_cellularFlowV0_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cellularFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle))) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0 := by
  let L (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hL (i : Fin 2) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * y i)
      (L i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul (2 * Real.pi)
  have htot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (-Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (Real.cos (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1) _ x :=
    ((((Real.hasDerivAt_sin _).comp_hasFDerivAt x (hL 0)).neg.mul
      ((Real.hasDerivAt_cos _).comp_hasFDerivAt x (hL 1))).smul_const
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
      ((((Real.hasDerivAt_cos _).comp_hasFDerivAt x (hL 0)).mul
        ((Real.hasDerivAt_sin _).comp_hasFDerivAt x (hL 1))).smul_const
          (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  rw [funext cellularFlowV0_lift_eq_sum, htot.fderiv, Fin.sum_univ_two]
  simp [L, EuclideanSpace.basisFun_apply]; ring
private lemma div_lift_smul_cellularFlowV0_eq_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      c • cellularFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle))) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0 := by
  have hfd := ((contDiff_lift_cellularFlowV0.differentiable one_ne_zero) x).hasFDerivAt.const_smul c
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
      c • cellularFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle))) =
      c • fun y ↦ cellularFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle)) from rfl, hfd.fderiv]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    div_lift_cellularFlowV0_eq_zero, mul_zero]
/-- Continuous inner product $z \mapsto \langle b(z), \vec P \rangle_{\mathbb{R}^2}$ embedded in
$L^2(\mathbb{T}^2)$ with periodic box measure. -/
def periodicInnerL2 (b : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hb : Continuous b)
    (P_dir : EuclideanSpace ℝ (Fin 2)) : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  (Continuous.memLp_of_hasCompactSupport (hb.inner continuous_const) (.of_compactSpace _)).toLp
    (fun z ↦ ⟪b z, P_dir⟫_ℝ)
/-- Almost-everywhere evaluation of `Papers.arxiv_2607_23212.periodicInnerL2`. -/
theorem periodicInnerL2_apply_ae (b : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hb : Continuous b) (P_dir : EuclideanSpace ℝ (Fin 2)) :
    (periodicInnerL2 b hb P_dir : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 2 1] fun z ↦ ⟪b z, P_dir⟫_ℝ :=
  (Continuous.memLp_of_hasCompactSupport (hb.inner continuous_const)
    (.of_compactSpace _)).coeFn_toLp
/-- Scalar multiplication law for `Papers.arxiv_2607_23212.periodicInnerL2`. -/
theorem periodicInnerL2_smul (c : ℝ) (b : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hb : Continuous b) (P_dir : EuclideanSpace ℝ (Fin 2)) :
    periodicInnerL2 (fun z ↦ c • b z) (hb.const_smul c) P_dir = c • periodicInnerL2 b hb P_dir := by
  refine Lp.ext ?_
  filter_upwards [periodicInnerL2_apply_ae (fun z ↦ c • b z) (hb.const_smul c) P_dir,
    periodicInnerL2_apply_ae b hb P_dir,
    Lp.coeFn_smul c (periodicInnerL2 b hb P_dir)] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, real_inner_smul_left]
/-- Subtraction law for `Papers.arxiv_2607_23212.periodicInnerL2`. -/
theorem periodicInnerL2_sub {b₁ b₂ : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (P_dir : EuclideanSpace ℝ (Fin 2)) :
    periodicInnerL2 (fun z ↦ b₁ z - b₂ z) (hb₁.sub hb₂) P_dir =
      periodicInnerL2 b₁ hb₁ P_dir - periodicInnerL2 b₂ hb₂ P_dir := by
  refine Lp.ext ?_
  filter_upwards [periodicInnerL2_apply_ae (fun z ↦ b₁ z - b₂ z) (hb₁.sub hb₂) P_dir,
    periodicInnerL2_apply_ae b₁ hb₁ P_dir, periodicInnerL2_apply_ae b₂ hb₂ P_dir,
    Lp.coeFn_sub (periodicInnerL2 b₁ hb₁ P_dir) (periodicInnerL2 b₂ hb₂ P_dir)] with z h12 h1 h2 hs
  rw [h12, hs, Pi.sub_apply, h1, h2, inner_sub_left]
/-- Zero spatial mean is preserved under scalar multiplication in `periodicInnerL2`. -/
theorem isPeriodicZeroMean_periodicInnerL2_smul (c : ℝ)
    {b : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)} {hb : Continuous b}
    {P_dir : EuclideanSpace ℝ (Fin 2)}
    (hb_zm : UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 b hb P_dir)) :
    UnitAddTorus.IsPeriodicZeroMean
      (periodicInnerL2 (fun z ↦ c • b z) (hb.const_smul c) P_dir) := by
  rw [periodicInnerL2_smul]; exact hb_zm.smul zero_lt_one c
private lemma integral_mFourier_im_eq_zero {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    ∫ z : UnitAddTorus (Fin 2), (UnitAddTorus.mFourier k z).im = 0 := by
  have hint_c : ∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier k z = 0 := by
    have hm := TauCeti.UnitAddTorus.mFourierCoeff_mFourier k 0
    rw [Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk] at hm
    simpa [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, UnitAddTorus.mFourier_zero]
      using hm
  have hint : Integrable (UnitAddTorus.mFourier k : UnitAddTorus (Fin 2) → ℂ) :=
    (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa [Complex.imCLM_apply, hint_c] using Complex.imCLM.integral_comp_comm hint
/-- Zero spatial mean of $z \mapsto \langle \vec V_0(z), \vec P \rangle_{\mathbb{R}^2}$ for every
direction $\vec P \in \mathbb{R}^2$. -/
theorem isPeriodicZeroMean_cellularFlowDot (P_dir : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus.IsPeriodicZeroMean
      (periodicInnerL2 cellularFlowV0 continuous_cellularFlowV0 P_dir) := by
  rw [UnitAddTorus.isPeriodicZeroMean_iff,
    UnitAddTorus.torusCosCoeff_congr_ae ((UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1
      (periodicInnerL2_apply_ae cellularFlowV0 continuous_cellularFlowV0 P_dir)),
    UnitAddTorus.torusCosCoeff_zero]
  have hint (k : Fin 2 → ℤ) : Integrable (fun z : UnitAddTorus (Fin 2) ↦
      (UnitAddTorus.mFourier k z).im) :=
    (Complex.continuous_im.comp
      (UnitAddTorus.mFourier k).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfn : (fun z : UnitAddTorus (Fin 2) ↦ ⟪cellularFlowV0 z, P_dir⟫_ℝ) = fun z ↦
      (P_dir 0 * -(1 / 2 : ℝ) + P_dir 1 * (1 / 2 : ℝ)) * (UnitAddTorus.mFourier ![1, 1] z).im +
        (P_dir 0 * -(1 / 2 : ℝ) - P_dir 1 * (1 / 2 : ℝ)) *
          (UnitAddTorus.mFourier ![1, -1] z).im := by
    funext z; rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [cellularFlowV0, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hfn, integral_add ((hint _).const_mul _) ((hint _).const_mul _), integral_const_mul,
    integral_const_mul, integral_mFourier_im_eq_zero (by decide),
    integral_mFourier_im_eq_zero (by decide)]
  simp
end CellularFlow

/-! ### Mean-Free Viscous G-Equation Nonlinear Operator -/
section ViscousGNonlinear
private lemma memLp_viscousGEnergy (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2))
    (u : PeriodicZeroMeanH1) :
    MemLp (fun z ↦ S_l * ‖P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z‖)
      2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  (((MeasureTheory.memLp_const P_dir).add
    (Lp.memLp (UnitAddTorus.periodicGradL2 2 1 u.1))).norm).const_mul S_l
/-- Gradient-norm flame speed term $z \mapsto S_l |\vec P + \nabla u(z)|$ in $L^2(\mathbb{T}^2)$. -/
def viscousGEnergyL2 (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (u : PeriodicZeroMeanH1) :
    Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  (memLp_viscousGEnergy S_l P_dir u).toLp
    (fun z ↦ S_l * ‖P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z‖)
/-- Almost-everywhere evaluation of `Papers.arxiv_2607_23212.viscousGEnergyL2`. -/
theorem viscousGEnergyL2_apply_ae (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2))
    (u : PeriodicZeroMeanH1) :
    (viscousGEnergyL2 S_l P_dir u : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 2 1] fun z ↦
        S_l * ‖P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z‖ :=
  (memLp_viscousGEnergy S_l P_dir u).coeFn_toLp
/-- Nonlinear operator of the mean-free viscous G-equation:
$F(u; \mu) = S_l |\vec P + \nabla u| - \int_{\mathbb{T}^2} S_l |\vec P + \nabla u| \, d\mathbf{x}
+ B_\mu \cdot \vec P \in L_0^2([0, 1]^2)$. -/
def viscousGNonlinear (B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hB : ∀ μ, Continuous (B μ))
    (hB_zm : ∀ μ P, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P))
    (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) (u : PeriodicZeroMeanH1) :
    PeriodicZeroMeanL2 :=
  ⟨UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (viscousGEnergyL2 S_l P_dir u) +
      periodicInnerL2 (B μ) (hB μ) P_dir,
    (UnitAddTorus.mem_periodicZeroMeanL2Subspace_iff _).2
      ((UnitAddTorus.isPeriodicZeroMean_periodicFluctProjL2 zero_lt_one _).add zero_lt_one
        (hB_zm μ P_dir))⟩
/-- Defining formula for `Papers.arxiv_2607_23212.viscousGNonlinear`. -/
theorem viscousGNonlinear_def (B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hB : ∀ μ, Continuous (B μ))
    (hB_zm : ∀ μ P, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P))
    (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) :
    viscousGNonlinear B hB hB_zm S_l P_dir μ = fun u : PeriodicZeroMeanH1 ↦
      ⟨UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (viscousGEnergyL2 S_l P_dir u) +
          periodicInnerL2 (B μ) (hB μ) P_dir,
        (UnitAddTorus.mem_periodicZeroMeanL2Subspace_iff _).2
          ((UnitAddTorus.isPeriodicZeroMean_periodicFluctProjL2 zero_lt_one _).add zero_lt_one
            (hB_zm μ P_dir))⟩ := by rfl
/-- Underlying $L^2(\mathbb{T}^2)$ value of `Papers.arxiv_2607_23212.viscousGNonlinear`. -/
@[simp, grind =]
theorem coe_viscousGNonlinear (B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hB : ∀ μ, Continuous (B μ))
    (hB_zm : ∀ μ P, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P))
    (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) (u : PeriodicZeroMeanH1) :
    (viscousGNonlinear B hB hB_zm S_l P_dir μ u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =
      UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (viscousGEnergyL2 S_l P_dir u) +
        periodicInnerL2 (B μ) (hB μ) P_dir := by rfl
/-- Cross-space Lipschitz continuity of `viscousGNonlinear` from
$\dot{H}^1_{\mathrm{per}}([0, 1]^2)$ into $L_0^2([0, 1]^2)$ with $L_F(\mu) = 2 S_l$. -/
theorem isCrossSpaceLipschitz_viscousGNonlinear
    {P : Set ℝ} {B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hB : ∀ μ, Continuous (B μ))
    (hB_zm : ∀ μ P_dir, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P_dir))
    {S_l : ℝ} (hS_l : 0 ≤ S_l) (P_dir : EuclideanSpace ℝ (Fin 2)) :
    IsCrossSpaceLipschitz P (viscousGNonlinear B hB hB_zm S_l P_dir) (fun _ ↦ 2 * S_l) := by
  rw [isCrossSpaceLipschitz_iff]
  refine ⟨continuousOn_const, fun _ _ ↦ by linarith, fun μ _ u v ↦ ?_⟩
  have hsub : (viscousGNonlinear B hB hB_zm S_l P_dir μ u :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) -
      (viscousGNonlinear B hB hB_zm S_l P_dir μ v :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =
      UnitAddTorus.periodicFluctProjL2 2 zero_lt_one
        (viscousGEnergyL2 S_l P_dir u - viscousGEnergyL2 S_l P_dir v) := by
    rw [coe_viscousGNonlinear, coe_viscousGNonlinear, map_sub]; abel
  have hdiff_le : ‖viscousGEnergyL2 S_l P_dir u - viscousGEnergyL2 S_l P_dir v‖ ≤
      S_l * ‖UnitAddTorus.periodicGradL2 2 1 (u.1 - v.1)‖ := by
    have hae : ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
        ‖(viscousGEnergyL2 S_l P_dir u - viscousGEnergyL2 S_l P_dir v) z‖ ≤
          S_l * ‖UnitAddTorus.periodicGradL2 2 1 (u.1 - v.1) z‖ := by
      filter_upwards [Lp.coeFn_sub (viscousGEnergyL2 S_l P_dir u) (viscousGEnergyL2 S_l P_dir v),
        viscousGEnergyL2_apply_ae S_l P_dir u, viscousGEnergyL2_apply_ae S_l P_dir v,
        Lp.coeFn_sub (UnitAddTorus.periodicGradL2 2 1 u.1)
          (UnitAddTorus.periodicGradL2 2 1 v.1)] with z hsub_e hu hv hsub_g
      rw [hsub_e, Pi.sub_apply, hu, hv, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg hS_l, map_sub, hsub_g, Pi.sub_apply]
      exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans_eq (by congr 1; abel)) hS_l
    have heLp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
    rw [Lp.norm_def, Lp.norm_def]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top (UnitAddTorus.periodicGradL2 2 1 (u.1 - v.1)))) heLp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS_l] at htr
  rw [← Submodule.norm_coe, Submodule.coe_sub, hsub]
  refine (UnitAddTorus.norm_periodicFluctProjL2_le zero_lt_one _).trans (hdiff_le.trans ?_)
  refine (mul_le_mul_of_nonneg_left ?_ hS_l).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [← Submodule.norm_coe (u - v), Submodule.coe_sub]
  exact UnitAddTorus.norm_periodicGradL2_le (u.1 - v.1)
end ViscousGNonlinear

/-! ### Subcase 2a: Markstein-Number Perturbation -/
section MarksteinPerturbation
/-- Linear Lipschitz-type continuity modulus $\omega(s) = C \max(s, 0)$. -/
def lipschitzModulus (C s : ℝ) : ℝ := C * max s 0
/-- Defining formula for `Papers.arxiv_2607_23212.lipschitzModulus`. -/
theorem lipschitzModulus_def (C : ℝ) : lipschitzModulus C = fun s ↦ C * max s 0 := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_23212.lipschitzModulus`. -/
@[simp, grind =]
theorem lipschitzModulus_apply (C s : ℝ) : lipschitzModulus C s = C * max s 0 := by rfl
/-- When $C \ge 0$, `Papers.arxiv_2607_23212.lipschitzModulus C` is a continuity modulus. -/
theorem isContinuityModulus_lipschitzModulus {C : ℝ} (hC : 0 ≤ C) :
    IsContinuityModulus (lipschitzModulus C) := by
  rw [isContinuityModulus_iff]
  refine ⟨fun r hr ↦ mul_nonneg hC (le_max_of_le_left hr), by simp [lipschitzModulus_apply],
    fun r hr s hs hrs ↦ mul_le_mul_of_nonneg_left (max_le_max hrs le_rfl) hC, ?_⟩
  have hcont : Continuous (lipschitzModulus C) :=
    continuous_const.mul (continuous_id.max continuous_const)
  have ht := hcont.tendsto 0
  rw [lipschitzModulus_apply, max_self, mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds
/-- Constant-zero continuity modulus. -/
theorem isContinuityModulus_zero : IsContinuityModulus (fun _ : ℝ ↦ (0 : ℝ)) := by
  rw [isContinuityModulus_iff]
  exact ⟨fun _ _ ↦ le_rfl, rfl, fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds⟩
/-- Complete verification of bilinear and nonlinear assumptions for the Markstein-number
perturbation ($\mu = d$, $B_\mu = A \vec V_0$, $D_\mu = \mu S_l$) of the mean-free viscous
G-equation. -/
theorem viscousG_markstein_assumptions
    {P : Set ℝ} (hP_pos : ∀ μ ∈ P, 0 < μ) (A : ℝ) {S_l : ℝ} (hS_l : 0 < S_l)
    (P_dir : EuclideanSpace ℝ (Fin 2)) :
    let B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ z ↦ A • cellularFlowV0 z
    let hB : ∀ μ, Continuous (B μ) := fun _ ↦ continuous_cellularFlowV0.const_smul A
    let hB_zm : ∀ μ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P_d) :=
      fun _ P_d ↦ isPeriodicZeroMean_periodicInnerL2_smul A (isPeriodicZeroMean_cellularFlowDot P_d)
    let a := periodicAdvDiffBilin B hB (fun μ ↦ μ * S_l)
    let F := viscousGNonlinear B hB hB_zm S_l P_dir
    IsBilinearCont P a (fun μ ↦ |A| + μ * S_l) ∧
      IsBilinearCoercive P a (fun μ ↦ μ * S_l / ((2 * Real.pi) ^ (-2 : ℤ) + 1)) ∧
      IsBilinearParamCont P a (lipschitzModulus S_l) ∧
      IsCrossSpaceLipschitz P F (fun _ ↦ 2 * S_l) ∧
      IsNonlinearParamCont P F (fun _ ↦ 0) := by
  intro B hB hB_zm a F
  have hD_cont : ContinuousOn (fun μ : ℝ ↦ μ * S_l) P :=
    (continuous_id.mul continuous_const).continuousOn
  have hD_pos : ∀ μ ∈ P, 0 < μ * S_l := fun μ hμ ↦ mul_pos (hP_pos μ hμ) hS_l
  have hB_bound : ∀ μ ∈ P, ∀ z : UnitAddTorus (Fin 2), ‖B μ z‖ ≤ |A| := fun _ _ z ↦ by
    dsimp only [B]; rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_cellularFlowV0_le z) (abs_nonneg A)
  refine ⟨isBilinearCont_periodicAdvDiffBilin hB continuousOn_const hD_cont hB_bound hD_pos,
    isBilinearCoercive_periodicAdvDiffBilin hB (fun _ _ ↦ contDiff_lift_smul_cellularFlowV0 A)
      (fun _ _ x ↦ div_lift_smul_cellularFlowV0_eq_zero A x) hD_cont hD_pos,
    isBilinearParamCont_periodicAdvDiffBilin hB (isContinuityModulus_lipschitzModulus hS_l.le)
      (fun μ _ ν _ _ ↦ ?_),
    isCrossSpaceLipschitz_viscousGNonlinear hB hB_zm hS_l.le P_dir, ?_⟩
  · simp only [B, sub_self, norm_zero, zero_add, lipschitzModulus_apply,
      max_eq_left (abs_nonneg (μ - ν))]
    rw [← sub_mul, abs_mul, abs_of_pos hS_l, mul_comm]
  · rw [isNonlinearParamCont_iff]
    refine ⟨isContinuityModulus_zero, fun μ _ ν _ u ↦ ?_⟩
    have hEq : F μ u = F ν u := by ext1; simp only [F, coe_viscousGNonlinear, B]
    rw [hEq, sub_self, norm_zero, zero_mul]
/-- Benchmark instantiation for the Markstein-number perturbation with $A = 4$, $S_l = 1$,
$\vec P = (1, 0)$, and $\mathcal{P} = [0.08, 0.12]$. -/
theorem viscousG_markstein_benchmark :
    let P : Set ℝ := Icc (0.08 : ℝ) 0.12
    let P_dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z ↦ (4 : ℝ) • cellularFlowV0 z
    let hB : ∀ μ, Continuous (B μ) := fun _ ↦ continuous_cellularFlowV0.const_smul (4 : ℝ)
    let hB_zm : ∀ μ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P_d) :=
      fun _ P_d ↦
        isPeriodicZeroMean_periodicInnerL2_smul (4 : ℝ) (isPeriodicZeroMean_cellularFlowDot P_d)
    let a := periodicAdvDiffBilin B hB (fun μ ↦ μ * 1)
    let F := viscousGNonlinear B hB hB_zm 1 P_dir
    IsCompact P ∧ P.Nonempty ∧ (0.1 : ℝ) ∈ P ∧ (0.115 : ℝ) ∈ P ∧
      IsBilinearCont P a (fun μ ↦ |(4 : ℝ)| + μ * 1) ∧
      IsBilinearCoercive P a (fun μ ↦ μ * 1 / ((2 * Real.pi) ^ (-2 : ℤ) + 1)) ∧
      IsBilinearParamCont P a (lipschitzModulus 1) ∧
      IsCrossSpaceLipschitz P F (fun _ ↦ 2 * 1) ∧
      IsNonlinearParamCont P F (fun _ ↦ 0) :=
  ⟨isCompact_Icc, ⟨0.1, by norm_num⟩, by norm_num, by norm_num,
    viscousG_markstein_assumptions (fun μ hμ ↦ by linarith [hμ.1]) 4 zero_lt_one
      (WithLp.toLp 2 ![1, 0])⟩
end MarksteinPerturbation

/-! ### Subcase 2b: Nonlinear Flow-Amplitude Parameterization -/
section NonlinearFlowAmplitude
/-- Hölder regularity of $x \mapsto x^\gamma$ on $[0, \infty)$ for $0 \le \gamma \le 1$:
$|a^\gamma - b^\gamma| \le |a - b|^\gamma$. -/
theorem rpow_sub_abs_le_abs_rpow {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : |a ^ γ - b ^ γ| ≤ |a - b| ^ γ := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_sub_comm (a ^ γ) (b ^ γ),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hγ₀)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    have hadd := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) ha hγ₀ hγ₁
    rw [sub_add_cancel] at hadd; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hγ₀)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have hadd := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hba) hb hγ₀ hγ₁
    rw [sub_add_cancel] at hadd; linarith
/-- Hölder continuity modulus $\omega(s) = C (\max(s, 0))^\gamma$. -/
def holderModulus (C γ s : ℝ) : ℝ := C * (max s 0) ^ γ
/-- Defining formula for `Papers.arxiv_2607_23212.holderModulus`. -/
theorem holderModulus_def (C γ : ℝ) : holderModulus C γ = fun s ↦ C * (max s 0) ^ γ := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_23212.holderModulus`. -/
@[simp, grind =]
theorem holderModulus_apply (C γ s : ℝ) : holderModulus C γ s = C * (max s 0) ^ γ := by rfl
/-- For $C \ge 0$ and $\gamma > 0$, `holderModulus C γ` is a continuity modulus. -/
theorem isContinuityModulus_holderModulus {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    IsContinuityModulus (holderModulus C γ) := by
  rw [isContinuityModulus_iff]
  refine ⟨fun r hr ↦ mul_nonneg hC (Real.rpow_nonneg (le_max_of_le_left hr) _),
    by rw [holderModulus_apply, max_self, Real.zero_rpow hγ.ne', mul_zero],
    fun r hr s hs hrs ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_of_le_left hr) (max_le_max hrs le_rfl) hγ.le) hC, ?_⟩
  have hcont : Continuous (holderModulus C γ) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦ .inr hγ.le)
  have ht := hcont.tendsto 0
  rw [holderModulus_apply, max_self, Real.zero_rpow hγ.ne', mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds
/-- Nonlinear flow-amplitude map $A(\mu) = A_0 + c_A |\mu - \mu_0|^\gamma$. -/
def nonlinearFlowAmp (A₀ c_A μ₀ γ μ : ℝ) : ℝ := A₀ + c_A * |μ - μ₀| ^ γ
/-- Defining formula for `Papers.arxiv_2607_23212.nonlinearFlowAmp`. -/
theorem nonlinearFlowAmp_def (A₀ c_A μ₀ γ : ℝ) :
    nonlinearFlowAmp A₀ c_A μ₀ γ = fun μ ↦ A₀ + c_A * |μ - μ₀| ^ γ := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_23212.nonlinearFlowAmp`. -/
@[simp, grind =]
theorem nonlinearFlowAmp_apply (A₀ c_A μ₀ γ μ : ℝ) :
    nonlinearFlowAmp A₀ c_A μ₀ γ μ = A₀ + c_A * |μ - μ₀| ^ γ := by rfl
/-- Continuity of `Papers.arxiv_2607_23212.nonlinearFlowAmp` when $0 < \gamma$. -/
theorem continuous_nonlinearFlowAmp (A₀ c_A μ₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Continuous (nonlinearFlowAmp A₀ c_A μ₀ γ) := by
  rw [nonlinearFlowAmp_def]
  exact continuous_const.add (continuous_const.mul
    ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦ .inr hγ.le))
/-- Hölder estimate $|A(\mu) - A(\nu)| \le c_A |\mu - \nu|^\gamma$ for $0 < \gamma < 1$ and
$c_A \ge 0$. -/
theorem abs_nonlinearFlowAmp_sub_le (A₀ : ℝ) {c_A : ℝ} (hcA : 0 ≤ c_A) (μ₀ : ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (μ ν : ℝ) :
    |nonlinearFlowAmp A₀ c_A μ₀ γ μ - nonlinearFlowAmp A₀ c_A μ₀ γ ν| ≤
      holderModulus c_A γ |μ - ν| := by
  rw [nonlinearFlowAmp_apply, nonlinearFlowAmp_apply, holderModulus_apply,
    max_eq_left (abs_nonneg _),
    show (A₀ + c_A * |μ - μ₀| ^ γ) - (A₀ + c_A * |ν - μ₀| ^ γ) =
      c_A * (|μ - μ₀| ^ γ - |ν - μ₀| ^ γ) by ring, abs_mul, abs_of_nonneg hcA]
  refine mul_le_mul_of_nonneg_left ((rpow_sub_abs_le_abs_rpow (abs_nonneg _) (abs_nonneg _)
    hγ₀ hγ₁).trans (Real.rpow_le_rpow (abs_nonneg _) ?_ hγ₀)) hcA
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
/-- Complete verification of bilinear and nonlinear assumptions for the nonlinear flow-amplitude
parameterization $A(\mu) = A_0 + c_A |\mu - \mu_0|^\gamma$ ($0 < \gamma < 1$, $c_A \ge 0$) with
fixed $d > 0$ and $S_l > 0$. -/
theorem viscousG_nonlinearAmp_assumptions
    (P : Set ℝ) (A₀ : ℝ) {c_A : ℝ} (hcA : 0 ≤ c_A) (μ₀ : ℝ) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {d S_l : ℝ} (hd : 0 < d) (hS_l : 0 < S_l)
    (P_dir : EuclideanSpace ℝ (Fin 2)) :
    let B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun μ z ↦ nonlinearFlowAmp A₀ c_A μ₀ γ μ • cellularFlowV0 z
    let hB : ∀ μ, Continuous (B μ) :=
      fun μ ↦ continuous_cellularFlowV0.const_smul (nonlinearFlowAmp A₀ c_A μ₀ γ μ)
    let hB_zm : ∀ μ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P_d) :=
      fun μ P_d ↦ isPeriodicZeroMean_periodicInnerL2_smul (nonlinearFlowAmp A₀ c_A μ₀ γ μ)
        (isPeriodicZeroMean_cellularFlowDot P_d)
    let a := periodicAdvDiffBilin B hB (fun _ ↦ d * S_l)
    let F := viscousGNonlinear B hB hB_zm S_l P_dir
    let cF := c_A * ‖periodicInnerL2 cellularFlowV0 continuous_cellularFlowV0 P_dir‖
    IsBilinearCont P a (fun μ ↦ |nonlinearFlowAmp A₀ c_A μ₀ γ μ| + d * S_l) ∧
      IsBilinearCoercive P a (fun _ ↦ d * S_l / ((2 * Real.pi) ^ (-2 : ℤ) + 1)) ∧
      IsBilinearParamCont P a (holderModulus c_A γ) ∧
      IsCrossSpaceLipschitz P F (fun _ ↦ 2 * S_l) ∧
      IsNonlinearParamCont P F (holderModulus cF γ) := by
  intro B hB hB_zm a F cF
  have hD_cont : ContinuousOn (fun _ : ℝ ↦ d * S_l) P := continuousOn_const
  have hD_pos : ∀ μ ∈ P, 0 < d * S_l := fun _ _ ↦ mul_pos hd hS_l
  have hM_cont : ContinuousOn (fun μ ↦ |nonlinearFlowAmp A₀ c_A μ₀ γ μ|) P :=
    (continuous_nonlinearFlowAmp A₀ c_A μ₀ hγ₀).abs.continuousOn
  have hB_bound : ∀ μ ∈ P, ∀ z : UnitAddTorus (Fin 2),
      ‖B μ z‖ ≤ |nonlinearFlowAmp A₀ c_A μ₀ γ μ| := fun μ _ z ↦ by
    dsimp only [B]; rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_cellularFlowV0_le z) (abs_nonneg _)
  refine ⟨isBilinearCont_periodicAdvDiffBilin hB hM_cont hD_cont hB_bound hD_pos,
    isBilinearCoercive_periodicAdvDiffBilin hB
      (fun μ _ ↦ contDiff_lift_smul_cellularFlowV0 (nonlinearFlowAmp A₀ c_A μ₀ γ μ))
      (fun μ _ x ↦ div_lift_smul_cellularFlowV0_eq_zero (nonlinearFlowAmp A₀ c_A μ₀ γ μ) x)
      hD_cont hD_pos,
    isBilinearParamCont_periodicAdvDiffBilin hB (isContinuityModulus_holderModulus hcA hγ₀)
      (fun μ _ ν _ z ↦ ?_),
    isCrossSpaceLipschitz_viscousGNonlinear hB hB_zm hS_l.le P_dir, ?_⟩
  · simp only [sub_self, abs_zero, add_zero]
    rw [show B μ z - B ν z =
        (nonlinearFlowAmp A₀ c_A μ₀ γ μ - nonlinearFlowAmp A₀ c_A μ₀ γ ν) •
          cellularFlowV0 z by simp only [B, sub_smul], norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_nonlinearFlowAmp_sub_le A₀ hcA μ₀ hγ₀.le hγ₁.le μ ν)
      (norm_cellularFlowV0_le z) (norm_nonneg _)
      ((isContinuityModulus_holderModulus hcA hγ₀).nonneg _ (abs_nonneg _))).trans_eq (mul_one _)
  · rw [isNonlinearParamCont_iff]
    have hcF0 : 0 ≤ cF := mul_nonneg hcA (norm_nonneg _)
    refine ⟨isContinuityModulus_holderModulus hcF0 hγ₀, fun μ _ ν _ u ↦ ?_⟩
    have hdiff : (F μ u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) -
        (F ν u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =
        (nonlinearFlowAmp A₀ c_A μ₀ γ μ - nonlinearFlowAmp A₀ c_A μ₀ γ ν) •
          periodicInnerL2 cellularFlowV0 continuous_cellularFlowV0 P_dir := by
      rw [coe_viscousGNonlinear, coe_viscousGNonlinear, add_sub_add_left_eq_sub,
        ← periodicInnerL2_sub (hB μ) (hB ν),
        ← periodicInnerL2_smul _ cellularFlowV0 continuous_cellularFlowV0]
      congr 1; funext z; simp only [B, sub_smul]
    have hmod_le : |nonlinearFlowAmp A₀ c_A μ₀ γ μ - nonlinearFlowAmp A₀ c_A μ₀ γ ν| *
        ‖periodicInnerL2 cellularFlowV0 continuous_cellularFlowV0 P_dir‖ ≤
        holderModulus cF γ |μ - ν| :=
      (mul_le_mul_of_nonneg_right (abs_nonlinearFlowAmp_sub_le A₀ hcA μ₀ hγ₀.le hγ₁.le μ ν)
        (norm_nonneg _)).trans_eq
        (by rw [holderModulus_apply, holderModulus_apply]; dsimp [cF]; ring)
    rw [← Submodule.norm_coe, Submodule.coe_sub, hdiff, norm_smul, Real.norm_eq_abs]
    exact hmod_le.trans (le_mul_of_one_le_right
      ((isContinuityModulus_holderModulus hcF0 hγ₀).nonneg _ (abs_nonneg _))
      (by linarith [norm_nonneg u]))
/-- Benchmark instantiation for the nonlinear flow-amplitude test with $\gamma = 1/2$,
$A_0 = 4$, $c_A = 1$, $\mu_0 = 1$, $d = 0.1$, $S_l = 1$, $\vec P = (1, 0)$, and
$\mathcal{P} = [1.0, 1.05]$. -/
theorem viscousG_nonlinearAmp_benchmark :
    let P : Set ℝ := Icc (1.0 : ℝ) 1.05
    let P_dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun μ z ↦ nonlinearFlowAmp 4 1 1 (1 / 2) μ • cellularFlowV0 z
    let hB : ∀ μ, Continuous (B μ) :=
      fun μ ↦ continuous_cellularFlowV0.const_smul (nonlinearFlowAmp 4 1 1 (1 / 2) μ)
    let hB_zm : ∀ μ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 (B μ) (hB μ) P_d) :=
      fun μ P_d ↦ isPeriodicZeroMean_periodicInnerL2_smul (nonlinearFlowAmp 4 1 1 (1 / 2) μ)
        (isPeriodicZeroMean_cellularFlowDot P_d)
    let a := periodicAdvDiffBilin B hB (fun _ ↦ 0.1 * 1)
    let F := viscousGNonlinear B hB hB_zm 1 P_dir
    let cF := 1 * ‖periodicInnerL2 cellularFlowV0 continuous_cellularFlowV0 P_dir‖
    IsCompact P ∧ P.Nonempty ∧ (1.0 : ℝ) ∈ P ∧ (1.05 : ℝ) ∈ P ∧
      IsBilinearCont P a (fun μ ↦ |nonlinearFlowAmp 4 1 1 (1 / 2) μ| + 0.1 * 1) ∧
      IsBilinearCoercive P a (fun _ ↦ 0.1 * 1 / ((2 * Real.pi) ^ (-2 : ℤ) + 1)) ∧
      IsBilinearParamCont P a (holderModulus 1 (1 / 2)) ∧
      IsCrossSpaceLipschitz P F (fun _ ↦ 2 * 1) ∧
      IsNonlinearParamCont P F (holderModulus cF (1 / 2)) :=
  ⟨isCompact_Icc, ⟨1.0, by norm_num⟩, by norm_num, by norm_num,
    viscousG_nonlinearAmp_assumptions (Icc (1.0 : ℝ) 1.05) 4 zero_le_one 1
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one (WithLp.toLp 2 ![1, 0])⟩
end NonlinearFlowAmplitude
end Papers.arxiv_2607_23212
end
