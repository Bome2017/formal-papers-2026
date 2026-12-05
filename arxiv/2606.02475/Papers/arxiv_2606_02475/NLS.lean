module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Kasumba, Ronald Katende,
   "Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers",
   arXiv:2606.02475, https://arxiv.org/abs/2606.02475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2606_02475.Framework
public import Papers.arxiv_2606_02475.Metrics
public import Papers.arxiv_2606_02475.Refinement

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Two-Dimensional Forced Nonlinear Schrödinger Proxy Experiment

Formalization under standard Lean axioms of §2.8 (Two-Dimensional Nonlinear Schrödinger Proxy
Experiment) of Henry Kasumba and Ronald Katende, *"Physics-Informed Residuals for Adaptive Mesh
Refinement in Finite-Difference PDE Solvers"* (`arXiv:2606.02475`):

1. **Domain, horizon, and nonlinearity parameter**: spatial domain `Ω_N = (0, 1)^2 ⊂ ℝ^2`, time
   horizon `T_N = 1`, focusing nonlinearity parameter `κ_N = 1`, with `IsPdeDomain 2 nlsDomain 1`,
   strictly positive finite Lebesgue volume, and whole-domain `AxisBox 2` cover.
2. **Manufactured complex and coupled real fields**: `nlsPStar`, `nlsQStar`, and `nlsPsiStar`,
   proved jointly `C^∞` on `ℝ^2 × ℝ` (`ContDiff ℝ ⊤`) and on spatial and temporal slices.
3. **Exact differential identities and forced complex/real PDE equivalence**: closed-form temporal
   derivatives (`∂_t p* = -p*`, `∂_t q* = -q*`) and spatial Laplacians (`Δ p* = -2π^2 p*`,
   `Δ q* = -2π^2 q*`, `Δ ψ* = -2π^2 ψ*`), manufactured sources `nlsSourceP`, `nlsSourceQ`, and
   `nlsSource`, exact pointwise satisfaction of both the complex forced cubic NLS equation
   `i ∂_t ψ + Δ ψ + κ_N |ψ|^2 ψ = s` (`IsForcedComplexNLS`) and the equivalent two-component real
   system `-q_t + Δ p + κ_N (p^2 + q^2) p = s_p`, `p_t + Δ q + κ_N (p^2 + q^2) q = s_q`
   (`IsForcedRealNLSSystem`), together with a proved equivalence theorem
   `isForcedComplexNLS_iff_realSystem`.
4. **PINN residual vector and cellwise indicator**: `nlsResidual`, `nlsDifferentialOp`,
   `nlsCombinedForcing`, `nlsPackState`, `nlsIndicatorSq`, and `nlsIndicator`, bridged directly to
   `Framework.pointwiseResidual`, `Framework.cellIndicatorSq`, and `Framework.IsGeneralPdeSolution`
   (`d = 2`, `q = 2`).
5. **Exact vanishing, non-trivial separation witness, and benchmark grid counts**: exact
   vanishing of `nlsResidual` and `nlsIndicatorSq` for `(p*, q*)`, a positive-indicator and complex
   `L^2` relative error non-collapse witness on the `12 × 12` quadtree cell `(0, 1/12)^2` at
   `t₀ = 0.5`, and the `12 × 12` -> `2304` cell (`L = 2`) and `48 × 48` -> `2401` vertex benchmark
   counts.

## Main declarations

* **Domain & parameters**: `nlsDomain`, `nlsTimeHorizon`, `nlsKappa`, `nlsInitGridPerAxis`,
  `nlsProxyTime`, `nlsEvalGridPerAxis`, `isOpen_nlsDomain`, `nonempty_nlsDomain`,
  `isBounded_nlsDomain`, `isPdeDomain_nlsDomain`, `mem_frontier_nlsDomain_iff`, `nlsDomainBox`.
* **Manufactured fields**: `nlsPStar`, `nlsQStar`, `nlsPsiStar`, `contDiff_nlsPStar`,
  `contDiff_nlsQStar`, `contDiff_nlsPsiStar`.
* **Differential identities, real-complex equivalence & sources**: `deriv_nlsPStar`,
  `deriv_nlsQStar`, `deriv_nlsPsiStar`, `laplacian_nlsPStar`, `laplacian_nlsQStar`,
  `laplacian_nlsPsiStar`, `nlsSourceP`, `nlsSourceQ`, `nlsSource`, `IsForcedComplexNLS`,
  `IsForcedRealNLSSystem`, `isForcedComplexNLS_iff_realSystem`, `isForcedRealNLSSystem_ref`,
  `isForcedComplexNLS_ref`, `nlsRef_initial_data`, `nlsRef_boundary_data`.
* **Residuals & cell indicator**: `nlsPackState`, `nlsExtractP`, `nlsExtractQ`, `nlsResidual`,
  `nlsDifferentialOp`, `nlsCombinedForcing`, `nlsResidual_eq_pointwiseResidual`,
  `nlsIndicatorSq`, `nlsIndicator`, `nlsIndicatorSq_eq_cellIndicatorSq`,
  `nlsIndicatorSq_ref_eq_zero`, `isGeneralPdeSolution_nlsRef`.
* **Witnesses & benchmark grid**: `nls_positive_indicator_and_noncollapse_witness`,
  `nls_uniform_quad_card_2304`, `nls_uniform_grid_vertex_count_2401`,
  `nls_eval_grid_vertex_count_6561`.

## Source correspondence

From `arxiv_final_copy.tex` (§2.8):

* Domain `Ω_N = (0, 1)^2`, `T_N = 1`, `κ_N = 1`: `nlsDomain`, `nlsTimeHorizon`, `nlsKappa`,
  `isPdeDomain_nlsDomain`.
* `\eqref{eq:exp_nls_complex}`: `IsForcedComplexNLS`, `isForcedComplexNLS_ref`.
* `\eqref{eq:exp_nls_reference}`: `nlsPStar`, `nlsQStar`, `nlsPsiStar`.
* `\eqref{eq:exp_nls_data}`: `nlsRef_initial_data`, `nlsRef_boundary_data`.
* `\eqref{eq:exp_nls_real_p}`–`\eqref{eq:exp_nls_real_q}`: `IsForcedRealNLSSystem`,
  `isForcedComplexNLS_iff_realSystem`, `isForcedRealNLSSystem_ref`.
* `\eqref{eq:exp_nls_source_p}`–`\eqref{eq:exp_nls_source_q}`: `nlsSourceP`, `nlsSourceQ`,
  `nlsSource`.
* `\eqref{eq:exp_nls_residual}`–`\eqref{eq:exp_nls_indicator}`: `nlsResidual`, `nlsIndicatorSq`,
  `nlsIndicator`, `nlsIndicatorSq_eq_cellIndicatorSq`.
* §2.8 mesh/evaluation parameters (`12 × 12`, quad split, `t₀ = 0.5`, `80 × 80`, `48 × 48` ->
  `2304` cells / `2401` vertices): `nlsInitGridPerAxis`, `nlsProxyTime`, `nlsEvalGridPerAxis`,
  `nls_uniform_quad_card_2304`, `nls_uniform_grid_vertex_count_2401`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02475

open EuclideanSpace InnerProductSpace MeasureTheory Metric Set
open scoped Laplacian

/-! ### 1. Domain, Time Horizon, and Experiment Parameters -/
section DomainAndParameters

/-- Spatial domain `Ω_N = (0, 1)^2` for the 2D forced nonlinear Schrödinger proxy test. -/
def nlsDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, 0 < x i ∧ x i < 1}

/-- Definitional expansion of `nlsDomain`. -/
lemma nlsDomain_def :
    nlsDomain = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i ∧ x i < 1} := rfl

/-- Membership characterization for `nlsDomain`. -/
@[simp, grind =]
lemma mem_nlsDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nlsDomain ↔ ∀ i : Fin 2, 0 < x i ∧ x i < 1 := Iff.rfl

/-- Time horizon `T_N = 1` for the 2D nonlinear Schrödinger proxy test. -/
def nlsTimeHorizon : ℝ := 1

/-- Definitional expansion of `nlsTimeHorizon`. -/
lemma nlsTimeHorizon_def : nlsTimeHorizon = 1 := rfl

/-- Focusing cubic nonlinearity coefficient `κ_N = 1`. -/
def nlsKappa : ℝ := 1

/-- Definitional expansion of `nlsKappa`. -/
lemma nlsKappa_def : nlsKappa = 1 := rfl

/-- Initial uniform quadrilateral grid cell count `12` per axis (`12 × 12 = 144` cells). -/
def nlsInitGridPerAxis : ℕ := 12

/-- Definitional expansion of `nlsInitGridPerAxis`. -/
lemma nlsInitGridPerAxis_def : nlsInitGridPerAxis = 12 := rfl

/-- Evaluation time `t₀ = 0.5` for the 2D nonlinear Schrödinger proxy error. -/
def nlsProxyTime : ℝ := 0.5

/-- Definitional expansion of `nlsProxyTime`. -/
lemma nlsProxyTime_def : nlsProxyTime = 0.5 := rfl

/-- Evaluation grid resolution `80` per axis (`80 × 80`) for the 2D NLS proxy error. -/
def nlsEvalGridPerAxis : ℕ := 80

/-- Definitional expansion of `nlsEvalGridPerAxis`. -/
lemma nlsEvalGridPerAxis_def : nlsEvalGridPerAxis = 80 := rfl

/-- The 2D NLS spatial domain `nlsDomain` is open in `ℝ^2`. -/
theorem isOpen_nlsDomain : IsOpen nlsDomain := by
  have heq : nlsDomain = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | 0 < x i ∧ x i < 1} := by
    ext x
    simp [nlsDomain_def]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  exact (isOpen_lt continuous_const hproj).inter (isOpen_lt hproj continuous_const)

/-- The midpoint `(1 / 2, 1 / 2)` belongs to `nlsDomain`. -/
theorem half_mem_nlsDomain :
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ nlsDomain := by
  intro i
  change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
  norm_num

/-- `nlsDomain` is nonempty. -/
theorem nonempty_nlsDomain : nlsDomain.Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)), half_mem_nlsDomain⟩

/-- `nlsDomain` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_nlsDomain : Bornology.IsBounded nlsDomain := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    have hle : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 2, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi := hx i
      rw [Real.norm_eq_abs, abs_of_pos hxi.1]
      nlinarith
    calc ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ 2 := by simpa using hle
      _ ≤ (2 : ℝ) ^ 2 := by norm_num
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

/-- `nlsDomain` and `nlsTimeHorizon` satisfy the admissible PDE domain predicate `IsPdeDomain 2`.
-/
theorem isPdeDomain_nlsDomain : IsPdeDomain 2 nlsDomain nlsTimeHorizon := by
  rw [isPdeDomain_iff]
  exact ⟨by norm_num, by norm_num, isBounded_nlsDomain, by norm_num [nlsTimeHorizon_def]⟩

/-- `nlsDomain` has strictly positive Lebesgue volume. -/
theorem volume_nlsDomain_ne_zero : MeasureTheory.volume nlsDomain ≠ 0 :=
  isOpen_nlsDomain.measure_ne_zero MeasureTheory.volume nonempty_nlsDomain

/-- `nlsDomain` has finite Lebesgue volume. -/
theorem volume_nlsDomain_lt_top : MeasureTheory.volume nlsDomain < ⊤ :=
  isBounded_nlsDomain.measure_lt_top

/-- Whole-domain `AxisBox 2` covering `(0, 1)^2`. -/
def nlsDomainBox : AxisBox 2 := AxisBox.unit 2

/-- The open interior of `nlsDomainBox` equals `nlsDomain`. -/
theorem nlsDomainBox_toOpens_eq :
    (nlsDomainBox.toOpens : Set (EuclideanSpace ℝ (Fin 2))) = nlsDomain := by
  ext x
  rw [SetLike.mem_coe, AxisBox.mem_toOpens_iff, mem_nlsDomain_iff]
  rfl

end DomainAndParameters

/-! ### 2. Manufactured Complex and Coupled Real Fields and Smoothness -/
section ManufacturedFields

/-- Manufactured real component `p*(x, y, t) = exp(-t) sin(π x) sin(π y)`. -/
noncomputable def nlsPStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Definitional expansion of `nlsPStar`. -/
lemma nlsPStar_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsPStar x t = Real.exp (-t) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Evaluation lemma for `nlsPStar`. -/
@[simp, grind =]
lemma nlsPStar_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsPStar x t = Real.exp (-t) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Manufactured imaginary component `q*(x, y, t) = exp(-t) cos(π x) sin(π y)`. -/
noncomputable def nlsQStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-t) * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Definitional expansion of `nlsQStar`. -/
lemma nlsQStar_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsQStar x t = Real.exp (-t) * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Evaluation lemma for `nlsQStar`. -/
@[simp, grind =]
lemma nlsQStar_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsQStar x t = Real.exp (-t) * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Manufactured complex field `ψ*(x, y, t) = p*(x, y, t) + i q*(x, y, t)`. -/
noncomputable def nlsPsiStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℂ :=
  ⟨nlsPStar x t, nlsQStar x t⟩

/-- Definitional expansion of `nlsPsiStar`. -/
lemma nlsPsiStar_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsPsiStar x t = ⟨nlsPStar x t, nlsQStar x t⟩ := rfl

@[simp, grind =]
lemma nlsPsiStar_re (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (nlsPsiStar x t).re = nlsPStar x t := rfl

@[simp, grind =]
lemma nlsPsiStar_im (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (nlsPsiStar x t).im = nlsQStar x t := rfl

lemma nlsPsiStar_eq_add_mul_I (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsPsiStar x t = (nlsPStar x t : ℂ) + (nlsQStar x t : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [nlsPsiStar_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [nlsPsiStar_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im]; ring

private lemma complex_equivRealProdCLM_symm_mk (a b : ℝ) :
    Complex.equivRealProdCLM.symm (a, b) = (⟨a, b⟩ : ℂ) := by
  apply Complex.ext
  · simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]; ring

/-- Joint `C^∞` smoothness of `nlsPStar` on `ℝ^2 × ℝ`. -/
theorem contDiff_nlsPStar :
    ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ nlsPStar xt.1 xt.2) := by
  have hx : ∀ j : Fin 2, ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ xt.1 j) :=
    fun j ↦ (proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hexp : ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.exp (-xt.2)) :=
    Real.contDiff_exp.comp contDiff_snd.neg
  exact (hexp.mul (Real.contDiff_sin.comp (contDiff_const.mul (hx 0)))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (hx 1)))

/-- Spatial `C^∞` smoothness of `nlsPStar (·, t)` at any time `t`. -/
theorem contDiff_nlsPStar_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ nlsPStar x t) :=
  contDiff_nlsPStar.comp (contDiff_id.prodMk contDiff_const)

/-- Temporal `C^∞` smoothness of `nlsPStar x` at any spatial point `x`. -/
theorem contDiff_nlsPStar_time (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nlsPStar x t) :=
  contDiff_nlsPStar.comp (contDiff_const.prodMk contDiff_id)

/-- Joint `C^∞` smoothness of `nlsQStar` on `ℝ^2 × ℝ`. -/
theorem contDiff_nlsQStar :
    ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ nlsQStar xt.1 xt.2) := by
  have hx : ∀ j : Fin 2, ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ xt.1 j) :=
    fun j ↦ (proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hexp : ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.exp (-xt.2)) :=
    Real.contDiff_exp.comp contDiff_snd.neg
  exact (hexp.mul (Real.contDiff_cos.comp (contDiff_const.mul (hx 0)))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (hx 1)))

/-- Spatial `C^∞` smoothness of `nlsQStar (·, t)` at any time `t`. -/
theorem contDiff_nlsQStar_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ nlsQStar x t) :=
  contDiff_nlsQStar.comp (contDiff_id.prodMk contDiff_const)

/-- Temporal `C^∞` smoothness of `nlsQStar x` at any spatial point `x`. -/
theorem contDiff_nlsQStar_time (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nlsQStar x t) :=
  contDiff_nlsQStar.comp (contDiff_const.prodMk contDiff_id)

/-- Joint real `C^∞` smoothness of `nlsPsiStar` on `ℝ^2 × ℝ`. -/
theorem contDiff_nlsPsiStar :
    ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ nlsPsiStar xt.1 xt.2) := by
  have hfn : (fun xt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ nlsPsiStar xt.1 xt.2) =
      fun xt ↦ Complex.equivRealProdCLM.symm (nlsPStar xt.1 xt.2, nlsQStar xt.1 xt.2) := by
    ext xt
    exact (complex_equivRealProdCLM_symm_mk (nlsPStar xt.1 xt.2) (nlsQStar xt.1 xt.2)).symm ▸ rfl
  rw [hfn]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_nlsPStar.prodMk contDiff_nlsQStar)

/-- Spatial real `C^∞` smoothness of `nlsPsiStar (·, t)` at any time `t`. -/
theorem contDiff_nlsPsiStar_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ nlsPsiStar x t) :=
  contDiff_nlsPsiStar.comp (contDiff_id.prodMk contDiff_const)

/-- Temporal real `C^∞` smoothness of `nlsPsiStar x` at any spatial point `x`. -/
theorem contDiff_nlsPsiStar_time (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nlsPsiStar x t) :=
  contDiff_nlsPsiStar.comp (contDiff_const.prodMk contDiff_id)

end ManufacturedFields

/-! ### 3. Derivatives, Laplacians, Sources, and Real/Complex PDE Equivalence -/
section DerivativesAndPDE

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  simpa using hneg.exp

/-- Exact temporal derivative `∂_t p*(x, t) = -p*(x, t)`. -/
theorem deriv_nlsPStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ nlsPStar x s) t = -nlsPStar x t := by
  have hd : HasDerivAt (fun s ↦ nlsPStar x s)
      ((-Real.exp (-t)) * (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1))) t := by
    have hfn : (fun s ↦ nlsPStar x s) =
        fun s ↦ Real.exp (-s) * (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)) := by
      ext s; rw [nlsPStar_apply]; ring
    rw [hfn]
    exact (hasDerivAt_exp_neg t).mul_const _
  rw [hd.deriv, nlsPStar_apply]
  ring

/-- Exact temporal derivative `∂_t q*(x, t) = -q*(x, t)`. -/
theorem deriv_nlsQStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ nlsQStar x s) t = -nlsQStar x t := by
  have hd : HasDerivAt (fun s ↦ nlsQStar x s)
      ((-Real.exp (-t)) * (Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1))) t := by
    have hfn : (fun s ↦ nlsQStar x s) =
        fun s ↦ Real.exp (-s) * (Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)) := by
      ext s; rw [nlsQStar_apply]; ring
    rw [hfn]
    exact (hasDerivAt_exp_neg t).mul_const _
  rw [hd.deriv, nlsQStar_apply]
  ring

/-- Exact temporal derivative `∂_t ψ*(x, t) = -ψ*(x, t)`. -/
theorem deriv_nlsPsiStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ nlsPsiStar x s) t = -nlsPsiStar x t := by
  have hp : HasDerivAt (fun s ↦ nlsPStar x s) (-nlsPStar x t) t := by
    rw [← deriv_nlsPStar x t]
    exact ((contDiff_nlsPStar_time x).differentiable (by simp) t).hasDerivAt
  have hq : HasDerivAt (fun s ↦ nlsQStar x s) (-nlsQStar x t) t := by
    rw [← deriv_nlsQStar x t]
    exact ((contDiff_nlsQStar_time x).differentiable (by simp) t).hasDerivAt
  have hpair : HasDerivAt (fun s ↦ Complex.equivRealProdCLM.symm (nlsPStar x s, nlsQStar x s))
      (Complex.equivRealProdCLM.symm (-nlsPStar x t, -nlsQStar x t)) t :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hp.prodMk hq)
  have hfn : (fun s ↦ Complex.equivRealProdCLM.symm (nlsPStar x s, nlsQStar x s)) =
      fun s ↦ nlsPsiStar x s := by
    ext s
    exact complex_equivRealProdCLM_symm_mk (nlsPStar x s) (nlsQStar x s)
  rw [hfn] at hpair
  rw [hpair.deriv, complex_equivRealProdCLM_symm_mk]
  apply Complex.ext
  · simp [nlsPsiStar_re]
  · simp [nlsPsiStar_im]

private lemma hasFDerivAt_coord_proj2 (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j)
      (proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
  (proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_trig_prod2 (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) (c : ℝ)
    (g0 g1 : ℝ → ℝ) (dg0 dg1 : ℝ)
    (h0 : HasDerivAt g0 dg0 (Real.pi * x 0)) (h1 : HasDerivAt g1 dg1 (Real.pi * x 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * g0 (Real.pi * y 0) * g1 (Real.pi * y 1)) x
      (basisFun (Fin 2) ℝ j) =
      match j with
        | 0 => c * Real.pi * dg0 * g1 (Real.pi * x 1)
        | 1 => c * Real.pi * g0 (Real.pi * x 0) * dg1 := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * y 0)
      (Real.pi • (proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_coord_proj2 x 0).const_mul Real.pi
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * y 1)
      (Real.pi • (proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_coord_proj2 x 1).const_mul Real.pi
  have hd0 := h0.comp_hasFDerivAt x hp0
  have hd1 := h1.comp_hasFDerivAt x hp1
  have h01 := (hd0.const_mul c).mul hd1
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * g0 (Real.pi * y 0) * g1 (Real.pi * y 1)) =
      (fun y ↦ c * (g0 ∘ fun y ↦ Real.pi * y 0) y) * (g1 ∘ fun y ↦ Real.pi * y 1) := rfl
  rw [hfn, h01.fderiv]
  have hbj : basisFun (Fin 2) ℝ j = single j 1 := by simp
  rw [hbj]
  fin_cases j <;>
    · simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, Function.comp_apply]
      norm_num
      ring

private lemma fderiv_nlsPStar_basis (t : ℝ) (j : Fin 2) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z ↦ nlsPStar z t) y (basisFun (Fin 2) ℝ j)) =
      fun y ↦ match j with
        | 0 => Real.exp (-t) * Real.pi * Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)
        | 1 => Real.exp (-t) * Real.pi * Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1) := by
  ext y
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ nlsPStar z t) =
      fun z ↦ Real.exp (-t) * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) := rfl
  rw [hfn]
  exact hasFDerivAt_trig_prod2 y j (Real.exp (-t)) Real.sin Real.sin
    (Real.cos (Real.pi * y 0)) (Real.cos (Real.pi * y 1))
    (Real.hasDerivAt_sin _) (Real.hasDerivAt_sin _)

private lemma fderiv_nlsQStar_basis (t : ℝ) (j : Fin 2) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z ↦ nlsQStar z t) y (basisFun (Fin 2) ℝ j)) =
      fun y ↦ match j with
        | 0 => (-Real.exp (-t) * Real.pi) * Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1)
        | 1 => Real.exp (-t) * Real.pi * Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1) := by
  ext y
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ nlsQStar z t) =
      fun z ↦ Real.exp (-t) * Real.cos (Real.pi * z 0) * Real.sin (Real.pi * z 1) := rfl
  rw [hfn, hasFDerivAt_trig_prod2 y j (Real.exp (-t)) Real.cos Real.sin
    (-Real.sin (Real.pi * y 0)) (Real.cos (Real.pi * y 1))
    (Real.hasDerivAt_cos _) (Real.hasDerivAt_sin _)]
  fin_cases j
  · dsimp; ring
  · dsimp

/-- Exact spatial Laplacian `Δ p*(x, t) = -2 π² p*(x, t)`. -/
theorem laplacian_nlsPStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun y ↦ nlsPStar y t) x = -(2 * Real.pi ^ 2) * nlsPStar x t := by
  have hp_cd : ContDiff ℝ 2 (fun y ↦ nlsPStar y t) :=
    (contDiff_nlsPStar_space t).of_le (by simp)
  have hp_d : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ nlsPStar y t)) x :=
    (hp_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  let b := basisFun (Fin 2) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hp_d, Fin.sum_univ_two]
  have h0 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nlsPStar z t) y (b 0)) x (b 0) =
      -(Real.pi ^ 2) * nlsPStar x t := by
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ nlsPStar z t) y (b 0)) =
        fun y ↦ Real.exp (-t) * Real.pi * Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)
        from fderiv_nlsPStar_basis t 0]
    rw [hasFDerivAt_trig_prod2 x 0 (Real.exp (-t) * Real.pi) Real.cos Real.sin
      (-Real.sin (Real.pi * x 0)) (Real.cos (Real.pi * x 1))
      (Real.hasDerivAt_cos _) (Real.hasDerivAt_sin _)]
    rw [nlsPStar_apply]
    ring
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nlsPStar z t) y (b 1)) x (b 1) =
      -(Real.pi ^ 2) * nlsPStar x t := by
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ nlsPStar z t) y (b 1)) =
        fun y ↦ Real.exp (-t) * Real.pi * Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)
        from fderiv_nlsPStar_basis t 1]
    rw [hasFDerivAt_trig_prod2 x 1 (Real.exp (-t) * Real.pi) Real.sin Real.cos
      (Real.cos (Real.pi * x 0)) (-Real.sin (Real.pi * x 1))
      (Real.hasDerivAt_sin _) (Real.hasDerivAt_cos _)]
    rw [nlsPStar_apply]
    ring
  rw [h0, h1]
  ring

/-- Exact spatial Laplacian `Δ q*(x, t) = -2 π² q*(x, t)`. -/
theorem laplacian_nlsQStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun y ↦ nlsQStar y t) x = -(2 * Real.pi ^ 2) * nlsQStar x t := by
  have hq_cd : ContDiff ℝ 2 (fun y ↦ nlsQStar y t) :=
    (contDiff_nlsQStar_space t).of_le (by simp)
  have hq_d : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ nlsQStar y t)) x :=
    (hq_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  let b := basisFun (Fin 2) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hq_d, Fin.sum_univ_two]
  have h0 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nlsQStar z t) y (b 0)) x (b 0) =
      -(Real.pi ^ 2) * nlsQStar x t := by
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ nlsQStar z t) y (b 0)) =
        fun y ↦ (-Real.exp (-t) * Real.pi) * Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1)
        from fderiv_nlsQStar_basis t 0]
    rw [hasFDerivAt_trig_prod2 x 0 (-Real.exp (-t) * Real.pi) Real.sin Real.sin
      (Real.cos (Real.pi * x 0)) (Real.cos (Real.pi * x 1))
      (Real.hasDerivAt_sin _) (Real.hasDerivAt_sin _)]
    rw [nlsQStar_apply]
    ring
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nlsQStar z t) y (b 1)) x (b 1) =
      -(Real.pi ^ 2) * nlsQStar x t := by
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ nlsQStar z t) y (b 1)) =
        fun y ↦ Real.exp (-t) * Real.pi * Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1)
        from fderiv_nlsQStar_basis t 1]
    rw [hasFDerivAt_trig_prod2 x 1 (Real.exp (-t) * Real.pi) Real.cos Real.cos
      (-Real.sin (Real.pi * x 0)) (-Real.sin (Real.pi * x 1))
      (Real.hasDerivAt_cos _) (Real.hasDerivAt_cos _)]
    rw [nlsQStar_apply]
    ring
  rw [h0, h1]
  ring

private lemma laplacian_complex_eq_mk {p q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) :
    Δ (fun y ↦ (⟨p y, q y⟩ : ℂ)) x = ⟨Δ p x, Δ q x⟩ := by
  have hfn : (fun y ↦ (⟨p y, q y⟩ : ℂ)) =
      fun y ↦ Complex.equivRealProdCLM.symm (p y, q y) := by
    ext y
    exact (complex_equivRealProdCLM_symm_mk (p y) (q y)).symm
  have hcd : ContDiffAt ℝ 2 (fun y ↦ (⟨p y, q y⟩ : ℂ)) x := by
    rw [hfn]
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hp.prodMk hq)
  have hre := hcd.laplacian_CLM_comp_left (l := Complex.reCLM)
  have him := hcd.laplacian_CLM_comp_left (l := Complex.imCLM)
  have hcomp_re : (⇑Complex.reCLM ∘ fun y ↦ (⟨p y, q y⟩ : ℂ)) = p := rfl
  have hcomp_im : (⇑Complex.imCLM ∘ fun y ↦ (⟨p y, q y⟩ : ℂ)) = q := rfl
  rw [hcomp_re] at hre
  rw [hcomp_im] at him
  apply Complex.ext
  · exact hre.symm
  · exact him.symm

/-- Exact spatial Laplacian `Δ ψ*(x, t) = -2 π² ψ*(x, t)`. -/
theorem laplacian_nlsPsiStar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun y ↦ nlsPsiStar y t) x = (-(2 * Real.pi ^ 2) : ℂ) * nlsPsiStar x t := by
  have hp : ContDiffAt ℝ 2 (fun y ↦ nlsPStar y t) x :=
    ((contDiff_nlsPStar_space t).of_le (by simp)).contDiffAt
  have hq : ContDiffAt ℝ 2 (fun y ↦ nlsQStar y t) x :=
    ((contDiff_nlsQStar_space t).of_le (by simp)).contDiffAt
  change Δ (fun y ↦ (⟨nlsPStar y t, nlsQStar y t⟩ : ℂ)) x = _
  rw [laplacian_complex_eq_mk hp hq, laplacian_nlsPStar, laplacian_nlsQStar]
  have hpi_re : ((Real.pi : ℂ) ^ 2).re = Real.pi ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hpi_im : ((Real.pi : ℂ) ^ 2).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  apply Complex.ext
  · simp [hpi_re, hpi_im, nlsPsiStar_re, nlsPsiStar_im]
  · simp [hpi_re, hpi_im, nlsPsiStar_re, nlsPsiStar_im]

/-- Manufactured real forcing component
`s_p = q* - 2π² p* + κ_N ((p*)² + (q*)²) p*`. -/
noncomputable def nlsSourceP (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  nlsQStar x t - 2 * Real.pi ^ 2 * nlsPStar x t +
    nlsKappa * (nlsPStar x t ^ 2 + nlsQStar x t ^ 2) * nlsPStar x t

/-- Definitional expansion of `nlsSourceP`. -/
lemma nlsSourceP_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsSourceP x t = nlsQStar x t - 2 * Real.pi ^ 2 * nlsPStar x t +
      nlsKappa * (nlsPStar x t ^ 2 + nlsQStar x t ^ 2) * nlsPStar x t := rfl

/-- Evaluation lemma for `nlsSourceP`. -/
@[simp, grind =]
lemma nlsSourceP_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsSourceP x t = nlsQStar x t - 2 * Real.pi ^ 2 * nlsPStar x t +
      nlsKappa * (nlsPStar x t ^ 2 + nlsQStar x t ^ 2) * nlsPStar x t := rfl

/-- Manufactured imaginary forcing component
`s_q = -p* - 2π² q* + κ_N ((p*)² + (q*)²) q*`. -/
noncomputable def nlsSourceQ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  -nlsPStar x t - 2 * Real.pi ^ 2 * nlsQStar x t +
    nlsKappa * (nlsPStar x t ^ 2 + nlsQStar x t ^ 2) * nlsQStar x t

/-- Definitional expansion of `nlsSourceQ`. -/
lemma nlsSourceQ_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsSourceQ x t = -nlsPStar x t - 2 * Real.pi ^ 2 * nlsQStar x t +
      nlsKappa * (nlsPStar x t ^ 2 + nlsQStar x t ^ 2) * nlsQStar x t := rfl

/-- Evaluation lemma for `nlsSourceQ`. -/
@[simp, grind =]
lemma nlsSourceQ_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsSourceQ x t = -nlsPStar x t - 2 * Real.pi ^ 2 * nlsQStar x t +
      nlsKappa * (nlsPStar x t ^ 2 + nlsQStar x t ^ 2) * nlsQStar x t := rfl

/-- Complex manufactured forcing term `s = s_p + i s_q`. -/
noncomputable def nlsSource (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℂ :=
  ⟨nlsSourceP x t, nlsSourceQ x t⟩

/-- Definitional expansion of `nlsSource`. -/
lemma nlsSource_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nlsSource x t = ⟨nlsSourceP x t, nlsSourceQ x t⟩ := rfl

@[simp, grind =]
lemma nlsSource_re (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (nlsSource x t).re = nlsSourceP x t := rfl

@[simp, grind =]
lemma nlsSource_im (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (nlsSource x t).im = nlsSourceQ x t := rfl

/-- Pointwise complex forced nonlinear Schrödinger PDE predicate
`i ∂_t ψ + Δ ψ + κ |ψ|^2 ψ = s` on `Ω × (0, T]`. -/
def IsForcedComplexNLS (κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
    Complex.I * deriv (fun τ ↦ ψ x τ) t + Δ (fun y ↦ ψ y t) x +
      ((κ * ‖ψ x t‖ ^ 2 : ℝ) : ℂ) * ψ x t = s x t

lemma isForcedComplexNLS_def (κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ) :
    IsForcedComplexNLS κ Ω T s ψ ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
        Complex.I * deriv (fun τ ↦ ψ x τ) t + Δ (fun y ↦ ψ y t) x +
          ((κ * ‖ψ x t‖ ^ 2 : ℝ) : ℂ) * ψ x t = s x t := Iff.rfl

/-- Coupled two-component real PDE system for `ψ = p + i q` and `s = s_p + i s_q`:
`-∂_t q + Δ p + κ (p^2 + q^2) p = s_p` and `∂_t p + Δ q + κ (p^2 + q^2) q = s_q` on `Ω × (0, T]`.
-/
def IsForcedRealNLSSystem (κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
    -deriv (fun τ ↦ q x τ) t + Δ (fun y ↦ p y t) x +
        κ * (p x t ^ 2 + q x t ^ 2) * p x t = s_p x t ∧
      deriv (fun τ ↦ p x τ) t + Δ (fun y ↦ q y t) x +
        κ * (p x t ^ 2 + q x t ^ 2) * q x t = s_q x t

lemma isForcedRealNLSSystem_def (κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsForcedRealNLSSystem κ Ω T s_p s_q p q ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
        -deriv (fun τ ↦ q x τ) t + Δ (fun y ↦ p y t) x +
            κ * (p x t ^ 2 + q x t ^ 2) * p x t = s_p x t ∧
          deriv (fun τ ↦ p x τ) t + Δ (fun y ↦ q y t) x +
            κ * (p x t ^ 2 + q x t ^ 2) * q x t = s_q x t := Iff.rfl

/-- Exact equivalence between the complex forced cubic NLS equation `IsForcedComplexNLS` and the
real coupled system `IsForcedRealNLSSystem` for `C^1_t ∩ C^2_x` fields
`ψ(x, t) = ⟨p(x, t), q(x, t)⟩` and `s(x, t) = ⟨s_p(x, t), s_q(x, t)⟩`. -/
theorem isForcedComplexNLS_iff_realSystem (κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hp_t : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (fun τ ↦ p x τ) t)
    (hq_t : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (fun τ ↦ q x τ) t)
    (hp_x : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ p y t) x)
    (hq_x : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ q y t) x) :
    IsForcedComplexNLS κ Ω T (fun x t ↦ ⟨s_p x t, s_q x t⟩) (fun x t ↦ ⟨p x t, q x t⟩) ↔
      IsForcedRealNLSSystem κ Ω T s_p s_q p q := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hpair : HasDerivAt (fun τ ↦ Complex.equivRealProdCLM.symm (p x τ, q x τ))
      (Complex.equivRealProdCLM.symm (deriv (fun τ ↦ p x τ) t, deriv (fun τ ↦ q x τ) t)) t :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
      ((hp_t x hx t ht).hasDerivAt.prodMk (hq_t x hx t ht).hasDerivAt)
  have hfn : (fun τ ↦ Complex.equivRealProdCLM.symm (p x τ, q x τ)) =
      fun τ ↦ (⟨p x τ, q x τ⟩ : ℂ) := by
    ext τ
    exact complex_equivRealProdCLM_symm_mk (p x τ) (q x τ)
  rw [hfn] at hpair
  have hdt : deriv (fun τ ↦ (⟨p x τ, q x τ⟩ : ℂ)) t =
      ⟨deriv (fun τ ↦ p x τ) t, deriv (fun τ ↦ q x τ) t⟩ := by
    rw [hpair.deriv, complex_equivRealProdCLM_symm_mk]
  have hΔ : Δ (fun y ↦ (⟨p y t, q y t⟩ : ℂ)) x =
      ⟨Δ (fun y ↦ p y t) x, Δ (fun y ↦ q y t) x⟩ :=
    laplacian_complex_eq_mk (hp_x x hx t ht) (hq_x x hx t ht)
  have hnsq : ‖(⟨p x t, q x t⟩ : ℂ)‖ ^ 2 = p x t ^ 2 + q x t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hdt, hΔ, hnsq, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp_eq, hq_eq⟩
    exact ⟨by linarith, by linarith⟩

/-- The manufactured pair `(nlsPStar, nlsQStar)` solves the forced real NLS system
`IsForcedRealNLSSystem` on all of `ℝ^2 × (0, ∞)` (and hence on `nlsDomain × (0, 1]`). -/
theorem isForcedRealNLSSystem_ref :
    IsForcedRealNLSSystem nlsKappa nlsDomain nlsTimeHorizon
      nlsSourceP nlsSourceQ nlsPStar nlsQStar := by
  intro x _ t _
  rw [deriv_nlsPStar, deriv_nlsQStar, laplacian_nlsPStar, laplacian_nlsQStar,
    nlsSourceP_apply, nlsSourceQ_apply]
  constructor <;> ring

/-- The manufactured complex wave `nlsPsiStar` solves the forced complex cubic NLS equation
`IsForcedComplexNLS` on `nlsDomain × (0, 1]`. -/
theorem isForcedComplexNLS_ref :
    IsForcedComplexNLS nlsKappa nlsDomain nlsTimeHorizon nlsSource nlsPsiStar := by
  have hiff := isForcedComplexNLS_iff_realSystem nlsKappa nlsDomain nlsTimeHorizon
    nlsSourceP nlsSourceQ nlsPStar nlsQStar
    (fun x _ t _ ↦ (contDiff_nlsPStar_time x).differentiable (by simp) t)
    (fun x _ t _ ↦ (contDiff_nlsQStar_time x).differentiable (by simp) t)
    (fun x _ t _ ↦ (contDiff_nlsPStar_space t).contDiffAt.of_le (by simp))
    (fun x _ t _ ↦ (contDiff_nlsQStar_space t).contDiffAt.of_le (by simp))
  exact hiff.mpr isForcedRealNLSSystem_ref

/-- Initial condition agreement `ψ*(x, 0) = e^0 (sin(π x₀) sin(π x₁) + i cos(π x₀) sin(π x₁))`.
-/
theorem nlsRef_initial_data (x : EuclideanSpace ℝ (Fin 2)) :
    nlsPsiStar x 0 =
      ⟨Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1),
       Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)⟩ := by
  apply Complex.ext <;> simp [nlsPStar_apply, nlsQStar_apply]

/-- Exact characterization of the boundary `frontier nlsDomain` of `(0, 1)^2`. -/
theorem mem_frontier_nlsDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier nlsDomain ↔
      x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 ∧
        (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ y i ∧ y i ≤ 1} := by
    rw [show {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ y i ∧ y i ≤ 1} =
        ⋂ i : Fin 2, {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y i ∧ y i ≤ 1} by ext y; simp]
    refine isClosed_iInter fun i ↦ ?_
    have hp := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
    exact (isClosed_le continuous_const hp).inter (isClosed_le hp continuous_const)
  rw [frontier, Set.mem_sdiff, isOpen_nlsDomain.interior_eq]
  constructor
  · rintro ⟨hx_cl, hx_nmem⟩
    have hx_box : ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 :=
      (hclosed.closure_subset_iff.mpr fun y hy i ↦ ⟨(hy i).1.le, (hy i).2.le⟩) hx_cl
    refine ⟨hx_box 0, hx_box 1, ?_⟩
    by_contra hnone
    push Not at hnone
    apply hx_nmem
    intro i
    fin_cases i
    · exact ⟨lt_of_le_of_ne (hx_box 0).1 hnone.1.symm, lt_of_le_of_ne (hx_box 0).2 hnone.2.1⟩
    · exact ⟨lt_of_le_of_ne (hx_box 1).1 hnone.2.2.1.symm, lt_of_le_of_ne (hx_box 1).2 hnone.2.2.2⟩
  · rintro ⟨hx0, hx1, hface⟩
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
    · let δ : ℝ := min (ε / 4) (1 / 4)
      have hδ : 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ε / 4 :=
        ⟨lt_min (by positivity) (by positivity), min_le_right _ _, min_le_left _ _⟩
      let y : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (fun i ↦ (1 - δ) * x i + δ * (1 / 2 : ℝ))
      have hxi : ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := fun i ↦ by fin_cases i <;> [exact hx0; exact hx1]
      refine ⟨y, fun i ↦ ?_, ?_⟩
      · change 0 < (1 - δ) * x i + δ * (1 / 2 : ℝ) ∧ (1 - δ) * x i + δ * (1 / 2 : ℝ) < 1
        exact ⟨by nlinarith [(hxi i).1], by nlinarith [(hxi i).2]⟩
      · rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin 2, dist (x i) (y i) ^ 2 ≤ (ε / 2) ^ 2 := by
          have hterm : ∀ i : Fin 2, dist (x i) (y i) ^ 2 ≤ (ε / 4) ^ 2 := fun i ↦ by
            have hdiff : x i - y i = δ * (x i - 1 / 2) := by
              change x i - ((1 - δ) * x i + δ * (1 / 2 : ℝ)) = δ * (x i - 1 / 2); ring
            rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hδ.1]
            have hmul : δ * |x i - 1 / 2| ≤ ε / 4 := by
              have hhalf : |x i - 1 / 2| ≤ 1 :=
                abs_sub_le_iff.mpr ⟨by linarith [(hxi i).2], by linarith [(hxi i).1]⟩
              exact (mul_le_of_le_one_right hδ.1.le hhalf).trans hδ.2.2
            exact pow_le_pow_left₀ (by positivity) hmul 2
          calc ∑ i : Fin 2, dist (x i) (y i) ^ 2
              ≤ ∑ _i : Fin 2, (ε / 4) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = 2 * (ε / 4) ^ 2 := by simp
            _ ≤ (ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
        exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩).trans_lt (by linarith)
    · rcases hface with h | h | h | h
      · exact (hmem 0).1.ne' h
      · exact (hmem 0).2.ne h
      · exact (hmem 1).1.ne' h
      · exact (hmem 1).2.ne h

/-- Explicit boundary traces of `nlsPsiStar` on `frontier nlsDomain`: every boundary point lies
on one of the four edges of `(0, 1)^2`, the real component `nlsPStar` vanishes identically on
`frontier nlsDomain`, `nlsPsiStar` vanishes on the bottom/top edges `y ∈ {0, 1}`, and
`nlsPsiStar` reduces to `±i exp(-t) sin(π y)` on the left/right edges `x ∈ {0, 1}`. -/
theorem nlsRef_boundary_data (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ frontier nlsDomain)
    (t : ℝ) :
    (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) ∧
    nlsPStar x t = 0 ∧
    ((x 1 = 0 ∨ x 1 = 1) → nlsPsiStar x t = 0) ∧
    (x 0 = 0 → nlsPsiStar x t = ⟨0, Real.exp (-t) * Real.sin (Real.pi * x 1)⟩) ∧
    (x 0 = 1 → nlsPsiStar x t = ⟨0, -(Real.exp (-t) * Real.sin (Real.pi * x 1))⟩) := by
  have hface := (mem_frontier_nlsDomain_iff.mp hx).2.2
  have hp : nlsPStar x t = 0 := by
    rw [nlsPStar_apply]
    rcases hface with h | h | h | h <;> simp [h]
  refine ⟨hface, hp, ?_, ?_, ?_⟩
  · intro hy
    apply Complex.ext
    · rw [nlsPsiStar_re, hp, Complex.zero_re]
    · rw [nlsPsiStar_im, Complex.zero_im, nlsQStar_apply]
      rcases hy with hy0 | hy1
      · simp [hy0]
      · simp [hy1]
  · intro hx0
    apply Complex.ext
    · rw [nlsPsiStar_re, hp]
    · simp [nlsPsiStar_im, nlsQStar_apply, hx0]
  · intro hx1
    apply Complex.ext
    · rw [nlsPsiStar_re, hp]
    · simp [nlsPsiStar_im, nlsQStar_apply, hx1]

end DerivativesAndPDE

/-! ### 4. Coupled Real PINN Residual Vector and Cellwise Indicator -/
section ResidualsAndIndicator

/-- Pack scalar real/imaginary fields `(p, q)` into the 2-component state `u = (p, q)`. -/
def nlsPackState
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p xt, q xt]

/-- Definitional expansion of `nlsPackState`. -/
lemma nlsPackState_def
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsPackState p q xt = WithLp.toLp 2 ![p xt, q xt] := rfl

/-- Extract the real component `p` from a 2-component state `u = (p, q)`. -/
def nlsExtractP
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  u xt 0

/-- Definitional expansion of `nlsExtractP`. -/
lemma nlsExtractP_def
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsExtractP u xt = u xt 0 := rfl

/-- Extract the imaginary component `q` from a 2-component state `u = (p, q)`. -/
def nlsExtractQ
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  u xt 1

/-- Definitional expansion of `nlsExtractQ`. -/
lemma nlsExtractQ_def
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsExtractQ u xt = u xt 1 := rfl

@[simp, grind =]
lemma nlsExtractP_nlsPackState (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    nlsExtractP (nlsPackState p q) = p := rfl

@[simp, grind =]
lemma nlsExtractQ_nlsPackState (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    nlsExtractQ (nlsPackState p q) = q := rfl

/-- 2-component forced NLS differential operator `N_N[u]` acting on `u = (p, q)`:
`(-∂_t q + Δ p + κ (p^2 + q^2) p, ∂_t p + Δ q + κ (p^2 + q^2) q)`. -/
noncomputable def nlsDifferentialOp (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let p := nlsExtractP u
  let q := nlsExtractQ u
  WithLp.toLp 2 ![
    -deriv (fun s ↦ q (xt.1, s)) xt.2 + Δ (fun y ↦ p (y, xt.2)) xt.1 +
      κ * (p xt ^ 2 + q xt ^ 2) * p xt,
    deriv (fun s ↦ p (xt.1, s)) xt.2 + Δ (fun y ↦ q (y, xt.2)) xt.1 +
      κ * (p xt ^ 2 + q xt ^ 2) * q xt]

/-- Definitional expansion of `nlsDifferentialOp`. -/
lemma nlsDifferentialOp_def (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsDifferentialOp κ u xt =
      let p := nlsExtractP u
      let q := nlsExtractQ u
      WithLp.toLp 2 ![
        -deriv (fun s ↦ q (xt.1, s)) xt.2 + Δ (fun y ↦ p (y, xt.2)) xt.1 +
          κ * (p xt ^ 2 + q xt ^ 2) * p xt,
        deriv (fun s ↦ p (xt.1, s)) xt.2 + Δ (fun y ↦ q (y, xt.2)) xt.1 +
          κ * (p xt ^ 2 + q xt ^ 2) * q xt] := rfl

/-- 2-component combined forcing `(s_p, s_q)` on space-time. -/
def nlsCombinedForcing (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s_p xt, s_q xt]

/-- Definitional expansion of `nlsCombinedForcing`. -/
lemma nlsCombinedForcing_def (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsCombinedForcing s_p s_q xt = WithLp.toLp 2 ![s_p xt, s_q xt] := rfl

/-- Pointwise 2D nonlinear Schrödinger PINN residual vector
`r^N = (-∂_t q + Δ p + κ (p^2 + q^2) p - s_p, ∂_t p + Δ q + κ (p^2 + q^2) q - s_q)`. -/
noncomputable def nlsResidual (κ : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    -deriv (fun s ↦ q (xt.1, s)) xt.2 + Δ (fun y ↦ p (y, xt.2)) xt.1 +
      κ * (p xt ^ 2 + q xt ^ 2) * p xt - s_p xt,
    deriv (fun s ↦ p (xt.1, s)) xt.2 + Δ (fun y ↦ q (y, xt.2)) xt.1 +
      κ * (p xt ^ 2 + q xt ^ 2) * q xt - s_q xt]

/-- Definitional expansion of `nlsResidual`. -/
lemma nlsResidual_def (κ : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsResidual κ s_p s_q p q xt = WithLp.toLp 2 ![
      -deriv (fun s ↦ q (xt.1, s)) xt.2 + Δ (fun y ↦ p (y, xt.2)) xt.1 +
        κ * (p xt ^ 2 + q xt ^ 2) * p xt - s_p xt,
      deriv (fun s ↦ p (xt.1, s)) xt.2 + Δ (fun y ↦ q (y, xt.2)) xt.1 +
        κ * (p xt ^ 2 + q xt ^ 2) * q xt - s_q xt] := rfl

/-- First component of `nlsResidual`. -/
@[simp, grind =]
lemma nlsResidual_apply_zero (κ : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsResidual κ s_p s_q p q xt 0 =
      -deriv (fun s ↦ q (xt.1, s)) xt.2 + Δ (fun y ↦ p (y, xt.2)) xt.1 +
        κ * (p xt ^ 2 + q xt ^ 2) * p xt - s_p xt := rfl

/-- Second component of `nlsResidual`. -/
@[simp, grind =]
lemma nlsResidual_apply_one (κ : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsResidual κ s_p s_q p q xt 1 =
      deriv (fun s ↦ p (xt.1, s)) xt.2 + Δ (fun y ↦ q (y, xt.2)) xt.1 +
        κ * (p xt ^ 2 + q xt ^ 2) * q xt - s_q xt := rfl

/-- `nlsResidual` coincides with `Framework.pointwiseResidual` for `nlsDifferentialOp` and
`nlsCombinedForcing`. -/
theorem nlsResidual_eq_pointwiseResidual (κ : ℝ)
    (s_p s_q p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsResidual κ s_p s_q p q xt =
      pointwiseResidual (nlsDifferentialOp κ) (nlsCombinedForcing s_p s_q)
        (nlsPackState p q) xt := by
  rw [pointwiseResidual_apply, nlsResidual_def, nlsDifferentialOp_def, nlsCombinedForcing_def,
    nlsExtractP_nlsPackState, nlsExtractQ_nlsPackState]
  ext i
  fin_cases i <;> rfl

/-- Cellwise squared 2D NLS refinement indicator
`(η_K^N)^2 = |K| ∑_m ω_m ‖r^N(pts m)‖₂^2`. -/
noncomputable def nlsIndicatorSq {ι : Type*} [Fintype ι] (κ : ℝ)
    (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) (ω : ι → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : ℝ :=
  K.volume * ∑ m : ι, ω m * ‖nlsResidual κ s_p s_q p q (pts m)‖ ^ 2

/-- Definitional expansion of `nlsIndicatorSq`. -/
lemma nlsIndicatorSq_def {ι : Type*} [Fintype ι] (κ : ℝ)
    (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) (ω : ι → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    nlsIndicatorSq κ s_p s_q K pts ω p q =
      K.volume * ∑ m : ι, ω m * ‖nlsResidual κ s_p s_q p q (pts m)‖ ^ 2 := rfl

/-- Cellwise 2D NLS refinement indicator `η_K^N = √((η_K^N)^2)`. -/
noncomputable def nlsIndicator {ι : Type*} [Fintype ι] (κ : ℝ)
    (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) (ω : ι → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : ℝ :=
  Real.sqrt (nlsIndicatorSq κ s_p s_q K pts ω p q)

/-- Definitional expansion of `nlsIndicator`. -/
lemma nlsIndicator_def {ι : Type*} [Fintype ι] (κ : ℝ)
    (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) (ω : ι → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    nlsIndicator κ s_p s_q K pts ω p q =
      Real.sqrt (nlsIndicatorSq κ s_p s_q K pts ω p q) := rfl

/-- Direct bridge equating `nlsIndicatorSq` with `Framework.cellIndicatorSq` (`d = 2`, `q = 2`).
-/
theorem nlsIndicatorSq_eq_cellIndicatorSq {ι : Type*} [Fintype ι] (κ : ℝ)
    (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) (ω : ι → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    nlsIndicatorSq κ s_p s_q K pts ω p q =
      cellIndicatorSq K.toOpens pts ω
        (pointwiseResidual (nlsDifferentialOp κ) (nlsCombinedForcing s_p s_q)
          (nlsPackState p q)) := by
  rw [nlsIndicatorSq_def, cellIndicatorSq_def, K.volume_eq_measureReal]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nlsResidual_eq_pointwiseResidual]

/-- Direct bridge equating `nlsIndicator` with `Framework.cellIndicator`. -/
theorem nlsIndicator_eq_cellIndicator {ι : Type*} [Fintype ι] (κ : ℝ)
    (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) (ω : ι → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    nlsIndicator κ s_p s_q K pts ω p q =
      cellIndicator K.toOpens pts ω
        (pointwiseResidual (nlsDifferentialOp κ) (nlsCombinedForcing s_p s_q)
          (nlsPackState p q)) := by
  rw [nlsIndicator_def, cellIndicator_def, nlsIndicatorSq_eq_cellIndicatorSq]

/-- Nonnegativity of `nlsIndicatorSq` under nonnegative quadrature weights. -/
theorem nlsIndicatorSq_nonneg {ι : Type*} [Fintype ι] (κ : ℝ)
    (s_p s_q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) {ω : ι → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    0 ≤ nlsIndicatorSq κ s_p s_q K pts ω p q := by
  rw [nlsIndicatorSq_eq_cellIndicatorSq]
  exact cellIndicatorSq_nonneg K.toOpens pts hω _

/-- Exact pointwise vanishing of `nlsResidual` on the manufactured reference `(p*, q*)`. -/
theorem nlsResidual_ref_eq_zero (xt : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nlsResidual nlsKappa (fun z ↦ nlsSourceP z.1 z.2) (fun z ↦ nlsSourceQ z.1 z.2)
      (fun z ↦ nlsPStar z.1 z.2) (fun z ↦ nlsQStar z.1 z.2) xt = 0 := by
  rw [nlsResidual_def]
  have hp_dt : deriv (fun s ↦ nlsPStar xt.1 s) xt.2 = -nlsPStar xt.1 xt.2 :=
    deriv_nlsPStar xt.1 xt.2
  have hq_dt : deriv (fun s ↦ nlsQStar xt.1 s) xt.2 = -nlsQStar xt.1 xt.2 :=
    deriv_nlsQStar xt.1 xt.2
  have hp_lap : Δ (fun y ↦ nlsPStar y xt.2) xt.1 = -(2 * Real.pi ^ 2) * nlsPStar xt.1 xt.2 :=
    laplacian_nlsPStar xt.1 xt.2
  have hq_lap : Δ (fun y ↦ nlsQStar y xt.2) xt.1 = -(2 * Real.pi ^ 2) * nlsQStar xt.1 xt.2 :=
    laplacian_nlsQStar xt.1 xt.2
  ext i
  fin_cases i
  · change -deriv (fun s ↦ nlsQStar xt.1 s) xt.2 + Δ (fun y ↦ nlsPStar y xt.2) xt.1 +
        nlsKappa * (nlsPStar xt.1 xt.2 ^ 2 + nlsQStar xt.1 xt.2 ^ 2) * nlsPStar xt.1 xt.2 -
        nlsSourceP xt.1 xt.2 = 0
    rw [hq_dt, hp_lap, nlsSourceP_apply]
    ring
  · change deriv (fun s ↦ nlsPStar xt.1 s) xt.2 + Δ (fun y ↦ nlsQStar y xt.2) xt.1 +
        nlsKappa * (nlsPStar xt.1 xt.2 ^ 2 + nlsQStar xt.1 xt.2 ^ 2) * nlsQStar xt.1 xt.2 -
        nlsSourceQ xt.1 xt.2 = 0
    rw [hp_dt, hq_lap, nlsSourceQ_apply]
    ring

/-- Exact vanishing of the cellwise 2D NLS indicator for `(nlsPStar, nlsQStar)`. -/
theorem nlsIndicatorSq_ref_eq_zero {ι : Type*} [Fintype ι]
    (K : AxisBox 2) (pts : ι → EuclideanSpace ℝ (Fin 2) × ℝ) (ω : ι → ℝ) :
    nlsIndicatorSq nlsKappa (fun z ↦ nlsSourceP z.1 z.2) (fun z ↦ nlsSourceQ z.1 z.2)
      K pts ω (fun z ↦ nlsPStar z.1 z.2) (fun z ↦ nlsQStar z.1 z.2) = 0 := by
  rw [nlsIndicatorSq_def]
  have hz : ∀ m, ω m * ‖nlsResidual nlsKappa (fun z ↦ nlsSourceP z.1 z.2)
      (fun z ↦ nlsSourceQ z.1 z.2) (fun z ↦ nlsPStar z.1 z.2) (fun z ↦ nlsQStar z.1 z.2)
      (pts m)‖ ^ 2 = 0 := by
    intro m
    rw [nlsResidual_ref_eq_zero]
    simp
  rw [Finset.sum_eq_zero fun m _ ↦ hz m, mul_zero]

/-- The packed manufactured state `(p*, q*)` satisfies `Framework.IsGeneralPdeSolution` on
`nlsDomain × (0, nlsTimeHorizon]` for `nlsDifferentialOp nlsKappa`. -/
theorem isGeneralPdeSolution_nlsRef :
    let uRef := nlsPackState (fun z ↦ nlsPStar z.1 z.2) (fun z ↦ nlsQStar z.1 z.2)
    IsGeneralPdeSolution nlsDomain nlsTimeHorizon (nlsDifferentialOp nlsKappa) id
      (nlsCombinedForcing (fun z ↦ nlsSourceP z.1 z.2) (fun z ↦ nlsSourceQ z.1 z.2))
      uRef (fun x ↦ uRef (x, 0)) uRef := by
  intro uRef
  rw [isGeneralPdeSolution_iff]
  refine ⟨fun x _ t _ ↦ ?_, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hres := nlsResidual_ref_eq_zero (x, t)
  rw [nlsResidual_eq_pointwiseResidual, pointwiseResidual_apply, sub_eq_zero] at hres
  exact hres

end ResidualsAndIndicator

/-! ### 5. Positive Witnesses, Non-Collapse, and Benchmark Quadtree Grid Counts -/
section WitnessesAndBenchmarks

private lemma l2NormOn_pos_of_memLp_continuous_ne_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_cont : Continuous g)
    (hg_mem : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict Ω))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_mem : x₀ ∈ Ω) (hx₀_ne : g x₀ ≠ 0) :
    0 < l2NormOn Ω g := by
  refine lt_of_le_of_ne (l2NormOn_nonneg Ω g) (fun h0 ↦ ?_)
  have h0' := h0.symm
  rw [l2NormOn_def, ENNReal.toReal_eq_zero_iff] at h0'
  have he_zero : MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict Ω) = 0 :=
    h0'.resolve_right hg_mem.eLpNorm_lt_top.ne
  rw [MeasureTheory.eLpNorm_eq_zero_iff (by norm_num)] at he_zero
  have hU_open : IsOpen (Ω ∩ {x | g x ≠ 0}) :=
    hΩ_open.inter (isOpen_ne_fun hg_cont continuous_const)
  have hU_pos : 0 < MeasureTheory.volume (Ω ∩ {x | g x ≠ 0}) :=
    hU_open.measure_pos MeasureTheory.volume ⟨x₀, hx₀_mem, hx₀_ne⟩
  have hae : MeasureTheory.volume.restrict Ω {x | g x ≠ 0} = 0 := MeasureTheory.ae_iff.mp he_zero
  rw [MeasureTheory.Measure.restrict_apply' hΩ_open.measurableSet] at hae
  have hsub : Ω ∩ {x | g x ≠ 0} ⊆ {x | g x ≠ 0} ∩ Ω := (Set.inter_comm _ _).subset
  have hle := (MeasureTheory.measure_mono hsub).trans_eq hae
  exact absurd hle (not_le_of_gt hU_pos)

private lemma memLp_nlsPsiStar (t : ℝ) :
    MeasureTheory.MemLp (fun x ↦ nlsPsiStar x t) 2 (MeasureTheory.volume.restrict nlsDomain) := by
  have _ : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict nlsDomain) :=
    ⟨by simpa [MeasureTheory.Measure.restrict_apply_univ] using volume_nlsDomain_lt_top⟩
  refine MeasureTheory.MemLp.of_bound
    (contDiff_nlsPsiStar_space t).continuous.aestronglyMeasurable
    (Real.exp (-t)) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hsq : ‖nlsPsiStar x t‖ ^ 2 ≤ (Real.exp (-t)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [nlsPsiStar_re, nlsPsiStar_im, nlsPStar_apply, nlsQStar_apply]
    have htrig : Real.sin (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 0) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.pi * x 0)
    have hsin1 : Real.sin (Real.pi * x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (Real.pi * x 1)
    have hid : Real.exp (-t) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        (Real.exp (-t) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)) +
        Real.exp (-t) * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        (Real.exp (-t) * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)) =
        (Real.exp (-t)) ^ 2 * Real.sin (Real.pi * x 1) ^ 2 *
          (Real.sin (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 0) ^ 2) := by ring
    rw [hid, htrig, mul_one]
    nlinarith [sq_nonneg (Real.exp (-t))]
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_pos (-t)).le] at hle

/-- Joint positive-indicator and non-collapse witness on the `12 × 12` quadtree cell `(0, 1/12)^2`
at probe point `((1/24, 1/24), 0.5)`:
doubling the manufactured wave `(2 * p*, 2 * q*)` increases the cubic nonlinearity and breaks PDE
balance, producing strictly positive `nlsIndicatorSq`, positive pointwise `complexSqError`, and
exact unit continuous complex relative $L^2$ error `relL2Error = 1` on `nlsDomain`. -/
theorem nls_positive_indicator_and_noncollapse_witness :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let hab : ∀ i : Fin 2, a i < b i := fun _ ↦ zero_lt_one
    let K₀ : AxisBox 2 :=
      uniformGridCell a b hab nlsInitGridPerAxis (by decide) (fun _ ↦ ⟨0, by decide⟩)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 24 : ℝ))
    let pts : Fin 1 → EuclideanSpace ℝ (Fin 2) × ℝ := fun _ ↦ (x₀, nlsProxyTime)
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let p_dbl : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ 2 * nlsPStar z.1 z.2
    let q_dbl : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ 2 * nlsQStar z.1 z.2
    x₀ ∈ K₀.toOpens ∧ x₀ ∈ nlsDomain ∧
    0 < nlsIndicatorSq nlsKappa (fun z ↦ nlsSourceP z.1 z.2) (fun z ↦ nlsSourceQ z.1 z.2)
      K₀ pts ω p_dbl q_dbl ∧
    0 < complexSqError (p_dbl (x₀, nlsProxyTime)) (q_dbl (x₀, nlsProxyTime))
      (nlsPStar x₀ nlsProxyTime) (nlsQStar x₀ nlsProxyTime) ∧
    relL2Error nlsDomain
      (fun x ↦ (⟨p_dbl (x, nlsProxyTime), q_dbl (x, nlsProxyTime)⟩ : ℂ))
      (fun x ↦ nlsPsiStar x nlsProxyTime) = 1 := by
  intro a b hab K₀ x₀ pts ω p_dbl q_dbl
  have hx₀_K₀ : x₀ ∈ K₀.toOpens := by
    rw [AxisBox.mem_toOpens_iff]
    intro i
    change 0 + ((0 : ℕ) : ℝ) * ((1 - 0) / (nlsInitGridPerAxis : ℝ)) < (1 / 24 : ℝ) ∧
      (1 / 24 : ℝ) < 0 + (((0 : ℕ) : ℝ) + 1) * ((1 - 0) / (nlsInitGridPerAxis : ℝ))
    rw [nlsInitGridPerAxis_def]
    norm_num
  have hx₀_dom : x₀ ∈ nlsDomain := by
    intro i
    change 0 < (1 / 24 : ℝ) ∧ (1 / 24 : ℝ) < 1
    norm_num
  have hcoord : ∀ j : Fin 2, Real.pi * x₀.ofLp j = Real.pi / 24 := fun j ↦ by
    change Real.pi * (1 / 24 : ℝ) = Real.pi / 24; ring
  have hsin : 0 < Real.sin (Real.pi / 24) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi / 24) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hp_pos : 0 < nlsPStar x₀ nlsProxyTime := by
    rw [nlsPStar_apply, hcoord 0]
    exact mul_pos (mul_pos (Real.exp_pos _) hsin) hsin
  have hres_one : nlsResidual nlsKappa (fun z ↦ nlsSourceP z.1 z.2)
      (fun z ↦ nlsSourceQ z.1 z.2) p_dbl q_dbl (x₀, nlsProxyTime) 1 =
      -(nlsSourceQ x₀ nlsProxyTime) - 2 * nlsPStar x₀ nlsProxyTime -
        4 * Real.pi ^ 2 * nlsQStar x₀ nlsProxyTime +
        8 * nlsKappa * (nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2) *
          nlsQStar x₀ nlsProxyTime := by
    rw [nlsResidual_apply_one]
    have hp_fn : (fun s ↦ p_dbl (x₀, s)) = (2 : ℝ) • fun s ↦ nlsPStar x₀ s := rfl
    have hq_fn : (fun y ↦ q_dbl (y, nlsProxyTime)) =
        (2 : ℝ) • fun y ↦ nlsQStar y nlsProxyTime := rfl
    have hdt : deriv (fun s ↦ p_dbl (x₀, s)) nlsProxyTime = 2 * (-nlsPStar x₀ nlsProxyTime) := by
      have hdp : DifferentiableAt ℝ (fun s ↦ nlsPStar x₀ s) nlsProxyTime :=
        (contDiff_nlsPStar_time x₀).differentiable (by simp) _
      rw [hp_fn, Pi.smul_def]
      simp only [smul_eq_mul]
      rw [deriv_const_mul _ hdp, deriv_nlsPStar]
    have hlap : Δ (fun y ↦ q_dbl (y, nlsProxyTime)) x₀ =
        2 * (-(2 * Real.pi ^ 2) * nlsQStar x₀ nlsProxyTime) := by
      have hq2 : ContDiffAt ℝ 2 (fun y ↦ nlsQStar y nlsProxyTime) x₀ :=
        ((contDiff_nlsQStar_space nlsProxyTime).of_le (by simp)).contDiffAt
      rw [hq_fn, laplacian_smul (2 : ℝ) hq2, laplacian_nlsQStar]
      rfl
    rw [hdt, hlap]
    dsimp only [p_dbl, q_dbl]
    ring
  have hres_nz : nlsResidual nlsKappa (fun z ↦ nlsSourceP z.1 z.2)
      (fun z ↦ nlsSourceQ z.1 z.2) p_dbl q_dbl (x₀, nlsProxyTime) 1 ≠ 0 := by
    rw [hres_one, nlsSourceQ_apply, nlsKappa_def]
    have hq_pos : 0 < nlsQStar x₀ nlsProxyTime := by
      rw [nlsQStar_apply, hcoord 0]
      exact mul_pos (mul_pos (Real.exp_pos _) hcos) hsin
    have hpi2 : Real.pi ^ 2 > 9 := by nlinarith [Real.pi_gt_three]
    have hp_ub : nlsPStar x₀ nlsProxyTime < nlsQStar x₀ nlsProxyTime := by
      rw [nlsPStar_apply, nlsQStar_apply, hcoord 0]
      have hsc : Real.sin (Real.pi / 24) < Real.cos (Real.pi / 24) := by
        have hlt : Real.pi / 24 < Real.pi / 4 := by linarith [Real.pi_pos]
        have hs_le : Real.sin (Real.pi / 24) < Real.sin (Real.pi / 4) :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
        have hc_gt : Real.cos (Real.pi / 4) < Real.cos (Real.pi / 24) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
        rw [Real.sin_pi_div_four] at hs_le
        rw [Real.cos_pi_div_four] at hc_gt
        linarith
      nlinarith [mul_pos (Real.exp_pos (-nlsProxyTime)) hsin]
    have hq_le1 : nlsQStar x₀ nlsProxyTime ≤ 1 := by
      rw [nlsQStar_apply]
      have hexp1 : Real.exp (-nlsProxyTime) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num [nlsProxyTime_def])
      have hcs1 : Real.cos (Real.pi * x₀ 0) ≤ 1 := Real.cos_le_one _
      have hcs0 : 0 ≤ Real.cos (Real.pi * x₀ 0) := by rw [hcoord 0]; exact hcos.le
      have hsn1 : Real.sin (Real.pi * x₀ 1) ≤ 1 := Real.sin_le_one _
      have hsn0 : 0 ≤ Real.sin (Real.pi * x₀ 1) := by rw [hcoord 1]; exact hsin.le
      have hmul1 : Real.cos (Real.pi * x₀ 0) * Real.sin (Real.pi * x₀ 1) ≤ 1 := by nlinarith
      have hmul0 : 0 ≤ Real.cos (Real.pi * x₀ 0) * Real.sin (Real.pi * x₀ 1) := mul_nonneg hcs0 hsn0
      nlinarith [Real.exp_pos (-nlsProxyTime)]
    have hsq_le : nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2 ≤ 2 := by
      nlinarith [hp_pos, hq_pos, hp_ub, hq_le1]
    have hcub_ub : 7 * (nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2) *
        nlsQStar x₀ nlsProxyTime ≤ 14 * nlsQStar x₀ nlsProxyTime := by
      nlinarith [hq_pos]
    have hneg : -(nlsPStar x₀ nlsProxyTime) - 2 * Real.pi ^ 2 * nlsQStar x₀ nlsProxyTime +
        7 * (nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2) *
          nlsQStar x₀ nlsProxyTime < 0 := by
      nlinarith [hp_pos, hq_pos, hpi2, hcub_ub]
    have hid : -(-nlsPStar x₀ nlsProxyTime - 2 * Real.pi ^ 2 * nlsQStar x₀ nlsProxyTime +
        1 * (nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2) *
          nlsQStar x₀ nlsProxyTime) -
        2 * nlsPStar x₀ nlsProxyTime - 4 * Real.pi ^ 2 * nlsQStar x₀ nlsProxyTime +
        8 * 1 * (nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2) *
          nlsQStar x₀ nlsProxyTime =
        -(nlsPStar x₀ nlsProxyTime) - 2 * Real.pi ^ 2 * nlsQStar x₀ nlsProxyTime +
          7 * (nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2) *
            nlsQStar x₀ nlsProxyTime := by ring
    rw [hid]
    exact hneg.ne
  have hind_pos : 0 < nlsIndicatorSq nlsKappa (fun z ↦ nlsSourceP z.1 z.2)
      (fun z ↦ nlsSourceQ z.1 z.2) K₀ pts ω p_dbl q_dbl := by
    rw [nlsIndicatorSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hω0 : ω 0 = 1 := rfl
    have hpts0 : pts 0 = (x₀, nlsProxyTime) := rfl
    rw [hω0, hpts0, one_mul]
    have hvec_nz : nlsResidual nlsKappa (fun z ↦ nlsSourceP z.1 z.2)
        (fun z ↦ nlsSourceQ z.1 z.2) p_dbl q_dbl (x₀, nlsProxyTime) ≠ 0 := by
      intro h0
      apply hres_nz
      have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      simpa using h01
    exact mul_pos K₀.volume_pos (sq_pos_of_pos (norm_pos_iff.mpr hvec_nz))
  have hsq_pos : 0 < complexSqError (p_dbl (x₀, nlsProxyTime)) (q_dbl (x₀, nlsProxyTime))
      (nlsPStar x₀ nlsProxyTime) (nlsQStar x₀ nlsProxyTime) := by
    rw [complexSqError_def]
    dsimp only [p_dbl, q_dbl]
    have hsub : (2 * nlsPStar x₀ nlsProxyTime - nlsPStar x₀ nlsProxyTime) ^ 2 +
        (2 * nlsQStar x₀ nlsProxyTime - nlsQStar x₀ nlsProxyTime) ^ 2 =
        nlsPStar x₀ nlsProxyTime ^ 2 + nlsQStar x₀ nlsProxyTime ^ 2 := by ring
    rw [hsub]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp_pos) (sq_nonneg _)
  have hpsi_pos : 0 < l2NormOn nlsDomain (fun x ↦ nlsPsiStar x nlsProxyTime) := by
    refine l2NormOn_pos_of_memLp_continuous_ne_zero isOpen_nlsDomain
      (contDiff_nlsPsiStar_space nlsProxyTime).continuous (memLp_nlsPsiStar nlsProxyTime)
      hx₀_dom fun h0 ↦ ?_
    have h0re := congrArg Complex.re h0
    simp only [Complex.zero_re, nlsPsiStar_re] at h0re
    linarith
  have hrel : relL2Error nlsDomain
      (fun x ↦ (⟨p_dbl (x, nlsProxyTime), q_dbl (x, nlsProxyTime)⟩ : ℂ))
      (fun x ↦ nlsPsiStar x nlsProxyTime) = 1 := by
    rw [relL2Error_def]
    have hsub : (fun x ↦ (⟨p_dbl (x, nlsProxyTime), q_dbl (x, nlsProxyTime)⟩ : ℂ)) -
        (fun x ↦ nlsPsiStar x nlsProxyTime) = fun x ↦ nlsPsiStar x nlsProxyTime := by
      funext x
      apply Complex.ext
      · simp only [Pi.sub_apply, Complex.sub_re, p_dbl, nlsPsiStar_re]; ring
      · simp only [Pi.sub_apply, Complex.sub_im, q_dbl, nlsPsiStar_im]; ring
    rw [hsub, div_self hpsi_pos.ne']
  exact ⟨hx₀_K₀, hx₀_dom, hind_pos, hsq_pos, hrel⟩

/-- Uniform quadtree refinement of the `12 × 12` initial grid on `(0, 1)^2` by `2` steps yields
`2304` quadrilateral cells. -/
theorem nls_uniform_quad_card_2304 :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    ((fun T ↦ refineMesh T T)^[2]
      (uniformGrid a b (fun _ ↦ zero_lt_one) nlsInitGridPerAxis (by decide))).card = 2304 := by
  intro a b
  rw [card_refineMesh_uniform_iterate, nlsInitGridPerAxis_def]
  norm_num

/-- Uniform `48 × 48` quadrilateral mesh vertex count equals `2401`. -/
theorem nls_uniform_grid_vertex_count_2401 :
    uniformGridVertexCount 2 (4 * nlsInitGridPerAxis) = 2401 := by
  rw [nlsInitGridPerAxis_def]
  exact uniformGridVertexCount_nls_2d

/-- Evaluation grid vertex count `(80 + 1)^2 = 6561` on the `80 × 80` uniform 2D grid. -/
theorem nls_eval_grid_vertex_count_6561 :
    uniformGridVertexCount 2 nlsEvalGridPerAxis = 6561 := by
  rw [nlsEvalGridPerAxis_def, uniformGridVertexCount_def]
  norm_num

end WitnessesAndBenchmarks

end Papers.arxiv_2606_02475
