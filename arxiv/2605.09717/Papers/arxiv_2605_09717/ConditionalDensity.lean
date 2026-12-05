module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_09717.Asymptotics
public import Papers.arxiv_2605_09717.KernelEstimators
public import TauCeti.Probability.Density

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Conditional Density Estimation via the General Regularisation Scheme

Formalization of Section 3 (CDE setup `\eqref{eq trick CDE}`, `(A1)`–`(A4)`, and GRS convergence
rates under Setting `(S2)`) and Appendix A.1 (two-estimator variance comparison
`\label{rem two estimators}`) of Gilles Germain, *The general regularisation scheme applied to
conditional density estimation* (`arXiv:2605.09717v1`,
`paper_CDE.tex`), under standard Lean axioms:

1. **CDE identities, target feature map, and operator `cdeOp` (Section 3, lines 764–793)**:
   * `cde_A3_identity` (`\eqref{eq trick CDE}`):
     `E[f(X, U) q_{Y|X}(X, U)] = E[f(X, Y) q_U(Y)]` for independent `U ~ q_U`.
   * `cdeKerTarget`, `cde_A4_norm_le`: `ℓ(x, y) = q_U(y) • k(·, (x, y))` with repaired `(A4)`
     Hilbert-norm bound `‖ℓ(x, y)‖ ≤ κ * MU`.
   * `cdeOp`, `cdeOp_ae`, `cdeOp_A3`, `cdeOp_T2`: bounded linear operator
     `Lp ℝ 2 (μX.prod μU) →ₗ[ℝ] Lp ℝ 1 μXY` sending `f` to `(x, y) ↦ f(x, y) q_U(y)` under
     `MemLp (Function.uncurry qY_given_X) 2 (μX.prod μU)`.
2. **CDE convergence rates (`cde_grs_convergence_rates`, Section 3 + Theorem 2.4 under `(S2)`)**:
   simultaneous `≥ 1 - η` bounds in `H` (`r ≤ rBar`) and `L²(μX × μU)` (`r ≤ rBar - 1 / 2`) for
   the product-grid GRS estimator, `_of_one_le_kappa` variant, and `cde_discrepancy_sq_eq_imse`.
3. **Joint non-vacuity witness (`exists_cde_joint_witness`)**: genuine `x`-dependent conditional
   density model on `Fin 2 × Fin 2` with Kronecker product RKHS (`κ = 1`, `r = 1 / 2`, `rBar = 1`,
   `n = m = 2 ^ 38`, `η = 1 / 2`) satisfying all hypotheses of
   `cde_grs_convergence_rates_of_one_le_kappa`.
4. **Appendix A.1 two-estimator variance comparison**:
   unbiasedness of `theta1` and `theta2`, `variance_theta2_eq`, exact variance decomposition
   `variance_theta1_eq`, Jensen/Cauchy–Schwarz comparison
   `variance_theta1_firstTerm_le_variance_theta2`, and asymptotic vanishing
   `tendsto_variance_theta1_covTerm_zero`.

## Main declarations

* `Papers.arxiv_2605_09717.cde_A3_identity`,
  `Papers.arxiv_2605_09717.cdeKerTarget`,
  `Papers.arxiv_2605_09717.cde_A4_norm_le`,
  `Papers.arxiv_2605_09717.cdeOp`,
  `Papers.arxiv_2605_09717.cdeOp_ae`,
  `Papers.arxiv_2605_09717.cdeOp_A3`,
  `Papers.arxiv_2605_09717.cdeOp_T2`.
* `Papers.arxiv_2605_09717.cde_grs_convergence_rates`,
  `Papers.arxiv_2605_09717.cde_grs_convergence_rates_of_one_le_kappa`,
  `Papers.arxiv_2605_09717.cde_discrepancy_sq_eq_imse`,
  `Papers.arxiv_2605_09717.exists_cde_joint_witness`.
* `Papers.arxiv_2605_09717.theta1`,
  `Papers.arxiv_2605_09717.theta2`,
  `Papers.arxiv_2605_09717.expectation_theta1_eq`,
  `Papers.arxiv_2605_09717.expectation_theta2_eq`,
  `Papers.arxiv_2605_09717.variance_theta2_eq`,
  `Papers.arxiv_2605_09717.variance_theta1_eq`,
  `Papers.arxiv_2605_09717.variance_theta1_firstTerm_le_inv_mul_variance`,
  `Papers.arxiv_2605_09717.variance_theta1_firstTerm_le_variance_theta2`,
  `Papers.arxiv_2605_09717.tendsto_variance_theta1_covTerm_zero`.

## Source correspondence & errata

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Section 3 (`\label{sec CDE}`, `\eqref{eq trick CDE}`,
  lines 764–863) and Appendix A.1 (`\label{rem two estimators}`, lines 1251–1270).
* Errata: Line 783 reports `C = κ² ‖q_U‖_∞²` for `(A4)`, squaring the true norm bound `κ * MU`
  (see `Papers/arxiv_2605_09717/Errata.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

universe uΩ

/-! ### 1. CDE Identities, Target Feature Map, and Operator `cdeOp` -/

section CDESetup

private lemma prod_withDensity_ofReal {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) :
    (νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))) =
      (νX.prod νY).withDensity (fun p ↦ ENNReal.ofReal (qX p.1 * qU p.2)) := by
  rw [prod_withDensity₀ hqX.ennreal_ofReal hqU.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hqX_nn] with p hx
  exact (ENNReal.ofReal_mul hx).symm

private lemma prod_density_aemeasurable_nonneg {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] {νX : Measure 𝒳} {νY : Measure 𝒰}
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qY : 𝒳 → 𝒰 → ℝ} (hqY : AEMeasurable (Function.uncurry qY) (νX.prod νY))
    (hqY_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY) :
    AEMeasurable (fun p : 𝒳 × 𝒰 ↦ qX p.1 * qY p.1 p.2) (νX.prod νY) ∧
      0 ≤ᵐ[νX.prod νY] (fun p : 𝒳 × 𝒰 ↦ qX p.1 * qY p.1 p.2) :=
  ⟨hqX.comp_fst.mul hqY, by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hqX_nn, hqY_nn] with p hx hy
    exact mul_nonneg hx hy⟩

/-- **CDE Assumption (A3) change-of-measure identity (`\eqref{eq trick CDE}`, line 774)**:
for nonnegative densities `qX` wrt `νX`, `qU` wrt `νY`, and `qY_given_X` wrt `νX.prod νY`,
`E[f(X, U) q_{Y|X}(X, U)] = E[f(X, Y) q_U(Y)]`. -/
theorem cde_A3_identity {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    (f : 𝒳 × 𝒰 → ℝ) :
    let μX := νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))
    let μU := νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))
    let μXY := (νX.prod νY).withDensity (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))
    ∫ p : 𝒳 × 𝒰, f p * qY_given_X p.1 p.2 ∂(μX.prod μU) =
      ∫ v : 𝒳 × 𝒰, f v * qU v.2 ∂μXY := by
  intro μX μU μXY
  obtain ⟨hXU_meas, hXU_nn⟩ := prod_density_aemeasurable_nonneg hqX hqX_nn (qY := fun _ u ↦ qU u)
    hqU.comp_snd (Measure.quasiMeasurePreserving_snd.ae hqU_nn)
  obtain ⟨hXY_meas, hXY_nn⟩ := prod_density_aemeasurable_nonneg hqX hqX_nn hqYX hqYX_nn
  rw [prod_withDensity_ofReal hqX hqX_nn hqU,
    TauCeti.Probability.integral_withDensity_ofReal hXU_meas hXU_nn,
    TauCeti.Probability.integral_withDensity_ofReal hXY_meas hXY_nn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- Conditional density estimation target feature map
`ℓ(x, y) = q_U(y) • k(·, (x, y))` (`paper_CDE.tex`, line 782). -/
def cdeKerTarget {𝒳 𝒰 : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ] (qU : 𝒰 → ℝ) (v : 𝒳 × 𝒰) : H :=
  qU v.2 • RKHS.scalarKerVec H v

/-- Unapplied unfolding formula for `cdeKerTarget`. -/
theorem cdeKerTarget_def {𝒳 𝒰 : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ] (qU : 𝒰 → ℝ) :
    cdeKerTarget H qU = fun v : 𝒳 × 𝒰 ↦ qU v.2 • RKHS.scalarKerVec H v := by rfl

/-- Pointwise evaluation of `cdeKerTarget`. -/
@[simp, grind =]
theorem cdeKerTarget_apply {𝒳 𝒰 : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ] (qU : 𝒰 → ℝ)
    (v : 𝒳 × 𝒰) :
    cdeKerTarget H qU v = qU v.2 • RKHS.scalarKerVec H v := by rfl

/-- Measurability of `cdeKerTarget H qU` when `qU` and `RKHS.scalarKerVec H` are measurable. -/
theorem cdeKerTarget_measurable {𝒳 𝒰 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hker : Measurable (RKHS.scalarKerVec H)) {qU : 𝒰 → ℝ} (hqU : Measurable qU) :
    Measurable (cdeKerTarget H qU) := by
  rw [cdeKerTarget_def]
  exact continuous_smul.measurable.comp ((hqU.comp measurable_snd).prodMk hker)

/-- **Conditional density estimation (repaired Assumption (A4))**:
`‖cdeKerTarget H qU v‖ ≤ κ * MU` whenever `0 ≤ κ`, `scalarKernel H z z ≤ κ ^ 2`, and
`|qU u| ≤ MU` (`paper_CDE.tex`, line 783 reports `κ ^ 2 ‖q_U‖_∞ ^ 2`). -/
theorem cde_A4_norm_le {𝒳 𝒰 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ] {κ MU : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    {qU : 𝒰 → ℝ} (hqU : ∀ u : 𝒰, |qU u| ≤ MU) (v : 𝒳 × 𝒰) :
    ‖cdeKerTarget H qU v‖ ≤ κ * MU := by
  rw [cdeKerTarget_apply, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (RKHS.norm_scalarKerVec_le hκ hbound v) (hqU v.2) (abs_nonneg _) hκ

private lemma cde_mul_ae_eq {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    {g₁ g₂ : 𝒳 × 𝒰 → ℝ}
    (hg : g₁ =ᵐ[(νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
      (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))] g₂) :
    (fun v : 𝒳 × 𝒰 ↦ g₁ v * qU v.2) =ᵐ[(νX.prod νY).withDensity
      (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))]
      (fun v : 𝒳 × 𝒰 ↦ g₂ v * qU v.2) := by
  have hprod := prod_withDensity_ofReal hqX hqX_nn hqU
  have hXU_meas : AEMeasurable (fun p : 𝒳 × 𝒰 ↦ ENNReal.ofReal (qX p.1 * qU p.2)) (νX.prod νY) :=
    ((hqX.comp_fst).mul (hqU.comp_snd)).ennreal_ofReal
  have hXY_meas :
      AEMeasurable (fun p : 𝒳 × 𝒰 ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2)) (νX.prod νY) :=
    ((hqX.comp_fst).mul hqYX).ennreal_ofReal
  rw [Filter.EventuallyEq, hprod, ae_withDensity_iff' hXU_meas] at hg
  rw [Filter.EventuallyEq, ae_withDensity_iff' hXY_meas]
  filter_upwards [hg, Measure.quasiMeasurePreserving_fst.ae hqX_nn,
    Measure.quasiMeasurePreserving_snd.ae hqU_nn] with p hp hx hu hne
  by_cases hqU0 : qU p.2 = 0
  · simp [hqU0]
  · have hqU_pos : 0 < qU p.2 := lt_of_le_of_ne hu (Ne.symm hqU0)
    have hprod_pos : 0 < qX p.1 * qY_given_X p.1 p.2 :=
      not_le.mp fun hle ↦ hne (ENNReal.ofReal_eq_zero.mpr hle)
    have hqX_pos : 0 < qX p.1 :=
      lt_of_le_of_ne hx (Ne.symm (left_ne_zero_of_mul hprod_pos.ne'))
    rw [hp (ENNReal.ofReal_pos.mpr (mul_pos hqX_pos hqU_pos)).ne']

private lemma cdeOp_memLp {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    (hfStar : MemLp (Function.uncurry qY_given_X) 2
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    (g : Lp ℝ 2 ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
      (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))) :
    MemLp (fun v : 𝒳 × 𝒰 ↦ g v * qU v.2) 1
      ((νX.prod νY).withDensity (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))) := by
  obtain ⟨hXU_meas, hXU_nn⟩ := prod_density_aemeasurable_nonneg hqX hqX_nn (qY := fun _ u ↦ qU u)
    hqU.comp_snd (Measure.quasiMeasurePreserving_snd.ae hqU_nn)
  obtain ⟨hXY_meas, hXY_nn⟩ := prod_density_aemeasurable_nonneg hqX hqX_nn hqYX hqYX_nn
  rw [memLp_one_iff_integrable,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hXY_meas hXY_nn]
  have heq :
      (fun p : 𝒳 × 𝒰 ↦ (qX p.1 * qY_given_X p.1 p.2) • (g p * qU p.2)) =
        (fun p : 𝒳 × 𝒰 ↦ (qX p.1 * qU p.2) • (g p * qY_given_X p.1 p.2)) := by
    ext p; simp only [smul_eq_mul]; ring
  rw [heq, ← TauCeti.Probability.integrable_withDensity_ofReal_iff hXU_meas hXU_nn,
    ← prod_withDensity_ofReal hqX hqX_nn hqU]
  exact (Lp.memLp g).integrable_mul hfStar

/-- Bounded linear operator `T : L²(μX × μU) → L¹(μXY)` given by `(T f)(x, y) = f(x, y) q_U(y)`
(`paper_CDE.tex`, line 782). -/
def cdeOp {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    (hfStar : MemLp (Function.uncurry qY_given_X) 2
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))) :
    Lp ℝ 2 ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
      (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))) →ₗ[ℝ]
      Lp ℝ 1 ((νX.prod νY).withDensity
        (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))) where
  toFun g := (cdeOp_memLp hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar g).toLp
    (fun v : 𝒳 × 𝒰 ↦ g v * qU v.2)
  map_add' g₁ g₂ := Lp.ext <| by
    let mem := cdeOp_memLp hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar
    filter_upwards [(mem (g₁ + g₂)).coeFn_toLp, (mem g₁).coeFn_toLp, (mem g₂).coeFn_toLp,
      Lp.coeFn_add ((mem g₁).toLp _) ((mem g₂).toLp _),
      cde_mul_ae_eq hqX hqX_nn hqU hqU_nn hqYX (Lp.coeFn_add g₁ g₂)] with v hv h1 h2 hlp ha
    rw [hv, hlp, Pi.add_apply, h1, h2, ha, Pi.add_apply, add_mul]
  map_smul' c g := Lp.ext <| by
    let mem := cdeOp_memLp hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar
    filter_upwards [(mem (c • g)).coeFn_toLp, (mem g).coeFn_toLp,
      Lp.coeFn_smul c ((mem g).toLp _),
      cde_mul_ae_eq hqX hqX_nn hqU hqU_nn hqYX (Lp.coeFn_smul c g)] with v hv h1 hlp hs
    simp only [RingHom.id_apply]
    rw [hv, hlp, Pi.smul_apply, smul_eq_mul, h1, hs, Pi.smul_apply, smul_eq_mul]
    ring

/-- Almost-everywhere pointwise representation of `cdeOp`. -/
theorem cdeOp_ae {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    (hfStar : MemLp (Function.uncurry qY_given_X) 2
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    (g : Lp ℝ 2 ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
      (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))) :
    (cdeOp hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar g : 𝒳 × 𝒰 → ℝ) =ᵐ[(νX.prod νY).withDensity
      (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))]
      fun v ↦ g v * qU v.2 :=
  (cdeOp_memLp hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar g).coeFn_toLp

/-- Assumption `(A3)` for `cdeOp`: `⟪g, fStarL2⟫_{L²(μX × μU)} = E_{μXY}[(cdeOp g)(X, Y)]`. -/
theorem cdeOp_A3 {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    (hfStar : MemLp (Function.uncurry qY_given_X) 2
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    (g : Lp ℝ 2 ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
      (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))) :
    ⟪g, hfStar.toLp (Function.uncurry qY_given_X)⟫_ℝ =
      ∫ v, cdeOp hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar g v ∂((νX.prod νY).withDensity
        (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))) := by
  rw [L2.inner_def]
  have h1 :
      ∫ p, inner ℝ (g p) ((hfStar.toLp (Function.uncurry qY_given_X)) p)
          ∂((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
            (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))) =
        ∫ p, g p * qY_given_X p.1 p.2
          ∂((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
            (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))) := by
    refine integral_congr_ae ?_
    filter_upwards [hfStar.coeFn_toLp] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hp, Function.uncurry_apply_pair, mul_comm]
  rw [h1, cde_A3_identity hqX hqX_nn hqU hqU_nn hqYX hqYX_nn g]
  exact integral_congr_ae (cdeOp_ae hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar g).symm

/-- Pointwise kernel relation `T₂` between `cdeKerTarget H qU` and `cdeOp`:
`cdeKerTarget H qU v z =ᵐ[μXY] cdeOp (I_k (k_z)) v`. -/
theorem cdeOp_T2 {𝒳 𝒰 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU : AEMeasurable qU νY) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    [IsProbabilityMeasure ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
      (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))]
    (hfStar : MemLp (Function.uncurry qY_given_X) 2
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z)
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    (z : 𝒳 × 𝒰) :
    (fun v : 𝒳 × 𝒰 ↦ cdeKerTarget H qU v z) =ᵐ[(νX.prod νY).withDensity
      (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))]
      cdeOp hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar
        (RKHS.inclusionL2 H
          ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
            (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))
          hκ hbound hmeas (RKHS.scalarKerVec H z)) := by
  have hinc := cde_mul_ae_eq hqX hqX_nn hqU hqU_nn hqYX
    (RKHS.inclusionL2_coeFn (H := H) hκ hbound hmeas (RKHS.scalarKerVec H z)).symm
  filter_upwards [hinc, cdeOp_ae hqX hqX_nn hqU hqU_nn hqYX hqYX_nn hfStar
    (RKHS.inclusionL2 H _ hκ hbound hmeas (RKHS.scalarKerVec H z))] with v hv1 hv2
  rw [cdeKerTarget_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    RKHS.scalarKerVec_apply, RKHS.scalarKernel_symm, ← RKHS.scalarKerVec_apply H z v,
    mul_comm (qU v.2), hv1, ← hv2]

end CDESetup

/-! ### 2. CDE Convergence Rates under Setting `(S2)` (Section 3 + Theorem 2.4) -/

section CDEConvergenceRates

private lemma nonneg_of_abs_le_prob {𝒰 : Type*} [MeasurableSpace 𝒰] {μU : Measure 𝒰}
    [IsProbabilityMeasure μU] {qU : 𝒰 → ℝ} {MU : ℝ} (hqU : ∀ u : 𝒰, |qU u| ≤ MU) :
    0 ≤ MU := by
  by_cases hne : Nonempty 𝒰
  · obtain ⟨u₀⟩ := hne
    exact (abs_nonneg (qU u₀)).trans (hqU u₀)
  · have huniv : (Set.univ : Set 𝒰) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    have h1 : μU Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact False.elim (zero_ne_one h1)

/-- **Conditional density estimation convergence rates (Section 3 + Theorem 2.4 under `(S2)`)**:
under `(A1)` (`MemLp (Function.uncurry qY_given_X) 2 (μX.prod μU)`), `(A2)` (separable Borel
RKHS `H` on `𝒳 × 𝒰` with `k ≤ κ²` and measurable `scalarKerVec`), bounded measurable `qU`
(`|qU| ≤ MU`), and source condition `(A5)` of order `r` for the best approximation `fH`, the
Setting `(S2)` product-grid GRS estimator achieves simultaneous `≥ 1 - η` bounds in `H`
(`r ≤ rBar`) and `L²(μX × μU)` (`r ≤ rBar - 1 / 2`). -/
theorem cde_grs_convergence_rates {𝒳 𝒰 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU_meas : Measurable qU) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    [IsProbabilityMeasure (νX.withDensity (fun x ↦ ENNReal.ofReal (qX x)))]
    [IsProbabilityMeasure (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))]
    [IsProbabilityMeasure ((νX.prod νY).withDensity
      (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2)))]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ MU : ℝ} (hκ : 0 < κ) (hqU_bound : ∀ u : 𝒰, |qU u| ≤ MU)
    (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z)
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    (hfStar : MemLp (Function.uncurry qY_given_X) 2
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H
        ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
          (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))
        hκ.le hbound hmeas) (hfStar.toLp (Function.uncurry qY_given_X)) fH ≤
      discrepancyZ (RKHS.inclusionL2 H
        ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
          (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))
        hκ.le hbound hmeas) (hfStar.toLp (Function.uncurry qY_given_X)) f)
    {r : ℝ} (hsrc : HasHolderSourceCond
      (RKHS.integralOpH H
        ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
          (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))
        hκ.le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    let μX := νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))
    let μU := νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))
    let μXY := (νX.prod νY).withDensity (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 0 < n → 0 < m →
        ∀ {X : Fin n → Ω → 𝒳} {U : Fin m → Ω → 𝒰}, (∀ i, Measurable (X i)) →
          (∀ j, Measurable (U j)) → iIndepFun X P → (∀ i, P.map (X i) = μX) →
          iIndepFun U P → (∀ j, P.map (U j) = μU) →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P →
        ∀ {V : Fin n → Ω → 𝒳 × 𝒰}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μXY) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        lam < κ ^ 2 →
        6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar →
            ∀ hbd, ‖grsEstimator H g lam (cdeKerTarget H qU)
                (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 →
            ∀ hbd, ‖RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas
                (grsEstimator H g lam (cdeKerTarget H qU)
                  (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                  (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
                Real.log (4 / η))} := by
  intro μX μU μXY
  exact grs_convergence_rates_S2 (μV := μXY) (μX := μX) (μU := μU) (H := H)
    hκ (mul_nonneg hκ.le (nonneg_of_abs_le_prob (μU := μU) hqU_bound)) hbound hker hmeas
    (hfStar.toLp (Function.uncurry qY_given_X))
    (cdeOp hqX hqX_nn hqU_meas.aemeasurable hqU_nn hqYX hqYX_nn hfStar)
    (cdeOp_A3 hqX hqX_nn hqU_meas.aemeasurable hqU_nn hqYX hqYX_nn hfStar)
    (cdeKerTarget H qU) (cdeKerTarget_measurable hker hqU_meas)
    (cde_A4_norm_le hκ.le hbound hqU_bound)
    (cdeOp_T2 hqX hqX_nn hqU_meas.aemeasurable hqU_nn hqYX hqYX_nn hfStar hκ.le hbound hmeas)
    hmin hsrc hreg hqual

/-- **CDE convergence rates under `1 ≤ κ`**: derives `lam < κ ^ 2` automatically from
`6 * κ ^ 2 * log (4 / η) < lam ^ (-r)`. -/
theorem cde_grs_convergence_rates_of_one_le_kappa {𝒳 𝒰 H : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] {νX : Measure 𝒳} {νY : Measure 𝒰} [SFinite νY]
    {qX : 𝒳 → ℝ} (hqX : AEMeasurable qX νX) (hqX_nn : 0 ≤ᵐ[νX] qX)
    {qU : 𝒰 → ℝ} (hqU_meas : Measurable qU) (hqU_nn : 0 ≤ᵐ[νY] qU)
    {qY_given_X : 𝒳 → 𝒰 → ℝ}
    (hqYX : AEMeasurable (Function.uncurry qY_given_X) (νX.prod νY))
    (hqYX_nn : 0 ≤ᵐ[νX.prod νY] Function.uncurry qY_given_X)
    [IsProbabilityMeasure (νX.withDensity (fun x ↦ ENNReal.ofReal (qX x)))]
    [IsProbabilityMeasure (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))]
    [IsProbabilityMeasure ((νX.prod νY).withDensity
      (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2)))]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ MU : ℝ} (hκ : 1 ≤ κ) (hqU_bound : ∀ u : 𝒰, |qU u| ≤ MU)
    (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z)
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    (hfStar : MemLp (Function.uncurry qY_given_X) 2
      ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
        (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u)))))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H
        ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
          (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))
        (zero_lt_one.trans_le hκ).le hbound hmeas)
        (hfStar.toLp (Function.uncurry qY_given_X)) fH ≤
      discrepancyZ (RKHS.inclusionL2 H
        ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
          (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))
        (zero_lt_one.trans_le hκ).le hbound hmeas)
        (hfStar.toLp (Function.uncurry qY_given_X)) f)
    {r : ℝ} (hsrc : HasHolderSourceCond
      (RKHS.integralOpH H
        ((νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))).prod
          (νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))))
        (zero_lt_one.trans_le hκ).le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    let μX := νX.withDensity (fun x ↦ ENNReal.ofReal (qX x))
    let μU := νY.withDensity (fun u ↦ ENNReal.ofReal (qU u))
    let μXY := (νX.prod νY).withDensity (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 0 < n → 0 < m →
        ∀ {X : Fin n → Ω → 𝒳} {U : Fin m → Ω → 𝒰}, (∀ i, Measurable (X i)) →
          (∀ j, Measurable (U j)) → iIndepFun X P → (∀ i, P.map (X i) = μX) →
          iIndepFun U P → (∀ j, P.map (U j) = μU) →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P →
        ∀ {V : Fin n → Ω → 𝒳 × 𝒰}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μXY) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar →
            ∀ hbd, ‖grsEstimator H g lam (cdeKerTarget H qU)
                (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 →
            ∀ hbd, ‖RKHS.inclusionL2 H (μX.prod μU) (zero_lt_one.trans_le hκ).le hbound hmeas
                (grsEstimator H g lam (cdeKerTarget H qU)
                  (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                  (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
                Real.log (4 / η))} := by
  intro μX μU μXY
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  exact grs_convergence_rates_S2_of_one_le_kappa (μV := μXY) (μX := μX) (μU := μU) (H := H)
    hκ (mul_nonneg hκ_pos.le (nonneg_of_abs_le_prob (μU := μU) hqU_bound)) hbound hker hmeas
    (hfStar.toLp (Function.uncurry qY_given_X))
    (cdeOp hqX hqX_nn hqU_meas.aemeasurable hqU_nn hqYX hqYX_nn hfStar)
    (cdeOp_A3 hqX hqX_nn hqU_meas.aemeasurable hqU_nn hqYX hqYX_nn hfStar)
    (cdeKerTarget H qU) (cdeKerTarget_measurable hker hqU_meas)
    (cde_A4_norm_le hκ_pos.le hbound hqU_bound)
    (cdeOp_T2 hqX hqX_nn hqU_meas.aemeasurable hqU_nn hqYX hqYX_nn hfStar hκ_pos.le hbound hmeas)
    hmin hsrc hreg hqual

/-- Squared `L²(μX × μU)` discrepancy equals the integrated squared error against `q_{Y|X}`:
`discrepancyZ I_k fStarL2 f ^ 2 = ∫ p : 𝒳 × 𝒰, (f p - qY_given_X p.1 p.2) ^ 2 ∂(μX.prod μU)`. -/
theorem cde_discrepancy_sq_eq_imse {𝒳 𝒰 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {μX : Measure 𝒳} {μU : Measure 𝒰} [IsProbabilityMeasure μX] [IsProbabilityMeasure μU]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z) (μX.prod μU))
    {qY_given_X : 𝒳 → 𝒰 → ℝ} (hfStar : MemLp (Function.uncurry qY_given_X) 2 (μX.prod μU))
    (f : H) :
    discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) hκ hbound hmeas)
        (hfStar.toLp (Function.uncurry qY_given_X)) f ^ 2 =
      ∫ p : 𝒳 × 𝒰, (f p - qY_given_X p.1 p.2) ^ 2 ∂(μX.prod μU) := by
  set I_k := RKHS.inclusionL2 H (μX.prod μU) hκ hbound hmeas
  set fStarL2 := hfStar.toLp (Function.uncurry qY_given_X)
  rw [discrepancyZ_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (I_k f) fStarL2, RKHS.inclusionL2_coeFn (H := H) hκ hbound hmeas f,
    hfStar.coeFn_toLp] with p hsub hf hfs
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hsub, Pi.sub_apply, hf, hfs, Function.uncurry_apply_pair, sq]

end CDEConvergenceRates

/-! ### 3. Non-Degenerate CDE Joint Witness (`Fin 2 × Fin 2`) -/

section CDEWitness

private lemma finTwoProd_kronecker_psd :
    Matrix.PosSemidef (fun z₁ z₂ : Fin 2 × Fin 2 ↦ if z₁ = z₂ then (1 : ℝ) else 0) := by
  change Matrix.PosSemidef
    (Matrix.of (fun z₁ z₂ : Fin 2 × Fin 2 ↦ if z₁ = z₂ then (1 : ℝ) else 0))
  rw [show Matrix.of (fun z₁ z₂ : Fin 2 × Fin 2 ↦ if z₁ = z₂ then (1 : ℝ) else 0) =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) from by ext z₁ z₂; simp [Matrix.one_apply]]
  exact Matrix.PosSemidef.one

private lemma finTwoProd_kronecker_separableSpace :
    let K : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ := fun z₁ z₂ ↦ if z₁ = z₂ then 1 else 0
    let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator finTwoProd_kronecker_psd⟩
    TopologicalSpace.SeparableSpace
      (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) := by
  intro K _
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
  have hker (z₁ z₂ : Fin 2 × Fin 2) :
      RKHS.scalarKernel H z₁ z₂ = if z₁ = z₂ then (1 : ℝ) else 0 := by
    rw [RKHS.scalarKernel_def, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply]
    simp [K]
  let e : (Fin 2 × Fin 2) → H := RKHS.scalarKerVec H
  have he_norm (z : Fin 2 × Fin 2) : ‖e z‖ = 1 := by simp [e, RKHS.norm_scalarKerVec, hker]
  have hf_expand (f : H) : f = ∑ z : Fin 2 × Fin 2, f z • e z := by
    ext p; symm
    rw [← RKHS.eval_apply (H := H) p, map_sum]
    simp_rw [map_smul, RKHS.eval_apply, smul_eq_mul, e, RKHS.scalarKerVec_apply, hker]
    simp [Finset.sum_ite_eq]
  let S : Set H := Set.range fun c : (Fin 2 × Fin 2) → ℚ ↦ ∑ z : Fin 2 × Fin 2, (c z : ℝ) • e z
  refine ⟨⟨S, Set.countable_range _, dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)⟩⟩
  intro f _
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hq : ∀ z : Fin 2 × Fin 2, ∃ q : ℚ, |f z - (q : ℝ)| < ε / 8 := fun z ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f z - ε / 8 < f z + ε / 8 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq_bd using hq
  let y : H := ∑ z : Fin 2 × Fin 2, (q z : ℝ) • e z
  refine ⟨y, ⟨q, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  conv_lhs => rw [hf_expand f]
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ z : Fin 2 × Fin 2, (f z • e z - (q z : ℝ) • e z)‖
      ≤ ∑ z : Fin 2 × Fin 2, ‖f z • e z - (q z : ℝ) • e z‖ := norm_sum_le Finset.univ _
    _ = ∑ z : Fin 2 × Fin 2, |f z - (q z : ℝ)| := Finset.sum_congr rfl fun z _ ↦ by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, he_norm z, mul_one]
    _ < ∑ _z : Fin 2 × Fin 2, ε / 8 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hq_bd z
    _ = 4 * (ε / 8) := by simp
    _ < ε := by linarith

private lemma isProbabilityMeasure_count_withDensity_half :
    IsProbabilityMeasure (Measure.count.withDensity fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
        (measurable_of_countable _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by norm_num))
        (Filter.Eventually.of_forall fun _ ↦ by norm_num), integral_count]
    simp⟩

private lemma iIndepFun_of_measurePreserving_pi {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} {n : ℕ}
    {proj : Ω → Fin n → α} (hproj : Measurable proj)
    (hmp : MeasurePreserving proj P (Measure.pi fun _ : Fin n ↦ μ))
    (hlaw : ∀ i : Fin n, P.map (fun ω ↦ proj ω i) = μ) :
    iIndepFun (fun (i : Fin n) (ω : Ω) ↦ proj ω i) P := by
  have hf_meas : ∀ i : Fin n, AEMeasurable (fun ω : Ω ↦ proj ω i) P :=
    fun i ↦ ((measurable_pi_apply i).comp hproj).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω ↦ proj ω i) hf_meas]
  change P.map proj = Measure.pi (fun i ↦ P.map (fun ω ↦ proj ω i))
  rw [hmp.map_eq]; simp_rw [hlaw]

/-- **Non-degenerate CDE joint witness**: on `𝒳 = Fin 2`, `𝒰 = Fin 2` with uniform marginals
`qX = qU = 1 / 2` (`MU = 1 / 2`) and strictly `x`-dependent conditional density
`qY_given_X x y = if x = y then 3 / 4 else 1 / 4` (`qY_given_X 0 0 ≠ qY_given_X 1 0`),
equipped with the Kronecker product RKHS `H` (`κ = 1`), Tikhonov regulariser (`rBar = 1`),
source exponent `r = 1 / 2`, `n = m = 2 ^ 38`, and `η = 1 / 2`, all hypotheses of
`cde_grs_convergence_rates_of_one_le_kappa` hold simultaneously. -/
theorem exists_cde_joint_witness :
    let qX : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let qU : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let qY_given_X : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 3 / 4 else 1 / 4
    let μX : Measure (Fin 2) := Measure.count.withDensity (fun x ↦ ENNReal.ofReal (qX x))
    let μU : Measure (Fin 2) := Measure.count.withDensity (fun u ↦ ENNReal.ofReal (qU u))
    let μXY : Measure (Fin 2 × Fin 2) :=
      (Measure.count.prod Measure.count).withDensity
        (fun p ↦ ENNReal.ofReal (qX p.1 * qY_given_X p.1 p.2))
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 2 × Fin 2) ℝ) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : SecondCountableTopology H)
      (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μU) (_ : IsProbabilityMeasure μXY)
      (hbound : ∀ z : Fin 2 × Fin 2, RKHS.scalarKernel H z z ≤ (1 : ℝ) ^ 2)
      (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 2 × Fin 2 ↦ f z) (μX.prod μU))
      (hfStar : MemLp (Function.uncurry qY_given_X) 2 (μX.prod μU))
      (fH : H) (C1 C2 : ℝ),
      (∀ x : Fin 2, ∑ y : Fin 2, qY_given_X x y = 1) ∧
      qY_given_X 0 0 ≠ qY_given_X 1 0 ∧
      fH ≠ 0 ∧
      0 ≤ C1 ∧ 0 ≤ C2 ∧
      let n : ℕ := 2 ^ 38
      let η : ℝ := 1 / 2
      let lam : ℝ :=
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / ((1 / 2 : ℝ) + 1))
      let Ω := (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2 × Fin 2)
      let P : Measure Ω :=
        (Measure.pi fun _ : Fin n ↦ μX).prod
          ((Measure.pi fun _ : Fin n ↦ μU).prod (Measure.pi fun _ : Fin n ↦ μXY))
      (∀ u : Fin 2, |qU u| ≤ (1 / 2 : ℝ)) ∧
      Measurable (RKHS.scalarKerVec H) ∧
      (∀ f : H,
        discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) zero_le_one hbound hmeas)
          (hfStar.toLp (Function.uncurry qY_given_X)) fH ≤
        discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) zero_le_one hbound hmeas)
          (hfStar.toLp (Function.uncurry qY_given_X)) f) ∧
      HasHolderSourceCond (RKHS.integralOpH H (μX.prod μU) zero_le_one hbound hmeas) (1 / 2) fH ∧
      IsRegulariser 1 tikhonovFilter 1 1 1 ∧
      HasQualification 1 tikhonovFilter 1 1 ∧
      6 * (1 : ℝ) ^ 2 * Real.log (4 / η) < lam ^ (-(1 / 2 : ℝ)) ∧
      1 - η ≤ P.real {ω : Ω |
        (∀ hbd, ‖grsEstimator H tikhonovFilter lam (cdeKerTarget H qU)
            (productGridSample (fun i ↦ ω.1 i) (fun j ↦ ω.2.1 j))
            (fun i ↦ ω.2.2 i) hbd - fH‖ ≤
          C1 * (1 / Real.sqrt n + 1 / Real.sqrt n) ^ ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) *
            Real.log (4 / η)) ∧
        (∀ hbd, ‖RKHS.inclusionL2 H (μX.prod μU) zero_le_one hbound hmeas
            (grsEstimator H tikhonovFilter lam (cdeKerTarget H qU)
              (productGridSample (fun i ↦ ω.1 i) (fun j ↦ ω.2.1 j))
              (fun i ↦ ω.2.2 i) hbd - fH)‖ ≤
          C2 * (1 / Real.sqrt n + 1 / Real.sqrt n) ^
              ((2 * (1 / 2 : ℝ) + 1) / (2 * (1 / 2 : ℝ) + 2)) *
            Real.log (4 / η))} := by
  intro qX qU qY_given_X μX μU μXY
  have hqX_meas : AEMeasurable qX Measure.count := (measurable_of_countable _).aemeasurable
  have hqX_nn : 0 ≤ᵐ[Measure.count] qX := Filter.Eventually.of_forall fun _ ↦ by norm_num [qX]
  have hqU_meas : Measurable qU := measurable_of_countable _
  have hqU_nn : 0 ≤ᵐ[Measure.count] qU := Filter.Eventually.of_forall fun _ ↦ by norm_num [qU]
  have hqYX_meas :
      AEMeasurable (Function.uncurry qY_given_X) (Measure.count.prod Measure.count) :=
    (measurable_of_countable _).aemeasurable
  have hqYX_nn : 0 ≤ᵐ[Measure.count.prod Measure.count] Function.uncurry qY_given_X :=
    Filter.Eventually.of_forall fun p ↦ by
      dsimp [Function.uncurry, qY_given_X]; split_ifs <;> norm_num
  have hprobX : IsProbabilityMeasure μX := isProbabilityMeasure_count_withDensity_half
  have hprobU : IsProbabilityMeasure μU := isProbabilityMeasure_count_withDensity_half
  have hprobXY : IsProbabilityMeasure μXY := ⟨by
    dsimp only [μXY]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun p : Fin 2 × Fin 2 ↦ qX p.1 * qY_given_X p.1 p.2)
        (Measure.count.prod Measure.count) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by dsimp [qX, qY_given_X]; split_ifs <;> norm_num)
    have hnn : 0 ≤ᵐ[Measure.count.prod Measure.count]
        (fun p : Fin 2 × Fin 2 ↦ qX p.1 * qY_given_X p.1 p.2) :=
      Filter.Eventually.of_forall fun p ↦ by dsimp [qX, qY_given_X]; split_ifs <;> norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_prod _ hint]
    simp_rw [integral_count]; simp only [Fin.sum_univ_two, qX, qY_given_X]; norm_num⟩
  let K : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ := fun z₁ z₂ ↦ if z₁ = z₂ then 1 else 0
  let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator finTwoProd_kronecker_psd⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
  have hsep : TopologicalSpace.SeparableSpace H := finTwoProd_kronecker_separableSpace
  let _ : MeasurableSpace H := borel H
  have hborel : BorelSpace H := ⟨rfl⟩
  have hsec : SecondCountableTopology H := inferInstance
  have hker_eq (z₁ z₂ : Fin 2 × Fin 2) :
      RKHS.scalarKernel H z₁ z₂ = if z₁ = z₂ then (1 : ℝ) else 0 := by
    rw [RKHS.scalarKernel_def, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply]; simp [K]
  let e : (Fin 2 × Fin 2) → H := RKHS.scalarKerVec H
  have hf_expand (f : H) : f = ∑ z : Fin 2 × Fin 2, f z • e z := by
    ext p; symm
    rw [← RKHS.eval_apply (H := H) p, map_sum]
    simp_rw [map_smul, RKHS.eval_apply, smul_eq_mul, e, RKHS.scalarKerVec_apply, hker_eq]
    simp [Finset.sum_ite_eq]
  have hbound : ∀ z : Fin 2 × Fin 2, RKHS.scalarKernel H z z ≤ (1 : ℝ) ^ 2 :=
    fun z ↦ by simp [hker_eq z z]
  have hker_meas : Measurable (RKHS.scalarKerVec H) := measurable_of_countable _
  have hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 2 × Fin 2 ↦ f z) (μX.prod μU) :=
    fun f ↦ (measurable_of_countable _).aestronglyMeasurable
  have hfStar : MemLp (Function.uncurry qY_given_X) 2 (μX.prod μU) :=
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp [Function.uncurry, qY_given_X]; split_ifs <;> norm_num)
  let I_k := RKHS.inclusionL2 H (μX.prod μU) zero_le_one hbound hmeas
  let L_H := RKHS.integralOpH H (μX.prod μU) zero_le_one hbound hmeas
  let fH : H := ∑ z : Fin 2 × Fin 2, qY_given_X z.1 z.2 • e z
  have hfH_eval (p : Fin 2 × Fin 2) : fH p = qY_given_X p.1 p.2 := by
    dsimp only [fH]; rw [← RKHS.eval_apply (H := H) p, map_sum]
    simp_rw [map_smul, RKHS.eval_apply, smul_eq_mul, e, RKHS.scalarKerVec_apply, hker_eq]
    simp [Finset.sum_ite_eq]
  have hfH_ne : fH ≠ 0 := by
    intro h0; have hval := hfH_eval (0, 0)
    rw [h0, RKHS.coe_zero, Pi.zero_apply] at hval; norm_num [qY_given_X] at hval
  have hIk_fH : I_k fH = hfStar.toLp (Function.uncurry qY_given_X) := Lp.ext <| by
    filter_upwards [RKHS.inclusionL2_coeFn (H := H) zero_le_one hbound hmeas fH,
      hfStar.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, hfH_eval, Function.uncurry_apply_pair]
  have hmin : ∀ f : H,
      discrepancyZ I_k (hfStar.toLp (Function.uncurry qY_given_X)) fH ≤
        discrepancyZ I_k (hfStar.toLp (Function.uncurry qY_given_X)) f := fun f ↦ by
    simp [discrepancyZ_apply, hIk_fH]
  have hL_eq : L_H = (1 / 4 : ℝ) • (1 : H →L[ℝ] H) := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    obtain ⟨hXU_meas, hXU_nn⟩ := prod_density_aemeasurable_nonneg hqX_meas hqX_nn
      (qY := fun _ u ↦ qU u) hqU_meas.aemeasurable.comp_snd
      (Measure.quasiMeasurePreserving_snd.ae hqU_nn)
    rw [RKHS.inner_integralOpH, prod_withDensity_ofReal hqX_meas hqX_nn hqU_meas.aemeasurable,
      TauCeti.Probability.integral_withDensity_ofReal hXU_meas hXU_nn]
    have hint : Integrable (fun p : Fin 2 × Fin 2 ↦ (qX p.1 * qU p.2) • (f p * g p))
        (Measure.count.prod Measure.count) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
        ((∑ z : Fin 2 × Fin 2, |f z|) * (∑ z : Fin 2 × Fin 2, |g z|))
        (Filter.Eventually.of_forall fun p ↦ by
          have hf_le := Finset.single_le_sum (fun z _ ↦ abs_nonneg (f z)) (Finset.mem_univ p)
          have hg_le := Finset.single_le_sum (fun z _ ↦ abs_nonneg (g z)) (Finset.mem_univ p)
          have hfg := mul_le_mul hf_le hg_le (abs_nonneg _)
            (Finset.sum_nonneg fun z _ ↦ abs_nonneg (f z))
          have hnn : 0 ≤ |f p| * |g p| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          dsimp only [qX, qU]; rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul]; norm_num
          linarith)
    rw [integral_prod _ hint]; simp_rw [integral_count]
    have hinner : ⟪f, g⟫_ℝ = ∑ z : Fin 2 × Fin 2, f z * g z := by
      conv_lhs => rw [hf_expand f]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [real_inner_smul_left, RKHS.inner_scalarKerVec_left]
    rw [smul_apply, one_apply_eq_self, real_inner_smul_left, hinner]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, qX, qU, smul_eq_mul]; ring
  have hL_fH : L_H fH = (1 / 4 : ℝ) • fH := by rw [hL_eq, smul_apply, one_apply_eq_self]
  have hsrc : HasHolderSourceCond L_H (1 / 2) fH := by
    rw [hasHolderSourceCond_iff]
    refine ⟨by norm_num, (2 : ℝ) • fH, ?_⟩
    have hL_nn : 0 ≤ L_H := RKHS.nonneg_integralOpH zero_le_one hbound hmeas
    have hL_c : IsCompactOperator L_H :=
      RKHS.isCompactOperator_integralOpH zero_le_one hbound hker_meas.aemeasurable hmeas
    have hrpow_fH : (L_H ^ (1 / 2 : ℝ)) fH = ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) • fH := by
      rw [← ContinuousLinearMap.compactFunCalc_rpow hL_c hL_nn (r := 1 / 2) (by norm_num)]
      exact ContinuousLinearMap.compactFunCalc_apply_of_apply_eq_smul hL_c hL_nn.isSelfAdjoint
        _ _ hL_fH
    have hquarter : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [map_smul, hrpow_fH, hquarter, smul_smul]; norm_num
  have hreg : IsRegulariser 1 tikhonovFilter 1 1 1 := isRegulariser_tikhonov 1
  have hqual : HasQualification 1 tikhonovFilter 1 1 :=
    hasQualification_tikhonov 1 zero_lt_one le_rfl
  have hqU_bd : ∀ u : Fin 2, |qU u| ≤ (1 / 2 : ℝ) := fun _ ↦ by norm_num [qU]
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ :=
    cde_grs_convergence_rates_of_one_le_kappa (νX := Measure.count) (νY := Measure.count)
      (H := H) (le_refl 1) hqU_bd hbound hker_meas hmeas hfStar hmin hsrc hreg hqual
      (hqX := hqX_meas) (hqX_nn := hqX_nn) (hqU_meas := hqU_meas) (hqU_nn := hqU_nn)
      (hqYX := hqYX_meas) (hqYX_nn := hqYX_nn)
  let n : ℕ := 2 ^ 38
  let η : ℝ := 1 / 2
  let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / ((1 / 2 : ℝ) + 1))
  let PX : Measure (Fin n → Fin 2) := Measure.pi fun _ : Fin n ↦ μX
  let PU : Measure (Fin n → Fin 2) := Measure.pi fun _ : Fin n ↦ μU
  let PXY : Measure (Fin n → Fin 2 × Fin 2) := Measure.pi fun _ : Fin n ↦ μXY
  let Ω := (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2 × Fin 2)
  let P : Measure Ω := PX.prod (PU.prod PXY)
  have hlam_val : lam = (2 : ℝ) ^ (-12 : ℤ) := by
    have hhalf : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-19 : ℤ) := by
      rw [show (n : ℝ) = (2 : ℝ) ^ (38 : ℤ) by dsimp only [n]; push_cast; norm_num,
        ← Real.rpow_intCast 2 38, ← Real.rpow_mul (by norm_num)]; norm_num [← Real.rpow_intCast]
    dsimp only [lam]
    rw [show (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-18 : ℤ) by
        rw [hhalf]; norm_num, ← Real.rpow_intCast 2 (-18), ← Real.rpow_mul (by norm_num)]
    norm_num [← Real.rpow_intCast]
  have hlam_cond : 6 * (1 : ℝ) ^ 2 * Real.log (4 / η) < lam ^ (-(1 / 2 : ℝ)) := by
    have hrhs : lam ^ (-(1 / 2 : ℝ)) = 64 := by
      rw [hlam_val, ← Real.rpow_intCast (2 : ℝ) (-12), ← Real.rpow_mul (by norm_num)]; norm_num
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])).trans_eq (Real.log_exp 1)
    have hlog8 : Real.log (4 / η) = 3 * Real.log 2 := by
      rw [show (4 / η : ℝ) = (2 : ℝ) ^ (3 : ℕ) by dsimp only [η]; norm_num, Real.log_pow]
      norm_num
    rw [hrhs, hlog8]; linarith
  have hmp_X : MeasurePreserving (Prod.fst : Ω → Fin n → Fin 2) P PX := measurePreserving_fst
  have hmp_U : MeasurePreserving (fun ω : Ω ↦ ω.2.1) P PU :=
    measurePreserving_fst.comp measurePreserving_snd
  have hmp_V : MeasurePreserving (fun ω : Ω ↦ ω.2.2) P PXY :=
    measurePreserving_snd.comp measurePreserving_snd
  have hX_law : ∀ i : Fin n, P.map (fun ω : Ω ↦ ω.1 i) = μX := fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μX) i).comp hmp_X).map_eq
  have hU_law : ∀ j : Fin n, P.map (fun ω : Ω ↦ ω.2.1 j) = μU := fun j ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μU) j).comp hmp_U).map_eq
  have hV_law : ∀ i : Fin n, P.map (fun ω : Ω ↦ ω.2.2 i) = μXY := fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μXY) i).comp hmp_V).map_eq
  have hfst_snd : IndepFun (Prod.fst : Ω → Fin n → Fin 2)
      (Prod.snd : Ω → (Fin n → Fin 2) × (Fin n → Fin 2 × Fin 2)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht; dsimp only [P]
    rw [← Set.prod_eq, ← Set.prod_univ, ← Set.univ_prod,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [measure_univ]
  have hconc := hmain (Ω := Ω) (P := P) (n := n) (m := n) (by positivity) (by positivity)
    (X := fun i ω ↦ ω.1 i) (U := fun j ω ↦ ω.2.1 j)
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun j ↦ (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    (iIndepFun_of_measurePreserving_pi measurable_fst hmp_X hX_law) hX_law
    (iIndepFun_of_measurePreserving_pi (measurable_fst.comp measurable_snd) hmp_U hU_law) hU_law
    (hfst_snd.comp measurable_id measurable_fst)
    (V := fun i ω ↦ ω.2.2 i)
    (fun i ↦ (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    (iIndepFun_of_measurePreserving_pi (measurable_snd.comp measurable_snd) hmp_V hV_law) hV_law
    (η := η) (by norm_num) (by norm_num) hlam_cond
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, borel H, hborel, hsec,
    hprobX, hprobU, hprobXY, hbound, hmeas, hfStar, fH, C1, C2,
    fun x ↦ by fin_cases x <;> simp [Fin.sum_univ_two, qY_given_X] <;> norm_num,
    by norm_num [qY_given_X], hfH_ne, hC1, hC2, hqU_bd, hker_meas, hmin, hsrc, hreg, hqual,
    hlam_cond, ?_⟩
  exact hconc.trans (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨h1 (by norm_num), h2 (by norm_num)⟩)

end CDEWitness

/-! ### 4. Appendix A.1: Two-Estimator Variance Analysis -/

section TwoEstimatorsVariance

/-- Product-grid Monte Carlo estimator
`θ₁(ω) = (n * nU)⁻¹ * ∑ i : Fin n, ∑ j : Fin nU, g (X i ω, U j ω)`
(`paper_CDE.tex`, Appendix A.1, line 1258). -/
def theta1 {Ω 𝒳 𝒰 : Type*} {n nU : ℕ} (g : 𝒳 × 𝒰 → ℝ)
    (X : Fin n → Ω → 𝒳) (U : Fin nU → Ω → 𝒰) (ω : Ω) : ℝ :=
  ((n : ℝ) * (nU : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin nU, g (X i ω, U j ω)

/-- Unapplied unfolding formula for `theta1`. -/
theorem theta1_def {Ω 𝒳 𝒰 : Type*} {n nU : ℕ} (g : 𝒳 × 𝒰 → ℝ)
    (X : Fin n → Ω → 𝒳) (U : Fin nU → Ω → 𝒰) :
    theta1 g X U = fun ω ↦
      ((n : ℝ) * (nU : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin nU, g (X i ω, U j ω) := by rfl

/-- Pointwise evaluation of `theta1`. -/
@[simp, grind =]
theorem theta1_apply {Ω 𝒳 𝒰 : Type*} {n nU : ℕ} (g : 𝒳 × 𝒰 → ℝ)
    (X : Fin n → Ω → 𝒳) (U : Fin nU → Ω → 𝒰) (ω : Ω) :
    theta1 g X U ω =
      ((n : ℝ) * (nU : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin nU, g (X i ω, U j ω) := by rfl

/-- Paired-sample Monte Carlo estimator
`θ₂(ω) = n⁻¹ * ∑ i : Fin n, g (X i ω, U' i ω)`
(`paper_CDE.tex`, Appendix A.1, line 1258). -/
def theta2 {Ω 𝒳 𝒰 : Type*} {n : ℕ} (g : 𝒳 × 𝒰 → ℝ)
    (X : Fin n → Ω → 𝒳) (U' : Fin n → Ω → 𝒰) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω, U' i ω)

/-- Unapplied unfolding formula for `theta2`. -/
theorem theta2_def {Ω 𝒳 𝒰 : Type*} {n : ℕ} (g : 𝒳 × 𝒰 → ℝ)
    (X : Fin n → Ω → 𝒳) (U' : Fin n → Ω → 𝒰) :
    theta2 g X U' = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω, U' i ω) := by rfl

/-- Pointwise evaluation of `theta2`. -/
@[simp, grind =]
theorem theta2_apply {Ω 𝒳 𝒰 : Type*} {n : ℕ} (g : 𝒳 × 𝒰 → ℝ)
    (X : Fin n → Ω → 𝒳) (U' : Fin n → Ω → 𝒰) (ω : Ω) :
    theta2 g X U' ω = (n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω, U' i ω) := by rfl

private lemma memLp_of_measurable_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hbd : ∀ a, |f a| ≤ M)
    (p : ℝ≥0∞) : MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hbd a)

private lemma integrable_of_measurable_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hbd : ∀ a, |f a| ≤ M) :
    Integrable f μ :=
  memLp_one_iff_integrable.mp (memLp_of_measurable_abs_le hf hbd 1)

private lemma map_prodMk_eq_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → α} {g : Ω → β}
    {μ : Measure α} {ν : Measure β} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g P) (hμ : P.map f = μ) (hν : P.map g = ν) :
    P.map (fun ω ↦ (f ω, g ω)) = μ.prod ν := by
  rw [hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable, hμ, hν]

private lemma abs_inv_card_mul_sum_le {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {M : ℝ}
    (hbd : ∀ j : Fin n, |f j| ≤ M) :
    |(n : ℝ)⁻¹ * ∑ j : Fin n, f j| ≤ |M| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * |∑ j : Fin n, f j|
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |f j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, |M| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ (hbd j).trans (le_abs_self M)) (inv_nonneg.mpr hn_pos.le)
    _ = |M| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]

private lemma integral_prod_pi_eval {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    [IsProbabilityMeasure μX] [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    {nU : ℕ} {h : 𝒳 × 𝒰 → ℝ} (hh : Measurable h) (j : Fin nU) :
    ∫ p : 𝒳 × (Fin nU → 𝒰), h (p.1, p.2 j) ∂(μX.prod (Measure.pi fun _ : Fin nU ↦ μU)) =
      ∫ q, h q ∂(μX.prod μU) := by
  have hmp : MeasurePreserving (fun p : 𝒳 × (Fin nU → 𝒰) ↦ (p.1, p.2 j))
      (μX.prod (Measure.pi fun _ : Fin nU ↦ μU)) (μX.prod μU) :=
    (MeasurePreserving.id μX).prod (measurePreserving_eval (fun _ : Fin nU ↦ μU) j)
  have hmap := integral_map hmp.measurable.aemeasurable hh.aestronglyMeasurable
    (μ := μX.prod (Measure.pi fun _ : Fin nU ↦ μU))
  rw [hmp.map_eq] at hmap; exact hmap.symm

private lemma indepFun_of_map {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} {φ : Ω → α} (hφ : Measurable φ)
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g (P.map φ)) :
    IndepFun (f ∘ φ) (g ∘ φ) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  have h1 : (f ∘ φ) ⁻¹' s ∩ (g ∘ φ) ⁻¹' t = φ ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  rw [h1, ← Measure.map_apply hφ ((hf hs).inter (hg ht)), hind s t hs ht,
    Measure.map_apply hφ (hf hs), Measure.map_apply hφ (hg ht)]
  rfl

private lemma indepFun_prod_swap {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    IndepFun (fun p : (α₁ × α₂) × (β₁ × β₂) ↦ (p.1.1, p.2.1))
      (fun p : (α₁ × α₂) × (β₁ × β₂) ↦ (p.1.2, p.2.2))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : Measurable (fun p : (α₁ × α₂) × (β₁ × β₂) ↦ (p.1.1, p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have h2 : Measurable (fun p : (α₁ × α₂) × (β₁ × β₂) ↦ (p.1.2, p.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  set A : Set ((α₁ × α₂) × (β₁ × β₂)) :=
    (fun p ↦ (p.1.1, p.2.1)) ⁻¹' s ∩ (fun p ↦ (p.1.2, p.2.2)) ⁻¹' t
  have hA : MeasurableSet A := (h1 hs).inter (h2 ht)
  have hslice (x : α₁ × α₂) : Prod.mk x ⁻¹' A = (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := by
    ext ⟨u₁, u₂⟩; simp [A]
  have hφ₁ : Measurable (fun x₁ : α₁ ↦ ν₁ (Prod.mk x₁ ⁻¹' s)) := measurable_measure_prodMk_left hs
  have hφ₂ : Measurable (fun x₂ : α₂ ↦ ν₂ (Prod.mk x₂ ⁻¹' t)) := measurable_measure_prodMk_left ht
  have hφ₁' : Measurable (fun x : α₁ × α₂ ↦ ν₁ (Prod.mk x.1 ⁻¹' s)) := hφ₁.comp measurable_fst
  have hφ₂' : Measurable (fun x : α₁ × α₂ ↦ ν₂ (Prod.mk x.2 ⁻¹' t)) := hφ₂.comp measurable_snd
  have hφ_prod : Measurable (fun x : α₁ × α₂ ↦ ν₁ (Prod.mk x.1 ⁻¹' s) * ν₂ (Prod.mk x.2 ⁻¹' t)) :=
    hφ₁'.mul hφ₂'
  rw [Measure.prod_apply hA]
  simp_rw [hslice, Measure.prod_prod]
  rw [lintegral_prod _ hφ_prod.aemeasurable]
  simp_rw [lintegral_const_mul _ hφ₂, lintegral_mul_const _ hφ₁]
  rw [← Measure.prod_apply hs, ← Measure.prod_apply ht]
  have hpre₁ : ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((fun p ↦ (p.1.1, p.2.1)) ⁻¹' s) =
      (μ₁.prod ν₁) s := by
    rw [Measure.prod_apply (h1 hs)]
    have hsl (x : α₁ × α₂) :
        Prod.mk x ⁻¹' ((fun p : (α₁ × α₂) × (β₁ × β₂) ↦ (p.1.1, p.2.1)) ⁻¹' s) =
          (Prod.mk x.1 ⁻¹' s) ×ˢ Set.univ := by ext ⟨u₁, u₂⟩; simp
    simp_rw [hsl, Measure.prod_prod, measure_univ, mul_one]
    rw [lintegral_prod _ hφ₁'.aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one]
    rw [Measure.prod_apply hs]
  have hpre₂ : ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((fun p ↦ (p.1.2, p.2.2)) ⁻¹' t) =
      (μ₂.prod ν₂) t := by
    rw [Measure.prod_apply (h2 ht)]
    have hsl (x : α₁ × α₂) :
        Prod.mk x ⁻¹' ((fun p : (α₁ × α₂) × (β₁ × β₂) ↦ (p.1.2, p.2.2)) ⁻¹' t) =
          Set.univ ×ˢ (Prod.mk x.2 ⁻¹' t) := by ext ⟨u₁, u₂⟩; simp
    simp_rw [hsl, Measure.prod_prod, measure_univ, one_mul]
    rw [lintegral_prod _ hφ₂'.aemeasurable]
    simp_rw [lintegral_const]
    rw [measure_univ, mul_one, Measure.prod_apply ht]
  rw [hpre₁, hpre₂]

/-- Unbiasedness of `theta1` (`paper_CDE.tex`, Appendix A.1):
`E[θ₁] = E[g(X, U)]`. -/
theorem expectation_theta1_eq {Ω 𝒳 𝒰 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    [MeasurableSpace 𝒰] {μU : Measure 𝒰}
    {n nU : ℕ} (hn : 0 < n) (hnU : 0 < nU)
    {g : 𝒳 × 𝒰 → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M)
    {X : Fin n → Ω → 𝒳} {U : Fin nU → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_law : ∀ i, P.map (X i) = μX) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P) :
    ∫ ω, theta1 g X U ω ∂P = ∫ p, g p ∂(μX.prod μU) := by
  have hint_ij (i : Fin n) (j : Fin nU) : Integrable (fun ω ↦ g (X i ω, U j ω)) P :=
    integrable_of_measurable_abs_le (hg_meas.comp ((hX_meas i).prodMk (hU_meas j)))
      fun ω ↦ hg_bd _
  have hexp_ij (i : Fin n) (j : Fin nU) :
      ∫ ω, g (X i ω, U j ω) ∂P = ∫ p, g p ∂(μX.prod μU) := by
    have hmap := integral_map ((hX_meas i).prodMk (hU_meas j)).aemeasurable
      hg_meas.aestronglyMeasurable (μ := P)
    rw [map_prodMk_eq_of_indepFun (hX_meas i) (hU_meas j)
      (hXU_indep.comp (measurable_pi_apply i) (measurable_pi_apply j))
      (hX_law i) (hU_law j)] at hmap
    exact hmap.symm
  simp_rw [theta1_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, hexp_ij]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', Nat.cast_ne_zero.mpr hnU.ne']

/-- Unbiasedness of `theta2` (`paper_CDE.tex`, Appendix A.1):
`E[θ₂] = E[g(X, U)]`. -/
theorem expectation_theta2_eq {Ω 𝒳 𝒰 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    [MeasurableSpace 𝒰] {μU : Measure 𝒰}
    {n : ℕ} (hn : 0 < n)
    {g : 𝒳 × 𝒰 → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M)
    {X : Fin n → Ω → 𝒳} {U' : Fin n → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU'_meas : ∀ i, Measurable (U' i))
    (hX_law : ∀ i, P.map (X i) = μX) (hU'_law : ∀ i, P.map (U' i) = μU)
    (hXU'_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ U' i ω) P) :
    ∫ ω, theta2 g X U' ω ∂P = ∫ p, g p ∂(μX.prod μU) := by
  have hint_i (i : Fin n) : Integrable (fun ω ↦ g (X i ω, U' i ω)) P :=
    integrable_of_measurable_abs_le (hg_meas.comp ((hX_meas i).prodMk (hU'_meas i)))
      fun ω ↦ hg_bd _
  have hexp_i (i : Fin n) : ∫ ω, g (X i ω, U' i ω) ∂P = ∫ p, g p ∂(μX.prod μU) := by
    have hmap := integral_map ((hX_meas i).prodMk (hU'_meas i)).aemeasurable
      hg_meas.aestronglyMeasurable (μ := P)
    rw [map_prodMk_eq_of_indepFun (hX_meas i) (hU'_meas i)
      (hXU'_indep.comp (measurable_pi_apply i) (measurable_pi_apply i))
      (hX_law i) (hU'_law i)] at hmap
    exact hmap.symm
  simp_rw [theta2_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [hexp_i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Variance of the paired estimator `theta2` (`paper_CDE.tex`, Appendix A.1, line 1265):
`Var[θ₂] = n⁻¹ * Var[g(X, U)]`. -/
theorem variance_theta2_eq {Ω 𝒳 𝒰 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳} [IsProbabilityMeasure μX]
    [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    {n : ℕ} (hn : 0 < n)
    {g : 𝒳 × 𝒰 → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M)
    {X : Fin n → Ω → 𝒳} {U' : Fin n → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU'_meas : ∀ i, Measurable (U' i))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU'_indep : iIndepFun U' P) (hU'_law : ∀ i, P.map (U' i) = μU)
    (hXU'_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ U' i ω) P) :
    Var[theta2 g X U'; P] = (n : ℝ)⁻¹ * Var[g; μX.prod μU] := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ g (X i ω, U' i ω)
  have hY_meas (i : Fin n) : Measurable (Y i) :=
    hg_meas.comp ((hX_meas i).prodMk (hU'_meas i))
  have hY_mem (i : Fin n) : MemLp (Y i) 2 P :=
    memLp_of_measurable_abs_le (hY_meas i) (fun ω ↦ hg_bd _) 2
  have hvar_i (i : Fin n) : Var[Y i; P] = Var[g; μX.prod μU] := by
    have hmap := variance_map (μ := P) hg_meas.aemeasurable
      ((hX_meas i).prodMk (hU'_meas i)).aemeasurable
    rw [map_prodMk_eq_of_indepFun (hX_meas i) (hU'_meas i)
      (hXU'_indep.comp (measurable_pi_apply i) (measurable_pi_apply i))
      (hX_law i) (hU'_law i)] at hmap
    exact hmap.symm
  have hcov_ne {i k : Fin n} (hik : i ≠ k) : cov[Y i, Y k; P] = 0 := by
    have h4_law : P.map (fun ω ↦ ((X i ω, X k ω), (U' i ω, U' k ω))) =
        (μX.prod μX).prod (μU.prod μU) :=
      map_prodMk_eq_of_indepFun
        ((hX_meas i).prodMk (hX_meas k)) ((hU'_meas i).prodMk (hU'_meas k))
        (hXU'_indep.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
          ((measurable_pi_apply i).prodMk (measurable_pi_apply k)))
        (map_prodMk_eq_of_indepFun (hX_meas i) (hX_meas k) (hX_indep.indepFun hik)
          (hX_law i) (hX_law k))
        (map_prodMk_eq_of_indepFun (hU'_meas i) (hU'_meas k) (hU'_indep.indepFun hik)
          (hU'_law i) (hU'_law k))
    have hswap : IndepFun (fun p : (𝒳 × 𝒳) × (𝒰 × 𝒰) ↦ (p.1.1, p.2.1))
        (fun p : (𝒳 × 𝒳) × (𝒰 × 𝒰) ↦ (p.1.2, p.2.2))
        (P.map (fun ω ↦ ((X i ω, X k ω), (U' i ω, U' k ω)))) := by
      rw [h4_law]; exact indepFun_prod_swap μX μX μU μU
    have h_ind_pairs :
        IndepFun (fun ω ↦ (X i ω, U' i ω)) (fun ω ↦ (X k ω, U' k ω)) P :=
      indepFun_of_map (((hX_meas i).prodMk (hX_meas k)).prodMk
          ((hU'_meas i).prodMk (hU'_meas k)))
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        hswap
    exact (h_ind_pairs.comp hg_meas hg_meas).covariance_eq_zero (hY_mem i) (hY_mem k)
  rw [theta2_def, variance_const_mul, variance_fun_sum hY_mem]
  have hsum_k (i : Fin n) : ∑ k : Fin n, cov[Y i, Y k; P] = Var[g; μX.prod μU] := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ hcov_ne hki.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      covariance_self (hY_meas i).aemeasurable, hvar_i i]
  simp_rw [hsum_k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Exact variance decomposition for the product-grid estimator `theta1`
(`paper_CDE.tex`, Appendix A.1, lines 1261–1264):
`Var[θ₁] = n⁻¹ (E[|nU⁻¹ ∑ j, g(X, U_j)|²] - E[g(X, U)]²) + (n-1)/(n nU) Cov[g(X,U), g(X',U)]`.
-/
theorem variance_theta1_eq {Ω 𝒳 𝒰 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳} [IsProbabilityMeasure μX]
    [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    {n nU : ℕ} (hn : 0 < n) (hnU : 0 < nU)
    {g : 𝒳 × 𝒰 → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M)
    {X : Fin n → Ω → 𝒳} {U : Fin nU → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU_indep : iIndepFun U P) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P) :
    Var[theta1 g X U; P] =
      (n : ℝ)⁻¹ *
          ((∫ p : 𝒳 × (Fin nU → 𝒰),
              ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2
                ∂(μX.prod (Measure.pi fun _ : Fin nU ↦ μU))) -
            (∫ q, g q ∂(μX.prod μU)) ^ 2) +
        ((n : ℝ) - 1) / ((n : ℝ) * (nU : ℝ)) *
          cov[fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.1, p.2),
            fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.2, p.2); (μX.prod μX).prod μU] := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnU_ne : (nU : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnU.ne'
  let A : Fin n → Ω → ℝ := fun i ω ↦ (nU : ℝ)⁻¹ * ∑ j : Fin nU, g (X i ω, U j ω)
  have hA_meas (i : Fin n) : Measurable (A i) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      hg_meas.comp ((hX_meas i).prodMk (hU_meas j))).const_mul (nU : ℝ)⁻¹
  have hA_mem (i : Fin n) : MemLp (A i) 2 P :=
    memLp_of_measurable_abs_le (hA_meas i)
      (fun ω ↦ abs_inv_card_mul_sum_le hnU fun j ↦ hg_bd _) 2
  have htheta1_eq : theta1 g X U = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, A i ω := by
    ext ω; simp only [theta1_apply, A, ← Finset.mul_sum, mul_inv, mul_assoc]
  let PU : Measure (Fin nU → 𝒰) := Measure.pi fun _ : Fin nU ↦ μU
  have hU_vec_meas : Measurable (fun ω : Ω ↦ fun j : Fin nU ↦ U j ω) := Measurable.of_eval hU_meas
  have hU_vec_law : P.map (fun ω : Ω ↦ fun j : Fin nU ↦ U j ω) = PU := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hU_meas j).aemeasurable).mp hU_indep]
    simp_rw [hU_law]; rfl
  let φ : 𝒳 × (Fin nU → 𝒰) → ℝ := fun p ↦ (nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)
  have hφ_meas : Measurable φ :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      hg_meas.comp (measurable_fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd))).const_mul (nU : ℝ)⁻¹
  have hφ_mem : MemLp φ 2 (μX.prod PU) :=
    memLp_of_measurable_abs_le hφ_meas
      (fun p ↦ abs_inv_card_mul_sum_le hnU fun j ↦ hg_bd _) 2
  have hdiag (i : Fin n) :
      cov[A i, A i; P] =
        (∫ p : 𝒳 × (Fin nU → 𝒰),
            ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2 ∂(μX.prod PU)) -
          (∫ q, g q ∂(μX.prod μU)) ^ 2 := by
    rw [covariance_self (hA_meas i).aemeasurable]
    have hXi_law := map_prodMk_eq_of_indepFun (hX_meas i) hU_vec_meas
      (hXU_indep.comp (measurable_pi_apply i) measurable_id) (hX_law i) hU_vec_law
    have hA_eq : A i = φ ∘ (fun ω ↦ (X i ω, fun j ↦ U j ω)) := rfl
    rw [hA_eq, ← variance_map hφ_meas.aemeasurable
      ((hX_meas i).prodMk hU_vec_meas).aemeasurable, hXi_law, variance_eq_sub hφ_mem]
    have hexp_φ : ∫ p, φ p ∂(μX.prod PU) = ∫ q, g q ∂(μX.prod μU) := by
      dsimp only [φ]
      have hint_j (j : Fin nU) : Integrable (fun p : 𝒳 × (Fin nU → 𝒰) ↦ g (p.1, p.2 j))
          (μX.prod PU) :=
        integrable_of_measurable_abs_le
          (hg_meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
          fun p ↦ hg_bd _
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      dsimp only [PU]
      simp_rw [integral_prod_pi_eval hg_meas]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnU_ne]
    rw [hexp_φ]; simp only [Pi.pow_apply, φ]
  set C_cov : ℝ :=
    cov[fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.1, p.2),
      fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.2, p.2); (μX.prod μX).prod μU]
  have hoff {i k : Fin n} (hik : i ≠ k) : cov[A i, A k; P] = (nU : ℝ)⁻¹ * C_cov := by
    let Y_i : Fin nU → Ω → ℝ := fun j ω ↦ g (X i ω, U j ω)
    let Y_k : Fin nU → Ω → ℝ := fun l ω ↦ g (X k ω, U l ω)
    have hYi_mem (j : Fin nU) : MemLp (Y_i j) 2 P :=
      memLp_of_measurable_abs_le (hg_meas.comp ((hX_meas i).prodMk (hU_meas j)))
        (fun ω ↦ hg_bd _) 2
    have hYk_mem (l : Fin nU) : MemLp (Y_k l) 2 P :=
      memLp_of_measurable_abs_le (hg_meas.comp ((hX_meas k).prodMk (hU_meas l)))
        (fun ω ↦ hg_bd _) 2
    have hX_ik := map_prodMk_eq_of_indepFun (hX_meas i) (hX_meas k) (hX_indep.indepFun hik)
      (hX_law i) (hX_law k)
    have hcov_jl (j l : Fin nU) : cov[Y_i j, Y_k l; P] = if j = l then C_cov else 0 := by
      by_cases hjl : j = l
      · subst hjl; simp only [ite_true]
        have h3_law := map_prodMk_eq_of_indepFun ((hX_meas i).prodMk (hX_meas k)) (hU_meas j)
          (hXU_indep.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
            (measurable_pi_apply j)) hX_ik (hU_law j)
        have hcmap := covariance_map_fun (μ := P)
          (X := fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.1, p.2))
          (Y := fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.2, p.2))
          (Z := fun ω ↦ ((X i ω, X k ω), U j ω))
          (by rw [h3_law]; exact (hg_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable)
          (by rw [h3_law]; exact (hg_meas.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable)
          (((hX_meas i).prodMk (hX_meas k)).prodMk (hU_meas j)).aemeasurable
        rw [h3_law] at hcmap; exact hcmap.symm
      · simp only [hjl, ite_false]
        have h4_law : P.map (fun ω ↦ ((X i ω, X k ω), (U j ω, U l ω))) =
            (μX.prod μX).prod (μU.prod μU) :=
          map_prodMk_eq_of_indepFun
            ((hX_meas i).prodMk (hX_meas k)) ((hU_meas j).prodMk (hU_meas l))
            (hXU_indep.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
              ((measurable_pi_apply j).prodMk (measurable_pi_apply l))) hX_ik
            (map_prodMk_eq_of_indepFun (hU_meas j) (hU_meas l) (hU_indep.indepFun hjl)
              (hU_law j) (hU_law l))
        have hswap : IndepFun (fun p : (𝒳 × 𝒳) × (𝒰 × 𝒰) ↦ (p.1.1, p.2.1))
            (fun p : (𝒳 × 𝒳) × (𝒰 × 𝒰) ↦ (p.1.2, p.2.2))
            (P.map (fun ω ↦ ((X i ω, X k ω), (U j ω, U l ω)))) := by
          rw [h4_law]; exact indepFun_prod_swap μX μX μU μU
        have h_ind_pairs :
            IndepFun (fun ω ↦ (X i ω, U j ω)) (fun ω ↦ (X k ω, U l ω)) P :=
          indepFun_of_map (((hX_meas i).prodMk (hX_meas k)).prodMk
              ((hU_meas j).prodMk (hU_meas l)))
            ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
            hswap
        exact (h_ind_pairs.comp hg_meas hg_meas).covariance_eq_zero (hYi_mem j) (hYk_mem l)
    have hAi_fun : A i = fun ω ↦ (nU : ℝ)⁻¹ * ∑ j : Fin nU, Y_i j ω := rfl
    have hAk_fun : A k = fun ω ↦ (nU : ℝ)⁻¹ * ∑ l : Fin nU, Y_k l ω := rfl
    rw [hAi_fun, hAk_fun, covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum hYi_mem hYk_mem]
    simp_rw [hcov_jl, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnU_ne]
  rw [htheta1_eq, variance_const_mul, variance_fun_sum hA_mem]
  set c₁ : ℝ :=
    (∫ p : 𝒳 × (Fin nU → 𝒰),
        ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2 ∂(μX.prod PU)) -
      (∫ q, g q ∂(μX.prod μU)) ^ 2
  set c₂ : ℝ := (nU : ℝ)⁻¹ * C_cov
  have hterm (i k : Fin n) : cov[A i, A k; P] = (if i = k then c₁ - c₂ else 0) + c₂ := by
    by_cases hik : i = k
    · subst hik; simp [hdiag i, c₁]
    · simp [hik, hoff hik, c₂]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [c₁, c₂]; field_simp [hn_ne, hnU_ne]; ring

/-- Jensen / Cauchy–Schwarz inequality showing the first term of `Var[θ₁]` is at most
`n⁻¹ * Var[g(X, U)]` (`paper_CDE.tex`, Appendix A.1, line 1265). -/
theorem variance_theta1_firstTerm_le_inv_mul_variance {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳]
    {μX : Measure 𝒳} [IsProbabilityMeasure μX] [MeasurableSpace 𝒰] {μU : Measure 𝒰}
    [IsProbabilityMeasure μU] {n nU : ℕ} (hn : 0 < n) (hnU : 0 < nU)
    {g : 𝒳 × 𝒰 → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M) :
    (n : ℝ)⁻¹ *
        ((∫ p : 𝒳 × (Fin nU → 𝒰),
            ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2
              ∂(μX.prod (Measure.pi fun _ : Fin nU ↦ μU))) -
          (∫ q, g q ∂(μX.prod μU)) ^ 2) ≤
      (n : ℝ)⁻¹ * Var[g; μX.prod μU] := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnU_pos : (0 : ℝ) < (nU : ℝ) := Nat.cast_pos.mpr hnU
  have hnU_ne : (nU : ℝ) ≠ 0 := hnU_pos.ne'
  let PU : Measure (Fin nU → 𝒰) := Measure.pi fun _ : Fin nU ↦ μU
  have hgsq : Measurable (fun q : 𝒳 × 𝒰 ↦ g q ^ 2) := hg_meas.pow_const 2
  have hpt (p : 𝒳 × (Fin nU → 𝒰)) :
      ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2 ≤
        (nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin nU)))
      (f := fun j ↦ g (p.1, p.2 j))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    rw [mul_pow]
    calc ((nU : ℝ)⁻¹) ^ 2 * (∑ j : Fin nU, g (p.1, p.2 j)) ^ 2
        ≤ ((nU : ℝ)⁻¹) ^ 2 * ((nU : ℝ) * ∑ j : Fin nU, g (p.1, p.2 j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j) ^ 2 := by field_simp [hnU_ne]
  have hint_lhs : Integrable
      (fun p : 𝒳 × (Fin nU → 𝒰) ↦ ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2)
      (μX.prod PU) :=
    integrable_of_measurable_abs_le
      (((Finset.measurable_sum Finset.univ fun j _ ↦
        hg_meas.comp (measurable_fst.prodMk
          ((measurable_pi_apply j).comp measurable_snd))).const_mul (nU : ℝ)⁻¹).pow_const 2)
      fun p ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq.mpr (by rw [abs_abs]; exact abs_inv_card_mul_sum_le hnU fun j ↦ hg_bd _)
  have hint_j (j : Fin nU) : Integrable (fun p : 𝒳 × (Fin nU → 𝒰) ↦ g (p.1, p.2 j) ^ 2)
      (μX.prod PU) :=
    integrable_of_measurable_abs_le
      (hgsq.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
      fun p ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr ((hg_bd _).trans (le_abs_self M))
  have hint_le :
      ∫ p : 𝒳 × (Fin nU → 𝒰), ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2 ∂(μX.prod PU) ≤
        ∫ q, g q ^ 2 ∂(μX.prod μU) := by
    calc ∫ p : 𝒳 × (Fin nU → 𝒰),
            ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2 ∂(μX.prod PU)
        ≤ ∫ p : 𝒳 × (Fin nU → 𝒰),
            (nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j) ^ 2 ∂(μX.prod PU) :=
          integral_mono hint_lhs
            ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul (nU : ℝ)⁻¹) hpt
      _ = (nU : ℝ)⁻¹ * ∑ j : Fin nU,
            ∫ p : 𝒳 × (Fin nU → 𝒰), g (p.1, p.2 j) ^ 2 ∂(μX.prod PU) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      _ = ∫ q, g q ^ 2 ∂(μX.prod μU) := by
          dsimp only [PU]
          simp_rw [integral_prod_pi_eval hgsq]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnU_ne]
  rw [variance_eq_sub (memLp_of_measurable_abs_le hg_meas hg_bd 2)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hint_le _) (inv_nonneg.mpr hn_pos.le)

/-- Comparison of the first variance term of `theta1` against `Var[theta2 g X U'; P]`
(`paper_CDE.tex`, Appendix A.1, line 1265). -/
theorem variance_theta1_firstTerm_le_variance_theta2 {Ω 𝒳 𝒰 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    [IsProbabilityMeasure μX] [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    {n nU : ℕ} (hn : 0 < n) (hnU : 0 < nU)
    {g : 𝒳 × 𝒰 → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M)
    {X : Fin n → Ω → 𝒳} {U' : Fin n → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU'_meas : ∀ i, Measurable (U' i))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU'_indep : iIndepFun U' P) (hU'_law : ∀ i, P.map (U' i) = μU)
    (hXU'_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ U' i ω) P) :
    (n : ℝ)⁻¹ *
        ((∫ p : 𝒳 × (Fin nU → 𝒰),
            ((nU : ℝ)⁻¹ * ∑ j : Fin nU, g (p.1, p.2 j)) ^ 2
              ∂(μX.prod (Measure.pi fun _ : Fin nU ↦ μU))) -
          (∫ q, g q ∂(μX.prod μU)) ^ 2) ≤
      Var[theta2 g X U'; P] :=
  (variance_theta1_firstTerm_le_inv_mul_variance hn hnU hg_meas hg_bd).trans_eq
    (variance_theta2_eq hn hg_meas hg_bd hX_meas hU'_meas hX_indep hX_law hU'_indep hU'_law
      hXU'_indep).symm

/-- Asymptotic vanishing of the cross-sample covariance term in `Var[θ₁]` as `nU → ∞`
(`paper_CDE.tex`, Appendix A.1, line 1265). -/
theorem tendsto_variance_theta1_covTerm_zero {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳]
    {μX : Measure 𝒳} [MeasurableSpace 𝒰] {μU : Measure 𝒰}
    (g : 𝒳 × 𝒰 → ℝ) (n : ℕ) :
    Filter.Tendsto
      (fun nU : ℕ ↦
        ((n : ℝ) - 1) / ((n : ℝ) * (nU : ℝ)) *
          cov[fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.1, p.2),
            fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.2, p.2); (μX.prod μX).prod μU])
      Filter.atTop (𝓝 0) := by
  set C : ℝ :=
    cov[fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.1, p.2),
      fun p : (𝒳 × 𝒳) × 𝒰 ↦ g (p.1.2, p.2); (μX.prod μX).prod μU]
  have heq :
      (fun nU : ℕ ↦ ((n : ℝ) - 1) / ((n : ℝ) * (nU : ℝ)) * C) =
        fun nU : ℕ ↦ (((n : ℝ) - 1) / (n : ℝ) * C) * (nU : ℝ)⁻¹ := by
    ext nU
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hnU : nU = 0
      · subst hnU; simp
      · field_simp [Nat.cast_ne_zero.mpr hn, Nat.cast_ne_zero.mpr hnU]
  rw [heq]
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
    (((n : ℝ) - 1) / (n : ℝ) * C)

end TwoEstimatorsVariance

end Papers.arxiv_2605_09717
