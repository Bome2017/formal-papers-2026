module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09449.SDPSqrtHolder

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two Afterimages and Two Exponents in Semidefinite Programming under ADMM

Complete formalization of the two-petal, two-exponent $2 \times 2$ positive semidefinite
slow-region construction under unit-step ADMM ($\sigma = \tau = 1$) from `arXiv:2609.09449v1`,
proved under standard Lean axioms:

1. **Reversed center and two-petal SDP family, standing assumptions, and parameter gaps**:
   cost family $C_\varepsilon = E_{22} + \varepsilon^2 E_{11}$, limit and frozen first-petal
   parameter $\bar{\theta} = \theta_\varepsilon^{\mathrm{p}, 1} = (\bar{\mathcal{A}}, 0, E_{22})$,
   moving center $\theta_\varepsilon^{\mathrm{c}} = (\bar{\mathcal{A}}, \varepsilon^3,
   C_\varepsilon)$, moving second petal $\theta_\varepsilon^{\mathrm{p}, 2} = (\bar{\mathcal{A}},
   0, C_\varepsilon)$, compact parameter domain `sdpTwoParamSet` satisfying `StandingAssumptions`
   and `HasConstantResidualDiff`, and exact perturbation gaps $\varepsilon^2 \sqrt{1 +
   \varepsilon^2} = \Theta(\varepsilon^2)$, $|\varepsilon|^3$, and $\varepsilon^2$.
2. **Three ADMM fixed-point carriers, proper-face collapse, and second-petal segment**:
   ray carrier $V_Z = \{\mathrm{diag}(t, -1) \mid t \ge 0\}$ with unique proper face $\{Q_0\}$,
   singleton center $V_\varepsilon^{\mathrm{c}} = \{Z_\varepsilon\}$ collapsing to $\{Q_0\}$ in the
   Painlevé–Kuratowski sense while remaining $\sqrt{3}\,\varepsilon + O(\varepsilon^2)$ off $V_Z$,
   dual PSD quadratic roots $y_\pm(\varepsilon)$ and interval characterization
   $y^2 \le \varepsilon^2 (1 + y) \iff y \in [y_-, y_+]$, exact KKT set and ADMM fixed-point
   segment $\{q(y) = -C_\varepsilon + y A_1 \mid y \in [y_-, y_+]\}$ of Frobenius length
   $\sqrt{3}\,\varepsilon\sqrt{\varepsilon^2 + 4}$, and primal decomposition
   $Z_\varepsilon = q(y_+) + X_\varepsilon$ with $\|X_\varepsilon\|_F / \varepsilon^2 \to 1 / 2$.
3. **State-free residual defects and constant carrier residuals**:
   $\delta_{\theta_\varepsilon^{\mathrm{c}}} - \delta_{\theta_\varepsilon^{\mathrm{p}, 1}} \equiv
   \tfrac{\varepsilon^3}{3} A_1 - \varepsilon^2 E_{11}$ of norm
   $\Delta_\varepsilon^1 = \varepsilon^2 \sqrt{1 + \varepsilon^2 / 3}$ and
   $\delta_{\theta_\varepsilon^{\mathrm{c}}} - \delta_{\theta_\varepsilon^{\mathrm{p}, 2}} \equiv
   \tfrac{\varepsilon^3}{3} A_1$ of norm $\Delta_\varepsilon^2 = \varepsilon^3 / \sqrt{3}$, yielding
   constant center residual norms and identically zero drift defects ($\mu_\varepsilon \equiv 0$) on
   both carriers.
4. **First afterimage slow region (`sdpTwoRegion1`) and exponent saturation**:
   strict monotonicity of $t \mapsto \|Q_t - Z_\varepsilon\|_F$ on $[0, \infty)$ for
   $\varepsilon \in (0, 1 / 2]$, exact vanishing modulus attained at the near trim $t =
   \varepsilon^\alpha$, tunable exponent $\rho_\varepsilon^1 / \varepsilon^{2 - \alpha} \to 1$
   ($\rho_\varepsilon^1 = \Theta(\varepsilon^{2 - \alpha})$, persistence horizon
   $N_\varepsilon = \Theta(\varepsilon^{\alpha - 2})$) for $\alpha \in [0, 1)$, and floor-induced
   $\Theta(\varepsilon)$ saturation with limits $\rho_\varepsilon^1 / \varepsilon \to 1 / 2$ at
   $\alpha = 1$ and $\rho_\varepsilon^1 / \varepsilon \to 1 / \sqrt{3}$ for $\alpha > 1$.
5. **Second afterimage slow region (`sdpTwoRegion2`) and two-carrier union**:
   exact quadratic identity $\|q(y) - Z_\varepsilon\|_F^2 = 3(y - y_+)^2 - 2(y - y_+)\varepsilon^3 +
   \|X_\varepsilon\|_F^2$, antitonicity on $(-\infty, y_+]$ placing the minimum distance
   $D_\varepsilon^2$ at $y = (1 - \eta) y_+$ with $D_\varepsilon^2 / \varepsilon \to \sqrt{3}\,
   \eta$, exact $\Theta(\varepsilon^2)$ modulus $\rho_\varepsilon^2 / \varepsilon^2 \to 1 / (3\eta)$
   and `IsAfterimageSlowRegionFamily` certification where both $\theta_\varepsilon^{\mathrm{c}}$ and
   $\theta_\varepsilon^{\mathrm{p}, 2}$ move, plus the union `sdpTwoRegion1 t₁ α ε ∪
   sdpTwoRegion2 η ε` with modulus $\max(\rho_\varepsilon^1, \rho_\varepsilon^2)$.

## Main declarations

- Data, regularity & gaps: `sdpTwoCost`, `sdpTwoLimitParam`, `sdpTwoCenterParam`,
  `sdpTwoPetal2Param`, `sdpTwoCenterParam_ne_limit`, `sdpTwoPetal2Param_ne_limit`,
  `norm_sdpTwoCenterParam_sub_limit`, `isTheta_norm_sdpTwoCenterParam_sub_limit`,
  `norm_sdpTwoCenterParam_sub_petal2`, `norm_sdpTwoPetal2Param_sub_limit`, `sdpTwoParamSet`,
  `isCompact_sdpTwoParamSet`, `standingAssumptions_sdpTwo`, `hasConstantResidualDiff_sdpTwo`,
  `isCenterFamily_sdpTwoCenterParam`, `isPetalFamily_sdpTwoPetal1`,
  `isPetalFamily_sdpTwoPetal2Param`.
- Carriers, proper face & Petal 2 segment: `sdpRayEndpoint`, `isProperFace_sdpCenterRay_endpoint`,
  `isProperFace_sdpCenterRay_iff`, `painleveKuratowskiTendsto_fixedPoints_sdpTwoCenterParam`,
  `sdpYMinus`, `sdpYMinus_sq`, `tendsto_sdpYMinus_div`, `sq_le_mul_one_add_iff_mem_Icc`,
  `kktSet_sdpTwoPetal2Param`, `paramTag_sdpTwoPetal2Param`, `sdpSegmentPoint`, `sdpPetal2Segment`,
  `fixedPoints_sdpTwoPetal2Param`, `norm_sdpSegmentPoint_endpoints_sub`,
  `tendsto_norm_sdpSegmentPoint_endpoints_div`, `sdpPetalPoint_eq_sdpSegmentPoint_add_primalOpt`,
  `norm_sdpPrimalOpt`, `tendsto_norm_sdpPrimalOpt_div_sq`.
- State-free defects & carrier residuals: `residualMap_sdpTwoCenter_sub_limit`,
  `norm_sdpTwoDefect1`, `norm_residualMap_sdpTwoCenter_of_mem_ray`,
  `norm_petal1DriftDefect_eq_zero`, `residualMap_sdpTwoCenter_sub_petal2`,
  `norm_sdpTwoDefect2_of_nonneg`, `norm_residualMap_sdpTwoCenter_of_mem_petal2Segment`,
  `norm_petal2DriftDefect_eq_zero`.
- Region 1 & saturation: `sdpTwoRegion1`, `strictMonoOn_norm_symm2_sub_sdpPetalPoint`,
  `vanishingModulus_sdpTwoRegion1_eq`, `tendsto_vanishingModulus_sdpTwoRegion1_div`,
  `isTheta_vanishingModulus_sdpTwoRegion1`, `tendsto_vanishingModulus_sdpTwoRegion1_one_div`,
  `tendsto_vanishingModulus_sdpTwoRegion1_of_one_lt_div`,
  `isTheta_vanishingModulus_sdpTwoRegion1_of_one_le`, `isAfterimageSlowRegionFamily_sdpTwoRegion1`,
  `isTheta_persistenceSteps_sdpTwoRegion1`.
- Region 2 & union: `sdpTwoRegion2`, `sdpSegmentPoint_sub_sdpPetalPoint`,
  `inner_sdpA1_sdpPrimalOpt`, `norm_sdpSegmentPoint_sub_sdpPetalPoint_sq`,
  `antitoneOn_norm_sdpSegmentPoint_sub_sdpPetalPoint`, `sdpRegion2MinDist`,
  `sdpRegion2MinDist_eq_sInf_infDist`, `vanishingModulus_sdpTwoRegion2_eq`,
  `tendsto_sdpRegion2MinDist_div`, `tendsto_vanishingModulus_sdpTwoRegion2_div`,
  `isTheta_vanishingModulus_sdpTwoRegion2`, `isAfterimageSlowRegionFamily_sdpTwoRegion2`,
  `isSlowRegionFamily_sdpTwoUnion`, `vanishingModulus_sdpTwoUnion_eq_max`,
  `isTheta_vanishingModulus_sdpTwoUnion`.

## Source correspondence

Anchored to `sections/examples.tex`,
`figs/exp4/two_exponents.tex`, and
`sections/appendix.tex`:
- `\label{exp:two}`, `\label{app:exp:two}`:
  `sdpTwoCost`, `sdpTwoLimitParam`, `sdpTwoCenterParam`, `sdpTwoPetal2Param`,
  `isProperFace_sdpCenterRay_iff`, `sdpYMinus`, `sq_le_mul_one_add_iff_mem_Icc`,
  `kktSet_sdpTwoPetal2Param`, `sdpSegmentPoint`, `sdpPetal2Segment`,
  `fixedPoints_sdpTwoPetal2Param`, `norm_sdpSegmentPoint_endpoints_sub`,
  `sdpPetalPoint_eq_sdpSegmentPoint_add_primalOpt`, `tendsto_norm_sdpPrimalOpt_div_sq`,
  `residualMap_sdpTwoCenter_sub_limit`, `residualMap_sdpTwoCenter_sub_petal2`, `sdpTwoRegion1`,
  `vanishingModulus_sdpTwoRegion1_eq`, `tendsto_vanishingModulus_sdpTwoRegion1_div`,
  `tendsto_vanishingModulus_sdpTwoRegion1_one_div`,
  `tendsto_vanishingModulus_sdpTwoRegion1_of_one_lt_div`,
  `isAfterimageSlowRegionFamily_sdpTwoRegion1`, `isTheta_persistenceSteps_sdpTwoRegion1`,
  `sdpTwoRegion2`, `norm_sdpSegmentPoint_sub_sdpPetalPoint_sq`, `vanishingModulus_sdpTwoRegion2_eq`,
  `tendsto_sdpRegion2MinDist_div`, `tendsto_vanishingModulus_sdpTwoRegion2_div`,
  `isAfterimageSlowRegionFamily_sdpTwoRegion2`.
- `\label{thm:asr:partial-superposition}`(i): `hasConstantResidualDiff_sdpTwo`,
  `residualMap_sdpTwoCenter_sub_limit`, `residualMap_sdpTwoCenter_sub_petal2`.
- `\label{prop:asr:finite-union}`: `isSlowRegionFamily_sdpTwoUnion`,
  `vanishingModulus_sdpTwoUnion_eq_max`, `isTheta_vanishingModulus_sdpTwoUnion`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

/-! ### 1. Reversed Center & Two-Petal Data, Standing Assumptions, and Parameter Gaps -/

section ReversedDataAndGaps

/-- Perturbed cost matrix $C_\varepsilon = E_{22} + \varepsilon^2 E_{11} \in \mathbb{S}^2$. -/
noncomputable def sdpTwoCost (ε : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  sdpE22 + (ε ^ 2) • sdpE11

/-- At $\varepsilon = 0$, `sdpTwoCost 0` equals $E_{22}$. -/
@[simp] theorem sdpTwoCost_zero : sdpTwoCost 0 = sdpE22 := by simp [sdpTwoCost]

/-- Coordinate representation $C_\varepsilon = \mathrm{diag}(\varepsilon^2, 1)$ via `symm2`. -/
theorem sdpTwoCost_eq_symm2 (ε : ℝ) : sdpTwoCost ε = symm2 (ε ^ 2) 0 1 := by
  rw [sdpTwoCost, sdpE22_def, sdpE11_def, smul_symm2, add_symm2]; congr 1 <;> ring

/-- Continuity of `ε ↦ sdpTwoCost ε`. -/
theorem continuous_sdpTwoCost : Continuous sdpTwoCost :=
  continuous_const.add ((continuous_pow 2).smul continuous_const)

/-- Limit (and frozen first-petal) parameter
$\bar{\theta} = \theta_\varepsilon^{\mathrm{p}, 1} = (\bar{\mathcal{A}}, 0, E_{22})$. -/
noncomputable def sdpTwoLimitParam : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ :=
  sdpHolderLimitParam

/-- Moving center parameter
$\theta_\varepsilon^{\mathrm{c}} = (\bar{\mathcal{A}}, \varepsilon^3, C_\varepsilon)$. -/
noncomputable def sdpTwoCenterParam (ε : ℝ) : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ :=
  sdpHolderPetalParam ε

/-- At $\varepsilon = 0$, `sdpTwoCenterParam 0` coincides with `sdpTwoLimitParam`. -/
@[simp] theorem sdpTwoCenterParam_zero : sdpTwoCenterParam 0 = sdpTwoLimitParam :=
  sdpHolderPetalParam_zero

/-- Moving second-petal parameter
$\theta_\varepsilon^{\mathrm{p}, 2} = (\bar{\mathcal{A}}, 0, C_\varepsilon)$. -/
noncomputable def sdpTwoPetal2Param (ε : ℝ) : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ :=
  ⟨sdpHolderOp, 0, sdpTwoCost ε⟩

/-- At $\varepsilon = 0$, `sdpTwoPetal2Param 0` coincides with `sdpTwoLimitParam`. -/
@[simp]
theorem sdpTwoPetal2Param_zero : sdpTwoPetal2Param 0 = sdpTwoLimitParam := by
  ext <;> simp [sdpTwoPetal2Param, sdpTwoLimitParam, sdpHolderLimitParam_def]

/-- Continuity of `ε ↦ sdpTwoPetal2Param ε`. -/
theorem continuous_sdpTwoPetal2Param : Continuous sdpTwoPetal2Param := by
  refine continuous_iff_continuousAt.mpr fun _ ↦ ?_
  rw [ContinuousAt, ConicLPParam.tendsto_iff]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds, continuous_sdpTwoCost.continuousAt⟩

/-- For every $\varepsilon \ne 0$, $\theta_\varepsilon^{\mathrm{c}} \ne \bar{\theta}$. -/
theorem sdpTwoCenterParam_ne_limit {ε : ℝ} (hε : ε ≠ 0) :
    sdpTwoCenterParam ε ≠ sdpTwoLimitParam := fun h ↦
  pow_ne_zero 3 hε (congrArg ConicLPParam.rhs h)

/-- For every $\varepsilon \ne 0$, $\theta_\varepsilon^{\mathrm{p}, 2} \ne \bar{\theta}$. -/
theorem sdpTwoPetal2Param_ne_limit {ε : ℝ} (hε : ε ≠ 0) :
    sdpTwoPetal2Param ε ≠ sdpTwoLimitParam := by
  intro h
  have hc := congrArg (fun θ ↦ θ.cost.toMatrix 0 0) h
  simp only [sdpTwoPetal2Param, sdpTwoCost_eq_symm2, sdpTwoLimitParam, sdpHolderLimitParam_def,
    sdpE22_def, toMatrix_symm2_00] at hc
  exact pow_ne_zero 2 hε hc

/-- For every $\varepsilon \ne 0$, $\theta_\varepsilon^{\mathrm{c}} \ne
\theta_\varepsilon^{\mathrm{p}, 2}$. -/
theorem sdpTwoCenterParam_ne_petal2 {ε : ℝ} (hε : ε ≠ 0) :
    sdpTwoCenterParam ε ≠ sdpTwoPetal2Param ε := fun h ↦
  pow_ne_zero 3 hε (congrArg ConicLPParam.rhs h)

private lemma hsNorm_zero_symm2 :
    (0 : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ).hilbertSchmidtNorm = 0 := by
  have hsq := hilbertSchmidtNorm_sq_symm2 (0 : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ)
  simpa only [zero_apply, norm_zero, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff] using hsq

/-- Exact gap $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} =
\varepsilon^2 \sqrt{1 + \varepsilon^2}$. -/
theorem norm_sdpTwoCenterParam_sub_limit (ε : ℝ) :
    ‖sdpTwoCenterParam ε - sdpTwoLimitParam‖ = ε ^ 2 * √(1 + ε ^ 2) :=
  norm_sdpHolderPetalParam_sub_eq_mul ε

/-- Quadratic gap scaling $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} =
\Theta(\varepsilon^2)$ as $\varepsilon \downarrow 0$. -/
theorem isTheta_norm_sdpTwoCenterParam_sub_limit :
    (fun ε : ℝ ↦ ‖sdpTwoCenterParam ε - sdpTwoLimitParam‖) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have heq : (fun ε : ℝ ↦ ‖sdpTwoCenterParam ε - sdpTwoLimitParam‖ / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ √(1 + ε ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [norm_sdpTwoCenterParam_sub_limit, mul_div_cancel_left₀ _ (pow_pos hε 2).ne']
  have hcont : Continuous fun ε : ℝ ↦ √(1 + ε ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
  have htend : Tendsto (fun ε : ℝ ↦ √(1 + ε ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : √(1 + (0 : ℝ) ^ 2) = 1 := by simp
    simpa only [h1] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)
  exact sdpIsTheta_of_tendsto_div one_ne_zero
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ (pow_pos hε 2).ne')
    (htend.congr' heq.symm)

/-- Exact gap $\|\theta_\varepsilon^{\mathrm{c}} -
\theta_\varepsilon^{\mathrm{p}, 2}\|_{\mathcal{D}} = |\varepsilon|^3$. -/
theorem norm_sdpTwoCenterParam_sub_petal2 (ε : ℝ) :
    ‖sdpTwoCenterParam ε - sdpTwoPetal2Param ε‖ = |ε| ^ 3 := by
  rw [ConicLPParam.norm_eq_sqrt]
  have hop : (sdpTwoCenterParam ε - sdpTwoPetal2Param ε).op = 0 := by
    simp [sdpTwoCenterParam, sdpHolderPetalParam_def, sdpTwoPetal2Param]
  have hrhs : ‖(sdpTwoCenterParam ε - sdpTwoPetal2Param ε).rhs‖ ^ 2 = (|ε| ^ 3) ^ 2 := by
    simp only [ConicLPParam.sub_rhs, sdpTwoCenterParam, sdpHolderPetalParam_def, sdpTwoPetal2Param,
      sub_zero, Real.norm_eq_abs, abs_pow]
  have hcost : (sdpTwoCenterParam ε - sdpTwoPetal2Param ε).cost = 0 := by
    simp [sdpTwoCenterParam, sdpHolderPetalParam_def, sdpTwoPetal2Param, sdpTwoCost]
  rw [hop, hsNorm_zero_symm2, hrhs, hcost, norm_zero, zero_pow two_ne_zero, zero_add, add_zero,
    Real.sqrt_sq (pow_nonneg (abs_nonneg ε) 3)]

/-- Nonnegative specialization $\|\theta_\varepsilon^{\mathrm{c}} -
\theta_\varepsilon^{\mathrm{p}, 2}\|_{\mathcal{D}} = \varepsilon^3$ for $\varepsilon \ge 0$. -/
theorem norm_sdpTwoCenterParam_sub_petal2_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    ‖sdpTwoCenterParam ε - sdpTwoPetal2Param ε‖ = ε ^ 3 := by
  rw [norm_sdpTwoCenterParam_sub_petal2, abs_of_nonneg hε]

/-- Exact gap $\|\theta_\varepsilon^{\mathrm{p}, 2} - \bar{\theta}\|_{\mathcal{D}} =
\varepsilon^2$. -/
theorem norm_sdpTwoPetal2Param_sub_limit (ε : ℝ) :
    ‖sdpTwoPetal2Param ε - sdpTwoLimitParam‖ = ε ^ 2 := by
  rw [ConicLPParam.norm_eq_sqrt]
  have hop : (sdpTwoPetal2Param ε - sdpTwoLimitParam).op = 0 := by
    simp [sdpTwoPetal2Param, sdpTwoLimitParam, sdpHolderLimitParam_def]
  have hrhs : (sdpTwoPetal2Param ε - sdpTwoLimitParam).rhs = 0 := by
    simp [sdpTwoPetal2Param, sdpTwoLimitParam, sdpHolderLimitParam_def]
  have hcost : ‖(sdpTwoPetal2Param ε - sdpTwoLimitParam).cost‖ ^ 2 = (ε ^ 2) ^ 2 := by
    have hc : (sdpTwoPetal2Param ε - sdpTwoLimitParam).cost = (ε ^ 2) • sdpE11 := by
      simp [sdpTwoPetal2Param, sdpTwoCost, sdpTwoLimitParam, sdpHolderLimitParam_def]
    rw [hc, norm_smul, norm_sdpE11, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hop, hsNorm_zero_symm2, hrhs, hcost, norm_zero, zero_pow two_ne_zero, add_zero, zero_add,
    Real.sqrt_sq (sq_nonneg ε)]

/-- Compact fixed-operator parameter domain covering $\bar{\theta}$, the center family on $[0, 1]$,
and the second petal family on $[0, 1]$. -/
noncomputable def sdpTwoParamSet : Set (ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ) :=
  {sdpTwoLimitParam} ∪ sdpTwoCenterParam '' Set.Icc 0 1 ∪ sdpTwoPetal2Param '' Set.Icc 0 1

private lemma op_eq_of_mem_sdpTwoParamSet {θ : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ}
    (hθ : θ ∈ sdpTwoParamSet) : θ.op = sdpHolderOp := by
  rcases hθ with (rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> rfl

/-- Compactness of `sdpTwoParamSet`. -/
theorem isCompact_sdpTwoParamSet : IsCompact sdpTwoParamSet :=
  (isCompact_singleton.union (isCompact_Icc.image continuous_sdpHolderPetalParam)).union
    (isCompact_Icc.image continuous_sdpTwoPetal2Param)

/-- Membership $\bar{\theta} \in U$ in `sdpTwoParamSet`. -/
theorem sdpTwoLimitParam_mem_paramSet : sdpTwoLimitParam ∈ sdpTwoParamSet := Or.inl (Or.inl rfl)

/-- Verification of `StandingAssumptions` for unit-step ADMM ($\sigma = \tau = 1$) on
`sdpTwoParamSet`. -/
theorem standingAssumptions_sdpTwo :
    ∃ L_U : ℝ → ℝ,
      StandingAssumptions (ProperCone.psdCone (Fin 2)) sdpTwoParamSet
        (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (admmMetricOp 1)
        (fun _ ↦ (1 / 2 : ℝ) * max 1 1) (min 1 (1 : ℝ)⁻¹) (max 1 (1 : ℝ)⁻¹) L_U := by
  refine standingAssumptions_admm (κ := 3) (ProperCone.psdCone (Fin 2)) isCompact_sdpTwoParamSet
    zero_lt_one ⟨zero_lt_one, one_lt_two⟩ fun θ hθ ↦ ?_
  rw [op_eq_of_mem_sdpTwoParamSet hθ]
  exact isRowCoercive_sdpHolderOp

/-- State-independent linear residual difference property `HasConstantResidualDiff` on
`sdpTwoParamSet`. -/
theorem hasConstantResidualDiff_sdpTwo :
    HasConstantResidualDiff sdpTwoParamSet (admmMap (ProperCone.psdCone (Fin 2)) 1 1) :=
  hasConstantResidualDiff_admm (ProperCone.psdCone (Fin 2)) 1 1 isRowCoercive_sdpHolderOp
    fun _ hθ ↦ op_eq_of_mem_sdpTwoParamSet hθ

/-- `sdpTwoCenterParam` forms a valid solvable center family in `sdpTwoParamSet`. -/
theorem isCenterFamily_sdpTwoCenterParam :
    IsCenterFamily (ProperCone.psdCone (Fin 2)) sdpTwoParamSet sdpTwoLimitParam
      sdpTwoCenterParam where
  mem_limit := sdpTwoLimitParam_mem_paramSet
  mem_closure_kkt := subset_closure sdpHolderLimitParam_mem_kktDomain
  eventually_mem := Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
    ⟨Or.inl (Or.inr ⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩), sdpHolderPetalParam_mem_kktDomain hε.1.le⟩
  tendsto_limit := isPetalFamily_sdpHolderPetalParam.tendsto_limit

/-- The frozen first petal $\varepsilon \mapsto \bar{\theta}$ is a petal family in
`sdpTwoParamSet`. -/
theorem isPetalFamily_sdpTwoPetal1 :
    IsPetalFamily sdpTwoParamSet sdpTwoLimitParam (fun _ ↦ sdpTwoLimitParam) :=
  isPetalFamily_const sdpTwoLimitParam_mem_paramSet

/-- `sdpTwoPetal2Param` forms a valid petal family in `sdpTwoParamSet`. -/
theorem isPetalFamily_sdpTwoPetal2Param :
    IsPetalFamily sdpTwoParamSet sdpTwoLimitParam sdpTwoPetal2Param where
  mem_limit := sdpTwoLimitParam_mem_paramSet
  eventually_mem := Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
    Or.inr ⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩
  tendsto_limit := by
    have h : Tendsto sdpTwoPetal2Param (𝓝[>] 0) (𝓝 (sdpTwoPetal2Param 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (continuous_sdpTwoPetal2Param.tendsto 0)
    rwa [sdpTwoPetal2Param_zero] at h

/-- Parameter tag $\mathrm{tag}(\bar{\theta}) = (0, \mathrm{fin})$ of `sdpTwoLimitParam`. -/
theorem paramTag_sdpTwoLimitParam :
    paramTag (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoLimitParam =
      (.zero, .fin) :=
  paramTag_sdpHolderLimitParam

end ReversedDataAndGaps

/-! ### 2. Three Fixed-Point Sets, Proper Face Collapse, and Petal 2 Segment -/

section CarriersAndPetal2Segment

/-- Endpoint $Q_0 = \mathrm{diag}(0, -1)$ of the first-petal ADMM fixed-point ray `sdpCenterRay`.
-/
def sdpRayEndpoint : Matrix.SymmFrobenius (Fin 2) := symm2 0 0 (-1)

/-- Definitional unfolding of `sdpRayEndpoint`. -/
theorem sdpRayEndpoint_def : sdpRayEndpoint = symm2 0 0 (-1) := rfl

/-- Membership $Q_0 \in V_Z$ of `sdpRayEndpoint` in `sdpCenterRay`. -/
theorem sdpRayEndpoint_mem_sdpCenterRay : sdpRayEndpoint ∈ sdpCenterRay := ⟨0, le_rfl, rfl⟩

/-- The singleton endpoint $\{Q_0\}$ is a proper face of the ray `sdpCenterRay`. -/
theorem isProperFace_sdpCenterRay_endpoint : IsProperFace sdpCenterRay {sdpRayEndpoint} := by
  refine ⟨Set.singleton_nonempty _, ssubset_iff_subset_ne.mpr
    ⟨Set.singleton_subset_iff.mpr sdpRayEndpoint_mem_sdpCenterRay, fun heq ↦ ?_⟩,
    convex_singleton _, ⟨Set.singleton_subset_iff.mpr sdpRayEndpoint_mem_sdpCenterRay, ?_⟩⟩
  · have hmem : symm2 1 0 (-1) ∈ ({sdpRayEndpoint} : Set _) := heq ▸ ⟨1, zero_le_one, rfl⟩
    have h01 := (symm2_inj.mp (Set.mem_singleton_iff.mp hmem)).1
    norm_num at h01
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _ rfl ⟨a, b, ha, hb, _, hcomb⟩
    rw [smul_symm2, smul_symm2, add_symm2, sdpRayEndpoint, symm2_inj] at hcomb
    have ht₁0 : t₁ = 0 := by nlinarith [Set.mem_Ici.mp ht₁, Set.mem_Ici.mp ht₂, hcomb.1]
    subst ht₁0; exact Set.mem_singleton _

/-- Characterization of proper faces of `sdpCenterRay`: $\{Q_0\}$ is its unique proper face. -/
theorem isProperFace_sdpCenterRay_iff {F : Set (Matrix.SymmFrobenius (Fin 2))} :
    IsProperFace sdpCenterRay F ↔ F = {sdpRayEndpoint} := by
  refine ⟨fun hF ↦ ?_, fun h ↦ h ▸ isProperFace_sdpCenterRay_endpoint⟩
  by_contra hne
  have hex_pos : ∃ t : ℝ, 0 < t ∧ symm2 t 0 (-1) ∈ F := by
    by_contra hnone; push Not at hnone; apply hne
    refine Set.Subset.antisymm (fun Z hZ ↦ ?_) ?_
    · obtain ⟨t, ht, rfl⟩ := hF.ssubset.subset hZ
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
      · exact Set.mem_singleton _
      · exact (hnone t hpos hZ).elim
    · obtain ⟨w, hw⟩ := hF.nonempty
      obtain ⟨t, ht, rfl⟩ := hF.ssubset.subset hw
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
      · exact Set.singleton_subset_iff.mpr hw
      · exact (hnone t hpos hw).elim
  obtain ⟨t, ht_pos, htF⟩ := hex_pos
  refine hF.ssubset.ne (Set.Subset.antisymm hF.ssubset.subset ?_)
  rintro _ ⟨s, hs, rfl⟩
  have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hseg : symm2 t 0 (-1) ∈ openSegment ℝ (symm2 s 0 (-1)) (symm2 (2 * t - s) 0 (-1)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [smul_symm2, smul_symm2, add_symm2, symm2_inj]; exact ⟨by ring, by ring, by ring⟩
    exact hF.isExtreme.left_mem_of_mem_openSegment ⟨s, hs0, rfl⟩
      ⟨2 * t - s, Set.mem_Ici.mpr (by linarith), rfl⟩ htF hseg
  · exact htF
  · have hs_pos : 0 < s := ht_pos.trans hgt
    have hseg : symm2 t 0 (-1) ∈ openSegment ℝ (symm2 0 0 (-1)) (symm2 s 0 (-1)) := by
      refine ⟨1 - t / s, t / s, sub_pos.mpr ((div_lt_one hs_pos).mpr hgt),
        div_pos ht_pos hs_pos, by ring, ?_⟩
      rw [smul_symm2, smul_symm2, add_symm2, symm2_inj]
      exact ⟨by field_simp [hs_pos.ne']; ring, by ring, by ring⟩
    exact hF.isExtreme.right_mem_of_mem_openSegment sdpRayEndpoint_mem_sdpCenterRay
      ⟨s, hs0, rfl⟩ htF hseg

/-- Exact singleton ADMM fixed-point set of `sdpTwoCenterParam ε` for every $\varepsilon > 0$. -/
theorem fixedPoints_sdpTwoCenterParam {ε : ℝ} (hε : 0 < ε) :
    fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoCenterParam ε)) =
      {sdpPetalPoint ε} :=
  fixedPoints_sdpHolderPetalParam hε

/-- On $(0, 1 / 2]$, the center fixed point $Z_\varepsilon$ lies strictly off the ray $V_Z$. -/
theorem sdpPetalPoint_notMem_sdpCenterRay {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    sdpPetalPoint ε ∉ sdpCenterRay := by
  rintro ⟨t, ht, hEq⟩
  have h00 := congrArg (fun M ↦ M.toMatrix 0 0) hEq
  simp only [toMatrix_symm2_00] at h00
  linarith [Set.mem_Ici.mp ht, sdpPetalPoint_00_neg hε]

/-- Convergence $Z_\varepsilon \to Q_0$ of `sdpPetalPoint` to `sdpRayEndpoint`. -/
theorem tendsto_sdpPetalPoint_endpoint :
    Tendsto sdpPetalPoint (𝓝[>] (0 : ℝ)) (𝓝 sdpRayEndpoint) := by
  have h : Tendsto sdpPetalPoint (𝓝[>] 0) (𝓝 (sdpPetalPoint 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (continuous_sdpPetalPoint.tendsto 0)
  rwa [sdpPetalPoint_zero, ← sdpRayEndpoint_def] at h

private lemma painleveKuratowskiTendsto_congr {X ι : Type*} [TopologicalSpace X]
    {C₁ C₂ : ι → Set X} {l : Filter ι} {F : Set X} (hPK : PainleveKuratowskiTendsto C₁ l F)
    (heq : C₁ =ᶠ[l] C₂) : PainleveKuratowskiTendsto C₂ l F := by
  refine ⟨?_, ?_⟩
  · rw [← hPK.1]; ext x; simp only [mem_setInnerLimit_iff]
    exact forall₂_congr fun _ _ ↦ Filter.eventually_congr (heq.mono fun _ hi ↦ by rw [hi])
  · rw [← hPK.2]; ext x; simp only [mem_setOuterLimit_iff]
    exact forall₂_congr fun _ _ ↦
      ⟨fun hf ↦ (hf.and_eventually heq.symm).mono fun _ ⟨h1, hi⟩ ↦ hi ▸ h1,
        fun hf ↦ (hf.and_eventually heq).mono fun _ ⟨h1, hi⟩ ↦ hi ▸ h1⟩

/-- Painlevé–Kuratowski convergence
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) \to \{Q_0\}$ as $\varepsilon \downarrow 0$. -/
theorem painleveKuratowskiTendsto_fixedPoints_sdpTwoCenterParam :
    PainleveKuratowskiTendsto
      (fun ε ↦ fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoCenterParam ε)))
      (𝓝[>] (0 : ℝ)) {sdpRayEndpoint} :=
  painleveKuratowskiTendsto_congr
    (painleveKuratowskiTendsto_singleton tendsto_sdpPetalPoint_endpoint)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
      (fixedPoints_sdpTwoCenterParam hε).symm)

/-- Lower root $y_-(\varepsilon) = \tfrac{1}{2}(\varepsilon^2 - \varepsilon\sqrt{\varepsilon^2 +
4})$ of the dual PSD boundary quadratic $y^2 = \varepsilon^2 (1 + y)$. -/
noncomputable def sdpYMinus (ε : ℝ) : ℝ := (ε ^ 2 - ε * √(ε ^ 2 + 4)) / 2

/-- At $\varepsilon = 0$, `sdpYMinus 0 = 0`. -/
@[simp] theorem sdpYMinus_zero : sdpYMinus 0 = 0 := by simp [sdpYMinus]

/-- Sum of dual roots $y_-(\varepsilon) + y_+(\varepsilon) = \varepsilon^2$. -/
theorem sdpYMinus_add_sdpYPlus (ε : ℝ) : sdpYMinus ε + sdpYPlus ε = ε ^ 2 := by
  rw [sdpYMinus, sdpYPlus_def]; ring

/-- Root gap $y_+(\varepsilon) - y_-(\varepsilon) = \varepsilon \sqrt{\varepsilon^2 + 4}$. -/
theorem sdpYPlus_sub_sdpYMinus (ε : ℝ) : sdpYPlus ε - sdpYMinus ε = ε * √(ε ^ 2 + 4) := by
  rw [sdpYMinus, sdpYPlus_def]; ring

/-- Product of dual roots $y_-(\varepsilon) y_+(\varepsilon) = -\varepsilon^2$. -/
theorem sdpYMinus_mul_sdpYPlus (ε : ℝ) : sdpYMinus ε * sdpYPlus ε = -(ε ^ 2) := by
  rw [sdpYMinus, sdpYPlus_def]
  have hsq : √(ε ^ 2 + 4) ^ 2 = ε ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc (ε ^ 2 - ε * √(ε ^ 2 + 4)) / 2 * ((ε ^ 2 + ε * √(ε ^ 2 + 4)) / 2)
      = (ε ^ 4 - ε ^ 2 * √(ε ^ 2 + 4) ^ 2) / 4 := by ring
    _ = -(ε ^ 2) := by rw [hsq]; ring

private lemma quad_factor_sdpYMinus_sdpYPlus (ε y : ℝ) :
    y ^ 2 - ε ^ 2 * (1 + y) = (y - sdpYMinus ε) * (y - sdpYPlus ε) := by
  calc y ^ 2 - ε ^ 2 * (1 + y)
      = y ^ 2 - ε ^ 2 * y + -(ε ^ 2) := by ring
    _ = y ^ 2 - (sdpYMinus ε + sdpYPlus ε) * y + sdpYMinus ε * sdpYPlus ε := by
        rw [sdpYMinus_add_sdpYPlus, sdpYMinus_mul_sdpYPlus]
    _ = (y - sdpYMinus ε) * (y - sdpYPlus ε) := by ring

/-- Exact quadratic identity $y_-(\varepsilon)^2 = \varepsilon^2 (1 + y_-(\varepsilon))$. -/
theorem sdpYMinus_sq (ε : ℝ) : sdpYMinus ε ^ 2 = ε ^ 2 * (1 + sdpYMinus ε) := by
  have h := quad_factor_sdpYMinus_sdpYPlus ε (sdpYMinus ε)
  rw [sub_self, zero_mul] at h; linarith

/-- Strict negativity $y_-(\varepsilon) < 0$ for $\varepsilon > 0$. -/
theorem sdpYMinus_neg {ε : ℝ} (hε : 0 < ε) : sdpYMinus ε < 0 := by
  have hprod := sdpYMinus_mul_sdpYPlus ε
  by_contra hge; push Not at hge
  have hnn : 0 ≤ sdpYMinus ε * sdpYPlus ε := mul_nonneg hge (sdpYPlus_pos hε).le
  linarith [pow_pos hε 2]

/-- Ordering $y_-(\varepsilon) \le y_+(\varepsilon)$ for $\varepsilon \ge 0$. -/
theorem sdpYMinus_le_sdpYPlus {ε : ℝ} (hε : 0 ≤ ε) : sdpYMinus ε ≤ sdpYPlus ε := by
  have hsub := sdpYPlus_sub_sdpYMinus ε
  have hnn : 0 ≤ ε * √(ε ^ 2 + 4) := mul_nonneg hε (Real.sqrt_nonneg _)
  linarith

/-- Right-hand limit $y_-(\varepsilon) / \varepsilon \to -1$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_sdpYMinus_div :
    Tendsto (fun ε : ℝ ↦ sdpYMinus ε / ε) (𝓝[>] 0) (𝓝 (-1)) := by
  have heq : (fun ε : ℝ ↦ sdpYMinus ε / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (ε - √(ε ^ 2 + 4)) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [sdpYMinus]; field_simp [hε.ne']
  have hcont : Continuous fun ε : ℝ ↦ (ε - √(ε ^ 2 + 4)) / 2 :=
    (continuous_id.sub (Real.continuous_sqrt.comp
      ((continuous_pow 2).add continuous_const))).div_const 2
  have hval : ((0 : ℝ) - √((0 : ℝ) ^ 2 + 4)) / 2 = -1 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  have htend : Tendsto (fun ε : ℝ ↦ (ε - √(ε ^ 2 + 4)) / 2) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa only [hval] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)
  exact htend.congr' heq.symm

/-- Dual PSD quadratic interval equivalence: for $\varepsilon \ge 0$,
$y^2 \le \varepsilon^2 (1 + y) \iff y \in [y_-(\varepsilon), y_+(\varepsilon)]$. -/
theorem sq_le_mul_one_add_iff_mem_Icc {ε y : ℝ} (hε : 0 ≤ ε) :
    y ^ 2 ≤ ε ^ 2 * (1 + y) ↔ y ∈ Set.Icc (sdpYMinus ε) (sdpYPlus ε) := by
  have hfac := quad_factor_sdpYMinus_sdpYPlus ε y
  have hle := sdpYMinus_le_sdpYPlus hε
  rw [Set.mem_Icc]
  constructor
  · intro hquad
    have hmul : (y - sdpYMinus ε) * (y - sdpYPlus ε) ≤ 0 := by linarith
    constructor <;> by_contra h <;> push Not at h
    · linarith [mul_pos_of_neg_of_neg (by linarith : y - sdpYMinus ε < 0)
        (by linarith : y - sdpYPlus ε < 0)]
    · linarith [mul_pos (by linarith : 0 < y - sdpYMinus ε) (by linarith : 0 < y - sdpYPlus ε)]
  · rintro ⟨h1, h2⟩
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)]

private lemma sdpTwoDualSlack_mem_psdCone_iff {ε y : ℝ} (hε : 0 ≤ ε) :
    sdpTwoCost ε - y • sdpA1 ∈ ProperCone.psdCone (Fin 2) ↔
      y ∈ Set.Icc (sdpYMinus ε) (sdpYPlus ε) := by
  have hS : sdpTwoCost ε - y • sdpA1 = symm2 (ε ^ 2) (-y) (1 + y) := by
    rw [sdpTwoCost_eq_symm2, sdpA1_def, smul_symm2, sub_symm2]; congr 1 <;> ring
  rw [hS, symm2_mem_psdCone_iff, neg_sq, sq_le_mul_one_add_iff_mem_Icc hε]
  refine ⟨fun h ↦ h.2.2, fun hy ↦ ⟨sq_nonneg ε, ?_, hy⟩⟩
  have hquad := (sq_le_mul_one_add_iff_mem_Icc hε).mpr hy
  rcases eq_or_lt_of_le hε with rfl | hpos
  · have hy0 : y = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg y)); linarith
  · exact nonneg_of_mul_nonneg_right ((sq_nonneg y).trans hquad) (pow_pos hpos 2)

/-- Exact KKT set of `sdpTwoPetal2Param ε` for every $\varepsilon > 0$:
$\mathrm{KKT}(\theta_\varepsilon^{\mathrm{p}, 2}) =
\{(0, y, C_\varepsilon - y A_1) \mid y \in [y_-(\varepsilon), y_+(\varepsilon)]\}$. -/
theorem kktSet_sdpTwoPetal2Param {ε : ℝ} (hε : 0 < ε) :
    kktSet (ProperCone.psdCone (Fin 2)) (sdpTwoPetal2Param ε) =
      {(0, y, sdpTwoCost ε - y • sdpA1) | y ∈ Set.Icc (sdpYMinus ε) (sdpYPlus ε)} := by
  ext ⟨X, y, S⟩
  rw [mem_kktSet_iff]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · intro hp
    have hgap := hp.inner_cost_eq_inner_rhs
    rw [isKKTPoint_iff, ProperCone.innerDual_psdCone] at hp
    obtain ⟨_, hdual, _, hXK, hSK⟩ := hp
    simp only [sdpTwoPetal2Param, adjoint_sdpHolderOp, inner_zero_left] at hdual hgap
    have hcost_X : ⟪sdpTwoCost ε, X⟫_ℝ = ε ^ 2 * X.toMatrix 0 0 + X.toMatrix 1 1 := by
      rw [sdpTwoCost_eq_symm2, inner_symm2_left]; ring
    rw [hcost_X] at hgap
    have hX_psd : 0 ≤ X.toMatrix 0 0 ∧ 0 ≤ X.toMatrix 1 1 ∧
        (X.toMatrix 0 1) ^ 2 ≤ X.toMatrix 0 0 * X.toMatrix 1 1 := by
      have h := hXK; rw [eq_symm2 X] at h; exact symm2_mem_psdCone_iff.mp h
    have hX11 : X.toMatrix 1 1 = 0 := by nlinarith [hX_psd.1, hX_psd.2.1, sq_nonneg ε]
    have hX00 : X.toMatrix 0 0 = 0 :=
      (mul_eq_zero.mp (by linarith : ε ^ 2 * X.toMatrix 0 0 = 0)).resolve_left (pow_pos hε 2).ne'
    have hX01 : X.toMatrix 0 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hX_psd.2.2]) (sq_nonneg _))
    have hX0 : X = 0 := by rw [eq_symm2 X, hX00, hX01, hX11, symm2_zero]
    have hS_eq : S = sdpTwoCost ε - y • sdpA1 := eq_sub_of_add_eq' hdual
    rw [hS_eq, sdpTwoDualSlack_mem_psdCone_iff hε.le] at hSK
    exact ⟨y, hSK, hX0.symm, rfl, hS_eq.symm⟩
  · rintro ⟨y', hy', rfl, rfl, rfl⟩
    rw [isKKTPoint_iff, ProperCone.innerDual_psdCone]
    simp only [sdpTwoPetal2Param, map_zero, adjoint_sdpHolderOp, add_sub_cancel, inner_zero_left,
      true_and]
    exact ⟨(ProperCone.psdCone (Fin 2)).zero_mem, (sdpTwoDualSlack_mem_psdCone_iff hε.le).mpr hy'⟩

/-- Solvability $\theta_\varepsilon^{\mathrm{p}, 2} \in \mathcal{D}_{\mathrm{KKT}}$ for all
$\varepsilon \ge 0$. -/
theorem sdpTwoPetal2Param_mem_kktDomain {ε : ℝ} (hε : 0 ≤ ε) :
    sdpTwoPetal2Param ε ∈ kktDomain (ProperCone.psdCone (Fin 2)) := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · rw [sdpTwoPetal2Param_zero]; exact sdpHolderLimitParam_mem_kktDomain
  · rw [mem_kktDomain_iff, kktSet_sdpTwoPetal2Param hpos]
    exact ⟨(0, sdpYPlus ε, sdpTwoCost ε - sdpYPlus ε • sdpA1), sdpYPlus ε,
      ⟨sdpYMinus_le_sdpYPlus hpos.le, le_rfl⟩, rfl⟩

/-- Parameter tag $\mathrm{tag}(\theta_\varepsilon^{\mathrm{p}, 2}) = (0, \mathrm{fin})$ for all
$\varepsilon \ge 0$. -/
theorem paramTag_sdpTwoPetal2Param {ε : ℝ} (hε : 0 ≤ ε) :
    paramTag (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpTwoPetal2Param ε) = (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm (ProperCone.psdCone (Fin 2))
    (U := {sdpTwoPetal2Param ε}) isCompact_singleton zero_lt_one ⟨zero_lt_one, one_lt_two⟩
    fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ]; exact isRowCoercive_sdpHolderOp
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss (Set.mem_singleton _)).mpr
    (sdpTwoPetal2Param_mem_kktDomain hε)

/-- Affine parameterization $q(y) = -C_\varepsilon + y A_1 \in \mathbb{S}^2$ of the second-petal
ADMM fixed-point segment. -/
noncomputable def sdpSegmentPoint (ε y : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  -sdpTwoCost ε + y • sdpA1

/-- Difference of two segment points: $q(y_1) - q(y_2) = (y_1 - y_2) A_1$. -/
theorem sdpSegmentPoint_sub (ε y₁ y₂ : ℝ) :
    sdpSegmentPoint ε y₁ - sdpSegmentPoint ε y₂ = (y₁ - y₂) • sdpA1 := by
  rw [sdpSegmentPoint, sdpSegmentPoint, sub_smul]; abel

/-- Second-petal ADMM fixed-point segment
$V_\varepsilon^{\mathrm{p}, 2} = \{q(y) \mid y \in [y_-(\varepsilon), y_+(\varepsilon)]\}$. -/
noncomputable def sdpPetal2Segment (ε : ℝ) : Set (Matrix.SymmFrobenius (Fin 2)) :=
  sdpSegmentPoint ε '' Set.Icc (sdpYMinus ε) (sdpYPlus ε)

/-- Membership characterization for `sdpPetal2Segment`. -/
@[simp, grind =]
theorem mem_sdpPetal2Segment_iff {ε : ℝ} {Z : Matrix.SymmFrobenius (Fin 2)} :
    Z ∈ sdpPetal2Segment ε ↔
      ∃ y ∈ Set.Icc (sdpYMinus ε) (sdpYPlus ε), sdpSegmentPoint ε y = Z := Iff.rfl

/-- Exact ADMM fixed-point set of `sdpTwoPetal2Param ε` for every $\varepsilon > 0$. -/
theorem fixedPoints_sdpTwoPetal2Param {ε : ℝ} (hε : 0 < ε) :
    fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoPetal2Param ε)) =
      sdpPetal2Segment ε := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap (ProperCone.psdCone (Fin 2))
    (θ := sdpTwoPetal2Param ε) isRowCoercive_sdpHolderOp zero_lt_one one_ne_zero
  rw [← hbij.image_eq, kktSet_sdpTwoPetal2Param hε]
  change (fun p : Matrix.SymmFrobenius (Fin 2) × ℝ × Matrix.SymmFrobenius (Fin 2) ↦
      p.1 - (1 : ℝ) • p.2.2) ''
      ((fun y ↦ (0, y, sdpTwoCost ε - y • sdpA1)) '' Set.Icc (sdpYMinus ε) (sdpYPlus ε)) = _
  rw [← Set.image_comp]
  refine Set.image_congr fun y _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [one_smul, sdpSegmentPoint]; abel

/-- Exact Frobenius length of `sdpPetal2Segment ε` for $\varepsilon \ge 0$:
$\|q(y_+) - q(y_-)\|_F = \sqrt{3}\,\varepsilon\sqrt{\varepsilon^2 + 4}$. -/
theorem norm_sdpSegmentPoint_endpoints_sub {ε : ℝ} (hε : 0 ≤ ε) :
    ‖sdpSegmentPoint ε (sdpYPlus ε) - sdpSegmentPoint ε (sdpYMinus ε)‖ =
      √3 * ε * √(ε ^ 2 + 4) := by
  rw [sdpSegmentPoint_sub, sdpYPlus_sub_sdpYMinus, norm_smul, norm_sdpA1,
    Real.norm_of_nonneg (mul_nonneg hε (Real.sqrt_nonneg _))]
  ring

/-- Asymptotic slope $\|q(y_+) - q(y_-)\|_F / \varepsilon \to 2\sqrt{3}$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_norm_sdpSegmentPoint_endpoints_div :
    Tendsto
      (fun ε : ℝ ↦ ‖sdpSegmentPoint ε (sdpYPlus ε) - sdpSegmentPoint ε (sdpYMinus ε)‖ / ε)
      (𝓝[>] 0) (𝓝 (2 * √3)) := by
  have heq : (fun ε : ℝ ↦
        ‖sdpSegmentPoint ε (sdpYPlus ε) - sdpSegmentPoint ε (sdpYMinus ε)‖ / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ √3 * √(ε ^ 2 + 4) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [norm_sdpSegmentPoint_endpoints_sub hε.le]; field_simp [hε.ne']
  have hcont : Continuous fun ε : ℝ ↦ √3 * √(ε ^ 2 + 4) :=
    continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
  have hval : √3 * √((0 : ℝ) ^ 2 + 4) = 2 * √3 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; ring
  have htend : Tendsto (fun ε : ℝ ↦ √3 * √(ε ^ 2 + 4)) (𝓝[>] 0) (𝓝 (2 * √3)) := by
    simpa only [hval] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)
  exact htend.congr' heq.symm

/-- Decomposition $Z_\varepsilon = q(y_+(\varepsilon)) + X_\varepsilon$. -/
theorem sdpPetalPoint_eq_sdpSegmentPoint_add_primalOpt (ε : ℝ) :
    sdpPetalPoint ε = sdpSegmentPoint ε (sdpYPlus ε) + sdpPrimalOpt ε := by
  have hS : sdpDualSlack ε = -sdpSegmentPoint ε (sdpYPlus ε) := by
    rw [sdpDualSlack_def, sdpSegmentPoint, sdpTwoCost_eq_symm2, sdpA1_def, neg_symm2, smul_symm2,
      add_symm2, neg_symm2, symm2_inj]
    exact ⟨by ring, by ring, by ring⟩
  rw [sdpPetalPoint_def, hS, sub_neg_eq_add, add_comm]

/-- Exact Frobenius norm $\|X_\varepsilon\|_F = (y_+(\varepsilon)^2 + \varepsilon^4) /
\sqrt{\varepsilon^2 + 4}$. -/
theorem norm_sdpPrimalOpt (ε : ℝ) :
    ‖sdpPrimalOpt ε‖ = (sdpYPlus ε ^ 2 + ε ^ 4) / √(ε ^ 2 + 4) := by
  have hsp : 0 < √(ε ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hsq : ‖symm2 (sdpYPlus ε ^ 2) (sdpYPlus ε * ε ^ 2) (ε ^ 4)‖ = sdpYPlus ε ^ 2 + ε ^ 4 :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [norm_symm2_sq]; ring)
  rw [sdpPrimalOpt_def, norm_smul, hsq, Real.norm_of_nonneg (one_div_nonneg.mpr hsp.le),
    one_div_mul_eq_div]

/-- Asymptotic primal norm scaling $\|X_\varepsilon\|_F / \varepsilon^2 \to 1 / 2$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_norm_sdpPrimalOpt_div_sq :
    Tendsto (fun ε : ℝ ↦ ‖sdpPrimalOpt ε‖ / ε ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have heq : (fun ε : ℝ ↦ ‖sdpPrimalOpt ε‖ / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (1 + sdpYPlus ε + ε ^ 2) / √(ε ^ 2 + 4) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsp : √(ε ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [norm_sdpPrimalOpt, sdpYPlus_sq]; field_simp [hε.ne', hsp]
  have hden : ∀ ε : ℝ, √(ε ^ 2 + 4) ≠ 0 := fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont : Continuous fun ε : ℝ ↦ (1 + sdpYPlus ε + ε ^ 2) / √(ε ^ 2 + 4) :=
    ((continuous_const.add continuous_sdpYPlus).add (continuous_pow 2)).div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)) hden
  have hval : (1 + sdpYPlus 0 + (0 : ℝ) ^ 2) / √((0 : ℝ) ^ 2 + 4) = 1 / 2 := by
    rw [sdpYPlus_zero, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have htend : Tendsto (fun ε : ℝ ↦ (1 + sdpYPlus ε + ε ^ 2) / √(ε ^ 2 + 4))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa only [hval] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)
  exact htend.congr' heq.symm

end CarriersAndPetal2Segment

/-! ### 3. State-Free Defects and Constant Carrier Residuals -/

section StateFreeDefects

/-- State-free residual defect between the center and the first petal:
$\delta_{\theta_\varepsilon^{\mathrm{c}}}(Z) - \delta_{\bar{\theta}}(Z) =
\tfrac{\varepsilon^3}{3} A_1 - \varepsilon^2 E_{11}$. -/
theorem residualMap_sdpTwoCenter_sub_limit (ε : ℝ) (Z : Matrix.SymmFrobenius (Fin 2)) :
    residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoCenterParam ε) Z -
        residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoLimitParam Z =
      (ε ^ 3 / 3) • sdpA1 - (ε ^ 2) • sdpE11 := by
  have h := congrArg Neg.neg (residualMap_sdpHolder_sub ε Z)
  simpa only [sdpTwoCenterParam, sdpTwoLimitParam, neg_sub, neg_add_rev, neg_smul, neg_neg,
    sub_eq_add_neg, add_comm] using h

/-- Frobenius norm $\Delta_\varepsilon^1 = \varepsilon^2 \sqrt{1 + \varepsilon^2 / 3}$. -/
theorem norm_sdpTwoDefect1 (ε : ℝ) :
    ‖(ε ^ 3 / 3) • sdpA1 - (ε ^ 2) • sdpE11‖ = ε ^ 2 * √(1 + ε ^ 2 / 3) := by
  have hneg : (ε ^ 3 / 3) • sdpA1 - (ε ^ 2) • sdpE11 =
      -(-(ε ^ 3 / 3) • sdpA1 + (ε ^ 2) • sdpE11) := by
    rw [neg_add, neg_smul, neg_neg, sub_eq_add_neg]
  rw [hneg, norm_neg, ← Real.sqrt_sq (norm_nonneg _), norm_sdpHolderDefect_sq,
    show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg ε)]

/-- Constant center residual norm on `sdpCenterRay`:
$\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(Z)\|_F = \varepsilon^2 \sqrt{1 + \varepsilon^2 / 3}$. -/
theorem norm_residualMap_sdpTwoCenter_of_mem_ray (ε : ℝ) {Z : Matrix.SymmFrobenius (Fin 2)}
    (hZ : Z ∈ sdpCenterRay) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoCenterParam ε) Z‖ =
      ε ^ 2 * √(1 + ε ^ 2 / 3) := by
  have hres0 : residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoLimitParam Z = 0 := by
    rw [residualMap_eq_zero_iff_mem_fixedPoints, sdpTwoLimitParam, fixedPoints_sdpHolderLimitParam]
    exact hZ
  have hdef := residualMap_sdpTwoCenter_sub_limit ε Z
  rw [hres0, sub_zero] at hdef
  rw [hdef, norm_sdpTwoDefect1]

/-- Identically zero first-petal drift defect ($\mu_\varepsilon^1 \equiv 0$) on `sdpCenterRay`. -/
theorem norm_petal1DriftDefect_eq_zero {Z : Matrix.SymmFrobenius (Fin 2)} (hZ : Z ∈ sdpCenterRay) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoLimitParam Z -
        forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          sdpTwoLimitParam‖ = 0 := by
  have hres0 : residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoLimitParam Z = 0 := by
    rw [residualMap_eq_zero_iff_mem_fixedPoints, sdpTwoLimitParam, fixedPoints_sdpHolderLimitParam]
    exact hZ
  have hv0 : forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpTwoLimitParam = 0 :=
    fst_paramTag_eq_zero_iff.mp (congrArg Prod.fst paramTag_sdpTwoLimitParam)
  rw [hres0, hv0, sub_self, norm_zero]

/-- State-free residual defect between the center and the second petal:
$\delta_{\theta_\varepsilon^{\mathrm{c}}}(Z) - \delta_{\theta_\varepsilon^{\mathrm{p}, 2}}(Z) =
\tfrac{\varepsilon^3}{3} A_1$. -/
theorem residualMap_sdpTwoCenter_sub_petal2 (ε : ℝ) (Z : Matrix.SymmFrobenius (Fin 2)) :
    residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoCenterParam ε) Z -
        residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoPetal2Param ε) Z =
      (ε ^ 3 / 3) • sdpA1 := by
  rw [residualMap_admmMap_sub_of_isRowCoercive (ProperCone.psdCone (Fin 2)) 1 1
    (θ := sdpTwoCenterParam ε) (θ' := sdpTwoPetal2Param ε) isRowCoercive_sdpHolderOp rfl Z]
  simp only [sdpTwoCenterParam, sdpHolderPetalParam_def, sdpTwoPetal2Param, sdpTwoCost,
    sub_zero, sub_self, map_zero, smul_zero, moorePenrose_sdpHolderOp]

/-- Frobenius norm $\Delta_\varepsilon^2 = |\varepsilon|^3 / \sqrt{3}$. -/
theorem norm_sdpTwoDefect2 (ε : ℝ) : ‖(ε ^ 3 / 3) • sdpA1‖ = |ε| ^ 3 / √3 := by
  have hsp : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [norm_smul, norm_sdpA1, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), eq_div_iff hsp]
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc |ε| ^ 3 / 3 * √3 * √3 = |ε| ^ 3 / 3 * (√3 * √3) := by ring
    _ = |ε| ^ 3 := by rw [hsq]; ring

/-- Nonnegative specialization $\Delta_\varepsilon^2 = \varepsilon^3 / \sqrt{3}$. -/
theorem norm_sdpTwoDefect2_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(ε ^ 3 / 3) • sdpA1‖ = ε ^ 3 / √3 := by
  rw [norm_sdpTwoDefect2, abs_of_nonneg hε]

/-- Constant center residual norm on `sdpPetal2Segment ε` for $\varepsilon > 0$. -/
theorem norm_residualMap_sdpTwoCenter_of_mem_petal2Segment {ε : ℝ} (hε : 0 < ε)
    {Z : Matrix.SymmFrobenius (Fin 2)} (hZ : Z ∈ sdpPetal2Segment ε) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoCenterParam ε) Z‖ =
      ε ^ 3 / √3 := by
  have hres0 : residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpTwoPetal2Param ε) Z = 0 := by
    rw [residualMap_eq_zero_iff_mem_fixedPoints, fixedPoints_sdpTwoPetal2Param hε]; exact hZ
  have hdef := residualMap_sdpTwoCenter_sub_petal2 ε Z
  rw [hres0, sub_zero] at hdef
  rw [hdef, norm_sdpTwoDefect2_of_nonneg hε.le]

/-- Identically zero second-petal drift defect ($\mu_\varepsilon^2 \equiv 0$) on
`sdpPetal2Segment ε` for $\varepsilon > 0$. -/
theorem norm_petal2DriftDefect_eq_zero {ε : ℝ} (hε : 0 < ε)
    {Z : Matrix.SymmFrobenius (Fin 2)} (hZ : Z ∈ sdpPetal2Segment ε) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoPetal2Param ε) Z -
        forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          (sdpTwoPetal2Param ε)‖ = 0 := by
  have hres0 : residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpTwoPetal2Param ε) Z = 0 := by
    rw [residualMap_eq_zero_iff_mem_fixedPoints, fixedPoints_sdpTwoPetal2Param hε]; exact hZ
  have hv0 : forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpTwoPetal2Param ε) = 0 :=
    fst_paramTag_eq_zero_iff.mp (congrArg Prod.fst (paramTag_sdpTwoPetal2Param hε.le))
  rw [hres0, hv0, sub_self, norm_zero]

end StateFreeDefects

/-! ### 4. First Slow Region (`sdpTwoRegion1`) and Exponent Saturation -/

section Region1AndSaturation

private lemma csSup_image_eq_of_forall_le {α : Type*} {S : Set α} {f : α → ℝ} {x₀ : α}
    (hx₀ : x₀ ∈ S) (hle : ∀ x ∈ S, f x ≤ f x₀) : sSup (f '' S) = f x₀ :=
  le_antisymm
    (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx))
    (le_csSup ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨x₀, hx₀, rfl⟩)

/-- Trimmed ray slow region
$\mathcal{S}_\varepsilon^1 = \{\mathrm{diag}(t, -1) \mid \varepsilon^\alpha \le t \le t_1\}$. -/
noncomputable def sdpTwoRegion1 (t₁ α ε : ℝ) : Set (Matrix.SymmFrobenius (Fin 2)) :=
  {symm2 t 0 (-1) | t ∈ Set.Icc (ε ^ α) t₁}

/-- Membership characterization for `sdpTwoRegion1`. -/
@[simp, grind =]
theorem mem_sdpTwoRegion1_iff {t₁ α ε : ℝ} {Z : Matrix.SymmFrobenius (Fin 2)} :
    Z ∈ sdpTwoRegion1 t₁ α ε ↔ ∃ t ∈ Set.Icc (ε ^ α) t₁, symm2 t 0 (-1) = Z := Iff.rfl

/-- Inclusion $\mathcal{S}_\varepsilon^1 \subseteq V_Z$ for $\varepsilon > 0$. -/
theorem sdpTwoRegion1_subset_sdpCenterRay {t₁ α ε : ℝ} (hε : 0 < ε) :
    sdpTwoRegion1 t₁ α ε ⊆ sdpCenterRay := by
  rintro _ ⟨t, ht, rfl⟩; exact ⟨t, (Real.rpow_pos_of_pos hε α).le.trans ht.1, rfl⟩

/-- Strict monotonicity of $t \mapsto \|\mathrm{diag}(t, -1) - Z_\varepsilon\|_F$ on $[0, \infty)$
whenever $\varepsilon \in (0, 1 / 2]$. -/
theorem strictMonoOn_norm_symm2_sub_sdpPetalPoint {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    StrictMonoOn (fun t : ℝ ↦ ‖symm2 t 0 (-1) - sdpPetalPoint ε‖) (Set.Ici 0) := by
  intro s hs t _ hst
  have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
  have hneg := sdpPetalPoint_00_neg hε
  have hsq : ‖symm2 s 0 (-1) - sdpPetalPoint ε‖ ^ 2 < ‖symm2 t 0 (-1) - sdpPetalPoint ε‖ ^ 2 := by
    conv_lhs => rw [eq_symm2 (sdpPetalPoint ε)]
    conv_rhs => rw [eq_symm2 (sdpPetalPoint ε)]
    rw [sub_symm2, sub_symm2, norm_symm2_sq, norm_symm2_sq]
    have hdiff : (t - (sdpPetalPoint ε).toMatrix 0 0) ^ 2 -
        (s - (sdpPetalPoint ε).toMatrix 0 0) ^ 2 =
        (t - s) * (t + s - 2 * (sdpPetalPoint ε).toMatrix 0 0) := by ring
    have hpos : 0 < (t - s) * (t + s - 2 * (sdpPetalPoint ε).toMatrix 0 0) :=
      mul_pos (sub_pos.mpr hst) (by linarith)
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_symm2_rpow_sub_sdpPetalPoint_pos {α ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    0 < ‖symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε‖ := by
  rw [norm_pos_iff, sub_ne_zero]; intro hEq
  have h00 := congrArg (fun M ↦ M.toMatrix 0 0) hEq
  simp only [toMatrix_symm2_00] at h00
  linarith [Real.rpow_pos_of_pos hε.1 α, sdpPetalPoint_00_neg hε]

/-- Exact vanishing modulus of `sdpTwoRegion1 t₁ α` for $t_1 \ge 1$, $\alpha \ge 0$, and
$\varepsilon \in (0, 1 / 2]$, attained at $t = \varepsilon^\alpha$. -/
theorem vanishingModulus_sdpTwoRegion1_eq {t₁ α ε : ℝ} (ht₁ : 1 ≤ t₁) (hα : 0 ≤ α)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion1 t₁ α) ε =
      (ε ^ 2 * √(1 + ε ^ 2 / 3)) / ‖symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε‖ := by
  have hrpow_le : ε ^ α ≤ t₁ := (Real.rpow_le_one hε.1.le (by linarith [hε.2]) hα).trans ht₁
  have hZ₀_mem : symm2 (ε ^ α) 0 (-1) ∈ sdpTwoRegion1 t₁ α ε := ⟨ε ^ α, ⟨le_rfl, hrpow_le⟩, rfl⟩
  have hval : ∀ {t : ℝ}, t ∈ Set.Icc (ε ^ α) t₁ →
      ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoCenterParam ε)
          (symm2 t 0 (-1))‖ /
        Metric.infDist (symm2 t 0 (-1))
          (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoCenterParam ε))) =
      (ε ^ 2 * √(1 + ε ^ 2 / 3)) / ‖symm2 t 0 (-1) - sdpPetalPoint ε‖ := fun {t} ht ↦ by
    rw [norm_residualMap_sdpTwoCenter_of_mem_ray ε (sdpTwoRegion1_subset_sdpCenterRay hε.1
      ⟨t, ht, rfl⟩), fixedPoints_sdpTwoCenterParam hε.1, Metric.infDist_singleton, dist_eq_norm]
  rw [vanishingModulus_apply, srRatioSet_def,
    csSup_image_eq_of_forall_le hZ₀_mem (fun Z hZ ↦ ?_), hval ⟨le_rfl, hrpow_le⟩]
  obtain ⟨t, ht, rfl⟩ := hZ
  rw [hval ht, hval ⟨le_rfl, hrpow_le⟩]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg ε) (Real.sqrt_nonneg _))
    (norm_symm2_rpow_sub_sdpPetalPoint_pos hε)
    ((strictMonoOn_norm_symm2_sub_sdpPetalPoint hε).monotoneOn
      (Set.mem_Ici.mpr (Real.rpow_pos_of_pos hε.1 α).le)
      (Set.mem_Ici.mpr ((Real.rpow_pos_of_pos hε.1 α).le.trans ht.1)) ht.1)

private lemma symm2_sub_sdpPetalPoint_decomp (t ε : ℝ) :
    symm2 t 0 (-1) - sdpPetalPoint ε = t • sdpE11 - (sdpPetalPoint ε - sdpRayEndpoint) := by
  have h1 : symm2 t 0 (-1) - sdpRayEndpoint = t • sdpE11 := by
    rw [sdpRayEndpoint_def, sdpE11_def, sub_symm2, smul_symm2, symm2_inj]
    exact ⟨by ring, by ring, by ring⟩
  rw [← h1]; abel

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero hp)

private lemma tendsto_sqrt_one_add_sq_div_three :
    Tendsto (fun ε : ℝ ↦ √(1 + ε ^ 2 / 3)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : Continuous fun ε : ℝ ↦ √(1 + ε ^ 2 / 3) :=
    Real.continuous_sqrt.comp (continuous_const.add ((continuous_pow 2).div_const 3))
  have h1 : √(1 + (0 : ℝ) ^ 2 / 3) = 1 := by simp
  simpa only [h1] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)

private lemma tendsto_sq_nhdsGT_zero : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun ε : ℝ ↦ ε ^ 2) := continuous_pow 2
  simpa only [zero_pow two_ne_zero] using
    tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)

private lemma tendsto_norm_symm2_rpow_sub_div_rpow {α : ℝ} (hα : α < 1) :
    Tendsto (fun ε : ℝ ↦ ‖symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε‖ / ε ^ α)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have heq : (fun ε : ℝ ↦ (ε ^ α)⁻¹ • (symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ sdpE11 - (ε ^ (1 - α)) • (ε⁻¹ • (sdpPetalPoint ε - symm2 0 0 (-1))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hrpow_ne : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε α).ne'
    have hpow_id : (ε ^ α)⁻¹ = ε ^ (1 - α) * ε⁻¹ := by
      have hadd : ε ^ α * ε ^ (1 - α) = ε := by
        rw [← Real.rpow_add hε, add_sub_cancel, Real.rpow_one]
      field_simp [hrpow_ne, hε.ne']; linarith
    rw [symm2_sub_sdpPetalPoint_decomp, sdpRayEndpoint_def, smul_sub, smul_smul,
      inv_mul_cancel₀ hrpow_ne, one_smul, smul_smul, hpow_id]
  have hsub : Tendsto
      (fun ε : ℝ ↦ sdpE11 - (ε ^ (1 - α)) • (ε⁻¹ • (sdpPetalPoint ε - symm2 0 0 (-1))))
      (𝓝[>] (0 : ℝ)) (𝓝 sdpE11) := by
    have hsmul := (tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr hα)).smul
      tendsto_inv_smul_sdpPetalPoint_sub_endpoint
    rw [zero_smul] at hsmul
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmul
  have hnorm := (hsub.congr' heq.symm).norm
  rw [norm_sdpE11] at hnorm
  exact hnorm.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦ by
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hε α).le),
      div_eq_inv_mul])

/-- Exact asymptotic limit $\rho_\varepsilon^1 / \varepsilon^{2 - \alpha} \to 1$ for
`sdpTwoRegion1 t₁ α` whenever $t_1 \ge 1$ and $\alpha \in [0, 1)$. -/
theorem tendsto_vanishingModulus_sdpTwoRegion1_div {t₁ α : ℝ} (ht₁ : 1 ≤ t₁)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto
      (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion1 t₁ α) ε / ε ^ (2 - α))
      (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpTwoCenterParam (sdpTwoRegion1 t₁ α) ε / ε ^ (2 - α)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ √(1 + ε ^ 2 / 3) / (‖symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε‖ / ε ^ α) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hprod : ε ^ α * ε ^ (2 - α) = ε ^ 2 := by
      rw [← Real.rpow_add hε.1, add_sub_cancel, Real.rpow_two]
    rw [vanishingModulus_sdpTwoRegion1_eq ht₁ hα.1 hε, ← hprod]
    field_simp [(Real.rpow_pos_of_pos hε.1 α).ne', (Real.rpow_pos_of_pos hε.1 (2 - α)).ne',
      (norm_symm2_rpow_sub_sdpPetalPoint_pos hε).ne']
  have hdiv := tendsto_sqrt_one_add_sq_div_three.div
    (tendsto_norm_symm2_rpow_sub_div_rpow hα.2) one_ne_zero
  rw [div_one] at hdiv; exact hdiv.congr' heq.symm

/-- Tunable $\Theta(\varepsilon^{2 - \alpha})$ scaling of the vanishing modulus on
`sdpTwoRegion1 t₁ α` for $t_1 \ge 1$ and $\alpha \in [0, 1)$. -/
theorem isTheta_vanishingModulus_sdpTwoRegion1 {t₁ α : ℝ} (ht₁ : 1 ≤ t₁)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
      (sdpTwoRegion1 t₁ α) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (2 - α)) :=
  sdpIsTheta_of_tendsto_div one_ne_zero
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ (Real.rpow_pos_of_pos hε (2 - α)).ne')
    (tendsto_vanishingModulus_sdpTwoRegion1_div ht₁ hα)

/-- Boundary saturation limit $\rho_\varepsilon^1 / \varepsilon \to 1 / 2$ at $\alpha = 1$. -/
theorem tendsto_vanishingModulus_sdpTwoRegion1_one_div {t₁ : ℝ} (ht₁ : 1 ≤ t₁) :
    Tendsto
      (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion1 t₁ 1) ε / ε)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hden_lim : Tendsto (fun ε : ℝ ↦ ‖symm2 (ε ^ (1 : ℝ)) 0 (-1) - sdpPetalPoint ε‖ / ε)
      (𝓝[>] 0) (𝓝 2) := by
    have heq_vec : (fun ε : ℝ ↦ ε⁻¹ • (symm2 (ε ^ (1 : ℝ)) 0 (-1) - sdpPetalPoint ε))
        =ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ sdpE11 - ε⁻¹ • (sdpPetalPoint ε - symm2 0 0 (-1)) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦ by
        dsimp only
        rw [Real.rpow_one, symm2_sub_sdpPetalPoint_decomp, sdpRayEndpoint_def, smul_sub, smul_smul,
          inv_mul_cancel₀ hε.ne', one_smul]
    have hnorm := ((tendsto_const_nhds.sub tendsto_inv_smul_sdpPetalPoint_sub_endpoint).congr'
      heq_vec.symm).norm
    have hnorm_val : ‖sdpE11 - sdpA1‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp (by
      rw [sdpE11_def, sdpA1_def, sub_symm2, norm_symm2_sq]; norm_num)
    rw [hnorm_val] at hnorm
    exact hnorm.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦ by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), div_eq_inv_mul])
  have heq : (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpTwoCenterParam (sdpTwoRegion1 t₁ 1) ε / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ √(1 + ε ^ 2 / 3) / (‖symm2 (ε ^ (1 : ℝ)) 0 (-1) - sdpPetalPoint ε‖ / ε) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [vanishingModulus_sdpTwoRegion1_eq ht₁ zero_le_one hε]
    field_simp [hε.1.ne', (norm_symm2_rpow_sub_sdpPetalPoint_pos hε).ne']
  exact (tendsto_sqrt_one_add_sq_div_three.div hden_lim two_ne_zero).congr' heq.symm

/-- Strict saturation limit $\rho_\varepsilon^1 / \varepsilon \to 1 / \sqrt{3}$ for
$\alpha > 1$. -/
theorem tendsto_vanishingModulus_sdpTwoRegion1_of_one_lt_div {t₁ α : ℝ} (ht₁ : 1 ≤ t₁)
    (hα : 1 < α) :
    Tendsto
      (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion1 t₁ α) ε / ε)
      (𝓝[>] 0) (𝓝 (1 / √3)) := by
  have hden_lim : Tendsto (fun ε : ℝ ↦ ‖symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε‖ / ε)
      (𝓝[>] 0) (𝓝 √3) := by
    have heq_vec : (fun ε : ℝ ↦ ε⁻¹ • (symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε))
        =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ (ε ^ (α - 1)) • sdpE11 - ε⁻¹ • (sdpPetalPoint ε - symm2 0 0 (-1)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hpow : ε⁻¹ * ε ^ α = ε ^ (α - 1) := by
        have hadd : ε * ε ^ (α - 1) = ε ^ α := by
          calc ε * ε ^ (α - 1) = ε ^ (1 : ℝ) * ε ^ (α - 1) := by rw [Real.rpow_one]
            _ = ε ^ α := by rw [← Real.rpow_add hε, add_sub_cancel]
        field_simp [hε.ne']; linarith
      rw [symm2_sub_sdpPetalPoint_decomp, sdpRayEndpoint_def, smul_sub, smul_smul, hpow]
    have hsmul := (tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr hα)).smul
      (tendsto_const_nhds (x := sdpE11))
    rw [zero_smul] at hsmul
    have hsub := hsmul.sub tendsto_inv_smul_sdpPetalPoint_sub_endpoint
    rw [zero_sub] at hsub
    have hnorm := (hsub.congr' heq_vec.symm).norm
    rw [norm_neg, norm_sdpA1] at hnorm
    exact hnorm.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦ by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), div_eq_inv_mul])
  have heq : (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpTwoCenterParam (sdpTwoRegion1 t₁ α) ε / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ √(1 + ε ^ 2 / 3) / (‖symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε‖ / ε) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [vanishingModulus_sdpTwoRegion1_eq ht₁ (zero_le_one.trans hα.le) hε]
    field_simp [hε.1.ne', (norm_symm2_rpow_sub_sdpPetalPoint_pos hε).ne']
  exact (tendsto_sqrt_one_add_sq_div_three.div hden_lim
    (Real.sqrt_pos.mpr (by norm_num)).ne').congr' heq.symm

/-- Saturated $\Theta(\varepsilon)$ vanishing-modulus scaling for all $\alpha \ge 1$. -/
theorem isTheta_vanishingModulus_sdpTwoRegion1_of_one_le {t₁ α : ℝ} (ht₁ : 1 ≤ t₁) (hα : 1 ≤ α) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
      (sdpTwoRegion1 t₁ α) =Θ[𝓝[>] 0] id := by
  rcases eq_or_lt_of_le hα with rfl | hgt
  · exact sdpIsTheta_of_tendsto_div (by norm_num)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ ne_of_gt hε)
      (tendsto_vanishingModulus_sdpTwoRegion1_one_div ht₁)
  · exact sdpIsTheta_of_tendsto_div (one_div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ ne_of_gt hε)
      (tendsto_vanishingModulus_sdpTwoRegion1_of_one_lt_div ht₁ hgt)

/-- `sdpTwoRegion1 t₁ α` is an afterimage slow region family of `sdpTwoCenterParam` with respect to
the frozen first petal `fun _ ↦ sdpTwoLimitParam` (with $\mu_\varepsilon \equiv 0$) for every
$t_1 \ge 1$ and $\alpha \ge 0$. -/
theorem isAfterimageSlowRegionFamily_sdpTwoRegion1 {t₁ α : ℝ} (ht₁ : 1 ≤ t₁) (hα : 0 ≤ α) :
    IsAfterimageSlowRegionFamily (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpTwoCenterParam (fun _ ↦ sdpTwoLimitParam) (sdpTwoRegion1 t₁ α) := by
  have hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (sdpTwoRegion1 t₁ α ε).Nonempty ∧
      Disjoint (sdpTwoRegion1 t₁ α ε)
        (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoCenterParam ε))) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [fixedPoints_sdpTwoCenterParam hε.1, Set.disjoint_singleton_right]
    exact ⟨⟨symm2 (ε ^ α) 0 (-1), ε ^ α,
      ⟨le_rfl, (Real.rpow_le_one hε.1.le (by linarith [hε.2]) hα).trans ht₁⟩, rfl⟩,
      fun hmem ↦ sdpPetalPoint_notMem_sdpCenterRay hε
        (sdpTwoRegion1_subset_sdpCenterRay hε.1 hmem)⟩
  have hbdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (srRatioSet (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpTwoCenterParam ε) (sdpTwoRegion1 t₁ α ε)) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    refine ⟨(ε ^ 2 * √(1 + ε ^ 2 / 3)) / ‖symm2 (ε ^ α) 0 (-1) - sdpPetalPoint ε‖, ?_⟩
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    dsimp only
    rw [norm_residualMap_sdpTwoCenter_of_mem_ray ε (sdpTwoRegion1_subset_sdpCenterRay hε.1
      ⟨t, ht, rfl⟩), fixedPoints_sdpTwoCenterParam hε.1, Metric.infDist_singleton, dist_eq_norm]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg ε) (Real.sqrt_nonneg _))
      (norm_symm2_rpow_sub_sdpPetalPoint_pos hε)
      ((strictMonoOn_norm_symm2_sub_sdpPetalPoint hε).monotoneOn
        (Set.mem_Ici.mpr (Real.rpow_pos_of_pos hε.1 α).le)
        (Set.mem_Ici.mpr ((Real.rpow_pos_of_pos hε.1 α).le.trans ht.1)) ht.1)
  have htend : Tendsto (vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpTwoCenterParam (sdpTwoRegion1 t₁ α)) (𝓝[>] 0) (𝓝 0) := by
    rcases lt_or_ge α 1 with hlt1 | hge1
    · have hmul := (tendsto_vanishingModulus_sdpTwoRegion1_div ht₁ ⟨hα, hlt1⟩).mul
        (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 2 - α))
      rw [mul_zero] at hmul
      exact hmul.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε (2 - α)).ne')
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, Tendsto (fun ε : ℝ ↦ vanishingModulus
          (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam (sdpTwoRegion1 t₁ α) ε / ε)
          (𝓝[>] 0) (𝓝 c) := by
        rcases eq_or_lt_of_le hge1 with rfl | hgt1
        · exact ⟨1 / 2, tendsto_vanishingModulus_sdpTwoRegion1_one_div ht₁⟩
        · exact ⟨1 / √3, tendsto_vanishingModulus_sdpTwoRegion1_of_one_lt_div ht₁ hgt1⟩
      have hmul := hc.mul (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id)
      rw [mul_zero] at hmul
      exact hmul.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
        div_mul_cancel₀ _ hε.ne')
  refine ⟨⟨hS, hbdd, htend⟩, fun _ ↦ 0, Eventually.of_forall fun _ ↦ le_rfl, tendsto_const_nhds,
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) _ hZ ↦ ?_⟩
  rw [norm_petal1DriftDefect_eq_zero (sdpTwoRegion1_subset_sdpCenterRay hε hZ)]

/-- Worst-case persistence horizon scaling $N_\varepsilon = \Theta(\varepsilon^{\alpha - 2})$ over
`sdpTwoRegion1 t₁ α` for $t_1 \ge 1$, $\alpha \in [0, 1)$, $0 < m_U \le M_U$, and
$\beta \in (0, 1)$. -/
theorem isTheta_persistenceSteps_sdpTwoRegion1 {t₁ α m_U M_U β : ℝ} (ht₁ : 1 ≤ t₁)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hm : 0 < m_U) (hM : m_U ≤ M_U) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ε : ℝ ↦ (persistenceSteps m_U M_U β
      (vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion1 t₁ α)) ε : ℝ)) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (α - 2)) := by
  set ρ := vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
    (sdpTwoRegion1 t₁ α)
  set c := (1 - β) * √(m_U / M_U)
  have hc_pos : 0 < c :=
    mul_pos (sub_pos.mpr hβ.2) (Real.sqrt_pos.mpr (div_pos hm (hm.trans_le hM)))
  have hρ_lim := tendsto_vanishingModulus_sdpTwoRegion1_div ht₁ hα
  have hρ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ρ ε := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hρ_lim).1 (1 / 2) (by norm_num)] with
      ε (hε : 0 < ε) hgt
    have hrpow_pos : 0 < ε ^ (2 - α) := Real.rpow_pos_of_pos hε (2 - α)
    have hmul := mul_pos (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hgt) hrpow_pos
    rwa [div_mul_cancel₀ _ hrpow_pos.ne'] at hmul
  have hupper_lim : Tendsto (fun ε : ℝ ↦ c * (ρ ε)⁻¹ / ε ^ (α - 2)) (𝓝[>] 0) (𝓝 c) := by
    have hdiv : Tendsto (fun ε : ℝ ↦ c / (ρ ε / ε ^ (2 - α))) (𝓝[>] 0) (𝓝 (c / 1)) :=
      tendsto_const_nhds.div hρ_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hρ_pos] with ε (hε : 0 < ε) hρε
    rw [show α - 2 = -(2 - α) by ring, Real.rpow_neg hε.le]
    field_simp [hρε.ne', (Real.rpow_pos_of_pos hε (2 - α)).ne']
  have hrem_zero : Tendsto (fun ε : ℝ ↦ 1 / ε ^ (α - 2)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_pos_nhdsGT_zero (by linarith [hα.2] : 0 < 2 - α)).congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
        change ε ^ (2 - α) = 1 / ε ^ (α - 2)
        rw [show α - 2 = -(2 - α) by ring, Real.rpow_neg hε.le, one_div, inv_inv]
  have hlower_lim : Tendsto (fun ε : ℝ ↦ c * (ρ ε)⁻¹ / ε ^ (α - 2) - 1 / ε ^ (α - 2))
      (𝓝[>] 0) (𝓝 c) := by simpa only [sub_zero] using hupper_lim.sub hrem_zero
  have hfloor_lim : Tendsto
      (fun ε : ℝ ↦ (persistenceSteps m_U M_U β ρ ε : ℝ) / ε ^ (α - 2)) (𝓝[>] 0) (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [persistenceSteps_apply, ← sub_div]
      exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le
        (Real.rpow_pos_of_pos hε (α - 2)).le
    · filter_upwards [self_mem_nhdsWithin, hρ_pos] with ε (hε : 0 < ε) hρε
      rw [persistenceSteps_apply]
      exact div_le_div_of_nonneg_right
        (Nat.floor_le (mul_nonneg hc_pos.le (inv_nonneg.mpr hρε.le)))
        (Real.rpow_pos_of_pos hε (α - 2)).le
  exact sdpIsTheta_of_tendsto_div hc_pos.ne'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ (Real.rpow_pos_of_pos hε (α - 2)).ne')
    hfloor_lim

end Region1AndSaturation

/-! ### 5. Second Slow Region (`sdpTwoRegion2`) and Two-Carrier Union -/

section Region2AndUnion

/-- Trimmed segment slow region
$\mathcal{S}_\varepsilon^2 = \{q(y) \mid y_-(\varepsilon) \le y \le (1 - \eta) y_+(\varepsilon)\}$.
-/
noncomputable def sdpTwoRegion2 (η ε : ℝ) : Set (Matrix.SymmFrobenius (Fin 2)) :=
  sdpSegmentPoint ε '' Set.Icc (sdpYMinus ε) ((1 - η) * sdpYPlus ε)

/-- Membership characterization for `sdpTwoRegion2`. -/
@[simp, grind =]
theorem mem_sdpTwoRegion2_iff {η ε : ℝ} {Z : Matrix.SymmFrobenius (Fin 2)} :
    Z ∈ sdpTwoRegion2 η ε ↔
      ∃ y ∈ Set.Icc (sdpYMinus ε) ((1 - η) * sdpYPlus ε), sdpSegmentPoint ε y = Z := Iff.rfl

private lemma sdpYPlus_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ sdpYPlus ε := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · simp [sdpYPlus_zero]
  · exact (sdpYPlus_pos hpos).le

/-- Inclusion $\mathcal{S}_\varepsilon^2 \subseteq V_\varepsilon^{\mathrm{p}, 2}$ for
$\eta \in (0, 1)$ and $\varepsilon \ge 0$. -/
theorem sdpTwoRegion2_subset_sdpPetal2Segment {η ε : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 ≤ ε) : sdpTwoRegion2 η ε ⊆ sdpPetal2Segment ε := by
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
  exact ⟨y, ⟨hy1, hy2.trans (mul_le_of_le_one_left (sdpYPlus_nonneg hε) (by linarith [hη.1]))⟩, rfl⟩

/-- Displacement identity $q(y) - Z_\varepsilon = (y - y_+(\varepsilon)) A_1 - X_\varepsilon$. -/
theorem sdpSegmentPoint_sub_sdpPetalPoint (ε y : ℝ) :
    sdpSegmentPoint ε y - sdpPetalPoint ε = (y - sdpYPlus ε) • sdpA1 - sdpPrimalOpt ε := by
  rw [sdpPetalPoint_eq_sdpSegmentPoint_add_primalOpt, ← sub_sub, sdpSegmentPoint_sub]

/-- Primal constraint pairing $\langle A_1, X_\varepsilon \rangle_F = \varepsilon^3$ for
$\varepsilon \ge 0$. -/
theorem inner_sdpA1_sdpPrimalOpt {ε : ℝ} (hε : 0 ≤ ε) : ⟪sdpA1, sdpPrimalOpt ε⟫_ℝ = ε ^ 3 := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · simp [sdpPrimalOpt_zero]
  · have hkkt : (sdpPrimalOpt ε, sdpYPlus ε, sdpDualSlack ε) ∈
        kktSet (ProperCone.psdCone (Fin 2)) (sdpHolderPetalParam ε) := by
      rw [kktSet_sdpHolderPetalParam hpos]; exact Set.mem_singleton _
    exact (mem_kktSet_iff.mp hkkt).primalFeasible.2

/-- Exact squared distance $\|q(y) - Z_\varepsilon\|_F^2 = 3(y - y_+)^2 - 2(y - y_+)\varepsilon^3
+ \|X_\varepsilon\|_F^2$ for $\varepsilon \ge 0$. -/
theorem norm_sdpSegmentPoint_sub_sdpPetalPoint_sq {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    ‖sdpSegmentPoint ε y - sdpPetalPoint ε‖ ^ 2 =
      3 * (y - sdpYPlus ε) ^ 2 - 2 * (y - sdpYPlus ε) * ε ^ 3 + ‖sdpPrimalOpt ε‖ ^ 2 := by
  rw [sdpSegmentPoint_sub_sdpPetalPoint, norm_sub_sq_real, norm_smul, mul_pow, norm_sdpA1_sq,
    Real.norm_eq_abs, sq_abs, real_inner_smul_left, inner_sdpA1_sdpPrimalOpt hε]
  ring

/-- Antitonicity of $y \mapsto \|q(y) - Z_\varepsilon\|_F$ on $(-\infty, y_+(\varepsilon)]$ for
$\varepsilon \ge 0$. -/
theorem antitoneOn_norm_sdpSegmentPoint_sub_sdpPetalPoint {ε : ℝ} (hε : 0 ≤ ε) :
    AntitoneOn (fun y : ℝ ↦ ‖sdpSegmentPoint ε y - sdpPetalPoint ε‖) (Set.Iic (sdpYPlus ε)) := by
  intro y₁ _ y₂ hy₂ hy₁₂
  have hu₂ : 0 ≤ sdpYPlus ε - y₂ := sub_nonneg.mpr (Set.mem_Iic.mp hy₂)
  have hu₁₂ : sdpYPlus ε - y₂ ≤ sdpYPlus ε - y₁ := by linarith
  have hsq : ‖sdpSegmentPoint ε y₂ - sdpPetalPoint ε‖ ^ 2 ≤
      ‖sdpSegmentPoint ε y₁ - sdpPetalPoint ε‖ ^ 2 := by
    rw [norm_sdpSegmentPoint_sub_sdpPetalPoint_sq hε y₂,
      norm_sdpSegmentPoint_sub_sdpPetalPoint_sq hε y₁]
    linarith [pow_le_pow_left₀ hu₂ hu₁₂ 2, mul_le_mul_of_nonneg_right hu₁₂ (pow_nonneg hε 3)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Minimum dislocation $D_\varepsilon^2 = \|q((1 - \eta) y_+(\varepsilon)) - Z_\varepsilon\|_F$
from `sdpTwoRegion2 η ε` to $Z_\varepsilon$. -/
noncomputable def sdpRegion2MinDist (η ε : ℝ) : ℝ :=
  ‖sdpSegmentPoint ε ((1 - η) * sdpYPlus ε) - sdpPetalPoint ε‖

/-- Lower bound $\sqrt{3}\,\eta y_+(\varepsilon) \le D_\varepsilon^2$ for $\eta \in (0, 1)$ and
$\varepsilon \ge 0$. -/
theorem sqrt_three_mul_le_sdpRegion2MinDist {η ε : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 ≤ ε) : √3 * η * sdpYPlus ε ≤ sdpRegion2MinDist η ε := by
  have hη_nn : 0 ≤ η := hη.1.le
  have hy_nn : 0 ≤ sdpYPlus ε := sdpYPlus_nonneg hε
  have hsq : (√3 * η * sdpYPlus ε) ^ 2 ≤ sdpRegion2MinDist η ε ^ 2 := by
    rw [sdpRegion2MinDist, norm_sdpSegmentPoint_sub_sdpPetalPoint_sq hε,
      show (1 - η) * sdpYPlus ε - sdpYPlus ε = -η * sdpYPlus ε by ring,
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hlin_nn : 0 ≤ 2 * (η * sdpYPlus ε) * ε ^ 3 := by positivity
    nlinarith [sq_nonneg ‖sdpPrimalOpt ε‖]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

/-- Strict positivity $0 < D_\varepsilon^2$ for $\eta \in (0, 1)$ and $\varepsilon > 0$. -/
theorem sdpRegion2MinDist_pos {η ε : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    0 < sdpRegion2MinDist η ε :=
  (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hη.1) (sdpYPlus_pos hε)).trans_le
    (sqrt_three_mul_le_sdpRegion2MinDist hη hε.le)

private lemma trim_mem_Icc_sdpY {η ε : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    (1 - η) * sdpYPlus ε ∈ Set.Icc (sdpYMinus ε) ((1 - η) * sdpYPlus ε) :=
  ⟨(sdpYMinus_neg hε).le.trans (mul_nonneg (sub_pos.mpr hη.2).le (sdpYPlus_pos hε).le), le_rfl⟩

/-- Exact attainment of $\inf_{Z \in \mathcal{S}_\varepsilon^2} \mathrm{dist}(Z, \{Z_\varepsilon\})
= D_\varepsilon^2$ at $y = (1 - \eta) y_+(\varepsilon)$. -/
theorem sdpRegion2MinDist_eq_sInf_infDist {η ε : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    sInf ((fun Z ↦ Metric.infDist Z
      (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoCenterParam ε)))) ''
      sdpTwoRegion2 η ε) = sdpRegion2MinDist η ε := by
  rw [fixedPoints_sdpTwoCenterParam hε]
  let Z₀ := sdpSegmentPoint ε ((1 - η) * sdpYPlus ε)
  have hZ₀ : Z₀ ∈ sdpTwoRegion2 η ε := ⟨(1 - η) * sdpYPlus ε, trim_mem_Icc_sdpY hη hε, rfl⟩
  refine le_antisymm ?_ (le_csInf ⟨Metric.infDist Z₀ {sdpPetalPoint ε}, Z₀, hZ₀, rfl⟩ ?_)
  · have hbdd : BddBelow ((fun Z ↦ Metric.infDist Z {sdpPetalPoint ε}) '' sdpTwoRegion2 η ε) :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg⟩
    exact (csInf_le hbdd ⟨Z₀, hZ₀, rfl⟩).trans_eq
      (by dsimp only; rw [Metric.infDist_singleton, dist_eq_norm]; rfl)
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    dsimp only; rw [Metric.infDist_singleton, dist_eq_norm, sdpRegion2MinDist]
    have hy_top : (1 - η) * sdpYPlus ε ≤ sdpYPlus ε :=
      mul_le_of_le_one_left (sdpYPlus_pos hε).le (by linarith [hη.1])
    exact antitoneOn_norm_sdpSegmentPoint_sub_sdpPetalPoint hε.le
      (Set.mem_Iic.mpr (hy.2.trans hy_top)) (Set.mem_Iic.mpr hy_top) hy.2

/-- Exact vanishing modulus $\rho_\varepsilon^2 = (\varepsilon^3 / \sqrt{3}) / D_\varepsilon^2$
of `sdpTwoRegion2 η` for $\eta \in (0, 1)$ and $\varepsilon > 0$. -/
theorem vanishingModulus_sdpTwoRegion2_eq {η ε : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion2 η) ε =
      (ε ^ 3 / √3) / sdpRegion2MinDist η ε := by
  have hZ₀_mem : sdpSegmentPoint ε ((1 - η) * sdpYPlus ε) ∈ sdpTwoRegion2 η ε :=
    ⟨(1 - η) * sdpYPlus ε, trim_mem_Icc_sdpY hη hε, rfl⟩
  have hval : ∀ {y : ℝ}, y ∈ Set.Icc (sdpYMinus ε) ((1 - η) * sdpYPlus ε) →
      ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpTwoCenterParam ε)
          (sdpSegmentPoint ε y)‖ /
        Metric.infDist (sdpSegmentPoint ε y)
          (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoCenterParam ε))) =
      (ε ^ 3 / √3) / ‖sdpSegmentPoint ε y - sdpPetalPoint ε‖ := fun {y} hy ↦ by
    rw [norm_residualMap_sdpTwoCenter_of_mem_petal2Segment hε
      (sdpTwoRegion2_subset_sdpPetal2Segment hη hε.le ⟨y, hy, rfl⟩),
      fixedPoints_sdpTwoCenterParam hε, Metric.infDist_singleton, dist_eq_norm]
  rw [vanishingModulus_apply, srRatioSet_def,
    csSup_image_eq_of_forall_le hZ₀_mem (fun Z hZ ↦ ?_), hval (trim_mem_Icc_sdpY hη hε),
    sdpRegion2MinDist]
  obtain ⟨y, hy, rfl⟩ := hZ
  rw [hval hy, hval (trim_mem_Icc_sdpY hη hε)]
  have hy_top : (1 - η) * sdpYPlus ε ≤ sdpYPlus ε :=
    mul_le_of_le_one_left (sdpYPlus_pos hε).le (by linarith [hη.1])
  exact div_le_div_of_nonneg_left (by positivity) (sdpRegion2MinDist_pos hη hε)
    (antitoneOn_norm_sdpSegmentPoint_sub_sdpPetalPoint hε.le
      (Set.mem_Iic.mpr (hy.2.trans hy_top)) (Set.mem_Iic.mpr hy_top) hy.2)

/-- Exact limit $D_\varepsilon^2 / \varepsilon \to \sqrt{3}\,\eta$ for $\eta \in (0, 1)$. -/
theorem tendsto_sdpRegion2MinDist_div {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ sdpRegion2MinDist η ε / ε) (𝓝[>] 0) (𝓝 (√3 * η)) := by
  have hsq_eq : (fun ε : ℝ ↦ (sdpRegion2MinDist η ε / ε) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ 3 * η ^ 2 * (sdpYPlus ε / ε) ^ 2 +
        2 * η * (sdpYPlus ε / ε) * ε ^ 2 + (‖sdpPrimalOpt ε‖ / ε ^ 2) ^ 2 * ε ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [div_pow, sdpRegion2MinDist, norm_sdpSegmentPoint_sub_sdpPetalPoint_sq hε.le,
      show (1 - η) * sdpYPlus ε - sdpYPlus ε = -η * sdpYPlus ε by ring]
    field_simp [hε.ne']; ring
  have ht1 : Tendsto (fun ε : ℝ ↦ 3 * η ^ 2 * (sdpYPlus ε / ε) ^ 2) (𝓝[>] 0) (𝓝 (3 * η ^ 2)) := by
    simpa using (tendsto_sdpYPlus_div.pow 2).const_mul (3 * η ^ 2)
  have ht2 : Tendsto (fun ε : ℝ ↦ 2 * η * (sdpYPlus ε / ε) * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_sdpYPlus_div.const_mul (2 * η)).mul tendsto_sq_nhdsGT_zero
  have ht3 : Tendsto (fun ε : ℝ ↦ (‖sdpPrimalOpt ε‖ / ε ^ 2) ^ 2 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_norm_sdpPrimalOpt_div_sq.pow 2).mul tendsto_sq_nhdsGT_zero
  have hsq_lim : Tendsto (fun ε : ℝ ↦ (sdpRegion2MinDist η ε / ε) ^ 2) (𝓝[>] 0) (𝓝 (3 * η ^ 2)) :=
    by simpa using ((ht1.add ht2).add ht3).congr' hsq_eq.symm
  have hsqrt := (Real.continuous_sqrt.tendsto (3 * η ^ 2)).comp hsq_lim
  have hval : √(3 * η ^ 2) = √3 * η := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hη.1.le]
  rw [hval] at hsqrt
  exact hsqrt.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
    Real.sqrt_sq (div_nonneg (norm_nonneg _) hε.le))

/-- Exact quadratic vanishing-modulus limit $\rho_\varepsilon^2 / \varepsilon^2 \to 1 / (3\eta)$. -/
theorem tendsto_vanishingModulus_sdpTwoRegion2_div {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion2 η) ε / ε ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (3 * η))) := by
  have hsp3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpTwoCenterParam (sdpTwoRegion2 η) ε / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (1 / √3) / (sdpRegion2MinDist η ε / ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [vanishingModulus_sdpTwoRegion2_eq hη hε]
    field_simp [hε.ne', hsp3, (sdpRegion2MinDist_pos hη hε).ne']
  have hdiv := (tendsto_const_nhds (x := (1 / √3 : ℝ))).div (tendsto_sdpRegion2MinDist_div hη)
    (mul_ne_zero hsp3 hη.1.ne')
  have hval : (1 / √3) / (√3 * η) = 1 / (3 * η) := by
    calc (1 / √3) / (√3 * η) = 1 / ((√3 * √3) * η) := by ring
      _ = 1 / (3 * η) := by rw [Real.mul_self_sqrt (by norm_num)]
  rw [hval] at hdiv; exact hdiv.congr' heq.symm

/-- Exact $\Theta(\varepsilon^2)$ scaling of $\rho_\varepsilon^2$ on `sdpTwoRegion2 η`. -/
theorem isTheta_vanishingModulus_sdpTwoRegion2 {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
      (sdpTwoRegion2 η) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) :=
  sdpIsTheta_of_tendsto_div (one_div_ne_zero (mul_ne_zero three_ne_zero hη.1.ne'))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ (pow_pos hε 2).ne')
    (tendsto_vanishingModulus_sdpTwoRegion2_div hη)

/-- `sdpTwoRegion2 η` ($\eta \in (0, 1)$) is an afterimage slow region family of
`sdpTwoCenterParam` with respect to the moving second petal `sdpTwoPetal2Param` (with
$\mu_\varepsilon \equiv 0$), where neither parameter equals $\bar{\theta}$ for $\varepsilon > 0$. -/
theorem isAfterimageSlowRegionFamily_sdpTwoRegion2 {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    IsAfterimageSlowRegionFamily (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpTwoCenterParam sdpTwoPetal2Param (sdpTwoRegion2 η) ∧
      ∀ ε > 0, sdpTwoCenterParam ε ≠ sdpTwoLimitParam ∧
        sdpTwoPetal2Param ε ≠ sdpTwoLimitParam := by
  have hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (sdpTwoRegion2 η ε).Nonempty ∧ Disjoint (sdpTwoRegion2 η ε)
      (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpTwoCenterParam ε))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [fixedPoints_sdpTwoCenterParam hε, Set.disjoint_singleton_right]
    refine ⟨⟨sdpSegmentPoint ε ((1 - η) * sdpYPlus ε),
      (1 - η) * sdpYPlus ε, trim_mem_Icc_sdpY hη hε, rfl⟩, ?_⟩
    rintro ⟨y, hy, hEq⟩
    have hy_top : (1 - η) * sdpYPlus ε ≤ sdpYPlus ε :=
      mul_le_of_le_one_left (sdpYPlus_pos hε).le (by linarith [hη.1])
    have hanti : sdpRegion2MinDist η ε ≤ ‖sdpSegmentPoint ε y - sdpPetalPoint ε‖ :=
      antitoneOn_norm_sdpSegmentPoint_sub_sdpPetalPoint hε.le
        (Set.mem_Iic.mpr (hy.2.trans hy_top)) (Set.mem_Iic.mpr hy_top) hy.2
    rw [hEq, sub_self, norm_zero] at hanti
    exact not_lt_of_ge hanti (sdpRegion2MinDist_pos hη hε)
  have hbdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (srRatioSet (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpTwoCenterParam ε) (sdpTwoRegion2 η ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ⟨(ε ^ 3 / √3) / sdpRegion2MinDist η ε, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    dsimp only
    rw [norm_residualMap_sdpTwoCenter_of_mem_petal2Segment hε
      (sdpTwoRegion2_subset_sdpPetal2Segment hη hε.le ⟨y, hy, rfl⟩),
      fixedPoints_sdpTwoCenterParam hε, Metric.infDist_singleton, dist_eq_norm]
    have hy_top : (1 - η) * sdpYPlus ε ≤ sdpYPlus ε :=
      mul_le_of_le_one_left (sdpYPlus_pos hε).le (by linarith [hη.1])
    exact div_le_div_of_nonneg_left (by positivity) (sdpRegion2MinDist_pos hη hε)
      (antitoneOn_norm_sdpSegmentPoint_sub_sdpPetalPoint hε.le
        (Set.mem_Iic.mpr (hy.2.trans hy_top)) (Set.mem_Iic.mpr hy_top) hy.2)
  have htend : Tendsto (vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpTwoCenterParam (sdpTwoRegion2 η)) (𝓝[>] 0) (𝓝 0) := by
    have hmul := (tendsto_vanishingModulus_sdpTwoRegion2_div hη).mul tendsto_sq_nhdsGT_zero
    rw [mul_zero] at hmul
    exact hmul.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
      div_mul_cancel₀ _ (pow_pos hε 2).ne')
  refine ⟨⟨⟨hS, hbdd, htend⟩, fun _ ↦ 0, Eventually.of_forall fun _ ↦ le_rfl, tendsto_const_nhds,
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) _ hZ ↦ ?_⟩,
    fun _ hε ↦ ⟨sdpTwoCenterParam_ne_limit hε.ne', sdpTwoPetal2Param_ne_limit hε.ne'⟩⟩
  rw [norm_petal2DriftDefect_eq_zero hε (sdpTwoRegion2_subset_sdpPetal2Segment hη hε.le hZ)]

/-- The two-carrier union $\mathcal{S}_\varepsilon^1 \cup \mathcal{S}_\varepsilon^2$ is a slow
region family of `sdpTwoCenterParam`. -/
theorem isSlowRegionFamily_sdpTwoUnion {t₁ α η : ℝ} (ht₁ : 1 ≤ t₁) (hα : 0 ≤ α)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    IsSlowRegionFamily (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
      (fun ε ↦ sdpTwoRegion1 t₁ α ε ∪ sdpTwoRegion2 η ε) := by
  let S : Bool → ℝ → Set (Matrix.SymmFrobenius (Fin 2)) :=
    fun b ε ↦ if b then sdpTwoRegion1 t₁ α ε else sdpTwoRegion2 η ε
  have hSR : ∀ b : Bool, IsSlowRegionFamily (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpTwoCenterParam (S b) := fun b ↦ by
    cases b
    · exact (isAfterimageSlowRegionFamily_sdpTwoRegion2 hη).1.isSlowRegionFamily
    · exact (isAfterimageSlowRegionFamily_sdpTwoRegion1 ht₁ hα).isSlowRegionFamily
  have hunion : (fun ε ↦ ⋃ b : Bool, S b ε) = fun ε ↦ sdpTwoRegion1 t₁ α ε ∪ sdpTwoRegion2 η ε :=
    funext fun ε ↦ by ext Z; simp [S, Bool.exists_bool, or_comm]
  exact hunion ▸ isSlowRegionFamily_iUnion hSR

/-- Eventual maximum formula $\rho_\varepsilon(\mathcal{S}_\varepsilon^1 \cup
\mathcal{S}_\varepsilon^2) = \max(\rho_\varepsilon^1, \rho_\varepsilon^2)$. -/
theorem vanishingModulus_sdpTwoUnion_eq_max {t₁ α η : ℝ} (ht₁ : 1 ≤ t₁) (hα : 0 ≤ α)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (fun ε' ↦ sdpTwoRegion1 t₁ α ε' ∪ sdpTwoRegion2 η ε') ε =
      max (vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
            (sdpTwoRegion1 t₁ α) ε)
          (vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
            (sdpTwoRegion2 η) ε) := by
  let S : Bool → ℝ → Set (Matrix.SymmFrobenius (Fin 2)) :=
    fun b ε ↦ if b then sdpTwoRegion1 t₁ α ε else sdpTwoRegion2 η ε
  have hSR : ∀ b : Bool, IsSlowRegionFamily (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpTwoCenterParam (S b) := fun b ↦ by
    cases b
    · exact (isAfterimageSlowRegionFamily_sdpTwoRegion2 hη).1.isSlowRegionFamily
    · exact (isAfterimageSlowRegionFamily_sdpTwoRegion1 ht₁ hα).isSlowRegionFamily
  have hunion : (fun ε' ↦ ⋃ b : Bool, S b ε') =
      fun ε' ↦ sdpTwoRegion1 t₁ α ε' ∪ sdpTwoRegion2 η ε' :=
    funext fun ε' ↦ by ext Z; simp [S, Bool.exists_bool, or_comm]
  filter_upwards [vanishingModulus_iUnion_eq_ciSup hSR] with ε hε
  rw [← hunion, hε]
  let f : Bool → ℝ := fun b ↦
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam (S b) ε
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  change (⨆ b : Bool, f b) = max (f true) (f false)
  refine le_antisymm
    (ciSup_le fun b ↦ by cases b <;> [exact le_max_right _ _; exact le_max_left _ _])
    (max_le (le_ciSup hbdd true) (le_ciSup hbdd false))

/-- Dominant $\Theta(\varepsilon^{2 - \alpha})$ vanishing modulus of the union
`sdpTwoRegion1 t₁ α ε ∪ sdpTwoRegion2 η ε` for $t_1 \ge 1$, $\alpha \in [0, 1)$, and
$\eta \in (0, 1)$. -/
theorem isTheta_vanishingModulus_sdpTwoUnion {t₁ α η : ℝ} (ht₁ : 1 ≤ t₁)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
      (fun ε ↦ sdpTwoRegion1 t₁ α ε ∪ sdpTwoRegion2 η ε) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ (2 - α)) := by
  have hlim2 : Tendsto
      (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (sdpTwoRegion2 η) ε / ε ^ (2 - α))
      (𝓝[>] 0) (𝓝 (if α = 0 then 1 / (3 * η) else 0)) := by
    by_cases hα0 : α = 0
    · subst hα0
      simpa only [↓reduceIte, sub_zero, Real.rpow_two] using
        tendsto_vanishingModulus_sdpTwoRegion2_div hη
    · simp only [hα0, ↓reduceIte]
      have hmul := (tendsto_vanishingModulus_sdpTwoRegion2_div hη).mul
        (tendsto_rpow_pos_nhdsGT_zero (lt_of_le_of_ne hα.1 (Ne.symm hα0)))
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hprod : ε ^ (2 - α) * ε ^ α = ε ^ 2 := by
        rw [← Real.rpow_add hε, sub_add_cancel, Real.rpow_two]
      rw [← hprod]
      field_simp [(Real.rpow_pos_of_pos hε (2 - α)).ne', (Real.rpow_pos_of_pos hε α).ne']
  have hmax_lim : Tendsto
      (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpTwoCenterParam
        (fun ε' ↦ sdpTwoRegion1 t₁ α ε' ∪ sdpTwoRegion2 η ε') ε / ε ^ (2 - α))
      (𝓝[>] 0) (𝓝 (max 1 (if α = 0 then 1 / (3 * η) else 0))) := by
    refine ((tendsto_vanishingModulus_sdpTwoRegion1_div ht₁ hα).max hlim2).congr' ?_
    filter_upwards [self_mem_nhdsWithin, vanishingModulus_sdpTwoUnion_eq_max ht₁ hα.1 hη] with
      ε (hε : 0 < ε) hmax
    rw [hmax, max_div_div_right (Real.rpow_pos_of_pos hε (2 - α)).le]
  exact sdpIsTheta_of_tendsto_div (zero_lt_one.trans_le (le_max_left _ _)).ne'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ (Real.rpow_pos_of_pos hε (2 - α)).ne')
    hmax_lim

end Region2AndUnion

end Papers.arxiv_2609_09449
