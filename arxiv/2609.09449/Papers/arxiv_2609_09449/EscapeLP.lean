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

public import Papers.arxiv_2609_09449.AfterimageTheory
public import Papers.arxiv_2609_09449.PDHG
public import Papers.arxiv_2609_09449.SlowRegionCalculus

import PaperLib.Optimization.Conic.FinitelyGenerated
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Escape-to-the-Horizon Linear Programming Gallery Under PDHG

Complete analysis of the strongly-infeasible-limit, two-petal linear programming gallery example on
$X = \mathbb{R}^2$, $K = \mathbb{R}^2_+$, $Y = \mathbb{R}$ under the Chambolle–Pock Primal–Dual
Hybrid Gradient (PDHG) method (`arXiv:2609.09449v1`), proved under standard Lean axioms:

1. **Operators, parameter families, Hilbert–Schmidt gaps, and standing assumptions**:
   `escapePDHGVec`, `escapeOp` $\mathcal{A}_\varepsilon = [-1 \ \ \varepsilon]$, `escapeLimitOp`,
   adjoint, operator norm $\sqrt{1 + \varepsilon^2}$, Hilbert–Schmidt distance
   $|\varepsilon - \varepsilon'|$, parameters `escapeLimitParam`, `escapeCenterParam`, and
   `escapePetal2Param` with Euclidean gaps $|\varepsilon|$ and $|\xi_\varepsilon|$, and closed-ball
   verification of `StandingAssumptions`, `IsCenterFamily`, and `IsPetalFamily` for
   $\eta_x, \eta_y > 0$ with $\sqrt{\eta_x \eta_y} < 1$.
2. **Limit strong infeasibility, attained drift ray $\mathcal{R}_{\bar{\theta}}$, `(+, fin)` tag,
   and general LP polyhedral attainment**:
   closed cone image $\bar{\mathcal{A}}(\mathbb{R}^2_+) = (-\infty, 0]$ at distance $1$ from $1$,
   unbounded dual objective, empty limit KKT and fixed-point sets, constant residual
   $(0, 0, \eta_y)$ along `escapeLimitRay` and the Picard orbit from $0$, forward drift
   $v_{\bar{\theta}} = (0, 0, \eta_y)$ of dynamic norm $\sqrt{\eta_y}$, exact attainment
   $V_{\bar{\theta}} = \mathcal{R}_{\bar{\theta}}$, tag `(.pos, .fin)`, and polyhedral closedness of
   $\mathrm{ran}(\delta_\theta)$ ruling out `.inf` tags for PDHG on arbitrary standard-form LPs.
3. **Center solvability, escaping fixed point, and first slow region $\mathcal{S}_\varepsilon^1$**:
   singleton KKT set and fixed point $(0, 1/\varepsilon, 1/\varepsilon)$ with escape norm
   $D_\varepsilon = \sqrt{2}/\varepsilon \to \infty$, zero `horizonGap`, exact identity
   `escapeRegion = escapeRegion1`, ASR certification via
   `isAfterimageSlowRegionFamily_escapeToHorizon`, zero center–petal defect and dynamic residual
   norm $\sqrt{\eta_y}$ on `escapeRegion1`, and exact modulus $\rho_\varepsilon^1$ satisfying
   $\rho_\varepsilon^1 / \varepsilon \to \eta_y / \sqrt{2}$ ($\rho_\varepsilon^1 =
   \Theta(\varepsilon)$).
4. **Moving second petal, exact $\xi_\varepsilon$ cancellation on $\mathcal{S}_\varepsilon^2$, and
   two-carrier union**:
   singleton KKT and fixed-point set `escapeRegion2`
   $\{(0, (1 - \xi_\varepsilon)/\varepsilon, 1/\varepsilon)\}$, state-free defect
   $(0, 0, \eta_y \xi_\varepsilon)$, dislocation $\xi_\varepsilon / \varepsilon$, exact modulus
   $\rho_\varepsilon^2 = \eta_y \varepsilon$ independent of $\xi_\varepsilon$, ASR certification,
   and slow-region closure of $\mathcal{S}_\varepsilon^1 \cup \mathcal{S}_\varepsilon^2$.

## Main declarations

- Operators & standing assumptions: `escapePDHGVec`, `escapeOp`, `escapeLimitOp`,
  `adjoint_escapeOp`, `norm_escapeOp`, `hilbertSchmidtNorm_escapeOp_sub`, `escapeCost`,
  `escapeLimitParam`, `escapeCenterParam`, `escapePetal2Param`, `norm_escapeCenterParam_sub_limit`,
  `norm_escapeCenterParam_sub_petal2`, `standingAssumptions_pdhg_closedBall_escapeLimitParam`.
- Limit infeasibility, drift ray & LP attainment: `image_escapeOp_zero_nonnegOrthant`,
  `isClosed_image_escapeOp_zero_nonnegOrthant`, `infDist_one_Iic_zero`, `kktSet_escapeLimitParam`,
  `fixedPoints_pdhgMap_escapeLimitParam`, `escapeLimitRay`, `iterate_pdhgMap_escapeLimitParam_zero`,
  `forwardDrift_escapeLimitParam`, `metricNorm_forwardDrift_escapeLimitParam`,
  `residualMap_escapeLimitParam_eq_iff_mem_escapeLimitRay`, `shiftedFixedSet_escapeLimitParam`,
  `paramTag_escapeLimitParam`, `isClosed_range_residualMap_pdhgMap_nonnegOrthant`,
  `snd_paramTag_pdhgMap_nonnegOrthant_eq_fin`.
- Center escape & Region 1: `kktSet_escapeCenterParam`, `fixedPoints_pdhgMap_escapeCenterParam`,
  `paramTag_escapeCenterParam`, `horizonNormInf_escapeCenterParam`,
  `tendsto_horizonNormInf_escapeCenterParam_atTop`, `escapeRegion1`, `horizonGap_escapeLimitParam`,
  `escapeRegion_eq_escapeRegion1`, `isAfterimageSlowRegionFamily_escapeRegion1`,
  `residualMap_escapeCenterParam_of_mem_region1`,
  `metricNorm_residualMap_escapeCenterParam_of_mem_region1`, `vanishingModulus_escapeRegion1_eq`,
  `tendsto_vanishingModulus_escapeRegion1_div`, `isTheta_vanishingModulus_escapeRegion1`.
- Petal 2, Region 2 & union: `kktSet_escapePetal2Param`, `escapeRegion2`,
  `fixedPoints_pdhgMap_escapePetal2Param`, `paramTag_escapePetal2Param`,
  `residualMap_escapeCenterParam_sub_petal2`, `vanishingModulus_escapeRegion2_eq`,
  `isAfterimageSlowRegionFamily_escapeRegion2`, `isSlowRegionFamily_escapeUnion`,
  `vanishingModulus_escapeUnion_eq_max`.

## Source correspondence

Anchored to `sections/examples.tex`,
`figs/exp5/escape_horizon.tex`, and
`sections/appendix.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09449

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace ENNReal NNReal

private lemma escape_isTheta_of_tendsto_div_pos {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : ∀ᶠ x in l, 0 < g x)
    (htend : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) : f =Θ[l] g := by
  have hmem : Set.Ioo (c / 2) (2 * c) ∈ 𝓝 c := Ioo_mem_nhds (half_lt_self hc) (by linarith)
  have hev := (htend.eventually hmem).and hg
  refine ⟨IsBigO.of_bound (2 * c) ?_, IsBigO.of_bound (2 / c) ?_⟩
  · filter_upwards [hev] with x ⟨⟨hlo, hhi⟩, hgx⟩
    have hfx : 0 < f x := by nlinarith [mul_pos (half_pos hc) hgx, (lt_div_iff₀ hgx).mp hlo]
    rw [Real.norm_of_nonneg hfx.le, Real.norm_of_nonneg hgx.le]
    exact ((div_lt_iff₀ hgx).mp hhi).le
  · filter_upwards [hev] with x ⟨⟨hlo, _⟩, hgx⟩
    have hfx : 0 < f x := by nlinarith [mul_pos (half_pos hc) hgx, (lt_div_iff₀ hgx).mp hlo]
    rw [Real.norm_of_nonneg hgx.le, Real.norm_of_nonneg hfx.le]
    have h2 := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hgx).mp hlo).le (by positivity : 0 ≤ 2 / c)
    have h3 : (2 / c) * ((c / 2) * g x) = g x := by field_simp [hc.ne']
    linarith

/-! ### 1. Escape LP Operators, Parameters, Hilbert–Schmidt Gaps, and Standing Assumptions -/

section ProblemDataAndStanding

/-- Coordinate constructor $(x_1, x_2, y) \in \mathbb{R}^2 \times \mathbb{R}$ in
`PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ`. -/
noncomputable def escapePDHGVec (x₁ x₂ y : ℝ) : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ :=
  WithLp.toLp 2 (WithLp.toLp 2 ![x₁, x₂], y)

/-- Definitional formula for `escapePDHGVec`. -/
theorem escapePDHGVec_def (x₁ x₂ y : ℝ) :
    escapePDHGVec x₁ x₂ y = WithLp.toLp 2 (WithLp.toLp 2 ![x₁, x₂], y) := rfl

@[simp, grind =]
theorem escapePDHGVec_ofLp (x₁ x₂ y : ℝ) :
    (escapePDHGVec x₁ x₂ y).ofLp = (WithLp.toLp 2 ![x₁, x₂], y) := rfl

private lemma escapePDHGState_ext {z w : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ}
    (hx0 : z.ofLp.1.ofLp 0 = w.ofLp.1.ofLp 0) (hx1 : z.ofLp.1.ofLp 1 = w.ofLp.1.ofLp 1)
    (hy : z.ofLp.2 = w.ofLp.2) : z = w :=
  (WithLp.ext_iff 2).mpr (Prod.ext (by ext i; fin_cases i <;> assumption) hy)

@[simp]
theorem escapePDHGVec_zero : escapePDHGVec 0 0 0 = 0 :=
  escapePDHGState_ext (by simp) (by simp) (by simp)

private lemma escapePDHGVec_sub (x₁ x₂ y x₁' x₂' y' : ℝ) :
    escapePDHGVec x₁ x₂ y - escapePDHGVec x₁' x₂' y' =
      escapePDHGVec (x₁ - x₁') (x₂ - x₂') (y - y') :=
  escapePDHGState_ext (by simp) (by simp) (by simp)

/-- Squared Euclidean norm $\|(x_1, x_2, y)\|_{\mathcal{H}}^2 = x_1^2 + x_2^2 + y^2$. -/
theorem norm_sq_escapePDHGVec (x₁ x₂ y : ℝ) :
    ‖escapePDHGVec x₁ x₂ y‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + y ^ 2 := by
  rw [PDHGState.norm_sq, escapePDHGVec_ofLp, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Euclidean norm $\|(x_1, x_2, y)\|_{\mathcal{H}} = \sqrt{x_1^2 + x_2^2 + y^2}$. -/
theorem norm_escapePDHGVec (x₁ x₂ y : ℝ) :
    ‖escapePDHGVec x₁ x₂ y‖ = √(x₁ ^ 2 + x₂ ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_escapePDHGVec]

/-- Perturbed primal constraint operator $\mathcal{A}_\varepsilon(x) = -x_1 + \varepsilon x_2$
(`[-1  ε]`) on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def escapeOp (ε : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
    ε • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1

/-- Definitional formula for `escapeOp`. -/
theorem escapeOp_def (ε : ℝ) :
    escapeOp ε = -PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
      ε • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 := rfl

@[simp, grind =]
theorem escapeOp_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    escapeOp ε x = -x.ofLp 0 + ε * x.ofLp 1 := rfl

/-- Unperturbed limit constraint operator $\bar{\mathcal{A}}(x) = -x_1$ (`[-1  0]`). -/
noncomputable def escapeLimitOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := escapeOp 0

/-- Definitional equality `escapeLimitOp = escapeOp 0`. -/
theorem escapeLimitOp_def : escapeLimitOp = escapeOp 0 := rfl

@[simp, grind =]
theorem escapeLimitOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    escapeLimitOp x = -x.ofLp 0 := by simp [escapeLimitOp_def]

/-- Adjoint formula $\mathcal{A}_\varepsilon^*(y) = (-y, \varepsilon y)$ for `escapeOp ε`. -/
theorem adjoint_escapeOp (ε y : ℝ) :
    (escapeOp ε).adjoint y = WithLp.toLp 2 ![-y, ε * y] := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [escapeOp_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact operator norm $\|\mathcal{A}_\varepsilon\|_{\mathrm{op}} = \sqrt{1 + \varepsilon^2}$. -/
theorem norm_escapeOp (ε : ℝ) : ‖escapeOp ε‖ = √(1 + ε ^ 2) := by
  refine le_antisymm ((escapeOp ε).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_) ?_
  · have hsq : ‖escapeOp ε x‖ ^ 2 ≤ (√(1 + ε ^ 2) * ‖x‖) ^ 2 := by
      rw [escapeOp_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (ε * x.ofLp 0 + x.ofLp 1)]
    nlinarith [norm_nonneg (escapeOp ε x),
      mul_nonneg (Real.sqrt_nonneg (1 + ε ^ 2)) (norm_nonneg x)]
  · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, ε]
    have hu_sq : ‖u‖ ^ 2 = 1 + ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
    have hu_norm : ‖u‖ = √(1 + ε ^ 2) := by rw [← Real.sqrt_sq (norm_nonneg u), hu_sq]
    have hu_pos : 0 < ‖u‖ := by rw [hu_norm]; exact Real.sqrt_pos.mpr (by positivity)
    have hval : ‖escapeOp ε u‖ = √(1 + ε ^ 2) * ‖u‖ := by
      rw [hu_norm, ← sq, Real.sq_sqrt (by positivity), escapeOp_apply, Real.norm_eq_abs]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show -(-1 : ℝ) + ε * ε = 1 + ε ^ 2 by ring, abs_of_pos (by positivity)]
    exact le_of_mul_le_mul_right (hval ▸ (escapeOp ε).le_opNorm u) hu_pos

@[simp]
theorem norm_escapeOp_zero : ‖escapeOp 0‖ = 1 := by simp [norm_escapeOp]

/-- Exact Hilbert–Schmidt distance $\|\mathcal{A}_\varepsilon -
\mathcal{A}_{\varepsilon'}\|_{\mathrm{HS}} = |\varepsilon - \varepsilon'|$. -/
theorem hilbertSchmidtNorm_escapeOp_sub (ε ε' : ℝ) :
    (escapeOp ε - escapeOp ε').hilbertSchmidtNorm = |ε - ε'| := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let hb := b.toHilbertBasis
  have hsq : (escapeOp ε - escapeOp ε').hilbertSchmidtNorm ^ 2 = (ε - ε') ^ 2 := by
    rw [(escapeOp ε - escapeOp ε').sq_hilbertSchmidtNorm hb,
      (escapeOp ε - escapeOp ε').hilbertSchmidtEnergy_eq_ofReal_sq_frobenius hb,
      ENNReal.toReal_ofReal (sq_nonneg _), TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b,
      Fin.sum_univ_two]
    simp [b, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (escapeOp ε - escapeOp ε').hilbertSchmidtNorm_nonneg, hsq, Real.sqrt_sq_eq_abs]

/-- Primal objective vector $c = (0, 1) \in \mathbb{R}^2$ of the escape LP. -/
noncomputable def escapeCost : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Definitional formula for `escapeCost`. -/
theorem escapeCost_def : escapeCost = WithLp.toLp 2 ![0, 1] := rfl

/-- Limit and frozen first-petal parameter $\bar{\theta} = \theta_\varepsilon^{\mathrm{p}, 1} =
([-1 \ \ 0], 1, c)$. -/
noncomputable def escapeLimitParam : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ :=
  ⟨escapeOp 0, 1, escapeCost⟩

/-- Definitional formula for `escapeLimitParam`. -/
theorem escapeLimitParam_def : escapeLimitParam = ⟨escapeOp 0, 1, escapeCost⟩ := rfl

/-- Moving center parameter $\theta_\varepsilon^{\mathrm{c}} = ([-1 \ \ \varepsilon], 1, c)$. -/
noncomputable def escapeCenterParam (ε : ℝ) : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ :=
  ⟨escapeOp ε, 1, escapeCost⟩

/-- Definitional formula for `escapeCenterParam`. -/
theorem escapeCenterParam_def (ε : ℝ) : escapeCenterParam ε = ⟨escapeOp ε, 1, escapeCost⟩ := rfl

@[simp]
theorem escapeCenterParam_zero : escapeCenterParam 0 = escapeLimitParam := rfl

/-- Moving second-petal parameter $\theta_\varepsilon^{\mathrm{p}, 2} =
([-1 \ \ \varepsilon], 1 - \xi_\varepsilon, c)$. -/
noncomputable def escapePetal2Param (ξ : ℝ → ℝ) (ε : ℝ) :
    ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ :=
  ⟨escapeOp ε, 1 - ξ ε, escapeCost⟩

/-- Definitional formula for `escapePetal2Param`. -/
theorem escapePetal2Param_def (ξ : ℝ → ℝ) (ε : ℝ) :
    escapePetal2Param ξ ε = ⟨escapeOp ε, 1 - ξ ε, escapeCost⟩ := rfl

/-- Exact center–limit parameter gap $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\| =
|\varepsilon|$. -/
theorem norm_escapeCenterParam_sub_limit (ε : ℝ) :
    ‖escapeCenterParam ε - escapeLimitParam‖ = |ε| := by
  have hsq := ConicLPParam.norm_sq (escapeCenterParam ε - escapeLimitParam)
  simp only [escapeCenterParam_def, escapeLimitParam_def, ConicLPParam.sub_op, ConicLPParam.sub_rhs,
    ConicLPParam.sub_cost, sub_self, norm_zero, hilbertSchmidtNorm_escapeOp_sub, sub_zero, sq_abs,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), escapeCenterParam_def, escapeLimitParam_def, hsq,
    Real.sqrt_sq_eq_abs]

/-- Exact center–second-petal parameter gap $\|\theta_\varepsilon^{\mathrm{c}} -
\theta_\varepsilon^{\mathrm{p}, 2}\| = |\xi_\varepsilon|$. -/
theorem norm_escapeCenterParam_sub_petal2 (ξ : ℝ → ℝ) (ε : ℝ) :
    ‖escapeCenterParam ε - escapePetal2Param ξ ε‖ = |ξ ε| := by
  have hsq := ConicLPParam.norm_sq (escapeCenterParam ε - escapePetal2Param ξ ε)
  simp only [escapeCenterParam_def, escapePetal2Param_def, ConicLPParam.sub_op,
    ConicLPParam.sub_rhs, ConicLPParam.sub_cost, sub_self,
    ContinuousLinearMap.hilbertSchmidtNorm_zero, norm_zero, sub_sub_cancel, Real.norm_eq_abs,
    sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), escapeCenterParam_def, escapePetal2Param_def, hsq,
    Real.sqrt_sq_eq_abs]

/-- Exact second-petal–limit parameter gap $\|\theta_\varepsilon^{\mathrm{p}, 2} - \bar{\theta}\| =
\sqrt{\varepsilon^2 + \xi_\varepsilon^2}$. -/
theorem norm_escapePetal2Param_sub_limit (ξ : ℝ → ℝ) (ε : ℝ) :
    ‖escapePetal2Param ξ ε - escapeLimitParam‖ = √(ε ^ 2 + ξ ε ^ 2) := by
  have hsq := ConicLPParam.norm_sq (escapePetal2Param ξ ε - escapeLimitParam)
  simp only [escapePetal2Param_def, escapeLimitParam_def, ConicLPParam.sub_op, ConicLPParam.sub_rhs,
    ConicLPParam.sub_cost, sub_self, norm_zero, hilbertSchmidtNorm_escapeOp_sub, sub_zero,
    sub_sub_cancel_left, Real.norm_eq_abs, norm_neg, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), escapePetal2Param_def, escapeLimitParam_def, hsq]

private lemma tendsto_escapeOp_nhdsGT : Tendsto escapeOp (𝓝[>] (0 : ℝ)) (𝓝 (escapeOp 0)) := by
  have habs : Tendsto (fun ε : ℝ ↦ |ε - 0|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) habs
  let hb := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hfin : (escapeOp ε - escapeOp 0).hilbertSchmidtEnergy hb ≠ ∞ := by
    rw [(escapeOp ε - escapeOp 0).hilbertSchmidtEnergy_eq_ofReal_sq_frobenius hb]
    exact ENNReal.ofReal_ne_top
  simpa [hilbertSchmidtNorm_escapeOp_sub] using
    (escapeOp ε - escapeOp 0).norm_le_hilbertSchmidtNorm hb hfin

private lemma kktSet_escapeParam_of_pos {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    kktSet (ProperCone.nonnegOrthant (Fin 2)) ⟨escapeOp ε, b, escapeCost⟩ =
      {(WithLp.toLp 2 ![0, b / ε], 1 / ε, WithLp.toLp 2 ![1 / ε, 0])} := by
  ext ⟨x, y, s⟩
  rw [mem_kktSet_iff, isKKTPoint_iff, ProperCone.isSelfDual_nonnegOrthant (Fin 2),
    Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq]
  dsimp only
  rw [adjoint_escapeOp, escapeOp_apply, PiLp.inner_apply, Fin.sum_univ_two,
    ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  constructor
  · rintro ⟨hAx, hdual, hcompl, hxK, hsK⟩
    have hs0_eq : -y + s.ofLp 0 = 0 := by
      simpa [escapeCost] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hdual
    have hs1_eq : ε * y + s.ofLp 1 = 1 := by
      simpa [escapeCost] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hdual
    have hx0 := hxK 0; have hx1 := hxK 1; have hs0 := hsK 0; have hs1 := hsK 1
    have hx1_pos : 0 < x.ofLp 1 := pos_of_mul_pos_right (by linarith : 0 < ε * x.ofLp 1) hε.le
    have hs1_zero : s.ofLp 1 = 0 :=
      (mul_eq_zero.mp (by nlinarith [mul_nonneg hs0 hx0] : s.ofLp 1 * x.ofLp 1 = 0)).resolve_right
        hx1_pos.ne'
    have hy_eq : y = 1 / ε := eq_div_of_mul_eq hε.ne' (by linarith)
    have hs0_val : s.ofLp 0 = 1 / ε := by linarith
    have hx0_zero : x.ofLp 0 = 0 :=
      (mul_eq_zero.mp (by nlinarith : s.ofLp 0 * x.ofLp 0 = 0)).resolve_left
        (hs0_val ▸ one_div_pos.mpr hε).ne'
    have hx1_val : x.ofLp 1 = b / ε := eq_div_of_mul_eq hε.ne' (by linarith)
    refine ⟨by ext i; fin_cases i <;> simp [hx0_zero, hx1_val], hy_eq,
      by ext i; fin_cases i <;> simp [hs0_val, hs1_zero]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by simp; field_simp [hε.ne'], ?_, by simp,
      fun i ↦ by fin_cases i <;> simp [div_nonneg hb.le hε.le],
      fun i ↦ by fin_cases i <;> simp [hε.le]⟩
    ext i; fin_cases i
    · simp [escapeCost]
    · simp [escapeCost]; field_simp [hε.ne']

/-- Concrete PDHG step-size witness $\eta_x = \eta_y = 9 / 20 = 0.45$ satisfying
$\eta_x, \eta_y > 0$ and $\sqrt{\eta_x \eta_y} < 1$. -/
theorem pdhg_escape_step_nine_twentieths :
    (0 : ℝ) < 9 / 20 ∧ √((9 / 20 : ℝ) * (9 / 20)) < 1 :=
  ⟨by norm_num, by rw [Real.sqrt_mul_self (by norm_num)]; norm_num⟩

/-- For every $r_0 > 0$, `escapeCenterParam` is a center family in $\overline{B}(\bar{\theta}, r_0)$
converging to `escapeLimitParam`. -/
theorem isCenterFamily_escapeCenterParam_closedBall {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsCenterFamily (ProperCone.nonnegOrthant (Fin 2))
      (Metric.closedBall escapeLimitParam r₀) escapeLimitParam escapeCenterParam := by
  have htend : Tendsto escapeCenterParam (𝓝[>] (0 : ℝ)) (𝓝 escapeLimitParam) :=
    ConicLPParam.tendsto_iff.mpr ⟨tendsto_escapeOp_nhdsGT, tendsto_const_nhds, tendsto_const_nhds⟩
  refine IsCenterFamily.of_isClosed Metric.isClosed_closedBall ?_ htend
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ε ⟨hε0, hεr⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_escapeCenterParam_sub_limit, abs_of_pos hε0]
  refine ⟨hεr.le, ?_⟩
  rw [mem_kktDomain_iff, escapeCenterParam_def, kktSet_escapeParam_of_pos hε0 zero_lt_one]
  exact Set.singleton_nonempty _

/-- For every $r_0 > 0$ and $\xi_\varepsilon \to 0$ as $\varepsilon \downarrow 0$,
`escapePetal2Param ξ` is a petal family in $\overline{B}(\bar{\theta}, r_0)$ converging to
`escapeLimitParam`. -/
theorem isPetalFamily_escapePetal2Param_closedBall {r₀ : ℝ} (hr₀ : 0 < r₀) {ξ : ℝ → ℝ}
    (hξ : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsPetalFamily (Metric.closedBall escapeLimitParam r₀) escapeLimitParam
      (escapePetal2Param ξ) := by
  have hrhs : Tendsto (fun ε ↦ 1 - ξ ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hξ
  have htend : Tendsto (escapePetal2Param ξ) (𝓝[>] (0 : ℝ)) (𝓝 escapeLimitParam) :=
    ConicLPParam.tendsto_iff.mpr ⟨tendsto_escapeOp_nhdsGT, hrhs, tendsto_const_nhds⟩
  exact IsPetalFamily.of_isClosed Metric.isClosed_closedBall
    (htend.eventually (Metric.closedBall_mem_nhds escapeLimitParam hr₀)) htend

/-- Whenever $\eta_x, \eta_y > 0$ and $\sqrt{\eta_x \eta_y} < 1$, there exists $r_0 > 0$ such that
on $U = \overline{B}(\bar{\theta}, r_0)$ we have $\gamma_U < 1$, `StandingAssumptions` for PDHG,
`IsCenterFamily` for `escapeCenterParam`, and `IsPetalFamily` for both `fun _ ↦ escapeLimitParam`
and `escapePetal2Param ξ` (when $\xi_\varepsilon \to 0$). -/
theorem standingAssumptions_pdhg_closedBall_escapeLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    ∃ r₀ > 0,
      let U := Metric.closedBall escapeLimitParam r₀
      pdhgGamma ηx ηy U < 1 ∧
      IsCenterFamily K U escapeLimitParam escapeCenterParam ∧
      IsPetalFamily U escapeLimitParam (fun _ ↦ escapeLimitParam) ∧
      (∀ ξ : ℝ → ℝ, Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 0) →
        IsPetalFamily U escapeLimitParam (escapePetal2Param ξ)) ∧
      ∃ L_U : ℝ → ℝ, StandingAssumptions K U (pdhgMap K ηx ηy) (pdhgMetricOp ηx ηy)
        (fun _ ↦ 1 / 2) ((1 - pdhgGamma ηx ηy U) * (max ηx ηy)⁻¹)
        ((1 + pdhgGamma ηx ηy U) * (min ηx ηy)⁻¹) L_U := by
  set s := √(ηx * ηy)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hηx hηy)
  set r₀ := (1 - s) / (2 * s)
  have hr₀_pos : 0 < r₀ := div_pos (sub_pos.mpr hstep) (by positivity)
  let U := Metric.closedBall escapeLimitParam r₀
  have hne : U.Nonempty := ⟨escapeLimitParam, Metric.mem_closedBall_self hr₀_pos.le⟩
  have hγ_le : pdhgGamma ηx ηy U ≤ (1 + s) / 2 := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨θ, hθ, rfl⟩
    have hdist : ‖θ - escapeLimitParam‖ ≤ r₀ := by
      simpa [U, Metric.mem_closedBall, dist_eq_norm] using hθ
    have hop_le : ‖θ.op‖ ≤ 1 + r₀ := by
      calc ‖θ.op‖ = ‖escapeOp 0 + (θ - escapeLimitParam).op‖ := by
            rw [escapeLimitParam_def, ConicLPParam.sub_op, add_sub_cancel]
        _ ≤ ‖escapeOp 0‖ + ‖(θ - escapeLimitParam).op‖ := norm_add_le _ _
        _ ≤ 1 + r₀ := by
            rw [norm_escapeOp_zero]
            linarith [ConicLPParam.op_norm_le_norm (θ - escapeLimitParam)]
    calc s * ‖θ.op‖ ≤ s * (1 + r₀) := mul_le_mul_of_nonneg_left hop_le hs_pos.le
      _ = (1 + s) / 2 := by dsimp only [r₀]; field_simp [hs_pos.ne']; ring
  have hγ_lt : pdhgGamma ηx ηy U < 1 := by linarith
  exact ⟨r₀, hr₀_pos, hγ_lt, isCenterFamily_escapeCenterParam_closedBall hr₀_pos,
    isPetalFamily_const (Metric.mem_closedBall_self hr₀_pos.le),
    fun _ hξ ↦ isPetalFamily_escapePetal2Param_closedBall hr₀_pos hξ,
    standingAssumptions_pdhg _ (isCompact_closedBall _ _) hηx hηy hγ_lt⟩

end ProblemDataAndStanding

/-! ### 2. Limit Strong Infeasibility, Attained Drift Ray $\mathcal{R}_{\bar{\theta}}$, `(+, fin)`
Tag, and General LP Polyhedral Attainment -/

section LimitInfeasibilityAndDriftRay

/-- Exact cone image $\bar{\mathcal{A}}(\mathbb{R}^2_+) = (-\infty, 0]$ at the limit operator. -/
theorem image_escapeOp_zero_nonnegOrthant :
    escapeOp 0 '' (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.Iic 0 := by
  ext t
  simp only [Set.mem_image, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, escapeOp_apply,
    zero_mul, add_zero, Set.mem_Iic]
  refine ⟨fun ⟨x, hx, hxt⟩ ↦ by linarith [hx 0], fun ht ↦ ⟨WithLp.toLp 2 ![-t, 0], ?_, by simp⟩⟩
  intro i; fin_cases i <;> simp [ht]

/-- Closedness of the limit cone image $\bar{\mathcal{A}}(\mathbb{R}^2_+) = (-\infty, 0]$. -/
theorem isClosed_image_escapeOp_zero_nonnegOrthant :
    IsClosed (escapeOp 0 '' (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) :=
  image_escapeOp_zero_nonnegOrthant ▸ isClosed_Iic

/-- Strong primal infeasibility gap $\mathrm{dist}(1, (-\infty, 0]) = 1$. -/
theorem infDist_one_Iic_zero : Metric.infDist (1 : ℝ) (Set.Iic 0) = 1 := by
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0, le_rfl⟩).mpr fun t ht ↦ ?_)
  · simpa using Metric.infDist_le_dist_of_mem (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) (x := 1)
  · rw [Real.dist_eq, abs_of_pos (by linarith [Set.mem_Iic.mp ht])]; linarith [Set.mem_Iic.mp ht]

/-- Empty primal feasible set at the limit parameter $\bar{\theta}$. -/
theorem primalFeasible_escapeLimitParam :
    (ProperCone.nonnegOrthant (Fin 2)).primalFeasible (escapeOp 0) 1 = ∅ := by
  ext x; simp only [ProperCone.mem_primalFeasible_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hAx
  have hmem : (1 : ℝ) ∈ Set.Iic 0 := image_escapeOp_zero_nonnegOrthant ▸ ⟨x, hx, hAx⟩
  norm_num at hmem

/-- Limit dual feasible ray $\mathcal{D}_{\mathrm{dual}}(\bar{\theta}) = [0, \infty)$ and unbounded
dual objective $\sup_{y \ge 0} y = +\infty$. -/
theorem dualFeasible_and_dualOptVal_escapeLimitParam :
    (ProperCone.nonnegOrthant (Fin 2)).dualFeasible (escapeOp 0) escapeCost = Set.Ici 0 ∧
      (ProperCone.nonnegOrthant (Fin 2)).dualOptVal (escapeOp 0) 1 escapeCost = ⊤ := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  have hdf : K.dualFeasible (escapeOp 0) escapeCost = Set.Ici 0 := by
    ext y
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.isSelfDual_nonnegOrthant (Fin 2),
      ProperCone.mem_nonnegOrthant_iff, adjoint_escapeOp, Set.mem_Ici]
    refine ⟨fun h ↦ by simpa [escapeCost] using h 0, fun hy i ↦ ?_⟩
    fin_cases i <;> simp [escapeCost, hy]
  refine ⟨hdf, top_unique <| le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_⟩
  induction r using EReal.rec with
  | bot => exact bot_le
  | top => exact (lt_irrefl _ hr).elim
  | coe r =>
    have hmem : max r 0 ∈ K.dualFeasible (escapeOp 0) escapeCost := hdf ▸ le_max_right r 0
    have hle : ((max r 0 : ℝ) : EReal) ≤
        (ProperCone.nonnegOrthant (Fin 2)).dualOptVal (escapeOp 0) 1 escapeCost := by
      simpa [RCLike.inner_apply] using ProperCone.le_dualOptVal_of_mem (b := (1 : ℝ)) hmem
    exact (EReal.coe_le_coe_iff.mpr (le_max_left r 0)).trans hle

/-- Empty KKT set $\mathrm{KKT}(\bar{\theta}) = \emptyset$ at `escapeLimitParam`. -/
theorem kktSet_escapeLimitParam :
    kktSet (ProperCone.nonnegOrthant (Fin 2)) escapeLimitParam = ∅ := by
  ext p; simp only [mem_kktSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hp; have hf := hp.primalFeasible
  rw [escapeLimitParam_def, primalFeasible_escapeLimitParam] at hf; exact hf

/-- Empty PDHG fixed-point set $\mathrm{Fix}(T_{\bar{\theta}}) = \emptyset$ for
$\eta_x, \eta_y > 0$. -/
theorem fixedPoints_pdhgMap_escapeLimitParam {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) :
    fixedPoints (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy escapeLimitParam) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, fixedPoints_pdhgMap_nonempty_iff _ hηx hηy,
    mem_kktDomain_iff, kktSet_escapeLimitParam]
  exact Set.not_nonempty_empty

/-- Attained forward-drift dual ray $\mathcal{R}_{\bar{\theta}} = \{(0, 0, y) \mid y \ge 0\}$. -/
noncomputable def escapeLimitRay : Set (PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :=
  {escapePDHGVec 0 0 y | y ∈ Set.Ici (0 : ℝ)}

/-- Definitional formula for `escapeLimitRay`. -/
theorem escapeLimitRay_def : escapeLimitRay = {escapePDHGVec 0 0 y | y ∈ Set.Ici (0 : ℝ)} := rfl

@[simp, grind =]
theorem mem_escapeLimitRay_iff {z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ} :
    z ∈ escapeLimitRay ↔ ∃ y : ℝ, 0 ≤ y ∧ escapePDHGVec 0 0 y = z := Iff.rfl

private lemma pdhgXPlus_escapeParam_apply (ηx ε b : ℝ)
    (z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :
    pdhgXPlus (ProperCone.nonnegOrthant (Fin 2)) ηx ⟨escapeOp ε, b, escapeCost⟩ z =
      WithLp.toLp 2 ![max (z.ofLp.1.ofLp 0 - ηx * z.ofLp.2) 0,
        max (z.ofLp.1.ofLp 1 - ηx * (1 - ε * z.ofLp.2)) 0] := by
  ext i; rw [pdhgXPlus_def, ProperCone.nonnegOrthant_proj_apply, adjoint_escapeOp]
  fin_cases i
  · simp [escapeCost]
  · simp [escapeCost, mul_sub]

private lemma pdhgMap_escapeLimitParam_ray_point {ηx : ℝ} (ηy : ℝ) (hηx : 0 ≤ ηx) {y : ℝ}
    (hy : 0 ≤ y) :
    pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy escapeLimitParam (escapePDHGVec 0 0 y) =
      escapePDHGVec 0 0 (y + ηy) := by
  have hxp : pdhgXPlus (ProperCone.nonnegOrthant (Fin 2)) ηx escapeLimitParam
      (escapePDHGVec 0 0 y) = 0 := by
    rw [escapeLimitParam_def, pdhgXPlus_escapeParam_apply]
    ext i; fin_cases i <;>
      simp [max_eq_right (neg_nonpos.mpr (mul_nonneg hηx hy)), max_eq_right (neg_nonpos.mpr hηx)]
  rw [pdhgMap_def, pdhgYPlus_def, hxp]
  exact escapePDHGState_ext (by simp) (by simp) (by simp [escapeLimitParam_def])

/-- Along `escapeLimitRay`, the limit PDHG residual is constantly $(0, 0, \eta_y)$ ($\eta_x \ge 0$).
-/
theorem residualMap_escapeLimitParam_of_mem_ray {ηx : ℝ} (ηy : ℝ) (hηx : 0 ≤ ηx)
    {z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ} (hz : z ∈ escapeLimitRay) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeLimitParam z =
      escapePDHGVec 0 0 ηy := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [residualMap_apply, pdhgMap_escapeLimitParam_ray_point ηy hηx hy, escapePDHGVec_sub]
  exact escapePDHGState_ext (by simp) (by simp) (by simp)

/-- Picard orbit from the origin at $\bar{\theta}$: $(T_{\bar{\theta}})^k(0) = (0, 0, k \eta_y)$
for $\eta_x, \eta_y \ge 0$. -/
theorem iterate_pdhgMap_escapeLimitParam_zero {ηx ηy : ℝ} (hηx : 0 ≤ ηx) (hηy : 0 ≤ ηy) (k : ℕ) :
    (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy escapeLimitParam)^[k] 0 =
      escapePDHGVec 0 0 (k * ηy) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      pdhgMap_escapeLimitParam_ray_point ηy hηx (mul_nonneg (Nat.cast_nonneg k) hηy)]
    exact escapePDHGState_ext (by simp) (by simp) (by simp; ring)

/-- Constant residual $(0, 0, \eta_y)$ along every iterate of the Picard orbit from $0$ at
$\bar{\theta}$. -/
theorem residualMap_iterate_escapeLimitParam_zero {ηx ηy : ℝ} (hηx : 0 ≤ ηx) (hηy : 0 ≤ ηy)
    (k : ℕ) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeLimitParam
      ((pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy escapeLimitParam)^[k] 0) =
      escapePDHGVec 0 0 ηy := by
  rw [iterate_pdhgMap_escapeLimitParam_zero hηx hηy k]
  exact residualMap_escapeLimitParam_of_mem_ray ηy hηx
    ⟨k * ηy, mul_nonneg (Nat.cast_nonneg k) hηy, rfl⟩

/-- **Exact forward drift at `escapeLimitParam`**: under $\eta_x, \eta_y > 0$ and
$\sqrt{\eta_x \eta_y} < 1$, $v_{\bar{\theta}} = (0, 0, \eta_y)$. -/
theorem forwardDrift_escapeLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) :
    forwardDrift (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      escapeLimitParam = escapePDHGVec 0 0 ηy := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  have hγ : pdhgGamma ηx ηy {escapeLimitParam} < 1 := by
    rw [pdhgGamma_def, Set.image_singleton, csSup_singleton]
    simpa [escapeLimitParam_def] using hstep
  obtain ⟨_, hAss⟩ := standingAssumptions_pdhg K isCompact_singleton hηx hηy hγ
  have htend := tendsto_residualMap_iterate_forwardDrift hAss (Set.mem_singleton _) 0
  have hconst : Tendsto (fun k : ℕ ↦ residualMap (pdhgMap K ηx ηy) escapeLimitParam
      ((pdhgMap K ηx ηy escapeLimitParam)^[k] 0)) atTop (𝓝 (escapePDHGVec 0 0 ηy)) :=
    tendsto_const_nhds.congr fun k ↦
      (residualMap_iterate_escapeLimitParam_zero hηx.le hηy.le k).symm
  exact tendsto_nhds_unique htend hconst

private lemma metricNorm_pdhgMetricOp_escapeDriftVec (ηx : ℝ) {ηy : ℝ} (hηy : 0 < ηy)
    (θ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ) :
    metricNorm (pdhgMetricOp ηx ηy θ) (escapePDHGVec 0 0 ηy) = √ηy := by
  have h0 : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  rw [metricNorm_def, pdhgMetricOp_apply]
  simp only [WithLp.prod_inner_apply, escapePDHGVec_ofLp, h0, smul_zero, zero_add, map_zero,
    inner_zero_left, RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul,
    inv_mul_cancel₀ hηy.ne', one_mul]

/-- Dynamic $G_\theta$-norm $\|v_{\bar{\theta}}\|_{G_\theta} = \sqrt{\eta_y}$ at every parameter
$\theta \in \mathcal{D}$ ($\eta_x, \eta_y > 0$, $\sqrt{\eta_x \eta_y} < 1$). -/
theorem metricNorm_forwardDrift_escapeLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1)
    (θ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ) :
    metricNorm (pdhgMetricOp ηx ηy θ)
      (forwardDrift (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
        escapeLimitParam) = √ηy := by
  rw [forwardDrift_escapeLimitParam hηx hηy hstep]
  exact metricNorm_pdhgMetricOp_escapeDriftVec ηx hηy θ

/-- **Exact attainment characterization at `escapeLimitParam`**: for $\eta_x, \eta_y > 0$,
$\delta_{\bar{\theta}}(z) = (0, 0, \eta_y)$ if and only if $z \in \mathcal{R}_{\bar{\theta}}$. -/
theorem residualMap_escapeLimitParam_eq_iff_mem_escapeLimitRay {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeLimitParam z =
      escapePDHGVec 0 0 ηy ↔ z ∈ escapeLimitRay := by
  refine ⟨fun hres ↦ ?_, residualMap_escapeLimitParam_of_mem_ray ηy hηx.le⟩
  let K := ProperCone.nonnegOrthant (Fin 2)
  have h0 : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  have hxp_eq : pdhgXPlus K ηx escapeLimitParam z = z.ofLp.1 := by
    have hf := congrArg (fun v : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ ↦ v.ofLp.1) hres
    exact sub_eq_zero.mp (by simpa [residualMap_apply, pdhgMap_def, h0] using hf)
  have hcoord := hxp_eq
  rw [escapeLimitParam_def, pdhgXPlus_escapeParam_apply] at hcoord
  have hc0 : max (z.ofLp.1.ofLp 0 - ηx * z.ofLp.2) 0 = z.ofLp.1.ofLp 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hcoord
  have hc1 : max (z.ofLp.1.ofLp 1 - ηx * 1) 0 = z.ofLp.1.ofLp 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hcoord
  have hx1 : z.ofLp.1.ofLp 1 = 0 := by
    rcases le_or_gt 0 (z.ofLp.1.ofLp 1 - ηx * 1) with hle | hlt
    · rw [max_eq_left hle] at hc1; linarith
    · rwa [max_eq_right hlt.le, eq_comm] at hc1
  have hy_res : pdhgYPlus K ηx ηy escapeLimitParam z - z.ofLp.2 = ηy := by
    simpa [residualMap_apply, pdhgMap_def] using
      congrArg (fun v : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ ↦ v.ofLp.2) hres
  rw [pdhgYPlus_def, hxp_eq, show (2 : ℝ) • z.ofLp.1 - z.ofLp.1 = z.ofLp.1 by module,
    add_sub_cancel_left, escapeLimitParam_def] at hy_res
  simp only [escapeOp_apply, zero_mul, add_zero, sub_neg_eq_add, smul_eq_mul] at hy_res
  have hx0 : z.ofLp.1.ofLp 0 = 0 := by
    have h1 := mul_left_cancel₀ hηy.ne' (by linarith : ηy * (1 + z.ofLp.1.ofLp 0) = ηy * 1)
    linarith
  rw [hx0, zero_sub] at hc0
  have hy_nn : 0 ≤ z.ofLp.2 :=
    nonneg_of_mul_nonneg_right (neg_nonpos.mp (max_eq_right_iff.mp hc0)) hηx
  exact ⟨z.ofLp.2, hy_nn, escapePDHGState_ext (by rw [hx0]; simp) (by rw [hx1]; simp) rfl⟩

/-- **Shifted fixed-point set identity at `escapeLimitParam`**: under $\eta_x, \eta_y > 0$ and
$\sqrt{\eta_x \eta_y} < 1$, $V_{\bar{\theta}} = \mathcal{R}_{\bar{\theta}}$. -/
theorem shiftedFixedSet_escapeLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) :
    shiftedFixedSet (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      escapeLimitParam = escapeLimitRay := by
  ext z
  rw [mem_shiftedFixedSet_iff, forwardDrift_escapeLimitParam hηx hηy hstep,
    residualMap_escapeLimitParam_eq_iff_mem_escapeLimitRay hηx hηy]

/-- **Parameter tag `(.pos, .fin)` at `escapeLimitParam`**: under $\eta_x, \eta_y > 0$ and
$\sqrt{\eta_x \eta_y} < 1$, $\mathrm{tag}(\bar{\theta}) = (+, \mathrm{fin})$. -/
theorem paramTag_escapeLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) :
    paramTag (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      escapeLimitParam = (.pos, .fin) := by
  rw [Prod.ext_iff, fst_paramTag_eq_pos_iff, ← shiftedFixedSet_nonempty_iff_snd_paramTag_eq_fin,
    forwardDrift_escapeLimitParam hηx hηy hstep, shiftedFixedSet_escapeLimitParam hηx hηy hstep]
  refine ⟨fun h0 ↦ hηy.ne' ?_, ⟨0, 0, le_rfl, escapePDHGVec_zero⟩⟩
  simpa using congrArg (fun v : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ ↦ v.ofLp.2) h0

private noncomputable def pdhgOrthantPosMap {n : ℕ} {ι : Type*} (sgn : Fin n → Bool) :
    (Fin n ⊕ ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := WithLp.toLp 2 fun i ↦ if sgn i then p (.inl i) else 0
  map_add' p q := by apply PiLp.ext; intro i; by_cases hs : sgn i <;> simp [hs]
  map_smul' r p := by apply PiLp.ext; intro i; by_cases hs : sgn i <;> simp [hs]

private noncomputable def pdhgOrthantNegMap {n : ℕ} {ι : Type*} (sgn : Fin n → Bool) :
    (Fin n ⊕ ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := WithLp.toLp 2 fun i ↦ if sgn i then 0 else p (.inl i)
  map_add' p q := by apply PiLp.ext; intro i; by_cases hs : sgn i <;> simp [hs]
  map_smul' r p := by apply PiLp.ext; intro i; by_cases hs : sgn i <;> simp [hs]

private noncomputable def dualSignedSumMap {n m : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (b : Fin m → Y) : (Fin n ⊕ Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] Y where
  toFun p := ∑ j : Fin m, (p (.inr (.inl j)) - p (.inr (.inr j))) • b j
  map_add' p q := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply, ← add_smul]; congr 1; ring
  map_smul' r p := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]; congr 1; ring

private noncomputable def pdhgPieceLinearMap {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (ηx ηy : ℝ) (θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y) (b : Fin m → Y)
    (sgn : Fin n → Bool) :
    (Fin n ⊕ Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] PDHGState (EuclideanSpace ℝ (Fin n)) Y where
  toFun p :=
    let xp := pdhgOrthantPosMap sgn p
    let xn := pdhgOrthantNegMap sgn p
    let ay := θ.op.adjoint (dualSignedSumMap b p)
    WithLp.toLp 2 (xn + ηx • ay, (-ηy) • θ.op (xp + xn + ηx • ay))
  map_add' p q := by
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_ <;>
      simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, smul_add] <;> abel
  map_smul' r p := by
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, RingHom.id_apply, map_smul]; module
    · simp only [WithLp.ofLp_smul, Prod.smul_snd, RingHom.id_apply, map_smul,
        map_add, smul_add]
      module

private noncomputable def pdhgPieceConst {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ηx ηy : ℝ) (θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y) :
    PDHGState (EuclideanSpace ℝ (Fin n)) Y :=
  WithLp.toLp 2 ((-ηx) • θ.cost, ηy • (θ.rhs + θ.op (ηx • θ.cost)))

private noncomputable def pdhgPieceState {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (ηx : ℝ) (θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y) (b : Fin m → Y)
    (sgn : Fin n → Bool) (p : Fin n ⊕ Fin m ⊕ Fin m → ℝ) :
    PDHGState (EuclideanSpace ℝ (Fin n)) Y :=
  WithLp.toLp 2 (pdhgOrthantPosMap sgn p - pdhgOrthantNegMap sgn p +
    ηx • (θ.cost - θ.op.adjoint (dualSignedSumMap b p)),
    dualSignedSumMap b p)

private lemma residualMap_pdhgMap_pdhgPieceState {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (ηx ηy : ℝ) (θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y) (b : Fin m → Y)
    (sgn : Fin n → Bool) {p : Fin n ⊕ Fin m ⊕ Fin m → ℝ} (hp : ∀ k, 0 ≤ p k) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy) θ
      (pdhgPieceState ηx θ b sgn p) =
      pdhgPieceLinearMap ηx ηy θ b sgn p + pdhgPieceConst ηx ηy θ := by
  have hxp : pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ (pdhgPieceState ηx θ b sgn p) =
      pdhgOrthantPosMap sgn p := by
    rw [pdhgXPlus_def]
    have hw : (pdhgPieceState ηx θ b sgn p).ofLp.1 -
        ηx • (θ.cost - θ.op.adjoint (pdhgPieceState ηx θ b sgn p).ofLp.2) =
        pdhgOrthantPosMap sgn p - pdhgOrthantNegMap sgn p := by
      simp [pdhgPieceState]
    rw [hw]; apply PiLp.ext; intro i; rw [ProperCone.nonnegOrthant_proj_apply]
    dsimp only [pdhgOrthantPosMap, pdhgOrthantNegMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    by_cases hs : sgn i
    · simp [hs, max_eq_left (hp (.inl i))]
    · simp [hs, max_eq_right (neg_nonpos.mpr (hp (.inl i)))]
  rw [residualMap_apply, pdhgMap_def, pdhgYPlus_def, hxp]
  apply (WithLp.ext_iff 2).mpr
  rw [WithLp.ofLp_sub, WithLp.ofLp_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_add, pdhgPieceState, pdhgPieceLinearMap, pdhgPieceConst,
      LinearMap.coe_mk, AddHom.coe_mk]
    module
  · simp only [Prod.snd_sub, Prod.snd_add, pdhgPieceState, pdhgPieceLinearMap, pdhgPieceConst,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_sub_cancel_left]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub]
    module

private lemma isClosed_range_residualMap_of_basis (n : ℕ) {m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (bY : OrthonormalBasis (Fin m) ℝ Y) (ηx ηy : ℝ)
    (θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y) :
    IsClosed (Set.range (residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy) θ)) := by
  have hrange : Set.range (residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy) θ) =
      ⋃ sgn : Fin n → Bool, (fun v ↦ v + pdhgPieceConst ηx ηy θ) ''
        (pdhgPieceLinearMap ηx ηy θ (fun j ↦ bY j) sgn ''
          {p : Fin n ⊕ Fin m ⊕ Fin m → ℝ | ∀ k, 0 ≤ p k}) := by
    ext v; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨z, rfl⟩
      set w := z.ofLp.1 - ηx • (θ.cost - θ.op.adjoint z.ofLp.2)
      let sgn : Fin n → Bool := fun i ↦ decide (0 ≤ w.ofLp i)
      let p : Fin n ⊕ Fin m ⊕ Fin m → ℝ := Sum.elim (fun i ↦ |w.ofLp i|)
        (Sum.elim (fun j ↦ max ⟪bY j, z.ofLp.2⟫_ℝ 0) (fun j ↦ max (-⟪bY j, z.ofLp.2⟫_ℝ) 0))
      have hp : ∀ k, 0 ≤ p k := by rintro (i | j | j) <;> simp [p, abs_nonneg]
      have hy_eq : dualSignedSumMap (fun j ↦ bY j) p = z.ofLp.2 := by
        dsimp only [dualSignedSumMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← bY.sum_repr' z.ofLp.2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; dsimp only [p]; simp only [Sum.elim_inr, Sum.elim_inl]
        rcases le_total ⟪bY j, z.ofLp.2⟫_ℝ 0 with hj | hj
        · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj)]; ring
        · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]; ring
      have hw_eq : pdhgOrthantPosMap sgn p - pdhgOrthantNegMap sgn p = w := by
        apply PiLp.ext; intro i
        dsimp only [pdhgOrthantPosMap, pdhgOrthantNegMap, sgn, p, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, Sum.elim_inl]
        rcases le_or_gt 0 (w.ofLp i) with hi | hi
        · simp [hi, abs_of_nonneg hi]
        · simp [not_le.mpr hi, abs_of_neg hi]
      have hz_eq : pdhgPieceState ηx θ (fun j ↦ bY j) sgn p = z := by
        apply (WithLp.ext_iff 2).mpr
        dsimp only [pdhgPieceState]
        refine Prod.ext ?_ hy_eq
        rw [hw_eq, hy_eq]; dsimp only [w]; abel
      exact ⟨sgn, pdhgPieceLinearMap ηx ηy θ (fun j ↦ bY j) sgn p, ⟨p, hp, rfl⟩,
        (hz_eq ▸ residualMap_pdhgMap_pdhgPieceState ηx ηy θ (fun j ↦ bY j) sgn hp).symm⟩
    · rintro ⟨sgn, _, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨pdhgPieceState ηx θ (fun j ↦ bY j) sgn p,
        residualMap_pdhgMap_pdhgPieceState ηx ηy θ (fun j ↦ bY j) sgn hp⟩
  rw [hrange]
  exact isClosed_iUnion_of_finite fun sgn ↦
    ((Homeomorph.addRight (pdhgPieceConst ηx ηy θ)).isClosed_image).mpr
      (LinearMap.isClosed_image_nonneg (pdhgPieceLinearMap ηx ηy θ (fun j ↦ bY j) sgn))

/-- **Polyhedral closedness of the PDHG residual range on standard-form linear programs**: for any
$n \in \mathbb{N}$, finite-dimensional real Hilbert space $Y$, $\eta_x, \eta_y \in \mathbb{R}$, and
$\theta \in \mathcal{D}$, $\mathrm{ran}(\delta_\theta)$ is closed on $K = \mathbb{R}^n_+$. -/
theorem isClosed_range_residualMap_pdhgMap_nonnegOrthant (n : ℕ) {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ηx ηy : ℝ) (θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y) :
    IsClosed (Set.range (residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy) θ)) :=
  isClosed_range_residualMap_of_basis n (stdOrthonormalBasis ℝ Y) ηx ηy θ

/-- **Impossibility of `.inf` attainment tags for PDHG on standard-form linear programs**: for any
$n \in \mathbb{N}$, finite-dimensional $Y$, $\eta_x, \eta_y > 0$, and $\theta$ satisfying
$\sqrt{\eta_x \eta_y} \|\theta.\mathrm{op}\| < 1$, `(paramTag (pdhgMetricOp ηx ηy) ... θ).2 = .fin`.
-/
theorem snd_paramTag_pdhgMap_nonnegOrthant_eq_fin (n : ℕ) {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {ηx ηy : ℝ} {θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) * ‖θ.op‖ < 1) :
    (paramTag (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy) θ).2 =
      .fin := by
  let K := ProperCone.nonnegOrthant (Fin n)
  rw [snd_paramTag_eq_fin_iff, forwardDrift_apply, metricForwardDrift_def]
  have hM := isMetricOperator_pdhgMetricOp hηx hηy hstep le_rfl
  have hT := isMetricAveraged_pdhgMap K hηx hηy hstep le_rfl
  have hR_eq : Set.range (fun z ↦ pdhgMap K ηx ηy θ z - z) =
      Set.range (residualMap (pdhgMap K ηx ηy) θ) :=
    congrArg Set.range (funext fun z ↦ (residualMap_apply _ _ z).symm)
  have hne : (closure (Set.range (fun z ↦ pdhgMap K ηx ηy θ z - z))).Nonempty :=
    ⟨_, subset_closure ⟨0, rfl⟩⟩
  have hconv := convex_closure_range_displacement_of_isMetricNonexpansive hM
    (IsMetricAveraged.isMetricNonexpansive hM hT)
  have hmem := metricProj_mem hM hne isClosed_closure hconv 0
  have hcl : closure (Set.range (fun z ↦ pdhgMap K ηx ηy θ z - z)) =
      Set.range (residualMap (pdhgMap K ηx ηy) θ) := by
    rw [hR_eq, (isClosed_range_residualMap_pdhgMap_nonnegOrthant n ηx ηy θ).closure_eq]
  rw [← hcl]; exact hmem

end LimitInfeasibilityAndDriftRay

/-! ### 3. Center Solvability, Escaping Fixed Point, and First Slow Region
$\mathcal{S}_\varepsilon^1$ -/

section CenterAndRegion1

/-- **Unique KKT triple of `escapeCenterParam ε`** for $\varepsilon > 0$:
$\mathrm{KKT}(\theta_\varepsilon^{\mathrm{c}}) = \{((0, 1/\varepsilon), 1/\varepsilon,
(1/\varepsilon, 0))\}$. -/
theorem kktSet_escapeCenterParam {ε : ℝ} (hε : 0 < ε) :
    kktSet (ProperCone.nonnegOrthant (Fin 2)) (escapeCenterParam ε) =
      {(WithLp.toLp 2 ![0, 1 / ε], 1 / ε, WithLp.toLp 2 ![1 / ε, 0])} := by
  simpa [escapeCenterParam_def] using kktSet_escapeParam_of_pos hε zero_lt_one

/-- Dual feasible interval $[0, 1/\varepsilon]$ and unique primal/dual optima of
`escapeCenterParam ε` for $\varepsilon > 0$. -/
theorem dualFeasible_and_optimal_escapeCenterParam {ε : ℝ} (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    K.dualFeasible (escapeOp ε) escapeCost = Set.Icc 0 (1 / ε) ∧
      (∀ x, K.IsPrimalOptimal (escapeOp ε) 1 escapeCost x ↔ x = WithLp.toLp 2 ![0, 1 / ε]) ∧
      (∀ y, K.IsDualOptimal (escapeOp ε) 1 escapeCost y ↔ y = 1 / ε) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  have hp_kkt : IsKKTPoint K (escapeCenterParam ε)
      (WithLp.toLp 2 ![0, 1 / ε], 1 / ε, WithLp.toLp 2 ![1 / ε, 0]) := by
    rw [← mem_kktSet_iff, kktSet_escapeCenterParam hε]; exact rfl
  obtain ⟨hx0, hy0, hgap, -⟩ := isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal.mp hp_kkt
  have hx0' : K.IsPrimalOptimal (escapeOp ε) 1 escapeCost (WithLp.toLp 2 ![0, 1 / ε]) := by
    rwa [escapeCenterParam_def] at hx0
  have hy0' : K.IsDualOptimal (escapeOp ε) 1 escapeCost (1 / ε) := by
    rwa [escapeCenterParam_def] at hy0
  refine ⟨?_, fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ h ▸ hx0'⟩, fun y ↦ ⟨fun hy ↦ ?_, fun h ↦ h ▸ hy0'⟩⟩
  · ext y
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.isSelfDual_nonnegOrthant (Fin 2),
      ProperCone.mem_nonnegOrthant_iff, adjoint_escapeOp, Set.mem_Icc]
    refine ⟨fun h ↦ ?_, fun ⟨hy1, hy2⟩ i ↦ ?_⟩
    · exact ⟨by simpa [escapeCost] using h 0,
        (le_div_iff₀' hε).mpr (by linarith [show 0 ≤ 1 - ε * y by simpa [escapeCost] using h 1])⟩
    · fin_cases i
      · simpa [escapeCost] using hy1
      · simp [escapeCost]; linarith [(le_div_iff₀' hε).mp hy2]
  · have hmem : (x, 1 / ε, escapeCost - (escapeOp ε).adjoint (1 / ε)) ∈
        kktSet K (escapeCenterParam ε) :=
      mem_kktSet_iff.mpr <| isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal.mpr
        ⟨by rwa [escapeCenterParam_def], hy0, hgap, rfl⟩
    rw [kktSet_escapeCenterParam hε, Set.mem_singleton_iff] at hmem; exact congrArg Prod.fst hmem
  · have hmem : (WithLp.toLp 2 ![0, 1 / ε], y, escapeCost - (escapeOp ε).adjoint y) ∈
        kktSet K (escapeCenterParam ε) :=
      mem_kktSet_iff.mpr <| isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal.mpr
        ⟨hx0, by rwa [escapeCenterParam_def], hgap, rfl⟩
    rw [kktSet_escapeCenterParam hε, Set.mem_singleton_iff] at hmem
    exact congrArg (fun p ↦ p.2.1) hmem

/-- **Unique escaping PDHG fixed point at `escapeCenterParam ε`**: for $\eta_x, \eta_y > 0$ and
$\varepsilon > 0$, $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) =
\{(0, 1/\varepsilon, 1/\varepsilon)\}$. -/
theorem fixedPoints_pdhgMap_escapeCenterParam {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    fixedPoints (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy (escapeCenterParam ε)) =
      {escapePDHGVec 0 (1 / ε) (1 / ε)} := by
  ext z
  rw [mem_fixedPoints_pdhgMap_iff _ hηx hηy (escapeCenterParam ε) z, ← mem_kktSet_iff,
    kktSet_escapeCenterParam hε, Set.mem_singleton_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    Prod.mk.injEq]
  refine ⟨fun ⟨hx, hy, _⟩ ↦ (WithLp.ext_iff 2).mpr (Prod.ext hx hy), fun h ↦ ?_⟩
  subst h; refine ⟨rfl, rfl, ?_⟩
  rw [escapeCenterParam_def, adjoint_escapeOp]
  ext i; fin_cases i
  · simp [escapeCost]
  · simp [escapeCost]; field_simp [hε.ne']; ring

/-- Parameter tag `(0, fin)` at `escapeCenterParam ε` whenever $\eta_x, \eta_y > 0$,
$\varepsilon > 0$, and $\sqrt{\eta_x \eta_y}\sqrt{1 + \varepsilon^2} < 1$. -/
theorem paramTag_escapeCenterParam {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) (hstep : √(ηx * ηy) * √(1 + ε ^ 2) < 1) :
    paramTag (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      (escapeCenterParam ε) = (.zero, .fin) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  have hγ : pdhgGamma ηx ηy {escapeCenterParam ε} < 1 := by
    rw [pdhgGamma_def, Set.image_singleton, csSup_singleton, escapeCenterParam_def, norm_escapeOp]
    exact hstep
  obtain ⟨_, hAss⟩ := standingAssumptions_pdhg K isCompact_singleton hηx hηy hγ
  refine (paramTag_eq_zero_fin_iff_mem_kktDomain hAss (Set.mem_singleton _)).mpr ?_
  rw [mem_kktDomain_iff, kktSet_escapeCenterParam hε]; exact Set.singleton_nonempty _

/-- Exact escape radius $D_\varepsilon = \sqrt{2} / \varepsilon$ of `escapeCenterParam ε` for
$\eta_x, \eta_y > 0$ and $\varepsilon > 0$. -/
theorem horizonNormInf_escapeCenterParam {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    horizonNormInf (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam ε =
      √2 / ε := by
  have hsq : (0 : ℝ) ^ 2 + (1 / ε) ^ 2 + (1 / ε) ^ 2 = (√2 / ε) ^ 2 := by
    rw [div_pow √2 ε, Real.sq_sqrt zero_le_two]; ring
  rw [horizonNormInf_apply, fixedPoints_pdhgMap_escapeCenterParam hηx hηy hε, Set.image_singleton,
    csInf_singleton, norm_escapePDHGVec, hsq, Real.sqrt_sq (by positivity)]

/-- Divergence $D_\varepsilon \to \infty$ as $\varepsilon \downarrow 0$ for $\eta_x, \eta_y > 0$.
-/
theorem tendsto_horizonNormInf_escapeCenterParam_atTop {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) :
    Tendsto (horizonNormInf (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam)
      (𝓝[>] (0 : ℝ)) atTop := by
  refine (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr zero_lt_two)
    tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [horizonNormInf_escapeCenterParam hηx hηy hε, div_eq_mul_inv]

/-- First slow region $\mathcal{S}_\varepsilon^1 = \mathcal{R}_{\bar{\theta}} \cap
\overline{B}(0, (\sqrt{2}/\varepsilon)^\gamma)$ of the escape LP. -/
noncomputable def escapeRegion1 (γ ε : ℝ) : Set (PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :=
  escapeLimitRay ∩ Metric.closedBall 0 ((√2 / ε) ^ γ)

/-- Definitional formula for `escapeRegion1`. -/
theorem escapeRegion1_def (γ ε : ℝ) :
    escapeRegion1 γ ε = escapeLimitRay ∩ Metric.closedBall 0 ((√2 / ε) ^ γ) := rfl

@[simp, grind =]
theorem mem_escapeRegion1_iff {γ ε : ℝ} {z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ} :
    z ∈ escapeRegion1 γ ε ↔
      z ∈ escapeLimitRay ∧ z ∈ Metric.closedBall 0 ((√2 / ε) ^ γ) := Iff.rfl

/-- Explicit ray-segment parameterization $\mathcal{S}_\varepsilon^1 = \{(0, 0, y) \mid
y \in [0, (\sqrt{2}/\varepsilon)^\gamma]\}$. -/
theorem escapeRegion1_eq_Icc (γ ε : ℝ) :
    escapeRegion1 γ ε = {escapePDHGVec 0 0 y | y ∈ Set.Icc 0 ((√2 / ε) ^ γ)} := by
  ext z
  simp only [mem_escapeRegion1_iff, mem_escapeLimitRay_iff, Metric.mem_closedBall, dist_zero_right,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hnorm⟩
    rw [norm_escapePDHGVec, show (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 = y ^ 2 by ring,
      Real.sqrt_sq hy] at hnorm
    exact ⟨y, ⟨hy, hnorm⟩, rfl⟩
  · rintro ⟨y, ⟨hy0, hyR⟩, rfl⟩
    refine ⟨⟨y, hy0, rfl⟩, ?_⟩
    rw [norm_escapePDHGVec, show (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 = y ^ 2 by ring, Real.sqrt_sq hy0]
    exact hyR

/-- Identically zero `horizonGap` at `escapeLimitParam` for every radius $r \ge 0$ (attained at the
origin $0 \in \mathcal{R}_{\bar{\theta}}$). -/
theorem horizonGap_escapeLimitParam {ηx ηy r : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) (hr : 0 ≤ r) :
    horizonGap (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      escapeLimitParam r = 0 := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let φ := fun z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ ↦
    ‖residualMap (pdhgMap K ηx ηy) escapeLimitParam z -
      forwardDrift (pdhgMetricOp ηx ηy) (pdhgMap K ηx ηy) escapeLimitParam‖
  refine le_antisymm ?_ (horizonGap_nonneg _ _ _ r)
  rw [horizonGap_apply]
  have h0_ball : (0 : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) ∈ Metric.closedBall 0 r := by
    simpa using hr
  have hbdd : BddBelow (φ '' Metric.closedBall 0 r) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩
  have h0_val : φ 0 = 0 := by
    dsimp only [φ]
    rw [forwardDrift_escapeLimitParam hηx hηy hstep,
      residualMap_escapeLimitParam_of_mem_ray ηy hηx.le ⟨0, le_rfl, escapePDHGVec_zero⟩,
      sub_self, norm_zero]
  exact (csInf_le hbdd ⟨0, h0_ball, rfl⟩).trans_eq h0_val

/-- **Exact bridge to `escapeRegion`**: for $\eta_x, \eta_y > 0$, $\sqrt{\eta_x \eta_y} < 1$,
every $\gamma \in \mathbb{R}$, and every $\varepsilon > 0$, `escapeRegion` with $\nu \equiv 0$
coincides identically with `escapeRegion1 γ ε`. -/
theorem escapeRegion_eq_escapeRegion1 {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    escapeRegion (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      escapeLimitParam escapeCenterParam γ (fun _ ↦ 0) ε = escapeRegion1 γ ε := by
  have hD : horizonNormInf (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      escapeCenterParam ε = √2 / ε := horizonNormInf_escapeCenterParam hηx hηy hε
  have hr_nn : 0 ≤ (√2 / ε) ^ γ := Real.rpow_nonneg (by positivity) γ
  ext z
  rw [mem_escapeRegion_iff, hD, horizonGap_escapeLimitParam hηx hηy hstep hr_nn, zero_add,
    norm_le_zero_iff, sub_eq_zero, ← mem_shiftedFixedSet_iff,
    shiftedFixedSet_escapeLimitParam hηx hηy hstep, mem_escapeRegion1_iff, and_comm]

private lemma isSlowRegionFamily_congr {D H : Type*} [NormedAddCommGroup H]
    {T : D → H → H} {θc : ℝ → D} {S₁ S₂ : ℝ → Set H}
    (hSR : IsSlowRegionFamily T θc S₁) (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), S₁ ε = S₂ ε) :
    IsSlowRegionFamily T θc S₂ :=
  ⟨(hSR.eventually_nonempty_disjoint.and heq).mono fun _ ⟨h, hE⟩ ↦ hE ▸ h,
   (hSR.eventually_bddAbove.and heq).mono fun _ ⟨h, hE⟩ ↦ hE ▸ h,
   hSR.tendsto_vanishingModulus.congr'
     (heq.mono fun ε hE ↦ by rw [vanishingModulus_apply, vanishingModulus_apply, hE])⟩

/-- **Certification of `escapeRegion1 γ` as an ASR family via the escape-to-horizon theorem**:
for $\eta_x, \eta_y > 0$, $\sqrt{\eta_x \eta_y} < 1$, and $\gamma \in (0, 1)$, `escapeRegion1 γ` is
an afterimage slow region family for `escapeCenterParam` with respect to the frozen petal
`fun _ ↦ escapeLimitParam` with $\mu_\varepsilon \equiv 0$. -/
theorem isAfterimageSlowRegionFamily_escapeRegion1 {ηx ηy γ : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    IsAfterimageSlowRegionFamily (pdhgMetricOp ηx ηy) (pdhgMap K ηx ηy)
      escapeCenterParam (fun _ ↦ escapeLimitParam) (escapeRegion1 γ) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  obtain ⟨r₀, _, _, hCenter, _, _, _, hAss⟩ :=
    standingAssumptions_pdhg_closedBall_escapeLimitParam hηx hηy hstep
  obtain ⟨hASR, -⟩ := isAfterimageSlowRegionFamily_escapeToHorizon hAss hCenter
    (tendsto_horizonNormInf_escapeCenterParam_atTop hηx hηy) hγ
    (Eventually.of_forall fun _ ↦ le_rfl) tendsto_const_nhds
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      escapeRegion (pdhgMetricOp ηx ηy) (pdhgMap K ηx ηy) escapeLimitParam escapeCenterParam γ
        (fun _ ↦ 0) ε = escapeRegion1 γ ε :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
      escapeRegion_eq_escapeRegion1 hηx hηy hstep γ hε
  refine ⟨isSlowRegionFamily_congr hASR.1 heq, fun _ ↦ 0, Eventually.of_forall fun _ ↦ le_rfl,
    tendsto_const_nhds, Eventually.of_forall fun _ z hz ↦ ?_⟩
  rw [forwardDrift_escapeLimitParam hηx hηy hstep,
    residualMap_escapeLimitParam_of_mem_ray ηy hηx.le hz.1, sub_self, norm_zero]

private lemma tendsto_mul_rpow_sqrt2_div_zero {γ : ℝ} (hγ : γ < 1) :
    Tendsto (fun ε : ℝ ↦ ε * (√2 / ε) ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1γ : Tendsto (fun ε : ℝ ↦ √2 ^ γ * ε ^ (1 - γ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.rpow_const_nhds_zero (sub_pos.mpr hγ))).const_mul (√2 ^ γ)
  refine h1γ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.div_rpow (Real.sqrt_nonneg 2) hε.le, Real.rpow_sub hε, Real.rpow_one]
  ring

private lemma eventually_rpow_le_one_div_eps {γ : ℝ} (hγ : γ < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (√2 / ε) ^ γ ≤ 1 / ε := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.mp (tendsto_mul_rpow_sqrt2_div_zero hγ)).2 1 zero_lt_one] with ε hε hlt
  exact (le_div_iff₀' hε).mpr hlt.le

/-- **Exact center residual and vanishing center–petal defect on `escapeRegion1 γ ε`**: whenever
$\varepsilon > 0$, $\eta_x \ge 0$, and $(\sqrt{2}/\varepsilon)^\gamma \le 1/\varepsilon$ (which
holds eventually as $\varepsilon \downarrow 0$ for $\gamma < 1$), every $z \in
\mathcal{S}_\varepsilon^1$ satisfies
$\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) = (0, 0, \eta_y) = \delta_{\bar{\theta}}(z)$. -/
theorem residualMap_escapeCenterParam_of_mem_region1 {ηx : ℝ} (ηy γ : ℝ) {ε : ℝ}
    (hηx : 0 ≤ ηx) (hε : 0 < ε) (hr : (√2 / ε) ^ γ ≤ 1 / ε)
    {z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ} (hz : z ∈ escapeRegion1 γ ε) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (escapeCenterParam ε) z =
      escapePDHGVec 0 0 ηy ∧
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (escapeCenterParam ε) z =
      residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeLimitParam z := by
  have hz_ray : z ∈ escapeLimitRay := hz.1
  rw [escapeRegion1_eq_Icc γ ε] at hz
  obtain ⟨y, ⟨hy0, hyR⟩, rfl⟩ := hz
  have h1ey : 0 ≤ 1 - ε * y := sub_nonneg.mpr ((le_div_iff₀' hε).mp (hyR.trans hr))
  have hxp : pdhgXPlus (ProperCone.nonnegOrthant (Fin 2)) ηx (escapeCenterParam ε)
      (escapePDHGVec 0 0 y) = 0 := by
    rw [escapeCenterParam_def, pdhgXPlus_escapeParam_apply]
    ext i; fin_cases i <;>
      simp [max_eq_right (neg_nonpos.mpr (mul_nonneg hηx hy0)),
        max_eq_right (neg_nonpos.mpr (mul_nonneg hηx h1ey))]
  have hres_c : residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      (escapeCenterParam ε) (escapePDHGVec 0 0 y) = escapePDHGVec 0 0 ηy := by
    rw [residualMap_apply, pdhgMap_def, pdhgYPlus_def, hxp]
    exact escapePDHGState_ext (by simp) (by simp) (by simp [escapeCenterParam_def])
  exact ⟨hres_c, hres_c.trans (residualMap_escapeLimitParam_of_mem_ray ηy hηx hz_ray).symm⟩

/-- Constant ambient residual norm $\eta_y$ and $\varepsilon$-independent dynamic
$G_{\theta^{\mathrm{c}}}$-norm $\sqrt{\eta_y}$ across `escapeRegion1 γ ε` whenever $\varepsilon > 0$
and $(\sqrt{2}/\varepsilon)^\gamma \le 1/\varepsilon$. -/
theorem metricNorm_residualMap_escapeCenterParam_of_mem_region1 {ηx ηy : ℝ} (γ : ℝ) {ε : ℝ}
    (hηx : 0 ≤ ηx) (hηy : 0 < ηy) (hε : 0 < ε) (hr : (√2 / ε) ^ γ ≤ 1 / ε)
    {z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ} (hz : z ∈ escapeRegion1 γ ε) :
    ‖residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (escapeCenterParam ε) z‖ =
      ηy ∧
    metricNorm (pdhgMetricOp ηx ηy (escapeCenterParam ε))
      (residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (escapeCenterParam ε) z) =
      √ηy := by
  rw [(residualMap_escapeCenterParam_of_mem_region1 ηy γ hηx hε hr hz).1]
  refine ⟨?_, metricNorm_pdhgMetricOp_escapeDriftVec ηx hηy (escapeCenterParam ε)⟩
  rw [norm_escapePDHGVec, show (0 : ℝ) ^ 2 + 0 ^ 2 + ηy ^ 2 = ηy ^ 2 by ring, Real.sqrt_sq hηy.le]

/-- **Exact vanishing modulus on `escapeRegion1 γ ε`**: whenever $\eta_x, \eta_y > 0$,
$\varepsilon > 0$, and $(\sqrt{2}/\varepsilon)^\gamma \le 1/\varepsilon$,
$\rho_\varepsilon^1 = \eta_y / \sqrt{\varepsilon^{-2} +
(\varepsilon^{-1} - (\sqrt{2}/\varepsilon)^\gamma)^2}$. -/
theorem vanishingModulus_escapeRegion1_eq {ηx ηy : ℝ} (γ : ℝ) {ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) (hr : (√2 / ε) ^ γ ≤ 1 / ε) :
    vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam
      (escapeRegion1 γ) ε =
      ηy / √((1 / ε) ^ 2 + (1 / ε - (√2 / ε) ^ γ) ^ 2) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let T := pdhgMap (Y := ℝ) K ηx ηy
  set a := 1 / ε; set R := (√2 / ε) ^ γ
  have ha_pos : 0 < a := one_div_pos.mpr hε
  have hR_nn : 0 ≤ R := Real.rpow_nonneg (by positivity) γ
  have hden_pos : 0 < √(a ^ 2 + (a - R) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdist_ray : ∀ y : ℝ, Metric.infDist (escapePDHGVec 0 0 y)
      (fixedPoints (T (escapeCenterParam ε))) = √(a ^ 2 + (a - y) ^ 2) := fun y ↦ by
    rw [fixedPoints_pdhgMap_escapeCenterParam hηx hηy hε, Metric.infDist_singleton, dist_eq_norm,
      escapePDHGVec_sub, norm_escapePDHGVec]
    congr 1; ring
  obtain ⟨hbdd, hle⟩ := vanishingModulus_le_of_forall_le (T := T) (θc := escapeCenterParam)
    (S := escapeRegion1 γ) (ε := ε) (L := ηy / √(a ^ 2 + (a - R) ^ 2)) (by positivity) fun z hz ↦ by
      have hnorm :=
        (metricNorm_residualMap_escapeCenterParam_of_mem_region1 γ hηx.le hηy hε hr hz).1
      rw [escapeRegion1_eq_Icc γ ε] at hz
      obtain ⟨y, ⟨_, hyR⟩, rfl⟩ := hz
      have hd_ge : √(a ^ 2 + (a - R) ^ 2) ≤
          Metric.infDist (escapePDHGVec 0 0 y) (fixedPoints (T (escapeCenterParam ε))) := by
        rw [hdist_ray y]
        exact Real.sqrt_le_sqrt (add_le_add_right
          (pow_le_pow_left₀ (sub_nonneg.mpr hr) (by linarith) 2) _)
      rw [hnorm]
      calc ηy = (ηy / √(a ^ 2 + (a - R) ^ 2)) * √(a ^ 2 + (a - R) ^ 2) :=
            (div_mul_cancel₀ _ hden_pos.ne').symm
        _ ≤ (ηy / √(a ^ 2 + (a - R) ^ 2)) *
              Metric.infDist (escapePDHGVec 0 0 y) (fixedPoints (T (escapeCenterParam ε))) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
  let zR := escapePDHGVec 0 0 R
  have hzR_mem : zR ∈ escapeRegion1 γ ε := by
    rw [escapeRegion1_eq_Icc γ ε]; exact ⟨R, ⟨hR_nn, le_rfl⟩, rfl⟩
  have hzR_ratio : ‖residualMap T (escapeCenterParam ε) zR‖ /
      Metric.infDist zR (fixedPoints (T (escapeCenterParam ε))) =
      ηy / √(a ^ 2 + (a - R) ^ 2) := by
    rw [(metricNorm_residualMap_escapeCenterParam_of_mem_region1 γ hηx.le hηy hε hr hzR_mem).1,
      hdist_ray R]
  exact le_antisymm hle (le_csSup hbdd ⟨zR, hzR_mem, hzR_ratio⟩)

/-- Exact first-region asymptotic limit $\rho_\varepsilon^1 / \varepsilon \to \eta_y / \sqrt{2}$ as
$\varepsilon \downarrow 0$ for $\gamma < 1$ and $\eta_x, \eta_y > 0$. -/
theorem tendsto_vanishingModulus_escapeRegion1_div {ηx ηy γ : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hγ : γ < 1) :
    Tendsto (fun ε : ℝ ↦
      vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam
        (escapeRegion1 γ) ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (ηy / √2)) := by
  have hsub : Tendsto (fun ε : ℝ ↦ 1 - ε * (√2 / ε) ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mul_rpow_sqrt2_div_zero hγ)
  have hsum : Tendsto (fun ε : ℝ ↦ 1 + (1 - ε * (√2 / ε) ^ γ) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    simpa only [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hsub.pow 2)
  have hquot : Tendsto (fun ε : ℝ ↦ ηy / √(1 + (1 - ε * (√2 / ε) ^ γ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (ηy / √2)) :=
    tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto 2).comp hsum)
      (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_rpow_le_one_div_eps hγ] with ε (hε : 0 < ε) hr
  rw [vanishingModulus_escapeRegion1_eq γ hηx hηy hε hr, div_div, mul_comm _ ε]
  congr 1
  have hrad : 1 + (1 - ε * (√2 / ε) ^ γ) ^ 2 =
      ε ^ 2 * ((1 / ε) ^ 2 + (1 / ε - (√2 / ε) ^ γ) ^ 2) := by
    field_simp [hε.ne']
  rw [hrad, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]

/-- Exact order $\rho_\varepsilon^1 = \Theta(\varepsilon)$ on `escapeRegion1 γ` for $\gamma < 1$ and
$\eta_x, \eta_y > 0$. -/
theorem isTheta_vanishingModulus_escapeRegion1 {ηx ηy γ : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hγ : γ < 1) :
    vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam
      (escapeRegion1 γ) =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
  escape_isTheta_of_tendsto_div_pos (div_pos hηy (Real.sqrt_pos.mpr zero_lt_two))
    self_mem_nhdsWithin (tendsto_vanishingModulus_escapeRegion1_div hηx hηy hγ)

end CenterAndRegion1

/-! ### 4. Second Petal, Exact $\xi_\varepsilon$ Cancellation on $\mathcal{S}_\varepsilon^2$, and
Two-Region Union -/

section Petal2AndRegion2

/-- **Unique KKT triple of `escapePetal2Param ξ ε`** whenever $\varepsilon > 0$ and
$\xi_\varepsilon \in (0, 1)$:
$\mathrm{KKT}(\theta_\varepsilon^{\mathrm{p}, 2}) =
\{((0, (1 - \xi_\varepsilon)/\varepsilon), 1/\varepsilon, (1/\varepsilon, 0))\}$. -/
theorem kktSet_escapePetal2Param {ξ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hξ : ξ ε ∈ Set.Ioo (0 : ℝ) 1) :
    kktSet (ProperCone.nonnegOrthant (Fin 2)) (escapePetal2Param ξ ε) =
      {(WithLp.toLp 2 ![0, (1 - ξ ε) / ε], 1 / ε, WithLp.toLp 2 ![1 / ε, 0])} := by
  simpa [escapePetal2Param_def] using kktSet_escapeParam_of_pos hε (sub_pos.mpr hξ.2)

/-- Second slow region $\mathcal{S}_\varepsilon^2 =
\{(0, (1 - \xi_\varepsilon)/\varepsilon, 1/\varepsilon)\}$ of the escape LP. -/
noncomputable def escapeRegion2 (ξ : ℝ → ℝ) (ε : ℝ) :
    Set (PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :=
  {escapePDHGVec 0 ((1 - ξ ε) / ε) (1 / ε)}

/-- Definitional formula for `escapeRegion2`. -/
theorem escapeRegion2_def (ξ : ℝ → ℝ) (ε : ℝ) :
    escapeRegion2 ξ ε = {escapePDHGVec 0 ((1 - ξ ε) / ε) (1 / ε)} := rfl

/-- **Exact singleton PDHG fixed-point set of `escapePetal2Param ξ ε`**: for $\eta_x, \eta_y > 0$,
$\varepsilon > 0$, and $\xi_\varepsilon \in (0, 1)$,
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{p}, 2}}) = \mathcal{S}_\varepsilon^2$. -/
theorem fixedPoints_pdhgMap_escapePetal2Param {ηx ηy : ℝ} {ξ : ℝ → ℝ} {ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) (hξ : ξ ε ∈ Set.Ioo (0 : ℝ) 1) :
    fixedPoints (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy (escapePetal2Param ξ ε)) =
      escapeRegion2 ξ ε := by
  ext z
  rw [mem_fixedPoints_pdhgMap_iff _ hηx hηy (escapePetal2Param ξ ε) z, ← mem_kktSet_iff,
    kktSet_escapePetal2Param hε hξ, escapeRegion2_def, Set.mem_singleton_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨fun ⟨hx, hy, _⟩ ↦ (WithLp.ext_iff 2).mpr (Prod.ext hx hy), fun h ↦ ?_⟩
  subst h; refine ⟨rfl, rfl, ?_⟩
  rw [escapePetal2Param_def, adjoint_escapeOp]
  ext i; fin_cases i
  · simp [escapeCost]
  · simp [escapeCost]; field_simp [hε.ne']; ring

/-- Parameter tag `(0, fin)` at `escapePetal2Param ξ ε` whenever $\eta_x, \eta_y > 0$,
$\varepsilon > 0$, $\xi_\varepsilon \in (0, 1)$, and
$\sqrt{\eta_x \eta_y}\sqrt{1 + \varepsilon^2} < 1$. -/
theorem paramTag_escapePetal2Param {ηx ηy : ℝ} {ξ : ℝ → ℝ} {ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) (hξ : ξ ε ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : √(ηx * ηy) * √(1 + ε ^ 2) < 1) :
    paramTag (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      (escapePetal2Param ξ ε) = (.zero, .fin) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  have hγ : pdhgGamma ηx ηy {escapePetal2Param ξ ε} < 1 := by
    rw [pdhgGamma_def, Set.image_singleton, csSup_singleton, escapePetal2Param_def, norm_escapeOp]
    exact hstep
  obtain ⟨_, hAss⟩ := standingAssumptions_pdhg K isCompact_singleton hηx hηy hγ
  refine (paramTag_eq_zero_fin_iff_mem_kktDomain hAss (Set.mem_singleton _)).mpr ?_
  rw [mem_kktDomain_iff, kktSet_escapePetal2Param hε hξ]; exact Set.singleton_nonempty _

/-- Non-stationarity of both center and second petal: for $\varepsilon \ne 0$ and
$\xi_\varepsilon \ne 0$, neither `escapeCenterParam ε` nor `escapePetal2Param ξ ε` equals
`escapeLimitParam`, and they are distinct from each other. -/
theorem escapeCenterParam_and_petal2_ne {ξ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (hξ : ξ ε ≠ 0) :
    escapeCenterParam ε ≠ escapeLimitParam ∧
      escapePetal2Param ξ ε ≠ escapeLimitParam ∧
      escapeCenterParam ε ≠ escapePetal2Param ξ ε := by
  refine ⟨fun h ↦ hε ?_, fun h ↦ hε ?_, fun h ↦ hξ ?_⟩
  · have := norm_escapeCenterParam_sub_limit ε; rw [h, sub_self, norm_zero] at this
    exact abs_eq_zero.mp this.symm
  · have := norm_escapePetal2Param_sub_limit ξ ε; rw [h, sub_self, norm_zero] at this
    exact sq_eq_zero_iff.mp
      (by nlinarith [Real.sqrt_eq_zero'.mp this.symm, sq_nonneg ε, sq_nonneg (ξ ε)])
  · have := norm_escapeCenterParam_sub_petal2 ξ ε; rw [h, sub_self, norm_zero] at this
    exact abs_eq_zero.mp this.symm

/-- **State-free residual defect between `escapeCenterParam ε` and `escapePetal2Param ξ ε`**: since
both share $\mathcal{A}_\varepsilon$ and $c$, $\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) -
\delta_{\theta_\varepsilon^{\mathrm{p}, 2}}(z) = (0, 0, \eta_y \xi_\varepsilon)$ for all
$z \in \mathcal{H}$. -/
theorem residualMap_escapeCenterParam_sub_petal2 (ηx ηy : ℝ) (ξ : ℝ → ℝ) (ε : ℝ)
    (z : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (escapeCenterParam ε) z -
      residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (escapePetal2Param ξ ε) z =
      escapePDHGVec 0 0 (ηy * ξ ε) := by
  have h := residualMap_pdhgMap_sub_eq (ProperCone.nonnegOrthant (Fin 2)) ηx ηy
    (A := escapeOp ε) (c := escapeCost) (U := {θ | θ.op = escapeOp ε ∧ θ.cost = escapeCost})
    Subset.rfl (θ := escapeCenterParam ε) (θ' := escapePetal2Param ξ ε) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ z
  exact h.trans (escapePDHGState_ext (by simp) (by simp)
    (by simp [escapeCenterParam_def, escapePetal2Param_def]))

/-- Exact dislocation $\mathrm{dist}(z, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})) =
\xi_\varepsilon / \varepsilon$ on `escapeRegion2 ξ ε` for $\eta_x, \eta_y > 0$, $\varepsilon > 0$,
and $\xi_\varepsilon \in (0, 1)$. -/
theorem infDist_escapeRegion2_fixedPoints_center {ηx ηy : ℝ} {ξ : ℝ → ℝ} {ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) (hξ : ξ ε ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.infDist (escapePDHGVec 0 ((1 - ξ ε) / ε) (1 / ε))
      (fixedPoints (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy (escapeCenterParam ε))) =
      ξ ε / ε := by
  rw [fixedPoints_pdhgMap_escapeCenterParam hηx hηy hε, Metric.infDist_singleton, dist_eq_norm,
    escapePDHGVec_sub, norm_escapePDHGVec,
    show (0 - 0 : ℝ) ^ 2 + ((1 - ξ ε) / ε - 1 / ε) ^ 2 + (1 / ε - 1 / ε) ^ 2 =
      (ξ ε / ε) ^ 2 by field_simp [hε.ne']; ring,
    Real.sqrt_sq (div_nonneg hξ.1.le hε.le)]

/-- **Exact $\xi_\varepsilon$ cancellation on `escapeRegion2`**: whenever $\eta_x, \eta_y > 0$,
$\varepsilon > 0$, and $\xi_\varepsilon \in (0, 1)$,
$\rho_\varepsilon^2 = \eta_y \varepsilon$ identically, independent of $\xi_\varepsilon$. -/
theorem vanishingModulus_escapeRegion2_eq {ηx ηy : ℝ} {ξ : ℝ → ℝ} {ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) (hξ : ξ ε ∈ Set.Ioo (0 : ℝ) 1) :
    vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam
      (escapeRegion2 ξ) ε = ηy * ε := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let T := pdhgMap (Y := ℝ) K ηx ηy
  let z₂ := escapePDHGVec 0 ((1 - ξ ε) / ε) (1 / ε)
  have hz₂_fix : z₂ ∈ fixedPoints (T (escapePetal2Param ξ ε)) := by
    rw [fixedPoints_pdhgMap_escapePetal2Param hηx hηy hε hξ]; exact rfl
  have hres_z₂ : residualMap T (escapeCenterParam ε) z₂ = escapePDHGVec 0 0 (ηy * ξ ε) := by
    have h := residualMap_escapeCenterParam_sub_petal2 ηx ηy ξ ε z₂
    rwa [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hz₂_fix, sub_zero] at h
  have hnorm_z₂ : ‖residualMap T (escapeCenterParam ε) z₂‖ = ηy * ξ ε := by
    rw [hres_z₂, norm_escapePDHGVec,
      show (0 : ℝ) ^ 2 + 0 ^ 2 + (ηy * ξ ε) ^ 2 = (ηy * ξ ε) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hηy.le hξ.1.le)]
  rw [vanishingModulus_apply, srRatioSet_def, escapeRegion2_def, Set.image_singleton,
    csSup_singleton, hnorm_z₂, infDist_escapeRegion2_fixedPoints_center hηx hηy hε hξ]
  field_simp [hε.ne', hξ.1.ne']

/-- **Certification of `escapeRegion2 ξ` as an ASR family with $\mu_\varepsilon \equiv 0$**:
when $\eta_x, \eta_y > 0$, $\sqrt{\eta_x \eta_y} < 1$, $\xi_\varepsilon > 0$ eventually, and
$\xi_\varepsilon \to 0$ as $\varepsilon \downarrow 0$, `escapeRegion2 ξ` is an afterimage slow
region family for `escapeCenterParam` with respect to `escapePetal2Param ξ`. -/
theorem isAfterimageSlowRegionFamily_escapeRegion2 {ηx ηy : ℝ} {ξ : ℝ → ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1)
    (hξ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ξ ε)
    (hξ_tendsto : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    IsAfterimageSlowRegionFamily (pdhgMetricOp ηx ηy) (pdhgMap K ηx ηy)
      escapeCenterParam (escapePetal2Param ξ) (escapeRegion2 ξ) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let T := pdhgMap (Y := ℝ) K ηx ηy
  have hξ_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ξ ε ∈ Set.Ioo (0 : ℝ) 1 :=
    hξ_pos.and ((tendsto_order.mp hξ_tendsto).2 1 zero_lt_one)
  have hstep_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), √(ηx * ηy) * √(1 + ε ^ 2) < 1 := by
    have hcont : Continuous (fun ε : ℝ ↦ √(ηx * ηy) * √(1 + ε ^ 2)) := by fun_prop
    have htend : Tendsto (fun ε : ℝ ↦ √(ηx * ηy) * √(1 + ε ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (√(ηx * ηy))) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    exact (tendsto_order.mp htend).2 1 hstep
  have hSR : IsSlowRegionFamily T escapeCenterParam (escapeRegion2 ξ) := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, hξ_mem] with ε (hε : 0 < ε) hξ
      rw [escapeRegion2_def, fixedPoints_pdhgMap_escapeCenterParam hηx hηy hε]
      refine ⟨Set.singleton_nonempty _, Set.disjoint_singleton.mpr fun heq ↦ ?_⟩
      have hc := congrArg (fun v : PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ ↦ v.ofLp.1.ofLp 1) heq
      simp only [escapePDHGVec_ofLp, Matrix.cons_val_one] at hc
      exact hξ.1.ne' (by linarith [(div_left_inj₀ hε.ne').mp hc])
    · filter_upwards [self_mem_nhdsWithin, hξ_mem] with ε _ _
      rw [srRatioSet_def, escapeRegion2_def, Set.image_singleton]; exact bddAbove_singleton
    · have hlin : Tendsto (fun ε : ℝ ↦ ηy * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds
          ((show Continuous fun ε : ℝ ↦ ηy * ε by fun_prop).tendsto 0)
      refine hlin.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hξ_mem] with ε (hε : 0 < ε) hξ
      exact (vanishingModulus_escapeRegion2_eq hηx hηy hε hξ).symm
  refine ⟨hSR, fun _ ↦ 0, Eventually.of_forall fun _ ↦ le_rfl, tendsto_const_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hξ_mem, hstep_ev] with ε (hε : 0 < ε) hξ hst z hz
  have hv0 : forwardDrift (pdhgMetricOp ηx ηy) T (escapePetal2Param ξ ε) = 0 :=
    fst_paramTag_eq_zero_iff.mp
      (congrArg Prod.fst (paramTag_escapePetal2Param hηx hηy hε hξ hst))
  have hz_fix : z ∈ fixedPoints (T (escapePetal2Param ξ ε)) := by
    rwa [fixedPoints_pdhgMap_escapePetal2Param hηx hηy hε hξ]
  rw [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hz_fix, hv0, sub_self, norm_zero]

/-- **Two-region union slow region family**: under $\eta_x, \eta_y > 0$, $\sqrt{\eta_x \eta_y} < 1$,
$\gamma \in (0, 1)$, $\xi_\varepsilon > 0$ eventually, and $\xi_\varepsilon \to 0$,
$\mathcal{S}_\varepsilon^1 \cup \mathcal{S}_\varepsilon^2$ is a slow region family for
`escapeCenterParam`. -/
theorem isSlowRegionFamily_escapeUnion {ηx ηy γ : ℝ} {ξ : ℝ → ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ξ ε)
    (hξ_tendsto : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsSlowRegionFamily (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam
      (fun ε ↦ escapeRegion1 γ ε ∪ escapeRegion2 ξ ε) := by
  let S : Bool → ℝ → Set (PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    fun b ε ↦ if b then escapeRegion1 γ ε else escapeRegion2 ξ ε
  have hSR : ∀ b : Bool, IsSlowRegionFamily
      (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam (S b) := fun b ↦ by
    cases b
    · exact (isAfterimageSlowRegionFamily_escapeRegion2 hηx hηy hstep hξ_pos
        hξ_tendsto).isSlowRegionFamily
    · exact (isAfterimageSlowRegionFamily_escapeRegion1 hηx hηy hstep hγ).isSlowRegionFamily
  have hunion : (fun ε ↦ ⋃ b : Bool, S b ε) = fun ε ↦ escapeRegion1 γ ε ∪ escapeRegion2 ξ ε := by
    funext ε; ext z; simp [S, Bool.exists_bool, or_comm]
  exact hunion ▸ isSlowRegionFamily_iUnion hSR

/-- Eventual maximum modulus $\rho_\varepsilon(\mathcal{S}_\varepsilon^1 \cup
\mathcal{S}_\varepsilon^2) = \max(\rho_\varepsilon^1, \eta_y \varepsilon)$ on the two-region union.
-/
theorem vanishingModulus_escapeUnion_eq_max {ηx ηy γ : ℝ} {ξ : ℝ → ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(ηx * ηy) < 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ξ ε)
    (hξ_tendsto : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam
        (fun ε' ↦ escapeRegion1 γ ε' ∪ escapeRegion2 ξ ε') ε =
      max (vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) escapeCenterParam
            (escapeRegion1 γ) ε)
          (ηy * ε) := by
  let T := pdhgMap (Y := ℝ) (ProperCone.nonnegOrthant (Fin 2)) ηx ηy
  let S : Bool → ℝ → Set (PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    fun b ε ↦ if b then escapeRegion1 γ ε else escapeRegion2 ξ ε
  have hξ_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ξ ε ∈ Set.Ioo (0 : ℝ) 1 :=
    hξ_pos.and ((tendsto_order.mp hξ_tendsto).2 1 zero_lt_one)
  have hSR : ∀ b : Bool, IsSlowRegionFamily T escapeCenterParam (S b) := fun b ↦ by
    cases b
    · exact (isAfterimageSlowRegionFamily_escapeRegion2 hηx hηy hstep hξ_pos
        hξ_tendsto).isSlowRegionFamily
    · exact (isAfterimageSlowRegionFamily_escapeRegion1 hηx hηy hstep hγ).isSlowRegionFamily
  have hunion : (fun ε ↦ ⋃ b : Bool, S b ε) = fun ε ↦ escapeRegion1 γ ε ∪ escapeRegion2 ξ ε := by
    funext ε; ext z; simp [S, Bool.exists_bool, or_comm]
  filter_upwards [self_mem_nhdsWithin, hξ_mem, vanishingModulus_iUnion_eq_ciSup hSR] with
    ε (hε : 0 < ε) hξ hsup
  rw [← hunion, hsup]
  let f : Bool → ℝ := fun b ↦ vanishingModulus T escapeCenterParam (S b) ε
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  have hf0 : f false = ηy * ε := vanishingModulus_escapeRegion2_eq hηx hηy hε hξ
  change (⨆ b : Bool, f b) = max (f true) (ηy * ε)
  rw [← hf0]
  refine le_antisymm (ciSup_le fun b ↦ ?_) (max_le (le_ciSup hbdd true) (le_ciSup hbdd false))
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

end Petal2AndRegion2

end Papers.arxiv_2609_09449
