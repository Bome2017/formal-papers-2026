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

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2609_09449.PDHG
public import Papers.arxiv_2609_09449.AfterimageTheory
public import Papers.arxiv_2609_09449.SlowRegionCalculus

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# SOCP Face Drop Gallery Example under PDHG

Complete analysis of the three-dimensional second-order cone face-drop gallery example under the
Primal–Dual Hybrid Gradient (PDHG) method (`arXiv:2609.09449v1`), proved under standard Lean
axioms:

1. **Three-dimensional Lorentz carrier and third-coordinate operator**: canonical $L^2$ space
   `SOCP3Space = WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, Lorentz cone `socpCone3`, coordinate
   constructor `socp3Vec`, and constraint operator `socpThirdCoordOp` ($[0\ \ 0\ \ 1]$) with exact
   adjoint, Gram identity, operator norm $1$, and Hilbert–Schmidt norm $1$.
2. **Cost-tilt parameter family and PDHG standing assumptions**: limit parameter
   `socpFaceLimitParam = (socpThirdCoordOp, 0, 0)` and cost-tilted center family
   `socpFaceCenterParam ε = (socpThirdCoordOp, 0, ε • (1, -1, 0))` with
   $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} = \sqrt{2}|\varepsilon|$,
   step-size coupling $\gamma_U = \sqrt{\eta_x \eta_y} < 1$ on $U = \theta^{\mathrm{c}}([0, 1])$,
   `StandingAssumptions`, `HasUniformResidualLip`, center/petal family certificates, and
   $(0, \mathrm{fin})$ parameter tags.
3. **Exact fixed-point collapse onto an extreme ray without taking a limit**: at $\varepsilon = 0$,
   $\mathrm{Fix}(T_{\bar{\theta}}) = \mathrm{socpWedge} =
   \{((x_1, x_2, 0), 0) \mid |x_2| \le x_1\}$; for every $\varepsilon > 0$,
   $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) = \mathrm{socpEdgeFace} =
   \{((r, r, 0), 0) \mid r \ge 0\}$, Painlevé–Kuratowski convergence to `socpEdgeFace`,
   `IsProperFace socpWedge socpEdgeFace`, and exact Euclidean distance
   $\mathrm{dist}(z, F) = (x_1 - x_2) / \sqrt{2}$ on `socpWedge`.
4. **Face-selection ASR instantiation, inactive-projection residual, and positive-dimensional box
   slice**: instantiation of `isAfterimageSlowRegionFamily_faceSelection`, exact inactive
   cone-projection identity $\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) =
   (-\eta_x \varepsilon, \eta_x \varepsilon, 0, 0)$ of Euclidean norm $\sqrt{2}\eta_x \varepsilon$
   and dynamic PDHG metric norm $\sqrt{2\eta_x}\,\varepsilon$ for
   $0 < \varepsilon \le c_0 / (\sqrt{2}\eta_x)$, sharp upper and exact formulas
   $\rho_\varepsilon = \sqrt{2}\eta_x \varepsilon / c_0$, two-dimensional affine span and
   $\Theta(\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|)$ scaling on `socpFaceSliceBox c₀`,
   and $\Theta(\varepsilon^{-1})$ persistence steps.

## Main declarations

- Carrier & operator: `SOCP3Space`, `socpCone3`, `socp3Vec`, `socpThirdCoordOp`,
  `adjoint_socpThirdCoordOp_apply`, `norm_socpThirdCoordOp`,
  `hilbertSchmidtNorm_socpThirdCoordOp`.
- Parameter family & standing assumptions: `socpFaceTiltDir`, `socpFaceLimitParam`,
  `socpFaceCenterParam`, `socpFaceParamSet`, `norm_socpFaceCenterParam_sub_limit`,
  `pdhgGamma_socpFaceParamSet`, `standingAssumptions_socpFace`,
  `hasUniformResidualLip_socpFace`, `isCenterFamily_socpFaceCenterParam`,
  `isPetalFamily_socpFaceLimitParam`, `paramTag_socpFaceLimitParam`,
  `paramTag_socpFaceCenterParam`.
- Fixed-point sets & proper face drop: `SOCPPDHGState`, `socpPDHGVec`, `socpWedge`,
  `socpEdgeFace`, `fixedPoints_pdhgMap_socpFaceLimitParam`,
  `fixedPoints_pdhgMap_socpFaceCenterParam`, `painleveKuratowskiTendsto_socpFace`,
  `isProperFace_socpEdgeFace`, `infDist_socpEdgeFace_of_mem_socpWedge`.
- Inactive projection & positive-dimensional slow region:
  `isAfterimageSlowRegionFamily_socpFace`, `residualMap_socpFaceCenterParam_of_mem_socpWedge`,
  `norm_residualMap_socpFaceCenterParam_of_mem_socpWedge`,
  `metricNorm_residualMap_socpFaceCenterParam_of_mem_socpWedge`,
  `vanishingModulus_socpFace_le`, `vanishingModulus_socpFace_eq_of_sInf_eq`, `socpFaceSliceBox`,
  `two_le_finrank_vectorSpan_socpFaceSliceBox`, `vanishingModulus_socpFaceSliceBox_eq`,
  `vanishingModulus_socpFaceSliceBox_isTheta`, `persistenceSteps_socpFaceSliceBox_isTheta`.

## Source correspondence

Anchored to `sections/examples.tex`,
`sections/appendix.tex`, and
`figs/exp2/socp_face_drop.tex`:
- `\label{exp:socp}`, `\label{fig:exp:socp}`:
  `socpThirdCoordOp`, `socpFaceLimitParam`, `socpFaceCenterParam`, `socpWedge`, `socpEdgeFace`,
  `fixedPoints_pdhgMap_socpFaceLimitParam`, `fixedPoints_pdhgMap_socpFaceCenterParam`,
  `isProperFace_socpEdgeFace`, `infDist_socpEdgeFace_of_mem_socpWedge`,
  `isAfterimageSlowRegionFamily_socpFace`, `residualMap_socpFaceCenterParam_of_mem_socpWedge`,
  `metricNorm_residualMap_socpFaceCenterParam_of_mem_socpWedge`,
  `vanishingModulus_socpFace_le`, `socpFaceSliceBox`, `vanishingModulus_socpFaceSliceBox_eq`,
  `vanishingModulus_socpFaceSliceBox_isTheta`, `persistenceSteps_socpFaceSliceBox_isTheta`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped Convex InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_09449

/-! ### 1. Three-Dimensional Lorentz Carrier and Third-Coordinate Operator -/

/-- Three-dimensional Lorentz primal space $\mathbb{R} \times \mathbb{R}^2$ equipped with the
Euclidean $L^2$ product norm. -/
abbrev SOCP3Space : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))

/-- Three-dimensional Lorentz second-order cone
$\mathcal{Q}^3 = \{(x_1, (x_2, x_3)) \mid \sqrt{x_2^2 + x_3^2} \le x_1\}$. -/
noncomputable abbrev socpCone3 : ProperCone ℝ SOCP3Space :=
  ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))

/-- Coordinate constructor $(x_1, (x_2, x_3)) \in \mathbb{R} \times \mathbb{R}^2$ in
`SOCP3Space`. -/
noncomputable def socp3Vec (x₁ x₂ x₃ : ℝ) : SOCP3Space :=
  WithLp.toLp 2 (x₁, !₂[x₂, x₃])

/-- Definitional unfolding of `socp3Vec`. -/
theorem socp3Vec_def (x₁ x₂ x₃ : ℝ) :
    socp3Vec x₁ x₂ x₃ = WithLp.toLp 2 (x₁, !₂[x₂, x₃]) := rfl

/-- First (scalar) coordinate of `socp3Vec`. -/
@[simp, grind =]
theorem socp3Vec_fst (x₁ x₂ x₃ : ℝ) : (socp3Vec x₁ x₂ x₃).fst = x₁ := rfl

/-- Second coordinate ($x_2$) of `socp3Vec`. -/
@[simp, grind =]
theorem socp3Vec_snd_zero (x₁ x₂ x₃ : ℝ) : (socp3Vec x₁ x₂ x₃).snd.ofLp 0 = x₂ := rfl

/-- Third coordinate ($x_3$) of `socp3Vec`. -/
@[simp, grind =]
theorem socp3Vec_snd_one (x₁ x₂ x₃ : ℝ) : (socp3Vec x₁ x₂ x₃).snd.ofLp 1 = x₃ := rfl

/-- Coordinatewise extensionality for `SOCP3Space`. -/
theorem socp3Space_ext {x y : SOCP3Space} (h₁ : x.fst = y.fst)
    (h₂ : x.snd.ofLp 0 = y.snd.ofLp 0) (h₃ : x.snd.ofLp 1 = y.snd.ofLp 1) : x = y := by
  refine (WithLp.ext_iff 2).mpr (Prod.ext h₁ ?_)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₂
  · exact h₃

/-- Eta reconstruction $x = \mathrm{socp3Vec}(x_1, x_2, x_3)$ on `SOCP3Space`. -/
theorem socp3Vec_eta (x : SOCP3Space) :
    socp3Vec x.fst (x.snd.ofLp 0) (x.snd.ofLp 1) = x :=
  socp3Space_ext rfl rfl rfl

/-- Zero vector representation `socp3Vec 0 0 0 = 0`. -/
@[simp, grind =]
theorem socp3Vec_zero : socp3Vec 0 0 0 = 0 :=
  socp3Space_ext rfl rfl rfl

/-- Coordinatewise addition formula for `socp3Vec`. -/
theorem socp3Vec_add (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    socp3Vec x₁ x₂ x₃ + socp3Vec y₁ y₂ y₃ = socp3Vec (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) :=
  socp3Space_ext rfl rfl rfl

/-- Coordinatewise negation formula for `socp3Vec`. -/
theorem socp3Vec_neg (x₁ x₂ x₃ : ℝ) :
    -socp3Vec x₁ x₂ x₃ = socp3Vec (-x₁) (-x₂) (-x₃) :=
  socp3Space_ext rfl rfl rfl

/-- Coordinatewise subtraction formula for `socp3Vec`. -/
theorem socp3Vec_sub (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    socp3Vec x₁ x₂ x₃ - socp3Vec y₁ y₂ y₃ = socp3Vec (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) :=
  socp3Space_ext rfl rfl rfl

/-- Coordinatewise scalar multiplication formula for `socp3Vec`. -/
theorem socp3Vec_smul (r x₁ x₂ x₃ : ℝ) :
    r • socp3Vec x₁ x₂ x₃ = socp3Vec (r * x₁) (r * x₂) (r * x₃) :=
  socp3Space_ext rfl rfl rfl

/-- Explicit Euclidean inner product formula on `SOCP3Space`. -/
theorem socp3Space_inner (x y : SOCP3Space) :
    ⟪x, y⟫_ℝ = x.fst * y.fst + x.snd.ofLp 0 * y.snd.ofLp 0 + x.snd.ofLp 1 * y.snd.ofLp 1 := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Inner product of two `socp3Vec` vectors. -/
@[grind =]
theorem inner_socp3Vec (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    ⟪socp3Vec x₁ x₂ x₃, socp3Vec y₁ y₂ y₃⟫_ℝ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := by
  rw [socp3Space_inner]; simp

/-- Squared Euclidean norm of the $\mathbb{R}^2$ tail component `x.snd`. -/
theorem socp3Space_norm_snd_sq (x : SOCP3Space) :
    ‖x.snd‖ ^ 2 = x.snd.ofLp 0 ^ 2 + x.snd.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm of the $\mathbb{R}^2$ tail component `x.snd`. -/
theorem socp3Space_norm_snd (x : SOCP3Space) :
    ‖x.snd‖ = √(x.snd.ofLp 0 ^ 2 + x.snd.ofLp 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x.snd), socp3Space_norm_snd_sq]

/-- Squared Euclidean norm formula on `SOCP3Space`. -/
theorem socp3Space_norm_sq (x : SOCP3Space) :
    ‖x‖ ^ 2 = x.fst ^ 2 + x.snd.ofLp 0 ^ 2 + x.snd.ofLp 1 ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, socp3Space_norm_snd_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Squared Euclidean norm of `socp3Vec x₁ x₂ x₃`. -/
@[simp, grind =]
theorem norm_sq_socp3Vec (x₁ x₂ x₃ : ℝ) :
    ‖socp3Vec x₁ x₂ x₃‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
  rw [socp3Space_norm_sq]; simp

/-- Euclidean norm of `socp3Vec x₁ x₂ x₃`. -/
theorem norm_socp3Vec (x₁ x₂ x₃ : ℝ) :
    ‖socp3Vec x₁ x₂ x₃‖ = √(x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_socp3Vec]

/-- Membership of `socp3Vec x₁ x₂ x₃` in `socpCone3` in terms of $\sqrt{x_2^2 + x_3^2} \le x_1$. -/
theorem socp3Vec_mem_socpCone3_iff {x₁ x₂ x₃ : ℝ} :
    socp3Vec x₁ x₂ x₃ ∈ socpCone3 ↔ √(x₂ ^ 2 + x₃ ^ 2) ≤ x₁ := by
  rw [ProperCone.mem_secondOrderCone_iff, socp3Space_norm_snd]; simp

/-- Polynomial characterization of membership of `socp3Vec x₁ x₂ x₃` in `socpCone3`. -/
theorem socp3Vec_mem_socpCone3_iff_sq {x₁ x₂ x₃ : ℝ} :
    socp3Vec x₁ x₂ x₃ ∈ socpCone3 ↔ 0 ≤ x₁ ∧ x₂ ^ 2 + x₃ ^ 2 ≤ x₁ ^ 2 := by
  rw [socp3Vec_mem_socpCone3_iff]
  refine ⟨fun h ↦ ⟨(Real.sqrt_nonneg _).trans h, ?_⟩, fun ⟨hx₁, hsq⟩ ↦ ?_⟩
  · have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  · rw [← Real.sqrt_sq hx₁]
    exact Real.sqrt_le_sqrt hsq

/-- Planar slice characterization: `socp3Vec x₁ x₂ 0 ∈ socpCone3 ↔ |x₂| ≤ x₁`. -/
theorem socp3Vec_zero_mem_socpCone3_iff {x₁ x₂ : ℝ} :
    socp3Vec x₁ x₂ 0 ∈ socpCone3 ↔ |x₂| ≤ x₁ := by
  rw [socp3Vec_mem_socpCone3_iff, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- Continuous linear third-coordinate operator $\bar{\mathcal{A}} = [0\ \ 0\ \ 1] :
\mathrm{SOCP3Space} \to_L \mathbb{R}$ mapping $(x_1, (x_2, x_3)) \mapsto x_3$. -/
noncomputable def socpThirdCoordOp : SOCP3Space →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.snd.ofLp 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      dsimp only
      rw [one_mul, Real.norm_eq_abs]
      have hsq : |x.snd.ofLp 1| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [sq_abs, socp3Space_norm_sq]
        nlinarith [sq_nonneg x.fst, sq_nonneg (x.snd.ofLp 0)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mp hsq

/-- Pointwise evaluation of `socpThirdCoordOp`. -/
@[simp, grind =]
theorem socpThirdCoordOp_apply (x : SOCP3Space) : socpThirdCoordOp x = x.snd.ofLp 1 := rfl

/-- Adjoint of `socpThirdCoordOp`: $\bar{\mathcal{A}}^* y = (0, (0, y))$. -/
@[simp, grind =]
theorem adjoint_socpThirdCoordOp_apply (y : ℝ) :
    ContinuousLinearMap.adjoint socpThirdCoordOp y = socp3Vec 0 0 y := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, socp3Space_inner]
  simp [RCLike.inner_apply, mul_comm]

/-- Gram identity $\bar{\mathcal{A}}(\bar{\mathcal{A}}^* y) = y$ for `socpThirdCoordOp`. -/
@[grind =]
theorem socpThirdCoordOp_adjoint_apply (y : ℝ) :
    socpThirdCoordOp (ContinuousLinearMap.adjoint socpThirdCoordOp y) = y := by
  simp

/-- Operator composition identity $\bar{\mathcal{A}} \circ_L \bar{\mathcal{A}}^* = \mathrm{Id}$. -/
theorem socpThirdCoordOp_comp_adjoint :
    socpThirdCoordOp.comp (ContinuousLinearMap.adjoint socpThirdCoordOp) =
      ContinuousLinearMap.id ℝ ℝ := by
  ext; simp

/-- Exact operator norm $\|\bar{\mathcal{A}}\|_{\mathrm{op}} = 1$. -/
@[simp]
theorem norm_socpThirdCoordOp : ‖socpThirdCoordOp‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine socpThirdCoordOp.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul, socpThirdCoordOp_apply, Real.norm_eq_abs]
    have hsq : |x.snd.ofLp 1| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [sq_abs, socp3Space_norm_sq]
      nlinarith [sq_nonneg x.fst, sq_nonneg (x.snd.ofLp 0)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mp hsq
  · have hle := socpThirdCoordOp.le_opNorm (socp3Vec 0 0 1)
    have hn : ‖socp3Vec 0 0 1‖ = 1 := by rw [norm_socp3Vec]; norm_num
    rw [socpThirdCoordOp_apply, socp3Vec_snd_one, hn, mul_one, Real.norm_eq_abs, abs_one] at hle
    exact hle

/-- Exact Hilbert–Schmidt norm $\|\bar{\mathcal{A}}\|_{\mathrm{HS}} = 1$. -/
@[simp]
theorem hilbertSchmidtNorm_socpThirdCoordOp : socpThirdCoordOp.hilbertSchmidtNorm = 1 := by
  rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint]
  let b := (stdOrthonormalBasis ℝ ℝ).toHilbertBasis
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hsum : (∑' i : Fin (Module.finrank ℝ ℝ),
      ‖ContinuousLinearMap.adjoint socpThirdCoordOp (b i)‖ₑ ^ 2) = 1 := by
    have hterm : ∀ i : Fin (Module.finrank ℝ ℝ),
        ‖ContinuousLinearMap.adjoint socpThirdCoordOp (b i)‖ₑ ^ 2 = 1 := fun i ↦ by
      have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
      have hadj : ‖ContinuousLinearMap.adjoint socpThirdCoordOp (b i)‖ = 1 := by
        rw [adjoint_socpThirdCoordOp_apply, norm_socp3Vec]
        have hsq : (b i) ^ 2 = 1 := by
          have := congrArg (· ^ 2) hb1
          simpa [Real.norm_eq_abs, sq_abs] using this
        rw [zero_pow two_ne_zero, add_zero, zero_add, hsq, Real.sqrt_one]
      rw [← ofReal_norm, hadj, ENNReal.ofReal_one, one_pow]
    rw [tsum_fintype, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hfin, one_nsmul]
  rw [hsum, ENNReal.toReal_one, Real.sqrt_one]

/-! ### 2. Cost-Tilt Parameter Family and PDHG Standing Assumptions -/

/-- Cost-tilt vector $d = (1, (-1, 0)) \in \mathrm{SOCP3Space}$ of Euclidean norm $\sqrt{2}$. -/
noncomputable def socpFaceTiltDir : SOCP3Space := socp3Vec 1 (-1) 0

/-- Definitional unfolding of `socpFaceTiltDir`. -/
theorem socpFaceTiltDir_def : socpFaceTiltDir = socp3Vec 1 (-1) 0 := rfl

/-- Squared norm $\|d\|^2 = 2$ of `socpFaceTiltDir`. -/
theorem norm_sq_socpFaceTiltDir : ‖socpFaceTiltDir‖ ^ 2 = 2 := by
  rw [socpFaceTiltDir_def, norm_sq_socp3Vec]; norm_num

/-- Norm $\|d\| = \sqrt{2}$ of `socpFaceTiltDir`. -/
@[simp]
theorem norm_socpFaceTiltDir : ‖socpFaceTiltDir‖ = √2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_socpFaceTiltDir]

/-- Limit conic-LP parameter $\bar{\theta} = (\bar{\mathcal{A}}, 0, 0)$ with vanishing objective. -/
noncomputable def socpFaceLimitParam : ConicLPParam SOCP3Space ℝ :=
  ⟨socpThirdCoordOp, 0, 0⟩

/-- Definitional unfolding of `socpFaceLimitParam`. -/
theorem socpFaceLimitParam_def :
    socpFaceLimitParam = (⟨socpThirdCoordOp, 0, 0⟩ : ConicLPParam SOCP3Space ℝ) := rfl

/-- Center conic-LP parameter family $\theta_\varepsilon^{\mathrm{c}} =
(\bar{\mathcal{A}}, 0, \varepsilon (1, -1, 0))$ tilting only the cost vector. -/
noncomputable def socpFaceCenterParam (ε : ℝ) : ConicLPParam SOCP3Space ℝ :=
  ⟨socpThirdCoordOp, 0, ε • socpFaceTiltDir⟩

/-- Definitional unfolding of `socpFaceCenterParam`. -/
theorem socpFaceCenterParam_def (ε : ℝ) :
    socpFaceCenterParam ε = ⟨socpThirdCoordOp, 0, ε • socpFaceTiltDir⟩ := rfl

/-- At $\varepsilon = 0$, `socpFaceCenterParam 0` coincides with `socpFaceLimitParam`. -/
@[simp]
theorem socpFaceCenterParam_zero : socpFaceCenterParam 0 = socpFaceLimitParam := by
  ext <;> simp [socpFaceCenterParam_def, socpFaceLimitParam_def]

/-- Exact parameter-space perturbation norm
$\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} = \sqrt{2}\,|\varepsilon|$. -/
theorem norm_socpFaceCenterParam_sub_limit (ε : ℝ) :
    ‖socpFaceCenterParam ε - socpFaceLimitParam‖ = √2 * |ε| := by
  rw [ConicLPParam.norm_eq_sqrt]
  have hop : (socpFaceCenterParam ε - socpFaceLimitParam).op = 0 := by
    simp [socpFaceCenterParam_def, socpFaceLimitParam_def]
  have hrhs : (socpFaceCenterParam ε - socpFaceLimitParam).rhs = 0 := by
    simp [socpFaceCenterParam_def, socpFaceLimitParam_def]
  have hcost : (socpFaceCenterParam ε - socpFaceLimitParam).cost = ε • socpFaceTiltDir := by
    simp [socpFaceCenterParam_def, socpFaceLimitParam_def]
  rw [hop, hrhs, hcost, ContinuousLinearMap.hilbertSchmidtNorm_zero, norm_zero,
    zero_pow two_ne_zero, add_zero, zero_add, norm_smul, Real.norm_eq_abs, norm_socpFaceTiltDir,
    mul_pow, Real.sq_sqrt zero_le_two, sq_abs, mul_comm (ε ^ 2) 2, Real.sqrt_mul zero_le_two,
    Real.sqrt_sq_eq_abs]

/-- For $\varepsilon \ge 0$, $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} =
\sqrt{2}\,\varepsilon$. -/
theorem norm_socpFaceCenterParam_sub_limit_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    ‖socpFaceCenterParam ε - socpFaceLimitParam‖ = √2 * ε := by
  rw [norm_socpFaceCenterParam_sub_limit, abs_of_nonneg hε]

/-- Continuity of the affine cost-tilt curve `socpFaceCenterParam`. -/
theorem continuous_socpFaceCenterParam : Continuous socpFaceCenterParam := by
  rw [continuous_iff_continuousAt]
  intro ε₀
  rw [ContinuousAt, ConicLPParam.tendsto_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [socpFaceCenterParam_def]; exact tendsto_const_nhds
  · simp only [socpFaceCenterParam_def]; exact tendsto_const_nhds
  · simp only [socpFaceCenterParam_def]
    exact (continuous_id.smul continuous_const).tendsto ε₀

/-- Compact parameter segment $U = \{\theta_\varepsilon^{\mathrm{c}} \mid \varepsilon \in [0, 1]\}$
containing the limit and center families. -/
noncomputable def socpFaceParamSet : Set (ConicLPParam SOCP3Space ℝ) :=
  socpFaceCenterParam '' Set.Icc 0 1

/-- Definitional equality for `socpFaceParamSet`. -/
theorem socpFaceParamSet_def :
    socpFaceParamSet = socpFaceCenterParam '' Set.Icc 0 1 := rfl

/-- Operator component of `socpFaceLimitParam`. -/
@[simp]
theorem socpFaceLimitParam_op : socpFaceLimitParam.op = socpThirdCoordOp := rfl

/-- Right-hand side component of `socpFaceLimitParam`. -/
@[simp]
theorem socpFaceLimitParam_rhs : socpFaceLimitParam.rhs = 0 := rfl

/-- Cost component of `socpFaceLimitParam`. -/
@[simp]
theorem socpFaceLimitParam_cost : socpFaceLimitParam.cost = 0 := rfl

/-- Operator component of `socpFaceCenterParam`. -/
@[simp]
theorem socpFaceCenterParam_op (ε : ℝ) :
    (socpFaceCenterParam ε).op = socpThirdCoordOp := rfl

/-- Right-hand side component of `socpFaceCenterParam`. -/
@[simp]
theorem socpFaceCenterParam_rhs (ε : ℝ) : (socpFaceCenterParam ε).rhs = 0 := rfl

/-- Cost component of `socpFaceCenterParam`. -/
@[simp]
theorem socpFaceCenterParam_cost (ε : ℝ) :
    (socpFaceCenterParam ε).cost = ε • socpFaceTiltDir := rfl

/-- Compactness of `socpFaceParamSet`. -/
theorem isCompact_socpFaceParamSet : IsCompact socpFaceParamSet :=
  isCompact_Icc.image continuous_socpFaceCenterParam

/-- Closedness of `socpFaceParamSet`. -/
theorem isClosed_socpFaceParamSet : IsClosed socpFaceParamSet :=
  isCompact_socpFaceParamSet.isClosed

/-- Membership of `socpFaceCenterParam ε` in `socpFaceParamSet` for $\varepsilon \in [0, 1]$. -/
theorem socpFaceCenterParam_mem_socpFaceParamSet {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    socpFaceCenterParam ε ∈ socpFaceParamSet :=
  ⟨ε, hε, rfl⟩

/-- Membership of `socpFaceLimitParam` in `socpFaceParamSet`. -/
theorem socpFaceLimitParam_mem_socpFaceParamSet :
    socpFaceLimitParam ∈ socpFaceParamSet :=
  socpFaceCenterParam_zero ▸
    socpFaceCenterParam_mem_socpFaceParamSet ⟨le_rfl, zero_le_one⟩

/-- Every parameter in `socpFaceParamSet` has constraint operator `socpThirdCoordOp`. -/
theorem op_eq_of_mem_socpFaceParamSet {θ : ConicLPParam SOCP3Space ℝ}
    (hθ : θ ∈ socpFaceParamSet) : θ.op = socpThirdCoordOp := by
  rcases hθ with ⟨ε, -, rfl⟩; rfl

/-- Exact PDHG step-size coupling constant $\gamma_U = \sqrt{\eta_x \eta_y}$ on `socpFaceParamSet`.
-/
theorem pdhgGamma_socpFaceParamSet (ηx ηy : ℝ) :
    pdhgGamma ηx ηy socpFaceParamSet = √(ηx * ηy) := by
  rw [pdhgGamma_def]
  have himg : ((fun θ : ConicLPParam SOCP3Space ℝ ↦ √(ηx * ηy) * ‖θ.op‖) '' socpFaceParamSet) =
      {√(ηx * ηy)} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨socpFaceLimitParam, socpFaceLimitParam_mem_socpFaceParamSet, ?_⟩⟩
    · rintro ⟨θ, hθ, rfl⟩
      rw [op_eq_of_mem_socpFaceParamSet hθ, norm_socpThirdCoordOp, mul_one]
    · rw [hr, socpFaceLimitParam_def, norm_socpThirdCoordOp, mul_one]
  rw [himg, csSup_singleton]

/-- Whenever $\eta_x \eta_y < 1$, the PDHG coupling constant on `socpFaceParamSet` satisfies
$\gamma_U < 1$. -/
theorem pdhgGamma_socpFaceParamSet_lt_one {ηx ηy : ℝ} (hη : ηx * ηy < 1) :
    pdhgGamma ηx ηy socpFaceParamSet < 1 := by
  rw [pdhgGamma_socpFaceParamSet]
  rcases lt_or_ge (ηx * ηy) 0 with hneg | hnn
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]; exact zero_lt_one
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hnn hη

/-- Explicit verification of `StandingAssumptions` for PDHG on `socpFaceParamSet` whenever
$\eta_x > 0$, $\eta_y > 0$, and $\eta_x \eta_y < 1$. -/
theorem standingAssumptions_socpFace {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hη : ηx * ηy < 1) :
    ∃ L_U : ℝ → ℝ,
      StandingAssumptions socpCone3 socpFaceParamSet (pdhgMap socpCone3 ηx ηy)
        (pdhgMetricOp ηx ηy) (fun _ ↦ 1 / 2)
        ((1 - √(ηx * ηy)) * (max ηx ηy)⁻¹)
        ((1 + √(ηx * ηy)) * (min ηx ηy)⁻¹) L_U := by
  simpa only [pdhgGamma_socpFaceParamSet] using
    standingAssumptions_pdhg socpCone3 isCompact_socpFaceParamSet hηx hηy
      (pdhgGamma_socpFaceParamSet_lt_one hη)

/-- State-uniform residual Lipschitz continuity `HasUniformResidualLip` for PDHG on
`socpFaceParamSet` with explicit constant $\eta_x + \eta_y (1 + 2 \eta_x)$. -/
theorem hasUniformResidualLip_socpFace {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) :
    HasUniformResidualLip socpFaceParamSet (pdhgMap socpCone3 ηx ηy)
      (ηx + ηy * (1 + 2 * ηx)) := by
  have h := hasUniformResidualLip_pdhg_const socpCone3 hηx hηy
    (A := socpThirdCoordOp) (U := socpFaceParamSet) fun _ hθ ↦ op_eq_of_mem_socpFaceParamSet hθ
  simpa only [norm_socpThirdCoordOp, mul_one] using h

/-! ### 3. Exact Fixed-Point Sets, Proper Face Drop, and Distance Formula -/

/-- Four-dimensional primal–dual PDHG state space $\mathcal{H} = \mathrm{SOCP3Space} \times
\mathbb{R} \cong \mathbb{R}^4$. -/
abbrev SOCPPDHGState : Type := PDHGState SOCP3Space ℝ

/-- Coordinate constructor $((x_1, (x_2, x_3)), y) \in \mathrm{SOCPPDHGState}$. -/
noncomputable def socpPDHGVec (x₁ x₂ x₃ y : ℝ) : SOCPPDHGState :=
  WithLp.toLp 2 (socp3Vec x₁ x₂ x₃, y)

/-- Definitional unfolding of `socpPDHGVec`. -/
theorem socpPDHGVec_def (x₁ x₂ x₃ y : ℝ) :
    socpPDHGVec x₁ x₂ x₃ y = WithLp.toLp 2 (socp3Vec x₁ x₂ x₃, y) := rfl

/-- Primal component of `socpPDHGVec`. -/
@[simp, grind =]
theorem socpPDHGVec_fst (x₁ x₂ x₃ y : ℝ) :
    (socpPDHGVec x₁ x₂ x₃ y).fst = socp3Vec x₁ x₂ x₃ := rfl

/-- Dual component of `socpPDHGVec`. -/
@[simp, grind =]
theorem socpPDHGVec_snd (x₁ x₂ x₃ y : ℝ) : (socpPDHGVec x₁ x₂ x₃ y).snd = y := rfl

private theorem socpPDHGVec_ofLp_fst (x₁ x₂ x₃ y : ℝ) :
    (socpPDHGVec x₁ x₂ x₃ y).ofLp.1 = socp3Vec x₁ x₂ x₃ := rfl

private theorem socpPDHGVec_ofLp_snd (x₁ x₂ x₃ y : ℝ) :
    (socpPDHGVec x₁ x₂ x₃ y).ofLp.2 = y := rfl

/-- Coordinatewise extensionality for `SOCPPDHGState`. -/
theorem socpPDHGState_ext {z w : SOCPPDHGState}
    (h₁ : z.ofLp.1.fst = w.ofLp.1.fst)
    (h₂ : z.ofLp.1.snd.ofLp 0 = w.ofLp.1.snd.ofLp 0)
    (h₃ : z.ofLp.1.snd.ofLp 1 = w.ofLp.1.snd.ofLp 1)
    (hy : z.ofLp.2 = w.ofLp.2) : z = w :=
  (WithLp.ext_iff 2).mpr (Prod.ext (socp3Space_ext h₁ h₂ h₃) hy)

/-- Eta reconstruction on `SOCPPDHGState`. -/
theorem socpPDHGVec_eta (z : SOCPPDHGState) :
    socpPDHGVec z.ofLp.1.fst (z.ofLp.1.snd.ofLp 0) (z.ofLp.1.snd.ofLp 1) z.ofLp.2 = z :=
  socpPDHGState_ext rfl rfl rfl rfl

/-- Squared Euclidean norm on `SOCPPDHGState`. -/
theorem socpPDHGState_norm_sq (z : SOCPPDHGState) :
    ‖z‖ ^ 2 = z.ofLp.1.fst ^ 2 + z.ofLp.1.snd.ofLp 0 ^ 2 + z.ofLp.1.snd.ofLp 1 ^ 2 +
      z.ofLp.2 ^ 2 := by
  rw [PDHGState.norm_sq, socp3Space_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of `socpPDHGVec x₁ x₂ x₃ y`. -/
@[simp, grind =]
theorem norm_sq_socpPDHGVec (x₁ x₂ x₃ y : ℝ) :
    ‖socpPDHGVec x₁ x₂ x₃ y‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + y ^ 2 := by
  rw [socpPDHGState_norm_sq]; simp

/-- Two-dimensional primal–dual wedge
$V_{\bar{\theta}} = \{((x_1, x_2, 0), 0) \mid |x_2| \le x_1\}$ of limit PDHG fixed points. -/
def socpWedge : Set SOCPPDHGState :=
  {z : SOCPPDHGState |
    z.ofLp.1.snd.ofLp 1 = 0 ∧ z.ofLp.2 = 0 ∧ |z.ofLp.1.snd.ofLp 0| ≤ z.ofLp.1.fst}

/-- Definitional unfolding of `socpWedge`. -/
theorem socpWedge_def :
    socpWedge = {z : SOCPPDHGState |
      z.ofLp.1.snd.ofLp 1 = 0 ∧ z.ofLp.2 = 0 ∧ |z.ofLp.1.snd.ofLp 0| ≤ z.ofLp.1.fst} := rfl

/-- Coordinate membership characterization for `socpWedge`. -/
@[simp, grind =]
theorem mem_socpWedge_iff {z : SOCPPDHGState} :
    z ∈ socpWedge ↔
      z.ofLp.1.snd.ofLp 1 = 0 ∧ z.ofLp.2 = 0 ∧ |z.ofLp.1.snd.ofLp 0| ≤ z.ofLp.1.fst := Iff.rfl

/-- Parametrized representation $V_{\bar{\theta}} = \{(x_1, x_2, 0, 0) \mid |x_2| \le x_1\}$. -/
theorem socpWedge_eq_setOf :
    socpWedge = {z : SOCPPDHGState | ∃ x₁ x₂ : ℝ, |x₂| ≤ x₁ ∧ z = socpPDHGVec x₁ x₂ 0 0} := by
  ext z
  change z ∈ socpWedge ↔ ∃ x₁ x₂ : ℝ, |x₂| ≤ x₁ ∧ z = socpPDHGVec x₁ x₂ 0 0
  rw [mem_socpWedge_iff]
  refine ⟨fun ⟨h3, hy, habs⟩ ↦ ⟨z.ofLp.1.fst, z.ofLp.1.snd.ofLp 0, habs, ?_⟩, ?_⟩
  · symm; conv_rhs => rw [← socpPDHGVec_eta z, h3, hy]
  · rintro ⟨x₁, x₂, habs, rfl⟩; exact ⟨rfl, rfl, habs⟩

/-- One-dimensional extreme-ray edge face
$F = \{((r, r, 0), 0) \mid r \ge 0\} \subsetneq V_{\bar{\theta}}$. -/
def socpEdgeFace : Set SOCPPDHGState :=
  {z : SOCPPDHGState |
    0 ≤ z.ofLp.1.fst ∧ z.ofLp.1.snd.ofLp 0 = z.ofLp.1.fst ∧
      z.ofLp.1.snd.ofLp 1 = 0 ∧ z.ofLp.2 = 0}

/-- Definitional unfolding of `socpEdgeFace`. -/
theorem socpEdgeFace_def :
    socpEdgeFace = {z : SOCPPDHGState |
      0 ≤ z.ofLp.1.fst ∧ z.ofLp.1.snd.ofLp 0 = z.ofLp.1.fst ∧
        z.ofLp.1.snd.ofLp 1 = 0 ∧ z.ofLp.2 = 0} := rfl

/-- Coordinate membership characterization for `socpEdgeFace`. -/
@[simp, grind =]
theorem mem_socpEdgeFace_iff {z : SOCPPDHGState} :
    z ∈ socpEdgeFace ↔
      0 ≤ z.ofLp.1.fst ∧ z.ofLp.1.snd.ofLp 0 = z.ofLp.1.fst ∧
        z.ofLp.1.snd.ofLp 1 = 0 ∧ z.ofLp.2 = 0 := Iff.rfl

/-- Parametrized ray representation $F = \{(r, r, 0, 0) \mid r \ge 0\}$. -/
theorem socpEdgeFace_eq_setOf :
    socpEdgeFace = {z : SOCPPDHGState | ∃ r : ℝ, 0 ≤ r ∧ z = socpPDHGVec r r 0 0} := by
  ext z
  change z ∈ socpEdgeFace ↔ ∃ r : ℝ, 0 ≤ r ∧ z = socpPDHGVec r r 0 0
  rw [mem_socpEdgeFace_iff]
  refine ⟨fun ⟨hr, h2, h3, hy⟩ ↦ ⟨z.ofLp.1.fst, hr, ?_⟩, ?_⟩
  · symm; conv_rhs => rw [← socpPDHGVec_eta z, h2, h3, hy]
  · rintro ⟨r, hr, rfl⟩; exact ⟨hr, rfl, rfl, rfl⟩

/-- Closedness of `socpEdgeFace`. -/
theorem isClosed_socpEdgeFace : IsClosed socpEdgeFace := by
  have h1 : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.1.fst) :=
    (WithLp.fstL 2 ℝ ℝ _).continuous.comp (WithLp.fstL 2 ℝ SOCP3Space ℝ).continuous
  have h0_snd : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.1.snd.ofLp 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
      ((WithLp.sndL 2 ℝ ℝ _).continuous.comp (WithLp.fstL 2 ℝ SOCP3Space ℝ).continuous)
  have h1_snd : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.1.snd.ofLp 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous.comp
      ((WithLp.sndL 2 ℝ ℝ _).continuous.comp (WithLp.fstL 2 ℝ SOCP3Space ℝ).continuous)
  have hy : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.2) :=
    (WithLp.sndL 2 ℝ SOCP3Space ℝ).continuous
  rw [show socpEdgeFace =
      ({z | 0 ≤ z.ofLp.1.fst} ∩ {z | z.ofLp.1.snd.ofLp 0 = z.ofLp.1.fst}) ∩
        ({z | z.ofLp.1.snd.ofLp 1 = 0} ∩ {z | z.ofLp.2 = 0}) by
    ext z; simp [socpEdgeFace_def, and_assoc]]
  exact ((isClosed_le continuous_const h1).inter (isClosed_eq h0_snd h1)).inter
    ((isClosed_eq h1_snd continuous_const).inter (isClosed_eq hy continuous_const))

/-- Closedness of `socpWedge`. -/
theorem isClosed_socpWedge : IsClosed socpWedge := by
  have h1 : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.1.fst) :=
    (WithLp.fstL 2 ℝ ℝ _).continuous.comp (WithLp.fstL 2 ℝ SOCP3Space ℝ).continuous
  have h0_snd : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.1.snd.ofLp 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
      ((WithLp.sndL 2 ℝ ℝ _).continuous.comp (WithLp.fstL 2 ℝ SOCP3Space ℝ).continuous)
  have h1_snd : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.1.snd.ofLp 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous.comp
      ((WithLp.sndL 2 ℝ ℝ _).continuous.comp (WithLp.fstL 2 ℝ SOCP3Space ℝ).continuous)
  have hy : Continuous (fun z : SOCPPDHGState ↦ z.ofLp.2) :=
    (WithLp.sndL 2 ℝ SOCP3Space ℝ).continuous
  rw [show socpWedge =
      ({z | z.ofLp.1.snd.ofLp 1 = 0} ∩ {z | z.ofLp.2 = 0}) ∩
        {z | |z.ofLp.1.snd.ofLp 0| ≤ z.ofLp.1.fst} by
    ext z; simp [socpWedge_def, and_assoc]]
  exact ((isClosed_eq h1_snd continuous_const).inter (isClosed_eq hy continuous_const)).inter
    (isClosed_le (continuous_abs.comp h0_snd) h1)

/-- **Exact limit PDHG fixed-point set**: at $\bar{\theta} = (\bar{\mathcal{A}}, 0, 0)$, the PDHG
fixed-point set equals the two-dimensional wedge `socpWedge`. -/
theorem fixedPoints_pdhgMap_socpFaceLimitParam {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) :
    fixedPoints (pdhgMap socpCone3 ηx ηy socpFaceLimitParam) = socpWedge := by
  ext z
  rw [mem_fixedPoints_pdhgMap_iff socpCone3 hηx hηy, isKKTPoint_iff,
    ProperCone.innerDual_secondOrderCone, mem_socpWedge_iff]
  dsimp only
  rw [socpFaceLimitParam_op, socpFaceLimitParam_rhs, socpFaceLimitParam_cost,
    socpThirdCoordOp_apply, adjoint_socpThirdCoordOp_apply, zero_sub, socp3Vec_neg, neg_zero]
  constructor
  · rintro ⟨hx₃, -, -, hxK, hsK⟩
    have hy0 : z.ofLp.2 = 0 := by
      rw [socp3Vec_mem_socpCone3_iff_sq] at hsK
      exact neg_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hsK.2]))
    have hx_vec : z.ofLp.1 = socp3Vec z.ofLp.1.fst (z.ofLp.1.snd.ofLp 0) 0 := by
      conv_lhs => rw [← socp3Vec_eta z.ofLp.1, hx₃]
    rw [hx_vec, socp3Vec_zero_mem_socpCone3_iff] at hxK
    exact ⟨hx₃, hy0, hxK⟩
  · rintro ⟨hx₃, hy0, habs⟩
    have hx_vec : z.ofLp.1 = socp3Vec z.ofLp.1.fst (z.ofLp.1.snd.ofLp 0) 0 := by
      conv_lhs => rw [← socp3Vec_eta z.ofLp.1, hx₃]
    rw [hy0, neg_zero, socp3Vec_zero]
    refine ⟨hx₃, add_zero 0, inner_zero_right _, ?_, socpCone3.zero_mem⟩
    rw [hx_vec, socp3Vec_zero_mem_socpCone3_iff]
    exact habs

/-- **Exact center PDHG fixed-point set for every $\varepsilon > 0$**: without taking a limit,
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$ equals the single extreme ray `socpEdgeFace`
for every $\varepsilon > 0$. -/
theorem fixedPoints_pdhgMap_socpFaceCenterParam {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    fixedPoints (pdhgMap socpCone3 ηx ηy (socpFaceCenterParam ε)) = socpEdgeFace := by
  ext z
  rw [mem_fixedPoints_pdhgMap_iff socpCone3 hηx hηy, isKKTPoint_iff,
    ProperCone.innerDual_secondOrderCone, mem_socpEdgeFace_iff]
  dsimp only
  have hs_eq : (socpFaceCenterParam ε).cost -
      ContinuousLinearMap.adjoint (socpFaceCenterParam ε).op z.ofLp.2 =
      socp3Vec ε (-ε) (-z.ofLp.2) := by
    rw [socpFaceCenterParam_cost, socpFaceCenterParam_op, socpFaceTiltDir_def,
      adjoint_socpThirdCoordOp_apply, socp3Vec_smul, socp3Vec_sub]
    simp
  rw [hs_eq, socpFaceCenterParam_op, socpFaceCenterParam_rhs, socpFaceCenterParam_cost,
    socpThirdCoordOp_apply, adjoint_socpThirdCoordOp_apply]
  constructor
  · rintro ⟨hx₃, -, hcompl, hxK, hsK⟩
    rw [socp3Vec_mem_socpCone3_iff_sq] at hsK
    have hy0 : z.ofLp.2 = 0 := by nlinarith [hsK.2, sq_nonneg z.ofLp.2]
    have hx_vec : z.ofLp.1 = socp3Vec z.ofLp.1.fst (z.ofLp.1.snd.ofLp 0) 0 := by
      conv_lhs => rw [← socp3Vec_eta z.ofLp.1, hx₃]
    rw [hx_vec, socp3Vec_zero_mem_socpCone3_iff] at hxK
    rw [hx_vec, hy0, neg_zero, inner_socp3Vec] at hcompl
    have hx_eq : z.ofLp.1.snd.ofLp 0 = z.ofLp.1.fst := by
      have hmul : ε * (z.ofLp.1.fst - z.ofLp.1.snd.ofLp 0) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hε.ne']
    exact ⟨(abs_nonneg _).trans hxK, hx_eq, hx₃, hy0⟩
  · rintro ⟨hr, hx₂, hx₃, hy0⟩
    have hx_vec : z.ofLp.1 = socp3Vec z.ofLp.1.fst z.ofLp.1.fst 0 := by
      conv_lhs => rw [← socp3Vec_eta z.ofLp.1, hx₂, hx₃]
    rw [hy0, neg_zero]
    refine ⟨hx₃, ?_, ?_, ?_, ?_⟩
    · rw [socpFaceTiltDir_def, socp3Vec_zero, zero_add, socp3Vec_smul]; simp
    · rw [hx_vec, inner_socp3Vec]; ring
    · rw [hx_vec, socp3Vec_zero_mem_socpCone3_iff, abs_of_nonneg hr]
    · rw [socp3Vec_mem_socpCone3_iff_sq]; refine ⟨hε.le, by ring_nf; rfl⟩

/-- KKT solvability of `socpFaceCenterParam ε` for every $\varepsilon \ge 0$. -/
theorem socpFaceCenterParam_mem_kktDomain {ε : ℝ} (hε : 0 ≤ ε) :
    socpFaceCenterParam ε ∈ kktDomain socpCone3 := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · rw [socpFaceCenterParam_zero, ← fixedPoints_pdhgMap_nonempty_iff socpCone3 zero_lt_one
      zero_lt_one, fixedPoints_pdhgMap_socpFaceLimitParam zero_lt_one zero_lt_one]
    exact ⟨0, by simp [socpWedge_def]⟩
  · rw [← fixedPoints_pdhgMap_nonempty_iff socpCone3 zero_lt_one zero_lt_one,
      fixedPoints_pdhgMap_socpFaceCenterParam zero_lt_one zero_lt_one hpos]
    exact ⟨0, by simp [socpEdgeFace_def]⟩

/-- KKT solvability of `socpFaceLimitParam`. -/
theorem socpFaceLimitParam_mem_kktDomain : socpFaceLimitParam ∈ kktDomain socpCone3 :=
  socpFaceCenterParam_zero ▸ socpFaceCenterParam_mem_kktDomain le_rfl

/-- `socpFaceCenterParam` forms a valid `IsCenterFamily` on `socpFaceParamSet` converging to
`socpFaceLimitParam`. -/
theorem isCenterFamily_socpFaceCenterParam :
    IsCenterFamily socpCone3 socpFaceParamSet socpFaceLimitParam socpFaceCenterParam := by
  refine IsCenterFamily.of_isClosed isClosed_socpFaceParamSet ?_ ?_
  · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
      ⟨socpFaceCenterParam_mem_socpFaceParamSet ⟨hε.1.le, hε.2.le⟩,
        socpFaceCenterParam_mem_kktDomain hε.1.le⟩
  · simpa only [socpFaceCenterParam_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_socpFaceCenterParam.tendsto 0)

/-- The constant family $\varepsilon \mapsto \bar{\theta}$ is a valid `IsPetalFamily` on
`socpFaceParamSet`. -/
theorem isPetalFamily_socpFaceLimitParam :
    IsPetalFamily socpFaceParamSet socpFaceLimitParam (fun _ ↦ socpFaceLimitParam) :=
  isPetalFamily_const socpFaceLimitParam_mem_socpFaceParamSet

/-- Parameter tag `(0, fin)` at the limit parameter `socpFaceLimitParam`. -/
theorem paramTag_socpFaceLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hη : ηx * ηy < 1) :
    paramTag (pdhgMetricOp ηx ηy) (pdhgMap socpCone3 ηx ηy) socpFaceLimitParam = (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_socpFace hηx hηy hη
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss socpFaceLimitParam_mem_socpFaceParamSet).mpr
    socpFaceLimitParam_mem_kktDomain

/-- Parameter tag `(0, fin)` along `socpFaceCenterParam ε` for every $\varepsilon \in [0, 1]$. -/
theorem paramTag_socpFaceCenterParam {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hη : ηx * ηy < 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    paramTag (pdhgMetricOp ηx ηy) (pdhgMap socpCone3 ηx ηy) (socpFaceCenterParam ε) =
      (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_socpFace hηx hηy hη
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss
    (socpFaceCenterParam_mem_socpFaceParamSet hε)).mpr (socpFaceCenterParam_mem_kktDomain hε.1)

/-- Painlevé–Kuratowski convergence $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) \to F$ as
$\varepsilon \downarrow 0$. -/
theorem painleveKuratowskiTendsto_socpFace {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) :
    PainleveKuratowskiTendsto
      (fun ε ↦ fixedPoints (pdhgMap socpCone3 ηx ηy (socpFaceCenterParam ε)))
      (𝓝[>] (0 : ℝ)) socpEdgeFace := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      fixedPoints (pdhgMap socpCone3 ηx ηy (socpFaceCenterParam ε)) = socpEdgeFace :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
      fixedPoints_pdhgMap_socpFaceCenterParam hηx hηy hε
  refine painleveKuratowskiTendsto_of_subset ?_ ?_
  · intro z hz V hV
    exact hev.mono fun ε hε ↦ ⟨z, mem_of_mem_nhds hV, by dsimp only; rwa [hε]⟩
  · intro z hz
    rw [← isClosed_socpEdgeFace.closure_eq, mem_closure_iff_nhds]
    intro V hV
    obtain ⟨ε, ⟨w, hwV, hwC⟩, hε⟩ := (hz V hV).and_eventually hev |>.exists
    exact ⟨w, hwV, hε ▸ hwC⟩

/-- The extreme ray `socpEdgeFace` is a proper face (`IsProperFace`) of the two-dimensional wedge
`socpWedge`. -/
theorem isProperFace_socpEdgeFace : IsProperFace socpWedge socpEdgeFace := by
  refine ⟨⟨0, by simp [socpEdgeFace_def]⟩, ?_, ?_, ?_⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rintro z ⟨hr, hx₂, hx₃, hy0⟩
      exact ⟨hx₃, hy0, by rw [hx₂, abs_of_nonneg hr]⟩
    · intro heq
      have hw : socpPDHGVec 1 (-1) 0 0 ∈ socpWedge := by simp [socpWedge_def]
      rw [← heq] at hw
      simp [socpEdgeFace_def] at hw
      norm_num at hw
  · rintro u ⟨hu₁, hu₂, hu₃, huy⟩ v ⟨hv₁, hv₂, hv₃, hvy⟩ a b ha hb hab
    simp only [mem_socpEdgeFace_iff, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, WithLp.add_fst, WithLp.smul_fst,
      WithLp.add_snd, WithLp.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hv₁),
      by rw [hu₂, hv₂], by rw [hu₃, hv₃]; ring, by rw [huy, hvy]; ring⟩
  · refine ⟨fun z ⟨hr, hx₂, hx₃, hy0⟩ ↦ ⟨hx₃, hy0, by rw [hx₂, abs_of_nonneg hr]⟩, ?_⟩
    rintro u ⟨hu₃, huy, hu_abs⟩ v ⟨hv₃, hvy, hv_abs⟩ z ⟨hr, hz₂, -, -⟩ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
      WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hz₂
    have hu_diff : 0 ≤ u.ofLp.1.fst - u.ofLp.1.snd.ofLp 0 := by linarith [(abs_le.mp hu_abs).2]
    have hv_diff : 0 ≤ v.ofLp.1.fst - v.ofLp.1.snd.ofLp 0 := by linarith [(abs_le.mp hv_abs).2]
    have hu_eq : u.ofLp.1.snd.ofLp 0 = u.ofLp.1.fst := by nlinarith
    exact ⟨(abs_nonneg _).trans hu_abs, hu_eq, hu₃, huy⟩

/-- **Exact Euclidean distance from `socpWedge` to `socpEdgeFace`**: for every
$z = ((x_1, x_2, 0), 0) \in \mathrm{socpWedge}$,
$\mathrm{dist}(z, F) = (x_1 - x_2) / \sqrt{2} = |x_1 - x_2| / \sqrt{2}$. -/
theorem infDist_socpEdgeFace_of_mem_socpWedge {z : SOCPPDHGState} (hz : z ∈ socpWedge) :
    Metric.infDist z socpEdgeFace = (z.ofLp.1.fst - z.ofLp.1.snd.ofLp 0) / √2 := by
  obtain ⟨hx₃, hy0, habs⟩ := hz
  set x₁ : ℝ := z.ofLp.1.fst
  set x₂ : ℝ := z.ofLp.1.snd.ofLp 0
  have hdiff_nn : 0 ≤ x₁ - x₂ := by linarith [(abs_le.mp habs).2]
  have hsum_nn : 0 ≤ x₁ + x₂ := by linarith [(abs_le.mp habs).1]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : socpEdgeFace.Nonempty := ⟨0, by simp [socpEdgeFace_def]⟩
  refine le_antisymm ?_ ?_
  · let r₀ : ℝ := (x₁ + x₂) / 2
    have hw₀ : socpPDHGVec r₀ r₀ 0 0 ∈ socpEdgeFace := by
      simp only [mem_socpEdgeFace_iff, socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socp3Vec_fst,
        socp3Vec_snd_zero, socp3Vec_snd_one]
      exact ⟨by positivity, trivial, trivial, trivial⟩
    have hdist_sq : dist z (socpPDHGVec r₀ r₀ 0 0) ^ 2 = ((x₁ - x₂) / √2) ^ 2 := by
      rw [dist_eq_norm, socpPDHGState_norm_sq]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, WithLp.sub_fst, WithLp.sub_snd,
        Pi.sub_apply, socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socp3Vec_fst, socp3Vec_snd_zero,
        socp3Vec_snd_one, hx₃, hy0, sub_zero, div_pow, hsq2]
      dsimp only [r₀, x₁, x₂]
      ring
    have hdist_eq : dist z (socpPDHGVec r₀ r₀ 0 0) = (x₁ - x₂) / √2 := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sq, Real.sqrt_sq (by positivity)]
    exact (Metric.infDist_le_dist_of_mem hw₀).trans_eq hdist_eq
  · refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_
    obtain ⟨hr, hw₂, hw₃, hwy⟩ := hw
    set r : ℝ := w.ofLp.1.fst
    have hdist_sq : ((x₁ - x₂) / √2) ^ 2 ≤ dist z w ^ 2 := by
      rw [dist_eq_norm, socpPDHGState_norm_sq]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, WithLp.sub_fst, WithLp.sub_snd,
        Pi.sub_apply, hx₃, hy0, hw₂, hw₃, hwy, sub_zero, div_pow, hsq2]
      dsimp only [r, x₁, x₂]
      nlinarith [sq_nonneg (x₁ + x₂ - 2 * r)]
    exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hdist_sq

/-! ### 4. Face-Selection ASR Instantiation, Inactive Projection, and 2D Box Slice -/

/-- **Instantiation of the face-selection ASR theorem on `socpWedge`**: for any $c_0 > 0$ and any
nonempty bounded $S \subseteq \{z \in \mathrm{socpWedge} \mid c_0 \le \mathrm{dist}(z, F)\}$, the
constant family $\varepsilon \mapsto S$ is an afterimage slow region family with
$\rho_\varepsilon = O(\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}})$. -/
theorem isAfterimageSlowRegionFamily_socpFace {ηx ηy c₀ : ℝ} {S : Set SOCPPDHGState}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hη : ηx * ηy < 1) (hc₀ : 0 < c₀)
    (hS_sub : S ⊆ {z ∈ socpWedge | c₀ ≤ Metric.infDist z socpEdgeFace})
    (hS_ne : S.Nonempty) (hS_bdd : IsBounded S) :
    IsAfterimageSlowRegionFamily (pdhgMetricOp ηx ηy) (pdhgMap socpCone3 ηx ηy)
        socpFaceCenterParam (fun _ ↦ socpFaceLimitParam) (fun _ ↦ S) ∧
      vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam (fun _ ↦ S)
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ‖socpFaceCenterParam ε - socpFaceLimitParam‖) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_socpFace hηx hηy hη
  have hfix0 := fixedPoints_pdhgMap_socpFaceLimitParam hηx hηy
  have hsep : 0 < sInf ((fun z ↦ Metric.infDist z socpEdgeFace) '' S) :=
    hc₀.trans_le (le_csInf (hS_ne.image _) fun _ ⟨z, hz, hr⟩ ↦ hr ▸ (hS_sub hz).2)
  exact isAfterimageSlowRegionFamily_faceSelection hAss isCenterFamily_socpFaceCenterParam
    (paramTag_socpFaceLimitParam hηx hηy hη) (painleveKuratowskiTendsto_socpFace hηx hηy)
    (hfix0.symm ▸ isProperFace_socpEdgeFace)
    (fun z hz ↦ hfix0.symm ▸ (hS_sub hz).1) hS_ne hS_bdd hsep

/-- **Exact inactive-projection residual identity**: for every $z \in \mathrm{socpWedge}$ with
$\mathrm{dist}(z, F) \ge c_0$ and $\varepsilon \le c_0 / (\sqrt{2}\eta_x)$ ($\eta_x > 0$), the
shifted primal point $x - \eta_x \varepsilon (1, -1, 0)$ remains inside $\mathcal{Q}^3$, so the
cone projection is inactive and
$\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) = (-\eta_x \varepsilon, \eta_x \varepsilon, 0, 0)$. -/
theorem residualMap_socpFaceCenterParam_of_mem_socpWedge {ηx c₀ ε : ℝ} (ηy : ℝ)
    {z : SOCPPDHGState} (hηx : 0 < ηx) (hz : z ∈ socpWedge)
    (hdist : c₀ ≤ Metric.infDist z socpEdgeFace)
    (hε_le : ε ≤ c₀ / (√2 * ηx)) :
    residualMap (pdhgMap socpCone3 ηx ηy) (socpFaceCenterParam ε) z =
      socpPDHGVec (-(ηx * ε)) (ηx * ε) 0 0 := by
  rw [infDist_socpEdgeFace_of_mem_socpWedge hz] at hdist
  obtain ⟨hx₃, hy0, habs⟩ := hz
  set x₁ : ℝ := z.ofLp.1.fst
  set x₂ : ℝ := z.ofLp.1.snd.ofLp 0
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiff_ge : √2 * c₀ ≤ x₁ - x₂ := by
    have hmul := mul_le_mul_of_nonneg_left hdist hrt2.le
    rwa [mul_div_cancel₀ _ hrt2.ne'] at hmul
  have h2ηε : 2 * (ηx * ε) ≤ x₁ - x₂ := by
    have hden_pos : 0 < √2 * ηx := mul_pos hrt2 hηx
    have h1 : √2 * ηx * ε ≤ c₀ := (le_div_iff₀' hden_pos).mp hε_le
    have h2 : √2 * (√2 * ηx * ε) ≤ √2 * c₀ := mul_le_mul_of_nonneg_left h1 hrt2.le
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
    linarith [show √2 * (√2 * ηx * ε) = 2 * (ηx * ε) by calc
      √2 * (√2 * ηx * ε) = (√2 * √2) * (ηx * ε) := by ring
      _ = 2 * (ηx * ε) := by rw [hsq]]
  have hsum_nn : 0 ≤ x₁ + x₂ := by linarith [(abs_le.mp habs).1]
  have hx_vec : z.ofLp.1 = socp3Vec x₁ x₂ 0 := by
    conv_lhs => rw [← socp3Vec_eta z.ofLp.1, hx₃]
  have hw_eq : z.ofLp.1 - ηx • ((socpFaceCenterParam ε).cost -
      ContinuousLinearMap.adjoint (socpFaceCenterParam ε).op z.ofLp.2) =
      socp3Vec (x₁ - ηx * ε) (x₂ + ηx * ε) 0 := by
    rw [hx_vec, hy0, map_zero, sub_zero, socpFaceCenterParam_cost, socpFaceTiltDir_def,
      smul_smul, socp3Vec_smul, socp3Vec_sub]
    exact socp3Space_ext (by simp) (by simp) (by simp)
  have hw_mem : socp3Vec (x₁ - ηx * ε) (x₂ + ηx * ε) 0 ∈ socpCone3 := by
    rw [socp3Vec_zero_mem_socpCone3_iff, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hxp : pdhgXPlus socpCone3 ηx (socpFaceCenterParam ε) z =
      socp3Vec (x₁ - ηx * ε) (x₂ + ηx * ε) 0 := by
    rw [pdhgXPlus_def, hw_eq, ProperCone.secondOrderCone_proj_of_norm_le
      (ProperCone.mem_secondOrderCone_iff.mp hw_mem)]
  have hyp : pdhgYPlus socpCone3 ηx ηy (socpFaceCenterParam ε) z = 0 := by
    rw [pdhgYPlus_def, hxp, hx_vec, hy0, socpFaceCenterParam_rhs, socpFaceCenterParam_op,
      socp3Vec_smul, socp3Vec_sub, socpThirdCoordOp_apply]
    simp
  rw [residualMap_apply, pdhgMap_def, hxp, hyp]
  exact socpPDHGState_ext
    (by change (x₁ - ηx * ε) - x₁ = -(ηx * ε); ring)
    (by change (x₂ + ηx * ε) - x₂ = ηx * ε; ring)
    (by change (0 : ℝ) - z.ofLp.1.snd.ofLp 1 = 0; rw [hx₃, sub_zero])
    (by change (0 : ℝ) - z.ofLp.2 = 0; rw [hy0, sub_zero])

/-- Exact Euclidean norm $\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\| = \sqrt{2}\eta_x
\varepsilon$ on the inactive-projection regime. -/
theorem norm_residualMap_socpFaceCenterParam_of_mem_socpWedge {ηx c₀ ε : ℝ} (ηy : ℝ)
    {z : SOCPPDHGState} (hηx : 0 < ηx) (hz : z ∈ socpWedge)
    (hdist : c₀ ≤ Metric.infDist z socpEdgeFace)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ c₀ / (√2 * ηx)) :
    ‖residualMap (pdhgMap socpCone3 ηx ηy) (socpFaceCenterParam ε) z‖ = √2 * ηx * ε := by
  rw [residualMap_socpFaceCenterParam_of_mem_socpWedge ηy hηx hz hdist hε_le,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq_socpPDHGVec]
  have hsq : (-(ηx * ε)) ^ 2 + (ηx * ε) ^ 2 + 0 ^ 2 + 0 ^ 2 = (√2 * ηx * ε) ^ 2 := by
    calc (-(ηx * ε)) ^ 2 + (ηx * ε) ^ 2 + 0 ^ 2 + 0 ^ 2
        = 2 * (ηx * ε) ^ 2 := by ring
      _ = √2 ^ 2 * (ηx * ε) ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = (√2 * ηx * ε) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- **Exact dynamic PDHG metric residual norm** $\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\|_{
G_{\theta_\varepsilon^{\mathrm{c}}}} = \sqrt{2\eta_x}\,\varepsilon$ on the inactive-projection
regime. -/
theorem metricNorm_residualMap_socpFaceCenterParam_of_mem_socpWedge {ηx c₀ ε : ℝ} (ηy : ℝ)
    {z : SOCPPDHGState} (hηx : 0 < ηx) (hz : z ∈ socpWedge)
    (hdist : c₀ ≤ Metric.infDist z socpEdgeFace)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ c₀ / (√2 * ηx)) :
    metricNorm (pdhgMetricOp ηx ηy (socpFaceCenterParam ε))
      (residualMap (pdhgMap socpCone3 ηx ηy) (socpFaceCenterParam ε) z) =
      √(2 * ηx) * ε := by
  rw [residualMap_socpFaceCenterParam_of_mem_socpWedge ηy hηx hz hdist hε_le,
    metricNorm_def, pdhgMetricOp_apply, WithLp.prod_inner_apply]
  simp only [socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socpFaceCenterParam_op, map_zero,
    add_zero, smul_zero, socpThirdCoordOp_apply, socp3Vec_snd_one, inner_zero_right,
    socp3Vec_smul, inner_socp3Vec]
  have hval : -(ηx * ε) * (ηx⁻¹ * -(ηx * ε)) + ηx * ε * (ηx⁻¹ * (ηx * ε)) + 0 * (ηx⁻¹ * 0) =
      2 * ηx * ε ^ 2 := by
    field_simp [hηx.ne']
    ring
  rw [hval, Real.sqrt_mul (by positivity), Real.sqrt_sq hε_nn]

/-- **Exact upper bound $\rho_\varepsilon \le \sqrt{2}\eta_x \varepsilon / c_0$**: for any
$S \subseteq \{z \in \mathrm{socpWedge} \mid c_0 \le \mathrm{dist}(z, F)\}$ ($c_0 > 0$) and
$0 < \varepsilon \le c_0 / (\sqrt{2}\eta_x)$, the vanishing modulus is bounded by
$\sqrt{2}\eta_x \varepsilon / c_0$. -/
theorem vanishingModulus_socpFace_le {ηx ηy c₀ ε : ℝ} {S : Set SOCPPDHGState}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc₀ : 0 < c₀)
    (hS_sub : S ⊆ {z ∈ socpWedge | c₀ ≤ Metric.infDist z socpEdgeFace})
    (hε_pos : 0 < ε) (hε_le : ε ≤ c₀ / (√2 * ηx)) :
    vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam (fun _ ↦ S) ε ≤
      √2 * ηx * ε / c₀ := by
  refine (vanishingModulus_le_of_forall_le (by positivity) fun z hz ↦ ?_).2
  obtain ⟨hzW, hdist⟩ := hS_sub hz
  rw [fixedPoints_pdhgMap_socpFaceCenterParam hηx hηy hε_pos,
    norm_residualMap_socpFaceCenterParam_of_mem_socpWedge ηy hηx hzW hdist hε_pos.le hε_le]
  calc √2 * ηx * ε
      = (√2 * ηx * ε / c₀) * c₀ := (div_mul_cancel₀ _ hc₀.ne').symm
    _ ≤ (√2 * ηx * ε / c₀) * Metric.infDist z socpEdgeFace :=
        mul_le_mul_of_nonneg_left hdist (by positivity)

/-- **Exact vanishing modulus $\rho_\varepsilon = \sqrt{2}\eta_x \varepsilon / c_0$** whenever
$\inf_{z \in S} \mathrm{dist}(z, F) = c_0$ ($c_0 > 0$) and $0 < \varepsilon \le c_0 /
(\sqrt{2}\eta_x)$. -/
theorem vanishingModulus_socpFace_eq_of_sInf_eq {ηx ηy c₀ ε : ℝ} {S : Set SOCPPDHGState}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc₀ : 0 < c₀)
    (hS_sub : S ⊆ {z ∈ socpWedge | c₀ ≤ Metric.infDist z socpEdgeFace})
    (hS_ne : S.Nonempty)
    (hS_inf : sInf ((fun z ↦ Metric.infDist z socpEdgeFace) '' S) = c₀)
    (hε_pos : 0 < ε) (hε_le : ε ≤ c₀ / (√2 * ηx)) :
    vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam (fun _ ↦ S) ε =
      √2 * ηx * ε / c₀ := by
  refine le_antisymm (vanishingModulus_socpFace_le hηx hηy hc₀ hS_sub hε_pos hε_le) ?_
  have hbdd : BddAbove
      (srRatioSet (pdhgMap socpCone3 ηx ηy) (socpFaceCenterParam ε) S) :=
    (vanishingModulus_le_of_forall_le (T := pdhgMap socpCone3 ηx ηy)
      (θc := socpFaceCenterParam) (S := fun _ ↦ S) (ε := ε) (L := √2 * ηx * ε / c₀)
      (by positivity) fun z hz ↦ by
        obtain ⟨hzW, hdist⟩ := hS_sub hz
        rw [fixedPoints_pdhgMap_socpFaceCenterParam hηx hηy hε_pos,
          norm_residualMap_socpFaceCenterParam_of_mem_socpWedge ηy hηx hzW hdist hε_pos.le hε_le]
        calc √2 * ηx * ε = (√2 * ηx * ε / c₀) * c₀ := (div_mul_cancel₀ _ hc₀.ne').symm
          _ ≤ (√2 * ηx * ε / c₀) * Metric.infDist z socpEdgeFace :=
            mul_le_mul_of_nonneg_left hdist (by positivity)).1
  by_contra hlt
  push Not at hlt
  set ρ := vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam (fun _ ↦ S) ε
  have hnum_pos : 0 < √2 * ηx * ε := by positivity
  have ⟨z₀, hz₀S⟩ := hS_ne
  have hρ_pos : 0 < ρ := by
    obtain ⟨hzW, hdist⟩ := hS_sub hz₀S
    have hd_pos : 0 < Metric.infDist z₀ socpEdgeFace := hc₀.trans_le hdist
    have hmem : √2 * ηx * ε / Metric.infDist z₀ socpEdgeFace ∈
        srRatioSet (pdhgMap socpCone3 ηx ηy) (socpFaceCenterParam ε) S := by
      refine ⟨z₀, hz₀S, ?_⟩
      dsimp only
      rw [fixedPoints_pdhgMap_socpFaceCenterParam hηx hηy hε_pos,
        norm_residualMap_socpFaceCenterParam_of_mem_socpWedge ηy hηx hzW hdist hε_pos.le hε_le]
    exact (div_pos hnum_pos hd_pos).trans_le (le_csSup hbdd hmem)
  have hc₀_lt : c₀ < √2 * ηx * ε / ρ :=
    (lt_div_iff₀ hρ_pos).mpr (by linarith [(lt_div_iff₀ hc₀).mp hlt])
  rw [← hS_inf] at hc₀_lt
  have hbdd_inf : BddBelow ((fun z ↦ Metric.infDist z socpEdgeFace) '' S) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg⟩
  obtain ⟨_, ⟨z, hzS, rfl⟩, hdz_lt⟩ := (csInf_lt_iff hbdd_inf (hS_ne.image _)).mp hc₀_lt
  obtain ⟨hzW, hdist⟩ := hS_sub hzS
  have hd_pos : 0 < Metric.infDist z socpEdgeFace := hc₀.trans_le hdist
  have hle_ρ : √2 * ηx * ε / Metric.infDist z socpEdgeFace ≤ ρ := by
    refine le_csSup hbdd ⟨z, hzS, ?_⟩
    dsimp only
    rw [fixedPoints_pdhgMap_socpFaceCenterParam hηx hηy hε_pos,
      norm_residualMap_socpFaceCenterParam_of_mem_socpWedge ηy hηx hzW hdist hε_pos.le hε_le]
  have hcontra : √2 * ηx * ε < √2 * ηx * ε := by
    calc √2 * ηx * ε ≤ ρ * Metric.infDist z socpEdgeFace := (div_le_iff₀ hd_pos).mp hle_ρ
      _ < ρ * (√2 * ηx * ε / ρ) := mul_lt_mul_of_pos_left hdz_lt hρ_pos
      _ = √2 * ηx * ε := mul_div_cancel₀ _ hρ_pos.ne'
  exact hcontra.false

/-- Explicit compact two-dimensional wedge slice
$S_{\mathrm{box}}(c_0) = \{z \in \mathrm{socpWedge} \mid \sqrt{2}\,c_0 \le x_1 - x_2 \text{ and }
x_1 \le 2\sqrt{2}\,c_0\}$. -/
def socpFaceSliceBox (c₀ : ℝ) : Set SOCPPDHGState :=
  {z ∈ socpWedge | √2 * c₀ ≤ z.ofLp.1.fst - z.ofLp.1.snd.ofLp 0 ∧ z.ofLp.1.fst ≤ 2 * √2 * c₀}

/-- Definitional unfolding of `socpFaceSliceBox`. -/
theorem socpFaceSliceBox_def (c₀ : ℝ) :
    socpFaceSliceBox c₀ =
      {z ∈ socpWedge |
        √2 * c₀ ≤ z.ofLp.1.fst - z.ofLp.1.snd.ofLp 0 ∧ z.ofLp.1.fst ≤ 2 * √2 * c₀} := rfl

/-- Membership characterization for `socpFaceSliceBox`. -/
@[simp, grind =]
theorem mem_socpFaceSliceBox_iff {c₀ : ℝ} {z : SOCPPDHGState} :
    z ∈ socpFaceSliceBox c₀ ↔
      z ∈ socpWedge ∧ √2 * c₀ ≤ z.ofLp.1.fst - z.ofLp.1.snd.ofLp 0 ∧
        z.ofLp.1.fst ≤ 2 * √2 * c₀ := Iff.rfl

/-- Inclusion of `socpFaceSliceBox c₀` in the $c_0$-separated subset of `socpWedge`. -/
theorem socpFaceSliceBox_subset (c₀ : ℝ) :
    socpFaceSliceBox c₀ ⊆ {z ∈ socpWedge | c₀ ≤ Metric.infDist z socpEdgeFace} := by
  rintro z ⟨hzW, hdiff, -⟩
  refine ⟨hzW, ?_⟩
  rw [infDist_socpEdgeFace_of_mem_socpWedge hzW,
    le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), mul_comm]
  exact hdiff

/-- Nonemptiness of `socpFaceSliceBox c₀` for $c_0 > 0$. -/
theorem nonempty_socpFaceSliceBox {c₀ : ℝ} (hc₀ : 0 < c₀) : (socpFaceSliceBox c₀).Nonempty := by
  have hpos : 0 < √2 * c₀ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hc₀
  refine ⟨socpPDHGVec (√2 * c₀) 0 0 0, ?_⟩
  rw [mem_socpFaceSliceBox_iff, mem_socpWedge_iff]
  simp only [socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socp3Vec_fst, socp3Vec_snd_zero,
    socp3Vec_snd_one, abs_zero, sub_zero]
  exact ⟨⟨trivial, trivial, hpos.le⟩, le_rfl, by linarith⟩

/-- Boundedness of `socpFaceSliceBox c₀`. -/
theorem isBounded_socpFaceSliceBox (c₀ : ℝ) : IsBounded (socpFaceSliceBox c₀) := by
  let R : ℝ := max 0 (2 * √2 * c₀)
  have hR : 0 ≤ R := le_max_left _ _
  refine (Metric.isBounded_closedBall (x := (0 : SOCPPDHGState)) (r := √2 * R)).subset ?_
  rintro z ⟨⟨hx₃, hy0, habs⟩, -, hx₁_le⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx₁_R : |z.ofLp.1.fst| ≤ R := by
    rw [abs_of_nonneg ((abs_nonneg _).trans habs)]
    exact hx₁_le.trans (le_max_right _ _)
  have hx₂_R : |z.ofLp.1.snd.ofLp 0| ≤ R :=
    habs.trans (hx₁_le.trans (le_max_right _ _))
  have hsq : ‖z‖ ^ 2 ≤ (√2 * R) ^ 2 := by
    rw [socpPDHGState_norm_sq, hx₃, hy0, mul_pow, Real.sq_sqrt zero_le_two]
    have h1 : z.ofLp.1.fst ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx₁_R 2
    have h2 : z.ofLp.1.snd.ofLp 0 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx₂_R 2
    linarith
  exact (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp hsq

/-- Exact infimal distance $\inf_{z \in S_{\mathrm{box}}(c_0)} \mathrm{dist}(z, F) = c_0$ for
$c_0 > 0$. -/
theorem sInf_infDist_socpFaceSliceBox {c₀ : ℝ} (hc₀ : 0 < c₀) :
    sInf ((fun z ↦ Metric.infDist z socpEdgeFace) '' socpFaceSliceBox c₀) = c₀ := by
  have hpos : 0 < √2 * c₀ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hc₀
  let z₀ : SOCPPDHGState := socpPDHGVec (√2 * c₀) 0 0 0
  have hz₀ : z₀ ∈ socpFaceSliceBox c₀ := by
    rw [mem_socpFaceSliceBox_iff, mem_socpWedge_iff]
    simp only [z₀, socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socp3Vec_fst, socp3Vec_snd_zero,
      socp3Vec_snd_one, abs_zero, sub_zero]
    exact ⟨⟨trivial, trivial, hpos.le⟩, le_rfl, by linarith⟩
  have hz₀_dist : Metric.infDist z₀ socpEdgeFace = c₀ := by
    rw [infDist_socpEdgeFace_of_mem_socpWedge hz₀.1]
    simp only [z₀, socpPDHGVec_ofLp_fst, socp3Vec_fst, socp3Vec_snd_zero, sub_zero]
    exact mul_div_cancel_left₀ c₀ (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hbdd : BddBelow ((fun z ↦ Metric.infDist z socpEdgeFace) '' socpFaceSliceBox c₀) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg⟩
  have hmem : Metric.infDist z₀ socpEdgeFace ∈
      (fun z ↦ Metric.infDist z socpEdgeFace) '' socpFaceSliceBox c₀ := ⟨z₀, hz₀, rfl⟩
  refine le_antisymm ((csInf_le hbdd hmem).trans_eq hz₀_dist) ?_
  refine le_csInf ((nonempty_socpFaceSliceBox hc₀).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (socpFaceSliceBox_subset c₀ hz).2

/-- **Positive affine dimension of `socpFaceSliceBox c₀`**: for $c_0 > 0$, `socpFaceSliceBox c₀`
contains two linearly independent displacement vectors, so its affine direction has dimension at
least $2$. -/
theorem two_le_finrank_vectorSpan_socpFaceSliceBox {c₀ : ℝ} (hc₀ : 0 < c₀) :
    2 ≤ Module.finrank ℝ (vectorSpan ℝ (socpFaceSliceBox c₀)) := by
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  let a : ℝ := √2 * c₀
  have ha : 0 < a := mul_pos hrt2 hc₀
  let z₀ : SOCPPDHGState := socpPDHGVec a 0 0 0
  let z₁ : SOCPPDHGState := socpPDHGVec (2 * a) 0 0 0
  let z₂ : SOCPPDHGState := socpPDHGVec a (-a) 0 0
  have hz₀ : z₀ ∈ socpFaceSliceBox c₀ := by
    rw [mem_socpFaceSliceBox_iff, mem_socpWedge_iff]
    simp only [z₀, a, socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socp3Vec_fst, socp3Vec_snd_zero,
      socp3Vec_snd_one, abs_zero, sub_zero]
    exact ⟨⟨trivial, trivial, ha.le⟩, le_rfl, by linarith⟩
  have hz₁ : z₁ ∈ socpFaceSliceBox c₀ := by
    rw [mem_socpFaceSliceBox_iff, mem_socpWedge_iff]
    simp only [z₁, a, socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socp3Vec_fst, socp3Vec_snd_zero,
      socp3Vec_snd_one, abs_zero, sub_zero]
    exact ⟨⟨trivial, trivial, by linarith⟩, by linarith, by linarith⟩
  have hz₂ : z₂ ∈ socpFaceSliceBox c₀ := by
    rw [mem_socpFaceSliceBox_iff, mem_socpWedge_iff]
    simp only [z₂, a, socpPDHGVec_ofLp_fst, socpPDHGVec_ofLp_snd, socp3Vec_fst, socp3Vec_snd_zero,
      socp3Vec_snd_one, abs_neg, abs_of_pos ha]
    exact ⟨⟨trivial, trivial, le_rfl⟩, by linarith, by linarith⟩
  let v₁ : vectorSpan ℝ (socpFaceSliceBox c₀) :=
    ⟨z₁ -ᵥ z₀, vsub_mem_vectorSpan ℝ hz₁ hz₀⟩
  let v₂ : vectorSpan ℝ (socpFaceSliceBox c₀) :=
    ⟨z₂ -ᵥ z₀, vsub_mem_vectorSpan ℝ hz₂ hz₀⟩
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hval := congrArg Subtype.val hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero, v₁, v₂,
      vsub_eq_sub] at hval
    have hc1 := congrArg (fun w : SOCPPDHGState ↦ w.ofLp.1.fst) hval
    have hc2 := congrArg (fun w : SOCPPDHGState ↦ w.ofLp.1.snd.ofLp 0) hval
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_zero,
      Prod.fst_add, Prod.fst_sub, Prod.fst_zero, Prod.smul_fst, WithLp.add_fst, WithLp.smul_fst,
      WithLp.sub_fst, WithLp.zero_fst, WithLp.add_snd, WithLp.smul_snd, WithLp.sub_snd,
      WithLp.zero_snd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      z₀, z₁, z₂, socpPDHGVec_ofLp_fst, socp3Vec_fst, socp3Vec_snd_zero] at hc1 hc2
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (by linarith : g 0 * a = 0)).resolve_right ha.ne'
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (by linarith : g 1 * a = 0)).resolve_right ha.ne'
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  simpa using hli.fintype_card_le_finrank

/-- **Exact vanishing modulus on `socpFaceSliceBox c₀`**: for $c_0 > 0$ and
$0 < \varepsilon \le c_0 / (\sqrt{2}\eta_x)$,
$\rho_\varepsilon = \sqrt{2}\eta_x \varepsilon / c_0 =
(\eta_x / c_0)\,\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}}$. -/
theorem vanishingModulus_socpFaceSliceBox_eq {ηx ηy c₀ ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc₀ : 0 < c₀)
    (hε_pos : 0 < ε) (hε_le : ε ≤ c₀ / (√2 * ηx)) :
    vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam
        (fun _ ↦ socpFaceSliceBox c₀) ε = √2 * ηx * ε / c₀ ∧
      vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam
        (fun _ ↦ socpFaceSliceBox c₀) ε =
        ηx * ‖socpFaceCenterParam ε - socpFaceLimitParam‖ / c₀ := by
  have heq := vanishingModulus_socpFace_eq_of_sInf_eq hηx hηy hc₀
    (socpFaceSliceBox_subset c₀) (nonempty_socpFaceSliceBox hc₀)
    (sInf_infDist_socpFaceSliceBox hc₀) hε_pos hε_le
  refine ⟨heq, ?_⟩
  rw [heq, norm_socpFaceCenterParam_sub_limit_of_nonneg hε_pos.le]
  ring

/-- **Exact $\Theta(\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}})$ scaling on
`socpFaceSliceBox c₀`**: `socpFaceSliceBox c₀` ($c_0 > 0$) is a positive-dimensional bounded ASR
family whose vanishing modulus satisfies
$\rho_\varepsilon = \Theta(\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}})$. -/
theorem vanishingModulus_socpFaceSliceBox_isTheta {ηx ηy c₀ : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hη : ηx * ηy < 1) (hc₀ : 0 < c₀) :
    IsAfterimageSlowRegionFamily (pdhgMetricOp ηx ηy) (pdhgMap socpCone3 ηx ηy)
        socpFaceCenterParam (fun _ ↦ socpFaceLimitParam) (fun _ ↦ socpFaceSliceBox c₀) ∧
      vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam
        (fun _ ↦ socpFaceSliceBox c₀) =Θ[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ‖socpFaceCenterParam ε - socpFaceLimitParam‖) := by
  obtain ⟨hASR, hBigO⟩ := isAfterimageSlowRegionFamily_socpFace hηx hηy hη hc₀
    (socpFaceSliceBox_subset c₀) (nonempty_socpFaceSliceBox hc₀) (isBounded_socpFaceSliceBox c₀)
  refine ⟨hASR, hBigO, ?_⟩
  have hδ : 0 < c₀ / (√2 * ηx) := div_pos hc₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hηx)
  refine IsBigO.of_bound (c₀ / ηx) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
  have heq := (vanishingModulus_socpFaceSliceBox_eq hηx hηy hc₀ hε_pos hε_lt.le).2
  rw [heq, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  field_simp [hηx.ne', hc₀.ne']
  exact le_rfl

/-- **$\Theta(\varepsilon^{-1})$ persistence horizon on `socpFaceSliceBox c₀`**: for any fraction
$\beta \in (0, 1)$, the PDHG persistence step count $N_\varepsilon$ diverges at exact rate
$\Theta(\varepsilon^{-1})$ as $\varepsilon \downarrow 0$. -/
theorem persistenceSteps_socpFaceSliceBox_isTheta {ηx ηy c₀ β : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hη : ηx * ηy < 1) (hc₀ : 0 < c₀)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let m_U := (1 - √(ηx * ηy)) * (max ηx ηy)⁻¹
    let M_U := (1 + √(ηx * ηy)) * (min ηx ηy)⁻¹
    let ρ := vanishingModulus (pdhgMap socpCone3 ηx ηy) socpFaceCenterParam
      (fun _ ↦ socpFaceSliceBox c₀)
    Tendsto (persistenceSteps m_U M_U β ρ) (𝓝[>] (0 : ℝ)) atTop ∧
      (fun ε ↦ (persistenceSteps m_U M_U β ρ ε : ℝ)) =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε⁻¹) := by
  intro m_U M_U ρ
  obtain ⟨L_U, hAss⟩ := standingAssumptions_socpFace hηx hηy hη
  obtain ⟨hASR, -⟩ := vanishingModulus_socpFaceSliceBox_isTheta hηx hηy hη hc₀
  have htend := tendsto_persistenceSteps_atTop hAss isCenterFamily_socpFaceCenterParam
    hASR.isSlowRegionFamily hβ
  refine ⟨htend, ?_⟩
  set K_const : ℝ := (1 - β) * √(m_U / M_U) * c₀ / (√2 * ηx)
  have hK_pos : 0 < K_const := by
    have hm_pos : 0 < m_U := hAss.pos_m_U
    have hM_pos : 0 < M_U := hAss.pos_M_U
    have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    positivity
  have hδ : 0 < min (c₀ / (√2 * ηx)) (K_const / 2) :=
    lt_min (div_pos hc₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hηx)) (half_pos hK_pos)
  refine ⟨IsBigO.of_bound K_const ?_, IsBigO.of_bound (2 / K_const) ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
    have hε_le : ε ≤ c₀ / (√2 * ηx) := hε_lt.le.trans (min_le_left _ _)
    have hρ_eq : ρ ε = √2 * ηx * ε / c₀ :=
      (vanishingModulus_socpFaceSliceBox_eq hηx hηy hc₀ hε_pos hε_le).1
    have hval : (1 - β) * √(m_U / M_U) * (ρ ε)⁻¹ = K_const * ε⁻¹ := by
      rw [hρ_eq]; dsimp only [K_const]; field_simp [hηx.ne', hc₀.ne', hε_pos.ne']
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le),
      persistenceSteps_apply]
    exact (Nat.floor_le (by rw [hval]; positivity)).trans_eq hval
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
    have hε_le : ε ≤ c₀ / (√2 * ηx) := hε_lt.le.trans (min_le_left _ _)
    have hε_K : ε < K_const / 2 := hε_lt.trans_le (min_le_right _ _)
    have hρ_eq : ρ ε = √2 * ηx * ε / c₀ :=
      (vanishingModulus_socpFaceSliceBox_eq hηx hηy hc₀ hε_pos hε_le).1
    have hval : (1 - β) * √(m_U / M_U) * (ρ ε)⁻¹ = K_const * ε⁻¹ := by
      rw [hρ_eq]; dsimp only [K_const]; field_simp [hηx.ne', hc₀.ne', hε_pos.ne']
    have h1_lt : 1 < (K_const / 2) * ε⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div hε_pos]; exact hε_K
    have hfloor_gt : (K_const / 2) * ε⁻¹ < (persistenceSteps m_U M_U β ρ ε : ℝ) := by
      have hlt_add := Nat.lt_floor_add_one ((1 - β) * √(m_U / M_U) * (ρ ε)⁻¹)
      rw [persistenceSteps_apply, hval]; rw [hval] at hlt_add
      linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc ε⁻¹ = (2 / K_const) * ((K_const / 2) * ε⁻¹) := by field_simp [hK_pos.ne']
      _ ≤ (2 / K_const) * (persistenceSteps m_U M_U β ρ ε : ℝ) :=
          mul_le_mul_of_nonneg_left hfloor_gt.le (by positivity)

end Papers.arxiv_2609_09449
