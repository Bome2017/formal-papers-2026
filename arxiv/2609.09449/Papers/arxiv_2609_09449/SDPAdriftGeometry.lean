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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# SDP with Non-Closed Cone Image: Limit Drift, Boundary Curve, and Escaping Optimal Ray

First half of the $2 \times 2$ positive semidefinite operator-perturbation gallery example under
unit-step ADMM ($\sigma = \tau = 1$) from `arXiv:2609.09449v1`, proved under standard Lean axioms:

1. **Perturbed operator family $\mathcal{A}_\varepsilon$, Gram coercivity, Moore–Penrose
   pseudo-inverse, and standing assumptions**: constraint operator `sdpAdriftOp ε` mapping
   $X \mapsto (X_{0 1}, X_{1 1} - \varepsilon X_{0 0})$, adjoint, Gram action
   $\mathcal{A}_\varepsilon \mathcal{A}_\varepsilon^* = \mathrm{diag}(1/2, 1 + \varepsilon^2)
   \succeq (1/2)\,\mathrm{Id}$, explicit `moorePenrose (sdpAdriftOp ε)`, expansiveness at
   $\varepsilon = 0$, parameter distance $\|\theta_\varepsilon^{\mathrm{c}} -
   \bar{\theta}\|_{\mathcal{D}} = |\varepsilon|$, `StandingAssumptions` on compact intervals and
   a closed ball around $\bar{\theta}$ with row-coercivity constant $1 / 4$, `IsCenterFamily`,
   `IsPetalFamily`, and failure of `HasConstantResidualDiff` (state-dependent defect).
2. **Non-closed cone image, boundary curve $Y_t$, unattained drift $v_{\bar{\theta}} = -E_{22}$,
   and $(+, \mathrm{inf})$ tag**: exact image $\mathcal{A}_0(\mathbb{S}_+^2) = \{(u, v) : v > 0\}
   \cup \{(0, 0)\}$, non-closedness witnessed by $(1, 0)$, unattained distance
   $\mathrm{dist}(b, \mathcal{A}_0(\mathbb{S}_+^2)) = 1$, rank-one boundary curve $Y_t =
   \mathrm{symm2}(t, 1, 1/t)$ with collapsed boundary residual
   $\delta_\theta(Y_t) = -\mathcal{A}^\dagger(\mathcal{A} Y_t - b)$, strict lower bound
   $1 < \|\delta_{\bar{\theta}}(Z)\|_F$ for all $Z \in \mathbb{S}^2$, forward drift
   $v_{\bar{\theta}} = -E_{22} \notin \mathrm{ran}(\delta_{\bar{\theta}})$, empty fixed points,
   and `paramTag = (.pos, .inf)`.
3. **Center optimal ray, escaping tip $Y_{r_\varepsilon}$, and horizon radius $D_\varepsilon$**:
   tip parameter $r_\varepsilon = (1 + \sqrt{1 + 4\varepsilon}) / (2\varepsilon)$ with
   $r_\varepsilon - 1/\varepsilon \to 1$, exact KKT and fixed-point ray
   $\mathrm{Fix}(T_c) = \{X_p \mid p \ge r_\varepsilon\}$ with `paramTag = (.zero, .fin)`, tip
   identity $X_{r_\varepsilon} = Y_{r_\varepsilon}$, and minimum fixed-point norm
   $D_\varepsilon = r_\varepsilon + r_\varepsilon^{-1}$ with $\varepsilon D_\varepsilon \to 1$.

## Main declarations

- Operators & standing assumptions: `sdpAdriftRhs`, `sdpAdriftOp`,
  `hilbertSchmidtNorm_sdpAdriftOp_sub`, `adjoint_sdpAdriftOp`, `gram_sdpAdriftOp`,
  `isRowCoercive_sdpAdriftOp`, `moorePenrose_sdpAdriftOp`,
  `norm_sq_moorePenrose_sdpAdriftOp_zero`, `norm_moorePenrose_sdpAdriftOp_zero_snd`,
  `sdpAdriftLimitParam`, `sdpAdriftCenterParam`, `norm_sdpAdriftCenterParam_sub_limit`,
  `sdpAdriftCenterParam_op_ne`, `continuous_sdpAdriftCenterParam`, `sdpAdriftParamSet`,
  `standingAssumptions_sdpAdrift`, `standingAssumptions_sdpAdrift_closedBall`,
  `not_hasConstantResidualDiff_sdpAdrift`, `isPetalFamily_sdpAdrift`.
- Non-closed image, boundary curve & `(+, inf)` tag: `image_sdpAdriftOp_zero_psdCone`,
  `not_isClosed_image_sdpAdriftOp_zero_psdCone`, `lt_norm_sdpAdriftOp_zero_sub_rhs`,
  `infDist_sdpAdriftRhs_image`, `sdpAdriftBdryCurve`, `norm_sdpAdriftBdryCurve`,
  `sdpAdriftBdryCurve_mem_psdCone`, `residualMap_admmMap_sdpAdriftBdryCurve`,
  `residualMap_sdpAdriftLimitParam_bdryCurve`, `lt_norm_residualMap_sdpAdriftLimitParam`,
  `forwardDrift_sdpAdriftLimitParam`, `norm_forwardDrift_sdpAdriftLimitParam`,
  `forwardDrift_sdpAdriftLimitParam_not_mem_range`, `fixedPoints_sdpAdriftLimitParam`,
  `paramTag_sdpAdriftLimitParam`.
- Center ray, escaping tip & horizon: `sdpAdriftTip`, `inv_lt_sdpAdriftTip`, `sdpAdriftTip_pos`,
  `sdpAdriftTip_sq_eq`, `sdpAdriftTip_mul_sub_one`, `tendsto_sdpAdriftTip_sub_inv`,
  `tendsto_mul_sdpAdriftTip`, `sdpAdriftRayMat`, `sdpAdriftCenterRay`,
  `sdpAdriftRayMat_tip_eq_bdryCurve`, `kktSet_sdpAdriftCenterParam`,
  `fixedPoints_sdpAdriftCenterParam`, `isCenterFamily_sdpAdrift`, `paramTag_sdpAdriftCenterParam`,
  `horizonNormInf_sdpAdriftCenterParam`, `tendsto_mul_horizonNormInf_sdpAdriftCenterParam`.

## Source correspondence

Anchored to `sections/appendix.tex` and
`figs/exp7/adrift_unattained.tex`.

## Formalization Notes

None.
-/

public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

private lemma eventually_pos_nhdsGT_adriftGeom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε :=
  Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h

private lemma metricNorm_admmMetricOp_one_symm2
    (θ : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (X : Matrix.SymmFrobenius (Fin 2)) : metricNorm (admmMetricOp 1 θ) X = ‖X‖ := by
  have hid : admmMetricOp 1 θ = ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 2)) := by
    ext Z; simp [admmMetricOp_apply]
  rw [hid, metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg X)]

/-! ### 1. Operator Family $\mathcal{A}_\varepsilon$, Moore–Penrose, and Standing Assumptions -/

section OperatorAndRegularity

/-- Right-hand side vector $b = (1, -1) \in \mathbb{R}^2$. -/
noncomputable def sdpAdriftRhs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

/-- Definitional formula for `sdpAdriftRhs`. -/
theorem sdpAdriftRhs_def : sdpAdriftRhs = WithLp.toLp 2 ![1, -1] := by rfl

/-- Perturbed linear constraint operator
$\mathcal{A}_\varepsilon(X) = (X_{0 1}, X_{1 1} - \varepsilon X_{0 0})$ on $\mathbb{S}^2$. -/
noncomputable def sdpAdriftOp (ε : ℝ) :
    Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 ![X.toMatrix 0 1, X.toMatrix 1 1 - ε * X.toMatrix 0 0]
      map_add' := fun X Y ↦ by apply PiLp.ext; intro i; fin_cases i <;> simp [map_add]; ring
      map_smul' := fun r X ↦ by apply PiLp.ext; intro i; fin_cases i <;> simp [map_smul]; ring }

/-- Pointwise evaluation formula for `sdpAdriftOp`. -/
@[simp, grind =] theorem sdpAdriftOp_apply (ε : ℝ) (X : Matrix.SymmFrobenius (Fin 2)) :
    sdpAdriftOp ε X = WithLp.toLp 2 ![X.toMatrix 0 1, X.toMatrix 1 1 - ε * X.toMatrix 0 0] := by
  rfl

private lemma sdpAdriftOp_sub_apply (ε ε' : ℝ) (X : Matrix.SymmFrobenius (Fin 2)) :
    (sdpAdriftOp ε - sdpAdriftOp ε') X = WithLp.toLp 2 ![0, -((ε - ε') * X.toMatrix 0 0)] := by
  apply PiLp.ext; intro i; fin_cases i <;> simp; ring

/-- Exact Hilbert–Schmidt distance $\|\mathcal{A}_\varepsilon -
\mathcal{A}_{\varepsilon'}\|_{\mathrm{HS}} = |\varepsilon - \varepsilon'|$. -/
theorem hilbertSchmidtNorm_sdpAdriftOp_sub (ε ε' : ℝ) :
    (sdpAdriftOp ε - sdpAdriftOp ε').hilbertSchmidtNorm = |ε - ε'| := by
  have hsq : (sdpAdriftOp ε - sdpAdriftOp ε').hilbertSchmidtNorm ^ 2 = (ε - ε') ^ 2 := by
    rw [hilbertSchmidtNorm_sq_symm2]
    have h0 : ‖(sdpAdriftOp ε - sdpAdriftOp ε') (symm2 1 0 0)‖ ^ 2 = (ε - ε') ^ 2 := by
      rw [sdpAdriftOp_sub_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖(sdpAdriftOp ε - sdpAdriftOp ε') (symm2 0 (1 / √2) 0)‖ ^ 2 = 0 := by
      rw [sdpAdriftOp_sub_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    have h2 : ‖(sdpAdriftOp ε - sdpAdriftOp ε') (symm2 0 0 1)‖ ^ 2 = 0 := by
      rw [sdpAdriftOp_sub_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    rw [h0, h1, h2]; ring
  rw [← Real.sqrt_sq (sdpAdriftOp ε - sdpAdriftOp ε').hilbertSchmidtNorm_nonneg, hsq,
    Real.sqrt_sq_eq_abs]

/-- Exact adjoint formula $\mathcal{A}_\varepsilon^*(y) =
\begin{bmatrix} -\varepsilon y_1 & y_0 / 2 \\ y_0 / 2 & y_1 \end{bmatrix}$. -/
@[simp] theorem adjoint_sdpAdriftOp (ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sdpAdriftOp ε).adjoint y = symm2 (-ε * y.ofLp 1) (y.ofLp 0 / 2) (y.ofLp 1) := by
  refine ext_inner_left ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm y, PiLp.inner_apply,
    Fin.sum_univ_two]
  rw [real_inner_comm _ X, inner_symm2_left]
  simp only [sdpAdriftOp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    RCLike.conj_to_real]
  ring

/-- Exact Gram action $\mathcal{A}_\varepsilon \mathcal{A}_\varepsilon^* y =
(\tfrac{1}{2} y_0, (1 + \varepsilon^2) y_1)$. -/
theorem gram_sdpAdriftOp (ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sdpAdriftOp ε ((sdpAdriftOp ε).adjoint y) =
      WithLp.toLp 2 ![(1 / 2) * y.ofLp 0, (1 + ε ^ 2) * y.ofLp 1] := by
  apply PiLp.ext; intro i; fin_cases i <;> simp <;> ring

/-- Uniform Gram row coercivity $\mathcal{A}_\varepsilon \mathcal{A}_\varepsilon^* \succeq
\tfrac{1}{2}\,\mathrm{Id}$ for every $\varepsilon \in \mathbb{R}$. -/
theorem isRowCoercive_sdpAdriftOp (ε : ℝ) : IsRowCoercive (1 / 2) (sdpAdriftOp ε) := by
  refine ⟨by norm_num, fun y ↦ ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [gram_sdpAdriftOp, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (ε * y.ofLp 1)]

private lemma gramInv_sdpAdriftOp (ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gramInv (sdpAdriftOp ε) y = WithLp.toLp 2 ![2 * y.ofLp 0, y.ofLp 1 / (1 + ε ^ 2)] := by
  have h := DFunLike.congr_fun (comp_adjoint_comp_gramInv (isRowCoercive_sdpAdriftOp ε)) y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, gram_sdpAdriftOp] at h
  have h0 : 1 / 2 * (gramInv (sdpAdriftOp ε) y).ofLp 0 = y.ofLp 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  have h1 : (1 + ε ^ 2) * (gramInv (sdpAdriftOp ε) y).ofLp 1 = y.ofLp 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
  apply PiLp.ext; intro i; fin_cases i
  · change (gramInv (sdpAdriftOp ε) y).ofLp 0 = 2 * y.ofLp 0; linarith
  · change (gramInv (sdpAdriftOp ε) y).ofLp 1 = y.ofLp 1 / (1 + ε ^ 2)
    exact (eq_div_iff (by positivity : 0 < 1 + ε ^ 2).ne').mpr (by linarith)

/-- Exact Moore–Penrose pseudo-inverse
$\mathcal{A}_\varepsilon^\dagger(y) =
\begin{bmatrix} -\varepsilon y_1 / (1 + \varepsilon^2) & y_0 \\ y_0 & y_1 / (1 + \varepsilon^2)
\end{bmatrix}$. -/
theorem moorePenrose_sdpAdriftOp (ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    moorePenrose (sdpAdriftOp ε) y =
      symm2 (-ε * y.ofLp 1 / (1 + ε ^ 2)) (y.ofLp 0) (y.ofLp 1 / (1 + ε ^ 2)) := by
  rw [moorePenrose_apply, gramInv_sdpAdriftOp, adjoint_sdpAdriftOp]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- At $\varepsilon = 0$, $\bar{\mathcal{A}}^\dagger$ is expansive:
$\|\bar{\mathcal{A}}^\dagger(y)\|_F^2 = 2 y_0^2 + y_1^2 \ge \|y\|_2^2$. -/
theorem norm_sq_moorePenrose_sdpAdriftOp_zero (y : EuclideanSpace ℝ (Fin 2)) :
    ‖moorePenrose (sdpAdriftOp 0) y‖ ^ 2 = 2 * (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 ∧
      ‖y‖ ^ 2 ≤ ‖moorePenrose (sdpAdriftOp 0) y‖ ^ 2 := by
  have hsq : ‖moorePenrose (sdpAdriftOp 0) y‖ ^ 2 = 2 * (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 := by
    rw [moorePenrose_sdpAdriftOp, norm_symm2_sq]; ring
  refine ⟨hsq, ?_⟩
  rw [hsq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (y.ofLp 0)]

/-- Norm of $\mathcal{A}_\varepsilon^\dagger(0, w)$:
$\|\mathcal{A}_\varepsilon^\dagger(0, w)\|_F = |w| / \sqrt{1 + \varepsilon^2}$. -/
theorem norm_moorePenrose_sdpAdriftOp_zero_snd (ε w : ℝ) :
    ‖moorePenrose (sdpAdriftOp ε) (WithLp.toLp 2 ![0, w])‖ = |w| / √(1 + ε ^ 2) := by
  have hden : 0 < 1 + ε ^ 2 := by positivity
  have hsq : ‖moorePenrose (sdpAdriftOp ε) (WithLp.toLp 2 ![0, w])‖ ^ 2 =
      (|w| / √(1 + ε ^ 2)) ^ 2 := by
    rw [moorePenrose_sdpAdriftOp, norm_symm2_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, Real.sq_sqrt hden.le, sq_abs]
    field_simp [hden.ne']; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Limit and frozen petal parameter $\bar{\theta} = (\mathcal{A}_0, b, 0)$. -/
noncomputable def sdpAdriftLimitParam :
    ConicLPParam (Matrix.SymmFrobenius (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  ⟨sdpAdriftOp 0, sdpAdriftRhs, 0⟩

/-- Definitional formula for `sdpAdriftLimitParam`. -/
theorem sdpAdriftLimitParam_def : sdpAdriftLimitParam = ⟨sdpAdriftOp 0, sdpAdriftRhs, 0⟩ := by rfl

/-- Moving center parameter $\theta_\varepsilon^{\mathrm{c}} = (\mathcal{A}_\varepsilon, b, 0)$. -/
noncomputable def sdpAdriftCenterParam (ε : ℝ) :
    ConicLPParam (Matrix.SymmFrobenius (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  ⟨sdpAdriftOp ε, sdpAdriftRhs, 0⟩

/-- Definitional formula for `sdpAdriftCenterParam`. -/
theorem sdpAdriftCenterParam_def (ε : ℝ) :
    sdpAdriftCenterParam ε = ⟨sdpAdriftOp ε, sdpAdriftRhs, 0⟩ := by rfl

/-- Exact parameter perturbation norm
$\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} = |\varepsilon|$. -/
theorem norm_sdpAdriftCenterParam_sub_limit (ε : ℝ) :
    ‖sdpAdriftCenterParam ε - sdpAdriftLimitParam‖ = |ε| := by
  rw [ConicLPParam.norm_eq_sqrt]
  simp only [ConicLPParam.sub_op, ConicLPParam.sub_rhs, ConicLPParam.sub_cost,
    sdpAdriftCenterParam_def, sdpAdriftLimitParam_def, sub_self, norm_zero, zero_pow two_ne_zero,
    add_zero, hilbertSchmidtNorm_sdpAdriftOp_sub, sub_zero, Real.sqrt_sq (abs_nonneg ε)]

/-- Non-equality $\theta_\varepsilon^{\mathrm{c}}.\mathrm{op} \ne \bar{\theta}.\mathrm{op}$ and
$\theta_\varepsilon^{\mathrm{c}} \ne \bar{\theta}$ for $\varepsilon \ne 0$. -/
theorem sdpAdriftCenterParam_op_ne {ε : ℝ} (hε : ε ≠ 0) :
    (sdpAdriftCenterParam ε).op ≠ sdpAdriftLimitParam.op ∧
      sdpAdriftCenterParam ε ≠ sdpAdriftLimitParam := by
  have hop : (sdpAdriftCenterParam ε).op ≠ sdpAdriftLimitParam.op := fun h ↦ by
    have h0 := congrArg (fun A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (A (symm2 1 0 0)).ofLp 1) h
    simp only [sdpAdriftCenterParam_def, sdpAdriftLimitParam_def, sdpAdriftOp_apply,
      toMatrix_symm2_11, toMatrix_symm2_00, mul_one, zero_sub] at h0
    have h0' : -ε = 0 := by simpa using h0
    exact hε (neg_eq_zero.mp h0')
  exact ⟨hop, fun h ↦ hop (congrArg ConicLPParam.op h)⟩

private lemma continuous_sdpAdriftOp : Continuous sdpAdriftOp := by
  refine continuous_iff_continuousAt.mpr fun ε₀ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦
    ⟨δ, hδ, fun {ε} hε ↦ ?_⟩
  rw [dist_eq_norm] at hε ⊢
  have hle : ‖sdpAdriftOp ε - sdpAdriftOp ε₀‖ ≤ |ε - ε₀| := by
    refine (sdpAdriftOp ε - sdpAdriftOp ε₀).opNorm_le_bound (abs_nonneg _) fun X ↦ ?_
    rw [sdpAdriftOp_sub_apply, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    apply Real.sqrt_le_sqrt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, zero_pow two_ne_zero,
      zero_add, Real.norm_eq_abs, sq_abs, neg_sq, mul_pow]
    have hX : (X.toMatrix 0 0) ^ 2 ≤ ‖X‖ ^ 2 := by
      conv_rhs => rw [eq_symm2 X, norm_symm2_sq]
      nlinarith [sq_nonneg (X.toMatrix 0 1), sq_nonneg (X.toMatrix 1 1)]
    exact mul_le_mul_of_nonneg_left hX (sq_nonneg _)
  exact hle.trans_lt (by simpa [Real.norm_eq_abs] using hε)

/-- Continuity of `ε ↦ sdpAdriftCenterParam ε`. -/
theorem continuous_sdpAdriftCenterParam : Continuous sdpAdriftCenterParam :=
  continuous_iff_continuousAt.mpr fun _ ↦ ConicLPParam.tendsto_iff.mpr
    ⟨continuous_sdpAdriftOp.continuousAt, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Compact parameter segment $U = \theta^{\mathrm{c}}([0, 1])$. -/
noncomputable def sdpAdriftParamSet :
    Set (ConicLPParam (Matrix.SymmFrobenius (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
  sdpAdriftCenterParam '' Set.Icc 0 1

/-- Definitional formula for `sdpAdriftParamSet`. -/
theorem sdpAdriftParamSet_def : sdpAdriftParamSet = sdpAdriftCenterParam '' Set.Icc 0 1 := by
  rfl

/-- Compactness of `sdpAdriftParamSet`. -/
theorem isCompact_sdpAdriftParamSet : IsCompact sdpAdriftParamSet :=
  isCompact_Icc.image continuous_sdpAdriftCenterParam

/-- `StandingAssumptions` for unit-step ADMM ($\sigma = \tau = 1$) on `sdpAdriftParamSet`. -/
theorem standingAssumptions_sdpAdrift :
    ∃ L_U : ℝ → ℝ,
      StandingAssumptions (ProperCone.psdCone (Fin 2)) sdpAdriftParamSet
        (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (admmMetricOp 1)
        (fun _ ↦ 1 / 2) 1 1 L_U := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm (κ := 1 / 2) (ProperCone.psdCone (Fin 2))
    isCompact_sdpAdriftParamSet zero_lt_one ⟨zero_lt_one, one_lt_two⟩ fun _ ⟨ε, _, h⟩ ↦
      h ▸ isRowCoercive_sdpAdriftOp ε
  exact ⟨L_U, by simpa using hAss⟩

/-- Explicit closed ball around $\bar{\theta}$ on which uniform row coercivity
$\mathcal{A}\mathcal{A}^* \succeq \tfrac{1}{4}\mathrm{Id}$ and `StandingAssumptions` hold
throughout $U = \overline{B}(\bar{\theta}, r_0)$. -/
theorem standingAssumptions_sdpAdrift_closedBall :
    ∃ (r₀ : ℝ) (L_U : ℝ → ℝ), 0 < r₀ ∧
      (∀ θ ∈ Metric.closedBall sdpAdriftLimitParam r₀, IsRowCoercive (1 / 4) θ.op) ∧
      StandingAssumptions (ProperCone.psdCone (Fin 2)) (Metric.closedBall sdpAdriftLimitParam r₀)
        (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (admmMetricOp 1) (fun _ ↦ 1 / 2) 1 1 L_U := by
  let M : ℝ := ‖sdpAdriftLimitParam.op‖; let r₀ : ℝ := 1 / (8 * (M + 1))
  have hr₀_pos : 0 < r₀ := by positivity
  have hcoerc : ∀ θ ∈ Metric.closedBall sdpAdriftLimitParam r₀, IsRowCoercive (1 / 4) θ.op := by
    intro θ hθ; refine ⟨by norm_num, fun y ↦ ?_⟩
    have hnorm_diff : ‖θ.op - sdpAdriftLimitParam.op‖ ≤ r₀ :=
      (ConicLPParam.op_norm_le_norm (θ - sdpAdriftLimitParam)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ)
    have hr1 : r₀ ≤ 1 := div_le_one_of_le₀
      (by linarith [norm_nonneg sdpAdriftLimitParam.op]) (by positivity)
    have hθ_le : ‖θ.op‖ ≤ M + 1 := by
      have htri : ‖θ.op‖ ≤ ‖θ.op - sdpAdriftLimitParam.op‖ + ‖sdpAdriftLimitParam.op‖ := by
        simpa [sub_add_cancel] using norm_add_le (θ.op - sdpAdriftLimitParam.op)
          sdpAdriftLimitParam.op
      linarith
    have hadj_diff : ‖(sdpAdriftLimitParam.op - θ.op).adjoint‖ ≤ r₀ := by
      rw [ContinuousLinearMap.adjoint.norm_map, norm_sub_rev]
      exact hnorm_diff
    have hsub_y : ‖sdpAdriftLimitParam.op.adjoint y‖ - ‖θ.op.adjoint y‖ ≤ r₀ * ‖y‖ := by
      refine (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
      rw [show sdpAdriftLimitParam.op.adjoint y - θ.op.adjoint y =
        (sdpAdriftLimitParam.op - θ.op).adjoint y by rw [map_sub]; rfl]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hadj_diff (norm_nonneg y))
    have hsum_y : ‖sdpAdriftLimitParam.op.adjoint y‖ + ‖θ.op.adjoint y‖ ≤ 2 * (M + 1) * ‖y‖ := by
      have h1 : ‖sdpAdriftLimitParam.op.adjoint y‖ ≤ M * ‖y‖ := by
        simpa [M, ContinuousLinearMap.adjoint.norm_map] using
          sdpAdriftLimitParam.op.adjoint.le_opNorm y
      have h2 : ‖θ.op.adjoint y‖ ≤ (M + 1) * ‖y‖ := by
        have hadj_θ : ‖θ.op.adjoint‖ ≤ M + 1 := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact hθ_le
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hadj_θ (norm_nonneg y))
      linarith [norm_nonneg y]
    have hsq_sub : ‖sdpAdriftLimitParam.op.adjoint y‖ ^ 2 - ‖θ.op.adjoint y‖ ^ 2 ≤
        (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
      calc ‖sdpAdriftLimitParam.op.adjoint y‖ ^ 2 - ‖θ.op.adjoint y‖ ^ 2
          = (‖sdpAdriftLimitParam.op.adjoint y‖ + ‖θ.op.adjoint y‖) *
              (‖sdpAdriftLimitParam.op.adjoint y‖ - ‖θ.op.adjoint y‖) := by ring
        _ ≤ (2 * (M + 1) * ‖y‖) * (r₀ * ‖y‖) := by
            have h1 := mul_le_mul_of_nonneg_left hsub_y (by positivity :
              0 ≤ ‖sdpAdriftLimitParam.op.adjoint y‖ + ‖θ.op.adjoint y‖)
            exact h1.trans (mul_le_mul_of_nonneg_right hsum_y (by positivity))
        _ = (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
            dsimp only [r₀]; field_simp [(by positivity : 0 < M + 1).ne']; ring
    have h0 := (isRowCoercive_sdpAdriftOp 0).le_norm_adjoint_sq y
    change (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ ‖sdpAdriftLimitParam.op.adjoint y‖ ^ 2 at h0
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm (κ := 1 / 4) (ProperCone.psdCone (Fin 2))
    (isCompact_closedBall sdpAdriftLimitParam r₀) zero_lt_one ⟨zero_lt_one, one_lt_two⟩ hcoerc
  exact ⟨r₀, L_U, hr₀_pos, hcoerc, by simpa using hAss⟩

private lemma residualMap_admmMap_of_mem_psdCone {κ : ℝ}
    (θ : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hθ : IsRowCoercive κ θ.op) (hc : θ.cost = 0)
    {X : Matrix.SymmFrobenius (Fin 2)} (hX : X ∈ ProperCone.psdCone (Fin 2)) :
    residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) θ X =
      -moorePenrose θ.op (θ.op X - θ.rhs) := by
  have hm := psdCone_proj_sub_of_orth hX (ProperCone.psdCone (Fin 2)).zero_mem
    (by rw [inner_zero_right])
  rw [sub_zero] at hm
  rw [residualMap_admmMap, hm.1, hm.2, hc, smul_zero, add_zero, neg_zero, map_zero,
    smul_zero, sub_zero, map_sub, rangeAdjProj_moorePenrose hθ, map_sub]; rfl

/-- Failure of partial superposition (`¬ HasConstantResidualDiff`): because
$\theta_\varepsilon^{\mathrm{c}}$ moves $\mathcal{A}_\varepsilon$, the residual difference
$\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) - \delta_{\bar{\theta}}(z)$ is state-dependent on
`sdpAdriftParamSet`. -/
theorem not_hasConstantResidualDiff_sdpAdrift :
    ¬ HasConstantResidualDiff sdpAdriftParamSet (admmMap (ProperCone.psdCone (Fin 2)) 1 1) := by
  rintro ⟨B, hB⟩
  have h1_mem : sdpAdriftCenterParam 1 ∈ sdpAdriftParamSet := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h0_mem : sdpAdriftLimitParam ∈ sdpAdriftParamSet := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have heq := (hB (sdpAdriftCenterParam 1) h1_mem sdpAdriftLimitParam h0_mem 0).trans
    (hB (sdpAdriftCenterParam 1) h1_mem sdpAdriftLimitParam h0_mem (symm2 1 0 0)).symm
  have hmem1 : symm2 1 0 0 ∈ ProperCone.psdCone (Fin 2) := by rw [symm2_mem_psdCone_iff]; norm_num
  have hc0 : (residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpAdriftCenterParam 1) 0 -
      residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam 0).toMatrix 0 0 =
      (1 / 2 : ℝ) := by
    rw [residualMap_admmMap_of_mem_psdCone (sdpAdriftCenterParam 1) (isRowCoercive_sdpAdriftOp 1)
        rfl (ProperCone.psdCone (Fin 2)).zero_mem,
      residualMap_admmMap_of_mem_psdCone sdpAdriftLimitParam (isRowCoercive_sdpAdriftOp 0) rfl
        (ProperCone.psdCone (Fin 2)).zero_mem]
    simp only [sdpAdriftCenterParam_def, sdpAdriftLimitParam_def, map_zero, zero_sub,
      moorePenrose_sdpAdriftOp, neg_symm2, sub_symm2, toMatrix_symm2_00, sdpAdriftRhs_def,
      WithLp.ofLp_neg, Pi.neg_apply, Matrix.cons_val_one]
    norm_num
  have hc1 : (residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpAdriftCenterParam 1)
        (symm2 1 0 0) -
      residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam
        (symm2 1 0 0)).toMatrix 0 0 = 0 := by
    rw [residualMap_admmMap_of_mem_psdCone (sdpAdriftCenterParam 1) (isRowCoercive_sdpAdriftOp 1)
        rfl hmem1,
      residualMap_admmMap_of_mem_psdCone sdpAdriftLimitParam (isRowCoercive_sdpAdriftOp 0) rfl
        hmem1]
    simp only [sdpAdriftCenterParam_def, sdpAdriftLimitParam_def, sdpAdriftOp_apply,
      toMatrix_symm2_00, toMatrix_symm2_01, toMatrix_symm2_11, moorePenrose_sdpAdriftOp, neg_symm2,
      sub_symm2, sdpAdriftRhs_def, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_one]
    norm_num
  have hcontr := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) heq
  rw [hc0, hc1] at hcontr
  norm_num at hcontr

/-- `sdpAdriftCenterParam` is a valid petal family in `sdpAdriftParamSet`. -/
theorem isPetalFamily_sdpAdrift :
    IsPetalFamily sdpAdriftParamSet sdpAdriftLimitParam sdpAdriftCenterParam where
  mem_limit := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  eventually_mem := Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
    ⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩
  tendsto_limit := tendsto_nhdsWithin_of_tendsto_nhds (continuous_sdpAdriftCenterParam.tendsto 0)

end OperatorAndRegularity

/-! ### 2. Non-Closed Cone Image, Boundary Curve $Y_t$, Drift $v_{\bar{\theta}} = -E_{22}$, and
$(+, \mathrm{inf})$ Tag -/

section NonClosedImageAndDrift

/-- Exact image of $\mathbb{S}_+^2$ under $\mathcal{A}_0$:
$\mathcal{A}_0(\mathbb{S}_+^2) = \{(u, v) \in \mathbb{R}^2 \mid v > 0 \text{ or } (u, v) =
(0, 0)\}$. -/
theorem image_sdpAdriftOp_zero_psdCone :
    (sdpAdriftOp 0) '' (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) =
      {y : EuclideanSpace ℝ (Fin 2) | 0 < y.ofLp 1 ∨ y = 0} := by
  ext y; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, rfl⟩
    have hpsd : 0 ≤ X.toMatrix 0 0 ∧ 0 ≤ X.toMatrix 1 1 ∧
        (X.toMatrix 0 1) ^ 2 ≤ X.toMatrix 0 0 * X.toMatrix 1 1 := by
      have h := hX; rw [eq_symm2 X] at h; exact symm2_mem_psdCone_iff.mp h
    rcases eq_or_lt_of_le hpsd.2.1 with h11 | h11_pos
    · right
      have h01 : X.toMatrix 0 1 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hpsd.2.2]) (sq_nonneg _))
      apply PiLp.ext; intro i; fin_cases i <;> simp [h01, h11.symm]
    · left; simpa using h11_pos
  · rintro (hy | rfl)
    · refine ⟨symm2 ((y.ofLp 0) ^ 2 / y.ofLp 1) (y.ofLp 0) (y.ofLp 1), ?_, ?_⟩
      · rw [symm2_mem_psdCone_iff]
        refine ⟨div_nonneg (sq_nonneg _) hy.le, hy.le, ?_⟩; field_simp [hy.ne']; exact le_rfl
      · apply PiLp.ext; intro i; fin_cases i <;> simp
    · exact ⟨0, (ProperCone.psdCone (Fin 2)).zero_mem, map_zero _⟩

/-- Non-closedness witness: $(1, 0) \in \overline{\mathcal{A}_0(\mathbb{S}_+^2)} \setminus
\mathcal{A}_0(\mathbb{S}_+^2)$, so $\mathcal{A}_0(\mathbb{S}_+^2)$ is not closed. -/
theorem not_isClosed_image_sdpAdriftOp_zero_psdCone :
    WithLp.toLp 2 ![1, 0] ∈
      closure ((sdpAdriftOp 0) ''
          (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2)))) \
        ((sdpAdriftOp 0) ''
          (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2)))) ∧
      ¬ IsClosed ((sdpAdriftOp 0) ''
        (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2)))) := by
  have hmem_cl : WithLp.toLp 2 ![1, 0] ∈
      closure ((sdpAdriftOp 0) ''
        (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2)))) := by
    rw [image_sdpAdriftOp_zero_psdCone, Metric.mem_closure_iff]; intro r hr
    have hm_pos : 0 < min (r / 2) 1 := lt_min (half_pos hr) zero_lt_one
    refine ⟨WithLp.toLp 2 ![1, min (r / 2) 1], Or.inl (by simpa using hm_pos), ?_⟩
    rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    conv_rhs => rw [← Real.sqrt_sq hr.le]
    apply Real.sqrt_lt_sqrt (by positivity)
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, norm_zero, zero_pow two_ne_zero, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs,
      zero_add]
    have hm_le : min (r / 2) 1 ≤ r / 2 := min_le_left _ _; nlinarith
  have hnot : WithLp.toLp 2 ![1, 0] ∉ (sdpAdriftOp 0) ''
      (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) := by
    rw [image_sdpAdriftOp_zero_psdCone]
    rintro (hpos | h0)
    · have h1 : (WithLp.toLp 2 ![1, (0 : ℝ)]).ofLp 1 = 0 := by simp
      linarith
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; norm_num at hc
  exact ⟨⟨hmem_cl, hnot⟩, fun hcl ↦ hnot (hcl.closure_eq ▸ hmem_cl)⟩

/-- Strict lower bound $1 < \|\mathcal{A}_0(X) - b\|_2$ for every $X \in \mathbb{S}_+^2$. -/
theorem lt_norm_sdpAdriftOp_zero_sub_rhs {X : Matrix.SymmFrobenius (Fin 2)}
    (hX : X ∈ ProperCone.psdCone (Fin 2)) : 1 < ‖sdpAdriftOp 0 X - sdpAdriftRhs‖ := by
  have him : sdpAdriftOp 0 X ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < y.ofLp 1 ∨ y = 0} := by
    rw [← image_sdpAdriftOp_zero_psdCone]; exact ⟨X, hX, rfl⟩
  rw [← Real.sqrt_one, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  apply Real.sqrt_lt_sqrt zero_le_one
  simp only [WithLp.ofLp_sub, Pi.sub_apply, sdpAdriftOp_apply, sdpAdriftRhs_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero, sub_neg_eq_add,
    Real.norm_eq_abs, sq_abs]
  rcases him with hpos | h0
  · have h11 : 0 < X.toMatrix 1 1 := by simpa [sdpAdriftOp_apply] using hpos
    nlinarith [sq_nonneg (X.toMatrix 0 1 - 1), sq_nonneg (X.toMatrix 1 1)]
  · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp only [sdpAdriftOp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero,
      PiLp.zero_apply] at hc0 hc1
    rw [hc0, hc1]; norm_num

/-- Exact unattained infimal distance $\mathrm{dist}(b, \mathcal{A}_0(\mathbb{S}_+^2)) = 1$. -/
theorem infDist_sdpAdriftRhs_image :
    Metric.infDist sdpAdriftRhs
      ((sdpAdriftOp 0) '' (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2)))) =
      1 := by
  have hne : ((sdpAdriftOp 0) ''
      (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2)))).Nonempty :=
    ⟨0, 0, (ProperCone.psdCone (Fin 2)).zero_mem, map_zero _⟩
  refine le_antisymm ?_ ((Metric.le_infDist hne).mpr fun _ ⟨X, hX, h⟩ ↦
    h ▸ (by rw [dist_comm, dist_eq_norm]; exact (lt_norm_sdpAdriftOp_zero_sub_rhs hX).le))
  by_contra hgt; push Not at hgt
  let δ : ℝ := (Metric.infDist sdpAdriftRhs
    ((sdpAdriftOp 0) '' (ProperCone.psdCone (Fin 2) : Set _)) - 1) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hgt)
  have hmem : WithLp.toLp 2 ![1, min δ 1] ∈
      (sdpAdriftOp 0) '' (ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) := by
    rw [image_sdpAdriftOp_zero_psdCone]; exact Or.inl (by simpa using lt_min hδ zero_lt_one)
  have hdist : dist sdpAdriftRhs (WithLp.toLp 2 ![1, min δ 1]) ≤ 1 + δ := by
    rw [dist_eq_norm, ← Real.sqrt_sq (by positivity : 0 ≤ 1 + δ), PiLp.norm_eq_of_L2,
      Fin.sum_univ_two]
    apply Real.sqrt_le_sqrt
    simp only [WithLp.ofLp_sub, Pi.sub_apply, sdpAdriftRhs_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      Real.norm_eq_abs, sq_abs]
    have hm_nn : 0 ≤ min δ 1 := (lt_min hδ zero_lt_one).le
    have hm_le : min δ 1 ≤ δ := min_le_left _ _
    nlinarith
  have hle := (Metric.infDist_le_dist_of_mem (x := sdpAdriftRhs) hmem).trans hdist
  dsimp only [δ] at hle
  linarith

/-- Rank-one boundary curve $Y_t = \begin{bmatrix} t & 1 \\ 1 & 1/t \end{bmatrix} \in \mathbb{S}^2$.
-/
noncomputable def sdpAdriftBdryCurve (t : ℝ) : Matrix.SymmFrobenius (Fin 2) := symm2 t 1 (1 / t)

/-- Definitional formula for `sdpAdriftBdryCurve`. -/
theorem sdpAdriftBdryCurve_def (t : ℝ) : sdpAdriftBdryCurve t = symm2 t 1 (1 / t) := by rfl

private lemma norm_sq_sdpAdriftBdryCurve (t : ℝ) :
    ‖sdpAdriftBdryCurve t‖ ^ 2 = t ^ 2 + 2 + (1 / t) ^ 2 := by
  rw [sdpAdriftBdryCurve_def, norm_symm2_sq]; ring

/-- Exact Frobenius norm $\|Y_t\|_F = t + t^{-1}$ for $t > 0$. -/
theorem norm_sdpAdriftBdryCurve {t : ℝ} (ht : 0 < t) : ‖sdpAdriftBdryCurve t‖ = t + t⁻¹ := by
  have hsq : ‖sdpAdriftBdryCurve t‖ ^ 2 = (t + t⁻¹) ^ 2 := by
    rw [norm_sq_sdpAdriftBdryCurve, one_div]; field_simp [ht.ne']; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For every $t > 0$, $Y_t \in \mathbb{S}_+^2$ with $\det(Y_t) = 0$. -/
theorem sdpAdriftBdryCurve_mem_psdCone {t : ℝ} (ht : 0 < t) :
    sdpAdriftBdryCurve t ∈ ProperCone.psdCone (Fin 2) := by
  rw [sdpAdriftBdryCurve_def, symm2_mem_psdCone_iff]
  exact ⟨ht.le, (one_div_pos.mpr ht).le, by rw [one_pow, mul_one_div_cancel ht.ne']⟩

/-- Boundary collapse equation: whenever $\theta.\mathrm{cost} = 0$,
$\mathcal{A} = \theta.\mathrm{op}$ is $\kappa$-row-coercive, and $t > 0$,
$\delta_\theta(Y_t) = -\mathcal{A}^\dagger(\mathcal{A} Y_t - b)$ under unit-step ADMM. -/
theorem residualMap_admmMap_sdpAdriftBdryCurve {κ : ℝ}
    (θ : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hθ : IsRowCoercive κ θ.op) (hc : θ.cost = 0) {t : ℝ} (ht : 0 < t) :
    residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) θ (sdpAdriftBdryCurve t) =
      -moorePenrose θ.op (θ.op (sdpAdriftBdryCurve t) - θ.rhs) :=
  residualMap_admmMap_of_mem_psdCone θ hθ hc (sdpAdriftBdryCurve_mem_psdCone ht)

/-- Exact evaluation on the boundary curve at $\bar{\theta}$: for $t > 0$,
$\delta_{\bar{\theta}}(Y_t) = -(1 + 1 / t) E_{22}$. -/
theorem residualMap_sdpAdriftLimitParam_bdryCurve {t : ℝ} (ht : 0 < t) :
    residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam
        (sdpAdriftBdryCurve t) = -(1 + 1 / t) • sdpE22 := by
  rw [residualMap_admmMap_sdpAdriftBdryCurve sdpAdriftLimitParam (isRowCoercive_sdpAdriftOp 0)
    rfl ht]
  have hdiff : sdpAdriftOp 0 (sdpAdriftBdryCurve t) - sdpAdriftRhs =
      WithLp.toLp 2 ![0, 1 + 1 / t] := by
    apply PiLp.ext; intro i
    fin_cases i <;> simp [sdpAdriftRhs_def, sdpAdriftBdryCurve_def]; ring
  change -moorePenrose (sdpAdriftOp 0) (sdpAdriftOp 0 (sdpAdriftBdryCurve t) - sdpAdriftRhs) = _
  rw [hdiff, moorePenrose_sdpAdriftOp, sdpE22_def, neg_smul, smul_symm2, neg_symm2, neg_symm2,
    symm2_inj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, by ring, by ring⟩

/-- Strict residual norm lower bound: for every $Z \in \mathbb{S}^2$,
$1 < \|\mathcal{A}_0(\Pi_{\mathbb{S}_+^2}(Z)) - b\|_2 \le
\|\mathcal{A}_0^\dagger(\mathcal{A}_0(\Pi_{\mathbb{S}_+^2}(Z)) - b)\|_F \le
\|\delta_{\bar{\theta}}(Z)\|_F$. -/
theorem lt_norm_residualMap_sdpAdriftLimitParam (Z : Matrix.SymmFrobenius (Fin 2)) :
    let X := (ProperCone.psdCone (Fin 2)).proj Z
    1 < ‖sdpAdriftOp 0 X - sdpAdriftRhs‖ ∧
      ‖sdpAdriftOp 0 X - sdpAdriftRhs‖ ≤
        ‖moorePenrose (sdpAdriftOp 0) (sdpAdriftOp 0 X - sdpAdriftRhs)‖ ∧
      ‖moorePenrose (sdpAdriftOp 0) (sdpAdriftOp 0 X - sdpAdriftRhs)‖ ≤
        ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam Z‖ := by
  intro X
  have h1 : 1 < ‖sdpAdriftOp 0 X - sdpAdriftRhs‖ :=
    lt_norm_sdpAdriftOp_zero_sub_rhs ((ProperCone.psdCone (Fin 2)).proj_mem Z)
  have h2 : ‖sdpAdriftOp 0 X - sdpAdriftRhs‖ ≤
      ‖moorePenrose (sdpAdriftOp 0) (sdpAdriftOp 0 X - sdpAdriftRhs)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_moorePenrose_sdpAdriftOp_zero _).2
  set a := rangeAdjProj (sdpAdriftOp 0) (X - moorePenrose (sdpAdriftOp 0) sdpAdriftRhs)
  set b := kerOpProj (sdpAdriftOp 0)
    (-(ProperCone.innerDual (ProperCone.psdCone (Fin 2) : Set _)).proj (-Z))
  have ha_eq : a = moorePenrose (sdpAdriftOp 0) (sdpAdriftOp 0 X - sdpAdriftRhs) := by
    dsimp only [a]; rw [map_sub, rangeAdjProj_moorePenrose (isRowCoercive_sdpAdriftOp 0), map_sub]
    rfl
  have hres : residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam Z =
      -(a + b) := by
    rw [residualMap_admmMap]; simp only [sdpAdriftLimitParam_def, smul_zero, add_zero, one_smul]
    change -a - b = -(a + b); abel
  have hsq : ‖a‖ ^ 2 ≤
      ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam Z‖ ^ 2 := by
    rw [hres, norm_neg, norm_add_sq_real,
      inner_rangeAdjProj_kerOpProj (isRowCoercive_sdpAdriftOp 0), mul_zero, add_zero]
    linarith [sq_nonneg ‖b‖]
  exact ⟨h1, h2, ha_eq ▸ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq⟩

private lemma neg_sdpE22_mem_closure_range_residualMap :
    -sdpE22 ∈ closure
      (Set.range (residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam)) := by
  have htend : Tendsto (fun t : ℝ ↦ -(1 + 1 / t) • sdpE22) atTop (𝓝 (-sdpE22)) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(1 + 1 / t)) atTop (𝓝 (-1)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).neg
    simpa using h1.smul (tendsto_const_nhds (x := sdpE22))
  exact mem_closure_of_tendsto htend (eventually_atTop.mpr ⟨1, fun t ht ↦
    ⟨sdpAdriftBdryCurve t, residualMap_sdpAdriftLimitParam_bdryCurve (by linarith)⟩⟩)

/-- Exact forward drift $v_{\bar{\theta}} = -E_{22}$ of unit-step ADMM at `sdpAdriftLimitParam`. -/
theorem forwardDrift_sdpAdriftLimitParam :
    forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam =
      -sdpE22 := by
  rw [forwardDrift_apply, metricForwardDrift_def]
  set T : Matrix.SymmFrobenius (Fin 2) → Matrix.SymmFrobenius (Fin 2) :=
    admmMap (ProperCone.psdCone (Fin 2)) 1 1 sdpAdriftLimitParam
  set C : Set (Matrix.SymmFrobenius (Fin 2)) := closure (Set.range (fun z ↦ T z - z))
  have hC_eq : C =
      closure (Set.range (residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpAdriftLimitParam)) := rfl
  have hmem : -sdpE22 ∈ C := hC_eq ▸ neg_sdpE22_mem_closure_range_residualMap
  have hM := isMetricOperator_admmMetricOp (θ := sdpAdriftLimitParam)
    (isRowCoercive_sdpAdriftOp 0) zero_lt_one
  have hT := isMetricAveraged_admmMap (ProperCone.psdCone (Fin 2)) 1 (θ := sdpAdriftLimitParam)
    (isRowCoercive_sdpAdriftOp 0) ⟨zero_lt_one, one_lt_two⟩
  have hconv : Convex ℝ C := convex_closure_range_displacement_of_isMetricNonexpansive hM
    (IsMetricAveraged.isMetricNonexpansive hM hT)
  have hinf : metricInfDist (admmMetricOp 1 sdpAdriftLimitParam) 0 C = 1 := by
    refine le_antisymm ?_ (le_metricInfDist _ ⟨-sdpE22, hmem⟩ fun w hw ↦ ?_)
    · exact (metricInfDist_le_metricNorm _ hmem).trans_eq (by
        rw [zero_sub, metricNorm_neg, metricNorm_admmMetricOp_one_symm2, norm_neg, norm_sdpE22])
    · rw [zero_sub, metricNorm_neg, metricNorm_admmMetricOp_one_symm2]
      rw [hC_eq, Metric.mem_closure_iff] at hw
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨Z, rfl⟩, hdist⟩ := hw ε hε
      have h1 := lt_norm_residualMap_sdpAdriftLimitParam Z
      have hgt : 1 < ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          sdpAdriftLimitParam Z‖ := h1.1.trans_le (h1.2.1.trans h1.2.2)
      rw [dist_eq_norm, norm_sub_rev] at hdist
      have htri := norm_le_norm_sub_add
        (residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam Z) w
      linarith
  have huniq := existsUnique_metricProj hM ⟨-sdpE22, hmem⟩ isClosed_closure hconv 0
  have hnorm_e : metricNorm (admmMetricOp 1 sdpAdriftLimitParam) (0 - -sdpE22) =
      metricInfDist (admmMetricOp 1 sdpAdriftLimitParam) 0 C := by
    rw [hinf, zero_sub, neg_neg, metricNorm_admmMetricOp_one_symm2, norm_sdpE22]
  exact huniq.unique ⟨metricProj_mem hM ⟨-sdpE22, hmem⟩ isClosed_closure hconv 0,
    metricNorm_sub_metricProj_eq_metricInfDist hM ⟨-sdpE22, hmem⟩ isClosed_closure hconv 0⟩
    ⟨hmem, hnorm_e⟩

/-- Unit norm $\|v_{\bar{\theta}}\|_F = 1$. -/
@[simp] theorem norm_forwardDrift_sdpAdriftLimitParam :
    ‖forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftLimitParam‖ = 1 := by
  rw [forwardDrift_sdpAdriftLimitParam, norm_neg, norm_sdpE22]

/-- Unattainment of the limit drift: $v_{\bar{\theta}} \notin \mathrm{ran}(\delta_{\bar{\theta}})$,
hence $V_{\bar{\theta}} = \emptyset$. -/
theorem forwardDrift_sdpAdriftLimitParam_not_mem_range :
    forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftLimitParam ∉
      Set.range (residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam) := by
  rintro ⟨Z, hZ⟩
  have h1 := lt_norm_residualMap_sdpAdriftLimitParam Z
  have hgt : 1 < ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam Z‖ :=
    h1.1.trans_le (h1.2.1.trans h1.2.2)
  rw [hZ, norm_forwardDrift_sdpAdriftLimitParam] at hgt; exact lt_irrefl 1 hgt

/-- Empty shifted fixed-point set $V_{\bar{\theta}} = \emptyset$ and empty fixed-point set
$\mathrm{Fix}(T_{\bar{\theta}}) = \emptyset$. -/
theorem fixedPoints_sdpAdriftLimitParam :
    shiftedFixedSet (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpAdriftLimitParam = ∅ ∧
      fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 sdpAdriftLimitParam) = ∅ := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun Z hZ ↦
    forwardDrift_sdpAdriftLimitParam_not_mem_range ⟨Z, hZ⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun Z hZ ↦ ?_⟩
  have h0 := (residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hZ
  have h1 := lt_norm_residualMap_sdpAdriftLimitParam Z
  have hgt : 1 < ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam Z‖ :=
    h1.1.trans_le (h1.2.1.trans h1.2.2)
  rw [h0, norm_zero] at hgt; linarith

/-- Parameter tag $\mathrm{tag}(\bar{\theta}) = (+, \mathrm{inf})$ at `sdpAdriftLimitParam`. -/
theorem paramTag_sdpAdriftLimitParam :
    paramTag (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam =
      (.pos, .inf) := by
  rw [Prod.ext_iff, fst_paramTag_eq_pos_iff, snd_paramTag_eq_inf_iff]
  refine ⟨fun h0 ↦ ?_, forwardDrift_sdpAdriftLimitParam_not_mem_range⟩
  have hn := norm_forwardDrift_sdpAdriftLimitParam; rw [h0, norm_zero] at hn; norm_num at hn

end NonClosedImageAndDrift

/-! ### 3. Center Optimal Ray, Escaping Tip $Y_{r_\varepsilon}$, and Horizon Radius $D_\varepsilon$
-/

section CenterOptimalRay

/-- Escaping tip parameter $r_\varepsilon = \tfrac{1 + \sqrt{1 + 4\varepsilon}}{2\varepsilon}$. -/
noncomputable def sdpAdriftTip (ε : ℝ) : ℝ := (1 + √(1 + 4 * ε)) / (2 * ε)

/-- Definitional formula for `sdpAdriftTip`. -/
theorem sdpAdriftTip_def (ε : ℝ) : sdpAdriftTip ε = (1 + √(1 + 4 * ε)) / (2 * ε) := by rfl

/-- Strict lower bound $\varepsilon^{-1} < r_\varepsilon$ for $\varepsilon > 0$. -/
theorem inv_lt_sdpAdriftTip {ε : ℝ} (hε : 0 < ε) : 1 / ε < sdpAdriftTip ε := by
  have h1 : 1 < √(1 + 4 * ε) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  rw [sdpAdriftTip_def, div_lt_div_iff₀ hε (by positivity)]; nlinarith

/-- Strict positivity $0 < r_\varepsilon$ for $\varepsilon > 0$. -/
theorem sdpAdriftTip_pos {ε : ℝ} (hε : 0 < ε) : 0 < sdpAdriftTip ε :=
  (one_div_pos.mpr hε).trans (inv_lt_sdpAdriftTip hε)

/-- Exact quadratic equation $\varepsilon r_\varepsilon^2 - r_\varepsilon - 1 = 0$ for
$\varepsilon > 0$. -/
theorem sdpAdriftTip_sq_eq {ε : ℝ} (hε : 0 < ε) :
    ε * (sdpAdriftTip ε) ^ 2 - sdpAdriftTip ε - 1 = 0 := by
  have hsq : √(1 + 4 * ε) ^ 2 = 1 + 4 * ε := Real.sq_sqrt (by positivity)
  have h2 : (1 + √(1 + 4 * ε)) ^ 2 = 1 + 2 * √(1 + 4 * ε) + (1 + 4 * ε) := by
    calc (1 + √(1 + 4 * ε)) ^ 2 = 1 + 2 * √(1 + 4 * ε) + √(1 + 4 * ε) ^ 2 := by ring
      _ = 1 + 2 * √(1 + 4 * ε) + (1 + 4 * ε) := by rw [hsq]
  rw [sdpAdriftTip_def, div_pow, h2]
  field_simp [hε.ne']
  ring

/-- Reciprocal identity $\varepsilon r_\varepsilon - 1 = 1 / r_\varepsilon$ for $\varepsilon > 0$.
-/
theorem sdpAdriftTip_mul_sub_one {ε : ℝ} (hε : 0 < ε) :
    ε * sdpAdriftTip ε - 1 = 1 / sdpAdriftTip ε := by
  rw [eq_div_iff (sdpAdriftTip_pos hε).ne']; linarith [sdpAdriftTip_sq_eq hε]

/-- Second-order expansion $r_\varepsilon - \varepsilon^{-1} \to 1$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_sdpAdriftTip_sub_inv :
    Tendsto (fun ε : ℝ ↦ sdpAdriftTip ε - 1 / ε) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun ε : ℝ ↦ sdpAdriftTip ε - 1 / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ 2 / (1 + √(1 + 4 * ε)) := by
    filter_upwards [eventually_pos_nhdsGT_adriftGeom] with ε hε
    have hprod : (1 + √(1 + 4 * ε)) * (√(1 + 4 * ε) - 1) = 4 * ε := by
      calc (1 + √(1 + 4 * ε)) * (√(1 + 4 * ε) - 1) = √(1 + 4 * ε) ^ 2 - 1 := by ring
        _ = 4 * ε := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [sdpAdriftTip_def]
    field_simp [hε.ne', (by positivity : 0 < 1 + √(1 + 4 * ε)).ne']
    linarith [hprod]
  have hcont : ContinuousAt (fun ε : ℝ ↦ 2 / (1 + √(1 + 4 * ε))) 0 :=
    continuousAt_const.div (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))) (by norm_num)
  have hval : (2 : ℝ) / (1 + √(1 + 4 * 0)) = 1 := by norm_num
  have ht := hcont.tendsto; rw [hval] at ht
  exact (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' heq.symm

/-- Leading-order scaling $\varepsilon r_\varepsilon \to 1$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_mul_sdpAdriftTip :
    Tendsto (fun ε : ℝ ↦ ε * sdpAdriftTip ε) (𝓝[>] 0) (𝓝 1) := by
  have h := (continuousWithinAt_id.tendsto.mul tendsto_sdpAdriftTip_sub_inv).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [id_eq, zero_mul, zero_add] at h
  exact h.congr' (eventually_pos_nhdsGT_adriftGeom.mono fun ε hε ↦ by
    dsimp only [id_eq]
    field_simp [hε.ne']; ring)

/-- Center feasible matrix $X_p = \begin{bmatrix} p & 1 \\ 1 & \varepsilon p - 1 \end{bmatrix}$. -/
def sdpAdriftRayMat (ε p : ℝ) : Matrix.SymmFrobenius (Fin 2) := symm2 p 1 (ε * p - 1)

/-- Definitional formula for `sdpAdriftRayMat`. -/
theorem sdpAdriftRayMat_def (ε p : ℝ) : sdpAdriftRayMat ε p = symm2 p 1 (ε * p - 1) := by rfl

/-- Tip coincidence $X_{r_\varepsilon} = Y_{r_\varepsilon}$ for $\varepsilon > 0$. -/
theorem sdpAdriftRayMat_tip_eq_bdryCurve {ε : ℝ} (hε : 0 < ε) :
    sdpAdriftRayMat ε (sdpAdriftTip ε) = sdpAdriftBdryCurve (sdpAdriftTip ε) := by
  rw [sdpAdriftRayMat_def, sdpAdriftBdryCurve_def, sdpAdriftTip_mul_sub_one hε]

/-- Center optimal ray $V_\varepsilon^{\mathrm{c}} = \{X_p \mid p \ge r_\varepsilon\}$. -/
noncomputable def sdpAdriftCenterRay (ε : ℝ) : Set (Matrix.SymmFrobenius (Fin 2)) :=
  {X | ∃ p : ℝ, sdpAdriftTip ε ≤ p ∧ sdpAdriftRayMat ε p = X}

/-- Membership characterization for `sdpAdriftCenterRay`. -/
@[simp, grind =] theorem mem_sdpAdriftCenterRay_iff {ε : ℝ} {X : Matrix.SymmFrobenius (Fin 2)} :
    X ∈ sdpAdriftCenterRay ε ↔ ∃ p : ℝ, sdpAdriftTip ε ≤ p ∧ sdpAdriftRayMat ε p = X := by rfl

private lemma sdpAdriftRayMat_mem_psdCone_iff {ε p : ℝ} (hε : 0 < ε) :
    sdpAdriftRayMat ε p ∈ ProperCone.psdCone (Fin 2) ↔ sdpAdriftTip ε ≤ p := by
  have hr_pos : 0 < sdpAdriftTip ε := sdpAdriftTip_pos hε
  have hfac : ε * p ^ 2 - p - 1 = (p - sdpAdriftTip ε) * (ε * p + 1 / sdpAdriftTip ε) := by
    have hr2 : ε * (sdpAdriftTip ε) ^ 2 = sdpAdriftTip ε + 1 := by linarith [sdpAdriftTip_sq_eq hε]
    calc ε * p ^ 2 - p - 1
        = ε * (p ^ 2 - (sdpAdriftTip ε) ^ 2) - (p - sdpAdriftTip ε) := by linarith
      _ = (p - sdpAdriftTip ε) * (ε * p + (ε * sdpAdriftTip ε - 1)) := by ring
      _ = (p - sdpAdriftTip ε) * (ε * p + 1 / sdpAdriftTip ε) := by
          rw [sdpAdriftTip_mul_sub_one hε]
  rw [sdpAdriftRayMat_def, symm2_mem_psdCone_iff]
  constructor
  · rintro ⟨hp0, -, hdet⟩
    have hpos : 0 < ε * p + 1 / sdpAdriftTip ε := by positivity
    have hnn : 0 ≤ (p - sdpAdriftTip ε) * (ε * p + 1 / sdpAdriftTip ε) := by nlinarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hnn hpos)
  · intro hp
    have hinv : 1 / ε < sdpAdriftTip ε := inv_lt_sdpAdriftTip hε
    have hp_pos : 0 < p := (one_div_pos.mpr hε).trans (hinv.trans_le hp)
    have h1p : 1 < ε * p := (div_lt_iff₀' hε).mp (hinv.trans_le hp)
    have hnn : 0 ≤ ε * p ^ 2 - p - 1 :=
      hfac ▸ mul_nonneg (sub_nonneg.mpr hp) (by positivity)
    exact ⟨hp_pos.le, by linarith, by linarith⟩

/-- Exact KKT set of `sdpAdriftCenterParam ε` for $\varepsilon > 0$:
$\mathrm{KKT}(\theta_\varepsilon^{\mathrm{c}}) = \{(X_p, 0, 0) \mid p \ge r_\varepsilon\}$. -/
theorem kktSet_sdpAdriftCenterParam {ε : ℝ} (hε : 0 < ε) :
    kktSet (ProperCone.psdCone (Fin 2)) (sdpAdriftCenterParam ε) =
      {q | ∃ p : ℝ, sdpAdriftTip ε ≤ p ∧ (sdpAdriftRayMat ε p, (0 : EuclideanSpace ℝ (Fin 2)),
        (0 : Matrix.SymmFrobenius (Fin 2))) = q} := by
  ext ⟨X, y, S⟩
  rw [mem_kktSet_iff, isKKTPoint_iff, ProperCone.innerDual_psdCone]
  simp only [sdpAdriftCenterParam_def, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hAX, hdual, -, hXK, hSK⟩
    have hS_eq : S = -((sdpAdriftOp ε).adjoint y) := by simpa using eq_sub_of_add_eq' hdual
    rw [hS_eq, adjoint_sdpAdriftOp, neg_symm2, symm2_mem_psdCone_iff] at hSK
    have hy1 : y.ofLp 1 = 0 := by nlinarith [hSK.1, hSK.2.1]
    have hy0 : y.ofLp 0 = 0 := by
      have h0 := hSK.2.2; rw [hy1, mul_zero, neg_zero, mul_zero] at h0
      have hsq : (-y.ofLp 0 / 2) ^ 2 ≤ 0 := by simpa using h0
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
    have hy : y = 0 := by apply PiLp.ext; intro i; fin_cases i <;> simp [hy0, hy1]
    have hS0 : S = 0 := by rw [hS_eq, hy, map_zero, neg_zero]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hAX
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hAX
    simp only [sdpAdriftOp_apply, sdpAdriftRhs_def, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hX_eq : X = sdpAdriftRayMat ε (X.toMatrix 0 0) := by
      rw [sdpAdriftRayMat_def]; conv_lhs => rw [eq_symm2 X]
      rw [h0, show X.toMatrix 1 1 = ε * X.toMatrix 0 0 - 1 by linarith]
    exact ⟨X.toMatrix 0 0, (sdpAdriftRayMat_mem_psdCone_iff hε).mp (hX_eq ▸ hXK),
      hX_eq.symm, hy.symm, hS0.symm⟩
  · rintro ⟨p, hp, rfl, rfl, rfl⟩
    refine ⟨?_, by simp, by rw [inner_zero_right], (sdpAdriftRayMat_mem_psdCone_iff hε).mpr hp,
      (ProperCone.psdCone (Fin 2)).zero_mem⟩
    apply PiLp.ext; intro i; fin_cases i <;> simp [sdpAdriftRayMat_def, sdpAdriftRhs_def]

/-- Exact ADMM fixed-point set $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) =
V_\varepsilon^{\mathrm{c}}$ for $\varepsilon > 0$. -/
theorem fixedPoints_sdpAdriftCenterParam {ε : ℝ} (hε : 0 < ε) :
    fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpAdriftCenterParam ε)) =
      sdpAdriftCenterRay ε := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap (ProperCone.psdCone (Fin 2))
    (θ := sdpAdriftCenterParam ε) (isRowCoercive_sdpAdriftOp ε) zero_lt_one one_ne_zero
  ext Z; rw [← hbij.image_eq, Set.mem_image, kktSet_sdpAdriftCenterParam hε]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, by simp⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨(sdpAdriftRayMat ε p, 0, 0), ⟨p, hp, rfl⟩, by simp⟩

/-- `sdpAdriftCenterParam` forms a valid center family in `sdpAdriftParamSet` converging to
`sdpAdriftLimitParam`. -/
theorem isCenterFamily_sdpAdrift :
    IsCenterFamily (ProperCone.psdCone (Fin 2)) sdpAdriftParamSet sdpAdriftLimitParam
      sdpAdriftCenterParam where
  mem_limit := isPetalFamily_sdpAdrift.mem_limit
  mem_closure_kkt := by
    rw [Metric.mem_closure_iff]; intro r hr
    let ε := min (r / 2) (1 / 2)
    have hε : 0 < ε := lt_min (half_pos hr) (by norm_num)
    refine ⟨sdpAdriftCenterParam ε, ?_, ?_⟩
    · rw [mem_kktDomain_iff, kktSet_sdpAdriftCenterParam hε]
      exact ⟨(sdpAdriftRayMat ε (sdpAdriftTip ε), 0, 0), sdpAdriftTip ε, le_rfl, rfl⟩
    · rw [dist_comm, dist_eq_norm, norm_sdpAdriftCenterParam_sub_limit, abs_of_pos hε]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
  eventually_mem := Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
    ⟨⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩, by
      rw [mem_kktDomain_iff, kktSet_sdpAdriftCenterParam hε.1]
      exact ⟨(sdpAdriftRayMat ε (sdpAdriftTip ε), 0, 0), sdpAdriftTip ε, le_rfl, rfl⟩⟩
  tendsto_limit := isPetalFamily_sdpAdrift.tendsto_limit

/-- Parameter tag $\mathrm{tag}(\theta_\varepsilon^{\mathrm{c}}) = (0, \mathrm{fin})$ for all
$\varepsilon > 0$. -/
theorem paramTag_sdpAdriftCenterParam {ε : ℝ} (hε : 0 < ε) :
    paramTag (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpAdriftCenterParam ε) = (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm (κ := 1 / 2) (ProperCone.psdCone (Fin 2))
    (U := {sdpAdriftCenterParam ε}) isCompact_singleton zero_lt_one ⟨zero_lt_one, one_lt_two⟩
    fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ]; exact isRowCoercive_sdpAdriftOp ε
  refine (paramTag_eq_zero_fin_iff_mem_kktDomain hAss (Set.mem_singleton _)).mpr ?_
  rw [mem_kktDomain_iff, kktSet_sdpAdriftCenterParam hε]
  exact ⟨(sdpAdriftRayMat ε (sdpAdriftTip ε), 0, 0), sdpAdriftTip ε, le_rfl, rfl⟩

private lemma norm_sq_sdpAdriftRayMat (ε p : ℝ) :
    ‖sdpAdriftRayMat ε p‖ ^ 2 = p ^ 2 + 2 + (ε * p - 1) ^ 2 := by
  rw [sdpAdriftRayMat_def, norm_symm2_sq]; ring

/-- Exact horizon radius $D_\varepsilon = r_\varepsilon + r_\varepsilon^{-1}$ for $\varepsilon > 0$.
-/
theorem horizonNormInf_sdpAdriftCenterParam {ε : ℝ} (hε : 0 < ε) :
    horizonNormInf (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam ε =
      sdpAdriftTip ε + (sdpAdriftTip ε)⁻¹ := by
  rw [horizonNormInf_apply, fixedPoints_sdpAdriftCenterParam hε]
  have htip_mem : sdpAdriftBdryCurve (sdpAdriftTip ε) ∈ sdpAdriftCenterRay ε :=
    ⟨sdpAdriftTip ε, le_rfl, sdpAdriftRayMat_tip_eq_bdryCurve hε⟩
  refine le_antisymm ?_ (le_csInf ⟨_, _, htip_mem, rfl⟩ ?_)
  · rw [← norm_sdpAdriftBdryCurve (sdpAdriftTip_pos hε)]
    exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨_, htip_mem, rfl⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [← norm_sdpAdriftBdryCurve (sdpAdriftTip_pos hε), ← sdpAdriftRayMat_tip_eq_bdryCurve hε]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_sdpAdriftRayMat, norm_sq_sdpAdriftRayMat]
    have h1r : 1 < ε * sdpAdriftTip ε := (div_lt_iff₀' hε).mp (inv_lt_sdpAdriftTip hε)
    have hsq1 : (sdpAdriftTip ε) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (sdpAdriftTip_pos hε).le hp 2
    have hsq2 : (ε * sdpAdriftTip ε - 1) ^ 2 ≤ (ε * p - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    linarith

/-- Horizon divergence $D_\varepsilon \to \infty$ and exact scaling $\varepsilon D_\varepsilon \to
1$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_mul_horizonNormInf_sdpAdriftCenterParam :
    Tendsto (horizonNormInf (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam)
        (𝓝[>] 0) atTop ∧
      Tendsto (fun ε ↦ ε * horizonNormInf (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpAdriftCenterParam ε) (𝓝[>] 0) (𝓝 1) := by
  have htip_atTop : Tendsto sdpAdriftTip (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0) (eventually_pos_nhdsGT_adriftGeom.mono fun ε hε ↦ by
      simpa [one_div] using (inv_lt_sdpAdriftTip hε).le) tendsto_inv_nhdsGT_zero
  have hD_atTop : Tendsto
      (horizonNormInf (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam)
      (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0) (eventually_pos_nhdsGT_adriftGeom.mono fun ε hε ↦ by
      rw [horizonNormInf_sdpAdriftCenterParam hε]
      linarith [inv_nonneg.mpr (sdpAdriftTip_pos hε).le]) htip_atTop
  have hmul : Tendsto (fun ε ↦ ε * horizonNormInf (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftCenterParam ε) (𝓝[>] 0) (𝓝 1) := by
    have hinv0 : Tendsto (fun ε ↦ ε * (sdpAdriftTip ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa using continuousWithinAt_id.tendsto.mul (tendsto_inv_atTop_zero.comp htip_atTop)
    have hsum := tendsto_mul_sdpAdriftTip.add hinv0; rw [add_zero] at hsum
    exact hsum.congr' (eventually_pos_nhdsGT_adriftGeom.mono fun ε hε ↦ by
      dsimp only
      rw [horizonNormInf_sdpAdriftCenterParam hε, mul_add])
  exact ⟨hD_atTop, hmul⟩

end CenterOptimalRay

end Papers.arxiv_2609_09449
