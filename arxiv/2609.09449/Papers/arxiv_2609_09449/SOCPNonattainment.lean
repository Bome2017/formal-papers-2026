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

public import Papers.arxiv_2609_09449.SOCPFaceDrop
public import Papers.arxiv_2609_09449.ADMM

import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# SOCP Zero-Gap Nonattainment Gallery Example under ADMM

Complete analysis of the three-dimensional second-order cone zero-duality-gap nonattainment gallery
example under ADMM and sGS-ADMM (`arXiv:2609.09449v1`), proved under standard Lean axioms:

1. **Operator projections and cost-perturbed family**: row coercivity, pseudo-inverse
   $\bar{\mathcal{A}}^\dagger y = (0, 0, y)$, projections $P_{\bar{\mathcal{A}}}(x) = (0, 0, x_3)$
   and $P_{\bar{\mathcal{A}}}^\perp(x) = (x_1, x_2, 0)$, Euclidean metric $G_\theta = \mathrm{Id}$
   at $\tau = 1$, limit parameter $\bar{\theta} = (\bar{\mathcal{A}}, 1, (1, -1, 0))$, center
   family $\theta_\varepsilon^{\mathrm{c}} = (\bar{\mathcal{A}}, 1, (1, -1 + \varepsilon, 0))$ with
   $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} = |\varepsilon|$,
   `StandingAssumptions`, and state-free residual defect $-\varepsilon u$.
2. **Limit zero gap without primal attainment, curve $\mathcal{C}$, $(0, \mathrm{inf})$ tag, and LP
   impossibility**: $\mathrm{primalOptVal} = \mathrm{dualOptVal} = 0$ uniquely attained by the dual
   at $y = 0$, empty `kktSet` and ADMM `fixedPoints`, boundary curve $Z_t = x_t - s_t$ with residual
   $(1 - t / \sqrt{t^2 + 1}) u = \Theta(t^{-2})$, forward drift $v_{\bar{\theta}} = 0$, tag
   $(0, \mathrm{inf})$, and polyhedral closedness of $\mathrm{ran}(\delta_\theta)$ ruling out `.inf`
   tags on any standard-form LP.
3. **Unique center KKT point on $\mathcal{C}$ and horizon escape**: singleton KKT set
   $\{(x_{t^\star_\varepsilon}, \kappa_\varepsilon, s_{t^\star_\varepsilon})\}$ for $\varepsilon \in
   (0, 1)$, non-closedness of `kktDomain socpCone3`, singleton fixed-point set
   $\{Z_{t^\star_\varepsilon}\}$, and escape asymptotics $t^\star_\varepsilon \sqrt{\varepsilon} \to
   1 / \sqrt{2}$ and $D_\varepsilon \sqrt{\varepsilon} \to 1$.
4. **Horizon seed $\mathcal{S}_\varepsilon = \{Z_{\lambda \varepsilon^{-1/2}}\}$ ($\lambda > 0$),
   exact $\varepsilon^{3/2}$ cancellation, and ball comparison**: drift defect $\mu_\varepsilon =
   1 - \lambda / \sqrt{\lambda^2 + \varepsilon} = \Theta(\varepsilon)$, uniform chord asymptotic,
   exact limit $\rho_\varepsilon / \varepsilon^{3/2} \to (\lambda + 1/\sqrt{2}) / (\sqrt{2}
   \lambda^2)$ for all $\lambda > 0$, `IsAfterimageSlowRegionFamily`, $\Theta(\varepsilon^{-3/2})$
   persistence steps, `escapeRegion` instantiation, and $\Theta(\varepsilon^{\gamma + 1/2})$
   ball-confined scaling.

## Source correspondence

Anchored to `sections/{examples,appendix}.tex` and
`figs/exp6/socp_nonattainment.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_09449

private lemma eventually_pos_nhdsGT : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε :=
  Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h

private lemma isTheta_of_tendsto_div_pos {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : ∀ᶠ x in l, 0 < g x)
    (htend : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) : f =Θ[l] g := by
  have hev := (htend.eventually (Ioo_mem_nhds (half_lt_self hc) (by linarith : c < 2 * c))).and hg
  refine ⟨IsBigO.of_bound (2 * c) ?_, IsBigO.of_bound (2 / c) ?_⟩
  · filter_upwards [hev] with x ⟨⟨hlo, hhi⟩, hgx⟩
    have hfx : 0 < f x := (mul_pos (half_pos hc) hgx).trans ((lt_div_iff₀ hgx).mp hlo)
    rw [Real.norm_of_nonneg hfx.le, Real.norm_of_nonneg hgx.le]
    exact ((div_lt_iff₀ hgx).mp hhi).le
  · filter_upwards [hev] with x ⟨⟨hlo, _⟩, hgx⟩
    have h1 : (c / 2) * g x < f x := (lt_div_iff₀ hgx).mp hlo
    have hfx : 0 < f x := (mul_pos (half_pos hc) hgx).trans h1
    rw [Real.norm_of_nonneg hgx.le, Real.norm_of_nonneg hfx.le]
    have h2 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 2 / c by positivity)
    have h3 : (2 / c) * ((c / 2) * g x) = g x := by field_simp [hc.ne']
    linarith

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  simpa [Real.zero_rpow hp.ne'] using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto

private lemma tendsto_rpow_neg_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ (-p)) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_nhdsGT_zero hp,
      eventually_pos_nhdsGT.mono fun _ hε ↦ Real.rpow_pos_of_pos hε p⟩
  refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with ε hε; exact (Real.rpow_neg hε.le p).symm

private lemma tendsto_inv_sqrt_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ (√ε)⁻¹) (𝓝[>] 0) atTop := by
  refine (tendsto_rpow_neg_nhdsGT_zero one_half_pos).congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with ε hε
  rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]

/-! ### 1. Operator Pseudo-Inverse, Orthogonal Projections, and Parameter Family -/

/-- Row coercivity $\bar{\mathcal{A}}\bar{\mathcal{A}}^* = \mathrm{Id}_{\mathbb{R}}$ for
`socpThirdCoordOp`. -/
theorem isRowCoercive_socpThirdCoordOp : IsRowCoercive 1 socpThirdCoordOp :=
  ⟨zero_lt_one, fun y ↦ by rw [socpThirdCoordOp_adjoint_apply, one_mul, real_inner_self_eq_norm_sq]⟩

/-- Exact Gram inverse $(\bar{\mathcal{A}}\bar{\mathcal{A}}^*)^{-1} = \mathrm{Id}_{\mathbb{R}}$. -/
@[simp] theorem gramInv_socpThirdCoordOp :
    gramInv socpThirdCoordOp = ContinuousLinearMap.id ℝ ℝ := by
  have h := gramInv_comp_self isRowCoercive_socpThirdCoordOp
  rwa [socpThirdCoordOp_comp_adjoint, ContinuousLinearMap.comp_id] at h

/-- Moore–Penrose pseudo-inverse $\bar{\mathcal{A}}^\dagger y = (0, (0, y))$. -/
@[grind =] theorem moorePenrose_socpThirdCoordOp_apply (y : ℝ) :
    moorePenrose socpThirdCoordOp y = socp3Vec 0 0 y := by
  rw [moorePenrose_apply, gramInv_socpThirdCoordOp, ContinuousLinearMap.id_apply,
    adjoint_socpThirdCoordOp_apply]

/-- Projection $P_{\bar{\mathcal{A}}}(x) = (0, 0, x_3)$ onto $\mathrm{ran}(\bar{\mathcal{A}}^*)$. -/
@[simp, grind =] theorem rangeAdjProj_socpThirdCoordOp_apply (x : SOCP3Space) :
    rangeAdjProj socpThirdCoordOp x = socp3Vec 0 0 (x.snd.ofLp 1) := by
  rw [rangeAdjProj_def, ContinuousLinearMap.comp_apply, socpThirdCoordOp_apply,
    moorePenrose_socpThirdCoordOp_apply]

/-- Projection $P_{\bar{\mathcal{A}}}^\perp(x) = (x_1, (x_2, 0))$ onto $\ker(\bar{\mathcal{A}})$. -/
@[grind =] theorem kerOpProj_socpThirdCoordOp_apply (x : SOCP3Space) :
    kerOpProj socpThirdCoordOp x = socp3Vec x.fst (x.snd.ofLp 0) 0 := by
  rw [kerOpProj_apply, rangeAdjProj_socpThirdCoordOp_apply]
  exact socp3Space_ext (by simp) (by simp) (by simp)

/-- At $\tau = 1$, the ADMM metric operator reduces to $G_\theta = \mathrm{Id}$. -/
@[simp] theorem admmMetricOp_one (θ : ConicLPParam SOCP3Space ℝ) :
    admmMetricOp 1 θ = ContinuousLinearMap.id ℝ SOCP3Space := by ext x; simp [admmMetricOp_apply]

/-- At $\tau = 1$, the ADMM dynamic metric norm coincides with the Euclidean norm. -/
theorem metricNorm_admmMetricOp_one (θ : ConicLPParam SOCP3Space ℝ) (z : SOCP3Space) :
    metricNorm (admmMetricOp 1 θ) z = ‖z‖ := by
  rw [admmMetricOp_one, metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

/-- Limit cost vector $\bar{c} = (1, (-1, 0)) \in \mathrm{SOCP3Space}$. -/
noncomputable def socpNonattLimitCost : SOCP3Space := socp3Vec 1 (-1) 0
/-- Definitional unfolding of `socpNonattLimitCost`. -/
theorem socpNonattLimitCost_def : socpNonattLimitCost = socp3Vec 1 (-1) 0 := rfl

/-- Unit cost-perturbation direction $u = (0, (1, 0)) \in \mathrm{SOCP3Space}$. -/
noncomputable def socpNonattPerturbDir : SOCP3Space := socp3Vec 0 1 0
/-- Definitional unfolding of `socpNonattPerturbDir`. -/
theorem socpNonattPerturbDir_def : socpNonattPerturbDir = socp3Vec 0 1 0 := rfl

/-- Unit Euclidean norm $\|u\| = 1$ of `socpNonattPerturbDir`. -/
@[simp] theorem norm_socpNonattPerturbDir : ‖socpNonattPerturbDir‖ = 1 := by
  rw [socpNonattPerturbDir_def, norm_socp3Vec]; norm_num

/-- Limit conic-LP parameter $\bar{\theta} = (\bar{\mathcal{A}}, 1, \bar{c})$. -/
noncomputable def socpNonattLimitParam : ConicLPParam SOCP3Space ℝ :=
  ⟨socpThirdCoordOp, 1, socpNonattLimitCost⟩
/-- Definitional unfolding of `socpNonattLimitParam`. -/
theorem socpNonattLimitParam_def :
    socpNonattLimitParam = ⟨socpThirdCoordOp, 1, socpNonattLimitCost⟩ := rfl
/-- Operator component of `socpNonattLimitParam`. -/
@[simp] theorem socpNonattLimitParam_op : socpNonattLimitParam.op = socpThirdCoordOp := rfl
/-- Right-hand side component of `socpNonattLimitParam`. -/
@[simp] theorem socpNonattLimitParam_rhs : socpNonattLimitParam.rhs = 1 := rfl
/-- Cost component of `socpNonattLimitParam`. -/
@[simp] theorem socpNonattLimitParam_cost : socpNonattLimitParam.cost = socpNonattLimitCost := rfl

/-- Center conic-LP parameter family $\theta_\varepsilon^{\mathrm{c}} = (\bar{\mathcal{A}}, 1,
\bar{c} + \varepsilon u)$. -/
noncomputable def socpNonattCenterParam (ε : ℝ) : ConicLPParam SOCP3Space ℝ :=
  ⟨socpThirdCoordOp, 1, socpNonattLimitCost + ε • socpNonattPerturbDir⟩
/-- Definitional unfolding of `socpNonattCenterParam`. -/
theorem socpNonattCenterParam_def (ε : ℝ) :
    socpNonattCenterParam ε =
      ⟨socpThirdCoordOp, 1, socpNonattLimitCost + ε • socpNonattPerturbDir⟩ := rfl
/-- Operator component of `socpNonattCenterParam`. -/
@[simp] theorem socpNonattCenterParam_op (ε : ℝ) :
    (socpNonattCenterParam ε).op = socpThirdCoordOp := rfl
/-- Right-hand side component of `socpNonattCenterParam`. -/
@[simp] theorem socpNonattCenterParam_rhs (ε : ℝ) : (socpNonattCenterParam ε).rhs = 1 := rfl
/-- Cost component of `socpNonattCenterParam`. -/
@[simp] theorem socpNonattCenterParam_cost (ε : ℝ) :
    (socpNonattCenterParam ε).cost = socpNonattLimitCost + ε • socpNonattPerturbDir := rfl

/-- At $\varepsilon = 0$, `socpNonattCenterParam 0 = socpNonattLimitParam`. -/
@[simp] theorem socpNonattCenterParam_zero : socpNonattCenterParam 0 = socpNonattLimitParam := by
  ext <;> simp [socpNonattCenterParam_def, socpNonattLimitParam_def]

/-- Norm $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} = |\varepsilon|$. -/
theorem norm_socpNonattCenterParam_sub_limit (ε : ℝ) :
    ‖socpNonattCenterParam ε - socpNonattLimitParam‖ = |ε| := by
  simp [ConicLPParam.norm_eq_sqrt, socpNonattCenterParam_def, socpNonattLimitParam_def, norm_smul,
    Real.sqrt_sq_eq_abs]

/-- Continuity of `socpNonattCenterParam`. -/
theorem continuous_socpNonattCenterParam : Continuous socpNonattCenterParam :=
  continuous_iff_continuousAt.mpr fun ε₀ ↦ ConicLPParam.tendsto_iff.mpr
    ⟨tendsto_const_nhds, tendsto_const_nhds,
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto ε₀⟩

/-- Compact parameter segment $U = \theta^{\mathrm{c}}([0, 1/2])$. -/
noncomputable def socpNonattParamSet : Set (ConicLPParam SOCP3Space ℝ) :=
  socpNonattCenterParam '' Set.Icc 0 (1 / 2)
/-- Definitional unfolding of `socpNonattParamSet`. -/
theorem socpNonattParamSet_def : socpNonattParamSet = socpNonattCenterParam '' Set.Icc 0 (1 / 2) :=
  rfl
/-- Compactness of `socpNonattParamSet`. -/
theorem isCompact_socpNonattParamSet : IsCompact socpNonattParamSet :=
  isCompact_Icc.image continuous_socpNonattCenterParam
/-- Closedness of `socpNonattParamSet`. -/
theorem isClosed_socpNonattParamSet : IsClosed socpNonattParamSet :=
  isCompact_socpNonattParamSet.isClosed

private lemma op_eq_of_mem_socpNonattParamSet {θ : ConicLPParam SOCP3Space ℝ}
    (hθ : θ ∈ socpNonattParamSet) : θ.op = socpThirdCoordOp := by
  rcases hθ with ⟨_, -, rfl⟩; rfl

/-- `StandingAssumptions` for ADMM ($\sigma = \tau = 1$) on `socpNonattParamSet`. -/
theorem standingAssumptions_socpNonatt :
    ∃ L_U : ℝ → ℝ,
      StandingAssumptions socpCone3 socpNonattParamSet (admmMap socpCone3 1 1) (admmMetricOp 1)
        (fun _ ↦ 1 / 2) 1 1 L_U := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm socpCone3 isCompact_socpNonattParamSet
    (κ := 1) zero_lt_one ⟨zero_lt_one, one_lt_two⟩ fun θ hθ ↦ by
      rw [op_eq_of_mem_socpNonattParamSet hθ]; exact isRowCoercive_socpThirdCoordOp
  exact ⟨L_U, by simpa using hAss⟩

/-- State-independent linear residual differences `HasConstantResidualDiff` on $U$. -/
theorem hasConstantResidualDiff_socpNonatt :
    HasConstantResidualDiff socpNonattParamSet (admmMap socpCone3 1 1) :=
  hasConstantResidualDiff_admm socpCone3 1 1 isRowCoercive_socpThirdCoordOp fun _ hθ ↦
    op_eq_of_mem_socpNonattParamSet hθ

/-- **Exact state-free residual defect**: $\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) -
\delta_{\bar{\theta}}(z) = -\varepsilon u$. -/
theorem residualMap_socpNonattCenterParam_sub_limit (ε : ℝ) (z : SOCP3Space) :
    residualMap (admmMap socpCone3 1 1) (socpNonattCenterParam ε) z -
      residualMap (admmMap socpCone3 1 1) socpNonattLimitParam z =
      -(ε • socpNonattPerturbDir) := by
  rw [residualMap_admmMap_sub_of_isRowCoercive socpCone3 1 1
    (θ := socpNonattCenterParam ε) (θ' := socpNonattLimitParam) isRowCoercive_socpThirdCoordOp rfl]
  simp [socpNonattPerturbDir_def, socp3Vec_smul, socp3Vec_neg]

/-! ### 2. Limit Zero Gap, Curve $\mathcal{C}$, Tag $(0, \mathrm{inf})$, and LP Impossibility -/

private lemma sqrt_sq_add_one_gt_self (t : ℝ) : t < √(t ^ 2 + 1) :=
  (le_abs_self t).trans_lt <| (Real.sqrt_sq_eq_abs t).symm.trans_lt <|
    Real.sqrt_lt_sqrt (sq_nonneg t) (lt_add_one (t ^ 2))

private lemma sqrt_sq_add_one_sub_eq_inv (t : ℝ) : √(t ^ 2 + 1) - t = (√(t ^ 2 + 1) + t)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    calc (√(t ^ 2 + 1) - t) * (√(t ^ 2 + 1) + t) = √(t ^ 2 + 1) ^ 2 - t ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt (by positivity)]; ring

private lemma exists_primalFeasible_inner_le {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ socpCone3.primalFeasible socpThirdCoordOp 1, ⟪socpNonattLimitCost, x⟫_ℝ ≤ r := by
  let t : ℝ := r⁻¹; have ht : 0 < t := inv_pos.mpr hr
  refine ⟨socp3Vec (√(t ^ 2 + 1)) t 1, ⟨by rw [socp3Vec_mem_socpCone3_iff]; norm_num, rfl⟩, ?_⟩
  rw [socpNonattLimitCost_def, inner_socp3Vec]
  have hval : 1 * √(t ^ 2 + 1) + -1 * t + 0 * 1 = (√(t ^ 2 + 1) + t)⁻¹ := by
    simpa [sub_eq_add_neg] using sqrt_sq_add_one_sub_eq_inv t
  have hlt : t < √(t ^ 2 + 1) + t := by
    linarith [Real.sqrt_pos.mpr (show 0 < t ^ 2 + 1 by positivity)]
  rw [hval]; exact ((inv_lt_inv₀ (ht.trans hlt) ht).mpr hlt).le.trans_eq (inv_inv r)

/-- Strict positivity $0 < \sqrt{x_2^2 + 1} - x_2 \le \langle \bar{c}, x \rangle$ on feasible $x$.
-/
theorem inner_socpNonattLimitCost_pos_of_feasible {x : SOCP3Space}
    (hx : x ∈ socpCone3.primalFeasible socpThirdCoordOp 1) :
    0 < √(x.snd.ofLp 0 ^ 2 + 1) - x.snd.ofLp 0 ∧
      √(x.snd.ofLp 0 ^ 2 + 1) - x.snd.ofLp 0 ≤ ⟪socpNonattLimitCost, x⟫_ℝ := by
  obtain ⟨hxK, hx3⟩ := hx; rw [socpThirdCoordOp_apply] at hx3
  have hx_eta : socp3Vec x.fst (x.snd.ofLp 0) 1 = x := by conv_rhs => rw [← socp3Vec_eta x, hx3]
  have hxK' : √(x.snd.ofLp 0 ^ 2 + 1) ≤ x.fst := by
    rw [← hx_eta, socp3Vec_mem_socpCone3_iff, one_pow] at hxK; exact hxK
  refine ⟨sub_pos.mpr (sqrt_sq_add_one_gt_self _), ?_⟩
  conv_rhs => rw [← hx_eta]; rw [socpNonattLimitCost_def, inner_socp3Vec]
  linarith

/-- Real infimum $\inf \{\langle \bar{c}, x \rangle \mid x \in \mathcal{Q}^3,\ x_3 = 1\} = 0$. -/
theorem sInf_socpNonattLimitCost_primalFeasible :
    sInf ((fun x ↦ ⟪socpNonattLimitCost, x⟫_ℝ) ''
      socpCone3.primalFeasible socpThirdCoordOp 1) = 0 := by
  set S := (fun x ↦ ⟪socpNonattLimitCost, x⟫_ℝ) '' socpCone3.primalFeasible socpThirdCoordOp 1
  obtain ⟨x₀, hx₀, -⟩ := exists_primalFeasible_inner_le zero_lt_one
  have h0 : ∀ y ∈ S, 0 ≤ y := by
    rintro _ ⟨x, hx, rfl⟩; have h := inner_socpNonattLimitCost_pos_of_feasible hx
    exact (h.1.trans_le h.2).le
  refine le_antisymm ?_ (le_csInf ⟨_, x₀, hx₀, rfl⟩ h0)
  by_contra! hpos
  obtain ⟨x, hx, hle⟩ := exists_primalFeasible_inner_le (half_pos hpos)
  linarith [csInf_le ⟨0, h0⟩ ⟨x, hx, rfl⟩]

/-- Extended-real primal optimal value `primalOptVal = 0` at `socpNonattLimitParam`. -/
theorem primalOptVal_socpNonattLimitParam :
    socpCone3.primalOptVal socpThirdCoordOp 1 socpNonattLimitCost = 0 := by
  have hge : 0 ≤ socpCone3.primalOptVal socpThirdCoordOp 1 socpNonattLimitCost := by
    rw [ProperCone.le_primalOptVal_iff]; intro x hx
    have h := inner_socpNonattLimitCost_pos_of_feasible hx
    exact EReal.coe_nonneg.mpr (h.1.trans_le h.2).le
  refine le_antisymm ?_ hge; by_contra! hpos
  obtain ⟨x₁, hx₁, hle₁⟩ := exists_primalFeasible_inner_le zero_lt_one
  obtain ⟨x₂, hx₂, hle₂⟩ := exists_primalFeasible_inner_le one_half_pos
  have hle_one := (socpCone3.primalOptVal_le_of_mem hx₁).trans (EReal.coe_le_coe_iff.mpr hle₁)
  have hle_half := (socpCone3.primalOptVal_le_of_mem hx₂).trans (EReal.coe_le_coe_iff.mpr hle₂)
  induction hval : socpCone3.primalOptVal socpThirdCoordOp 1 socpNonattLimitCost with
  | bot => rw [hval] at hpos; exact not_lt_bot hpos
  | top =>
    rw [hval, top_le_iff] at hle_one hle_half
    have heq : ((1 / 2 : ℝ) : EReal) = ((1 : ℝ) : EReal) := hle_half.trans hle_one.symm
    norm_num [EReal.coe_eq_coe_iff] at heq
  | coe r =>
    rw [hval] at hpos; have hr : 0 < r := EReal.coe_pos.mp hpos
    obtain ⟨x, hx, hle⟩ := exists_primalFeasible_inner_le (half_pos hr)
    have h := (socpCone3.primalOptVal_le_of_mem hx).trans (EReal.coe_le_coe_iff.mpr hle)
    rw [hval, EReal.coe_le_coe_iff] at h; linarith

/-- Nonattainment of the primal optimal value at `socpNonattLimitParam`. -/
theorem not_exists_isPrimalOptimal_socpNonattLimitParam :
    ¬ ∃ x, socpCone3.IsPrimalOptimal socpThirdCoordOp 1 socpNonattLimitCost x := by
  rintro ⟨x, hx⟩
  rw [ProperCone.isPrimalOptimal_iff_primalOptVal_eq, primalOptVal_socpNonattLimitParam] at hx
  have hpos := inner_socpNonattLimitCost_pos_of_feasible hx.1
  linarith [hpos.1, hpos.2, EReal.coe_eq_zero.mp hx.2.symm]

/-- Exact dual feasible set $\{0\}$ at `socpNonattLimitParam`. -/
theorem dualFeasible_socpNonattLimitParam :
    socpCone3.dualFeasible socpThirdCoordOp socpNonattLimitCost = {0} := by
  ext y
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_secondOrderCone, Set.mem_singleton_iff,
    socpNonattLimitCost_def, adjoint_socpThirdCoordOp_apply, socp3Vec_sub, sub_zero, sub_zero,
    zero_sub, socp3Vec_mem_socpCone3_iff_sq]
  exact ⟨fun ⟨_, hsq⟩ ↦ by nlinarith [sq_nonneg y], fun h ↦ by subst h; norm_num⟩

/-- Extended-real dual optimal value `dualOptVal = 0` at `socpNonattLimitParam`. -/
theorem dualOptVal_socpNonattLimitParam :
    socpCone3.dualOptVal socpThirdCoordOp 1 socpNonattLimitCost = 0 := by
  rw [ProperCone.dualOptVal_def, dualFeasible_socpNonattLimitParam, Set.image_singleton,
    inner_zero_right, EReal.coe_zero, sSup_singleton]

/-- Unique dual optimality at $y = 0$ for `socpNonattLimitParam`. -/
theorem isDualOptimal_socpNonattLimitParam_iff {y : ℝ} :
    socpCone3.IsDualOptimal socpThirdCoordOp 1 socpNonattLimitCost y ↔ y = 0 := by
  rw [ProperCone.isDualOptimal_iff, dualFeasible_socpNonattLimitParam, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun y' hy' ↦ by rw [hy, Set.mem_singleton_iff.mp hy']⟩⟩

/-- Empty KKT set at `socpNonattLimitParam`. -/
@[simp] theorem kktSet_socpNonattLimitParam : kktSet socpCone3 socpNonattLimitParam = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨x, _, _⟩ hp
  exact not_exists_isPrimalOptimal_socpNonattLimitParam ⟨x, (mem_kktSet_iff.mp hp).isPrimalOptimal⟩

/-- `socpNonattLimitParam` does not belong to `kktDomain socpCone3`. -/
theorem socpNonattLimitParam_notMem_kktDomain : socpNonattLimitParam ∉ kktDomain socpCone3 := by
  rw [mem_kktDomain_iff, kktSet_socpNonattLimitParam]; exact Set.not_nonempty_empty

/-- Empty ADMM fixed-point set at `socpNonattLimitParam`. -/
@[simp] theorem fixedPoints_admmMap_socpNonattLimitParam :
    fixedPoints (admmMap socpCone3 1 1 socpNonattLimitParam) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,
    fixedPoints_admmMap_nonempty_iff socpCone3 isRowCoercive_socpThirdCoordOp zero_lt_one
      one_ne_zero]
  exact socpNonattLimitParam_notMem_kktDomain

/-- Primal boundary curve $x_t = (\sqrt{t^2 + 1}, (t, 1)) \in \partial \mathcal{Q}^3$. -/
noncomputable def socpNonattPrimalCurve (t : ℝ) : SOCP3Space := socp3Vec (√(t ^ 2 + 1)) t 1
/-- Definitional unfolding of `socpNonattPrimalCurve`. -/
theorem socpNonattPrimalCurve_def (t : ℝ) : socpNonattPrimalCurve t = socp3Vec (√(t ^ 2 + 1)) t 1 :=
  rfl

/-- Dual-slack boundary curve $s_t = (1, (-t / \sqrt{t^2 + 1}, -1 / \sqrt{t^2 + 1}))$. -/
noncomputable def socpNonattSlackCurve (t : ℝ) : SOCP3Space :=
  socp3Vec 1 (-t / √(t ^ 2 + 1)) (-1 / √(t ^ 2 + 1))
/-- Definitional unfolding of `socpNonattSlackCurve`. -/
theorem socpNonattSlackCurve_def (t : ℝ) :
    socpNonattSlackCurve t = socp3Vec 1 (-t / √(t ^ 2 + 1)) (-1 / √(t ^ 2 + 1)) := rfl

/-- Auxiliary ADMM boundary curve $Z_t = x_t - s_t \in \mathrm{SOCP3Space}$ ($\mathcal{C}$). -/
noncomputable def socpNonattCurve (t : ℝ) : SOCP3Space :=
  socpNonattPrimalCurve t - socpNonattSlackCurve t
/-- Definitional unfolding of `socpNonattCurve`. -/
theorem socpNonattCurve_def (t : ℝ) :
    socpNonattCurve t = socpNonattPrimalCurve t - socpNonattSlackCurve t := rfl

/-- Explicit coordinate formula for `socpNonattCurve t`. -/
theorem socpNonattCurve_eq_socp3Vec (t : ℝ) :
    socpNonattCurve t =
      socp3Vec (√(t ^ 2 + 1) - 1) (t + t / √(t ^ 2 + 1)) (1 + 1 / √(t ^ 2 + 1)) := by
  rw [socpNonattCurve_def, socpNonattPrimalCurve_def, socpNonattSlackCurve_def, socp3Vec_sub]
  exact socp3Space_ext rfl (by simp; ring) (by simp; ring)

/-- Cone-boundary membership and primal feasibility of `socpNonattPrimalCurve t`. -/
theorem socpNonattPrimalCurve_mem_boundary (t : ℝ) :
    socpNonattPrimalCurve t ∈ socpCone3 ∧
      ‖(socpNonattPrimalCurve t).snd‖ = (socpNonattPrimalCurve t).fst ∧
      socpThirdCoordOp (socpNonattPrimalCurve t) = 1 := by
  have hnorm : ‖(socpNonattPrimalCurve t).snd‖ = √(t ^ 2 + 1) := by
    rw [socpNonattPrimalCurve_def, socp3Space_norm_snd]; simp
  refine ⟨?_, ?_, rfl⟩
  · rw [ProperCone.mem_secondOrderCone_iff, hnorm, socpNonattPrimalCurve_def, socp3Vec_fst]
  · rw [hnorm, socpNonattPrimalCurve_def, socp3Vec_fst]

/-- Cone-boundary membership of `socpNonattSlackCurve t`. -/
theorem socpNonattSlackCurve_mem_boundary (t : ℝ) :
    socpNonattSlackCurve t ∈ socpCone3 ∧
      ‖(socpNonattSlackCurve t).snd‖ = (socpNonattSlackCurve t).fst := by
  have hr_pos : 0 < t ^ 2 + 1 := by positivity
  have hsq : (-t / √(t ^ 2 + 1)) ^ 2 + (-1 / √(t ^ 2 + 1)) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt hr_pos.le]; field_simp [hr_pos.ne']
  have hnorm : ‖(socpNonattSlackCurve t).snd‖ = 1 := by
    rw [socpNonattSlackCurve_def, socp3Space_norm_snd]; simp [hsq]
  refine ⟨?_, ?_⟩
  · rw [ProperCone.mem_secondOrderCone_iff, hnorm, socpNonattSlackCurve_def, socp3Vec_fst]
  · rw [hnorm, socpNonattSlackCurve_def, socp3Vec_fst]

/-- Exact cone complementarity $\langle x_t, s_t \rangle = 0$ along $\mathcal{C}$. -/
theorem inner_socpNonattPrimalCurve_slackCurve (t : ℝ) :
    ⟪socpNonattPrimalCurve t, socpNonattSlackCurve t⟫_ℝ = 0 := by
  have hr : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [socpNonattPrimalCurve_def, socpNonattSlackCurve_def, inner_socp3Vec]
  field_simp [hr.ne']; linarith [Real.sq_sqrt (show 0 ≤ t ^ 2 + 1 by positivity)]

/-- **Moreau cone projections along $\mathcal{C}$**: $\Pi_{\mathcal{Q}^3}(Z_t) = x_t$ and
$\Pi_{(\mathcal{Q}^3)^*}(-Z_t) = s_t$. -/
theorem proj_socpNonattCurve (t : ℝ) :
    socpCone3.proj (socpNonattCurve t) = socpNonattPrimalCurve t ∧
      (ProperCone.innerDual (socpCone3 : Set SOCP3Space)).proj (-socpNonattCurve t) =
        socpNonattSlackCurve t := by
  have hpol : -socpNonattSlackCurve t ∈ socpCone3.polar := by
    rw [ProperCone.neg_mem_polar_iff_mem_innerDual, ProperCone.innerDual_secondOrderCone]
    exact (socpNonattSlackCurve_mem_boundary t).1
  have hm := (ProperCone.eq_proj_and_polar_proj_iff (K := socpCone3)
    (z := socpNonattCurve t) (x := socpNonattPrimalCurve t) (y := -socpNonattSlackCurve t)).mpr
    ⟨(socpNonattPrimalCurve_mem_boundary t).1, hpol,
      by rw [inner_neg_right, inner_socpNonattPrimalCurve_slackCurve, neg_zero], sub_eq_add_neg _ _⟩
  refine ⟨hm.1.symm, ?_⟩
  have h2 := hm.2; rw [socpCone3.polar_proj_eq_neg_innerDual_proj_neg] at h2
  exact (neg_inj.mp h2).symm

/-- **Exact limit ADMM residual along $\mathcal{C}$**:
$\delta_{\bar{\theta}}(Z_t) = (1 - t / \sqrt{t^2 + 1}) u$. -/
theorem residualMap_socpNonattLimitParam_curve (t : ℝ) :
    residualMap (admmMap socpCone3 1 1) socpNonattLimitParam (socpNonattCurve t) =
      (1 - t / √(t ^ 2 + 1)) • socpNonattPerturbDir := by
  obtain ⟨hxp, hsp⟩ := proj_socpNonattCurve t
  rw [residualMap_admmMap, hxp, hsp]
  refine socp3Space_ext ?_ ?_ ?_ <;>
    simp [socpNonattPrimalCurve_def, socpNonattSlackCurve_def, socpNonattLimitCost_def,
      socpNonattPerturbDir_def]; ring

private lemma one_sub_div_sqrt_eq (t : ℝ) :
    1 - t / √(t ^ 2 + 1) = (√(t ^ 2 + 1) * (√(t ^ 2 + 1) + t))⁻¹ := by
  have hr : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  calc 1 - t / √(t ^ 2 + 1) = (√(t ^ 2 + 1) - t) / √(t ^ 2 + 1) := by rw [sub_div, div_self hr.ne']
    _ = (√(t ^ 2 + 1) * (√(t ^ 2 + 1) + t))⁻¹ := by
        rw [sqrt_sq_add_one_sub_eq_inv, div_eq_mul_inv, ← mul_inv, mul_comm]

private lemma one_sub_div_sqrt_pos (t : ℝ) : 0 < 1 - t / √(t ^ 2 + 1) :=
  sub_pos.mpr ((div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr (sqrt_sq_add_one_gt_self t))

/-- Exact Euclidean norm $\|\delta_{\bar{\theta}}(Z_t)\| = 1 - t / \sqrt{t^2 + 1} > 0$. -/
theorem norm_residualMap_socpNonattLimitParam_curve (t : ℝ) :
    ‖residualMap (admmMap socpCone3 1 1) socpNonattLimitParam (socpNonattCurve t)‖ =
      1 - t / √(t ^ 2 + 1) := by
  rw [residualMap_socpNonattLimitParam_curve, norm_smul,
    Real.norm_of_nonneg (one_sub_div_sqrt_pos t).le, norm_socpNonattPerturbDir, mul_one]

/-- Exact asymptotic limit $t^2 \|\delta_{\bar{\theta}}(Z_t)\| \to 1 / 2$ as $t \to \infty$. -/
theorem tendsto_mul_sq_norm_residualMap_socpNonattLimitParam_curve :
    Tendsto (fun t : ℝ ↦
      t ^ 2 * ‖residualMap (admmMap socpCone3 1 1) socpNonattLimitParam (socpNonattCurve t)‖)
      atTop (𝓝 (1 / 2)) := by
  let g : ℝ → ℝ := fun t ↦ √(1 + t⁻¹ ^ 2)
  have h0 : Tendsto (fun t : ℝ ↦ 1 + t⁻¹ ^ 2) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.pow 2)
    rwa [zero_pow two_ne_zero, add_zero] at h
  have hg_tend : Tendsto g atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp h0; rwa [Real.sqrt_one] at h
  have hden : Tendsto (fun t : ℝ ↦ g t * (g t + 1)) atTop (𝓝 2) := by
    have h := hg_tend.mul (hg_tend.add (tendsto_const_nhds (x := (1 : ℝ))))
    rwa [show (1 : ℝ) * (1 + 1) = 2 by norm_num] at h
  have hquot : Tendsto (fun t : ℝ ↦ (g t * (g t + 1))⁻¹) atTop (𝓝 (1 / 2)) := by
    rw [one_div]; exact hden.inv₀ two_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_residualMap_socpNonattLimitParam_curve, one_sub_div_sqrt_eq]
  have hrt : √(t ^ 2 + 1) = t * g t := by
    have hsq : t ^ 2 + 1 = t ^ 2 * (1 + t⁻¹ ^ 2) := by field_simp [ht.ne']
    rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hg_pos : 0 < g t := Real.sqrt_pos.mpr (by positivity)
  rw [hrt]; field_simp [ht.ne', hg_pos.ne', (by positivity : 0 < g t + 1).ne']

/-- Exact $\Theta(t^{-2})$ decay of $\|\delta_{\bar{\theta}}(Z_t)\|$ along $\mathcal{C}$. -/
theorem norm_residualMap_socpNonattLimitParam_curve_isTheta :
    (fun t : ℝ ↦ ‖residualMap (admmMap socpCone3 1 1) socpNonattLimitParam (socpNonattCurve t)‖)
      =Θ[atTop] (fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
  refine isTheta_of_tendsto_div_pos (c := 1 / 2) one_half_pos
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ Real.rpow_pos_of_pos ht (-2)) ?_
  refine tendsto_mul_sq_norm_residualMap_socpNonattLimitParam_curve.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_inv_eq_mul, mul_comm]

/-- Vanishing residual $\delta_{\bar{\theta}}(Z_t) \to 0$ along $\mathcal{C}$ as $t \to \infty$. -/
theorem tendsto_residualMap_socpNonattLimitParam_curve :
    Tendsto (fun t : ℝ ↦
      residualMap (admmMap socpCone3 1 1) socpNonattLimitParam (socpNonattCurve t))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using norm_residualMap_socpNonattLimitParam_curve_isTheta.1.trans_tendsto
    (tendsto_rpow_neg_atTop zero_lt_two)

/-- **Vanishing forward drift at `socpNonattLimitParam`**: $v_{\bar{\theta}} = 0$. -/
theorem forwardDrift_socpNonattLimitParam :
    forwardDrift (admmMetricOp 1) (admmMap socpCone3 1 1) socpNonattLimitParam = 0 := by
  have hM := isMetricOperator_admmMetricOp (θ := socpNonattLimitParam)
    isRowCoercive_socpThirdCoordOp zero_lt_one
  have hT := isMetricAveraged_admmMap socpCone3 1 (θ := socpNonattLimitParam)
    isRowCoercive_socpThirdCoordOp ⟨zero_lt_one, one_lt_two⟩
  have hconv := convex_closure_range_displacement_of_isMetricNonexpansive hM
    (IsMetricAveraged.isMetricNonexpansive hM hT)
  have h0_mem : (0 : SOCP3Space) ∈
      closure (Set.range (fun z ↦ admmMap socpCone3 1 1 socpNonattLimitParam z - z)) :=
    mem_closure_of_tendsto tendsto_residualMap_socpNonattLimitParam_curve
      (Eventually.of_forall fun t ↦ ⟨socpNonattCurve t, rfl⟩)
  have hdist := metricNorm_sub_metricProj_eq_metricInfDist hM ⟨0, h0_mem⟩ isClosed_closure hconv 0
  rw [metricInfDist_of_mem _ h0_mem, zero_sub, metricNorm_neg] at hdist
  exact (metricNorm_eq_zero_iff hM).mp hdist

/-- Empty shifted fixed-point set $V_{\bar{\theta}} = \emptyset$ at `socpNonattLimitParam`. -/
@[simp] theorem shiftedFixedSet_socpNonattLimitParam :
    shiftedFixedSet (admmMetricOp 1) (admmMap socpCone3 1 1) socpNonattLimitParam = ∅ := by
  ext z
  simp only [mem_shiftedFixedSet_iff, forwardDrift_socpNonattLimitParam,
    residualMap_eq_zero_iff_mem_fixedPoints, fixedPoints_admmMap_socpNonattLimitParam,
    Set.mem_empty_iff_false]

/-- **Exact $(0, \mathrm{inf})$ parameter tag at `socpNonattLimitParam`**. -/
theorem paramTag_socpNonattLimitParam :
    paramTag (admmMetricOp 1) (admmMap socpCone3 1 1) socpNonattLimitParam = (.zero, .inf) := by
  rw [Prod.ext_iff, fst_paramTag_eq_zero_iff, snd_paramTag_eq_inf_iff]
  refine ⟨forwardDrift_socpNonattLimitParam, ?_⟩; rw [forwardDrift_socpNonattLimitParam]
  rintro ⟨z, hz⟩
  have hmem := (residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mp hz
  rwa [fixedPoints_admmMap_socpNonattLimitParam] at hmem

/-- **Polyhedral closedness of the ADMM/sGS-ADMM residual range on any standard-form LP**. -/
theorem isClosed_range_residualMap_admmMap_nonnegOrthant (n : ℕ) {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (σ τ : ℝ) (θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y) :
    IsClosed (Set.range (residualMap (admmMap (ProperCone.nonnegOrthant (Fin n)) σ τ) θ)) := by
  let K := ProperCone.nonnegOrthant (Fin n)
  let sel (b : Fin n → Bool) : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun j ↦ if b j then u j else 0
      map_add' := fun u v ↦ by apply PiLp.ext; intro j; by_cases h : b j <;> simp [h]
      map_smul' := fun r u ↦ by apply PiLp.ext; intro j; by_cases h : b j <;> simp [h] }
  let zMap (sgn : Fin n → Bool) (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
    sel sgn u - sel (fun j ↦ !sgn j) u
  let LMap (sgn : Fin n → Bool) : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    -(rangeAdjProj θ.op).toLinearMap.comp (sel sgn) +
      τ • ((kerOpProj θ.op).toLinearMap.comp (sel (fun j ↦ !sgn j)))
  let cVec : EuclideanSpace ℝ (Fin n) :=
    rangeAdjProj θ.op (moorePenrose θ.op θ.rhs) - (τ * σ) • kerOpProj θ.op θ.cost
  have hpiece : ∀ (sgn : Fin n → Bool) {u : Fin n → ℝ}, (∀ j, 0 ≤ u j) →
      residualMap (admmMap K σ τ) θ (zMap sgn u) = LMap sgn u + cVec := by
    intro sgn u hu
    have hproj1 : K.proj (zMap sgn u) = sel sgn u := by
      apply PiLp.ext; intro j; rw [ProperCone.nonnegOrthant_proj_apply]
      dsimp only [zMap, sel, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      by_cases h : sgn j <;> simp [h, max_eq_left (hu j), max_eq_right (neg_nonpos.mpr (hu j))]
    have hproj2 : (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin n)))).proj
        (-(zMap sgn u)) = sel (fun j ↦ !sgn j) u := by
      rw [ProperCone.isSelfDual_nonnegOrthant (Fin n)]
      apply PiLp.ext; intro j; rw [ProperCone.nonnegOrthant_proj_apply]
      dsimp only [zMap, sel, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, Pi.neg_apply, Pi.sub_apply]
      by_cases h : sgn j <;> simp [h, max_eq_left (hu j), max_eq_right (neg_nonpos.mpr (hu j))]
    rw [residualMap_admmMap, hproj1, hproj2]; dsimp only [LMap, cVec]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_sub, map_add, map_neg, map_smul,
      smul_add, smul_neg, smul_smul]; abel
  have hrange : Set.range (residualMap (admmMap K σ τ) θ) =
      ⋃ sgn : Fin n → Bool,
        (fun w ↦ w + cVec) '' (LMap sgn '' {u : Fin n → ℝ | ∀ j, 0 ≤ u j}) := by
    ext y; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨sgn, _, ⟨u, hu, rfl⟩, hy⟩ ↦ hy ▸ ⟨zMap sgn u, hpiece sgn hu⟩⟩
    rintro ⟨z, rfl⟩
    let sgn : Fin n → Bool := fun j ↦ decide (0 ≤ z.ofLp j)
    let u : Fin n → ℝ := fun j ↦ |z.ofLp j|
    have hu : ∀ j, 0 ≤ u j := fun j ↦ abs_nonneg _
    have hz : zMap sgn u = z := by
      apply PiLp.ext; intro j
      dsimp only [zMap, sel, sgn, u, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      rcases le_or_gt 0 (z.ofLp j) with hj | hj
      · simp [hj, abs_of_nonneg hj]
      · simp [not_le.mpr hj, abs_of_neg hj]
    exact ⟨sgn, LMap sgn u, ⟨u, hu, rfl⟩, (hz ▸ hpiece sgn hu).symm⟩
  rw [hrange]
  exact isClosed_iUnion_of_finite fun sgn ↦
    ((Homeomorph.addRight cVec).isClosed_image).mpr (LinearMap.isClosed_image_nonneg (LMap sgn))

/-- **Impossibility of `.inf` attainment tags for ADMM/sGS-ADMM on standard-form LPs**. -/
theorem snd_paramTag_admmMap_nonnegOrthant_eq_fin (n : ℕ) {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (σ : ℝ) {κ τ : ℝ} {θ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y}
    (hθ : IsRowCoercive κ θ.op) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) :
    (paramTag (admmMetricOp τ) (admmMap (ProperCone.nonnegOrthant (Fin n)) σ τ) θ).2 = .fin := by
  let K := ProperCone.nonnegOrthant (Fin n); rw [snd_paramTag_eq_fin_iff]
  have hM := isMetricOperator_admmMetricOp hθ hτ.1
  have hT := isMetricAveraged_admmMap K σ hθ hτ
  have hR_eq : Set.range (fun z ↦ admmMap K σ τ θ z - z) =
      Set.range (residualMap (admmMap K σ τ) θ) :=
    congrArg Set.range (funext fun z ↦ (residualMap_apply _ _ z).symm)
  have hne : (closure (Set.range (fun z ↦ admmMap K σ τ θ z - z))).Nonempty :=
    ⟨_, subset_closure ⟨0, rfl⟩⟩
  have hconv := convex_closure_range_displacement_of_isMetricNonexpansive hM
    (IsMetricAveraged.isMetricNonexpansive hM hT)
  have hmem := metricProj_mem hM hne isClosed_closure hconv 0
  change forwardDrift (admmMetricOp τ) (admmMap K σ τ) θ ∈ _ at hmem
  rwa [hR_eq, (isClosed_range_residualMap_admmMap_nonnegOrthant n σ τ θ).closure_eq] at hmem

/-! ### 3. Center Parameter ($\varepsilon \in (0, 1)$): Unique KKT Point and Horizon Escape -/

/-- Dual optimal multiplier $\kappa_\varepsilon = \sqrt{2\varepsilon - \varepsilon^2}$. -/
noncomputable def socpNonattKappa (ε : ℝ) : ℝ := √(2 * ε - ε ^ 2)
/-- Definitional unfolding of `socpNonattKappa`. -/
theorem socpNonattKappa_def (ε : ℝ) : socpNonattKappa ε = √(2 * ε - ε ^ 2) := rfl

/-- Curve parameter $t^\star_\varepsilon = (1 - \varepsilon) / \kappa_\varepsilon$. -/
noncomputable def socpNonattTStar (ε : ℝ) : ℝ := (1 - ε) / socpNonattKappa ε
/-- Definitional unfolding of `socpNonattTStar`. -/
theorem socpNonattTStar_def (ε : ℝ) : socpNonattTStar ε = (1 - ε) / socpNonattKappa ε := rfl

/-- Strict positivity $\kappa_\varepsilon > 0$ for $\varepsilon \in (0, 1)$. -/
theorem socpNonattKappa_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : 0 < socpNonattKappa ε :=
  Real.sqrt_pos.mpr (by nlinarith [hε.1, hε.2])

/-- Square identity $\kappa_\varepsilon^2 = 2\varepsilon - \varepsilon^2$ on $(0, 1)$. -/
theorem sq_socpNonattKappa {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    socpNonattKappa ε ^ 2 = 2 * ε - ε ^ 2 :=
  Real.sq_sqrt (by nlinarith [hε.1, hε.2])

/-- Strict positivity $t^\star_\varepsilon > 0$ for $\varepsilon \in (0, 1)$. -/
theorem socpNonattTStar_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : 0 < socpNonattTStar ε :=
  div_pos (sub_pos.mpr hε.2) (socpNonattKappa_pos hε)

/-- Key algebraic identity $\sqrt{(t^\star_\varepsilon)^2 + 1} = \kappa_\varepsilon^{-1}$. -/
theorem sqrt_sq_socpNonattTStar_add_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    √(socpNonattTStar ε ^ 2 + 1) = (socpNonattKappa ε)⁻¹ := by
  have hκ := socpNonattKappa_pos hε
  have hpos : 0 < 2 * ε - ε ^ 2 := by nlinarith [hε.1, hε.2]
  have hsq : socpNonattTStar ε ^ 2 + 1 = 1 / (2 * ε - ε ^ 2) := by
    rw [socpNonattTStar_def, div_pow, sq_socpNonattKappa hε, div_add_one hpos.ne']
    congr 1; ring
  rw [hsq, one_div, ← sq_socpNonattKappa hε, Real.sqrt_inv, Real.sqrt_sq hκ.le]

/-- Ratio identity $t^\star_\varepsilon / \sqrt{(t^\star_\varepsilon)^2 + 1} = 1 - \varepsilon$. -/
theorem socpNonattTStar_div_sqrt {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    socpNonattTStar ε / √(socpNonattTStar ε ^ 2 + 1) = 1 - ε := by
  rw [sqrt_sq_socpNonattTStar_add_one hε, div_inv_eq_mul, socpNonattTStar_def,
    div_mul_cancel₀ _ (socpNonattKappa_pos hε).ne']

/-- **Exact singleton KKT set of `socpNonattCenterParam ε` for $\varepsilon \in (0, 1)$**. -/
theorem kktSet_socpNonattCenterParam {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    kktSet socpCone3 (socpNonattCenterParam ε) =
      {(socpNonattPrimalCurve (socpNonattTStar ε), socpNonattKappa ε,
        socpNonattSlackCurve (socpNonattTStar ε))} := by
  have hκ_pos := socpNonattKappa_pos hε
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  ext ⟨x, y, s⟩
  rw [mem_kktSet_iff, isKKTPoint_iff, ProperCone.innerDual_secondOrderCone, Set.mem_singleton_iff,
    Prod.mk.injEq, Prod.mk.injEq]
  dsimp only; rw [socpNonattCenterParam_op, socpNonattCenterParam_rhs, socpNonattCenterParam_cost]
  constructor
  · rintro ⟨hx3, hdual, hcompl, hxK, hsK⟩; rw [socpThirdCoordOp_apply] at hx3
    have hx_vec : x = socp3Vec x.fst (x.snd.ofLp 0) 1 := by conv_lhs => rw [← socp3Vec_eta x, hx3]
    have hs_vec : s = socp3Vec 1 (-(1 - ε)) (-y) := by
      rw [eq_sub_of_add_eq' hdual, socpNonattLimitCost_def, socpNonattPerturbDir_def,
        adjoint_socpThirdCoordOp_apply, socp3Vec_smul, socp3Vec_add, socp3Vec_sub]
      exact socp3Space_ext (by simp) (by simp; ring) (by simp)
    rw [hx_vec, socp3Vec_mem_socpCone3_iff_sq] at hxK
    rw [hs_vec, socp3Vec_mem_socpCone3_iff_sq] at hsK
    rw [hx_vec, hs_vec, inner_socp3Vec] at hcompl
    set x₁ := x.fst; set x₂ := x.snd.ofLp 0
    have hx₁_eq : x₁ = (1 - ε) * x₂ + y := by linarith
    have hlagrange : x₁ ^ 2 + ((1 - ε) - y * x₂) ^ 2 = ((1 - ε) ^ 2 + y ^ 2) * (x₂ ^ 2 + 1) := by
      rw [hx₁_eq]; ring
    have hmul_le : ((1 - ε) ^ 2 + y ^ 2) * (x₂ ^ 2 + 1) ≤ 1 * (x₂ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith [hsK.2]) (by positivity)
    have hx_tight : x₂ ^ 2 + 1 = x₁ ^ 2 := by nlinarith [hxK.2, sq_nonneg ((1 - ε) - y * x₂)]
    have hyx₂ : y * x₂ = 1 - ε := by
      have hsq0 : ((1 - ε) - y * x₂) ^ 2 ≤ 0 := by nlinarith [hxK.2]
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))]
    have hs_tight : (1 - ε) ^ 2 + y ^ 2 = 1 := by
      have hdiff0 : (1 - ((1 - ε) ^ 2 + y ^ 2)) * (x₂ ^ 2 + 1) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp hdiff0).resolve_right (by positivity)]
    have hy_ne : y ≠ 0 := fun hy0 ↦ by rw [hy0, zero_mul] at hyx₂; linarith
    have hy_pos : 0 < y := by
      have hx₁_pos : 0 < x₁ := by nlinarith [hxK.1, sq_nonneg x₂]
      have hy_x₁ : y * x₁ = 1 := by
        calc y * x₁ = (1 - ε) * (y * x₂) + y ^ 2 := by rw [hx₁_eq]; ring
          _ = 1 := by rw [hyx₂]; linarith
      nlinarith
    have hy_eq : y = socpNonattKappa ε :=
      (sq_eq_sq₀ hy_pos.le hκ_pos.le).mp (by rw [sq_socpNonattKappa hε]; linarith)
    have hx₂_eq : x₂ = socpNonattTStar ε := by
      rw [socpNonattTStar_def, ← hy_eq]; exact eq_div_of_mul_eq hy_ne (by linarith)
    have hx₁_sqrt : x₁ = √(socpNonattTStar ε ^ 2 + 1) := by
      rw [← hx₂_eq, hx_tight, Real.sqrt_sq hxK.1]
    refine ⟨by rw [hx_vec, socpNonattPrimalCurve_def, ← hx₁_sqrt, ← hx₂_eq], hy_eq, ?_⟩
    rw [hs_vec, socpNonattSlackCurve_def, hy_eq, sqrt_sq_socpNonattTStar_add_one hε,
      div_inv_eq_mul, socpNonattTStar_def]
    exact socp3Space_ext rfl (by simp; field_simp [hκ_pos.ne']; ring) (by simp)
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨(socpNonattPrimalCurve_mem_boundary _).2.2, ?_,
      inner_socpNonattPrimalCurve_slackCurve _, (socpNonattPrimalCurve_mem_boundary _).1,
      (socpNonattSlackCurve_mem_boundary _).1⟩
    rw [adjoint_socpThirdCoordOp_apply, socpNonattSlackCurve_def, socpNonattLimitCost_def,
      socpNonattPerturbDir_def, sqrt_sq_socpNonattTStar_add_one hε, div_inv_eq_mul,
      socpNonattTStar_def, socp3Vec_smul, socp3Vec_add, socp3Vec_add]
    exact socp3Space_ext (by simp) (by simp; field_simp [hκ_pos.ne']; ring) (by simp)

/-- KKT solvability of `socpNonattCenterParam ε` for every $\varepsilon \in (0, 1)$. -/
theorem socpNonattCenterParam_mem_kktDomain {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    socpNonattCenterParam ε ∈ kktDomain socpCone3 := by
  rw [mem_kktDomain_iff, kktSet_socpNonattCenterParam hε]; exact Set.singleton_nonempty _

/-- **Non-closedness of `kktDomain (Y := ℝ) socpCone3`**. -/
theorem not_isClosed_kktDomain_socpCone3 : ¬ IsClosed (kktDomain (Y := ℝ) socpCone3) := by
  intro hclosed
  have htend : Tendsto socpNonattCenterParam (𝓝[>] (0 : ℝ)) (𝓝 socpNonattLimitParam) := by
    simpa only [socpNonattCenterParam_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_socpNonattCenterParam.tendsto 0)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), socpNonattCenterParam ε ∈ kktDomain socpCone3 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ ↦
      socpNonattCenterParam_mem_kktDomain
  exact socpNonattLimitParam_notMem_kktDomain (hclosed.mem_of_tendsto htend hev)

/-- **Exact singleton ADMM fixed-point set $\{Z_{t^\star_\varepsilon}\}$ on $\mathcal{C}$**. -/
theorem fixedPoints_admmMap_socpNonattCenterParam {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    fixedPoints (admmMap socpCone3 1 1 (socpNonattCenterParam ε)) =
      {socpNonattCurve (socpNonattTStar ε)} := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap socpCone3
    (θ := socpNonattCenterParam ε) isRowCoercive_socpThirdCoordOp zero_lt_one one_ne_zero
  rw [← hbij.image_eq, kktSet_socpNonattCenterParam hε, Set.image_singleton, one_smul,
    ← socpNonattCurve_def]

/-- `socpNonattCenterParam` forms a valid `IsCenterFamily` on `socpNonattParamSet`. -/
theorem isCenterFamily_socpNonattCenterParam :
    IsCenterFamily socpCone3 socpNonattParamSet socpNonattLimitParam socpNonattCenterParam := by
  refine IsCenterFamily.of_isClosed isClosed_socpNonattParamSet ?_ ?_
  · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT one_half_pos) fun ε hε ↦
      ⟨⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩,
        socpNonattCenterParam_mem_kktDomain ⟨hε.1, hε.2.trans (by norm_num)⟩⟩
  · simpa only [socpNonattCenterParam_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_socpNonattCenterParam.tendsto 0)

/-- Parameter tag `(0, .fin)` along `socpNonattCenterParam ε` for $\varepsilon \in (0, 1)$. -/
theorem paramTag_socpNonattCenterParam {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    paramTag (admmMetricOp 1) (admmMap socpCone3 1 1) (socpNonattCenterParam ε) =
      (.zero, .fin) := by
  have hM := isMetricOperator_admmMetricOp (θ := socpNonattCenterParam ε)
    isRowCoercive_socpThirdCoordOp zero_lt_one
  have hT := isMetricAveraged_admmMap socpCone3 1 (θ := socpNonattCenterParam ε)
    isRowCoercive_socpThirdCoordOp ⟨zero_lt_one, one_lt_two⟩
  rw [paramTag_eq_zero_fin_iff, forwardDrift_apply,
    show residualMap (admmMap socpCone3 1 1) (socpNonattCenterParam ε) =
      fun z ↦ admmMap socpCone3 1 1 (socpNonattCenterParam ε) z - z from
      funext (residualMap_apply _ _),
    metricForwardDrift_eq_zero_and_mem_range_iff_fixedPoints_nonempty hM hT,
    fixedPoints_admmMap_socpNonattCenterParam hε]
  exact Set.singleton_nonempty _

/-- Exact `horizonNormInf` formula $D_\varepsilon = \|Z_{t^\star_\varepsilon}\|$. -/
theorem horizonNormInf_socpNonatt_eq {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam ε =
      ‖socpNonattCurve (socpNonattTStar ε)‖ := by
  rw [horizonNormInf_apply, fixedPoints_admmMap_socpNonattCenterParam hε, Set.image_singleton,
    csInf_singleton]

/-- Escape asymptotic $t^\star_\varepsilon \sqrt{\varepsilon} \to 1 / \sqrt{2}$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_socpNonattTStar_mul_sqrt :
    Tendsto (fun ε : ℝ ↦ socpNonattTStar ε * √ε) (𝓝[>] 0) (𝓝 (1 / √2)) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ (1 - ε) / √(2 - ε)) 0 :=
    ContinuousAt.div (continuous_const.sub continuous_id).continuousAt
      (Real.continuous_sqrt.continuousAt.comp (continuous_const.sub continuous_id).continuousAt)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 - 0)).ne'
  have htend : Tendsto (fun ε : ℝ ↦ (1 - ε) / √(2 - ε)) (𝓝[>] 0) (𝓝 (1 / √2)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [socpNonattTStar_def, socpNonattKappa_def, show 2 * ε - ε ^ 2 = ε * (2 - ε) by ring,
    Real.sqrt_mul hε.1.le]
  field_simp [(Real.sqrt_pos.mpr hε.1).ne',
    (Real.sqrt_pos.mpr (show 0 < 2 - ε by linarith [hε.2])).ne']

/-- Divergence $t^\star_\varepsilon \to \infty$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_socpNonattTStar_atTop : Tendsto socpNonattTStar (𝓝[>] 0) atTop := by
  have hprod := Filter.Tendsto.pos_mul_atTop (by positivity : (0 : ℝ) < 1 / √2)
    tendsto_socpNonattTStar_mul_sqrt tendsto_inv_sqrt_nhdsGT_zero
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with ε hε; field_simp [(Real.sqrt_pos.mpr hε).ne']

/-- Asymptotic norm ratio $\|Z_t\| / t \to \sqrt{2}$ along $\mathcal{C}$ as $t \to \infty$. -/
theorem tendsto_norm_socpNonattCurve_div :
    Tendsto (fun t : ℝ ↦ ‖socpNonattCurve t‖ / t) atTop (𝓝 √2) := by
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hr_inv : Tendsto (fun t : ℝ ↦ (√(t ^ 2 + 1))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hr := sqrt_sq_add_one_gt_self t
        exact ((inv_lt_inv₀ (ht.trans hr) ht).mpr hr).le) hinv
  have h1 : Tendsto (fun t : ℝ ↦ 1 + t⁻¹ ^ 2) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)
    rwa [zero_pow two_ne_zero, add_zero] at h
  have hc1 : Tendsto (fun t : ℝ ↦ √(1 + t⁻¹ ^ 2) - t⁻¹) atTop (𝓝 1) := by
    have h := ((Real.continuous_sqrt.tendsto 1).comp h1).sub hinv
    rwa [Real.sqrt_one, sub_zero] at h
  have hc2 : Tendsto (fun t : ℝ ↦ 1 + (√(t ^ 2 + 1))⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hr_inv; rwa [add_zero] at h
  have hc3 : Tendsto (fun t : ℝ ↦ t⁻¹ * (1 + (√(t ^ 2 + 1))⁻¹)) atTop (𝓝 0) := by
    have h := hinv.mul hc2; rwa [zero_mul] at h
  have hsq : Tendsto (fun t : ℝ ↦
      (√(1 + t⁻¹ ^ 2) - t⁻¹) ^ 2 + (1 + (√(t ^ 2 + 1))⁻¹) ^ 2 +
        (t⁻¹ * (1 + (√(t ^ 2 + 1))⁻¹)) ^ 2) atTop (𝓝 2) := by
    have h := ((hc1.pow 2).add (hc2.pow 2)).add (hc3.pow 2)
    rwa [show (1 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2 = 2 by norm_num] at h
  refine ((Real.continuous_sqrt.tendsto 2).comp hsq).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [Function.comp_def]
  have hr_pos : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hrt : t⁻¹ * √(t ^ 2 + 1) = √(1 + t⁻¹ ^ 2) := by
    have h := (show t ^ 2 + 1 = t ^ 2 * (1 + t⁻¹ ^ 2) by field_simp [ht.ne'])
    rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, inv_mul_cancel_left₀ ht.ne']
  have hvec : t⁻¹ • socpNonattCurve t = socp3Vec (√(1 + t⁻¹ ^ 2) - t⁻¹)
      (1 + (√(t ^ 2 + 1))⁻¹) (t⁻¹ * (1 + (√(t ^ 2 + 1))⁻¹)) := by
    rw [socpNonattCurve_eq_socp3Vec, socp3Vec_smul]
    exact socp3Space_ext (by simp only [socp3Vec_fst]; rw [mul_sub, mul_one, hrt])
      (by simp only [socp3Vec_snd_zero]; field_simp [ht.ne', hr_pos.ne'])
      (by simp only [socp3Vec_snd_one]; field_simp [ht.ne', hr_pos.ne'])
  rw [← norm_socp3Vec, ← hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    inv_mul_eq_div]

/-- **Escape asymptotic $D_\varepsilon \sqrt{\varepsilon} \to 1$ as $\varepsilon \downarrow 0$**
(and $D_\varepsilon / (\sqrt{2}\,t^\star_\varepsilon) \to 1$). -/
theorem tendsto_horizonNormInf_socpNonatt_mul_sqrt :
    Tendsto (fun ε : ℝ ↦
      horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam ε /
        (√2 * socpNonattTStar ε)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ ↦
      horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam ε * √ε)
      (𝓝[>] 0) (𝓝 1) := by
  have hratio := tendsto_norm_socpNonattCurve_div.comp tendsto_socpNonattTStar_atTop
  have hrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine ⟨?_, ?_⟩
  · have hdiv := hratio.div_const √2; rw [div_self hrt2] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; dsimp only [Function.comp_def]
    rw [horizonNormInf_socpNonatt_eq hε, div_div, mul_comm (socpNonattTStar ε) √2]
  · have hprod := hratio.mul tendsto_socpNonattTStar_mul_sqrt
    rw [mul_one_div_cancel hrt2] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; dsimp only [Function.comp_def]
    rw [horizonNormInf_socpNonatt_eq hε]; field_simp [(socpNonattTStar_pos hε).ne']

/-- Divergence $D_\varepsilon \to \infty$ of `horizonNormInf` as $\varepsilon \downarrow 0$. -/
theorem tendsto_horizonNormInf_socpNonatt_atTop :
    Tendsto (horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam) (𝓝[>] 0) atTop := by
  have hprod := Filter.Tendsto.pos_mul_atTop zero_lt_one
    tendsto_horizonNormInf_socpNonatt_mul_sqrt.2 tendsto_inv_sqrt_nhdsGT_zero
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with ε hε; field_simp [(Real.sqrt_pos.mpr hε).ne']

/-! ### 4. Horizon Seed $\mathcal{S}_\varepsilon = \{Z_{\lambda \varepsilon^{-1/2}}\}$, Exact
$\varepsilon^{3/2}$ Cancellation, and Escape-to-Horizon Ball Comparison -/

/-- Horizon curve parameter $t_\varepsilon = \lambda \varepsilon^{-1/2}$. -/
noncomputable def socpNonattSeedTime (lam ε : ℝ) : ℝ := lam * ε ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `socpNonattSeedTime`. -/
theorem socpNonattSeedTime_def (lam ε : ℝ) :
    socpNonattSeedTime lam ε = lam * ε ^ (-(1 / 2 : ℝ)) := rfl

private lemma socpNonattSeedTime_eq_div_sqrt (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    socpNonattSeedTime lam ε = lam / √ε := by
  rw [socpNonattSeedTime_def, Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Horizon singleton slow region $\mathcal{S}_\varepsilon = \{Z_{t_\varepsilon}\}$. -/
noncomputable def socpNonattRegion (lam ε : ℝ) : Set SOCP3Space :=
  {socpNonattCurve (socpNonattSeedTime lam ε)}

/-- Definitional unfolding of `socpNonattRegion`. -/
theorem socpNonattRegion_def (lam ε : ℝ) :
    socpNonattRegion lam ε = {socpNonattCurve (socpNonattSeedTime lam ε)} := rfl

/-- Membership characterization for `socpNonattRegion`. -/
@[simp, grind =] theorem mem_socpNonattRegion_iff {lam ε : ℝ} {z : SOCP3Space} :
    z ∈ socpNonattRegion lam ε ↔ z = socpNonattCurve (socpNonattSeedTime lam ε) := Iff.rfl

/-- Exact petal drift defect $\mu_\varepsilon = 1 - \lambda / \sqrt{\lambda^2 + \varepsilon}$. -/
noncomputable def socpNonattDriftDefect (lam ε : ℝ) : ℝ := 1 - lam / √(lam ^ 2 + ε)

/-- Definitional unfolding of `socpNonattDriftDefect`. -/
theorem socpNonattDriftDefect_def (lam ε : ℝ) :
    socpNonattDriftDefect lam ε = 1 - lam / √(lam ^ 2 + ε) := rfl

private lemma seedTime_div_sqrt_eq {lam ε : ℝ} (hε : 0 < ε) :
    socpNonattSeedTime lam ε / √(socpNonattSeedTime lam ε ^ 2 + 1) = lam / √(lam ^ 2 + ε) := by
  have hsq : (lam / √ε) ^ 2 + 1 = (lam ^ 2 + ε) / ε := by
    rw [div_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
  rw [socpNonattSeedTime_eq_div_sqrt lam hε, hsq, Real.sqrt_div (by positivity),
    div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hε).ne']

/-- **Exact petal drift defect and $\Theta(\varepsilon)$ scaling**:
$\mu_\varepsilon / \varepsilon \to 1 / (2 \lambda^2)$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_socpNonattDriftDefect_div {lam : ℝ} (hlam : 0 < lam) :
    (∀ ε > 0, ∀ z ∈ socpNonattRegion lam ε,
      ‖residualMap (admmMap socpCone3 1 1) socpNonattLimitParam z -
        forwardDrift (admmMetricOp 1) (admmMap socpCone3 1 1) socpNonattLimitParam‖ =
        socpNonattDriftDefect lam ε ∧ 0 < socpNonattDriftDefect lam ε) ∧
    Tendsto (fun ε : ℝ ↦ socpNonattDriftDefect lam ε / ε) (𝓝[>] 0) (𝓝 (1 / (2 * lam ^ 2))) ∧
    socpNonattDriftDefect lam =Θ[𝓝[>] (0 : ℝ)] id := by
  have hpt : ∀ ε > 0, ∀ z ∈ socpNonattRegion lam ε,
      ‖residualMap (admmMap socpCone3 1 1) socpNonattLimitParam z -
        forwardDrift (admmMetricOp 1) (admmMap socpCone3 1 1) socpNonattLimitParam‖ =
        socpNonattDriftDefect lam ε ∧ 0 < socpNonattDriftDefect lam ε := by
    intro ε hε z hz
    rw [mem_socpNonattRegion_iff.mp hz, forwardDrift_socpNonattLimitParam, sub_zero,
      norm_residualMap_socpNonattLimitParam_curve]
    have heq : 1 - socpNonattSeedTime lam ε / √(socpNonattSeedTime lam ε ^ 2 + 1) =
        socpNonattDriftDefect lam ε := by rw [seedTime_div_sqrt_eq hε, socpNonattDriftDefect_def]
    exact ⟨heq, heq ▸ one_sub_div_sqrt_pos _⟩
  have htend : Tendsto (fun ε : ℝ ↦ socpNonattDriftDefect lam ε / ε) (𝓝[>] 0)
      (𝓝 (1 / (2 * lam ^ 2))) := by
    let φ : ℝ → ℝ := fun ε ↦ (√(lam ^ 2 + ε) * (√(lam ^ 2 + ε) + lam))⁻¹
    have hs : ContinuousAt (fun ε : ℝ ↦ √(lam ^ 2 + ε)) 0 :=
      Real.continuous_sqrt.continuousAt.comp (continuous_const.add continuous_id).continuousAt
    have hcont : ContinuousAt φ 0 :=
      (hs.mul (hs.add continuousAt_const)).inv₀ (by
        dsimp only [Pi.mul_apply, Pi.add_apply]; rw [add_zero, Real.sqrt_sq hlam.le]; positivity)
    have hφ0 : φ 0 = 1 / (2 * lam ^ 2) := by
      simp only [φ, add_zero, Real.sqrt_sq hlam.le, one_div]; ring
    refine (hφ0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto).congr' ?_
    filter_upwards [eventually_pos_nhdsGT] with ε hε
    have hr_pos : 0 < √(lam ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : (√(lam ^ 2 + ε) - lam) * (√(lam ^ 2 + ε) + lam) = ε := by
      calc (√(lam ^ 2 + ε) - lam) * (√(lam ^ 2 + ε) + lam)
          = √(lam ^ 2 + ε) ^ 2 - lam ^ 2 := by ring
        _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [socpNonattDriftDefect_def]; dsimp only [φ]
    field_simp [hε.ne', hr_pos.ne', (by positivity : 0 < √(lam ^ 2 + ε) + lam).ne']; linarith
  exact ⟨hpt, htend, isTheta_of_tendsto_div_pos (by positivity) eventually_pos_nhdsGT htend⟩

private lemma norm_residualMap_socpNonattCenterParam_curve (ε s : ℝ) :
    ‖residualMap (admmMap socpCone3 1 1) (socpNonattCenterParam ε) (socpNonattCurve s)‖ =
      |(1 - s / √(s ^ 2 + 1)) - ε| := by
  have hsub := residualMap_socpNonattCenterParam_sub_limit ε (socpNonattCurve s)
  have heq : residualMap (admmMap socpCone3 1 1) (socpNonattCenterParam ε) (socpNonattCurve s) =
      ((1 - s / √(s ^ 2 + 1)) - ε) • socpNonattPerturbDir := by
    rw [← sub_add_cancel (residualMap (admmMap socpCone3 1 1) (socpNonattCenterParam ε) _)
      (residualMap (admmMap socpCone3 1 1) socpNonattLimitParam _), hsub,
      residualMap_socpNonattLimitParam_curve, neg_add_eq_sub, ← sub_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, norm_socpNonattPerturbDir, mul_one]

/-- Exact center residual norm $\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(Z_{t_\varepsilon})\| =
|\mu_\varepsilon - \varepsilon|$. -/
theorem norm_residualMap_socpNonattCenterParam_seed {lam ε : ℝ} (hε : 0 < ε) :
    ‖residualMap (admmMap socpCone3 1 1) (socpNonattCenterParam ε)
      (socpNonattCurve (socpNonattSeedTime lam ε))‖ =
      |socpNonattDriftDefect lam ε - ε| := by
  rw [norm_residualMap_socpNonattCenterParam_curve, seedTime_div_sqrt_eq hε,
    ← socpNonattDriftDefect_def]

private noncomputable def socpNonattChordDir (a b : ℝ) : SOCP3Space :=
  let ra := √(a ^ 2 + 1); let rb := √(b ^ 2 + 1)
  socp3Vec ((a + b) / (ra + rb)) (1 + (a + b) / (ra * rb * (a * rb + b * ra)))
    (-(a + b) / (ra * rb * (ra + rb)))

private lemma div_sqrt_sub_div_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / √(a ^ 2 + 1) - b / √(b ^ 2 + 1) =
      (a - b) * ((a + b) / (√(a ^ 2 + 1) * √(b ^ 2 + 1) *
        (a * √(b ^ 2 + 1) + b * √(a ^ 2 + 1)))) := by
  set ra := √(a ^ 2 + 1); set rb := √(b ^ 2 + 1)
  have hra : 0 < ra := Real.sqrt_pos.mpr (by positivity)
  have hrb : 0 < rb := Real.sqrt_pos.mpr (by positivity)
  have hprod : (a * rb - b * ra) * (a * rb + b * ra) = (a - b) * (a + b) := by
    calc (a * rb - b * ra) * (a * rb + b * ra) = a ^ 2 * rb ^ 2 - b ^ 2 * ra ^ 2 := by ring
      _ = a ^ 2 * (b ^ 2 + 1) - b ^ 2 * (a ^ 2 + 1) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = (a - b) * (a + b) := by ring
  field_simp [hra.ne', hrb.ne', (by positivity : 0 < a * rb + b * ra).ne']; linarith

private lemma socpNonattCurve_sub_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    socpNonattCurve a - socpNonattCurve b = (a - b) • socpNonattChordDir a b := by
  set ra := √(a ^ 2 + 1); set rb := √(b ^ 2 + 1)
  have hra : 0 < ra := Real.sqrt_pos.mpr (by positivity)
  have hrb : 0 < rb := Real.sqrt_pos.mpr (by positivity)
  have hrsum : 0 < ra + rb := by positivity
  have hrdiff : (ra - rb) * (ra + rb) = (a - b) * (a + b) := by
    calc (ra - rb) * (ra + rb) = ra ^ 2 - rb ^ 2 := by ring
      _ = (a ^ 2 + 1) - (b ^ 2 + 1) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = (a - b) * (a + b) := by ring
  have h1 : ra - rb = (a - b) * ((a + b) / (ra + rb)) := by field_simp [hrsum.ne']; linarith
  have h2 := div_sqrt_sub_div_sqrt ha hb
  rw [socpNonattCurve_eq_socp3Vec, socpNonattCurve_eq_socp3Vec, socp3Vec_sub,
    socpNonattChordDir, socp3Vec_smul]
  refine socp3Space_ext (by simp only [socp3Vec_fst]; linarith) ?_ ?_
  · simp only [socp3Vec_snd_zero]
    calc (a + a / ra) - (b + b / rb) = (a - b) + (a / ra - b / rb) := by ring
      _ = (a - b) * (1 + (a + b) / (ra * rb * (a * rb + b * ra))) := by rw [h2]; ring
  · simp only [socp3Vec_snd_one]
    have hinv : 1 / ra - 1 / rb = -(ra - rb) / (ra * rb) := by field_simp [hra.ne', hrb.ne']; ring
    rw [show (1 + 1 / ra) - (1 + 1 / rb) = 1 / ra - 1 / rb by ring, hinv, h1]
    field_simp [hra.ne', hrb.ne', hrsum.ne']; rfl

private lemma norm_socpNonattChordDir_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ ‖socpNonattChordDir a b‖ ∧
      |‖socpNonattChordDir a b‖ - √2| ≤ 2 / (min a b) ^ 2 := by
  set m := min a b; have hm_pos : 0 < m := lt_min ha hb
  set ra := √(a ^ 2 + 1); set rb := √(b ^ 2 + 1)
  have hra_ge_a : a ≤ ra := (sqrt_sq_add_one_gt_self a).le
  have hrb_ge_b : b ≤ rb := (sqrt_sq_add_one_gt_self b).le
  have hra_ge_1 : 1 ≤ ra := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have hrb_ge_1 : 1 ≤ rb := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  set g₁ := (a + b) / (ra + rb)
  set g₂ := 1 + (a + b) / (ra * rb * (a * rb + b * ra))
  set g₃ := -(a + b) / (ra * rb * (ra + rb))
  have hge1 : 1 ≤ ‖socpNonattChordDir a b‖ := by
    have hg₂_ge1 : 1 ≤ g₂ := le_add_of_nonneg_right (by positivity)
    have hsq1 : 1 ^ 2 ≤ ‖socpNonattChordDir a b‖ ^ 2 := by
      rw [socpNonattChordDir, norm_sq_socp3Vec]; nlinarith [sq_nonneg g₁, sq_nonneg g₃]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hsq1
  refine ⟨hge1, ?_⟩; set q := (m ^ 2)⁻¹
  have hg₁_le1 : g₁ ≤ 1 := (div_le_one (by positivity)).mpr (add_le_add hra_ge_a hrb_ge_b)
  have hg₁_gap : 1 - g₁ ≤ (1 / 2) * q := by
    have hda : ra - a ≤ (2 * m)⁻¹ := by
      rw [sqrt_sq_add_one_sub_eq_inv]
      exact inv_anti₀ (by positivity) (by linarith [min_le_left a b])
    have hdb : rb - b ≤ (2 * m)⁻¹ := by
      rw [sqrt_sq_add_one_sub_eq_inv]
      exact inv_anti₀ (by positivity) (by linarith [min_le_right a b])
    have hnum : (ra + rb) - (a + b) ≤ m⁻¹ := by
      have : (2 * m)⁻¹ + (2 * m)⁻¹ = m⁻¹ := by field_simp [hm_pos.ne']; ring
      linarith
    calc 1 - g₁ = ((ra + rb) - (a + b)) / (ra + rb) := one_sub_div (by positivity)
      _ ≤ m⁻¹ / (ra + rb) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ m⁻¹ / (2 * m) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by linarith [min_le_left a b, min_le_right a b])
      _ = (1 / 2) * q := by dsimp only [q]; field_simp [hm_pos.ne']
  have hprod_ge : m ^ 2 ≤ ra * rb :=
    (sq m).trans_le <| (mul_le_mul (min_le_left a b) (min_le_right a b) hm_pos.le ha.le).trans
      (mul_le_mul hra_ge_a hrb_ge_b hb.le (by positivity))
  have hg₂_gap : g₂ - 1 ≤ q := by
    have hden : m ^ 2 * (a + b) ≤ ra * rb * (a * rb + b * ra) :=
      mul_le_mul hprod_ge (by nlinarith) (by positivity) (by positivity)
    dsimp only [g₂, q]; rw [add_sub_cancel_left]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
      (by field_simp [(by positivity : 0 < a + b).ne', hm_pos.ne'])
  have hg₃_abs : |g₃| ≤ q := by
    have hden : m ^ 2 * (a + b) ≤ ra * rb * (ra + rb) :=
      mul_le_mul hprod_ge (add_le_add hra_ge_a hrb_ge_b) (by positivity) (by positivity)
    dsimp only [g₃, q]; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
      (by field_simp [(by positivity : 0 < a + b).ne', hm_pos.ne'])
  let u₀ : SOCP3Space := socp3Vec 1 1 0
  have hu₀ : ‖u₀‖ = √2 := by rw [norm_socp3Vec]; norm_num
  have hdiff_sq : ‖socpNonattChordDir a b - u₀‖ ^ 2 ≤ (2 * q) ^ 2 := by
    rw [socpNonattChordDir, socp3Vec_sub, norm_sq_socp3Vec, sub_zero]
    have hs1 : (g₁ - 1) ^ 2 ≤ ((1 / 2) * q) ^ 2 := by nlinarith
    have hs2 : (g₂ - 1) ^ 2 ≤ q ^ 2 := by
      have : 0 ≤ g₂ - 1 := by dsimp only [g₂]; rw [add_sub_cancel_left]; positivity
      nlinarith
    have hs3 : g₃ ^ 2 ≤ q ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg g₃]
    nlinarith [sq_nonneg q]
  have hdiff_le : ‖socpNonattChordDir a b - u₀‖ ≤ 2 / m ^ 2 := by
    rw [div_eq_mul_inv]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiff_sq
  have ht1 := norm_add_le (socpNonattChordDir a b - u₀) u₀
  have ht2 := norm_add_le (u₀ - socpNonattChordDir a b) (socpNonattChordDir a b)
  rw [sub_add_cancel] at ht1 ht2; rw [norm_sub_rev] at ht2
  rw [← hu₀, abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Uniform chord-length asymptotic along $\mathcal{C}$**: $|a - b| \le \|Z_a - Z_b\|$ and
$|\|Z_a - Z_b\| - \sqrt{2}\,|a - b|| \le 2\,|a - b| / \min(a, b)^2$. -/
theorem norm_socpNonattCurve_sub_approx {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ ‖socpNonattCurve a - socpNonattCurve b‖ ∧
      |‖socpNonattCurve a - socpNonattCurve b‖ - √2 * (|a - b|)| ≤
        2 * |a - b| / (min a b) ^ 2 := by
  obtain ⟨hge1, hgap⟩ := norm_socpNonattChordDir_bounds ha hb
  rw [socpNonattCurve_sub_eq ha hb, norm_smul, Real.norm_eq_abs]
  refine ⟨le_mul_of_one_le_right (abs_nonneg _) hge1, ?_⟩
  rw [show |a - b| * ‖socpNonattChordDir a b‖ - √2 * |a - b| =
    |a - b| * (‖socpNonattChordDir a b‖ - √2) by ring, abs_mul, abs_of_nonneg (abs_nonneg _),
    show 2 * |a - b| / (min a b) ^ 2 = |a - b| * (2 / (min a b) ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left hgap (abs_nonneg _)

private lemma tendsto_norm_socpNonattChordDir {α : Type*} {l : Filter α} {a b : α → ℝ}
    (ha : Tendsto a l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun x ↦ ‖socpNonattChordDir (a x) (b x)‖) l (𝓝 √2) := by
  have hmin : Tendsto (fun x ↦ min (a x) (b x)) l atTop :=
    tendsto_atTop.mpr fun M ↦ ((ha.eventually (eventually_ge_atTop M)).and
      (hb.eventually (eventually_ge_atTop M))).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2
  have hmaj : Tendsto (fun x ↦ 2 / (min (a x) (b x)) ^ 2) l (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp hmin).pow 2; norm_num at h0
    simpa [div_eq_mul_inv, inv_pow] using h0.const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [ha.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_gt_atTop 0)] with x hax hbx
  rw [Real.norm_eq_abs]; exact (norm_socpNonattChordDir_bounds hax hbx).2

private lemma eventually_socpNonattSeedTime_ne_tStar {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), socpNonattSeedTime lam ε ≠ socpNonattTStar ε := by
  by_cases h : lam = 1 / √2
  · subst h; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε heq
    have ht_sq : socpNonattSeedTime (1 / √2) ε ^ 2 = 1 / (2 * ε) := by
      rw [socpNonattSeedTime_eq_div_sqrt _ hε.1, div_pow, div_pow, one_pow,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt hε.1.le, div_div]
    have hts_sq : socpNonattTStar ε ^ 2 = (1 - ε) ^ 2 / (2 * ε - ε ^ 2) := by
      rw [socpNonattTStar_def, div_pow, sq_socpNonattKappa hε]
    have heq_sq : 1 / (2 * ε) = (1 - ε) ^ 2 / (2 * ε - ε ^ 2) := by rw [← ht_sq, ← hts_sq, heq]
    have hcross := (div_eq_div_iff (by linarith [hε.1] : 2 * ε ≠ 0)
      (by nlinarith [hε.1, hε.2] : 2 * ε - ε ^ 2 ≠ 0)).mp heq_sq
    nlinarith [hε.1, hε.2]
  · have hδ : 0 < |lam - 1 / √2| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
    have hev := tendsto_socpNonattTStar_mul_sqrt.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [eventually_pos_nhdsGT, hev] with ε hε hdist heq
    have hdist' : |socpNonattTStar ε * √ε - 1 / √2| < |lam - 1 / √2| / 2 := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hdist
    have hmul : socpNonattSeedTime lam ε * √ε = lam := by
      rw [socpNonattSeedTime_eq_div_sqrt lam hε, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hε).ne']
    rw [← heq, hmul] at hdist'; linarith

private lemma vanishingModulus_socpNonattRegion_formula {lam ε : ℝ} (hlam : 0 < lam)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hne : socpNonattSeedTime lam ε ≠ socpNonattTStar ε) :
    let t := socpNonattSeedTime lam ε; let ts := socpNonattTStar ε
    vanishingModulus (admmMap socpCone3 1 1) socpNonattCenterParam (socpNonattRegion lam) ε =
      (t + ts) / (√(t ^ 2 + 1) * √(ts ^ 2 + 1) *
        (t * √(ts ^ 2 + 1) + ts * √(t ^ 2 + 1)) * ‖socpNonattChordDir t ts‖) := by
  intro t ts
  have ht : 0 < t := by
    dsimp only [t]; rw [socpNonattSeedTime_eq_div_sqrt lam hε.1]
    exact div_pos hlam (Real.sqrt_pos.mpr hε.1)
  have hts : 0 < ts := socpNonattTStar_pos hε
  have hsub_ne : |t - ts| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [vanishingModulus_apply, srRatioSet_def, socpNonattRegion_def, Set.image_singleton,
    csSup_singleton, fixedPoints_admmMap_socpNonattCenterParam hε, Metric.infDist_singleton,
    dist_eq_norm, norm_residualMap_socpNonattCenterParam_seed hε.1]
  change |socpNonattDriftDefect lam ε - ε| / ‖socpNonattCurve t - socpNonattCurve ts‖ = _
  rw [socpNonattCurve_sub_eq ht hts, norm_smul, Real.norm_eq_abs]
  have hnum_eq : socpNonattDriftDefect lam ε - ε =
      -(t - ts) * ((t + ts) / (√(t ^ 2 + 1) * √(ts ^ 2 + 1) *
        (t * √(ts ^ 2 + 1) + ts * √(t ^ 2 + 1)))) := by
    have h1 : socpNonattDriftDefect lam ε = 1 - t / √(t ^ 2 + 1) := by
      dsimp only [t]; rw [seedTime_div_sqrt_eq hε.1, socpNonattDriftDefect_def]
    have h2 : ε = 1 - ts / √(ts ^ 2 + 1) := by
      dsimp only [ts]; linarith [socpNonattTStar_div_sqrt hε]
    rw [h1, h2, show (1 - t / √(t ^ 2 + 1)) - (1 - ts / √(ts ^ 2 + 1)) =
      -(t / √(t ^ 2 + 1) - ts / √(ts ^ 2 + 1)) by ring, div_sqrt_sub_div_sqrt ht hts, neg_mul]
  have hpos_fac : 0 < (t + ts) / (√(t ^ 2 + 1) * √(ts ^ 2 + 1) *
      (t * √(ts ^ 2 + 1) + ts * √(t ^ 2 + 1))) := by positivity
  rw [hnum_eq, abs_mul, abs_neg, abs_of_pos hpos_fac, mul_div_mul_left _ _ hsub_ne, div_div]

/-- **Exact asymptotic limit of $\rho_\varepsilon / \varepsilon^{3/2}$ for ALL $\lambda > 0$**:
$\rho_\varepsilon / \varepsilon^{3/2} \to (\lambda + 1/\sqrt{2}) / (\sqrt{2}\lambda^2)$. -/
theorem tendsto_vanishingModulus_socpNonattRegion_div_rpow {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦
      vanishingModulus (admmMap socpCone3 1 1) socpNonattCenterParam (socpNonattRegion lam) ε /
        ε ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 ((lam + 1 / √2) / (√2 * lam ^ 2))) := by
  have ht_atTop : Tendsto (socpNonattSeedTime lam) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_sqrt_nhdsGT_zero.const_mul_atTop hlam).congr' ?_
    filter_upwards [eventually_pos_nhdsGT] with ε hε
    rw [socpNonattSeedTime_eq_div_sqrt lam hε, div_eq_mul_inv]
  have hchord_lim := tendsto_norm_socpNonattChordDir ht_atTop tendsto_socpNonattTStar_atTop
  have hl1 : Tendsto (fun ε : ℝ ↦ √(lam ^ 2 + ε)) (𝓝[>] 0) (𝓝 lam) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ √(lam ^ 2 + ε)) 0 :=
      Real.continuous_sqrt.continuousAt.comp (continuous_const.add continuous_id).continuousAt
    simpa [Real.sqrt_sq hlam.le] using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  have hl2 : Tendsto (fun ε : ℝ ↦ (√(2 - ε))⁻¹) (𝓝[>] 0) (𝓝 (1 / √2)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (√(2 - ε))⁻¹) 0 :=
      (Real.continuous_sqrt.continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt).inv₀
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 - 0)).ne'
    simpa [one_div] using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  have hnum_lim := (tendsto_const_nhds (x := lam)).add tendsto_socpNonattTStar_mul_sqrt
  have hden_lim : Tendsto (fun ε : ℝ ↦
      √(lam ^ 2 + ε) * (√(2 - ε))⁻¹ *
        (lam * (√(2 - ε))⁻¹ + (socpNonattTStar ε * √ε) * √(lam ^ 2 + ε)) *
        ‖socpNonattChordDir (socpNonattSeedTime lam ε) (socpNonattTStar ε)‖)
      (𝓝[>] 0) (𝓝 (√2 * lam ^ 2)) := by
    have hraw := (((hl1.mul hl2).mul
      (((tendsto_const_nhds (x := lam)).mul hl2).add
        (tendsto_socpNonattTStar_mul_sqrt.mul hl1))).mul hchord_lim)
    have hval : lam * (1 / √2) * (lam * (1 / √2) + (1 / √2) * lam) * √2 = √2 * lam ^ 2 := by
      calc lam * (1 / √2) * (lam * (1 / √2) + (1 / √2) * lam) * √2
          = lam ^ 2 * (2 / (√2 ^ 2)) * √2 := by ring
        _ = √2 * lam ^ 2 := by rw [Real.sq_sqrt zero_le_two, div_self two_ne_zero]; ring
    rwa [hval] at hraw
  refine (hnum_lim.div hden_lim (by positivity)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_socpNonattSeedTime_ne_tStar hlam]
    with ε hε hne
  dsimp only [Pi.div_apply]; rw [vanishingModulus_socpNonattRegion_formula hlam hε hne]
  set t := socpNonattSeedTime lam ε; set ts := socpNonattTStar ε
  have hε_pos : 0 < ε := hε.1; have hs_pos : 0 < √ε := Real.sqrt_pos.mpr hε_pos
  have ht_mul : t * √ε = lam := by
    dsimp only [t]; rw [socpNonattSeedTime_eq_div_sqrt lam hε_pos, div_mul_cancel₀ _ hs_pos.ne']
  have hrt_mul : √(t ^ 2 + 1) * √ε = √(lam ^ 2 + ε) := by
    dsimp only [t]; rw [socpNonattSeedTime_eq_div_sqrt lam hε_pos]
    have hsq : (lam / √ε) ^ 2 + 1 = (lam ^ 2 + ε) / ε := by
      rw [div_pow, Real.sq_sqrt hε_pos.le]; field_simp [hε_pos.ne']
    rw [hsq, Real.sqrt_div (by positivity), div_mul_cancel₀ _ hs_pos.ne']
  have hrts_mul : √(ts ^ 2 + 1) * √ε = (√(2 - ε))⁻¹ := by
    dsimp only [ts]
    rw [sqrt_sq_socpNonattTStar_add_one hε, socpNonattKappa_def,
      show 2 * ε - ε ^ 2 = ε * (2 - ε) by ring, Real.sqrt_mul hε_pos.le, mul_inv]
    field_simp [hs_pos.ne', (Real.sqrt_pos.mpr (show 0 < 2 - ε by linarith [hε.2])).ne']
  have hrpow32 : ε ^ (3 / 2 : ℝ) = √ε ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hε_pos 1 (1 / 2), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    calc ε * √ε = √ε ^ 2 * √ε := by rw [Real.sq_sqrt hε_pos.le]
      _ = √ε ^ 3 := by ring
  have hnum_id : lam + ts * √ε = (t + ts) * √ε := by rw [add_mul, ht_mul]
  have hden_id : √(lam ^ 2 + ε) * (√(2 - ε))⁻¹ *
      (lam * (√(2 - ε))⁻¹ + (ts * √ε) * √(lam ^ 2 + ε)) * ‖socpNonattChordDir t ts‖ =
      (√(t ^ 2 + 1) * √(ts ^ 2 + 1) *
        (t * √(ts ^ 2 + 1) + ts * √(t ^ 2 + 1)) * ‖socpNonattChordDir t ts‖) * √ε ^ 4 := by
    rw [← hrt_mul, ← hrts_mul, ← ht_mul]; ring
  rw [hrpow32, hnum_id, hden_id]
  set D := √(t ^ 2 + 1) * √(ts ^ 2 + 1) *
    (t * √(ts ^ 2 + 1) + ts * √(t ^ 2 + 1)) * ‖socpNonattChordDir t ts‖
  calc (t + ts) * √ε / (D * √ε ^ 4)
      = (√ε * (t + ts)) / (√ε * (D * √ε ^ 3)) := by ring_nf
    _ = (t + ts) / D / √ε ^ 3 := by rw [mul_div_mul_left _ _ hs_pos.ne', div_div]

/-- **`socpNonattRegion lam` is an afterimage slow region family for every $\lambda > 0$**. -/
theorem isAfterimageSlowRegionFamily_socpNonattRegion {lam : ℝ} (hlam : 0 < lam) :
    IsAfterimageSlowRegionFamily (admmMetricOp 1) (admmMap socpCone3 1 1)
      socpNonattCenterParam (fun _ ↦ socpNonattLimitParam) (socpNonattRegion lam) := by
  have hSR : IsSlowRegionFamily (admmMap socpCone3 1 1) socpNonattCenterParam
      (socpNonattRegion lam) := by
    refine ⟨?_, Eventually.of_forall fun ε ↦ ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_socpNonattSeedTime_ne_tStar hlam]
        with ε hε hne
      rw [socpNonattRegion_def, fixedPoints_admmMap_socpNonattCenterParam hε]
      refine ⟨Set.singleton_nonempty _, Set.disjoint_singleton.mpr fun heq ↦ ?_⟩
      have ht : 0 < socpNonattSeedTime lam ε := by
        rw [socpNonattSeedTime_eq_div_sqrt lam hε.1]
        exact div_pos hlam (Real.sqrt_pos.mpr hε.1)
      have hle := (norm_socpNonattCurve_sub_approx ht (socpNonattTStar_pos hε)).1
      rw [heq, sub_self, norm_zero] at hle; exact hne (sub_eq_zero.mp (abs_nonpos_iff.mp hle))
    · rw [srRatioSet_def, socpNonattRegion_def, Set.image_singleton]; exact bddAbove_singleton
    · have hmul := (tendsto_vanishingModulus_socpNonattRegion_div_rpow hlam).mul
        (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 3 / 2))
      rw [mul_zero] at hmul; refine hmul.congr' ?_
      filter_upwards [eventually_pos_nhdsGT] with ε hε
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε (3 / 2)).ne'
  obtain ⟨hpt, htend_div, -⟩ := tendsto_socpNonattDriftDefect_div hlam
  have hμ0 : Tendsto (socpNonattDriftDefect lam) (𝓝[>] 0) (𝓝 0) := by
    have hmul := htend_div.mul (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt)
    rw [id_eq, mul_zero] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_pos_nhdsGT] with ε hε; exact div_mul_cancel₀ _ hε.ne'
  refine ⟨hSR, socpNonattDriftDefect lam, ?_, hμ0, ?_⟩
  · filter_upwards [eventually_pos_nhdsGT] with ε hε
    exact (hpt ε hε _ (Set.mem_singleton _)).2.le
  · filter_upwards [eventually_pos_nhdsGT] with ε hε z hz; exact (hpt ε hε z hz).1.le

/-- **Exact $\Theta(\varepsilon^{3/2})$ vanishing modulus on `socpNonattRegion lam`**. -/
theorem vanishingModulus_socpNonattRegion_isTheta {lam : ℝ} (hlam : 0 < lam) :
    vanishingModulus (admmMap socpCone3 1 1) socpNonattCenterParam (socpNonattRegion lam)
      =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (3 / 2 : ℝ)) :=
  isTheta_of_tendsto_div_pos (by positivity)
    (eventually_pos_nhdsGT.mono fun _ hε ↦ Real.rpow_pos_of_pos hε (3 / 2))
    (tendsto_vanishingModulus_socpNonattRegion_div_rpow hlam)

/-- **$\Theta(\varepsilon^{-3/2})$ persistence horizon on `socpNonattRegion lam`**. -/
theorem persistenceSteps_socpNonattRegion_isTheta {lam β : ℝ} (hlam : 0 < lam)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let ρ := vanishingModulus (admmMap socpCone3 1 1) socpNonattCenterParam (socpNonattRegion lam)
    Tendsto (persistenceSteps 1 1 β ρ) (𝓝[>] (0 : ℝ)) atTop ∧
      (fun ε ↦ (persistenceSteps 1 1 β ρ ε : ℝ))
        =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (-(3 / 2 : ℝ))) := by
  intro ρ; obtain ⟨L_U, hAss⟩ := standingAssumptions_socpNonatt
  have hASR := isAfterimageSlowRegionFamily_socpNonattRegion hlam
  refine ⟨tendsto_persistenceSteps_atTop hAss isCenterFamily_socpNonattCenterParam
    hASR.isSlowRegionFamily hβ, ?_⟩
  set c_lam := (lam + 1 / √2) / (√2 * lam ^ 2)
  have hc_pos : 0 < c_lam := by positivity
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  let u : ℝ → ℝ := fun ε ↦ (1 - β) * √((1 : ℝ) / 1) * (ρ ε)⁻¹
  have hu_ratio : Tendsto (fun ε ↦ u ε / ε ^ (-(3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 ((1 - β) / c_lam)) := by
    have hdiv := (tendsto_const_nhds (x := 1 - β)).div
      (tendsto_vanishingModulus_socpNonattRegion_div_rpow hlam) hc_pos.ne'
    refine hdiv.congr' ?_; filter_upwards [eventually_pos_nhdsGT] with ε hε
    dsimp only [Pi.div_apply, u, ρ]
    rw [div_self one_ne_zero, Real.sqrt_one, mul_one, Real.rpow_neg hε.le]
    field_simp [(Real.rpow_pos_of_pos hε (3 / 2)).ne']
  have hu_atTop : Tendsto u (𝓝[>] 0) atTop := by
    have hprod := Filter.Tendsto.pos_mul_atTop (div_pos h1β hc_pos) hu_ratio
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (0 : ℝ) < 3 / 2))
    refine hprod.congr' ?_; filter_upwards [eventually_pos_nhdsGT] with ε hε
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε (-(3 / 2))).ne'
  have hlow : Tendsto (fun ε ↦ 1 - (u ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hu_atTop)
    rwa [sub_zero] at h
  have hfloor_ratio : Tendsto (fun ε ↦ (persistenceSteps 1 1 β ρ ε : ℝ) / u ε)
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hu_atTop.eventually (eventually_gt_atTop 1)] with ε hu1
      have hu0 : 0 < u ε := zero_lt_one.trans hu1
      have hlt := (Nat.lt_floor_add_one (u ε)).le; rw [persistenceSteps_apply]
      calc 1 - (u ε)⁻¹ = (u ε - 1) / u ε := by field_simp [hu0.ne']
        _ ≤ (⌊u ε⌋₊ : ℝ) / u ε := div_le_div_of_nonneg_right (by linarith) hu0.le
    · filter_upwards [hu_atTop.eventually (eventually_gt_atTop 0)] with ε hu0
      rw [persistenceSteps_apply]; exact (div_le_one hu0).mpr (Nat.floor_le hu0.le)
  have hlim : Tendsto (fun ε ↦ (persistenceSteps 1 1 β ρ ε : ℝ) / ε ^ (-(3 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 ((1 - β) / c_lam)) := by
    have hprod := hfloor_ratio.mul hu_ratio; rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hu_atTop.eventually (eventually_gt_atTop 0)] with ε hu0; field_simp [hu0.ne']
  exact isTheta_of_tendsto_div_pos (div_pos h1β hc_pos)
    (eventually_pos_nhdsGT.mono fun _ hε ↦ Real.rpow_pos_of_pos hε (-(3 / 2))) hlim

/-- **Instantiation of `isAfterimageSlowRegionFamily_escapeToHorizon` (`escapeRegion`)** yielding
$\rho_\varepsilon = O(\varepsilon^{1/2})$. -/
theorem isAfterimageSlowRegionFamily_socpNonatt_escapeRegion {γ : ℝ} {ν : ℝ → ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hν_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ν ε)
    (hν_tend : Tendsto ν (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let S_esc := escapeRegion (admmMetricOp 1) (admmMap socpCone3 1 1)
      socpNonattLimitParam socpNonattCenterParam γ ν
    IsAfterimageSlowRegionFamily (admmMetricOp 1) (admmMap socpCone3 1 1)
        socpNonattCenterParam (fun _ ↦ socpNonattLimitParam) S_esc ∧
      vanishingModulus (admmMap socpCone3 1 1) socpNonattCenterParam S_esc
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (1 / 2 : ℝ)) := by
  intro S_esc; obtain ⟨L_U, hAss⟩ := standingAssumptions_socpNonatt
  obtain ⟨hASR, hBigO⟩ := isAfterimageSlowRegionFamily_escapeToHorizon hAss
    isCenterFamily_socpNonattCenterParam tendsto_horizonNormInf_socpNonatt_atTop hγ hν_nn hν_tend
  refine ⟨hASR, hBigO.trans ?_⟩
  set D := horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam
  have h1 : Tendsto (fun ε : ℝ ↦ (D ε)⁻¹ / ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_horizonNormInf_socpNonatt_mul_sqrt.2.inv₀ one_ne_zero; rw [inv_one] at h
    refine h.congr' ?_; filter_upwards [eventually_pos_nhdsGT] with ε _
    rw [← Real.sqrt_eq_rpow, mul_inv, ← div_eq_mul_inv]
  have h2 : Tendsto (fun ε : ℝ ↦ (D ε ^ (γ - 1) * ‖socpNonattCenterParam ε -
      socpNonattLimitParam‖) / ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hD_rpow : Tendsto (fun ε : ℝ ↦ (D ε * √ε) ^ (γ - 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_horizonNormInf_socpNonatt_mul_sqrt.2.rpow_const (p := γ - 1)
        (Or.inl one_ne_zero)
    have hprod := hD_rpow.mul (tendsto_rpow_nhdsGT_zero (by linarith [hγ.2] : 0 < (2 - γ) / 2))
    rw [one_mul] at hprod; refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      tendsto_horizonNormInf_socpNonatt_atTop.eventually (eventually_gt_atTop 0)] with ε hε hD_pos
    rw [norm_socpNonattCenterParam_sub_limit, abs_of_pos hε.1,
      Real.mul_rpow hD_pos.le (Real.sqrt_nonneg ε), Real.sqrt_eq_rpow, ← Real.rpow_mul hε.1.le]
    have hexp_eq : ε ^ (1 / 2 * (γ - 1)) * ε ^ ((2 - γ) / 2) = ε / ε ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hε.1, show 1 / 2 * (γ - 1) + (2 - γ) / 2 = 1 - 1 / 2 by ring,
        Real.rpow_sub hε.1, Real.rpow_one]
    rw [mul_assoc, hexp_eq, mul_div_assoc]
  have hsum : Tendsto (fun ε : ℝ ↦
      ((D ε)⁻¹ + D ε ^ (γ - 1) * ‖socpNonattCenterParam ε - socpNonattLimitParam‖) /
        ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h := h1.add h2; rw [add_zero] at h; exact h.congr fun _ ↦ (add_div _ _ _).symm
  exact (isTheta_of_tendsto_div_pos zero_lt_one
    (eventually_pos_nhdsGT.mono fun _ hε ↦ Real.rpow_pos_of_pos hε (1 / 2)) hsum).1

/-- Ball-confined seed $\mathcal{S}_\varepsilon^{\mathrm{ball}}(\gamma, \lambda) =
\{Z_{\lambda \varepsilon^{-\gamma / 2}}\}$. -/
noncomputable def socpNonattBallSeed (γ lam ε : ℝ) : Set SOCP3Space :=
  {socpNonattCurve (lam * ε ^ (-γ / 2))}
/-- Definitional unfolding of `socpNonattBallSeed`. -/
theorem socpNonattBallSeed_def (γ lam ε : ℝ) :
    socpNonattBallSeed γ lam ε = {socpNonattCurve (lam * ε ^ (-γ / 2))} := rfl

/-- **Ball-confined $\Theta(\varepsilon^{\gamma + 1/2})$ scaling** inside
$\overline{B}(0, D_\varepsilon^\gamma)$ for $\gamma \in (0, 1)$, $\lambda \in (0, 1/\sqrt{2})$. -/
theorem vanishingModulus_socpNonattBallSeed_isTheta {γ lam : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / √2)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), socpNonattBallSeed γ lam ε ⊆
      Metric.closedBall (0 : SOCP3Space)
        (horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam ε ^ γ)) ∧
    vanishingModulus (admmMap socpCone3 1 1) socpNonattCenterParam (socpNonattBallSeed γ lam)
      =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (γ + 1 / 2)) := by
  have hlam_pos : 0 < lam := hlam.1
  let t : ℝ → ℝ := fun ε ↦ lam * ε ^ (-γ / 2)
  have ht_atTop : Tendsto t (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_neg_nhdsGT_zero (half_pos hγ.1)).const_mul_atTop hlam_pos).congr' ?_
    filter_upwards [eventually_pos_nhdsGT] with ε _; dsimp only [t]; rw [neg_div]
  have hnorm_lim : Tendsto (fun ε : ℝ ↦ ‖socpNonattCurve (t ε)‖ / ε ^ (-γ / 2))
      (𝓝[>] 0) (𝓝 (√2 * lam)) := by
    refine ((tendsto_norm_socpNonattCurve_div.comp ht_atTop).mul_const lam).congr' ?_
    filter_upwards [eventually_pos_nhdsGT] with ε hε
    dsimp only [Function.comp_def, t]; field_simp [hlam_pos.ne', (Real.rpow_pos_of_pos hε _).ne']
  have hD_lim : Tendsto (fun ε : ℝ ↦
      horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam ε ^ γ / ε ^ (-γ / 2))
      (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_horizonNormInf_socpNonatt_mul_sqrt.2.rpow_const (p := γ) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h; refine h.congr' ?_
    filter_upwards [eventually_pos_nhdsGT,
      tendsto_horizonNormInf_socpNonatt_atTop.eventually (eventually_gt_atTop 0)] with ε hε hD_pos
    rw [Real.mul_rpow hD_pos.le (Real.sqrt_nonneg ε), Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le,
      show (1 / 2 : ℝ) * γ = -(-γ / 2) by ring, Real.rpow_neg hε.le, ← div_eq_mul_inv]
  have hlt1 : √2 * lam < 1 := by
    have hrt2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    exact (mul_lt_mul_of_pos_left hlam.2 hrt2).trans_eq (mul_one_div_cancel hrt2.ne')
  have hsub_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), socpNonattBallSeed γ lam ε ⊆
      Metric.closedBall (0 : SOCP3Space)
        (horizonNormInf (admmMap socpCone3 1 1) socpNonattCenterParam ε ^ γ) := by
    have hd := (hD_lim.sub hnorm_lim).eventually (Ioi_mem_nhds (sub_pos.mpr hlt1))
    filter_upwards [eventually_pos_nhdsGT, hd] with ε hε hpos z hz
    rw [socpNonattBallSeed_def, Set.mem_singleton_iff] at hz
    rw [hz, Metric.mem_closedBall, dist_zero_right]
    exact ((div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos hε _)).mp (sub_pos.mp hpos)).le
  refine ⟨hsub_ev, ?_⟩
  have hnum_lim : Tendsto (fun ε : ℝ ↦
      ‖residualMap (admmMap socpCone3 1 1) (socpNonattCenterParam ε)
        (socpNonattCurve (t ε))‖ / ε ^ γ) (𝓝[>] 0) (𝓝 (1 / (2 * lam ^ 2))) := by
    have hbase : Tendsto (fun ε : ℝ ↦ (1 - t ε / √(t ε ^ 2 + 1)) / ε ^ γ)
        (𝓝[>] 0) (𝓝 (1 / (2 * lam ^ 2))) := by
      have h := (tendsto_mul_sq_norm_residualMap_socpNonattLimitParam_curve.comp ht_atTop).div_const
        (lam ^ 2)
      rw [show (1 / 2 : ℝ) / lam ^ 2 = 1 / (2 * lam ^ 2) by ring] at h; refine h.congr' ?_
      filter_upwards [eventually_pos_nhdsGT] with ε hε; dsimp only [Function.comp_def, t]
      rw [norm_residualMap_socpNonattLimitParam_curve, mul_pow,
        ← Real.rpow_natCast (ε ^ (-γ / 2)) 2, ← Real.rpow_mul hε.le,
        show (-γ / 2) * ((2 : ℕ) : ℝ) = -γ by push_cast; ring, Real.rpow_neg hε.le]
      field_simp [hlam_pos.ne', (Real.rpow_pos_of_pos hε γ).ne']
    have habs : Tendsto (fun ε : ℝ ↦ |(1 - t ε / √(t ε ^ 2 + 1)) / ε ^ γ - ε ^ (1 - γ)|)
        (𝓝[>] 0) (𝓝 (1 / (2 * lam ^ 2))) := by
      simpa [abs_of_pos (by positivity : 0 < 1 / (2 * lam ^ 2))] using
        (hbase.sub (tendsto_rpow_nhdsGT_zero (sub_pos.mpr hγ.2))).abs
    refine habs.congr' ?_; filter_upwards [eventually_pos_nhdsGT] with ε hε
    have hr_pos : 0 < ε ^ γ := Real.rpow_pos_of_pos hε γ
    rw [norm_residualMap_socpNonattCenterParam_curve, Real.rpow_sub hε, Real.rpow_one,
      ← sub_div (1 - t ε / √(t ε ^ 2 + 1)) ε (ε ^ γ), abs_div, abs_of_pos hr_pos]
  have ht_mul_sqrt : Tendsto (fun ε : ℝ ↦ t ε * √ε) (𝓝[>] 0) (𝓝 0) := by
    have hr := (tendsto_rpow_nhdsGT_zero (by linarith [hγ.2] : 0 < (1 - γ) / 2)).const_mul lam
    rw [mul_zero] at hr; refine hr.congr' ?_
    filter_upwards [eventually_pos_nhdsGT] with ε hε
    dsimp only [t]; rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hε,
      show -γ / 2 + 1 / 2 = (1 - γ) / 2 by ring]
  have hden_lim : Tendsto (fun ε : ℝ ↦
      ‖socpNonattCurve (t ε) - socpNonattCurve (socpNonattTStar ε)‖ * √ε) (𝓝[>] 0) (𝓝 1) := by
    have hprod := ((ht_mul_sqrt.sub tendsto_socpNonattTStar_mul_sqrt).abs).mul
      (tendsto_norm_socpNonattChordDir ht_atTop tendsto_socpNonattTStar_atTop)
    have hrt2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    rw [zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hrt2), one_div_mul_cancel hrt2.ne'] at hprod
    refine hprod.congr' ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have ht_pos : 0 < t ε := mul_pos hlam_pos (Real.rpow_pos_of_pos hε.1 _)
    have hs_pos : 0 < √ε := Real.sqrt_pos.mpr hε.1
    rw [socpNonattCurve_sub_eq ht_pos (socpNonattTStar_pos hε), norm_smul, Real.norm_eq_abs]
    calc |t ε * √ε - socpNonattTStar ε * √ε| * ‖socpNonattChordDir (t ε) (socpNonattTStar ε)‖
        = (|t ε - socpNonattTStar ε| * |√ε|) * ‖socpNonattChordDir (t ε) (socpNonattTStar ε)‖ := by
          rw [← sub_mul, abs_mul]
      _ = |t ε - socpNonattTStar ε| * ‖socpNonattChordDir (t ε) (socpNonattTStar ε)‖ * √ε := by
          rw [abs_of_pos hs_pos]; ring
  have hquot : Tendsto (fun ε : ℝ ↦
      vanishingModulus (admmMap socpCone3 1 1) socpNonattCenterParam
        (socpNonattBallSeed γ lam) ε / ε ^ (γ + 1 / 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * lam ^ 2))) := by
    have hdiv := hnum_lim.div hden_lim one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hden_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with ε hε hden_pos
    dsimp only [Pi.div_apply]
    rw [vanishingModulus_apply, srRatioSet_def, socpNonattBallSeed_def, Set.image_singleton,
      csSup_singleton, fixedPoints_admmMap_socpNonattCenterParam hε, Metric.infDist_singleton,
      dist_eq_norm, Real.rpow_add hε.1 γ (1 / 2), ← Real.sqrt_eq_rpow]
    have hs_pos : 0 < √ε := Real.sqrt_pos.mpr hε.1
    have hr_pos : 0 < ε ^ γ := Real.rpow_pos_of_pos hε.1 γ
    have hnorm_ne : ‖socpNonattCurve (t ε) - socpNonattCurve (socpNonattTStar ε)‖ ≠ 0 := by
      intro h0
      have : (1 / 2 : ℝ) < 0 * √ε := by
        simpa [h0] using (show (1 / 2 : ℝ) <
          ‖socpNonattCurve (t ε) - socpNonattCurve (socpNonattTStar ε)‖ * √ε from hden_pos)
      linarith
    dsimp only [t]; field_simp [hs_pos.ne', hr_pos.ne', hnorm_ne]
  exact isTheta_of_tendsto_div_pos (by positivity)
    (eventually_pos_nhdsGT.mono fun _ hε ↦ Real.rpow_pos_of_pos hε _) hquot

end Papers.arxiv_2609_09449
