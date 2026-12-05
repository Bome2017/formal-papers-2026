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

public import Papers.arxiv_2609_09449.ADMM
public import Papers.arxiv_2609_09449.AfterimageTheory
public import Papers.arxiv_2609_09449.SlowRegionCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Motivating Two-Dimensional LP Gallery Under ADMM and sGS-ADMM

Complete analysis of the motivating two-variable nonnegative-orthant linear program
$\min_{x \in \mathbb{R}^2_+} x_1$ subject to $x_1 - x_2 = \varepsilon$ (`arXiv:2609.09449v1`),
formalizing dual degeneracy, fixed-point segment collapse, state-free residual shifts, fixed- and
trimmed-margin afterimage slow region families, singleton slowness classification, fast rays, and
the $\Theta(\varepsilon^{-1})$ plain/Halpern/reflected-Halpern plateau under ADMM and sGS-ADMM,
proved under standard Lean axioms.

## Main declarations

- Problem data & KKT sets: `motivatingOp`, `motivatingCost`, `motivatingLimitParam`,
  `motivatingCenterParam`, `motivatingParamSet`, `adjoint_motivatingOp`,
  `isRowCoercive_motivatingOp`, `norm_motivatingOp`, `moorePenrose_motivatingOp`,
  `rangeAdjProj_motivatingOp`, `kerOpProj_motivatingOp`, `norm_motivatingCenterParam_sub_limit`,
  `kktSet_motivatingLimitParam`, `kktSet_motivatingCenterParam_of_pos`,
  `primalOptimal_motivatingCenterParam_iff`.
- Standing assumptions & tags: `isRowCoercive_of_mem_closedBall_motivatingLimitParam`,
  `standingAssumptions_admm_closedBall_motivatingLimitParam`,
  `standingAssumptions_admm_motivatingParamSet`, `hasConstantResidualDiff_admm_motivatingParamSet`,
  `isCenterFamily_motivatingCenterParam_closedBall`,
  `isCenterFamily_motivatingCenterParam_paramSet`, `paramTag_admm_motivatingLimitParam`,
  `paramTag_admm_motivatingCenterParam`.
- Fixed-point collapse & residual defect: `motivatingADMMSegment`, `motivatingADMMEndpoint`,
  `isProperFace_motivatingADMMEndpoint`, `fixedPoints_admmMap_motivatingLimitParam`,
  `fixedPoints_admmMap_motivatingCenterParam_of_pos`,
  `painleveKuratowskiTendsto_fixedPoints_admmMap_motivating`,
  `residualMap_admmMap_motivatingCenterParam_sub`,
  `norm_residualMap_admmMap_motivatingCenterParam_sub`.
- Fixed- and trimmed-margin ASR families: `motivatingADMMMargin`,
  `isAfterimageSlowRegionFamily_motivatingADMMMargin_faceSelection`,
  `vanishingModulus_motivatingADMMMargin_le`, `motivatingADMMTrimmed`,
  `isAfterimageSlowRegionFamily_motivatingADMMTrimmed_of_lt_one`,
  `vanishingModulus_motivatingADMMTrimmed_isTheta_const_of_one_le`,
  `isSlowRegionFamily_motivatingADMMTrimmed_iff`,
  `isAfterimageSlowRegionFamily_motivatingADMMTrimmed_iff`.
- Off-segment ratios, singletons, fast ray & Halpern plateau:
  `exists_pos_eventually_forall_mem_le_ratio_admm_off_segment`,
  `vanishingModulus_admmMap_motivatingADMMEndpoint`,
  `isSlowRegionFamily_singleton_motivatingADMM_iff`, `admmMap_motivatingCenterParam_fastRay`,
  `infDist_iterate_admmMap_fastRay`, `halpernIter`, `iterate_eq_add_smul_of_forall_mem`,
  `halpernIter_eq_add_half_smul_of_forall_mem`, `halpernIter_reflected_eq_add_smul_of_forall_mem`,
  `admmMap_motivatingCenterParam_of_mem_segment`, `admm_plain_plateau_motivatingADMMSegment`,
  `admm_halpern_plateau_motivatingADMMSegment`,
  `admm_reflected_halpern_plateau_motivatingADMMSegment`.

## Source correspondence

Anchored to `sections/introduction.tex`,
`figs/exp1/motivating_example.tex`,
`sections/examples.tex`, and
`sections/appendix.tex`:
- `\label{eq:intro:lp-eps}`, `\label{fig:intro:motivating}`: `motivatingOp`, `motivatingCost`,
  `motivatingLimitParam`, `motivatingCenterParam`, `primalOptimal_motivatingCenterParam_iff`,
  `kktSet_motivatingLimitParam`, `kktSet_motivatingCenterParam_of_pos`.
- `\label{exp:motivating}`, `\label{app:exp:motivating}` (ADMM): `motivatingADMMSegment`,
  `motivatingADMMEndpoint`, `standingAssumptions_admm_closedBall_motivatingLimitParam`,
  `hasConstantResidualDiff_admm_motivatingParamSet`,
  `isAfterimageSlowRegionFamily_motivatingADMMMargin_faceSelection`,
  `vanishingModulus_motivatingADMMMargin_le`,
  `isAfterimageSlowRegionFamily_motivatingADMMTrimmed_iff`,
  `isSlowRegionFamily_singleton_motivatingADMM_iff`, `infDist_iterate_admmMap_fastRay`,
  `halpernIter`, `admm_plain_plateau_motivatingADMMSegment`,
  `admm_halpern_plateau_motivatingADMMSegment`,
  `admm_reflected_halpern_plateau_motivatingADMMSegment`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Bornology Filter Function Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

/-! ### 1. Motivating LP Data, Moore–Penrose Geometry, and Primal–Dual KKT Sets -/

section ProblemDataAndKKT

private lemma norm_sq_vec2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_vec2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]

private lemma vec2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- Primal linear constraint operator $\bar{\mathcal{A}}(x) = x_1 - x_2$ (`[1  -1]`) of the
motivating two-dimensional linear program on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def motivatingOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 -
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1

/-- Definitional formula for `motivatingOp`. -/
theorem motivatingOp_def :
    motivatingOp =
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 -
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 := rfl

@[simp, grind =]
theorem motivatingOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    motivatingOp x = x.ofLp 0 - x.ofLp 1 := rfl

/-- Primal objective vector $c = (1, 0)$ of the motivating two-dimensional linear program. -/
noncomputable def motivatingCost : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional formula for `motivatingCost`. -/
theorem motivatingCost_def : motivatingCost = WithLp.toLp 2 ![1, 0] := rfl

/-- Limit parameter $\bar{\theta} = (\bar{\mathcal{A}}, 0, c)$ of the motivating LP at
$\varepsilon = 0$. -/
noncomputable def motivatingLimitParam : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ :=
  ⟨motivatingOp, 0, motivatingCost⟩

/-- Definitional formula for `motivatingLimitParam`. -/
theorem motivatingLimitParam_def : motivatingLimitParam = ⟨motivatingOp, 0, motivatingCost⟩ := rfl

/-- Perturbed center parameter $\theta_\varepsilon^{\mathrm{c}} = (\bar{\mathcal{A}}, \varepsilon,
c)$ of the motivating LP. -/
noncomputable def motivatingCenterParam (ε : ℝ) : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ :=
  ⟨motivatingOp, ε, motivatingCost⟩

/-- Definitional formula for `motivatingCenterParam`. -/
theorem motivatingCenterParam_def (ε : ℝ) :
    motivatingCenterParam ε = ⟨motivatingOp, ε, motivatingCost⟩ := rfl

@[simp]
theorem motivatingCenterParam_zero : motivatingCenterParam 0 = motivatingLimitParam := rfl

/-- Compact fixed-operator parameter segment $\{\theta_\varepsilon^{\mathrm{c}} \mid \varepsilon \in
[0, 1]\}$. -/
noncomputable def motivatingParamSet : Set (ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ) :=
  motivatingCenterParam '' Set.Icc 0 1

/-- Definitional formula for `motivatingParamSet`. -/
theorem motivatingParamSet_def : motivatingParamSet = motivatingCenterParam '' Set.Icc 0 1 := rfl

/-- Adjoint formula $\bar{\mathcal{A}}^*(y) = (y, -y)$ for `motivatingOp`. -/
theorem adjoint_motivatingOp (y : ℝ) :
    ContinuousLinearMap.adjoint motivatingOp y = WithLp.toLp 2 ![y, -y] := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [motivatingOp_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Gram scalar action $\bar{\mathcal{A}}(\bar{\mathcal{A}}^* y) = 2 y$. -/
theorem motivatingOp_adjoint_apply (y : ℝ) :
    motivatingOp (ContinuousLinearMap.adjoint motivatingOp y) = 2 * y := by
  rw [adjoint_motivatingOp]; simp; ring

/-- Exact $2$-row-coercivity $\bar{\mathcal{A}}\bar{\mathcal{A}}^* = 2\,\mathrm{Id}_{\mathbb{R}}$
of `motivatingOp`. -/
theorem isRowCoercive_motivatingOp : IsRowCoercive 2 motivatingOp := by
  refine ⟨zero_lt_two, fun y ↦ ?_⟩
  rw [motivatingOp_adjoint_apply]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, RCLike.conj_to_real]
  linarith

/-- Exact operator norm $\|\bar{\mathcal{A}}\|_{\mathrm{op}} = \sqrt{2}$ of `motivatingOp`. -/
theorem norm_motivatingOp : ‖motivatingOp‖ = √2 := by
  refine le_antisymm (motivatingOp.opNorm_le_bound (Real.sqrt_nonneg 2) fun x ↦ ?_)
    isRowCoercive_motivatingOp.sqrt_le_opNorm
  have hsq : ‖motivatingOp x‖ ^ 2 ≤ (√2 * ‖x‖) ^ 2 := by
    rw [motivatingOp_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt zero_le_two,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
  nlinarith [norm_nonneg (motivatingOp x), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)]

/-- Moore–Penrose pseudo-inverse formula $\bar{\mathcal{A}}^\dagger y = (y / 2, -y / 2)$. -/
theorem moorePenrose_motivatingOp (y : ℝ) :
    moorePenrose motivatingOp y = WithLp.toLp 2 ![y / 2, -(y / 2)] := by
  have hgram : gramInv motivatingOp y = y / 2 := by
    have hcomp := DFunLike.congr_fun (gramInv_comp_self isRowCoercive_motivatingOp) (y / 2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rwa [motivatingOp_adjoint_apply, show 2 * (y / 2) = y by ring] at hcomp
  rw [moorePenrose_apply, hgram, adjoint_motivatingOp]

/-- Orthogonal row-space projection $P_{\bar{\mathcal{A}}}(x) = ((x_1 - x_2)/2, -(x_1 - x_2)/2)$. -/
theorem rangeAdjProj_motivatingOp (x : EuclideanSpace ℝ (Fin 2)) :
    rangeAdjProj motivatingOp x =
      WithLp.toLp 2 ![(x.ofLp 0 - x.ofLp 1) / 2, -((x.ofLp 0 - x.ofLp 1) / 2)] := by
  rw [rangeAdjProj_def, ContinuousLinearMap.comp_apply, motivatingOp_apply,
    moorePenrose_motivatingOp]

/-- Orthogonal kernel projection $P_{\bar{\mathcal{A}}}^\perp(x) = ((x_1 + x_2)/2, (x_1 + x_2)/2)$.
-/
theorem kerOpProj_motivatingOp (x : EuclideanSpace ℝ (Fin 2)) :
    kerOpProj motivatingOp x =
      WithLp.toLp 2 ![(x.ofLp 0 + x.ofLp 1) / 2, (x.ofLp 0 + x.ofLp 1) / 2] := by
  rw [kerOpProj_apply, rangeAdjProj_motivatingOp]
  refine vec2_ext ?_ ?_ <;>
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Parameter perturbation norm $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} =
|\varepsilon|$. -/
theorem norm_motivatingCenterParam_sub_limit (ε : ℝ) :
    ‖motivatingCenterParam ε - motivatingLimitParam‖ = |ε| := by
  have hsq := ConicLPParam.norm_sq (motivatingCenterParam ε - motivatingLimitParam)
  simp only [motivatingCenterParam_def, motivatingLimitParam_def, ConicLPParam.sub_op,
    ConicLPParam.sub_rhs, ConicLPParam.sub_cost, sub_self, sub_zero,
    ContinuousLinearMap.hilbertSchmidtNorm_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, add_zero, Real.norm_eq_abs] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), motivatingCenterParam_def, motivatingLimitParam_def, hsq,
    Real.sqrt_sq (abs_nonneg ε)]

/-- For $\varepsilon \ge 0$, $\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|_{\mathcal{D}} =
\varepsilon$. -/
theorem norm_motivatingCenterParam_sub_limit_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    ‖motivatingCenterParam ε - motivatingLimitParam‖ = ε := by
  rw [norm_motivatingCenterParam_sub_limit, abs_of_nonneg hε]

private lemma mem_innerDual_nonnegOrthant_two_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ s.ofLp 0 ∧ 0 ≤ s.ofLp 1 := by
  rw [ProperCone.isSelfDual_nonnegOrthant (Fin 2), ProperCone.mem_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mem_nonnegOrthant_two_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ProperCone.nonnegOrthant (Fin 2) ↔ 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 := by
  rw [ProperCone.mem_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Dual-degenerate KKT set at $\varepsilon = 0$:
$\mathrm{KKT}(\bar{\theta}) = \{((0, 0), y, (1 - y, y)) \mid y \in [0, 1]\}$. -/
theorem kktSet_motivatingLimitParam :
    kktSet (ProperCone.nonnegOrthant (Fin 2)) motivatingLimitParam =
      {(0, y, WithLp.toLp 2 ![1 - y, y]) | y ∈ Set.Icc (0 : ℝ) 1} := by
  ext ⟨x, y, s⟩
  rw [mem_kktSet_iff, isKKTPoint_iff, mem_nonnegOrthant_two_iff,
    mem_innerDual_nonnegOrthant_two_iff]
  simp only [motivatingLimitParam_def, motivatingOp_apply, adjoint_motivatingOp, motivatingCost_def,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real, Set.mem_ofPred_eq,
    Set.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨hAx, hdual, hcompl, ⟨hx0, hx1⟩, ⟨hs0, hs1⟩⟩
    have hs0_eq : y + s.ofLp 0 = 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hdual
    have hs1_eq : -y + s.ofLp 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hdual
    have hx0_zero : x.ofLp 0 = 0 := by nlinarith
    have hx1_zero : x.ofLp 1 = 0 := by linarith
    exact ⟨y, ⟨by linarith, by linarith⟩, vec2_ext (by simp [hx0_zero]) (by simp [hx1_zero]), rfl,
      vec2_ext (by simp; linarith) (by simp; linarith)⟩
  · rintro ⟨y', ⟨hy0, hy1⟩, rfl, rfl, rfl⟩
    refine ⟨by simp, vec2_ext (by simp) (by simp), by simp, ⟨le_rfl, le_rfl⟩, ⟨?_, ?_⟩⟩ <;>
      simp <;> linarith

/-- Singleton KKT set for $\varepsilon > 0$:
$\mathrm{KKT}(\theta_\varepsilon^{\mathrm{c}}) = \{((\varepsilon, 0), 1, (0, 1))\}$. -/
theorem kktSet_motivatingCenterParam_of_pos {ε : ℝ} (hε : 0 < ε) :
    kktSet (ProperCone.nonnegOrthant (Fin 2)) (motivatingCenterParam ε) =
      {(WithLp.toLp 2 ![ε, 0], 1, WithLp.toLp 2 ![0, 1])} := by
  ext ⟨x, y, s⟩
  rw [mem_kktSet_iff, isKKTPoint_iff, mem_nonnegOrthant_two_iff,
    mem_innerDual_nonnegOrthant_two_iff, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq]
  simp only [motivatingCenterParam_def, motivatingOp_apply, adjoint_motivatingOp,
    motivatingCost_def, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]
  constructor
  · rintro ⟨hAx, hdual, hcompl, ⟨hx0, hx1⟩, ⟨hs0, hs1⟩⟩
    have hs0_eq : y + s.ofLp 0 = 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hdual
    have hs1_eq : -y + s.ofLp 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hdual
    have hs0_zero : s.ofLp 0 = 0 := by nlinarith
    have hy_one : y = 1 := by linarith
    have hs1_one : s.ofLp 1 = 1 := by linarith
    have hx1_zero : x.ofLp 1 = 0 := by nlinarith
    exact ⟨vec2_ext (by simp; linarith) (by simp [hx1_zero]), hy_one,
      vec2_ext (by simp [hs0_zero]) (by simp [hs1_one])⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by simp, vec2_ext (by simp) (by simp), by simp, ⟨by simp [hε.le], by simp⟩,
      ⟨by simp, by simp⟩⟩

/-- For every $\varepsilon \ge 0$, $(\varepsilon, 0)$ is the unique primal optimal solution of the
motivating LP. -/
theorem primalOptimal_motivatingCenterParam_iff {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (ProperCone.nonnegOrthant (Fin 2)).IsPrimalOptimal motivatingOp ε motivatingCost x ↔
      x = WithLp.toLp 2 ![ε, 0] := by
  let x_opt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, 0]
  have hx_feas : x_opt ∈ (ProperCone.nonnegOrthant (Fin 2)).primalFeasible motivatingOp ε := by
    rw [ProperCone.mem_primalFeasible_iff, mem_nonnegOrthant_two_iff]
    exact ⟨⟨by simp [x_opt, hε], by simp [x_opt]⟩, by simp [x_opt]⟩
  rw [ProperCone.isPrimalOptimal_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    have hle := hmin x_opt hx_feas
    rw [ProperCone.mem_primalFeasible_iff, mem_nonnegOrthant_two_iff] at hx
    obtain ⟨⟨hx0, hx1⟩, hAx⟩ := hx
    simp only [motivatingOp_apply] at hAx
    simp only [motivatingCost_def, x_opt, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero] at hle
    exact vec2_ext (by simp; linarith) (by simp; linarith)
  · rintro rfl
    refine ⟨hx_feas, fun x' hx' ↦ ?_⟩
    rw [ProperCone.mem_primalFeasible_iff, mem_nonnegOrthant_two_iff] at hx'
    obtain ⟨⟨hx'0, hx'1⟩, hAx'⟩ := hx'
    simp only [motivatingOp_apply] at hAx'
    simp only [motivatingCost_def, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    linarith

/-- Every parameter $\theta_\varepsilon^{\mathrm{c}}$ with $\varepsilon \ge 0$ belongs to
`kktDomain (ProperCone.nonnegOrthant (Fin 2))`. -/
theorem mem_kktDomain_motivatingCenterParam {ε : ℝ} (hε : 0 ≤ ε) :
    motivatingCenterParam ε ∈ kktDomain (ProperCone.nonnegOrthant (Fin 2)) := by
  rw [mem_kktDomain_iff]
  rcases eq_or_lt_of_le hε with rfl | hpos
  · rw [motivatingCenterParam_zero, kktSet_motivatingLimitParam]
    exact ⟨(0, 1, WithLp.toLp 2 ![0, 1]), 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  · rw [kktSet_motivatingCenterParam_of_pos hpos]
    exact Set.singleton_nonempty _

/-- The limit parameter $\bar{\theta}$ belongs to `kktDomain (ProperCone.nonnegOrthant (Fin 2))`. -/
theorem mem_kktDomain_motivatingLimitParam :
    motivatingLimitParam ∈ kktDomain (ProperCone.nonnegOrthant (Fin 2)) :=
  mem_kktDomain_motivatingCenterParam le_rfl

end ProblemDataAndKKT

/-! ### 2. Standing Assumptions, Center/Petal Families, and Parameter Tags -/

section StandingAndFamilies

/-- Uniform $1$-row-coercivity of $\theta.\mathrm{op}$ on the closed parameter ball of radius
$1 / 4$ around `motivatingLimitParam`. -/
theorem isRowCoercive_of_mem_closedBall_motivatingLimitParam
    {θ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ}
    (hθ : θ ∈ Metric.closedBall motivatingLimitParam (1 / 4)) :
    IsRowCoercive 1 θ.op := by
  refine ⟨zero_lt_one, fun y ↦ ?_⟩
  have hdist : ‖θ - motivatingLimitParam‖ ≤ 1 / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
  have hop : ‖θ.op - motivatingOp‖ ≤ 1 / 4 :=
    (ConicLPParam.op_norm_le_norm (θ - motivatingLimitParam)).trans hdist
  have hadj_diff :
      ‖ContinuousLinearMap.adjoint θ.op y - ContinuousLinearMap.adjoint motivatingOp y‖ ≤
        (1 / 4) * |y| := by
    rw [← sub_apply, ← map_sub]
    calc ‖ContinuousLinearMap.adjoint (θ.op - motivatingOp) y‖
        ≤ ‖ContinuousLinearMap.adjoint (θ.op - motivatingOp)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ y
      _ = ‖θ.op - motivatingOp‖ * |y| := by
          rw [ContinuousLinearMap.adjoint.norm_map, Real.norm_eq_abs]
      _ ≤ (1 / 4) * |y| := mul_le_mul_of_nonneg_right hop (abs_nonneg y)
  have hadj_bar : ‖ContinuousLinearMap.adjoint motivatingOp y‖ = √2 * |y| := by
    rw [adjoint_motivatingOp, norm_vec2, show y ^ 2 + (-y) ^ 2 = 2 * y ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
  have hsqrt2 : (5 / 4 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have htri : ‖ContinuousLinearMap.adjoint motivatingOp y‖ ≤
      ‖ContinuousLinearMap.adjoint θ.op y‖ +
        ‖ContinuousLinearMap.adjoint θ.op y - ContinuousLinearMap.adjoint motivatingOp y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (ContinuousLinearMap.adjoint θ.op y)
      (ContinuousLinearMap.adjoint θ.op y - ContinuousLinearMap.adjoint motivatingOp y)
  have hlow : |y| ≤ ‖ContinuousLinearMap.adjoint θ.op y‖ := by
    have : (5 / 4) * |y| ≤ √2 * |y| := mul_le_mul_of_nonneg_right hsqrt2 (abs_nonneg y)
    linarith
  have hsq : 1 * ‖y‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint θ.op y‖ ^ 2 := by
    rw [one_mul, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg y) hlow 2
  rwa [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- `StandingAssumptions` holds for ADMM on `Metric.closedBall motivatingLimitParam (1 / 4)` for any
$\sigma > 0$ and $\tau \in (0, 2)$. -/
theorem standingAssumptions_admm_closedBall_motivatingLimitParam {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let U := Metric.closedBall motivatingLimitParam (1 / 4)
    ∃ L_U : ℝ → ℝ, StandingAssumptions K U (admmMap K σ τ) (admmMetricOp τ)
      (fun _ ↦ (1 / 2 : ℝ) * max 1 τ) (min 1 τ⁻¹) (max 1 τ⁻¹) L_U :=
  standingAssumptions_admm (ProperCone.nonnegOrthant (Fin 2)) (isCompact_closedBall _ _) hσ hτ
    fun _ hθ ↦ isRowCoercive_of_mem_closedBall_motivatingLimitParam hθ

/-- Continuity of the center parameter map $\varepsilon \mapsto \theta_\varepsilon^{\mathrm{c}}$. -/
theorem continuous_motivatingCenterParam : Continuous motivatingCenterParam := by
  rw [continuous_iff_continuousAt]
  exact fun _ ↦ ConicLPParam.tendsto_iff.mpr
    ⟨tendsto_const_nhds, continuous_id.continuousAt, tendsto_const_nhds⟩

/-- Compactness of the fixed-operator parameter segment `motivatingParamSet`. -/
theorem isCompact_motivatingParamSet : IsCompact motivatingParamSet :=
  isCompact_Icc.image continuous_motivatingCenterParam

/-- `StandingAssumptions` holds for ADMM on `motivatingParamSet` with row-coercivity constant $2$
for any $\sigma > 0$ and $\tau \in (0, 2)$. -/
theorem standingAssumptions_admm_motivatingParamSet {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    ∃ L_U : ℝ → ℝ, StandingAssumptions K motivatingParamSet (admmMap K σ τ) (admmMetricOp τ)
      (fun _ ↦ (1 / 2 : ℝ) * max 1 τ) (min 1 τ⁻¹) (max 1 τ⁻¹) L_U := by
  refine standingAssumptions_admm (ProperCone.nonnegOrthant (Fin 2)) isCompact_motivatingParamSet
    (κ := 2) hσ hτ ?_
  rintro _ ⟨_, _, rfl⟩
  exact isRowCoercive_motivatingOp

/-- `HasConstantResidualDiff` holds for ADMM on `motivatingParamSet` for all $\sigma, \tau \in
\mathbb{R}$. -/
theorem hasConstantResidualDiff_admm_motivatingParamSet (σ τ : ℝ) :
    HasConstantResidualDiff motivatingParamSet
      (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) := by
  refine hasConstantResidualDiff_admm (ProperCone.nonnegOrthant (Fin 2)) σ τ
    isRowCoercive_motivatingOp ?_
  rintro _ ⟨_, _, rfl⟩; rfl

/-- `motivatingCenterParam` is a valid center family in
`Metric.closedBall motivatingLimitParam (1 / 4)` converging to `motivatingLimitParam`. -/
theorem isCenterFamily_motivatingCenterParam_closedBall :
    IsCenterFamily (ProperCone.nonnegOrthant (Fin 2))
      (Metric.closedBall motivatingLimitParam (1 / 4))
      motivatingLimitParam motivatingCenterParam := by
  refine IsCenterFamily.of_isClosed Metric.isClosed_closedBall ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε1⟩
    refine ⟨?_, mem_kktDomain_motivatingCenterParam hε0.le⟩
    rw [Metric.mem_closedBall, dist_eq_norm,
      norm_motivatingCenterParam_sub_limit_of_nonneg hε0.le]
    exact hε1.le
  · simpa only [motivatingCenterParam_zero] using
      (continuous_motivatingCenterParam.tendsto 0).mono_left nhdsWithin_le_nhds

/-- `motivatingCenterParam` is a valid center family in `motivatingParamSet` converging to
`motivatingLimitParam`. -/
theorem isCenterFamily_motivatingCenterParam_paramSet :
    IsCenterFamily (ProperCone.nonnegOrthant (Fin 2)) motivatingParamSet
      motivatingLimitParam motivatingCenterParam := by
  refine IsCenterFamily.of_isClosed isCompact_motivatingParamSet.isClosed ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    exact ⟨⟨ε, ⟨hε0.le, hε1.le⟩, rfl⟩, mem_kktDomain_motivatingCenterParam hε0.le⟩
  · simpa only [motivatingCenterParam_zero] using
      (continuous_motivatingCenterParam.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The constant family $\varepsilon \mapsto \bar{\theta}$ is a petal family in
`motivatingParamSet`. -/
theorem isPetalFamily_motivatingLimitParam_paramSet :
    IsPetalFamily motivatingParamSet motivatingLimitParam (fun _ ↦ motivatingLimitParam) :=
  isPetalFamily_const ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- Parameter tag `(0, fin)` for ADMM at the motivating LP limit parameter $\bar{\theta}$. -/
theorem paramTag_admm_motivatingLimitParam {σ τ : ℝ} (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) :
    paramTag (admmMetricOp τ) (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ)
      motivatingLimitParam = (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm_motivatingParamSet hσ hτ
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩).mpr
    mem_kktDomain_motivatingLimitParam

/-- Parameter tag `(0, fin)` for ADMM at every $\theta_\varepsilon^{\mathrm{c}}$ with
$\varepsilon \ge 0$. -/
theorem paramTag_admm_motivatingCenterParam {σ τ ε : ℝ} (hσ : 0 < σ)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) (hε : 0 ≤ ε) :
    paramTag (admmMetricOp τ) (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ)
      (motivatingCenterParam ε) = (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm (ProperCone.nonnegOrthant (Fin 2))
    (U := {motivatingCenterParam ε}) isCompact_singleton (κ := 2) hσ hτ fun θ hθ ↦ by
      rw [Set.mem_singleton_iff.mp hθ]; exact isRowCoercive_motivatingOp
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss (Set.mem_singleton _)).mpr
    (mem_kktDomain_motivatingCenterParam hε)

end StandingAndFamilies

/-! ### 3. Fixed-Point Collapse and State-Free Residual Defect -/

section FixedPointsAndResidualDefect

/-- Unperturbed ADMM fixed-point segment
$\mathcal{L}_\sigma = \{(-(1 - t)\sigma, -t\sigma) \mid t \in [0, 1]\}$. -/
def motivatingADMMSegment (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![-(1 - t) * σ, -t * σ] | t ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional formula for `motivatingADMMSegment`. -/
theorem motivatingADMMSegment_def (σ : ℝ) :
    motivatingADMMSegment σ =
      {WithLp.toLp 2 ![-(1 - t) * σ, -t * σ] | t ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Collapse endpoint singleton $F_\sigma = \{(0, -\sigma)\}$ of `motivatingADMMSegment σ`. -/
def motivatingADMMEndpoint (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {WithLp.toLp 2 ![0, -σ]}

/-- Definitional formula for `motivatingADMMEndpoint`. -/
theorem motivatingADMMEndpoint_def (σ : ℝ) :
    motivatingADMMEndpoint σ = {WithLp.toLp 2 ![0, -σ]} := rfl

/-- Identification of `motivatingADMMSegment σ` with the closed Euclidean segment between
$(-\sigma, 0)$ and $(0, -\sigma)$. -/
theorem motivatingADMMSegment_eq_segment (σ : ℝ) :
    motivatingADMMSegment σ =
      segment ℝ (WithLp.toLp 2 ![-σ, 0]) (WithLp.toLp 2 ![0, -σ]) := by
  ext z; rw [motivatingADMMSegment_def, segment_eq_image]; simp only [Set.mem_ofPred_eq, mem_image]
  have hseg : ∀ t : ℝ, WithLp.toLp 2 ![-(1 - t) * σ, -t * σ] =
      (1 - t) • (WithLp.toLp 2 ![-σ, 0] : EuclideanSpace ℝ (Fin 2)) +
        t • WithLp.toLp 2 ![0, -σ] := fun t ↦ by
    refine vec2_ext ?_ ?_ <;>
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hseg t).symm.trans h⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hseg t).trans h⟩⟩

/-- Euclidean length $\sqrt{2}\sigma$ between the endpoints $(-\sigma, 0)$ and $(0, -\sigma)$ for
$\sigma \ge 0$. -/
theorem dist_motivatingADMMSegment_endpoints {σ : ℝ} (hσ : 0 ≤ σ) :
    dist (WithLp.toLp 2 ![-σ, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![0, -σ]) =
      √2 * σ := by
  have hsub : (WithLp.toLp 2 ![-σ, 0] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![0, -σ] =
      WithLp.toLp 2 ![-σ, σ] := vec2_ext (by simp) (by simp)
  rw [dist_eq_norm, hsub, norm_vec2, show (-σ) ^ 2 + σ ^ 2 = 2 * σ ^ 2 by ring,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ]

/-- For $\sigma > 0$, `motivatingADMMEndpoint σ` is a proper face of `motivatingADMMSegment σ`. -/
theorem isProperFace_motivatingADMMEndpoint {σ : ℝ} (hσ : 0 < σ) :
    IsProperFace (motivatingADMMSegment σ) (motivatingADMMEndpoint σ) := by
  rw [motivatingADMMSegment_eq_segment, motivatingADMMEndpoint_def]
  refine isProperFace_singleton_right_segment fun h ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  simp only [Matrix.cons_val_zero] at h0; linarith

/-- At $\varepsilon = 0$, the ADMM fixed-point set equals `motivatingADMMSegment σ` whenever
$\sigma > 0$ and $\tau \ne 0$. -/
theorem fixedPoints_admmMap_motivatingLimitParam {σ τ : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0) :
    fixedPoints (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ motivatingLimitParam) =
      motivatingADMMSegment σ := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap (ProperCone.nonnegOrthant (Fin 2))
    (θ := motivatingLimitParam) isRowCoercive_motivatingOp hσ hτ
  rw [← hbij.image_eq, kktSet_motivatingLimitParam, motivatingADMMSegment_def]
  have hmap : ∀ t : ℝ, (0 : EuclideanSpace ℝ (Fin 2)) - σ • WithLp.toLp 2 ![1 - t, t] =
      WithLp.toLp 2 ![-(1 - t) * σ, -t * σ] := fun t ↦ by
    refine vec2_ext ?_ ?_ <;>
      simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, WithLp.ofLp_smul, Pi.sub_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (hmap t).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨(0, t, WithLp.toLp 2 ![1 - t, t]), ⟨t, ht, rfl⟩, hmap t⟩

/-- For every $\varepsilon > 0$, the ADMM fixed-point set collapses to `{(ε, -σ)}` whenever
$\sigma > 0$ and $\tau \ne 0$. -/
theorem fixedPoints_admmMap_motivatingCenterParam_of_pos {σ τ ε : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hε : 0 < ε) :
    fixedPoints (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ (motivatingCenterParam ε)) =
      {WithLp.toLp 2 ![ε, -σ]} := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap (ProperCone.nonnegOrthant (Fin 2))
    (θ := motivatingCenterParam ε) isRowCoercive_motivatingOp hσ hτ
  rw [← hbij.image_eq, kktSet_motivatingCenterParam_of_pos hε, Set.image_singleton]
  exact congrArg singleton (vec2_ext (by simp) (by simp))

private lemma painleveKuratowskiTendsto_congr {X ι : Type*} [TopologicalSpace X]
    {C₁ C₂ : ι → Set X} {l : Filter ι} {F : Set X} (h : PainleveKuratowskiTendsto C₁ l F)
    (heq : ∀ᶠ i in l, C₁ i = C₂ i) : PainleveKuratowskiTendsto C₂ l F := by
  have hin : setInnerLimit C₂ l = setInnerLimit C₁ l := Set.ext fun _ ↦
    forall₂_congr fun _ _ ↦ Filter.eventually_congr (heq.mono fun _ hi ↦ by rw [hi])
  have hout : setOuterLimit C₂ l = setOuterLimit C₁ l := Set.ext fun _ ↦
    forall₂_congr fun _ _ ↦ Filter.frequently_congr (heq.mono fun _ hi ↦ by rw [hi])
  exact ⟨hin.trans h.1, hout.trans h.2⟩

/-- Painlevé–Kuratowski convergence $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) \to
\{(0, -\sigma)\}$ as $\varepsilon \downarrow 0$ for $\sigma > 0$ and $\tau \ne 0$. -/
theorem painleveKuratowskiTendsto_fixedPoints_admmMap_motivating {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) :
    PainleveKuratowskiTendsto
      (fun ε ↦ fixedPoints
        (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ (motivatingCenterParam ε)))
      (𝓝[>] (0 : ℝ)) (motivatingADMMEndpoint σ) := by
  have hcont : Continuous (fun ε : ℝ ↦ (WithLp.toLp 2 ![ε, -σ] : EuclideanSpace ℝ (Fin 2))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hsing : PainleveKuratowskiTendsto
      (fun ε : ℝ ↦ ({WithLp.toLp 2 ![ε, -σ]} : Set (EuclideanSpace ℝ (Fin 2))))
      (𝓝[>] (0 : ℝ)) (motivatingADMMEndpoint σ) :=
    painleveKuratowskiTendsto_singleton ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact painleveKuratowskiTendsto_congr hsing
    (eventually_mem_nhdsWithin.mono fun ε hε ↦
      (fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ hε).symm)

/-- Exact state-free ADMM residual shift
$\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) - \delta_{\bar{\theta}}(z) =
(\varepsilon / 2, -\varepsilon / 2)$ at every state $z \in \mathbb{R}^2$. -/
theorem residualMap_admmMap_motivatingCenterParam_sub (σ τ ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) (motivatingCenterParam ε) z -
      residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) motivatingLimitParam z =
      WithLp.toLp 2 ![ε / 2, -(ε / 2)] := by
  rw [residualMap_admmMap_sub_of_isRowCoercive (ProperCone.nonnegOrthant (Fin 2)) σ τ
    (θ := motivatingCenterParam ε) (θ' := motivatingLimitParam) isRowCoercive_motivatingOp rfl z]
  simp only [motivatingCenterParam_def, motivatingLimitParam_def, sub_zero, sub_self, map_zero,
    smul_zero, moorePenrose_motivatingOp]

/-- Norm $|\varepsilon| / \sqrt{2}$ of the state-free ADMM residual shift. -/
theorem norm_residualMap_admmMap_motivatingCenterParam_sub (σ τ ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ‖residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) (motivatingCenterParam ε) z -
      residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) motivatingLimitParam z‖ =
      |ε| / √2 := by
  rw [residualMap_admmMap_motivatingCenterParam_sub, norm_vec2,
    show (ε / 2) ^ 2 + (-(ε / 2)) ^ 2 = ε ^ 2 / 2 by ring,
    Real.sqrt_div (sq_nonneg ε) 2, Real.sqrt_sq_eq_abs]

/-- For $\varepsilon \ge 0$, the state-free ADMM residual shift has norm $\varepsilon / \sqrt{2}$.
-/
theorem norm_residualMap_admmMap_motivatingCenterParam_sub_of_nonneg {ε : ℝ} (σ τ : ℝ)
    (hε : 0 ≤ ε) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) (motivatingCenterParam ε) z -
      residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) motivatingLimitParam z‖ =
      ε / √2 := by
  rw [norm_residualMap_admmMap_motivatingCenterParam_sub, abs_of_nonneg hε]

end FixedPointsAndResidualDefect

/-! ### 4. Fixed-Margin and Tunable Trimmed-Margin ASR Families -/

section MarginFamilies

/-- Fixed-margin slice $\mathcal{S}(c_0) = \{z \in \mathcal{L}_\sigma \mid
\mathrm{dist}(z, F_\sigma) \ge c_0\}$ of the unperturbed ADMM fixed-point segment. -/
def motivatingADMMMargin (σ c₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ motivatingADMMSegment σ | c₀ ≤ Metric.infDist z (motivatingADMMEndpoint σ)}

/-- Definitional formula for `motivatingADMMMargin`. -/
theorem motivatingADMMMargin_def (σ c₀ : ℝ) :
    motivatingADMMMargin σ c₀ =
      {z ∈ motivatingADMMSegment σ | c₀ ≤ Metric.infDist z (motivatingADMMEndpoint σ)} := rfl

@[simp, grind =]
theorem mem_motivatingADMMMargin_iff {σ c₀ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ motivatingADMMMargin σ c₀ ↔
      z ∈ motivatingADMMSegment σ ∧ c₀ ≤ Metric.infDist z (motivatingADMMEndpoint σ) := Iff.rfl

/-- Tunable trimmed-margin slice $\mathcal{S}_\varepsilon = \{z \in \mathcal{L}_\sigma \mid
c_\star \varepsilon^\alpha \le \mathrm{dist}(z, F_\sigma)\}$. -/
noncomputable def motivatingADMMTrimmed (σ c_star α ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ motivatingADMMSegment σ | c_star * ε ^ α ≤ Metric.infDist z (motivatingADMMEndpoint σ)}

/-- Definitional formula for `motivatingADMMTrimmed`. -/
theorem motivatingADMMTrimmed_def (σ c_star α ε : ℝ) :
    motivatingADMMTrimmed σ c_star α ε =
      {z ∈ motivatingADMMSegment σ |
        c_star * ε ^ α ≤ Metric.infDist z (motivatingADMMEndpoint σ)} := rfl

@[simp, grind =]
theorem mem_motivatingADMMTrimmed_iff {σ c_star α ε : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ motivatingADMMTrimmed σ c_star α ε ↔
      z ∈ motivatingADMMSegment σ ∧
        c_star * ε ^ α ≤ Metric.infDist z (motivatingADMMEndpoint σ) := Iff.rfl

private lemma infDist_endpoint_of_segment_param {σ t : ℝ} (hσ : 0 ≤ σ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist (WithLp.toLp 2 ![-(1 - t) * σ, -t * σ] : EuclideanSpace ℝ (Fin 2))
      (motivatingADMMEndpoint σ) = √2 * (1 - t) * σ := by
  have h1t : 0 ≤ (1 - t) * σ := mul_nonneg (sub_nonneg.mpr ht.2) hσ
  have hsub :
      (WithLp.toLp 2 ![-(1 - t) * σ, -t * σ] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![0, -σ] = WithLp.toLp 2 ![-(1 - t) * σ, (1 - t) * σ] :=
    vec2_ext (by simp) (by simp; ring)
  rw [motivatingADMMEndpoint_def, Metric.infDist_singleton, dist_eq_norm, hsub, norm_vec2,
    show (-(1 - t) * σ) ^ 2 + ((1 - t) * σ) ^ 2 = 2 * ((1 - t) * σ) ^ 2 by ring,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq h1t, mul_assoc]

private lemma dist_center_bounds_of_mem_segment {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 ≤ ε)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ motivatingADMMSegment σ) :
    let dF := Metric.infDist z (motivatingADMMEndpoint σ)
    max dF ε ≤ dist z (WithLp.toLp 2 ![ε, -σ]) ∧
      dist z (WithLp.toLp 2 ![ε, -σ]) ≤ dF + ε := by
  obtain ⟨t, ht, rfl⟩ := hz
  set zt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 - t) * σ, -t * σ]
  set u : ℝ := (1 - t) * σ
  have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr ht.2) hσ
  have hdF : Metric.infDist zt (motivatingADMMEndpoint σ) = √2 * u := by
    simpa [zt, u, mul_assoc] using infDist_endpoint_of_segment_param hσ ht
  have hsub : zt - WithLp.toLp 2 ![ε, -σ] = WithLp.toLp 2 ![-(u + ε), u] :=
    vec2_ext (by simp [zt, u]; ring) (by simp [zt, u]; ring)
  have hsq : dist zt (WithLp.toLp 2 ![ε, -σ]) ^ 2 = (u + ε) ^ 2 + u ^ 2 := by
    rw [dist_eq_norm, hsub, norm_sq_vec2]; ring
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  constructor
  · refine max_le ?_ ?_
    · rw [hdF]
      have h1 : (√2 * u) ^ 2 ≤ dist zt (WithLp.toLp 2 ![ε, -σ]) ^ 2 := by
        rw [mul_pow, hs2, hsq]; nlinarith
      nlinarith [dist_nonneg (x := zt) (y := WithLp.toLp 2 ![ε, -σ]),
        mul_nonneg (Real.sqrt_nonneg 2) hu]
    · have h2 : ε ^ 2 ≤ dist zt (WithLp.toLp 2 ![ε, -σ]) ^ 2 := by rw [hsq]; nlinarith
      nlinarith [dist_nonneg (x := zt) (y := WithLp.toLp 2 ![ε, -σ])]
  · rw [hdF]
    have hsqrt2_ge : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    have hexp : (√2 * u + ε) ^ 2 = 2 * u ^ 2 + 2 * √2 * (u * ε) + ε ^ 2 := by
      calc (√2 * u + ε) ^ 2 = (√2) ^ 2 * u ^ 2 + 2 * √2 * (u * ε) + ε ^ 2 := by ring
        _ = 2 * u ^ 2 + 2 * √2 * (u * ε) + ε ^ 2 := by rw [hs2]
    have h3 : dist zt (WithLp.toLp 2 ![ε, -σ]) ^ 2 ≤ (√2 * u + ε) ^ 2 := by
      rw [hsq, hexp]; nlinarith [mul_nonneg hu hε]
    nlinarith [dist_nonneg (x := zt) (y := WithLp.toLp 2 ![ε, -σ]),
      add_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hu) hε]

private lemma residualMap_on_segment {σ τ ε : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ motivatingADMMSegment σ) :
    residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) (motivatingCenterParam ε) z =
      WithLp.toLp 2 ![ε / 2, -(ε / 2)] := by
  have hz_fix : z ∈ fixedPoints
      (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ motivatingLimitParam) := by
    rwa [fixedPoints_admmMap_motivatingLimitParam hσ hτ]
  have hsub := residualMap_admmMap_motivatingCenterParam_sub σ τ ε z
  rwa [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hz_fix, sub_zero] at hsub

private lemma norm_residualMap_on_segment {σ τ ε : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0) (hε : 0 ≤ ε)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ motivatingADMMSegment σ) :
    ‖residualMap (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) (motivatingCenterParam ε) z‖ =
      ε / √2 := by
  rw [residualMap_on_segment hσ hτ hz, norm_vec2,
    show (ε / 2) ^ 2 + (-(ε / 2)) ^ 2 = ε ^ 2 / 2 by ring,
    Real.sqrt_div (sq_nonneg ε) 2, Real.sqrt_sq hε]

/-- Certification of the fixed-margin slice `motivatingADMMMargin σ c₀` as an ASR family via the
general face-selection theorem (`0 < c₀ ≤ √2 * σ`, `σ > 0`, `τ ∈ (0, 2)`). -/
theorem isAfterimageSlowRegionFamily_motivatingADMMMargin_faceSelection {σ τ c₀ : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ √2 * σ) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    IsAfterimageSlowRegionFamily (admmMetricOp τ) (admmMap K σ τ)
      motivatingCenterParam (fun _ ↦ motivatingLimitParam)
      (fun _ ↦ motivatingADMMMargin σ c₀) ∧
    vanishingModulus (admmMap K σ τ) motivatingCenterParam (fun _ ↦ motivatingADMMMargin σ c₀)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ‖motivatingCenterParam ε - motivatingLimitParam‖) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm_motivatingParamSet hσ hτ
  have hseg_eq := fixedPoints_admmMap_motivatingLimitParam hσ hτ.1.ne'
  have hsub : motivatingADMMMargin σ c₀ ⊆ fixedPoints (admmMap K σ τ motivatingLimitParam) := by
    rw [hseg_eq]; exact fun _ hz ↦ hz.1
  have hz₀_eq : (WithLp.toLp 2 ![-σ, 0] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![-(1 - (0 : ℝ)) * σ, -(0 : ℝ) * σ] := vec2_ext (by simp) (by simp)
  have hfar_mem : WithLp.toLp 2 ![-σ, 0] ∈ motivatingADMMMargin σ c₀ := by
    refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, hz₀_eq.symm⟩, ?_⟩
    rw [hz₀_eq, infDist_endpoint_of_segment_param hσ.le ⟨le_rfl, zero_le_one⟩]
    linarith
  have hne : (motivatingADMMMargin σ c₀).Nonempty := ⟨_, hfar_mem⟩
  have hseg_comp : IsCompact (motivatingADMMSegment σ) := by
    rw [motivatingADMMSegment_def]
    refine isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hbdd : IsBounded (motivatingADMMMargin σ c₀) := hseg_comp.isBounded.subset fun _ hz ↦ hz.1
  have hsep : 0 < sInf ((fun z ↦ Metric.infDist z (motivatingADMMEndpoint σ)) ''
      motivatingADMMMargin σ c₀) :=
    lt_of_lt_of_le hc₀_pos (le_csInf (hne.image _) fun _ ⟨_, hz, hr⟩ ↦ hr ▸ hz.2)
  have hF : IsProperFace (fixedPoints (admmMap K σ τ motivatingLimitParam))
      (motivatingADMMEndpoint σ) := hseg_eq ▸ isProperFace_motivatingADMMEndpoint hσ
  exact isAfterimageSlowRegionFamily_faceSelection hAss
    isCenterFamily_motivatingCenterParam_paramSet (paramTag_admm_motivatingLimitParam hσ hτ)
    (painleveKuratowskiTendsto_fixedPoints_admmMap_motivating hσ hτ.1.ne') hF hsub hne hbdd hsep

/-- Sharp explicit vanishing-modulus bound
$\rho_\varepsilon \le \varepsilon / (\sqrt{2} c_0)$ for every $\varepsilon > 0$ on
`motivatingADMMMargin σ c₀`. -/
theorem vanishingModulus_motivatingADMMMargin_le {σ τ c₀ ε : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hc₀_pos : 0 < c₀) (hε : 0 < ε) :
    vanishingModulus (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) motivatingCenterParam
      (fun _ ↦ motivatingADMMMargin σ c₀) ε ≤ ε / (√2 * c₀) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  refine (vanishingModulus_le_of_forall_le (by positivity) fun z hz ↦ ?_).2
  have hd_ge : c₀ ≤ Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
    rw [fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ hε, Metric.infDist_singleton]
    exact hz.2.trans ((le_max_left _ _).trans
      (dist_center_bounds_of_mem_segment hσ.le hε.le hz.1).1)
  rw [norm_residualMap_on_segment hσ hτ hε.le hz.1]
  calc ε / √2 = (ε / (√2 * c₀)) * c₀ := by field_simp [hc₀_pos.ne']
    _ ≤ (ε / (√2 * c₀)) *
          Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) :=
        mul_le_mul_of_nonneg_left hd_ge (by positivity)

private lemma trimmed_modulus_sandwich {σ τ c_star α ε : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hc_pos : 0 < c_star) (hε : 0 < ε)
    (hce_le : c_star * ε ^ α ≤ √2 * σ) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let S := motivatingADMMTrimmed σ c_star α
    (S ε).Nonempty ∧ Disjoint (S ε) (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) ∧
      BddAbove (srRatioSet (admmMap K σ τ) (motivatingCenterParam ε) (S ε)) ∧
      (ε / √2) / (c_star * ε ^ α + ε) ≤
        vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε ∧
      vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε ≤
        (ε / √2) / max (c_star * ε ^ α) ε := by
  let K := ProperCone.nonnegOrthant (Fin 2); let S := motivatingADMMTrimmed σ c_star α
  set ce := c_star * ε ^ α
  have hce_pos : 0 < ce := mul_pos hc_pos (Real.rpow_pos_of_pos hε α)
  have hlen_pos : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  set t₀ : ℝ := 1 - ce / (√2 * σ)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hlen_pos).mpr hce_le), by linarith [div_pos hce_pos hlen_pos]⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 - t₀) * σ, -t₀ * σ]
  have hz₀_seg : z₀ ∈ motivatingADMMSegment σ := ⟨t₀, ht₀_mem, rfl⟩
  have hz₀_dF : Metric.infDist z₀ (motivatingADMMEndpoint σ) = ce := by
    rw [infDist_endpoint_of_segment_param hσ.le ht₀_mem, show 1 - t₀ = ce / (√2 * σ) by ring]
    field_simp [hσ.ne']
  have hz₀_S : z₀ ∈ S ε := ⟨hz₀_seg, hz₀_dF.symm.le⟩
  have hfix := fixedPoints_admmMap_motivatingCenterParam_of_pos (σ := σ) (τ := τ) hσ hτ hε
  have hdisj : Disjoint (S ε) (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
    rw [hfix, Set.disjoint_singleton_right]; intro hmem
    have h0 := hε.trans_le ((le_max_right _ _).trans
      (dist_center_bounds_of_mem_segment hσ.le hε.le hmem.1).1)
    simp at h0
  have hmax_pos : 0 < max ce ε := lt_max_of_lt_right hε
  obtain ⟨hbdd, hmod_le⟩ := vanishingModulus_le_of_forall_le (S := S) (L := (ε / √2) / max ce ε)
    (by positivity) fun z hz ↦ by
      have hd_ge : max ce ε ≤
          Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
        rw [hfix, Metric.infDist_singleton]
        exact (max_le_max_right ε hz.2).trans
          (dist_center_bounds_of_mem_segment hσ.le hε.le hz.1).1
      rw [norm_residualMap_on_segment hσ hτ hε.le hz.1]
      calc ε / √2 = ((ε / √2) / max ce ε) * max ce ε := (div_mul_cancel₀ _ hmax_pos.ne').symm
        _ ≤ ((ε / √2) / max ce ε) *
              Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
  have hd₀_le :
      Metric.infDist z₀ (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) ≤ ce + ε := by
    rw [hfix, Metric.infDist_singleton]
    exact (dist_center_bounds_of_mem_segment hσ.le hε.le hz₀_seg).2.trans_eq (by rw [hz₀_dF])
  have hd₀_pos :
      0 < Metric.infDist z₀ (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
    rw [hfix, Metric.infDist_singleton]
    exact hε.trans_le ((le_max_right _ _).trans
      (dist_center_bounds_of_mem_segment hσ.le hε.le hz₀_seg).1)
  have hlow_z₀ :
      (ε / √2) / (ce + ε) ≤ vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε := by
    calc (ε / √2) / (ce + ε)
        ≤ (ε / √2) / Metric.infDist z₀ (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) :=
          div_le_div_of_nonneg_left (by positivity) hd₀_pos hd₀_le
      _ = ‖residualMap (admmMap K σ τ) (motivatingCenterParam ε) z₀‖ /
            Metric.infDist z₀ (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
          rw [norm_residualMap_on_segment hσ hτ hε.le hz₀_seg]
      _ ≤ vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε :=
          le_csSup hbdd ⟨z₀, hz₀_S, rfl⟩
  exact ⟨⟨z₀, hz₀_S⟩, hdisj, hbdd, hlow_z₀, hmod_le⟩

private lemma eventually_trimmed_le_len {σ c_star α : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α)
    (hc_le : α = 0 → c_star ≤ √2 * σ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), c_star * ε ^ α ≤ √2 * σ := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact Eventually.of_forall fun _ ↦ by simpa using hc_le rfl
  · have htend0 : Tendsto (fun ε : ℝ ↦ ε ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero hα_pos)
    have htend : Tendsto (fun ε : ℝ ↦ c_star * ε ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using htend0.const_mul c_star
    exact ((tendsto_order.mp htend).2 (√2 * σ) (by positivity)).mono fun _ h ↦ h.le

/-- For $\alpha \in [0, 1)$ and $c_\star > 0$ (with $c_\star \le \sqrt{2}\sigma$ when $\alpha = 0$),
`motivatingADMMTrimmed σ c_star α` is an ASR family with $\mu_\varepsilon \equiv 0$ and exact
scaling $\rho_\varepsilon = \Theta(\varepsilon^{1 - \alpha})$. -/
theorem isAfterimageSlowRegionFamily_motivatingADMMTrimmed_of_lt_one {σ τ c_star α : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) (hc_pos : 0 < c_star)
    (hα_nn : 0 ≤ α) (hα_lt : α < 1) (hc_le : α = 0 → c_star ≤ √2 * σ) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    IsAfterimageSlowRegionFamily (admmMetricOp τ) (admmMap K σ τ)
      motivatingCenterParam (fun _ ↦ motivatingLimitParam)
      (motivatingADMMTrimmed σ c_star α) ∧
    vanishingModulus (admmMap K σ τ) motivatingCenterParam (motivatingADMMTrimmed σ c_star α)
      =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (1 - α)) := by
  let K := ProperCone.nonnegOrthant (Fin 2); let S := motivatingADMMTrimmed σ c_star α
  have htend_1α : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero (sub_pos.mpr hα_lt))
  have hev_dom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ c_star * ε ^ α := by
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_order.mp htend_1α).2 c_star hc_pos] with ε hε hlt
    have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hε α).le
    rwa [← Real.rpow_add hε (1 - α) α, sub_add_cancel, Real.rpow_one] at hmul
  have hev_sand :=
    ((eventually_mem_nhdsWithin.and (eventually_trimmed_le_len hσ hα_nn hc_le)).and hev_dom).mono
      fun ε ⟨⟨(hε : 0 < ε), hlen⟩, hdom⟩ ↦
        And.intro hε (And.intro hdom (trimmed_modulus_sandwich hσ hτ.1.ne' hc_pos hε hlen))
  have htheta : vanishingModulus (admmMap K σ τ) motivatingCenterParam S
      =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (1 - α)) := by
    refine ⟨IsBigO.of_bound (1 / (√2 * c_star))
      (hev_sand.mono fun ε ⟨hε, hdom, _, _, _, _, hupp⟩ ↦ ?_),
      IsBigO.of_bound (2 * √2 * c_star)
      (hev_sand.mono fun ε ⟨hε, hdom, _, _, _, hlow, _⟩ ↦ ?_)⟩
    · rw [Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _),
        Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
      rw [max_eq_left hdom] at hupp
      refine hupp.trans_eq ?_
      rw [Real.rpow_sub hε, Real.rpow_one]
      field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hε α).ne']
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg hε.le _),
        Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _)]
      have hpos_ce : 0 < c_star * ε ^ α := mul_pos hc_pos (Real.rpow_pos_of_pos hε α)
      have h1 : (ε / √2) / (2 * (c_star * ε ^ α)) ≤ (ε / √2) / (c_star * ε ^ α + ε) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hrw : ε ^ (1 - α) = (2 * √2 * c_star) * ((ε / √2) / (2 * (c_star * ε ^ α))) := by
        rw [Real.rpow_sub hε, Real.rpow_one]; field_simp [hc_pos.ne', hpos_ce.ne']
      rw [hrw]
      exact mul_le_mul_of_nonneg_left (h1.trans hlow) (by positivity)
  have hSR : IsSlowRegionFamily (admmMap K σ τ) motivatingCenterParam S :=
    ⟨hev_sand.mono fun _ ⟨_, _, hne, hdisj, _⟩ ↦ ⟨hne, hdisj⟩,
      hev_sand.mono fun _ ⟨_, _, _, _, hbdd, _⟩ ↦ hbdd, htheta.1.trans_tendsto htend_1α⟩
  have hv0 : forwardDrift (admmMetricOp τ) (admmMap K σ τ) motivatingLimitParam = 0 :=
    fst_paramTag_eq_zero_iff.mp (congrArg Prod.fst (paramTag_admm_motivatingLimitParam hσ hτ))
  refine ⟨⟨hSR, fun _ ↦ 0, Eventually.of_forall fun _ ↦ le_rfl, tendsto_const_nhds,
    Eventually.of_forall fun _ z hz ↦ ?_⟩, htheta⟩
  have hz_fix : z ∈ fixedPoints (admmMap K σ τ motivatingLimitParam) := by
    rw [fixedPoints_admmMap_motivatingLimitParam hσ hτ.1.ne']; exact hz.1
  rw [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hz_fix, hv0, sub_self, norm_zero]

/-- For $\alpha \ge 1$ and any $c_\star > 0$, the trimmed-margin slice saturates at
$\rho_\varepsilon = \Theta(1)$ and is **not** a slow region family. -/
theorem vanishingModulus_motivatingADMMTrimmed_isTheta_const_of_one_le {σ τ c_star α : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hc_pos : 0 < c_star) (hα : 1 ≤ α) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    vanishingModulus (admmMap K σ τ) motivatingCenterParam (motivatingADMMTrimmed σ c_star α)
      =Θ[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) ∧
    ¬ IsSlowRegionFamily (admmMap K σ τ) motivatingCenterParam
      (motivatingADMMTrimmed σ c_star α) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let S := motivatingADMMTrimmed σ c_star α
  have hα_nn : 0 ≤ α := zero_le_one.trans hα
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ c_star * ε ^ α ≤ √2 * σ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      eventually_trimmed_le_len (c_star := c_star) hσ hα_nn fun h0 ↦ by linarith] with
      ε ⟨h0, h1⟩ hlen
    exact ⟨h0, h1.le, hlen⟩
  have hbounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 / (√2 * (c_star + 1)) ≤ vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε ∧
        vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε ≤ 1 / √2 := by
    refine hev.mono fun ε ⟨hε, hε1, hlen⟩ ↦ ?_
    obtain ⟨_, _, _, hlow, hupp⟩ := trimmed_modulus_sandwich hσ hτ hc_pos hε hlen
    have hrpow_le : ε ^ α ≤ ε := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε1 hα
    have hce_le : c_star * ε ^ α ≤ c_star * ε := mul_le_mul_of_nonneg_left hrpow_le hc_pos.le
    refine ⟨?_, ?_⟩
    · calc 1 / (√2 * (c_star + 1))
          = (ε / √2) / ((c_star + 1) * ε) := by
              field_simp [hε.ne', (by positivity : c_star + 1 ≠ 0)]
        _ ≤ (ε / √2) / (c_star * ε ^ α + ε) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ ≤ vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε := hlow
    · calc vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε
          ≤ (ε / √2) / max (c_star * ε ^ α) ε := hupp
        _ ≤ (ε / √2) / ε := div_le_div_of_nonneg_left (by positivity) hε (le_max_right _ _)
        _ = 1 / √2 := by field_simp [hε.ne']
  have htheta : vanishingModulus (admmMap K σ τ) motivatingCenterParam S
      =Θ[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    refine ⟨IsBigO.of_bound (1 / √2) (hbounds.mono fun ε ⟨_, hu⟩ ↦ ?_),
      IsBigO.of_bound (√2 * (c_star + 1)) (hbounds.mono fun ε ⟨hl, _⟩ ↦ ?_)⟩
    · simpa [Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _)] using hu
    · rw [Real.norm_eq_abs, abs_one, Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _)]
      have hc1 : 0 < √2 * (c_star + 1) := by positivity
      calc (1 : ℝ) = (√2 * (c_star + 1)) * (1 / (√2 * (c_star + 1))) := by field_simp [hc1.ne']
        _ ≤ (√2 * (c_star + 1)) * vanishingModulus (admmMap K σ τ) motivatingCenterParam S ε :=
            mul_le_mul_of_nonneg_left hl hc1.le
  refine ⟨htheta, fun hSR ↦ ?_⟩
  obtain ⟨_, ⟨hl, _⟩, hlt_ε⟩ :=
    (hbounds.and ((tendsto_order.mp hSR.tendsto_vanishingModulus).2
      (1 / (√2 * (c_star + 1))) (by positivity))).exists
  exact absurd hl hlt_ε.not_ge

/-- Sharp slow-region characterization for the trimmed-margin ADMM family ($\alpha \ge 0$):
`IsSlowRegionFamily` holds if and only if $\alpha < 1$. -/
theorem isSlowRegionFamily_motivatingADMMTrimmed_iff {σ τ c_star α : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) (hc_pos : 0 < c_star)
    (hα_nn : 0 ≤ α) (hc_le : α = 0 → c_star ≤ √2 * σ) :
    IsSlowRegionFamily (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ)
      motivatingCenterParam (motivatingADMMTrimmed σ c_star α) ↔ α < 1 := by
  refine ⟨fun hSR ↦ ?_, fun hlt ↦
    (isAfterimageSlowRegionFamily_motivatingADMMTrimmed_of_lt_one hσ hτ hc_pos hα_nn hlt
      hc_le).1.isSlowRegionFamily⟩
  by_contra hge; push Not at hge
  exact (vanishingModulus_motivatingADMMTrimmed_isTheta_const_of_one_le hσ hτ.1.ne' hc_pos hge).2
    hSR

/-- Sharp afterimage slow-region characterization for the trimmed-margin ADMM family
($\alpha \ge 0$): `IsAfterimageSlowRegionFamily` holds if and only if $\alpha < 1$. -/
theorem isAfterimageSlowRegionFamily_motivatingADMMTrimmed_iff {σ τ c_star α : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) (hc_pos : 0 < c_star)
    (hα_nn : 0 ≤ α) (hc_le : α = 0 → c_star ≤ √2 * σ) :
    IsAfterimageSlowRegionFamily (admmMetricOp τ)
      (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) motivatingCenterParam
      (fun _ ↦ motivatingLimitParam) (motivatingADMMTrimmed σ c_star α) ↔ α < 1 :=
  ⟨fun hASR ↦ (isSlowRegionFamily_motivatingADMMTrimmed_iff hσ hτ hc_pos hα_nn hc_le).mp
    hASR.isSlowRegionFamily,
    fun hlt ↦ (isAfterimageSlowRegionFamily_motivatingADMMTrimmed_of_lt_one hσ hτ hc_pos hα_nn hlt
      hc_le).1⟩

end MarginFamilies

/-! ### 5. Off-Segment Ratios, Singletons, Fast Ray, and Halpern Plateau -/

section SingletonsFastRayAndPlateau

/-- Uniform positive lower bound on the residual-to-distance ratio across any nonempty compact set
$C \subseteq \mathbb{R}^2 \setminus \mathcal{L}_\sigma$. -/
theorem exists_pos_eventually_forall_mem_le_ratio_admm_off_segment {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (hC_disj : Disjoint C (motivatingADMMSegment σ)) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    ∃ m₀ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ C,
      m₀ ≤ ‖residualMap (admmMap K σ τ) (motivatingCenterParam ε) z‖ /
        Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm_motivatingParamSet hσ hτ
  have hθ_mem : motivatingLimitParam ∈ motivatingParamSet := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hcont : Continuous (fun z ↦ ‖residualMap (admmMap K σ τ) motivatingLimitParam z‖) :=
    ((hAss.continuous_map hθ_mem).sub continuous_id).norm
  obtain ⟨z_min, hz_minC, hz_min⟩ := hC_comp.exists_isMinOn hC_ne hcont.continuousOn
  set m := ‖residualMap (admmMap K σ τ) motivatingLimitParam z_min‖
  have hm_pos : 0 < m := by
    refine norm_pos_iff.mpr (mt (residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mp ?_)
    rw [fixedPoints_admmMap_motivatingLimitParam hσ hτ.1.ne']
    exact hC_disj.notMem_of_mem_left hz_minC
  obtain ⟨R, hR⟩ := hC_comp.isBounded.subset_closedBall (WithLp.toLp 2 ![0, -σ])
  set M := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨(m / 2) / M, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < min 1 ((m / 2) * √2))] with ε ⟨hε0, hε1⟩ z hzC
  have hε_le1 : ε ≤ 1 := hε1.le.trans (min_le_left _ _)
  have hε_lem : ε / √2 ≤ m / 2 :=
    (div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr (hε1.le.trans (min_le_right _ _))
  have hm_z : m ≤ ‖residualMap (admmMap K σ τ) motivatingLimitParam z‖ := hz_min hzC
  have htri := norm_add_le (residualMap (admmMap K σ τ) (motivatingCenterParam ε) z)
    (residualMap (admmMap K σ τ) motivatingLimitParam z -
      residualMap (admmMap K σ τ) (motivatingCenterParam ε) z)
  rw [add_sub_cancel, norm_sub_rev,
    norm_residualMap_admmMap_motivatingCenterParam_sub_of_nonneg σ τ hε0.le z] at htri
  have hres_low : m / 2 ≤ ‖residualMap (admmMap K σ τ) (motivatingCenterParam ε) z‖ := by linarith
  have hfix := fixedPoints_admmMap_motivatingCenterParam_of_pos (σ := σ) (τ := τ) hσ hτ.1.ne' hε0
  have hd_upp : Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) ≤ M := by
    rw [hfix, Metric.infDist_singleton, dist_eq_norm]
    have hzR : ‖z - WithLp.toLp 2 ![0, -σ]‖ ≤ max R 0 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hzC : _ ≤ R).trans (le_max_left R 0)
    have hsub : z - WithLp.toLp 2 ![ε, -σ] =
        (z - WithLp.toLp 2 ![0, -σ]) - WithLp.toLp 2 ![ε, 0] := vec2_ext (by simp) (by simp)
    have heps : ‖(WithLp.toLp 2 ![ε, 0] : EuclideanSpace ℝ (Fin 2))‖ = ε := by
      rw [norm_vec2, show ε ^ 2 + 0 ^ 2 = ε ^ 2 by ring, Real.sqrt_sq hε0.le]
    calc ‖z - WithLp.toLp 2 ![ε, -σ]‖
        ≤ ‖z - WithLp.toLp 2 ![0, -σ]‖ + ‖(WithLp.toLp 2 ![ε, 0] : EuclideanSpace ℝ (Fin 2))‖ := by
          rw [hsub]; exact norm_sub_le _ _
      _ ≤ max R 0 + 1 := by rw [heps]; linarith
  have hd_pos : 0 < Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
    have hz_ne : z ≠ WithLp.toLp 2 ![ε, -σ] := fun heq ↦ by
      have hmem : z ∈ fixedPoints (admmMap K σ τ (motivatingCenterParam ε)) := by
        rw [hfix]; exact Set.mem_singleton_iff.mpr heq
      rw [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hmem, norm_zero] at hres_low
      linarith
    rw [hfix, Metric.infDist_singleton, dist_pos]; exact hz_ne
  exact (div_le_div_of_nonneg_left (by positivity) hd_pos hd_upp).trans
    (div_le_div_of_nonneg_right hres_low hd_pos.le)

/-- At the collapse endpoint $(0, -\sigma)$, the singleton vanishing modulus equals $1 / \sqrt{2}$
identically for all $\varepsilon > 0$. -/
theorem vanishingModulus_admmMap_motivatingADMMEndpoint {σ τ ε : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hε : 0 < ε) :
    vanishingModulus (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ) motivatingCenterParam
      (fun _ ↦ motivatingADMMEndpoint σ) ε = 1 / √2 := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let zF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -σ]
  have hzF_seg : zF ∈ motivatingADMMSegment σ :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, vec2_ext (by simp [zF]) (by simp [zF])⟩
  have hdist : Metric.infDist zF (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) = ε := by
    rw [fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ hε, Metric.infDist_singleton,
      dist_eq_norm, show zF - WithLp.toLp 2 ![ε, -σ] = WithLp.toLp 2 ![-ε, 0] from
        vec2_ext (by simp [zF]) (by simp [zF]),
      norm_vec2, show (-ε) ^ 2 + 0 ^ 2 = ε ^ 2 by ring, Real.sqrt_sq hε.le]
  rw [vanishingModulus_apply, srRatioSet_def, motivatingADMMEndpoint_def, Set.image_singleton,
    csSup_singleton, norm_residualMap_on_segment hσ hτ hε.le hzF_seg, hdist]
  field_simp [hε.ne']

/-- Exact classification of $\varepsilon$-independent slow singletons under ADMM:
$\{z\}$ is a slow region family if and only if
$z \in \mathcal{L}_\sigma \setminus \{(0, -\sigma)\}$. -/
theorem isSlowRegionFamily_singleton_motivatingADMM_iff {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) (z : EuclideanSpace ℝ (Fin 2)) :
    IsSlowRegionFamily (admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ)
      motivatingCenterParam (fun _ ↦ {z}) ↔
      z ∈ motivatingADMMSegment σ \ motivatingADMMEndpoint σ := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  constructor
  · intro hSR
    refine ⟨?_, fun hzF ↦ ?_⟩
    · by_contra hz_not
      obtain ⟨m₀, hm₀_pos, hev⟩ := exists_pos_eventually_forall_mem_le_ratio_admm_off_segment hσ hτ
        (Set.singleton_nonempty z) isCompact_singleton (Set.disjoint_singleton_left.mpr hz_not)
      have hev_mod : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          m₀ ≤ vanishingModulus (admmMap K σ τ) motivatingCenterParam (fun _ ↦ {z}) ε :=
        hev.mono fun ε hε ↦ by
          rw [vanishingModulus_apply, srRatioSet_def, Set.image_singleton, csSup_singleton]
          exact hε z (Set.mem_singleton z)
      obtain ⟨_, hge, hlt⟩ :=
        (hev_mod.and ((tendsto_order.mp hSR.tendsto_vanishingModulus).2 m₀ hm₀_pos)).exists
      linarith
    · rw [motivatingADMMEndpoint_def, Set.mem_singleton_iff] at hzF; subst hzF
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          vanishingModulus (admmMap K σ τ) motivatingCenterParam
            (fun _ ↦ motivatingADMMEndpoint σ) ε = 1 / √2 :=
        eventually_mem_nhdsWithin.mono fun ε hε ↦
          vanishingModulus_admmMap_motivatingADMMEndpoint hσ hτ.1.ne' hε
      obtain ⟨_, heq, hlt⟩ := (hev.and
        ((tendsto_order.mp hSR.tendsto_vanishingModulus).2 (1 / √2) (by positivity))).exists
      rw [← motivatingADMMEndpoint_def] at hlt; linarith
  · rintro ⟨hz_seg, hz_neF⟩
    set c₀ := Metric.infDist z (motivatingADMMEndpoint σ)
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]; rw [motivatingADMMEndpoint_def, Metric.infDist_singleton, dist_pos]
      exact Set.notMem_singleton_iff.mp hz_neF
    refine (isSlowRegionFamily_of_majorant (ρ_hat := fun ε ↦ ε / (√2 * c₀)) ?_ ?_ ?_ ?_).1
    · refine eventually_mem_nhdsWithin.mono fun ε hε ↦ ⟨Set.singleton_nonempty z, ?_⟩
      rw [fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ.1.ne' hε,
        Set.disjoint_singleton_left, Set.mem_singleton_iff]
      intro heq
      have hb : c₀ ≤ dist z (WithLp.toLp 2 ![ε, -σ]) :=
        (le_max_left _ _).trans (dist_center_bounds_of_mem_segment hσ.le hε.le hz_seg).1
      rw [heq, dist_self] at hb; linarith
    · exact eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by positivity
    · refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) w hw ↦ ?_
      rw [Set.mem_singleton_iff.mp hw, norm_residualMap_on_segment hσ hτ.1.ne' hε.le hz_seg]
      have hd_ge :
          c₀ ≤ Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) := by
        rw [fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ.1.ne' hε,
          Metric.infDist_singleton]
        exact (le_max_left _ _).trans (dist_center_bounds_of_mem_segment hσ.le hε.le hz_seg).1
      calc ε / √2 = (ε / (√2 * c₀)) * c₀ := by field_simp [hc₀_pos.ne']
        _ ≤ (ε / (√2 * c₀)) *
              Metric.infDist z (fixedPoints (admmMap K σ τ (motivatingCenterParam ε))) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
    · have htend : Tendsto (fun ε : ℝ ↦ (1 / (√2 * c₀)) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
          (1 / (√2 * c₀))
      exact htend.congr fun _ ↦ by ring

private lemma admmMap_motivatingCenterParam_coords (σ τ ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let p0 := max (z.ofLp 0) 0; let p1 := max (z.ofLp 1) 0
    let r := (p0 - p1 - ε) / 2; let s := τ * ((z.ofLp 0 - p0 + σ + (z.ofLp 1 - p1)) / 2)
    admmMap K σ τ (motivatingCenterParam ε) z =
      WithLp.toLp 2 ![z.ofLp 0 - r - s, z.ofLp 1 + r - s] := by
  intro K p0 p1 r s
  have hpol : -(ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2)))).proj (-z) =
      z - K.proj z := by
    have hm := K.add_polar_proj_eq_self z
    rw [K.polar_proj_eq_neg_innerDual_proj_neg] at hm
    calc -(ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2)))).proj (-z)
        = (K.proj z + -(ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2)))).proj (-z)) -
            K.proj z := by abel
      _ = z - K.proj z := by rw [hm]
  rw [admmMap_def, hpol]
  simp only [motivatingCenterParam_def, moorePenrose_motivatingOp, motivatingCost_def,
    rangeAdjProj_motivatingOp, kerOpProj_motivatingOp]
  refine vec2_ext ?_ ?_ <;>
  · simp only [K, ProperCone.nonnegOrthant_proj_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, p0, p1, r, s]
    ring

/-- Fast-ray collapse at $\sigma = \tau = 1$: every state $z_0 = (t, t - 1)$ with $t \le 0$ maps in
one ADMM step to $(\varepsilon / 2, -1 - \varepsilon / 2)$. -/
theorem admmMap_motivatingCenterParam_fastRay {t : ℝ} (ht : t ≤ 0) (ε : ℝ) :
    admmMap (ProperCone.nonnegOrthant (Fin 2)) 1 1 (motivatingCenterParam ε)
      (WithLp.toLp 2 ![t, t - 1]) = WithLp.toLp 2 ![ε / 2, -1 - ε / 2] := by
  rw [admmMap_motivatingCenterParam_coords]
  have hp0 : max t 0 = 0 := max_eq_right ht
  have hp1 : max (t - 1) 0 = 0 := max_eq_right (by linarith)
  refine vec2_ext ?_ ?_ <;> simp [hp0, hp1] <;> ring

private lemma admmMap_motivatingCenterParam_quadrant {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw0 : 0 ≤ ε + w.ofLp 0) (hw1 : -1 + w.ofLp 1 ≤ 0) :
    admmMap (ProperCone.nonnegOrthant (Fin 2)) 1 1 (motivatingCenterParam ε)
      (WithLp.toLp 2 ![ε, -1] + w) =
      WithLp.toLp 2 ![ε, -1] +
        WithLp.toLp 2 ![(w.ofLp 0 - w.ofLp 1) / 2, (w.ofLp 0 + w.ofLp 1) / 2] := by
  rw [admmMap_motivatingCenterParam_coords]
  have hp0 : max ((WithLp.toLp 2 ![ε, -1] + w).ofLp 0) 0 = ε + w.ofLp 0 :=
    max_eq_left (by simpa using hw0)
  have hp1 : max ((WithLp.toLp 2 ![ε, -1] + w).ofLp 1) 0 = 0 :=
    max_eq_right (by simpa using hw1)
  refine vec2_ext ?_ ?_ <;> (rw [hp0, hp1]; simp; ring)

/-- Exact geometric convergence along the fast ray ($\sigma = \tau = 1$): for $t \le 0$,
$0 < \varepsilon \le \sqrt{2}$, and every $k \ge 1$,
$\mathrm{dist}((T_{\theta_\varepsilon^{\mathrm{c}}})^k(t, t - 1), \{(\varepsilon, -1)\}) =
\varepsilon (\sqrt{2})^{-k} = \varepsilon \cdot 2^{-k / 2}$. -/
theorem infDist_iterate_admmMap_fastRay {t ε : ℝ} (ht : t ≤ 0) (hε : 0 < ε)
    (hε_le : ε ≤ √2) {k : ℕ} (hk : 1 ≤ k) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let zk := (admmMap K 1 1 (motivatingCenterParam ε))^[k] (WithLp.toLp 2 ![t, t - 1])
    Metric.infDist zk {WithLp.toLp 2 ![ε, -1]} = ε * (√2)⁻¹ ^ k ∧
      Metric.infDist zk {WithLp.toLp 2 ![ε, -1]} = ε * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  let K := ProperCone.nonnegOrthant (Fin 2); let T := admmMap K 1 1 (motivatingCenterParam ε)
  let Fε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, -1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hinv_le1 : (√2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hnorm_iter : ∀ n : ℕ,
      ‖T^[n + 1] (WithLp.toLp 2 ![t, t - 1]) - Fε‖ = ε * (√2)⁻¹ ^ (n + 1) := by
    intro n; induction n with
    | zero =>
      change ‖admmMap K 1 1 (motivatingCenterParam ε) (WithLp.toLp 2 ![t, t - 1]) - Fε‖ =
        ε * (√2)⁻¹ ^ 1
      rw [pow_one, admmMap_motivatingCenterParam_fastRay ht ε,
        show (WithLp.toLp 2 ![ε / 2, -1 - ε / 2] : EuclideanSpace ℝ (Fin 2)) - Fε =
          WithLp.toLp 2 ![-(ε / 2), -(ε / 2)] from
          vec2_ext (by simp [Fε]; ring) (by simp [Fε]; ring),
        norm_vec2, show (-(ε / 2)) ^ 2 + (-(ε / 2)) ^ 2 = ε ^ 2 / 2 by ring,
        Real.sqrt_div (sq_nonneg ε) 2, Real.sqrt_sq hε.le, div_eq_mul_inv]
    | succ n ih =>
      set w := T^[n + 1] (WithLp.toLp 2 ![t, t - 1]) - Fε
      have hpow_le : (√2 : ℝ)⁻¹ ^ (n + 1) ≤ (√2)⁻¹ := by
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (by positivity) hinv_le1 n).trans_eq (one_pow n))
          (by positivity)).trans_eq (one_mul _)
      have hw_le : ‖w‖ ≤ ε * (√2)⁻¹ := ih.le.trans (mul_le_mul_of_nonneg_left hpow_le hε.le)
      have hw_min : ‖w‖ ≤ min ε 1 := le_min (hw_le.trans (mul_le_of_le_one_right hε.le hinv_le1))
        (hw_le.trans ((mul_le_mul_of_nonneg_right hε_le (by positivity)).trans_eq
          (mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two))))
      have hw0 : 0 ≤ ε + w.ofLp 0 := by
        have h0 : |w.ofLp 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
        linarith [(abs_le.mp h0).1, hw_min.trans (min_le_left _ _)]
      have hw1 : -1 + w.ofLp 1 ≤ 0 := by
        have h1 : |w.ofLp 1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
        linarith [(abs_le.mp h1).2, hw_min.trans (min_le_right _ _)]
      have hstep : T (T^[n + 1] (WithLp.toLp 2 ![t, t - 1])) - Fε =
          WithLp.toLp 2 ![(w.ofLp 0 - w.ofLp 1) / 2, (w.ofLp 0 + w.ofLp 1) / 2] := by
        have hsplit : T^[n + 1] (WithLp.toLp 2 ![t, t - 1]) = Fε + w := by dsimp only [w]; abel
        rw [hsplit]
        dsimp only [T, K, Fε]
        rw [admmMap_motivatingCenterParam_quadrant hw0 hw1, add_sub_cancel_left]
      have hrot : ((w.ofLp 0 - w.ofLp 1) / 2) ^ 2 + ((w.ofLp 0 + w.ofLp 1) / 2) ^ 2 =
          ‖w‖ ^ 2 / 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [Function.iterate_succ_apply', hstep, norm_vec2, hrot, Real.sqrt_div (sq_nonneg ‖w‖) 2,
        Real.sqrt_sq (norm_nonneg w), ih, div_eq_mul_inv, mul_assoc, ← pow_succ (√2)⁻¹ (n + 1)]
  have hd : Metric.infDist (T^[m + 1] (WithLp.toLp 2 ![t, t - 1])) {Fε} =
      ε * (√2)⁻¹ ^ (m + 1) := by
    rw [Metric.infDist_singleton, dist_eq_norm, hnorm_iter m]
  refine ⟨hd, hd.trans ?_⟩
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (_ ^ _), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 1; ring

/-- Standard anchor-fixed Halpern iteration
$z^{(0)} = z_0$, $z^{(k+1)} = \frac{1}{k + 2} z_0 + \frac{k + 1}{k + 2} T(z^{(k)})$. -/
noncomputable def halpernIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H → H) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => (1 / (k + 2 : ℝ)) • z₀ + ((k + 1 : ℝ) / (k + 2 : ℝ)) • T (halpernIter T z₀ k)

/-- Stepwise definitional formula for `halpernIter`. -/
theorem halpernIter_def {H : Type*} [AddCommGroup H] [Module ℝ H] (T : H → H) (z₀ : H) :
    ∀ k : ℕ, halpernIter T z₀ k =
      match k with
      | 0 => z₀
      | m + 1 => (1 / (m + 2 : ℝ)) • z₀ + ((m + 1 : ℝ) / (m + 2 : ℝ)) • T (halpernIter T z₀ m)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem halpernIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H] (T : H → H) (z₀ : H) :
    halpernIter T z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem halpernIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H → H) (z₀ : H) (k : ℕ) :
    halpernIter T z₀ (k + 1) =
      (1 / (k + 2 : ℝ)) • z₀ + ((k + 1 : ℝ) / (k + 2 : ℝ)) • T (halpernIter T z₀ k) := rfl

/-- Identification of `halpernIter` with `MonotoneOperator.halpernIter` at anchor $u = z_0$ and
schedule $\lambda_k = 1 / (k + 2)$. -/
theorem halpernIter_eq_monotoneOperator {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H → H) (z₀ : H) (k : ℕ) :
    halpernIter T z₀ k = MonotoneOperator.halpernIter T z₀ (fun n ↦ 1 / (n + 2 : ℝ)) z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [halpernIter_succ, MonotoneOperator.halpernIter_succ, ih]
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    rw [show 1 - 1 / (k + 2 : ℝ) = (k + 1 : ℝ) / (k + 2 : ℝ) by field_simp [hk2]; ring]

/-- Plain Picard translation along any carrier $L$ on which $T z = z + d$: as long as all
preceding iterates $0 \le j < k$ lie in $L$, $T^k(z_0) = z_0 + k \cdot d$. -/
theorem iterate_eq_add_smul_of_forall_mem {H : Type*} [AddCommGroup H] [Module ℝ H]
    {L : Set H} {T : H → H} {d z₀ : H} (hT : ∀ z ∈ L, T z = z + d) :
    ∀ {k : ℕ}, (∀ j < k, T^[j] z₀ ∈ L) → T^[k] z₀ = z₀ + (k : ℝ) • d
  | 0, _ => by simp
  | k + 1, hmem => by
    have ih := iterate_eq_add_smul_of_forall_mem hT fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)
    rw [Function.iterate_succ_apply', hT _ (hmem k (Nat.lt_succ_self k)), ih]
    push_cast; rw [add_smul, one_smul, add_assoc]

/-- Halpern half-speed translation along any carrier $L$ on which $T z = z + d$: as long as all
preceding Halpern iterates $0 \le j < k$ lie in $L$,
$\mathrm{halpernIter}(T, z_0, k) = z_0 + (k / 2) \cdot d$. -/
theorem halpernIter_eq_add_half_smul_of_forall_mem {H : Type*} [AddCommGroup H] [Module ℝ H]
    {L : Set H} {T : H → H} {d z₀ : H} (hT : ∀ z ∈ L, T z = z + d) :
    ∀ {k : ℕ}, (∀ j < k, halpernIter T z₀ j ∈ L) →
      halpernIter T z₀ k = z₀ + ((k : ℝ) / 2) • d
  | 0, _ => by simp
  | k + 1, hmem => by
    have ih := halpernIter_eq_add_half_smul_of_forall_mem hT
      fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    rw [halpernIter_succ, hT _ (hmem k (Nat.lt_succ_self k)), ih,
      show z₀ + ((k : ℝ) / 2) • d + d = z₀ + ((k : ℝ) / 2 + 1) • d by
        rw [add_smul, one_smul, add_assoc],
      smul_add, smul_smul, ← add_assoc, ← add_smul]
    have hc1 : 1 / (k + 2 : ℝ) + (k + 1 : ℝ) / (k + 2 : ℝ) = 1 := by field_simp [hk2]; ring
    have hc2 : ((k + 1 : ℝ) / (k + 2 : ℝ)) * ((k : ℝ) / 2 + 1) = ((k + 1 : ℕ) : ℝ) / 2 := by
      push_cast; field_simp [hk2]
    rw [hc1, one_smul, hc2]

/-- Reflected-Halpern full-speed translation along any carrier $L$ on which $T z = z + d$: for
$R z = 2 T z - z$, as long as all preceding iterates $0 \le j < k$ lie in $L$,
$\mathrm{halpernIter}(R, z_0, k) = z_0 + k \cdot d$. -/
theorem halpernIter_reflected_eq_add_smul_of_forall_mem {H : Type*} [AddCommGroup H] [Module ℝ H]
    {L : Set H} {T : H → H} {d z₀ : H} (hT : ∀ z ∈ L, T z = z + d) {k : ℕ}
    (hmem : ∀ j < k, halpernIter (fun z ↦ (2 : ℝ) • T z - z) z₀ j ∈ L) :
    halpernIter (fun z ↦ (2 : ℝ) • T z - z) z₀ k = z₀ + (k : ℝ) • d := by
  have hR : ∀ z ∈ L, (2 : ℝ) • T z - z = z + (2 : ℝ) • d := fun z hz ↦ by
    rw [hT z hz, smul_add]; module
  rw [halpernIter_eq_add_half_smul_of_forall_mem hR hmem, smul_smul]
  congr 2; ring

/-- On `motivatingADMMSegment σ` ($\sigma > 0$, $\tau \ne 0$), `admmMap` acts as the pure
translation $z \mapsto z + (\varepsilon / 2, -\varepsilon / 2)$. -/
theorem admmMap_motivatingCenterParam_of_mem_segment {σ τ : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0)
    (ε : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ motivatingADMMSegment σ) :
    admmMap (ProperCone.nonnegOrthant (Fin 2)) σ τ (motivatingCenterParam ε) z =
      z + WithLp.toLp 2 ![ε / 2, -(ε / 2)] := by
  have hres := residualMap_on_segment (ε := ε) hσ hτ hz
  rw [residualMap_apply] at hres
  exact (eq_add_of_sub_eq hres).trans (add_comm _ _)

private lemma far_endpoint_add_smul_mem_and_dist {σ ε s : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hs0 : 0 ≤ s) (hs_le : s * ε ≤ σ) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-σ, 0]
    let dε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε / 2, -(ε / 2)]
    z₀ + s • dε ∈ motivatingADMMSegment σ ∧
      σ / √2 ≤ Metric.infDist (z₀ + s • dε) {WithLp.toLp 2 ![ε, -σ]} := by
  intro z₀ dε
  set t : ℝ := (s * ε) / (2 * σ)
  have ht_le_half : t ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 2 * σ)).mpr (by linarith)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have heq : z₀ + s • dε = WithLp.toLp 2 ![-(1 - t) * σ, -t * σ] := by
    refine vec2_ext ?_ ?_ <;>
    · simp only [z₀, dε, t, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hσ.ne']; ring
  have hseg : z₀ + s • dε ∈ motivatingADMMSegment σ := ⟨t, ht_mem, heq.symm⟩
  refine ⟨hseg, ?_⟩
  rw [Metric.infDist_singleton]
  have hd_low := (le_max_left _ _).trans
    (dist_center_bounds_of_mem_segment hσ.le hε.le hseg).1
  have hdF : Metric.infDist (z₀ + s • dε) (motivatingADMMEndpoint σ) = √2 * (1 - t) * σ := by
    rw [heq]; exact infDist_endpoint_of_segment_param hσ.le ht_mem
  have hhalf : σ / √2 ≤ √2 * (1 - t) * σ := by
    have h1 : √2 * (1 / 2) * σ ≤ √2 * (1 - t) * σ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)) hσ.le
    have h2 : σ / √2 = √2 * (1 / 2) * σ := by
      have hs2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_ne_zero'.mpr zero_lt_two)]; nlinarith
    linarith
  exact (hhalf.trans_eq hdF.symm).trans hd_low

private lemma orbit_on_segment_of_step {H : Type*} {L : Set H} {u : ℕ → H} {v : ℕ → H} {N : ℕ}
    (hstep : ∀ m, (∀ j < m, u j ∈ L) → u m = v m)
    (hv : ∀ m ≤ N, v m ∈ L) :
    ∀ m ≤ N, u m = v m ∧ u m ∈ L := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have heq := hstep m fun j hj ↦ (ih j hj (hj.le.trans hm)).2
    exact ⟨heq, heq ▸ hv m hm⟩

/-- $\Theta(\varepsilon^{-1})$ plain-ADMM plateau from the far endpoint $z_0 = (-\sigma, 0)$: for
all $k \le \lfloor \sigma / \varepsilon \rfloor$, the $k$-th iterate equals
$z_0 + k d_\varepsilon \in \mathcal{L}_\sigma$ and stays at distance $\ge \sigma / \sqrt{2}$ from
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$. -/
theorem admm_plain_plateau_motivatingADMMSegment {σ τ ε : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let T := admmMap K σ τ (motivatingCenterParam ε)
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-σ, 0]
    let dε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε / 2, -(ε / 2)]
    ∀ k ≤ ⌊σ / ε⌋₊,
      T^[k] z₀ = z₀ + (k : ℝ) • dε ∧
      T^[k] z₀ ∈ motivatingADMMSegment σ ∧
      σ / √2 ≤ Metric.infDist (T^[k] z₀) (fixedPoints T) := by
  intro K T z₀ dε k hk
  have hbnd : ∀ m ≤ k, (m : ℝ) * ε ≤ σ := fun m hm ↦
    (le_div_iff₀ hε).mp ((Nat.cast_le.mpr (hm.trans hk)).trans (Nat.floor_le (by positivity)))
  obtain ⟨heq, hseg⟩ := orbit_on_segment_of_step (N := k)
    (fun m hm ↦ iterate_eq_add_smul_of_forall_mem
      (fun z hz ↦ admmMap_motivatingCenterParam_of_mem_segment hσ hτ ε hz) hm)
    (fun m hm ↦ (far_endpoint_add_smul_mem_and_dist hσ hε (Nat.cast_nonneg m) (hbnd m hm)).1)
    k le_rfl
  rw [fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ hε]
  exact ⟨heq, hseg,
    heq ▸ (far_endpoint_add_smul_mem_and_dist hσ hε (Nat.cast_nonneg k) (hbnd k le_rfl)).2⟩

/-- $\Theta(\varepsilon^{-1})$ Halpern-ADMM plateau from the far endpoint $z_0 = (-\sigma, 0)$: for
all $k \le \lfloor 2\sigma / \varepsilon \rfloor$, the $k$-th Halpern iterate equals
$z_0 + (k / 2) d_\varepsilon \in \mathcal{L}_\sigma$ and stays at distance $\ge \sigma / \sqrt{2}$
from $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$. -/
theorem admm_halpern_plateau_motivatingADMMSegment {σ τ ε : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let T := admmMap K σ τ (motivatingCenterParam ε)
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-σ, 0]
    let dε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε / 2, -(ε / 2)]
    ∀ k ≤ ⌊2 * σ / ε⌋₊,
      halpernIter T z₀ k = z₀ + ((k : ℝ) / 2) • dε ∧
      halpernIter T z₀ k ∈ motivatingADMMSegment σ ∧
      σ / √2 ≤ Metric.infDist (halpernIter T z₀ k) (fixedPoints T) := by
  intro K T z₀ dε k hk
  have hbnd : ∀ m ≤ k, ((m : ℝ) / 2) * ε ≤ σ := fun m hm ↦ by
    have h1 := (le_div_iff₀ hε).mp
      ((Nat.cast_le.mpr (hm.trans hk)).trans (Nat.floor_le (by positivity)))
    linarith
  obtain ⟨heq, hseg⟩ := orbit_on_segment_of_step (N := k)
    (fun m hm ↦ halpernIter_eq_add_half_smul_of_forall_mem
      (fun z hz ↦ admmMap_motivatingCenterParam_of_mem_segment hσ hτ ε hz) hm)
    (fun m hm ↦ (far_endpoint_add_smul_mem_and_dist hσ hε (by positivity) (hbnd m hm)).1)
    k le_rfl
  rw [fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ hε]
  exact ⟨heq, hseg,
    heq ▸ (far_endpoint_add_smul_mem_and_dist hσ hε (by positivity) (hbnd k le_rfl)).2⟩

/-- $\Theta(\varepsilon^{-1})$ reflected-Halpern ADMM plateau from $z_0 = (-\sigma, 0)$: for
$R_\varepsilon z = 2 T_{\theta_\varepsilon^{\mathrm{c}}} z - z$ and all
$k \le \lfloor \sigma / \varepsilon \rfloor$, the $k$-th Halpern iterate equals
$z_0 + k d_\varepsilon \in \mathcal{L}_\sigma$ and stays at distance $\ge \sigma / \sqrt{2}$ from
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$. -/
theorem admm_reflected_halpern_plateau_motivatingADMMSegment {σ τ ε : ℝ}
    (hσ : 0 < σ) (hτ : τ ≠ 0) (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let T := admmMap K σ τ (motivatingCenterParam ε)
    let R := fun z ↦ (2 : ℝ) • T z - z
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-σ, 0]
    let dε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε / 2, -(ε / 2)]
    ∀ k ≤ ⌊σ / ε⌋₊,
      halpernIter R z₀ k = z₀ + (k : ℝ) • dε ∧
      halpernIter R z₀ k ∈ motivatingADMMSegment σ ∧
      σ / √2 ≤ Metric.infDist (halpernIter R z₀ k) (fixedPoints T) := by
  intro K T R z₀ dε k hk
  have hbnd : ∀ m ≤ k, (m : ℝ) * ε ≤ σ := fun m hm ↦
    (le_div_iff₀ hε).mp ((Nat.cast_le.mpr (hm.trans hk)).trans (Nat.floor_le (by positivity)))
  obtain ⟨heq, hseg⟩ := orbit_on_segment_of_step (N := k)
    (fun m hm ↦ halpernIter_reflected_eq_add_smul_of_forall_mem
      (fun z hz ↦ admmMap_motivatingCenterParam_of_mem_segment hσ hτ ε hz) hm)
    (fun m hm ↦ (far_endpoint_add_smul_mem_and_dist hσ hε (Nat.cast_nonneg m) (hbnd m hm)).1)
    k le_rfl
  rw [fixedPoints_admmMap_motivatingCenterParam_of_pos hσ hτ hε]
  exact ⟨heq, hseg,
    heq ▸ (far_endpoint_add_smul_mem_and_dist hσ hε (Nat.cast_nonneg k) (hbnd k le_rfl)).2⟩

end SingletonsFastRayAndPlateau

end Papers.arxiv_2609_09449
