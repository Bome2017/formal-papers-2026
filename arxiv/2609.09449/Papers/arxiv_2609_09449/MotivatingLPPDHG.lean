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

public import Papers.arxiv_2609_09449.MotivatingLPADMM
public import Papers.arxiv_2609_09449.PDHG

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Motivating Two-Dimensional LP Gallery Under PDHG

Complete analysis of the motivating two-variable nonnegative-orthant linear program
$\min_{x \in \mathbb{R}^2_+} x_1$ subject to $x_1 - x_2 = \varepsilon$ (`arXiv:2609.09449v1`) under
the Chambolle–Pock Primal–Dual Hybrid Gradient (PDHG) method on
$\mathcal{H} = \mathbb{R}^2 \times \mathbb{R}$, formalizing step-size coupling, compact
neighborhoods, fixed-$(\mathcal{A}, c)$ superposition, fixed-point segment collapse, state-free
residual shifts in ambient and dynamic $G_\theta$-norms, fixed- and trimmed-margin afterimage slow
region families, slow singletons, and $\Theta(\varepsilon^{-1})$ plain, Halpern, and
reflected-Halpern plateaus, proved under standard Lean axioms.

## Main declarations

- Standing assumptions, superposition & tags: `pdhg_step_condition_nine_twentieths`,
  `pdhgGamma_motivatingParamSet`, `standingAssumptions_pdhg_closedBall_motivatingLimitParam`,
  `standingAssumptions_pdhg_motivatingParamSet`, `hasConstantResidualDiff_pdhg_motivatingParamSet`,
  `paramTag_pdhg_motivatingLimitParam`, `paramTag_pdhg_motivatingCenterParam`.
- Fixed-point collapse & residual shift: `MotivatingPDHGState`, `motivatingPDHGVec`,
  `motivatingPDHGSegment`, `motivatingPDHGEndpoint`, `fixedPoints_pdhgMap_motivatingLimitParam`,
  `fixedPoints_pdhgMap_motivatingCenterParam_of_pos`,
  `residualMap_pdhgMap_motivatingCenterParam_sub`, `metricNorm_residualMap_pdhgMap_on_segment`.
- Margin ASR families, singletons & plateaus: `motivatingPDHGMargin`, `motivatingPDHGTrimmed`,
  `isAfterimageSlowRegionFamily_motivatingPDHGMargin_faceSelection`,
  `vanishingModulus_motivatingPDHGMargin_eq`,
  `isAfterimageSlowRegionFamily_motivatingPDHGTrimmed_iff`,
  `vanishingModulus_pdhgMap_motivatingPDHGEndpoint`,
  `exists_pos_eventually_forall_mem_le_ratio_pdhg_off_segment`,
  `isSlowRegionFamily_singleton_motivatingPDHG_iff`, `pdhg_plain_plateau_motivatingPDHGSegment`,
  `pdhg_halpern_plateau_motivatingPDHGSegment`,
  `pdhg_reflected_halpern_plateau_motivatingPDHGSegment`.

## Source correspondence

Anchored to `sections/examples.tex`,
`figs/exp1/motivating_example_pdhg.tex`, and
`sections/appendix.tex`:
- `\label{exp:motivating}`, `\label{app:exp:motivating}` (PDHG):
  `pdhg_step_condition_nine_twentieths`, `standingAssumptions_pdhg_closedBall_motivatingLimitParam`,
  `standingAssumptions_pdhg_motivatingParamSet`, `hasConstantResidualDiff_pdhg_motivatingParamSet`,
  `paramTag_pdhg_motivatingLimitParam`, `fixedPoints_pdhgMap_motivatingLimitParam`,
  `fixedPoints_pdhgMap_motivatingCenterParam_of_pos`,
  `residualMap_pdhgMap_motivatingCenterParam_sub`, `metricNorm_residualMap_pdhgMap_on_segment`,
  `vanishingModulus_motivatingPDHGMargin_le`,
  `isAfterimageSlowRegionFamily_motivatingPDHGTrimmed_iff`,
  `vanishingModulus_pdhgMap_motivatingPDHGEndpoint`,
  `exists_pos_eventually_forall_mem_le_ratio_pdhg_off_segment`,
  `isSlowRegionFamily_singleton_motivatingPDHG_iff`, `pdhg_plain_plateau_motivatingPDHGSegment`,
  `pdhg_halpern_plateau_motivatingPDHGSegment`,
  `pdhg_reflected_halpern_plateau_motivatingPDHGSegment`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

/-! ### 1. Step-Size Coupling, Standing Assumptions, Superposition, and Parameter Tags -/

section StandingAndTags

private lemma sqrt_eta_mul_norm_motivatingOp {ηx ηy : ℝ} (hηx : 0 ≤ ηx) (hηy : 0 ≤ ηy) :
    √(ηx * ηy) * ‖motivatingOp‖ = √(2 * ηx * ηy) := by
  rw [norm_motivatingOp, ← Real.sqrt_mul (mul_nonneg hηx hηy) 2,
    show ηx * ηy * 2 = 2 * ηx * ηy by ring]

/-- Concrete step-size witness $\eta_x = \eta_y = 9 / 20 = 0.45$ satisfying $\eta_x, \eta_y > 0$
and $\sqrt{2 \eta_x \eta_y} < 1$. -/
theorem pdhg_step_condition_nine_twentieths :
    (0 : ℝ) < 9 / 20 ∧ √(2 * (9 / 20 : ℝ) * (9 / 20)) < 1 :=
  ⟨by norm_num, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- Exact PDHG step-size coupling $\gamma_U = \sqrt{2 \eta_x \eta_y}$ on `motivatingParamSet`. -/
theorem pdhgGamma_motivatingParamSet {ηx ηy : ℝ} (hηx : 0 ≤ ηx) (hηy : 0 ≤ ηy) :
    pdhgGamma ηx ηy motivatingParamSet = √(2 * ηx * ηy) := by
  have himg : ((fun θ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ ↦ √(ηx * ηy) * ‖θ.op‖) ''
      motivatingParamSet) = {√(2 * ηx * ηy)} := by
    ext r; simp only [Set.mem_image, motivatingParamSet_def, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; exact sqrt_eta_mul_norm_motivatingOp hηx hηy
    · rintro rfl; exact ⟨motivatingLimitParam, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        sqrt_eta_mul_norm_motivatingOp hηx hηy⟩
  rw [pdhgGamma_def, himg, csSup_singleton]

/-- For every $r_0 > 0$, `motivatingCenterParam` is a center family in $\overline{B}(\bar{\theta},
r_0)$ converging to `motivatingLimitParam`. -/
theorem isCenterFamily_motivatingCenterParam_closedBall_of_pos {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsCenterFamily (ProperCone.nonnegOrthant (Fin 2))
      (Metric.closedBall motivatingLimitParam r₀)
      motivatingLimitParam motivatingCenterParam := by
  refine IsCenterFamily.of_isClosed Metric.isClosed_closedBall ?_
    (by simpa only [motivatingCenterParam_zero] using
      (continuous_motivatingCenterParam.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ε ⟨hε0, hε1⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_motivatingCenterParam_sub_limit_of_nonneg hε0.le]
  exact ⟨hε1.le, mem_kktDomain_motivatingCenterParam hε0.le⟩

/-- Whenever $\eta_x, \eta_y > 0$ and $\sqrt{2 \eta_x \eta_y} < 1$, there exists $r_0 > 0$ such
that on $U = \overline{B}(\bar{\theta}, r_0)$ the PDHG coupling satisfies $\gamma_U < 1$,
`motivatingCenterParam` is a center family in $U$, and `StandingAssumptions` holds for PDHG. -/
theorem standingAssumptions_pdhg_closedBall_motivatingLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(2 * ηx * ηy) < 1) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    ∃ r₀ > 0,
      let U := Metric.closedBall motivatingLimitParam r₀
      pdhgGamma ηx ηy U < 1 ∧
      IsCenterFamily K U motivatingLimitParam motivatingCenterParam ∧
      ∃ L_U : ℝ → ℝ, StandingAssumptions K U (pdhgMap K ηx ηy) (pdhgMetricOp ηx ηy)
        (fun _ ↦ 1 / 2) ((1 - pdhgGamma ηx ηy U) * (max ηx ηy)⁻¹)
        ((1 + pdhgGamma ηx ηy U) * (min ηx ηy)⁻¹) L_U := by
  set γ₀ := √(2 * ηx * ηy); set s := √(ηx * ηy)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hηx hηy)
  set r₀ := (1 - γ₀) / (2 * s)
  have hr₀_pos : 0 < r₀ := div_pos (sub_pos.mpr hstep) (by positivity)
  let U := Metric.closedBall motivatingLimitParam r₀
  have hne : U.Nonempty := ⟨motivatingLimitParam, Metric.mem_closedBall_self hr₀_pos.le⟩
  have hγ_le : pdhgGamma ηx ηy U ≤ (1 + γ₀) / 2 := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨θ, hθ, rfl⟩
    have hdist : ‖θ - motivatingLimitParam‖ ≤ r₀ := by
      simpa [U, Metric.mem_closedBall, dist_eq_norm] using hθ
    have hop_le : ‖θ.op‖ ≤ ‖motivatingOp‖ + r₀ := by
      calc ‖θ.op‖ = ‖motivatingOp + (θ - motivatingLimitParam).op‖ := by
            rw [motivatingLimitParam_def, ConicLPParam.sub_op, add_sub_cancel]
        _ ≤ ‖motivatingOp‖ + r₀ := (norm_add_le _ _).trans
            (add_le_add_right ((ConicLPParam.op_norm_le_norm _).trans hdist) _)
    calc s * ‖θ.op‖ ≤ s * (‖motivatingOp‖ + r₀) := mul_le_mul_of_nonneg_left hop_le hs_pos.le
      _ = (1 + γ₀) / 2 := by
          rw [mul_add]; dsimp only [s, r₀, γ₀]
          rw [sqrt_eta_mul_norm_motivatingOp hηx.le hηy.le]; field_simp [hs_pos.ne']; ring
  have hγ_lt : pdhgGamma ηx ηy U < 1 := by linarith
  exact ⟨r₀, hr₀_pos, hγ_lt, isCenterFamily_motivatingCenterParam_closedBall_of_pos hr₀_pos,
    standingAssumptions_pdhg _ (isCompact_closedBall _ _) hηx hηy hγ_lt⟩

/-- `StandingAssumptions` holds for PDHG on `motivatingParamSet` when $\eta_x, \eta_y > 0$ and
$\sqrt{2 \eta_x \eta_y} < 1$. -/
theorem standingAssumptions_pdhg_motivatingParamSet {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(2 * ηx * ηy) < 1) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    ∃ L_U : ℝ → ℝ, StandingAssumptions K motivatingParamSet (pdhgMap K ηx ηy) (pdhgMetricOp ηx ηy)
      (fun _ ↦ 1 / 2) ((1 - pdhgGamma ηx ηy motivatingParamSet) * (max ηx ηy)⁻¹)
      ((1 + pdhgGamma ηx ηy motivatingParamSet) * (min ηx ηy)⁻¹) L_U :=
  standingAssumptions_pdhg _ isCompact_motivatingParamSet hηx hηy
    (by rwa [pdhgGamma_motivatingParamSet hηx.le hηy.le])

/-- `HasConstantResidualDiff` holds for PDHG on `motivatingParamSet` since both $\mathcal{A}$ and
$c$ are fixed along the family. -/
theorem hasConstantResidualDiff_pdhg_motivatingParamSet (ηx ηy : ℝ) :
    HasConstantResidualDiff motivatingParamSet
      (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) := by
  refine hasConstantResidualDiff_pdhg (ProperCone.nonnegOrthant (Fin 2)) ηx ηy
    (A := motivatingOp) (c := motivatingCost) ?_
  rintro _ ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩

/-- Parameter tag `(0, fin)` for PDHG at the motivating LP limit parameter $\bar{\theta}$. -/
theorem paramTag_pdhg_motivatingLimitParam {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(2 * ηx * ηy) < 1) :
    paramTag (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      motivatingLimitParam = (.zero, .fin) := by
  obtain ⟨_, hAss⟩ := standingAssumptions_pdhg_motivatingParamSet hηx hηy hstep
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩).mpr
    mem_kktDomain_motivatingLimitParam

/-- Parameter tag `(0, fin)` for PDHG at $\theta_\varepsilon^{\mathrm{c}}$ ($\varepsilon \ge 0$). -/
theorem paramTag_pdhg_motivatingCenterParam {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(2 * ηx * ηy) < 1) (hε : 0 ≤ ε) :
    paramTag (pdhgMetricOp ηx ηy) (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      (motivatingCenterParam ε) = (.zero, .fin) := by
  have hγ : pdhgGamma ηx ηy {motivatingCenterParam ε} < 1 := by
    rw [pdhgGamma_def, Set.image_singleton, csSup_singleton]
    simpa only [motivatingCenterParam_def, sqrt_eta_mul_norm_motivatingOp hηx.le hηy.le] using hstep
  obtain ⟨_, hAss⟩ := standingAssumptions_pdhg (ProperCone.nonnegOrthant (Fin 2))
    (U := {motivatingCenterParam ε}) isCompact_singleton hηx hηy hγ
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss (Set.mem_singleton _)).mpr
    (mem_kktDomain_motivatingCenterParam hε)

end StandingAndTags

/-! ### 2. Primal–Dual State Space, Fixed-Point Collapse, and State-Free Residual Defect -/

section FixedPointsAndResidualDefect

/-- Primal–dual $L^2$ state space $\mathcal{H} = \mathbb{R}^2 \times \mathbb{R}$ for PDHG on the
motivating two-dimensional linear program. -/
abbrev MotivatingPDHGState : Type := PDHGState (EuclideanSpace ℝ (Fin 2)) ℝ

/-- Coordinate constructor $(x_1, x_2, y) \in \mathbb{R}^2 \times \mathbb{R}$. -/
noncomputable def motivatingPDHGVec (x₁ x₂ y : ℝ) : MotivatingPDHGState :=
  WithLp.toLp 2 (WithLp.toLp 2 ![x₁, x₂], y)

/-- Definitional formula for `motivatingPDHGVec`. -/
theorem motivatingPDHGVec_def (x₁ x₂ y : ℝ) :
    motivatingPDHGVec x₁ x₂ y = WithLp.toLp 2 (WithLp.toLp 2 ![x₁, x₂], y) := rfl

@[simp, grind =]
theorem motivatingPDHGVec_ofLp (x₁ x₂ y : ℝ) :
    (motivatingPDHGVec x₁ x₂ y).ofLp = (WithLp.toLp 2 ![x₁, x₂], y) := rfl

private lemma pdhgState_ext {z w : MotivatingPDHGState}
    (hx0 : z.ofLp.1.ofLp 0 = w.ofLp.1.ofLp 0) (hx1 : z.ofLp.1.ofLp 1 = w.ofLp.1.ofLp 1)
    (hy : z.ofLp.2 = w.ofLp.2) : z = w :=
  (WithLp.ext_iff 2).mpr (Prod.ext (by ext i; fin_cases i <;> assumption) hy)

private lemma motivatingPDHGVec_add (x₁ x₂ y x₁' x₂' y' : ℝ) :
    motivatingPDHGVec x₁ x₂ y + motivatingPDHGVec x₁' x₂' y' =
      motivatingPDHGVec (x₁ + x₁') (x₂ + x₂') (y + y') :=
  pdhgState_ext (by simp) (by simp) (by simp)

private lemma motivatingPDHGVec_sub (x₁ x₂ y x₁' x₂' y' : ℝ) :
    motivatingPDHGVec x₁ x₂ y - motivatingPDHGVec x₁' x₂' y' =
      motivatingPDHGVec (x₁ - x₁') (x₂ - x₂') (y - y') :=
  pdhgState_ext (by simp) (by simp) (by simp)

private lemma motivatingPDHGVec_smul (r x₁ x₂ y : ℝ) :
    r • motivatingPDHGVec x₁ x₂ y = motivatingPDHGVec (r * x₁) (r * x₂) (r * y) :=
  pdhgState_ext (by simp) (by simp) (by simp)

/-- Squared Euclidean norm $\|(x_1, x_2, y)\|_{\mathcal{H}}^2 = x_1^2 + x_2^2 + y^2$. -/
theorem norm_sq_motivatingPDHGVec (x₁ x₂ y : ℝ) :
    ‖motivatingPDHGVec x₁ x₂ y‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + y ^ 2 := by
  rw [PDHGState.norm_sq, motivatingPDHGVec_ofLp, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Euclidean norm $\|(x_1, x_2, y)\|_{\mathcal{H}} = \sqrt{x_1^2 + x_2^2 + y^2}$. -/
theorem norm_motivatingPDHGVec (x₁ x₂ y : ℝ) :
    ‖motivatingPDHGVec x₁ x₂ y‖ = √(x₁ ^ 2 + x₂ ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_motivatingPDHGVec]

private lemma norm_motivatingPDHGVec_zero_mul {a b : ℝ} (ha : 0 ≤ a) :
    ‖motivatingPDHGVec 0 0 (a * b)‖ = a * |b| := by
  rw [norm_motivatingPDHGVec,
    show (0 : ℝ) ^ 2 + 0 ^ 2 + (a * b) ^ 2 = (a * |b|) ^ 2 by rw [mul_pow a |b|, sq_abs]; ring,
    Real.sqrt_sq (mul_nonneg ha (abs_nonneg b))]

/-- Unperturbed PDHG fixed-point segment $\mathcal{L} = \{(0, 0, y) \mid y \in [0, 1]\}$. -/
noncomputable def motivatingPDHGSegment : Set MotivatingPDHGState :=
  {motivatingPDHGVec 0 0 y | y ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional formula for `motivatingPDHGSegment`. -/
theorem motivatingPDHGSegment_def :
    motivatingPDHGSegment = {motivatingPDHGVec 0 0 y | y ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Collapse endpoint singleton $F = \{(0, 0, 1)\}$ of `motivatingPDHGSegment`. -/
noncomputable def motivatingPDHGEndpoint : Set MotivatingPDHGState := {motivatingPDHGVec 0 0 1}

/-- Definitional formula for `motivatingPDHGEndpoint`. -/
theorem motivatingPDHGEndpoint_def : motivatingPDHGEndpoint = {motivatingPDHGVec 0 0 1} := rfl

/-- Identification of `motivatingPDHGSegment` with `segment ℝ (0, 0, 0) (0, 0, 1)`. -/
theorem motivatingPDHGSegment_eq_segment :
    motivatingPDHGSegment = segment ℝ (motivatingPDHGVec 0 0 0) (motivatingPDHGVec 0 0 1) := by
  ext z; rw [motivatingPDHGSegment_def, segment_eq_image]; simp only [Set.mem_ofPred_eq, mem_image]
  have hseg : ∀ y : ℝ, motivatingPDHGVec 0 0 y =
      (1 - y) • motivatingPDHGVec 0 0 0 + y • motivatingPDHGVec 0 0 1 := fun y ↦ by
    rw [motivatingPDHGVec_smul, motivatingPDHGVec_smul, motivatingPDHGVec_add]
    exact pdhgState_ext (by simp) (by simp) (by simp)
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hseg y).symm.trans h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hseg y).trans h⟩⟩

/-- Unit Euclidean length $\mathrm{dist}((0, 0, 0), (0, 0, 1)) = 1$ of `motivatingPDHGSegment`. -/
theorem dist_motivatingPDHGSegment_endpoints :
    dist (motivatingPDHGVec 0 0 0) (motivatingPDHGVec 0 0 1) = 1 := by
  rw [dist_eq_norm, motivatingPDHGVec_sub, norm_motivatingPDHGVec]; norm_num

/-- `motivatingPDHGEndpoint` is a proper face of `motivatingPDHGSegment`. -/
theorem isProperFace_motivatingPDHGEndpoint :
    IsProperFace motivatingPDHGSegment motivatingPDHGEndpoint := by
  rw [motivatingPDHGSegment_eq_segment, motivatingPDHGEndpoint_def]
  refine isProperFace_singleton_right_segment fun h ↦ ?_
  have hy := congrArg (fun v : MotivatingPDHGState ↦ v.ofLp.2) h
  norm_num [motivatingPDHGVec_ofLp] at hy

/-- At $\varepsilon = 0$, the PDHG fixed-point set equals `motivatingPDHGSegment` ($\eta_x, \eta_y
> 0$). -/
theorem fixedPoints_pdhgMap_motivatingLimitParam {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) :
    fixedPoints (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy motivatingLimitParam) =
      motivatingPDHGSegment := by
  have hslack : ∀ y : ℝ, motivatingCost - ContinuousLinearMap.adjoint motivatingOp y =
      WithLp.toLp 2 ![1 - y, y] := fun y ↦ by
    rw [motivatingCost_def, adjoint_motivatingOp]; ext i; fin_cases i <;> simp [sub_eq_add_neg]
  ext z
  rw [mem_fixedPoints_pdhgMap_iff _ hηx hηy motivatingLimitParam z, ← mem_kktSet_iff,
    kktSet_motivatingLimitParam, motivatingPDHGSegment_def]
  simp only [motivatingLimitParam_def, hslack z.ofLp.2, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, hy, hx0, hyeq, _⟩ ↦ ⟨z.ofLp.2, hyeq ▸ hy, (WithLp.ext_iff 2).mpr
      (Prod.ext (by rw [← hx0]; ext i; fin_cases i <;> simp) rfl)⟩,
    fun ⟨y, hy, h⟩ ↦ h ▸ ⟨y, hy, by ext i; fin_cases i <;> simp, rfl, rfl⟩⟩

/-- For $\varepsilon > 0$, the PDHG fixed-point set collapses to `{(ε, 0, 1)}` ($\eta_x, \eta_y >
0$). -/
theorem fixedPoints_pdhgMap_motivatingCenterParam_of_pos {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    fixedPoints (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy (motivatingCenterParam ε)) =
      {motivatingPDHGVec ε 0 1} := by
  ext z
  rw [mem_fixedPoints_pdhgMap_iff _ hηx hηy (motivatingCenterParam ε) z, ← mem_kktSet_iff,
    kktSet_motivatingCenterParam_of_pos hε, Set.mem_singleton_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, Prod.mk.injEq]
  simp only [motivatingCenterParam_def, motivatingCost_def, adjoint_motivatingOp]
  exact ⟨fun ⟨hx, hy, _⟩ ↦ (WithLp.ext_iff 2).mpr (Prod.ext hx hy),
    fun h ↦ h ▸ ⟨rfl, rfl, by ext i; fin_cases i <;> simp⟩⟩

private lemma painleveKuratowskiTendsto_congr_pdhg {X ι : Type*} [TopologicalSpace X]
    {C₁ C₂ : ι → Set X} {l : Filter ι} {F : Set X} (h : PainleveKuratowskiTendsto C₁ l F)
    (heq : ∀ᶠ i in l, C₁ i = C₂ i) : PainleveKuratowskiTendsto C₂ l F :=
  ⟨(Set.ext fun _ ↦ forall₂_congr fun _ _ ↦
    Filter.eventually_congr (heq.mono fun _ hi ↦ by rw [hi])).trans h.1,
   (Set.ext fun _ ↦ forall₂_congr fun _ _ ↦
    Filter.frequently_congr (heq.mono fun _ hi ↦ by rw [hi])).trans h.2⟩

/-- Painlevé–Kuratowski convergence $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) \to
\{(0, 0, 1)\}$ as $\varepsilon \downarrow 0$ under PDHG ($\eta_x, \eta_y > 0$). -/
theorem painleveKuratowskiTendsto_fixedPoints_pdhgMap_motivating {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) :
    PainleveKuratowskiTendsto
      (fun ε ↦ fixedPoints
        (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy (motivatingCenterParam ε)))
      (𝓝[>] (0 : ℝ)) motivatingPDHGEndpoint := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hcont_x : Continuous (fun ε : ℝ ↦ (WithLp.toLp 2 ![ε, 0] : EuclideanSpace ℝ (Fin 2))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hcont : Continuous (fun ε : ℝ ↦ motivatingPDHGVec ε 0 1) := by
    change Continuous (fun ε : ℝ ↦ e.symm (WithLp.toLp 2 ![ε, 0], (1 : ℝ))); fun_prop
  exact painleveKuratowskiTendsto_congr_pdhg
    (painleveKuratowskiTendsto_singleton ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds))
    (eventually_mem_nhdsWithin.mono fun ε hε ↦
      (fixedPoints_pdhgMap_motivatingCenterParam_of_pos hηx hηy hε).symm)

/-- Exact state-free PDHG residual shift
$\delta_{\theta_\varepsilon^{\mathrm{c}}}(z) - \delta_{\bar{\theta}}(z) =
(0, 0, \eta_y \varepsilon)$ at every state $z \in \mathcal{H}$. -/
theorem residualMap_pdhgMap_motivatingCenterParam_sub (ηx ηy ε : ℝ) (z : MotivatingPDHGState) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (motivatingCenterParam ε) z -
      residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) motivatingLimitParam z =
      motivatingPDHGVec 0 0 (ηy * ε) :=
  (residualMap_pdhgMap_sub_eq _ ηx ηy (A := motivatingOp) (c := motivatingCost)
    (U := {θ | θ.op = motivatingOp ∧ θ.cost = motivatingCost}) Subset.rfl
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ z).trans (pdhgState_ext (by simp) (by simp)
      (by simp [motivatingCenterParam_def, motivatingLimitParam_def]))

/-- Ambient Euclidean norm $\eta_y |\varepsilon|$ of the state-free PDHG residual shift. -/
theorem norm_residualMap_pdhgMap_motivatingCenterParam_sub {ηy : ℝ} (ηx ε : ℝ) (hηy : 0 ≤ ηy)
    (z : MotivatingPDHGState) :
    ‖residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (motivatingCenterParam ε) z -
      residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) motivatingLimitParam z‖ =
      ηy * |ε| := by
  rw [residualMap_pdhgMap_motivatingCenterParam_sub, norm_motivatingPDHGVec_zero_mul hηy]

/-- On `motivatingPDHGSegment`, the perturbed PDHG residual equals $(0, 0, \eta_y \varepsilon)$. -/
theorem residualMap_pdhgMap_on_segment {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) (ε : ℝ)
    {z : MotivatingPDHGState} (hz : z ∈ motivatingPDHGSegment) :
    residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (motivatingCenterParam ε) z =
      motivatingPDHGVec 0 0 (ηy * ε) := by
  have hz_fix : z ∈ fixedPoints
      (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy motivatingLimitParam) := by
    rwa [fixedPoints_pdhgMap_motivatingLimitParam hηx hηy]
  have hsub := residualMap_pdhgMap_motivatingCenterParam_sub ηx ηy ε z
  rwa [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hz_fix, sub_zero] at hsub

/-- On `motivatingPDHGSegment`, the ambient norm of the perturbed PDHG residual is $\eta_y
|\varepsilon|$. -/
theorem norm_residualMap_pdhgMap_on_segment {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) (ε : ℝ)
    {z : MotivatingPDHGState} (hz : z ∈ motivatingPDHGSegment) :
    ‖residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) (motivatingCenterParam ε) z‖ =
      ηy * |ε| := by
  rw [residualMap_pdhgMap_on_segment hηx hηy ε hz, norm_motivatingPDHGVec_zero_mul hηy.le]

/-- On `motivatingPDHGSegment`, the dynamic $G_\theta$-norm of the perturbed PDHG residual equals
$\sqrt{\eta_y} |\varepsilon|$ ($\eta_x, \eta_y > 0$). -/
theorem metricNorm_residualMap_pdhgMap_on_segment {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy)
    (ε : ℝ) {z : MotivatingPDHGState} (hz : z ∈ motivatingPDHGSegment) :
    metricNorm (pdhgMetricOp ηx ηy (motivatingCenterParam ε))
      (residualMap (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
        (motivatingCenterParam ε) z) = √ηy * |ε| := by
  rw [residualMap_pdhgMap_on_segment hηx hηy ε hz, metricNorm_def, pdhgMetricOp_apply]
  have h0 : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  simp only [WithLp.prod_inner_apply, motivatingPDHGVec_ofLp, h0, smul_zero, zero_add, map_zero,
    inner_zero_left, RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]
  rw [inv_mul_cancel_left₀ hηy.ne' ε, show ε * (ηy * ε) = ηy * ε ^ 2 by ring,
    Real.sqrt_mul hηy.le, Real.sqrt_sq_eq_abs]

end FixedPointsAndResidualDefect

/-! ### 3. Fixed-Margin and Tunable Trimmed-Margin ASR Families -/

section MarginFamilies

/-- Fixed-margin slice $\mathcal{S}(c_0) = \{z \in \mathcal{L} \mid \mathrm{dist}(z, F) \ge
c_0\}$. -/
noncomputable def motivatingPDHGMargin (c₀ : ℝ) : Set MotivatingPDHGState :=
  {z ∈ motivatingPDHGSegment | c₀ ≤ Metric.infDist z motivatingPDHGEndpoint}

/-- Definitional formula for `motivatingPDHGMargin`. -/
theorem motivatingPDHGMargin_def (c₀ : ℝ) :
    motivatingPDHGMargin c₀ =
      {z ∈ motivatingPDHGSegment | c₀ ≤ Metric.infDist z motivatingPDHGEndpoint} := rfl

@[simp, grind =]
theorem mem_motivatingPDHGMargin_iff {c₀ : ℝ} {z : MotivatingPDHGState} :
    z ∈ motivatingPDHGMargin c₀ ↔
      z ∈ motivatingPDHGSegment ∧ c₀ ≤ Metric.infDist z motivatingPDHGEndpoint := Iff.rfl

/-- Tunable trimmed-margin slice $\mathcal{S}_\varepsilon = \{z \in \mathcal{L} \mid
c_\star \varepsilon^\alpha \le \mathrm{dist}(z, F)\}$ under PDHG. -/
noncomputable def motivatingPDHGTrimmed (c_star α ε : ℝ) : Set MotivatingPDHGState :=
  {z ∈ motivatingPDHGSegment | c_star * ε ^ α ≤ Metric.infDist z motivatingPDHGEndpoint}

/-- Definitional formula for `motivatingPDHGTrimmed`. -/
theorem motivatingPDHGTrimmed_def (c_star α ε : ℝ) :
    motivatingPDHGTrimmed c_star α ε =
      {z ∈ motivatingPDHGSegment | c_star * ε ^ α ≤ Metric.infDist z motivatingPDHGEndpoint} := rfl

@[simp, grind =]
theorem mem_motivatingPDHGTrimmed_iff {c_star α ε : ℝ} {z : MotivatingPDHGState} :
    z ∈ motivatingPDHGTrimmed c_star α ε ↔
      z ∈ motivatingPDHGSegment ∧
        c_star * ε ^ α ≤ Metric.infDist z motivatingPDHGEndpoint := Iff.rfl

private lemma le_sqrt_add_sq_left {a b : ℝ} (ha : 0 ≤ a) : a ≤ √(a ^ 2 + b ^ 2) :=
  (Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b)))

private lemma le_sqrt_add_sq_right {a b : ℝ} (hb : 0 ≤ b) : b ≤ √(a ^ 2 + b ^ 2) :=
  (Real.sqrt_sq hb).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a)))

private lemma infDist_endpoint_of_pdhg_param {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist (motivatingPDHGVec 0 0 y) motivatingPDHGEndpoint = 1 - y := by
  rw [motivatingPDHGEndpoint_def, Metric.infDist_singleton, dist_eq_norm, motivatingPDHGVec_sub,
    norm_motivatingPDHGVec, show (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (y - 1) ^ 2 = (1 - y) ^ 2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr hy.2)]

private lemma dist_center_eq_of_mem_pdhgSegment (ε : ℝ) {z : MotivatingPDHGState}
    (hz : z ∈ motivatingPDHGSegment) :
    dist z (motivatingPDHGVec ε 0 1) =
      √(ε ^ 2 + Metric.infDist z motivatingPDHGEndpoint ^ 2) := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [infDist_endpoint_of_pdhg_param hy, dist_eq_norm, motivatingPDHGVec_sub,
    norm_motivatingPDHGVec,
    show (0 - ε : ℝ) ^ 2 + (0 - 0) ^ 2 + (y - 1) ^ 2 = ε ^ 2 + (1 - y) ^ 2 by ring]

/-- Certification of `motivatingPDHGMargin c₀` as an ASR family via the face-selection theorem
(`0 < c₀ ≤ 1`, `ηx, ηy > 0`, `√(2 * ηx * ηy) < 1`). -/
theorem isAfterimageSlowRegionFamily_motivatingPDHGMargin_faceSelection {ηx ηy c₀ : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(2 * ηx * ηy) < 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    IsAfterimageSlowRegionFamily (pdhgMetricOp ηx ηy) (pdhgMap K ηx ηy)
      motivatingCenterParam (fun _ ↦ motivatingLimitParam)
      (fun _ ↦ motivatingPDHGMargin c₀) ∧
    vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam (fun _ ↦ motivatingPDHGMargin c₀)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ‖motivatingCenterParam ε - motivatingLimitParam‖) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  obtain ⟨_, hAss⟩ := standingAssumptions_pdhg_motivatingParamSet hηx hηy hstep
  have hseg_eq := fixedPoints_pdhgMap_motivatingLimitParam hηx hηy
  have hne : (motivatingPDHGMargin c₀).Nonempty :=
    ⟨motivatingPDHGVec 0 0 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
      by rw [infDist_endpoint_of_pdhg_param ⟨le_rfl, zero_le_one⟩]; linarith⟩
  have hseg_comp : IsCompact motivatingPDHGSegment := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    exact isCompact_Icc.image (e.symm.continuous.comp (by fun_prop))
  exact isAfterimageSlowRegionFamily_faceSelection hAss
    isCenterFamily_motivatingCenterParam_paramSet (paramTag_pdhg_motivatingLimitParam hηx hηy hstep)
    (painleveKuratowskiTendsto_fixedPoints_pdhgMap_motivating hηx hηy)
    (hseg_eq ▸ isProperFace_motivatingPDHGEndpoint) (by rw [hseg_eq]; exact fun _ hz ↦ hz.1) hne
    (hseg_comp.isBounded.subset fun _ hz ↦ hz.1)
    (lt_of_lt_of_le hc₀_pos (le_csInf (hne.image _) fun _ ⟨_, hz, hr⟩ ↦ hr ▸ hz.2))

private lemma sSup_srRatioSet_motivatingPDHGMargin {ηx ηy c ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc_pos : 0 < c) (hc_le : c ≤ 1) (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let T := pdhgMap (Y := ℝ) K ηx ηy
    (motivatingPDHGMargin c).Nonempty ∧
      Disjoint (motivatingPDHGMargin c) (fixedPoints (T (motivatingCenterParam ε))) ∧
      BddAbove (srRatioSet T (motivatingCenterParam ε) (motivatingPDHGMargin c)) ∧
      sSup (srRatioSet T (motivatingCenterParam ε) (motivatingPDHGMargin c)) =
        ηy * ε / √(ε ^ 2 + c ^ 2) := by
  let K := ProperCone.nonnegOrthant (Fin 2); let T := pdhgMap (Y := ℝ) K ηx ηy
  let z₀ := motivatingPDHGVec 0 0 (1 - c)
  have hy₀ : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hc_le, by linarith⟩
  have hz₀_seg : z₀ ∈ motivatingPDHGSegment := ⟨1 - c, hy₀, rfl⟩
  have hz₀_dF : Metric.infDist z₀ motivatingPDHGEndpoint = c := by
    rw [infDist_endpoint_of_pdhg_param hy₀]; ring
  have hz₀_mem : z₀ ∈ motivatingPDHGMargin c := ⟨hz₀_seg, hz₀_dF.symm.le⟩
  have hfix := fixedPoints_pdhgMap_motivatingCenterParam_of_pos hηx hηy hε
  have hden_pos : 0 < √(ε ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdisj : Disjoint (motivatingPDHGMargin c) (fixedPoints (T (motivatingCenterParam ε))) := by
    rw [hfix, Set.disjoint_singleton_right]; intro hmem
    have hd := dist_center_eq_of_mem_pdhgSegment ε hmem.1; rw [dist_self] at hd
    linarith [le_sqrt_add_sq_left (b := Metric.infDist (motivatingPDHGVec ε 0 1)
      motivatingPDHGEndpoint) hε.le]
  obtain ⟨hbdd, hmod_le⟩ := vanishingModulus_le_of_forall_le (T := T) (θc := motivatingCenterParam)
    (S := fun _ ↦ motivatingPDHGMargin c) (ε := ε) (L := ηy * ε / √(ε ^ 2 + c ^ 2))
    (by positivity) fun z hz ↦ by
      have hd_ge :
          √(ε ^ 2 + c ^ 2) ≤ Metric.infDist z (fixedPoints (T (motivatingCenterParam ε))) := by
        rw [hfix, Metric.infDist_singleton, dist_center_eq_of_mem_pdhgSegment ε hz.1]
        exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hc_pos.le hz.2 2) _)
      rw [norm_residualMap_pdhgMap_on_segment hηx hηy ε hz.1, abs_of_pos hε]
      calc ηy * ε = (ηy * ε / √(ε ^ 2 + c ^ 2)) * √(ε ^ 2 + c ^ 2) :=
            (div_mul_cancel₀ _ hden_pos.ne').symm
        _ ≤ (ηy * ε / √(ε ^ 2 + c ^ 2)) *
              Metric.infDist z (fixedPoints (T (motivatingCenterParam ε))) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
  have hratio_z₀ : ‖residualMap T (motivatingCenterParam ε) z₀‖ /
      Metric.infDist z₀ (fixedPoints (T (motivatingCenterParam ε))) =
      ηy * ε / √(ε ^ 2 + c ^ 2) := by
    rw [norm_residualMap_pdhgMap_on_segment hηx hηy ε hz₀_seg, abs_of_pos hε, hfix,
      Metric.infDist_singleton, dist_center_eq_of_mem_pdhgSegment ε hz₀_seg, hz₀_dF]
  exact ⟨⟨z₀, hz₀_mem⟩, hdisj, hbdd, le_antisymm hmod_le (le_csSup hbdd ⟨z₀, hz₀_mem, hratio_z₀⟩)⟩

/-- Exact vanishing modulus $\rho_\varepsilon = \eta_y \varepsilon / \sqrt{\varepsilon^2 + c_0^2}$
on `motivatingPDHGMargin c₀` for $0 < c_0 \le 1$ and $\varepsilon > 0$. -/
theorem vanishingModulus_motivatingPDHGMargin_eq {ηx ηy c₀ ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hε : 0 < ε) :
    vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) motivatingCenterParam
      (fun _ ↦ motivatingPDHGMargin c₀) ε = ηy * ε / √(ε ^ 2 + c₀ ^ 2) :=
  (sSup_srRatioSet_motivatingPDHGMargin hηx hηy hc₀_pos hc₀_le hε).2.2.2

/-- Explicit vanishing-modulus bound $\rho_\varepsilon \le \eta_y \varepsilon / c_0$ on
`motivatingPDHGMargin c₀` for all $c_0 > 0$ and $\varepsilon > 0$. -/
theorem vanishingModulus_motivatingPDHGMargin_le {ηx ηy c₀ ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc₀_pos : 0 < c₀) (hε : 0 < ε) :
    vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) motivatingCenterParam
      (fun _ ↦ motivatingPDHGMargin c₀) ε ≤ ηy * ε / c₀ := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  refine (vanishingModulus_le_of_forall_le (L := ηy * ε / c₀) (by positivity) fun z hz ↦ ?_).2
  have hd_ge : c₀ ≤ Metric.infDist z (fixedPoints (pdhgMap K ηx ηy (motivatingCenterParam ε))) := by
    rw [fixedPoints_pdhgMap_motivatingCenterParam_of_pos hηx hηy hε, Metric.infDist_singleton,
      dist_center_eq_of_mem_pdhgSegment ε hz.1]
    exact (le_sqrt_add_sq_right hc₀_pos.le).trans
      (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hc₀_pos.le hz.2 2) _))
  rw [norm_residualMap_pdhgMap_on_segment hηx hηy ε hz.1, abs_of_pos hε]
  calc ηy * ε = (ηy * ε / c₀) * c₀ := (div_mul_cancel₀ _ hc₀_pos.ne').symm
    _ ≤ (ηy * ε / c₀) *
          Metric.infDist z (fixedPoints (pdhgMap K ηx ηy (motivatingCenterParam ε))) :=
        mul_le_mul_of_nonneg_left hd_ge (by positivity)

/-- Exact vanishing modulus $\rho_\varepsilon = \eta_y \varepsilon / \sqrt{\varepsilon^2 +
(c_\star \varepsilon^\alpha)^2}$ for `motivatingPDHGTrimmed` when $c_\star \varepsilon^\alpha \le
1$. -/
theorem vanishingModulus_motivatingPDHGTrimmed_eq {ηx ηy c_star α ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc_pos : 0 < c_star) (hε : 0 < ε)
    (hce_le : c_star * ε ^ α ≤ 1) :
    vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) motivatingCenterParam
      (motivatingPDHGTrimmed c_star α) ε = ηy * ε / √(ε ^ 2 + (c_star * ε ^ α) ^ 2) :=
  (sSup_srRatioSet_motivatingPDHGMargin hηx hηy
    (mul_pos hc_pos (Real.rpow_pos_of_pos hε α)) hce_le hε).2.2.2

private lemma eventually_pdhg_trimmed_le_one {c_star α : ℝ} (hα : 0 ≤ α)
    (hc_le : α = 0 → c_star ≤ 1) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c_star * ε ^ α ≤ 1 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact Eventually.of_forall fun _ ↦ by simpa using hc_le rfl
  · have htend : Tendsto (fun ε : ℝ ↦ c_star * ε ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.rpow_const_nhds_zero hα_pos)).const_mul c_star
    exact ((tendsto_order.mp htend).2 1 zero_lt_one).mono fun _ h ↦ h.le

private lemma isSlowRegionFamily_and_theta_pdhgTrimmed_of_lt_one {ηx ηy c_star α : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc_pos : 0 < c_star)
    (hα_nn : 0 ≤ α) (hα_lt : α < 1) (hc_le : α = 0 → c_star ≤ 1) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    IsSlowRegionFamily (pdhgMap K ηx ηy) motivatingCenterParam (motivatingPDHGTrimmed c_star α) ∧
    vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam (motivatingPDHGTrimmed c_star α)
      =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (1 - α)) := by
  let K := ProperCone.nonnegOrthant (Fin 2); let S := motivatingPDHGTrimmed c_star α
  have htend_1α : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero (sub_pos.mpr hα_lt))
  have hev_dom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ c_star * ε ^ α := by
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_order.mp htend_1α).2 c_star hc_pos] with ε hε hlt
    have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hε α).le
    rwa [← Real.rpow_add hε (1 - α) α, sub_add_cancel, Real.rpow_one] at hmul
  have hev :=
    ((eventually_mem_nhdsWithin.and (eventually_pdhg_trimmed_le_one hα_nn hc_le)).and hev_dom).mono
      fun ε ⟨⟨(hε : 0 < ε), hlen⟩, hdom⟩ ↦
        And.intro hε (And.intro hlen (And.intro hdom (sSup_srRatioSet_motivatingPDHGMargin hηx hηy
          (mul_pos hc_pos (Real.rpow_pos_of_pos hε α)) hlen hε)))
  have htheta : vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam S
      =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (1 - α)) := by
    refine ⟨IsBigO.of_bound (ηy / c_star) (hev.mono fun ε ⟨hε, hlen, _, _⟩ ↦ ?_),
      IsBigO.of_bound (2 * c_star / ηy) (hev.mono fun ε ⟨hε, hlen, hdom, _⟩ ↦ ?_)⟩
    · rw [Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _),
        Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]; dsimp only [K, S]
      rw [vanishingModulus_motivatingPDHGTrimmed_eq hηx hηy hc_pos hε hlen]
      have hce_pos : 0 < c_star * ε ^ α := mul_pos hc_pos (Real.rpow_pos_of_pos hε α)
      refine (div_le_div_of_nonneg_left (by positivity) hce_pos
        (le_sqrt_add_sq_right hce_pos.le)).trans_eq ?_
      rw [Real.rpow_sub hε, Real.rpow_one]
      field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hε α).ne']
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg hε.le _),
        Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _)]; dsimp only [K, S]
      rw [vanishingModulus_motivatingPDHGTrimmed_eq hηx hηy hc_pos hε hlen]
      set ce := c_star * ε ^ α
      have hce_pos : 0 < ce := mul_pos hc_pos (Real.rpow_pos_of_pos hε α)
      have hupp_sq : √(ε ^ 2 + ce ^ 2) ≤ 2 * ce := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ce)]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hdiv := div_le_div_of_nonneg_left (a := ηy * ε) (by positivity)
        (Real.sqrt_pos.mpr (by positivity)) hupp_sq
      have hrw : ε ^ (1 - α) = (2 * c_star / ηy) * (ηy * ε / (2 * ce)) := by
        dsimp only [ce]; rw [Real.rpow_sub hε, Real.rpow_one]
        field_simp [hηy.ne', hc_pos.ne', (Real.rpow_pos_of_pos hε α).ne']
      rw [hrw]; exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  exact ⟨⟨hev.mono fun _ ⟨_, _, _, hne, hdisj, _⟩ ↦ ⟨hne, hdisj⟩,
    hev.mono fun _ ⟨_, _, _, _, _, hbdd, _⟩ ↦ hbdd, htheta.1.trans_tendsto htend_1α⟩, htheta⟩

/-- For $\alpha \in [0, 1)$ and $c_\star > 0$ ($c_\star \le 1$ if $\alpha = 0$), under
$\sqrt{2 \eta_x \eta_y} < 1$, `motivatingPDHGTrimmed c_star α` is an ASR family with
$\mu_\varepsilon \equiv 0$ and $\rho_\varepsilon = \Theta(\varepsilon^{1 - \alpha})$. -/
theorem isAfterimageSlowRegionFamily_motivatingPDHGTrimmed_of_lt_one {ηx ηy c_star α : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(2 * ηx * ηy) < 1) (hc_pos : 0 < c_star)
    (hα_nn : 0 ≤ α) (hα_lt : α < 1) (hc_le : α = 0 → c_star ≤ 1) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    IsAfterimageSlowRegionFamily (pdhgMetricOp ηx ηy) (pdhgMap K ηx ηy)
      motivatingCenterParam (fun _ ↦ motivatingLimitParam)
      (motivatingPDHGTrimmed c_star α) ∧
    vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam (motivatingPDHGTrimmed c_star α)
      =Θ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (1 - α)) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  obtain ⟨hSR, htheta⟩ := isSlowRegionFamily_and_theta_pdhgTrimmed_of_lt_one hηx hηy hc_pos
    hα_nn hα_lt hc_le
  have hv0 : forwardDrift (pdhgMetricOp ηx ηy) (pdhgMap K ηx ηy) motivatingLimitParam = 0 :=
    fst_paramTag_eq_zero_iff.mp
      (congrArg Prod.fst (paramTag_pdhg_motivatingLimitParam hηx hηy hstep))
  refine ⟨⟨hSR, fun _ ↦ 0, Eventually.of_forall fun _ ↦ le_rfl, tendsto_const_nhds,
    Eventually.of_forall fun _ z hz ↦ ?_⟩, htheta⟩
  have hz_fix : z ∈ fixedPoints (pdhgMap K ηx ηy motivatingLimitParam) := by
    rw [fixedPoints_pdhgMap_motivatingLimitParam hηx hηy]; exact hz.1
  rw [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hz_fix, hv0, sub_self, norm_zero]

/-- For $\alpha \ge 1$ and $c_\star > 0$, `motivatingPDHGTrimmed` saturates at
$\rho_\varepsilon = \Theta(1)$ and is **not** a slow region family. -/
theorem vanishingModulus_motivatingPDHGTrimmed_isTheta_const_of_one_le {ηx ηy c_star α : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc_pos : 0 < c_star) (hα : 1 ≤ α) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam (motivatingPDHGTrimmed c_star α)
      =Θ[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) ∧
    ¬ IsSlowRegionFamily (pdhgMap K ηx ηy) motivatingCenterParam
      (motivatingPDHGTrimmed c_star α) := by
  let K := ProperCone.nonnegOrthant (Fin 2); let S := motivatingPDHGTrimmed c_star α
  have hbounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ηy / (c_star + 1) ≤ vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam S ε ∧
        vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam S ε ≤ ηy := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_pdhg_trimmed_le_one (c_star := c_star)
      (zero_le_one.trans hα) fun h0 ↦ by linarith] with ε ⟨hε, hε1⟩ hlen
    dsimp only [K, S]; rw [vanishingModulus_motivatingPDHGTrimmed_eq hηx hηy hc_pos hε hlen]
    have hce_le : c_star * ε ^ α ≤ c_star * ε := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε1.le hα) hc_pos.le
    have hce_nn : 0 ≤ c_star * ε ^ α := mul_nonneg hc_pos.le (Real.rpow_nonneg hε.le α)
    have hsq_upp : √(ε ^ 2 + (c_star * ε ^ α) ^ 2) ≤ (c_star + 1) * ε := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (c_star + 1) * ε)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    refine ⟨?_, (div_le_div_of_nonneg_left (by positivity) hε
        (le_sqrt_add_sq_left hε.le)).trans_eq (by field_simp [hε.ne'])⟩
    calc ηy / (c_star + 1) = ηy * ε / ((c_star + 1) * ε) := by
          field_simp [hε.ne', (by positivity : c_star + 1 ≠ 0)]
      _ ≤ ηy * ε / √(ε ^ 2 + (c_star * ε ^ α) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsq_upp
  have htheta : vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam S
      =Θ[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    ⟨IsBigO.of_bound ηy (hbounds.mono fun _ ⟨_, hu⟩ ↦ by
      simpa [Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _)] using hu),
     IsBigO.of_bound ((c_star + 1) / ηy) (hbounds.mono fun ε ⟨hl, _⟩ ↦ by
      rw [Real.norm_eq_abs, abs_one, Real.norm_of_nonneg (vanishingModulus_nonneg _ _ _ _)]
      calc (1 : ℝ) = ((c_star + 1) / ηy) * (ηy / (c_star + 1)) := by
            field_simp [hηy.ne', (by positivity : c_star + 1 ≠ 0)]
        _ ≤ ((c_star + 1) / ηy) * vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam S ε :=
            mul_le_mul_of_nonneg_left hl (by positivity))⟩
  refine ⟨htheta, fun hSR ↦ ?_⟩
  obtain ⟨_, ⟨hl, _⟩, hlt⟩ := (hbounds.and ((tendsto_order.mp hSR.tendsto_vanishingModulus).2
    (ηy / (c_star + 1)) (by positivity))).exists
  exact absurd hl hlt.not_ge

/-- Sharp slow-region characterization for `motivatingPDHGTrimmed` ($\alpha \ge 0$):
`IsSlowRegionFamily` holds iff $\alpha < 1$. -/
theorem isSlowRegionFamily_motivatingPDHGTrimmed_iff {ηx ηy c_star α : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hc_pos : 0 < c_star)
    (hα_nn : 0 ≤ α) (hc_le : α = 0 → c_star ≤ 1) :
    IsSlowRegionFamily (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      motivatingCenterParam (motivatingPDHGTrimmed c_star α) ↔ α < 1 :=
  ⟨fun hSR ↦ by
    by_contra hge; push Not at hge
    exact (vanishingModulus_motivatingPDHGTrimmed_isTheta_const_of_one_le hηx hηy hc_pos hge).2 hSR,
   fun hlt ↦ (isSlowRegionFamily_and_theta_pdhgTrimmed_of_lt_one hηx hηy hc_pos hα_nn hlt hc_le).1⟩

/-- Sharp ASR characterization for `motivatingPDHGTrimmed` ($\alpha \ge 0$,
$\sqrt{2 \eta_x \eta_y} < 1$): `IsAfterimageSlowRegionFamily` holds iff $\alpha < 1$. -/
theorem isAfterimageSlowRegionFamily_motivatingPDHGTrimmed_iff {ηx ηy c_star α : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hstep : √(2 * ηx * ηy) < 1) (hc_pos : 0 < c_star)
    (hα_nn : 0 ≤ α) (hc_le : α = 0 → c_star ≤ 1) :
    IsAfterimageSlowRegionFamily (pdhgMetricOp ηx ηy)
      (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) motivatingCenterParam
      (fun _ ↦ motivatingLimitParam) (motivatingPDHGTrimmed c_star α) ↔ α < 1 :=
  ⟨fun hASR ↦ (isSlowRegionFamily_motivatingPDHGTrimmed_iff hηx hηy hc_pos hα_nn hc_le).mp
    hASR.isSlowRegionFamily,
   fun hlt ↦ (isAfterimageSlowRegionFamily_motivatingPDHGTrimmed_of_lt_one hηx hηy hstep hc_pos
    hα_nn hlt hc_le).1⟩

end MarginFamilies

/-! ### 4. Endpoint Modulus, Off-Segment Lower Bound, Slow Singletons, and Halpern Plateaus -/

section SingletonsAndPlateaus

private lemma continuous_pdhgMap_motivating (ηx ηy : ℝ)
    (θ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ) :
    Continuous (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy θ) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hf1 : Continuous (fun z : MotivatingPDHGState ↦ z.ofLp.1) := continuous_fst.comp e.continuous
  have hf2 : Continuous (fun z : MotivatingPDHGState ↦ z.ofLp.2) := continuous_snd.comp e.continuous
  have hx : Continuous (pdhgXPlus K ηx θ) := by
    rw [show pdhgXPlus K ηx θ = fun z ↦
      K.proj (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2)) from rfl]
    exact K.lipschitzWith_one_proj.continuous.comp (by fun_prop)
  have hy : Continuous (pdhgYPlus K ηx ηy θ) := by
    rw [show pdhgYPlus K ηx ηy θ = fun z ↦
      z.ofLp.2 + ηy • (θ.rhs - θ.op ((2 : ℝ) • pdhgXPlus K ηx θ z - z.ofLp.1)) from rfl]; fun_prop
  change Continuous (fun z ↦ e.symm (pdhgXPlus K ηx θ z, pdhgYPlus K ηx ηy θ z)); fun_prop

/-- At the collapse endpoint $F = \{(0, 0, 1)\}$, the singleton PDHG vanishing modulus equals
$\eta_y$ identically for all $\varepsilon > 0$. -/
theorem vanishingModulus_pdhgMap_motivatingPDHGEndpoint {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    vanishingModulus (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy) motivatingCenterParam
      (fun _ ↦ {motivatingPDHGVec 0 0 1}) ε = ηy := by
  have hzF_seg : motivatingPDHGVec 0 0 1 ∈ motivatingPDHGSegment := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [vanishingModulus_apply, srRatioSet_def, Set.image_singleton, csSup_singleton,
    norm_residualMap_pdhgMap_on_segment hηx hηy ε hzF_seg, abs_of_pos hε,
    fixedPoints_pdhgMap_motivatingCenterParam_of_pos hηx hηy hε, Metric.infDist_singleton,
    dist_center_eq_of_mem_pdhgSegment ε hzF_seg,
    infDist_endpoint_of_pdhg_param ⟨zero_le_one, le_rfl⟩]
  simp [Real.sqrt_sq hε.le, hε.ne']

/-- Uniform positive lower bound on the PDHG residual-to-distance ratio across any compact subset
$K_{\mathrm{off}} \subseteq \mathcal{H} \setminus \mathcal{L}$. -/
theorem exists_pos_eventually_forall_mem_le_ratio_pdhg_off_segment {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy)
    {K_off : Set MotivatingPDHGState} (hK_comp : IsCompact K_off)
    (hK_sub : K_off ⊆ motivatingPDHGSegmentᶜ) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K_off,
      c ≤ ‖residualMap (pdhgMap K ηx ηy) (motivatingCenterParam ε) z‖ /
        Metric.infDist z (fixedPoints (pdhgMap K ηx ηy (motivatingCenterParam ε))) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  rcases K_off.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hz ↦ False.elim hz⟩
  have hcont : Continuous (fun z ↦ ‖residualMap (pdhgMap K ηx ηy) motivatingLimitParam z‖) :=
    ((continuous_pdhgMap_motivating ηx ηy motivatingLimitParam).sub continuous_id).norm
  obtain ⟨z_min, hz_minK, hz_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  set m := ‖residualMap (pdhgMap K ηx ηy) motivatingLimitParam z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (mt (residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mp
    (by rw [fixedPoints_pdhgMap_motivatingLimitParam hηx hηy]; exact hK_sub hz_minK))
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (motivatingPDHGVec 0 0 1)
  set M := max R 0 + 1
  refine ⟨(m / 2) / M, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < min 1 ((m / 2) / ηy))] with ε ⟨hε0, hε1⟩ z hzK
  have hε_le1 : ε ≤ 1 := hε1.le.trans (min_le_left _ _)
  have hε_lem : ηy * ε ≤ m / 2 := by
    simpa [mul_div_cancel₀ _ hηy.ne'] using
      mul_le_mul_of_nonneg_left (hε1.le.trans (min_le_right _ _)) hηy.le
  have htri := norm_add_le (residualMap (pdhgMap K ηx ηy) (motivatingCenterParam ε) z)
    (residualMap (pdhgMap K ηx ηy) motivatingLimitParam z -
      residualMap (pdhgMap K ηx ηy) (motivatingCenterParam ε) z)
  rw [add_sub_cancel, norm_sub_rev,
    norm_residualMap_pdhgMap_motivatingCenterParam_sub ηx ε hηy.le z, abs_of_pos hε0] at htri
  have hm_z : m ≤ ‖residualMap (pdhgMap K ηx ηy) motivatingLimitParam z‖ := hz_min hzK
  have hres_low : m / 2 ≤ ‖residualMap (pdhgMap K ηx ηy) (motivatingCenterParam ε) z‖ := by linarith
  have hfix := fixedPoints_pdhgMap_motivatingCenterParam_of_pos (ηx := ηx) hηx hηy hε0
  have hd_upp : Metric.infDist z (fixedPoints (pdhgMap K ηx ηy (motivatingCenterParam ε))) ≤ M := by
    rw [hfix, Metric.infDist_singleton, dist_eq_norm]
    have hzR : ‖z - motivatingPDHGVec 0 0 1‖ ≤ max R 0 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hzK : _ ≤ R).trans (le_max_left R 0)
    have hsub : z - motivatingPDHGVec ε 0 1 =
        (z - motivatingPDHGVec 0 0 1) - motivatingPDHGVec ε 0 0 :=
      pdhgState_ext (by simp) (by simp) (by simp)
    have heps : ‖motivatingPDHGVec ε 0 0‖ = ε := by
      rw [norm_motivatingPDHGVec, show ε ^ 2 + 0 ^ 2 + 0 ^ 2 = ε ^ 2 by ring, Real.sqrt_sq hε0.le]
    calc ‖z - motivatingPDHGVec ε 0 1‖
        ≤ ‖z - motivatingPDHGVec 0 0 1‖ + ‖motivatingPDHGVec ε 0 0‖ := hsub ▸ norm_sub_le _ _
      _ ≤ max R 0 + 1 := by rw [heps]; linarith
  have hd_pos : 0 < Metric.infDist z (fixedPoints (pdhgMap K ηx ηy (motivatingCenterParam ε))) := by
    rw [hfix, Metric.infDist_singleton, dist_pos]; intro heq
    rw [(residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr
      (hfix ▸ Set.mem_singleton_iff.mpr heq), norm_zero] at hres_low; linarith
  exact (div_le_div_of_nonneg_left (by positivity) hd_pos hd_upp).trans
    (div_le_div_of_nonneg_right hres_low hd_pos.le)

/-- Exact classification of $\varepsilon$-independent slow singletons under PDHG:
$\{z\}$ is a slow region family iff $z \in \mathcal{L} \setminus \{(0, 0, 1)\}$. -/
theorem isSlowRegionFamily_singleton_motivatingPDHG_iff {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (z : MotivatingPDHGState) :
    IsSlowRegionFamily (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy)
      motivatingCenterParam (fun _ ↦ {z}) ↔
      z ∈ motivatingPDHGSegment \ motivatingPDHGEndpoint := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  refine ⟨fun hSR ↦ ⟨?_, fun hzF ↦ ?_⟩, fun ⟨hz_seg, hz_neF⟩ ↦ ?_⟩
  · by_contra hz_not
    obtain ⟨c, hc_pos, hev⟩ := exists_pos_eventually_forall_mem_le_ratio_pdhg_off_segment hηx hηy
      isCompact_singleton (Set.singleton_subset_iff.mpr hz_not)
    have hev_mod : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        c ≤ vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam (fun _ ↦ {z}) ε :=
      hev.mono fun ε hε ↦ by
        rw [vanishingModulus_apply, srRatioSet_def, Set.image_singleton, csSup_singleton]
        exact hε z (Set.mem_singleton z)
    obtain ⟨_, _, _⟩ :=
      (hev_mod.and ((tendsto_order.mp hSR.tendsto_vanishingModulus).2 c hc_pos)).exists
    linarith
  · rw [motivatingPDHGEndpoint_def, Set.mem_singleton_iff] at hzF; subst hzF
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        vanishingModulus (pdhgMap K ηx ηy) motivatingCenterParam
          (fun _ ↦ {motivatingPDHGVec 0 0 1}) ε = ηy :=
      eventually_mem_nhdsWithin.mono fun ε hε ↦
        vanishingModulus_pdhgMap_motivatingPDHGEndpoint hηx hηy hε
    obtain ⟨_, _, _⟩ :=
      (hev.and ((tendsto_order.mp hSR.tendsto_vanishingModulus).2 ηy hηy)).exists
    linarith
  · set c₀ := Metric.infDist z motivatingPDHGEndpoint
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]; rw [motivatingPDHGEndpoint_def, Metric.infDist_singleton, dist_pos]
      exact Set.notMem_singleton_iff.mp hz_neF
    refine (isSlowRegionFamily_of_majorant (ρ_hat := fun ε ↦ ηy * ε / c₀) ?_
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by positivity) ?_ ?_).1
    · refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ⟨Set.singleton_nonempty z, ?_⟩
      rw [fixedPoints_pdhgMap_motivatingCenterParam_of_pos hηx hηy hε,
        Set.disjoint_singleton_left, Set.mem_singleton_iff]; intro heq
      have hd := dist_center_eq_of_mem_pdhgSegment ε hz_seg; rw [heq, dist_self] at hd
      linarith [le_sqrt_add_sq_left (b := Metric.infDist (motivatingPDHGVec ε 0 1)
        motivatingPDHGEndpoint) hε.le]
    · refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) w hw ↦ ?_
      rw [Set.mem_singleton_iff.mp hw, norm_residualMap_pdhgMap_on_segment hηx hηy ε hz_seg,
        abs_of_pos hε]
      have hd_ge :
          c₀ ≤ Metric.infDist z (fixedPoints (pdhgMap K ηx ηy (motivatingCenterParam ε))) := by
        rw [fixedPoints_pdhgMap_motivatingCenterParam_of_pos hηx hηy hε, Metric.infDist_singleton,
          dist_center_eq_of_mem_pdhgSegment ε hz_seg]
        exact le_sqrt_add_sq_right hc₀_pos.le
      calc ηy * ε = (ηy * ε / c₀) * c₀ := (div_mul_cancel₀ _ hc₀_pos.ne').symm
        _ ≤ (ηy * ε / c₀) *
              Metric.infDist z (fixedPoints (pdhgMap K ηx ηy (motivatingCenterParam ε))) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
    · have htend : Tendsto (fun ε : ℝ ↦ (ηy / c₀) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
          (ηy / c₀)
      exact htend.congr fun _ ↦ by ring

/-- On `motivatingPDHGSegment` ($\eta_x, \eta_y > 0$), `pdhgMap` acts as the pure translation
$z \mapsto z + (0, 0, \eta_y \varepsilon)$. -/
theorem pdhgMap_motivatingCenterParam_of_mem_segment {ηx ηy : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy)
    (ε : ℝ) {z : MotivatingPDHGState} (hz : z ∈ motivatingPDHGSegment) :
    pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy (motivatingCenterParam ε) z =
      z + motivatingPDHGVec 0 0 (ηy * ε) := by
  have hres := residualMap_pdhgMap_on_segment hηx hηy ε hz
  rw [residualMap_apply] at hres; exact (eq_add_of_sub_eq hres).trans (add_comm _ _)

private lemma pdhg_plateau_of_step {ηx ηy ε : ℝ} (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε)
    {u : ℕ → MotivatingPDHGState} {s : ℕ → ℝ} (hs_nn : ∀ m, 0 ≤ s m) (hs_mono : Monotone s)
    (hstep : ∀ m, (∀ j < m, u j ∈ motivatingPDHGSegment) →
      u m = motivatingPDHGVec 0 0 0 + s m • motivatingPDHGVec 0 0 (ηy * ε))
    {k : ℕ} (hk : s k * (ηy * ε) ≤ 1 / 2) :
    u k = motivatingPDHGVec 0 0 0 + s k • motivatingPDHGVec 0 0 (ηy * ε) ∧
      u k ∈ motivatingPDHGSegment ∧
      1 / 2 ≤ Metric.infDist (u k)
        (fixedPoints (pdhgMap (ProperCone.nonnegOrthant (Fin 2)) ηx ηy
          (motivatingCenterParam ε))) := by
  let z₀ := motivatingPDHGVec 0 0 0; let dε := motivatingPDHGVec 0 0 (ηy * ε)
  have hmem_dist : ∀ m ≤ k, z₀ + s m • dε ∈ motivatingPDHGSegment ∧
      1 / 2 ≤ Metric.infDist (z₀ + s m • dε) {motivatingPDHGVec ε 0 1} := fun m hm ↦ by
    have hsm_le : s m * (ηy * ε) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (hs_mono hm) (by positivity)).trans hk
    have hy_mem : s m * (ηy * ε) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hs_nn m) (by positivity), by linarith⟩
    have heq : z₀ + s m • dε = motivatingPDHGVec 0 0 (s m * (ηy * ε)) := by
      dsimp only [z₀, dε]; rw [motivatingPDHGVec_smul, motivatingPDHGVec_add]
      exact pdhgState_ext (by simp) (by simp) (by simp)
    have hseg : z₀ + s m • dε ∈ motivatingPDHGSegment := ⟨_, hy_mem, heq.symm⟩
    refine ⟨hseg, ?_⟩
    rw [Metric.infDist_singleton, dist_center_eq_of_mem_pdhgSegment ε hseg, heq,
      infDist_endpoint_of_pdhg_param hy_mem, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have horb : ∀ m ≤ k, u m = z₀ + s m • dε ∧ u m ∈ motivatingPDHGSegment := fun m hm ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      have heq := hstep m fun j hj ↦ (ih j hj (hj.le.trans hm)).2
      exact ⟨heq, heq ▸ (hmem_dist m hm).1⟩
  obtain ⟨heq, hseg⟩ := horb k le_rfl
  rw [fixedPoints_pdhgMap_motivatingCenterParam_of_pos hηx hηy hε]
  exact ⟨heq, hseg, heq ▸ (hmem_dist k le_rfl).2⟩

/-- $\Theta(\varepsilon^{-1})$ plain-PDHG plateau from $z_0 = (0, 0, 0)$ for all
$k \le \lfloor 1 / (2 \eta_y \varepsilon) \rfloor$. -/
theorem pdhg_plain_plateau_motivatingPDHGSegment {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let T := pdhgMap K ηx ηy (motivatingCenterParam ε)
    let z₀ := motivatingPDHGVec 0 0 0
    let dε := motivatingPDHGVec 0 0 (ηy * ε)
    ∀ k ≤ ⌊1 / (2 * ηy * ε)⌋₊,
      T^[k] z₀ = z₀ + (k : ℝ) • dε ∧
      T^[k] z₀ ∈ motivatingPDHGSegment ∧
      1 / 2 ≤ Metric.infDist (T^[k] z₀) (fixedPoints T) := by
  intro K T z₀ dε k hk
  have hbnd : (k : ℝ) * (ηy * ε) ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * ηy * ε)).mp
      ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity)))]
  exact pdhg_plateau_of_step hηx hηy hε Nat.cast_nonneg (fun _ _ h ↦ Nat.cast_le.mpr h)
    (fun _ hm ↦ iterate_eq_add_smul_of_forall_mem
      (fun _ hz ↦ pdhgMap_motivatingCenterParam_of_mem_segment hηx hηy ε hz) hm) hbnd

/-- $\Theta(\varepsilon^{-1})$ Halpern-PDHG plateau from $z_0 = (0, 0, 0)$ for all
$k \le \lfloor 1 / (\eta_y \varepsilon) \rfloor$. -/
theorem pdhg_halpern_plateau_motivatingPDHGSegment {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let T := pdhgMap K ηx ηy (motivatingCenterParam ε)
    let z₀ := motivatingPDHGVec 0 0 0
    let dε := motivatingPDHGVec 0 0 (ηy * ε)
    ∀ k ≤ ⌊1 / (ηy * ε)⌋₊,
      halpernIter T z₀ k = z₀ + ((k : ℝ) / 2) • dε ∧
      halpernIter T z₀ k ∈ motivatingPDHGSegment ∧
      1 / 2 ≤ Metric.infDist (halpernIter T z₀ k) (fixedPoints T) := by
  intro K T z₀ dε k hk
  have hbnd : ((k : ℝ) / 2) * (ηy * ε) ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < ηy * ε)).mp
      ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity)))]
  exact pdhg_plateau_of_step hηx hηy hε (fun _ ↦ by positivity)
    (fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) zero_le_two)
    (fun _ hm ↦ halpernIter_eq_add_half_smul_of_forall_mem
      (fun _ hz ↦ pdhgMap_motivatingCenterParam_of_mem_segment hηx hηy ε hz) hm) hbnd

/-- $\Theta(\varepsilon^{-1})$ reflected-Halpern PDHG plateau from $z_0 = (0, 0, 0)$ for
$R_\varepsilon z = 2 T_{\theta_\varepsilon^{\mathrm{c}}} z - z$ and
$k \le \lfloor 1 / (2 \eta_y \varepsilon) \rfloor$. -/
theorem pdhg_reflected_halpern_plateau_motivatingPDHGSegment {ηx ηy ε : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hε : 0 < ε) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let T := pdhgMap K ηx ηy (motivatingCenterParam ε)
    let R := fun z ↦ (2 : ℝ) • T z - z
    let z₀ := motivatingPDHGVec 0 0 0
    let dε := motivatingPDHGVec 0 0 (ηy * ε)
    ∀ k ≤ ⌊1 / (2 * ηy * ε)⌋₊,
      halpernIter R z₀ k = z₀ + (k : ℝ) • dε ∧
      halpernIter R z₀ k ∈ motivatingPDHGSegment ∧
      1 / 2 ≤ Metric.infDist (halpernIter R z₀ k) (fixedPoints T) := by
  intro K T R z₀ dε k hk
  have hbnd : (k : ℝ) * (ηy * ε) ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * ηy * ε)).mp
      ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity)))]
  exact pdhg_plateau_of_step hηx hηy hε Nat.cast_nonneg (fun _ _ h ↦ Nat.cast_le.mpr h)
    (fun _ hm ↦ halpernIter_reflected_eq_add_smul_of_forall_mem
      (fun _ hz ↦ pdhgMap_motivatingCenterParam_of_mem_segment hηx hηy ε hz) hm) hbnd

end SingletonsAndPlateaus

end Papers.arxiv_2609_09449
