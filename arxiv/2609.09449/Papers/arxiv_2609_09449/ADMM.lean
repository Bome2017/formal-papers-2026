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

public import Papers.arxiv_2609_09449.ADMMUpdates

/-!
# ADMM and sGS-ADMM Averagedness, KKT Bijection, Perturbation Theory, and Residual Bridge

Metric averagedness, fixed-point / KKT bijection, standing assumptions, linear-growth necessity,
partial superposition, and projected KKT-residual equivalence for the Alternating Direction Method
of Multipliers (ADMM) and symmetric Gauss–Seidel ADMM (sGS-ADMM) on linear conic programming
(`arXiv:2609.09449v1`), proved under standard Lean axioms (row-coercive pseudo-inverses and
projections live in `Papers.arxiv_2609_09449.MoorePenrose`, primal–dual updates and shared
$z$-dynamics in `Papers.arxiv_2609_09449.ADMMUpdates`, and the Exact ALM counterexample in
`Papers.arxiv_2609_09449.ExactALM`):

1. **Dynamic metric, Douglas–Rachford $1$-cocoercivity, and $\frac{1}{2}\max\{1, \tau\}$
   averagedness**: weighted metric `admmMetricOp`, unweighted $1$-cocoercivity of the
   Douglas–Rachford sum `admm_drs_cocoercive`, and dynamic-metric averagedness
   `isMetricAveraged_admmMap` for $\tau \in (0, 2)$.
2. **KKT-to-fixed-point bijection and standing assumptions**: explicit bijection
   `bijOn_kktSet_fixedPoints_admmMap` mapping $(x, y, s) \mapsto x - \sigma s$, nonemptiness
   equivalence `fixedPoints_admmMap_nonempty_iff`, explicit affine parameter modulus `admmModulus`,
   verification of `StandingAssumptions` (`standingAssumptions_admm`), and a concrete 2D
   non-vacuity witness (`exists_standingAssumptions_admm_2d`).
3. **Linear-growth necessity, partial superposition, and projected KKT-residual bridge**:
   ray evaluation and divergence when $P_{\mathcal{A}} \ne P_{\mathcal{A}'}$
   (`exists_mem_tendsto_norm_admmMap_sub_atTop`, `not_exists_uniform_param_lipschitz_admmMap`),
   state-constant residual differences for fixed $\mathcal{A}$ (`hasConstantResidualDiff_admm`),
   and two-sided equivalence with the projected KKT residual `admmKKTResidual`
   (`admmKKTResidual_bridge`, `admmKKTResidual_bridge_of_mem`).

## Main declarations

- Metric averagedness & KKT bijection: `admmMetricOp`, `isMetricOperator_admmMetricOp`,
  `admm_drs_cocoercive`, `isMetricAveraged_admmMap`, `bijOn_kktSet_fixedPoints_admmMap`,
  `fixedPoints_admmMap_nonempty_iff`.
- Standing assumptions & ray growth: `admmModulus`, `isNonnegAffineModulus_admmModulus`,
  `norm_admmMap_sub_le`, `standingAssumptions_admm`, `exists_standingAssumptions_admm_2d`,
  `admmMap_smul_sub_admmMap_eq`, `admmMap_smul_sub_admmMap_eq_of_isRowCoercive`,
  `exists_mem_tendsto_norm_admmMap_sub_atTop`, `not_exists_uniform_param_lipschitz_admmMap`.
- Partial superposition & KKT bridge: `residualMap_admmMap_sub_of_op_eq`,
  `residualMap_admmMap_sub_of_isRowCoercive`, `hasConstantResidualDiff_admm`,
  `exists_hasUniformResidualLip_admm`, `admmKKTResidual`, `infDist_admmDualSlack_eq_sInf`,
  `admmRecoveredPair_mem_and_inner_eq_zero`, `admmKKTResidual_bridge`,
  `admmKKTResidual_bridge_of_mem`.

## Source correspondence

Anchored to `sections/afterimage.tex`,
`tables/fom.tex`, and
`sections/appendix.tex`:
- `\label{tab:fom}`, `\label{eq:app:fom:admm-growth}`:
  `admmMetricOp`, `isMetricOperator_admmMetricOp`, `admm_drs_cocoercive`,
  `isMetricAveraged_admmMap`, `admmModulus`, `standingAssumptions_admm`,
  `exists_standingAssumptions_admm_2d`, `admmMap_smul_sub_admmMap_eq`,
  `admmMap_smul_sub_admmMap_eq_of_isRowCoercive`, `exists_mem_tendsto_norm_admmMap_sub_atTop`,
  `not_exists_uniform_param_lipschitz_admmMap`.
- `\label{thm:asr:partial-superposition}`(i) (ADMM/sGS-ADMM):
  `residualMap_admmMap_sub_of_op_eq`, `residualMap_admmMap_sub_of_isRowCoercive`,
  `hasConstantResidualDiff_admm`, `exists_hasUniformResidualLip_admm`.
- `\label{lem:app:fom:fix-kkt}` (ADMM/sGS-ADMM):
  `bijOn_kktSet_fixedPoints_admmMap`, `fixedPoints_admmMap_nonempty_iff`.
- `\label{lem:app:fom:kkt-bridge}`, `\label{eq:app:fom:kkt-bridge}` (ADMM/sGS-ADMM):
  `admmKKTResidual`, `infDist_admmDualSlack_eq_sInf`, `admmRecoveredPair_mem_and_inner_eq_zero`,
  `admmKKTResidual_bridge`, `admmKKTResidual_bridge_of_mem`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_09449

section ConeMoreauHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma proj_sub_innerDual_proj_neg (K : ProperCone ℝ X) (z : X) :
    K.proj z - (ProperCone.innerDual (K : Set X)).proj (-z) = z := by
  have h := K.add_polar_proj_eq_self z
  rwa [K.polar_proj_eq_neg_innerDual_proj_neg, ← sub_eq_add_neg] at h

private lemma innerDual_proj_neg_eq_sub (K : ProperCone ℝ X) (z : X) :
    (ProperCone.innerDual (K : Set X)).proj (-z) = K.proj z - z := by
  have h := proj_sub_innerDual_proj_neg K z
  calc (ProperCone.innerDual (K : Set X)).proj (-z)
      = K.proj z - (K.proj z - (ProperCone.innerDual (K : Set X)).proj (-z)) := by abel
    _ = K.proj z - z := by rw [h]

private lemma norm_proj_le_norm (K : ProperCone ℝ X) (z : X) : ‖K.proj z‖ ≤ ‖z‖ := by
  simpa [K.proj_zero] using K.lipschitzWith_one_proj.dist_le_mul z 0

private lemma innerDual_proj_neg_of_mem {K : ProperCone ℝ X} {x : X} (hx : x ∈ K) :
    (ProperCone.innerDual (K : Set X)).proj (-x) = 0 := by
  rw [innerDual_proj_neg_eq_sub, K.proj_of_mem hx, sub_self]

private lemma inner_proj_sub_nonneg (K : ProperCone ℝ X) (z w : X) :
    0 ≤ ⟪K.proj z - K.proj w, (z - K.proj z) - (w - K.proj w)⟫_ℝ := by
  have h1 : ⟪z - K.proj z, K.proj w - K.proj z⟫_ℝ ≤ 0 :=
    K.inner_sub_proj_le_zero (K.proj_mem w)
  have h2 : ⟪w - K.proj w, K.proj z - K.proj w⟫_ℝ ≤ 0 :=
    K.inner_sub_proj_le_zero (K.proj_mem z)
  rw [show K.proj w - K.proj z = -(K.proj z - K.proj w) by abel, inner_neg_right] at h1
  rw [inner_sub_right, real_inner_comm (z - K.proj z), real_inner_comm (w - K.proj w)]
  linarith

end ConeMoreauHelpers

/-! ### 1. Dynamic Metric, Douglas–Rachford Averagedness, and KKT Bijection -/

section MetricAveragednessAndKKT

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Dynamic weighted metric operator $G_\theta = P_{\mathcal{A}} + \tau^{-1} P_{\mathcal{A}}^\perp$
for ADMM and sGS-ADMM. -/
noncomputable def admmMetricOp (τ : ℝ) (θ : ConicLPParam X Y) : X →L[ℝ] X :=
  rangeAdjProj θ.op + τ⁻¹ • kerOpProj θ.op

/-- Definitional unfolding of `admmMetricOp`. -/
theorem admmMetricOp_def (τ : ℝ) (θ : ConicLPParam X Y) :
    admmMetricOp τ θ = rangeAdjProj θ.op + τ⁻¹ • kerOpProj θ.op := rfl

@[simp, grind =]
theorem admmMetricOp_apply (τ : ℝ) (θ : ConicLPParam X Y) (x : X) :
    admmMetricOp τ θ x = rangeAdjProj θ.op x + τ⁻¹ • kerOpProj θ.op x := rfl

/-- Spectral bounds
$\min\{1, \tau^{-1}\}\,\mathrm{Id} \preceq G_\theta \preceq \max\{1, \tau^{-1}\}\,\mathrm{Id}$
making `admmMetricOp τ θ` a metric operator for $\tau > 0$ and row-coercive $\theta.\mathrm{op}$.
-/
theorem isMetricOperator_admmMetricOp {κ τ : ℝ} {θ : ConicLPParam X Y}
    (hθ : IsRowCoercive κ θ.op) (hτ : 0 < τ) :
    IsMetricOperator (admmMetricOp τ θ) (min 1 τ⁻¹) (max 1 τ⁻¹) := by
  rw [isMetricOperator_iff]
  refine ⟨fun u v ↦ ?_, lt_min zero_lt_one (inv_pos.mpr hτ), fun x ↦ ?_, fun x ↦ ?_⟩
  · change ⟪rangeAdjProj θ.op u + τ⁻¹ • kerOpProj θ.op u, v⟫_ℝ =
      ⟪u, rangeAdjProj θ.op v + τ⁻¹ • kerOpProj θ.op v⟫_ℝ
    have h1 : ⟪rangeAdjProj θ.op u, v⟫_ℝ = ⟪u, rangeAdjProj θ.op v⟫_ℝ :=
      rangeAdjProj_isSymmetric hθ u v
    have h2 : ⟪kerOpProj θ.op u, v⟫_ℝ = ⟪u, kerOpProj θ.op v⟫_ℝ :=
      kerOpProj_isSymmetric hθ u v
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2]
  · have hquad : ⟪x, admmMetricOp τ θ x⟫_ℝ =
        ‖rangeAdjProj θ.op x‖ ^ 2 + τ⁻¹ * ‖kerOpProj θ.op x‖ ^ 2 := by
      calc ⟪x, admmMetricOp τ θ x⟫_ℝ
          = ⟪rangeAdjProj θ.op x + kerOpProj θ.op x,
              rangeAdjProj θ.op x + τ⁻¹ • kerOpProj θ.op x⟫_ℝ := by
            rw [rangeAdjProj_add_kerOpProj, admmMetricOp_apply]
        _ = ‖rangeAdjProj θ.op x‖ ^ 2 + τ⁻¹ * ‖kerOpProj θ.op x‖ ^ 2 := by
            rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, inner_rangeAdjProj_kerOpProj hθ,
              real_inner_comm (rangeAdjProj θ.op x) (kerOpProj θ.op x),
              inner_rangeAdjProj_kerOpProj hθ, real_inner_self_eq_norm_sq,
              real_inner_self_eq_norm_sq]
            ring
    rw [hquad, norm_sq_eq_rangeAdjProj_add_kerOpProj hθ x]
    nlinarith [min_le_left 1 τ⁻¹, min_le_right 1 τ⁻¹, sq_nonneg ‖rangeAdjProj θ.op x‖,
      sq_nonneg ‖kerOpProj θ.op x‖]
  · have hquad : ⟪x, admmMetricOp τ θ x⟫_ℝ =
        ‖rangeAdjProj θ.op x‖ ^ 2 + τ⁻¹ * ‖kerOpProj θ.op x‖ ^ 2 := by
      calc ⟪x, admmMetricOp τ θ x⟫_ℝ
          = ⟪rangeAdjProj θ.op x + kerOpProj θ.op x,
              rangeAdjProj θ.op x + τ⁻¹ • kerOpProj θ.op x⟫_ℝ := by
            rw [rangeAdjProj_add_kerOpProj, admmMetricOp_apply]
        _ = ‖rangeAdjProj θ.op x‖ ^ 2 + τ⁻¹ * ‖kerOpProj θ.op x‖ ^ 2 := by
            rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, inner_rangeAdjProj_kerOpProj hθ,
              real_inner_comm (rangeAdjProj θ.op x) (kerOpProj θ.op x),
              inner_rangeAdjProj_kerOpProj hθ, real_inner_self_eq_norm_sq,
              real_inner_self_eq_norm_sq]
            ring
    rw [hquad, norm_sq_eq_rangeAdjProj_add_kerOpProj hθ x]
    nlinarith [le_max_left 1 τ⁻¹, le_max_right 1 τ⁻¹, sq_nonneg ‖rangeAdjProj θ.op x‖,
      sq_nonneg ‖kerOpProj θ.op x‖]

/-- Unweighted $1$-cocoercivity of the Douglas–Rachford sum $r_\theta^\parallel + r_\theta^\perp$
under row coercivity. -/
theorem admm_drs_cocoercive (K : ProperCone ℝ X) (σ : ℝ) {κ : ℝ} {θ : ConicLPParam X Y}
    (hθ : IsRowCoercive κ θ.op) (z w : X) :
    ‖(rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) +
        kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost)) -
      (rangeAdjProj θ.op (K.proj w - moorePenrose θ.op θ.rhs) +
        kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-w) + σ • θ.cost))‖ ^ 2 ≤
      ⟪(rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) +
          kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost)) -
        (rangeAdjProj θ.op (K.proj w - moorePenrose θ.op θ.rhs) +
          kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-w) + σ • θ.cost)),
        z - w⟫_ℝ := by
  set a := K.proj z - K.proj w
  set b := (z - K.proj z) - (w - K.proj w)
  have hab : a + b = z - w := by dsimp only [a, b]; abel
  have hmono : 0 ≤ ⟪a, b⟫_ℝ := inner_proj_sub_nonneg K z w
  have hdiff : (rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) +
        kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost)) -
      (rangeAdjProj θ.op (K.proj w - moorePenrose θ.op θ.rhs) +
        kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-w) + σ • θ.cost)) =
      rangeAdjProj θ.op a + kerOpProj θ.op b := by
    rw [innerDual_proj_neg_eq_sub, innerDual_proj_neg_eq_sub]
    have h1 : (K.proj z - moorePenrose θ.op θ.rhs) - (K.proj w - moorePenrose θ.op θ.rhs) = a := by
      dsimp only [a]; abel
    have h2 : (-(K.proj z - z) + σ • θ.cost) - (-(K.proj w - w) + σ • θ.cost) = b := by
      dsimp only [b]; abel
    calc (rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) +
            kerOpProj θ.op (-(K.proj z - z) + σ • θ.cost)) -
          (rangeAdjProj θ.op (K.proj w - moorePenrose θ.op θ.rhs) +
            kerOpProj θ.op (-(K.proj w - w) + σ • θ.cost))
        = (rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) -
            rangeAdjProj θ.op (K.proj w - moorePenrose θ.op θ.rhs)) +
          (kerOpProj θ.op (-(K.proj z - z) + σ • θ.cost) -
            kerOpProj θ.op (-(K.proj w - w) + σ • θ.cost)) := by abel
      _ = rangeAdjProj θ.op a + kerOpProj θ.op b := by rw [← map_sub, ← map_sub, h1, h2]
  rw [hdiff, ← hab]
  have hnorm : ‖rangeAdjProj θ.op a + kerOpProj θ.op b‖ ^ 2 =
      ‖rangeAdjProj θ.op a‖ ^ 2 + ‖kerOpProj θ.op b‖ ^ 2 := by
    rw [norm_add_sq_real, inner_rangeAdjProj_kerOpProj hθ, mul_zero, add_zero]
  have hin : ⟪rangeAdjProj θ.op a + kerOpProj θ.op b, a + b⟫_ℝ =
      ‖rangeAdjProj θ.op a‖ ^ 2 + ‖kerOpProj θ.op b‖ ^ 2 + ⟪a, b⟫_ℝ := by
    have hpa : ⟪rangeAdjProj θ.op a, a⟫_ℝ = ‖rangeAdjProj θ.op a‖ ^ 2 := by
      calc ⟪rangeAdjProj θ.op a, a⟫_ℝ
          = ⟪rangeAdjProj θ.op a, rangeAdjProj θ.op a + kerOpProj θ.op a⟫_ℝ := by
            rw [rangeAdjProj_add_kerOpProj]
        _ = ‖rangeAdjProj θ.op a‖ ^ 2 := by
            rw [inner_add_right, inner_rangeAdjProj_kerOpProj hθ, add_zero,
              real_inner_self_eq_norm_sq]
    have hkb : ⟪kerOpProj θ.op b, b⟫_ℝ = ‖kerOpProj θ.op b‖ ^ 2 := by
      calc ⟪kerOpProj θ.op b, b⟫_ℝ
          = ⟪kerOpProj θ.op b, rangeAdjProj θ.op b + kerOpProj θ.op b⟫_ℝ := by
            rw [rangeAdjProj_add_kerOpProj]
        _ = ‖kerOpProj θ.op b‖ ^ 2 := by
            rw [inner_add_right, real_inner_comm (rangeAdjProj θ.op b),
              inner_rangeAdjProj_kerOpProj hθ, zero_add, real_inner_self_eq_norm_sq]
    have hcross : ⟪rangeAdjProj θ.op a, b⟫_ℝ + ⟪kerOpProj θ.op b, a⟫_ℝ = ⟪a, b⟫_ℝ := by
      have hsym : ⟪kerOpProj θ.op b, a⟫_ℝ = ⟪kerOpProj θ.op a, b⟫_ℝ :=
        (kerOpProj_isSymmetric hθ b a).trans (real_inner_comm _ _)
      rw [hsym, ← inner_add_left, rangeAdjProj_add_kerOpProj]
    rw [inner_add_left, inner_add_right, inner_add_right, hpa, hkb]
    linarith
  rw [hnorm, hin]
  linarith

/-- Dynamic-metric averagedness of `admmMap`: for $\tau \in (0, 2)$ and row-coercive
$\theta.\mathrm{op}$, `admmMap K σ τ θ` is $\frac{1}{2}\max\{1, \tau\}$-averaged in the
$G_\theta$-metric `admmMetricOp τ θ`. -/
theorem isMetricAveraged_admmMap (K : ProperCone ℝ X) (σ : ℝ) {κ τ : ℝ}
    {θ : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2) :
    IsMetricAveraged (admmMetricOp τ θ) ((1 / 2 : ℝ) * max 1 τ) (admmMap K σ τ θ) := by
  have hτ0 : 0 < τ := hτ.1
  have hτ2 : τ < 2 := hτ.2
  have hM := isMetricOperator_admmMetricOp hθ hτ0
  have hα : (1 / 2 : ℝ) * max 1 τ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hmax : max 1 τ < 2 := max_lt one_lt_two hτ2
    linarith
  rw [isMetricAveraged_iff_cocoercive hM hα]
  intro z w
  set u := rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) -
    rangeAdjProj θ.op (K.proj w - moorePenrose θ.op θ.rhs)
  set v := kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost) -
    kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-w) + σ • θ.cost)
  have hu_eq : u = rangeAdjProj θ.op
      ((K.proj z - moorePenrose θ.op θ.rhs) - (K.proj w - moorePenrose θ.op θ.rhs)) :=
    (map_sub (rangeAdjProj θ.op) _ _).symm
  have hv_eq : v = kerOpProj θ.op
      ((-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost) -
        (-(ProperCone.innerDual (K : Set X)).proj (-w) + σ • θ.cost)) :=
    (map_sub (kerOpProj θ.op) _ _).symm
  have hu_proj : rangeAdjProj θ.op u = u ∧ kerOpProj θ.op u = 0 := by
    rw [hu_eq]
    exact ⟨rangeAdjProj_rangeAdjProj hθ _, kerOpProj_rangeAdjProj hθ _⟩
  have hv_proj : rangeAdjProj θ.op v = 0 ∧ kerOpProj θ.op v = v := by
    rw [hv_eq]
    exact ⟨rangeAdjProj_kerOpProj hθ _, kerOpProj_kerOpProj hθ _⟩
  have huv_orth : ⟪u, v⟫_ℝ = 0 := by
    rw [← hu_proj.1, ← hv_proj.2]
    exact inner_rangeAdjProj_kerOpProj hθ u v
  have hd : (admmMap K σ τ θ z - z) - (admmMap K σ τ θ w - w) = -(u + τ • v) := by
    rw [admmMap_def, admmMap_def]
    dsimp only [u, v]
    rw [smul_sub]
    abel
  have hd_rev : (admmMap K σ τ θ w - w) - (admmMap K σ τ θ z - z) = u + τ • v := by
    rw [← neg_sub, hd, neg_neg]
  have hG_act : admmMetricOp τ θ (u + τ • v) = u + v := by
    rw [admmMetricOp_apply, map_add, map_add, map_smul, map_smul, hu_proj.1, hu_proj.2,
      hv_proj.1, hv_proj.2, smul_zero, add_zero, zero_add, smul_smul, inv_mul_cancel₀ hτ0.ne',
      one_smul]
  have hcoco := admm_drs_cocoercive K σ hθ z w
  have huv_eq : (rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) +
        kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost)) -
      (rangeAdjProj θ.op (K.proj w - moorePenrose θ.op θ.rhs) +
        kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-w) + σ • θ.cost)) = u + v := by
    dsimp only [u, v]; abel
  rw [huv_eq] at hcoco
  have hnorm_uv : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, huv_orth, mul_zero, add_zero]
  have hmnorm : metricNorm (admmMetricOp τ θ) (u + τ • v) ^ 2 = ‖u‖ ^ 2 + τ * ‖v‖ ^ 2 := by
    rw [metricNorm_sq hM, hG_act, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, huv_orth, real_inner_comm u v, huv_orth,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hcoef : 1 / (2 * ((1 / 2 : ℝ) * max 1 τ)) = min 1 τ⁻¹ := by
    rw [show 2 * ((1 / 2 : ℝ) * max 1 τ) = max 1 τ by ring, one_div]
    rcases le_total 1 τ with h1τ | hτ1
    · rw [max_eq_right h1τ, min_eq_right ((inv_le_one₀ hτ0).mpr h1τ)]
    · rw [max_eq_left hτ1, inv_one, min_eq_left ((one_le_inv₀ hτ0).mpr hτ1)]
  have hmin_bound : min 1 τ⁻¹ * (‖u‖ ^ 2 + τ * ‖v‖ ^ 2) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [mul_add]
    have h1 : min 1 τ⁻¹ * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min 1 τ⁻¹ * (τ * ‖v‖ ^ 2) ≤ ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hτ0.ne' _)
    linarith
  rw [hd, metricNorm_neg, hd_rev, hG_act, hcoef, hmnorm, real_inner_comm (u + v)]
  calc min 1 τ⁻¹ * (‖u‖ ^ 2 + τ * ‖v‖ ^ 2) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := hmin_bound
    _ = ‖u + v‖ ^ 2 := hnorm_uv.symm
    _ ≤ ⟪u + v, z - w⟫_ℝ := hcoco

/-- Fixed-point–KKT correspondence for ADMM and sGS-ADMM: under row coercivity, $\sigma > 0$, and
$\tau \ne 0$, the map $(x, y, s) \mapsto x - \sigma s$ is a bijection from `kktSet K θ` onto
`fixedPoints (admmMap K σ τ θ)`. -/
theorem bijOn_kktSet_fixedPoints_admmMap (K : ProperCone ℝ X) {κ σ τ : ℝ}
    {θ : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hσ : 0 < σ) (hτ : τ ≠ 0) :
    Set.BijOn (fun p : X × Y × X ↦ p.1 - σ • p.2.2) (kktSet K θ)
      (fixedPoints (admmMap K σ τ θ)) := by
  have hfix_iff : ∀ z : X, z ∈ fixedPoints (admmMap K σ τ θ) ↔
      θ.op (K.proj z) = θ.rhs ∧
        θ.cost - σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z) ∈
          Set.range (ContinuousLinearMap.adjoint θ.op) := by
    intro z
    rw [← residualMap_eq_zero_iff_mem_fixedPoints, residualMap_admmMap]
    set a := rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs)
    set b := τ • kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost)
    have horth : ⟪a, b⟫_ℝ = 0 := by
      dsimp only [a, b]
      rw [real_inner_smul_right, inner_rangeAdjProj_kerOpProj hθ, mul_zero]
    have hzero_iff : -a - b = 0 ↔ a = 0 ∧ b = 0 := by
      refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, neg_zero, sub_zero]⟩
      have hsq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
        have h0 : ‖a + b‖ ^ 2 = 0 := by
          rw [show a + b = -(-a - b) by abel, h, neg_zero, norm_zero, zero_pow two_ne_zero]
        rwa [norm_add_sq_real, horth, mul_zero, add_zero] at h0
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖])),
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))⟩
    rw [hzero_iff]
    refine and_congr ?_ ?_
    · have ha_eq : a = moorePenrose θ.op (θ.op (K.proj z) - θ.rhs) := by
        dsimp only [a]
        rw [map_sub, rangeAdjProj_moorePenrose hθ, map_sub]
        rfl
      rw [ha_eq, (moorePenrose_injective hθ).eq_iff' (map_zero _), sub_eq_zero]
    · have hb_eq : b = (τ * σ) • kerOpProj θ.op
          (θ.cost - σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)) := by
        dsimp only [b]
        rw [mul_smul, ← map_smul (kerOpProj θ.op) σ]
        congr 2
        rw [smul_sub, smul_inv_smul₀ hσ.ne']
        abel
      rw [hb_eq, smul_eq_zero_iff_right (mul_ne_zero hτ hσ.ne'),
        kerOpProj_eq_zero_iff_mem_range_adjoint hθ]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, s⟩ hp
    rw [mem_kktSet_iff, isKKTPoint_iff] at hp
    obtain ⟨hAx, hdual, hcompl, hxK, hsK⟩ := hp
    have hpolar : -(σ • s) ∈ K.polar :=
      ProperCone.neg_mem_polar_iff_mem_innerDual.mpr
        ((ProperCone.innerDual (K : Set X)).smul_mem hsK hσ.le)
    have hmoreau : x = K.proj (x - σ • s) ∧ -(σ • s) = K.polar.proj (x - σ • s) :=
      ProperCone.eq_proj_and_polar_proj_iff.mpr
        ⟨hxK, hpolar, by rw [inner_neg_right, real_inner_smul_right, hcompl, mul_zero, neg_zero],
          by abel⟩
    have hs_proj : (ProperCone.innerDual (K : Set X)).proj (-(x - σ • s)) = σ • s := by
      have h := hmoreau.2
      rw [K.polar_proj_eq_neg_innerDual_proj_neg] at h
      exact (neg_inj.mp h).symm
    rw [hfix_iff]
    refine ⟨by rw [← hmoreau.1, hAx], y, ?_⟩
    rw [hs_proj, inv_smul_smul₀ hσ.ne']
    exact eq_sub_of_add_eq hdual
  · rintro ⟨x₁, y₁, s₁⟩ hp₁ ⟨x₂, y₂, s₂⟩ hp₂ hfeq
    rw [mem_kktSet_iff, isKKTPoint_iff] at hp₁ hp₂
    have hdeq : ∀ p : X × Y × X, IsKKTPoint K θ p →
        p.1 = K.proj (p.1 - σ • p.2.2) ∧
          p.2.2 = σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-(p.1 - σ • p.2.2)) := by
      rintro ⟨x, y, s⟩ ⟨_, _, hcompl, hxK, hsK⟩
      have hpolar : -(σ • s) ∈ K.polar :=
        ProperCone.neg_mem_polar_iff_mem_innerDual.mpr
          ((ProperCone.innerDual (K : Set X)).smul_mem hsK hσ.le)
      have hm := ProperCone.eq_proj_and_polar_proj_iff.mpr
        ⟨hxK, hpolar, by rw [inner_neg_right, real_inner_smul_right, hcompl, mul_zero, neg_zero],
          (sub_eq_add_neg x (σ • s))⟩
      have hs_eq : (ProperCone.innerDual (K : Set X)).proj (-(x - σ • s)) = σ • s := by
        have h := hm.2
        rw [K.polar_proj_eq_neg_innerDual_proj_neg] at h
        exact (neg_inj.mp h).symm
      exact ⟨hm.1, by rw [hs_eq, inv_smul_smul₀ hσ.ne']⟩
    obtain ⟨hx₁, hs₁⟩ := hdeq (x₁, y₁, s₁) hp₁
    obtain ⟨hx₂, hs₂⟩ := hdeq (x₂, y₂, s₂) hp₂
    dsimp only at hx₁ hs₁ hx₂ hs₂ hfeq
    have hx_eq : x₁ = x₂ := by rw [hx₁, hx₂, hfeq]
    have hs_eq : s₁ = s₂ := by rw [hs₁, hs₂, hfeq]
    have hy_eq : y₁ = y₂ := hθ.adjoint_injective <| by
      have h1 := hp₁.2.1
      have h2 := hp₂.2.1
      change ContinuousLinearMap.adjoint θ.op y₁ + s₁ = θ.cost at h1
      change ContinuousLinearMap.adjoint θ.op y₂ + s₂ = θ.cost at h2
      rw [hs_eq] at h1
      exact add_right_cancel (h1.trans h2.symm)
    exact Prod.ext hx_eq (Prod.ext hy_eq hs_eq)
  · intro z hz
    rw [hfix_iff] at hz
    obtain ⟨hAx, y, hy⟩ := hz
    set x := K.proj z
    set s := σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)
    refine ⟨(x, y, s), ?_, ?_⟩
    · rw [mem_kktSet_iff, isKKTPoint_iff]
      refine ⟨hAx, ?_, ?_, K.proj_mem z,
        (ProperCone.innerDual (K : Set X)).smul_mem
          ((ProperCone.innerDual (K : Set X)).proj_mem (-z)) (inv_nonneg.mpr hσ.le)⟩
      · change ContinuousLinearMap.adjoint θ.op y + s = θ.cost
        rw [hy]; abel
      · have horth := K.inner_proj_polar_proj z
        rw [K.polar_proj_eq_neg_innerDual_proj_neg, inner_neg_right, neg_eq_zero] at horth
        dsimp only [x, s]
        rw [real_inner_smul_right, horth, mul_zero]
    · dsimp only [x, s]
      rw [smul_inv_smul₀ hσ.ne']
      exact proj_sub_innerDual_proj_neg K z

/-- Fixed-point existence for ADMM and sGS-ADMM is equivalent to KKT solvability under row
coercivity, $\sigma > 0$, and $\tau \ne 0$. -/
theorem fixedPoints_admmMap_nonempty_iff (K : ProperCone ℝ X) {κ σ τ : ℝ}
    {θ : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hσ : 0 < σ) (hτ : τ ≠ 0) :
    (fixedPoints (admmMap K σ τ θ)).Nonempty ↔ θ ∈ kktDomain K := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap K hθ hσ hτ
  rw [mem_kktDomain_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ let ⟨p, hp, _⟩ := hbij.surjOn hz; ⟨p, hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.1 - σ • p.2.2, hbij.mapsTo hp⟩⟩

end MetricAveragednessAndKKT

/-! ### 2. Standing Assumptions and Linear-Growth Necessity -/

section StandingAssumptionsAndGrowth

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Explicit nonnegative affine parameter-Lipschitz modulus
$L_U(r) = \kappa'_U + (1 + |\tau|) c_U r$ for ADMM and sGS-ADMM parameterized by row coercivity
$\kappa$, operator/data bounds $(M_A, M_b, M_c)$, and algorithm parameters $(\sigma, \tau)$. -/
noncomputable def admmModulus (κ M_A M_b M_c σ τ : ℝ) (r : ℝ) : ℝ :=
  (admmOpLipConst κ M_A * max 0 M_b + |κ| ^ (-(1 / 2 : ℝ)) +
      |τ| * |σ| * (admmOpLipConst κ M_A * max 0 M_c + 1)) +
    ((1 + |τ|) * admmOpLipConst κ M_A) * r

/-- Definitional unfolding of `admmModulus`. -/
theorem admmModulus_def (κ M_A M_b M_c σ τ r : ℝ) :
    admmModulus κ M_A M_b M_c σ τ r =
      (admmOpLipConst κ M_A * max 0 M_b + |κ| ^ (-(1 / 2 : ℝ)) +
          |τ| * |σ| * (admmOpLipConst κ M_A * max 0 M_c + 1)) +
        ((1 + |τ|) * admmOpLipConst κ M_A) * r := rfl

/-- `admmModulus` is a nonnegative affine modulus (`IsNonnegAffineModulus`). -/
theorem isNonnegAffineModulus_admmModulus (κ M_A M_b M_c σ τ : ℝ) :
    IsNonnegAffineModulus (admmModulus κ M_A M_b M_c σ τ) := by
  have hc := admmOpLipConst_nonneg κ M_A
  have hr : 0 ≤ |κ| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg κ) _
  exact ⟨_, by positivity, _, by positivity, fun _ ↦ rfl⟩

/-- Pointwise parameter-Lipschitz bound for `admmMap` on uniformly row-coercive, data-bounded
conic-LP parameters. -/
theorem norm_admmMap_sub_le (K : ProperCone ℝ X) {κ M_A M_b M_c σ τ : ℝ}
    {θ θ' : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hθ' : IsRowCoercive κ θ'.op)
    (hMA : ‖θ.op‖ ≤ M_A) (hMA' : ‖θ'.op‖ ≤ M_A) (hMb : ‖θ.rhs‖ ≤ M_b) (hMc : ‖θ.cost‖ ≤ M_c)
    (z : X) :
    ‖admmMap K σ τ θ z - admmMap K σ τ θ' z‖ ≤
      admmModulus κ M_A M_b M_c σ τ ‖z‖ * ‖θ - θ'‖ := by
  have := FiniteDimensional.completeSpace ℝ X
  obtain ⟨hmp_lip, hker_eq, hproj_lip⟩ :=
    norm_moorePenrose_and_proj_sub_le_admmOpLipConst hθ hθ' hMA hMA'
  set c_U := admmOpLipConst κ M_A
  have hc_nn : 0 ≤ c_U := admmOpLipConst_nonneg κ M_A
  have hOp : ‖θ.op - θ'.op‖ ≤ ‖θ - θ'‖ := by
    simpa [ConicLPParam.sub_op] using ConicLPParam.op_norm_le_norm (θ - θ')
  have hRhs : ‖θ.rhs - θ'.rhs‖ ≤ ‖θ - θ'‖ := by
    simpa [ConicLPParam.sub_rhs] using ConicLPParam.norm_rhs_le_norm (θ - θ')
  have hCost : ‖θ.cost - θ'.cost‖ ≤ ‖θ - θ'‖ := by
    simpa [ConicLPParam.sub_cost] using ConicLPParam.norm_cost_le_norm (θ - θ')
  have hdecomp : admmMap K σ τ θ z - admmMap K σ τ θ' z =
      -(rangeAdjProj θ.op - rangeAdjProj θ'.op) (K.proj z) +
      τ • (kerOpProj θ.op - kerOpProj θ'.op) ((ProperCone.innerDual (K : Set X)).proj (-z)) +
      ((moorePenrose θ.op - moorePenrose θ'.op) θ.rhs +
        moorePenrose θ'.op (θ.rhs - θ'.rhs)) -
      (τ * σ) • ((kerOpProj θ.op - kerOpProj θ'.op) θ.cost +
        kerOpProj θ'.op (θ.cost - θ'.cost)) := by
    rw [admmMap_def, admmMap_def, map_sub, map_sub, rangeAdjProj_moorePenrose hθ,
      rangeAdjProj_moorePenrose hθ', map_add, map_add, map_neg, map_neg, map_smul, map_smul,
      smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul]
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub, smul_add, smul_sub]
    abel
  have h1 : ‖-(rangeAdjProj θ.op - rangeAdjProj θ'.op) (K.proj z)‖ ≤
      c_U * ‖z‖ * ‖θ - θ'‖ := by
    rw [norm_neg]
    calc ‖(rangeAdjProj θ.op - rangeAdjProj θ'.op) (K.proj z)‖
        ≤ ‖rangeAdjProj θ.op - rangeAdjProj θ'.op‖ * ‖K.proj z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c_U * ‖θ.op - θ'.op‖) * ‖z‖ :=
          mul_le_mul hproj_lip (norm_proj_le_norm K z) (norm_nonneg _) (by positivity)
      _ ≤ (c_U * ‖θ - θ'‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOp hc_nn) (norm_nonneg z)
      _ = c_U * ‖z‖ * ‖θ - θ'‖ := by ring
  have h2 : ‖τ • (kerOpProj θ.op - kerOpProj θ'.op)
      ((ProperCone.innerDual (K : Set X)).proj (-z))‖ ≤ |τ| * c_U * ‖z‖ * ‖θ - θ'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdual_le : ‖(ProperCone.innerDual (K : Set X)).proj (-z)‖ ≤ ‖z‖ := by
      simpa [norm_neg] using norm_proj_le_norm (ProperCone.innerDual (K : Set X)) (-z)
    have hker_lip : ‖kerOpProj θ.op - kerOpProj θ'.op‖ ≤ c_U * ‖θ.op - θ'.op‖ :=
      hker_eq ▸ hproj_lip
    calc |τ| * ‖(kerOpProj θ.op - kerOpProj θ'.op)
            ((ProperCone.innerDual (K : Set X)).proj (-z))‖
        ≤ |τ| * (‖kerOpProj θ.op - kerOpProj θ'.op‖ *
            ‖(ProperCone.innerDual (K : Set X)).proj (-z)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg τ)
      _ ≤ |τ| * ((c_U * ‖θ.op - θ'.op‖) * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hker_lip hdual_le (norm_nonneg _) (by positivity)) (abs_nonneg τ)
      _ ≤ |τ| * ((c_U * ‖θ - θ'‖) * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOp hc_nn) (norm_nonneg z))
            (abs_nonneg τ)
      _ = |τ| * c_U * ‖z‖ * ‖θ - θ'‖ := by ring
  have h3 : ‖(moorePenrose θ.op - moorePenrose θ'.op) θ.rhs +
      moorePenrose θ'.op (θ.rhs - θ'.rhs)‖ ≤
      (c_U * max 0 M_b + |κ| ^ (-(1 / 2 : ℝ))) * ‖θ - θ'‖ := by
    have hκ_abs : |κ| = κ := abs_of_pos hθ.pos
    have hMb' : ‖θ.rhs‖ ≤ max 0 M_b := hMb.trans (le_max_right 0 M_b)
    calc ‖(moorePenrose θ.op - moorePenrose θ'.op) θ.rhs +
            moorePenrose θ'.op (θ.rhs - θ'.rhs)‖
        ≤ ‖(moorePenrose θ.op - moorePenrose θ'.op) θ.rhs‖ +
            ‖moorePenrose θ'.op (θ.rhs - θ'.rhs)‖ := norm_add_le _ _
      _ ≤ ‖moorePenrose θ.op - moorePenrose θ'.op‖ * ‖θ.rhs‖ +
            ‖moorePenrose θ'.op‖ * ‖θ.rhs - θ'.rhs‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (c_U * ‖θ.op - θ'.op‖) * max 0 M_b +
            κ ^ (-(1 / 2 : ℝ)) * ‖θ - θ'‖ :=
          add_le_add (mul_le_mul hmp_lip hMb' (norm_nonneg _) (by positivity))
            (mul_le_mul (norm_moorePenrose_le hθ') hRhs (norm_nonneg _)
              (Real.rpow_nonneg hθ.pos.le _))
      _ ≤ (c_U * ‖θ - θ'‖) * max 0 M_b + |κ| ^ (-(1 / 2 : ℝ)) * ‖θ - θ'‖ := by
          rw [hκ_abs]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOp hc_nn) (le_max_left 0 M_b))
            le_rfl
      _ = (c_U * max 0 M_b + |κ| ^ (-(1 / 2 : ℝ))) * ‖θ - θ'‖ := by ring
  have h4 : ‖(τ * σ) • ((kerOpProj θ.op - kerOpProj θ'.op) θ.cost +
      kerOpProj θ'.op (θ.cost - θ'.cost))‖ ≤
      (|τ| * |σ| * (c_U * max 0 M_c + 1)) * ‖θ - θ'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hMc' : ‖θ.cost‖ ≤ max 0 M_c := hMc.trans (le_max_right 0 M_c)
    have hker_lip : ‖kerOpProj θ.op - kerOpProj θ'.op‖ ≤ c_U * ‖θ.op - θ'.op‖ :=
      hker_eq ▸ hproj_lip
    have hsum : ‖(kerOpProj θ.op - kerOpProj θ'.op) θ.cost +
        kerOpProj θ'.op (θ.cost - θ'.cost)‖ ≤ (c_U * max 0 M_c + 1) * ‖θ - θ'‖ := by
      calc ‖(kerOpProj θ.op - kerOpProj θ'.op) θ.cost + kerOpProj θ'.op (θ.cost - θ'.cost)‖
          ≤ ‖(kerOpProj θ.op - kerOpProj θ'.op) θ.cost‖ +
              ‖kerOpProj θ'.op (θ.cost - θ'.cost)‖ := norm_add_le _ _
        _ ≤ ‖kerOpProj θ.op - kerOpProj θ'.op‖ * ‖θ.cost‖ +
              ‖kerOpProj θ'.op‖ * ‖θ.cost - θ'.cost‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (c_U * ‖θ.op - θ'.op‖) * max 0 M_c + 1 * ‖θ - θ'‖ :=
            add_le_add (mul_le_mul hker_lip hMc' (norm_nonneg _) (by positivity))
              (mul_le_mul (norm_kerOpProj_le_one hθ') hCost (norm_nonneg _) zero_le_one)
        _ ≤ (c_U * ‖θ - θ'‖) * max 0 M_c + 1 * ‖θ - θ'‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOp hc_nn)
                (le_max_left 0 M_c)) le_rfl
        _ = (c_U * max 0 M_c + 1) * ‖θ - θ'‖ := by ring
    calc |τ| * |σ| * ‖(kerOpProj θ.op - kerOpProj θ'.op) θ.cost +
            kerOpProj θ'.op (θ.cost - θ'.cost)‖
        ≤ |τ| * |σ| * ((c_U * max 0 M_c + 1) * ‖θ - θ'‖) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (|τ| * |σ| * (c_U * max 0 M_c + 1)) * ‖θ - θ'‖ := by ring
  rw [hdecomp]
  set t1 := -(rangeAdjProj θ.op - rangeAdjProj θ'.op) (K.proj z)
  set t2 := τ • (kerOpProj θ.op - kerOpProj θ'.op) ((ProperCone.innerDual (K : Set X)).proj (-z))
  set t3 := (moorePenrose θ.op - moorePenrose θ'.op) θ.rhs + moorePenrose θ'.op (θ.rhs - θ'.rhs)
  set t4 := (τ * σ) • ((kerOpProj θ.op - kerOpProj θ'.op) θ.cost +
    kerOpProj θ'.op (θ.cost - θ'.cost))
  have htri : ‖t1 + t2 + t3 - t4‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  rw [admmModulus_def]
  linarith

/-- Verification of `StandingAssumptions` for ADMM and sGS-ADMM on any compact parameter set
$U \subset \mathcal{D}$ satisfying uniform row coercivity $\mathcal{A}\mathcal{A}^* \succeq_Y
\kappa_U\,\mathrm{Id}_Y$ ($\kappa_U > 0$), with $\sigma > 0$ and $\tau \in (0, 2)$. -/
theorem standingAssumptions_admm (K : ProperCone ℝ X) {U : Set (ConicLPParam X Y)}
    (hU : IsCompact U) {κ σ τ : ℝ} (hσ : 0 < σ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 2)
    (hcoerc : ∀ θ ∈ U, IsRowCoercive κ θ.op) :
    ∃ L_U : ℝ → ℝ, StandingAssumptions K U (admmMap K σ τ) (admmMetricOp τ)
      (fun _ ↦ (1 / 2 : ℝ) * max 1 τ) (min 1 τ⁻¹) (max 1 τ⁻¹) L_U := by
  have := FiniteDimensional.completeSpace ℝ X
  obtain ⟨R, hR⟩ := hU.isBounded.subset_closedBall (0 : ConicLPParam X Y)
  have hbd : ∀ θ ∈ U, ‖θ.op‖ ≤ R ∧ ‖θ.rhs‖ ≤ R ∧ ‖θ.cost‖ ≤ R := fun θ hθ ↦ by
    have hnorm : ‖θ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hθ
    exact ⟨(ConicLPParam.op_norm_le_norm θ).trans hnorm,
      (ConicLPParam.norm_rhs_le_norm θ).trans hnorm,
      (ConicLPParam.norm_cost_le_norm θ).trans hnorm⟩
  refine ⟨admmModulus κ R R R σ τ,
    { fix_nonempty_iff := fun θ hθ ↦
        fixedPoints_admmMap_nonempty_iff K (hcoerc θ hθ) hσ hτ.1.ne'
      metric_averaged := fun θ hθ ↦ isMetricAveraged_admmMap K σ (hcoerc θ hθ) hτ
      pos_m_U := lt_min zero_lt_one (inv_pos.mpr hτ.1)
      le_metric_bounds := min_le_max
      metric_op := fun θ hθ ↦ isMetricOperator_admmMetricOp (hcoerc θ hθ) hτ.1
      affine_modulus := isNonnegAffineModulus_admmModulus κ R R R σ τ
      param_lipschitz := fun θ hθ θ' hθ' z ↦
        norm_admmMap_sub_le K (hcoerc θ hθ) (hcoerc θ' hθ')
          (hbd θ hθ).1 (hbd θ' hθ').1 (hbd θ hθ).2.1 (hbd θ hθ).2.2 z }⟩

/-- Concrete 2D intended-domain non-vacuity witness showing `standingAssumptions_admm` is jointly
satisfied on a compact parameter family over $\mathbb{R}^2_+$ containing non-degenerate KKT
instances. -/
theorem exists_standingAssumptions_admm_2d :
    ∃ (U : Set (ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ)) (L_U : ℝ → ℝ),
      IsCompact U ∧ (U ∩ kktDomain (ProperCone.nonnegOrthant (Fin 2))).Nonempty ∧
      StandingAssumptions (ProperCone.nonnegOrthant (Fin 2)) U
        (admmMap (ProperCone.nonnegOrthant (Fin 2)) 1 1) (admmMetricOp 1)
        (fun _ ↦ (1 / 2 : ℝ) * max 1 1) (min 1 (1 : ℝ)⁻¹) (max 1 (1 : ℝ)⁻¹) L_U := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let K := ProperCone.nonnegOrthant (Fin 2)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let θ₀ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ := ⟨A, 1, c⟩
  have hA_adj : ∀ y : ℝ, ContinuousLinearMap.adjoint A y = WithLp.toLp 2 (fun _ : Fin 2 ↦ y) := by
    intro y
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [A, add_apply, PiLp.proj_apply, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hcoerc : IsRowCoercive 2 θ₀.op := by
    refine ⟨zero_lt_two, fun y ↦ ?_⟩
    change 2 * ‖y‖ ^ 2 ≤ ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ
    rw [hA_adj]
    simp only [A, add_apply, PiLp.proj_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
      RCLike.conj_to_real]
    linarith
  have hkkt : θ₀ ∈ kktDomain K := by
    rw [mem_kktDomain_iff]
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    refine ⟨(x₀, 1, 0), ?_⟩
    rw [mem_kktSet_iff, isKKTPoint_iff]
    refine ⟨?_, ?_, by simp, ?_, (ProperCone.innerDual _).zero_mem⟩
    · simp [θ₀, A, x₀, h10]
    · apply PiLp.ext; intro i
      change (ContinuousLinearMap.adjoint A 1 + 0).ofLp i = c.ofLp i
      rw [hA_adj]; simp [c]
    · rw [ProperCone.mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp [x₀, h10]
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm K (U := {θ₀}) isCompact_singleton
    zero_lt_one ⟨zero_lt_one, one_lt_two⟩ fun θ hθ ↦ by rwa [Set.mem_singleton_iff.mp hθ]
  exact ⟨{θ₀}, L_U, isCompact_singleton, ⟨θ₀, Set.mem_singleton θ₀, hkkt⟩, hAss⟩

/-- Exact ray evaluation of $T_\theta(t d) - T_{\theta'}(t d)$ for $d \in K$ and $t \ge 0$ when
$\theta.\mathrm{rhs} = \theta'.\mathrm{rhs}$ and $\theta.\mathrm{cost} = \theta'.\mathrm{cost}$.
-/
theorem admmMap_smul_sub_admmMap_eq (K : ProperCone ℝ X) (σ τ : ℝ)
    {θ θ' : ConicLPParam X Y} (hb : θ.rhs = θ'.rhs) (hc : θ.cost = θ'.cost)
    {d : X} (hd : d ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    admmMap K σ τ θ (t • d) - admmMap K σ τ θ' (t • d) =
      -(t • (rangeAdjProj θ.op d - rangeAdjProj θ'.op d)) +
        (rangeAdjProj θ.op (moorePenrose θ.op θ.rhs) -
          rangeAdjProj θ'.op (moorePenrose θ'.op θ.rhs) +
          (τ * σ) • (rangeAdjProj θ.op θ.cost - rangeAdjProj θ'.op θ.cost)) := by
  have := FiniteDimensional.completeSpace ℝ X
  have htd : t • d ∈ K := K.smul_mem hd ht
  rw [admmMap_def, admmMap_def, K.proj_of_mem htd, innerDual_proj_neg_of_mem htd, hb, hc]
  simp only [kerOpProj_apply, neg_zero, zero_add, map_sub, map_smul, smul_sub, smul_smul]
  abel

/-- Simplified ray evaluation under row coercivity:
$T_\theta(t d) - T_{\theta'}(t d) = -t(P_{\mathcal{A}} - P_{\mathcal{A}'})d +
(\mathcal{A}^\dagger b - {\mathcal{A}'}^\dagger b + \tau\sigma(P_{\mathcal{A}} -
P_{\mathcal{A}'})c)$. -/
theorem admmMap_smul_sub_admmMap_eq_of_isRowCoercive (K : ProperCone ℝ X) (σ τ : ℝ)
    {κ : ℝ} {θ θ' : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hθ' : IsRowCoercive κ θ'.op)
    (hb : θ.rhs = θ'.rhs) (hc : θ.cost = θ'.cost) {d : X} (hd : d ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    admmMap K σ τ θ (t • d) - admmMap K σ τ θ' (t • d) =
      -(t • (rangeAdjProj θ.op d - rangeAdjProj θ'.op d)) +
        (moorePenrose θ.op θ.rhs - moorePenrose θ'.op θ.rhs +
          (τ * σ) • (rangeAdjProj θ.op θ.cost - rangeAdjProj θ'.op θ.cost)) := by
  have := FiniteDimensional.completeSpace ℝ X
  rw [admmMap_smul_sub_admmMap_eq K σ τ hb hc hd ht, rangeAdjProj_moorePenrose hθ,
    rangeAdjProj_moorePenrose hθ']

/-- Ray unboundedness of ADMM parameter differences: whenever `Submodule.span ℝ (K : Set X) = ⊤`
and $P_{\mathcal{A}} \ne P_{\mathcal{A}'}$ (with identical $b$ and $c$), there exists $d \in K$
along which $\|T_\theta(t d) - T_{\theta'}(t d)\| \to \infty$ as $t \to \infty$. -/
theorem exists_mem_tendsto_norm_admmMap_sub_atTop (K : ProperCone ℝ X) (σ τ : ℝ)
    (hspan : Submodule.span ℝ (K : Set X) = ⊤) {θ θ' : ConicLPParam X Y}
    (hb : θ.rhs = θ'.rhs) (hc : θ.cost = θ'.cost)
    (hproj : rangeAdjProj θ.op ≠ rangeAdjProj θ'.op) :
    ∃ d ∈ K, Tendsto (fun t : ℝ ↦ ‖admmMap K σ τ θ (t • d) - admmMap K σ τ θ' (t • d)‖)
      atTop atTop := by
  have hd_ex : ∃ d ∈ K, rangeAdjProj θ.op d ≠ rangeAdjProj θ'.op d := by
    by_contra hnone
    push Not at hnone
    apply hproj
    ext x
    have hx : x ∈ Submodule.span ℝ (K : Set X) := by rw [hspan]; trivial
    refine Submodule.span_induction (fun y hy ↦ hnone y hy) ?_ ?_ ?_ hx
    · simp
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro r u _ hu; simp [hu]
  obtain ⟨d, hdK, hd_ne⟩ := hd_ex
  set v := rangeAdjProj θ.op d - rangeAdjProj θ'.op d
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hd_ne)
  set w := rangeAdjProj θ.op (moorePenrose θ.op θ.rhs) -
    rangeAdjProj θ'.op (moorePenrose θ'.op θ.rhs) +
    (τ * σ) • (rangeAdjProj θ.op θ.cost - rangeAdjProj θ'.op θ.cost)
  refine ⟨d, hdK, tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
  refine ⟨max 0 ((M + ‖w‖) / ‖v‖), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have htM : M + ‖w‖ ≤ t * ‖v‖ := (div_le_iff₀ hv_pos).mp ((le_max_right _ _).trans ht)
  rw [admmMap_smul_sub_admmMap_eq K σ τ hb hc hdK ht0]
  have htri : ‖t • v‖ - ‖w‖ ≤ ‖-(t • v) + w‖ := by
    have h1 := norm_sub_le (-(t • v) + w) w
    rw [add_sub_cancel_right, norm_neg] at h1
    linarith
  rw [norm_smul, Real.norm_of_nonneg ht0] at htri
  linarith

/-- Impossibility of a state-uniform parameter Lipschitz bound on $U \times X$ whenever $K$ spans
$X$ and $U$ contains parameters sharing $(b, c)$ with distinct projections
$P_{\mathcal{A}} \ne P_{\mathcal{A}'}$. -/
theorem not_exists_uniform_param_lipschitz_admmMap (K : ProperCone ℝ X) (σ τ : ℝ)
    (hspan : Submodule.span ℝ (K : Set X) = ⊤) {U : Set (ConicLPParam X Y)}
    {θ θ' : ConicLPParam X Y} (hθ : θ ∈ U) (hθ' : θ' ∈ U)
    (hb : θ.rhs = θ'.rhs) (hc : θ.cost = θ'.cost)
    (hproj : rangeAdjProj θ.op ≠ rangeAdjProj θ'.op) :
    ¬ ∃ l_U : ℝ, ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ z : X,
      ‖admmMap K σ τ θ₁ z - admmMap K σ τ θ₂ z‖ ≤ l_U * ‖θ₁ - θ₂‖ := by
  rintro ⟨l_U, hlip⟩
  obtain ⟨d, -, htend⟩ :=
    exists_mem_tendsto_norm_admmMap_sub_atTop K σ τ hspan hb hc hproj
  obtain ⟨t, ht⟩ := (tendsto_atTop.mp htend (l_U * ‖θ - θ'‖ + 1)).exists
  linarith [hlip θ hθ θ' hθ' (t • d)]

end StandingAssumptionsAndGrowth

/-! ### 3. Partial Superposition and Projected KKT-Residual Bridge -/

section PartialSuperpositionAndKKTBridge

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- State-independent residual difference formula for ADMM/sGS-ADMM when $\theta.\mathrm{op} =
\theta'.\mathrm{op}$. -/
theorem residualMap_admmMap_sub_of_op_eq (K : ProperCone ℝ X) (σ τ : ℝ)
    {θ θ' : ConicLPParam X Y} (hop : θ.op = θ'.op) (z : X) :
    residualMap (admmMap K σ τ) θ z - residualMap (admmMap K σ τ) θ' z =
      rangeAdjProj θ.op (moorePenrose θ.op (θ.rhs - θ'.rhs)) -
        (τ * σ) • kerOpProj θ.op (θ.cost - θ'.cost) := by
  have := FiniteDimensional.completeSpace ℝ X
  rw [residualMap_admmMap, residualMap_admmMap, ← hop]
  simp only [map_sub, map_add, map_neg, map_smul, smul_add, smul_sub, smul_neg, smul_smul]
  abel

/-- State-independent residual difference formula under row coercivity when
$\theta.\mathrm{op} = \theta'.\mathrm{op} = \mathcal{A}$:
$\delta_\theta(z) - \delta_{\theta'}(z) = \mathcal{A}^\dagger(b - b') -
\tau\sigma P_{\mathcal{A}}^\perp(c - c')$. -/
theorem residualMap_admmMap_sub_of_isRowCoercive (K : ProperCone ℝ X) (σ τ : ℝ)
    {κ : ℝ} {θ θ' : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hop : θ.op = θ'.op) (z : X) :
    residualMap (admmMap K σ τ) θ z - residualMap (admmMap K σ τ) θ' z =
      moorePenrose θ.op (θ.rhs - θ'.rhs) - (τ * σ) • kerOpProj θ.op (θ.cost - θ'.cost) := by
  have := FiniteDimensional.completeSpace ℝ X
  rw [residualMap_admmMap_sub_of_op_eq K σ τ hop z, rangeAdjProj_moorePenrose hθ]

/-- Partial superposition for ADMM and sGS-ADMM: when every $\theta \in U$ shares a fixed
row-coercive operator $\mathcal{A}$, `admmMap K σ τ` satisfies `HasConstantResidualDiff`. -/
theorem hasConstantResidualDiff_admm (K : ProperCone ℝ X) (σ τ : ℝ)
    {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) {U : Set (ConicLPParam X Y)}
    (hU : ∀ θ ∈ U, θ.op = A) :
    HasConstantResidualDiff U (admmMap K σ τ) := by
  have := FiniteDimensional.completeSpace ℝ X
  let B : ConicLPParam X Y →L[ℝ] X :=
    (moorePenrose A).comp ConicLPParam.rhsCLM -
      (τ * σ) • ((kerOpProj A).comp ConicLPParam.costCLM)
  refine ⟨B, fun θ hθ θ' hθ' z ↦ ?_⟩
  have hθA : θ.op = A := hU θ hθ
  have hθ'A : θ'.op = A := hU θ' hθ'
  have hcoerc : IsRowCoercive κ θ.op := hθA.symm ▸ hA
  rw [residualMap_admmMap_sub_of_isRowCoercive K σ τ hcoerc (hθA.trans hθ'A.symm) z, hθA]
  simp [B, ConicLPParam.sub_rhs, ConicLPParam.sub_cost]

/-- Corollary: when $\mathcal{A}$ is fixed and row-coercive on $U$, ADMM and sGS-ADMM satisfy
state-uniform residual Lipschitz continuity `HasUniformResidualLip`. -/
theorem exists_hasUniformResidualLip_admm (K : ProperCone ℝ X) (σ τ : ℝ)
    {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) {U : Set (ConicLPParam X Y)}
    (hU : ∀ θ ∈ U, θ.op = A) :
    ∃ l_U : ℝ, HasUniformResidualLip U (admmMap K σ τ) l_U :=
  (hasConstantResidualDiff_admm K σ τ hA hU).exists_hasUniformResidualLip

/-- Projected KKT residual
$r_\theta(z) = \|\mathcal{A} X - b\| + \inf_{y \in Y} \|\mathcal{A}^* y + S - c\|$ associated with
the Moreau-recovered primal–dual pair $X = \Pi_K(z)$, $S = \sigma^{-1} \Pi_{K^*}(-z)$. -/
noncomputable def admmKKTResidual (K : ProperCone ℝ X) (σ : ℝ) (θ : ConicLPParam X Y) (z : X) :
    ℝ :=
  let X_z := K.proj z
  let S_z := σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)
  ‖θ.op X_z - θ.rhs‖ +
    Metric.infDist (θ.cost - S_z) (Set.range (ContinuousLinearMap.adjoint θ.op))

/-- Definitional unfolding of `admmKKTResidual`. -/
theorem admmKKTResidual_def (K : ProperCone ℝ X) (σ : ℝ) (θ : ConicLPParam X Y) (z : X) :
    admmKKTResidual K σ θ z =
      ‖θ.op (K.proj z) - θ.rhs‖ +
        Metric.infDist (θ.cost - σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z))
          (Set.range (ContinuousLinearMap.adjoint θ.op)) := rfl

/-- Identification of the dual-residual term in `admmKKTResidual` with the explicit infimum
$\inf_{y \in Y} \|\mathcal{A}^* y + S - c\|$. -/
theorem infDist_admmDualSlack_eq_sInf (K : ProperCone ℝ X) (σ : ℝ) (θ : ConicLPParam X Y) (z : X) :
    Metric.infDist (θ.cost - σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z))
        (Set.range (ContinuousLinearMap.adjoint θ.op)) =
      sInf (Set.range fun y : Y ↦
        ‖ContinuousLinearMap.adjoint θ.op y +
          σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z) - θ.cost‖) := by
  have := FiniteDimensional.completeSpace ℝ X
  set S_z := σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)
  have hne : (Set.range (ContinuousLinearMap.adjoint θ.op)).Nonempty := ⟨0, 0, map_zero _⟩
  have hne_r : (Set.range fun y : Y ↦
      ‖ContinuousLinearMap.adjoint θ.op y + S_z - θ.cost‖).Nonempty := ⟨_, 0, rfl⟩
  have hbdd : BddBelow (Set.range fun y : Y ↦
      ‖ContinuousLinearMap.adjoint θ.op y + S_z - θ.cost‖) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_r ?_
    rintro _ ⟨y, rfl⟩
    have hle := Metric.infDist_le_dist_of_mem (x := θ.cost - S_z)
      (Set.mem_range_self y (f := ContinuousLinearMap.adjoint θ.op))
    rw [dist_eq_norm, norm_sub_rev] at hle
    rwa [show ContinuousLinearMap.adjoint θ.op y - (θ.cost - S_z) =
      ContinuousLinearMap.adjoint θ.op y + S_z - θ.cost by abel] at hle
  · refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨y, rfl⟩
    rw [dist_eq_norm, norm_sub_rev,
      show ContinuousLinearMap.adjoint θ.op y - (θ.cost - S_z) =
        ContinuousLinearMap.adjoint θ.op y + S_z - θ.cost by abel]
    exact csInf_le hbdd ⟨y, rfl⟩

/-- Exact cone feasibility and complementarity of the Moreau-recovered pair
$(X, S) = (\Pi_K(z), \sigma^{-1} \Pi_{K^*}(-z))$ for every $z \in X$ and $\sigma > 0$. -/
theorem admmRecoveredPair_mem_and_inner_eq_zero (K : ProperCone ℝ X) {σ : ℝ} (hσ : 0 < σ) (z : X) :
    let X_z := K.proj z
    let S_z := σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)
    X_z ∈ K ∧ S_z ∈ ProperCone.innerDual (K : Set X) ∧ ⟪X_z, S_z⟫_ℝ = 0 := by
  have := FiniteDimensional.completeSpace ℝ X
  refine ⟨K.proj_mem z,
    (ProperCone.innerDual (K : Set X)).smul_mem ((ProperCone.innerDual (K : Set X)).proj_mem (-z))
      (inv_nonneg.mpr hσ.le), ?_⟩
  have horth := K.inner_proj_polar_proj z
  rw [K.polar_proj_eq_neg_innerDual_proj_neg, inner_neg_right, neg_eq_zero] at horth
  rw [real_inner_smul_right, horth, mul_zero]

/-- Two-sided KKT-residual bridge for ADMM and sGS-ADMM: for row-coercive $\theta.\mathrm{op}$
with $\|\theta.\mathrm{op}\| \le M_A$ ($M_A > 0$) and $\sigma, \tau > 0$,
$\frac{1}{2}\min\{1/M_A, \tau\sigma\}\,r_\theta(z) \le \|\delta_\theta(z)\| \le
\max\{\kappa^{-1/2}, \tau\sigma\}\,r_\theta(z)$. -/
theorem admmKKTResidual_bridge (K : ProperCone ℝ X) {κ M_A σ τ : ℝ} {θ : ConicLPParam X Y}
    (hθ : IsRowCoercive κ θ.op) (hMA_pos : 0 < M_A) (hMA : ‖θ.op‖ ≤ M_A)
    (hσ : 0 < σ) (hτ : 0 < τ) (z : X) :
    (1 / 2 : ℝ) * min (1 / M_A) (τ * σ) * admmKKTResidual K σ θ z ≤
        ‖residualMap (admmMap K σ τ) θ z‖ ∧
      ‖residualMap (admmMap K σ τ) θ z‖ ≤
        max (κ ^ (-(1 / 2 : ℝ))) (τ * σ) * admmKKTResidual K σ θ z := by
  have := FiniteDimensional.completeSpace ℝ X
  set X_z := K.proj z
  set S_z := σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)
  set a := moorePenrose θ.op (θ.op X_z - θ.rhs)
  set b := (τ * σ) • kerOpProj θ.op (θ.cost - S_z)
  have hres : residualMap (admmMap K σ τ) θ z = -(a + b) := by
    rw [residualMap_admmMap]
    have ha : rangeAdjProj θ.op (X_z - moorePenrose θ.op θ.rhs) = a := by
      dsimp only [a]; rw [map_sub, rangeAdjProj_moorePenrose hθ, map_sub]; rfl
    have hb : τ • kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost) =
        b := by
      dsimp only [b, S_z]
      rw [mul_smul, ← map_smul (kerOpProj θ.op) σ]
      congr 2
      rw [smul_sub, smul_inv_smul₀ hσ.ne']
      abel
    rw [ha, hb]; abel
  have horth : ⟪a, b⟫_ℝ = 0 := by
    dsimp only [a, b]
    rw [← rangeAdjProj_moorePenrose hθ (θ.op X_z - θ.rhs), real_inner_smul_right,
      inner_rangeAdjProj_kerOpProj hθ, mul_zero]
  have hnorm_res : ‖residualMap (admmMap K σ τ) θ z‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [hres, norm_neg, norm_add_sq_real, horth, mul_zero, add_zero]
  have ha_lower : (1 / M_A) * ‖θ.op X_z - θ.rhs‖ ≤ ‖a‖ := by
    have hAa : θ.op a = θ.op X_z - θ.rhs := op_moorePenrose_apply hθ _
    have h1 : ‖θ.op X_z - θ.rhs‖ ≤ M_A * ‖a‖ := by
      calc ‖θ.op X_z - θ.rhs‖ = ‖θ.op a‖ := by rw [hAa]
        _ ≤ ‖θ.op‖ * ‖a‖ := θ.op.le_opNorm a
        _ ≤ M_A * ‖a‖ := mul_le_mul_of_nonneg_right hMA (norm_nonneg a)
    rw [one_div, inv_mul_le_iff₀ hMA_pos]; exact h1
  have ha_upper : ‖a‖ ≤ κ ^ (-(1 / 2 : ℝ)) * ‖θ.op X_z - θ.rhs‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_moorePenrose_le hθ) (norm_nonneg _))
  have hb_norm : ‖b‖ = (τ * σ) * Metric.infDist (θ.cost - S_z)
      (Set.range (ContinuousLinearMap.adjoint θ.op)) := by
    dsimp only [b]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_kerOpProj_eq_infDist hθ]
  have ha_le_res : ‖a‖ ≤ ‖residualMap (admmMap K σ τ) θ z‖ := by
    have hsq : ‖a‖ ^ 2 ≤ ‖residualMap (admmMap K σ τ) θ z‖ ^ 2 := by
      rw [hnorm_res]; linarith [sq_nonneg ‖b‖]
    nlinarith [norm_nonneg a, norm_nonneg (residualMap (admmMap K σ τ) θ z)]
  have hb_le_res : ‖b‖ ≤ ‖residualMap (admmMap K σ τ) θ z‖ := by
    have hsq : ‖b‖ ^ 2 ≤ ‖residualMap (admmMap K σ τ) θ z‖ ^ 2 := by
      rw [hnorm_res]; linarith [sq_nonneg ‖a‖]
    nlinarith [norm_nonneg b, norm_nonneg (residualMap (admmMap K σ τ) θ z)]
  refine ⟨?_, ?_⟩
  · rw [admmKKTResidual_def]
    have h1 : min (1 / M_A) (τ * σ) * ‖θ.op X_z - θ.rhs‖ ≤ ‖a‖ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ha_lower
    have h2 : min (1 / M_A) (τ * σ) *
        Metric.infDist (θ.cost - S_z) (Set.range (ContinuousLinearMap.adjoint θ.op)) ≤ ‖b‖ := by
      rw [hb_norm]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) Metric.infDist_nonneg
    linarith
  · rw [hres, norm_neg, admmKKTResidual_def]
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ κ ^ (-(1 / 2 : ℝ)) * ‖θ.op X_z - θ.rhs‖ +
            (τ * σ) * Metric.infDist (θ.cost - S_z)
              (Set.range (ContinuousLinearMap.adjoint θ.op)) :=
          add_le_add ha_upper hb_norm.le
      _ ≤ max (κ ^ (-(1 / 2 : ℝ))) (τ * σ) * ‖θ.op X_z - θ.rhs‖ +
            max (κ ^ (-(1 / 2 : ℝ))) (τ * σ) *
              Metric.infDist (θ.cost - S_z) (Set.range (ContinuousLinearMap.adjoint θ.op)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) Metric.infDist_nonneg)
      _ = max (κ ^ (-(1 / 2 : ℝ))) (τ * σ) *
            (‖θ.op X_z - θ.rhs‖ +
              Metric.infDist (θ.cost - S_z) (Set.range (ContinuousLinearMap.adjoint θ.op))) := by
          ring

/-- Compact-set specialization of the KKT-residual bridge with
$M_U^{\mathcal{A}} = \sup_{\theta \in U} \|\theta.\mathrm{op}\|$ when $Y$ is nontrivial. -/
theorem admmKKTResidual_bridge_of_mem [Nontrivial Y] (K : ProperCone ℝ X)
    {U : Set (ConicLPParam X Y)} (hU : IsCompact U) {κ σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hcoerc : ∀ θ ∈ U, IsRowCoercive κ θ.op) {θ : ConicLPParam X Y} (hθ : θ ∈ U) (z : X) :
    let M_A := sSup ((fun θ' : ConicLPParam X Y ↦ ‖θ'.op‖) '' U)
    (1 / 2 : ℝ) * min (1 / M_A) (τ * σ) * admmKKTResidual K σ θ z ≤
        ‖residualMap (admmMap K σ τ) θ z‖ ∧
      ‖residualMap (admmMap K σ τ) θ z‖ ≤
        max (κ ^ (-(1 / 2 : ℝ))) (τ * σ) * admmKKTResidual K σ θ z := by
  have := FiniteDimensional.completeSpace ℝ X
  obtain ⟨R, hR⟩ := hU.isBounded.subset_closedBall (0 : ConicLPParam X Y)
  have hbdd : BddAbove ((fun θ' : ConicLPParam X Y ↦ ‖θ'.op‖) '' U) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨θ', hθ', rfl⟩
    exact (ConicLPParam.op_norm_le_norm θ').trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hθ')
  have hle : ‖θ.op‖ ≤ sSup ((fun θ' : ConicLPParam X Y ↦ ‖θ'.op‖) '' U) :=
    le_csSup hbdd ⟨θ, hθ, rfl⟩
  have hpos : 0 < sSup ((fun θ' : ConicLPParam X Y ↦ ‖θ'.op‖) '' U) :=
    (hcoerc θ hθ).opNorm_pos.trans_le hle
  exact admmKKTResidual_bridge K (hcoerc θ hθ) hpos hle hσ hτ z

end PartialSuperpositionAndKKTBridge

end Papers.arxiv_2609_09449
