module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2609_35574.MapAndPlanStability
public import Papers.arxiv_2609_35574.QuantitativeUniqueness

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Alternative Bi-Marginal Plan Stability and Strong Convexity of the Kantorovich Functional

Formalizes Appendix A (`appendix.tex:1-114`) of `arXiv:2609.35574v1` under standard Lean axioms:
bi-marginal plan stability without $D_{\mathcal{Y}} > 0$ (Section A.1, `appendix.tex:7-19`),
convexity, $1$-Lipschitz continuity, and Gâteaux differentiability of $\mathcal{K}_\rho$
(Section A.2, `appendix.tex:26-34`), and strong convexity of $\mathcal{K}_\rho$ in $L^q(\rho)$
with respect to $J_\rho$ for general $q \ge 1$, $\theta \in (0, 1]$ (Theorem A.1,
`appendix.tex:41-113`).

## Main declarations
- `altPlanStabilityConst`, `planW_optimalPlan_le_biMarginalStability_alt`: Section A.1.
- `convexOn_kantorovichFunctional`, `lipschitzWith_one_kantorovichFunctional`,
  `ae_gradient_dualConj_mem_of_isCompact`, `hasDerivAt_kantorovichFunctional_of_eqOn`,
  `hasDerivAt_kantorovichFunctional`, `hasDerivAt_kantorovichFunctional_eval`: Section A.2.
- `youngCoeff`, `rpow_sub_one_mul_le`, `three_div_four_le_youngCoeff`, `youngCoeff_pos`,
  `kantorovichStrongConvConst`, `kantorovichStrongConvInvConst`,
  `kantorovichStrongConvConst_mul_rpow_le_jensenDivergence`,
  `lq_norm_gradient_dualConj_sub_rpow_le_jensenDivergence`,
  `lq_norm_gradient_dualConj_sub_rpow_le_inv_mul_jensenDivergence`: Theorem A.1.

## Source correspondence
- `appendix.tex` (`arXiv:2609.35574v1`):
  - `appendix.tex:7-19`: Section A.1 (`planW_optimalPlan_le_biMarginalStability_alt`).
  - `appendix.tex:26-34`: Section A.2 (`convexOn_kantorovichFunctional`,
    `lipschitzWith_one_kantorovichFunctional`, `hasDerivAt_kantorovichFunctional`).
  - `appendix.tex:41-113`: Theorem A.1.

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_35574

/-! ### 1. Shared Helpers -/

private lemma dualConj_empty {d : ℕ} (ψ : C((∅ : Set (Euc d)), ℝ)) : dualConj ψ = 0 := by
  ext x; rw [dualConj_def, Set.range_eq_empty_iff.mpr (Set.isEmpty_coe_sort.mpr rfl),
    Real.sSup_empty]; rfl

private lemma integrable_of_cpt {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {K : Set α} (hK : IsCompact K) {ν : Measure α}
    (hν : IsSupportedProbOn K ν) {f : α → ℝ} (hf : Continuous f) : Integrable f ν := by
  have _ := hν.isProbabilityMeasure
  simpa [IntegrableOn, hν.restrict_eq_self] using hf.continuousOn.integrableOn_compact (μ := ν) hK

private lemma convex_epigraph_coe {d : ℕ} {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : Euc d × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab; rw [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  exact EReal.coe_le_coe_iff.mpr ((hφ.2 trivial trivial ha hb hab).trans (add_le_add
    (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hx₁) ha)
    (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hx₂) hb)))

private lemma integrable_norm_grad_sub_rpow {d : ℕ} {Y : Set (Euc d)} (hY_cpt : IsCompact Y)
    {q : ℝ} (hq : 0 ≤ q) {ρ : Measure (Euc d)} [IsProbabilityMeasure ρ] (φ₀ φ₁ : Euc d → ℝ)
    (hφ₀ : ∀ᵐ x ∂ρ, ∇ φ₀ x ∈ Y) (hφ₁ : ∀ᵐ x ∂ρ, ∇ φ₁ x ∈ Y) :
    Integrable (fun x ↦ ‖∇ φ₀ x - ∇ φ₁ x‖ ^ q) ρ :=
  Integrable.of_bound (((TauCeti.measurable_gradient φ₀).sub
    (TauCeti.measurable_gradient φ₁)).norm.pow_const q).aestronglyMeasurable (diam Y ^ q)
    (by filter_upwards [hφ₀, hφ₁] with x hx₀ hx₁
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
        exact Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm (∇ φ₀ x) (∇ φ₁ x) ▸
          Metric.dist_le_diam_of_mem hY_cpt.isBounded hx₀ hx₁) hq)

/-! ### 2. Section A.1: Alternative Proof of Bi-Marginal Plan Stability -/

/-- Explicit positive constant for the alternative proof of bi-marginal plan stability
(`appendix.tex:7-19`), remaining strictly positive even when $D_{\mathcal{Y}} = 0$. -/
def altPlanStabilityConst (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  mapCoercivityConst d M θ q X Y ^ (1 / q) *
      max (Metric.diam X) (Metric.diam Y) ^ (θ / (q * (1 + θ))) +
    sameSubgradConst d M θ q 1 X Y

/-- Nonnegativity of `altPlanStabilityConst` whenever $M \ge 0$. -/
theorem altPlanStabilityConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ altPlanStabilityConst d M θ q X Y :=
  add_nonneg (mul_nonneg (Real.rpow_nonneg (mapCoercivityConst_nonneg d hM θ q X Y) _)
    (Real.rpow_nonneg (le_max_of_le_left Metric.diam_nonneg) _))
    (sameSubgradConst_nonneg d hM θ q 1 X Y)

/-- Strict positivity of `altPlanStabilityConst` whenever $M > 0$ and $D_{\mathcal{X}} > 0$. -/
theorem altPlanStabilityConst_pos (d : ℕ) {M : ℝ} (hM : 0 < M) (θ q : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : 0 < altPlanStabilityConst d M θ q X Y :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg
    (mapCoercivityConst_nonneg d hM.le θ q X Y) _)
    (Real.rpow_nonneg (le_max_of_le_left Metric.diam_nonneg) _))
    (sameSubgradConst_pos d hM θ q 1 hDX Y)

/-- **Section A.1: Alternative Proof of Bi-Marginal Plan Stability (`appendix.tex:7-19`).**
Combines Theorem 3.3 (`r = 1`), Theorem 4.6, and the plan triangle inequality via
$\hat\gamma = (\mathrm{id}, \nabla\phi_1)_\#\rho_0$, without requiring $0 < D_{\mathcal{Y}}$. -/
theorem planW_optimalPlan_le_biMarginalStability_alt {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁) :
    planW q (optimalPlan ρ₀ μ₀) γ₁ ≤ altPlanStabilityConst d M θ q X Y *
      (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ))) := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hρ₁.isProbabilityMeasure
  have _ := hμ₀.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  have hθ_pos := hρ₀_reg.θ_pos; have h1θ : 0 < 1 + θ := by linarith
  have hexp_nn : 0 ≤ θ / (q * (1 + θ)) := div_nonneg hθ_pos.le (mul_nonneg hq_pos.le h1θ.le)
  have hW1_nn := marginalW_nonneg 1 ρ₀ ρ₁; have hW2_nn := marginalW_nonneg 1 μ₀ μ₁
  obtain ⟨φ₀, ψ₀, hpair₀⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ₀_supp hμ₀
  obtain ⟨φ₁, ψ₁, hpair₁⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ₁ hμ₁
  let γ₀ := optimalPlan ρ₀ μ₀; let γhat := TauCeti.graphPlan (∇ φ₁) ρ₀
  have hγ₀_eq : γ₀ = TauCeti.graphPlan (∇ φ₀) ρ₀ := (optimalPlan_eq_graphPlan_optimalMap hρ₀_reg
    hd1 (hμ₀.hasFiniteMoment hY_cpt.isBounded 2)).trans (TauCeti.graphPlan_congr
      (hpair₀.gradient_φ_ae_eq_optimalMap hX_cpt hY_cpt hρ₀_supp hμ₀ hρ₀_reg hd1).symm)
  have hφ₀_Y : ∀ᵐ x ∂ρ₀, ∇ φ₀ x ∈ Y := hpair₀.φ_eq_dualConj hX_cpt hY_cpt ▸
    ae_gradient_dualConj_mem hY_cpt hμ₀.nonempty hY_conv hρ₀_reg hd1 _
  have hφ₁_Y : ∀ᵐ x ∂ρ₀, ∇ φ₁ x ∈ Y := hpair₁.φ_eq_dualConj hX_cpt hY_cpt ▸
    ae_gradient_dualConj_mem hY_cpt hμ₁.nonempty hY_conv hρ₀_reg hd1 _
  have hγhat_coup : TauCeti.IsCoupling γhat ρ₀ (ρ₀.map (∇ φ₁)) :=
    TauCeti.isCoupling_graphPlan ⟨(TauCeti.measurable_gradient φ₁).aemeasurable, rfl⟩
  have _ : IsProbabilityMeasure γhat := hγhat_coup.isProbabilityMeasure
  have hγhat_supp := hρ₀_supp.prod_of_isCoupling hγhat_coup (isSupportedProbOn_iff.mpr
    ⟨inferInstance, by rw [Measure.map_apply (TauCeti.measurable_gradient φ₁)
      hY_cpt.isClosed.measurableSet.compl]; exact ae_iff.mp hφ₁_Y⟩)
  have hfin {g₁ g₂} (hg₁ : IsSupportedProbOn (X ×ˢ Y) g₁) (hg₂ : IsSupportedProbOn (X ×ˢ Y) g₂) :=
    planWassersteinEDist_ne_top_of_isSupportedProbOn hq hX_cpt.isBounded hY_cpt.isBounded
      hX_cpt.isBounded hY_cpt.isBounded hg₁ hg₂
  have htri := planW_triangle hq
    (hfin (hρ₀_supp.prod_of_isCoupling (isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀).isCoupling hμ₀)
      hγhat_supp) (hfin hγhat_supp (hρ₁.prod_of_isCoupling hγ₁.isCoupling hμ₁))
  have hleft : planW q γ₀ γhat ≤ mapCoercivityConst d M θ q X Y ^ (1 / q) *
      max (diam X) (diam Y) ^ (θ / (q * (1 + θ))) *
      (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ))) := by
    have hgraph := hγ₀_eq ▸ planW_graphPlan_le hq (TauCeti.measurable_gradient φ₀).aemeasurable
      (TauCeti.measurable_gradient φ₁).aemeasurable
      (integrable_norm_grad_sub_rpow hY_cpt hq_pos.le φ₀ φ₁ hφ₀_Y hφ₁_Y)
    have hpow := (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
      (integral_norm_gradient_brenier_sub_le hd hq hX_cpt hY_cpt hρ₀_supp hρ₀_reg hρ₁ hμ₀ hμ₁
        hpair₀ hpair₁) (by positivity : 0 ≤ 1 / q)).trans_eq (by
        rw [Real.mul_rpow (mapCoercivityConst_nonneg d hρ₀_reg.M_pos.le θ q X Y)
          (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
          show θ / (1 + θ) * (1 / q) = θ / (q * (1 + θ)) by field_simp [h1θ.ne', hq_pos.ne']])
    have hlin : diam Y * marginalW 1 ρ₀ ρ₁ + diam X * marginalW 1 μ₀ μ₁ ≤
        max (diam X) (diam Y) * (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) := by
      have := le_max_left (diam X) (diam Y); have := le_max_right (diam X) (diam Y); nlinarith
    have hmono := (Real.rpow_le_rpow (by positivity) hlin hexp_nn).trans_eq
      (Real.mul_rpow (le_max_of_le_left diam_nonneg) (add_nonneg hW1_nn hW2_nn))
    exact (hgraph.trans hpow).trans ((mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg
      (mapCoercivityConst_nonneg d hρ₀_reg.M_pos.le θ q X Y) _)).trans_eq (by ring))
  have hright : planW q γhat γ₁ ≤ sameSubgradConst d M θ q 1 X Y *
      (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ))) := by
    have hsame := planW_graphPlan_gradient_le_sameSubgrad_of_isCoupling hd hq le_rfl hX_cpt hX_conv
      hY_cpt hY_conv hρ₀_supp hρ₀_reg hρ₁ hμ₁ (hpair₁.convexOn_φ hX_cpt hY_cpt)
      (hpair₁.subgradientImage_φ_subset hX_cpt hY_cpt hμ₁.nonempty hY_conv) hγ₁.isCoupling
      (hpair₁.support_subset_subdifferential_of_isQuadraticOptimalPlan hX_cpt hY_cpt
        hρ₁ hμ₁ hγ₁).2.1
    rw [planExp_one] at hsame
    exact hsame.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hW1_nn (le_add_of_nonneg_right hW2_nn) hexp_nn)
      (sameSubgradConst_nonneg d hρ₀_reg.M_pos.le θ q 1 X Y))
  exact htri.trans ((add_le_add hleft hright).trans_eq (by unfold altPlanStabilityConst; ring))

/-! ### 3. Section A.2 Preliminaries: Properties of $\mathcal{K}_\rho$ -/

/-- Global convexity of $\mathcal{K}_\rho : C(Y, \mathbb{R}) \to \mathbb{R}$ (`appendix.tex:30`). -/
theorem convexOn_kantorovichFunctional {d : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsSupportedProbOn X ρ) :
    ConvexOn ℝ Set.univ (kantorovichFunctional (Y := Y) ρ : C(Y, ℝ) → ℝ) := by
  refine ⟨convex_univ, fun ψ₀ _ ψ₁ _ a b ha hb hab ↦ ?_⟩
  have hi (ψ : C(Y, ℝ)) := integrable_of_cpt hX_cpt hρ (continuous_dualConj hY_cpt ψ)
  have hpt : ∀ x, dualConj (a • ψ₀ + b • ψ₁) x ≤ a * dualConj ψ₀ x + b * dualConj ψ₁ x := fun x ↦ by
    rcases Y.eq_empty_or_nonempty with rfl | hY_ne
    · simp [dualConj_empty]
    · obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne (a • ψ₀ + b • ψ₁) x
      have h₀ := le_dualConj_add_apply hY_cpt ψ₀ x y; have h₁ := le_dualConj_add_apply hY_cpt ψ₁ x y
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hy
      rw [hy, show ⟪x, (y : Euc d)⟫ - (a * ψ₀ y + b * ψ₁ y) = a * (⟪x, (y : Euc d)⟫ - ψ₀ y) +
        b * (⟪x, (y : Euc d)⟫ - ψ₁ y) by rw [show b = 1 - a by linarith]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) ha)
        (mul_le_mul_of_nonneg_left (by linarith) hb)
  have hint := integral_mono (hi _) (((hi ψ₀).const_mul a).add ((hi ψ₁).const_mul b)) hpt
  rw [Pi.add_def, integral_add ((hi ψ₀).const_mul a) ((hi ψ₁).const_mul b), integral_const_mul,
    integral_const_mul] at hint
  simpa only [kantorovichFunctional_def, smul_eq_mul] using hint

/-- $1$-Lipschitz continuity of $\mathcal{K}_\rho : C(Y, \mathbb{R}) \to \mathbb{R}$
(`appendix.tex:30`). -/
theorem lipschitzWith_one_kantorovichFunctional {d : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsSupportedProbOn X ρ) :
    let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt
    LipschitzWith 1 (kantorovichFunctional (Y := Y) ρ : C(Y, ℝ) → ℝ) := by
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt; have _ := hρ.isProbabilityMeasure
  refine LipschitzWith.of_dist_le_mul fun ψ₀ ψ₁ ↦ ?_
  have hi (ψ : C(Y, ℝ)) := integrable_of_cpt hX_cpt hρ (continuous_dualConj hY_cpt ψ)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, kantorovichFunctional_def, kantorovichFunctional_def,
    ← integral_sub (hi ψ₀) (hi ψ₁), ← Real.norm_eq_abs]
  have hpt : ∀ x : Euc d, ‖dualConj ψ₀ x - dualConj ψ₁ x‖ ≤ dist ψ₀ ψ₁ := fun x ↦ by
    rcases Y.eq_empty_or_nonempty with rfl | hY_ne
    · simp [dualConj_empty, dist_nonneg]
    · have hstep (φ₀ φ₁ : C(Y, ℝ)) : dualConj φ₀ x - dualConj φ₁ x ≤ dist φ₀ φ₁ := by
        obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne φ₀ x
        have h₁ := le_dualConj_add_apply hY_cpt φ₁ x y
        linarith [(abs_le.mp (Real.dist_eq (φ₀ y) (φ₁ y) ▸
          ContinuousMap.dist_apply_le_dist (f := φ₀) y)).1]
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hstep ψ₁ ψ₀, dist_comm ψ₁ ψ₀], hstep ψ₀ ψ₁⟩
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono ((hi ψ₀).sub (hi ψ₁)).norm (integrable_const _) hpt).trans (by simp))

private lemma dualConj_attained_eq_gradient {d : ℕ} {Y : Set (Euc d)} (hY_cpt : IsCompact Y)
    (ψ : C(Y, ℝ)) {x : Euc d} (hsub : TauCeti.subdifferential (innerₗ (Euc d))
      (fun z ↦ (dualConj ψ z : EReal)) x = {∇ (dualConj ψ) x})
    {y : Y} (hy : dualConj ψ x = ⟪x, (y : Euc d)⟫ - ψ y) : (y : Euc d) = ∇ (dualConj ψ) x := by
  have hy_sub : (y : Euc d) ∈ TauCeti.subdifferential (innerₗ (Euc d))
      (fun z ↦ (dualConj ψ z : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))]; intro x'
    have := le_dualConj_add_apply hY_cpt ψ x' y; simp only [innerₗ_apply_apply]
    rw [inner_sub_left]; linarith
  rwa [hsub, Set.mem_singleton_iff] at hy_sub

/-- Almost-everywhere target membership $\nabla\psi^*(x) \in Y$ under $A(M, \theta)$ ($d \ge 1$)
for any compact nonempty $Y \subseteq \mathbb{R}^d$, without requiring convexity of $Y$. -/
theorem ae_gradient_dualConj_mem_of_isCompact {d : ℕ} (hd : 1 ≤ d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty)
    {M θ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsUpperAhlforsMeasure M θ ρ)
    (ψ : C(Y, ℝ)) : ∀ᵐ x ∂ρ, ∇ (dualConj ψ) x ∈ Y := by
  filter_upwards [(hρ.vanishesOnLipschitzGraphs hd).ae_differentiableAt_of_convexOn_univ
    (convexOn_univ_dualConj hY_cpt hY_ne ψ)] with x ⟨_, hx_sub⟩
  obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne ψ x
  exact dualConj_attained_eq_gradient hY_cpt ψ hx_sub hy ▸ y.2

private lemma dualConj_slope_abs_le {d : ℕ} {Y : Set (Euc d)} (hY_cpt : IsCompact Y)
    (hY_ne : Y.Nonempty) (ψ h : C(Y, ℝ)) (x : Euc d) {t : ℝ} (ht : t ≠ 0) :
    let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt
    |(dualConj (ψ + t • h) x - dualConj ψ x) / t| ≤ ‖h‖ := by
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt
  obtain ⟨y₀, hy₀⟩ := exists_eq_dualConj hY_cpt hY_ne ψ x
  obtain ⟨y₁, hy₁⟩ := exists_eq_dualConj hY_cpt hY_ne (ψ + t • h) x
  have hle₀ := le_dualConj_add_apply hY_cpt (ψ + t • h) x y₀
  have hle₁ := le_dualConj_add_apply hY_cpt ψ x y₁
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hle₀ hy₁
  have hb (y : Y) : |-t * h y| ≤ |t| * ‖h‖ := (abs_mul (-t) (h y)).trans_le (by
    rw [abs_neg]; exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm y) (abs_nonneg t))
  rw [abs_div, div_le_iff₀ (abs_pos.mpr ht), mul_comm]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hb y₀)).1], by linarith [(abs_le.mp (hb y₁)).2]⟩

private lemma tendsto_dualConj_slope {d : ℕ} {Y : Set (Euc d)} (hY_cpt : IsCompact Y)
    (hY_ne : Y.Nonempty) (ψ h : C(Y, ℝ)) {x : Euc d}
    (hx_sub : TauCeti.subdifferential (innerₗ (Euc d))
      (fun z ↦ (dualConj ψ z : EReal)) x = {∇ (dualConj ψ) x})
    {y₀ : Y} (hy₀ : (y₀ : Euc d) = ∇ (dualConj ψ) x) :
    Tendsto (fun t : ℝ ↦ (dualConj (ψ + t • h) x - dualConj ψ x) / t) (𝓝[≠] 0) (𝓝 (-h y₀)) := by
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt
  have hy₀_att : dualConj ψ x = ⟪x, (y₀ : Euc d)⟫ - ψ y₀ := by
    obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne ψ x
    rwa [Subtype.ext ((dualConj_attained_eq_gradient hY_cpt ψ hx_sub hy).trans hy₀.symm)] at hy
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let K : Set Y := {y : Y | ε ≤ |h y - h y₀|}
  let g : Y → ℝ := fun y ↦ dualConj ψ x - (⟪x, (y : Euc d)⟫ - ψ y)
  have hδ : ∃ δ > 0, ∀ {t : ℝ}, dist t 0 < δ → ∀ {y_t : Y},
      dualConj (ψ + t • h) x = ⟪x, (y_t : Euc d)⟫ - (ψ + t • h) y_t → |h y_t - h y₀| < ε := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, zero_lt_one, fun _ y_t _ ↦ by
        by_contra hn; exact Set.eq_empty_iff_forall_notMem.mp hKe y_t (not_lt.mp hn)⟩
    · have hKc : IsCompact K :=
        (isClosed_le continuous_const (h.continuous.sub continuous_const).abs).isCompact
      obtain ⟨ym, hymK, hym⟩ := hKc.exists_isMinOn hKne
        (continuous_const.sub ((continuous_const.inner continuous_subtype_val).sub
          ψ.continuous)).continuousOn
      have hg_pos : 0 < g ym := lt_of_le_of_ne
        (by dsimp [g]; linarith [le_dualConj_add_apply hY_cpt ψ x ym]) fun hg0 ↦ by
          have hy_eq : ym = y₀ := Subtype.ext ((dualConj_attained_eq_gradient hY_cpt ψ
            hx_sub (by dsimp [g] at hg0; linarith)).trans hy₀.symm)
          dsimp [K] at hymK; rw [hy_eq, sub_self, abs_zero] at hymK; exact hε.not_ge hymK
      refine ⟨g ym / (2 * ‖h‖ + 1), div_pos hg_pos (by positivity), fun {t} htd {y_t} hy_t ↦ by
        rw [Real.dist_eq, sub_zero] at htd; by_contra hn
        have hm : g ym ≤ g y_t := hym (not_lt.mp hn)
        have hle₀ := le_dualConj_add_apply hY_cpt (ψ + t • h) x y₀
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hle₀ hy_t
        have hb (y : Y) := abs_le.mp (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm y)
        have hbt : t * (h y₀ - h y_t) ≤ |t| * (2 * ‖h‖) := (le_abs_self _).trans ((abs_mul t _).symm
          ▸ mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hb y₀, hb y_t],
            by linarith [hb y₀, hb y_t]⟩) (abs_nonneg t))
        have hlt_m : |t| * (2 * ‖h‖) < g ym := (mul_le_mul_of_nonneg_left (by linarith)
          (abs_nonneg t)).trans_lt ((mul_lt_mul_of_pos_right htd (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by positivity)))
        dsimp [g] at hm; linarith⟩
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hδ; refine ⟨δ, hδ_pos, fun {t} ht htd ↦ ?_⟩; have ht0 : t ≠ 0 := ht
  obtain ⟨y_t, hy_t⟩ := exists_eq_dualConj hY_cpt hY_ne (ψ + t • h) x
  have hle₀ := le_dualConj_add_apply hY_cpt (ψ + t • h) x y₀
  have hle₁ := le_dualConj_add_apply hY_cpt ψ x y_t
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hle₀ hy_t
  rw [Real.dist_eq, show (dualConj (ψ + t • h) x - dualConj ψ x) / t - (-h y₀) =
      (dualConj (ψ + t • h) x - dualConj ψ x + t * h y₀) / t by field_simp [ht0]; ring,
    abs_div, div_lt_iff₀ (abs_pos.mpr ht0)]
  exact ((abs_of_nonneg (by linarith)).le.trans (by linarith :
      dualConj (ψ + t • h) x - dualConj ψ x + t * h y₀ ≤ t * (h y₀ - h y_t))).trans_lt
    ((le_abs_self _).trans_lt ((abs_mul _ _).trans_lt (by
      rw [abs_sub_comm, mul_comm]
      exact mul_lt_mul_of_pos_right (hδ_prop htd hy_t) (abs_pos.mpr ht0))))

/-- Gâteaux derivative of $\mathcal{K}_\rho$ along any extension $H : \mathbb{R}^d \to
\mathbb{R}$ agreeing with $h \in C(Y, \mathbb{R})$ on $Y$ (`appendix.tex:30-33`). -/
theorem hasDerivAt_kantorovichFunctional_of_eqOn {d : ℕ} (hd : 1 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    (hY_ne : Y.Nonempty) {M θ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (ψ h : C(Y, ℝ)) {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH_eq : ∀ y : Y, H y = h y) :
    HasDerivAt (fun t : ℝ ↦ kantorovichFunctional ρ (ψ + t • h))
      (- ∫ x, H (∇ (dualConj ψ) x) ∂ρ) 0 := by
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt
  have _ := hρ_supp.isProbabilityMeasure; rw [hasDerivAt_iff_tendsto_slope_zero]
  let F : ℝ → Euc d → ℝ := fun t x ↦ (dualConj (ψ + t • h) x - dualConj ψ x) / t
  have hslope_eq : (fun t : ℝ ↦ t⁻¹ • (kantorovichFunctional ρ (ψ + (0 + t) • h) -
      kantorovichFunctional ρ (ψ + (0 : ℝ) • h))) =ᶠ[𝓝[≠] 0] (fun t ↦ ∫ x, F t x ∂ρ) := by
    filter_upwards [self_mem_nhdsWithin] with t _
    have hi (φ : C(Y, ℝ)) := integrable_of_cpt hX_cpt hρ_supp (continuous_dualConj hY_cpt φ)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, kantorovichFunctional_def]
    rw [← integral_sub (hi _) (hi _), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp [F]; ring)
  have hF_lim : ∀ᵐ x ∂ρ, Tendsto (fun t ↦ F t x) (𝓝[≠] 0) (𝓝 (- H (∇ (dualConj ψ) x))) := by
    filter_upwards [(hρ_reg.vanishesOnLipschitzGraphs hd).ae_differentiableAt_of_convexOn_univ
      (convexOn_univ_dualConj hY_cpt hY_ne ψ)] with x ⟨_, hx_sub⟩
    obtain ⟨y₀, hy₀⟩ := exists_eq_dualConj hY_cpt hY_ne ψ x
    have hy₀_eq := dualConj_attained_eq_gradient hY_cpt ψ hx_sub hy₀
    rw [show -H (∇ (dualConj ψ) x) = -h y₀ by rw [← hy₀_eq, hH_eq y₀]]
    exact tendsto_dualConj_slope hY_cpt hY_ne ψ h hx_sub hy₀_eq
  rw [← integral_neg]
  exact (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖h‖)
    (Eventually.of_forall fun t ↦ (((continuous_dualConj hY_cpt (ψ + t • h)).sub
      (continuous_dualConj hY_cpt ψ)).div_const t).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact Eventually.of_forall fun x ↦
          Real.norm_eq_abs (F t x) ▸ dualConj_slope_abs_le hY_cpt hY_ne ψ h x ht)
    (integrable_const _) hF_lim).congr' hslope_eq.symm

private lemma hasDerivAt_kantorovichFunctional_empty {d : ℕ} (ρ : Measure (Euc d))
    (ψ h : C((∅ : Set (Euc d)), ℝ)) :
    HasDerivAt (fun t : ℝ ↦ kantorovichFunctional ρ (ψ + t • h)) 0 0 := by
  simpa [kantorovichFunctional_def, dualConj_empty] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- **Gâteaux Derivative of $\mathcal{K}_\rho$ (`appendix.tex:30-33`).**
$\langle \nabla\mathcal{K}_\rho(\psi), h\rangle = -\int_Y h\, d((\nabla\psi^*)_\#\rho)$. -/
theorem hasDerivAt_kantorovichFunctional {d : ℕ} (hd : 1 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ) (ψ h : C(Y, ℝ)) :
    HasDerivAt (fun t : ℝ ↦ kantorovichFunctional ρ (ψ + t • h))
      (- ∫ y : Y, h y ∂((ρ.map (∇ (dualConj ψ))).comap Subtype.val)) 0 := by
  have _ := hρ_supp.isProbabilityMeasure
  rcases Y.eq_empty_or_nonempty with rfl | hY_ne
  · have : IsEmpty (∅ : Set (Euc d)) := Set.isEmpty_coe_sort.mpr rfl
    simpa [integral_of_isEmpty] using hasDerivAt_kantorovichFunctional_empty ρ ψ h
  · obtain ⟨H, hH_ext⟩ :=
      ContinuousMap.exists_extension hY_cpt.isClosed.isClosedEmbedding_subtypeVal h
    have hH_eq : ∀ y : Y, H y = h y := fun y ↦ congrArg (fun f : C(Y, ℝ) ↦ f y) hH_ext
    have hμ : IsSupportedProbOn Y (ρ.map (∇ (dualConj ψ))) := isSupportedProbOn_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff (measurable_gradient_dualConj ψ).aemeasurable).mpr
          inferInstance, by
        rw [Measure.map_apply (measurable_gradient_dualConj ψ) hY_cpt.isClosed.measurableSet.compl]
        exact ae_iff.mp (ae_gradient_dualConj_mem_of_isCompact hd hY_cpt hY_ne hρ_reg ψ)⟩
    rw [integral_comap_subtype_eq hY_cpt.isClosed.measurableSet hμ h fun y ↦ (hH_eq y).symm,
      integral_map (measurable_gradient_dualConj ψ).aemeasurable H.continuous.aestronglyMeasurable]
    exact hasDerivAt_kantorovichFunctional_of_eqOn hd hX_cpt hY_cpt hY_ne hρ_supp hρ_reg ψ h hH_eq

/-- Equivalent pointwise `if`-evaluation form of `hasDerivAt_kantorovichFunctional`. -/
theorem hasDerivAt_kantorovichFunctional_eval {d : ℕ} (hd : 1 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} [DecidablePred (· ∈ Y)]
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ) (ψ h : C(Y, ℝ)) :
    HasDerivAt (fun t : ℝ ↦ kantorovichFunctional ρ (ψ + t • h))
      (- ∫ x, (if hz : ∇ (dualConj ψ) x ∈ Y then h ⟨∇ (dualConj ψ) x, hz⟩ else 0) ∂ρ) 0 := by
  rcases Y.eq_empty_or_nonempty with rfl | hY_ne
  · simpa using hasDerivAt_kantorovichFunctional_empty ρ ψ h
  · exact hasDerivAt_kantorovichFunctional_of_eqOn hd hX_cpt hY_cpt hY_ne hρ_supp hρ_reg ψ h
      (H := fun z ↦ if hz : z ∈ Y then h ⟨z, hz⟩ else 0) fun y ↦ dite_eq_left y.2

/-! ### 4. Theorem A.1: Strong Convexity of $\mathcal{K}_\rho$ via Jensen Divergence -/

/-- Young coefficient $k_q$ (`appendix.tex:85-88`): $k_1 = 1$,
$k_q = 4^{q - 1} (q - 1)^{q - 1} / q^q$ for $q > 1$. -/
def youngCoeff (q : ℝ) : ℝ :=
  if q = 1 then 1 else (4 : ℝ) ^ (q - 1) * (q - 1) ^ (q - 1) / q ^ q

/-- Evaluation `youngCoeff 1 = 1`. -/
@[simp] theorem youngCoeff_one : youngCoeff 1 = 1 := by simp [youngCoeff]

/-- Formula for `youngCoeff q` when $q > 1$. -/
theorem youngCoeff_of_gt_one {q : ℝ} (hq : 1 < q) :
    youngCoeff q = (4 : ℝ) ^ (q - 1) * (q - 1) ^ (q - 1) / q ^ q := by simp [youngCoeff, hq.ne']

/-- Young's inequality $a^{q - 1} b \le a^q / 4 + k_q b^q$ (`appendix.tex:89`) for $q > 1$. -/
theorem rpow_sub_one_mul_le {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (q - 1) * b ≤ a ^ q / 4 + youngCoeff q * b ^ q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq; have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  let p := Real.conjExponent q
  have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hp_pos := hpq.pos; let c := 4 * (q - 1) / q; have hc_pos : 0 < c := by positivity
  let x := c ^ (-1 / p) * a ^ (q - 1); let y := c ^ (1 / p) * b
  have hxy : x * y = a ^ (q - 1) * b := by
    dsimp [x, y]; rw [mul_mul_mul_comm, ← Real.rpow_add hc_pos, neg_div, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hxp : x ^ p / p = a ^ q / 4 := by
    dsimp [x]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc_pos.le,
      show (-1 / p) * p = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one, ← Real.rpow_mul ha,
      show (q - 1) * p = q by dsimp [p, Real.conjExponent]; field_simp [hq1_pos.ne']]
    dsimp [c, p, Real.conjExponent]; field_simp [hq_pos.ne', hq1_pos.ne']
  have hyq : y ^ q / q = youngCoeff q * b ^ q := by
    have hqq : q ^ (q - 1) * q = q ^ q := by rw [← Real.rpow_add_one hq_pos.ne', sub_add_cancel]
    dsimp [y]; rw [Real.mul_rpow (by positivity) hb, ← Real.rpow_mul hc_pos.le,
      show (1 / p) * q = q - 1 by
        dsimp [p, Real.conjExponent]; field_simp [hq_pos.ne', hq1_pos.ne']]
    dsimp [c]; rw [Real.div_rpow (mul_nonneg (by norm_num) hq1_pos.le) hq_pos.le,
      Real.mul_rpow (by norm_num) hq1_pos.le, youngCoeff_of_gt_one hq, ← hqq]; ring
  exact hxy ▸ (Real.young_inequality_of_nonneg (by positivity) (by positivity) hpq).trans_eq
    (by rw [hxp, hyq])

/-- Lower bound $3 / 4 \le k_q$ (`appendix.tex:87`) for all $q \ge 1$. -/
theorem three_div_four_le_youngCoeff {q : ℝ} (hq : 1 ≤ q) : 3 / 4 ≤ youngCoeff q := by
  rcases hq.eq_or_lt with rfl | hq1
  · rw [youngCoeff_one]; norm_num
  · have h := rpow_sub_one_mul_le hq1 zero_le_one zero_le_one
    simp only [Real.one_rpow, mul_one] at h; linarith

/-- Strict positivity $0 < k_q$ for all $q \ge 1$. -/
theorem youngCoeff_pos {q : ℝ} (hq : 1 ≤ q) : 0 < youngCoeff q := by
  linarith [three_div_four_le_youngCoeff hq]

/-- Exact strong-convexity constant $C$ from Theorem A.1 (`appendix.tex:50`). -/
def kantorovichStrongConvConst (d : ℕ) (M θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  θ * (1 + θ) ^ (-(1 + θ) / θ) * (4 : ℝ) ^ (-(1 + θ) / θ) *
    (youngCoeff q * Metric.diam Y ^ (q + θ * (q - 1)) * quantRegConst d * M *
      Metric.diam X ^ (d - 1)) ^ (-1 / θ)

/-- Nonnegativity of `kantorovichStrongConvConst`. -/
theorem kantorovichStrongConvConst_nonneg (d : ℕ) {M θ q : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ)
    (hq : 1 ≤ q) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ kantorovichStrongConvConst d M θ q X Y := by
  have := (youngCoeff_pos hq).le; have := quantRegConst_nonneg d
  have := Metric.diam_nonneg (s := X); have := Metric.diam_nonneg (s := Y)
  unfold kantorovichStrongConvConst; positivity

/-- Strict positivity of `kantorovichStrongConvConst`. -/
theorem kantorovichStrongConvConst_pos {d : ℕ} (hd : 1 ≤ d) {M θ q : ℝ} (hM : 0 < M)
    (hθ : 0 < θ) (hq : 1 ≤ q) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hDX : 0 < Metric.diam X) (hDY : 0 < Metric.diam Y) :
    0 < kantorovichStrongConvConst d M θ q X Y := by
  have := youngCoeff_pos hq; have := quantRegConst_pos hd
  unfold kantorovichStrongConvConst; positivity

/-- Positive-exponent reciprocal constant $C^{-1}$ (`appendix.tex:46`), avoiding negative-exponent
totalization at $D_{\mathcal{Y}} = 0$. -/
def kantorovichStrongConvInvConst (d : ℕ) (M θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  θ⁻¹ * (1 + θ) ^ ((1 + θ) / θ) * (4 : ℝ) ^ ((1 + θ) / θ) *
    (youngCoeff q * Metric.diam Y ^ (q + θ * (q - 1)) * quantRegConst d * M *
      Metric.diam X ^ (d - 1)) ^ (1 / θ)

/-- Nonnegativity of `kantorovichStrongConvInvConst`. -/
theorem kantorovichStrongConvInvConst_nonneg (d : ℕ) {M θ q : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ)
    (hq : 1 ≤ q) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ kantorovichStrongConvInvConst d M θ q X Y := by
  have := (youngCoeff_pos hq).le; have := quantRegConst_nonneg d
  have := Metric.diam_nonneg (s := X); have := Metric.diam_nonneg (s := Y)
  unfold kantorovichStrongConvInvConst; positivity

/-- Strict positivity of `kantorovichStrongConvInvConst`. -/
theorem kantorovichStrongConvInvConst_pos {d : ℕ} (hd : 1 ≤ d) {M θ q : ℝ} (hM : 0 < M)
    (hθ : 0 < θ) (hq : 1 ≤ q) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hDX : 0 < Metric.diam X) (hDY : 0 < Metric.diam Y) :
    0 < kantorovichStrongConvInvConst d M θ q X Y := by
  have := youngCoeff_pos hq; have := quantRegConst_pos hd
  unfold kantorovichStrongConvInvConst; positivity

/-- Exact identity `kantorovichStrongConvInvConst = (kantorovichStrongConvConst)⁻¹`. -/
theorem kantorovichStrongConvInvConst_eq_inv (d : ℕ) {M θ q : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ)
    (hq : 1 ≤ q) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    kantorovichStrongConvInvConst d M θ q X Y = (kantorovichStrongConvConst d M θ q X Y)⁻¹ := by
  have := (youngCoeff_pos hq).le; have := quantRegConst_nonneg d
  have := Metric.diam_nonneg (s := X); have := Metric.diam_nonneg (s := Y)
  let B : ℝ := youngCoeff q * Metric.diam Y ^ (q + θ * (q - 1)) * quantRegConst d * M *
    Metric.diam X ^ (d - 1)
  have hB : 0 ≤ B := by positivity
  unfold kantorovichStrongConvConst kantorovichStrongConvInvConst
  change _ = (θ * (1 + θ) ^ (-(1 + θ) / θ) * (4 : ℝ) ^ (-(1 + θ) / θ) * B ^ (-1 / θ))⁻¹
  rw [neg_div, neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num),
    Real.rpow_neg hB, mul_inv, mul_inv, mul_inv, inv_inv, inv_inv, inv_inv]

private lemma nonempty_and_diam_pos_of_lq_pos {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q)
    {Y : Set (Euc d)} (hY_cpt : IsCompact Y) {M θ : ℝ} {ρ : Measure (Euc d)}
    (hρ_reg : IsUpperAhlforsMeasure M θ ρ) (ψ₀ ψ₁ : C(Y, ℝ))
    (hA_pos : 0 < (∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q)) :
    Y.Nonempty ∧ 0 < Metric.diam Y := by
  have hY_ne : Y.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
    simp [dualConj_empty ψ₀, dualConj_empty ψ₁, hq.ne'] at hA_pos
  refine ⟨hY_ne, lt_of_le_of_ne Metric.diam_nonneg fun hDY0 ↦ ?_⟩
  have hae0 : ∀ᵐ x ∂ρ, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q = 0 := by
    filter_upwards [ae_gradient_dualConj_mem_of_isCompact hd hY_cpt hY_ne hρ_reg ψ₀,
      ae_gradient_dualConj_mem_of_isCompact hd hY_cpt hY_ne hρ_reg ψ₁] with x hx₀ hx₁
    have hd0 : ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ = 0 := le_antisymm
      ((dist_eq_norm (∇ (dualConj ψ₀) x) (∇ (dualConj ψ₁) x) ▸
        Metric.dist_le_diam_of_mem hY_cpt.isBounded hx₀ hx₁).trans_eq hDY0.symm) (norm_nonneg _)
    rw [hd0, Real.zero_rpow hq.ne']
  rw [integral_congr_ae hae0, integral_zero, Real.zero_rpow (one_div_ne_zero hq.ne')] at hA_pos
  exact lt_irrefl 0 hA_pos

private lemma pointwise_jensen_lower_bound {d : ℕ} {Y : Set (Euc d)} (hY_cpt : IsCompact Y)
    (hY_ne : Y.Nonempty) {q : ℝ} (hq : 1 ≤ q) (ψ₀ ψ₁ : C(Y, ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : Euc d} (hx₀ : ∇ (dualConj ψ₀) x ∈
      TauCeti.subdifferential (innerₗ (Euc d)) (fun z ↦ (dualConj ψ₀ z : EReal)) x)
    (hx₁ : ∇ (dualConj ψ₁) x ∈
      TauCeti.subdifferential (innerₗ (Euc d)) (fun z ↦ (dualConj ψ₁ z : EReal)) x)
    (hY₀ : ∇ (dualConj ψ₀) x ∈ Y) (hY₁ : ∇ (dualConj ψ₁) x ∈ Y) :
    let u := ∇ (dualConj ψ₁) x - ∇ (dualConj ψ₀) x
    let η_lam := Metric.diam Y ^ (q - 1) * lam
    (dualConj ψ₀ x + dualConj ψ₁ x) / 2 - dualConj ((1 / 2 : ℝ) • (ψ₀ + ψ₁)) x ≥
      (lam / 4) * ‖u‖ ^ q - (youngCoeff q * lam / 2) *
        (subgradOsc (dualConj ψ₀) η_lam x ^ q + subgradOsc (dualConj ψ₁) η_lam x ^ q) := by
  intro u η_lam
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have hk_nn := (youngCoeff_pos hq).le
  have hη_nn : 0 ≤ η_lam := mul_nonneg (Real.rpow_nonneg Metric.diam_nonneg _) hlam
  by_cases hu0 : u = 0
  · have hhalf0 : dualConj ((1 / 2 : ℝ) • (ψ₀ + ψ₁)) x ≤ (dualConj ψ₀ x + dualConj ψ₁ x) / 2 := by
      have := dualConj_half_add_le hY_cpt ψ₀ ψ₁ x 0
      simp only [add_zero, sub_zero] at this; linarith
    have := subgradOsc_nonneg (dualConj ψ₀) η_lam x
    have := subgradOsc_nonneg (dualConj ψ₁) η_lam x
    have hnn : 0 ≤ youngCoeff q * lam / 2 * (subgradOsc (dualConj ψ₀) η_lam x ^ q +
        subgradOsc (dualConj ψ₁) η_lam x ^ q) := by positivity
    rw [hu0, norm_zero, Real.zero_rpow hq_pos.ne', mul_zero]; linarith
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0; let h : Euc d := (lam * ‖u‖ ^ (q - 2)) • u
    have hhalf := dualConj_half_add_le hY_cpt ψ₀ ψ₁ x h
    have hconv₀ := convexOn_univ_dualConj hY_cpt hY_ne ψ₀
    have hconv₁ := convexOn_univ_dualConj hY_cpt hY_ne ψ₁
    obtain ⟨y₀, hy₀⟩ := TauCeti.nonempty_subdifferential_of_mem_interior
      (convex_epigraph_coe hconv₀) (fun _ ↦ EReal.coe_ne_bot _) (x := x + h) (by simp)
    obtain ⟨y₁, hy₁⟩ := TauCeti.nonempty_subdifferential_of_mem_interior
      (convex_epigraph_coe hconv₁) (fun _ ↦ EReal.coe_ne_bot _) (x := x - h) (by simp)
    have hsub₀ := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)) (dualConj ψ₀)).mp hy₀ x
    have hsub₁ := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)) (dualConj ψ₁)).mp hy₁ x
    simp only [innerₗ_apply_apply, sub_add_cancel_left, sub_sub_self, inner_neg_left] at hsub₀ hsub₁
    rw [real_inner_comm] at hsub₀ hsub₁
    have hsplit : (1 / 2 : ℝ) * ⟪u, h⟫ + (1 / 2 : ℝ) * ⟪y₁ - ∇ (dualConj ψ₁) x, h⟫ +
        (1 / 2 : ℝ) * ⟪∇ (dualConj ψ₀) x - y₀, h⟫ ≤
        (dualConj ψ₀ x + dualConj ψ₁ x) / 2 - dualConj ((1 / 2 : ℝ) • (ψ₀ + ψ₁)) x := by
      have hin : ⟪u, h⟫ + ⟪y₁ - ∇ (dualConj ψ₁) x, h⟫ + ⟪∇ (dualConj ψ₀) x - y₀, h⟫ =
          ⟪y₁, h⟫ - ⟪y₀, h⟫ := by
        dsimp [u]; rw [inner_sub_left, inner_sub_left, inner_sub_left]; ring
      linarith
    have hinner_u : ⟪u, h⟫ = lam * ‖u‖ ^ q := by
      dsimp [h]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_two ‖u‖,
        mul_assoc, ← Real.rpow_add hu_pos, show q - 2 + 2 = q by ring]
    have hh_norm : ‖h‖ = lam * ‖u‖ ^ (q - 1) := by
      dsimp [h]; rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam
        (Real.rpow_nonneg hu_pos.le _)), mul_assoc, ← Real.rpow_add_one hu_pos.ne',
        show q - 2 + 1 = q - 1 by ring]
    have hh_le_η : ‖h‖ ≤ η_lam := by
      rw [hh_norm, mul_comm lam]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu_pos.le
        (dist_eq_norm (∇ (dualConj ψ₁) x) (∇ (dualConj ψ₀) x) ▸
          Metric.dist_le_diam_of_mem hY_cpt.isBounded hY₁ hY₀) (sub_nonneg.mpr hq)) hlam
    have hosc₀ := norm_sub_le_subgradOsc hconv₀ (mem_closedBall_self hη_nn)
      (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]) hx₀ hy₀
    have hosc₁ := norm_sub_le_subgradOsc hconv₁ (by rwa [mem_closedBall, dist_eq_norm,
      sub_sub_cancel_left, norm_neg]) (mem_closedBall_self hη_nn) hy₁ hx₁
    have hcs (v : Euc d) {r : ℝ} (hr : ‖v‖ ≤ r) : -(r * ‖h‖) ≤ ⟪v, h⟫ := by
      have := (neg_le_abs _).trans (abs_real_inner_le_norm v h)
      have := mul_le_mul_of_nonneg_right hr (norm_nonneg h); linarith
    have hcs₀ := hcs _ hosc₀; have hcs₁ := hcs _ hosc₁; rw [hh_norm] at hcs₀ hcs₁
    have hyoung : ‖u‖ ^ (q - 1) * subgradOsc (dualConj ψ₀) η_lam x +
        ‖u‖ ^ (q - 1) * subgradOsc (dualConj ψ₁) η_lam x ≤ ‖u‖ ^ q / 2 + youngCoeff q *
          (subgradOsc (dualConj ψ₀) η_lam x ^ q + subgradOsc (dualConj ψ₁) η_lam x ^ q) := by
      rcases hq.eq_or_lt with rfl | hq1
      · simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, youngCoeff_one]
        linarith [norm_nonneg u]
      · linarith [rpow_sub_one_mul_le hq1 (norm_nonneg u) (subgradOsc_nonneg (dualConj ψ₀) η_lam x),
          rpow_sub_one_mul_le hq1 (norm_nonneg u) (subgradOsc_nonneg (dualConj ψ₁) η_lam x)]
    have hmul := mul_le_mul_of_nonneg_left hyoung (div_nonneg hlam zero_le_two)
    linarith [show (lam / 4) * ‖u‖ ^ q - (youngCoeff q * lam / 2) *
        (subgradOsc (dualConj ψ₀) η_lam x ^ q + subgradOsc (dualConj ψ₁) η_lam x ^ q) =
      (lam / 2) * (‖u‖ ^ q - (‖u‖ ^ q / 2 + youngCoeff q *
        (subgradOsc (dualConj ψ₀) η_lam x ^ q + subgradOsc (dualConj ψ₁) η_lam x ^ q))) by ring,
      show (lam / 2) * (‖u‖ ^ q - (‖u‖ ^ (q - 1) * subgradOsc (dualConj ψ₀) η_lam x +
        ‖u‖ ^ (q - 1) * subgradOsc (dualConj ψ₁) η_lam x)) = (1 / 2 : ℝ) * (lam * ‖u‖ ^ q) -
      (1 / 2 : ℝ) * (subgradOsc (dualConj ψ₁) η_lam x * (lam * ‖u‖ ^ (q - 1))) -
      (1 / 2 : ℝ) * (subgradOsc (dualConj ψ₀) η_lam x * (lam * ‖u‖ ^ (q - 1))) by ring]

private lemma jensen_lambda_lower_bound {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (Euc d)} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ : Measure (Euc d)} (hρ_supp : IsSupportedProbOn X ρ)
    (hρ_reg : IsUpperAhlforsMeasure M θ ρ) (ψ₀ ψ₁ : C(Y, ℝ))
    (hA_pos : 0 < (∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let A := (∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q)
    let Cbar := youngCoeff q * Metric.diam Y ^ (q + θ * (q - 1)) * quantRegConst d * M *
      Metric.diam X ^ (d - 1)
    (lam / 4) * A ^ q - Cbar * lam ^ (1 + θ) ≤ jensenDivergence ρ ψ₀ ψ₁ := by
  intro A Cbar
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have _ := hρ_supp.isProbabilityMeasure; have hθ_pos := hρ_reg.θ_pos
  have hDX_pos := (hρ_reg.diam_and_setRadius_pos hX_cpt.isBounded hd1 hρ_supp).1
  obtain ⟨hY_ne, hDY_pos⟩ := nonempty_and_diam_pos_of_lq_pos hd1 hq_pos hY_cpt hρ_reg ψ₀ ψ₁ hA_pos
  let η_lam : ℝ := Metric.diam Y ^ (q - 1) * lam; let φ₀ := dualConj ψ₀; let φ₁ := dualConj ψ₁
  have hη_nn : 0 ≤ η_lam := mul_nonneg (Real.rpow_nonneg Metric.diam_nonneg _) hlam
  have hint_c (ψ : C(Y, ℝ)) := integrable_of_cpt hX_cpt hρ_supp (continuous_dualConj hY_cpt ψ)
  have hint_u := integrable_norm_grad_sub_rpow hY_cpt hq_pos.le φ₁ φ₀
    (ae_gradient_dualConj_mem hY_cpt hY_ne hY_conv hρ_reg hd1 ψ₁)
    (ae_gradient_dualConj_mem hY_cpt hY_ne hY_conv hρ_reg hd1 ψ₀)
  have hint_osc (ψ : C(Y, ℝ)) := integrable_subgradOsc_rpow (convexOn_univ_dualConj hY_cpt hY_ne ψ)
    hY_cpt.isBounded (subgradientImage_dualConj_subset hY_cpt hY_ne hY_conv ψ) η_lam hq_pos.le ρ
  have hint_osc_sum : Integrable (fun x ↦ youngCoeff q * lam / 2 *
      (subgradOsc φ₀ η_lam x ^ q + subgradOsc φ₁ η_lam x ^ q)) ρ := by
    simpa only [Pi.add_apply] using ((hint_osc ψ₀).add (hint_osc ψ₁)).const_mul _
  have hmono := integral_mono_ae ((hint_u.const_mul (lam / 4)).sub hint_osc_sum)
    ((((hint_c ψ₀).add (hint_c ψ₁)).div_const 2).sub (hint_c ((1 / 2 : ℝ) • (ψ₀ + ψ₁)))) (by
      filter_upwards [ae_mem_subdifferential_gradient_dualConj hY_cpt hY_ne hρ_reg hd1 ψ₀,
        ae_mem_subdifferential_gradient_dualConj hY_cpt hY_ne hρ_reg hd1 ψ₁,
        ae_gradient_dualConj_mem hY_cpt hY_ne hY_conv hρ_reg hd1 ψ₀,
        ae_gradient_dualConj_mem hY_cpt hY_ne hY_conv hρ_reg hd1 ψ₁] with x hx₀ hx₁ hY₀ hY₁
      exact pointwise_jensen_lower_bound hY_cpt hY_ne hq ψ₀ ψ₁ hlam hx₀ hx₁ hY₀ hY₁)
  dsimp only [Pi.sub_apply, Pi.div_apply, Pi.add_apply] at hmono
  rw [integral_sub (hint_u.const_mul (lam / 4)) hint_osc_sum, integral_const_mul,
    integral_const_mul, integral_add (hint_osc ψ₀) (hint_osc ψ₁),
    ← jensenDivergence_eq_integral hX_cpt hY_cpt hρ_supp ψ₀ ψ₁] at hmono
  have hAq : ∫ x, ‖∇ φ₁ x - ∇ φ₀ x‖ ^ q ∂ρ = A ^ q := by
    rw [show (fun x ↦ ‖∇ φ₁ x - ∇ φ₀ x‖ ^ q) = fun x ↦ ‖∇ φ₀ x - ∇ φ₁ x‖ ^ q from
      funext fun x ↦ by rw [norm_sub_rev]]
    dsimp [A]; rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  let Dbar : ℝ := diam Y ^ (q + θ * (q - 1)) * quantRegConst d * M * diam X ^ (d - 1)
  have hreg_eq : quantRegConst d * M * diam X ^ ((d : ℝ) - 1 + θ) * diam Y ^ q *
      (η_lam / diam X) ^ θ = Dbar * lam ^ θ := by
    rw [Real.div_rpow hη_nn hDX_pos.le, Real.rpow_add hDX_pos,
      show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd1]; simp, Real.rpow_natCast]
    dsimp [Dbar, η_lam]
    rw [Real.mul_rpow (Real.rpow_nonneg hDY_pos.le _) hlam, ← Real.rpow_mul hDY_pos.le,
      mul_comm (q - 1) θ, Real.rpow_add hDY_pos q (θ * (q - 1))]
    field_simp [(Real.rpow_pos_of_pos hDX_pos θ).ne']
  have hreg (ψ : C(Y, ℝ)) : ∫ x, subgradOsc (dualConj ψ) η_lam x ^ q ∂ρ ≤ Dbar * lam ^ θ :=
    (integral_subgradOsc_rpow_le_diam hd (convexOn_univ_dualConj hY_cpt hY_ne ψ) hX_cpt.isBounded
      hY_cpt.isBounded (subgradientImage_dualConj_subset hY_cpt hY_ne hY_conv ψ) hρ_supp hρ_reg
      hq hη_nn).trans_eq hreg_eq
  have hk_nn := (youngCoeff_pos hq).le
  have hlam_pow : lam * lam ^ θ = lam ^ (1 + θ) := by
    rcases hlam.eq_or_lt with rfl | hp
    · simp [Real.zero_rpow hθ_pos.ne', Real.zero_rpow (by positivity : (1 + θ) ≠ 0)]
    · rw [Real.rpow_add hp 1 θ, Real.rpow_one]
  have h2 : ∫ x, subgradOsc φ₀ η_lam x ^ q ∂ρ + ∫ x, subgradOsc φ₁ η_lam x ^ q ∂ρ ≤
      2 * (Dbar * lam ^ θ) := by linarith [hreg ψ₀, hreg ψ₁]
  have hosc_sum : (youngCoeff q * lam / 2) * (∫ x, subgradOsc φ₀ η_lam x ^ q ∂ρ +
      ∫ x, subgradOsc φ₁ η_lam x ^ q ∂ρ) ≤ Cbar * lam ^ (1 + θ) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (by dsimp [Cbar, Dbar]; rw [← hlam_pow]; ring)
  rw [hAq] at hmono; linarith

/-- **Theorem A.1 (`\label{thrm: strong convexity with general exponents}`, `appendix.tex:110`).**
Lower bound $C \|\nabla\psi_0^* - \nabla\psi_1^*\|_{L^q(\rho)}^{q(1+\theta)/\theta} \le
J_\rho(\psi_0, \psi_1)$ with exact paper constant $C = \text{kantorovichStrongConvConst}$. -/
theorem kantorovichStrongConvConst_mul_rpow_le_jensenDivergence {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 ≤ q) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (_hX_conv : Convex ℝ X) (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (ψ₀ ψ₁ : C(Y, ℝ)) :
    kantorovichStrongConvConst d M θ q X Y *
        ((∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q)) ^
          (q * (1 + θ) / θ) ≤
      jensenDivergence ρ ψ₀ ψ₁ := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hM_pos := hρ_reg.M_pos; have hθ_pos := hρ_reg.θ_pos; have h1θ : 0 < 1 + θ := by linarith
  let A : ℝ := (∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · change kantorovichStrongConvConst d M θ q X Y * A ^ (q * (1 + θ) / θ) ≤ _
    rw [← hA0, Real.zero_rpow (by positivity), mul_zero]
    exact jensenDivergence_nonneg hX_cpt hY_cpt hρ_supp ψ₀ ψ₁
  · have hDX_pos := (hρ_reg.diam_and_setRadius_pos hX_cpt.isBounded hd1 hρ_supp).1
    obtain ⟨_, hDY_pos⟩ := nonempty_and_diam_pos_of_lq_pos hd1 hq_pos hY_cpt hρ_reg ψ₀ ψ₁ hA_pos
    let Cbar : ℝ := youngCoeff q * diam Y ^ (q + θ * (q - 1)) * quantRegConst d * M *
      diam X ^ (d - 1)
    have := youngCoeff_pos hq; have := quantRegConst_pos hd1
    have hCbar_pos : 0 < Cbar := by positivity
    let lam : ℝ := (A ^ q / (4 * (1 + θ) * Cbar)) ^ (1 / θ)
    have hlam_pos : 0 < lam := by positivity
    have hlamθ : lam ^ θ = A ^ q / (4 * (1 + θ) * Cbar) := by
      dsimp [lam]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
    have hred : (lam / 4) * A ^ q - Cbar * lam ^ (1 + θ) =
        lam * (θ * A ^ q / (4 * (1 + θ))) := by
      rw [Real.rpow_add hlam_pos, Real.rpow_one, hlamθ]; field_simp [h1θ.ne', hCbar_pos.ne']; ring
    have hrpow_inv {z : ℝ} (hz : 0 < z) : z ^ (-1 / θ) * z⁻¹ = z ^ (-(1 + θ) / θ) := by
      conv_lhs => rhs; rw [← Real.rpow_neg_one z]
      rw [← Real.rpow_add hz]; congr 1; field_simp [hθ_pos.ne']; ring
    have hconst_eq : lam * (θ * A ^ q / (4 * (1 + θ))) =
        kantorovichStrongConvConst d M θ q X Y * A ^ (q * (1 + θ) / θ) := by
      have hlam_split : lam = (4 : ℝ) ^ (-1 / θ) * (1 + θ) ^ (-1 / θ) * Cbar ^ (-1 / θ) *
          (A ^ q) ^ (1 / θ) := by
        dsimp [lam]; rw [Real.div_rpow (Real.rpow_nonneg hA_pos.le _) (by positivity),
          Real.mul_rpow (by positivity) hCbar_pos.le, Real.mul_rpow (by positivity) h1θ.le,
          div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_neg h1θ.le, ← Real.rpow_neg hCbar_pos.le, neg_div]; ring
      have hA_pow : (A ^ q) ^ (1 / θ) * A ^ q = A ^ (q * (1 + θ) / θ) := by
        rw [← Real.rpow_mul hA_pos.le, ← Real.rpow_add hA_pos]; congr 1; field_simp [hθ_pos.ne']
      have hdiv4 : θ * A ^ q / (4 * (1 + θ)) = θ * A ^ q * (4 : ℝ)⁻¹ * (1 + θ)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv]; ring
      unfold kantorovichStrongConvConst; rw [hlam_split, hdiv4]
      change _ = θ * (1 + θ) ^ (-(1 + θ) / θ) * (4 : ℝ) ^ (-(1 + θ) / θ) *
        Cbar ^ (-1 / θ) * A ^ (q * (1 + θ) / θ)
      rw [← hrpow_inv h1θ, ← hrpow_inv (by norm_num : (0 : ℝ) < 4), ← hA_pow]; ring
    exact (jensen_lambda_lower_bound hd hq hX_cpt hY_cpt hY_conv hρ_supp hρ_reg ψ₀ ψ₁ hA_pos
      hlam_pos.le).trans_eq' (hred.trans hconst_eq)

/-- **Theorem A.1 (`\label{thrm: strong convexity with general exponents}`, positive-exponent
reciprocal form).** -/
theorem lq_norm_gradient_dualConj_sub_rpow_le_jensenDivergence {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 ≤ q) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X) (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (ψ₀ ψ₁ : C(Y, ℝ)) :
    ((∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q)) ^
        (q * (1 + θ) / θ) ≤
      kantorovichStrongConvInvConst d M θ q X Y * jensenDivergence ρ ψ₀ ψ₁ := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hθ_pos := hρ_reg.θ_pos
  let A : ℝ := (∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · change A ^ (q * (1 + θ) / θ) ≤ _
    rw [← hA0, Real.zero_rpow (by positivity)]
    exact mul_nonneg (kantorovichStrongConvInvConst_nonneg d hρ_reg.M_pos.le hθ_pos.le hq X Y)
      (jensenDivergence_nonneg hX_cpt hY_cpt hρ_supp ψ₀ ψ₁)
  · obtain ⟨_, hDY⟩ := nonempty_and_diam_pos_of_lq_pos hd1 (zero_lt_one.trans_le hq) hY_cpt
      hρ_reg ψ₀ ψ₁ hA_pos
    have hC_pos := kantorovichStrongConvConst_pos hd1 hρ_reg.M_pos hθ_pos hq
      (hρ_reg.diam_and_setRadius_pos hX_cpt.isBounded hd1 hρ_supp).1 hDY
    rw [kantorovichStrongConvInvConst_eq_inv d hρ_reg.M_pos.le hθ_pos.le hq X Y,
      inv_mul_eq_div, le_div_iff₀' hC_pos]
    exact kantorovichStrongConvConst_mul_rpow_le_jensenDivergence hd hq hX_cpt hX_conv
      hY_cpt hY_conv hρ_supp hρ_reg ψ₀ ψ₁

/-- **Theorem A.1 (`\label{thrm: strong convexity with general exponents}`, `appendix.tex:46`).**
Verbatim inverse-constant inequality
$\|\nabla\psi_0^* - \nabla\psi_1^*\|_{L^q(\rho)}^{q(1+\theta)/\theta} \le
C^{-1} J_\rho(\psi_0, \psi_1)$. -/
theorem lq_norm_gradient_dualConj_sub_rpow_le_inv_mul_jensenDivergence {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 ≤ q) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X) (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (ψ₀ ψ₁ : C(Y, ℝ)) :
    ((∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ) ^ (1 / q)) ^
        (q * (1 + θ) / θ) ≤
      (kantorovichStrongConvConst d M θ q X Y)⁻¹ * jensenDivergence ρ ψ₀ ψ₁ := by
  rw [← kantorovichStrongConvInvConst_eq_inv d hρ_reg.M_pos.le hρ_reg.θ_pos.le hq X Y]
  exact lq_norm_gradient_dualConj_sub_rpow_le_jensenDivergence hd hq hX_cpt hX_conv
    hY_cpt hY_conv hρ_supp hρ_reg ψ₀ ψ₁

end Papers.arxiv_2609_35574
