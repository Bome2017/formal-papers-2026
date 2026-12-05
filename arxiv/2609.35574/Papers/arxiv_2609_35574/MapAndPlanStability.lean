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

public import Papers.arxiv_2609_35574.DualPotentials
public import Papers.arxiv_2609_35574.PlanCoupling
public import Papers.arxiv_2609_35574.QuantitativeRegularity

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Map Coercivity, Bi-Marginal Gradient Stability, and Bi-Marginal Plan Stability

Formalizes Sections 4.3--4.5 (`body.tex:717-847`) and the Introduction map and plan stability
theorems (`body.tex:58-83`) of `arXiv:2609.35574v1` in Lean under standard Lean axioms.

## Main declarations
- `mapCoercivityConst`, `mapCoercivityConst_eq_paper`,
  `integral_norm_gradient_dualConj_sub_optimalMap_le`: Theorem 4.5.
- `integral_norm_gradient_brenier_sub_le`, `lq_norm_optimalMap_sub_gradient_brenier_le`,
  `lq_norm_optimalMap_sub_le`, `introMapStabilityConst`, `lq_norm_optimalMap_sub_le_intro`,
  `l2_norm_optimalMap_sub_le_intro`, `planW_optimalPlan_fixed_source_le`: Theorem 4.6, Remark
  `\label{rmk: statistical estimation of transport maps}`, and Introduction Fixed-Source Stability.
- `planStabilityInnerConst`, `planStabilityConst`, `planW_optimalPlan_le_preCoercivity`,
  `planW_optimalPlan_le_biMarginalStability`, `introPlanStabilityConst`,
  `planW_optimalPlan_le_introPlanStability`, `planW_two_optimalPlan_le_introPlanStability`:
  pre-coercivity bound, Theorem 4.7, and Introduction Bi-Marginal Plan Stability.

## Formalization Notes
- Theorem 4.7 (`body.tex:817-847`) includes $(D_{\mathcal{Y}} D_{\mathcal{X}})^{-\theta /
  (1 + \theta)}$ in $C'$, which vanishes in Lean totalization when $D_{\mathcal{Y}} = 0$ while
  $W_q(\gamma_0, \gamma_1) = W_q(\rho_0, \rho_1)$ can be positive. Guarding
  `planW_optimalPlan_le_biMarginalStability` and `planW_optimalPlan_le_preCoercivity` with
  `0 < Metric.diam Y` preserves the exact paper constant; `planW_optimalPlan_le_introPlanStability`
  and `planW_two_optimalPlan_le_introPlanStability` hold unconditionally for all compact `X, Y`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_35574

/-! ### 1. Private Helpers -/

private lemma subgradientImage_dualConj_subset_convexHull {d : ℕ} {Y : Set (Euc d)}
    (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty) (ψ : C(Y, ℝ)) :
    TauCeti.subgradientImage (innerₗ (Euc d)) (fun x ↦ (dualConj ψ x : EReal)) univ ⊆
      convexHull ℝ Y := by
  classical
  rintro y hy; obtain ⟨x, -, hx⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp hy
  rw [funext (coe_dualConj_eq_fenchelConjugate hY_cpt hY_ne ψ)] at hx
  exact TauCeti.subdifferential_fenchelConjugate_subset_of_eq_top (convex_convexHull ℝ Y)
    hY_cpt.convexHull.isClosed (fun _ h ↦ dite_eq_right (fun hy ↦ h (subset_convexHull ℝ Y hy)))
    x hx

private lemma integrable_of_cpt {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {K : Set α} (hK : IsCompact K) {ν : Measure α}
    (hν : IsSupportedProbOn K ν) {f : α → ℝ} (hf : Continuous f) : Integrable f ν := by
  have := hν.isProbabilityMeasure
  simpa [IntegrableOn, hν.restrict_eq_self] using hf.continuousOn.integrableOn_compact (μ := ν) hK

private lemma closedBall_cover_diam {d : ℕ} (hd : 1 ≤ d) {X : Set (Euc d)}
    (hX : Bornology.IsBounded X) {x₀ : Euc d} (hx₀ : x₀ ∈ X) :
    IsCompact (closedBall x₀ (max 1 (diam X))) ∧ X ⊆ closedBall x₀ (max 1 (diam X)) ∧
      diam (closedBall x₀ (max 1 (diam X))) = 2 * max 1 (diam X) :=
  have _ : Nontrivial (Euc d) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : Euc d ↦ v ⟨0, by omega⟩) h⟩⟩
  ⟨isCompact_closedBall x₀ _, fun _ hx ↦ mem_closedBall.mpr
    ((dist_le_diam_of_mem hX hx hx₀).trans (le_max_right _ _)),
    diam_closedBall_eq x₀ (zero_le_one.trans (le_max_left 1 _))⟩

private lemma ae_mem_of_pushforward {d : ℕ} {Y : Set (Euc d)} (hY : IsCompact Y)
    {ρ μ : Measure (Euc d)} (hμ : IsSupportedProbOn Y μ) {T : Euc d → Euc d} (hTm : Measurable T)
    (hTlaw : HasLaw T μ ρ) : ∀ᵐ x ∂ρ, T x ∈ Y :=
  ae_iff.mpr ((Measure.map_apply hTm hY.isClosed.measurableSet.compl).symm.trans
    ((congrArg (· Yᶜ) hTlaw.map_eq).trans hμ.measure_compl_eq_zero))

private lemma dualConj_of_double_sSup {d : ℕ} {X : Set (Euc d)} {φ ψ : Euc d → ℝ}
    (hψ : ∀ y, ψ y = sSup ((fun x ↦ ⟪x, y⟫ - φ x) '' X)) (φC : C(X, ℝ))
    (hφC : ∀ x : X, φC x = φ x) : ψ = dualConj φC := by
  ext y; rw [hψ y, dualConj_def, image_eq_range]
  exact congrArg sSup (congrArg range (funext fun x ↦ by simp only [hφC x, real_inner_comm]))

private lemma map_addRight_isSupportedProbOn {d : ℕ} {S : Set (Euc d)} (hS : IsCompact S)
    {ν : Measure (Euc d)} (hν : IsSupportedProbOn S ν) (a : Euc d) :
    IsCompact ((· + a) '' S) ∧ IsSupportedProbOn ((· + a) '' S) (ν.map (· + a)) ∧
      diam ((· + a) '' S) = diam S :=
  let hc : Continuous (fun x : Euc d ↦ x + a) := continuous_id.add_const a
  ⟨hS.image hc, hν.map hc.measurable.aemeasurable (mapsTo_image _ S)
    (hS.image hc).isClosed.measurableSet,
    (Isometry.of_dist_eq fun u v ↦ by simp [dist_eq_norm]).diam_image S⟩

/-! ### 2. Theorem 4.5: Map Coercivity with Respect to Dual Suboptimality -/

/-- Explicit constant $C_{4.5} = D_Y^{q - \theta / (1 + \theta)} (1 + c_d M D_X^{d - 1 + \theta})
D_X^{-\theta / (1 + \theta)}$ (`body.tex:732`). -/
def mapCoercivityConst (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam Y ^ (q - θ / (1 + θ)) *
    (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) * Metric.diam X ^ (-θ / (1 + θ))

/-- Definitional unfolding of `mapCoercivityConst`. -/
theorem mapCoercivityConst_def (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    mapCoercivityConst d M θ q X Y = Metric.diam Y ^ (q - θ / (1 + θ)) *
      (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
      Metric.diam X ^ (-θ / (1 + θ)) := by rw [mapCoercivityConst]

/-- Nonnegativity of `mapCoercivityConst` whenever $M \ge 0$. -/
theorem mapCoercivityConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ mapCoercivityConst d M θ q X Y := by
  have := quantRegConst_nonneg d; have := diam_nonneg (s := X); have := diam_nonneg (s := Y)
  rw [mapCoercivityConst]; positivity

/-- Positivity of `mapCoercivityConst` when $M \ge 0$ and both supports have positive diameter. -/
theorem mapCoercivityConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X) (hDY : 0 < Metric.diam Y) :
    0 < mapCoercivityConst d M θ q X Y := by
  have := quantRegConst_nonneg d; rw [mapCoercivityConst]; positivity

/-- Equivalence with $D_Y^q (1 + c_d M D_X^{d - 1 + \theta})(D_Y D_X)^{-\theta / (1 + \theta)}$
(`body.tex:732`) when $0 < D_Y$. -/
theorem mapCoercivityConst_eq_paper (d : ℕ) (M θ q : ℝ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDY : 0 < Metric.diam Y) :
    mapCoercivityConst d M θ q X Y = Metric.diam Y ^ q *
      (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
      (Metric.diam Y * Metric.diam X) ^ (-θ / (1 + θ)) := by
  rw [mapCoercivityConst, sub_eq_add_neg, Real.rpow_add hDY,
    Real.mul_rpow hDY.le diam_nonneg, neg_div]; ring

private lemma integral_snd_sub_rpow_coupledPlan_le {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (Euc d)} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) (hDY : 0 < diam Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)} (hρ₀_supp : IsSupportedProbOn X ρ₀)
    (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {φ : Euc d → ℝ} (hφ_conv : ConvexOn ℝ univ φ)
    (hsub_K : TauCeti.subgradientImage (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) univ ⊆
      convexHull ℝ Y) {γ₀ γ₁ β : Measure (Euc d × Euc d)} (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀)
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) (hγ₀_sub : ∀ᵐ z ∂γ₀,
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) (Mψ : ℝ)
    (hgap : ∀ x ∈ X, ∀ y ∈ Y, efenchelGap φ x y ≤ ENNReal.ofReal (φ x + Mψ - ⟪x, y⟫)) :
    Integrable (fun w ↦ fenchelGap φ w.1.1 w.2.2) (coupledPlan γ₀ γ₁ β) ∧
    ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) ≤ mapCoercivityConst d M θ q X Y *
      (∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β)) ^ (θ / (1 + θ)) := by
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  have hDX := (hρ₀_reg.diam_and_setRadius_pos hX_cpt.isBounded (one_le_two.trans hd) hρ₀_supp).1
  have hθ := hρ₀_reg.θ_pos; have h1θ : 0 < 1 + θ := by linarith
  obtain ⟨Mφ, hMφ⟩ := hX_cpt.bddAbove_image (continuous_of_convexOn_univ hφ_conv).continuousOn
  obtain ⟨hfin_gap, hint_gap⟩ := integrable_fenchelGap_coupledPlan_of_efenchelGap_le hφ_conv
    hρ₀_supp hμ₁ hγ₀ hγ₁ hβ ⟨Mφ + Mψ + setRadius X * setRadius Y, fun x hx y hy ↦
      (hgap x hx y hy).trans (ENNReal.ofReal_le_ofReal (by
        have := (neg_le_abs _).trans ((abs_real_inner_le_norm x y).trans (mul_le_mul
          (norm_le_setRadius hX_cpt.isBounded hx) (norm_le_setRadius hY_cpt.isBounded hy)
          (norm_nonneg y) (setRadius_nonneg X)))
        linarith [hMφ ⟨x, hx, rfl⟩]))⟩
  let DX := diam X; let DY := diam Y; let A := quantRegConst d * M * DX ^ ((d : ℝ) - 1 + θ)
  let Δ := ∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β)
  have hL : ∀ {s : ℝ}, 0 < s → ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) ≤
      DY ^ (q - 1) * (A * DY * (s / DX) ^ θ + Δ / s) := fun {s} hs ↦ by
    have hc := integral_coupledPlan_le_of_fenchelGap hq hY_cpt.convexHull.isBounded hφ_conv hsub_K
      (hμ₁.mono (subset_convexHull ℝ Y)) hγ₀ hγ₁ hγ₀_sub (TauCeti.isCoupling_graphPlan_id ρ₀)
      hβ hs 0 hfin_gap hint_gap
    have hosc := integral_subgradOsc_rpow_le_diam hd hφ_conv hX_cpt.isBounded
      hY_cpt.convexHull.isBounded hsub_K hρ₀_supp hρ₀_reg le_rfl hs.le
    rw [measureReal_gt_graphPlan_id_eq_zero le_rfl ρ₀, mul_zero, add_zero, add_zero,
      convexHull_diam] at hc
    simp only [Real.rpow_one, convexHull_diam] at hosc
    exact (hc.trans (add_le_add (mul_le_mul_of_nonneg_left hosc
      (Real.rpow_nonneg diam_nonneg _)) le_rfl)).trans_eq (by dsimp [A, Δ, DX, DY]; ring)
  refine ⟨hint_gap, ?_⟩
  rcases (integral_nonneg fun _ ↦ fenchelGap_nonneg _ _ _ : 0 ≤ Δ).eq_or_lt with hΔ0 | hΔ_pos
  · rw [← hΔ0, Real.zero_rpow (div_pos hθ h1θ).ne', mul_zero]
    have hdiv : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / DX) atTop (𝓝 0) := by
      simpa [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const DX
    refine ge_of_tendsto (by simpa [Real.zero_rpow hθ.ne'] using (((Real.continuousAt_rpow_const
        0 θ (Or.inr hθ.le)).tendsto.comp hdiv).const_mul (A * DY)).const_mul (DY ^ (q - 1)))
      (Eventually.of_forall fun n ↦ ?_)
    have hn := hL (by positivity : 0 < 1 / ((n : ℝ) + 1))
    rw [show Δ = 0 from hΔ0.symm, zero_div, add_zero] at hn; simpa using hn
  · let p := θ / (1 + θ); let x := Δ / (DY * DX); let u := x ^ (1 / (1 + θ))
    have hx_pos : 0 < x := by dsimp [x, DY, DX]; positivity
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
    have hbd := hL (mul_pos hDX hu_pos)
    rw [mul_div_cancel_left₀ _ hDX.ne', ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div,
      show Δ / (DX * u) = DY * x ^ p by
        rw [show Δ = DY * DX * x by dsimp [x, DY, DX]; field_simp [hDY.ne', hDX.ne'],
          show (DY * DX * x) / (DX * u) = DY * (x / u) by
            dsimp [DX]; field_simp [hDX.ne', hu_pos.ne']]
        congr 1; conv_lhs => rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx_pos]; congr 1; dsimp [p]; field_simp [h1θ.ne']; ring] at hbd
    refine hbd.trans_eq ?_
    rw [show DY ^ (q - 1) * (A * DY * x ^ p + DY * x ^ p) =
        (DY ^ (q - 1) * DY) * (1 + A) * x ^ p by ring, ← Real.rpow_add_one hDY.ne',
      sub_add_cancel, mapCoercivityConst_eq_paper _ _ _ _ hDY]
    dsimp [x]; rw [Real.div_rpow hΔ_pos.le (mul_nonneg hDY.le hDX.le), div_eq_mul_inv,
      ← Real.rpow_neg (mul_nonneg hDY.le hDX.le)]; dsimp [A, p, DY, DX]; rw [neg_div]; ring

/-- **Theorem 4.5 (`\label{thrm: map coercivity wrt dual suboptimality}`, `body.tex:726-766`).** -/
theorem integral_norm_gradient_dualConj_sub_optimalMap_le {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 ≤ q) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (hμ : IsSupportedProbOn Y μ) (ψ : C(Y, ℝ)) :
    ∫ x, ‖∇ (dualConj ψ) x - optimalMap ρ μ x‖ ^ q ∂ρ ≤ mapCoercivityConst d M θ q X Y *
      (semidualFunctional ρ μ ψ - semidualMin Y ρ μ) ^ (θ / (1 + θ)) := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have _ := hρ_supp.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  obtain ⟨hT_m, hT_law, -, -⟩ := optimalMap_spec hρ_reg hd1 (hμ.hasFiniteMoment hY_cpt.isBounded 2)
  have hsub_K := subgradientImage_dualConj_subset_convexHull hY_cpt hμ.nonempty ψ
  obtain ⟨-, hΔ_le⟩ :=
    integral_fenchelGap_optimalMap_le_semidual_sub hX_cpt hY_cpt hρ_supp hμ hρ_reg hd1 ψ
  rcases diam_nonneg (s := Y).eq_or_lt with hDY0 | hDY_pos
  · have hae : ∀ᵐ x ∂ρ, ‖∇ (dualConj ψ) x - optimalMap ρ μ x‖ ^ q = 0 := by
      filter_upwards [ae_mem_subdifferential_gradient_dualConj hY_cpt hμ.nonempty hρ_reg hd1 ψ,
        ae_mem_of_pushforward hY_cpt hμ hT_m hT_law] with x hx₁ hx₂
      have hdist := (dist_le_diam_of_mem hY_cpt.convexHull.isBounded
        (hsub_K ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨x, trivial, hx₁⟩))
        (subset_convexHull ℝ Y hx₂)).trans_eq ((convexHull_diam Y).trans hDY0.symm)
      rw [le_antisymm (dist_eq_norm (∇ (dualConj ψ) x) (optimalMap ρ μ x) ▸ hdist) (norm_nonneg _),
        Real.zero_rpow hq_pos.ne']
    rw [integral_congr_ae hae, integral_zero]
    exact mul_nonneg (mapCoercivityConst_nonneg d hρ_reg.M_pos.le θ q X Y)
      (Real.rpow_nonneg ((integral_nonneg fun _ ↦ fenchelGap_nonneg _ _ _).trans hΔ_le) _)
  · have _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt
    obtain ⟨Mψ, hMψ⟩ := isCompact_univ.bddAbove_image ψ.continuous.continuousOn
    obtain ⟨-, hbd⟩ := integral_snd_sub_rpow_coupledPlan_le hd hq hX_cpt hY_cpt hDY_pos hρ_supp
      hρ_reg hμ (convexOn_univ_dualConj hY_cpt hμ.nonempty ψ) hsub_K
      (TauCeti.isCoupling_graphPlan_map (aemeasurable_gradient_dualConj ψ ρ))
      (TauCeti.isCoupling_graphPlan hT_law)
      ((support_subset_subdifferential_iff_ae (convexOn_univ_dualConj hY_cpt hμ.nonempty ψ)).mp
        (support_graphPlan_gradient_dualConj_subset_subdifferential
          hY_cpt hμ.nonempty hρ_reg hd1 ψ))
      (TauCeti.isCoupling_graphPlan_id ρ) Mψ fun x _ y hy ↦
        (efenchelGap_dualConj_le hY_cpt ψ x ⟨y, hy⟩).trans
          (ENNReal.ofReal_le_ofReal (by linarith [hMψ ⟨⟨y, hy⟩, trivial, rfl⟩]))
    rw [integral_norm_snd_sub_coupledPlan_graphPlan_diag hq_pos.le
        (aemeasurable_gradient_dualConj ψ ρ) hT_m.aemeasurable,
      integral_fenchelGap_coupledPlan_graphPlan_diag (continuous_dualConj hY_cpt ψ)
        (aemeasurable_gradient_dualConj ψ ρ) hT_m.aemeasurable] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ fenchelGap_nonneg _ _ _) hΔ_le
      (div_nonneg hρ_reg.θ_pos.le (by linarith [hρ_reg.θ_pos])))
      (mapCoercivityConst_nonneg d hρ_reg.M_pos.le θ q X Y))

/-! ### 3. Theorem 4.6: Bi-Marginal Brenier Gradient Stability & Fixed-Source Stability -/

private lemma semidualMin_sub_le_marginalW {d : ℕ} {X Y : Set (Euc d)}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {φ₀ ψ₀ φ₁ ψ₁ : Euc d → ℝ} (hpair₀ : IsRestrictedBrenierPair X Y ρ₀ μ₀ φ₀ ψ₀)
    (hpair₁ : IsRestrictedBrenierPair X Y ρ₁ μ₁ φ₁ ψ₁) :
    semidualFunctional ρ₀ μ₀ (hpair₁.ψContinuousMap hX_cpt hY_cpt) - semidualMin Y ρ₀ μ₀ ≤
      diam Y * marginalW 1 ρ₀ ρ₁ + diam X * marginalW 1 μ₀ μ₁ := by
  have _ := hρ₀.isProbabilityMeasure; have _ := hρ₁.isProbabilityMeasure
  have _ := hμ₀.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  let ψ₀C := hpair₀.ψContinuousMap hX_cpt hY_cpt; let ψ₁C := hpair₁.ψContinuousMap hX_cpt hY_cpt
  have hγ₀ := isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀
  have hγ₁ := isQuadraticOptimalPlan_optimalPlan ρ₁ μ₁
  have hφ₀_c := (hpair₀.lipschitzWith_φ hX_cpt hY_cpt).continuous
  have hφ₁_c := (hpair₁.lipschitzWith_φ hX_cpt hY_cpt).continuous
  have hψ₀_c := (hpair₀.lipschitzWith_ψ hX_cpt hY_cpt).continuous
  have hψ₁_c := (hpair₁.lipschitzWith_ψ hX_cpt hY_cpt).continuous
  have hgap : (semidualFunctional ρ₀ μ₀ ψ₁C - semidualMin Y ρ₀ μ₀) +
      (semidualFunctional ρ₁ μ₁ ψ₀C - semidualMin Y ρ₁ μ₁) =
      (∫ x, (φ₁ x - φ₀ x) ∂ρ₀ - ∫ x, (φ₁ x - φ₀ x) ∂ρ₁) +
        (∫ y, (ψ₁ y - ψ₀ y) ∂μ₀ - ∫ y, (ψ₁ y - ψ₀ y) ∂μ₁) := by
    rw [semidualFunctional_def, semidualFunctional_def, ← hpair₁.φ_eq_dualConj hX_cpt hY_cpt,
      ← hpair₀.φ_eq_dualConj hX_cpt hY_cpt,
      integral_comap_subtype_eq hY_cpt.isClosed.measurableSet hμ₀ ψ₁C
        (hpair₁.ψContinuousMap_apply hX_cpt hY_cpt),
      integral_comap_subtype_eq hY_cpt.isClosed.measurableSet hμ₁ ψ₀C
        (hpair₀.ψContinuousMap_apply hX_cpt hY_cpt),
      (semidualMin_eq_integral_inner hX_cpt hY_cpt hρ₀ hμ₀ hγ₀).1, ← hpair₀.dual_eq _ hγ₀,
      (semidualMin_eq_integral_inner hX_cpt hY_cpt hρ₁ hμ₁ hγ₁).1, ← hpair₁.dual_eq _ hγ₁,
      integral_sub (integrable_of_cpt hX_cpt hρ₀ hφ₁_c) (integrable_of_cpt hX_cpt hρ₀ hφ₀_c),
      integral_sub (integrable_of_cpt hX_cpt hρ₁ hφ₁_c) (integrable_of_cpt hX_cpt hρ₁ hφ₀_c),
      integral_sub (integrable_of_cpt hY_cpt hμ₀ hψ₁_c) (integrable_of_cpt hY_cpt hμ₀ hψ₀_c),
      integral_sub (integrable_of_cpt hY_cpt hμ₁ hψ₁_c) (integrable_of_cpt hY_cpt hμ₁ hψ₀_c)]
    ring
  have hkr_φ := abs_integral_sub_integral_le_mul_marginalW_one (f := fun x ↦ φ₁ x - φ₀ x)
    (by rw [hpair₁.φ_eq_dualConj hX_cpt hY_cpt, hpair₀.φ_eq_dualConj hX_cpt hY_cpt]
        exact lipschitzWith_dualConj_sub hY_cpt ψ₁C ψ₀C)
    (hρ₀.hasFiniteMoment hX_cpt.isBounded 1) (hρ₁.hasFiniteMoment hX_cpt.isBounded 1)
  have hkr_ψ := abs_integral_sub_integral_le_mul_marginalW_one (f := fun y ↦ ψ₁ y - ψ₀ y)
    (by rw [dualConj_of_double_sSup hpair₁.ψ_eq ⟨_, hφ₁_c.comp continuous_subtype_val⟩ fun _ ↦ rfl,
          dualConj_of_double_sSup hpair₀.ψ_eq ⟨_, hφ₀_c.comp continuous_subtype_val⟩ fun _ ↦ rfl]
        exact lipschitzWith_dualConj_sub hX_cpt _ _)
    (hμ₀.hasFiniteMoment hY_cpt.isBounded 1) (hμ₁.hasFiniteMoment hY_cpt.isBounded 1)
  rw [Real.coe_toNNReal _ diam_nonneg] at hkr_φ hkr_ψ
  have hsub₁ := sub_nonneg.mpr
    ((semidualMin_eq_integral_inner hX_cpt hY_cpt hρ₁ hμ₁ hγ₁).2.2 ⟨ψ₀C, rfl⟩)
  linarith [hgap, hsub₁, (le_abs_self _).trans hkr_φ, (le_abs_self _).trans hkr_ψ]

/-- **Theorem 4.6 (`\label{thrm: bi marginal map stability}`, `body.tex:777-800`).** -/
theorem integral_norm_gradient_brenier_sub_le {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {φ₀ ψ₀ φ₁ ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpair₀ : IsRestrictedBrenierPair X Y ρ₀ μ₀ φ₀ ψ₀)
    (hpair₁ : IsRestrictedBrenierPair X Y ρ₁ μ₁ φ₁ ψ₁) :
    ∫ x, ‖∇ φ₀ x - ∇ φ₁ x‖ ^ q ∂ρ₀ ≤ mapCoercivityConst d M θ q X Y *
      (Metric.diam Y * marginalW 1 ρ₀ ρ₁ + Metric.diam X * marginalW 1 μ₀ μ₁) ^ (θ / (1 + θ)) := by
  let ψ₁C := hpair₁.ψContinuousMap hX_cpt hY_cpt
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hμ₀.isProbabilityMeasure
  have hae : (fun x ↦ ‖∇ φ₀ x - ∇ φ₁ x‖ ^ q) =ᵐ[ρ₀]
      fun x ↦ ‖∇ (dualConj ψ₁C) x - optimalMap ρ₀ μ₀ x‖ ^ q :=
    (hpair₀.gradient_φ_ae_eq_optimalMap hX_cpt hY_cpt hρ₀_supp hμ₀
      hρ₀_reg (one_le_two.trans hd)).mono fun x hx ↦ by
        dsimp only; rw [hx, hpair₁.φ_eq_dualConj hX_cpt hY_cpt, norm_sub_rev]
  rw [integral_congr_ae hae]
  exact (integral_norm_gradient_dualConj_sub_optimalMap_le hd hq hX_cpt hY_cpt
    hρ₀_supp hρ₀_reg hμ₀ ψ₁C).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (sub_nonneg.mpr ((semidualMin_eq_integral_inner hX_cpt hY_cpt hρ₀_supp hμ₀
      (isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀)).2.2 ⟨ψ₁C, rfl⟩))
    (semidualMin_sub_le_marginalW hX_cpt hY_cpt hρ₀_supp hρ₁ hμ₀ hμ₁ hpair₀ hpair₁)
    (div_nonneg hρ₀_reg.θ_pos.le (by linarith [hρ₀_reg.θ_pos])))
    (mapCoercivityConst_nonneg d hρ₀_reg.M_pos.le θ q X Y))

/-- **Remark (`\label{rmk: statistical estimation of transport maps}`, `body.tex:803-806`).** -/
theorem lq_norm_optimalMap_sub_gradient_brenier_le {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 ≤ q) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {φ₁ ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpair₁ : IsRestrictedBrenierPair X Y ρ₁ μ₁ φ₁ ψ₁) :
    (∫ x, ‖optimalMap ρ₀ μ₀ x - ∇ φ₁ x‖ ^ q ∂ρ₀) ^ (1 / q) ≤
      mapCoercivityConst d M θ q X Y ^ (1 / q) *
        (Metric.diam Y * marginalW 1 ρ₀ ρ₁ + Metric.diam X * marginalW 1 μ₀ μ₁) ^
          planExp q 1 θ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨φ₀, ψ₀, hpair₀⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ₀_supp hμ₀
  have hae : (fun x ↦ ‖optimalMap ρ₀ μ₀ x - ∇ φ₁ x‖ ^ q) =ᵐ[ρ₀]
      fun x ↦ ‖∇ φ₀ x - ∇ φ₁ x‖ ^ q :=
    (hpair₀.gradient_φ_ae_eq_optimalMap hX_cpt hY_cpt hρ₀_supp hμ₀
      hρ₀_reg (one_le_two.trans hd)).mono fun x hx ↦ by dsimp only; rw [hx]
  have hbd := (integral_congr_ae hae).trans_le (integral_norm_gradient_brenier_sub_le hd hq hX_cpt
    hY_cpt hρ₀_supp hρ₀_reg hρ₁ hμ₀ hμ₁ hpair₀ hpair₁)
  have h_nn : 0 ≤ diam Y * marginalW 1 ρ₀ ρ₁ + diam X * marginalW 1 μ₀ μ₁ := by
    have := marginalW_nonneg 1 ρ₀ ρ₁; have := marginalW_nonneg 1 μ₀ μ₁; positivity
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    hbd (div_nonneg zero_le_one hq_pos.le)).trans_eq ?_
  rw [Real.mul_rpow (mapCoercivityConst_nonneg d hρ₀_reg.M_pos.le θ q X Y)
      (Real.rpow_nonneg h_nn _), ← Real.rpow_mul h_nn, planExp_one]
  congr 2; field_simp [hq_pos.ne', (show 1 + θ ≠ 0 by linarith [hρ₀_reg.θ_pos])]

/-- Fixed-source $L^q(\rho)$ stability of optimal transport maps (`body.tex:809`) with exact
Theorem 4.5/4.6 constant. -/
theorem lq_norm_optimalMap_sub_le {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁) :
    (∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ μ₁ x‖ ^ q ∂ρ) ^ (1 / q) ≤
      Metric.diam Y ^ (1 - planExp q 1 θ) *
        (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) ^ (1 / q) *
        marginalW 1 μ₀ μ₁ ^ planExp q 1 θ := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hθ_pos := hρ_reg.θ_pos
  have hDX_pos := (hρ_reg.diam_and_setRadius_pos hX_cpt.isBounded hd1 hρ_supp).1
  obtain ⟨φ₁, ψ₁, hpair₁⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ_supp hμ₁
  have hae : (fun x ↦ ‖optimalMap ρ μ₀ x - optimalMap ρ μ₁ x‖ ^ q) =ᵐ[ρ]
      fun x ↦ ‖optimalMap ρ μ₀ x - ∇ φ₁ x‖ ^ q :=
    (hpair₁.gradient_φ_ae_eq_optimalMap hX_cpt hY_cpt hρ_supp hμ₁
      hρ_reg hd1).mono fun x hx ↦ by dsimp only; rw [hx]
  have hbd := (congrArg (· ^ (1 / q)) (integral_congr_ae hae)).trans_le
    (lq_norm_optimalMap_sub_gradient_brenier_le hd hq hX_cpt hY_cpt hρ_supp hρ_reg
      hρ_supp hμ₀ hμ₁ hpair₁)
  rw [marginalW_self, mul_zero, zero_add] at hbd
  rcases diam_nonneg (s := Y).eq_or_lt with hDY0 | hDY_pos
  · have hqθ : 0 < q - θ / (1 + θ) := by
      linarith [(div_lt_one (by linarith : 0 < 1 + θ)).mpr (by linarith : θ < 1 + θ)]
    have hnu : 0 < 1 - planExp q 1 θ := by
      rw [planExp_one]; exact sub_pos.mpr ((div_lt_one (mul_pos hq_pos (by linarith))).mpr
        (by nlinarith [hρ_reg.θ_le_one]))
    simpa only [mapCoercivityConst, ← hDY0, Real.zero_rpow hqθ.ne', zero_mul,
      Real.zero_rpow (one_div_ne_zero hq_pos.ne'), Real.zero_rpow hnu.ne'] using hbd
  · refine hbd.trans_eq ?_
    have h1 : 0 ≤ 1 + quantRegConst d * M * diam X ^ ((d : ℝ) - 1 + θ) := by
      have := quantRegConst_nonneg d; have := hρ_reg.M_pos; positivity
    have hexp1 : (q - θ / (1 + θ)) * (1 / q) = 1 - planExp q 1 θ := by
      rw [planExp_one]; field_simp [hq_pos.ne', (show 1 + θ ≠ 0 by linarith)]
    have hpowX : diam X ^ (-θ / (1 + θ) * (1 / q)) * diam X ^ planExp q 1 θ = 1 := by
      rw [← Real.rpow_add hDX_pos,
        show -θ / (1 + θ) * (1 / q) + planExp q 1 θ = 0 by
          rw [planExp_one]; field_simp [hq_pos.ne', (show 1 + θ ≠ 0 by linarith)]; ring,
        Real.rpow_zero]
    rw [mapCoercivityConst_def, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg diam_nonneg _) h1)
        (Real.rpow_nonneg diam_nonneg _), Real.mul_rpow (Real.rpow_nonneg diam_nonneg _) h1,
      ← Real.rpow_mul hDY_pos.le, ← Real.rpow_mul hDX_pos.le,
      Real.mul_rpow hDX_pos.le (marginalW_nonneg _ _ _), hexp1]
    calc diam Y ^ (1 - planExp q 1 θ) * (1 + quantRegConst d * M * diam X ^ ((d : ℝ) - 1 + θ)) ^
            (1 / q) * diam X ^ (-θ / (1 + θ) * (1 / q)) * (diam X ^ planExp q 1 θ *
            marginalW 1 μ₀ μ₁ ^ planExp q 1 θ)
        = diam Y ^ (1 - planExp q 1 θ) * (1 + quantRegConst d * M * diam X ^ ((d : ℝ) - 1 + θ)) ^
            (1 / q) * marginalW 1 μ₀ μ₁ ^ planExp q 1 θ *
            (diam X ^ (-θ / (1 + θ) * (1 / q)) * diam X ^ planExp q 1 θ) := by ring
      _ = _ := by rw [hpowX, mul_one]

/-- Explicit positive constant $C(X, Y, M) > 0$ depending only on $d, M, X, Y$ for Introduction
Fixed-Source Map Stability (`body.tex:70-76`, Remark 3.2). -/
def introMapStabilityConst (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  max 1 (Metric.diam Y) * (1 + quantRegConst d * M * (2 * max 1 (Metric.diam X)) ^ d)

/-- Definitional unfolding of `introMapStabilityConst`. -/
theorem introMapStabilityConst_def (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    introMapStabilityConst d M X Y =
      max 1 (Metric.diam Y) * (1 + quantRegConst d * M * (2 * max 1 (Metric.diam X)) ^ d) := by
  rw [introMapStabilityConst]

/-- Strict positivity of `introMapStabilityConst d M X Y` whenever $M \ge 0$. -/
theorem introMapStabilityConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 < introMapStabilityConst d M X Y := by
  have := quantRegConst_nonneg d; have := le_max_left (1 : ℝ) (diam Y)
  have := le_max_left (1 : ℝ) (diam X); rw [introMapStabilityConst]; positivity

private lemma one_add_reg_le {d : ℕ} {M θ R : ℝ} (hM : 0 ≤ M) (hθ : θ ≤ 1) (hR : 1 ≤ R) :
    1 + quantRegConst d * M * R ^ ((d : ℝ) - 1 + θ) ≤ 1 + quantRegConst d * M * R ^ d := by
  have := quantRegConst_nonneg d
  have hd : R ^ ((d : ℝ) - 1 + θ) ≤ R ^ d := by
    rw [← Real.rpow_natCast R d]; exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  gcongr

/-- Unconditional fixed-source $L^q(\rho)$ stability of optimal maps (`body.tex:70-76`,
Remark 3.2) with explicit positive constant `introMapStabilityConst d M X Y > 0`. -/
theorem lq_norm_optimalMap_sub_le_intro {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁) :
    (∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ μ₁ x‖ ^ q ∂ρ) ^ (1 / q) ≤
      introMapStabilityConst d M X Y * marginalW 1 μ₀ μ₁ ^ planExp q 1 θ := by
  obtain ⟨x₀, hx₀⟩ := hρ_supp.nonempty; let RX := max 1 (diam X)
  obtain ⟨hX'_cpt, hX_sub, hDX'⟩ := closedBall_cover_diam (one_le_two.trans hd) hX_cpt.isBounded hx₀
  have hc := quantRegConst_nonneg d; have hM := hρ_reg.M_pos.le
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hDY_rpow : diam Y ^ (1 - planExp q 1 θ) ≤ max 1 (diam Y) := by
    have he0 := (planExp_pos hq_pos le_rfl hρ_reg.θ_pos).le
    have he1 := planExp_le_one hq le_rfl hρ_reg.θ_pos hρ_reg.θ_le_one
    rcases le_or_gt (diam Y) 1 with hle | hgt
    · exact ((Real.rpow_le_rpow diam_nonneg hle (by linarith)).trans_eq
        (Real.one_rpow _)).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)).trans_eq
        (Real.rpow_one _)).trans (le_max_right _ _)
  have h1_le : 1 ≤ 1 + quantRegConst d * M * diam (closedBall x₀ RX) ^ ((d : ℝ) - 1 + θ) :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc hM) (Real.rpow_nonneg diam_nonneg _))
  have hrpow_q : (1 + quantRegConst d * M * diam (closedBall x₀ RX) ^ ((d : ℝ) - 1 + θ)) ^
      (1 / q) ≤ 1 + quantRegConst d * M * (2 * RX) ^ d := by
    have hreg : 1 + quantRegConst d * M * diam (closedBall x₀ RX) ^ ((d : ℝ) - 1 + θ) ≤
        1 + quantRegConst d * M * (2 * RX) ^ d := by
      simpa only [show diam (closedBall x₀ RX) = 2 * RX from hDX'] using one_add_reg_le (d := d)
        hM hρ_reg.θ_le_one (show (1 : ℝ) ≤ 2 * RX by linarith [le_max_left (1 : ℝ) (diam X)])
    exact ((Real.rpow_le_rpow_of_exponent_le h1_le (div_le_one_of_le₀ hq hq_pos.le)).trans_eq
      (Real.rpow_one _)).trans hreg
  exact (lq_norm_optimalMap_sub_le hd hq hX'_cpt hY_cpt (hρ_supp.mono hX_sub) hρ_reg hμ₀ hμ₁).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hDY_rpow hrpow_q
      (Real.rpow_nonneg (zero_le_one.trans h1_le) _)
      (by linarith [le_max_left (1 : ℝ) (diam Y)]))
      (Real.rpow_nonneg (marginalW_nonneg _ _ _) _))

/-- **Introduction Fixed-Source Map Stability (`body.tex:70-76`).** -/
theorem l2_norm_optimalMap_sub_le_intro {d : ℕ} (hd : 2 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁) :
    (∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ μ₁ x‖ ^ 2 ∂ρ) ^ (1 / 2 : ℝ) ≤
      introMapStabilityConst d M X Y * marginalW 1 μ₀ μ₁ ^ (θ / (2 * (1 + θ))) := by
  simpa only [Real.rpow_two, planExp_one] using
    lq_norm_optimalMap_sub_le_intro hd (q := 2) (by norm_num) hX_cpt hY_cpt hρ_supp hρ_reg hμ₀ hμ₁

/-- Fixed-source plan stability bound `body.tex:80`. -/
theorem planW_optimalPlan_fixed_source_le {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁) :
    planW q (optimalPlan ρ μ₀) (optimalPlan ρ μ₁) ≤
        (∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ μ₁ x‖ ^ q ∂ρ) ^ (1 / q) ∧
      planW q (optimalPlan ρ μ₀) (optimalPlan ρ μ₁) ≤
        introMapStabilityConst d M X Y * marginalW 1 μ₀ μ₁ ^ planExp q 1 θ := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have _ := hρ_supp.isProbabilityMeasure
  have _ := hμ₀.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  obtain ⟨hT₀_m, hT₀_law, hplan₀, -⟩ :=
    optimalMap_spec hρ_reg hd1 (hμ₀.hasFiniteMoment hY_cpt.isBounded 2)
  obtain ⟨hT₁_m, hT₁_law, hplan₁, -⟩ :=
    optimalMap_spec hρ_reg hd1 (hμ₁.hasFiniteMoment hY_cpt.isBounded 2)
  have hgraph := planW_graphPlan_le hq hT₀_m.aemeasurable hT₁_m.aemeasurable
    (Integrable.of_bound (((hT₀_m.aemeasurable.sub hT₁_m.aemeasurable).norm.pow_const
      q).aestronglyMeasurable) (diam Y ^ q) (((ae_mem_of_pushforward hY_cpt hμ₀ hT₀_m
      hT₀_law).and (ae_mem_of_pushforward hY_cpt hμ₁ hT₁_m hT₁_law)).mono fun x ⟨hx₀, hx₁⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
        exact Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm (optimalMap ρ μ₀ x)
          (optimalMap ρ μ₁ x) ▸ dist_le_diam_of_mem hY_cpt.isBounded hx₀ hx₁)
          (zero_le_one.trans hq)))
  rw [← hplan₀, ← hplan₁] at hgraph
  exact ⟨hgraph, hgraph.trans (lq_norm_optimalMap_sub_le_intro hd hq hX_cpt hY_cpt
    hρ_supp hρ_reg hμ₀ hμ₁)⟩

/-! ### 4. Theorem 4.7: Bi-Marginal Stability of Optimal Plans -/

/-- Inner coercivity constant $C'$ in Theorem 4.7 (`body.tex:823`). -/
def planStabilityInnerConst (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (Metric.diam X ^ (q - 1 + 1 / (1 + θ)) * Metric.diam Y ^ (-θ / (1 + θ)) +
    Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
      (Metric.diam Y * Metric.diam X) ^ (-θ / (1 + θ))) ^ (1 / q)

/-- Definitional unfolding of `planStabilityInnerConst`. -/
theorem planStabilityInnerConst_def (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    planStabilityInnerConst d M θ q X Y =
      (Metric.diam X ^ (q - 1 + 1 / (1 + θ)) * Metric.diam Y ^ (-θ / (1 + θ)) +
        Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
          (Metric.diam Y * Metric.diam X) ^ (-θ / (1 + θ))) ^ (1 / q) := by
  rw [planStabilityInnerConst]

/-- Nonnegativity of `planStabilityInnerConst` whenever $M \ge 0$. -/
theorem planStabilityInnerConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ planStabilityInnerConst d M θ q X Y := by
  have := quantRegConst_nonneg d; have := diam_nonneg (s := X); have := diam_nonneg (s := Y)
  rw [planStabilityInnerConst]; positivity

/-- Strict positivity of `planStabilityInnerConst` when $M \ge 0$ and $D_X, D_Y > 0$. -/
theorem planStabilityInnerConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X) (hDY : 0 < Metric.diam Y) :
    0 < planStabilityInnerConst d M θ q X Y := by
  have := quantRegConst_nonneg d; rw [planStabilityInnerConst]
  exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) _

/-- Outer constant $C = 2 \max(D_X, D_Y)^{\theta / (q(1 + \theta))} C'$ in Theorem 4.7
(`body.tex:823`). -/
def planStabilityConst (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  2 * max (Metric.diam X) (Metric.diam Y) ^ (θ / (q * (1 + θ))) *
    planStabilityInnerConst d M θ q X Y

/-- Definitional unfolding of `planStabilityConst`. -/
theorem planStabilityConst_def (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    planStabilityConst d M θ q X Y = 2 * max (Metric.diam X) (Metric.diam Y) ^ (θ / (q * (1 + θ))) *
      planStabilityInnerConst d M θ q X Y := by rw [planStabilityConst]

/-- Nonnegativity of `planStabilityConst` whenever $M \ge 0$. -/
theorem planStabilityConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ planStabilityConst d M θ q X Y :=
  mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (le_max_of_le_left diam_nonneg) _))
    (planStabilityInnerConst_nonneg d hM θ q X Y)

/-- Strict positivity of `planStabilityConst` when $M \ge 0$ and both diameters are positive. -/
theorem planStabilityConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X) (hDY : 0 < Metric.diam Y) :
    0 < planStabilityConst d M θ q X Y :=
  mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (lt_max_of_lt_left hDX) _))
    (planStabilityInnerConst_pos d hM θ q hDX hDY)

private lemma abs_integral_inner_sub_le_of_zero_mem {d : ℕ}
    {X Y : Set (Euc d)} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) (h0X : 0 ∈ X) (h0Y : 0 ∈ Y)
    {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)} (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁) {γ₀ γ₁ : Measure (Euc d × Euc d)}
    (hγ₀ : IsQuadraticOptimalPlan γ₀ ρ₀ μ₀) (hγ₁ : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁) :
    |∫ z, ⟪z.1, z.2⟫ ∂γ₀ - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| ≤
      diam Y * marginalW 1 ρ₀ ρ₁ + diam X * marginalW 1 μ₀ μ₁ := by
  have hle : ∀ {ν₀ ν₁ η₀ η₁ : Measure (Euc d)} {σ₀ σ₁ : Measure (Euc d × Euc d)},
      IsSupportedProbOn X ν₀ → IsSupportedProbOn X ν₁ → IsSupportedProbOn Y η₀ →
      IsSupportedProbOn Y η₁ → IsQuadraticOptimalPlan σ₀ ν₀ η₀ → IsQuadraticOptimalPlan σ₁ ν₁ η₁ →
      ∫ z, ⟪z.1, z.2⟫ ∂σ₀ - ∫ z, ⟪z.1, z.2⟫ ∂σ₁ ≤
        diam Y * marginalW 1 ν₀ ν₁ + diam X * marginalW 1 η₀ η₁ :=
    fun {ν₀ ν₁ η₀ η₁ σ₀ σ₁} hν₀ hν₁ hη₀ hη₁ hσ₀ hσ₁ ↦ by
      have _ := hν₀.isProbabilityMeasure; have _ := hν₁.isProbabilityMeasure
      have _ := hη₀.isProbabilityMeasure; have _ := hη₁.isProbabilityMeasure
      obtain ⟨φ₁, ψ₁, hpair₁⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hν₁ hη₁
      let ψ₁C := hpair₁.ψContinuousMap hX_cpt hY_cpt
      have hdual₀ := integral_inner_le_semidualFunctional hX_cpt hY_cpt hν₀ hη₀ hσ₀.isCoupling ψ₁C
      rw [semidualFunctional_def, ← hpair₁.φ_eq_dualConj hX_cpt hY_cpt,
        integral_comap_subtype_eq hY_cpt.isClosed.measurableSet hη₀ ψ₁C
          (hpair₁.ψContinuousMap_apply hX_cpt hY_cpt)] at hdual₀
      have hkr_φ := abs_integral_sub_integral_le_mul_marginalW_one
        (hpair₁.lipschitzWith_φ hX_cpt hY_cpt)
        (hν₀.hasFiniteMoment hX_cpt.isBounded 1) (hν₁.hasFiniteMoment hX_cpt.isBounded 1)
      have hkr_ψ := abs_integral_sub_integral_le_mul_marginalW_one
        (hpair₁.lipschitzWith_ψ hX_cpt hY_cpt)
        (hη₀.hasFiniteMoment hY_cpt.isBounded 1) (hη₁.hasFiniteMoment hY_cpt.isBounded 1)
      rw [Real.coe_toNNReal _ (setRadius_nonneg Y)] at hkr_φ
      rw [Real.coe_toNNReal _ (setRadius_nonneg X)] at hkr_ψ
      linarith [hpair₁.dual_eq σ₁ hσ₁, ((le_abs_self _).trans hkr_φ).trans
        (mul_le_mul_of_nonneg_right (setRadius_le_diam_of_zero_mem hY_cpt.isBounded h0Y)
          (marginalW_nonneg _ _ _)), ((le_abs_self _).trans hkr_ψ).trans
        (mul_le_mul_of_nonneg_right (setRadius_le_diam_of_zero_mem hX_cpt.isBounded h0X)
          (marginalW_nonneg _ _ _))]
  have hpos := hle hρ₀ hρ₁ hμ₀ hμ₁ hγ₀ hγ₁; have hneg := hle hρ₁ hρ₀ hμ₁ hμ₀ hγ₁ hγ₀
  rw [marginalW_comm 1 ρ₁ ρ₀, marginalW_comm 1 μ₁ μ₀] at hneg; exact abs_le.mpr ⟨by linarith, hpos⟩

/-- **Pre-coercivity stability bound (`\eqref{eq: stability bound pre coercivity}`, `body.tex:829`,
under $0 \in X \cap Y$ and $0 < D_Y$).** -/
theorem planW_optimalPlan_le_preCoercivity {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    (h0X : 0 ∈ X) (h0Y : 0 ∈ Y) (hDY : 0 < Metric.diam Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) :
    planW q (optimalPlan ρ₀ μ₀) γ₁ ≤
      planStabilityInnerConst d M θ q X Y *
        (|∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ₀ μ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
          Metric.diam Y * marginalW 1 ρ₀ ρ₁ + Metric.diam X * marginalW 1 μ₀ μ₁) ^
          (θ / (q * (1 + θ))) := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hρ₁.isProbabilityMeasure
  have _ := hμ₀.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  have hθ_pos := hρ₀_reg.θ_pos; have h1θ : 0 < 1 + θ := by linarith
  have hDX_pos := (hρ₀_reg.diam_and_setRadius_pos hX_cpt.isBounded hd1 hρ₀_supp).1
  let γ₀ := optimalPlan ρ₀ μ₀; have hγ₀_opt := isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀
  obtain ⟨φ, ψ, hpair⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ₀_supp hμ₀
  have hsub_K : TauCeti.subgradientImage (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) univ ⊆
      convexHull ℝ Y := by
    rw [hpair.φ_eq_dualConj hX_cpt hY_cpt]
    exact subgradientImage_dualConj_subset_convexHull hY_cpt hμ₀.nonempty _
  obtain ⟨β, hβ_coup, hint_β, hβ_eq, -⟩ := exists_optimal_coupling_marginalW (r := 1) le_rfl
    ENNReal.one_ne_top (wassersteinEDist_ne_top_of_isSupportedProbOn hX_cpt.isBounded
      hX_cpt.isBounded hρ₀_supp hρ₁ 1)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hint_β hβ_eq
  obtain ⟨Mψ, hMψ⟩ :=
    hY_cpt.bddAbove_image (hpair.lipschitzWith_ψ hX_cpt hY_cpt).continuous.continuousOn
  obtain ⟨hint_gap, hpartB_raw⟩ := integral_snd_sub_rpow_coupledPlan_le hd hq hX_cpt hY_cpt hDY
    hρ₀_supp hρ₀_reg hμ₁ (hpair.convexOn_φ hX_cpt hY_cpt) hsub_K hγ₀_opt.isCoupling hγ₁
    (hpair.support_subset_subdifferential_of_isQuadraticOptimalPlan hX_cpt hY_cpt
      hρ₀_supp hμ₀ hγ₀_opt).2.2 hβ_coup Mψ fun x _ y hy ↦ (hpair.efenchelGap_φ_le
      hX_cpt hY_cpt x hy).trans (ENNReal.ofReal_le_ofReal (by linarith [hMψ ⟨y, hy, rfl⟩]))
  let π := coupledPlan γ₀ γ₁ β
  have hπ_coup := isCoupling_coupledPlan hγ₀_opt.isCoupling hγ₁ hβ_coup
  have hπ_supp := isSupportedProbOn_coupledPlan hρ₀_supp hρ₁ hμ₀ hμ₁ hγ₀_opt.isCoupling hγ₁ hβ_coup
  have _ := hπ_supp.isProbabilityMeasure; let DX := diam X; let DY := diam Y
  let B := |∫ z, ⟪z.1, z.2⟫ ∂γ₀ - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
    DY * marginalW 1 ρ₀ ρ₁ + DX * marginalW 1 μ₀ μ₁
  have hB_nn : 0 ≤ B := by
    have := marginalW_nonneg 1 ρ₀ ρ₁; have := marginalW_nonneg 1 μ₀ μ₁; positivity
  have hΔ_le_B : ∫ w, fenchelGap φ w.1.1 w.2.2 ∂π ≤ B := by
    have hφ_c := (hpair.lipschitzWith_φ hX_cpt hY_cpt).continuous
    have hψ_c := (hpair.lipschitzWith_ψ hX_cpt hY_cpt).continuous
    have hK := (hX_cpt.prod hY_cpt).prod (hX_cpt.prod hY_cpt)
    have hφ_π := integrable_of_cpt hK hπ_supp (hφ_c.comp continuous_fst.fst)
    have hψ_π := integrable_of_cpt hK hπ_supp (hψ_c.comp continuous_snd.snd)
    have hinn_21 := integrable_of_cpt hK hπ_supp (continuous_snd.fst.inner continuous_snd.snd)
    have hinn_d := integrable_of_cpt hK hπ_supp
      ((continuous_snd.fst.sub continuous_fst.fst).inner continuous_snd.snd)
    have h1 : ∫ w, fenchelGap φ w.1.1 w.2.2 ∂π ≤
        (∫ w, φ w.1.1 ∂π + ∫ w, ψ w.2.2 ∂π - ∫ w, ⟪w.2.1, w.2.2⟫ ∂π) +
          ∫ w, ⟪w.2.1 - w.1.1, w.2.2⟫ ∂π := by
      refine (integral_mono_ae hint_gap (((hφ_π.add hψ_π).sub hinn_21).add hinn_d)
        (hπ_supp.ae_mem.mono fun w ⟨_, ⟨_, hy₁⟩⟩ ↦ ?_)).trans_eq ?_
      · change fenchelGap φ w.1.1 w.2.2 ≤
          φ w.1.1 + ψ w.2.2 - ⟪w.2.1, w.2.2⟫ + ⟪w.2.1 - w.1.1, w.2.2⟫
        have hlin : ⟪w.1.1, w.2.2⟫ = ⟪w.2.1, w.2.2⟫ - ⟪w.2.1 - w.1.1, w.2.2⟫ := by
          rw [inner_sub_left]; ring
        linarith [hpair.fenchelGap_φ_le hX_cpt hY_cpt w.1.1 hy₁]
      · exact (integral_add ((hφ_π.add hψ_π).sub hinn_21) hinn_d).trans
          (congrArg (· + _) ((integral_sub (hφ_π.add hψ_π) hinn_21).trans
            (congrArg (· - _) (integral_add hφ_π hψ_π))))
    have hφ_eq : ∫ w, φ w.1.1 ∂π = ∫ x, φ x ∂ρ₀ :=
      (hπ_coup.integral_comp_fst (integrable_of_cpt (hX_cpt.prod hY_cpt)
        (hρ₀_supp.prod_of_isCoupling hγ₀_opt.isCoupling hμ₀)
        (hφ_c.comp continuous_fst)).aestronglyMeasurable).trans
        (hγ₀_opt.isCoupling.integral_comp_fst
          (integrable_of_cpt hX_cpt hρ₀_supp hφ_c).aestronglyMeasurable)
    have hψ_eq : ∫ w, ψ w.2.2 ∂π = ∫ y, ψ y ∂μ₁ :=
      (hπ_coup.integral_comp_snd (integrable_of_cpt (hX_cpt.prod hY_cpt)
        (hρ₁.prod_of_isCoupling hγ₁ hμ₁) (hψ_c.comp continuous_snd)).aestronglyMeasurable).trans
        (hγ₁.integral_comp_snd (integrable_of_cpt hY_cpt hμ₁ hψ_c).aestronglyMeasurable)
    have hinn_eq : ∫ w, ⟪w.2.1, w.2.2⟫ ∂π = ∫ z, ⟪z.1, z.2⟫ ∂γ₁ :=
      hπ_coup.integral_comp_snd (integrable_of_cpt (hX_cpt.prod hY_cpt)
        (hρ₁.prod_of_isCoupling hγ₁ hμ₁) (continuous_fst.inner continuous_snd)).aestronglyMeasurable
    have hdiff_le : ∫ w, ⟪w.2.1 - w.1.1, w.2.2⟫ ∂π ≤ DY * marginalW 1 ρ₀ ρ₁ := by
      have hmap : ∫ z : Euc d × Euc d, DY * ‖z.1 - z.2‖ ∂(π.map fun w ↦ (w.1.1, w.2.1)) =
          ∫ w, DY * ‖w.1.1 - w.2.1‖ ∂π := integral_map (measurable_fst.fst.prodMk
          measurable_snd.fst).aemeasurable (continuous_const.mul (continuous_fst.sub
          continuous_snd).norm : Continuous fun z : Euc d × Euc d ↦
          DY * ‖z.1 - z.2‖).aestronglyMeasurable
      rw [map_fst_fst_coupledPlan hγ₀_opt.isCoupling hγ₁ hβ_coup, integral_const_mul, hβ_eq] at hmap
      refine (integral_mono_ae hinn_d (integrable_of_cpt hK hπ_supp (continuous_const.mul
        (continuous_fst.fst.sub continuous_snd.fst).norm))
        (hπ_supp.ae_mem.mono fun w ⟨_, ⟨_, hy₁⟩⟩ ↦ ?_)).trans_eq hmap.symm
      change ⟪w.2.1 - w.1.1, w.2.2⟫ ≤ DY * ‖w.1.1 - w.2.1‖
      have hnorm : ‖w.2.2‖ ≤ DY := by
        simpa [dist_zero_right] using dist_le_diam_of_mem hY_cpt.isBounded hy₁ h0Y
      refine (real_inner_le_norm _ _).trans ?_; rw [norm_sub_rev, mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    have hkr_ψ := abs_integral_sub_integral_le_mul_marginalW_one
      (hpair.lipschitzWith_ψ hX_cpt hY_cpt)
      (hμ₁.hasFiniteMoment hY_cpt.isBounded 1) (hμ₀.hasFiniteMoment hY_cpt.isBounded 1)
    rw [Real.coe_toNNReal _ (setRadius_nonneg X), marginalW_comm 1 μ₁ μ₀] at hkr_ψ
    rw [hφ_eq, hψ_eq, hinn_eq] at h1
    linarith [hpair.dual_eq γ₀ hγ₀_opt, le_abs_self (∫ z, ⟪z.1, z.2⟫ ∂γ₀ - ∫ z, ⟪z.1, z.2⟫ ∂γ₁),
      ((le_abs_self _).trans hkr_ψ).trans (mul_le_mul_of_nonneg_right
        (setRadius_le_diam_of_zero_mem hX_cpt.isBounded h0X) (marginalW_nonneg _ _ _))]
  let c₁ := DX ^ (q - 1 + 1 / (1 + θ)) * DY ^ (-θ / (1 + θ))
  let c₂ := DY ^ q * (1 + quantRegConst d * M * DX ^ ((d : ℝ) - 1 + θ)) *
    (DY * DX) ^ (-θ / (1 + θ))
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by have := quantRegConst_nonneg d; have := hρ₀_reg.M_pos; positivity
  have hpartA : ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤ c₁ * B ^ (θ / (1 + θ)) := by
    have h_fst : ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤ DX ^ (q - 1) * marginalW 1 ρ₀ ρ₁ := by
      have hsupp := hρ₀_supp.prod_of_isCoupling hβ_coup hρ₁; have _ := hβ_coup.isProbabilityMeasure
      refine ((integral_mono_ae (Integrable.of_bound (((continuous_fst.sub
        continuous_snd).norm.rpow_const fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable) (DX ^ q)
        (hsupp.ae_mem.mono fun z ⟨hz₀, hz₁⟩ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
          exact Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm z.1 z.2 ▸
            dist_le_diam_of_mem hX_cpt.isBounded hz₀ hz₁) hq_pos.le)) (hint_β.const_mul _)
        (hsupp.ae_mem.mono fun z ⟨hz₀, hz₁⟩ ↦ ?_)).trans_eq (integral_const_mul _ _)).trans_eq
        (by rw [hβ_eq])
      rcases (norm_nonneg (z.1 - z.2)).eq_or_lt with h0 | hpos
      · change ‖z.1 - z.2‖ ^ q ≤ DX ^ (q - 1) * ‖z.1 - z.2‖; simp [← h0, hq_pos.ne']
      · change ‖z.1 - z.2‖ ^ q ≤ DX ^ (q - 1) * ‖z.1 - z.2‖
        rw [show ‖z.1 - z.2‖ ^ q = ‖z.1 - z.2‖ ^ (q - 1) * ‖z.1 - z.2‖ by
          conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le
          (dist_eq_norm z.1 z.2 ▸ dist_le_diam_of_mem hX_cpt.isBounded hz₀ hz₁)
          (sub_nonneg.mpr hq)) hpos.le
    have h_abs : DX ^ (q - 1) * marginalW 1 ρ₀ ρ₁ ≤
        c₁ * (DY * marginalW 1 ρ₀ ρ₁) ^ (θ / (1 + θ)) := by
      rcases (marginalW_nonneg 1 ρ₀ ρ₁).eq_or_lt with hW0 | hW_pos
      · simp [← hW0, Real.zero_rpow (div_pos hθ_pos h1θ).ne']
      have hW_le := marginalW_le_diam hX_cpt.isBounded hρ₀_supp hρ₁ 1
      calc DX ^ (q - 1) * marginalW 1 ρ₀ ρ₁
          = DX ^ (q - 1) * (marginalW 1 ρ₀ ρ₁ ^ (1 / (1 + θ)) *
              marginalW 1 ρ₀ ρ₁ ^ (θ / (1 + θ))) := by
            rw [← Real.rpow_add hW_pos, show 1 / (1 + θ) + θ / (1 + θ) = 1 by field_simp [h1θ.ne'],
              Real.rpow_one]
        _ ≤ DX ^ (q - 1) * (DX ^ (1 / (1 + θ)) * marginalW 1 ρ₀ ρ₁ ^ (θ / (1 + θ))) := by gcongr
        _ = (DX ^ (q - 1) * DX ^ (1 / (1 + θ))) * (DY ^ (-θ / (1 + θ)) *
              (DY * marginalW 1 ρ₀ ρ₁) ^ (θ / (1 + θ))) := by
            rw [Real.mul_rpow hDY.le hW_pos.le]; dsimp only [DY]
            rw [← mul_assoc (diam Y ^ (-θ / (1 + θ))), neg_div, ← Real.rpow_add hDY,
              neg_add_cancel, Real.rpow_zero, one_mul]; ring
        _ = c₁ * (DY * marginalW 1 ρ₀ ρ₁) ^ (θ / (1 + θ)) := by
            rw [← Real.rpow_add hDX_pos]; dsimp [c₁]; ring
    exact (h_fst.trans h_abs).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg hDY.le (marginalW_nonneg 1 ρ₀ ρ₁)) (by
        have _ := abs_nonneg (∫ z, ⟪z.1, z.2⟫ ∂γ₀ - ∫ z, ⟪z.1, z.2⟫ ∂γ₁)
        have _ := mul_nonneg hDX_pos.le (marginalW_nonneg 1 μ₀ μ₁); dsimp [B]; linarith)
      (div_nonneg hθ_pos.le h1θ.le)) hc₁_nn)
  have hsum : planW q γ₀ γ₁ ^ q ≤ (c₁ + c₂) * B ^ (θ / (1 + θ)) := by
    rw [mapCoercivityConst_eq_paper _ _ _ _ hDY] at hpartB_raw
    have hpartB := hpartB_raw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ fenchelGap_nonneg _ _ _) hΔ_le_B
      (div_nonneg hθ_pos.le h1θ.le)) hc₂_nn)
    exact (planW_rpow_le_coupledPlan hq hX_cpt.isBounded hY_cpt.isBounded hρ₀_supp hρ₁ hμ₀ hμ₁
      hγ₀_opt.isCoupling hγ₁ hβ_coup).2.trans (by linarith)
  calc planW q γ₀ γ₁ = (planW q γ₀ γ₁ ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (planW_nonneg _ _ _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ ((c₁ + c₂) * B ^ (θ / (1 + θ))) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (planW_nonneg _ _ _) _) hsum
          (div_nonneg zero_le_one hq_pos.le)
    _ = planStabilityInnerConst d M θ q X Y * B ^ (θ / (q * (1 + θ))) := by
        rw [Real.mul_rpow (add_nonneg hc₁_nn hc₂_nn) (Real.rpow_nonneg hB_nn _),
          ← planStabilityInnerConst_def, ← Real.rpow_mul hB_nn,
          show θ / (1 + θ) * (1 / q) = θ / (q * (1 + θ)) by field_simp [hq_pos.ne', h1θ.ne']]

private lemma isQuadraticOptimalPlan_map_prodMap_add_right {d : ℕ}
    {X Y : Set (Euc d)} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : IsQuadraticOptimalPlan γ ρ μ) (a b : Euc d) :
    IsQuadraticOptimalPlan (γ.map (Prod.map (· + a) (· + b)))
      (ρ.map (· + a)) (μ.map (· + b)) := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  let eX := (Homeomorph.addRight a).toMeasurableEquiv
  let eY := (Homeomorph.addRight b).toMeasurableEquiv
  obtain ⟨hX'_cpt, hρ', -⟩ := map_addRight_isSupportedProbOn hX_cpt hρ a
  obtain ⟨hY'_cpt, hμ', -⟩ := map_addRight_isSupportedProbOn hY_cpt hμ b
  have hρ_m2 := hρ.hasFiniteMoment hX_cpt.isBounded 2
  have hμ_m2 := hμ.hasFiniteMoment hY_cpt.isBounded 2
  rw [isQuadraticOptimalPlan_iff_forall_integral_le
    (hρ'.hasFiniteMoment hX'_cpt.isBounded 2) (hμ'.hasFiniteMoment hY'_cpt.isBounded 2)]
  refine ⟨(TauCeti.isCoupling_map_prodMap_iff eX eY).mpr hγ.isCoupling, fun σ' hσ' ↦ ?_⟩
  let σ := σ'.map (Prod.map eX.symm eY.symm)
  have hσ_eq : σ.map (Prod.map eX eY) = σ' := by
    simp [σ, Measure.map_map (eX.measurable.prodMap eY.measurable)
      (eX.symm.measurable.prodMap eY.symm.measurable), Prod.map_comp_map]
  have hσ : TauCeti.IsCoupling σ ρ μ := by
    rw [← TauCeti.isCoupling_map_prodMap_iff eX eY, hσ_eq]; exact hσ'
  have hcost : ∀ τ : Measure (Euc d × Euc d), TauCeti.IsCoupling τ ρ μ →
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(τ.map (Prod.map (· + a) (· + b))) =
        ∫ z, ‖z.1 - z.2‖ ^ 2 ∂τ + 2 * ⟪a - b, (∫ x, x ∂ρ) - ∫ y, y ∂μ⟫ + ‖a - b‖ ^ 2 :=
    fun τ hτ ↦ by
      have _ := hτ.isProbabilityMeasure
      have hx_int : Integrable (fun x : Euc d ↦ x) ρ := hρ_m2.memLp_id.integrable one_le_two
      have hy_int : Integrable (fun y : Euc d ↦ y) μ := hμ_m2.memLp_id.integrable one_le_two
      have hz₁ := hτ.integrable_comp_fst hx_int; have hz₂ := hτ.integrable_comp_snd hy_int
      have hτ_sq := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hτ.fst_eq.symm ▸ hρ_m2)
        (hτ.snd_eq.symm ▸ hμ_m2)
      let L : Euc d →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc d) (a - b)
      have h1_int : Integrable (fun z : Euc d × Euc d ↦ 2 * ⟪z.1 - z.2, a - b⟫) τ :=
        ((L.integrable_comp (hz₁.sub hz₂)).congr (g := fun z : Euc d × Euc d ↦ ⟪z.1 - z.2, a - b⟫)
          (.of_forall fun z ↦ show ⟪a - b, z.1 - z.2⟫ = ⟪z.1 - z.2, a - b⟫ from
            real_inner_comm (z.1 - z.2) (a - b))).const_mul 2
      have h1_eq : ∫ z, 2 * ⟪z.1 - z.2, a - b⟫ ∂τ = 2 * ⟪a - b, (∫ x, x ∂ρ) - ∫ y, y ∂μ⟫ := by
        rw [integral_const_mul, show (∫ z, ⟪z.1 - z.2, a - b⟫ ∂τ) = L (∫ z, z.1 - z.2 ∂τ) from
          (integral_congr_ae (.of_forall fun z ↦ real_inner_comm _ _)).trans
            (L.integral_comp_comm (hz₁.sub hz₂)), integral_sub hz₁ hz₂,
          hτ.integral_comp_fst hx_int.aestronglyMeasurable,
          hτ.integral_comp_snd hy_int.aestronglyMeasurable]; rfl
      change ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(τ.map (Prod.map eX eY)) = _
      rw [integral_map (eX.measurable.prodMap eY.measurable).aemeasurable
          (by fun_prop : Continuous (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)).aestronglyMeasurable,
        show (fun x : Euc d × Euc d ↦ ‖(Prod.map eX eY x).1 - (Prod.map eX eY x).2‖ ^ 2) =
            fun z ↦ ‖z.1 - z.2‖ ^ 2 + 2 * ⟪z.1 - z.2, a - b⟫ + ‖a - b‖ ^ 2 from funext fun z ↦ by
          rw [show (Prod.map eX eY z).1 - (Prod.map eX eY z).2 = (z.1 - z.2) + (a - b) by
            change (z.1 + a) - (z.2 + b) = (z.1 - z.2) + (a - b); abel, norm_add_sq_real]]
      exact (integral_add (hτ_sq.add h1_int) (integrable_const (‖a - b‖ ^ 2))).trans
        (congrArg₂ (· + ·) ((integral_add hτ_sq h1_int).trans (congrArg (_ + ·) h1_eq))
          (by simp [measureReal_def]))
  have hγ_min := ((isQuadraticOptimalPlan_iff_forall_integral_le hρ_m2 hμ_m2).mp hγ).2 σ hσ
  rw [← hσ_eq]; change ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ.map (Prod.map (· + a) (· + b))) ≤
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(σ.map (Prod.map (· + a) (· + b)))
  rw [hcost γ hγ.isCoupling, hcost σ hσ]; linarith

/-- **Theorem 4.7 (`\label{thrm: bi marginal plan stability}`, exact paper constant under
$0 < D_Y$).** -/
theorem planW_optimalPlan_le_biMarginalStability {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    (hDY : 0 < Metric.diam Y) {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁) :
    planW q (optimalPlan ρ₀ μ₀) γ₁ ≤ planStabilityConst d M θ q X Y *
      (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ))) := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hρ₁.isProbabilityMeasure
  have _ := hμ₀.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  have hθ_pos := hρ₀_reg.θ_pos
  have hexp_nn : 0 ≤ θ / (q * (1 + θ)) := div_nonneg hθ_pos.le (mul_nonneg hq_pos.le (by linarith))
  have hexp_le1 : θ / (q * (1 + θ)) ≤ 1 := by
    simpa [planExp_one] using planExp_le_one hq le_rfl hθ_pos hρ₀_reg.θ_le_one
  obtain ⟨x₀, hx₀⟩ := hρ₀_supp.nonempty; obtain ⟨y₀, hy₀⟩ := hμ₀.nonempty
  obtain ⟨hX'_cpt, hρ₀', hDX'⟩ := map_addRight_isSupportedProbOn hX_cpt hρ₀_supp (-x₀)
  obtain ⟨_, hρ₁', -⟩ := map_addRight_isSupportedProbOn hX_cpt hρ₁ (-x₀)
  obtain ⟨hY'_cpt, hμ₀', hDY'⟩ := map_addRight_isSupportedProbOn hY_cpt hμ₀ (-y₀)
  obtain ⟨_, hμ₁', -⟩ := map_addRight_isSupportedProbOn hY_cpt hμ₁ (-y₀)
  let γ₀ := optimalPlan ρ₀ μ₀; have hγ₀_opt := isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀
  let γ₀' := γ₀.map (Prod.map (· + -x₀) (· + -y₀)); let γ₁' := γ₁.map (Prod.map (· + -x₀) (· + -y₀))
  have hγ₀'_opt :=
    isQuadraticOptimalPlan_map_prodMap_add_right hX_cpt hY_cpt hρ₀_supp hμ₀ hγ₀_opt (-x₀) (-y₀)
  have hγ₁'_opt :=
    isQuadraticOptimalPlan_map_prodMap_add_right hX_cpt hY_cpt hρ₁ hμ₁ hγ₁ (-x₀) (-y₀)
  have hγ₀'_eq : γ₀' = optimalPlan (ρ₀.map (· + -x₀)) (μ₀.map (· + -y₀)) :=
    (isQuadraticOptimalPlan_iff_eq_optimalPlan (hρ₀_reg.map_add_right (-x₀)) hd1
      (hμ₀'.hasFiniteMoment hY'_cpt.isBounded 2)).mp hγ₀'_opt
  have hx₀' : (0 : Euc d) ∈ (· + -x₀) '' X := ⟨x₀, hx₀, add_neg_cancel x₀⟩
  have hy₀' : (0 : Euc d) ∈ (· + -y₀) '' Y := ⟨y₀, hy₀, add_neg_cancel y₀⟩
  have hpre := planW_optimalPlan_le_preCoercivity hd hq hX'_cpt hY'_cpt hx₀' hy₀' (hDY'.symm ▸ hDY)
    hρ₀' (hρ₀_reg.map_add_right (-x₀)) hρ₁' hμ₀' hμ₁' hγ₁'_opt.isCoupling
  have habs := abs_integral_inner_sub_le_of_zero_mem hX'_cpt hY'_cpt hx₀' hy₀'
    hρ₀' hρ₁' hμ₀' hμ₁' hγ₀'_opt hγ₁'_opt
  rw [← hγ₀'_eq, planW_map_prodMap_add_right hq γ₀ γ₁ (-x₀) (-y₀),
    marginalW_map_add_right 1 ρ₀ ρ₁ (-x₀), marginalW_map_add_right 1 μ₀ μ₁ (-y₀),
    show planStabilityInnerConst d M θ q ((· + -x₀) '' X) ((· + -y₀) '' Y) =
      planStabilityInnerConst d M θ q X Y by rw [planStabilityInnerConst, planStabilityInnerConst,
      hDX', hDY'], hDX', hDY'] at hpre
  rw [marginalW_map_add_right 1 ρ₀ ρ₁ (-x₀), marginalW_map_add_right 1 μ₀ μ₁ (-y₀),
    hDX', hDY'] at habs
  let DX := diam X; let DY := diam Y
  have hW₁ := marginalW_nonneg 1 ρ₀ ρ₁; have hW₂ := marginalW_nonneg 1 μ₀ μ₁
  have hB_le : |∫ z, ⟪z.1, z.2⟫ ∂γ₀' - ∫ z, ⟪z.1, z.2⟫ ∂γ₁'| +
      DY * marginalW 1 ρ₀ ρ₁ + DX * marginalW 1 μ₀ μ₁ ≤
      2 * max DX DY * (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) := by
    have := le_max_left DX DY; have := le_max_right DX DY; nlinarith
  have hrpow_B := Real.rpow_le_rpow (add_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg diam_nonneg hW₁)) (mul_nonneg diam_nonneg hW₂)) hB_le hexp_nn
  rw [Real.mul_rpow (mul_nonneg zero_le_two (le_max_of_le_left diam_nonneg))
      (add_nonneg hW₁ hW₂), Real.mul_rpow zero_le_two (le_max_of_le_left diam_nonneg)]
    at hrpow_B
  have h2_le := (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le1).trans_eq (Real.rpow_one 2)
  have hinner_nn := planStabilityInnerConst_nonneg d hρ₀_reg.M_pos.le θ q X Y
  have hmax_nn : 0 ≤ max DX DY ^ (θ / (q * (1 + θ))) :=
    Real.rpow_nonneg (le_max_of_le_left diam_nonneg) _
  have hW_rpow_nn : 0 ≤ (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ))) :=
    Real.rpow_nonneg (add_nonneg hW₁ hW₂) _
  calc planW q γ₀ γ₁
      ≤ planStabilityInnerConst d M θ q X Y * ((2 : ℝ) ^ (θ / (q * (1 + θ))) *
          max DX DY ^ (θ / (q * (1 + θ))) *
          (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ)))) :=
        hpre.trans (mul_le_mul_of_nonneg_left hrpow_B hinner_nn)
    _ ≤ planStabilityInnerConst d M θ q X Y * (2 * max DX DY ^ (θ / (q * (1 + θ))) *
          (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ)))) := by gcongr
    _ = _ := by rw [planStabilityConst_def]; ring

/-- Explicit positive constant $C(d, M, X, Y) > 0$ depending only on $d, M, X, Y$ for the
unconditional Introduction Bi-Marginal Plan Stability theorem (`body.tex:58-64`, Remark 3.2). -/
def introPlanStabilityConst (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  2 * max (2 * max 1 (Metric.diam X)) (2 * max 1 (Metric.diam Y)) *
    ((2 * max 1 (Metric.diam X)) + (2 * max 1 (Metric.diam Y)) *
      (1 + quantRegConst d * M * (2 * max 1 (Metric.diam X)) ^ d))

/-- Definitional unfolding of `introPlanStabilityConst`. -/
theorem introPlanStabilityConst_def (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    introPlanStabilityConst d M X Y =
      2 * max (2 * max 1 (Metric.diam X)) (2 * max 1 (Metric.diam Y)) *
        ((2 * max 1 (Metric.diam X)) + (2 * max 1 (Metric.diam Y)) *
          (1 + quantRegConst d * M * (2 * max 1 (Metric.diam X)) ^ d)) := by
  rw [introPlanStabilityConst]

/-- Strict positivity of `introPlanStabilityConst d M X Y` whenever $M \ge 0$. -/
theorem introPlanStabilityConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 < introPlanStabilityConst d M X Y := by
  have := quantRegConst_nonneg d; have := le_max_left (1 : ℝ) (diam X)
  have := le_max_left (1 : ℝ) (diam Y); rw [introPlanStabilityConst]; positivity

/-- **Unconditional Arbitrary-Compact-Set Bi-Marginal Plan Stability (`body.tex:58-64`, general
$q \ge 1$).** -/
theorem planW_optimalPlan_le_introPlanStability {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁) :
    planW q (optimalPlan ρ₀ μ₀) γ₁ ≤ introPlanStabilityConst d M X Y *
      (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ))) := by
  have hd1 : 1 ≤ d := one_le_two.trans hd; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hθ_pos := hρ₀_reg.θ_pos; have hM_pos := hρ₀_reg.M_pos
  have hexp_le1 : θ / (q * (1 + θ)) ≤ 1 := by
    simpa [planExp_one] using planExp_le_one hq le_rfl hθ_pos hρ₀_reg.θ_le_one
  obtain ⟨x₀, hx₀⟩ := hρ₀_supp.nonempty; obtain ⟨y₀, hy₀⟩ := hμ₀.nonempty
  obtain ⟨hX'_cpt, hX_sub, hDX'⟩ := closedBall_cover_diam hd1 hX_cpt.isBounded hx₀
  obtain ⟨hY'_cpt, hY_sub, hDY'⟩ := closedBall_cover_diam hd1 hY_cpt.isBounded hy₀
  let RX := max 1 (diam X); let RY := max 1 (diam Y)
  let X' := closedBall x₀ RX; let Y' := closedBall y₀ RY
  have hbd := planW_optimalPlan_le_biMarginalStability hd hq hX'_cpt hY'_cpt
    (by linarith [le_max_left (1 : ℝ) (diam Y)] : 0 < diam Y')
    (hρ₀_supp.mono hX_sub) hρ₀_reg (hρ₁.mono hX_sub) (hμ₀.mono hY_sub) (hμ₁.mono hY_sub) hγ₁
  have hconst_le : planStabilityConst d M θ q X' Y' ≤ introPlanStabilityConst d M X Y := by
    have hc := quantRegConst_nonneg d
    have hRX1 : 1 ≤ RX := le_max_left 1 _; have hRY1 : 1 ≤ RY := le_max_left 1 _
    have hmax_rpow : max (2 * RX) (2 * RY) ^ (θ / (q * (1 + θ))) ≤ max (2 * RX) (2 * RY) :=
      (Real.rpow_le_rpow_of_exponent_le (le_max_of_le_left (by linarith)) hexp_le1).trans_eq
        (Real.rpow_one _)
    let A := 2 * RX; let B := 2 * RY * (1 + quantRegConst d * M * (2 * RX) ^ d)
    have hA_nn : 0 ≤ A := by positivity
    have hB_nn : 0 ≤ B := by positivity
    have hneg_le : ∀ {r : ℝ}, 1 ≤ r → r ^ (-θ / (1 + θ)) ≤ 1 := fun {r} hr ↦ by
      rw [neg_div]
      exact (Real.rpow_le_rpow_of_exponent_le hr (neg_nonpos.mpr (by positivity))).trans_eq
        (Real.rpow_zero _)
    have hinner_le : planStabilityInnerConst d M θ q X' Y' ≤ A + B := by
      rw [planStabilityInnerConst_def, hDX', hDY']
      have h_term1 : (2 * RX) ^ (q - 1 + 1 / (1 + θ)) * (2 * RY) ^ (-θ / (1 + θ)) ≤ A ^ q :=
        (mul_le_mul_of_nonneg_left (hneg_le (by linarith)) (Real.rpow_nonneg hA_nn _)).trans (by
          simpa [A] using Real.rpow_le_rpow_of_exponent_le (by linarith)
            (show q - 1 + 1 / (1 + θ) ≤ q by
              linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 1 + θ) (by positivity)]))
      have h_term2 : (2 * RY) ^ q * (1 + quantRegConst d * M * (2 * RX) ^ ((d : ℝ) - 1 + θ)) *
          (2 * RY * (2 * RX)) ^ (-θ / (1 + θ)) ≤ B ^ q := by
        refine (mul_le_mul_of_nonneg_left (hneg_le (by nlinarith)) (by positivity)).trans ?_
        have h_reg_le := one_add_reg_le (d := d) hM_pos.le hρ₀_reg.θ_le_one
          (by linarith : 1 ≤ 2 * RX)
        have hreg_nn : 0 ≤ 1 + quantRegConst d * M * (2 * RX) ^ d := by positivity
        have h_reg_q := h_reg_le.trans ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) hq))
        rw [mul_one, show B = (2 * RY) * (1 + quantRegConst d * M * (2 * RX) ^ d) from rfl,
          Real.mul_rpow (by positivity) hreg_nn]; gcongr
      have hroot := Real.rpow_le_rpow (by positivity)
        ((add_le_add h_term1 h_term2).trans (Real.add_rpow_le_rpow_add hA_nn hB_nn hq))
        (div_nonneg zero_le_one hq_pos.le)
      rwa [← Real.rpow_mul (add_nonneg hA_nn hB_nn), mul_one_div_cancel hq_pos.ne',
        Real.rpow_one] at hroot
    rw [planStabilityConst_def, introPlanStabilityConst_def, hDX', hDY']
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmax_rpow zero_le_two) hinner_le
      (planStabilityInnerConst_nonneg d hM_pos.le θ q X' Y') (by positivity)
  exact hbd.trans (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg
    (add_nonneg (marginalW_nonneg _ _ _) (marginalW_nonneg _ _ _)) _))

/-- **Introduction Bi-Marginal Plan Stability (`body.tex:58-64`, $q = 2$).** -/
theorem planW_two_optimalPlan_le_introPlanStability {d : ℕ} (hd : 2 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁) :
    planW 2 (optimalPlan ρ₀ μ₀) γ₁ ≤ introPlanStabilityConst d M X Y *
      (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (2 * (1 + θ))) :=
  planW_optimalPlan_le_introPlanStability hd (q := 2) (by norm_num) hX_cpt hY_cpt
    hρ₀_supp hρ₀_reg hρ₁ hμ₀ hμ₁ hγ₁

end Papers.arxiv_2609_35574
