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

/-!
# Plan Coercivity Theorems for Arbitrary Marginals and Almost Regular Sources

This module formalizes Section 4.1 (`body.tex` lines 577--664), Introduction Coercivity
(`body.tex` lines 88--95), and Section 4.2 (`body.tex` lines 668--711) of `arXiv:2609.35574v1`
in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.integrable_fenchelGap_coupledPlan_of_isRestrictedBrenierPair`,
  `Papers.arxiv_2609_35574.integral_fenchelGap_coupledPlan_le`: Lemma 4.1.
- `Papers.arxiv_2609_35574.arbMarginalCoercivityConst`,
  `Papers.arxiv_2609_35574.planW_optimalPlan_le_arbMarginalCoercivity`: Theorem 4.2.
- `Papers.arxiv_2609_35574.abs_two_mul_integral_inner_sub_le`,
  `Papers.arxiv_2609_35574.introCoercivityConst`,
  `Papers.arxiv_2609_35574.planW_le_introCoercivity`,
  `Papers.arxiv_2609_35574.planW_two_le_introCoercivity`: Remark 4.3 and Introduction Coercivity.
- `Papers.arxiv_2609_35574.roughCoercivityGapConst`,
  `Papers.arxiv_2609_35574.roughCoercivityRegConst`,
  `Papers.arxiv_2609_35574.planW_le_roughCoercivity`: Theorem 4.4.

## Source correspondence

- `body.tex` (`arXiv:2609.35574v1`):
  - `body.tex:590-610`:
    `integral_fenchelGap_coupledPlan_le`.
  - `body.tex:612-650`:
    `arbMarginalCoercivityConst`, `planW_optimalPlan_le_arbMarginalCoercivity`.
  - `body.tex:653-664` and `body.tex:88-95`:
    `abs_two_mul_integral_inner_sub_le`, `introCoercivityConst`, `planW_le_introCoercivity`,
    `planW_two_le_introCoercivity`.
  - `body.tex:673-711`:
    `roughCoercivityGapConst`, `roughCoercivityRegConst`, `planW_le_roughCoercivity`.

## Formalization Notes

- At $\mathcal{Y} = \{0\}$, `body.tex:648` divides by $R_{\mathcal{Y}}^{\theta / (1 + \theta)} = 0$;
  `hRY : 0 < setRadius Y` repairs Theorem 4.2, while Introduction Coercivity holds unconditionally
  for all compact `X, Y`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_35574

/-! ### 1. Shared Helpers -/

private lemma integrable_of_cpt {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {K : Set α} (hK : IsCompact K) {μ : Measure α}
    (hμ : IsSupportedProbOn K μ) {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  have := hμ.isProbabilityMeasure; by simpa [IntegrableOn, hμ.restrict_eq_self] using
    hf.continuousOn.integrableOn_compact (μ := μ) hK

private lemma rpow_one_div_rpow {a q : ℝ} (ha : 0 ≤ a) (hq : q ≠ 0) : (a ^ (1 / q)) ^ q = a := by
  rw [← Real.rpow_mul ha, one_div_mul_cancel hq, Real.rpow_one]

private lemma rpow_mul_one_div {a q : ℝ} (ha : 0 ≤ a) (hq : q ≠ 0) : (a ^ q) ^ (1 / q) = a := by
  rw [← Real.rpow_mul ha, mul_one_div_cancel hq, Real.rpow_one]

private lemma rpow_balance_eta_ids {W D r₀ θ : ℝ} (hW : 0 < W) (hD : 0 < D) (hr₀ : 0 < r₀)
    (hθ : 0 < θ) : let η := (W ^ r₀ * D ^ θ) ^ (1 / (r₀ + θ))
    0 < η ∧ (η / D) ^ θ = D ^ (-(r₀ * θ / (r₀ + θ))) * W ^ (r₀ * θ / (r₀ + θ)) ∧
      (W / η) ^ r₀ = D ^ (-(r₀ * θ / (r₀ + θ))) * W ^ (r₀ * θ / (r₀ + θ)) := by
  intro η; have hrθ : 0 < r₀ + θ := add_pos hr₀ hθ; have hη : 0 < η := by dsimp [η]; positivity
  have hp (p : ℝ) : η ^ p = W ^ (r₀ * p / (r₀ + θ)) * D ^ (θ * p / (r₀ + θ)) := by
    dsimp [η]; rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hW.le, ← Real.rpow_mul hD.le, show r₀ * (1 / (r₀ + θ) * p) = r₀ * p /
        (r₀ + θ) by ring, show θ * (1 / (r₀ + θ) * p) = θ * p / (r₀ + θ) by ring]
  refine ⟨hη, ?_, ?_⟩
  · rw [Real.div_rpow hη.le hD.le, hp θ, mul_div_assoc, ← Real.rpow_sub hD,
      show θ * θ / (r₀ + θ) - θ = -(r₀ * θ / (r₀ + θ)) by field_simp [hrθ.ne']; ring]; ring
  · rw [Real.div_rpow hW.le hη.le, hp r₀, div_mul_eq_div_div, ← Real.rpow_sub hW,
      show r₀ - r₀ * r₀ / (r₀ + θ) = r₀ * θ / (r₀ + θ) by field_simp [hrθ.ne']; ring,
      div_eq_mul_inv, ← Real.rpow_neg hD.le, mul_comm θ r₀]; ring

private lemma rpow_one_split_le {W D R q θ : ℝ} (hθ : 0 < θ) (hR : 0 < R) (hW0 : 0 ≤ W)
    (hWD : W ≤ D) : D ^ (q - 1) * W ≤
      D ^ (q - 1 + 1 / (1 + θ)) * R ^ (-θ / (1 + θ)) * (R * W) ^ (θ / (1 + θ)) := by
  have h1θ : 0 < 1 + θ := by linarith
  rcases hW0.eq_or_lt with rfl | hW_pos; · simp [Real.zero_rpow (div_pos hθ h1θ).ne']
  have hD_pos : 0 < D := hW_pos.trans_le hWD
  have hRW : R ^ (-θ / (1 + θ)) * (R * W) ^ (θ / (1 + θ)) = W ^ (θ / (1 + θ)) := by
    rw [Real.mul_rpow hR.le hW0, ← mul_assoc, ← Real.rpow_add hR, neg_div, neg_add_cancel,
      Real.rpow_zero, one_mul]
  calc D ^ (q - 1) * W = D ^ (q - 1) * (W ^ (1 / (1 + θ)) * W ^ (θ / (1 + θ))) := by
        rw [← Real.rpow_add hW_pos, show 1 / (1 + θ) + θ / (1 + θ) = 1 by field_simp, Real.rpow_one]
    _ ≤ D ^ (q - 1) * (D ^ (1 / (1 + θ)) * W ^ (θ / (1 + θ))) := by gcongr
    _ = _ := by rw [← hRW, ← mul_assoc, ← Real.rpow_add hD_pos]; ring

private lemma integral_norm_sub_rpow_le_diam_mul_marginalW_one {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {X : Set (Euc d)} (hX_cpt : IsCompact X) {ρ₀ ρ₁ : Measure (Euc d)}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    {β : Measure (Euc d × Euc d)} (hβ : TauCeti.IsCoupling β ρ₀ ρ₁)
    (hβ_int : Integrable (fun z ↦ ‖z.1 - z.2‖) β)
    (hβ_opt : ∫ z, ‖z.1 - z.2‖ ∂β = marginalW 1 ρ₀ ρ₁) :
    ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤ Metric.diam X ^ (q - 1) * marginalW 1 ρ₀ ρ₁ := by
  have _ := hρ₀.isProbabilityMeasure; have hsupp := hρ₀.prod_of_isCoupling hβ hρ₁
  have hint_q := integrable_of_cpt (hX_cpt.prod hX_cpt) hsupp
    ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hq))
  rw [← hβ_opt, ← integral_const_mul]
  refine integral_mono_ae hint_q (hβ_int.const_mul _) (hsupp.ae_mem.mono fun z ⟨hx₀, hx₁⟩ ↦ ?_)
  dsimp only; rcases (norm_nonneg (z.1 - z.2)).eq_or_lt with h0 | hp
  · simp [← h0, Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  · conv_lhs => rw [← sub_add_cancel q 1, Real.rpow_add_one hp.ne']
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le (dist_eq_norm z.1 z.2 ▸
      Metric.dist_le_diam_of_mem hX_cpt.isBounded hx₀ hx₁) (sub_nonneg.mpr hq)) hp.le

private lemma planW_le_mul_rpow_of_rpow_le {q θ W C B : ℝ} (hq : 1 ≤ q) (hθ : 0 < θ) (hW : 0 ≤ W)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hle : W ^ q ≤ C * B ^ (θ / (1 + θ))) :
    W ≤ C ^ (1 / q) * B ^ (θ / (q * (1 + θ))) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have h1θ : 0 < 1 + θ := by linarith
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hW q) hle (by positivity : 0 ≤ 1 / q)
  rwa [rpow_mul_one_div hW hq_pos.ne', Real.mul_rpow hC (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
    show θ / (1 + θ) * (1 / q) = θ / (q * (1 + θ)) by field_simp [h1θ.ne', hq_pos.ne']] at h1

/-! ### 2. Lemma 4.1: Coupling Control of the Integrated Fenchel Gap -/

/-- Finiteness and Bochner integrability of `fenchelGap φ w.1.1 w.2.2` under `coupledPlan`. -/
theorem integrable_fenchelGap_coupledPlan_of_isRestrictedBrenierPair {d : ℕ} {X Y : Set (Euc d)}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hμ₁ : IsSupportedProbOn Y μ₁) {φ ψ : Euc d → ℝ}
    (hpair : IsRestrictedBrenierPair X Y ρ₀ μ₀ φ ψ) {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) :
    (∀ᵐ w ∂(coupledPlan γ₀ γ₁ β), efenchelGap φ w.1.1 w.2.2 ≠ ⊤) ∧
      Integrable (fun w ↦ fenchelGap φ w.1.1 w.2.2) (coupledPlan γ₀ γ₁ β) := by
  obtain ⟨B, hB⟩ := (hX_cpt.prod hY_cpt).bddAbove_image
    ((((hpair.lipschitzWith_φ hX_cpt hY_cpt).continuous.comp continuous_fst).add
      ((hpair.lipschitzWith_ψ hX_cpt hY_cpt).continuous.comp continuous_snd)).sub
      (continuous_fst.inner continuous_snd)).continuousOn
  exact integrable_fenchelGap_coupledPlan_of_efenchelGap_le (hpair.convexOn_φ hX_cpt hY_cpt)
    hρ₀ hμ₁ hγ₀ hγ₁ hβ ⟨B, fun x hx y hy ↦ (hpair.efenchelGap_φ_le hX_cpt hY_cpt x hy).trans
      (ENNReal.ofReal_le_ofReal (hB ⟨(x, y), ⟨hx, hy⟩, rfl⟩))⟩

/-- **Lemma 4.1 (`\label{lem: direct control on the integral fenchel deficit by coupling}`,
`body.tex:590-610`).** Bound on $\int G_\phi(x_0, y_1)\,d\pi_\beta$. -/
theorem integral_fenchelGap_coupledPlan_le {d : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hpair : IsRestrictedBrenierPair X Y ρ₀ μ₀ φ ψ)
    {γ₀ γ₁ β : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₀ : IsQuadraticOptimalPlan γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) (hβ_opt : ∫ z, ‖z.1 - z.2‖ ∂β = marginalW 1 ρ₀ ρ₁) :
    ∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β) ≤
      |(∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
        setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁ := by
  have _ := hρ₀.isProbabilityMeasure; have _ := hρ₁.isProbabilityMeasure
  have _ := hμ₀.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  let π := coupledPlan γ₀ γ₁ β; have hπ := isCoupling_coupledPlan hγ₀.isCoupling hγ₁ hβ
  have hsupp := isSupportedProbOn_coupledPlan hρ₀ hρ₁ hμ₀ hμ₁ hγ₀.isCoupling hγ₁ hβ
  have hK := (hX_cpt.prod hY_cpt).prod (hX_cpt.prod hY_cpt)
  have hφ := (hpair.lipschitzWith_φ hX_cpt hY_cpt).continuous
  have hψ := (hpair.lipschitzWith_ψ hX_cpt hY_cpt).continuous
  have iφ : Integrable (fun w ↦ φ w.1.1) π :=
    integrable_of_cpt hK hsupp (hφ.comp continuous_fst.fst)
  have iψ : Integrable (fun w ↦ ψ w.2.2) π :=
    integrable_of_cpt hK hsupp (hψ.comp continuous_snd.snd)
  have iin : Integrable (fun w ↦ ⟪w.2.1, w.2.2⟫) π :=
    integrable_of_cpt hK hsupp (continuous_snd.fst.inner continuous_snd.snd)
  have inm : Integrable (fun w ↦ setRadius Y * ‖w.1.1 - w.2.1‖) π :=
    integrable_of_cpt hK hsupp (by fun_prop)
  have hle := integral_mono_ae (integrable_fenchelGap_coupledPlan_of_isRestrictedBrenierPair
    hX_cpt hY_cpt hρ₀ hμ₁ hpair hγ₀.isCoupling hγ₁ hβ).2 (((iφ.add iψ).sub iin).add inm) (by
      filter_upwards [hsupp.ae_mem] with w ⟨_, ⟨_, hy₁⟩⟩
      have hcs : ⟪w.2.1 - w.1.1, w.2.2⟫ ≤ setRadius Y * ‖w.1.1 - w.2.1‖ := by
        refine (real_inner_le_norm _ _).trans ?_; rw [norm_sub_rev, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_le_setRadius hY_cpt.isBounded hy₁) (norm_nonneg _)
      dsimp only [Pi.add_apply, Pi.sub_apply]
      linarith [hpair.fenchelGap_φ_le hX_cpt hY_cpt w.1.1 hy₁,
        inner_sub_left (𝕜 := ℝ) w.2.1 w.1.1 w.2.2])
  have hlin : ∫ w, ((φ w.1.1 + ψ w.2.2 - ⟪w.2.1, w.2.2⟫) + setRadius Y * ‖w.1.1 - w.2.1‖) ∂π =
      (∫ w, φ w.1.1 ∂π + ∫ w, ψ w.2.2 ∂π - ∫ w, ⟪w.2.1, w.2.2⟫ ∂π) +
        setRadius Y * ∫ w, ‖w.1.1 - w.2.1‖ ∂π := by
    have ha := integral_add ((iφ.add iψ).sub iin) inm; have hb := integral_sub (iφ.add iψ) iin
    have hc := integral_add iφ iψ; have hd := integral_const_mul (setRadius Y)
      (fun w : (Euc d × Euc d) × Euc d × Euc d ↦ ‖w.1.1 - w.2.1‖) (μ := π)
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb hc; linarith
  have hle' := hle.trans_eq hlin
  rw [(hπ.integral_comp_fst (f := fun z : Euc d × Euc d ↦ φ z.1)
        (hφ.comp continuous_fst).aestronglyMeasurable).trans
        (hγ₀.isCoupling.integral_comp_fst hφ.aestronglyMeasurable),
      (hπ.integral_comp_snd (f := fun z : Euc d × Euc d ↦ ψ z.2)
        (hψ.comp continuous_snd).aestronglyMeasurable).trans
        (hγ₁.integral_comp_snd hψ.aestronglyMeasurable),
      hπ.integral_comp_snd (f := fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫)
        (continuous_fst.inner continuous_snd).aestronglyMeasurable,
      show ∫ w, ‖w.1.1 - w.2.1‖ ∂π = marginalW 1 ρ₀ ρ₁ by
        rw [← hβ_opt, ← map_fst_fst_coupledPlan hγ₀.isCoupling hγ₁ hβ]
        exact (integral_map (measurable_fst.fst.prodMk measurable_snd.fst).aemeasurable
          (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable).symm] at hle'
  have hkr := abs_integral_sub_integral_le_mul_marginalW_one (hpair.lipschitzWith_ψ hX_cpt hY_cpt)
    (hμ₁.hasFiniteMoment hY_cpt.isBounded 1) (hμ₀.hasFiniteMoment hY_cpt.isBounded 1)
  rw [Real.coe_toNNReal _ (setRadius_nonneg X), marginalW_comm 1 μ₁ μ₀] at hkr
  linarith [hpair.dual_eq γ₀ hγ₀, le_abs_self (∫ y, ψ y ∂μ₁ - ∫ y, ψ y ∂μ₀),
    le_abs_self ((∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁)]

private lemma coupledPlan_snd_sub_rpow_le_osc {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (Euc d)} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) {R K θ : ℝ} (hR : 0 < R)
    (hK : 0 ≤ K) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {ρ_tilde ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    [IsFiniteMeasure ρ_tilde] (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ β : Measure (Euc d × Euc d)} (hγ₀ : IsQuadraticOptimalPlan γ₀ ρ₀ μ₀)
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) (hβ : TauCeti.IsCoupling β ρ₀ ρ₁)
    (hβ_opt : ∫ z, ‖z.1 - z.2‖ ∂β = marginalW 1 ρ₀ ρ₁) {B : ℝ}
    (hB_ge : |(∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
      setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁ ≤ B)
    (hosc : ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ →
      TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) Set.univ ⊆
        convexHull ℝ Y →
      ∀ t : ℝ, 0 ≤ t → ∫ x, subgradOsc φ t x ∂ρ_tilde ≤ K * Metric.diam Y * (t / R) ^ θ)
    (α : Measure (Euc d × Euc d)) (hα : TauCeti.IsCoupling α ρ_tilde ρ₀) {η : ℝ} (hη : 0 ≤ η) :
    ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) ≤
      Metric.diam Y ^ (q - θ / (1 + θ)) * (1 + K) * R ^ (-θ / (1 + θ)) * B ^ (θ / (1 + θ)) +
        (Metric.diam Y ^ q * K * (η / R) ^ θ +
          Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖}) := by
  have _ := hρ₀.isProbabilityMeasure; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hB_nn : 0 ≤ B := (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (setRadius_nonneg Y)
    (marginalW_nonneg 1 ρ₀ ρ₁))) (mul_nonneg (setRadius_nonneg X) (marginalW_nonneg 1 μ₀ μ₁))).trans
    hB_ge
  rcases Metric.diam_nonneg (s := Y).eq_or_lt with hDY0 | hDY_pos
  · have hsupp := isSupportedProbOn_coupledPlan hρ₀ hρ₁ hμ₀ hμ₁ hγ₀.isCoupling hγ₁ hβ
    rw [integral_eq_zero_of_ae (hsupp.ae_mem.mono fun w ⟨⟨_, hy₀⟩, ⟨_, hy₁⟩⟩ ↦ by
      have hd0 := (dist_eq_norm w.1.2 w.2.2 ▸
        Metric.dist_le_diam_of_mem hY_cpt.isBounded hy₀ hy₁).trans_eq hDY0.symm
      simp [le_antisymm hd0 (norm_nonneg _), Real.zero_rpow hq_pos.ne']), ← hDY0]
    have hα_nn : 0 ≤ α.real {p | η < ‖p.1 - p.2‖} := measureReal_nonneg; positivity
  · let Y' := convexHull ℝ Y; have hY'_cpt : IsCompact Y' := hY_cpt.convexHull
    have hμ₀' := hμ₀.mono (subset_convexHull ℝ Y); have hμ₁' := hμ₁.mono (subset_convexHull ℝ Y)
    obtain ⟨φ, ψ, hpair⟩ := exists_isRestrictedBrenierPair hX_cpt hY'_cpt hρ₀ hμ₀'
    have hφ_conv := hpair.convexOn_φ hX_cpt hY'_cpt
    have hsub := hpair.subgradientImage_φ_subset hX_cpt hY'_cpt hμ₀'.nonempty
      (convex_convexHull ℝ Y)
    have hγ₀_sub := (hpair.support_subset_subdifferential_of_isQuadraticOptimalPlan
      hX_cpt hY'_cpt hρ₀ hμ₀' hγ₀).2.2
    obtain ⟨hfin, hint⟩ := integrable_fenchelGap_coupledPlan_of_isRestrictedBrenierPair
      hX_cpt hY'_cpt hρ₀ hμ₁' hpair hγ₀.isCoupling hγ₁ hβ
    have hRY' : setRadius Y' = setRadius Y := le_antisymm ((setRadius_le_iff hY'_cpt.isBounded
      (setRadius_nonneg Y)).2 fun _ hx ↦ mem_closedBall_zero_iff.mp (convexHull_min (fun _ hy ↦
      mem_closedBall_zero_iff.mpr (norm_le_setRadius hY_cpt.isBounded hy))
      (convex_closedBall 0 (setRadius Y)) hx)) (setRadius_mono (subset_convexHull ℝ Y)
      hY'_cpt.isBounded)
    have hΔ_le : ∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β) ≤ B :=
      (integral_fenchelGap_coupledPlan_le hX_cpt hY'_cpt hρ₀ hρ₁ hμ₀' hμ₁'
        hpair hγ₀ hγ₁ hβ hβ_opt).trans (by rw [hRY']; exact hB_ge)
    have hDY_mul : Metric.diam Y ^ (q - 1) * Metric.diam Y = Metric.diam Y ^ q := by
      rw [← Real.rpow_add_one hDY_pos.ne', sub_add_cancel]
    have hI {s : ℝ} (hs : 0 < s) : ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) -
        (Metric.diam Y ^ q * K * (η / R) ^ θ + Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖}) ≤
        Metric.diam Y ^ q * K * (s / R) ^ θ + Metric.diam Y ^ (q - 1) * (B / s) := by
      have h1 := integral_coupledPlan_le_of_fenchelGap hq hY'_cpt.isBounded hφ_conv hsub hμ₁'
        hγ₀.isCoupling hγ₁ hγ₀_sub hα hβ hs η hfin hint; rw [convexHull_diam] at h1
      have h2 := (hosc φ hφ_conv hsub (s + η) (add_nonneg hs.le hη)).trans
        (mul_le_mul_of_nonneg_left ((add_div s η R) ▸
          Real.rpow_add_le_add_rpow (by positivity) (by positivity) hθ.le hθ1) (by positivity))
      have hreg := (mul_le_mul_of_nonneg_left h2 (by positivity :
        0 ≤ Metric.diam Y ^ (q - 1))).trans_eq (show _ = Metric.diam Y ^ q * K * (s / R) ^ θ +
          Metric.diam Y ^ q * K * (η / R) ^ θ by rw [← hDY_mul]; ring)
      have hgap := (mul_le_mul_of_nonneg_left hΔ_le (by positivity :
        0 ≤ Metric.diam Y ^ (q - 1) / s)).trans_eq (by ring :
          Metric.diam Y ^ (q - 1) / s * B = Metric.diam Y ^ (q - 1) * (B / s))
      linarith
    refine sub_le_iff_le_add.mp ?_
    rcases ((integral_nonneg fun w ↦ fenchelGap_nonneg φ w.1.1 w.2.2).trans hΔ_le).eq_or_lt
        with hB0 | hB_pos
    · rw [← hB0, Real.zero_rpow (by positivity), mul_zero]
      have ht : Tendsto (fun n : ℕ ↦ Metric.diam Y ^ q * K * ((1 / ((n : ℝ) + 1)) / R) ^ θ)
          atTop (𝓝 0) := by
        simpa [Real.zero_rpow hθ.ne'] using (((Real.continuousAt_rpow_const 0 θ (Or.inr
          hθ.le)).tendsto.comp (by simpa [zero_div] using
          tendsto_one_div_add_atTop_nhds_zero_nat.div_const R)).const_mul _)
      exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ by
        simpa [← hB0, zero_div, mul_zero, add_zero] using hI (show 0 < 1 / ((n : ℝ) + 1) by
          positivity))
    · obtain ⟨hs, hsR, hBs⟩ := rpow_balance_eta_ids (div_pos hB_pos hDY_pos) hR zero_lt_one hθ
      simp only [one_mul, Real.rpow_one] at hs hsR hBs; have hbd := hI hs
      rw [show Metric.diam Y ^ (q - 1) * (B / (B / Metric.diam Y * R ^ θ) ^ (1 / (1 + θ))) =
          Metric.diam Y ^ q * (B / Metric.diam Y / (B / Metric.diam Y * R ^ θ) ^ (1 / (1 + θ))) by
          rw [← hDY_mul]; field_simp, hsR, hBs, Real.div_rpow hB_pos.le hDY_pos.le] at hbd
      exact hbd.trans_eq (by rw [show Metric.diam Y ^ (q - θ / (1 + θ)) = Metric.diam Y ^ q *
        (Metric.diam Y ^ (θ / (1 + θ)))⁻¹ by rw [← Real.rpow_neg hDY_pos.le,
        ← Real.rpow_add hDY_pos, ← sub_eq_add_neg], neg_div]; ring)

/-! ### 3. Theorem 4.2: Quantitative Plan Coercivity for Arbitrary Marginals -/

/-- Explicit constant $C$ in Theorem 4.2. -/
def arbMarginalCoercivityConst (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (Metric.diam X ^ (q - 1 + 1 / (1 + θ)) * setRadius Y ^ (-θ / (1 + θ)) +
    Metric.diam Y ^ (q - θ / (1 + θ)) *
      (1 + quantRegConst d * M * setRadius X ^ ((d : ℝ) - 1 + θ)) *
      setRadius X ^ (-θ / (1 + θ))) ^ (1 / q)

/-- Definitional unfolding of `arbMarginalCoercivityConst`. -/
theorem arbMarginalCoercivityConst_def (d : ℕ) (M θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    arbMarginalCoercivityConst d M θ q X Y = (Metric.diam X ^ (q - 1 + 1 / (1 + θ)) *
      setRadius Y ^ (-θ / (1 + θ)) + Metric.diam Y ^ (q - θ / (1 + θ)) * (1 + quantRegConst d *
        M * setRadius X ^ ((d : ℝ) - 1 + θ)) * setRadius X ^ (-θ / (1 + θ))) ^ (1 / q) := by rfl

/-- Nonnegativity of `arbMarginalCoercivityConst` for $M \ge 0$. -/
theorem arbMarginalCoercivityConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ arbMarginalCoercivityConst d M θ q X Y := by
  have _ := Metric.diam_nonneg (s := X); have _ := Metric.diam_nonneg (s := Y)
  have _ := setRadius_nonneg X; have _ := setRadius_nonneg Y
  rw [arbMarginalCoercivityConst]; positivity [quantRegConst_nonneg d]

/-- Strict positivity of `arbMarginalCoercivityConst` when $D_X > 0$, $R_Y > 0$, and $M \ge 0$. -/
theorem arbMarginalCoercivityConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X) (hRY : 0 < setRadius Y) :
    0 < arbMarginalCoercivityConst d M θ q X Y := by
  have _ := Metric.diam_nonneg (s := Y); have _ := setRadius_nonneg X
  rw [arbMarginalCoercivityConst]; exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg
    (mul_pos (Real.rpow_pos_of_pos hDX _) (Real.rpow_pos_of_pos hRY _))
    (by positivity [quantRegConst_nonneg d])) _

/-- Equivalence of `arbMarginalCoercivityConst ^ q` with Theorem 4.2 (`body.tex:618`). -/
theorem arbMarginalCoercivityConst_rpow_eq_paper (d : ℕ) {M θ q : ℝ}
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hq : 0 < q) (hM : 0 ≤ M) (hDY : 0 < Metric.diam Y) :
    arbMarginalCoercivityConst d M θ q X Y ^ q =
      Metric.diam X ^ (q - 1 + 1 / (1 + θ)) * setRadius Y ^ (-θ / (1 + θ)) +
        Metric.diam Y ^ q * (1 + quantRegConst d * M * setRadius X ^ ((d : ℝ) - 1 + θ)) *
          (Metric.diam Y * setRadius X) ^ (-θ / (1 + θ)) := by
  have _ := quantRegConst_nonneg d; have _ := Metric.diam_nonneg (s := X)
  have hRX_nn := setRadius_nonneg X; have _ := setRadius_nonneg Y
  rw [arbMarginalCoercivityConst, rpow_one_div_rpow (by positivity) hq.ne',
    Real.mul_rpow hDY.le hRX_nn, show Metric.diam Y ^ (q - θ / (1 + θ)) =
      Metric.diam Y ^ q * Metric.diam Y ^ (-θ / (1 + θ)) by
        rw [← Real.rpow_add hDY, neg_div, sub_eq_add_neg]]; ring

/-- **Theorem 4.2 (`\label{thrm: coercivity general marginals}`, `body.tex:612-650`).** -/
theorem planW_optimalPlan_le_arbMarginalCoercivity {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    (hRY : 0 < setRadius Y) {M θ : ℝ} {ρ₀ μ₀ ρ₁ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) :
    planW q (optimalPlan ρ₀ μ₀) γ₁ ≤ arbMarginalCoercivityConst d M θ q X Y *
        (|(∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ₀ μ₀)) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
          setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁) ^
        (θ / (q * (1 + θ))) := by
  have hM_pos := hρ₀_reg.M_pos; have hθ_pos := hρ₀_reg.θ_pos
  obtain ⟨_, hRX_pos⟩ := hρ₀_reg.diam_and_setRadius_pos hX_cpt.isBounded (by omega) hρ₀_supp
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hμ₀.isProbabilityMeasure
  have _ := hρ₁.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  let γ₀ := optimalPlan ρ₀ μ₀; have hγ₀ := isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀
  obtain ⟨β, hβ, hβ_int, hβ_opt, -⟩ := exists_optimal_coupling_marginalW (le_refl 1)
    ENNReal.one_ne_top
    (wassersteinEDist_ne_top_of_isSupportedProbOn hX_cpt.isBounded hX_cpt.isBounded hρ₀_supp hρ₁ 1)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hβ_int hβ_opt
  let B := |(∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
    setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁
  have hW₁_nn := marginalW_nonneg 1 ρ₀ ρ₁; have hWμ := marginalW_nonneg 1 μ₀ μ₁
  have hRYW_le : setRadius Y * marginalW 1 ρ₀ ρ₁ ≤ B :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hRX_pos.le hWμ))
  have hB_nn : 0 ≤ B := (mul_nonneg hRY.le hW₁_nn).trans hRYW_le
  have hpartA := ((integral_norm_sub_rpow_le_diam_mul_marginalW_one hq hX_cpt hρ₀_supp hρ₁ hβ
    hβ_int hβ_opt).trans (rpow_one_split_le hθ_pos hRY hW₁_nn (marginalW_le_diam
    hX_cpt.isBounded hρ₀_supp hρ₁ 1))).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg hRY.le hW₁_nn) hRYW_le (by positivity)) (by positivity))
  have hpartB := coupledPlan_snd_sub_rpow_le_osc hq hX_cpt hY_cpt hRX_pos
    (K := quantRegConst d * M * setRadius X ^ ((d : ℝ) - 1 + θ))
    (by positivity [quantRegConst_nonneg d]) hθ_pos hρ₀_reg.θ_le_one hρ₀_supp hρ₁ hμ₀ hμ₁ hγ₀ hγ₁
    hβ hβ_opt (le_refl B) (fun φ hφ hsub t ht ↦ by
      simpa only [Real.rpow_one, convexHull_diam] using integral_subgradOsc_rpow_le_ball hd hφ
        hY_cpt.convexHull.isBounded hsub hRX_pos (hρ₀_supp.mono fun x hx ↦
          mem_closedBall_zero_iff.mpr (norm_le_setRadius hX_cpt.isBounded hx)) hρ₀_reg
        (le_refl 1) ht)
    (TauCeti.graphPlan id ρ₀) (TauCeti.isCoupling_graphPlan HasLaw.id) le_rfl
  rw [zero_div, Real.zero_rpow hθ_pos.ne', mul_zero, measureReal_gt_graphPlan_id_eq_zero le_rfl ρ₀,
    mul_zero, add_zero, add_zero] at hpartB
  have hsum := (planW_rpow_le_coupledPlan hq hX_cpt.isBounded hY_cpt.isBounded hρ₀_supp hρ₁ hμ₀ hμ₁
    hγ₀.isCoupling hγ₁ hβ).2.trans ((add_le_add hpartA hpartB).trans_eq (by ring : _ =
      (Metric.diam X ^ (q - 1 + 1 / (1 + θ)) * setRadius Y ^ (-θ / (1 + θ)) +
        Metric.diam Y ^ (q - θ / (1 + θ)) * (1 + quantRegConst d * M *
          setRadius X ^ ((d : ℝ) - 1 + θ)) * setRadius X ^ (-θ / (1 + θ))) * B ^ (θ / (1 + θ))))
  exact (planW_le_mul_rpow_of_rpow_le hq hθ_pos (planW_nonneg q γ₀ γ₁)
    (by positivity [quantRegConst_nonneg d]) hB_nn hsum).trans_eq
    (by rw [← arbMarginalCoercivityConst_def])

/-! ### 4. Remark 4.3 and the Introduction Coercivity Theorem -/

private lemma integral_norm_sub_sq_eq {d : ℕ} {X Y : Set (Euc d)}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) {ρ μ : Measure (Euc d)}
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : TauCeti.IsCoupling γ ρ μ) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = (∫ x, ‖x‖ ^ 2 ∂ρ + ∫ y, ‖y‖ ^ 2 ∂μ) - 2 * ∫ z, ⟪z.1, z.2⟫ ∂γ := by
  have _ := hρ.isProbabilityMeasure; have hsupp := hρ.prod_of_isCoupling hγ hμ
  have hK := hX_cpt.prod hY_cpt
  have h1 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1‖ ^ 2) γ :=
    integrable_of_cpt hK hsupp (by fun_prop)
  have h2 : Integrable (fun z : Euc d × Euc d ↦ ‖z.2‖ ^ 2) γ :=
    integrable_of_cpt hK hsupp (by fun_prop)
  have h3 : Integrable (fun z : Euc d × Euc d ↦ 2 * ⟪z.1, z.2⟫) γ :=
    integrable_of_cpt hK hsupp (by fun_prop)
  have h0 : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      (∫ z, ‖z.1‖ ^ 2 ∂γ + ∫ z, ‖z.2‖ ^ 2 ∂γ) - 2 * ∫ z, ⟪z.1, z.2⟫ ∂γ := by
    have heq := integral_congr_ae (μ := γ) (.of_forall fun z : Euc d × Euc d ↦
      show ‖z.1 - z.2‖ ^ 2 = (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - 2 * ⟪z.1, z.2⟫ by
        rw [norm_sub_sq_real]; ring)
    have hs := integral_sub (h1.add h2) h3; have ha := integral_add h1 h2
    have hm := integral_const_mul (2 : ℝ) (fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) (μ := γ)
    dsimp only [Pi.add_apply] at hs ha; linarith
  rwa [hγ.integral_comp_fst (f := fun x : Euc d ↦ ‖x‖ ^ 2)
      (continuous_norm.pow 2).aestronglyMeasurable,
    hγ.integral_comp_snd (f := fun y : Euc d ↦ ‖y‖ ^ 2)
      (continuous_norm.pow 2).aestronglyMeasurable] at h0

private lemma lipschitzOnWith_norm_sq {d : ℕ} {S : Set (Euc d)} (hS : Bornology.IsBounded S) :
    LipschitzOnWith (Real.toNNReal (2 * setRadius S)) (fun x ↦ ‖x‖ ^ 2) S := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [Real.coe_toNNReal _ (mul_nonneg zero_le_two (setRadius_nonneg S)), Real.dist_eq, dist_eq_norm,
    show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact mul_le_mul (by linarith [norm_le_setRadius hS hx, norm_le_setRadius hS hy])
    (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity [setRadius_nonneg S])

/-- **Remark 4.3 (`\label{rem: intro coercivity}`, `body.tex:653-664`).** -/
theorem abs_two_mul_integral_inner_sub_le {d : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y) {ρ₀ ρ₁ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) :
    2 * |(∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| ≤
      |(∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₁) - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₀| +
        2 * setRadius X * marginalW 1 ρ₀ ρ₁ + 2 * setRadius Y * marginalW 1 μ₀ μ₁ := by
  have hid₀ := integral_norm_sub_sq_eq hX_cpt hY_cpt hρ₀ hμ₀ hγ₀
  have hid₁ := integral_norm_sub_sq_eq hX_cpt hY_cpt hρ₁ hμ₁ hγ₁
  have hX_kr := abs_integral_sub_integral_le_mul_marginalW_one_of_lipschitzOnWith
    hX_cpt.isBounded (lipschitzOnWith_norm_sq hX_cpt.isBounded) hρ₀ hρ₁
  have hY_kr := abs_integral_sub_integral_le_mul_marginalW_one_of_lipschitzOnWith
    hY_cpt.isBounded (lipschitzOnWith_norm_sq hY_cpt.isBounded) hμ₀ hμ₁
  rw [Real.coe_toNNReal _ (mul_nonneg zero_le_two (setRadius_nonneg X))] at hX_kr
  rw [Real.coe_toNNReal _ (mul_nonneg zero_le_two (setRadius_nonneg Y))] at hY_kr
  calc 2 * |(∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁|
      = |2 * ((∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁)| := by rw [abs_mul]; norm_num
    _ = |((∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₁) - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₀) +
          ((∫ x, ‖x‖ ^ 2 ∂ρ₀) - ∫ x, ‖x‖ ^ 2 ∂ρ₁) +
          ((∫ y, ‖y‖ ^ 2 ∂μ₀) - ∫ y, ‖y‖ ^ 2 ∂μ₁)| := by congr 1; linarith
    _ ≤ _ := (abs_add_three _ _ _).trans (add_le_add (add_le_add le_rfl hX_kr) hY_kr)

/-- Explicit positive constant $C(d, M, X, Y) > 0$ for Introduction Coercivity
(`body.tex:88-95`). -/
def introCoercivityConst (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  max 1 (Metric.diam X) + max 1 (Metric.diam Y) *
    (1 + quantRegConst d * M * max 1 (setRadius X) ^ d) * max 1 (setRadius X + setRadius Y)

/-- Definitional unfolding of `introCoercivityConst`. -/
theorem introCoercivityConst_def (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    introCoercivityConst d M X Y = max 1 (Metric.diam X) + max 1 (Metric.diam Y) *
      (1 + quantRegConst d * M * max 1 (setRadius X) ^ d) *
      max 1 (setRadius X + setRadius Y) := by rfl

/-- Strict positivity $0 < C(d, M, X, Y)$ of `introCoercivityConst` whenever $M \ge 0$. -/
theorem introCoercivityConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 < introCoercivityConst d M X Y := by
  rw [introCoercivityConst]; exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (le_max_left _ _))
    (by positivity [quantRegConst_nonneg d])

/-- **Unconditional Arbitrary-Compact-Set Plan Coercivity (`body.tex:88-95, 653-664`).** -/
theorem planW_le_introCoercivity {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ₀ μ₀ ρ₁ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) :
    planW q γ₁ (optimalPlan ρ₀ μ₀) ≤ introCoercivityConst d M X Y *
        (|(∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₁) - marginalW 2 ρ₀ μ₀ ^ 2| +
          marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (q * (1 + θ))) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have hM_pos := hρ₀_reg.M_pos
  have hθ_pos := hρ₀_reg.θ_pos; have h1θ : 0 < 1 + θ := by linarith
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hμ₀.isProbabilityMeasure
  have _ := hρ₁.isProbabilityMeasure; have _ := hμ₁.isProbabilityMeasure
  let γ₀ := optimalPlan ρ₀ μ₀; have hγ₀ := isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀
  have hγ₀_sq := ((isQuadraticOptimalPlan_iff_integral_eq_marginalW_sq
    (hρ₀_supp.hasFiniteMoment hX_cpt.isBounded 2)
    (hμ₀.hasFiniteMoment hY_cpt.isBounded 2)).mp hγ₀).2
  obtain ⟨β, hβ, hβ_int, hβ_opt, -⟩ := exists_optimal_coupling_marginalW (le_refl 1)
    ENNReal.one_ne_top
    (wassersteinEDist_ne_top_of_isSupportedProbOn hX_cpt.isBounded hX_cpt.isBounded hρ₀_supp hρ₁ 1)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hβ_int hβ_opt
  let G := |(∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₁) - marginalW 2 ρ₀ μ₀ ^ 2| +
    marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁
  have hW₁_nn := marginalW_nonneg 1 ρ₀ ρ₁; have hWμ_nn := marginalW_nonneg 1 μ₀ μ₁
  have hW₁_le_G : marginalW 1 ρ₀ ρ₁ ≤ G :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right hWμ_nn)
  have hG_nn : 0 ≤ G := hW₁_nn.trans hW₁_le_G
  let DX1 := max 1 (Metric.diam X); let DY1 := max 1 (Metric.diam Y)
  let RX1 := max 1 (setRadius X); let L := max 1 (setRadius X + setRadius Y)
  have hRX1 : 1 ≤ RX1 := le_max_left _ _; have hL1 : 1 ≤ L := le_max_left _ _
  have hDY1 : 1 ≤ DY1 := le_max_left _ _
  have hc_nn := mul_nonneg (quantRegConst_nonneg d) hM_pos.le
  let KM := (1 + quantRegConst d * M * RX1 ^ d) * L
  have hKM1 : 1 ≤ KM := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hL1
  have hpartA : ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤ DX1 ^ q * G ^ (θ / (1 + θ)) := by
    have h1 := ((integral_norm_sub_rpow_le_diam_mul_marginalW_one hq hX_cpt hρ₀_supp hρ₁ hβ hβ_int
      hβ_opt).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow Metric.diam_nonneg
      (le_max_right 1 _) (sub_nonneg.mpr hq)) hW₁_nn)).trans (rpow_one_split_le hθ_pos zero_lt_one
      hW₁_nn ((marginalW_le_diam hX_cpt.isBounded hρ₀_supp hρ₁ 1).trans (le_max_right _ _)))
    simp only [Real.one_rpow, one_mul, mul_one] at h1
    exact h1.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _)
      (by linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 1 + θ) h1θ.le]))
      (Real.rpow_le_rpow hW₁_nn hW₁_le_G (by positivity)) (by positivity) (by positivity))
  have hB_ge : |(∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
      setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁ ≤ L * G := by
    have hrem := abs_two_mul_integral_inner_sub_le hX_cpt hY_cpt hρ₀_supp hρ₁ hμ₀ hμ₁
      hγ₀.isCoupling hγ₁; rw [hγ₀_sq] at hrem
    have hG_abs : 0 ≤ |(∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₁) - marginalW 2 ρ₀ μ₀ ^ 2| := abs_nonneg _
    have _ := setRadius_nonneg X; have _ := setRadius_nonneg Y
    nlinarith [le_max_right (1 : ℝ) (setRadius X + setRadius Y)]
  have hpartB : ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) ≤
      (DY1 * KM) ^ q * G ^ (θ / (1 + θ)) := by
    have h0 := coupledPlan_snd_sub_rpow_le_osc hq hX_cpt hY_cpt (zero_lt_one.trans_le hRX1)
      (K := quantRegConst d * M * RX1 ^ ((d : ℝ) - 1 + θ)) (by positivity) hθ_pos
      hρ₀_reg.θ_le_one hρ₀_supp hρ₁ hμ₀ hμ₁ hγ₀ hγ₁ hβ hβ_opt hB_ge (fun φ hφ hsub t ht ↦ by
        simpa only [Real.rpow_one, convexHull_diam] using integral_subgradOsc_rpow_le_ball hd hφ
          hY_cpt.convexHull.isBounded hsub (zero_lt_one.trans_le hRX1) (hρ₀_supp.mono fun x hx ↦
            mem_closedBall_zero_iff.mpr ((norm_le_setRadius hX_cpt.isBounded hx).trans
              (le_max_right _ _))) hρ₀_reg (le_refl 1) ht)
      (TauCeti.graphPlan id ρ₀) (TauCeti.isCoupling_graphPlan HasLaw.id) le_rfl
    rw [zero_div, Real.zero_rpow hθ_pos.ne', mul_zero,
      measureReal_gt_graphPlan_id_eq_zero le_rfl ρ₀, mul_zero, add_zero, add_zero] at h0
    have hθ_le : θ / (1 + θ) ≤ 1 := div_le_one_of_le₀ (by linarith [hρ₀_reg.θ_le_one]) h1θ.le
    have hDY_q : Metric.diam Y ^ (q - θ / (1 + θ)) ≤ DY1 ^ q :=
      (Real.rpow_le_rpow Metric.diam_nonneg (le_max_right 1 _) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hDY1 (by linarith [show 0 ≤ θ / (1 + θ) by positivity]))
    have hRX_p : RX1 ^ ((d : ℝ) - 1 + θ) ≤ RX1 ^ d :=
      (Real.rpow_le_rpow_of_exponent_le hRX1 (by linarith [hρ₀_reg.θ_le_one])).trans_eq
        (Real.rpow_natCast RX1 d)
    have hRX_n : RX1 ^ (-θ / (1 + θ)) ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hRX1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ_pos.le) h1θ.le)).trans_eq
      (Real.rpow_zero RX1)
    have hLG : (L * G) ^ (θ / (1 + θ)) ≤ L * G ^ (θ / (1 + θ)) := by
      rw [Real.mul_rpow (zero_le_one.trans hL1) hG_nn]; exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hL1 hθ_le).trans_eq (Real.rpow_one L)) (by positivity)
    have hKM_q : KM ≤ KM ^ q := by simpa using Real.rpow_le_rpow_of_exponent_le hKM1 hq
    have hbound : Metric.diam Y ^ (q - θ / (1 + θ)) *
          (1 + quantRegConst d * M * RX1 ^ ((d : ℝ) - 1 + θ)) * RX1 ^ (-θ / (1 + θ)) *
          (L * G) ^ (θ / (1 + θ)) ≤ DY1 ^ q * (1 + quantRegConst d * M * RX1 ^ d) * 1 *
          (L * G ^ (θ / (1 + θ))) := by gcongr
    refine h0.trans (hbound.trans ?_)
    rw [mul_one, Real.mul_rpow (zero_le_one.trans hDY1) (zero_le_one.trans hKM1),
      show DY1 ^ q * (1 + quantRegConst d * M * RX1 ^ d) * (L * G ^ (θ / (1 + θ))) =
        DY1 ^ q * KM * G ^ (θ / (1 + θ)) by dsimp [KM]; ring]; gcongr
  have hsum : planW q γ₁ γ₀ ^ q ≤ introCoercivityConst d M X Y ^ q * G ^ (θ / (1 + θ)) := by
    rw [planW_comm hq γ₁ γ₀, show introCoercivityConst d M X Y = DX1 + DY1 * KM by
      dsimp [DX1, DY1, KM, RX1, L, introCoercivityConst]; ring]
    refine (planW_rpow_le_coupledPlan hq hX_cpt.isBounded hY_cpt.isBounded hρ₀_supp hρ₁ hμ₀ hμ₁
      hγ₀.isCoupling hγ₁ hβ).2.trans ((add_le_add hpartA hpartB).trans ?_)
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right
      (Real.add_rpow_le_rpow_add (by positivity) (by positivity) hq) (by positivity)
  have hC_nn := (introCoercivityConst_pos d hM_pos.le X Y).le
  exact (planW_le_mul_rpow_of_rpow_le hq hθ_pos (planW_nonneg q γ₁ γ₀)
    (Real.rpow_nonneg hC_nn q) hG_nn hsum).trans_eq
    (by rw [rpow_mul_one_div hC_nn hq_pos.ne'])

/-- **Introduction Coercivity (`body.tex:88-95`).** Specialization to $q = 2$. -/
theorem planW_two_le_introCoercivity {d : ℕ} (hd : 2 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ₀ μ₀ ρ₁ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) :
    planW 2 γ₁ (optimalPlan ρ₀ μ₀) ≤ introCoercivityConst d M X Y *
        (|(∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ₁) - marginalW 2 ρ₀ μ₀ ^ 2| +
          marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (θ / (2 * (1 + θ))) :=
  planW_le_introCoercivity hd one_le_two hX_cpt hY_cpt hρ₀_supp hρ₀_reg hμ₀ hρ₁ hμ₁ hγ₁

/-! ### 5. Theorem 4.4: Coercivity with Almost Regular Source -/

/-- Suboptimality-gap constant $C_0$ in Theorem 4.4 (`body.tex:686`). -/
def roughCoercivityGapConst (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (Metric.diam Y ^ (q - θ / (1 + θ)) *
    (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
    Metric.diam X ^ (-θ / (1 + θ))) ^ (1 / q)

/-- Definitional unfolding of `roughCoercivityGapConst`. -/
theorem roughCoercivityGapConst_def (d : ℕ) (M θ q : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    roughCoercivityGapConst d M θ q X Y = (Metric.diam Y ^ (q - θ / (1 + θ)) *
      (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
      Metric.diam X ^ (-θ / (1 + θ))) ^ (1 / q) := by rfl

/-- Nonnegativity of `roughCoercivityGapConst` for $M \ge 0$. -/
theorem roughCoercivityGapConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ roughCoercivityGapConst d M θ q X Y := by
  have _ := Metric.diam_nonneg (s := X); have _ := Metric.diam_nonneg (s := Y)
  rw [roughCoercivityGapConst]; positivity [quantRegConst_nonneg d]

/-- Equivalence of `roughCoercivityGapConst ^ q` with $C_0^q$ in Theorem 4.4 (`body.tex:686`). -/
theorem roughCoercivityGapConst_rpow_eq_paper (d : ℕ) {M θ q : ℝ}
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hq : 0 < q) (hM : 0 ≤ M) (hDY : 0 < Metric.diam Y) :
    roughCoercivityGapConst d M θ q X Y ^ q =
      Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
        (Metric.diam Y * Metric.diam X) ^ (-θ / (1 + θ)) := by
  have _ := quantRegConst_nonneg d; have hDX_nn := Metric.diam_nonneg (s := X)
  rw [roughCoercivityGapConst, rpow_one_div_rpow (by positivity) hq.ne',
    Real.mul_rpow hDY.le hDX_nn, show Metric.diam Y ^ (q - θ / (1 + θ)) =
      Metric.diam Y ^ q * Metric.diam Y ^ (-θ / (1 + θ)) by
        rw [← Real.rpow_add hDY, neg_div, sub_eq_add_neg]]; ring

/-- Source-regularity error constant $C_1$ in Theorem 4.4 (`body.tex:470, 686`). -/
def roughCoercivityRegConst (d : ℕ) (M θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam Y * (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1) ^ (1 / q) *
    Metric.diam X ^ (-planExp q r θ)

/-- Definitional unfolding of `roughCoercivityRegConst`. -/
theorem roughCoercivityRegConst_def (d : ℕ) (M θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    roughCoercivityRegConst d M θ q r X Y = Metric.diam Y * (quantRegConst d * M *
      Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1) ^ (1 / q) * Metric.diam X ^ (-planExp q r θ) := by rfl

/-- Nonnegativity of `roughCoercivityRegConst` for $M \ge 0$. -/
theorem roughCoercivityRegConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ roughCoercivityRegConst d M θ q r X Y := by
  have _ := Metric.diam_nonneg (s := X); have _ := Metric.diam_nonneg (s := Y)
  rw [roughCoercivityRegConst]; positivity [quantRegConst_nonneg d]

/-- Strict positivity of `roughCoercivityRegConst` when $D_X > 0$, $D_Y > 0$, and $M \ge 0$. -/
theorem roughCoercivityRegConst_pos (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ) (r : ℝ≥0∞)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X) (hDY : 0 < Metric.diam Y) :
    0 < roughCoercivityRegConst d M θ q r X Y := by
  rw [roughCoercivityRegConst]; positivity [quantRegConst_nonneg d]

/-- **Theorem 4.4 (`\label{thrm: coercivity rough measures}`, `body.tex:673-711`).** -/
theorem planW_le_roughCoercivity {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ_tilde ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_tilde_supp : IsSupportedProbOn X ρ_tilde) (hρ_tilde_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ₀ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ_opt : IsQuadraticOptimalPlan γ₀ ρ μ) (hγ : TauCeti.IsCoupling γ ρ μ) :
    planW q γ₀ γ ≤ roughCoercivityGapConst d M θ q X Y *
        ((∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) - marginalW 2 ρ μ ^ 2) ^ (θ / (q * (1 + θ))) +
      roughCoercivityRegConst d M θ q r X Y * marginalW r ρ ρ_tilde ^ planExp q r θ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have hM_pos := hρ_tilde_reg.M_pos
  have hθ_pos := hρ_tilde_reg.θ_pos; have h1θ : 0 < 1 + θ := by linarith
  have hDX_pos := (hρ_tilde_reg.diam_and_setRadius_pos hX_cpt.isBounded (by omega) hρ_tilde_supp).1
  have _ := hρ_tilde_supp.isProbabilityMeasure; have _ := hρ.isProbabilityMeasure
  have _ := hμ.isProbabilityMeasure; have hρ2 := hρ.hasFiniteMoment hX_cpt.isBounded 2
  have hμ2 := hμ.hasFiniteMoment hY_cpt.isBounded 2
  have hγ₀_sq := ((isQuadraticOptimalPlan_iff_integral_eq_marginalW_sq hρ2 hμ2).mp hγ_opt).2
  have hγ_ge := ((isQuadraticOptimalPlan_iff_forall_integral_le hρ2 hμ2).mp hγ_opt).2 γ hγ
  let G := (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) - marginalW 2 ρ μ ^ 2; let W := marginalW r ρ ρ_tilde
  have hG_nn : 0 ≤ G := sub_nonneg.mpr (hγ₀_sq ▸ hγ_ge)
  have hW_nn : 0 ≤ W := marginalW_nonneg _ _ _
  have hC0_nn := roughCoercivityGapConst_nonneg d hM_pos.le θ q X Y
  have hC1_nn := roughCoercivityRegConst_nonneg d hM_pos.le θ q r X Y
  let β := TauCeti.graphPlan id ρ; have hβ := TauCeti.isCoupling_graphPlan (HasLaw.id (μ := ρ))
  have hβ_opt : ∫ z, ‖z.1 - z.2‖ ∂β = marginalW 1 ρ ρ := by
    simpa [marginalW_self] using integral_norm_sub_rpow_graphPlan_id zero_lt_one ρ
  have hG_ge : |(∫ z, ⟪z.1, z.2⟫ ∂γ₀) - ∫ z, ⟪z.1, z.2⟫ ∂γ| +
      setRadius Y * marginalW 1 ρ ρ + setRadius X * marginalW 1 μ μ ≤ G := by
    have hid₀ := integral_norm_sub_sq_eq hX_cpt hY_cpt hρ hμ hγ_opt.isCoupling
    have hid₁ := integral_norm_sub_sq_eq hX_cpt hY_cpt hρ hμ hγ
    rw [marginalW_self, marginalW_self, mul_zero, mul_zero, add_zero, add_zero,
      abs_of_nonneg (by dsimp [G] at *; linarith)]; dsimp [G]; linarith
  let K := quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)
  have hC0 : roughCoercivityGapConst d M θ q X Y ^ q =
      Metric.diam Y ^ (q - θ / (1 + θ)) * (1 + K) * Metric.diam X ^ (-θ / (1 + θ)) := by
    have _ := quantRegConst_nonneg d; exact rpow_one_div_rpow (by positivity) hq_pos.ne'
  have hC1_q : roughCoercivityRegConst d M θ q r X Y ^ q =
      Metric.diam Y ^ q * (K + 1) * Metric.diam X ^ (-q * planExp q r θ) := by
    have _ := quantRegConst_nonneg d; have _ := Metric.diam_nonneg (s := Y)
    rw [roughCoercivityRegConst, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow Metric.diam_nonneg (by positivity),
      rpow_one_div_rpow (by positivity) hq_pos.ne', ← Real.rpow_mul hDX_pos.le, neg_mul,
      mul_comm (planExp q r θ) q, ← neg_mul]
  have hstep_α (α : Measure (Euc d × Euc d)) (hα : TauCeti.IsCoupling α ρ_tilde ρ) {η : ℝ}
      (hη : 0 ≤ η) : ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ β) ≤
        roughCoercivityGapConst d M θ q X Y ^ q * G ^ (θ / (1 + θ)) +
          (Metric.diam Y ^ q * K * (η / Metric.diam X) ^ θ +
            Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖}) := by
    rw [hC0]; exact coupledPlan_snd_sub_rpow_le_osc hq hX_cpt hY_cpt hDX_pos
      (by positivity [quantRegConst_nonneg d]) hθ_pos hρ_tilde_reg.θ_le_one hρ hρ hμ hμ hγ_opt
      hγ hβ hβ_opt hG_ge (fun φ hφ hsub t ht ↦ by
        simpa only [Real.rpow_one, convexHull_diam] using integral_subgradOsc_rpow_le_diam hd hφ
          hX_cpt.isBounded hY_cpt.convexHull.isBounded hsub hρ_tilde_supp hρ_tilde_reg le_rfl ht)
      α hα hη
  have hfin_r := wassersteinEDist_ne_top_of_isSupportedProbOn hX_cpt.isBounded hX_cpt.isBounded
    hρ_tilde_supp hρ r; have hW_comm : marginalW r ρ_tilde ρ = W := marginalW_comm r ρ_tilde ρ
  have htot : ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ β) ≤
      roughCoercivityGapConst d M θ q X Y ^ q * G ^ (θ / (1 + θ)) +
        roughCoercivityRegConst d M θ q r X Y ^ q * W ^ (q * planExp q r θ) := by
    by_cases hr_top : r = ⊤
    · subst hr_top; obtain ⟨α, hα, -, hnull⟩ := exists_optimal_coupling_marginalW_top hfin_r
      have h1 := hstep_α α hα hW_nn
      rw [show α.real {p | W < ‖p.1 - p.2‖} = 0 by
        rw [← hW_comm, measureReal_def, hnull, ENNReal.toReal_zero], mul_zero, add_zero] at h1
      have hpow : (W / Metric.diam X) ^ θ =
          Metric.diam X ^ (-q * planExp q ⊤ θ) * W ^ (q * planExp q ⊤ θ) := by
        rw [planExp_top, neg_mul, mul_div_cancel₀ _ hq_pos.ne', Real.div_rpow hW_nn hDX_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hDX_pos.le]; ring
      have hK_le : K ≤ K + 1 := le_add_of_nonneg_right zero_le_one
      have _ := Metric.diam_nonneg (s := Y)
      refine h1.trans (add_le_add le_rfl ?_); rw [hC1_q, hpow, ← mul_assoc]; gcongr
    · rcases hW_nn.eq_or_lt with hW0 | hW_pos
      · have hρ_eq : ρ_tilde = ρ := (marginalW_eq_zero_iff (zero_lt_one.trans_le hr).ne'
          hfin_r).mp (hW_comm.trans hW0.symm)
        have h1 := hstep_α (TauCeti.graphPlan id ρ) (by
          rw [hρ_eq]; exact TauCeti.isCoupling_graphPlan HasLaw.id) le_rfl
        rw [zero_div, Real.zero_rpow hθ_pos.ne', mul_zero,
          measureReal_gt_graphPlan_id_eq_zero le_rfl ρ, mul_zero, add_zero, add_zero] at h1
        exact h1.trans (le_add_of_nonneg_right (by positivity))
      · obtain ⟨α, hα, hα_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
          (zero_lt_one.trans_le hr).ne' hr_top ρ_tilde ρ
          ⟨ρ_tilde.prod ρ, TauCeti.isCoupling_prod _ _⟩
        let r₀ := r.toReal
        have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hr_top
        obtain ⟨hη_pos, hη_DX, hW_η⟩ := rpow_balance_eta_ids hW_pos hDX_pos hr₀_pos hθ_pos
        have hmk := measureReal_gt_le_marginalW_div_rpow hr hr_top hfin_r hα_opt hη_pos
        rw [hW_comm] at hmk
        have hq_exp : q * planExp q r θ = r₀ * θ / (r₀ + θ) := by
          rw [planExp_of_ne_top hr_top]; dsimp [r₀]; field_simp [hq_pos.ne']
        have _ := Metric.diam_nonneg (s := Y)
        refine (hstep_α α hα hη_pos.le).trans ((add_le_add le_rfl (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hmk (by positivity)))).trans ?_)
        rw [hη_DX, hW_η, hC1_q, neg_mul, hq_exp]; exact le_of_eq (by ring)
  have hsum := (Real.rpow_le_rpow (Real.rpow_nonneg (planW_nonneg q γ₀ γ) q)
    ((planW_rpow_le_coupledPlan_diag hq hX_cpt.isBounded hY_cpt.isBounded hρ hμ hμ
      hγ_opt.isCoupling hγ).trans htot) (by positivity : 0 ≤ 1 / q)).trans
    (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
      (div_le_one_of_le₀ hq hq_pos.le))
  rwa [rpow_mul_one_div (planW_nonneg q γ₀ γ) hq_pos.ne',
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    rpow_mul_one_div hC0_nn hq_pos.ne', rpow_mul_one_div hC1_nn hq_pos.ne', ← Real.rpow_mul hG_nn,
    ← Real.rpow_mul hW_nn, show θ / (1 + θ) * (1 / q) = θ / (q * (1 + θ)) by
      field_simp [h1θ.ne', hq_pos.ne'], show q * planExp q r θ * (1 / q) = planExp q r θ by
      field_simp [hq_pos.ne']] at hsum

end Papers.arxiv_2609_35574
