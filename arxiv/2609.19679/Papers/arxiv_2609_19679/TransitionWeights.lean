module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs
public import Papers.arxiv_2609_19679.ActionViscosity
public import Papers.arxiv_2609_19679.PathMeasureAction
public import Papers.arxiv_2609_19679.PotentialConstruction
public import Papers.arxiv_2609_19679.StandingViscosity
public import Papers.arxiv_2609_19679.TransitionWeightCounterexample

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Calculus.Gradient

/-!
# Contact HJ Viscosity Solution, Transition Weights, and Gauge Invariance

Formalization of Theorem `\label{thm:contact-ldp}`(i)–(iii), Equations `\label{eq:hj-two-point}`,
`\label{eq:transition-weight}`, `\label{eq:endpoint-density}`, `\label{eq:laplace-N}`, and
Remark `\label{rmk:scaling}` of *Contact Large Deviations of Stochastic Vector Bundles*
(`arXiv:2609.19679v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Contact HJ viscosity solution (`thm:contact-ldp`(i), `eq:hj-two-point`)**:
  `intervalTwoPointAction_ne_top_ne_bot`, `twoPointAction_ne_top_ne_bot`,
  `isTimeDepHJSubsolutionOn_twoPointAction`, `isTimeDepHJSupersolutionOn_twoPointAction`,
  `isTimeDepHJSolutionOn_twoPointAction_of_posDef`,
  `isTimeDepHJSolutionOn_twoPointAction_of_standing` (full constant-rank `0 ≤ rankA ≤ n`
  `StandingAssumptions`, without requiring `PosDef`),
  `isTimeDepHJSolutionOn_controlValueFunction_of_standing`.
- **Transition weights & counterexamples (`thm:contact-ldp`(ii), `eq:laplace-N`)**:
  `twoPointAction_const_eq`, `neg_inv_mul_log_discreteTransitionWeight_const`,
  `tendsto_neg_inv_mul_log_discreteTransitionWeight_const` (exact constant-coefficient
  positive-definite scope where `\label{thm:contact-ldp}`(ii) holds),
  `eq_laplace_N_fixed_t_counterexample` (fixed-`t` refutation of `\label{eq:laplace-N}`);
  see `thm_contact_ldp_ii_variableCoeff_counterexample` in `TransitionWeightCounterexample` for the
  refutation of `\label{thm:contact-ldp}`(ii) for general smooth variable-coefficient
  `StandingAssumptions`.
- **Normalized endpoint density & temporal gauge invariance (`thm:contact-ldp`(iii),
  `rmk:scaling`)**: `endpointDensity_mul_const_left`, `discreteTransitionWeight_add_gauge`,
  `endpointDensity_discreteTransitionWeight_add_gauge`, `intervalTwoPointAction_add_gauge`,
  `endpointDensity_exp_neg_twoPointAction_add_gauge`.

## Source correspondence

- `CLDT-theory-2026-09-14-ver-2.4.tex` (`arXiv:2609.19679v1`), Section 4.2:
  - `\label{thm:contact-ldp}`(i), `\label{eq:hj-two-point}`:
    `isTimeDepHJSubsolutionOn_twoPointAction`, `isTimeDepHJSupersolutionOn_twoPointAction`,
    `isTimeDepHJSolutionOn_twoPointAction_of_posDef`,
    `isTimeDepHJSolutionOn_twoPointAction_of_standing`,
    `isTimeDepHJSolutionOn_controlValueFunction_of_standing`.
  - `\label{thm:contact-ldp}`(ii), `\label{eq:transition-weight}`, `\label{eq:laplace-N}`:
    `twoPointAction_const_eq`, `neg_inv_mul_log_discreteTransitionWeight_const`,
    `tendsto_neg_inv_mul_log_discreteTransitionWeight_const` (constant-coefficient
    positive-definite scope), `eq_laplace_N_fixed_t_counterexample`, and
    `thm_contact_ldp_ii_variableCoeff_counterexample` in `TransitionWeightCounterexample`
    (general smooth variable-coefficient refutation).
  - `\label{thm:contact-ldp}`(iii), `\label{eq:endpoint-density}`, `\label{rmk:scaling}`:
    `endpointDensity_mul_const_left`, `discreteTransitionWeight_add_gauge`,
    `endpointDensity_discreteTransitionWeight_add_gauge`, `intervalTwoPointAction_add_gauge`,
    `endpointDensity_exp_neg_twoPointAction_add_gauge`.

## Formalization notes

- Display `\label{eq:laplace-N}` (`CLDT-theory-2026-09-14-ver-2.4.tex:1105-1109`) asserts that
  `lim_{N → ∞} -(1/t) ln W_t^{(N)}(y₀, y) = (1/t) S_t(y₀, y)` at fixed `t > 0`, whereas the
  Gaussian normalization prefactor contributes `(n / (2 * t)) * ln(2π t) + (1 / (2 * t)) * ln det A`
  which vanishes only as `t → ∞` (`neg_inv_mul_log_discreteTransitionWeight_const`,
  `tendsto_neg_inv_mul_log_discreteTransitionWeight_const`, `eq_laplace_N_fixed_t_counterexample`).
- For general smooth variable-coefficient `StandingAssumptions`, Theorem
  `\label{thm:contact-ldp}`(ii) (`CLDT-theory-2026-09-14-ver-2.4.tex:1055-1058, 1094-1111`) is
  refuted by `thm_contact_ldp_ii_variableCoeff_counterexample` in `TransitionWeightCounterexample`,
  which exhibits a smooth 1-periodic uniformly positive-definite 2D system with a uniform gap
  `≥ 5 / 108` for all `t ≥ 4` and `N ≥ 100 t`. Theorem
  `tendsto_neg_inv_mul_log_discreteTransitionWeight_const` records the sharp constant-coefficient
  positive-definite scope where Theorem `\label{thm:contact-ldp}`(ii) holds.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace Metric
open scoped ENNReal NNReal Matrix Interval

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_range_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) (w : EuclideanSpace ℝ ι) :
    w ∈ LinearMap.range M.toEuclideanLin :=
  ⟨M⁻¹.toEuclideanLin w, by
    simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hM.det_pos.ne'.isUnit]⟩

private lemma straightLine_isAdmissiblePathOn
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hApd : ∀ s z, (A s z).PosDef) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (y₁ y₂ : EuclideanSpace ℝ ι) :
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ y₁ + ((s - t₁) / (t₂ - t₁)) • (y₂ - y₁)
    IsAdmissiblePathOn v A t₁ t₂ y₁ y₂ γ ∧
      ∀ s, HasDerivAt γ ((t₂ - t₁)⁻¹ • (y₂ - y₁)) s := by
  intro γ
  have hcd : ContDiff ℝ 1 γ :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const)
  have hder : ∀ s, HasDerivAt γ ((t₂ - t₁)⁻¹ • (y₂ - y₁)) s := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ (r - t₁) / (t₂ - t₁)) (t₂ - t₁)⁻¹ s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const t₁).mul_const (t₂ - t₁)⁻¹
    simpa [γ, one_smul] using (hd.smul_const (y₂ - y₁)).const_add y₁
  refine ⟨?_, hder⟩
  rw [isAdmissiblePathOn_iff]
  refine ⟨hcd.contDiffOn, ?_, ?_, fun s _ ↦ mem_range_of_posDef (hApd s (γ s)) _⟩
  · simp [γ]
  · simp [γ, div_self (sub_pos.mpr ht).ne']

private lemma stepKernel_eq_of_posDef' {Δt : ℝ} (hΔt : 0 < Δt)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {s : ℝ} {x y : EuclideanSpace ℝ ι} (hA : (A s x).PosDef) :
    stepKernel Δt H₀ v A s x y =
      (2 * Real.pi * Δt) ^ (-(Fintype.card ι : ℝ) / 2) * (A s x).det ^ (-(1 : ℝ) / 2) *
        Real.exp (Δt * H₀ s x - (1 / 2 : ℝ) * Δt⁻¹ *
          ⟪y - x - Δt • v s x, (A s x)⁻¹.toEuclideanLin (y - x - Δt • v s x)⟫_ℝ) := by
  have hrange := mem_range_of_posDef hA (Δt⁻¹ • (y - x) - v s x)
  have hdiff : Δt⁻¹ • (y - x) - v s x = Δt⁻¹ • (y - x - Δt • v s x) := by
    rw [smul_sub Δt⁻¹ (y - x) (Δt • v s x), smul_smul, inv_mul_cancel₀ hΔt.ne', one_smul]
  have hquad : -Δt * ((1 / 2 : ℝ) * ⟪Δt⁻¹ • (y - x) - v s x,
      (A s x).hermitianPseudoInverse.toEuclideanLin (Δt⁻¹ • (y - x) - v s x)⟫_ℝ - H₀ s x) =
      Δt * H₀ s x - (1 / 2 : ℝ) * Δt⁻¹ *
        ⟪y - x - Δt • v s x, (A s x)⁻¹.toEuclideanLin (y - x - Δt • v s x)⟫_ℝ := by
    rw [Matrix.hermitianPseudoInverse_of_posDef hA, hdiff, map_smul, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp [hΔt.ne']; ring
  rw [stepKernel_def, Set.indicator_of_mem hrange, stepNormalization_of_posDef hΔt hA, hquad]

end Helpers

/-! ### Section 1: Viscosity Hamilton–Jacobi Solution (`thm:contact-ldp`(i)) -/

section ViscositySolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finiteness (`≠ ⊤` and `≠ ⊥`) of `intervalTwoPointAction` on nondegenerate intervals
`t₁ < t₂` under continuity, positive definiteness of `A`, and `H₀ ≤ B_H`. -/
theorem intervalTwoPointAction_ne_top_ne_bot
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (y₁ y₂ : EuclideanSpace ℝ ι) :
    intervalTwoPointAction H₀ v A t₁ t₂ y₁ y₂ ≠ ⊤ ∧
      intervalTwoPointAction H₀ v A t₁ t₂ y₁ y₂ ≠ ⊥ := by
  let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ y₁ + ((s - t₁) / (t₂ - t₁)) • (y₂ - y₁)
  have hγ := (straightLine_isAdmissiblePathOn (v := v) hApd ht y₁ y₂).1
  have hle : intervalTwoPointAction H₀ v A t₁ t₂ y₁ y₂ ≤ (pathAction H₀ v A t₁ t₂ γ : EReal) := by
    rw [intervalTwoPointAction_def]; exact sInf_le ⟨γ, hγ, rfl⟩
  have hge := twoPointAction_ge_of_upper_bound hH₀ hv
    (continuous_hermitianPseudoInverse_of_posDef hA hApd) (fun s z ↦ (hApd s z).posSemidef)
    hH₀_ub ht.le y₁ y₂
  refine ⟨fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · rw [htop] at hle; exact not_lt_of_ge hle (EReal.coe_lt_top _)
  · rw [hbot] at hge; exact not_lt_of_ge hge (EReal.bot_lt_coe _)

/-- Finiteness (`≠ ⊤` and `≠ ⊥`) of `twoPointAction` for `t > 0`. -/
theorem twoPointAction_ne_top_ne_bot
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t : ℝ} (ht : 0 < t) (y₀ y : EuclideanSpace ℝ ι) :
    twoPointAction H₀ v A t y₀ y ≠ ⊤ ∧ twoPointAction H₀ v A t y₀ y ≠ ⊥ := by
  rw [twoPointAction_def]
  exact intervalTwoPointAction_ne_top_ne_bot hH₀ hv hA hApd hH₀_ub ht y₀ y

/-- Crandall–Lions **viscosity subsolution** property (`\label{thm:contact-ldp}`(i),
`\label{eq:hj-two-point}`) for `S_t(y₀, y)`. -/
theorem isTimeDepHJSubsolutionOn_twoPointAction
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H) (y₀ : EuclideanSpace ℝ ι) :
    IsTimeDepHJSubsolutionOn (quadContactPotential H₀ v A) (Ioi 0) univ
      (fun t y ↦ (twoPointAction H₀ v A t y₀ y).toReal) := by
  rw [isTimeDepHJSubsolutionOn_iff]
  intro t₀ x₀ φ hφ htouch
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch
  rcases htouch with ⟨ht₀, -, heq, hle⟩
  have ht₀_pos : 0 < t₀ := ht₀
  have hopen : IsOpen ((Ioi (0 : ℝ)) ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
    isOpen_Ioi.prod isOpen_univ
  rw [hopen.nhdsWithin_eq ⟨ht₀, mem_univ x₀⟩] at hle
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.mem_nhds_iff.mp hle
  let p₀ := gradient (φ t₀) x₀
  let w₀ := charVelocity v A t₀ x₀ p₀
  let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ x₀ + (s - t₀) • w₀
  have hγ_cd : ContDiff ℝ 1 γ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hγ_der : ∀ s, HasDerivAt γ w₀ s := fun s ↦ by
    simpa [γ, one_smul] using (((hasDerivAt_id s).sub_const t₀).smul_const w₀).const_add x₀
  have hγ_t₀ : γ t₀ = x₀ := by simp [γ]
  have hAinv := continuous_hermitianPseudoInverse_of_posDef hA hApd
  have hvc_cont := velocityConstraintDensity_continuous hH₀ hv hAinv
  let g : ℝ → ℝ := fun s ↦ velocityConstraintDensity H₀ v A s (γ s) w₀
  have hg_cont : Continuous g := hvc_cont.comp
    ((continuous_id.prodMk hγ_cd.continuous).prodMk continuous_const)
  have h_ineq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h))) / h ≤
        h⁻¹ * ∫ s in (t₀ - h)..t₀, g s := by
    have ht_lt : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < t₀ :=
      nhdsWithin_le_nhds (Iio_mem_nhds ht₀_pos)
    have hpt_ball : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (t₀ - h, γ (t₀ - h)) ∈ Metric.ball (t₀, x₀) δ₁ := by
      have hc : ContinuousAt (fun h : ℝ ↦ (t₀ - h, γ (t₀ - h))) 0 :=
        (continuous_const.sub continuous_id).continuousAt.prodMk
          (hγ_cd.continuous.continuousAt.comp (continuous_const.sub continuous_id).continuousAt)
      have h0 : (t₀ - (0 : ℝ), γ (t₀ - 0)) = (t₀, x₀) := by simp [hγ_t₀]
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (h0 ▸ Metric.ball_mem_nhds (t₀, x₀) hδ₁_pos)
    filter_upwards [self_mem_nhdsWithin, ht_lt, hpt_ball] with h hh hlt_t hb
    have hh_pos : 0 < h := hh
    have hth_pos : 0 < t₀ - h := sub_pos.mpr hlt_t
    have hth_le : t₀ - h ≤ t₀ := by linarith
    have hdp := piecewiseTwoPointAction_dp_eq hH₀ hv hAinv (fun s z ↦ (hApd s z).posSemidef)
      hH₀_ub hth_pos.le hth_le y₀ x₀
    have hdp_le : twoPointAction H₀ v A t₀ y₀ x₀ ≤
        twoPointAction H₀ v A (t₀ - h) y₀ (γ (t₀ - h)) +
          intervalTwoPointAction H₀ v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ := by
      rw [twoPointAction_def, twoPointAction_eq_piecewiseTwoPointAction_of_posDef hH₀ hv hA hApd
          ht₀_pos.le, hdp]
      refine (iInf_le _ (γ (t₀ - h))).trans_eq ?_
      rw [← twoPointAction_eq_piecewiseTwoPointAction_of_posDef hH₀ hv hA hApd hth_pos.le,
        ← twoPointAction_eq_piecewiseTwoPointAction_of_posDef hH₀ hv hA hApd hth_le,
        twoPointAction_def]
    have hγ_adm : IsAdmissiblePathOn v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ γ := by
      rw [isAdmissiblePathOn_iff]
      refine ⟨hγ_cd.contDiffOn, rfl, hγ_t₀, fun s _ ↦ ?_⟩
      rw [(hγ_der s).deriv]; exact mem_range_of_posDef (hApd s (γ s)) _
    have hseg_le : intervalTwoPointAction H₀ v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ ≤
        (pathAction H₀ v A (t₀ - h) t₀ γ : EReal) := by
      rw [intervalTwoPointAction_def]; exact sInf_le ⟨γ, hγ_adm, rfl⟩
    have hfin1 := twoPointAction_ne_top_ne_bot hH₀ hv hA hApd hH₀_ub ht₀_pos y₀ x₀
    have hfin2 := twoPointAction_ne_top_ne_bot hH₀ hv hA hApd hH₀_ub hth_pos y₀ (γ (t₀ - h))
    have hreal := EReal.toReal_le_toReal (hdp_le.trans (add_le_add le_rfl hseg_le)) hfin1.2
      (EReal.add_ne_top hfin2.1 (EReal.coe_ne_top _))
    rw [EReal.toReal_add hfin2.1 hfin2.2 (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe] at hreal
    have htouch_pt : (twoPointAction H₀ v A (t₀ - h) y₀ (γ (t₀ - h))).toReal ≤
        φ (t₀ - h) (γ (t₀ - h)) := hball hb
    have hact_eq : pathAction H₀ v A (t₀ - h) t₀ γ = ∫ s in (t₀ - h)..t₀, g s := by
      rw [pathAction_def]
      exact intervalIntegral.integral_congr_ae
        (.of_forall fun s _ ↦ by dsimp only [g]; rw [(hγ_der s).deriv])
    have hsub : φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h)) ≤ ∫ s in (t₀ - h)..t₀, g s := by
      linarith [heq, hreal, htouch_pt, hact_eq]
    rw [div_eq_mul_inv, mul_comm _ h⁻¹]
    exact mul_le_mul_of_nonneg_left hsub (inv_pos.mpr hh_pos).le
  have hlim_lhs : Tendsto (fun h : ℝ ↦ (φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h))) / h)
      (𝓝[>] 0) (𝓝 (deriv (fun s ↦ φ s x₀) t₀ + ⟪w₀, p₀⟫_ℝ)) := by
    have hd_split := (deriv_time_and_gradient_of_contDiffAt hφ).2.2.self_of_nhds
    have hcurve : HasDerivAt (fun h : ℝ ↦ φ (t₀ - h) (γ (t₀ - h)))
        (-(deriv (fun s ↦ φ s x₀) t₀ + ⟪w₀, p₀⟫_ℝ)) 0 := by
      have harg : HasDerivAt (fun h : ℝ ↦ (t₀ - h, γ (t₀ - h))) (-1, -w₀) 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ t₀ - h) (-1) 0 := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id (0 : ℝ)).neg.const_add t₀
        have hγ0 : HasDerivAt γ w₀ (t₀ - 0) := by simpa using hγ_der t₀
        have h2 : HasDerivAt (fun h : ℝ ↦ γ (t₀ - h)) (-w₀) 0 := by
          simpa [Function.comp_def, mul_neg, neg_smul] using hγ0.scomp (0 : ℝ) h1
        exact h1.prodMk h2
      have hφ0 : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
          (t₀ - 0, γ (t₀ - 0)) := by
        simpa [hγ_t₀] using (hφ.differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasDerivAt (fun h : ℝ ↦ φ (t₀ - h) (γ (t₀ - h)))
          (fderiv ℝ (Function.uncurry φ) (t₀, x₀) (-1, -w₀)) 0 := by
        simpa [Function.comp_def] using hφ0.comp_hasDerivAt (0 : ℝ) harg
      refine hcomp.congr_deriv ?_
      have hneg : ((-1 : ℝ), -w₀) = -((1 : ℝ), w₀) := by ext <;> simp
      rw [hneg, map_neg, hd_split.2 w₀]
    have hslope := hasDerivAt_iff_tendsto_slope.mp hcurve
    have heq_f : (fun h : ℝ ↦ (φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h))) / h) =
        fun h ↦ -slope (fun r ↦ φ (t₀ - r) (γ (t₀ - r))) 0 h := funext fun h ↦ by
      simp only [slope, sub_zero, hγ_t₀, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv]; ring
    rw [heq_f]
    simpa using (hslope.mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).neg
  have hlim_rhs : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ s in (t₀ - h)..t₀, g s)
      (𝓝[>] 0) (𝓝 (g t₀)) := by
    let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
    have hG_der : HasDerivAt G (g t₀) t₀ :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t₀)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hG_back : HasDerivAt (fun h : ℝ ↦ G t₀ - G (t₀ - h)) (g t₀) 0 := by
      have hsub : HasDerivAt (fun h : ℝ ↦ t₀ - h) (-1) 0 := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id (0 : ℝ)).neg.const_add t₀
      have hG0 : HasDerivAt G (g t₀) (t₀ - 0) := by simpa using hG_der
      have h1 : HasDerivAt (fun h : ℝ ↦ G (t₀ - h)) (-g t₀) 0 := by
        simpa [Function.comp_def] using hG0.comp (0 : ℝ) hsub
      simpa [sub_eq_add_neg] using h1.neg.const_add (G t₀)
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hG_back).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul, G]
    rw [intervalIntegral.integral_interval_sub_left (hg_cont.intervalIntegrable 0 t₀)
      (hg_cont.intervalIntegrable 0 (t₀ - h))]
    ring
  have hlim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs h_ineq
  have hleg := (velocityConstraintDensity_legendre_eq H₀ v A (hApd t₀ x₀).posSemidef
    (p := p₀)).2
  have hg_eq : g t₀ = velocityConstraintDensity H₀ v A t₀ x₀ w₀ := by simp [g, hγ_t₀]
  linarith

private lemma stay_in_closedBall_of_near_inf
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t₀ r₀ B_v c_max h : ℝ} (ht₀_pos : 0 < t₀) (hr₀_pos : 0 < r₀)
    (hBv_nn : 0 ≤ B_v) (hc_max_pos : 0 < c_max) (hh_pos : 0 < h) (hh_le1 : h ≤ 1)
    (hth_pos : 0 < t₀ - h) (hh_le_Bv : h * B_v ≤ r₀ / 2)
    {y₀ x₀ : EuclideanSpace ℝ ι}
    (hBv : ∀ p ∈ Icc (t₀ - h) t₀ ×ˢ closedBall x₀ r₀, ‖v p.1 p.2‖ ≤ B_v)
    (hAc : ∀ p ∈ Icc (t₀ - h) t₀ ×ˢ closedBall x₀ r₀, ∀ w : EuclideanSpace ℝ ι,
      ⟪w, (A p.1 p.2).toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2)
    {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : ContDiffOn ℝ 1 γ (uIcc 0 t₀) ∧ γ 0 = y₀ ∧ γ t₀ = x₀ ∧
      ∀ s ∈ Icc 0 t₀, deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin)
    (hact_bound : pathAction H₀ v A 0 t₀ γ < r₀ ^ 2 / (8 * c_max * h) - (t₀ + 1) * max B_H 0) :
    ∀ s ∈ Icc (t₀ - h) t₀, γ s ∈ closedBall x₀ r₀ := by
  have hAinv := continuous_hermitianPseudoInverse_of_posDef hA hApd
  by_contra hnot
  push Not at hnot
  obtain ⟨s₁, hs₁, hs₁_out⟩ := hnot
  rw [mem_closedBall, dist_eq_norm, not_le] at hs₁_out
  let S_exit : Set ℝ := {s ∈ Icc (t₀ - h) t₀ | r₀ ≤ ‖γ s - x₀‖}
  have hS_closed : IsClosed S_exit :=
    (hγ.1.continuousOn.mono (by
      rw [uIcc_of_le ht₀_pos.le]
      exact Set.Icc_subset_Icc_left hth_pos.le)).sub continuousOn_const |>.norm
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S_exit.Nonempty := ⟨s₁, hs₁, hs₁_out.le⟩
  have hS_bdd : BddAbove S_exit := ⟨t₀, fun s hs ↦ hs.1.2⟩
  let sStar : ℝ := sSup S_exit
  have hsStar_mem : sStar ∈ S_exit := hS_closed.csSup_mem hS_ne hS_bdd
  have hsStar_lt : sStar < t₀ := lt_of_le_of_ne hsStar_mem.1.2 fun heq_t ↦ by
    have h0 := hsStar_mem.2
    rw [heq_t, hγ.2.2.1, sub_self, norm_zero] at h0
    linarith [hr₀_pos, h0]
  have hsStar_in : ∀ τ ∈ Icc sStar t₀, γ τ ∈ closedBall x₀ r₀ := fun τ hτ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    by_cases hτ_eq : τ = sStar
    · subst hτ_eq
      have hlim : Tendsto (fun r ↦ ‖γ r - x₀‖) (𝓝[Ioo sStar t₀] sStar)
          (𝓝 ‖γ sStar - x₀‖) := by
        have hsub : ContinuousOn (fun r ↦ ‖γ r - x₀‖) (Icc sStar t₀) :=
          ((hγ.1.continuousOn.mono (by
            rw [uIcc_of_le ht₀_pos.le]
            exact Set.Icc_subset_Icc_left (hth_pos.le.trans hsStar_mem.1.1))).sub
            continuousOn_const).norm
        exact (hsub sStar ⟨le_rfl, hsStar_lt.le⟩).mono_left
          (nhdsWithin_mono sStar fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
      have hle_oo : ∀ᶠ r in 𝓝[Ioo sStar t₀] sStar, ‖γ r - x₀‖ ≤ r₀ := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        by_contra hgt; push Not at hgt
        have hr_mem : r ∈ S_exit := ⟨⟨hsStar_mem.1.1.trans hr.1.le, hr.2.le⟩, hgt.le⟩
        exact not_le_of_gt hr.1 (le_csSup hS_bdd hr_mem)
      have := left_nhdsWithin_Ioo_neBot hsStar_lt
      exact le_of_tendsto hlim hle_oo
    · by_cases hτ_t : τ = t₀
      · subst hτ_t; rw [hγ.2.2.1, sub_self, norm_zero]; exact hr₀_pos.le
      · have hτ_oo : τ ∈ Ioo sStar t₀ :=
          ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ_eq), lt_of_le_of_ne hτ.2 hτ_t⟩
        by_contra hgt; push Not at hgt
        have hτ_mem : τ ∈ S_exit := ⟨⟨hsStar_mem.1.1.trans hτ_oo.1.le, hτ_oo.2.le⟩, hgt.le⟩
        exact not_le_of_gt hτ_oo.1 (le_csSup hS_bdd hτ_mem)
  let d : ℝ → EuclideanSpace ℝ ι := fun s ↦ fderivWithin ℝ γ (Icc 0 t₀) s 1
  have hcd0 : ContDiffOn ℝ 1 γ (Icc 0 t₀) := by simpa [uIcc_of_le ht₀_pos.le] using hγ.1
  have hd_cont : ContinuousOn d (Icc 0 t₀) :=
    (hcd0.continuousOn_fderivWithin (uniqueDiffOn_Icc ht₀_pos) le_rfl).clm_apply
      continuousOn_const
  have hd_int : IntervalIntegrable d volume sStar t₀ :=
    (hd_cont.mono (Set.Icc_subset_Icc_left
      (hth_pos.le.trans hsStar_mem.1.1))).intervalIntegrable_of_Icc hsStar_lt.le
  have hd_der : ∀ s ∈ Ioo sStar t₀, HasDerivAt γ (d s) s := fun s hs ↦ by
    have hnhds : Icc 0 t₀ ∈ 𝓝 s :=
      Icc_mem_nhds ((hth_pos.le.trans hsStar_mem.1.1).trans_lt hs.1) hs.2
    have hda := ((hcd0 s ⟨(hth_pos.le.trans hsStar_mem.1.1).trans hs.1.le,
      hs.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt hnhds
    have hdeq : d s = deriv γ s := by dsimp only [d]; rw [deriv, fderivWithin_of_mem_nhds hnhds]
    exact hdeq ▸ hda.hasDerivAt
  have hftc : ∫ s in sStar..t₀, d s = γ t₀ - γ sStar :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsStar_lt.le
      (hcd0.continuousOn.mono (Set.Icc_subset_Icc_left (hth_pos.le.trans hsStar_mem.1.1)))
      hd_der hd_int
  have hr_norm : r₀ ≤ ‖∫ s in sStar..t₀, d s‖ := by
    rw [hftc, hγ.2.2.1, norm_sub_rev]; exact hsStar_mem.2
  have hK_seg : ∀ s ∈ Icc sStar t₀, (s, γ s) ∈ Icc (t₀ - h) t₀ ×ˢ closedBall x₀ r₀ :=
    fun s hs ↦ ⟨⟨hsStar_mem.1.1.trans hs.1, hs.2⟩, hsStar_in s hs⟩
  have hv_int : IntervalIntegrable (fun s ↦ v s (γ s)) volume sStar t₀ :=
    (hv.comp_continuousOn (continuousOn_id.prodMk (hcd0.continuousOn.mono
      (Set.Icc_subset_Icc_left (hth_pos.le.trans hsStar_mem.1.1))))).intervalIntegrable_of_Icc
      hsStar_lt.le
  have hnm_int : IntervalIntegrable (fun s ↦ ‖d s - v s (γ s)‖) volume sStar t₀ :=
    ((hd_cont.mono (Set.Icc_subset_Icc_left (hth_pos.le.trans hsStar_mem.1.1))).sub
      (hv.comp_continuousOn (continuousOn_id.prodMk (hcd0.continuousOn.mono
        (Set.Icc_subset_Icc_left
          (hth_pos.le.trans hsStar_mem.1.1)))))).norm.intervalIntegrable_of_Icc hsStar_lt.le
  have hnm2_int : IntervalIntegrable (fun s ↦ ‖d s - v s (γ s)‖ ^ 2) volume sStar t₀ :=
    ((((hd_cont.mono (Set.Icc_subset_Icc_left (hth_pos.le.trans hsStar_mem.1.1))).sub
      (hv.comp_continuousOn (continuousOn_id.prodMk (hcd0.continuousOn.mono
        (Set.Icc_subset_Icc_left (hth_pos.le.trans hsStar_mem.1.1)))))).norm).pow
      2).intervalIntegrable_of_Icc hsStar_lt.le
  have htri : r₀ ≤ (∫ s in sStar..t₀, ‖d s - v s (γ s)‖) + (t₀ - sStar) * B_v := by
    have h1 : ‖∫ s in sStar..t₀, d s‖ ≤ ∫ s in sStar..t₀, ‖d s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hsStar_lt.le
    have h2 : ∫ s in sStar..t₀, ‖d s‖ ≤ ∫ s in sStar..t₀, (‖d s - v s (γ s)‖ + ‖v s (γ s)‖) := by
      refine intervalIntegral.integral_mono_on hsStar_lt.le
        ((hd_cont.mono (Set.Icc_subset_Icc_left (hth_pos.le.trans
          hsStar_mem.1.1))).norm.intervalIntegrable_of_Icc hsStar_lt.le)
        (hnm_int.add hv_int.norm) fun s _ ↦ ?_
      calc ‖d s‖ = ‖(d s - v s (γ s)) + v s (γ s)‖ := by congr 1; abel
        _ ≤ ‖d s - v s (γ s)‖ + ‖v s (γ s)‖ := norm_add_le _ _
    have h3 : ∫ s in sStar..t₀, ‖v s (γ s)‖ ≤ (t₀ - sStar) * B_v := by
      have hc : (t₀ - sStar) * B_v = ∫ _ in sStar..t₀, B_v := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hc]
      exact intervalIntegral.integral_mono_on hsStar_lt.le hv_int.norm intervalIntegrable_const
        fun s hs ↦ hBv (s, γ s) (hK_seg s hs)
    rw [intervalIntegral.integral_add hnm_int hv_int.norm] at h2
    linarith [hr_norm, h1, h2, h3]
  have hdt_le : t₀ - sStar ≤ h := by linarith [hsStar_mem.1.1]
  have hhalf : r₀ / 2 ≤ ∫ s in sStar..t₀, ‖d s - v s (γ s)‖ := by
    have htb : (t₀ - sStar) * B_v ≤ h * B_v := mul_le_mul_of_nonneg_right hdt_le hBv_nn
    linarith [htri, htb, hh_le_Bv]
  have hcs := sq_integral_le_mul_integral_sq hsStar_lt.le hnm_int hnm2_int
  have hint_vc : IntervalIntegrable (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (d s))
      volume sStar t₀ :=
    (velocityConstraintDensity_continuous hH₀ hv hAinv |>.comp_continuousOn
      ((continuousOn_id.prodMk (hcd0.continuousOn.mono (Set.Icc_subset_Icc_left
        (hth_pos.le.trans hsStar_mem.1.1)))).prodMk (hd_cont.mono (Set.Icc_subset_Icc_left
          (hth_pos.le.trans hsStar_mem.1.1))))).intervalIntegrable_of_Icc hsStar_lt.le
  have hquad_le : ∫ s in sStar..t₀, ‖d s - v s (γ s)‖ ^ 2 ≤
      2 * c_max * (pathAction H₀ v A sStar t₀ γ + h * max B_H 0) := by
    have hpt : ∀ s ∈ Icc sStar t₀, ‖d s - v s (γ s)‖ ^ 2 ≤
        2 * c_max * (velocityConstraintDensity H₀ v A s (γ s) (d s) + max B_H 0) := fun s hs ↦ by
      have hrg := mem_range_of_posDef (hApd s (γ s)) (d s - v s (γ s))
      have hig := inner_hermitianPseudoInverse_range_ge (hApd s (γ s)).posSemidef
        (hAc (s, γ s) (hK_seg s hs)) hrg
      have hvc := velocityConstraintDensity_apply H₀ v A s (γ s) (d s)
      have hub : H₀ s (γ s) ≤ max B_H 0 := (hH₀_ub s (γ s)).trans (le_max_left _ _)
      have hmul : ‖d s - v s (γ s)‖ ^ 2 ≤
          c_max * ⟪d s - v s (γ s), (A s (γ s)).hermitianPseudoInverse.toEuclideanLin
            (d s - v s (γ s))⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left hig hc_max_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_max_pos.ne', one_mul] at this
      nlinarith [hc_max_pos, hvc, hub, hmul]
    have hae : pathAction H₀ v A sStar t₀ γ =
        ∫ s in sStar..t₀, velocityConstraintDensity H₀ v A s (γ s) (d s) := by
      rw [pathAction_def]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hsStar_lt.le]
      have hnull : ({t₀} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton t₀
      filter_upwards [hnull] with s hne hs
      have hsoo : s ∈ Ioo sStar t₀ := ⟨hs.1, lt_of_le_of_ne hs.2 (by simpa using hne)⟩
      have hdeq : d s = deriv γ s := by
        dsimp only [d]; rw [deriv, fderivWithin_of_mem_nhds (Icc_mem_nhds
          ((hth_pos.le.trans hsStar_mem.1.1).trans_lt hsoo.1) hsoo.2)]
      rw [hdeq]
    rw [hae]
    calc ∫ s in sStar..t₀, ‖d s - v s (γ s)‖ ^ 2
        ≤ ∫ s in sStar..t₀, 2 * c_max *
            (velocityConstraintDensity H₀ v A s (γ s) (d s) + max B_H 0) :=
          intervalIntegral.integral_mono_on hsStar_lt.le hnm2_int
            ((hint_vc.add intervalIntegrable_const).const_mul _) hpt
      _ = 2 * c_max * ((∫ s in sStar..t₀, velocityConstraintDensity H₀ v A s (γ s) (d s)) +
            (t₀ - sStar) * max B_H 0) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_vc
            intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * c_max * ((∫ s in sStar..t₀, velocityConstraintDensity H₀ v A s (γ s) (d s)) +
            h * max B_H 0) := by
          have h1 := mul_le_mul_of_nonneg_right hdt_le (le_max_right B_H 0)
          nlinarith [hc_max_pos]
  have hsq : (r₀ / 2) ^ 2 ≤
      2 * c_max * h * (pathAction H₀ v A sStar t₀ γ + h * max B_H 0) := by
    have h1 : (r₀ / 2) ^ 2 ≤ (∫ s in sStar..t₀, ‖d s - v s (γ s)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have h2 : (t₀ - sStar) * ∫ s in sStar..t₀, ‖d s - v s (γ s)‖ ^ 2 ≤
        h * (2 * c_max * (pathAction H₀ v A sStar t₀ γ + h * max B_H 0)) :=
      mul_le_mul hdt_le hquad_le (intervalIntegral.integral_nonneg hsStar_lt.le fun _ _ ↦
        sq_nonneg _) hh_pos.le
    nlinarith [h1, hcs, h2]
  have hact_seg : r₀ ^ 2 / (8 * c_max * h) - h * max B_H 0 ≤ pathAction H₀ v A sStar t₀ γ := by
    have hdiv : r₀ ^ 2 / (8 * c_max * h) ≤ pathAction H₀ v A sStar t₀ γ + h * max B_H 0 := by
      rw [div_le_iff₀ (by positivity)]
      calc r₀ ^ 2 = 4 * (r₀ / 2) ^ 2 := by ring
        _ ≤ 4 * (2 * c_max * h * (pathAction H₀ v A sStar t₀ γ + h * max B_H 0)) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (pathAction H₀ v A sStar t₀ γ + h * max B_H 0) * (8 * c_max * h) := by ring
    linarith [hdiv]
  have h_l_adm : IsAdmissiblePathOn v A 0 sStar y₀ (γ sStar) γ := by
    rw [isAdmissiblePathOn_iff]
    have hsub : uIcc 0 sStar ⊆ uIcc 0 t₀ := by
      rw [uIcc_of_le (hth_pos.le.trans hsStar_mem.1.1), uIcc_of_le ht₀_pos.le]
      exact Set.Icc_subset_Icc_right hsStar_lt.le
    refine ⟨hγ.1.mono hsub, hγ.2.1, rfl,
      fun s hs ↦ hγ.2.2.2 s ⟨hs.1, hs.2.trans hsStar_lt.le⟩⟩
  have hact_left : -t₀ * max B_H 0 ≤ pathAction H₀ v A 0 sStar γ := by
    have hge := twoPointAction_ge_of_upper_bound hH₀ hv hAinv (fun s z ↦ (hApd s z).posSemidef)
      hH₀_ub (hth_pos.le.trans hsStar_mem.1.1) y₀ (γ sStar)
    have hle_s : intervalTwoPointAction H₀ v A 0 sStar y₀ (γ sStar) ≤
        (pathAction H₀ v A 0 sStar γ : EReal) := by
      rw [intervalTwoPointAction_def]; exact sInf_le ⟨γ, h_l_adm, rfl⟩
    have hr := EReal.coe_le_coe_iff.mp (hge.trans hle_s)
    have h1 : -t₀ * max B_H 0 ≤ -(sStar - 0) * max B_H 0 := by
      nlinarith [hsStar_lt.le, le_max_right B_H 0]
    linarith [hr, h1]
  have hi1 := intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv hAinv
    (isAdmissiblePathOn_iff.mp h_l_adm).1
  have hsub_r : uIcc sStar t₀ ⊆ uIcc 0 t₀ := by
    rw [uIcc_of_le hsStar_lt.le, uIcc_of_le ht₀_pos.le]
    exact Set.Icc_subset_Icc_left (hth_pos.le.trans hsStar_mem.1.1)
  have hi2 := intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv hAinv
    (hγ.1.mono hsub_r)
  have hadd_act : pathAction H₀ v A 0 t₀ γ =
      pathAction H₀ v A 0 sStar γ + pathAction H₀ v A sStar t₀ γ := by
    rw [pathAction_def, pathAction_def, pathAction_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have htot_lb : r₀ ^ 2 / (8 * c_max * h) - (t₀ + 1) * max B_H 0 ≤
      pathAction H₀ v A 0 t₀ γ := by
    have h1 : (t₀ + h) * max B_H 0 ≤ (t₀ + 1) * max B_H 0 :=
      mul_le_mul_of_nonneg_right (by linarith [hh_le1]) (le_max_right B_H 0)
    linarith [hadd_act, hact_left, hact_seg, h1]
  linarith [hact_bound, htot_lb]

/-- Crandall–Lions **viscosity supersolution** property (`\label{thm:contact-ldp}`(i),
`\label{eq:hj-two-point}`) for `S_t(y₀, y)`. -/
theorem isTimeDepHJSupersolutionOn_twoPointAction
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H) (y₀ : EuclideanSpace ℝ ι) :
    IsTimeDepHJSupersolutionOn (quadContactPotential H₀ v A) (Ioi 0) univ
      (fun t y ↦ (twoPointAction H₀ v A t y₀ y).toReal) := by
  rw [isTimeDepHJSupersolutionOn_iff]
  intro t₀ x₀ φ hφ htouch
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht₀, -, heq, hle⟩
  have ht₀_pos : 0 < t₀ := ht₀
  have hopen : IsOpen ((Ioi (0 : ℝ)) ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
    isOpen_Ioi.prod isOpen_univ
  rw [hopen.nhdsWithin_eq ⟨ht₀, mem_univ x₀⟩] at hle
  let u : ℝ → EuclideanSpace ℝ ι → ℝ := fun t y ↦ (twoPointAction H₀ v A t y₀ y).toReal
  let Ψ : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦
    deriv (fun s ↦ φ s p.2) p.1 + quadContactPotential H₀ v A p.1 p.2 (gradient (φ p.1) p.2)
  have hφ_info := deriv_time_and_gradient_of_contDiffAt hφ
  have hΨ_cont : ContinuousAt Ψ (t₀, x₀) := by
    have hH_c : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ ι ↦ H₀ p.1 p.2) (t₀, x₀) :=
      hH₀.continuousAt
    have hv_c : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.1 p.2) (t₀, x₀) :=
      hv.continuousAt
    have hA_c : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ ι ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A p.1 p.2)) (t₀, x₀) :=
      (Matrix.continuous_toEuclideanCLM.comp hA).continuousAt
    have hQ : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ ι ↦
        quadContactPotential H₀ v A p.1 p.2 (gradient (φ p.1) p.2)) (t₀, x₀) := by
      have h1 := hH_c.add (hv_c.inner hφ_info.2.1)
      have h2 := (continuousAt_const (y := (1 / 2 : ℝ))).mul
        (hφ_info.2.1.inner (𝕜 := ℝ) (hA_c.clm_apply hφ_info.2.1))
      exact (h1.add h2).congr (.of_forall fun p ↦ by simp [quadContactPotential_apply])
    exact hφ_info.1.add hQ
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hnhds : ∀ᶠ p : ℝ × EuclideanSpace ℝ ι in 𝓝 (t₀, x₀),
      φ p.1 p.2 ≤ u p.1 p.2 ∧
      ContDiffAt ℝ 1 (Function.uncurry φ) p ∧
      (∀ w, fderiv ℝ (Function.uncurry φ) p (1, w) =
        deriv (fun s ↦ φ s p.2) p.1 + ⟪w, gradient (φ p.1) p.2⟫_ℝ) ∧
      Ψ p < Ψ (t₀, x₀) + ε / 2 := by
    have hΨ_ev := (hΨ_cont.tendsto.eventually (Iio_mem_nhds (by linarith : Ψ (t₀, x₀) <
      Ψ (t₀, x₀) + ε / 2)))
    filter_upwards [hle, hφ_info.2.2, hΨ_ev] with p hp1 hp2 hp3
    exact ⟨hp1, hp2.1, hp2.2, hp3⟩
  obtain ⟨δ_tot, hδ_tot_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let r₀ : ℝ := δ_tot / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ_tot_pos
  let δ₀ : ℝ := min (δ_tot / 2) (min (t₀ / 2) 1)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_tot_pos) (lt_min (half_pos ht₀_pos) one_pos)
  let K_comp : Set (ℝ × EuclideanSpace ℝ ι) := Icc (t₀ / 2) t₀ ×ˢ closedBall x₀ r₀
  have hK_compact : IsCompact K_comp := isCompact_Icc.prod (isCompact_closedBall x₀ r₀)
  obtain ⟨B_v0, hBv0⟩ := hK_compact.exists_bound_of_continuousOn hv.continuousOn
  let B_v : ℝ := max B_v0 0
  have hBv_nn : 0 ≤ B_v := le_max_right _ _
  have hBv : ∀ p ∈ K_comp, ‖v p.1 p.2‖ ≤ B_v := fun p hp ↦
    (hBv0 p hp).trans (le_max_left _ _)
  obtain ⟨c_max0, hc0⟩ := hK_compact.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM (𝕜 := ℝ) (ι := ι) |>.comp hA).continuousOn
  let c_max : ℝ := max c_max0 1
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAc : ∀ p ∈ K_comp, ∀ w : EuclideanSpace ℝ ι,
      ⟪w, (A p.1 p.2).toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2 := fun p hp w ↦ by
    have hop : ‖(A p.1 p.2).toEuclideanLin w‖ ≤ c_max * ‖w‖ := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A p.1 p.2)‖ ≤ c_max := by
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A p.1 p.2)‖ ≤ c_max0 := hc0 p hp
          _ ≤ c_max := le_max_left _ _
      exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right h1
        (norm_nonneg w))
    calc ⟪w, (A p.1 p.2).toEuclideanLin w⟫_ℝ
        ≤ ‖w‖ * ‖(A p.1 p.2).toEuclideanLin w‖ := real_inner_le_norm _ _
      _ ≤ ‖w‖ * (c_max * ‖w‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg w)
      _ = c_max * ‖w‖ ^ 2 := by ring
  let M_act : ℝ := max (u t₀ x₀) 0 + 2 + (t₀ + 1) * max B_H 0
  have hM_act_pos : 0 < M_act := by
    have h1 : 0 ≤ max (u t₀ x₀) 0 := le_max_right _ _
    have h2 : 0 ≤ (t₀ + 1) * max B_H 0 := mul_nonneg (by linarith [ht₀_pos]) (le_max_right _ _)
    dsimp only [M_act]; linarith
  let h : ℝ := min δ₀ (min (r₀ / (2 * (B_v + 1))) (r₀ ^ 2 / (8 * c_max * M_act)))
  have hh_pos : 0 < h := lt_min hδ₀_pos (lt_min (by positivity) (by positivity))
  have hh_le_δ : h ≤ δ₀ := min_le_left _ _
  have hh_le_Bv : h * B_v ≤ r₀ / 2 := by
    have h1 : h ≤ r₀ / (2 * (B_v + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc h * B_v ≤ (r₀ / (2 * (B_v + 1))) * B_v := mul_le_mul_of_nonneg_right h1 hBv_nn
      _ ≤ (r₀ / (2 * (B_v + 1))) * (B_v + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = r₀ / 2 := by field_simp [(by linarith : 0 < B_v + 1).ne']
  have hh_cost : u t₀ x₀ + 1 + (t₀ + 1) * max B_H 0 < r₀ ^ 2 / (8 * c_max * h) := by
    have h1 : h ≤ r₀ ^ 2 / (8 * c_max * M_act) := (min_le_right _ _).trans (min_le_right _ _)
    have hinv : M_act ≤ r₀ ^ 2 / (8 * c_max * h) := by
      rw [le_div_iff₀ (by positivity)]
      calc M_act * (8 * c_max * h) = (8 * c_max * M_act) * h := by ring
        _ ≤ (8 * c_max * M_act) * (r₀ ^ 2 / (8 * c_max * M_act)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = r₀ ^ 2 := by field_simp [(by positivity : 0 < 8 * c_max * M_act).ne']
    have hlt : u t₀ x₀ + 1 + (t₀ + 1) * max B_H 0 < M_act := by
      dsimp only [M_act]; linarith [le_max_left (u t₀ x₀) 0]
    exact lt_of_lt_of_le hlt hinv
  have hth_ge : t₀ / 2 ≤ t₀ - h := by
    linarith [hh_le_δ.trans (min_le_right (δ_tot / 2) (min (t₀ / 2) 1)),
      min_le_left (t₀ / 2) (1 : ℝ)]
  have hth_pos : 0 < t₀ - h := by linarith [ht₀_pos, hth_ge]
  let η : ℝ := min 1 (h * (ε / 2))
  have hη_pos : 0 < η := lt_min one_pos (mul_pos hh_pos (half_pos hε))
  have hfin := twoPointAction_ne_top_ne_bot hH₀ hv hA hApd hH₀_ub ht₀_pos y₀ x₀
  have hlt_inf : twoPointAction H₀ v A t₀ y₀ x₀ < ((u t₀ x₀ + η : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hfin.1 hfin.2, EReal.coe_lt_coe_iff]
    dsimp only [u]; linarith [hη_pos]
  rw [twoPointAction_def, intervalTwoPointAction_def, sInf_lt_iff] at hlt_inf
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hact_lt⟩ := hlt_inf
  rw [EReal.coe_lt_coe_iff] at hact_lt
  have hγ_orig := hγ
  rw [Set.mem_ofPred_eq, isAdmissiblePathOn_iff] at hγ
  have hAinv := continuous_hermitianPseudoInverse_of_posDef hA hApd
  have hstay : ∀ s ∈ Icc (t₀ - h) t₀, γ s ∈ closedBall x₀ r₀ := by
    have hh_le1 : h ≤ 1 := hh_le_δ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hact_bound : pathAction H₀ v A 0 t₀ γ < r₀ ^ 2 / (8 * c_max * h) - (t₀ + 1) * max B_H 0 :=
      by linarith [hact_lt, hh_cost, min_le_left (1 : ℝ) (h * (ε / 2))]
    exact stay_in_closedBall_of_near_inf hH₀ hv hA hApd hH₀_ub ht₀_pos hr₀_pos hBv_nn hc_max_pos
      hh_pos hh_le1 hth_pos hh_le_Bv
      (fun p hp ↦ hBv p ⟨⟨hth_ge.trans hp.1.1, hp.1.2⟩, hp.2⟩)
      (fun p hp w ↦ hAc p ⟨⟨hth_ge.trans hp.1.1, hp.1.2⟩, hp.2⟩ w) hγ hact_bound
  have h_in_ball : ∀ s ∈ Icc (t₀ - h) t₀, (s, γ s) ∈ Metric.ball (t₀, x₀) δ_tot := fun s hs ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, lt_of_le_of_lt (mem_closedBall.mp (hstay s hs)) (half_lt_self hδ_tot_pos)⟩
    rw [Real.dist_eq, abs_lt]
    have hle_half : h ≤ δ_tot / 2 := hh_le_δ.trans (min_le_left _ _)
    constructor <;> linarith [hs.1, hs.2, hle_half]
  have h_left_adm : IsAdmissiblePathOn v A 0 (t₀ - h) y₀ (γ (t₀ - h)) γ := by
    rw [isAdmissiblePathOn_iff]
    have hsub_1 : uIcc 0 (t₀ - h) ⊆ uIcc 0 t₀ := by
      rw [uIcc_of_le hth_pos.le, uIcc_of_le ht₀_pos.le]
      exact Set.Icc_subset_Icc_right (by linarith [hh_pos])
    refine ⟨hγ.1.mono hsub_1, hγ.2.1, rfl,
      fun s hs ↦ hγ.2.2.2 s ⟨hs.1, by linarith [hs.2, hh_pos]⟩⟩
  have h_right_adm : IsAdmissiblePathOn v A (t₀ - h) t₀ (γ (t₀ - h)) x₀ γ := by
    rw [isAdmissiblePathOn_iff]
    have hsub_2 : uIcc (t₀ - h) t₀ ⊆ uIcc 0 t₀ := by
      rw [uIcc_of_le (by linarith [hh_pos] : t₀ - h ≤ t₀), uIcc_of_le ht₀_pos.le]
      exact Set.Icc_subset_Icc_left hth_pos.le
    refine ⟨hγ.1.mono hsub_2, rfl, hγ.2.2.1,
      fun s hs ↦ hγ.2.2.2 s ⟨hth_pos.le.trans hs.1, hs.2⟩⟩
  have hi_left := intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv hAinv
    (isAdmissiblePathOn_iff.mp h_left_adm).1
  have hi_right := intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv hAinv
    (isAdmissiblePathOn_iff.mp h_right_adm).1
  have hadd_act : pathAction H₀ v A 0 t₀ γ =
      pathAction H₀ v A 0 (t₀ - h) γ + pathAction H₀ v A (t₀ - h) t₀ γ := by
    rw [pathAction_def, pathAction_def, pathAction_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
  have hfin_left := twoPointAction_ne_top_ne_bot hH₀ hv hA hApd hH₀_ub hth_pos y₀ (γ (t₀ - h))
  have hu_left_le : u (t₀ - h) (γ (t₀ - h)) ≤ pathAction H₀ v A 0 (t₀ - h) γ := by
    have hs_le : twoPointAction H₀ v A (t₀ - h) y₀ (γ (t₀ - h)) ≤
        (pathAction H₀ v A 0 (t₀ - h) γ : EReal) := by
      rw [twoPointAction_def, intervalTwoPointAction_def]
      exact sInf_le ⟨γ, h_left_adm, rfl⟩
    have hr := EReal.toReal_le_toReal hs_le hfin_left.2 (EReal.coe_ne_top _)
    simpa [u] using hr
  have hφ_left_le : φ (t₀ - h) (γ (t₀ - h)) ≤ u (t₀ - h) (γ (t₀ - h)) :=
    (hball (h_in_ball (t₀ - h) ⟨le_rfl, by linarith [hh_pos]⟩)).1
  let d : ℝ → EuclideanSpace ℝ ι := fun s ↦ fderivWithin ℝ γ (Icc 0 t₀) s 1
  have hcd0 : ContDiffOn ℝ 1 γ (Icc 0 t₀) := by simpa [uIcc_of_le ht₀_pos.le] using hγ.1
  have hd_cont : ContinuousOn d (Icc 0 t₀) :=
    (hcd0.continuousOn_fderivWithin (uniqueDiffOn_Icc ht₀_pos) le_rfl).clm_apply
      continuousOn_const
  have hd_der : ∀ s ∈ Ioo (t₀ - h) t₀, HasDerivAt γ (d s) s := fun s hs ↦ by
    have hnhds : Icc 0 t₀ ∈ 𝓝 s := Icc_mem_nhds (hth_pos.le.trans_lt hs.1) hs.2
    have hda := ((hcd0 s ⟨hth_pos.le.trans hs.1.le, hs.2.le⟩).differentiableWithinAt
      one_ne_zero).differentiableAt hnhds
    have hdeq : d s = deriv γ s := by dsimp only [d]; rw [deriv, fderivWithin_of_mem_nhds hnhds]
    exact hdeq ▸ hda.hasDerivAt
  have hd_range : ∀ s ∈ Ioo (t₀ - h) t₀,
      d s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin := fun s hs ↦ by
    rw [← (hd_der s hs).deriv]
    exact hγ.2.2.2 s ⟨hth_pos.le.trans hs.1.le, hs.2.le⟩
  let gφ : ℝ → ℝ := fun s ↦ fderiv ℝ (Function.uncurry φ) (s, γ s) (1, d s)
  have hpath_cont : ContinuousOn (fun s ↦ (s, γ s)) (Icc (t₀ - h) t₀) :=
    continuousOn_id.prodMk (hcd0.continuousOn.mono (Set.Icc_subset_Icc_left hth_pos.le))
  have hgφ_cont : ContinuousOn gφ (Icc (t₀ - h) t₀) := by
    have hfd_cont : ContinuousOn (fun s ↦ fderiv ℝ (Function.uncurry φ) (s, γ s))
        (Icc (t₀ - h) t₀) := fun s hs ↦
      ((hball (h_in_ball s hs)).2.1.continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
        (f := fun s ↦ (s, γ s)) (hpath_cont s hs)
    exact hfd_cont.clm_apply (continuousOn_const.prodMk
      (hd_cont.mono (Set.Icc_subset_Icc_left hth_pos.le)))
  have hgφ_int : IntervalIntegrable gφ volume (t₀ - h) t₀ :=
    hgφ_cont.intervalIntegrable_of_Icc (by linarith [hh_pos])
  have hφγ_cont : ContinuousOn (fun s ↦ φ s (γ s)) (Icc (t₀ - h) t₀) := fun s hs ↦
    ((hball (h_in_ball s hs)).2.1.continuousAt).comp_continuousWithinAt
      (f := fun s ↦ (s, γ s)) (hpath_cont s hs)
  have hφγ_der : ∀ s ∈ Ioo (t₀ - h) t₀, HasDerivAt (fun τ ↦ φ τ (γ τ)) (gφ s) s :=
    fun s hs ↦ by
      have hf : HasFDerivAt (Function.uncurry φ)
          (fderiv ℝ (Function.uncurry φ) (id s, γ s)) (id s, γ s) :=
        ((hball (h_in_ball s (Ioo_subset_Icc_self hs))).2.1.differentiableAt
          one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using
        hf.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hd_der s hs))
  have hftc_φ : ∫ s in (t₀ - h)..t₀, gφ s = φ t₀ x₀ - φ (t₀ - h) (γ (t₀ - h)) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by linarith [hh_pos] : t₀ - h ≤ t₀) hφγ_cont hφγ_der hgφ_int
    simpa [hγ.2.2.1] using h1
  have hact_right_eq : pathAction H₀ v A (t₀ - h) t₀ γ =
      ∫ s in (t₀ - h)..t₀, velocityConstraintDensity H₀ v A s (γ s) (d s) := by
    rw [pathAction_def]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le (by linarith [hh_pos] : t₀ - h ≤ t₀)]
    have hnull : ({t₀} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton t₀
    filter_upwards [hnull] with s hne hs
    have hsoo : s ∈ Ioo (t₀ - h) t₀ := ⟨hs.1, lt_of_le_of_ne hs.2 (by simpa using hne)⟩
    rw [(hd_der s hsoo).deriv]
  have hint_vc_right : IntervalIntegrable
      (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (d s)) volume (t₀ - h) t₀ :=
    (velocityConstraintDensity_continuous hH₀ hv hAinv |>.comp_continuousOn
      ((continuousOn_id.prodMk (hcd0.continuousOn.mono (Set.Icc_subset_Icc_left hth_pos.le))).prodMk
        (hd_cont.mono (Set.Icc_subset_Icc_left hth_pos.le)))).intervalIntegrable_of_Icc
      (by linarith [hh_pos])
  have hgφ_le : ∫ s in (t₀ - h)..t₀, gφ s ≤
      h * (Ψ (t₀, x₀) + ε / 2) + pathAction H₀ v A (t₀ - h) t₀ γ := by
    have hpt : ∀ s ∈ Ioo (t₀ - h) t₀,
        gφ s ≤ (Ψ (t₀, x₀) + ε / 2) + velocityConstraintDensity H₀ v A s (γ s) (d s) := by
      intro s hs
      have hb := hball (h_in_ball s (Ioo_subset_Icc_self hs))
      have hsplit : gφ s = deriv (fun τ ↦ φ τ (γ s)) s + ⟪d s, gradient (φ s) (γ s)⟫_ℝ :=
        hb.2.2.1 (d s)
      have hleg := velocityConstraintDensity_legendre_le (H₀ := H₀) (v := v) (A := A)
        (hApd s (γ s)).posSemidef (hd_range s hs) (p := gradient (φ s) (γ s))
      have hpsi : Ψ (s, γ s) < Ψ (t₀, x₀) + ε / 2 := hb.2.2.2
      dsimp only [Ψ] at hpsi
      linarith [hsplit, hleg, hpsi]
    have hmono := intervalIntegral.integral_mono_ae_restrict (by linarith [hh_pos] : t₀ - h ≤ t₀)
      hgφ_int ((intervalIntegrable_const (c := Ψ (t₀, x₀) + ε / 2)).add hint_vc_right) ?_
    · rw [intervalIntegral.integral_add intervalIntegrable_const hint_vc_right,
        intervalIntegral.integral_const, smul_eq_mul, ← hact_right_eq] at hmono
      simpa [sub_sub_cancel] using hmono
    · change ∀ᵐ s ∂volume.restrict (Icc (t₀ - h) t₀),
        gφ s ≤ Ψ (t₀, x₀) + ε / 2 + velocityConstraintDensity H₀ v A s (γ s) (d s)
      rw [ae_restrict_iff' measurableSet_Icc]
      have hnull : ({t₀ - h, t₀} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite ({t₀ - h, t₀} : Set ℝ)).measure_zero volume
      filter_upwards [hnull] with s hne hs
      have hne1 : s ≠ t₀ - h := fun h1 ↦ hne (by simp [h1])
      have hne2 : s ≠ t₀ := fun h2 ↦ hne (by simp [h2])
      exact hpt s ⟨lt_of_le_of_ne hs.1 hne1.symm, lt_of_le_of_ne hs.2 hne2⟩
  have hη_le_eps : η ≤ h * (ε / 2) := min_le_right _ _
  have hmul_pos : 0 < h * (Ψ (t₀, x₀) + ε) := by
    dsimp only [u] at heq hact_lt
    linarith [hact_lt, hadd_act, hu_left_le, hφ_left_le, hftc_φ, hgφ_le, hη_le_eps]
  exact pos_of_mul_pos_right hmul_pos hh_pos.le

/-- Crandall–Lions **viscosity solution** property (`\label{thm:contact-ldp}`(i),
`\label{eq:hj-two-point}`) for `S_t(y₀, y)` on `(0, ∞) × ℝ^n` under positive definiteness of
`A`. -/
theorem isTimeDepHJSolutionOn_twoPointAction_of_posDef
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H) (y₀ : EuclideanSpace ℝ ι) :
    IsTimeDepHJSolutionOn (quadContactPotential H₀ v A) (Ioi 0) univ
      (fun t y ↦ (twoPointAction H₀ v A t y₀ y).toReal) := by
  rw [isTimeDepHJSolutionOn_iff]
  exact ⟨isTimeDepHJSubsolutionOn_twoPointAction hH₀ hv hA hApd hH₀_ub y₀,
    isTimeDepHJSupersolutionOn_twoPointAction hH₀ hv hA hApd hH₀_ub y₀⟩

/-- Crandall–Lions **viscosity solution** property (`\label{thm:contact-ldp}`(i),
`\label{eq:hj-two-point}`) for the extended-real two-point action `piecewiseTwoPointAction` under
the full constant-rank `StandingAssumptions ι` (`0 ≤ st.rankA ≤ n`) with bounded invariant
density `ρ ≤ ρ_max` and without requiring positive definiteness of `A`. -/
theorem isTimeDepHJSolutionOn_twoPointAction_of_standing (st : StandingAssumptions ι)
    {ρ_max : ℝ} (hρ_ub : ∀ z, st.ρ z ≤ ρ_max) (y₀ : EuclideanSpace ℝ ι) :
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    IsTimeDepHJERealSolutionOn (quadContactPotential H₀ st.v st.A) (Ioi 0) univ
      (fun t y ↦ piecewiseTwoPointAction H₀ st.v st.A t y₀ y) :=
  isTimeDepHJERealSolutionOn_piecewiseTwoPointAction_of_standing st hρ_ub y₀

/-- Real-valued Crandall–Lions **viscosity solution** property (`\label{thm:contact-ldp}`(i),
`\label{eq:hj-two-point}`) for `piecewiseControlValueFunction` under the full constant-rank
`StandingAssumptions ι` (`0 ≤ st.rankA ≤ n`) with bounded invariant density `ρ ≤ ρ_max` and
lower-bounded initial cost `S₀ ≥ B₀`, without requiring positive definiteness of `A`. -/
theorem isTimeDepHJSolutionOn_controlValueFunction_of_standing (st : StandingAssumptions ι)
    {ρ_max : ℝ} (hρ_ub : ∀ z, st.ρ z ≤ ρ_max)
    {S₀ : EuclideanSpace ℝ ι → ℝ} {B₀ : ℝ} (hS₀_lb : ∀ z, B₀ ≤ S₀ z) :
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    IsTimeDepHJSolutionOn (quadContactPotential H₀ st.v st.A) (Ioi 0) univ
      (piecewiseControlValueFunction S₀ H₀ st.v st.A) :=
  isTimeDepHJSolutionOn_piecewiseControlValueFunction_of_standing st hρ_ub hS₀_lb

end ViscositySolution

/-! ### Section 2: Constant-Coefficient Transition Weights and Counterexamples -/

section TransitionWeightsAndLaplace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form **constant-coefficient two-point action** (`\label{def:two-point-action}`): for
constant `(h₀, v₀, A₀)` with `A₀.PosDef` and `0 < t`, the infimum is attained by the straight
line `γ(s) = y₀ + (s / t) • (y - y₀)`. -/
theorem twoPointAction_const_eq (h₀ : ℝ) (v₀ : EuclideanSpace ℝ ι)
    {A₀ : Matrix ι ι ℝ} (hA : A₀.PosDef) {t : ℝ} (ht : 0 < t)
    (y₀ y : EuclideanSpace ℝ ι) :
    twoPointAction (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) t y₀ y =
      ((t * ((1 / 2 : ℝ) *
        ⟪t⁻¹ • (y - y₀) - v₀, A₀⁻¹.toEuclideanLin (t⁻¹ • (y - y₀) - v₀)⟫_ℝ - h₀) : ℝ) : EReal) := by
  let Hc : ℝ → EuclideanSpace ℝ ι → ℝ := fun _ _ ↦ h₀
  let vc : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ _ ↦ v₀
  let Ac : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun _ _ ↦ A₀
  let u₀ : EuclideanSpace ℝ ι := t⁻¹ • (y - y₀) - v₀
  let val : ℝ := t * ((1 / 2 : ℝ) * ⟪u₀, A₀⁻¹.toEuclideanLin u₀⟫_ℝ - h₀)
  have hAinv_pd : A₀⁻¹.PosDef := hA.inv
  have hAinv_symm : A₀⁻¹.IsSymm := hAinv_pd.isHermitian
  refine le_antisymm ?_ ?_
  · obtain ⟨hγ_adm, hγ_der⟩ := straightLine_isAdmissiblePathOn (v := vc) (fun _ _ ↦ hA) ht y₀ y
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ y₀ + ((s - 0) / (t - 0)) • (y - y₀)
    have hact : pathAction Hc vc Ac 0 t γ = val := by
      rw [pathAction_def]
      have hds : ∀ s, deriv γ s = t⁻¹ • (y - y₀) := fun s ↦ by
        simpa [γ] using (hγ_der s).deriv
      have hcongr : ∫ s in (0 : ℝ)..t, velocityConstraintDensity Hc vc Ac s (γ s) (deriv γ s) =
          ∫ _ in (0 : ℝ)..t, ((1 / 2 : ℝ) * ⟪u₀, A₀⁻¹.toEuclideanLin u₀⟫_ℝ - h₀) := by
        refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
        rw [velocityConstraintDensity_apply, hds s, Matrix.hermitianPseudoInverse_of_posDef hA]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hle : intervalTwoPointAction Hc vc Ac 0 t y₀ y ≤ (pathAction Hc vc Ac 0 t γ : EReal) := by
      rw [intervalTwoPointAction_def]; exact sInf_le ⟨γ, hγ_adm, rfl⟩
    rw [hact] at hle
    rw [twoPointAction_def]
    exact hle
  · rw [twoPointAction_def, intervalTwoPointAction_def]
    refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [EReal.coe_le_coe_iff]
    rw [Set.mem_ofPred_eq, isAdmissiblePathOn_iff] at hγ
    let d : ℝ → EuclideanSpace ℝ ι := fun s ↦ fderivWithin ℝ γ (Icc 0 t) s 1
    have hcd0 : ContDiffOn ℝ 1 γ (Icc 0 t) := by simpa [uIcc_of_le ht.le] using hγ.1
    have hd_cont : ContinuousOn d (Icc 0 t) :=
      (hcd0.continuousOn_fderivWithin (uniqueDiffOn_Icc ht) le_rfl).clm_apply continuousOn_const
    have hd_int : IntervalIntegrable d volume 0 t := hd_cont.intervalIntegrable_of_Icc ht.le
    have hd_der : ∀ s ∈ Ioo 0 t, HasDerivAt γ (d s) s := fun s hs ↦ by
      have hnhds : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hda := ((hcd0 s ⟨hs.1.le, hs.2.le⟩).differentiableWithinAt
        one_ne_zero).differentiableAt hnhds
      have hdeq : d s = deriv γ s := by dsimp only [d]; rw [deriv, fderivWithin_of_mem_nhds hnhds]
      exact hdeq ▸ hda.hasDerivAt
    have hftc : ∫ s in (0 : ℝ)..t, d s = y - y₀ := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcd0.continuousOn
        hd_der hd_int
      simpa [hγ.2.1, hγ.2.2.1] using h1
    let w : ℝ → EuclideanSpace ℝ ι := fun s ↦ d s - t⁻¹ • (y - y₀)
    have hw_int : IntervalIntegrable w volume 0 t := hd_int.sub intervalIntegrable_const
    have hw_zero : ∫ s in (0 : ℝ)..t, w s = 0 := by
      rw [intervalIntegral.integral_sub hd_int intervalIntegrable_const, hftc,
        intervalIntegral.integral_const, sub_zero, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul, sub_self]
    have hin_int : IntervalIntegrable (fun s ↦ ⟪w s, A₀⁻¹.toEuclideanLin u₀⟫_ℝ) volume 0 t :=
      ((hd_cont.sub continuousOn_const).inner continuousOn_const).intervalIntegrable_of_Icc ht.le
    have hin_zero : ∫ s in (0 : ℝ)..t, ⟪w s, A₀⁻¹.toEuclideanLin u₀⟫_ℝ = 0 := by
      have hcomm := (innerSL ℝ (A₀⁻¹.toEuclideanLin u₀)).intervalIntegral_comp_comm hw_int
      have hswap : (fun s ↦ ⟪w s, A₀⁻¹.toEuclideanLin u₀⟫_ℝ) =
          fun s ↦ (innerSL ℝ (A₀⁻¹.toEuclideanLin u₀)) (w s) :=
        funext fun s ↦ real_inner_comm _ _
      rw [hswap, hcomm, hw_zero, map_zero]
    have hpt : ∀ s ∈ Icc 0 t,
        ((1 / 2 : ℝ) * ⟪u₀, A₀⁻¹.toEuclideanLin u₀⟫_ℝ - h₀) +
          ⟪w s, A₀⁻¹.toEuclideanLin u₀⟫_ℝ ≤
        velocityConstraintDensity Hc vc Ac s (γ s) (d s) := fun s _ ↦ by
      have hdw : d s - v₀ = u₀ + w s := by dsimp only [u₀, w]; abel
      have hsym : ⟪u₀, A₀⁻¹.toEuclideanLin (w s)⟫_ℝ = ⟪w s, A₀⁻¹.toEuclideanLin u₀⟫_ℝ :=
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hAinv_symm) u₀ (w s)).symm.trans
          (real_inner_comm _ _)
      have hquad : ⟪u₀ + w s, A₀⁻¹.toEuclideanLin (u₀ + w s)⟫_ℝ =
          ⟪u₀, A₀⁻¹.toEuclideanLin u₀⟫_ℝ + 2 * ⟪w s, A₀⁻¹.toEuclideanLin u₀⟫_ℝ +
            ⟪w s, A₀⁻¹.toEuclideanLin (w s)⟫_ℝ := by
        simp only [map_add, inner_add_left, inner_add_right, hsym]; ring
      have hnn : 0 ≤ ⟪w s, A₀⁻¹.toEuclideanLin (w s)⟫_ℝ :=
        posSemidef_toEuclideanLin_nonneg hAinv_pd.posSemidef (w s)
      rw [velocityConstraintDensity_apply, Matrix.hermitianPseudoInverse_of_posDef hA, hdw, hquad]
      linarith
    have hint_vc : IntervalIntegrable (fun s ↦ velocityConstraintDensity Hc vc Ac s (γ s) (d s))
        volume 0 t :=
      (velocityConstraintDensity_continuous (H₀ := Hc) (v := vc) (A := Ac)
        continuous_const continuous_const
        (continuous_hermitianPseudoInverse_of_posDef continuous_const fun _ _ ↦ hA)
        |>.comp_continuousOn ((continuousOn_id.prodMk hcd0.continuousOn).prodMk
          hd_cont)).intervalIntegrable_of_Icc ht.le
    have hae : pathAction Hc vc Ac 0 t γ =
        ∫ s in (0 : ℝ)..t, velocityConstraintDensity Hc vc Ac s (γ s) (d s) := by
      rw [pathAction_def]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.le]
      have hnull : ({t} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton t
      filter_upwards [hnull] with s hne hs
      rw [(hd_der s ⟨hs.1, lt_of_le_of_ne hs.2 (by simpa using hne)⟩).deriv]
    rw [hae]
    have hmono := intervalIntegral.integral_mono_on ht.le
      (intervalIntegrable_const.add hin_int) hint_vc hpt
    rw [intervalIntegral.integral_add intervalIntegrable_const hin_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hin_zero, add_zero] at hmono
    exact hmono

/-- Exact finite-`t` logarithmic transition-weight formula (`\label{thm:contact-ldp}`(ii),
`\label{eq:laplace-N}`): for constant `(h₀, v₀, A₀)` with `A₀.PosDef` and `0 < t`,
`-(1/t) ln W_t^{(m+1)}(y₀, y) = (1/t) S_t(y₀, y) + (n/(2t)) ln(2π t) + (1/(2t)) ln det A₀`. -/
theorem neg_inv_mul_log_discreteTransitionWeight_const (m : ℕ) {t : ℝ} (ht : 0 < t)
    (h₀ : ℝ) (v₀ : EuclideanSpace ℝ ι) {A₀ : Matrix ι ι ℝ} (hA : A₀.PosDef)
    (y₀ y : EuclideanSpace ℝ ι) :
    -t⁻¹ * Real.log (discreteTransitionWeight (m + 1) t
        (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) y₀ y) =
      t⁻¹ * (twoPointAction (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) t y₀ y).toReal +
        (Fintype.card ι : ℝ) / (2 * t) * Real.log (2 * Real.pi * t) +
        1 / (2 * t) * Real.log A₀.det := by
  rw [discreteTransitionWeight_const_eq_stepKernel m ht h₀ v₀ hA y₀ y,
    stepKernel_eq_of_posDef' ht (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) hA,
    twoPointAction_const_eq h₀ v₀ hA ht y₀ y, EReal.toReal_coe]
  have hdiff : y - y₀ - t • v₀ = t • (t⁻¹ • (y - y₀) - v₀) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hquad : t * h₀ - (1 / 2 : ℝ) * t⁻¹ *
      ⟪y - y₀ - t • v₀, A₀⁻¹.toEuclideanLin (y - y₀ - t • v₀)⟫_ℝ =
      -(t * ((1 / 2 : ℝ) *
        ⟪t⁻¹ • (y - y₀) - v₀, A₀⁻¹.toEuclideanLin (t⁻¹ • (y - y₀) - v₀)⟫_ℝ - h₀)) := by
    rw [hdiff, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hne := ht.ne'
    calc t * h₀ - 1 / 2 * t⁻¹ * (t * (t * ⟪t⁻¹ • (y - y₀) - v₀,
            A₀⁻¹.toEuclideanLin (t⁻¹ • (y - y₀) - v₀)⟫_ℝ))
        = t * h₀ - 1 / 2 * (t⁻¹ * t) * t *
            ⟪t⁻¹ • (y - y₀) - v₀, A₀⁻¹.toEuclideanLin (t⁻¹ • (y - y₀) - v₀)⟫_ℝ := by ring
      _ = -(t * (1 / 2 * ⟪t⁻¹ • (y - y₀) - v₀,
            A₀⁻¹.toEuclideanLin (t⁻¹ • (y - y₀) - v₀)⟫_ℝ - h₀)) := by
          rw [inv_mul_cancel₀ hne]; ring
  rw [hquad]
  have h1_pos : 0 < (2 * Real.pi * t) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  have h2_pos : 0 < A₀.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hA.det_pos _
  have h3_pos : 0 < Real.exp (-(t * ((1 / 2 : ℝ) *
      ⟪t⁻¹ • (y - y₀) - v₀, A₀⁻¹.toEuclideanLin (t⁻¹ • (y - y₀) - v₀)⟫_ℝ - h₀))) :=
    Real.exp_pos _
  rw [Real.log_mul (mul_pos h1_pos h2_pos).ne' h3_pos.ne',
    Real.log_mul h1_pos.ne' h2_pos.ne',
    Real.log_rpow (by positivity), Real.log_rpow hA.det_pos, Real.log_exp]
  field_simp [ht.ne']; ring

/-- Large-time (`t → ∞`) logarithmic equivalence (`\label{thm:contact-ldp}`(ii)) in the
**constant-coefficient positive-definite** scope: for constant `(h₀, v₀, A₀)` with `A₀.PosDef`,
the normalization offset between `-(1/t) ln W_t^{(m+1)}(y₀, y)` and `(1/t) S_t(y₀, y)` vanishes as
`t → ∞`. For general smooth variable-coefficient `StandingAssumptions`, the corresponding assertion
of Theorem `\label{thm:contact-ldp}`(ii) is refuted by
`thm_contact_ldp_ii_variableCoeff_counterexample` in `TransitionWeightCounterexample` (uniform gap
`≥ 5 / 108` for all `t ≥ 4` and `N ≥ 100 t` on a smooth 1-periodic uniformly positive-definite 2D
system). -/
theorem tendsto_neg_inv_mul_log_discreteTransitionWeight_const (m : ℕ)
    (h₀ : ℝ) (v₀ : EuclideanSpace ℝ ι) {A₀ : Matrix ι ι ℝ} (hA : A₀.PosDef)
    (y₀ y : EuclideanSpace ℝ ι) :
    Tendsto (fun t : ℝ ↦
        -t⁻¹ * Real.log (discreteTransitionWeight (m + 1) t
          (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) y₀ y) -
        t⁻¹ * (twoPointAction (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) t y₀ y).toReal)
      atTop (𝓝 0) := by
  have hev : (fun t : ℝ ↦
        -t⁻¹ * Real.log (discreteTransitionWeight (m + 1) t
          (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) y₀ y) -
        t⁻¹ * (twoPointAction (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) t y₀ y).toReal) =ᶠ[atTop]
      fun t : ℝ ↦ ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * Real.log A₀.det) * t⁻¹ +
        ((Fintype.card ι : ℝ) / 2) * (Real.log t / t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [neg_inv_mul_log_discreteTransitionWeight_const m ht h₀ v₀ hA y₀ y,
      Real.log_mul (by positivity) ht.ne']
    ring
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun t : ℝ ↦ ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * Real.log A₀.det) * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul
      ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log A₀.det)
  have h2 : Tendsto (fun t : ℝ ↦ ((Fintype.card ι : ℝ) / 2) * (Real.log t / t))
      atTop (𝓝 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog' : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using hlog
    simpa using hlog'.const_mul ((Fintype.card ι : ℝ) / 2)
  simpa using h1.add h2

/-- **Fixed-`t` counterexample to display `\label{eq:laplace-N}`**
(`CLDT-theory-2026-09-14-ver-2.4.tex:1105-1109`): on a `StandingAssumptions (Fin 1)` system
(`h₀ = 0, v₀ = 0, A₀ = 1`) at fixed `t = 1`, the `N → ∞` limit of `-(1/t) ln W_t^{(N)}(y₀, y)`
equals `(1/t) S_t(y₀, y) + (1/2) ln(2π) ≠ (1/t) S_t(y₀, y)`. -/
theorem eq_laplace_N_fixed_t_counterexample :
    ∃ (st : StandingAssumptions (Fin 1)) (y₀ y : EuclideanSpace ℝ (Fin 1)),
      let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
      Tendsto (fun N : ℕ ↦
          -(1 : ℝ)⁻¹ * Real.log (discreteTransitionWeight N 1 H₀ st.v st.A y₀ y))
        atTop (𝓝 ((1 : ℝ)⁻¹ * (twoPointAction H₀ st.v st.A 1 y₀ y).toReal +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi))) ∧
      (1 : ℝ)⁻¹ * (twoPointAction H₀ st.v st.A 1 y₀ y).toReal +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi) ≠
        (1 : ℝ)⁻¹ * (twoPointAction H₀ st.v st.A 1 y₀ y).toReal := by
  let st : StandingAssumptions (Fin 1) :=
    { γ₀ := 1
      hγ₀ := one_pos
      ρ₀ := 1
      hρ₀ := one_pos
      v := fun _ _ ↦ 0
      hv_smooth := contDiff_const
      flow := fun _ _ z ↦ z
      hflow_id := fun _ _ ↦ rfl
      hflow_comp := fun _ _ _ _ ↦ rfl
      hflow_ode := fun s _ z ↦ by simpa using hasDerivAt_const s z
      hflow_smooth := contDiff_snd.comp contDiff_snd
      ρ := fun _ ↦ 1
      hρ_smooth := contDiff_const
      hρ_pos := fun _ ↦ one_pos
      hliouville := fun t y ↦ by simp [spatialDivergence_def]
      A := fun _ _ ↦ 1
      hA_smooth := fun _ _ ↦ contDiff_const
      hA_psd := fun _ _ ↦ Matrix.PosSemidef.one
      rankA := 1
      hA_rank := fun _ _ ↦ by simp
      hA_deg := fun t y ↦ by
        have h0 : zeroOrderPotential 1 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
            (fun _ w ↦ w) t = 0 := funext fun _ ↦ by simp [zeroOrderPotential_apply]
        simp [h0, gradient]
      hA_transport := fun t y ↦ by
        have hd : driftJacobian (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t y = 0 := by
          ext a b; simp [driftJacobian_apply]
        have hmd :
            matrixMaterialDeriv (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
              (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) t y = 0 := by
          ext a b; rw [matrixMaterialDeriv_apply, materialDeriv_apply]
          have hderiv : deriv (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) a b) t = 0 :=
            deriv_const t _
          simp [hderiv]
        dsimp only; simp [hmd, reducedJacobian_def, rotationalCompensator_def, hd] }
  refine ⟨st, 0, 0, ?_, ?_⟩
  · have hH₀ : zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w) =
        fun _ _ ↦ (0 : ℝ) := by
      ext s z; simp [st, zeroOrderPotential_apply]
    have hev : (fun N : ℕ ↦
          -(1 : ℝ)⁻¹ * Real.log (discreteTransitionWeight N 1
            (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w))
            st.v st.A 0 0)) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ)⁻¹ * (twoPointAction
            (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w))
            st.v st.A 1 0 0).toReal +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [hH₀]
      have hform := neg_inv_mul_log_discreteTransitionWeight_const m one_pos 0
        (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.PosDef.one (n := Fin 1)) 0 0
      simpa [st] using hform
    exact tendsto_const_nhds.congr' hev.symm
  · have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlog : 0 < Real.log (2 * Real.pi) := Real.log_pos hpi
    linarith

end TransitionWeightsAndLaplace

/-! ### Section 3: Normalized Endpoint Density and Temporal Gauge Invariance -/

section EndpointDensityAndGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive/nonzero left scalar factors cancel in `endpointDensity`
(`\label{thm:contact-ldp}`(iii), `\label{eq:endpoint-density}`). -/
theorem endpointDensity_mul_const_left {Y : Type*} [MeasureSpace Y]
    (W : Y → Y → ℝ) {c : ℝ} (hc : c ≠ 0) (y₀ y : Y) :
    endpointDensity (fun a b ↦ c * W a b) y₀ y = endpointDensity W y₀ y := by
  simp only [endpointDensity_apply, integral_const_mul]
  exact mul_div_mul_left (W y₀ y) (∫ y', W y₀ y') hc

/-- Adding a purely time-dependent gauge `g(s)` to `H₀(s, z)` multiplies
`discreteTransitionWeight (m + 1) t` by a positive `(y₀, y)`-independent factor
`exp(∑ k, Δt * g(k Δt))`. -/
theorem discreteTransitionWeight_add_gauge (m : ℕ) (t : ℝ)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (g : ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) :
    discreteTransitionWeight (m + 1) t (fun s z ↦ H₀ s z + g s) v A y₀ y =
      Real.exp (∑ k : Fin (m + 1),
        (t / ((m + 1 : ℕ) : ℝ)) * g ((k : ℝ) * (t / ((m + 1 : ℕ) : ℝ)))) *
        discreteTransitionWeight (m + 1) t H₀ v A y₀ y := by
  let Δt : ℝ := t / ((m + 1 : ℕ) : ℝ)
  have hstep : ∀ s a b, stepKernel Δt (fun τ z ↦ H₀ τ z + g τ) v A s a b =
      Real.exp (Δt * g s) * stepKernel Δt H₀ v A s a b := fun s a b ↦ by
    rw [stepKernel_def, stepKernel_def]
    by_cases hm : Δt⁻¹ • (b - a) - v s a ∈ LinearMap.range (A s a).toEuclideanLin
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      have hexp : -Δt * ((1 / 2 : ℝ) * ⟪Δt⁻¹ • (b - a) - v s a,
          (A s a).hermitianPseudoInverse.toEuclideanLin (Δt⁻¹ • (b - a) - v s a)⟫_ℝ -
          (H₀ s a + g s)) =
          Δt * g s + (-Δt * ((1 / 2 : ℝ) * ⟪Δt⁻¹ • (b - a) - v s a,
            (A s a).hermitianPseudoInverse.toEuclideanLin (Δt⁻¹ • (b - a) - v s a)⟫_ℝ -
            H₀ s a)) := by ring
      rw [hexp, Real.exp_add]; ring
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  have hpath : ∀ path : Fin (m + 2) → EuclideanSpace ℝ ι,
      discretePathWeight (m + 1) t (fun s z ↦ H₀ s z + g s) v A path =
        Real.exp (∑ k : Fin (m + 1), Δt * g ((k : ℝ) * Δt)) *
          discretePathWeight (m + 1) t H₀ v A path := fun path ↦ by
    rw [discretePathWeight_def, discretePathWeight_def]
    change ∏ k : Fin (m + 1), stepKernel Δt (fun τ z ↦ H₀ τ z + g τ) v A ((k : ℝ) * Δt)
        (path k.castSucc) (path k.succ) =
      Real.exp (∑ k : Fin (m + 1), Δt * g ((k : ℝ) * Δt)) *
        ∏ k : Fin (m + 1), stepKernel Δt H₀ v A ((k : ℝ) * Δt)
          (path k.castSucc) (path k.succ)
    simp_rw [hstep, Finset.prod_mul_distrib, Real.exp_sum]
  simp only [discreteTransitionWeight_succ, hpath, integral_const_mul]
  rfl

/-- Exact **gauge invariance of the discrete normalized endpoint density**
(`\label{thm:contact-ldp}`(iii), `\label{rmk:scaling}`). -/
theorem endpointDensity_discreteTransitionWeight_add_gauge (m : ℕ) (t : ℝ)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (g : ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) :
    endpointDensity (discreteTransitionWeight (m + 1) t (fun s z ↦ H₀ s z + g s) v A) y₀ y =
      endpointDensity (discreteTransitionWeight (m + 1) t H₀ v A) y₀ y := by
  have hfn : discreteTransitionWeight (m + 1) t (fun s z ↦ H₀ s z + g s) v A =
      fun a b ↦ Real.exp (∑ k : Fin (m + 1),
        (t / ((m + 1 : ℕ) : ℝ)) * g ((k : ℝ) * (t / ((m + 1 : ℕ) : ℝ)))) *
        discreteTransitionWeight (m + 1) t H₀ v A a b := by
    ext a b; exact discreteTransitionWeight_add_gauge m t H₀ g v A a b
  rw [hfn]
  exact endpointDensity_mul_const_left _ (Real.exp_ne_zero _) y₀ y

/-- Adding a purely time-dependent gauge `g(s)` shifts `intervalTwoPointAction` by the
endpoint-independent constant `-∫_{t₁}^{t₂} g(s) ds`. -/
theorem intervalTwoPointAction_add_gauge
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    {g : ℝ → ℝ} (hg : Continuous g) (t₁ t₂ : ℝ) (y₀ y : EuclideanSpace ℝ ι) :
    intervalTwoPointAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ y₀ y =
      intervalTwoPointAction H₀ v A t₁ t₂ y₀ y +
        ((-(∫ s in t₁..t₂, g s) : ℝ) : EReal) := by
  let G : ℝ := ∫ s in t₁..t₂, g s
  have hact : ∀ γ, IsAdmissiblePathOn v A t₁ t₂ y₀ y γ →
      pathAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ γ =
        pathAction H₀ v A t₁ t₂ γ + (-G) := fun γ hγ ↦ by
    rw [isAdmissiblePathOn_iff] at hγ
    have hi1 := intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv hAinv hγ.1
    have hi2 : IntervalIntegrable g volume t₁ t₂ := hg.intervalIntegrable t₁ t₂
    rw [pathAction_def, pathAction_def]
    have hcongr : ∫ s in t₁..t₂,
          velocityConstraintDensity (fun τ z ↦ H₀ τ z + g τ) v A s (γ s) (deriv γ s) =
        ∫ s in t₁..t₂, (velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) + (-g) s) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
      simp only [velocityConstraintDensity_apply, Pi.neg_apply]; ring
    rw [hcongr, intervalIntegral.integral_add hi1 hi2.neg]
    simp [G]
  have h1 : intervalTwoPointAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ y₀ y + ((G : ℝ) : EReal) ≤
      intervalTwoPointAction H₀ v A t₁ t₂ y₀ y := by
    rw [intervalTwoPointAction_def, intervalTwoPointAction_def]
    refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hle : sInf ((fun γ' ↦ (pathAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ γ' : EReal)) ''
          {γ' | IsAdmissiblePathOn v A t₁ t₂ y₀ y γ'}) ≤
        (pathAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ γ : EReal) := sInf_le ⟨γ, hγ, rfl⟩
    calc _ ≤ (pathAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ γ : EReal) + ((G : ℝ) : EReal) :=
          add_le_add hle le_rfl
      _ = ((pathAction H₀ v A t₁ t₂ γ + (-G) + G : ℝ) : EReal) := by
          rw [← EReal.coe_add, hact γ hγ]
      _ = (pathAction H₀ v A t₁ t₂ γ : EReal) := by ring_nf
  have h2 : intervalTwoPointAction H₀ v A t₁ t₂ y₀ y + ((-G : ℝ) : EReal) ≤
      intervalTwoPointAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ y₀ y := by
    rw [intervalTwoPointAction_def, intervalTwoPointAction_def]
    refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hle : sInf ((fun γ' ↦ (pathAction H₀ v A t₁ t₂ γ' : EReal)) ''
          {γ' | IsAdmissiblePathOn v A t₁ t₂ y₀ y γ'}) ≤
        (pathAction H₀ v A t₁ t₂ γ : EReal) := sInf_le ⟨γ, hγ, rfl⟩
    calc _ ≤ (pathAction H₀ v A t₁ t₂ γ : EReal) + ((-G : ℝ) : EReal) :=
          add_le_add hle le_rfl
      _ = ((pathAction H₀ v A t₁ t₂ γ + (-G) : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ = (pathAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ γ : EReal) := by rw [hact γ hγ]
  refine le_antisymm ?_ h2
  calc intervalTwoPointAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ y₀ y
      = (intervalTwoPointAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ y₀ y + ((G : ℝ) : EReal)) +
          ((-G : ℝ) : EReal) := by
        cases intervalTwoPointAction (fun s z ↦ H₀ s z + g s) v A t₁ t₂ y₀ y with
        | bot => simp
        | top => simp
        | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    _ ≤ intervalTwoPointAction H₀ v A t₁ t₂ y₀ y + ((-G : ℝ) : EReal) :=
        add_le_add h1 le_rfl

/-- Exact **gauge invariance of the continuum action-weighted normalized endpoint density**
`p_t(y | y₀)` (`\label{thm:contact-ldp}`(iii), `\label{eq:endpoint-density}`,
`\label{rmk:scaling}`). -/
theorem endpointDensity_exp_neg_twoPointAction_add_gauge
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 < t)
    (y₀ y : EuclideanSpace ℝ ι) :
    endpointDensity (fun a b ↦
        Real.exp (-(twoPointAction (fun s z ↦ H₀ s z + g s) v A t a b).toReal)) y₀ y =
      endpointDensity (fun a b ↦
        Real.exp (-(twoPointAction H₀ v A t a b).toReal)) y₀ y := by
  have hAinv := continuous_hermitianPseudoInverse_of_posDef hA hApd
  have hfn : (fun a b : EuclideanSpace ℝ ι ↦
        Real.exp (-(twoPointAction (fun s z ↦ H₀ s z + g s) v A t a b).toReal)) =
      fun a b ↦ Real.exp (∫ s in (0 : ℝ)..t, g s) *
        Real.exp (-(twoPointAction H₀ v A t a b).toReal) := by
    ext a b
    have hfin := twoPointAction_ne_top_ne_bot hH₀ hv hA hApd hH₀_ub ht a b
    rw [twoPointAction_def, intervalTwoPointAction_add_gauge hH₀ hv hAinv hg 0 t a b,
      ← twoPointAction_def, EReal.toReal_add hfin.1 hfin.2 (EReal.coe_ne_top _)
        (EReal.coe_ne_bot _), EReal.toReal_coe]
    have hexp : -((twoPointAction H₀ v A t a b).toReal + -(∫ s in (0 : ℝ)..t, g s)) =
        (∫ s in (0 : ℝ)..t, g s) + -(twoPointAction H₀ v A t a b).toReal := by ring
    rw [hexp, Real.exp_add]
  rw [hfn]
  exact endpointDensity_mul_const_left _ (Real.exp_ne_zero _) y₀ y

end EndpointDensityAndGauge

end Papers.arxiv_2609_19679
end
