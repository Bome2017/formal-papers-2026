module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.WassersteinFlow
public import Papers.arxiv_2609_18118.LogConcaveDivergences
public import PaperLib.Analysis.ODE.RiccatiSplitting

import PaperLib.Probability.LogSobolev.BakryEmery
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_2609_18118.ParabolicConvexity

/-!
# Preservation of Log-Concavity under Fisher--Rao and WFR Gradient Flows

This module formalizes Section 2 (`\label{eq:fr_semigroup}`, lines 169–174), Section 3
(`\label{lem:FRlogconc}` and `\label{theo:logconc}`, lines 294–345), and Appendix A.2
(`\label{app:logconcuni}`, lines 824–922) of `arXiv:2609.18118v1`:

1. **Fisher--Rao exact semigroup and Lemma 2**:
   - `Papers.arxiv_2609_18118.frPotential`, `Papers.arxiv_2609_18118.frDensity`,
     `Papers.arxiv_2609_18118.frLogConcaveParam`: exact Fisher--Rao potential interpolation
     $V_t^{\mathrm{FR}} = (1 - e^{-t}) V_\pi + e^{-t} V_0$, normalized density
     $\rho_t^{\mathrm{FR}} \propto \pi^{1 - e^{-t}} \mu_0^{e^{-t}}$, and strong log-concavity
     modulus $\alpha_t^{\mathrm{FR}} = (1 - e^{-t})\alpha_\pi + e^{-t}\alpha_0 > 0$.
   - `Papers.arxiv_2609_18118.frPotential_strongConvexOn`,
     `Papers.arxiv_2609_18118.frPotential_hessian_lower`,
     `Papers.arxiv_2609_18118.solvesFisherRaoPDE_frDensity`: Lemma 2 preserving strong
     log-concavity for all $t \ge 0$ and verification that $\rho_t^{\mathrm{FR}}$ solves the
     Fisher--Rao gradient-flow PDE.
2. **Sequential Lie--Trotter W--FR splitting, step-size threshold, and Theorem 1**:
   - `Papers.arxiv_2609_18118.wfrSplitStepPotential`,
     `Papers.arxiv_2609_18118.wfrSplitStepPotential_strongConvexOn`,
     `Papers.arxiv_2609_18118.wfrSplitStepPotential_reentry_assWLC`: single-step W--FR
     curvature propagation and Assumption 2(a) re-entry (Eqs. (29)–(31)).
   - `Papers.arxiv_2609_18118.wfrSplitIterPotential`,
     `Papers.arxiv_2609_18118.wfrSplitIterPotential_strongConvexOn`: $N$-step sequential
     Lie--Trotter W--FR splitting curvature propagation driven by Lemma 1 Wasserstein substeps.
   - `Papers.arxiv_2609_18118.wfr_stepSize_fixedPoint_and_converse`,
     `Papers.arxiv_2609_18118.wfr_stepSize_uniform_horizon_of_fixedPoint`: step-size threshold
     dichotomy ($b^2 < \alpha_\pi / 4$ gives a positive fixed point $\tau_\infty^* > 0$, whereas
     $b^2 > \alpha_\pi / 4$ forces geometric decay and finite total horizon
     $\sum_{k=0}^\infty \tau_k^* < \infty$, Eqs. (33)–(35)).
   - `Papers.arxiv_2609_18118.wfrAlpha_zero`,
     `Papers.arxiv_2609_18118.wfrFlow_preserves_logConcave_uniform`,
     `Papers.arxiv_2609_18118.wfrFlow_asymptotic_strongConvex_gt_half`,
     `Papers.arxiv_2609_18118.solvesWFRGradientFlowPDE_stationary_logConcaveDensity`: Theorem 1
     establishing uniform-in-time $\alpha_t$-strong log-concavity directly from
     `SolvesWFRGradientFlowPDE` via Korevaar's parabolic maximum principle (`ParabolicConvexity`),
     alongside the Appendix A.2 Lie--Trotter splitting recursion
     (`wfrSplitIterPotential_strongConvexOn`, `wfr_stepSize_fixedPoint_and_converse`, etc.), for
     all $t > 0$ with $\alpha_\infty > \alpha_\pi / 2$.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 2 (`\label{eq:fr_semigroup}`, lines 169–174): `frPotential`, `frDensity`,
    `frDensity_eq_proportional_pow`, `solvesFisherRaoPDE_frDensity`.
  - Section 3 (`\label{lem:FRlogconc}`, lines 294–312): `frLogConcaveParam`,
    `frLogConcaveParam_pos`, `frPotential_strongConvexOn`, `frPotential_hessian_lower`.
  - Section 3 (`\label{theo:logconc}`, lines 317–345) and Appendix A.2 (`\label{app:logconcuni}`,
    lines 824–922): `wfrSplitStepPotential`, `wfrSplitStepPotential_strongConvexOn`,
    `wfrSplitStepPotential_reentry_assWLC`, `wfrSplitIterPotential`,
    `wfrSplitIterPotential_strongConvexOn`, `wfr_stepSize_fixedPoint_and_converse`,
    `wfr_stepSize_uniform_horizon_of_fixedPoint`, `wfrAlpha_zero`,
    `wfrFlow_preserves_logConcave_uniform`, `wfrFlow_asymptotic_strongConvex_gt_half`,
    `solvesWFRGradientFlowPDE_stationary_logConcaveDensity`.
-/

public section

noncomputable section

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2609_18118

section FisherRaoSemigroup

section BasicFRDefs

variable {E : Type*}

/-- Exact Fisher--Rao potential interpolation
$V_t^{\mathrm{FR}}(x) := (1 - e^{-t}) V_\pi(x) + e^{-t} V_0(x)$ from Eq. (4) and Lemma 2. -/
@[expose] def frPotential (V_π V_0 : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - Real.exp (-t)) * V_π x + Real.exp (-t) * V_0 x

/-- Definitional unfolding lemma for `frPotential`. -/
theorem frPotential_def (V_π V_0 : E → ℝ) (t : ℝ) (x : E) :
    frPotential V_π V_0 t x = (1 - Real.exp (-t)) * V_π x + Real.exp (-t) * V_0 x :=
  rfl

/-- Pointwise evaluation of `frPotential`. -/
@[simp]
theorem frPotential_apply (V_π V_0 : E → ℝ) (t : ℝ) (x : E) :
    frPotential V_π V_0 t x = (1 - Real.exp (-t)) * V_π x + Real.exp (-t) * V_0 x :=
  rfl

/-- At $t = 0$, the Fisher--Rao potential equals the initial potential $V_0$. -/
@[simp]
theorem frPotential_zero (V_π V_0 : E → ℝ) :
    frPotential V_π V_0 0 = V_0 := by
  ext x
  simp

/-- Exact Fisher--Rao semigroup density
$\rho_t^{\mathrm{FR}}(x) := \mathrm{logConcaveDensity}(V_t^{\mathrm{FR}})(x) \propto
\pi(x)^{1 - e^{-t}} \mu_0(x)^{e^{-t}}$ (Eq. (4)). -/
@[expose] def frDensity [MeasureSpace E] (V_π V_0 : E → ℝ) (t : ℝ) : E → ℝ :=
  MeasureTheory.logConcaveDensity (frPotential V_π V_0 t)

/-- Definitional unfolding lemma for `frDensity`. -/
theorem frDensity_def [MeasureSpace E] (V_π V_0 : E → ℝ) (t : ℝ) :
    frDensity V_π V_0 t = MeasureTheory.logConcaveDensity (frPotential V_π V_0 t) :=
  rfl

/-- Pointwise evaluation of `frDensity`. -/
@[simp]
theorem frDensity_apply [MeasureSpace E] (V_π V_0 : E → ℝ) (t : ℝ) (x : E) :
    frDensity V_π V_0 t x = MeasureTheory.logConcaveDensity (frPotential V_π V_0 t) x :=
  rfl

/-- Fisher--Rao strong log-concavity modulus
$\alpha_t^{\mathrm{FR}} := (1 - e^{-t}) \alpha_\pi + e^{-t} \alpha_0$ (Lemma 2). -/
@[expose] def frLogConcaveParam (α_π α_0 t : ℝ) : ℝ :=
  (1 - Real.exp (-t)) * α_π + Real.exp (-t) * α_0

/-- Definitional unfolding lemma for `frLogConcaveParam`. -/
theorem frLogConcaveParam_def (α_π α_0 t : ℝ) :
    frLogConcaveParam α_π α_0 t = (1 - Real.exp (-t)) * α_π + Real.exp (-t) * α_0 :=
  rfl

/-- At $t = 0$, `frLogConcaveParam` equals $\alpha_0$. -/
@[simp]
theorem frLogConcaveParam_zero (α_π α_0 : ℝ) :
    frLogConcaveParam α_π α_0 0 = α_0 := by
  simp [frLogConcaveParam]

/-- Strict positivity $\alpha_t^{\mathrm{FR}} > 0$ for all $t \ge 0$ when $\alpha_\pi > 0$ and
$\alpha_0 > 0$ (Lemma 2). -/
theorem frLogConcaveParam_pos {α_π α_0 t : ℝ} (hα_π : 0 < α_π) (hα_0 : 0 < α_0) (ht : 0 ≤ t) :
    0 < frLogConcaveParam α_π α_0 t := by
  rw [frLogConcaveParam_def]
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : 0 ≤ (1 - Real.exp (-t)) * α_π := mul_nonneg (by linarith) hα_π.le
  have h2 : 0 < Real.exp (-t) * α_0 := mul_pos hexp_pos hα_0
  linarith

end BasicFRDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Twice continuous differentiability of `frPotential V_π V_0 t` when $V_\pi$ and $V_0$ are
$C^2$. -/
theorem frPotential_contDiff {V_π V_0 : E → ℝ} (hV_π : ContDiff ℝ 2 V_π)
    (hV_0 : ContDiff ℝ 2 V_0) (t : ℝ) :
    ContDiff ℝ 2 (frPotential V_π V_0 t) :=
  (contDiff_const.mul hV_π).add (contDiff_const.mul hV_0)

private lemma strongConvexOn_const_mul {c κ : ℝ} {f : E → ℝ}
    (hc : 0 ≤ c) (hf : StrongConvexOn Set.univ κ f) :
    StrongConvexOn Set.univ (c * κ) (fun x ↦ c * f x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]

/-- **Lemma 2**: if $V_\pi$ and $V_0$ satisfy Assumption 1 with
parameters $(\alpha_\pi, L_\pi)$ and $(\alpha_0, L_0)$, then for every $t \ge 0$, the Fisher--Rao
potential $V_t^{\mathrm{FR}}$ is $\alpha_t^{\mathrm{FR}}$-strongly convex on $E$ with
$\alpha_t^{\mathrm{FR}} = (1 - e^{-t}) \alpha_\pi + e^{-t} \alpha_0 > 0$. -/
theorem frPotential_strongConvexOn {V_π V_0 : E → ℝ} {α_π L_π α_0 L_0 t : ℝ}
    (hπ : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (h0 : StrongLogConcaveSmoothPotential V_0 α_0 L_0)
    (ht : 0 ≤ t) :
    StrongConvexOn Set.univ (frLogConcaveParam α_π α_0 t) (frPotential V_π V_0 t) := by
  obtain ⟨_, _, _, hsc_π, _⟩ := hπ
  obtain ⟨_, _, _, hsc_0, _⟩ := h0
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left
    (hsc_π.2 (mem_univ x) (mem_univ y) ha hb hab) (by linarith : 0 ≤ 1 - Real.exp (-t))
  have h2 := mul_le_mul_of_nonneg_left
    (hsc_0.2 (mem_univ x) (mem_univ y) ha hb hab) (Real.exp_pos (-t)).le
  simp only [frLogConcaveParam_def, frPotential_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- **Lemma 2 Hessian bound**: for every $t \ge 0$ and $x, v \in E$,
$\nabla^2 V_t^{\mathrm{FR}}(x)[v, v] \ge \alpha_t^{\mathrm{FR}} \|v\|^2$. -/
theorem frPotential_hessian_lower {V_π V_0 : E → ℝ} {α_π L_π α_0 L_0 t : ℝ}
    (hπ : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (h0 : StrongLogConcaveSmoothPotential V_0 α_0 L_0)
    (ht : 0 ≤ t) (x v : E) :
    frLogConcaveParam α_π α_0 t * ‖v‖ ^ 2 ≤ hessianPotential (frPotential V_π V_0 t) x v v :=
  hessianPotential_ge_of_strongConvexOn
    (frPotential_contDiff hπ.2.2.1 h0.2.2.1 t) (frPotential_strongConvexOn hπ h0 ht) x v

section FisherRaoPDESolution

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact multiplicative semigroup representation (Eq. (4)) for
$t \ge 0$: $\rho_t^{\mathrm{FR}}(x) = \frac{Z_\pi^{1 - e^{-t}} Z_0^{e^{-t}}}{Z_t}
\rho_\pi(x)^{1 - e^{-t}} \rho_0(x)^{e^{-t}}$. -/
theorem frDensity_eq_proportional_pow {V_π V_0 : E → ℝ} {α_π L_π α_0 L_0 t : ℝ}
    (hπ : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (h0 : StrongLogConcaveSmoothPotential V_0 α_0 L_0) (ht : 0 ≤ t) (x : E) :
    frDensity V_π V_0 t x =
      (logConcavePartition V_π ^ (1 - Real.exp (-t)) *
          logConcavePartition V_0 ^ Real.exp (-t) /
          logConcavePartition (frPotential V_π V_0 t)) *
        (logConcaveDensity V_π x ^ (1 - Real.exp (-t)) *
          logConcaveDensity V_0 x ^ Real.exp (-t)) := by
  have hZπ : 0 < logConcavePartition V_π := hπ.2.2.2.1.logConcavePartition_pos hπ.1
  have hZ0 : 0 < logConcavePartition V_0 := h0.2.2.2.1.logConcavePartition_pos h0.1
  have hZt : 0 < logConcavePartition (frPotential V_π V_0 t) :=
    (frPotential_strongConvexOn hπ h0 ht).logConcavePartition_pos
      (frLogConcaveParam_pos hπ.1 h0.1 ht)
  rw [frDensity_apply, logConcaveDensity_apply, logConcaveDensity_apply, logConcaveDensity_apply,
    frPotential_apply, Real.mul_rpow (inv_nonneg.mpr hZπ.le) (Real.exp_pos _).le,
    Real.mul_rpow (inv_nonneg.mpr hZ0.le) (Real.exp_pos _).le,
    Real.inv_rpow hZπ.le, Real.inv_rpow hZ0.le,
    ← Real.exp_mul, ← Real.exp_mul, neg_add, Real.exp_add]
  have h1 : (logConcavePartition V_π ^ (1 - Real.exp (-t))) ≠ 0 :=
    (Real.rpow_pos_of_pos hZπ _).ne'
  have h2 : (logConcavePartition V_0 ^ Real.exp (-t)) ≠ 0 :=
    (Real.rpow_pos_of_pos hZ0 _).ne'
  field_simp [h1, h2, hZt.ne']

private lemma integrable_one_add_norm_sq_mul_exp_neg {W : E → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hW : StrongConvexOn Set.univ κ W) :
    Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) * Real.exp (-W y)) volume := by
  have _ : IsProbabilityMeasure (logConcaveMeasure W) :=
    hW.isProbabilityMeasure_logConcaveMeasure hκ
  have hZ : 0 < logConcavePartition W := hW.logConcavePartition_pos hκ
  have hint_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) (logConcaveMeasure W) :=
    (hW.memLp_id_two_logConcaveMeasure hκ).norm.integrable_sq
  rw [logConcaveMeasure_def, integrable_withDensity_iff
    hW.continuous_logConcaveDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_sq
  have hint_sq_exp : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (-W y)) volume := by
    have hmul := hint_sq.const_mul (logConcavePartition W)
    refine hmul.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hW.logConcaveDensity_pos hκ y).le, logConcaveDensity_apply]
    field_simp [hZ.ne']
  have htot := (hW.integrable_exp_neg hκ).add hint_sq_exp
  refine htot.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma frPotential_strongConvexOn_small_neg {V_π V_0 : E → ℝ} {α_π L_π α_0 L_0 : ℝ}
    (hπ : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (h0 : StrongLogConcaveSmoothPotential V_0 α_0 L_0) :
    ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε →
      StrongConvexOn Set.univ (min α_π α_0 / 2) (frPotential V_π V_0 s) := by
  obtain ⟨hα_π, hαL_π, hV_π, hsc_π, hupper_π⟩ := hπ
  obtain ⟨hα_0, hαL_0, hV_0, hsc_0, hupper_0⟩ := h0
  set κmin : ℝ := min α_π α_0 / 2
  have hmin_pos : 0 < min α_π α_0 := lt_min hα_π hα_0
  have hκmin : 0 < κmin := by dsimp [κmin]; positivity
  have hL_conv : ConvexOn ℝ Set.univ (fun y : E ↦ (L_π / 2) * ‖y‖ ^ 2 - V_π y) := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    have hV1 : Differentiable ℝ V_π := hV_π.differentiable (by norm_num)
    have hV2 : Differentiable ℝ (fderiv ℝ V_π) :=
      (hV_π.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    let v : E := y₂ - y₁
    let γ : ℝ → E := fun r ↦ y₁ + r • v
    have hγ (r : ℝ) : HasDerivAt γ v r :=
      (((hasDerivAt_id' r).smul_const v).const_add y₁).congr_deriv (one_smul ℝ v)
    have hnorm_sq (r : ℝ) : ‖γ r‖ ^ 2 = ‖y₁‖ ^ 2 + 2 * ⟪y₁, v⟫_ℝ * r + ‖v‖ ^ 2 * r ^ 2 := by
      dsimp only [γ]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    let g : ℝ → ℝ := fun r ↦ (L_π / 2) * ‖γ r‖ ^ 2 - V_π (γ r)
    let g' : ℝ → ℝ := fun r ↦ L_π * (⟪y₁, v⟫_ℝ + ‖v‖ ^ 2 * r) - fderiv ℝ V_π (γ r) v
    let g'' : ℝ → ℝ := fun r ↦ L_π * ‖v‖ ^ 2 - hessianPotential V_π (γ r) v v
    have hg_deriv (r : ℝ) : HasDerivAt g (g' r) r := by
      have hq : HasDerivAt (fun s ↦ (L_π / 2) * ‖γ s‖ ^ 2)
          (L_π * (⟪y₁, v⟫_ℝ + ‖v‖ ^ 2 * r)) r := by
        rw [show (fun s ↦ (L_π / 2) * ‖γ s‖ ^ 2) =
            fun s ↦ (L_π / 2) * (‖y₁‖ ^ 2 + 2 * ⟪y₁, v⟫_ℝ * s + ‖v‖ ^ 2 * s ^ 2) from
          funext fun s ↦ by rw [hnorm_sq s]]
        exact ((((hasDerivAt_id r).const_mul (2 * ⟪y₁, v⟫_ℝ)).const_add (‖y₁‖ ^ 2)).add
          (((hasDerivAt_id r).pow 2).const_mul (‖v‖ ^ 2)) |>.const_mul (L_π / 2)).congr_deriv
          (by simp; ring)
      exact hq.sub ((hV1 (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ r))
    have hg'_deriv (r : ℝ) : HasDerivAt g' (g'' r) r := by
      have hlin : HasDerivAt (fun s ↦ L_π * (⟪y₁, v⟫_ℝ + ‖v‖ ^ 2 * s)) (L_π * ‖v‖ ^ 2) r := by
        simpa using (((hasDerivAt_id r).const_mul (‖v‖ ^ 2)).const_add ⟪y₁, v⟫_ℝ).const_mul L_π
      have hψ' : HasDerivAt (fun s ↦ fderiv ℝ V_π (γ s) v)
          (hessianPotential V_π (γ r) v v) r := by
        rw [hessianPotential_def]
        exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt r
          ((hV2 (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ r))
      exact hlin.sub hψ'
    have hg'_mono : Monotone g' := fun r₁ r₂ hr ↦ by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact le_rfl
      · exact (monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
          (fun r _ ↦ (hg'_deriv r).continuousAt.continuousWithinAt)
          (fun r _ ↦ (hg'_deriv r).differentiableAt.differentiableWithinAt)
          (fun r _ ↦ by rw [(hg'_deriv r).deriv]; exact sub_nonneg.mpr (hupper_π (γ r) v)))
          ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    have hb_lt1 : b < 1 := by linarith
    obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope g g' hb_pos
      (fun r _ ↦ (hg_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hg_deriv r)
    obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope g g' hb_lt1
      (fun r _ ↦ (hg_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hg_deriv r)
    have h1 : g b - g 0 = b * g' ξ₁ := by rw [hslope1, sub_zero]; field_simp
    have h2 : g 1 - g b = a * g' ξ₂ := by
      have h1b : 1 - b = a := by linarith
      rw [hslope2, h1b]; field_simp
    have hξ'_le : g' ξ₁ ≤ g' ξ₂ := hg'_mono (lt_trans hξ₁.2 hξ₂.1).le
    have hmul : a * b * g' ξ₁ ≤ a * b * g' ξ₂ :=
      mul_le_mul_of_nonneg_left hξ'_le (mul_pos ha_pos hb_pos).le
    have hb2 : b * g 1 - b * g b = a * b * g' ξ₂ :=
      calc b * g 1 - b * g b = b * (g 1 - g b) := by ring
        _ = b * (a * g' ξ₂) := by rw [h2]
        _ = a * b * g' ξ₂ := by ring
    have ha1 : a * g b - a * g 0 = a * b * g' ξ₁ :=
      calc a * g b - a * g 0 = a * (g b - g 0) := by ring
        _ = a * (b * g' ξ₁) := by rw [h1]
        _ = a * b * g' ξ₁ := by ring
    have hab_g : a * g b + b * g b = g b :=
      calc a * g b + b * g b = (a + b) * g b := by ring
        _ = g b := by rw [hab, one_mul]
    have hcomb : g b ≤ a * g 0 + b * g 1 := by
      linarith
    have hγ0 : γ 0 = y₁ := by simp [γ]
    have hγ1 : γ 1 = y₂ := by simp [γ, v]
    have hγb : γ b = a • y₁ + b • y₂ := by
      dsimp only [γ, v]
      calc y₁ + b • (y₂ - y₁) = (1 : ℝ) • y₁ + b • (y₂ - y₁) := by rw [one_smul]
        _ = (a + b) • y₁ + b • (y₂ - y₁) := by rw [hab]
        _ = a • y₁ + b • y₂ := by module
    simp only [g, hγ0, hγ1, hγb, smul_eq_mul] at hcomb ⊢
    exact hcomb
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s) * α_0 - (Real.exp (-s) - 1) * L_π) := by
    fun_prop
  have h0_val : (fun s : ℝ ↦ Real.exp (-s) * α_0 - (Real.exp (-s) - 1) * L_π) 0 = α_0 := by simp
  have h0_gt : κmin < α_0 := by
    have : min α_π α_0 ≤ α_0 := min_le_right _ _
    dsimp [κmin]; linarith [hmin_pos]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hcont.continuousAt (x := 0)) ((α_0 - κmin) / 2) (by linarith))
  refine ⟨δ / 2, half_pos hδ_pos, fun s hs ↦ ?_⟩
  by_cases hs0 : 0 ≤ s
  · have hsc_s := frPotential_strongConvexOn
      ⟨hα_π, hαL_π, hV_π, hsc_π, hupper_π⟩ ⟨hα_0, hαL_0, hV_0, hsc_0, hupper_0⟩ hs0
    refine hsc_s.mono ?_
    rw [frLogConcaveParam_def]
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : (1 - Real.exp (-s)) * min α_π α_0 ≤ (1 - Real.exp (-s)) * α_π :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : Real.exp (-s) * min α_π α_0 ≤ Real.exp (-s) * α_0 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hexp_pos.le
    dsimp [κmin]
    linarith
  · push Not at hs0
    have h_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      linarith
    have h_close := hδ h_dist
    rw [Real.dist_eq, h0_val] at h_close
    have hcoeff_ge : κmin ≤ Real.exp (-s) * α_0 - (Real.exp (-s) - 1) * L_π := by
      linarith [(abs_lt.mp h_close).1, h0_gt]
    have he1 : 0 ≤ Real.exp (-s) - 1 := by
      linarith [Real.one_le_exp (by linarith : 0 ≤ -s)]
    have hc1 : ConvexOn ℝ Set.univ
        (fun y : E ↦ Real.exp (-s) * (V_0 y - (α_0 / 2) * ‖y‖ ^ 2)) :=
      (strongConvexOn_iff_convex.mp hsc_0).smul (Real.exp_pos (-s)).le
    have hc2 : ConvexOn ℝ Set.univ
        (fun y : E ↦ (Real.exp (-s) - 1) * ((L_π / 2) * ‖y‖ ^ 2 - V_π y)) :=
      hL_conv.smul he1
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have hid : ∀ y : E, frPotential V_π V_0 s y - (κmin / 2) * ‖y‖ ^ 2 =
        Real.exp (-s) * (V_0 y - (α_0 / 2) * ‖y‖ ^ 2) +
          (Real.exp (-s) - 1) * ((L_π / 2) * ‖y‖ ^ 2 - V_π y) +
          ((Real.exp (-s) * α_0 - (Real.exp (-s) - 1) * L_π - κmin) / 2) * ‖y‖ ^ 2 := by
      intro y
      rw [frPotential_apply]
      ring
    have hc3 : ConvexOn ℝ Set.univ
        (fun y : E ↦ ((Real.exp (-s) * α_0 - (Real.exp (-s) - 1) * L_π - κmin) / 2) * ‖y‖ ^ 2) :=
      (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).smul (by linarith)
    dsimp only
    rw [hid, hid, hid]
    exact ((hc1.add hc2).add hc3).2 (mem_univ y₁) (mem_univ y₂) ha hb hab

/-- **Fisher--Rao PDE solution theorem (Eq. (4))**: on a
finite-dimensional real inner product space `E`, when $V_\pi$ and $V_0$ satisfy Assumption 1, the
exact Fisher--Rao semigroup density $\rho_t^{\mathrm{FR}}(x) = \mathrm{logConcaveDensity}(
(1 - e^{-t}) V_\pi + e^{-t} V_0)(x)$ solves the Fisher--Rao gradient-flow PDE
$\partial_t \rho_t = -\rho_t (\log(\rho_t / \pi) - \mathbb{E}_{\rho_t}[\log(\rho_t / \pi)])$
for all $t \ge 0$. -/
theorem solvesFisherRaoPDE_frDensity {V_π V_0 : E → ℝ} {α_π L_π α_0 L_0 : ℝ}
    (hπ : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (h0 : StrongLogConcaveSmoothPotential V_0 α_0 L_0) :
    SolvesFisherRaoPDE V_π (frDensity V_π V_0) := by
  obtain ⟨ε₀, hε₀_pos, hsc_small⟩ := frPotential_strongConvexOn_small_neg hπ h0
  obtain ⟨C_π, hC_π⟩ := hπ.exists_quad_upper_bound
  obtain ⟨C_0, hC_0⟩ := h0.exists_quad_upper_bound
  have hsc_π : StrongConvexOn Set.univ α_π V_π := hπ.2.2.2.1
  have hsc_0 : StrongConvexOn Set.univ α_0 V_0 := h0.2.2.2.1
  obtain ⟨x_π, hx_π, _⟩ := hsc_π.existsUnique_isMinOn_univ hπ.1
  obtain ⟨x_0, hx_0, _⟩ := hsc_0.existsUnique_isMinOn_univ h0.1
  have hVπ_low (y : E) : V_π x_π ≤ V_π y := by
    linarith [hsc_π.le_of_isMinOn_univ hx_π y, mul_nonneg (half_pos hπ.1).le (sq_nonneg ‖y - x_π‖)]
  have hV0_low (y : E) : V_0 x_0 ≤ V_0 y := by
    linarith [hsc_0.le_of_isMinOn_univ hx_0 y, mul_nonneg (half_pos h0.1).le (sq_nonneg ‖y - x_0‖)]
  let K : ℝ := max C_π 0 + max C_0 0 + |V_π x_π| + |V_0 x_0|
  have hK_nn : 0 ≤ K := by positivity
  have hdiff_bound : ∀ y : E, |V_0 y - V_π y| ≤ K * (1 + ‖y‖ ^ 2) := by
    intro y
    have h1 : |V_π y| ≤ (max C_π 0 + |V_π x_π|) * (1 + ‖y‖ ^ 2) := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have : 0 ≤ (max C_π 0 + |V_π x_π|) * ‖y‖ ^ 2 := by positivity
        linarith [hVπ_low y, neg_abs_le (V_π x_π), le_max_right C_π 0]
      · have : 0 ≤ |V_π x_π| * (1 + ‖y‖ ^ 2) := by positivity
        linarith [hC_π y, mul_le_mul_of_nonneg_right (le_max_left C_π 0)
          (by positivity : 0 ≤ 1 + ‖y‖ ^ 2)]
    have h2 : |V_0 y| ≤ (max C_0 0 + |V_0 x_0|) * (1 + ‖y‖ ^ 2) := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have : 0 ≤ (max C_0 0 + |V_0 x_0|) * ‖y‖ ^ 2 := by positivity
        linarith [hV0_low y, neg_abs_le (V_0 x_0), le_max_right C_0 0]
      · have : 0 ≤ |V_0 x_0| * (1 + ‖y‖ ^ 2) := by positivity
        linarith [hC_0 y, mul_le_mul_of_nonneg_right (le_max_left C_0 0)
          (by positivity : 0 ≤ 1 + ‖y‖ ^ 2)]
    have htri : |V_0 y - V_π y| ≤ |V_0 y| + |V_π y| := abs_sub _ _
    dsimp only [K]
    nlinarith [sq_nonneg ‖y‖]
  set κmin : ℝ := min α_π α_0 / 2
  have hmin_pos : 0 < min α_π α_0 := lt_min hπ.1 h0.1
  have hκmin : 0 < κmin := by dsimp [κmin]; positivity
  have hsc_ball : ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Metric.closedBall t ε₀,
      StrongConvexOn Set.univ κmin (frPotential V_π V_0 s) := by
    intro t ht s hs
    by_cases hs0 : 0 ≤ s
    · refine (frPotential_strongConvexOn hπ h0 hs0).mono ?_
      rw [frLogConcaveParam_def]
      have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
      have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : (1 - Real.exp (-s)) * min α_π α_0 ≤ (1 - Real.exp (-s)) * α_π :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : Real.exp (-s) * min α_π α_0 ≤ Real.exp (-s) * α_0 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hexp_pos.le
      dsimp [κmin]; linarith [hmin_pos]
    · push Not at hs0
      rw [Metric.mem_closedBall, Real.dist_eq] at hs
      have habs : |s| ≤ ε₀ := by
        rw [abs_of_neg hs0]
        linarith [(abs_le.mp hs).1]
      exact hsc_small s habs
  intro t ht x
  let F : ℝ → E → ℝ := fun s y ↦ Real.exp (-frPotential V_π V_0 s y)
  let F' : ℝ → E → ℝ := fun s y ↦
    Real.exp (-s) * (V_0 y - V_π y) * Real.exp (-frPotential V_π V_0 s y)
  have hF_deriv (y : E) (s : ℝ) : HasDerivAt (fun r : ℝ ↦ F r y) (F' s y) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -frPotential V_π V_0 r y)
        (Real.exp (-s) * (V_0 y - V_π y)) s := by
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      have hlin := ((hexp.const_sub 1).mul_const (V_π y)).add (hexp.mul_const (V_0 y))
      refine (hlin.neg.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv (by ring)
      simp [frPotential_apply]
    simpa only [F, F', Function.comp_def, mul_comm] using h1.exp
  have hsc_lo := hsc_ball t ht (t - ε₀)
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg,
      abs_of_pos hε₀_pos])
  have hsc_hi := hsc_ball t ht (t + ε₀)
    (by rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε₀_pos])
  let bound : E → ℝ := fun y ↦
    Real.exp (-(t - ε₀)) * K * (1 + ‖y‖ ^ 2) *
      (Real.exp (-frPotential V_π V_0 (t - ε₀) y) + Real.exp (-frPotential V_π V_0 (t + ε₀) y))
  have hbound_int : Integrable bound volume := by
    have h1 := integrable_one_add_norm_sq_mul_exp_neg hκmin hsc_lo
    have h2 := integrable_one_add_norm_sq_mul_exp_neg hκmin hsc_hi
    refine ((h1.add h2).const_mul (Real.exp (-(t - ε₀)) * K)).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [bound, Pi.add_apply]; ring
  have h_dom : ∀ᵐ y : E ∂volume, ∀ s ∈ Metric.ball t ε₀, ‖F' s y‖ ≤ bound y := by
    refine ae_of_all _ fun y s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_lo : t - ε₀ ≤ s := by linarith [(abs_lt.mp hs).1]
    have hs_hi : s ≤ t + ε₀ := by linarith [(abs_lt.mp hs).2]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-s) ≤ Real.exp (-(t - ε₀)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpot_exp : Real.exp (-frPotential V_π V_0 s y) ≤
        Real.exp (-frPotential V_π V_0 (t - ε₀) y) +
          Real.exp (-frPotential V_π V_0 (t + ε₀) y) := by
      rcases le_total 0 (V_0 y - V_π y) with hd | hd
      · have hle : frPotential V_π V_0 (t + ε₀) y ≤ frPotential V_π V_0 s y := by
          simp only [frPotential_apply]
          have : Real.exp (-(t + ε₀)) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
          nlinarith
        linarith [Real.exp_le_exp.mpr (neg_le_neg hle),
          Real.exp_pos (-frPotential V_π V_0 (t - ε₀) y)]
      · have hle : frPotential V_π V_0 (t - ε₀) y ≤ frPotential V_π V_0 s y := by
          simp only [frPotential_apply]
          have : Real.exp (-s) ≤ Real.exp (-(t - ε₀)) := Real.exp_le_exp.mpr (by linarith)
          nlinarith
        linarith [Real.exp_le_exp.mpr (neg_le_neg hle),
          Real.exp_pos (-frPotential V_π V_0 (t + ε₀) y)]
    calc Real.exp (-s) * |V_0 y - V_π y| * Real.exp (-frPotential V_π V_0 s y)
        ≤ (Real.exp (-(t - ε₀)) * (K * (1 + ‖y‖ ^ 2))) *
            (Real.exp (-frPotential V_π V_0 (t - ε₀) y) +
              Real.exp (-frPotential V_π V_0 (t + ε₀) y)) := by
          refine mul_le_mul (mul_le_mul hexp_le (hdiff_bound y) (abs_nonneg _)
            (Real.exp_pos _).le) hpot_exp (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-(t - ε₀)) * K * (1 + ‖y‖ ^ 2) *
            (Real.exp (-frPotential V_π V_0 (t - ε₀) y) +
              Real.exp (-frPotential V_π V_0 (t + ε₀) y)) := by ring
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      (Real.continuous_exp.comp
        ((frPotential_contDiff hπ.2.2.1 h0.2.2.1 s).continuous.neg)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    ((continuous_const.mul (h0.2.2.1.continuous.sub hπ.2.2.1.continuous)).mul
      (Real.continuous_exp.comp
        ((frPotential_contDiff hπ.2.2.1 h0.2.2.1 t).continuous.neg))).aestronglyMeasurable
  have hsc_t := frPotential_strongConvexOn hπ h0 ht
  have hα_t_pos : 0 < frLogConcaveParam α_π α_0 t := frLogConcaveParam_pos hπ.1 h0.1 ht
  obtain ⟨_, hZ_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hε₀_pos) hF_meas (hsc_t.integrable_exp_neg hα_t_pos)
    hF'_meas h_dom hbound_int (ae_of_all _ fun y s _ ↦ hF_deriv y s)
  have hZ_pos : 0 < logConcavePartition (frPotential V_π V_0 t) :=
    hsc_t.logConcavePartition_pos hα_t_pos
  have hZπ_pos : 0 < logConcavePartition V_π := hsc_π.logConcavePartition_pos hπ.1
  have hZ_int_eq : (∫ y : E, F t y ∂volume) = logConcavePartition (frPotential V_π V_0 t) :=
    (logConcavePartition_def _).symm
  have hZ_int_ne : (∫ y : E, F t y ∂volume) ≠ 0 := by
    rw [hZ_int_eq]; exact hZ_pos.ne'
  have hρ_eq : (fun s : ℝ ↦ frDensity V_π V_0 s x) =
      fun s : ℝ ↦ (∫ y : E, F s y ∂volume)⁻¹ * F s x := by
    ext s
    rw [frDensity_apply, logConcaveDensity_apply, logConcavePartition_def]
  rw [hρ_eq]
  have hρ_deriv := (hZ_deriv.inv hZ_int_ne).mul (hF_deriv x t)
  refine hρ_deriv.congr_deriv ?_
  rw [fisherRaoFlowOp_def, frDensity_def]
  have hlog_eq : ∀ y : E,
      Real.log (logConcaveDensity (frPotential V_π V_0 t) y / logConcaveDensity V_π y) =
        -Real.exp (-t) * (V_0 y - V_π y) +
          Real.log (logConcavePartition V_π / logConcavePartition (frPotential V_π V_0 t)) := by
    intro y
    rw [logConcaveDensity_apply, logConcaveDensity_apply]
    have hdiv :
        ((logConcavePartition (frPotential V_π V_0 t))⁻¹ *
            Real.exp (-frPotential V_π V_0 t y)) /
          ((logConcavePartition V_π)⁻¹ * Real.exp (-V_π y)) =
        Real.exp (-Real.exp (-t) * (V_0 y - V_π y)) *
          (logConcavePartition V_π / logConcavePartition (frPotential V_π V_0 t)) := by
      rw [frPotential_apply]
      have harg : -((1 - Real.exp (-t)) * V_π y + Real.exp (-t) * V_0 y) =
          -Real.exp (-t) * (V_0 y - V_π y) + -V_π y := by ring
      rw [harg, Real.exp_add]
      field_simp [hZ_pos.ne', hZπ_pos.ne']
    rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (div_pos hZπ_pos hZ_pos).ne', Real.log_exp]
  set C_t : ℝ := Real.log (logConcavePartition V_π / logConcavePartition (frPotential V_π V_0 t))
  have hint_term :
      Integrable (fun y : E ↦
        (-Real.exp (-t) * (V_0 y - V_π y)) *
          logConcaveDensity (frPotential V_π V_0 t) y) volume := by
    have h1 := integrable_one_add_norm_sq_mul_exp_neg hα_t_pos hsc_t
    have hdom_t : Integrable (fun y : E ↦
        (Real.exp (-t) * K * (logConcavePartition (frPotential V_π V_0 t))⁻¹) *
          ((1 + ‖y‖ ^ 2) * Real.exp (-frPotential V_π V_0 t y))) volume :=
      h1.const_mul _
    have hmeas_t : AEStronglyMeasurable (fun y : E ↦
        (-Real.exp (-t) * (V_0 y - V_π y)) * logConcaveDensity (frPotential V_π V_0 t) y) volume :=
      ((continuous_const.mul (h0.2.2.1.continuous.sub hπ.2.2.1.continuous)).mul
        (hsc_t.continuous_logConcaveDensity)).aestronglyMeasurable
    refine hdom_t.mono' hmeas_t (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (hsc_t.logConcaveDensity_pos hα_t_pos y), logConcaveDensity_apply]
    calc Real.exp (-t) * |V_0 y - V_π y| *
            ((logConcavePartition (frPotential V_π V_0 t))⁻¹ * Real.exp (-frPotential V_π V_0 t y))
        ≤ Real.exp (-t) * (K * (1 + ‖y‖ ^ 2)) *
            ((logConcavePartition (frPotential V_π V_0 t))⁻¹ *
              Real.exp (-frPotential V_π V_0 t y)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hdiff_bound y) (Real.exp_pos _).le)
            (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le)
      _ = Real.exp (-t) * K * (logConcavePartition (frPotential V_π V_0 t))⁻¹ *
            ((1 + ‖y‖ ^ 2) * Real.exp (-frPotential V_π V_0 t y)) := by ring
  have hint_const :
      Integrable (fun y : E ↦ C_t * logConcaveDensity (frPotential V_π V_0 t) y) volume :=
    (hsc_t.integrable_logConcaveDensity hα_t_pos).const_mul C_t
  have hE_log :
      (∫ y : E, Real.log (logConcaveDensity (frPotential V_π V_0 t) y /
          logConcaveDensity V_π y) * logConcaveDensity (frPotential V_π V_0 t) y ∂volume) =
        -(logConcavePartition (frPotential V_π V_0 t))⁻¹ * (∫ y : E, F' t y ∂volume) + C_t := by
    simp_rw [hlog_eq, add_mul]
    rw [integral_add hint_term hint_const, integral_const_mul,
      hsc_t.integral_logConcaveDensity hα_t_pos, mul_one]
    congr 1
    have hpt : (fun y : E ↦
        (-Real.exp (-t) * (V_0 y - V_π y)) * logConcaveDensity (frPotential V_π V_0 t) y) =
        fun y : E ↦ -(logConcavePartition (frPotential V_π V_0 t))⁻¹ * F' t y := by
      ext y
      dsimp only [F']
      rw [logConcaveDensity_apply]
      ring
    rw [hpt, integral_const_mul]
  rw [hE_log, hlog_eq x, hZ_int_eq, logConcaveDensity_apply]
  dsimp only [F, F', Pi.inv_apply]
  rw [hZ_int_eq]
  field_simp [hZ_pos.ne']
  ring

end FisherRaoPDESolution

end FisherRaoSemigroup

section WFRSplittingAndTheoremOne

section BasicSplitDefs

variable {E : Type*}

/-- Single-step sequential Lie--Trotter W--FR potential update: given the post-Wasserstein
potential $W_{\mathrm{step}}$, applies the exact Fisher--Rao step of size $\tau$, yielding
$F_{\mathrm{next}}(x) = (1 - e^{-\tau}) V_\pi(x) + e^{-\tau} W_{\mathrm{step}}(x)$. -/
@[expose] def wfrSplitStepPotential (V_π W_step : E → ℝ) (τ : ℝ) (x : E) : ℝ :=
  frPotential V_π W_step τ x

/-- Definitional unfolding lemma for `wfrSplitStepPotential`. -/
theorem wfrSplitStepPotential_def (V_π W_step : E → ℝ) (τ : ℝ) (x : E) :
    wfrSplitStepPotential V_π W_step τ x =
      (1 - Real.exp (-τ)) * V_π x + Real.exp (-τ) * W_step x := by
  rw [wfrSplitStepPotential, frPotential_def]

/-- Pointwise evaluation of `wfrSplitStepPotential`. -/
@[simp]
theorem wfrSplitStepPotential_apply (V_π W_step : E → ℝ) (τ : ℝ) (x : E) :
    wfrSplitStepPotential V_π W_step τ x =
      (1 - Real.exp (-τ)) * V_π x + Real.exp (-τ) * W_step x := by
  rw [wfrSplitStepPotential, frPotential_apply]

/-- Sequential Lie--Trotter W--FR splitting potential recursion (Appendix A.2, Eq. (24)):
starting from $F_0 = V_0$, step $k + 1$ applies the Wasserstein flow operator $S_W(\tau, \cdot)$
to the current iterate $F_k$ followed by an exact Fisher--Rao substep of duration $\tau$. -/
@[expose] def wfrSplitIterPotential (V_π : E → ℝ) (S_W : ℝ → (E → ℝ) → (E → ℝ))
    (V_0 : E → ℝ) (τ : ℝ) : ℕ → E → ℝ
  | 0 => V_0
  | k + 1 => wfrSplitStepPotential V_π (S_W τ (wfrSplitIterPotential V_π S_W V_0 τ k)) τ

/-- Base case of `wfrSplitIterPotential` at index `0`. -/
@[simp]
theorem wfrSplitIterPotential_zero (V_π : E → ℝ) (S_W : ℝ → (E → ℝ) → (E → ℝ))
    (V_0 : E → ℝ) (τ : ℝ) :
    wfrSplitIterPotential V_π S_W V_0 τ 0 = V_0 :=
  rfl

/-- Recursive step of `wfrSplitIterPotential` at index `k + 1`. -/
@[simp]
theorem wfrSplitIterPotential_succ (V_π : E → ℝ) (S_W : ℝ → (E → ℝ) → (E → ℝ))
    (V_0 : E → ℝ) (τ : ℝ) (k : ℕ) :
    wfrSplitIterPotential V_π S_W V_0 τ (k + 1) =
      wfrSplitStepPotential V_π (S_W τ (wfrSplitIterPotential V_π S_W V_0 τ k)) τ :=
  rfl

end BasicSplitDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step W--FR strong convexity propagation (Appendix A.2, Eqs. (26) & (31)): if $V_\pi$ is
$\alpha_\pi$-strongly convex and $W_{\mathrm{step}}$ is
$(\frac{\alpha_\pi}{2} + \mathrm{riccatiSplitWSubstep}(\tau, \alpha_h - L_\pi, c))$-strongly convex,
then $F_{\mathrm{next}}$ is
$(\frac{\alpha_\pi}{2} + \mathrm{riccatiSplitStep}(\tau, \alpha_\pi, \alpha_h - L_\pi,
c))$-strongly convex for all $\tau \ge 0$. -/
theorem wfrSplitStepPotential_strongConvexOn {V_π W_step : E → ℝ} {α_π α_h L_π c τ : ℝ}
    (hV_π : StrongConvexOn Set.univ α_π V_π)
    (hW : StrongConvexOn Set.univ (α_π / 2 + riccatiSplitWSubstep τ (α_h - L_π) c) W_step)
    (hτ : 0 ≤ τ) :
    StrongConvexOn Set.univ (α_π / 2 + riccatiSplitStep τ α_π (α_h - L_π) c)
      (wfrSplitStepPotential V_π W_step τ) := by
  have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : StrongConvexOn Set.univ ((1 - Real.exp (-τ)) * α_π)
      (fun x ↦ (1 - Real.exp (-τ)) * V_π x) :=
    strongConvexOn_const_mul (by linarith) hV_π
  have h2 : StrongConvexOn Set.univ
      (Real.exp (-τ) * (α_π / 2 + riccatiSplitWSubstep τ (α_h - L_π) c))
      (fun x ↦ Real.exp (-τ) * W_step x) :=
    strongConvexOn_const_mul (Real.exp_pos (-τ)).le hW
  have hsum := h1.add h2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at h ⊢
  rw [wfrSplitStepPotential_apply, wfrSplitStepPotential_apply, wfrSplitStepPotential_apply,
    riccatiSplitStep_def]
  have hid : α_π / 2 + ((1 - Real.exp (-τ)) * (α_π / 2) +
      Real.exp (-τ) * riccatiSplitWSubstep τ (α_h - L_π) c) =
      (1 - Real.exp (-τ)) * α_π +
        Real.exp (-τ) * (α_π / 2 + riccatiSplitWSubstep τ (α_h - L_π) c) := by ring
  rw [hid]
  linarith

/-- Assumption 2(a) re-entry after a single Lie--Trotter W--FR step (Appendix A.2, Eqs. (29)–(31)):
when $W_{\mathrm{step}} = \frac{1}{2} V_\pi + G_{\mathrm{step}}$ with $G_{\mathrm{step}}$
$\widehat{c}$-strongly convex ($\widehat{c} = \mathrm{riccatiSplitWSubstep}(\tau, \alpha_h - L_\pi,
c) > 0$), for every $0 < \delta_{\mathrm{next}} < 1 - e^{-\tau}$, the difference
$F_{\mathrm{next}} - \frac{1 + \delta_{\mathrm{next}}}{2} V_\pi$ is strongly convex with modulus
$\alpha_{d,\mathrm{next}} = \frac{1 - \delta_{\mathrm{next}} - e^{-\tau}}{2}\alpha_\pi +
e^{-\tau}\widehat{c} > 0$, satisfying
$\alpha_{d,\mathrm{next}} + \frac{\delta_{\mathrm{next}}}{2}\alpha_\pi =
\mathrm{riccatiSplitStep}(\tau, \alpha_\pi, \alpha_h - L_\pi, c)$. -/
theorem wfrSplitStepPotential_reentry_assWLC {V_π G_step : E → ℝ}
    {α_π α_h L_π c τ δ_next : ℝ}
    (hα_π : 0 < α_π) (hV_π : StrongConvexOn Set.univ α_π V_π)
    (hc_hat : 0 < riccatiSplitWSubstep τ (α_h - L_π) c)
    (hG : StrongConvexOn Set.univ (riccatiSplitWSubstep τ (α_h - L_π) c) G_step)
    (hδ0 : 0 < δ_next) (hδ1 : δ_next < 1 - Real.exp (-τ)) :
    let W_step : E → ℝ := fun x ↦ (1 / 2 : ℝ) * V_π x + G_step x
    let α_d_next : ℝ :=
      ((1 - δ_next - Real.exp (-τ)) / 2) * α_π +
        Real.exp (-τ) * riccatiSplitWSubstep τ (α_h - L_π) c
    0 < δ_next ∧ δ_next < 1 ∧ 0 < α_d_next ∧
      StrongConvexOn Set.univ α_d_next
        (fun x ↦ wfrSplitStepPotential V_π W_step τ x - ((1 + δ_next) / 2) * V_π x) ∧
      wfrCZero α_d_next δ_next α_π = riccatiSplitStep τ α_π (α_h - L_π) c := by
  dsimp only
  have hcoeff_pos : 0 < (1 - δ_next - Real.exp (-τ)) / 2 := by linarith
  have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
  refine ⟨hδ0, by linarith, by positivity, ?_, ?_⟩
  · have h1 : StrongConvexOn Set.univ (((1 - δ_next - Real.exp (-τ)) / 2) * α_π)
        (fun x ↦ ((1 - δ_next - Real.exp (-τ)) / 2) * V_π x) :=
      strongConvexOn_const_mul hcoeff_pos.le hV_π
    have h2 : StrongConvexOn Set.univ (Real.exp (-τ) * riccatiSplitWSubstep τ (α_h - L_π) c)
        (fun x ↦ Real.exp (-τ) * G_step x) :=
      strongConvexOn_const_mul hexp_pos.le hG
    have hsum := h1.add h2
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [Pi.add_apply, smul_eq_mul] at h ⊢
    rw [wfrSplitStepPotential_apply, wfrSplitStepPotential_apply, wfrSplitStepPotential_apply]
    linarith
  · rw [wfrCZero_def, riccatiSplitStep_def]
    ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma lt_riccatiWTanHorizon_of_substep_pos {b c τ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hτ0 : 0 ≤ τ) (hsmall : 2 * b * τ < Real.pi / 2)
    (hsol : 0 < riccatiWTanSol b c τ) :
    τ < riccatiWTanHorizon b c := by
  rw [riccatiWTanSol_def] at hsol
  have htan_pos : 0 < Real.tan (Real.arctan (c / b) - 2 * b * τ) :=
    pos_of_mul_pos_right hsol hb.le
  set θ : ℝ := Real.arctan (c / b) - 2 * b * τ
  have harc_nn : 0 ≤ Real.arctan (c / b) := Real.arctan_nonneg.mpr (div_nonneg hc.le hb.le)
  have harc_lt : Real.arctan (c / b) < Real.pi / 2 := Real.arctan_lt_pi_div_two (c / b)
  have hθ_lo : -(Real.pi / 2) < θ := by dsimp [θ]; linarith
  have hθ_hi : θ < Real.pi / 2 := by
    dsimp [θ]
    linarith [mul_nonneg (mul_nonneg zero_le_two hb.le) hτ0]
  have hθ_pos : 0 < θ := by
    by_contra hle
    push Not at hle
    have hsin : Real.sin θ ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [Real.pi_pos])
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
    have htan_le : Real.tan θ ≤ 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonpos_of_nonpos_of_nonneg hsin hcos.le
    linarith
  have h2bτ : 2 * b * τ < Real.arctan (c / b) := by dsimp [θ] at hθ_pos; linarith
  rw [riccatiWTanHorizon_def, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  linarith

/-- **$N$-step sequential Lie--Trotter W--FR splitting curvature propagation** (Appendix A.2,
Eqs. (26)–(31)): under Assumptions 1 and 2 and the subcritical condition
$(\alpha_h - L_\pi < 0 \implies (L_\pi - \alpha_h) / 2 < \alpha_\pi / 4)$, for every $t > 0$
and all sufficiently large $N \in \mathbb{N}$, if each Wasserstein substep $S_W(t/N, F_k)$ is the
Feynman--Kac--Girsanov limit of the Wasserstein gradient flow starting from $F_k$, then the
$N$-step sequential Lie--Trotter W--FR splitting potential $F_N^{(t/N)}$ is
$(\frac{\alpha_\pi}{2} + \mathrm{riccatiSplitIter}(t/N, \alpha_\pi, \alpha_h - L_\pi, c_0,
N))$-strongly convex on $E$. -/
theorem wfrSplitIterPotential_strongConvexOn {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h t : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (S_W : ℝ → (E → ℝ) → (E → ℝ)),
        (∀ k < N, ∀ x : E,
          Tendsto
            (fun M : ℕ ↦
              fkWTerminalPotential V_π
                (wfrSplitIterPotential V_π S_W V_0 (t / (N : ℝ)) k)
                (2 * (t / (N : ℝ)) / (M : ℝ)) M x)
            atTop
            (𝓝 (S_W (t / (N : ℝ)) (wfrSplitIterPotential V_π S_W V_0 (t / (N : ℝ)) k) x))) →
        StrongConvexOn Set.univ
          (α_π / 2 + riccatiSplitIter (t / (N : ℝ)) α_π (α_h - L_π) (wfrCZero α_d δ α_π) N)
          (wfrSplitIterPotential V_π S_W V_0 (t / (N : ℝ)) N) := by
  obtain ⟨hV_π, _, hδ0, _, hα_d, hsc_diff, hα_h, hH_cont, hsc_H⟩ := hass
  have hα_π : 0 < α_π := hV_π.1
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]; rw [wfrCZero_def]; positivity
  have hev := eventually_wfrSplitIter_pos hα_π hc₀ ht.le hη
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  set b := Real.sqrt ((L_π - α_h) / 2)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * b * t / Real.pi)
  refine eventually_atTop.mpr ⟨max N₀ (max N₁ 1), fun N hN S_W hSW ↦ ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set τ : ℝ := t / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos ht hN_pos
  have h2bτ_lt : 2 * b * τ < Real.pi / 2 := by
    have hlt1 : 4 * b * t / Real.pi < (N : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1)
    have hmul1 : 4 * b * t < (N : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hlt1
    dsimp [τ]
    rw [show 2 * b * (t / (N : ℝ)) = (4 * b * t) / (2 * (N : ℝ)) by ring,
      div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have h_ind : ∀ k ≤ N,
      ∃ δ_k α_dk : ℝ, 0 < δ_k ∧ 0 < α_dk ∧
        wfrCZero α_dk δ_k α_π = riccatiSplitIter τ α_π (α_h - L_π) c₀ k ∧
        StrongConvexOn Set.univ α_dk
          (fun x : E ↦ wfrSplitIterPotential V_π S_W V_0 τ k x - ((1 + δ_k) / 2) * V_π x) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨δ, α_d, hδ0, hα_d, rfl, ?_⟩
      simpa only [wfrSplitIterPotential_zero] using hsc_diff
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      obtain ⟨δ_k, α_dk, hδk, hαdk, hck_eq, hsc_k⟩ := ih hk_lt.le
      obtain ⟨hck_pos, hsub_pos⟩ := hN₀ N hN0 k hk_lt
      have hhor : α_h - L_π < 0 →
          τ < riccatiWTanHorizon (Real.sqrt ((L_π - α_h) / 2)) (wfrCZero α_dk δ_k α_π) := by
        intro hneg
        rw [hck_eq]
        have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
        have hsub_eq : riccatiSplitWSubstep τ (α_h - L_π)
            (riccatiSplitIter τ α_π (α_h - L_π) c₀ k) =
            riccatiWTanSol b (riccatiSplitIter τ α_π (α_h - L_π) c₀ k) τ := by
          rw [riccatiSplitWSubstep_def, ite_eq_left hneg]
          congr 1
          dsimp [b]; ring_nf
        exact lt_riccatiWTanHorizon_of_substep_pos hb_pos hck_pos hτ_pos.le h2bτ_lt
          (hsub_eq ▸ hsub_pos)
      have hG := wassersteinFlow_G_strongConvexOn_of_reentry hV_π hδk hτ_pos hαdk hsc_k
        hα_h hH_cont hsc_H hhor (hSW k hk_lt)
      rw [hck_eq] at hG
      set δ_next : ℝ := (1 - Real.exp (-τ)) / 2
      have hexp_lt : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hδ_next0 : 0 < δ_next := by dsimp [δ_next]; linarith
      have hδ_next1 : δ_next < 1 - Real.exp (-τ) := by dsimp [δ_next]; linarith
      obtain ⟨_, _, hαd_next, hsc_next, hc_next⟩ :=
        wfrSplitStepPotential_reentry_assWLC hα_π hV_π.2.2.2.1 hsub_pos hG hδ_next0 hδ_next1
      refine ⟨δ_next, _, hδ_next0, hαd_next, ?_, ?_⟩
      · rw [riccatiSplitIter_succ]
        exact hc_next
      · refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab' ↦ ?_⟩
        have h2 := hsc_next.2 (mem_univ x) (mem_univ y) ha hb' hab'
        have hW_id : (fun z : E ↦
            (1 / 2 : ℝ) * V_π z +
              (S_W τ (wfrSplitIterPotential V_π S_W V_0 τ k) z - (1 / 2 : ℝ) * V_π z)) =
            S_W τ (wfrSplitIterPotential V_π S_W V_0 τ k) := by
          ext z; ring
        rw [hW_id] at h2
        simpa only [wfrSplitIterPotential_succ] using h2
  obtain ⟨δ_N, α_dN, hδN, _, hcN_eq, hsc_N⟩ := h_ind N le_rfl
  have h1 : StrongConvexOn Set.univ (((1 + δ_N) / 2) * α_π)
      (fun x : E ↦ ((1 + δ_N) / 2) * V_π x) :=
    strongConvexOn_const_mul (by linarith) hV_π.2.2.2.1
  have hsum := hsc_N.add h1
  refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab' ↦ ?_⟩
  have h := hsum.2 (mem_univ x) (mem_univ y) ha hb' hab'
  simp only [Pi.add_apply, smul_eq_mul] at h ⊢
  have hid : α_π / 2 + riccatiSplitIter τ α_π (α_h - L_π) c₀ N =
      α_dN + ((1 + δ_N) / 2) * α_π := by
    rw [← hcN_eq, wfrCZero_def]; ring
  rw [hid]
  linarith

/-- Step-size threshold and fixed-point dichotomy (Appendix A.2, Eqs. (33)–(35)):
1. In the subcritical curvature-deficit regime $b^2 < \alpha_\pi / 4$, there exists a strictly
   positive fixed point $\tau_\infty^* > 0$ of $g(\tau) = \frac{1}{2b}\arctan\bigl(
   \frac{(1 - e^{-\tau})\alpha_\pi}{2b}\bigr)$.
2. In the supercritical regime $\alpha_\pi / 4 < b^2$, the threshold sequence
   $\tau_k^* = g^k(\tau_0^*)$ decays geometrically with ratio $\alpha_\pi / (4b^2) < 1$ and has
   finite total horizon $\sum_{k=0}^\infty \tau_k^* \le \frac{\tau_0^*}{1 - \alpha_\pi / (4b^2)}
   < \infty$. -/
theorem wfr_stepSize_fixedPoint_and_converse {b α_π : ℝ} (hb : 0 < b) (hα_π : 0 < α_π) :
    (b ^ 2 < α_π / 4 → ∃ τ_infty > 0, arctanExpThresholdMap b α_π τ_infty = τ_infty) ∧
    (α_π / 4 < b ^ 2 → ∀ τ₀ : ℝ, 0 ≤ τ₀ →
      (∀ k : ℕ, arctanExpThresholdIter b α_π τ₀ k ≤ (α_π / (4 * b ^ 2)) ^ k * τ₀) ∧
      Summable (arctanExpThresholdIter b α_π τ₀) ∧
      ∑' k : ℕ, arctanExpThresholdIter b α_π τ₀ k ≤ τ₀ / (1 - α_π / (4 * b ^ 2))) :=
  ⟨exists_pos_fixedPoint_arctanExpThreshold hb,
    fun hgt _ hτ₀ ↦ arctanExpThresholdIter_summable_of_gt hb hα_π hgt hτ₀⟩

/-- Uniform positive step-size invariance in the subcritical regime
(Appendix A.2, lines 906–908): whenever $0 < \tau < \min(\tau_1^*, g(\tau))$ with
$\tau_1^* = \mathrm{riccatiWTanHorizon}(b, c_0)$ and $g(\tau) = \mathrm{arctanExpThresholdMap}(b,
\alpha_\pi, \tau)$, the constant step size $\tau$ stays strictly below the blowup horizon
$\mathrm{riccatiWTanHorizon}(b, c_k)$ and preserves $\widehat{c}_{k+1} > 0$ at every Lie--Trotter
iteration $k \in \mathbb{N}$. -/
theorem wfr_stepSize_uniform_horizon_of_fixedPoint {b α_π c₀ τ : ℝ}
    (hb : 0 < b) (hα_π : 0 < α_π) (hc₀ : 0 < c₀)
    (hτ0 : 0 < τ) (hτ1 : τ < riccatiWTanHorizon b c₀)
    (hτmap : τ < arctanExpThresholdMap b α_π τ) :
    ∀ k : ℕ,
      τ < riccatiWTanHorizon b (riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ k) ∧
      0 < riccatiSplitWSubstep τ (-2 * b ^ 2) (riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ k) := by
  have hsub_eq : ∀ c : ℝ,
      riccatiSplitWSubstep τ (-2 * b ^ 2) c = riccatiWTanSol b c τ := by
    intro c
    rw [riccatiSplitWSubstep_def, ite_eq_left (by nlinarith : -2 * b ^ 2 < 0)]
    have hb_eq : Real.sqrt (-(-2 * b ^ 2) / 2) = b := by
      have : -(-2 * b ^ 2) / 2 = b ^ 2 := by ring
      rw [this, Real.sqrt_sq hb.le]
    rw [hb_eq]
  have hstep_rec : ∀ k : ℕ,
      τ < riccatiWTanHorizon b (riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ k) ∧
      0 < riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ k := by
    intro k
    induction k with
    | zero => exact ⟨hτ1, hc₀⟩
    | succ k ih =>
      have hchat_pos : 0 < riccatiWTanSol b (riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ k) τ :=
        riccatiWTanSol_pos hb ih.2 hτ0.le ih.1
      have hck1_gt : (1 - Real.exp (-τ)) * (α_π / 2) <
          riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ (k + 1) := by
        rw [riccatiSplitIter_succ, riccatiSplitStep_def, hsub_eq]
        linarith [mul_pos (Real.exp_pos (-τ)) hchat_pos]
      have hexp_lt1 : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hck1_pos : 0 < riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ (k + 1) := by
        have hpos1 : 0 < (1 - Real.exp (-τ)) * (α_π / 2) := by positivity
        linarith
      have hhor_gt : arctanExpThresholdMap b α_π τ <
          riccatiWTanHorizon b (riccatiSplitIter τ α_π (-2 * b ^ 2) c₀ (k + 1)) := by
        rw [arctanExpThresholdMap_def, riccatiWTanHorizon_def]
        refine mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) (by positivity)
        have hdiv : (1 - Real.exp (-τ)) * α_π / (2 * b) =
            ((1 - Real.exp (-τ)) * (α_π / 2)) / b := by ring
        rw [hdiv]
        exact div_lt_div_of_pos_right hck1_gt hb
      exact ⟨lt_trans hτmap hhor_gt, hck1_pos⟩
  intro k
  obtain ⟨hhor, hck⟩ := hstep_rec k
  rw [hsub_eq]
  exact ⟨hhor, riccatiWTanSol_pos hb hck hτ0.le hhor⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Initial value of `wfrAlpha` at $t = 0$: $\alpha_0 = \frac{\alpha_\pi}{2} + c_0$. -/
theorem wfrAlpha_zero {α_π α_d δ α_h L_π : ℝ} (hα_π : 0 < α_π)
    (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) :
    wfrAlpha α_π α_d δ α_h L_π 0 = α_π / 2 + wfrCZero α_d δ α_π := by
  have hr : 0 < wfrRateParam α_π α_h L_π := by
    by_cases hlt : α_h - L_π < 0
    · exact wfrRateParam_pos_of_lt hα_π hlt (hη hlt)
    · exact wfrRateParam_pos_of_nonneg hα_π (not_lt.mp hlt)
  rw [wfrAlpha_def, riccatiSplitSol_zero (by linarith)]

/-- **Theorem 1 (`\label{theo:logconc}`, WFR preserves strong log-concavity uniformly in
time)**: under Assumptions 1 and 2 (`WassersteinLogConcaveAssumptions`) and, in the negative
curvature-deficit regime $\alpha_h - L_\pi < 0$ only, the subcritical threshold
$b^2 < \alpha_\pi / 4$ where $b = \sqrt{|\alpha_h - L_\pi| / 2}$, for every $t > 0$, any
classical solution $\rho_s = \mathrm{logConcaveDensity}(V_s)$ of
`SolvesWFRGradientFlowPDE V_π (fun s ↦ logConcaveDensity (V s))` starting from $V_0$ with $C^2$
potentials, integrable $e^{-V_s}$, and uniform linear gradient growth on $[0, t]$ has $V_t$
$\alpha_t$-strongly convex on $E$ with
$\alpha_t = \mathrm{wfrAlpha}(\alpha_\pi, \alpha_d, \delta, \alpha_h, L_\pi, t) >
\alpha_\pi / 2$. -/
theorem wfrFlow_preserves_logConcave_uniform {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4)
    {t : ℝ} (ht : 0 < t)
    {V : ℝ → E → ℝ} (hV₀ : V 0 = V_0)
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ (wfrAlpha α_π α_d δ α_h L_π t) (V t) :=
  wfrPDE_preserves_logConcave_uniform hass hη ht hV₀ h_c2 h_int h_grad h_pde

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Asymptotic strong log-concavity improvement (Theorem 1, $\alpha_\infty > \alpha_\pi / 2$):
for every $\alpha_\pi > 0$ satisfying $(\alpha_h - L_\pi < 0 \implies (L_\pi - \alpha_h) / 2 <
\alpha_\pi / 4)$, the limiting WFR curvature modulus strictly exceeds $\alpha_\pi / 2$. -/
theorem wfrFlow_asymptotic_strongConvex_gt_half {α_π α_h L_π : ℝ}
    (hα_π : 0 < α_π) (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) :
    α_π / 2 < wfrAlphaInfty α_π α_h L_π := by
  refine half_mul_lt_wfrAlphaInfty ?_
  by_cases hlt : α_h - L_π < 0
  · exact wfrRateParam_pos_of_lt hα_π hlt (hη hlt)
  · exact wfrRateParam_pos_of_nonneg hα_π (not_lt.mp hlt)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- All-time strong log-concavity improvement (Theorem 1, $\alpha_t > \alpha_\pi / 2$ for all
$t \ge 0$). -/
theorem wfrFlow_strongConvex_gt_half_all_time {α_π α_d δ α_h L_π t : ℝ}
    (hα_π : 0 < α_π) (hδ : 0 < δ) (hα_d : 0 < α_d)
    (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) (ht : 0 ≤ t) :
    α_π / 2 < wfrAlpha α_π α_d δ α_h L_π t := by
  have hc₀ : 0 < wfrCZero α_d δ α_π := by rw [wfrCZero_def]; positivity
  refine half_mul_lt_wfrAlpha hc₀ ?_ ht
  by_cases hlt : α_h - L_π < 0
  · exact wfrRateParam_pos_of_lt hα_π hlt (hη hlt)
  · exact wfrRateParam_pos_of_nonneg hα_π (not_lt.mp hlt)

/-- Stationary equilibrium link for the WFR gradient-flow PDE: for any $C^2$
$\alpha_\pi$-strongly convex potential $V_\pi$, the target density
$\pi = \mathrm{logConcaveDensity}(V_\pi)$ is a stationary solution of
`SolvesWFRGradientFlowPDE V_π`. -/
theorem solvesWFRGradientFlowPDE_stationary_logConcaveDensity {V_π : E → ℝ} {α_π : ℝ}
    (hα_π : 0 < α_π) (hV_π_c2 : ContDiff ℝ 2 V_π) (hV_π : StrongConvexOn Set.univ α_π V_π) :
    SolvesWFRGradientFlowPDE V_π (fun _ ↦ logConcaveDensity V_π) := by
  have hw := solvesWassersteinPDE_stationary_logConcaveDensity hα_π hV_π_c2 hV_π
  intro t ht x
  have hw0 := hw t ht x
  have hfr0 : fisherRaoFlowOp V_π (logConcaveDensity V_π) x = 0 := by
    rw [fisherRaoFlowOp_def]
    have hdiv1 : ∀ y : E,
        Real.log (logConcaveDensity V_π y / logConcaveDensity V_π y) = 0 := fun y ↦ by
      rw [div_self (hV_π.logConcaveDensity_pos hα_π y).ne', Real.log_one]
    simp_rw [hdiv1, zero_mul, integral_zero, sub_zero, mul_zero]
  rw [hfr0, add_zero]
  exact hw0

end WFRSplittingAndTheoremOne

end Papers.arxiv_2609_18118

end

end
