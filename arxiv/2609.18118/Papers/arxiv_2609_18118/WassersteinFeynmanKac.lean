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

public import Papers.arxiv_2609_18118.Defs
public import PaperLib.Analysis.ODE.RiccatiFlow
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import PaperLib.Probability.LogSobolev.BakryEmery
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discrete Feynman--Kac--Girsanov Recursion and Prékopa--Leindler Propagation

This module formalizes the discrete-time Feynman--Kac--Girsanov potential recursion and its
Prékopa--Leindler strong convexity propagation from Appendix A.1 of
`arXiv:2609.18118v1`:

1. **Prékopa--Leindler Schur-complement marginal propagation**: if
   $f(y, z) - \frac{1}{2\tau}\|y - z\|^2 - \frac{\kappa}{2}\|z\|^2$ is jointly convex on
   $E \times E$ with $\tau > 0$ and $\kappa > 0$, then
   $y \mapsto -\log \bigl(c \int_E \exp(-f(y, z))\,dz\bigr)$ is
   $\frac{\kappa}{1 + \tau\kappa}$-strongly convex for any constant $c > 0$ via
   `TauCeti.LogConcave.lintegral_prod_right`.
2. **Discrete Feynman--Kac--Girsanov potential recursion**: defines the Gaussian transition
   density normalized step $\mathcal{G}_{k+1}(y) = -\log((2\pi\tau)^{-d/2}\int \exp(-f)\,dz)$,
   links $\exp(-\mathcal{G}_{k+1}(y))$ to `TauCeti.heatKernel (τ / 2) (y - z)`, and inductively
   propagates strong convexity under Assumption 2(a) re-entry (`*_of_reentry`) without requiring
   initial $C^2$ or $L_0$-smoothness regularity on $V_0$.

## Main declarations

- `Papers.arxiv_2609_18118.strongConvexOn_neg_log_integral_gaussianKernel`,
  `Papers.arxiv_2609_18118.strongConvexOn_neg_log_const_mul_integral_gaussianKernel`
- `Papers.arxiv_2609_18118.fkWStepIntegrand`, `Papers.arxiv_2609_18118.fkWPotentialStep`,
  `Papers.arxiv_2609_18118.fkWPotentialIter`, `Papers.arxiv_2609_18118.fkWTerminalPotential`
- `Papers.arxiv_2609_18118.exp_neg_fkWPotentialStep_eq_integral_heatKernel`
- `Papers.arxiv_2609_18118.fkWPotentialStep_strongConvexOn`,
  `Papers.arxiv_2609_18118.fkWPotentialIter_strongConvexOn_of_reentry`,
  `Papers.arxiv_2609_18118.fkWTerminalPotential_strongConvexOn_of_reentry`
- `Papers.arxiv_2609_18118.fkWPotentialIter_strongConvexOn`,
  `Papers.arxiv_2609_18118.fkWTerminalPotential_strongConvexOn`

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Appendix A.1 (`\label{sec:proofWlogconc}`, lines 614–770, Eqs. (22)–(29),
    `\label{eq:overdamped}`–`\label{eq:finalcn}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ODE Set Topology

namespace Papers.arxiv_2609_18118

section PrekopaLeindlerSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma gaussian_schur_complement_identity {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (y z : E) :
    ‖y - z‖ ^ 2 / (2 * τ) + (κ / 2) * ‖z‖ ^ 2 - (κ / (2 * (1 + τ * κ))) * ‖y‖ ^ 2 =
      ((1 + τ * κ) / (2 * τ)) * ‖z - (1 + τ * κ)⁻¹ • y‖ ^ 2 := by
  have h1 : 0 < 1 + τ * κ := by positivity
  have hne1 : 1 + τ * κ ≠ 0 := h1.ne'
  have hneτ : τ ≠ 0 := hτ.ne'
  have hyz : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y z + ‖z‖ ^ 2 := norm_sub_sq_real y z
  have hzs : ‖z - (1 + τ * κ)⁻¹ • y‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * ((1 + τ * κ)⁻¹ * inner ℝ z y) + ((1 + τ * κ)⁻¹) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr h1.le), mul_pow]
  rw [hyz, hzs, real_inner_comm z y]
  field_simp
  ring

private lemma convexOn_univ_norm_sq_comp_linear (L : (E × E) →ₗ[ℝ] E) :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖L p‖ ^ 2) := by
  have hconv : ConvexOn ℝ Set.univ (fun w : E ↦ ‖w‖ ^ 2) :=
    (convexOn_univ_norm).pow (fun x _ ↦ norm_nonneg x) 2
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  exact hconv.2 (mem_univ (L p)) (mem_univ (L q)) ha hb hab

section FiniteDimPrekopaLeindler

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma slice_strongConvexOn_of_joint {f : E × E → ℝ} {τ κ : ℝ} (hτ : 0 < τ)
    (hconv : ConvexOn ℝ Set.univ
      (fun p : E × E ↦ f p - ‖p.1 - p.2‖ ^ 2 / (2 * τ) - (κ / 2) * ‖p.2‖ ^ 2)) (y : E) :
    StrongConvexOn Set.univ κ (fun z : E ↦ f (y, z)) := by
  rw [strongConvexOn_iff_convex]
  have hslice_conv : ConvexOn ℝ Set.univ
      (fun z : E ↦ f (y, z) - ‖y - z‖ ^ 2 / (2 * τ) - (κ / 2) * ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have h2 := hconv.2 (mem_univ (y, z₁)) (mem_univ (y, z₂)) ha hb hab
    simpa [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab] using h2
  have hquad_y : ConvexOn ℝ Set.univ (fun z : E ↦ ‖y - z‖ ^ 2 / (2 * τ)) := by
    have hneg : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z - y‖ ^ 2) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only
      have hcomb : (a • z₁ + b • z₂) - y = a • (z₁ - y) + b • (z₂ - y) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hcomb]
      exact ((convexOn_univ_norm).pow (fun x _ ↦ norm_nonneg x) 2).2
        (mem_univ _) (mem_univ _) ha hb hab
    have hdiv : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z - y‖ ^ 2 / (2 * τ)) := by
      simpa [div_eq_inv_mul] using hneg.smul (inv_nonneg.mpr (by positivity : 0 ≤ 2 * τ))
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [norm_sub_rev, norm_sub_rev y z₁, norm_sub_rev y z₂]
    exact hdiv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  have htot := hslice_conv.add hquad_y
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have h1' := htot.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  dsimp at h1' ⊢
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma strongConvexOn_univ_const_add {κ : ℝ} {g : E → ℝ} (c : ℝ)
    (hg : StrongConvexOn Set.univ κ g) :
    StrongConvexOn Set.univ κ (fun y : E ↦ c + g y) := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hg ⊢
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hc_eq : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Schur-complement Prékopa--Leindler marginal strong convexity**: if
$f : E \times E \to \mathbb{R}$ is continuous and
$(y, z) \mapsto f(y, z) - \frac{1}{2\tau}\|y - z\|^2 - \frac{\kappa}{2}\|z\|^2$
is convex on $E \times E$ with $\tau > 0$ and $\kappa > 0$, then the log-marginal potential
$\mathcal{G}(y) := -\log \int_E \exp(-f(y, z))\,d\mathrm{volume}(z)$ is
$\frac{\kappa}{1 + \tau\kappa}$-strongly convex on $E$. -/
theorem strongConvexOn_neg_log_integral_gaussianKernel {f : E × E → ℝ} {τ κ : ℝ}
    (hτ : 0 < τ) (hκ : 0 < κ) (hf_cont : Continuous f)
    (hconv : ConvexOn ℝ Set.univ
      (fun p : E × E ↦ f p - ‖p.1 - p.2‖ ^ 2 / (2 * τ) - (κ / 2) * ‖p.2‖ ^ 2)) :
    StrongConvexOn Set.univ (κ / (1 + τ * κ))
      (fun y : E ↦ -Real.log (∫ z : E, Real.exp (-f (y, z)) ∂volume)) := by
  have h1 : 0 < 1 + τ * κ := by positivity
  set γ : ℝ := κ / (1 + τ * κ)
  set L : (E × E) →ₗ[ℝ] E := LinearMap.snd ℝ E E - (1 + τ * κ)⁻¹ • LinearMap.fst ℝ E E
  set q : (E × E) → ℝ := fun p ↦ ((1 + τ * κ) / (2 * τ)) * ‖L p‖ ^ 2
  have hq_conv : ConvexOn ℝ Set.univ q :=
    (convexOn_univ_norm_sq_comp_linear L).smul (by positivity)
  set ftilde : (E × E) → ℝ := fun p ↦ f p - (γ / 2) * ‖p.1‖ ^ 2
  have hftilde_eq : ∀ p : E × E,
      ftilde p = (f p - ‖p.1 - p.2‖ ^ 2 / (2 * τ) - (κ / 2) * ‖p.2‖ ^ 2) + q p := by
    intro p
    dsimp [ftilde, q, L, γ]
    have hschur := gaussian_schur_complement_identity hτ hκ p.1 p.2
    linarith [show κ / (1 + τ * κ) / 2 * ‖p.1‖ ^ 2 = κ / (2 * (1 + τ * κ)) * ‖p.1‖ ^ 2 by
      have h1ne : 1 + τ * κ ≠ 0 := h1.ne'
      field_simp]
  have hftilde_conv : ConvexOn ℝ Set.univ ftilde := by
    have hsum := hconv.add hq_conv
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    rw [hftilde_eq, hftilde_eq, hftilde_eq]
    exact hsum.2 (mem_univ p₁) (mem_univ p₂) ha hb hab
  have hslice_sc : ∀ y : E, StrongConvexOn Set.univ κ (fun z : E ↦ f (y, z)) :=
    slice_strongConvexOn_of_joint hτ hconv
  have hint_pos : ∀ y : E,
      Integrable (fun z : E ↦ Real.exp (-f (y, z))) volume ∧
        0 < ∫ z : E, Real.exp (-f (y, z)) ∂volume := by
    intro y
    refine ⟨(hslice_sc y).integrable_exp_neg hκ, ?_⟩
    rw [← logConcavePartition_def]
    exact (hslice_sc y).logConcavePartition_pos hκ
  let Φ : E × E → ENNReal := fun p ↦ ENNReal.ofReal (Real.exp (-ftilde p))
  have hΦ_meas : Measurable Φ :=
    ((Real.continuous_exp.comp (hf_cont.sub
      (continuous_const.mul
        (continuous_norm.comp continuous_fst |>.pow 2))).neg).measurable).ennreal_ofReal
  have hΦ_lc : TauCeti.LogConcave Φ := by
    rw [TauCeti.logConcave_def]
    intro p₁ p₂ a b ha hb hab
    dsimp [Φ]
    have he₁ : 0 ≤ Real.exp (-ftilde p₁) := Real.exp_nonneg _
    have he₂ : 0 ≤ Real.exp (-ftilde p₂) := Real.exp_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg he₁ ha,
      ENNReal.ofReal_rpow_of_nonneg he₂ hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg he₁ a)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcv := hftilde_conv.2 (mem_univ p₁) (mem_univ p₂) ha hb hab
    simp only [smul_eq_mul] at hcv
    linarith
  have hmarg_lc : TauCeti.LogConcave (fun y : E ↦ ∫⁻ z : E, Φ (y, z) ∂volume) :=
    hΦ_lc.lintegral_prod_right (fun θ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume E h0 h1) hΦ_meas
  have hmarg_eq : ∀ y : E,
      (∫⁻ z : E, Φ (y, z) ∂volume) =
        ENNReal.ofReal (Real.exp ((γ / 2) * ‖y‖ ^ 2) *
          ∫ z : E, Real.exp (-f (y, z)) ∂volume) := by
    intro y
    have hpt : ∀ z : E,
        Φ (y, z) = ENNReal.ofReal (Real.exp ((γ / 2) * ‖y‖ ^ 2) * Real.exp (-f (y, z))) := by
      intro z
      dsimp [Φ, ftilde]
      rw [← Real.exp_add]
      ring_nf
    simp_rw [hpt]
    have hint_y : Integrable
        (fun z : E ↦ Real.exp ((γ / 2) * ‖y‖ ^ 2) * Real.exp (-f (y, z))) volume :=
      (hint_pos y).1.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_of_all _ fun z ↦ by positivity), integral_const_mul]
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hlc := TauCeti.logConcave_def.mp hmarg_lc ha hb hab (x := y₁) (y := y₂)
  rw [hmarg_eq y₁, hmarg_eq y₂, hmarg_eq (a • y₁ + b • y₂)] at hlc
  set I₁ := ∫ z : E, Real.exp (-f (y₁, z)) ∂volume
  set I₂ := ∫ z : E, Real.exp (-f (y₂, z)) ∂volume
  set Iab := ∫ z : E, Real.exp (-f (a • y₁ + b • y₂, z)) ∂volume
  have hI₁ : 0 < I₁ := (hint_pos y₁).2
  have hI₂ : 0 < I₂ := (hint_pos y₂).2
  have hIab : 0 < Iab := (hint_pos (a • y₁ + b • y₂)).2
  have hnn₁ : 0 ≤ Real.exp ((γ / 2) * ‖y₁‖ ^ 2) * I₁ := by positivity
  have hnn₂ : 0 ≤ Real.exp ((γ / 2) * ‖y₂‖ ^ 2) * I₂ := by positivity
  have hnnab : 0 ≤ Real.exp ((γ / 2) * ‖a • y₁ + b • y₂‖ ^ 2) * Iab := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hnn₁ ha,
    ENNReal.ofReal_rpow_of_nonneg hnn₂ hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn₁ a),
    ENNReal.ofReal_le_ofReal_iff hnnab] at hlc
  have hlog := Real.log_le_log (by positivity) hlc
  rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hI₁) _).ne'
      (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hI₂) _).ne',
    Real.log_rpow (mul_pos (Real.exp_pos _) hI₁),
    Real.log_rpow (mul_pos (Real.exp_pos _) hI₂),
    Real.log_mul (Real.exp_pos _).ne' hI₁.ne',
    Real.log_mul (Real.exp_pos _).ne' hI₂.ne',
    Real.log_mul (Real.exp_pos _).ne' hIab.ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at hlog
  dsimp [γ] at hlog ⊢
  linarith

/-- **Normalized Schur-complement Prékopa--Leindler marginal strong convexity**: multiplying the
marginal integral by any strictly positive constant $c > 0$ preserves
$\frac{\kappa}{1 + \tau\kappa}$-strong convexity of
$y \mapsto -\log\bigl(c \int_E \exp(-f(y, z))\,d\mathrm{volume}(z)\bigr)$. -/
theorem strongConvexOn_neg_log_const_mul_integral_gaussianKernel
    {f : E × E → ℝ} {τ κ c : ℝ}
    (hτ : 0 < τ) (hκ : 0 < κ) (hc : 0 < c) (hf_cont : Continuous f)
    (hconv : ConvexOn ℝ Set.univ
      (fun p : E × E ↦ f p - ‖p.1 - p.2‖ ^ 2 / (2 * τ) - (κ / 2) * ‖p.2‖ ^ 2)) :
    StrongConvexOn Set.univ (κ / (1 + τ * κ))
      (fun y : E ↦ -Real.log (c * ∫ z : E, Real.exp (-f (y, z)) ∂volume)) := by
  have hunnorm := strongConvexOn_neg_log_integral_gaussianKernel hτ hκ hf_cont hconv
  have hshift := strongConvexOn_univ_const_add (-Real.log c) hunnorm
  have hcongr :
      (fun y : E ↦ -Real.log (c * ∫ z : E, Real.exp (-f (y, z)) ∂volume)) =
        fun y : E ↦ -Real.log c + -Real.log (∫ z : E, Real.exp (-f (y, z)) ∂volume) := by
    ext y
    have hslice : StrongConvexOn Set.univ κ (fun z : E ↦ f (y, z)) :=
      slice_strongConvexOn_of_joint hτ hconv y
    have hpos : 0 < ∫ z : E, Real.exp (-f (y, z)) ∂volume := by
      rw [← logConcavePartition_def]
      exact hslice.logConcavePartition_pos hκ
    rw [Real.log_mul hc.ne' hpos.ne']
    ring
  rw [hcongr]
  exact hshift

end FiniteDimPrekopaLeindler

end PrekopaLeindlerSchur

section FeynmanKacRecursion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_univ_snd {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ φ p.2) :=
  ⟨convex_univ, fun p _ q _ _ _ ha hb hab ↦ hφ.2 (mem_univ p.2) (mem_univ q.2) ha hb hab⟩

private lemma smooth_upper_sub_convexOn {V : E → ℝ} {L : ℝ} (hV : ContDiff ℝ 2 V)
    (hupper : ∀ x v : E, hessianPotential V x v v ≤ L * ‖v‖ ^ 2) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (L / 2) * ‖x‖ ^ 2 - V x) := by
  rw [← strongConvexOn_zero]
  have hnorm_sq : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) :=
    ContDiff.norm_sq (𝕜 := ℝ) (contDiff_id : ContDiff ℝ 2 (fun x : E ↦ x))
  have hC2 : ContDiff ℝ 2 (fun x : E ↦ (L / 2) * ‖x‖ ^ 2 - V x) :=
    (contDiff_const.mul hnorm_sq).sub hV
  refine MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge hC2 fun x v ↦ ?_
  rw [zero_mul]
  have h1 : ∀ y : E, HasFDerivAt (fun z : E ↦ (L / 2) * ‖z‖ ^ 2)
      ((L / 2) • (2 • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ E))) y :=
    fun y ↦ ((hasFDerivAt_id y).norm_sq).const_mul (L / 2)
  have hq_fderiv : fderiv ℝ (fun y : E ↦ (L / 2) * ‖y‖ ^ 2) =
      fun y : E ↦ L • innerSL ℝ y := by
    funext y
    ext w
    rw [(h1 y).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, smul_eq_mul]
    ring
  have hq_fderiv2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ (L / 2) * ‖y‖ ^ 2)) x v v = L * ‖v‖ ^ 2 := by
    rw [hq_fderiv]
    have hd : HasFDerivAt (fun y : E ↦ L • innerSL ℝ y) (L • innerSL ℝ) x :=
      (innerSL ℝ).hasFDerivAt.const_smul L
    rw [hd.fderiv]
    change L * inner ℝ v v = L * ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  have hsub_fd : fderiv ℝ (fun y : E ↦ (L / 2) * ‖y‖ ^ 2 - V y) =
      fun y : E ↦ fderiv ℝ (fun z : E ↦ (L / 2) * ‖z‖ ^ 2) y - fderiv ℝ V y := by
    funext y
    exact fderiv_sub
      ((contDiff_const.mul hnorm_sq).differentiable (by norm_num) y)
      (hV.differentiable (by norm_num) y)
  rw [hsub_fd]
  have hd2 : HasFDerivAt
      (fun y : E ↦ fderiv ℝ (fun z : E ↦ (L / 2) * ‖z‖ ^ 2) y - fderiv ℝ V y)
      (fderiv ℝ (fderiv ℝ (fun z : E ↦ (L / 2) * ‖z‖ ^ 2)) x - fderiv ℝ (fderiv ℝ V) x) x :=
    ((contDiff_const.mul hnorm_sq).fderiv_right (m := 1) le_rfl |>.differentiable
      one_ne_zero x).hasFDerivAt.sub
      ((hV.fderiv_right (m := 1) le_rfl |>.differentiable one_ne_zero x).hasFDerivAt)
  rw [hd2.fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  rw [hq_fderiv2]
  have hle := hupper x v
  rw [hessianPotential_def] at hle
  linarith

section FiniteDimRecursion

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Single-step Feynman--Kac--Girsanov joint integrand
$\frac{\|y - z\|^2}{2\tau} + \frac{\tau}{2} R(z) + G(z)$ from Appendix A.1. -/
@[expose] def fkWStepIntegrand (V_π : E → ℝ) (τ : ℝ) (G : E → ℝ) (y z : E) : ℝ :=
  ‖y - z‖ ^ 2 / (2 * τ) + (τ / 2) * schrodingerKinetic V_π z + G z

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding lemma for `fkWStepIntegrand`. -/
theorem fkWStepIntegrand_def (V_π : E → ℝ) (τ : ℝ) (G : E → ℝ) (y z : E) :
    fkWStepIntegrand V_π τ G y z =
      ‖y - z‖ ^ 2 / (2 * τ) + (τ / 2) * schrodingerKinetic V_π z + G z :=
  rfl

/-- Single-step Feynman--Kac--Girsanov log-marginal update
$\mathcal{G}_{k+1}(y) := -\log \bigl((2\pi\tau)^{-d/2} \int_E \exp\bigl(-\frac{\|y - z\|^2}{2\tau}
- \frac{\tau}{2} R(z) - \mathcal{G}_k(z)\bigr)\,dz\bigr)$. -/
@[expose] def fkWPotentialStep (V_π : E → ℝ) (τ : ℝ) (G : E → ℝ) (y : E) : ℝ :=
  -Real.log ((2 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∫ z : E, Real.exp (-fkWStepIntegrand V_π τ G y z) ∂volume)

/-- Definitional unfolding lemma for `fkWPotentialStep`. -/
theorem fkWPotentialStep_def (V_π : E → ℝ) (τ : ℝ) (G : E → ℝ) (y : E) :
    fkWPotentialStep V_π τ G y =
      -Real.log ((2 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ z : E, Real.exp (-fkWStepIntegrand V_π τ G y z) ∂volume) :=
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma convexOn_univ_norm_sub_sq_div {τ : ℝ} (hτ : 0 < τ) (y : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ ‖y - z‖ ^ 2 / (2 * τ)) := by
  have hneg : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z - y‖ ^ 2) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only
    have hcomb : (a • z₁ + b • z₂) - y = a • (z₁ - y) + b • (z₂ - y) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hcomb]
    exact ((convexOn_univ_norm).pow (fun x _ ↦ norm_nonneg x) 2).2
      (mem_univ _) (mem_univ _) ha hb hab
  have hdiv : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z - y‖ ^ 2 / (2 * τ)) := by
    simpa [div_eq_inv_mul] using hneg.smul (inv_nonneg.mpr (by positivity : 0 ≤ 2 * τ))
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [norm_sub_rev, norm_sub_rev y z₁, norm_sub_rev y z₂]
  exact hdiv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab

/-- Heat-kernel representation of `Real.exp (-fkWPotentialStep V_π τ G y)`:
$$\exp(-\mathcal{G}_{k+1}(y)) = \int_E p_{\tau/2}(y - z) \exp\bigl(-\frac{\tau}{2} R(z)
- \mathcal{G}_k(z)\bigr)\,dz.$$ -/
theorem exp_neg_fkWPotentialStep_eq_integral_heatKernel {V_π : E → ℝ} {τ κ : ℝ}
    {G : E → ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hG_sc : StrongConvexOn Set.univ κ (fun z : E ↦ (τ / 2) * schrodingerKinetic V_π z + G z))
    (y : E) :
    Real.exp (-fkWPotentialStep V_π τ G y) =
      ∫ z : E, TauCeti.heatKernel (τ / 2) (y - z) *
        Real.exp (-((τ / 2) * schrodingerKinetic V_π z + G z)) ∂volume := by
  have hslice_sc : StrongConvexOn Set.univ κ (fkWStepIntegrand V_π τ G y) := by
    rw [strongConvexOn_iff_convex]
    have hsum := (convexOn_univ_norm_sub_sq_div hτ y).add (strongConvexOn_iff_convex.mp hG_sc)
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have h2 := hsum.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
    dsimp [fkWStepIntegrand] at h2 ⊢
    linarith
  have hint_pos : 0 < ∫ z : E, Real.exp (-fkWStepIntegrand V_π τ G y z) ∂volume := by
    rw [← logConcavePartition_def]
    exact hslice_sc.logConcavePartition_pos hκ
  have hc_pos : 0 < (2 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [fkWPotentialStep_def, neg_neg, Real.exp_log (mul_pos hc_pos hint_pos), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [fkWStepIntegrand_def, TauCeti.heatKernel_apply]
  have hbase : 4 * Real.pi * (τ / 2) = 2 * Real.pi * τ := by ring
  have hexp_eq : -fkWStepIntegrand V_π τ G y z =
      (-‖y - z‖ ^ 2 / (4 * (τ / 2))) + (-((τ / 2) * schrodingerKinetic V_π z + G z)) := by
    rw [fkWStepIntegrand_def]
    ring
  rw [hbase, ← fkWStepIntegrand_def, hexp_eq, Real.exp_add]
  ring

/-- Single-step strong convexity propagation for `fkWPotentialStep`: if
$z \mapsto \frac{\tau}{2} R(z) + G(z)$ is continuous and $\kappa$-strongly convex with
$\tau > 0$ and $\kappa > 0$, then `fkWPotentialStep V_π τ G` is
$\frac{\kappa}{1 + \tau\kappa}$-strongly convex on $E$. -/
theorem fkWPotentialStep_strongConvexOn {V_π : E → ℝ} {τ κ : ℝ} {G : E → ℝ}
    (hτ : 0 < τ) (hκ : 0 < κ) (hR_cont : Continuous (schrodingerKinetic V_π))
    (hG_cont : Continuous G)
    (h_sc : StrongConvexOn Set.univ κ
      (fun z : E ↦ (τ / 2) * schrodingerKinetic V_π z + G z)) :
    StrongConvexOn Set.univ (κ / (1 + τ * κ)) (fkWPotentialStep V_π τ G) := by
  have hc_pos : 0 < (2 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hf_cont : Continuous (fun p : E × E ↦ fkWStepIntegrand V_π τ G p.1 p.2) := by
    dsimp only [fkWStepIntegrand]
    fun_prop
  have hconv : ConvexOn ℝ Set.univ
      (fun p : E × E ↦ fkWStepIntegrand V_π τ G p.1 p.2 -
        ‖p.1 - p.2‖ ^ 2 / (2 * τ) - (κ / 2) * ‖p.2‖ ^ 2) := by
    have hsub := convexOn_univ_snd (strongConvexOn_iff_convex.mp h_sc)
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    have h2 := hsub.2 (mem_univ p₁) (mem_univ p₂) ha hb hab
    dsimp [fkWStepIntegrand] at h2 ⊢
    linarith
  simpa only [funext (fkWPotentialStep_def V_π τ G)] using
    strongConvexOn_neg_log_const_mul_integral_gaussianKernel hτ hκ hc_pos hf_cont hconv

/-- $k$-step Feynman--Kac--Girsanov potential $\mathcal{G}_k^{(\tau)}$ initialized at
$\mathcal{G}_0 = V_0 - \frac{1}{2} V_\pi$ (Appendix A.1, Eq. (20)). -/
@[expose] def fkWPotentialIter (V_π V_0 : E → ℝ) (τ : ℝ) : ℕ → E → ℝ
  | 0 => fun x ↦ V_0 x - (1 / 2 : ℝ) * V_π x
  | k + 1 => fkWPotentialStep V_π τ (fkWPotentialIter V_π V_0 τ k)

/-- Base case of `fkWPotentialIter` at index `0`. -/
@[simp]
theorem fkWPotentialIter_zero (V_π V_0 : E → ℝ) (τ : ℝ) (x : E) :
    fkWPotentialIter V_π V_0 τ 0 x = V_0 x - (1 / 2 : ℝ) * V_π x :=
  rfl

/-- Recursive step of `fkWPotentialIter` at index `k + 1`. -/
@[simp]
theorem fkWPotentialIter_succ (V_π V_0 : E → ℝ) (τ : ℝ) (k : ℕ) :
    fkWPotentialIter V_π V_0 τ (k + 1) =
      fkWPotentialStep V_π τ (fkWPotentialIter V_π V_0 τ k) :=
  rfl

/-- Terminal Feynman--Kac--Girsanov potential
$\mathcal{E}_N^{(\tau)}(x) := \frac{1}{2} V_\pi(x) + \mathcal{G}_N^{(\tau)}(x)$
approximating the Wasserstein gradient flow at time $t = N\tau / 2$. -/
@[expose] def fkWTerminalPotential (V_π V_0 : E → ℝ) (τ : ℝ) (N : ℕ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * V_π x + fkWPotentialIter V_π V_0 τ N x

/-- Definitional unfolding lemma for `fkWTerminalPotential`. -/
theorem fkWTerminalPotential_def (V_π V_0 : E → ℝ) (τ : ℝ) (N : ℕ) (x : E) :
    fkWTerminalPotential V_π V_0 τ N x =
      (1 / 2 : ℝ) * V_π x + fkWPotentialIter V_π V_0 τ N x :=
  rfl

private lemma fkWPotentialIter_one_strongConvexOn_of_reentry {V_π V_0 : E → ℝ}
    {α_π L_π δ α_d α_h τ : ℝ}
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (_hδ0 : 0 < δ) (hτ0 : 0 < τ) (hτδ : τ < δ)
    (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hα_h : 0 < α_h) (hH_cont : ContDiff ℝ 2 (schrodingerPotential V_π))
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (ha_nn : 0 ≤ wfrCZero α_d δ α_π + (τ / 2) * (α_h - L_π)) :
    StrongConvexOn Set.univ
      (riccatiWStep τ (α_h - L_π) (wfrCZero α_d δ α_π))
      (fkWPotentialIter V_π V_0 τ 1) := by
  let hα_π := hV_π.1
  let hαL_π := hV_π.2.1
  let hV_π_c2 := hV_π.2.2.1
  let hsc_π := hV_π.2.2.2.1
  set c₀ := wfrCZero α_d δ α_π
  set κ₁ := c₀ + (τ / 2) * (α_h - α_π)
  have hκ₁_pos : 0 < κ₁ := by
    dsimp [κ₁, c₀]
    rw [wfrCZero_def]
    nlinarith
  have hcont_Vπ : Continuous V_π := hV_π_c2.continuous
  have hcont_diff : Continuous (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x) :=
    hsc_diff.continuous_of_univ
  have hcont_V0 : Continuous V_0 := by
    have heq : V_0 = fun x ↦ (V_0 x - ((1 + δ) / 2) * V_π x) + ((1 + δ) / 2) * V_π x := by
      ext x; ring
    rw [heq]
    exact hcont_diff.add (continuous_const.mul hcont_Vπ)
  have hcont_R : Continuous (schrodingerKinetic V_π) := by
    have heq : schrodingerKinetic V_π = fun x ↦ schrodingerPotential V_π x - V_π x := by
      ext x; simp
    rw [heq]
    exact hH_cont.continuous.sub hcont_Vπ
  have hcont_G0 : Continuous (fkWPotentialIter V_π V_0 τ 0) := by
    dsimp only [fkWPotentialIter]
    exact hcont_V0.sub (continuous_const.mul hcont_Vπ)
  have h_decomp : ∀ z : E,
      ((τ / 2) * schrodingerKinetic V_π z + fkWPotentialIter V_π V_0 τ 0 z) - (κ₁ / 2) * ‖z‖ ^ 2 =
        ((V_0 z - ((1 + δ) / 2) * V_π z) - (α_d / 2) * ‖z‖ ^ 2) +
          ((δ - τ) / 2) * (V_π z - (α_π / 2) * ‖z‖ ^ 2) +
          (τ / 2) * (schrodingerPotential V_π z - (α_h / 2) * ‖z‖ ^ 2) := by
    intro z
    dsimp only [fkWPotentialIter, κ₁, c₀]
    rw [schrodingerPotential_def, wfrCZero_def]
    ring
  have hc1 : ConvexOn ℝ Set.univ
      (fun z : E ↦ (V_0 z - ((1 + δ) / 2) * V_π z) - (α_d / 2) * ‖z‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hsc_diff
  have hc2 : ConvexOn ℝ Set.univ
      (fun z : E ↦ ((δ - τ) / 2) * (V_π z - (α_π / 2) * ‖z‖ ^ 2)) :=
    (strongConvexOn_iff_convex.mp hsc_π).smul (by linarith)
  have hc3 : ConvexOn ℝ Set.univ
      (fun z : E ↦ (τ / 2) * (schrodingerPotential V_π z - (α_h / 2) * ‖z‖ ^ 2)) :=
    (strongConvexOn_iff_convex.mp hsc_H).smul (by linarith)
  have h_sc : StrongConvexOn Set.univ κ₁
      (fun z : E ↦ (τ / 2) * schrodingerKinetic V_π z + fkWPotentialIter V_π V_0 τ 0 z) := by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only
    rw [h_decomp, h_decomp, h_decomp]
    exact ((hc1.add hc2).add hc3).2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  have hsc_step := fkWPotentialStep_strongConvexOn hτ0 hκ₁_pos hcont_R hcont_G0 h_sc
  have hmono : riccatiWStep τ (α_h - L_π) c₀ ≤ κ₁ / (1 + τ * κ₁) := by
    rw [riccatiWStep_def]
    set a := c₀ + (τ / 2) * (α_h - L_π)
    have ha_le : a ≤ κ₁ := by
      dsimp [a, κ₁]; nlinarith [hαL_π]
    have hden1 : 0 < 1 + τ * a := by positivity
    have hden2 : 0 < 1 + τ * κ₁ := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  exact hsc_step.mono hmono

/-- Inductive strong convexity propagation along the $N$-step Feynman--Kac--Girsanov recursion
$\mathcal{G}_k^{(\tau)}$ under Assumption 2(a) re-entry hypotheses (requiring no $C^2$ or
$L_0$-smoothness regularity on $V_0$). -/
theorem fkWPotentialIter_strongConvexOn_of_reentry {V_π V_0 : E → ℝ}
    {α_π L_π δ α_d α_h τ : ℝ}
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hδ0 : 0 < δ) (hτ0 : 0 < τ) (hτδ : τ < δ)
    (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hα_h : 0 < α_h) (hH_cont : ContDiff ℝ 2 (schrodingerPotential V_π))
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (ha_nn : 0 ≤ wfrCZero α_d δ α_π + (τ / 2) * (α_h - L_π))
    {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ j : ℕ, 1 ≤ j → j < k →
      0 < riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) j + (τ / 2) * (α_h - L_π)) :
    StrongConvexOn Set.univ
      (riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) k)
      (fkWPotentialIter V_π V_0 τ k) := by
  let hV_π_c2 := hV_π.2.2.1
  let hupper_π := hV_π.2.2.2.2
  have hcont_R : Continuous (schrodingerKinetic V_π) := by
    have heq : schrodingerKinetic V_π = fun x ↦ schrodingerPotential V_π x - V_π x := by
      ext x; simp
    rw [heq]
    exact hH_cont.continuous.sub hV_π_c2.continuous
  have hL_conv : ConvexOn ℝ Set.univ (fun x : E ↦ (L_π / 2) * ‖x‖ ^ 2 - V_π x) :=
    smooth_upper_sub_convexOn hV_π_c2 hupper_π
  induction k, hk using Nat.le_induction with
  | base =>
    exact fkWPotentialIter_one_strongConvexOn_of_reentry hV_π hδ0 hτ0 hτδ hα_d hsc_diff
      hα_h hH_cont hsc_H ha_nn
  | succ m hm ih =>
    have hsc_m := ih fun j hj1 hjm ↦ hpos j hj1 (Nat.lt_succ_of_lt hjm)
    set cm := riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) m
    set κm := cm + (τ / 2) * (α_h - L_π)
    have hκm_pos : 0 < κm := hpos m hm (Nat.lt_succ_self m)
    have hm_cont : Continuous (fkWPotentialIter V_π V_0 τ m) := hsc_m.continuous_of_univ
    have h_decomp : ∀ z : E,
        ((τ / 2) * schrodingerKinetic V_π z + fkWPotentialIter V_π V_0 τ m z) -
          (κm / 2) * ‖z‖ ^ 2 =
          (τ / 2) * (schrodingerPotential V_π z - (α_h / 2) * ‖z‖ ^ 2) +
            (τ / 2) * ((L_π / 2) * ‖z‖ ^ 2 - V_π z) +
            (fkWPotentialIter V_π V_0 τ m z - (cm / 2) * ‖z‖ ^ 2) := by
      intro z
      dsimp only [κm]
      rw [schrodingerPotential_def]
      ring
    have hc1 : ConvexOn ℝ Set.univ
        (fun z : E ↦ (τ / 2) * (schrodingerPotential V_π z - (α_h / 2) * ‖z‖ ^ 2)) :=
      (strongConvexOn_iff_convex.mp hsc_H).smul (by positivity)
    have hc2 : ConvexOn ℝ Set.univ
        (fun z : E ↦ (τ / 2) * ((L_π / 2) * ‖z‖ ^ 2 - V_π z)) :=
      hL_conv.smul (by positivity)
    have hc3 : ConvexOn ℝ Set.univ
        (fun z : E ↦ fkWPotentialIter V_π V_0 τ m z - (cm / 2) * ‖z‖ ^ 2) :=
      strongConvexOn_iff_convex.mp hsc_m
    have h_sc : StrongConvexOn Set.univ κm
        (fun z : E ↦ (τ / 2) * schrodingerKinetic V_π z + fkWPotentialIter V_π V_0 τ m z) := by
      rw [strongConvexOn_iff_convex]
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only
      rw [h_decomp, h_decomp, h_decomp]
      exact ((hc1.add hc2).add hc3).2 (mem_univ z₁) (mem_univ z₂) ha hb hab
    exact fkWPotentialStep_strongConvexOn hτ0 hκm_pos hcont_R hm_cont h_sc

/-- Strong convexity of the terminal Feynman--Kac--Girsanov potential
$\mathcal{E}_N^{(\tau)} = \frac{1}{2} V_\pi + \mathcal{G}_N^{(\tau)}$ under Assumption 2(a)
re-entry hypotheses (requiring no $C^2$ or $L_0$-smoothness regularity on $V_0$). -/
theorem fkWTerminalPotential_strongConvexOn_of_reentry {V_π V_0 : E → ℝ}
    {α_π L_π δ α_d α_h τ : ℝ}
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hδ0 : 0 < δ) (hτ0 : 0 < τ) (hτδ : τ < δ)
    (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hα_h : 0 < α_h) (hH_cont : ContDiff ℝ 2 (schrodingerPotential V_π))
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (ha_nn : 0 ≤ wfrCZero α_d δ α_π + (τ / 2) * (α_h - L_π))
    {N : ℕ} (hN : 1 ≤ N)
    (hpos : ∀ j : ℕ, 1 ≤ j → j < N →
      0 < riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) j + (τ / 2) * (α_h - L_π)) :
    StrongConvexOn Set.univ
      (α_π / 2 + riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) N)
      (fkWTerminalPotential V_π V_0 τ N) := by
  let hsc_π := hV_π.2.2.2.1
  have hG := fkWPotentialIter_strongConvexOn_of_reentry hV_π hδ0 hτ0 hτδ hα_d hsc_diff
    hα_h hH_cont hsc_H ha_nn hN hpos
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hsc_π hG ⊢
  have h1 := hsc_π.smul (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hsum := h1.add hG
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h2 := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
  dsimp [fkWTerminalPotential] at h2 ⊢
  ring_nf at h2 ⊢
  linarith

/-- Inductive strong convexity propagation along the $N$-step Feynman--Kac--Girsanov
potential recursion $\mathcal{G}_k^{(\tau)}$ (Appendix A.1, Eq. (21)). -/
theorem fkWPotentialIter_strongConvexOn {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h τ : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hτ0 : 0 < τ) (hτδ : τ < δ)
    (ha_nn : 0 ≤ wfrCZero α_d δ α_π + (τ / 2) * (α_h - L_π))
    {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ j : ℕ, 1 ≤ j → j < k →
      0 < riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) j + (τ / 2) * (α_h - L_π)) :
    StrongConvexOn Set.univ
      (riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) k)
      (fkWPotentialIter V_π V_0 τ k) := by
  obtain ⟨hV_π, _, hδ0, _, hα_d, hsc_diff, hα_h, hH_cont, hsc_H⟩ := hass
  exact fkWPotentialIter_strongConvexOn_of_reentry hV_π hδ0 hτ0 hτδ hα_d hsc_diff
    hα_h hH_cont hsc_H ha_nn hk hpos

/-- Strong convexity of the terminal Feynman--Kac--Girsanov potential
$\mathcal{E}_N^{(\tau)} = \frac{1}{2} V_\pi + \mathcal{G}_N^{(\tau)}$ (Appendix A.1, Eq. (23)). -/
theorem fkWTerminalPotential_strongConvexOn {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h τ : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hτ0 : 0 < τ) (hτδ : τ < δ)
    (ha_nn : 0 ≤ wfrCZero α_d δ α_π + (τ / 2) * (α_h - L_π))
    {N : ℕ} (hN : 1 ≤ N)
    (hpos : ∀ j : ℕ, 1 ≤ j → j < N →
      0 < riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) j + (τ / 2) * (α_h - L_π)) :
    StrongConvexOn Set.univ
      (α_π / 2 + riccatiWIter τ (α_h - L_π) (wfrCZero α_d δ α_π) N)
      (fkWTerminalPotential V_π V_0 τ N) := by
  obtain ⟨hV_π, _, hδ0, _, hα_d, hsc_diff, hα_h, hH_cont, hsc_H⟩ := hass
  exact fkWTerminalPotential_strongConvexOn_of_reentry hV_π hδ0 hτ0 hτδ hα_d hsc_diff
    hα_h hH_cont hsc_H ha_nn hN hpos

end FiniteDimRecursion

end FeynmanKacRecursion

end Papers.arxiv_2609_18118

end

end
