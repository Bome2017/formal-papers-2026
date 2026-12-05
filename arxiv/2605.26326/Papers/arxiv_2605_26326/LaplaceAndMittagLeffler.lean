module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehad Alzabut, "Dynamic-memory fractional
   calculus via generator-based memory construction: operational theory, semigroup structure,
   and applications", arXiv:2605.26326v1, https://arxiv.org/abs/2605.26326v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2605_26326.Defs

import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamic-Memory Laplace Operational Calculus and Mittag–Leffler Functions

Formalizes Sections 3.6 and 3.7 of Alzabut (`arXiv:2605.26326`) with standard Lean axioms: the
unilateral real Laplace transform formulas for dynamic-memory fractional integrals
($\mathcal{DMFI}$) and Caputo dynamic-memory fractional derivatives ($\mathcal{C\;DMFD}$), the
Laplace-domain definition of dynamic-memory Mittag–Leffler functions ($\mathcal{DMMLF}$), their
reduction to the classical one-parameter Mittag–Leffler function when $\Phi(p) = p$, the Caputo
eigenvalue identity for $\Phi(p) = p$, and a complete analysis and counterexample for the
general $\mathcal{DMMLF}$ eigenvalue claim when $\Phi(p) \ne p$.

## Main declarations

- `realLaplaceTransform_dmfi`: $\mathcal{L}_{\mathbb{R}}\{\mathcal{I}_\Phi^\alpha x\}(p) =
  \Phi(p)^{-\alpha} \mathcal{L}_{\mathbb{R}}\{x\}(p)$ for $p > p_0$.
- `realLaplaceTransform_deriv`: integration-by-parts Laplace identity
  $\mathcal{L}_{\mathbb{R}}\{x'\}(p) = p \mathcal{L}_{\mathbb{R}}\{x\}(p) - x(0)$.
- `realLaplaceTransform_caputoDmfd`: $\mathcal{L}_{\mathbb{R}}\{{}^c\mathcal{D}_\Phi^\alpha x\}(p)
  = \Phi(p)^{\alpha - 1} (p \mathcal{L}_{\mathbb{R}}\{x\}(p) - x(0))$.
- `IsDMMLF`: Laplace-domain characterization of dynamic-memory Mittag–Leffler functions
  $E_{\Phi, \alpha}(\lambda, t)$.
- `isDMMLF_mittagLefflerOne`, `dmmlf_eq_mittagLefflerOne`: Laplace realization and Lerch
  uniqueness reduction to `Real.mittagLefflerOne` when $\Phi(p) = p$.
- `caputoDmfd_mittagLefflerOne_eq`, `realLaplaceTransform_caputoDmfd_dmmlf`,
  `realLaplaceTransform_caputoDmfd_dmmlf_eq_iff`, `not_caputoDmfd_dmmlf_eq_of_two_mul`:
  eigenvalue theorem in the classical case $\Phi(p) = p$ and exact characterization and
  counterexample for $\Phi(p) = 2p$.

## Source correspondence

`dynamic_memory_fractional_derivative.tex`:
- Section 3.6 (Laplace Operational Calculus, lines 2371–2486): `realLaplaceTransform_dmfi`,
  `realLaplaceTransform_deriv`, `realLaplaceTransform_caputoDmfd`.
- Section 3.7 (Dynamic-Memory Mittag–Leffler Functions, lines 2489–2616): `IsDMMLF`,
  `isDMMLF_mittagLefflerOne`, `dmmlf_eq_mittagLefflerOne`, `caputoDmfd_mittagLefflerOne_eq`,
  `realLaplaceTransform_caputoDmfd_dmmlf`, `realLaplaceTransform_caputoDmfd_dmmlf_eq_iff`,
  `not_caputoDmfd_dmmlf_eq_of_two_mul`.

## Formalization notes

In Section 3.7 (theorem at line 2512), the paper claims
${}^c\mathcal{D}_\Phi^\alpha E_{\Phi, \alpha}(\lambda, t) = \lambda E_{\Phi, \alpha}(\lambda, t)$
for an arbitrary dynamic memory generator $\Phi$. Its proof substitutes the hypothetical modified
formula $\Phi(p)^\alpha X(p) - \Phi(p)^{\alpha - 1} E(0)$ from the preceding remark rather than
the actual Caputo $\mathcal{DMFD}$ Laplace formula
$\Phi(p)^{\alpha - 1}(p X(p) - E(0))$ proved in Section 3.6 (line 2401). For $E(0) = 1$, the
Laplace transforms agree if and only if $p = \Phi(p)$
(`realLaplaceTransform_caputoDmfd_dmmlf_eq_iff`).
For the admissible generator $\Phi(p) = 2p$ with $\alpha = 1/2$ and $\lambda = 1$,
$E_{2p, 1/2}(1, t) = \frac{1}{2} E_{1/2}(t^{1/2}/\sqrt{2})$ satisfies
${}^c\mathcal{D}_{2p}^{1/2} E(t) = \frac{1}{2} E(t) \ne E(t)$ for all $t > 0$
(`not_caputoDmfd_dmmlf_eq_of_two_mul`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_26326

noncomputable section

/-! ### Laplace Operational Calculus -/

private lemma aestronglyMeasurable_of_exp_neg_mul {f : ℝ → ℝ} {p : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have h1 : AEStronglyMeasurable (fun t ↦ Real.exp (p * t) * (Real.exp (-p * t) * f t))
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  have heq : (fun t ↦ Real.exp (p * t) * (Real.exp (-p * t) * f t)) = f := by
    ext t
    rw [← mul_assoc, ← Real.exp_add, show p * t + -p * t = 0 by ring, Real.exp_zero, one_mul]
  rwa [heq] at h1

private lemma dmfi_ae_congr {ψ₁ ψ₂ x₁ x₂ : ℝ → ℝ}
    (hψ : ψ₁ =ᵐ[volume.restrict (Ioi 0)] ψ₂) (hx : x₁ =ᵐ[volume.restrict (Ioi 0)] x₂)
    (t : ℝ) :
    dmfi ψ₁ x₁ t = dmfi ψ₂ x₂ t := by
  rw [dmfi_def, dmfi_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hx' : ∀ᵐ s ∂volume, s ∈ Ioo 0 t → x₁ s = x₂ s :=
    (ae_restrict_iff' measurableSet_Ioi).mp hx |>.mono fun s hs hst ↦ hs hst.1
  have hψ0 : ∀ᵐ u ∂volume, u ∈ Ioi 0 → ψ₁ u = ψ₂ u :=
    (ae_restrict_iff' measurableSet_Ioi).mp hψ
  have hψ' : ∀ᵐ s ∂volume, t - s ∈ Ioi 0 → ψ₁ (t - s) = ψ₂ (t - s) :=
    (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hψ0
  filter_upwards [hx', hψ'] with s hxs hψs hst
  simp only [smul_eq_mul]
  rw [hxs hst, hψs (sub_pos.mpr hst.2)]

private lemma setIntegral_Ioi_shift_right (g : ℝ → ℝ) (s : ℝ) :
    ∫ t in Ioi s, g t = ∫ u in Ioi (0 : ℝ), g (u + s) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + s) volume volume :=
    measurePreserving_add_right volume s
  have hpre : (fun u : ℝ ↦ u + s) ⁻¹' Ioi s = Ioi (0 : ℝ) := by
    ext u
    simp
  rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight s) g (Ioi s), hpre]

/-- Laplace transform of the dynamic-memory fractional integral ($\mathcal{DMFI}$):
for any dynamic-memory kernel $\Psi$ associated with generator $\Phi$ and abscissa $p_0$,
$\alpha > 0$, $p > p_0$, and $x : \mathbb{R} \to \mathbb{R}$ with $t \mapsto e^{-p t} x(t)$
integrable on $(0, \infty)$,
$\mathcal{L}_{\mathbb{R}}\{\mathcal{I}_\Phi^\alpha x\}(p) =
\Phi(p)^{-\alpha} \mathcal{L}_{\mathbb{R}}\{x\}(p)$. -/
theorem realLaplaceTransform_dmfi {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ α p : ℝ} {x : ℝ → ℝ}
    (hK : IsDMK Φ Ψ p₀) (hα : 0 < α) (hp : p₀ < p)
    (hx : IntegrableOn (fun s ↦ Real.exp (-p * s) * x s) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (dmfi (Ψ α) x) p =
      (Φ p) ^ (-α) * LaplaceTransform.realLaplaceTransform x p := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hΨ_int : IntegrableOn (fun u ↦ Real.exp (-p * u) * Ψ α u) (Ioi 0) :=
    hK.integrableOn hα hp
  have hΨ_asm : AEStronglyMeasurable (Ψ α) μ := aestronglyMeasurable_of_exp_neg_mul hΨ_int
  have hx_asm : AEStronglyMeasurable x μ := aestronglyMeasurable_of_exp_neg_mul hx
  let ψ : ℝ → ℝ := hΨ_asm.mk (Ψ α)
  let ξ : ℝ → ℝ := hx_asm.mk x
  have hψ_meas : Measurable ψ := hΨ_asm.stronglyMeasurable_mk.measurable
  have hξ_meas : Measurable ξ := hx_asm.stronglyMeasurable_mk.measurable
  have hψ_ae : Ψ α =ᵐ[μ] ψ := hΨ_asm.ae_eq_mk
  have hξ_ae : x =ᵐ[μ] ξ := hx_asm.ae_eq_mk
  have hψ_int : Integrable (fun u ↦ Real.exp (-p * u) * ψ u) μ := by
    refine hΨ_int.congr_fun_ae ?_
    filter_upwards [hψ_ae] with u hu
    rw [hu]
  have hξ_int : Integrable (fun s ↦ Real.exp (-p * s) * ξ s) μ := by
    refine hx.congr_fun_ae ?_
    filter_upwards [hξ_ae] with s hs
    rw [hs]
  let K : ℝ × ℝ → ℝ := fun q ↦
    if q.1 < q.2 then Real.exp (-p * q.2) * (ψ (q.2 - q.1) * ξ q.1) else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    exact ((measurable_const.mul measurable_snd).exp).mul
      ((hψ_meas.comp (measurable_snd.sub measurable_fst)).mul (hξ_meas.comp measurable_fst))
  have hK_slice_eq : ∀ s : ℝ, 0 < s →
      (fun t ↦ K (s, t)) = (Ioi s).indicator
        (fun t ↦ Real.exp (-p * t) * (ψ (t - s) * ξ s)) := by
    intro s _
    ext t
    simp [K, indicator_apply]
  have hK_slice_int : ∀ s : ℝ, 0 < s → Integrable (fun t ↦ K (s, t)) μ := by
    intro s hs
    rw [hK_slice_eq s hs, integrable_indicator_iff measurableSet_Ioi]
    dsimp [μ]
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hs.le)]
    have hmp : MeasurePreserving (fun u : ℝ ↦ u + s) (volume.restrict (Ioi 0))
        (volume.restrict (Ioi s)) := by
      have himg : (fun u : ℝ ↦ u + s) '' Ioi (0 : ℝ) = Ioi s := by
        ext t
        simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, _, hut⟩ ↦ by linarith, fun hts ↦ ⟨t - s, by linarith, sub_add_cancel t s⟩⟩
      rw [← himg]
      exact (measurePreserving_add_right volume s).restrict_image_emb
        (measurableEmbedding_addRight s) (Ioi 0)
    rw [← hmp.integrable_comp_emb (measurableEmbedding_addRight s)]
    have heq : ((fun t ↦ Real.exp (-p * t) * (ψ (t - s) * ξ s)) ∘ fun u ↦ u + s) =
        fun u ↦ (Real.exp (-p * s) * ξ s) * (Real.exp (-p * u) * ψ u) := by
      ext u
      dsimp
      rw [add_sub_cancel_right, show -p * (u + s) = -p * s + -p * u by ring, Real.exp_add]
      ring
    rw [heq]
    exact hψ_int.const_mul _
  have hK_norm_slice : ∀ s : ℝ, 0 < s →
      ∫ t in Ioi (0 : ℝ), ‖K (s, t)‖ =
        |Real.exp (-p * s) * ξ s| * ∫ u in Ioi (0 : ℝ), |Real.exp (-p * u) * ψ u| := by
    intro s hs
    have hnorm_eq : (fun t ↦ ‖K (s, t)‖) = (Ioi s).indicator
        (fun t ↦ ‖Real.exp (-p * t) * (ψ (t - s) * ξ s)‖) := by
      ext t
      simp only [K, indicator_apply, mem_Ioi]
      split_ifs <;> simp
    rw [hnorm_eq, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hs.le), setIntegral_Ioi_shift_right]
    have heq : (fun u ↦ ‖Real.exp (-p * (u + s)) * (ψ (u + s - s) * ξ s)‖) =
        fun u ↦ |Real.exp (-p * s) * ξ s| * |Real.exp (-p * u) * ψ u| := by
      ext u
      rw [Real.norm_eq_abs, add_sub_cancel_right,
        show -p * (u + s) = -p * s + -p * u by ring, Real.exp_add,
        show Real.exp (-p * s) * Real.exp (-p * u) * (ψ u * ξ s) =
          (Real.exp (-p * s) * ξ s) * (Real.exp (-p * u) * ψ u) by ring, abs_mul]
    rw [heq, integral_const_mul]
  have hK_int_slice : ∀ s : ℝ, 0 < s →
      ∫ t in Ioi (0 : ℝ), K (s, t) =
        (Real.exp (-p * s) * ξ s) * ∫ u in Ioi (0 : ℝ), Real.exp (-p * u) * ψ u := by
    intro s hs
    rw [hK_slice_eq s hs, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hs.le), setIntegral_Ioi_shift_right]
    have heq : (fun u ↦ Real.exp (-p * (u + s)) * (ψ (u + s - s) * ξ s)) =
        fun u ↦ (Real.exp (-p * s) * ξ s) * (Real.exp (-p * u) * ψ u) := by
      ext u
      rw [add_sub_cancel_right, show -p * (u + s) = -p * s + -p * u by ring, Real.exp_add]
      ring
    rw [heq, integral_const_mul]
  have hK_prod_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hK_slice_int s hs
    · have hnorm_int : Integrable (fun s ↦ |Real.exp (-p * s) * ξ s| *
          ∫ u in Ioi (0 : ℝ), |Real.exp (-p * u) * ψ u|) μ :=
        hξ_int.norm.mul_const _
      refine hnorm_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hK_norm_slice s hs).symm
  have hswap := integral_integral_swap (f := fun s t ↦ K (s, t)) hK_prod_int
  have h_lhs : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K (s, t) =
      (Φ p) ^ (-α) * LaplaceTransform.realLaplaceTransform x p := by
    have hcongr : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K (s, t) =
        ∫ s in Ioi (0 : ℝ), (Real.exp (-p * s) * ξ s) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-p * u) * ψ u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hK_int_slice s hs
    rw [hcongr, integral_mul_const]
    have hu_eq : ∫ u in Ioi (0 : ℝ), Real.exp (-p * u) * ψ u = (Φ p) ^ (-α) := by
      rw [← hK.laplace_eq hα hp, LaplaceTransform.realLaplaceTransform_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ_ae] with u hu
      rw [hu]
    have hs_eq : ∫ s in Ioi (0 : ℝ), Real.exp (-p * s) * ξ s =
        LaplaceTransform.realLaplaceTransform x p := by
      rw [LaplaceTransform.realLaplaceTransform_def]
      refine integral_congr_ae ?_
      filter_upwards [hξ_ae] with s hs
      rw [hs]
    rw [hu_eq, hs_eq, mul_comm]
  have h_rhs : ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), K (s, t) =
      LaplaceTransform.realLaplaceTransform (dmfi (Ψ α) x) p := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hts_eq : (fun s ↦ K (s, t)) = (Iio t).indicator
        (fun s ↦ Real.exp (-p * t) * (ψ (t - s) * ξ s)) := by
      ext s
      simp [K, indicator_apply]
    rw [hts_eq, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, dmfi_ae_congr hψ_ae hξ_ae t, dmfi_def, integral_const_mul]
    simp only [smul_eq_mul]
  rw [← h_rhs, ← hswap, h_lhs]

/-- Integration-by-parts formula for the unilateral real Laplace transform of `deriv x`:
if $x$ is $C^1$ on $[0, \infty)$, both $t \mapsto e^{-p t} x(t)$ and
$t \mapsto e^{-p t} x'(t)$ are integrable on $(0, \infty)$, and $e^{-p t} x(t) \to 0$ as
$t \to \infty$, then
$\mathcal{L}_{\mathbb{R}}\{x'\}(p) = p \mathcal{L}_{\mathbb{R}}\{x\}(p) - x(0)$. -/
theorem realLaplaceTransform_deriv {p : ℝ} {x : ℝ → ℝ}
    (hx_cd : ContDiffOn ℝ 1 x (Ici 0))
    (hx_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * x t) (Ioi 0))
    (hdx_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv x t) (Ioi 0))
    (hx_lim : Tendsto (fun t ↦ Real.exp (-p * t) * x t) atTop (𝓝 0)) :
    LaplaceTransform.realLaplaceTransform (deriv x) p =
      p * LaplaceTransform.realLaplaceTransform x p - x 0 := by
  have hibp : ∀ b ≥ (0 : ℝ),
      ∫ t in (0 : ℝ)..b, Real.exp (-p * t) * deriv x t =
        p * (∫ t in (0 : ℝ)..b, Real.exp (-p * t) * x t) + Real.exp (-p * b) * x b - x 0 := by
    intro b hb
    have hcont : ContinuousOn (fun t ↦ Real.exp (-p * t) * x t) (Icc 0 b) :=
      (Continuous.continuousOn (by fun_prop)).mul (hx_cd.continuousOn.mono Icc_subset_Ici_self)
    have hderiv : ∀ t ∈ Ioo 0 b, HasDerivAt (fun t ↦ Real.exp (-p * t) * x t)
        (-p * Real.exp (-p * t) * x t + Real.exp (-p * t) * deriv x t) t := by
      intro t ht
      have hsub : Ioo (0 : ℝ) b ⊆ Ici 0 := Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self
      have hdiff : DifferentiableAt ℝ x t :=
        ((hx_cd.mono hsub).differentiableOn one_ne_zero t ht).differentiableAt
          (Ioo_mem_nhds ht.1 ht.2)
      have hexp : HasDerivAt (fun t ↦ Real.exp (-p * t)) (-p * Real.exp (-p * t)) t :=
        ((hasDerivAt_id t).const_mul (-p)).exp.congr_deriv (by simp [mul_comm])
      exact (hexp.mul hdiff.hasDerivAt).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun t ↦ Real.exp (-p * t) * x t) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hx_int.mono_set Ioc_subset_Ioi_self)
    have hi2 : IntervalIntegrable (fun t ↦ Real.exp (-p * t) * deriv x t) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hdx_int.mono_set Ioc_subset_Ioi_self)
    have hi : IntervalIntegrable
        (fun t ↦ -p * Real.exp (-p * t) * x t + Real.exp (-p * t) * deriv x t) volume 0 b := by
      simpa [mul_assoc] using (hi1.const_mul (-p)).add hi2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hcont hderiv hi
    rw [intervalIntegral.integral_add (by simpa [mul_assoc] using hi1.const_mul (-p)) hi2,
      show (fun t ↦ -p * Real.exp (-p * t) * x t) =
        fun t ↦ (-p) * (Real.exp (-p * t) * x t) by ext t; ring,
      intervalIntegral.integral_const_mul] at hftc
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    linarith
  have h1 : Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, Real.exp (-p * t) * deriv x t) atTop
      (𝓝 (LaplaceTransform.realLaplaceTransform (deriv x) p)) := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    exact intervalIntegral_tendsto_integral_Ioi 0 hdx_int tendsto_id
  have h2 : Tendsto (fun b : ℝ ↦
        p * (∫ t in (0 : ℝ)..b, Real.exp (-p * t) * x t) + Real.exp (-p * b) * x b - x 0) atTop
      (𝓝 (p * LaplaceTransform.realLaplaceTransform x p - x 0)) := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    have h0 := (((intervalIntegral_tendsto_integral_Ioi 0 hx_int tendsto_id).const_mul p).add
      hx_lim).sub_const (x 0)
    simpa using h0
  have h2' : Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, Real.exp (-p * t) * deriv x t) atTop
      (𝓝 (p * LaplaceTransform.realLaplaceTransform x p - x 0)) := by
    refine h2.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with b hb
    exact (hibp b hb).symm
  exact tendsto_nhds_unique h1 h2'

/-- Laplace transform of the Caputo dynamic-memory fractional derivative ($\mathcal{C\;DMFD}$):
for any dynamic-memory kernel $\Psi$ associated with generator $\Phi$ and abscissa $p_0$,
$0 < \alpha < 1$, $p > p_0$, and $x$ $C^1$ on $[0, \infty)$ with exponential decay and
Laplace-integrable $x$ and $x'$,
$\mathcal{L}_{\mathbb{R}}\{{}^c\mathcal{D}_\Phi^\alpha x\}(p) =
\Phi(p)^{\alpha - 1}(p \mathcal{L}_{\mathbb{R}}\{x\}(p) - x(0))$. -/
theorem realLaplaceTransform_caputoDmfd {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ α p : ℝ} {x : ℝ → ℝ}
    (hK : IsDMK Φ Ψ p₀) (hα1 : α < 1) (hp : p₀ < p)
    (hx_cd : ContDiffOn ℝ 1 x (Ici 0))
    (hx_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * x t) (Ioi 0))
    (hdx_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv x t) (Ioi 0))
    (hx_lim : Tendsto (fun t ↦ Real.exp (-p * t) * x t) atTop (𝓝 0)) :
    LaplaceTransform.realLaplaceTransform (caputoDmfd (Ψ (1 - α)) x) p =
      (Φ p) ^ (α - 1) * (p * LaplaceTransform.realLaplaceTransform x p - x 0) := by
  have heq : caputoDmfd (Ψ (1 - α)) x = dmfi (Ψ (1 - α)) (deriv x) :=
    funext (caputoDmfd_def _ _)
  rw [heq, realLaplaceTransform_dmfi hK (sub_pos.mpr hα1) hp hdx_int,
    realLaplaceTransform_deriv hx_cd hx_int hdx_int hx_lim, show -(1 - α) = α - 1 by ring]

/-! ### Dynamic-Memory Mittag–Leffler Functions -/

/-- A function $E : \mathbb{R} \to \mathbb{R}$ is a dynamic-memory Mittag–Leffler function
($\mathcal{DMMLF}$) associated with dynamic memory generator $\Phi$, order $\alpha$, parameter
$\lambda$, and abscissa $p_0 \ge 0$ if for all $p > p_0$, $\Phi(p)^\alpha \ne \lambda$,
$t \mapsto e^{-p t} E(t)$ is integrable on $(0, \infty)$, and
$\mathcal{L}_{\mathbb{R}}\{E\}(p) = \Phi(p)^{\alpha - 1} / (\Phi(p)^\alpha - \lambda)$. -/
def IsDMMLF (Φ : ℝ → ℝ) (α lam p₀ : ℝ) (E : ℝ → ℝ) : Prop :=
  0 ≤ p₀ ∧ ∀ p > p₀,
    (Φ p) ^ α ≠ lam ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * E t) (Ioi 0) ∧
      LaplaceTransform.realLaplaceTransform E p = (Φ p) ^ (α - 1) / ((Φ p) ^ α - lam)

/-- Characterization of `IsDMMLF`. -/
@[simp, grind =] theorem isDMMLF_iff {Φ : ℝ → ℝ} {α lam p₀ : ℝ} {E : ℝ → ℝ} :
    IsDMMLF Φ α lam p₀ E ↔
      0 ≤ p₀ ∧ ∀ p > p₀,
        (Φ p) ^ α ≠ lam ∧
          IntegrableOn (fun t ↦ Real.exp (-p * t) * E t) (Ioi 0) ∧
          LaplaceTransform.realLaplaceTransform E p = (Φ p) ^ (α - 1) / ((Φ p) ^ α - lam) :=
  Iff.rfl

/-- Nonnegativity of the abscissa $p_0$ in `IsDMMLF`. -/
theorem IsDMMLF.nonneg {Φ : ℝ → ℝ} {α lam p₀ : ℝ} {E : ℝ → ℝ}
    (h : IsDMMLF Φ α lam p₀ E) : 0 ≤ p₀ := h.1

/-- Nonvanishing of the denominator $\Phi(p)^\alpha - \lambda$ for $p > p_0$ from `IsDMMLF`. -/
theorem IsDMMLF.ne {Φ : ℝ → ℝ} {α lam p₀ : ℝ} {E : ℝ → ℝ}
    (h : IsDMMLF Φ α lam p₀ E) {p : ℝ} (hp : p₀ < p) : (Φ p) ^ α ≠ lam := (h.2 p hp).1

/-- Laplace integrability on $(0, \infty)$ for $p > p_0$ from `IsDMMLF`. -/
theorem IsDMMLF.integrableOn {Φ : ℝ → ℝ} {α lam p₀ : ℝ} {E : ℝ → ℝ}
    (h : IsDMMLF Φ α lam p₀ E) {p : ℝ} (hp : p₀ < p) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * E t) (Ioi 0) := (h.2 p hp).2.1

/-- Laplace transform identity
$\mathcal{L}_{\mathbb{R}}\{E\}(p) = \Phi(p)^{\alpha - 1} / (\Phi(p)^\alpha - \lambda)$
for $p > p_0$ from `IsDMMLF`. -/
theorem IsDMMLF.laplace_eq {Φ : ℝ → ℝ} {α lam p₀ : ℝ} {E : ℝ → ℝ}
    (h : IsDMMLF Φ α lam p₀ E) {p : ℝ} (hp : p₀ < p) :
    LaplaceTransform.realLaplaceTransform E p = (Φ p) ^ (α - 1) / ((Φ p) ^ α - lam) :=
  (h.2 p hp).2.2

/-- Power-series representation of the two-parameter real Mittag–Leffler function for
$\alpha > 0$. -/
theorem mittagLeffler_eq_tsum {α : ℝ} (hα : 0 < α) (β z : ℝ) :
    Real.mittagLeffler α β z = ∑' k : ℕ, z ^ k / Real.Gamma (α * (k : ℝ) + β) :=
  (Real.hasSum_mittagLeffler hα β z).tsum_eq.symm

/-- Power-series representation of the one-parameter real Mittag–Leffler function for
$\alpha > 0$. -/
theorem mittagLefflerOne_eq_tsum {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Real.mittagLefflerOne α z = ∑' k : ℕ, z ^ k / Real.Gamma (α * (k : ℝ) + 1) := by
  rw [Real.mittagLefflerOne_def, mittagLeffler_eq_tsum hα 1 z]

private lemma abs_lt_rpow_of_max_lt {α lam p : ℝ} (hα : 0 < α)
    (hp : max 0 (|lam| ^ α⁻¹) < p) : 0 < p ∧ |lam| < p ^ α := by
  have hp_pos : 0 < p := (le_max_left 0 (|lam| ^ α⁻¹)).trans_lt hp
  have hp_gt : |lam| ^ α⁻¹ < p := (le_max_right 0 (|lam| ^ α⁻¹)).trans_lt hp
  have h1 : (|lam| ^ α⁻¹) ^ α < p ^ α :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg lam) _) hp_gt hα
  rw [← Real.rpow_mul (abs_nonneg lam), inv_mul_cancel₀ hα.ne', Real.rpow_one] at h1
  exact ⟨hp_pos, h1⟩

/-- Unilateral real Laplace transform of $t \mapsto E_\alpha(\lambda t^\alpha)$ for
$p > \max(0, |\lambda|^{1/\alpha})$. -/
theorem realLaplaceTransform_mittagLefflerOne_of_gt {α lam p : ℝ} (hα : 0 < α)
    (hp : max 0 (|lam| ^ α⁻¹) < p) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ Real.mittagLefflerOne α (lam * t ^ α)) p =
      p ^ (α - 1) / (p ^ α - lam) := by
  obtain ⟨hp_pos, hlam_lt⟩ := abs_lt_rpow_of_max_lt hα hp
  exact LaplaceTransform.realLaplaceTransform_mittagLefflerOne hα hp_pos hlam_lt

/-- For the classical generator $\Phi(p) = p$ and $\alpha > 0$,
$t \mapsto E_\alpha(\lambda t^\alpha)$ satisfies `IsDMMLF` with abscissa
$p_0 = \max(0, |\lambda|^{1/\alpha})$. -/
theorem isDMMLF_mittagLefflerOne {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    IsDMMLF (fun p ↦ p) α lam (max 0 (|lam| ^ α⁻¹))
      (fun t ↦ Real.mittagLefflerOne α (lam * t ^ α)) := by
  refine ⟨le_max_left _ _, fun p hp ↦ ?_⟩
  obtain ⟨hp_pos, hlam_lt⟩ := abs_lt_rpow_of_max_lt hα hp
  refine ⟨?_, Real.integrableOn_exp_neg_mul_mittagLefflerOne hα hp_pos hlam_lt,
    LaplaceTransform.realLaplaceTransform_mittagLefflerOne hα hp_pos hlam_lt⟩
  intro hEq
  rw [← hEq, abs_of_pos (Real.rpow_pos_of_pos hp_pos α)] at hlam_lt
  exact lt_irrefl _ hlam_lt

/-- Reduction to the classical Mittag–Leffler function: if $E$ is a continuous
dynamic-memory Mittag–Leffler function on $(0, \infty)$ for the classical generator
$\Phi(p) = p$ with $\alpha > 0$, then $E(t) = E_\alpha(\lambda t^\alpha)$ for all $t > 0$. -/
theorem dmmlf_eq_mittagLefflerOne {α lam p₀ : ℝ} {E : ℝ → ℝ}
    (hE : IsDMMLF (fun p ↦ p) α lam p₀ E) (hα : 0 < α) (hc : ContinuousOn E (Ioi 0)) :
    EqOn E (fun t ↦ Real.mittagLefflerOne α (lam * t ^ α)) (Ioi 0) := by
  have hcl := isDMMLF_mittagLefflerOne hα lam
  let s₀ : ℝ := max p₀ (max 0 (|lam| ^ α⁻¹)) + 1
  have hs₁ : p₀ < s₀ := by dsimp [s₀]; linarith [le_max_left p₀ (max 0 (|lam| ^ α⁻¹))]
  have hs₂ : max 0 (|lam| ^ α⁻¹) < s₀ := by
    dsimp [s₀]; linarith [le_max_right p₀ (max 0 (|lam| ^ α⁻¹))]
  have hc₂ : ContinuousOn (fun t ↦ Real.mittagLefflerOne α (lam * t ^ α)) (Ioi 0) :=
    (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)))
  have hint₁ : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * E t) (Ioi 0) := by
    simpa [neg_mul] using hE.integrableOn hs₁
  have hint₂ : IntegrableOn
      (fun t ↦ Real.exp (-(s₀ * t)) * Real.mittagLefflerOne α (lam * t ^ α)) (Ioi 0) := by
    simpa [neg_mul] using hcl.integrableOn hs₂
  refine eq_of_laplace_eq_of_continuousOn hc hc₂ hint₁ hint₂ fun s hs ↦ ?_
  have hs₁' : p₀ < s := hs₁.trans_le hs
  have hs₂' : max 0 (|lam| ^ α⁻¹) < s := hs₂.trans_le hs
  have hL₁ := hE.laplace_eq hs₁'
  have hL₂ := hcl.laplace_eq hs₂'
  rw [LaplaceTransform.realLaplaceTransform_def] at hL₁ hL₂
  simpa [neg_mul] using hL₁.trans hL₂.symm

/-- Classical eigenvalue theorem: when $\Phi(p) = p$
($\Psi_{1-\alpha} = \mathrm{rlKernel}(1 - \alpha)$) and $0 < \alpha < 1$,
$t \mapsto E_\alpha(\lambda t^\alpha)$ is an eigenfunction of the Caputo dynamic-memory
fractional derivative with eigenvalue $\lambda$ on $(0, \infty)$. -/
theorem caputoDmfd_mittagLefflerOne_eq {α lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    caputoDmfd (rlKernel (1 - α)) (fun s ↦ Real.mittagLefflerOne α (lam * s ^ α)) t =
      lam * Real.mittagLefflerOne α (lam * t ^ α) := by
  rw [caputoDmfd_rlKernel_eq_caputoDeriv, caputoDeriv_def, riemannLiouvilleIntegral_def]
  let f : ℕ → ℝ → ℝ := fun k s ↦
    (lam ^ (k + 1) / Real.Gamma (α * (k : ℝ) + α)) *
      (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
        (s - 0) ^ (α * ((k : ℝ) + 1) - 1))
  have hf_int : ∀ k : ℕ, IntegrableOn (f k) (Ioo 0 t) := by
    intro k
    have hβ : -1 < α * ((k : ℝ) + 1) - 1 := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith [mul_pos hα0 hk]
    exact (riemannLiouvilleIntegrable_sub_rpow (sub_pos.mpr hα1) hβ 0 t).const_mul _
  have hf_integral : ∀ k : ℕ,
      ∫ s in Ioo 0 t, f k s = lam * ((lam * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hβ : -1 < α * ((k : ℝ) + 1) - 1 := by linarith [mul_pos hα0 hk_pos]
    have hGamma_ne : Real.Gamma (α * (k : ℝ) + α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [mul_pos hα0 hk_pos])).ne'
    have h1 : α * ((k : ℝ) + 1) - 1 + 1 = α * (k : ℝ) + α := by ring
    have h2 : (1 - α) + (α * ((k : ℝ) + 1) - 1) + 1 = α * (k : ℝ) + 1 := by ring
    have h3 : (1 - α) + (α * ((k : ℝ) + 1) - 1) = α * (k : ℝ) := by ring
    dsimp [f]
    rw [integral_const_mul,
      show (∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
          (s - 0) ^ (α * ((k : ℝ) + 1) - 1)) =
        riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ (s - 0) ^ (α * ((k : ℝ) + 1) - 1)) t by
        rw [riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [smul_eq_mul],
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα1) hβ ht,
      h1, h2, h3, sub_zero, Real.rpow_mul ht.le, Real.rpow_natCast, mul_pow, pow_succ']
    field_simp [hGamma_ne]
  have hf_norm_integral : ∀ k : ℕ,
      ∫ s in Ioo 0 t, ‖f k s‖ = |lam| * ((|lam| * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hβ : -1 < α * ((k : ℝ) + 1) - 1 := by linarith [mul_pos hα0 hk_pos]
    have hGamma1 : 0 < Real.Gamma (α * (k : ℝ) + α) :=
      Real.Gamma_pos_of_pos (by linarith [mul_pos hα0 hk_pos])
    have hGamma2 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hcongr : ∫ s in Ioo 0 t, ‖f k s‖ =
        (|lam| ^ (k + 1) / Real.Gamma (α * (k : ℝ) + α)) *
          ∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
            (s - 0) ^ (α * ((k : ℝ) + 1) - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hpos_rhs : 0 ≤ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
          (s - 0) ^ (α * ((k : ℝ) + 1) - 1) := by
        refine mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hGamma2.le) ?_
        rw [sub_zero]
        exact Real.rpow_nonneg hs.1.le _
      simp only [f, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hGamma1,
        abs_of_nonneg hpos_rhs]
    have h1 : α * ((k : ℝ) + 1) - 1 + 1 = α * (k : ℝ) + α := by ring
    have h2 : (1 - α) + (α * ((k : ℝ) + 1) - 1) + 1 = α * (k : ℝ) + 1 := by ring
    have h3 : (1 - α) + (α * ((k : ℝ) + 1) - 1) = α * (k : ℝ) := by ring
    rw [hcongr,
      show (∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
          (s - 0) ^ (α * ((k : ℝ) + 1) - 1)) =
        riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ (s - 0) ^ (α * ((k : ℝ) + 1) - 1)) t by
        rw [riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [smul_eq_mul],
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα1) hβ ht,
      h1, h2, h3, sub_zero, Real.rpow_mul ht.le, Real.rpow_natCast, mul_pow, pow_succ']
    field_simp [hGamma1.ne']
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ s in Ioo 0 t, ‖f k s‖) := by
    have hs := (Real.hasSum_mittagLeffler hα0 1 (|lam| * t ^ α)).summable.mul_left |lam|
    refine hs.congr fun k ↦ (hf_norm_integral k).symm
  have htsum_ne_top : (∑' k : ℕ, ∫⁻ s in Ioo 0 t, ‖f k s‖ₑ) ≠ ⊤ := by
    have heq : (fun k : ℕ ↦ ∫⁻ s in Ioo 0 t, ‖f k s‖ₑ) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ s in Ioo 0 t, ‖f k s‖) := by
      ext k
      exact (ofReal_integral_norm_eq_lintegral_eNorm (hf_int k)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_ne_top
  have hpointwise : EqOn
      (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
        deriv (fun s ↦ Real.mittagLefflerOne α (lam * s ^ α)) s)
      (fun s ↦ ∑' k : ℕ, f k s) (Ioo 0 t) := by
    intro s hs
    dsimp only
    have htsum_eq :
        ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (lam * s ^ (α - 1)) *
            ∑' k : ℕ, (lam * s ^ α) ^ k / Real.Gamma (α * (k : ℝ) + α) =
          ∑' k : ℕ,
            ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (lam * s ^ (α - 1)) *
              ((lam * s ^ α) ^ k / Real.Gamma (α * (k : ℝ) + α)) :=
      ((Real.hasSum_mittagLeffler hα0 α (lam * s ^ α)).summable.tsum_mul_left _).symm
    rw [smul_eq_mul, (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 lam hs.1).deriv,
      mittagLeffler_eq_tsum hα0 α (lam * s ^ α), ← mul_assoc, htsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp [f]
    rw [sub_zero, mul_pow, ← Real.rpow_natCast (s ^ α) k, ← Real.rpow_mul hs.1.le, pow_succ']
    calc (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (lam * s ^ (α - 1)) *
          (lam ^ k * s ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + α))
        = (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) *
            (lam * lam ^ k / Real.Gamma (α * (k : ℝ) + α)) *
            (s ^ (α - 1) * s ^ (α * (k : ℝ))) := by ring
      _ = lam * lam ^ k / Real.Gamma (α * (k : ℝ) + α) *
            ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) *
              s ^ (α * ((k : ℝ) + 1) - 1)) := by
          rw [← Real.rpow_add hs.1,
            show α - 1 + α * (k : ℝ) = α * ((k : ℝ) + 1) - 1 by ring]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpointwise,
    integral_tsum (fun k ↦ (hf_int k).aestronglyMeasurable) htsum_ne_top]
  simp_rw [hf_integral]
  rw [tsum_mul_left, ← mittagLefflerOne_eq_tsum hα0]

/-- Exact Laplace transform of the Caputo dynamic-memory fractional derivative of a
$\mathcal{DMMLF}$ $E$: for $0 < \alpha < 1$ and $p > \max(p_0, p_1)$,
$\mathcal{L}_{\mathbb{R}}\{{}^c\mathcal{D}_\Phi^\alpha E\}(p) =
\Phi(p)^{\alpha - 1}(p \frac{\Phi(p)^{\alpha - 1}}{\Phi(p)^\alpha - \lambda} - E(0))$. -/
theorem realLaplaceTransform_caputoDmfd_dmmlf {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ}
    {α lam p₀ p₁ p : ℝ} {E : ℝ → ℝ}
    (hK : IsDMK Φ Ψ p₀) (hE : IsDMMLF Φ α lam p₁ E)
    (hα1 : α < 1) (hp : max p₀ p₁ < p)
    (hE_cd : ContDiffOn ℝ 1 E (Ici 0))
    (hdE_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv E t) (Ioi 0))
    (hE_lim : Tendsto (fun t ↦ Real.exp (-p * t) * E t) atTop (𝓝 0)) :
    LaplaceTransform.realLaplaceTransform (caputoDmfd (Ψ (1 - α)) E) p =
      (Φ p) ^ (α - 1) * (p * ((Φ p) ^ (α - 1) / ((Φ p) ^ α - lam)) - E 0) := by
  have hp0 : p₀ < p := (le_max_left p₀ p₁).trans_lt hp
  have hp1 : p₁ < p := (le_max_right p₀ p₁).trans_lt hp
  rw [realLaplaceTransform_caputoDmfd hK hα1 hp0 hE_cd (hE.integrableOn hp1) hdE_int hE_lim,
    hE.laplace_eq hp1]

/-- For $E(0) = 1$ and $\Phi(p)^{\alpha - 1} \ne 0$, the Laplace transform of
${}^c\mathcal{D}_\Phi^\alpha E$ equals $\lambda \mathcal{L}_{\mathbb{R}}\{E\}(p)$ if and only
if $p = \Phi(p)$. -/
theorem realLaplaceTransform_caputoDmfd_dmmlf_eq_iff {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ}
    {α lam p₀ p₁ p : ℝ} {E : ℝ → ℝ}
    (hK : IsDMK Φ Ψ p₀) (hE : IsDMMLF Φ α lam p₁ E)
    (hα1 : α < 1) (hp : max p₀ p₁ < p)
    (hE0 : E 0 = 1) (hΦ_ne : (Φ p) ^ (α - 1) ≠ 0)
    (hE_cd : ContDiffOn ℝ 1 E (Ici 0))
    (hdE_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv E t) (Ioi 0))
    (hE_lim : Tendsto (fun t ↦ Real.exp (-p * t) * E t) atTop (𝓝 0)) :
    LaplaceTransform.realLaplaceTransform (caputoDmfd (Ψ (1 - α)) E) p =
      lam * LaplaceTransform.realLaplaceTransform E p ↔ p = Φ p := by
  have hp1 : p₁ < p := (le_max_right p₀ p₁).trans_lt hp
  have hden : (Φ p) ^ α - lam ≠ 0 := sub_ne_zero.mpr (hE.ne hp1)
  have hΦ0 : Φ p ≠ 0 := by
    intro h0
    apply hΦ_ne
    rw [h0, Real.zero_rpow (sub_ne_zero.mpr hα1.ne)]
  have hΦ_pow : Φ p * (Φ p) ^ (α - 1) = (Φ p) ^ α := by
    rw [Real.rpow_sub_one hΦ0 α, mul_div_cancel₀ _ hΦ0]
  rw [realLaplaceTransform_caputoDmfd_dmmlf hK hE hα1 hp hE_cd hdE_int hE_lim,
    hE.laplace_eq hp1, hE0]
  constructor
  · intro heq
    have h1 : p * ((Φ p) ^ (α - 1) / ((Φ p) ^ α - lam)) - 1 =
        lam / ((Φ p) ^ α - lam) := by
      apply mul_left_cancel₀ hΦ_ne
      calc (Φ p) ^ (α - 1) * (p * ((Φ p) ^ (α - 1) / ((Φ p) ^ α - lam)) - 1)
          = lam * ((Φ p) ^ (α - 1) / ((Φ p) ^ α - lam)) := heq
        _ = (Φ p) ^ (α - 1) * (lam / ((Φ p) ^ α - lam)) := by ring
    have h2 : p * (Φ p) ^ (α - 1) - ((Φ p) ^ α - lam) = lam := by
      have hmul := congrArg (· * ((Φ p) ^ α - lam)) h1
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
      exact hmul
    have h3 : p * (Φ p) ^ (α - 1) = Φ p * (Φ p) ^ (α - 1) := by
      rw [hΦ_pow]
      linarith
    exact mul_right_cancel₀ hΦ_ne h3
  · intro hpeq
    rw [← hpeq] at hden ⊢
    calc p ^ (α - 1) * (p * (p ^ (α - 1) / (p ^ α - lam)) - 1)
        = p ^ (α - 1) * ((p * p ^ (α - 1) - (p ^ α - lam)) / (p ^ α - lam)) := by
          congr 1; field_simp [hden]
      _ = p ^ (α - 1) * (lam / (p ^ α - lam)) := by
          rw [hpeq, hΦ_pow]
          ring
      _ = lam * (p ^ (α - 1) / (p ^ α - lam)) := by ring

/-- The linear dynamic memory generator $\Phi(p) = 2p$ has dynamic-memory kernel
$\Psi_\alpha(t) = 2^{-\alpha} t^{\alpha - 1} / \Gamma(\alpha)$ with abscissa $p_0 = 0$. -/
theorem isDMK_two_mul :
    IsDMK (fun p ↦ 2 * p) (fun α t ↦ (2 : ℝ) ^ (-α) * rlKernel α t) 0 := by
  refine ⟨le_rfl, fun α hα p hp ↦ ⟨?_, ?_⟩⟩
  · have heq : (fun t : ℝ ↦ Real.exp (-p * t) * ((2 : ℝ) ^ (-α) * rlKernel α t)) =
        fun t : ℝ ↦ (2 : ℝ) ^ (-α) * (Real.exp (-p * t) * rlKernel α t) := by
      ext t; ring
    rw [heq]
    exact (isDMK_rlKernel.integrableOn hα hp).const_mul _
  · rw [LaplaceTransform.realLaplaceTransform_def]
    have heq : (fun t : ℝ ↦ Real.exp (-p * t) * ((2 : ℝ) ^ (-α) * rlKernel α t)) =
        fun t : ℝ ↦ (2 : ℝ) ^ (-α) * (Real.exp (-p * t) * rlKernel α t) := by
      ext t; ring
    rw [heq, integral_const_mul]
    have hrl := isDMK_rlKernel.laplace_eq hα hp
    rw [LaplaceTransform.realLaplaceTransform_def] at hrl
    rw [hrl, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.le]

/-- Explicit counterexample to the general $\mathcal{DMMLF}$ eigenvalue claim (Section 3.7):
for the admissible generator $\Phi(p) = 2p$ with kernel
$\Psi_\alpha(t) = 2^{-\alpha} t^{\alpha - 1} / \Gamma(\alpha)$, $\alpha = 1/2$, and $\lambda = 1$,
the function $E(t) = \frac{1}{2} E_{1/2}(t^{1/2}/\sqrt{2})$ satisfies
`IsDMMLF (fun p ↦ 2 * p) (1 / 2) 1 1 E`, yet
${}^c\mathcal{D}_{2p}^{1/2} E(t) = \frac{1}{2} E(t) \ne 1 \cdot E(t)$ for every $t > 0$. -/
theorem not_caputoDmfd_dmmlf_eq_of_two_mul :
    let Φ : ℝ → ℝ := fun p ↦ 2 * p
    let Ψ : ℝ → ℝ → ℝ := fun α t ↦ (2 : ℝ) ^ (-α) * rlKernel α t
    let E : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * Real.mittagLefflerOne (1 / 2) ((1 / Real.sqrt 2) * t ^ (1 / 2 : ℝ))
    IsDMK Φ Ψ 0 ∧
      IsDMMLF Φ (1 / 2) 1 1 E ∧
      ∀ t > (0 : ℝ), caputoDmfd (Ψ (1 - 1 / 2)) E t = (1 / 2 : ℝ) * E t ∧
        caputoDmfd (Ψ (1 - 1 / 2)) E t ≠ 1 * E t := by
  intro Φ Ψ E
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hinv_lt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one hsq2]
    exact hsq_gt
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, one_div]
  have h2pos_pow : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  refine ⟨isDMK_two_mul, ⟨zero_le_one, fun p hp ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hp_pow_gt : 1 < p ^ (1 / 2 : ℝ) := Real.one_lt_rpow hp hα0
    have h2p_pow : (2 * p) ^ (1 / 2 : ℝ) = Real.sqrt 2 * p ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp0.le, h2pos_pow]
    have h2p_sub : (2 * p) ^ (1 / 2 - 1 : ℝ) = (1 / Real.sqrt 2) * p ^ (1 / 2 - 1 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp0.le,
        show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, h2pow]
    have hden_ne : (2 * p) ^ (1 / 2 : ℝ) ≠ 1 := by nlinarith
    have hw_lt : |1 / Real.sqrt 2| < p ^ (1 / 2 : ℝ) := by
      rw [abs_of_pos (div_pos zero_lt_one hsq2)]
      linarith
    refine ⟨hden_ne, ?_, ?_⟩
    · have heq : (fun t : ℝ ↦ Real.exp (-p * t) * E t) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (-p * t) *
            Real.mittagLefflerOne (1 / 2) ((1 / Real.sqrt 2) * t ^ (1 / 2 : ℝ))) := by
        ext t; dsimp [E]; ring
      rw [heq]
      exact (Real.integrableOn_exp_neg_mul_mittagLefflerOne hα0 hp0 hw_lt).const_mul _
    · rw [LaplaceTransform.realLaplaceTransform_def]
      have heq : (fun t : ℝ ↦ Real.exp (-p * t) * E t) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (-p * t) *
            Real.mittagLefflerOne (1 / 2) ((1 / Real.sqrt 2) * t ^ (1 / 2 : ℝ))) := by
        ext t; dsimp [E]; ring
      rw [heq, integral_const_mul]
      have hml := LaplaceTransform.realLaplaceTransform_mittagLefflerOne hα0 hp0 hw_lt
      rw [LaplaceTransform.realLaplaceTransform_def] at hml
      rw [hml]
      dsimp [Φ]
      rw [h2p_sub, h2p_pow]
      have hden1 : p ^ (1 / 2 : ℝ) - 1 / Real.sqrt 2 ≠ 0 := by linarith
      have hden2 : Real.sqrt 2 * p ^ (1 / 2 : ℝ) - 1 ≠ 0 := by nlinarith
      field_simp [hsq2.ne', hden1, hden2]
      rw [Real.sq_sqrt (by norm_num)]
  · have hΨ_eq : Ψ (1 - 1 / 2) = fun s ↦ (1 / Real.sqrt 2) * rlKernel (1 - 1 / 2) s := by
      ext s
      dsimp [Ψ]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h2pow]
    have hE_eq : E = (1 / 2 : ℝ) •
        (fun s ↦ Real.mittagLefflerOne (1 / 2) ((1 / Real.sqrt 2) * s ^ (1 / 2 : ℝ))) := rfl
    have hcap : caputoDmfd (Ψ (1 - 1 / 2)) E t = (1 / 2 : ℝ) * E t := by
      rw [hΨ_eq, hE_eq, caputoDmfd_const_smul, caputoDmfd_def, dmfi_def]
      have hpull : (∫ s in Ioo 0 t, ((1 / Real.sqrt 2) * rlKernel (1 - 1 / 2) (t - s)) •
          deriv (fun s ↦ Real.mittagLefflerOne (1 / 2) ((1 / Real.sqrt 2) * s ^ (1 / 2 : ℝ))) s) =
          (1 / Real.sqrt 2) * caputoDmfd (rlKernel (1 - 1 / 2))
            (fun s ↦ Real.mittagLefflerOne (1 / 2) ((1 / Real.sqrt 2) * s ^ (1 / 2 : ℝ))) t := by
        rw [caputoDmfd_def, dmfi_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        simp only [smul_eq_mul]; ring
      rw [hpull, caputoDmfd_mittagLefflerOne_eq hα0 hα1 ht]
      dsimp [E]
      field_simp [hsq2.ne']
      rw [Real.sq_sqrt (by norm_num)]
    have hE_pos : 0 < E t := by
      dsimp [E]
      refine mul_pos (by norm_num) (Real.mittagLefflerOne_pos hα0 ?_)
      exact mul_nonneg (div_nonneg zero_le_one hsq2.le) (Real.rpow_nonneg ht.le _)
    exact ⟨hcap, by linarith⟩

end

end Papers.arxiv_2605_26326
