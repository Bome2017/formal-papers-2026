module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Elena Magnanini, "Spatial
   Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation",
   arXiv:2606.22967v1, https://arxiv.org/abs/2606.22967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22967.Moments

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riccati Evolution of the Global Second Moment and Sharp Gelation-Time Bounds

This module formalizes the second half of the general spatial kernel theory in Section 3
(`\label{sec:results}`, `main.tex` lines 453--531) and its proofs in Section 4
(`\label{sec:proofs}`, `main.tex` lines 1027--1200) of Ivan Kryven and Elena Magnanini,
*Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation*
(`arXiv:2606.22967v1`), on canonical `Coagulation.*` carriers and `PreGelationSystem` trajectories:

1. **Normalized second-moment profile, Riccati ODE, and exact gelation-time characterization**:
   - normalized second-moment profile $p_t(x) = m_2(x, t) / M_2(t)$ (`\label{eq:pt}`,
     `\label{pt_recall}` / `Coagulation.normSecondMoment`) as a probability profile on
     $\mathcal{S}$ (`isProbProfile_normSecondMoment`);
   - effective interaction coefficient
     $\alpha(t) = \sum_{x, y \in \mathcal{S}} G(x, y) p_t(x) p_t(y)$ (`\label{eq:alfa}` /
     `Coagulation.effectiveRate`), quadratic-form identity, product-measure mass normalization,
     continuity on $[0, T_1)$ and $[0, t_{\mathrm{gel}})$, and bounds $0 \le \alpha(t) \le B$;
   - Riccati differential equation $\frac{d}{dt} M_2(t) = \alpha(t) M_2(t)^2$, reciprocal
     derivative $\frac{d}{dt}(M_2(t)^{-1}) = -\alpha(t)$,
     integrated formula $M_2(t) = (M_2(0)^{-1} - \int_0^t \alpha(s)\,ds)^{-1}$, and exact
     characterization $t_{\mathrm{gel}} = \inf \{t > 0 : \int_0^t \alpha(s)\,ds = M_2(0)^{-1}\}$.
2. **Sharp kernel-extrema bounds, normalized kernels, and constant-kernel equality
   (`\label{cor:sharp-bounds}`, `main.tex` lines 487--525)**:
   - effective-rate bounds $\inf G \le \alpha(t) \le \sup G$, Riccati
     differential inequalities, and reciprocal linear sandwich
     $M_2(0)^{-1} - (\sup G) t \le M_2(t)^{-1} \le M_2(0)^{-1} - (\inf G) t$;
   - sharp gelation-time bounds $(\sup G \cdot M_2(0))^{-1} \le t_{\mathrm{gel}} \le
     (\inf G \cdot M_2(0))^{-1}$ with $0^{-1} = \infty$ in `ℝ≥0∞`;
   - normalized-kernel bound $\sup G \le 1 \implies t_{\mathrm{gel}} \ge M_2(0)^{-1}$ (and
     $t_{\mathrm{gel}} \ge 1$ for normalized monodisperse initial data);
   - constant-kernel sharpness equivalence (`main.tex` lines 517--525), explicit constant-kernel
     solution, and exact evaluation $t_{\mathrm{gel}} = 1/2$ on `samplePreGelationSystemFinTwo`.

## Main declarations

* `Papers.arxiv_2606_22967.isProbProfile_normSecondMoment`,
  `Papers.arxiv_2606_22967.effectiveRate_eq_kernelQuadForm_and_bounds`: `\label{eq:pt}` and
  `\label{eq:alfa}`.
* `Papers.arxiv_2606_22967.riccati_evolution_of_justification`,
  `Papers.arxiv_2606_22967.gelationTime_eq_sInf_of_justification`,
  `Papers.arxiv_2606_22967.PreGelationSystem.gelationTime_eq_sInf_integral`:
  `\label{thm:riccati-general}` and `\label{eq:Riccati-general}`.
* `Papers.arxiv_2606_22967.effectiveRate_mem_Icc_kernelExtrema`,
  `Papers.arxiv_2606_22967.derivWithin_and_inv_linear_sandwich_of_justification`,
  `Papers.arxiv_2606_22967.sharp_gelationTime_bounds_of_justification`,
  `Papers.arxiv_2606_22967.PreGelationSystem.sharp_gelationTime_bounds`:
  `\label{cor:sharp-bounds}`, and
  `\label{bounds_Tgel}`.
* `Papers.arxiv_2606_22967.gelationTime_ge_inv_init_of_kernelSup_le_one`,
  `Papers.arxiv_2606_22967.PreGelationSystem.gelationTime_ge_inv_init_of_kernelSup_le_one`:
  `\label{cor:normalized-kernel}`.
* `Papers.arxiv_2606_22967.gelationTime_bounds_eq_iff_pos_const`,
  `Papers.arxiv_2606_22967.PreGelationSystem.const_kernel_solution`,
  `Papers.arxiv_2606_22967.samplePreGelationSystemFinTwo_gelationTime_eq_half`: constant-kernel
  sharpness (`main.tex` lines 517--525) and concrete `Fin 2` instantiation.

## Source correspondence

* `\label{thm:riccati-general}`,
  `\label{pt_recall}` (`main.tex:453-478`, `1027-1094`): Section 3.4 declarations.
* `\label{cor:sharp-bounds}`, `\label{ineq:dM2}`
  (`main.tex:487-500`, `1099-1200`): Section 3.5 declarations.
* `\label{cor:normalized-kernel}` (`main.tex:502-515`) and constant-kernel sharpness
  (`main.tex:517-525`): Section 3.5 and Section 3.6 declarations.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_22967

open Coagulation Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 3.4: Normalized Second Moment, Riccati ODE, and Gelation Time -/

section RiccatiGeneral

variable {S : Type*}

/-- Whenever $M_2(t) \in (0, \infty)$ for a nonnegative cluster density, the normalized local
second moment $p_t(x) = m_2(x, t) / M_2(t)$ (`\label{eq:pt}`, `main.tex`
lines 456--459 and 1028--1052) forms a probability profile on $\mathcal{S}$ satisfying
$m_2(x, t) = M_2(t) p_t(x)$. -/
theorem isProbProfile_normSecondMoment {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ}
    (hnn : ∀ i x, 0 ≤ lam t i x) (hM2_fin : globalMomentENN lam 2 t < ⊤)
    (hM2_pos : 0 < globalMoment lam 2 t) :
    IsProbProfile (normSecondMoment lam t) ∧
      (∀ x : S, 0 ≤ normSecondMoment lam t x) ∧
      Summable (normSecondMoment lam t) ∧
      (∑' x : S, normSecondMoment lam t x = 1) ∧
      ∀ x : S, localMoment lam 2 x t = globalMoment lam 2 t * normSecondMoment lam t x := by
  have hsum := summable_normSecondMoment hnn hM2_fin
  have htsum := tsum_normSecondMoment_eq_one hM2_pos
  have hprob : IsProbProfile (normSecondMoment lam t) :=
    ⟨normSecondMoment_nonneg hnn, htsum ▸ hsum.hasSum⟩
  refine ⟨hprob, normSecondMoment_nonneg hnn, hsum, htsum, fun x ↦ ?_⟩
  rw [normSecondMoment_def, mul_div_cancel₀ _ hM2_pos.ne']

/-- Quadratic-form identity, product-measure normalization $\sum_{x, y} p_t(x) p_t(y) = 1$
(`main.tex` lines 1106--1112), and bounds $0 \le \alpha(t) \le B$ for the effective interaction
coefficient $\alpha(t)$. -/
theorem effectiveRate_eq_kernelQuadForm_and_bounds {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ}
    (hnn : ∀ i x, 0 ≤ lam t i x) (hM2_fin : globalMomentENN lam 2 t < ⊤)
    (hM2_pos : 0 < globalMoment lam 2 t) :
    effectiveRate G lam t = kernelQuadForm G (normSecondMoment lam t) ∧
      (∑' x : S, ∑' y : S, normSecondMoment lam t x * normSecondMoment lam t y) = 1 ∧
      0 ≤ effectiveRate G lam t ∧
      effectiveRate G lam t ≤ B := by
  have hsum := summable_normSecondMoment hnn hM2_fin
  have htsum := tsum_normSecondMoment_eq_one hM2_pos
  have hprod_one :
      (∑' x : S, ∑' y : S, normSecondMoment lam t x * normSecondMoment lam t y) = 1 := by
    have hy (x : S) : (∑' y : S, normSecondMoment lam t x * normSecondMoment lam t y) =
        normSecondMoment lam t x := by
      rw [hsum.tsum_mul_left, htsum, mul_one]
    simp_rw [hy, htsum]
  exact ⟨rfl, hprod_one, effectiveRate_nonneg hG.nonneg hnn,
    effectiveRate_le_bound hG hnn hM2_fin hM2_pos⟩

/-- Continuity of $t \mapsto p_t(x)$ and $t \mapsto \alpha(t)$ on $[0, T_1)$ under
`HasMomentJustification` and $M_2(0) > 0$. -/
theorem continuousOn_normSecondMoment_and_effectiveRate {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hJ : HasMomentJustification G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    (∀ x : S, ContinuousOn (fun s ↦ normSecondMoment lam s x) (Ico 0 T₁)) ∧
      ContinuousOn (effectiveRate G lam) (Ico 0 T₁) := by
  rcases (hasMomentJustification_def G lam T₁).1 hJ with ⟨_, hA1, hA2_pair⟩
  rcases (hasConditionA2_def G lam T₁).1 hA2_pair with ⟨hA2, hSize⟩
  have hglob := hasDerivWithinAt_globalMoment_two_of_justification hsol hG hIC1 hJ
  refine ⟨fun x ↦ ?_, continuousOn_effectiveRate hsol hG hIC1 hA1 hA2 hSize hM2_pos⟩
  exact ((continuousOn_localMoment_two hsol hG hIC1 hA1 hA2 hSize x).div hglob.1
    fun s hs ↦ (hglob.2.2.2 hM2_pos s hs).2.ne').congr fun s _ ↦ normSecondMoment_def lam s x

/-- Riccati differential equation (`\label{thm:riccati-general}`,
`main.tex` lines 460--468 and 1053--1084), reciprocal derivative, and explicit integrated solution
formula on $[0, T_1)$ under `HasMomentJustification` and $M_2(0) > 0$. -/
theorem riccati_evolution_of_justification {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hJ : HasMomentJustification G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    HasDerivWithinAt (globalMoment lam 2)
        (effectiveRate G lam t * (globalMoment lam 2 t) ^ 2) (Ico 0 T₁) t ∧
      HasDerivWithinAt (fun s ↦ (globalMoment lam 2 s)⁻¹)
        (-effectiveRate G lam t) (Ico 0 T₁) t ∧
      (globalMoment lam 2 t)⁻¹ =
        (globalMoment lam 2 0)⁻¹ - ∫ s in 0..t, effectiveRate G lam s ∧
      globalMoment lam 2 t =
        ((globalMoment lam 2 0)⁻¹ - ∫ s in 0..t, effectiveRate G lam s)⁻¹ ∧
      ∫ s in 0..t, effectiveRate G lam s < (globalMoment lam 2 0)⁻¹ := by
  rcases (hasMomentJustification_def G lam T₁).1 hJ with ⟨hT₁, hA1, hA2_pair⟩
  rcases (hasConditionA2_def G lam T₁).1 hA2_pair with ⟨hA2, hSize⟩
  have hinv := inv_globalMoment_two_eq hsol hG hIC1 hA1 hA2 hSize hM2_pos ht
  have hm2_t_pos : 0 < globalMoment lam 2 t :=
    hM2_pos.trans_le ((monotoneOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize)
      ⟨le_rfl, hT₁⟩ ht ht.1)
  exact ⟨hasDerivWithinAt_globalMoment_two_eq_effectiveRate hsol hG hIC1 hA1 hA2 hSize hM2_pos ht,
    hasDerivWithinAt_inv_globalMoment_two hsol hG hIC1 hA1 hA2 hSize hM2_pos ht,
    hinv, globalMoment_two_eq_inv_sub hsol hG hIC1 hA1 hA2 hSize hM2_pos ht,
    by linarith [inv_pos.2 hm2_t_pos]⟩

/-- Exact gelation-time characterization (`\label{thm:riccati-general}`, `main.tex` lines 470--478
and 1085--1093) for classical trajectories satisfying `HasMomentJustification` on every
$[0, T_1) \subset [0, t_{\mathrm{gel}})$ with second-moment blow-up at finite $t_{\mathrm{gel}}$:
$t_{\mathrm{gel}} = \inf \{t > 0 : \int_0^t \alpha(s)\,ds = M_2(0)^{-1}\}$. -/
theorem gelationTime_eq_sInf_of_justification {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B) (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hJ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → HasMomentJustification G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    gelationTime lam =
      sInf {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ gelationTime lam ∧
        IntervalIntegrable (effectiveRate G lam) volume 0 t ∧
        (∫ s in 0..t, effectiveRate G lam s) = (globalMoment lam 2 0)⁻¹ ∧
        τ = ENNReal.ofReal t} :=
  gelationTime_eq_sInf_integral_effectiveRate hgel_pos hsol hG hIC1
    (fun T₁ h1 h2 ↦ ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.1)
    (fun T₁ h1 h2 ↦ ((hasConditionA2_def G lam T₁).1
      ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.2).1)
    (fun T₁ h1 h2 ↦ ((hasConditionA2_def G lam T₁).1
      ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.2).2)
    hblowup hM2_pos

end RiccatiGeneral

/-! ### Section 3.5: Kernel-Extrema Bounds, Linear Sandwich, and Sharpness -/

section SharpBoundsAndConstKernel

variable {S : Type*}

/-- Kernel-extrema sandwich on the effective interaction rate (`\label{cor:sharp-bounds}`,
`main.tex` lines 491--493 and 1115--1121):
$\inf_{x, y \in \mathcal{S}} G(x, y) \le \alpha(t) \le \sup_{x, y \in \mathcal{S}} G(x, y)$. -/
theorem effectiveRate_mem_Icc_kernelExtrema {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ}
    (hnn : ∀ i x, 0 ≤ lam t i x) (hM2_fin : globalMomentENN lam 2 t < ⊤)
    (hM2_pos : 0 < globalMoment lam 2 t) :
    kernelInf G ≤ effectiveRate G lam t ∧ effectiveRate G lam t ≤ kernelSup G :=
  ⟨kernelInf_le_effectiveRate hG hnn hM2_fin hM2_pos,
    effectiveRate_le_kernelSup hG hnn hM2_fin hM2_pos⟩

/-- Riccati differential inequalities (`\label{ineq:dM2}`, `main.tex` lines 1133--1153) and
integrated reciprocal linear sandwich (`main.tex` lines 1155--1160) on $[0, T_1)$:
$M_2(0)^{-1} - (\sup G) t \le M_2(t)^{-1} \le M_2(0)^{-1} - (\inf G) t$. -/
theorem derivWithin_and_inv_linear_sandwich_of_justification {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hJ : HasMomentJustification G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    (kernelInf G * (globalMoment lam 2 t) ^ 2 ≤ derivWithin (globalMoment lam 2) (Ico 0 T₁) t ∧
      derivWithin (globalMoment lam 2) (Ico 0 T₁) t ≤ kernelSup G * (globalMoment lam 2 t) ^ 2) ∧
    (-kernelSup G ≤ derivWithin (fun s ↦ (globalMoment lam 2 s)⁻¹) (Ico 0 T₁) t ∧
      derivWithin (fun s ↦ (globalMoment lam 2 s)⁻¹) (Ico 0 T₁) t ≤ -kernelInf G) ∧
    (globalMoment lam 2 0)⁻¹ - kernelSup G * t ≤ (globalMoment lam 2 t)⁻¹ ∧
      (globalMoment lam 2 t)⁻¹ ≤ (globalMoment lam 2 0)⁻¹ - kernelInf G * t := by
  rcases (hasMomentJustification_def G lam T₁).1 hJ with ⟨hT₁, hA1, hA2_pair⟩
  rcases (hasConditionA2_def G lam T₁).1 hA2_pair with ⟨hA2, hSize⟩
  have hric := riccati_evolution_of_justification hsol hG hIC1 hJ hM2_pos ht
  have hmono := monotoneOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
  have hM2_on : ∀ s ∈ Ico 0 T₁, 0 < globalMoment lam 2 s := fun s hs ↦
    hM2_pos.trans_le (hmono ⟨le_rfl, hT₁⟩ hs hs.1)
  have halpha_t := effectiveRate_mem_Icc_kernelExtrema hG (hsol.1 t ht) (hA2.1 t ht) (hM2_on t ht)
  have hd_M2 : derivWithin (globalMoment lam 2) (Ico 0 T₁) t =
      effectiveRate G lam t * (globalMoment lam 2 t) ^ 2 :=
    hric.1.derivWithin (uniqueDiffOn_Ico 0 T₁ t ht)
  have hd_inv : derivWithin (fun s ↦ (globalMoment lam 2 s)⁻¹) (Ico 0 T₁) t =
      -effectiveRate G lam t :=
    hric.2.1.derivWithin (uniqueDiffOn_Ico 0 T₁ t ht)
  have hsub : Icc 0 t ⊆ Ico 0 T₁ := Icc_subset_Ico_right ht.2
  have hint_alpha : IntervalIntegrable (effectiveRate G lam) volume 0 t :=
    ((continuousOn_effectiveRate hsol hG hIC1 hA1 hA2 hSize hM2_pos).mono
      hsub).intervalIntegrable_of_Icc ht.1
  have hint_lo : kernelInf G * t ≤ ∫ s in 0..t, effectiveRate G lam s := by
    have hc : kernelInf G * t = ∫ _s in 0..t, kernelInf G := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hc]
    exact intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hint_alpha fun s hs ↦
      kernelInf_le_effectiveRate hG (hsol.1 s (hsub hs)) (hA2.1 s (hsub hs)) (hM2_on s (hsub hs))
  have hint_hi : ∫ s in 0..t, effectiveRate G lam s ≤ kernelSup G * t := by
    have hc : kernelSup G * t = ∫ _s in 0..t, kernelSup G := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hc]
    exact intervalIntegral.integral_mono_on ht.1 hint_alpha intervalIntegrable_const fun s hs ↦
      effectiveRate_le_kernelSup hG (hsol.1 s (hsub hs)) (hA2.1 s (hsub hs)) (hM2_on s (hsub hs))
  refine ⟨⟨?_, ?_⟩, ⟨by linarith [hd_inv, halpha_t.2], by linarith [hd_inv, halpha_t.1]⟩,
    by linarith [hric.2.2.1], by linarith [hric.2.2.1]⟩
  · rw [hd_M2]; exact mul_le_mul_of_nonneg_right halpha_t.1 (sq_nonneg _)
  · rw [hd_M2]; exact mul_le_mul_of_nonneg_right halpha_t.2 (sq_nonneg _)

/-- Sharp upper and lower bounds on the gelation time (`\label{cor:sharp-bounds}`, `main.tex`
lines 495--499 and 1166--1200):
$(\sup G \cdot M_2(0))^{-1} \le t_{\mathrm{gel}} \le (\inf G \cdot M_2(0))^{-1}$ in `[0, ∞]`, with
$(\inf G \cdot M_2(0))^{-1} = \infty$ when $\inf G = 0$. -/
theorem sharp_gelationTime_bounds_of_justification [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B) (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hJ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → HasMomentJustification G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    (ENNReal.ofReal (kernelSup G * globalMoment lam 2 0))⁻¹ ≤ gelationTime lam ∧
      gelationTime lam ≤ (ENNReal.ofReal (kernelInf G * globalMoment lam 2 0))⁻¹ ∧
      (kernelInf G = 0 → (ENNReal.ofReal (kernelInf G * globalMoment lam 2 0))⁻¹ = ⊤) := by
  have hA1 := fun T₁ h1 h2 ↦ ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.1
  have hA2 := fun T₁ h1 h2 ↦
    ((hasConditionA2_def G lam T₁).1 ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.2).1
  have hSz := fun T₁ h1 h2 ↦
    ((hasConditionA2_def G lam T₁).1 ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.2).2
  exact ⟨inv_kernelSup_le_gelationTime hgel_pos hsol hG hIC1 hA1 hA2 hSz hblowup hM2_pos,
    gelationTime_le_inv_kernelInf hsol hG hIC1 hA1 hA2 hSz hM2_pos, fun h0 ↦ by simp [h0]⟩

/-- Normalized-kernel gelation lower bound (`\label{cor:normalized-kernel}`, `main.tex` lines
502--515): if $\sup_{x, y \in \mathcal{S}} G(x, y) \le 1$, then $t_{\mathrm{gel}} \ge M_2(0)^{-1}$
(and $t_{\mathrm{gel}} \ge 1$ under normalized monodisperse initial data). -/
theorem gelationTime_ge_inv_init_of_kernelSup_le_one [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B) (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hJ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → HasMomentJustification G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) (hb1 : kernelSup G ≤ 1) :
    (ENNReal.ofReal (globalMoment lam 2 0))⁻¹ ≤ gelationTime lam ∧
      (IsMonodisperseIC (lam 0) → (1 : ℝ≥0∞) ≤ gelationTime lam) := by
  have hA1 := fun T₁ h1 h2 ↦ ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.1
  have hA2 := fun T₁ h1 h2 ↦
    ((hasConditionA2_def G lam T₁).1 ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.2).1
  have hSz := fun T₁ h1 h2 ↦
    ((hasConditionA2_def G lam T₁).1 ((hasMomentJustification_def G lam T₁).1 (hJ T₁ h1 h2)).2.2).2
  have hbound := inv_globalMoment_two_zero_le_gelationTime_of_kernelSup_le_one
    hgel_pos hsol hG hIC1 hA1 hA2 hSz hblowup hM2_pos hb1
  refine ⟨hbound, fun hIC ↦ ?_⟩
  simpa [hIC.globalMoment_eq_one 2] using hbound

/-- Constant-kernel equality characterization (`main.tex` lines 517--519) for bounded nonnegative
and bounded strictly positive kernels: the lower and upper bounds in `\label{bounds_Tgel}` coincide
if and only if $G$ is spatially constant (with $C > 0$ when $G > 0$). -/
theorem gelationTime_bounds_eq_iff_pos_const [Nonempty S] {G : S → S → ℝ} {B M₂₀ : ℝ}
    (hM₂₀ : 0 < M₂₀) :
    (IsBoundedNonnegKernel G B →
      ((ENNReal.ofReal (kernelSup G * M₂₀))⁻¹ = (ENNReal.ofReal (kernelInf G * M₂₀))⁻¹ ↔
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, G x y = C)) ∧
    (IsBoundedPosKernel G B →
      ((ENNReal.ofReal (kernelSup G * M₂₀))⁻¹ = (ENNReal.ofReal (kernelInf G * M₂₀))⁻¹ ↔
        ∃ C : ℝ, 0 < C ∧ ∀ x y, G x y = C)) := by
  refine ⟨fun hG ↦ gelationTime_bounds_eq_iff hG hM₂₀, fun hGp ↦ ?_⟩
  rw [gelationTime_bounds_eq_iff hGp.isBoundedNonnegKernel hM₂₀]
  obtain ⟨x₀⟩ := ‹Nonempty S›
  exact ⟨fun ⟨C, _, hC⟩ ↦ ⟨C, hC x₀ x₀ ▸ hGp.pos x₀ x₀, hC⟩,
    fun ⟨C, hC0, hC⟩ ↦ ⟨C, hC0.le, hC⟩⟩

end SharpBoundsAndConstKernel

/-! ### Section 3.6: Pre-Gelation System Riccati API and Concrete `Fin 2` Sharpness -/

section PreGelationRiccatiAPI

private lemma PreGelationSystem.blowup_at_ofReal {S : Type*} (sys : PreGelationSystem S)
    {T : ℝ} (hT : 0 < T) (hgel : gelationTime sys.lam = ENNReal.ofReal T) :
    Tendsto (globalMoment sys.lam 2) (𝓝[<] T) atTop := by
  have hne : gelationTime sys.lam ≠ ⊤ := hgel ▸ ENNReal.ofReal_ne_top
  have hto : (gelationTime sys.lam).toReal = T := by rw [hgel, ENNReal.toReal_ofReal hT.le]
  exact hto ▸ sys.hblowup hne

/-- Continuity of $p_t(x)$ and $\alpha(t)$ across the entire pre-gelation interval
$[0, t_{\mathrm{gel}})$ along any `PreGelationSystem`. -/
theorem PreGelationSystem.continuousOn_effectiveRate_and_profile {S : Type*}
    (sys : PreGelationSystem S) :
    (∀ x : S, ContinuousOn (fun t ↦ normSecondMoment sys.lam t x)
      (preGelInterval (gelationTime sys.lam))) ∧
      ContinuousOn (effectiveRate sys.G sys.lam) (preGelInterval (gelationTime sys.lam)) := by
  refine ⟨fun x t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
    have hc := (continuousOn_normSecondMoment_and_effectiveRate (sys.hsol T₁ hT₁0 hT₁g) sys.hG
      sys.hM1_init_fin (sys.hasMomentJustification hT₁0 hT₁g) sys.hM2_init_pos).1 x t htIco
    exact hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Iio T₁, isOpen_Iio, htIco.2, fun _ hs ↦ ⟨(preGelInterval_def _ ▸ hs.2).1, hs.1⟩⟩)
  · obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
    have hc := (continuousOn_normSecondMoment_and_effectiveRate (sys.hsol T₁ hT₁0 hT₁g) sys.hG
      sys.hM1_init_fin (sys.hasMomentJustification hT₁0 hT₁g) sys.hM2_init_pos).2 t htIco
    exact hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Iio T₁, isOpen_Iio, htIco.2, fun _ hs ↦ ⟨(preGelInterval_def _ ▸ hs.2).1, hs.1⟩⟩)

/-- Complete Riccati evolution package
along a `PreGelationSystem` on $[0, t_{\mathrm{gel}})$: probability-profile status of $p_t$,
kernel-extrema bounds on $\alpha(t)$, Riccati and reciprocal derivatives, integrated solution
formula, and linear reciprocal sandwich. -/
theorem PreGelationSystem.riccati_evolution {S : Type*} (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    IsProbProfile (normSecondMoment sys.lam t) ∧
      kernelInf sys.G ≤ effectiveRate sys.G sys.lam t ∧
      effectiveRate sys.G sys.lam t ≤ kernelSup sys.G ∧
      HasDerivWithinAt (globalMoment sys.lam 2)
        (effectiveRate sys.G sys.lam t * (globalMoment sys.lam 2 t) ^ 2)
        (preGelInterval (gelationTime sys.lam)) t ∧
      HasDerivWithinAt (fun s ↦ (globalMoment sys.lam 2 s)⁻¹)
        (-effectiveRate sys.G sys.lam t) (preGelInterval (gelationTime sys.lam)) t ∧
      (globalMoment sys.lam 2 t)⁻¹ =
        (globalMoment sys.lam 2 0)⁻¹ - ∫ s in 0..t, effectiveRate sys.G sys.lam s ∧
      globalMoment sys.lam 2 t =
        ((globalMoment sys.lam 2 0)⁻¹ - ∫ s in 0..t, effectiveRate sys.G sys.lam s)⁻¹ ∧
      (globalMoment sys.lam 2 0)⁻¹ - kernelSup sys.G * t ≤ (globalMoment sys.lam 2 t)⁻¹ ∧
      (globalMoment sys.lam 2 t)⁻¹ ≤ (globalMoment sys.lam 2 0)⁻¹ - kernelInf sys.G * t := by
  obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
  have hpt := sys.moment_two_evolution.2.2.2 t ht
  have hric := riccati_evolution_of_justification (sys.hsol T₁ hT₁0 hT₁g) sys.hG sys.hM1_init_fin
    (sys.hasMomentJustification hT₁0 hT₁g) sys.hM2_init_pos htIco
  have hsand := derivWithin_and_inv_linear_sandwich_of_justification (sys.hsol T₁ hT₁0 hT₁g) sys.hG
    sys.hM1_init_fin (sys.hasMomentJustification hT₁0 hT₁g) sys.hM2_init_pos htIco
  have hd_M2 : HasDerivWithinAt (globalMoment sys.lam 2)
      (effectiveRate sys.G sys.lam t * (globalMoment sys.lam 2 t) ^ 2)
      (preGelInterval (gelationTime sys.lam)) t :=
    hasDerivWithinAt_preGelInterval_of_Ico ht fun T hT_gt hT_lt ↦
      (riccati_evolution_of_justification (sys.hsol T (htIco.1.trans_lt hT_gt) hT_lt) sys.hG
        sys.hM1_init_fin (sys.hasMomentJustification (htIco.1.trans_lt hT_gt) hT_lt)
        sys.hM2_init_pos ⟨htIco.1, hT_gt⟩).1
  have hd_inv : HasDerivWithinAt (fun s ↦ (globalMoment sys.lam 2 s)⁻¹)
      (-effectiveRate sys.G sys.lam t) (preGelInterval (gelationTime sys.lam)) t :=
    hasDerivWithinAt_preGelInterval_of_Ico ht fun T hT_gt hT_lt ↦
      (riccati_evolution_of_justification (sys.hsol T (htIco.1.trans_lt hT_gt) hT_lt) sys.hG
        sys.hM1_init_fin (sys.hasMomentJustification (htIco.1.trans_lt hT_gt) hT_lt)
        sys.hM2_init_pos ⟨htIco.1, hT_gt⟩).2.1
  exact ⟨(isProbProfile_normSecondMoment hpt.1 hpt.2.1 hpt.2.2.2.1).1,
    kernelInf_le_effectiveRate sys.hG hpt.1 hpt.2.1 hpt.2.2.2.1,
    effectiveRate_le_kernelSup sys.hG hpt.1 hpt.2.1 hpt.2.2.2.1,
    hd_M2, hd_inv, hric.2.2.1, hric.2.2.2.1, hsand.2.2.1, hsand.2.2.2⟩

/-- Exact gelation-time infimum characterization and attainment of
$\int_0^{t_{\mathrm{gel}}} \alpha(s)\,ds = M_2(0)^{-1}$ when $t_{\mathrm{gel}} < \infty$ for any
`PreGelationSystem`. -/
theorem PreGelationSystem.gelationTime_eq_sInf_integral {S : Type*} (sys : PreGelationSystem S) :
    gelationTime sys.lam =
      sInf {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ gelationTime sys.lam ∧
        IntervalIntegrable (effectiveRate sys.G sys.lam) volume 0 t ∧
        (∫ s in 0..t, effectiveRate sys.G sys.lam s) = (globalMoment sys.lam 2 0)⁻¹ ∧
        τ = ENNReal.ofReal t} ∧
      (gelationTime sys.lam ≠ ⊤ →
        IntervalIntegrable (effectiveRate sys.G sys.lam) volume 0 (gelationTime sys.lam).toReal ∧
        (∫ s in 0..(gelationTime sys.lam).toReal, effectiveRate sys.G sys.lam s) =
          (globalMoment sys.lam 2 0)⁻¹) := by
  have hchar := gelationTime_eq_sInf_of_justification sys.hgel_pos sys.hsol sys.hG sys.hM1_init_fin
    (fun _ h1 h2 ↦ sys.hasMomentJustification h1 h2)
    (fun _ hT hgel ↦ sys.blowup_at_ofReal hT hgel) sys.hM2_init_pos
  refine ⟨hchar, fun hne ↦ ?_⟩
  let Sset : Set ℝ≥0∞ :=
    {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ gelationTime sys.lam ∧
      IntervalIntegrable (effectiveRate sys.G sys.lam) volume 0 t ∧
      (∫ s in 0..t, effectiveRate sys.G sys.lam s) = (globalMoment sys.lam 2 0)⁻¹ ∧
      τ = ENNReal.ofReal t}
  have hne_emp : Sset.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (by simpa [Sset, hemp] using hchar)
  obtain ⟨τ, t, ht0, ht_le, hint, hint_eq, rfl⟩ := hne_emp
  have hge : gelationTime sys.lam ≤ ENNReal.ofReal t := by
    rw [hchar]; exact sInf_le ⟨t, ht0, ht_le, hint, hint_eq, rfl⟩
  have hT_eq : t = (gelationTime sys.lam).toReal := by
    have heq := le_antisymm ht_le hge
    rw [← heq, ENNReal.toReal_ofReal ht0.le]
  exact hT_eq ▸ ⟨hint, hint_eq⟩

/-- Sharp gelation-time bounds along any
`PreGelationSystem`. -/
theorem PreGelationSystem.sharp_gelationTime_bounds {S : Type*} (sys : PreGelationSystem S) :
    (ENNReal.ofReal (kernelSup sys.G * globalMoment sys.lam 2 0))⁻¹ ≤ gelationTime sys.lam ∧
      gelationTime sys.lam ≤ (ENNReal.ofReal (kernelInf sys.G * globalMoment sys.lam 2 0))⁻¹ := by
  have := sys.nonempty
  have hb := sharp_gelationTime_bounds_of_justification sys.hgel_pos sys.hsol sys.hG
    sys.hM1_init_fin (fun _ h1 h2 ↦ sys.hasMomentJustification h1 h2)
    (fun _ hT hgel ↦ sys.blowup_at_ofReal hT hgel) sys.hM2_init_pos
  exact ⟨hb.1, hb.2.1⟩

/-- Normalized-kernel lower bound along any
`PreGelationSystem`: if $\sup G \le 1$, then $t_{\mathrm{gel}} \ge M_2(0)^{-1}$ (and
$t_{\mathrm{gel}} \ge 1$ under normalized monodisperse initial data). -/
theorem PreGelationSystem.gelationTime_ge_inv_init_of_kernelSup_le_one {S : Type*}
    (sys : PreGelationSystem S) (hb1 : kernelSup sys.G ≤ 1) :
    (ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤ gelationTime sys.lam ∧
      (IsMonodisperseIC (sys.lam 0) → (1 : ℝ≥0∞) ≤ gelationTime sys.lam) := by
  have := sys.nonempty
  exact Papers.arxiv_2606_22967.gelationTime_ge_inv_init_of_kernelSup_le_one sys.hgel_pos
    sys.hsol sys.hG sys.hM1_init_fin (fun _ h1 h2 ↦ sys.hasMomentJustification h1 h2)
    (fun _ hT hgel ↦ sys.blowup_at_ofReal hT hgel) sys.hM2_init_pos hb1

/-- Explicit constant-kernel evolution and gelation time (`main.tex` lines 520--525) along any
`PreGelationSystem` with $G(x, y) \equiv C$: $\alpha(t) \equiv C$,
$\frac{d}{dt} M_2(t) = C M_2(t)^2$, $M_2(t) = (M_2(0)^{-1} - C t)^{-1}$ on $[0, t_{\mathrm{gel}})$,
and $t_{\mathrm{gel}} = (C M_2(0))^{-1}$. -/
theorem PreGelationSystem.const_kernel_solution {S : Type*} (sys : PreGelationSystem S)
    {C : ℝ} (hC : ∀ x y, sys.G x y = C) :
    (∀ t ∈ preGelInterval (gelationTime sys.lam), effectiveRate sys.G sys.lam t = C) ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        HasDerivWithinAt (globalMoment sys.lam 2) (C * (globalMoment sys.lam 2 t) ^ 2)
          (preGelInterval (gelationTime sys.lam)) t) ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        globalMoment sys.lam 2 t = ((globalMoment sys.lam 2 0)⁻¹ - C * t)⁻¹) ∧
      gelationTime sys.lam = (ENNReal.ofReal (C * globalMoment sys.lam 2 0))⁻¹ := by
  have := sys.nonempty
  have halpha (t : ℝ) (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
      effectiveRate sys.G sys.lam t = C := by
    have hpt := sys.moment_two_evolution.2.2.2 t ht
    exact effectiveRate_eq_of_const_kernel hC hpt.1 hpt.2.1 hpt.2.2.2.1
  refine ⟨halpha, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simpa only [halpha t ht] using (sys.riccati_evolution ht).2.2.2.1
  · have hm2 := (sys.riccati_evolution ht).2.2.2.2.2.2.1
    have hint : (∫ s in 0..t, effectiveRate sys.G sys.lam s) = C * t := by
      have ht0 : 0 ≤ t := (preGelInterval_def _ ▸ ht).1
      have hcongr : ∫ s in 0..t, effectiveRate sys.G sys.lam s = ∫ _s in 0..t, C :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht0] at hs
          exact halpha s (Icc_subset_preGelInterval ht hs)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rwa [hint] at hm2
  · exact gelationTime_eq_of_const_kernel sys.hgel_pos sys.hsol sys.hG hC sys.hM1_init_fin
      sys.hA1 (fun T₁ h1 h2 ↦ (sys.hA2 T₁ h1 h2).1) (fun T₁ h1 h2 ↦ (sys.hA2 T₁ h1 h2).2)
      (fun _ hT hgel ↦ sys.blowup_at_ofReal hT hgel) sys.hM2_init_pos

/-- Concrete instantiation on `samplePreGelationSystemFinTwo` ($G \equiv 2$, asymmetric monodisperse
initial profile $(1/3, 2/3)$ on `Fin 2`), proving exact gelation time $t_{\mathrm{gel}} = 1/2$,
constant effective rate $\alpha(t) = 2$, and $M_2(t) = (1 - 2 t)^{-1}$ on $[0, 1/2)$. -/
theorem samplePreGelationSystemFinTwo_gelationTime_eq_half :
    let G : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let lam0 : ℕ+ → Fin 2 → ℝ := fun i x ↦
      if i = 1 then (![1 / 3, 2 / 3] : Fin 2 → ℝ) x else 0
    ∃ sys : PreGelationSystem (Fin 2),
      sys.G = G ∧ sys.B = 2 ∧ sys.lam 0 = lam0 ∧
      IsMonodisperseIC (sys.lam 0) ∧
      IsBoundedPosKernel sys.G 2 ∧
      gelationTime sys.lam = ENNReal.ofReal (1 / 2) ∧
      (gelationTime sys.lam).toReal = 1 / 2 ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 2), effectiveRate sys.G sys.lam t = 2) ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 2), globalMoment sys.lam 2 t = (1 - 2 * t)⁻¹) := by
  intro G lam0
  obtain ⟨sys, hG, hB, h0, hIC, hGpos, _, hne_top⟩ := samplePreGelationSystemFinTwo
  have hconst := sys.const_kernel_solution (C := 2) fun x y ↦ by simp [hG]
  have hM2_0 : globalMoment sys.lam 2 0 = 1 := hIC.globalMoment_eq_one 2
  have hgel : gelationTime sys.lam = ENNReal.ofReal (1 / 2) := by
    rw [hconst.2.2.2, hM2_0, mul_one,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
  have hto : (gelationTime sys.lam).toReal = 1 / 2 := by
    rw [hgel, ENNReal.toReal_ofReal (by norm_num)]
  have hInt : preGelInterval (gelationTime sys.lam) = Ico (0 : ℝ) (1 / 2) := by
    rw [preGelInterval_of_ne_top hne_top, hto]
  refine ⟨sys, hG, hB, h0, hIC, hGpos, hgel, hto, fun t ht ↦ hconst.1 t (hInt ▸ ht),
    fun t ht ↦ ?_⟩
  have hm2 := hconst.2.2.1 t (hInt ▸ ht)
  rwa [hM2_0, inv_one] at hm2

end PreGelationRiccatiAPI

end Papers.arxiv_2606_22967
