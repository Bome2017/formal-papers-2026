module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.DirichletEnergyDeriv

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Fisher Information Representation and de Bruijn Identity at $q = 1$

Bridge between the Fisher information $I(\phi_t)$ and the Dirichlet energy of
$u_1 = \sqrt{\phi_t}$, together with the classical de Bruijn identity
$\frac{d}{dt} H(\phi_t) = I(\phi_t) = 4 \int_E \|\nabla \sqrt{\phi_t}(x)\|^2\,dx$ connecting the
boundary case $q = 1$ ($\delta = 1$) of Theorem 1 to the second-order
variation of the Dirichlet energy, from Lukang Sun, *Concavity of Tsallis Entropy and Tsallis
Entropy Power along Heat Flow* (`arXiv:2601.12944v3`):
- $I(\phi_t) = 4 \int_E \|\nabla (u_1)_t(x)\|^2\,dx$ (`densityFisherInfo_heatFlow_eq`);
- $\frac{d}{dt} H(\phi_t) = I(\phi_t)$ under only the sharp finite-entropy condition
  $\phi_{2t} \log \phi_{2t} \in L^1(E)$ (`hasDerivAt_shannonDiffEntropy_heatFlow`);
- Bridge showing `HasFiniteSecondMoment φ₀` suffices
  (`integrable_heatFlow_mul_log_of_hasFiniteSecondMoment`).

## Main declarations

- `densityFisherInfo_heatFlow_eq`.
- `hasDerivAt_shannonDiffEntropy_heatFlow`.
- `integrable_heatFlow_mul_log_of_hasFiniteSecondMoment`.

## Source correspondence

- `mm.tex`, Section 2:
  - Boundary case $q = 1$ ($\delta = 1$) of Theorem 1, linking
    $\frac{d^2}{dt^2} H(\phi_t) \le 0$ to $\frac{d}{dt} \int \|\nabla (u_1)_t\|^2\,dx \le 0$:
    `densityFisherInfo_heatFlow_eq`, `hasDerivAt_shannonDiffEntropy_heatFlow`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section DeBruijnIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Fisher information as $4 \int_E \|\nabla \sqrt{\phi_t}\|^2\,dx$**: for any probability
density $\phi_0$ and $t > 0$,
$$I(\phi_t) = 4 \int_E \|\nabla (u_1)_t(x)\|^2\,dx.$$ -/
theorem densityFisherInfo_heatFlow_eq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    InformationTheory.densityFisherInfo (heatFlow φ₀ t) =
      4 * ∫ x : E, ‖∇ (transformedDensity 1 φ₀ t) x‖ ^ 2 := by
  have hφ_cd : ContDiff ℝ 1 (heatFlow φ₀ t) :=
    (contDiff_heatFlow hφ.integrable ht).of_le (by norm_num)
  have hφ_diff : Differentiable ℝ (heatFlow φ₀ t) := hφ_cd.differentiable one_ne_zero
  rw [InformationTheory.fisherInfo_eq_fisherInfoQuot (heatFlow_nonneg hφ ht) hφ_diff,
    InformationTheory.fisherInfoQuot_def]
  have huniv : {x : E | 0 < heatFlow φ₀ t x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact heatFlow_pos hφ ht x
  rw [huniv, setIntegral_univ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hφ_pos : 0 < heatFlow φ₀ t x := heatFlow_pos hφ ht x
  have hfd := fderiv_rpow_apply hφ_cd hφ_pos ((1 : ℝ) / (1 + 1))
  have hgrad_norm : ‖∇ (transformedDensity 1 φ₀ t) x‖ =
      (1 / 2 : ℝ) * (heatFlow φ₀ t x) ^ (-(1 : ℝ) / 2) * ‖fderiv ℝ (heatFlow φ₀ t) x‖ := by
    have hfun : (fun y : E ↦ transformedDensity 1 φ₀ t y) =
        fun y : E ↦ (heatFlow φ₀ t y) ^ ((1 : ℝ) / (1 + 1)) := by
      ext y
      exact transformedDensity_apply 1 φ₀ t y
    change ‖(InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun y : E ↦ transformedDensity 1 φ₀ t y) x)‖ = _
    rw [LinearIsometryEquiv.norm_map, hfun]
    have hf_eq : fderiv ℝ (fun y : E ↦ (heatFlow φ₀ t y) ^ ((1 : ℝ) / (1 + 1))) x =
        ((1 : ℝ) / (1 + 1) * (heatFlow φ₀ t x) ^ ((1 : ℝ) / (1 + 1) - 1)) •
          fderiv ℝ (heatFlow φ₀ t) x := by
      ext v
      exact hfd v
    rw [hf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    norm_num
  rw [hgrad_norm]
  have hsq_rpow : ((heatFlow φ₀ t x) ^ (-(1 : ℝ) / 2)) ^ 2 = (heatFlow φ₀ t x)⁻¹ := by
    rw [← Real.rpow_natCast ((heatFlow φ₀ t x) ^ (-(1 : ℝ) / 2)), ← Real.rpow_mul hφ_pos.le,
      Nat.cast_ofNat, show (-(1 : ℝ) / 2) * 2 = -1 by norm_num, Real.rpow_neg_one]
  calc ‖fderiv ℝ (heatFlow φ₀ t) x‖ ^ 2 / heatFlow φ₀ t x
      = ‖fderiv ℝ (heatFlow φ₀ t) x‖ ^ 2 * (heatFlow φ₀ t x)⁻¹ := div_eq_mul_inv _ _
    _ = 4 * ((1 / 2 : ℝ) * (heatFlow φ₀ t x) ^ (-(1 : ℝ) / 2) *
          ‖fderiv ℝ (heatFlow φ₀ t) x‖) ^ 2 := by
        rw [mul_pow, mul_pow, hsq_rpow]
        ring

/-- Uniform-in-$s$ logarithmic growth bound $|\log \phi_s(x) + 1| \le C_{\log}(1 + \|x\|^2)$ for
$s \in B(t, t/2)$ when $\phi_0$ has finite second moment. -/
private lemma exists_s_uniform_log_heatFlow_bound_of_hasFiniteSecondMoment {φ₀ : E → ℝ}
    (hφ : InformationTheory.HasFiniteSecondMoment φ₀) {t : ℝ} (ht : 0 < t) :
    ∃ C_log > 0, ∀ s ∈ ball t (t / 2), ∀ x : E,
      |Real.log (heatFlow φ₀ s x) + 1| ≤ C_log * (1 + ‖x‖ ^ 2) := by
  set d := (finrank ℝ E : ℝ)
  set M₂ := InformationTheory.densitySecondMoment φ₀
  have hM₂_nn : 0 ≤ M₂ := InformationTheory.densitySecondMoment_nonneg hφ.1.nonneg
  set R := Real.sqrt (2 * M₂ + 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = 2 * M₂ + 2 := Real.sq_sqrt (by linarith)
  set B_R : Set E := Metric.closedBall (0 : E) R
  have hBR_mass : 1 / 2 ≤ ∫ y in B_R, φ₀ y := by
    have hsplit := MeasureTheory.integral_add_compl (s := B_R) measurableSet_closedBall
      hφ.1.integrable
    rw [hφ.1.integral_eq_one] at hsplit
    have hcompl : ∫ y in B_Rᶜ, φ₀ y ≤ 1 / 2 := by
      have hdom : IntegrableOn (fun y : E ↦ (‖y‖ ^ 2 * φ₀ y) / R ^ 2) B_Rᶜ volume :=
        (hφ.2.div_const (R ^ 2)).integrableOn
      have hle1 : ∫ y in B_Rᶜ, φ₀ y ≤ ∫ y in B_Rᶜ, (‖y‖ ^ 2 * φ₀ y) / R ^ 2 := by
        refine setIntegral_mono_on hφ.1.integrable.integrableOn hdom
          measurableSet_closedBall.compl fun y hy ↦ ?_
        have hy_gt : R < ‖y‖ := by
          simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hy
        have hR2_le : R ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
        rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
        nlinarith [hφ.1.nonneg y]
      have hle2 : ∫ y in B_Rᶜ, (‖y‖ ^ 2 * φ₀ y) / R ^ 2 ≤ M₂ / R ^ 2 := by
        rw [integral_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
        exact setIntegral_le_integral hφ.2 (Eventually.of_forall fun y ↦
          mul_nonneg (sq_nonneg _) (hφ.1.nonneg y))
      have hle3 : M₂ / R ^ 2 ≤ 1 / 2 := by
        rw [hR_sq, div_le_div_iff₀ (by linarith) zero_lt_two]
        linarith
      exact hle1.trans (hle2.trans hle3)
    linarith
  set M_hi := (4 * π * (t / 2)) ^ (-d / 2)
  have _hM_hi_pos : 0 < M_hi := by positivity
  set c_low := (4 * π * (3 * t / 2)) ^ (-d / 2) * Real.exp (-R ^ 2 / t)
  have _hc_low_pos : 0 < c_low := by positivity
  set C_log := |Real.log (c_low / 2)| + |Real.log M_hi| + 1 / t + 1
  have hC_log_pos : 0 < C_log := by positivity
  refine ⟨C_log, hC_log_pos, fun s hs x ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have _hs_lo : t / 2 < s := by linarith
  have _hs_hi : s < 3 * t / 2 := by linarith
  have hs_pos : 0 < s := by linarith
  have hφ_hi : heatFlow φ₀ s x ≤ M_hi := by
    calc heatFlow φ₀ s x
        ≤ (4 * π * s) ^ (-d / 2) := heatFlow_le hφ.1 hs_pos x
      _ ≤ M_hi := rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hφ_lo : (c_low / 2) * Real.exp (-‖x‖ ^ 2 / t) ≤ heatFlow φ₀ s x := by
    have hk_low : ∀ y ∈ B_R,
        c_low * Real.exp (-‖x‖ ^ 2 / t) ≤ heatKernel s (x - y) := by
      intro y hy
      have hy_le : ‖y‖ ≤ R := by
        simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hy
      have hxy_sq : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * R ^ 2 := by
        have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]
      have hpref : (4 * π * (3 * t / 2)) ^ (-d / 2) ≤ (4 * π * s) ^ (-d / 2) :=
        rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      have hexp : Real.exp (-R ^ 2 / t) * Real.exp (-‖x‖ ^ 2 / t) ≤
          Real.exp (-‖x - y‖ ^ 2 / (4 * s)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -R ^ 2 / t + -‖x‖ ^ 2 / t = -(2 * ‖x‖ ^ 2 + 2 * R ^ 2) / (4 * (t / 2)) := by
          field_simp
          ring
        rw [h1, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div₀ (by positivity) hxy_sq (by positivity) (by linarith)
      rw [heatKernel_apply s]
      calc c_low * Real.exp (-‖x‖ ^ 2 / t)
          = (4 * π * (3 * t / 2)) ^ (-d / 2) *
              (Real.exp (-R ^ 2 / t) * Real.exp (-‖x‖ ^ 2 / t)) := by
            dsimp only [c_low]
            ring
        _ ≤ (4 * π * s) ^ (-d / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * s)) :=
            mul_le_mul hpref hexp (by positivity) (by positivity)
    have hint_full : Integrable (fun y : E ↦ heatKernel s (x - y) * φ₀ y) volume := by
      refine Integrable.mono' (hφ.1.integrable.const_mul ((4 * π * s) ^ (-d / 2)))
        (((contDiff_heatKernel s (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hφ.1.integrable.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hs_pos _),
        abs_of_nonneg (hφ.1.nonneg y)]
      exact mul_le_mul_of_nonneg_right (heatKernel_le hs_pos _) (hφ.1.nonneg y)
    calc (c_low / 2) * Real.exp (-‖x‖ ^ 2 / t)
        = (c_low * Real.exp (-‖x‖ ^ 2 / t)) * (1 / 2) := by ring
      _ ≤ (c_low * Real.exp (-‖x‖ ^ 2 / t)) * ∫ y in B_R, φ₀ y :=
          mul_le_mul_of_nonneg_left hBR_mass (by positivity)
      _ = ∫ y in B_R, (c_low * Real.exp (-‖x‖ ^ 2 / t)) * φ₀ y :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ y in B_R, heatKernel s (x - y) * φ₀ y := by
          refine setIntegral_mono_on (hφ.1.integrable.integrableOn.const_mul _)
            hint_full.integrableOn measurableSet_closedBall fun y hy ↦ ?_
          exact mul_le_mul_of_nonneg_right (hk_low y hy) (hφ.1.nonneg y)
      _ ≤ ∫ y : E, heatKernel s (x - y) * φ₀ y :=
          setIntegral_le_integral hint_full (Eventually.of_forall fun y ↦
            mul_nonneg (heatKernel_pos hs_pos _).le (hφ.1.nonneg y))
      _ = heatFlow φ₀ s x := (heatFlow_apply φ₀ s x).symm
  have hlog_hi : Real.log (heatFlow φ₀ s x) ≤ Real.log M_hi :=
    Real.log_le_log (heatFlow_pos hφ.1 hs_pos x) hφ_hi
  have hlog_lo : Real.log (c_low / 2) - ‖x‖ ^ 2 / t ≤ Real.log (heatFlow φ₀ s x) := by
    calc Real.log (c_low / 2) - ‖x‖ ^ 2 / t
        = Real.log (c_low / 2) + Real.log (Real.exp (-‖x‖ ^ 2 / t)) := by
          rw [Real.log_exp]
          ring
      _ = Real.log ((c_low / 2) * Real.exp (-‖x‖ ^ 2 / t)) :=
          (Real.log_mul (by positivity) (Real.exp_pos _).ne').symm
      _ ≤ Real.log (heatFlow φ₀ s x) :=
          Real.log_le_log (by positivity) hφ_lo
  have hhi_abs : Real.log (heatFlow φ₀ s x) + 1 ≤ C_log * (1 + ‖x‖ ^ 2) := by
    have h1 : Real.log M_hi ≤ |Real.log M_hi| := le_abs_self _
    have h2 : |Real.log M_hi| + 1 ≤ C_log := by
      dsimp only [C_log]
      linarith [abs_nonneg (Real.log (c_low / 2)), show (0 : ℝ) < 1 / t by positivity]
    nlinarith [sq_nonneg ‖x‖, hC_log_pos]
  have hlo_abs : -(C_log * (1 + ‖x‖ ^ 2)) ≤ Real.log (heatFlow φ₀ s x) + 1 := by
    have h1 : -|Real.log (c_low / 2)| ≤ Real.log (c_low / 2) := neg_abs_le _
    have h2 : |Real.log (c_low / 2)| ≤ C_log := by
      dsimp only [C_log]
      linarith [abs_nonneg (Real.log M_hi), show (0 : ℝ) < 1 / t by positivity]
    have h3 : 1 / t ≤ C_log := by
      dsimp only [C_log]
      linarith [abs_nonneg (Real.log (c_low / 2)), abs_nonneg (Real.log M_hi)]
    have h4 : ‖x‖ ^ 2 / t = (1 / t) * ‖x‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖x‖, hC_log_pos]
  exact abs_le.mpr ⟨hlo_abs, hhi_abs⟩

/-- Pointwise cubic Jensen comparison: for any probability density $\phi_0$, $t > 0$, and
$s \in B(t, t/4)$, $\phi_{2t}(x)^3 \le C_{\mathrm{pref}} \phi_s(x)$. -/
private lemma heatFlow_two_mul_cubed_le_const_mul_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    ∃ C_pref > 0, ∀ s ∈ ball t (t / 4), ∀ x : E,
      (heatFlow φ₀ (2 * t) x) ^ 3 ≤ C_pref * heatFlow φ₀ s x := by
  set d := (finrank ℝ E : ℝ)
  set C_pref := ((4 * π * (2 * t)) ^ (-d / 2)) ^ 3 / (4 * π * (5 * t / 4)) ^ (-d / 2)
  have hC_pos : 0 < C_pref := by positivity
  refine ⟨C_pref, hC_pos, fun s hs x ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have _hs_lo : 3 * t / 4 < s := by linarith
  have _hs_hi : s < 5 * t / 4 := by linarith
  have hs_pos : 0 < s := by linarith
  have h2t : 0 < 2 * t := by positivity
  have hk_le : ∀ z : E, (heatKernel (2 * t) z) ^ 3 ≤ C_pref * heatKernel s z := by
    intro z
    rw [heatKernel_apply (2 * t), heatKernel_apply s,
      mul_pow, ← Real.exp_nat_mul]
    have hpref : ((4 * π * (2 * t)) ^ (-d / 2)) ^ 3 ≤
        C_pref * (4 * π * s) ^ (-d / 2) := by
      have hs_pref : (4 * π * (5 * t / 4)) ^ (-d / 2) ≤ (4 * π * s) ^ (-d / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      have hdiv : ((4 * π * (2 * t)) ^ (-d / 2)) ^ 3 =
          C_pref * (4 * π * (5 * t / 4)) ^ (-d / 2) := by
        dsimp only [C_pref]
        have _hne : (4 * π * (5 * t / 4)) ^ (-d / 2) ≠ 0 := by positivity
        field_simp
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hs_pref hC_pos.le
    have hexp : Real.exp ((3 : ℕ) * (-‖z‖ ^ 2 / (4 * (2 * t)))) ≤
        Real.exp (-‖z‖ ^ 2 / (4 * s)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : ((3 : ℕ) : ℝ) * (-‖z‖ ^ 2 / (4 * (2 * t))) = -(3 * ‖z‖ ^ 2) / (8 * t) := by
        push_cast; ring
      rw [h1, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ‖z‖]
    rw [← mul_assoc C_pref]
    exact mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
  let μ : Measure E := volume.withDensity fun y : E ↦ ENNReal.ofReal (φ₀ y)
  have : IsProbabilityMeasure μ := hφ.isProbabilityMeasure_withDensity
  have hφ_meas : AEMeasurable (fun y : E ↦ ENNReal.ofReal (φ₀ y)) volume :=
    hφ.integrable.aemeasurable.ennreal_ofReal
  have hφ_lt_top : ∀ᵐ y ∂volume, ENNReal.ofReal (φ₀ y) < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let gx : E → ℝ := fun y ↦ heatKernel (2 * t) (x - y)
  have hgx_meas : AEMeasurable gx μ :=
    ((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aemeasurable
  have hgx_int : Integrable gx μ := by
    refine Integrable.mono' (integrable_const ((4 * π * (2 * t)) ^ (-d / 2)))
      hgx_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_pos h2t _).le]
    exact heatKernel_le h2t (x - y)
  have hgx3_int : Integrable ((fun r : ℝ ↦ r ^ (3 : ℝ)) ∘ gx) μ := by
    refine Integrable.mono' (integrable_const (((4 * π * (2 * t)) ^ (-d / 2)) ^ (3 : ℝ)))
      ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
        hgx_meas.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (heatKernel_pos h2t _).le _)]
    exact Real.rpow_le_rpow (heatKernel_pos h2t _).le (heatKernel_le h2t (x - y)) (by norm_num)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ (3 : ℝ)) :=
    convexOn_rpow (by norm_num)
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (3 : ℝ)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).continuousOn
  have hmem : ∀ᵐ y ∂μ, gx y ∈ Set.Ici (0 : ℝ) :=
    Eventually.of_forall fun y ↦ (heatKernel_pos h2t _).le
  have hjen := hconv.map_integral_le hcont isClosed_Ici hmem hgx_int hgx3_int
  have hid1 : ∫ y : E, gx y ∂μ = heatFlow φ₀ (2 * t) x := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_meas hφ_lt_top, heatFlow_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [gx]
    rw [ENNReal.toReal_ofReal (hφ.nonneg y), smul_eq_mul, mul_comm]
  have hid2 : ∫ y : E, gx y ^ (3 : ℝ) ∂μ = ∫ y : E, (heatKernel (2 * t) (x - y)) ^ 3 * φ₀ y := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_meas hφ_lt_top]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [gx]
    rw [ENNReal.toReal_ofReal (hφ.nonneg y), smul_eq_mul,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  have hpow3 : (∫ y : E, gx y ∂μ) ^ (3 : ℝ) = (heatFlow φ₀ (2 * t) x) ^ 3 := by
    rw [hid1, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow3, hid2] at hjen
  have hint_rhs : Integrable (fun y : E ↦ C_pref * heatKernel s (x - y) * φ₀ y) volume := by
    refine (hφ.integrable.const_mul (C_pref * (4 * π * s) ^ (-d / 2))).mono'
      (((continuous_const.mul ((contDiff_heatKernel s (k := 0)).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        hφ.integrable.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg hC_pos.le (heatKernel_pos hs_pos _).le) (hφ.nonneg y))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (heatKernel_le hs_pos _) hC_pos.le) (hφ.nonneg y)
  calc (heatFlow φ₀ (2 * t) x) ^ 3
      ≤ ∫ y : E, (heatKernel (2 * t) (x - y)) ^ 3 * φ₀ y := hjen
    _ ≤ ∫ y : E, C_pref * heatKernel s (x - y) * φ₀ y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦
          mul_nonneg (pow_nonneg (heatKernel_pos h2t _).le 3) (hφ.nonneg y))
          hint_rhs (Eventually.of_forall fun y ↦ ?_)
        exact mul_le_mul_of_nonneg_right (hk_le (x - y)) (hφ.nonneg y)
    _ = C_pref * heatFlow φ₀ s x := by
        rw [heatFlow_apply, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        ring

/-- Uniform-in-$s$ logarithmic comparison bound for any probability density $\phi_0$ and
$s \in B(t, t/4)$: $|\log \phi_s(x) + 1| \le C_{\log}(1 + |\log \phi_{2t}(x)|)$. -/
private lemma exists_s_uniform_log_heatFlow_bound {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    ∃ C_log > 0, ∀ s ∈ ball t (t / 4), ∀ x : E,
      |Real.log (heatFlow φ₀ s x) + 1| ≤ C_log * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|) := by
  obtain ⟨C_pref, hC_pref, hcube⟩ := heatFlow_two_mul_cubed_le_const_mul_heatFlow hφ ht
  set d := (finrank ℝ E : ℝ)
  set M_hi := (4 * π * (3 * t / 4)) ^ (-d / 2)
  have _hM_hi_pos : 0 < M_hi := by positivity
  set C_log := |Real.log C_pref| + |Real.log M_hi| + 4
  have hC_log_pos : 0 < C_log := by positivity
  refine ⟨C_log, hC_log_pos, fun s hs x ↦ ?_⟩
  have hs' := hs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
  have _hs_lo : 3 * t / 4 < s := by linarith
  have hs_pos : 0 < s := by linarith
  have h2t : 0 < 2 * t := by positivity
  have hφ_hi : heatFlow φ₀ s x ≤ M_hi := by
    calc heatFlow φ₀ s x
        ≤ (4 * π * s) ^ (-d / 2) := heatFlow_le hφ hs_pos x
      _ ≤ M_hi := Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hlog_hi : Real.log (heatFlow φ₀ s x) ≤ Real.log M_hi :=
    Real.log_le_log (heatFlow_pos hφ hs_pos x) hφ_hi
  have hcube_x := hcube s hs x
  have hφ2t_pos : 0 < heatFlow φ₀ (2 * t) x := heatFlow_pos hφ h2t x
  have hlog_lo : 3 * Real.log (heatFlow φ₀ (2 * t) x) - Real.log C_pref ≤
      Real.log (heatFlow φ₀ s x) := by
    have hdiv : (heatFlow φ₀ (2 * t) x) ^ 3 / C_pref ≤ heatFlow φ₀ s x :=
      (div_le_iff₀ hC_pref).mpr (by linarith)
    have hlog_div := Real.log_le_log (by positivity) hdiv
    rw [Real.log_div (pow_ne_zero 3 hφ2t_pos.ne') hC_pref.ne', Real.log_pow] at hlog_div
    push_cast at hlog_div
    exact hlog_div
  have h1 : Real.log (heatFlow φ₀ s x) + 1 ≤ C_log * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|) := by
    have hla : Real.log M_hi ≤ |Real.log M_hi| := le_abs_self _
    have hle : |Real.log M_hi| + 1 ≤ C_log := by
      dsimp only [C_log]
      linarith [abs_nonneg (Real.log C_pref)]
    nlinarith [abs_nonneg (Real.log (heatFlow φ₀ (2 * t) x))]
  have h2 : -(C_log * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|)) ≤
      Real.log (heatFlow φ₀ s x) + 1 := by
    have hca : -|Real.log C_pref| ≤ Real.log C_pref := neg_abs_le _
    have hca2 : Real.log C_pref ≤ |Real.log C_pref| := le_abs_self _
    have hla2 : -|Real.log (heatFlow φ₀ (2 * t) x)| ≤ Real.log (heatFlow φ₀ (2 * t) x) :=
      neg_abs_le _
    have hc1 : |Real.log C_pref| ≤ C_log := by
      dsimp only [C_log]
      linarith [abs_nonneg (Real.log M_hi)]
    have hc2 : (3 : ℝ) ≤ C_log := by
      dsimp only [C_log]
      linarith [abs_nonneg (Real.log C_pref), abs_nonneg (Real.log M_hi)]
    nlinarith [abs_nonneg (Real.log (heatFlow φ₀ (2 * t) x))]
  exact abs_le.mpr ⟨h2, h1⟩

/-- Uniform-in-$s$ Laplacian domination $|\Delta \phi_s(x)| \le K_\Delta \phi_{2t}(x)$ for
any probability density $\phi_0$ and $s \in B(t, t/4)$. -/
private lemma exists_s_uniform_abs_laplacian_heatFlow_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    ∃ K_Δ > 0, ∀ s ∈ ball t (t / 4), ∀ x : E,
      |Δ (heatFlow φ₀ s) x| ≤ K_Δ * heatFlow φ₀ (2 * t) x := by
  set d := (finrank ℝ E : ℝ)
  set C_k := (8 / 3 : ℝ) ^ (d / 2)
  set K_Δ := C_k * (160 / (27 * t) + 2 * d / (3 * t))
  have hK_pos : 0 < K_Δ := by positivity
  refine ⟨K_Δ, hK_pos, fun s hs x ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have _hs_lo : 3 * t / 4 < s := by linarith
  have _hs_hi : s < 5 * t / 4 := by linarith
  have hs_pos : 0 < s := by linarith
  have h2t : 0 < 2 * t := by positivity
  have hk_bd : ∀ z : E, |Δ (heatKernel s : E → ℝ) z| ≤ K_Δ * heatKernel (2 * t) z := by
    intro z
    rw [laplacian_heatKernel, abs_mul, abs_of_pos (heatKernel_pos hs_pos z)]
    have hpoly : |‖z‖ ^ 2 / (4 * s ^ 2) - d / (2 * s)| ≤
        4 * ‖z‖ ^ 2 / (9 * t ^ 2) + 2 * d / (3 * t) := by
      have hs2 : 9 * t ^ 2 ≤ 16 * s ^ 2 := by nlinarith
      have h1 : ‖z‖ ^ 2 / (4 * s ^ 2) ≤ 4 * ‖z‖ ^ 2 / (9 * t ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ‖z‖]
      have h2 : d / (2 * s) ≤ 2 * d / (3 * t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ d)]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        linarith)
    have hpref : (4 * π * s) ^ (-d / 2) ≤ C_k * (4 * π * (2 * t)) ^ (-d / 2) := by
      have h1 : (4 * π * s) ^ (-d / 2) ≤ (4 * π * (3 * t / 4)) ^ (-d / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      have h2 : (4 * π * (3 * t / 4)) ^ (-d / 2) = C_k * (4 * π * (2 * t)) ^ (-d / 2) := by
        have hmul : 4 * π * (2 * t) = (8 / 3 : ℝ) * (4 * π * (3 * t / 4)) := by ring
        conv_rhs => rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
        dsimp only [C_k]
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]
        have hexp : d / 2 + -d / 2 = 0 := by ring
        rw [hexp, Real.rpow_zero, one_mul]
      exact h1.trans_eq h2
    set w : ℝ := 3 * ‖z‖ ^ 2 / (40 * t)
    have hw_nn : 0 ≤ w := by positivity
    have hexp_split : Real.exp (-‖z‖ ^ 2 / (4 * s)) ≤
        Real.exp (-w) * Real.exp (-‖z‖ ^ 2 / (4 * (2 * t))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [w]
      have hdiff : -‖z‖ ^ 2 / (4 * s) ≤ -(3 * ‖z‖ ^ 2 / (40 * t)) + -‖z‖ ^ 2 / (4 * (2 * t)) := by
        have hrhs : -(3 * ‖z‖ ^ 2 / (40 * t)) + -‖z‖ ^ 2 / (4 * (2 * t)) =
            -‖z‖ ^ 2 / (5 * t) := by ring
        rw [hrhs, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      exact hdiff
    have hw_exp_le : w * Real.exp (-w) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos w)]
      linarith [Real.add_one_le_exp w]
    have hexp_le_one : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hz2_exp : ‖z‖ ^ 2 * Real.exp (-w) ≤ 40 * t / 3 := by
      have hid : ‖z‖ ^ 2 = (40 * t / 3) * w := by dsimp only [w]; field_simp
      rw [hid, mul_assoc]
      calc (40 * t / 3) * (w * Real.exp (-w)) ≤ (40 * t / 3) * 1 :=
            mul_le_mul_of_nonneg_left hw_exp_le (by positivity)
        _ = 40 * t / 3 := mul_one _
    calc |‖z‖ ^ 2 / (4 * s ^ 2) - d / (2 * s)| * heatKernel s z
        ≤ (4 * ‖z‖ ^ 2 / (9 * t ^ 2) + 2 * d / (3 * t)) *
            ((4 * π * s) ^ (-d / 2) * Real.exp (-‖z‖ ^ 2 / (4 * s))) := by
          rw [← heatKernel_apply s z]
          exact mul_le_mul_of_nonneg_right hpoly (heatKernel_pos hs_pos z).le
      _ ≤ (4 * ‖z‖ ^ 2 / (9 * t ^ 2) + 2 * d / (3 * t)) *
            ((C_k * (4 * π * (2 * t)) ^ (-d / 2)) *
              (Real.exp (-w) * Real.exp (-‖z‖ ^ 2 / (4 * (2 * t))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hpref hexp_split (Real.exp_pos _).le (by positivity)
      _ = C_k * ((4 / (9 * t ^ 2)) * (‖z‖ ^ 2 * Real.exp (-w)) +
              (2 * d / (3 * t)) * Real.exp (-w)) * heatKernel (2 * t) z := by
          rw [heatKernel_apply (2 * t) z]
          ring
      _ ≤ C_k * ((4 / (9 * t ^ 2)) * (40 * t / 3) + (2 * d / (3 * t)) * 1) *
            heatKernel (2 * t) z := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (heatKernel_pos h2t z).le
          exact add_le_add (mul_le_mul_of_nonneg_left hz2_exp (by positivity))
            (mul_le_mul_of_nonneg_left hexp_le_one (by positivity))
      _ = K_Δ * heatKernel (2 * t) z := by
          dsimp only [K_Δ]
          field_simp
          ring
  have hint_dom : Integrable
      (fun y : E ↦ K_Δ * (heatKernel (2 * t) (x - y) * φ₀ y)) volume := by
    refine ((hφ.integrable.const_mul ((4 * π * (2 * t)) ^ (-d / 2))).const_mul K_Δ).mono'
      ((((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφ.integrable.aestronglyMeasurable).const_mul K_Δ)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK_pos.le
      (mul_nonneg (heatKernel_pos h2t _).le (hφ.nonneg y)))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (heatKernel_le h2t _) (hφ.nonneg y)) hK_pos.le
  rw [laplacian_heatFlow hφ.integrable hs_pos x]
  calc |∫ y : E, Δ (heatKernel s : E → ℝ) (x - y) * φ₀ y|
      ≤ ∫ y : E, |Δ (heatKernel s : E → ℝ) (x - y) * φ₀ y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : E, K_Δ * (heatKernel (2 * t) (x - y) * φ₀ y) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _) hint_dom
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (hφ.nonneg y), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hk_bd (x - y)) (hφ.nonneg y)
    _ = K_Δ * heatFlow φ₀ (2 * t) x := by
        rw [heatFlow_apply, integral_const_mul]

/-- Uniform-in-$s$ integrable domination of $|(\log \phi_s(x) + 1)\Delta \phi_s(x)|$ for
$s \in B(t, t/4)$ under only `IsProbabilityDensity φ₀` and $\phi_{2t} \log \phi_{2t} \in L^1(E)$. -/
private lemma exists_s_uniform_log_mul_laplacian_dom {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    (hφ_ent : Integrable (fun x : E ↦ heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x))
      volume) :
    ∃ H_dom : E → ℝ, Integrable H_dom volume ∧
      ∀ s ∈ ball t (t / 4), ∀ x : E,
        |(Real.log (heatFlow φ₀ s x) + 1) * Δ (heatFlow φ₀ s) x| ≤ H_dom x := by
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_s_uniform_log_heatFlow_bound hφ ht
  obtain ⟨K_Δ, _hK_Δ, hlap_bd⟩ := exists_s_uniform_abs_laplacian_heatFlow_le hφ ht
  have h2t : 0 < 2 * t := by positivity
  refine ⟨fun x : E ↦ C_log * K_Δ * (heatFlow φ₀ (2 * t) x +
      |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)|),
    ((integrable_heatFlow hφ h2t).add hφ_ent.abs).const_mul (C_log * K_Δ), fun s hs x ↦ ?_⟩
  rw [abs_mul]
  have h1 := hlog_bd s hs x
  have h2 := hlap_bd s hs x
  have h3 : heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)| =
      |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)| := by
    rw [abs_mul, abs_of_pos (heatFlow_pos hφ h2t x)]
  calc |Real.log (heatFlow φ₀ s x) + 1| * |Δ (heatFlow φ₀ s) x|
      ≤ (C_log * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|)) * (K_Δ * heatFlow φ₀ (2 * t) x) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = C_log * K_Δ * (heatFlow φ₀ (2 * t) x +
          heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)|) := by ring
    _ = C_log * K_Δ * (heatFlow φ₀ (2 * t) x +
          |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)|) := by rw [h3]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma fderiv_apply_eq_iteratedFDeriv_two_db {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (x v₁ v₂ : E) :
    fderiv ℝ (fun z : E ↦ fderiv ℝ w z v₂) x v₁ = iteratedFDeriv ℝ 2 w x ![v₁, v₂] := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hd2 (differentiableAt_const v₂), iteratedFDeriv_two_apply]
  simp

/-- Global $L^1$ integrability of `‖iteratedFDeriv ℝ m (heatFlow φ₀ t) x‖` for $t > 0$. -/
private lemma integrable_iteratedFDeriv_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (fun x : E ↦ ‖iteratedFDeriv ℝ m (heatFlow φ₀ t) x‖) volume := by
  obtain ⟨Cm, hCm, hbdm⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) m
  have h2t : 0 < 2 * t := by positivity
  have hφ_cd := contDiff_heatFlow hφ.integrable ht
  refine ((integrable_heatFlow hφ h2t).const_mul (Cm * t ^ (-(m : ℝ) / 2))).mono'
    ((hφ_cd.continuous_iteratedFDeriv (m := m)
      (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).norm).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), iteratedFDeriv_heatFlow hφ.integrable ht m x,
    heatFlow_apply, ← integral_const_mul]
  have hint_y : Integrable
      (fun y : E ↦ (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y)) volume := by
    refine (hφ.integrable.const_mul
      ((Cm * t ^ (-(m : ℝ) / 2)) * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2))).mono'
      ((((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφ.integrable.aestronglyMeasurable).const_mul _)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (heatKernel_pos h2t _).le (hφ.nonneg y)))]
    calc (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y)
        ≤ (Cm * t ^ (-(m : ℝ) / 2)) *
            ((4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (heatKernel_le h2t _) (hφ.nonneg y)) (by positivity)
      _ = (Cm * t ^ (-(m : ℝ) / 2)) *
            (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y := by ring
  calc ‖∫ y : E, φ₀ y • iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖
      ≤ ∫ y : E, ‖φ₀ y • iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hint_y
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg y)]
        calc φ₀ y * ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖
            ≤ φ₀ y * (Cm * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) (x - y)) :=
              mul_le_mul_of_nonneg_left (hbdm t ht (x - y)) (hφ.nonneg y)
          _ = (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y) := by ring

private lemma integrable_and_integral_finset_sum_db {ι : Type*} (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : E ↦ ∑ i ∈ s, f i x) volume ∧
      ∫ x : E, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : E, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hfun : (fun x : E ↦ ∑ i ∈ insert a s, f i x) =
        f a + fun x : E ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact ha_int.add hint_s
    · have heq' : (fun x : E ↦ ∑ i ∈ insert a s, f i x) =
          fun x : E ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq', integral_add ha_int hint_s, Finset.sum_insert ha, heq_s]

/-- Global $L^1$ integrability of $(1 + \|x\|^2) \phi_\tau(x)$ for $\tau > 0$ when $\phi_0$ has
finite second moment. -/
private lemma integrable_one_add_norm_sq_mul_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.HasFiniteSecondMoment φ₀) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * heatFlow φ₀ τ x) volume := by
  have hk2 : Integrable (fun z : E ↦ ‖z‖ ^ 2 * heatKernel τ z) volume := by
    refine (integrable_norm_rpow_mul_heatKernel (E := E) hτ (α := 2) (by norm_num)).congr
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hc1 : Integrable (fun x : E ↦ ∫ y : E, (‖x - y‖ ^ 2 * heatKernel τ (x - y)) * φ₀ y)
      volume := by
    have hc := Integrable.integrable_convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hk2 hφ.1.integrable
    refine hc.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self
      (fun y : E ↦ (‖x - y‖ ^ 2 * heatKernel τ (x - y)) * φ₀ y) volume x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [sub_sub_cancel, mul_comm]
  have hc2 : Integrable (fun x : E ↦ ∫ y : E, heatKernel τ (x - y) * (‖y‖ ^ 2 * φ₀ y))
      volume := by
    have hc := Integrable.integrable_convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (integrable_heatKernel (E := E) hτ) hφ.2
    refine hc.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self
      (fun y : E ↦ heatKernel τ (x - y) * (‖y‖ ^ 2 * φ₀ y)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [sub_sub_cancel, mul_comm]
  have hsq_int : Integrable (fun x : E ↦ ‖x‖ ^ 2 * heatFlow φ₀ τ x) volume := by
    refine ((hc1.const_mul 2).add (hc2.const_mul 2)).mono'
      ((continuous_norm.pow 2).aestronglyMeasurable.mul
        (contDiff_heatFlow hφ.1.integrable hτ).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (heatFlow_nonneg hφ.1 hτ x)),
      heatFlow_apply, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    obtain ⟨M, _, hM⟩ : ∃ M > 0, ∀ z : E, ‖z‖ ^ 2 * heatKernel τ z ≤ M := by
      obtain ⟨C₂, _, hbd₂⟩ :=
        exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 0 (by norm_num : (0 : ℝ) ≤ 2)
      refine ⟨C₂ * τ ^ ((2 - (0 : ℝ)) / 2) * (4 * π * (4 * τ)) ^ (-(finrank ℝ E : ℝ) / 2),
        by positivity, fun z ↦ ?_⟩
      have hm := hbd₂ τ hτ z
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        abs_of_nonneg (heatKernel_pos hτ z).le] at hm
      have hm' : heatKernel τ z * ‖z‖ ^ 2 ≤
          C₂ * τ ^ ((2 - (0 : ℝ)) / 2) * heatKernel (4 * τ) z := by
        simpa [Real.rpow_two] using hm
      calc ‖z‖ ^ 2 * heatKernel τ z = heatKernel τ z * ‖z‖ ^ 2 := mul_comm _ _
        _ ≤ C₂ * τ ^ ((2 - (0 : ℝ)) / 2) * heatKernel (4 * τ) z := hm'
        _ ≤ _ := mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) z) (by positivity)
    have hdom_a : Integrable (fun y : E ↦ (‖x - y‖ ^ 2 * heatKernel τ (x - y)) * φ₀ y)
        volume := by
      refine (hφ.1.integrable.const_mul M).mono'
        ((((continuous_norm.pow 2).comp (continuous_const.sub continuous_id)).mul
          ((contDiff_heatKernel τ (k := 0)).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          hφ.1.integrable.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (heatKernel_pos hτ _).le) (hφ.1.nonneg y))]
      exact mul_le_mul_of_nonneg_right (hM (x - y)) (hφ.1.nonneg y)
    have hdom_b : Integrable (fun y : E ↦ heatKernel τ (x - y) * (‖y‖ ^ 2 * φ₀ y))
        volume := by
      refine (hφ.2.const_mul ((4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2))).mono'
        (((contDiff_heatKernel τ (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hφ.2.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos hτ _).le
        (mul_nonneg (sq_nonneg _) (hφ.1.nonneg y)))]
      exact mul_le_mul_of_nonneg_right (heatKernel_le hτ _)
        (mul_nonneg (sq_nonneg _) (hφ.1.nonneg y))
    have hint_y : Integrable (fun y : E ↦ ‖x‖ ^ 2 * (heatKernel τ (x - y) * φ₀ y)) volume := by
      refine (hφ.1.integrable.const_mul
        (‖x‖ ^ 2 * (4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2))).mono'
        ((((contDiff_heatKernel τ (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hφ.1.integrable.aestronglyMeasurable).const_mul _)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg (heatKernel_pos hτ _).le (hφ.1.nonneg y)))]
      calc ‖x‖ ^ 2 * (heatKernel τ (x - y) * φ₀ y)
          ≤ ‖x‖ ^ 2 * ((4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (heatKernel_le hτ _) (hφ.1.nonneg y)) (sq_nonneg _)
        _ = ‖x‖ ^ 2 * (4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y := by ring
    rw [← integral_add (hdom_a.const_mul 2) (hdom_b.const_mul 2)]
    refine integral_mono hint_y ((hdom_a.const_mul 2).add (hdom_b.const_mul 2)) fun y ↦ ?_
    have hx_le : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      have _hsub_le : (‖x - y‖ - ‖y‖) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [norm_nonneg x, norm_nonneg (x - y), norm_nonneg y]
    calc ‖x‖ ^ 2 * (heatKernel τ (x - y) * φ₀ y)
        ≤ (2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2) * (heatKernel τ (x - y) * φ₀ y) :=
          mul_le_mul_of_nonneg_right hx_le
            (mul_nonneg (heatKernel_pos hτ _).le (hφ.1.nonneg y))
      _ = 2 * ((‖x - y‖ ^ 2 * heatKernel τ (x - y)) * φ₀ y) +
            2 * (heatKernel τ (x - y) * (‖y‖ ^ 2 * φ₀ y)) := by ring
  refine ((integrable_heatFlow hφ.1 hτ).add hsq_int).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- For any initial density with finite second moment and any $t > 0$,
$\phi_t \log \phi_t \in L^1(E)$. -/
theorem integrable_heatFlow_mul_log_of_hasFiniteSecondMoment {φ₀ : E → ℝ}
    (hφ : InformationTheory.HasFiniteSecondMoment φ₀) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ heatFlow φ₀ t x * Real.log (heatFlow φ₀ t x)) volume := by
  obtain ⟨C_log, _, hlog_bd⟩ :=
    exists_s_uniform_log_heatFlow_bound_of_hasFiniteSecondMoment hφ ht
  have ht_ball : t ∈ ball t (t / 2) := Metric.mem_ball_self (half_pos ht)
  have hmom := integrable_one_add_norm_sq_mul_heatFlow hφ ht
  refine (hmom.const_mul (C_log + 1)).mono'
    ((contDiff_heatFlow hφ.1.integrable ht).continuous.mul
      ((contDiff_heatFlow hφ.1.integrable ht).continuous.log
        (fun x ↦ (heatFlow_pos hφ.1 ht x).ne'))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatFlow_pos hφ.1 ht x)]
  have h1 := hlog_bd t ht_ball x
  have h2 : |Real.log (heatFlow φ₀ t x)| ≤ |Real.log (heatFlow φ₀ t x) + 1| + 1 := by
    have := abs_add_le (Real.log (heatFlow φ₀ t x) + 1) (-1)
    simpa using this
  calc heatFlow φ₀ t x * |Real.log (heatFlow φ₀ t x)|
      ≤ heatFlow φ₀ t x * ((C_log + 1) * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x‖]) (heatFlow_nonneg hφ.1 ht x)
    _ = (C_log + 1) * ((1 + ‖x‖ ^ 2) * heatFlow φ₀ t x) := by ring

/-- Global $L^1$ integrability of $\Delta \phi_t(x)$ for $t > 0$. -/
private lemma integrable_laplacian_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ Δ (heatFlow φ₀ t) x) volume := by
  set b := stdOrthonormalBasis ℝ E
  have hφ_cd := contDiff_heatFlow hφ.integrable ht
  have hlap_s : (fun x : E ↦ Δ (heatFlow φ₀ t) x) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i] :=
    funext fun x ↦ by rw [laplacian_eq_traceL_iteratedFDeriv]; simp [b]
  rw [hlap_s]
  refine (integrable_and_integral_finset_sum_db Finset.univ fun i _ ↦ ?_).1
  refine (integrable_iteratedFDeriv_heatFlow hφ ht 2).mono'
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
      (hφ_cd.continuous_iteratedFDeriv (m := 2)
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i]|
      = ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i]‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x‖ * ∏ j : Fin 2, ‖(![b i, b i] : Fin 2 → E) j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x‖ := by
        simp [Fin.prod_univ_two, b.orthonormal.1 i]

/-- Vanishing of the global Laplacian integral $\int_E \Delta \phi_t(x)\,dx = 0$ for $t > 0$. -/
private lemma integral_laplacian_heatFlow_eq_zero {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, Δ (heatFlow φ₀ t) x = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have hφ_cd := contDiff_heatFlow hφ.integrable ht
  have hφ_cd2 : ContDiff ℝ 2 (heatFlow φ₀ t) := hφ_cd.of_le (by norm_num)
  have hlap_eq : Δ (heatFlow φ₀ t) = fun x : E ↦
      ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i] := by
    ext x
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b]
  have hint_i : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i]) volume := by
    intro i
    refine (integrable_iteratedFDeriv_heatFlow hφ ht 2).mono'
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
        (hφ_cd.continuous_iteratedFDeriv (m := 2)
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i]|
        = ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i]‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x‖ * ∏ j : Fin 2, ‖(![b i, b i] : Fin 2 → E) j‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x‖ := by
          simp [Fin.prod_univ_two, b.orthonormal.1 i]
  rw [hlap_eq, (integrable_and_integral_finset_sum_db Finset.univ fun i _ ↦ hint_i i).2]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set g_i : E → ℝ := fun z ↦ fderiv ℝ (heatFlow φ₀ t) z (b i)
  have hg_diff : Differentiable ℝ g_i :=
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
      (hφ_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _)).differentiable one_ne_zero
  have hg_int : Integrable g_i volume := by
    refine (integrable_iteratedFDeriv_heatFlow hφ ht 1).mono'
      hg_diff.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_one]
    calc |fderiv ℝ (heatFlow φ₀ t) x (b i)|
        = ‖fderiv ℝ (heatFlow φ₀ t) x (b i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (heatFlow φ₀ t) x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (heatFlow φ₀ t) x‖ := by rw [(b.orthonormal.1 i), mul_one]
  have hdg_eq : (fun x : E ↦ iteratedFDeriv ℝ 2 (heatFlow φ₀ t) x ![b i, b i]) =
      fun x : E ↦ fderiv ℝ g_i x (b i) :=
    funext fun x ↦ (fderiv_apply_eq_iteratedFDeriv_two_db hφ_cd2 x (b i) (b i)).symm
  have hdg_int : Integrable (fun x : E ↦ fderiv ℝ g_i x (b i)) volume := by
    rw [← hdg_eq]
    exact hint_i i
  have hdg_one : Integrable (fun x : E ↦ (1 : ℝ) * fderiv ℝ g_i x (b i)) volume := by
    simpa using hdg_int
  have hg_one : Integrable (fun x : E ↦ (1 : ℝ) * g_i x) volume := by
    simpa using hg_int
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
    (f := fun _ : E ↦ (1 : ℝ)) (g := g_i) (by simp) hdg_one hg_one
    (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hg_diff x)
  rw [hdg_eq]
  simpa using hibp

/-- Integration by parts for $\int_E \log \phi_t(x) \, \Delta \phi_t(x)\,dx = -I(\phi_t)$. -/
private lemma integral_log_mul_laplacian_heatFlow_eq_neg_fisherInfo {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    (hφ_ent : Integrable (fun x : E ↦ heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x))
      volume) :
    ∫ x : E, Real.log (heatFlow φ₀ t x) * Δ (heatFlow φ₀ t) x =
      -InformationTheory.densityFisherInfo (heatFlow φ₀ t) := by
  set b := stdOrthonormalBasis ℝ E
  set u := heatFlow φ₀ t
  have hu_cd := contDiff_heatFlow hφ.integrable ht
  have hu_cd2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by simp)
  have hlog_diff : Differentiable ℝ (fun x : E ↦ Real.log (u x)) := fun x ↦
    ((Real.hasDerivAt_log (heatFlow_pos hφ ht x).ne').comp_hasFDerivAt x
      (hu_diff x).hasFDerivAt).differentiableAt
  have hlog_fd : ∀ x v, fderiv ℝ (fun z : E ↦ Real.log (u z)) x v = (u x)⁻¹ * fderiv ℝ u x v := by
    intro x v
    have hd := (Real.hasDerivAt_log (heatFlow_pos hφ ht x).ne').comp_hasFDerivAt x
      (hu_diff x).hasFDerivAt
    have hdf : fderiv ℝ (fun z : E ↦ Real.log (u z)) x =
        (heatFlow φ₀ t x)⁻¹ • fderiv ℝ u x := hd.fderiv
    rw [hdf, smul_apply, smul_eq_mul]
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_s_uniform_log_heatFlow_bound hφ ht
  have ht_ball : t ∈ ball t (t / 4) := Metric.mem_ball_self (by positivity)
  have h2t : 0 < 2 * t := by positivity
  have hlog_bound : ∀ x : E,
      |Real.log (u x)| ≤ (C_log + 1) * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|) := by
    intro x
    have h1 := hlog_bd t ht_ball x
    have h2 : |Real.log (u x)| ≤ |Real.log (u x) + 1| + 1 := by
      have := abs_add_le (Real.log (u x) + 1) (-1)
      simpa using this
    nlinarith [abs_nonneg (Real.log (heatFlow φ₀ (2 * t) x))]
  have hm_bd : ∀ (m : ℕ), ∃ Km > 0, ∀ x : E,
      ‖iteratedFDeriv ℝ m u x‖ ≤ Km * heatFlow φ₀ (2 * t) x := by
    intro m
    obtain ⟨Cm, hCm, hbdm⟩ :=
      exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) m
    refine ⟨Cm * t ^ (-(m : ℝ) / 2), by positivity, fun x ↦ ?_⟩
    dsimp only [u]
    rw [iteratedFDeriv_heatFlow hφ.integrable ht m x, heatFlow_apply, ← integral_const_mul]
    have hint_y : Integrable
        (fun y : E ↦ (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y)) volume := by
      refine (hφ.integrable.const_mul
        ((Cm * t ^ (-(m : ℝ) / 2)) * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2))).mono'
        ((((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hφ.integrable.aestronglyMeasurable).const_mul _)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (heatKernel_pos h2t _).le (hφ.nonneg y)))]
      calc (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y)
          ≤ (Cm * t ^ (-(m : ℝ) / 2)) *
              ((4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (heatKernel_le h2t _) (hφ.nonneg y)) (by positivity)
        _ = (Cm * t ^ (-(m : ℝ) / 2)) *
              (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y := by ring
    calc ‖∫ y : E, φ₀ y • iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖
        ≤ ∫ y : E, ‖φ₀ y • iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hint_y
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg y)]
          calc φ₀ y * ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖
              ≤ φ₀ y * (Cm * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) (x - y)) :=
                mul_le_mul_of_nonneg_left (hbdm t ht (x - y)) (hφ.nonneg y)
            _ = (Cm * t ^ (-(m : ℝ) / 2)) * (heatKernel (2 * t) (x - y) * φ₀ y) := by ring
  obtain ⟨K₁, _hK₁, hm1_bd⟩ := hm_bd 1
  obtain ⟨K₂, _hK₂, hm2_bd⟩ := hm_bd 2
  have hent_dom : Integrable (fun x : E ↦
      heatFlow φ₀ (2 * t) x + |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)|)
      volume :=
    (integrable_heatFlow hφ h2t).add hφ_ent.abs
  have hfish_int : Integrable (fun x : E ↦ ‖fderiv ℝ u x‖ ^ 2 / u x) volume := by
    have hsq := integrable_norm_iteratedFDeriv_transformedDensity_rpow hφ (δ := 1)
      (by norm_num) ht (p := 2) (by norm_num) (m := 1) le_rfl (by norm_num)
    refine (hsq.const_mul 4).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hu_pos : 0 < u x := heatFlow_pos hφ ht x
    have hfd := fderiv_rpow_apply (hu_cd.of_le (by norm_num)) hu_pos ((1 : ℝ) / (1 + 1))
    have hfun : (fun y : E ↦ transformedDensity 1 φ₀ t y) =
        fun y : E ↦ (u y) ^ ((1 : ℝ) / (1 + 1)) := by
      ext y
      exact transformedDensity_apply 1 φ₀ t y
    have hnorm1 : ‖iteratedFDeriv ℝ 1 (transformedDensity 1 φ₀ t) x‖ =
        (1 / 2 : ℝ) * (u x) ^ (-(1 : ℝ) / 2) * ‖fderiv ℝ u x‖ := by
      rw [norm_iteratedFDeriv_one]
      have hfd_eq : fderiv ℝ (transformedDensity 1 φ₀ t) x =
          fderiv ℝ (fun y : E ↦ (u y) ^ ((1 : ℝ) / (1 + 1))) x :=
        congr_arg (fun g : E → ℝ ↦ fderiv ℝ g x) hfun
      rw [hfd_eq]
      have hf_eq : fderiv ℝ (fun y : E ↦ (u y) ^ ((1 : ℝ) / (1 + 1))) x =
          ((1 : ℝ) / (1 + 1) * (u x) ^ ((1 : ℝ) / (1 + 1) - 1)) • fderiv ℝ u x := by
        ext v
        exact hfd v
      rw [hf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      norm_num
    have hrpow2 : ‖iteratedFDeriv ℝ 1 (transformedDensity 1 φ₀ t) x‖ ^ (2 : ℝ) =
        ‖iteratedFDeriv ℝ 1 (transformedDensity 1 φ₀ t) x‖ ^ 2 := by
      rw [Real.rpow_two]
    rw [hrpow2, hnorm1]
    have hsq_rpow : ((u x) ^ (-(1 : ℝ) / 2)) ^ 2 = (u x)⁻¹ := by
      rw [← Real.rpow_natCast ((u x) ^ (-(1 : ℝ) / 2)), ← Real.rpow_mul hu_pos.le,
        Nat.cast_ofNat, show (-(1 : ℝ) / 2) * 2 = -1 by norm_num, Real.rpow_neg_one]
    calc 4 * ((1 / 2 : ℝ) * (u x) ^ (-(1 : ℝ) / 2) * ‖fderiv ℝ u x‖) ^ 2
        = ‖fderiv ℝ u x‖ ^ 2 * (u x)⁻¹ := by
          rw [mul_pow, mul_pow, hsq_rpow]
          ring
      _ = ‖fderiv ℝ u x‖ ^ 2 / u x := (div_eq_mul_inv _ _).symm
  have hterm_int : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ Real.log (u x) * iteratedFDeriv ℝ 2 u x ![b i, b i]) volume := by
    intro i
    refine (hent_dom.const_mul ((C_log + 1) * K₂)).mono'
      (hlog_diff.continuous.aestronglyMeasurable.mul
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
          (hu_cd.continuous_iteratedFDeriv (m := 2)
            (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |iteratedFDeriv ℝ 2 u x ![b i, b i]| ≤ K₂ * heatFlow φ₀ (2 * t) x := by
      calc |iteratedFDeriv ℝ 2 u x ![b i, b i]|
          = ‖iteratedFDeriv ℝ 2 u x ![b i, b i]‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ∏ j : Fin 2, ‖(![b i, b i] : Fin 2 → E) j‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 u x‖ := by simp [Fin.prod_univ_two, b.orthonormal.1 i]
        _ ≤ K₂ * heatFlow φ₀ (2 * t) x := hm2_bd x
    have h3 : heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)| =
        |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)| := by
      rw [abs_mul, abs_of_pos (heatFlow_pos hφ h2t x)]
    calc |Real.log (u x)| * |iteratedFDeriv ℝ 2 u x ![b i, b i]|
        ≤ ((C_log + 1) * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|)) *
            (K₂ * heatFlow φ₀ (2 * t) x) :=
          mul_le_mul (hlog_bound x) h2 (abs_nonneg _) (by positivity)
      _ = (C_log + 1) * K₂ * (heatFlow φ₀ (2 * t) x +
            heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)|) := by ring
      _ = (C_log + 1) * K₂ * (heatFlow φ₀ (2 * t) x +
            |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)|) := by rw [h3]
  have hlap_eq : (fun x : E ↦ Real.log (u x) * Δ u x) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E),
        Real.log (u x) * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    ext x
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b, Finset.mul_sum]
  rw [hlap_eq, (integrable_and_integral_finset_sum_db Finset.univ fun i _ ↦ hterm_int i).2]
  have hibp : ∀ i : Fin (finrank ℝ E),
      ∫ x : E, Real.log (u x) * iteratedFDeriv ℝ 2 u x ![b i, b i] =
        ∫ x : E, -((u x)⁻¹ * (fderiv ℝ u x (b i)) ^ 2) := by
    intro i
    set g_i : E → ℝ := fun z ↦ fderiv ℝ u z (b i)
    have hg_diff : Differentiable ℝ g_i :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
        (hu_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _)).differentiable one_ne_zero
    have _hdg_eq : (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b i]) =
        fun x : E ↦ fderiv ℝ g_i x (b i) :=
      funext fun x ↦ (fderiv_apply_eq_iteratedFDeriv_two_db hu_cd2 x (b i) (b i)).symm
    have hf'g_eq : (fun x : E ↦ fderiv ℝ (fun z : E ↦ Real.log (u z)) x (b i) * g_i x) =
        fun x : E ↦ (u x)⁻¹ * (fderiv ℝ u x (b i)) ^ 2 :=
      funext fun x ↦ by rw [hlog_fd x (b i)]; dsimp only [g_i]; ring
    have hf'g_int : Integrable (fun x : E ↦ (u x)⁻¹ * (fderiv ℝ u x (b i)) ^ 2) volume := by
      refine hfish_int.mono'
        (((hu_diff.continuous.inv₀
          (fun x ↦ (heatFlow_pos hφ ht x).ne')).aestronglyMeasurable).mul
          ((hg_diff.continuous.pow 2).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      have hu_pos : 0 < u x := heatFlow_pos hφ ht x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hu_pos.le) (sq_nonneg _)),
        div_eq_mul_inv, mul_comm (‖fderiv ℝ u x‖ ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hu_pos.le)
      calc (fderiv ℝ u x (b i)) ^ 2
          ≤ (‖fderiv ℝ u x‖ * ‖b i‖) ^ 2 := by
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            calc |fderiv ℝ u x (b i)|
                = ‖fderiv ℝ u x (b i)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ u x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ u x‖ ^ 2 := by rw [(b.orthonormal.1 i), mul_one]
    have hfg_int : Integrable (fun x : E ↦ Real.log (u x) * g_i x) volume := by
      refine (hent_dom.const_mul ((C_log + 1) * K₁)).mono'
        (hlog_diff.continuous.aestronglyMeasurable.mul hg_diff.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |g_i x| ≤ K₁ * heatFlow φ₀ (2 * t) x := by
        calc |fderiv ℝ u x (b i)|
            = ‖fderiv ℝ u x (b i)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ u x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 1 u x‖ := by
              rw [(b.orthonormal.1 i), mul_one, norm_iteratedFDeriv_one]
          _ ≤ K₁ * heatFlow φ₀ (2 * t) x := hm1_bd x
      have h3 : heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)| =
          |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)| := by
        rw [abs_mul, abs_of_pos (heatFlow_pos hφ h2t x)]
      calc |Real.log (u x)| * |g_i x|
          ≤ ((C_log + 1) * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|)) *
              (K₁ * heatFlow φ₀ (2 * t) x) :=
            mul_le_mul (hlog_bound x) h1 (abs_nonneg _) (by positivity)
        _ = (C_log + 1) * K₁ * (heatFlow φ₀ (2 * t) x +
              heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)|) := by ring
        _ = (C_log + 1) * K₁ * (heatFlow φ₀ (2 * t) x +
              |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)|) := by rw [h3]
    have hf'g_int' : Integrable
        (fun x : E ↦ fderiv ℝ (fun z : E ↦ Real.log (u z)) x (b i) * g_i x) volume := by
      rwa [hf'g_eq]
    have hfg'_int' : Integrable (fun x : E ↦ Real.log (u x) * fderiv ℝ g_i x (b i)) volume := by
      have heq : (fun x : E ↦ Real.log (u x) * fderiv ℝ g_i x (b i)) =
          fun x : E ↦ Real.log (u x) * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
        ext x
        rw [fderiv_apply_eq_iteratedFDeriv_two_db hu_cd2 x (b i) (b i)]
      rw [heq]
      exact hterm_int i
    have hibp_raw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (v := b i) hf'g_int' hfg'_int' hfg_int
      (fun x _ ↦ hlog_diff x) (fun x _ ↦ hg_diff x)
    rw [hf'g_eq] at hibp_raw
    have hrew : (fun x : E ↦ Real.log (u x) * fderiv ℝ g_i x (b i)) =
        fun x : E ↦ Real.log (u x) * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
      ext x
      rw [fderiv_apply_eq_iteratedFDeriv_two_db hu_cd2 x (b i) (b i)]
    rw [hrew] at hibp_raw
    rw [hibp_raw, integral_neg]
  simp_rw [hibp]
  have hneg_int : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ -((u x)⁻¹ * (fderiv ℝ u x (b i)) ^ 2)) volume := by
    intro i
    refine hfish_int.mono'
      ((((hu_diff.continuous.inv₀
        (fun x ↦ (heatFlow_pos hφ ht x).ne')).aestronglyMeasurable).mul
        (((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (hu_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).continuous).pow 2
          |>.aestronglyMeasurable)).neg)
      (Eventually.of_forall fun x ↦ ?_)
    have hu_pos : 0 < u x := heatFlow_pos hφ ht x
    rw [Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hu_pos.le) (sq_nonneg _)),
      div_eq_mul_inv, mul_comm (‖fderiv ℝ u x‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hu_pos.le)
    calc (fderiv ℝ u x (b i)) ^ 2
        ≤ (‖fderiv ℝ u x‖ * ‖b i‖) ^ 2 := by
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc |fderiv ℝ u x (b i)|
              = ‖fderiv ℝ u x (b i)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ u x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u x‖ ^ 2 := by rw [(b.orthonormal.1 i), mul_one]
  rw [← (integrable_and_integral_finset_sum_db Finset.univ fun i _ ↦ hneg_int i).2]
  have hsum_eq : (fun x : E ↦ ∑ i : Fin (finrank ℝ E), -((u x)⁻¹ * (fderiv ℝ u x (b i)) ^ 2)) =
      fun x : E ↦ -(‖fderiv ℝ u x‖ ^ 2 / u x) := by
    ext x
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, div_eq_mul_inv, mul_comm (‖fderiv ℝ u x‖ ^ 2)]
    have hgrad : ‖fderiv ℝ u x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), (fderiv ℝ u x (b i)) ^ 2 := by
      have h1 := norm_gradient_sq_eq_sum_fderiv_sq u x
      rw [← h1]
      symm
      change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)‖ ^ 2 = _
      rw [LinearIsometryEquiv.norm_map]
    rw [hgrad]
  rw [hsum_eq, integral_neg, InformationTheory.fisherInfo_eq_fisherInfoQuot
    (heatFlow_nonneg hφ ht) hu_diff, InformationTheory.fisherInfoQuot_def]
  have huniv : {x : E | 0 < u x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact heatFlow_pos hφ ht x
  rw [huniv, setIntegral_univ]

/-- **de Bruijn identity (`\label{thm:ieee1}`, boundary case $q = 1$)**: for any probability
density $\phi_0$, $t > 0$, and $\phi_{2t} \log \phi_{2t} \in L^1(E)$,
$$\frac{d}{dt} H(\phi_t) = I(\phi_t).$$ -/
theorem hasDerivAt_shannonDiffEntropy_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    (hφ_ent : Integrable (fun x : E ↦ heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x))
      volume) :
    HasDerivAt (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ₀ s))
      (InformationTheory.densityFisherInfo (heatFlow φ₀ t)) t := by
  obtain ⟨H_dom, hH_dom_int, hH_dom_bd⟩ := exists_s_uniform_log_mul_laplacian_dom hφ ht hφ_ent
  obtain ⟨C_log, _hC_log, hlog_bd⟩ := exists_s_uniform_log_heatFlow_bound hφ ht
  let F : ℝ → E → ℝ := fun s x ↦ -(heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x))
  let F' : ℝ → E → ℝ := fun s x ↦ -((Real.log (heatFlow φ₀ s x) + 1) * Δ (heatFlow φ₀ s) x)
  have ht_ball : t ∈ ball t (t / 4) := Metric.mem_ball_self (by positivity)
  have h2t : 0 < 2 * t := by positivity
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds t (by positivity : 0 < t / 4)) fun s hs ↦ ?_
    change dist s t < t / 4 at hs
    rw [Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    have hcont : Continuous (F s) := by
      refine ((contDiff_heatFlow hφ.integrable hs_pos).continuous.mul
        ((contDiff_heatFlow hφ.integrable hs_pos).continuous.log
          (fun x ↦ (heatFlow_pos hφ hs_pos x).ne'))).neg
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F t) volume := by
    set d := (finrank ℝ E : ℝ)
    set C₀ := (2 : ℝ) ^ (d / 2)
    have hC₀_pos : 0 < C₀ := by positivity
    have hφt_le_2t : ∀ x : E, heatFlow φ₀ t x ≤ C₀ * heatFlow φ₀ (2 * t) x := by
      intro x
      have hk_le : ∀ z : E, heatKernel t z ≤ C₀ * heatKernel (2 * t) z := by
        intro z
        rw [heatKernel_apply t z, heatKernel_apply (2 * t) z]
        have hpref : (4 * π * t) ^ (-d / 2) = C₀ * (4 * π * (2 * t)) ^ (-d / 2) := by
          have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
          conv_rhs => rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
          dsimp only [C₀]
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hexp : d / 2 + -d / 2 = 0 := by ring
          rw [hexp, Real.rpow_zero, one_mul]
        have hexp : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ Real.exp (-‖z‖ ^ 2 / (4 * (2 * t))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        rw [hpref, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (by positivity)) hC₀_pos.le
      have hint_dom : Integrable
          (fun y : E ↦ C₀ * (heatKernel (2 * t) (x - y) * φ₀ y)) volume := by
        refine (hφ.integrable.const_mul ((4 * π * (2 * t)) ^ (-d / 2))).const_mul C₀ |>.mono'
          ((((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hφ.integrable.aestronglyMeasurable).const_mul C₀)
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₀_pos.le
          (mul_nonneg (heatKernel_pos h2t _).le (hφ.nonneg y)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (heatKernel_le h2t _) (hφ.nonneg y)) hC₀_pos.le
      rw [heatFlow_apply]
      calc ∫ y : E, heatKernel t (x - y) * φ₀ y
          ≤ ∫ y : E, C₀ * (heatKernel (2 * t) (x - y) * φ₀ y) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦
              mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y))
              hint_dom (Eventually.of_forall fun y ↦ ?_)
            dsimp only
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hk_le (x - y)) (hφ.nonneg y)
        _ = C₀ * heatFlow φ₀ (2 * t) x := by
            rw [heatFlow_apply, integral_const_mul]
    have hent_dom : Integrable (fun x : E ↦
        heatFlow φ₀ (2 * t) x + |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)|)
        volume :=
      (integrable_heatFlow hφ h2t).add hφ_ent.abs
    refine (hent_dom.const_mul ((C_log + 1) * C₀)).mono'
      (((contDiff_heatFlow hφ.integrable ht).continuous.mul
        ((contDiff_heatFlow hφ.integrable ht).continuous.log
          (fun x ↦ (heatFlow_pos hφ ht x).ne'))).neg).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (heatFlow_pos hφ ht x)]
    have h1 := hlog_bd t ht_ball x
    have h2 : |Real.log (heatFlow φ₀ t x)| ≤ |Real.log (heatFlow φ₀ t x) + 1| + 1 := by
      have := abs_add_le (Real.log (heatFlow φ₀ t x) + 1) (-1)
      simpa using this
    have hlog_b : |Real.log (heatFlow φ₀ t x)| ≤
        (C_log + 1) * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|) := by
      nlinarith [abs_nonneg (Real.log (heatFlow φ₀ (2 * t) x))]
    have h3 : heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)| =
        |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)| := by
      rw [abs_mul, abs_of_pos (heatFlow_pos hφ h2t x)]
    calc heatFlow φ₀ t x * |Real.log (heatFlow φ₀ t x)|
        ≤ (C₀ * heatFlow φ₀ (2 * t) x) *
            ((C_log + 1) * (1 + |Real.log (heatFlow φ₀ (2 * t) x)|)) :=
          mul_le_mul (hφt_le_2t x) hlog_b (abs_nonneg _)
            (mul_nonneg hC₀_pos.le (heatFlow_pos hφ h2t x).le)
      _ = (C_log + 1) * C₀ * (heatFlow φ₀ (2 * t) x +
            heatFlow φ₀ (2 * t) x * |Real.log (heatFlow φ₀ (2 * t) x)|) := by ring
      _ = (C_log + 1) * C₀ * (heatFlow φ₀ (2 * t) x +
            |heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)|) := by rw [h3]
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hcont : Continuous (F' t) := by
      refine ((((contDiff_heatFlow hφ.integrable ht).continuous.log
        (fun x ↦ (heatFlow_pos hφ ht x).ne')).add continuous_const).mul
        (((contDiff_heatFlow hφ.integrable ht).of_le
          (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian)).neg
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ ball t (t / 4), ‖F' s x‖ ≤ H_dom x := by
    refine Eventually.of_forall fun x s hs ↦ ?_
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_neg]
    exact hH_dom_bd s hs x
  have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ ball t (t / 4), HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    refine Eventually.of_forall fun x s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    have hφ_pos : 0 < heatFlow φ₀ s x := heatFlow_pos hφ hs_pos x
    have hd_φ : HasDerivAt (fun r ↦ heatFlow φ₀ r x) (Δ (heatFlow φ₀ s) x) s :=
      hasDerivAt_heatFlow hφ.integrable hs_pos x
    have hd_log : HasDerivAt (fun r ↦ Real.log (heatFlow φ₀ r x))
        ((heatFlow φ₀ s x)⁻¹ * Δ (heatFlow φ₀ s) x) s := by
      have hc := (Real.hasDerivAt_log hφ_pos.ne').comp s hd_φ
      refine hc.congr_deriv ?_
      ring
    have hd_prod : HasDerivAt (fun r ↦ heatFlow φ₀ r x * Real.log (heatFlow φ₀ r x))
        (Δ (heatFlow φ₀ s) x * Real.log (heatFlow φ₀ s x) +
          heatFlow φ₀ s x * ((heatFlow φ₀ s x)⁻¹ * Δ (heatFlow φ₀ s) x)) s :=
      hd_φ.mul hd_log
    refine hd_prod.neg.congr_deriv ?_
    dsimp only [F']
    have hne : heatFlow φ₀ s x ≠ 0 := hφ_pos.ne'
    field_simp
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (by positivity : 0 < t / 4))
    hF_meas hF_int hF'_meas h_bound hH_dom_int h_diff).2
  have hint_eq : ∫ x : E, F' t x = InformationTheory.densityFisherInfo (heatFlow φ₀ t) := by
    have h1 : Integrable (fun x : E ↦ Real.log (heatFlow φ₀ t x) * Δ (heatFlow φ₀ t) x) volume := by
      have hsub : (fun x : E ↦ Real.log (heatFlow φ₀ t x) * Δ (heatFlow φ₀ t) x) =
          fun x : E ↦ (Real.log (heatFlow φ₀ t x) + 1) * Δ (heatFlow φ₀ t) x -
            Δ (heatFlow φ₀ t) x := funext fun _ ↦ by ring
      rw [hsub]
      have hdom1 : Integrable
          (fun x : E ↦ (Real.log (heatFlow φ₀ t x) + 1) * Δ (heatFlow φ₀ t) x) volume :=
        hH_dom_int.mono' (hF'_meas.neg.congr (Eventually.of_forall fun _ ↦ by simp [F']))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact hH_dom_bd t ht_ball x)
      exact hdom1.sub (integrable_laplacian_heatFlow hφ ht)
    have hsplit_fn : F' t = fun x : E ↦
        -(Real.log (heatFlow φ₀ t x) * Δ (heatFlow φ₀ t) x + Δ (heatFlow φ₀ t) x) :=
      funext fun _ ↦ by dsimp only [F']; ring
    rw [hsplit_fn, integral_neg, integral_add h1 (integrable_laplacian_heatFlow hφ ht),
      integral_log_mul_laplacian_heatFlow_eq_neg_fisherInfo hφ ht hφ_ent,
      integral_laplacian_heatFlow_eq_zero hφ ht]
    ring
  rw [hint_eq] at hmain
  refine hmain.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [F]
  rw [InformationTheory.shannonDiffEntropy_def, ← integral_neg]

end DeBruijnIdentity

end Papers.arxiv_2601_12944
