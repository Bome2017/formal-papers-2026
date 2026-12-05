module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.SveHolderRegularity
public import Papers.arxiv_2609_17472.VolterraResolvent
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# Uniform Stability and Pointwise `C^0([0, T]; L^p)` / `L^p(Ω; L^q)` Error Bounds for SVEs

Formalization (under standard Lean axioms) of Subsection 3.2 (Proposition 3.6 through
Corollary 3.10) of `arXiv:2609.17472v1` (Noé Corneille, Kristin Kirchner, Pietro Pezzoli Frigerio):

* `continuousOn_eLpNorm_of_eHolderLpNorm_lt_top`, `continuousOn_eLpNorm_sq`,
  `continuousOn_eLpNorm_sq_sub`: continuity on `[0, T]` of `t ↦ ‖Z_t‖_{L^p}`, `‖Z_t‖_{L^p}^2`,
  and `‖X_t - Y_t‖_{L^p}^2`.
* `\label{prop:xi_bdd_stability}` — `c0LpNorm_xi_unif_bound`: `ξ`-uniform `C^0([0, T]; L^p)`
  stability for approximating SVE solutions `(XHat ξ)_{ξ ∈ Ξ}`.
* `\label{rmk:def_bT-hat_sigmaT-hat}`, `\label{eq:bhat_sigmahat}` — `sveApproxCoeffBoundDrift`,
  `sveApproxCoeffBoundDiffusion`, `HasLipschitzSVECoeffs.c0LpNorm_approx_drift_and_diffusion_le`,
  `HasLipschitzSVECoeffs.essSup_approx_drift_and_diffusion_le`.
* `\label{thm:C0Lp-err_non-conv}` — `c0LpNorm_sub_nonConv_le`: pointwise `L^p(Ω)` error bound for
  non-convolution kernel approximations with `C > 0` independent of `ξ` and `t ∈ [0, T]`.
* `\label{cor:strong_error_Lp_conv}`, `\label{cor:path_dependent_Lp}` — `c0LpNorm_sub_conv_le`,
  `lpLqNorm_sub_conv_le`: convolution and uniform `L^p(Ω; L^q(0, T))` (`q ∈ [1, p]`) bounds.

Once continuous SVE solutions `X, XHat` are given, `α T ∈ (0, 1]` from `HasNonConvKernelBounds` /
`HasUnifNonConvKernelApprox` suffices (strictly generalizing `α T > 1/p`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

/-! ### Private algebraic, `L^p`, integral Cauchy–Schwarz, and kernel helpers -/

private lemma sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma eLpNorm_add_two_toReal_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ : Ω → E}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) P) (hf₂ : MemLp f₂ (ENNReal.ofReal p) P) :
    (eLpNorm (f₁ + f₂) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm f₁ (ENNReal.ofReal p) P).toReal + (eLpNorm f₂ (ENNReal.ofReal p) P).toReal := by
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf₁.eLpNorm_ne_top, hf₂.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f₁) (g := f₂) (ENNReal.one_le_ofReal.mpr hp))
  rwa [ENNReal.toReal_add hf₁.eLpNorm_ne_top hf₂.eLpNorm_ne_top] at hle

private lemma eLpNorm_add_three_toReal_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ f₃ : Ω → E}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) P) (hf₂ : MemLp f₂ (ENNReal.ofReal p) P)
    (hf₃ : MemLp f₃ (ENNReal.ofReal p) P) :
    (eLpNorm (f₁ + f₂ + f₃) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm f₁ (ENNReal.ofReal p) P).toReal + (eLpNorm f₂ (ENNReal.ofReal p) P).toReal +
        (eLpNorm f₃ (ENNReal.ofReal p) P).toReal :=
  (eLpNorm_add_two_toReal_le hp (hf₁.add hf₂) hf₃).trans
    (add_le_add (eLpNorm_add_two_toReal_le hp hf₁ hf₂) le_rfl)

private lemma eLpNorm_add_four_toReal_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ f₃ f₄ : Ω → E}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) P) (hf₂ : MemLp f₂ (ENNReal.ofReal p) P)
    (hf₃ : MemLp f₃ (ENNReal.ofReal p) P) (hf₄ : MemLp f₄ (ENNReal.ofReal p) P) :
    (eLpNorm (f₁ + f₂ + f₃ + f₄) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm f₁ (ENNReal.ofReal p) P).toReal + (eLpNorm f₂ (ENNReal.ofReal p) P).toReal +
        (eLpNorm f₃ (ENNReal.ofReal p) P).toReal + (eLpNorm f₄ (ENNReal.ofReal p) P).toReal :=
  (eLpNorm_add_two_toReal_le hp ((hf₁.add hf₂).add hf₃) hf₄).trans
    (add_le_add (eLpNorm_add_three_toReal_le hp hf₁ hf₂ hf₃) le_rfl)

private lemma abs_toReal_eLpNorm_sub_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {f g : Ω → E}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    |(eLpNorm f (ENNReal.ofReal p) P).toReal - (eLpNorm g (ENNReal.ofReal p) P).toReal| ≤
      (eLpNorm (f - g) (ENNReal.ofReal p) P).toReal := by
  have h1 := eLpNorm_add_two_toReal_le hp (hf.sub hg) hg; rw [sub_add_cancel] at h1
  have h2 := eLpNorm_add_two_toReal_le hp (hg.sub hf) hf
  rw [sub_add_cancel, show g - f = -(f - g) by ext ω; simp, eLpNorm_neg] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma eLpNorm_sub_comp_le_mul {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ}
    {φ : E → F} {L : ℝ} (hL : 0 ≤ L) (hcont : Continuous φ)
    (hlip : ∀ x y, ‖φ x - φ y‖ ≤ L * ‖x - y‖) {f g : Ω → E}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    (eLpNorm (fun ω ↦ φ (f ω) - φ (g ω)) (ENNReal.ofReal p) P).toReal ≤
      L * (eLpNorm (f - g) (ENNReal.ofReal p) P).toReal := by
  have hsm := (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
    (hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  have hle : eLpNorm (fun ω ↦ φ (f ω) - φ (g ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L * eLpNorm (f - g) (ENNReal.ofReal p) P := by
    refine (eLpNorm_mono_ae_real hsm (.of_forall fun ω ↦ hlip (f ω) (g ω))).trans ?_
    change eLpNorm (L • fun ω ↦ ‖(f - g) ω‖) (ENNReal.ofReal p) P ≤ _
    exact (eLpNorm_const_smul_le' (c := L) (f := fun ω ↦ ‖(f - g) ω‖)).trans_eq (by
      rw [Real.eNorm_eq_ofReal hL, eLpNorm_norm (f - g) (hf.sub hg).aestronglyMeasurable])
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.sub hg).eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at hr

private lemma integral_abs_memLp_one {f : ℝ → ℝ} {a b : ℝ}
    (hf : MemLp f 1 (volume.restrict (Set.Ioo a b))) :
    IntegrableOn (fun u ↦ |f u|) (Set.Ioo a b) volume ∧
      ∫ u in Set.Ioo a b, |f u| = (eLpNorm f 1 (volume.restrict (Set.Ioo a b))).toReal := by
  have hfa := (memLp_one_iff_integrable.mp hf).norm; refine ⟨hfa, ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _) hfa.aestronglyMeasurable]
  congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]

private lemma integral_sq_memLp_two {f : ℝ → ℝ} {a b : ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo a b))) :
    IntegrableOn (fun u ↦ |f u| ^ 2) (Set.Ioo a b) volume ∧
      ∫ u in Set.Ioo a b, |f u| ^ 2 =
        (eLpNorm f 2 (volume.restrict (Set.Ioo a b))).toReal ^ 2 := by
  have hfs : IntegrableOn (fun u ↦ |f u| ^ 2) (Set.Ioo a b) volume := by
    simp_rw [sq_abs]; exact hf.integrable_sq
  refine ⟨hfs, ?_⟩
  have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofNat] at hle
  rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hfs (.of_forall fun _ ↦ sq_nonneg _)]
  congr 2; ext u
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two]

private lemma integrableOn_mul_of_bd {t C : ℝ} {K f : ℝ → ℝ}
    (hK : IntegrableOn K (Set.Ioo 0 t) volume) (hK_nn : ∀ u ∈ Set.Ioo 0 t, 0 ≤ K u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 t)))
    (hfb : ∀ u ∈ Set.Ioo 0 t, 0 ≤ f u ∧ f u ≤ C) :
    IntegrableOn (fun u ↦ K u * f u) (Set.Ioo 0 t) volume :=
  (hK.mul_const C).mono' (hK.aestronglyMeasurable.mul hfm)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn u hu) (hfb u hu).1)]
      exact mul_le_mul_of_nonneg_left (hfb u hu).2 (hK_nn u hu))

private lemma sq_integral_mul_le_of_nonneg {t B : ℝ} {K g : ℝ → ℝ}
    (hK_nn : ∀ u ∈ Set.Ioo 0 t, 0 ≤ K u) (hK_int : IntegrableOn K (Set.Ioo 0 t) volume)
    (hg_m : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 t)))
    (hg_nn : ∀ u ∈ Set.Ioo 0 t, 0 ≤ g u) (hg_bd : ∀ u ∈ Set.Ioo 0 t, g u ≤ B) :
    (∫ u in Set.Ioo 0 t, K u * g u) ^ 2 ≤
      (∫ u in Set.Ioo 0 t, K u) * ∫ u in Set.Ioo 0 t, K u * g u ^ 2 := by
  have hKg_int := integrableOn_mul_of_bd hK_int hK_nn hg_m fun u hu ↦ ⟨hg_nn u hu, hg_bd u hu⟩
  have hKg2_int := integrableOn_mul_of_bd hK_int hK_nn (hg_m.pow 2) fun u hu ↦
    ⟨sq_nonneg _, pow_le_pow_left₀ (hg_nn u hu) (hg_bd u hu) 2⟩
  set I₀ := ∫ u in Set.Ioo 0 t, K u; set I₁ := ∫ u in Set.Ioo 0 t, K u * g u
  set I₂ := ∫ u in Set.Ioo 0 t, K u * g u ^ 2
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo hK_nn
  have hI₁_nn : 0 ≤ I₁ :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg (hK_nn u hu) (hg_nn u hu)
  rcases hI₀_nn.eq_or_lt with hI₀_eq | hI₀_pos
  · have hI₁_le : I₁ ≤ I₀ * B := by
      rw [show I₀ * B = ∫ u in Set.Ioo 0 t, K u * B from (integral_mul_const B K).symm]
      exact integral_mono_ae hKg_int (hK_int.mul_const B) ((ae_restrict_mem
        measurableSet_Ioo).mono fun u hu ↦ mul_le_mul_of_nonneg_left (hg_bd u hu) (hK_nn u hu))
    rw [le_antisymm (hI₁_le.trans (by rw [← hI₀_eq, zero_mul])) hI₁_nn, ← hI₀_eq]; norm_num
  · have hquad_nn : 0 ≤ ∫ u in Set.Ioo 0 t,
        (I₀ ^ 2 * (K u * g u ^ 2) - 2 * I₀ * I₁ * (K u * g u)) + I₁ ^ 2 * K u :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦ by
        rw [show (I₀ ^ 2 * (K u * g u ^ 2) - 2 * I₀ * I₁ * (K u * g u)) + I₁ ^ 2 * K u =
          K u * (I₀ * g u - I₁) ^ 2 by ring]; exact mul_nonneg (hK_nn u hu) (sq_nonneg _)
    have hsub := integral_sub (hKg2_int.const_mul (I₀ ^ 2)) (hKg_int.const_mul (2 * I₀ * I₁))
    have hadd := integral_add ((hKg2_int.const_mul (I₀ ^ 2)).sub
      (hKg_int.const_mul (2 * I₀ * I₁))) (hK_int.const_mul (I₁ ^ 2))
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply] at hsub hadd
    rw [hsub, integral_const_mul, integral_const_mul, integral_const_mul] at hadd
    rw [hadd] at hquad_nn
    linarith [nonneg_of_mul_nonneg_right (show 0 ≤ I₀ * (I₀ * I₂ - I₁ ^ 2) by linarith) hI₀_pos]

private def combVolterraKernel (T c₁ c₂ : ℝ) (K₁ K₂ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := by
  classical exact if (t, s) ∈ volterraTriangle (Set.Icc 0 T) then
    c₁ * |K₁ t s| + c₂ * |K₂ t s| ^ 2 else 0

private lemma combVolterraKernel_of_mem {T c₁ c₂ : ℝ} {K₁ K₂ : ℝ → ℝ → ℝ} {t s : ℝ}
    (h : (t, s) ∈ volterraTriangle (Set.Icc 0 T)) :
    combVolterraKernel T c₁ c₂ K₁ K₂ t s = c₁ * |K₁ t s| + c₂ * |K₂ t s| ^ 2 := by
  classical exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim

private lemma combVolterraKernel_nonneg {T c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (K₁ K₂ : ℝ → ℝ → ℝ) (t s : ℝ) : 0 ≤ combVolterraKernel T c₁ c₂ K₁ K₂ t s := by
  classical dsimp only [combVolterraKernel]; split_ifs <;> positivity

private lemma isVolterraKernelLInfty_comb {T c₁ c₂ η α : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hη : 0 < η) (hα : α ∈ Set.Ioc 0 1) {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsVolterraKernel (Set.Ici 0) K₁) (hK₂ : IsVolterraKernel (Set.Ici 0) K₂)
    (hslice : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → MemLpSlicePair (K₁ t) (K₂ t) s t (η * (t - s) ^ α)) :
    IsVolterraKernelLInfty (Set.Icc 0 T) (combVolterraKernel T c₁ c₂ K₁ K₂) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 t,
        ∫ u in Set.Ioo s t, |combVolterraKernel T c₁ c₂ K₁ K₂ t u| ≤
          (c₁ + c₂ * η * T ^ α) * η * (t - s) ^ α) := by
  classical
  let κ := combVolterraKernel T c₁ c₂ K₁ K₂
  have hκ_meas : Measurable (Function.uncurry κ) := by
    rw [show Function.uncurry κ = (volterraTriangle (Set.Icc 0 T)).indicator
        (fun p : ℝ × ℝ ↦ c₁ * |K₁ p.1 p.2| + c₂ * |K₂ p.1 p.2| ^ 2) by
      ext ⟨t, s⟩; simp [κ, combVolterraKernel, Set.indicator]]
    exact ((measurable_const.mul hK₁.1.norm).add (measurable_const.mul
      (hK₂.1.norm.pow_const 2))).indicator (measurableSet_volterraTriangle measurableSet_Icc)
  have hκ_kern : IsVolterraKernel (Set.Icc 0 T) κ :=
    ⟨hκ_meas, (ae_restrict_mem ((measurableSet_Icc.prod measurableSet_Icc).diff
      (measurableSet_volterraTriangle measurableSet_Icc))).mono fun p hp ↦ by
        dsimp only [κ, combVolterraKernel]; exact ite_eq_right_iff.mpr fun h ↦ (hp.2 h).elim⟩
  have hslice_κ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      IntegrableOn (κ t) (Set.Ioo s t) volume ∧
        ∫ u in Set.Ioo s t, |κ t u| ≤ (c₁ + c₂ * η * T ^ α) * η * (t - s) ^ α := by
    rcases hslice s t hs.1 hs.2 ht.2 with ⟨⟨h1m, h1b⟩, ⟨h2m, h2b⟩⟩
    obtain ⟨h1_int, h1_eq⟩ := integral_abs_memLp_one h1m
    obtain ⟨h2_int, h2_eq⟩ := integral_sq_memLp_two h2m
    have hcongr_on : EqOn (fun u ↦ c₁ * |K₁ t u| + c₂ * |K₂ t u| ^ 2) (κ t) (Set.Ioo s t) :=
      fun u hu ↦ (combVolterraKernel_of_mem ⟨ht, ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩,
        hu.2.le⟩).symm
    refine ⟨IntegrableOn.congr_fun ((h1_int.const_mul c₁).add (h2_int.const_mul c₂))
      hcongr_on measurableSet_Ioo, ?_⟩
    have hκ_abs : ∫ u in Set.Ioo s t, |κ t u| =
        c₁ * (∫ u in Set.Ioo s t, |K₁ t u|) + c₂ * (∫ u in Set.Ioo s t, |K₂ t u| ^ 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [← hcongr_on hu, abs_of_nonneg (by positivity)],
        integral_add (h1_int.const_mul c₁) (h2_int.const_mul c₂),
        integral_const_mul, integral_const_mul]
    rw [hκ_abs, h1_eq, h2_eq]
    have hle : (t - s) ^ α ≤ T ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2]) hα.1.le
    have hpow2 : (η * (t - s) ^ α) ^ 2 ≤ η ^ 2 * T ^ α * (t - s) ^ α := by
      have := Real.rpow_nonneg (sub_nonneg.mpr hs.2) α
      calc (η * (t - s) ^ α) ^ 2 = η ^ 2 * (t - s) ^ α * (t - s) ^ α := by ring
        _ ≤ η ^ 2 * T ^ α * (t - s) ^ α := by gcongr
    have hbd_sum := add_le_add (mul_le_mul_of_nonneg_left h1b hc₁) (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ ENNReal.toReal_nonneg h2b 2).trans hpow2) hc₂)
    exact hbd_sum.trans_eq (by ring)
  have hnorm_lt : eVolterraLInftyNorm (Set.Icc 0 T) κ < ⊤ := by
    let B : ℝ := (c₁ + c₂ * η * T ^ α) * η * T ^ α
    have hle : eVolterraLInftyNorm (Set.Icc 0 T) κ ≤ ENNReal.ofReal B := by
      refine essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
      obtain ⟨hκ_int, hbd⟩ := hslice_κ t ht 0 ⟨le_rfl, ht.1⟩
      have hae_sub : (∫⁻ s in Set.Icc 0 T, ‖κ t s‖ₑ) = ∫⁻ s in Set.Ioo 0 t, ‖κ t s‖ₑ := by
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
          compl_mem_ae_iff.mpr (measure_singleton t)] with s hs0 hst
        by_cases hsI : s ∈ Set.Icc 0 T
        · by_cases hsIoo : s ∈ Set.Ioo 0 t
          · rw [Set.indicator_of_mem hsI, Set.indicator_of_mem hsIoo]
          · have htu : t < s := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hsIoo
              ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), hlt⟩) (Ne.symm hst)
            have hκ0 : κ t s = 0 := by
              dsimp only [κ, combVolterraKernel]
              exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt htu h.2.2).elim
            rw [Set.indicator_of_mem hsI, Set.indicator_of_notMem hsIoo, hκ0, eNorm_zero]
        · rw [Set.indicator_of_notMem hsI, Set.indicator_of_notMem
            (fun (h : s ∈ Set.Ioo 0 t) ↦ hsI ⟨h.1.le, h.2.le.trans ht.2⟩)]
      have heq_ofReal : (∫⁻ s in Set.Ioo 0 t, ‖κ t s‖ₑ) =
          ENNReal.ofReal (∫ s in Set.Ioo 0 t, |κ t s|) := by
        have hκ_abs : IntegrableOn (fun u ↦ |κ t u|) (Set.Ioo 0 t) volume := hκ_int.norm
        rw [ofReal_integral_eq_lintegral_ofReal hκ_abs (.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun s ↦ Real.eNorm_eq_ofReal_abs (κ t s)
      change (∫⁻ s in Set.Icc 0 T, ‖κ t s‖ₑ) ≤ ENNReal.ofReal B; rw [hae_sub, heq_ofReal]
      have := Real.rpow_nonneg (ht.1.trans ht.2) α
      refine ENNReal.ofReal_le_ofReal (hbd.trans (by
        rw [sub_zero]; exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht.1 ht.2 hα.1.le) (by positivity)))
    exact hle.trans_lt ENNReal.ofReal_lt_top
  exact ⟨⟨hκ_kern, hnorm_lt⟩, fun t ht s hs ↦ (hslice_κ t ht s hs).2⟩

/-! ### Continuity of `t ↦ ‖Z_t‖_{L^p(Ω)}^2` and `t ↦ ‖X_t - Y_t‖_{L^p(Ω)}^2` on `[0, T]` -/

private lemma continuousOn_of_dist_le_two_rpow {f : ℝ → ℝ} {T H₁ H₂ β₁ β₂ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hlip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      dist (f s) (f t) ≤ H₁ * dist s t ^ β₁ + H₂ * dist s t ^ β₂) :
    ContinuousOn f (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  have hpos₁ : 0 < 2 * (H₁ + 1) := by linarith
  have hpos₂ : 0 < 2 * (H₂ + 1) := by linarith
  refine ⟨min ((ε / (2 * (H₁ + 1))) ^ (1 / β₁)) ((ε / (2 * (H₂ + 1))) ^ (1 / β₂)),
    lt_min (Real.rpow_pos_of_pos (div_pos hε hpos₁) _)
      (Real.rpow_pos_of_pos (div_pos hε hpos₂) _), fun t ht hdist ↦ ?_⟩
  have h1 := hlip t ht t₀ ht₀
  have hp₁ : dist t t₀ ^ β₁ < ε / (2 * (H₁ + 1)) :=
    (Real.rpow_lt_rpow dist_nonneg (hdist.trans_le (min_le_left _ _)) hβ₁).trans_eq (by
      rw [← Real.rpow_mul (div_pos hε hpos₁).le, one_div_mul_cancel hβ₁.ne', Real.rpow_one])
  have hp₂ : dist t t₀ ^ β₂ < ε / (2 * (H₂ + 1)) :=
    (Real.rpow_lt_rpow dist_nonneg (hdist.trans_le (min_le_right _ _)) hβ₂).trans_eq (by
      rw [← Real.rpow_mul (div_pos hε hpos₂).le, one_div_mul_cancel hβ₂.ne', Real.rpow_one])
  have hm₁ : H₁ * dist t t₀ ^ β₁ < ε / 2 := (mul_le_mul_of_nonneg_left hp₁.le hH₁).trans_lt
    ((mul_lt_mul_of_pos_right (lt_add_one H₁) (div_pos hε hpos₁)).trans_eq (by field_simp))
  have hm₂ : H₂ * dist t t₀ ^ β₂ < ε / 2 := (mul_le_mul_of_nonneg_left hp₂.le hH₂).trans_lt
    ((mul_lt_mul_of_pos_right (lt_add_one H₂) (div_pos hε hpos₂)).trans_eq (by field_simp))
  linarith

private lemma toReal_eLpNorm_sub_le_holder {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p β T s t : ℝ} (hβ : 0 < β) {Z : ℝ≥0 → Ω → E}
    (hsem : eHolderLpSeminorm P Z p β T < ⊤) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (eLpNorm (Z t.toNNReal - Z s.toNNReal) (ENNReal.ofReal p) P).toReal ≤
      holderLpSeminorm P Z p β T * (t - s) ^ β := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hβ.ne']
  have hinc := ENNReal.toReal_mono (ENNReal.mul_ne_top hsem.ne ENNReal.ofReal_ne_top)
    (eLpNorm_sub_le_eHolderLpSeminorm_mul ((Real.toNNReal_lt_toNNReal_iff_of_nonneg hs).mpr hlt)
      (Real.toNNReal_le_toNNReal ht))
  rwa [ENNReal.toReal_mul, Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hst) β),
    ← holderLpSeminorm_def] at hinc

/-- Continuity on `[0, T]` of `t ↦ ‖Z_t‖_{L^p(Ω)}` when `eHolderLpNorm P Z p β T < ⊤`
(`1 ≤ p`, `0 < β`). -/
theorem continuousOn_eLpNorm_of_eHolderLpNorm_lt_top {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p β T : ℝ} (hp : 1 ≤ p) (hβ : 0 < β)
    {Z : ℝ≥0 → Ω → E} (hZ : eHolderLpNorm P Z p β T < ⊤) :
    ContinuousOn (fun t : ℝ ↦ (eLpNorm (Z t.toNNReal) (ENNReal.ofReal p) P).toReal)
      (Set.Icc 0 T) := by
  have hc0 : eC0LpNorm P Z p T < ⊤ := le_self_add.trans_lt hZ
  have hsem : eHolderLpSeminorm P Z p β T < ⊤ := le_add_self.trans_lt hZ
  have hmem (t : ℝ) (ht : t ∈ Set.Icc 0 T) : MemLp (Z t.toNNReal) (ENNReal.ofReal p) P :=
    memLp_iff.mpr ((eLpNorm_le_eC0LpNorm (Real.toNNReal_le_toNNReal ht.2)).trans_lt hc0)
  refine continuousOn_of_dist_le_two_rpow (H₁ := holderLpSeminorm P Z p β T) (H₂ := 0)
    ENNReal.toReal_nonneg le_rfl hβ zero_lt_one fun s hs t ht ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hlt
  · rw [dist_self, dist_self, Real.zero_rpow hβ.ne', Real.zero_rpow one_ne_zero]; norm_num
  rw [Real.dist_eq, abs_sub_comm ((eLpNorm (Z s.toNNReal) _ _).toReal), Real.dist_eq,
    abs_of_neg (sub_neg.mpr hlt), neg_sub, zero_mul, add_zero]
  exact (abs_toReal_eLpNorm_sub_le hp (hmem t ht) (hmem s hs)).trans
    (toReal_eLpNorm_sub_le_holder hβ hsem hs.1 hst ht.2)

/-- Continuity on `[0, T]` of `t ↦ ‖Z_t‖_{L^p(Ω)}^2` when `eHolderLpNorm P Z p β T < ⊤`
(`1 ≤ p`, `0 < β`). -/
theorem continuousOn_eLpNorm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p β T : ℝ} (hp : 1 ≤ p) (hβ : 0 < β)
    {Z : ℝ≥0 → Ω → E} (hZ : eHolderLpNorm P Z p β T < ⊤) :
    ContinuousOn (fun t : ℝ ↦ (eLpNorm (Z t.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2)
      (Set.Icc 0 T) :=
  (continuousOn_eLpNorm_of_eHolderLpNorm_lt_top hp hβ hZ).pow 2

/-- Continuity on `[0, T]` of `t ↦ ‖X_t - Y_t‖_{L^p(Ω)}^2` when both `X` and `Y` have finite
`eHolderLpNorm` (`1 ≤ p`, `0 < β₁`, `0 < β₂`). -/
theorem continuousOn_eLpNorm_sq_sub {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p β₁ β₂ T : ℝ} (hp : 1 ≤ p) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {X Y : ℝ≥0 → Ω → E}
    (hX : eHolderLpNorm P X p β₁ T < ⊤) (hY : eHolderLpNorm P Y p β₂ T < ⊤) :
    ContinuousOn (fun t : ℝ ↦
      (eLpNorm (X t.toNNReal - Y t.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2)
      (Set.Icc 0 T) := by
  have hcX : eC0LpNorm P X p T < ⊤ := le_self_add.trans_lt hX
  have hcY : eC0LpNorm P Y p T < ⊤ := le_self_add.trans_lt hY
  have hmem (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      MemLp (X t.toNNReal - Y t.toNNReal) (ENNReal.ofReal p) P :=
    (memLp_iff.mpr ((eLpNorm_le_eC0LpNorm (Real.toNNReal_le_toNNReal ht.2)).trans_lt hcX)).sub
      (memLp_iff.mpr ((eLpNorm_le_eC0LpNorm (Real.toNNReal_le_toNNReal ht.2)).trans_lt hcY))
  refine (continuousOn_of_dist_le_two_rpow (H₁ := holderLpSeminorm P X p β₁ T)
    (H₂ := holderLpSeminorm P Y p β₂ T) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hβ₁ hβ₂
    fun s hs t ht ↦ ?_).pow 2
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hlt
  · rw [dist_self, dist_self, Real.zero_rpow hβ₁.ne', Real.zero_rpow hβ₂.ne']; norm_num
  have ht_nn := Real.toNNReal_le_toNNReal ht.2; have hs_nn := Real.toNNReal_le_toNNReal hs.2
  have htri := eLpNorm_add_two_toReal_le hp
    ((memLp_iff.mpr ((eLpNorm_le_eC0LpNorm ht_nn).trans_lt hcX)).sub
      (memLp_iff.mpr ((eLpNorm_le_eC0LpNorm hs_nn).trans_lt hcX)))
    (by simpa only [eLpNorm_neg] using ((memLp_iff.mpr ((eLpNorm_le_eC0LpNorm ht_nn).trans_lt
      hcY)).sub (memLp_iff.mpr ((eLpNorm_le_eC0LpNorm hs_nn).trans_lt hcY))).neg)
  have heq : (X t.toNNReal - X s.toNNReal) + -(Y t.toNNReal - Y s.toNNReal) =
      (X t.toNNReal - Y t.toNNReal) - (X s.toNNReal - Y s.toNNReal) := by ext ω; simp; abel
  rw [heq, eLpNorm_neg] at htri
  rw [Real.dist_eq, abs_sub_comm ((eLpNorm (X s.toNNReal - Y s.toNNReal) _ _).toReal),
    Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
  exact (abs_toReal_eLpNorm_sub_le hp (hmem t ht) (hmem s hs)).trans
    (htri.trans (add_le_add (toReal_eLpNorm_sub_le_holder hβ₁ (le_add_self.trans_lt hX) hs.1 hst
      ht.2) (toReal_eLpNorm_sub_le_holder hβ₂ (le_add_self.trans_lt hY) hs.1 hst ht.2)))

/-! ### Private squared Bochner and Volterra–BDG integral bounds -/

private lemma bochnerVolterra_const_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ}
    {K : ℝ → ℝ → ℝ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {t T p B : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 1 ≤ p) (hKm : Measurable (K t))
    (hK1 : MemLp (K t) 1 (volume.restrict (Set.Ioo 0 t))) (hVp : IsStronglyProgressive ℱ V)
    (hV_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (V u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hV_bd : ∀ u ∈ Set.Ioo 0 t,
      (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal ≤ B) :
    (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K t u • V u.toNNReal ω) (Set.Ioo 0 t) volume) ∧
      MemLp (fun ω ↦ ∫ u in Set.Ioo 0 t, K t u • V u.toNNReal ω) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 t, K t u • V u.toNNReal ω)
        (ENNReal.ofReal p) P).toReal ^ 2 ≤
        B ^ 2 * (eLpNorm (K t) 1 (volume.restrict (Set.Ioo 0 t))).toReal ^ 2 := by
  obtain ⟨hInt, hMem, hbd⟩ := norm_lp_bochnerVolterra_le le_rfl ht htT hp hKm hK1 hVp hV_ess
  obtain ⟨hK_abs, hK_eq⟩ := integral_abs_memLp_one hK1
  have hm := integral_mono_ae (integrableOn_mul_of_bd hK_abs (fun _ _ ↦ abs_nonneg _)
    (((measurable_eLpNorm_of_isStronglyProgressive (P := P) hVp (ENNReal.ofReal p)).comp
      measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict)
    fun u hu ↦ ⟨ENNReal.toReal_nonneg, hV_bd u hu⟩) (hK_abs.mul_const B)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
      mul_le_mul_of_nonneg_left (hV_bd u hu) (abs_nonneg _))
  rw [integral_mul_const, hK_eq, mul_comm _ B] at hm
  exact ⟨hInt, hMem, (pow_le_pow_left₀ ENNReal.toReal_nonneg (hbd.trans hm) 2).trans_eq
    (mul_pow _ _ 2)⟩

private lemma bochnerVolterra_linear_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ}
    {K : ℝ → ℝ → ℝ} {KBar g : ℝ → ℝ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {t T p B_t B_T C₀ L M_g : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hp : 1 ≤ p)
    (hKm : Measurable (K t)) (hK1 : MemLp (K t) 1 (volume.restrict (Set.Ioo 0 t)))
    (hKBar_m : MemLp KBar 1 (volume.restrict (Set.Ioo 0 t)))
    (hKBar_nn : ∀ u ∈ Set.Ioo 0 t, 0 ≤ KBar u)
    (hmaj : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |K t u| ≤ KBar u)
    (hKB_t : (eLpNorm KBar 1 (volume.restrict (Set.Ioo 0 t))).toReal ≤ B_t)
    (hBT : B_t ≤ B_T) (hVp : IsStronglyProgressive ℱ V)
    (hV_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (V u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hgm : Measurable g)
    (hg_bd : ∀ u ∈ Set.Ioo 0 t, 0 ≤ g u ∧ g u ≤ M_g)
    (hV_bd : ∀ u ∈ Set.Ioo 0 t,
      (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal ≤ C₀ + L * g u) :
    IntegrableOn (fun u ↦ |KBar u| * g u ^ 2) (Set.Ioo 0 t) volume ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K t u • V u.toNNReal ω) (Set.Ioo 0 t) volume) ∧
      MemLp (fun ω ↦ ∫ u in Set.Ioo 0 t, K t u • V u.toNNReal ω) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 t, K t u • V u.toNNReal ω)
        (ENNReal.ofReal p) P).toReal ^ 2 ≤
        2 * C₀ ^ 2 * B_t ^ 2 + 2 * L ^ 2 * B_T * ∫ u in Set.Ioo 0 t, |KBar u| * g u ^ 2 := by
  obtain ⟨hInt, hMem, hbd⟩ := norm_lp_bochnerVolterra_le le_rfl ht htT hp hKm hK1 hVp hV_ess
  obtain ⟨hB1_abs, hB1_eq⟩ := integral_abs_memLp_one hKBar_m
  have hKB_int := memLp_one_iff_integrable.mp hKBar_m
  have hg_sq_int : IntegrableOn (fun u ↦ |KBar u| * g u ^ 2) (Set.Ioo 0 t) volume :=
    integrableOn_mul_of_bd hB1_abs (fun _ _ ↦ abs_nonneg _)
      (hgm.pow_const 2).aestronglyMeasurable.restrict fun u hu ↦
        ⟨sq_nonneg _, pow_le_pow_left₀ (hg_bd u hu).1 (hg_bd u hu).2 2⟩
  have hdom_int : IntegrableOn (fun u ↦ KBar u * (C₀ + L * g u)) (Set.Ioo 0 t) volume :=
    integrableOn_mul_of_bd hKB_int hKBar_nn
      (measurable_const.add (measurable_const.mul hgm)).aestronglyMeasurable.restrict
      fun u hu ↦ ⟨add_nonneg hC₀ (mul_nonneg hL (hg_bd u hu).1),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg_bd u hu).2 hL)⟩
  have hleft_int := integrableOn_mul_of_bd (memLp_one_iff_integrable.mp hK1).norm
    (fun _ _ ↦ abs_nonneg _)
    (((measurable_eLpNorm_of_isStronglyProgressive (P := P) hVp (ENNReal.ofReal p)).comp
      measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict)
    fun u hu ↦ ⟨ENNReal.toReal_nonneg, (hV_bd u hu).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg_bd u hu).2 hL))⟩
  have hmono := integral_mono_ae hleft_int hdom_int (hmaj.mp ((ae_restrict_mem
    measurableSet_Ioo).mono fun u hu hm ↦ mul_le_mul hm (hV_bd u hu) ENNReal.toReal_nonneg
      (hKBar_nn u hu)))
  have h2_int : IntegrableOn (fun u ↦ KBar u * (L * g u)) (Set.Ioo 0 t) volume :=
    integrableOn_mul_of_bd hKB_int hKBar_nn
      (measurable_const.mul hgm).aestronglyMeasurable.restrict
      fun u hu ↦ ⟨mul_nonneg hL (hg_bd u hu).1, mul_le_mul_of_nonneg_left (hg_bd u hu).2 hL⟩
  have hadd : ∫ u in Set.Ioo 0 t, KBar u * (C₀ + L * g u) =
      C₀ * (∫ u in Set.Ioo 0 t, KBar u) + L * ∫ u in Set.Ioo 0 t, KBar u * g u := by
    have hsum := integral_add (hKB_int.mul_const C₀) h2_int
    rw [integral_mul_const, show ∫ u in Set.Ioo 0 t, KBar u * (L * g u) =
        L * ∫ u in Set.Ioo 0 t, KBar u * g u by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring] at hsum
    rw [setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ mul_add _ _ _), hsum]; ring
  have hKB_le_t : ∫ u in Set.Ioo 0 t, KBar u ≤ B_t := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (abs_of_nonneg (hKBar_nn u hu)).symm,
      hB1_eq]; exact hKB_t
  have hD_le := (hbd.trans (hmono.trans_eq hadd)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hKB_le_t hC₀) le_rfl)
  have hsq : (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 t, K t u • V u.toNNReal ω)
      (ENNReal.ofReal p) P).toReal ^ 2 ≤
      2 * (C₀ * B_t) ^ 2 + 2 * (L * ∫ u in Set.Ioo 0 t, KBar u * g u) ^ 2 := by
    have := pow_le_pow_left₀ ENNReal.toReal_nonneg hD_le 2
    nlinarith [sq_nonneg (C₀ * B_t - L * ∫ u in Set.Ioo 0 t, KBar u * g u)]
  have hcs := sq_integral_mul_le_of_nonneg hKBar_nn hKB_int hgm.aestronglyMeasurable.restrict
    (fun u hu ↦ (hg_bd u hu).1) (fun u hu ↦ (hg_bd u hu).2)
  have hcs' : (∫ u in Set.Ioo 0 t, KBar u * g u) ^ 2 ≤
      B_T * ∫ u in Set.Ioo 0 t, |KBar u| * g u ^ 2 := by
    rw [show ∫ u in Set.Ioo 0 t, |KBar u| * g u ^ 2 = ∫ u in Set.Ioo 0 t, KBar u * g u ^ 2 from
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [abs_of_nonneg (hKBar_nn u hu)]]
    exact hcs.trans (mul_le_mul_of_nonneg_right (hKB_le_t.trans hBT)
      (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg (hKBar_nn u hu) (sq_nonneg _)))
  refine ⟨hg_sq_int, hInt, hMem, (hsq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left hcs' (sq_nonneg L)))
      zero_le_two))).trans_eq (by ring)⟩

private lemma volterraStoch_const_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {K : ℝ → ℝ → ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {t T p B : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 ≤ p) (hKm : Measurable (K t))
    (hK2 : MemLp (K t) 2 (volume.restrict (Set.Ioo 0 t))) (hZp : IsStronglyProgressive ℱ Z)
    (hZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hZ_bd : ∀ u ∈ Set.Ioo 0 t, (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ≤ B) :
    VolterraStochIntegrable ℱ P K Z 0 t ∧
      MemLp (volterraStochIntegralOn hW K Z 0 t) (ENNReal.ofReal p) P ∧
      (eLpNorm (volterraStochIntegralOn hW K Z 0 t) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        sveBdgConst p * B ^ 2 * (eLpNorm (K t) 2 (volume.restrict (Set.Ioo 0 t))).toReal ^ 2 := by
  have := hW.isProbabilityMeasure
  obtain ⟨hInt, hMem, hbd⟩ :=
    norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl ht htT hp hKm hK2 hZp hZ_ess
  obtain ⟨hK_sq, hK_eq⟩ := integral_sq_memLp_two hK2
  have hm := integral_mono_ae (integrableOn_mul_of_bd hK_sq (fun _ _ ↦ sq_nonneg _)
    ((((measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P) hZp
      (ENNReal.ofReal p)).comp measurable_real_toNNReal).ennreal_toReal.pow_const
        2).aestronglyMeasurable.restrict)
    fun u hu ↦ ⟨sq_nonneg _, pow_le_pow_left₀ ENNReal.toReal_nonneg (hZ_bd u hu) 2⟩)
    (hK_sq.mul_const (B ^ 2)) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hZ_bd u hu) 2)
        (sq_nonneg _))
  rw [integral_mul_const, hK_eq, mul_comm _ (B ^ 2)] at hm
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hbd 2
  rw [mul_pow, Real.sq_sqrt (sveBdgConst_pos p).le,
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)] at hsq
  exact ⟨hInt, hMem, (hsq.trans (mul_le_mul_of_nonneg_left hm (sveBdgConst_pos p).le)).trans_eq
    (by ring)⟩

private lemma volterraStoch_linear_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {K : ℝ → ℝ → ℝ} {KBar g : ℝ → ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ}
    {t T p B_t C₀ L M_g : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 ≤ p)
    (hKm : Measurable (K t)) (hK2 : MemLp (K t) 2 (volume.restrict (Set.Ioo 0 t)))
    (hKBar_m : MemLp KBar 2 (volume.restrict (Set.Ioo 0 t)))
    (hKBar_nn : ∀ u ∈ Set.Ioo 0 t, 0 ≤ KBar u)
    (hmaj : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |K t u| ≤ KBar u)
    (hKB_t : (eLpNorm KBar 2 (volume.restrict (Set.Ioo 0 t))).toReal ≤ B_t)
    (hZp : IsStronglyProgressive ℱ Z)
    (hZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hL : 0 ≤ L) (hgm : Measurable g) (hg_bd : ∀ u ∈ Set.Ioo 0 t, 0 ≤ g u ∧ g u ≤ M_g)
    (hZ_bd : ∀ u ∈ Set.Ioo 0 t,
      (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ≤ C₀ + L * g u) :
    IntegrableOn (fun u ↦ |KBar u| ^ 2 * g u ^ 2) (Set.Ioo 0 t) volume ∧
      VolterraStochIntegrable ℱ P K Z 0 t ∧
      MemLp (volterraStochIntegralOn hW K Z 0 t) (ENNReal.ofReal p) P ∧
      (eLpNorm (volterraStochIntegralOn hW K Z 0 t) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        2 * sveBdgConst p * C₀ ^ 2 * B_t ^ 2 +
          2 * sveBdgConst p * L ^ 2 * ∫ u in Set.Ioo 0 t, |KBar u| ^ 2 * g u ^ 2 := by
  have := hW.isProbabilityMeasure
  obtain ⟨hInt, hMem, hbd⟩ :=
    norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl ht htT hp hKm hK2 hZp hZ_ess
  obtain ⟨hB2_int, hB2_eq⟩ := integral_sq_memLp_two hKBar_m
  have hg_sq_int : IntegrableOn (fun u ↦ |KBar u| ^ 2 * g u ^ 2) (Set.Ioo 0 t) volume :=
    integrableOn_mul_of_bd hB2_int (fun _ _ ↦ sq_nonneg _)
      (hgm.pow_const 2).aestronglyMeasurable.restrict fun u hu ↦
        ⟨sq_nonneg _, pow_le_pow_left₀ (hg_bd u hu).1 (hg_bd u hu).2 2⟩
  have hK2_sq_int : IntegrableOn (fun u ↦ |K t u| ^ 2) (Set.Ioo 0 t) volume := by
    simp_rw [sq_abs]; exact hK2.integrable_sq
  have hleft_int := integrableOn_mul_of_bd hK2_sq_int (fun _ _ ↦ sq_nonneg _)
    ((((measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P) hZp
      (ENNReal.ofReal p)).comp measurable_real_toNNReal).ennreal_toReal.pow_const
        2).aestronglyMeasurable.restrict)
    fun u hu ↦ ⟨sq_nonneg _, pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((hZ_bd u hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg_bd u hu).2 hL))) 2⟩
  have hright_int : IntegrableOn (fun u ↦
      2 * C₀ ^ 2 * |KBar u| ^ 2 + 2 * L ^ 2 * (|KBar u| ^ 2 * g u ^ 2)) (Set.Ioo 0 t) volume :=
    (hB2_int.const_mul _).add (hg_sq_int.const_mul _)
  have hpt_ae : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t),
      |K t u| ^ 2 * (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        2 * C₀ ^ 2 * |KBar u| ^ 2 + 2 * L ^ 2 * (|KBar u| ^ 2 * g u ^ 2) := by
    filter_upwards [hmaj, ae_restrict_mem measurableSet_Ioo] with u hmaj_u hu
    have h1 : |K t u| ^ 2 ≤ |KBar u| ^ 2 := by
      rw [abs_of_nonneg (hKBar_nn u hu)]; exact pow_le_pow_left₀ (abs_nonneg _) hmaj_u 2
    have h2 : (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        2 * C₀ ^ 2 + 2 * L ^ 2 * g u ^ 2 := by
      have := pow_le_pow_left₀ ENNReal.toReal_nonneg (hZ_bd u hu) 2
      nlinarith [sq_nonneg (C₀ - L * g u)]
    exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hint_mono := integral_mono_ae hleft_int hright_int hpt_ae
  have hsum_int := integral_add (hB2_int.const_mul (2 * C₀ ^ 2)) (hg_sq_int.const_mul (2 * L ^ 2))
  rw [integral_const_mul, integral_const_mul] at hsum_int; rw [hsum_int, hB2_eq] at hint_mono
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hbd 2
  rw [mul_pow, Real.sq_sqrt (sveBdgConst_pos p).le,
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)] at hsq
  have hB_sq : (eLpNorm KBar 2 (volume.restrict (Set.Ioo 0 t))).toReal ^ 2 ≤ B_t ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hKB_t 2
  have hBdg_nn := (sveBdgConst_pos p).le
  refine ⟨hg_sq_int, hInt, hMem, (hsq.trans (mul_le_mul_of_nonneg_left hint_mono hBdg_nn)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB_sq (by positivity))
      le_rfl) hBdg_nn).trans_eq (by ring))⟩

private lemma sve_coeffs_prog_essSup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {p T : ℝ} (hp1 : 1 ≤ p)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hXp : IsStronglyProgressive ℱ X)
    (hc0 : eC0LpNorm P X p T < ⊤) :
    IsStronglyProgressive ℱ (fun u ω ↦ b (X u ω)) ∧
      IsStronglyProgressive ℱ (fun u ω ↦ σ (X u ω)) ∧
      essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (X u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ ∧
      essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (X u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
  have hX_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (X u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
      eLpNorm_le_eC0LpNorm hu.2)).trans_lt hc0
  exact ⟨fun S ↦ hLip.continuous_drift.comp_stronglyMeasurable (hXp S),
    fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hXp S),
    (hLip.essSup_drift_le_sveCoeffBoundDrift hp1 hX_ess).trans_lt ENNReal.ofReal_lt_top,
    (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hX_ess).trans_lt ENNReal.ofReal_lt_top⟩

private lemma essSup_sub_lt_top {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {p T : ℝ} (hp1 : 1 ≤ p) {f g : ℝ≥0 → Ω → E}
    (hf : essSup (fun u : ℝ≥0 ↦ eLpNorm (f u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hg : essSup (fun u : ℝ≥0 ↦ eLpNorm (g u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ f u ω - g u ω) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
  refine (essSup_le_of_ae_le _ ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  filter_upwards [ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (f u) (ENNReal.ofReal p) P),
    ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (g u) (ENNReal.ofReal p) P)] with u hu1 hu2
  exact (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp1)).trans (add_le_add hu1 hu2)

/-! ### Proposition 3.6: `ξ`-uniform `C^0([0, T]; L^p(Ω))` stability -/

private lemma sSup_abs_add_mul_rpow_le {A B γ T t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hγ : 0 ≤ γ) (ht : t ∈ Set.Icc 0 T) :
    sSup ((fun v ↦ |A + B * v ^ γ|) '' Set.Icc 0 t) ≤ A + B * T ^ γ := by
  refine csSup_le ⟨|A + B * 0 ^ γ|, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩; dsimp only
  rw [abs_of_nonneg (add_nonneg hA (mul_nonneg hB (Real.rpow_nonneg hv.1 γ)))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hv.1 (hv.2.trans ht.2) hγ) hB)

/-- **Proposition 3.6** (Section 3.2): under uniform non-convolution kernel
approximation bounds (`HasUnifNonConvKernelApprox`) with `α T ∈ (0, 1]` (`2 ≤ p`), Lipschitz
coefficients `b, σ`, and `X₀ ∈ L^p(Ω)`, every family `(XHat ξ)_{ξ ∈ Ξ}` of continuous SVE
solutions is uniformly bounded in `C^0([0, T]; L^p(Ω))` on every `[0, T]`. -/
theorem c0LpNorm_xi_unif_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {Ξ : Type*} {KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ}
    {η α : ℝ → ℝ} (hKHat : HasUnifNonConvKernelApprox KHat₁ KHat₂ η α)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ ξ : Ξ, IsContinuousSVE hW X₀ b σ (KHat₁ ξ) (KHat₂ ξ) (XHat ξ)) :
    ∀ T : ℝ, 0 < T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ξ : Ξ, eC0LpNorm P (XHat ξ) p T < ⊤ ∧ c0LpNorm P (XHat ξ) p T ≤ M := by
  classical
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  obtain ⟨KBar₁, KBar₂, hWith⟩ := hKHat
  obtain ⟨hmaj_pt, hBounds⟩ := hWith.ae_abs_le_and_hasNonConvKernelBounds
  intro T hT
  rcases hWith with ⟨_, _, hKBar₁, hKBar₂, hKBar_nn, hT_all⟩
  rcases hT_all T hT with ⟨hη, hαT, _, _, _, hKBar_slice, _⟩
  let c₁ := 6 * L ^ 2 * η T * T ^ α T; let c₂ := 6 * sveBdgConst p * L ^ 2
  have hc₁ : 0 ≤ c₁ := by have := Real.rpow_nonneg hT.le (α T); positivity
  have hc₂ : 0 ≤ c₂ := by have := (sveBdgConst_pos p).le; positivity
  let κ := combVolterraKernel T c₁ c₂ KBar₁ KBar₂
  obtain ⟨hκ_linf, hκ_slice⟩ :=
    isVolterraKernelLInfty_comb hc₁ hc₂ hη hαT hKBar₁ hKBar₂ hKBar_slice
  have hc_sl : 0 < (c₁ + c₂ * η T * T ^ α T) * η T := by
    have := sveBdgConst_pos p; have := hLip.pos; have := Real.rpow_pos_of_pos hT (α T)
    dsimp only [c₁, c₂]; positivity
  obtain ⟨C_κ, hC_κ, hgronw⟩ := volterra_gronwall_ineq hT hc_sl hαT hκ_linf
    (.of_forall fun q ↦ combVolterraKernel_nonneg hc₁ hc₂ KBar₁ KBar₂ q.1 q.2)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht s hs ↦ hκ_slice t ht s hs)
  let A₀ := 3 * (eLpNorm X₀ (ENNReal.ofReal p) P).toReal ^ 2
  let B₀ := 6 * (‖b 0‖ ^ 2 + sveBdgConst p * ‖σ 0‖ ^ 2) * η T ^ 2
  have hA₀ : 0 ≤ A₀ := by positivity
  have hB₀ : 0 ≤ B₀ := by have := (sveBdgConst_pos p).le; positivity
  let f : ℝ → ℝ := fun t ↦ A₀ + B₀ * t ^ (2 * α T)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := continuousOn_const.add
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith [hαT.1])))
  let M := Real.sqrt (C_κ * (A₀ + B₀ * T ^ (2 * α T)))
  refine ⟨M, Real.sqrt_nonneg _, fun ξ ↦ ?_⟩
  have hc0_fin := (hXHat ξ).eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip (hBounds ξ).1 hT
  have hhold_fin := ((hXHat ξ).holderLpNorm_lt_top hW hWc hp hX₀_lp hLip (hBounds ξ) hT).1
  refine ⟨hc0_fin, ?_⟩
  let g : ℝ → ℝ := fun t ↦ (eLpNorm (XHat ξ t.toNNReal) (ENNReal.ofReal p) P).toReal
  have hx_cont := continuousOn_eLpNorm_sq hp1 hαT.1 hhold_fin
  have hX_sp := (hXHat ξ).isStronglyPredictable.isStronglyProgressive
  have hgm : Measurable g := ((measurable_eLpNorm_of_isStronglyProgressive (P := P) hX_sp
    (ENNReal.ofReal p)).comp measurable_real_toNNReal).ennreal_toReal
  obtain ⟨hb_prog, hσ_prog, hb_ess, hσ_ess⟩ := sve_coeffs_prog_essSup hLip hp1 hX_sp hc0_fin
  have hineq : ∀ t ∈ Set.Icc 0 T, g t ^ 2 ≤ f t + ∫ u in Set.Ioo 0 t, κ t u * g u ^ 2 := by
    intro t ht; let s := t.toNNReal; have hs_coe : (s : ℝ) = t := Real.coe_toNNReal t ht.1
    rcases (hBounds ξ).1.2.2 T hT with ⟨_, _, hdiagξ⟩
    rcases hdiagξ 0 t le_rfl ht.1 ht.2 with ⟨⟨hK1_m, _⟩, ⟨hK2_m, _⟩⟩
    rcases hmaj_pt T hT ξ t ht with ⟨hmaj₁, hmaj₂⟩
    rcases hKBar_slice 0 t le_rfl ht.1 ht.2 with ⟨⟨hB1m, hB1b⟩, ⟨hB2m, hB2b⟩⟩
    rw [sub_zero] at hB1b hB2b
    have hmem_u {u : ℝ} (hu : u ∈ Set.Ioo 0 t) :
        MemLp (XHat ξ u.toNNReal) (ENNReal.ofReal p) P :=
      memLp_iff.mpr ((eLpNorm_le_eC0LpNorm (Real.toNNReal_le_toNNReal
        (hu.2.le.trans ht.2))).trans_lt hc0_fin)
    have hg_bd : ∀ u ∈ Set.Ioo 0 t, 0 ≤ g u ∧ g u ≤ c0LpNorm P (XHat ξ) p T := fun u hu ↦
      ⟨ENNReal.toReal_nonneg, toReal_eLpNorm_le_c0LpNorm hc0_fin
        (Real.toNNReal_le_toNNReal (hu.2.le.trans ht.2))⟩
    obtain ⟨hg_sq1, _, hb_mem, hI_drift⟩ := bochnerVolterra_linear_sq_le ht.1 ht.2 hp1
      (hBounds ξ).1.1.1.of_uncurry_left hK1_m hB1m
      (fun u hu ↦ (hKBar_nn t u ht.1 hu.1.le).1) hmaj₁ hB1b
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hαT.1.le) hη.le) hb_prog hb_ess
      (norm_nonneg _) hLip.pos.le hgm hg_bd fun u hu ↦
      (hLip.memLp_and_norm_drift_comp_le hp1 (hmem_u hu)).2
    obtain ⟨hg_sq2, _, hσ_mem, hI_stoch⟩ := volterraStoch_linear_sq_le hW hWc ht.1 ht.2 hp
      (hBounds ξ).1.2.1.1.of_uncurry_left hK2_m hB2m
      (fun u hu ↦ (hKBar_nn t u ht.1 hu.1.le).2) hmaj₂ hB2b hσ_prog hσ_ess
      hLip.pos.le hgm hg_bd fun u hu ↦
      (hLip.memLp_and_norm_diffusion_comp_le hp1 (hmem_u hu)).2
    have hloc := localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc (by rwa [hs_coe])
    let D_tr : Ω → EuclideanSpace ℝ (Fin m) :=
      fun ω ↦ ∫ u in Set.Ioo 0 t, KHat₁ ξ t u • b (XHat ξ u.toNNReal ω)
    let S_tr : Ω → EuclideanSpace ℝ (Fin m) :=
      volterraStochIntegralOn hW (KHat₂ ξ) (fun u ω' ↦ σ (XHat ξ u ω')) 0 t
    have hX_eq : XHat ξ s =ᵐ[P] X₀ + D_tr + S_tr := by
      filter_upwards [(isContinuousSVE_iff.mp (hXHat ξ)).2.2.2.2.2.2.2 s, hloc] with ω hx hls
      change XHat ξ s ω = (X₀ ω + D_tr ω) + S_tr ω
      rw [hx, hls, sveDriftIntegral_apply, volterraStochIntegral_apply, hs_coe]
    have htri : g t ≤ (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
        (eLpNorm D_tr (ENNReal.ofReal p) P).toReal +
        (eLpNorm S_tr (ENNReal.ofReal p) P).toReal := by
      dsimp only [g]; rw [show t.toNNReal = s from rfl, eLpNorm_congr_ae hX_eq]
      exact eLpNorm_add_three_toReal_le hp1 hX₀_lp hb_mem hσ_mem
    have hgsq_le := (pow_le_pow_left₀ ENNReal.toReal_nonneg htri 2).trans (sq_add_three_le _ _ _)
    have hpow_t : (η T * t ^ α T) ^ 2 = η T ^ 2 * t ^ (2 * α T) := by
      rw [mul_pow, ← Real.rpow_two (t ^ α T), ← Real.rpow_mul ht.1, mul_comm (α T) 2]
    rw [hpow_t] at hI_drift hI_stoch
    have hκ_int_eq : c₁ * (∫ u in Set.Ioo 0 t, |KBar₁ t u| * g u ^ 2) +
          c₂ * (∫ u in Set.Ioo 0 t, |KBar₂ t u| ^ 2 * g u ^ 2) =
        ∫ u in Set.Ioo 0 t, κ t u * g u ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hg_sq1.const_mul c₁) (hg_sq2.const_mul c₂)]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp only [κ]
      rw [combVolterraKernel_of_mem ⟨ht, ⟨hu.1.le, hu.2.le.trans ht.2⟩, hu.2.le⟩]; ring
    have hsum := hgsq_le.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hI_drift) hI_stoch) (by norm_num))
    rw [← hκ_int_eq]; exact hsum.trans_eq (by dsimp only [f, A₀, B₀, c₁, c₂]; ring)
  have hgronw_ξ := hgronw f (fun t ↦ g t ^ 2) hf_cont hx_cont
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hineq t ht)
  refine (eC0LpNorm_le_and_c0LpNorm_le (Real.sqrt_nonneg _) fun t ht ↦ ?_).2
  have htT : (t : ℝ) ∈ Set.Icc 0 T :=
    ⟨t.coe_nonneg, (NNReal.coe_le_coe.mpr ht).trans_eq (Real.coe_toNNReal T hT.le)⟩
  have hsq_le := (hgronw_ξ (t : ℝ) htT).trans (mul_le_mul_of_nonneg_left
    (sSup_abs_add_mul_rpow_le (γ := 2 * α T) hA₀ hB₀ (by linarith [hαT.1]) htT) hC_κ.le)
  have hg_le : g (t : ℝ) ≤ M :=
    (Real.sqrt_sq ENNReal.toReal_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
  dsimp only [g] at hg_le; rw [Real.toNNReal_coe] at hg_le
  exact ⟨memLp_iff.mpr ((eLpNorm_le_eC0LpNorm ht).trans_lt hc0_fin), hg_le⟩

/-! ### Remark 3.7: Uniform linear-growth coefficient bounds `b̂_T` and `σ̂_T` -/

/-- Uniform linear-growth `L^p(Ω)` upper bound `b̂_T` (`\label{eq:bhat_sigmahat}`) for
`(b ∘ XHat ξ)_{ξ ∈ Ξ}` on `[0, T]`. -/
def sveApproxCoeffBoundDrift {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ} {Ξ : Type*}
    (P : Measure Ω) (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ)
    (XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) : ℝ :=
  ‖b 0‖ + L * (⨆ ξ : Ξ, c0LpNorm P (XHat ξ) p T)

/-- Definitional formula for `sveApproxCoeffBoundDrift`. -/
@[simp, grind =]
theorem sveApproxCoeffBoundDrift_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ} {Ξ : Type*}
    (P : Measure Ω) (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ)
    (XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) :
    sveApproxCoeffBoundDrift P b L XHat p T = ‖b 0‖ + L * (⨆ ξ : Ξ, c0LpNorm P (XHat ξ) p T) := by
  rfl

/-- Nonnegativity of `sveApproxCoeffBoundDrift` when `0 ≤ L`. -/
theorem sveApproxCoeffBoundDrift_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ} {Ξ : Type*}
    {P : Measure Ω} {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L : ℝ}
    (hL : 0 ≤ L) (XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) :
    0 ≤ sveApproxCoeffBoundDrift P b L XHat p T :=
  add_nonneg (norm_nonneg _)
    (mul_nonneg hL (Real.iSup_nonneg fun ξ ↦ c0LpNorm_nonneg P (XHat ξ) p T))

/-- Uniform linear-growth `L^p(Ω)` upper bound `σ̂_T` (`\label{eq:bhat_sigmahat}`) for
`(σ ∘ XHat ξ)_{ξ ∈ Ξ}` on `[0, T]`. -/
def sveApproxCoeffBoundDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {m d : ℕ} {Ξ : Type*}
    (P : Measure Ω) (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ) (L : ℝ)
    (XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) : ℝ :=
  ‖σ 0‖ + L * (⨆ ξ : Ξ, c0LpNorm P (XHat ξ) p T)

/-- Definitional formula for `sveApproxCoeffBoundDiffusion`. -/
@[simp, grind =]
theorem sveApproxCoeffBoundDiffusion_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {m d : ℕ}
    {Ξ : Type*} (P : Measure Ω) (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (L : ℝ) (XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) :
    sveApproxCoeffBoundDiffusion P σ L XHat p T =
      ‖σ 0‖ + L * (⨆ ξ : Ξ, c0LpNorm P (XHat ξ) p T) := by rfl

/-- Nonnegativity of `sveApproxCoeffBoundDiffusion` when `0 ≤ L`. -/
theorem sveApproxCoeffBoundDiffusion_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {m d : ℕ}
    {Ξ : Type*} {P : Measure Ω} {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {L : ℝ} (hL : 0 ≤ L) (XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) :
    0 ≤ sveApproxCoeffBoundDiffusion P σ L XHat p T :=
  add_nonneg (norm_nonneg _)
    (mul_nonneg hL (Real.iSup_nonneg fun ξ ↦ c0LpNorm_nonneg P (XHat ξ) p T))

/-- **Remark 3.7** (Section 3.2):
uniform `C^0([0, T]; L^p(Ω))` linear-growth bounds `b̂_T` and `σ̂_T` for `b ∘ XHat ξ` and
`σ ∘ XHat ξ` whenever `(XHat ξ)_{ξ ∈ Ξ}` is uniformly `C^0([0, T]; L^p(Ω))`-bounded. -/
theorem HasLipschitzSVECoeffs.c0LpNorm_approx_drift_and_diffusion_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {Ξ : Type*}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {p T : ℝ} (hp : 1 ≤ p)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hfin : ∀ ξ : Ξ, eC0LpNorm P (XHat ξ) p T < ⊤)
    (hbdd : BddAbove (Set.range fun ξ : Ξ ↦ c0LpNorm P (XHat ξ) p T)) :
    (∀ ξ : Ξ, eC0LpNorm P (fun t ω ↦ b (XHat ξ t ω)) p T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ b (XHat ξ t ω)) p T ≤ sveApproxCoeffBoundDrift P b L XHat p T) ∧
    (∀ ξ : Ξ, eC0LpNorm P (fun t ω ↦ σ (XHat ξ t ω)) p T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ σ (XHat ξ t ω)) p T ≤
        sveApproxCoeffBoundDiffusion P σ L XHat p T) :=
  ⟨fun ξ ↦ ⟨(hLip.c0LpNorm_drift_and_diffusion_le hp (hfin ξ)).1.1,
    (hLip.c0LpNorm_drift_and_diffusion_le hp (hfin ξ)).1.2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup hbdd ξ) hLip.pos.le))⟩,
   fun ξ ↦ ⟨(hLip.c0LpNorm_drift_and_diffusion_le hp (hfin ξ)).2.1,
    (hLip.c0LpNorm_drift_and_diffusion_le hp (hfin ξ)).2.2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup hbdd ξ) hLip.pos.le))⟩⟩

/-- **Remark 3.7** (Section 3.2):
uniform `essSup` `L^p(Ω)` bounds on `[0, T]` for `b ∘ XHat ξ` and `σ ∘ XHat ξ` in terms of
`sveApproxCoeffBoundDrift` (`b̂_T`) and `sveApproxCoeffBoundDiffusion` (`σ̂_T`). -/
theorem HasLipschitzSVECoeffs.essSup_approx_drift_and_diffusion_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {Ξ : Type*}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {p T : ℝ} (hp : 1 ≤ p)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hfin : ∀ ξ : Ξ, eC0LpNorm P (XHat ξ) p T < ⊤)
    (hbdd : BddAbove (Set.range fun ξ : Ξ ↦ c0LpNorm P (XHat ξ) p T)) :
    (∀ ξ : Ξ, essSup (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (XHat ξ t ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤
          ENNReal.ofReal (sveApproxCoeffBoundDrift P b L XHat p T)) ∧
    (∀ ξ : Ξ, essSup (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (XHat ξ t ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤
          ENNReal.ofReal (sveApproxCoeffBoundDiffusion P σ L XHat p T)) := by
  obtain ⟨hb_c0, hσ_c0⟩ := hLip.c0LpNorm_approx_drift_and_diffusion_le hp hfin hbdd
  refine ⟨fun ξ ↦ essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_),
    fun ξ ↦ essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)⟩
  · exact (ENNReal.ofReal_toReal ((eLpNorm_le_eC0LpNorm ht.2).trans_lt
      (hb_c0 ξ).1).ne).symm.trans_le (ENNReal.ofReal_le_ofReal
      ((toReal_eLpNorm_le_c0LpNorm (hb_c0 ξ).1 ht.2).trans (hb_c0 ξ).2))
  · exact (ENNReal.ofReal_toReal ((eLpNorm_le_eC0LpNorm ht.2).trans_lt
      (hσ_c0 ξ).1).ne).symm.trans_le (ENNReal.ofReal_le_ofReal
      ((toReal_eLpNorm_le_c0LpNorm (hσ_c0 ξ).1 ht.2).trans (hσ_c0 ξ).2))

/-! ### Theorem 3.8: Pointwise-in-time `L^p(Ω)` error bound for non-convolution kernels -/

private lemma hasNonConvKernelBounds_volterraSliceBounds {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hK : HasNonConvKernelBounds K₁ K₂ η α) {T : ℝ} (hT : 0 < T) :
    (∀ᵐ x ∂volume.restrict (volterraTriangle (Set.Icc 0 T)),
      VolterraSliceBounds 1 (η T) (α T) K₁ x) ∧
    (∀ᵐ x ∂volume.restrict (volterraTriangle (Set.Icc 0 T)),
      VolterraSliceBounds 2 (η T) (α T) K₂ x) :=
  ⟨(ae_restrict_mem (measurableSet_volterraTriangle measurableSet_Icc)).mono fun x hx ↦
    ⟨((hK.1.2.2 T hT).2.2 x.2 x.1 hx.2.1.1 hx.2.2 hx.1.2).1,
      (hK.2 T hT x.2 x.1 hx.2.1.1 hx.2.2 hx.1.2).1⟩,
    (ae_restrict_mem (measurableSet_volterraTriangle measurableSet_Icc)).mono fun x hx ↦
    ⟨((hK.1.2.2 T hT).2.2 x.2 x.1 hx.2.1.1 hx.2.2 hx.1.2).2,
      (hK.2 T hT x.2 x.1 hx.2.1.1 hx.2.2 hx.1.2).2⟩⟩

private lemma continuousOn_holder_rep_diff_ae {T α C₁ C₂ : ℝ} (hT : 0 < T) (hα : α ∈ Set.Ioc 0 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {K₁ K₂ KHat₁ KHat₂ : ℝ → ℝ → ℝ}
    (U₁ UHat₁ :
      TauCeti.HolderSpace ⟨α, hα.1.le⟩ (Set.Icc 0 T) (Lp ℝ 1 (volume.restrict (Set.Ioo 0 T))))
    (U₂ UHat₂ :
      TauCeti.HolderSpace ⟨α, hα.1.le⟩ (Set.Icc 0 T) (Lp ℝ 2 (volume.restrict (Set.Ioo 0 T))))
    (hU₁ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∃ ht : t ∈ Set.Icc 0 T,
      K₁ t =ᵐ[volume.restrict (Set.Ioo 0 T)] U₁.toBoundedContinuousFunction ⟨t, ht⟩)
    (hUHat₁ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∃ ht : t ∈ Set.Icc 0 T,
      KHat₁ t =ᵐ[volume.restrict (Set.Ioo 0 T)] UHat₁.toBoundedContinuousFunction ⟨t, ht⟩)
    (hU₂ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∃ ht : t ∈ Set.Icc 0 T,
      K₂ t =ᵐ[volume.restrict (Set.Ioo 0 T)] U₂.toBoundedContinuousFunction ⟨t, ht⟩)
    (hUHat₂ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∃ ht : t ∈ Set.Icc 0 T,
      KHat₂ t =ᵐ[volume.restrict (Set.Ioo 0 T)] UHat₂.toBoundedContinuousFunction ⟨t, ht⟩) :
    ∃ f_cont : ℝ → ℝ, (∀ v, 0 ≤ f_cont v) ∧ f_cont 0 = 0 ∧ ContinuousOn f_cont (Set.Icc 0 T) ∧
      f_cont =ᵐ[volume.restrict (Set.Icc 0 T)] fun v ↦
        C₁ * (eLpNorm (fun u ↦ K₁ v u - KHat₁ v u) 1 (volume.restrict (Set.Ioo 0 v))).toReal ^ 2 +
        C₂ * (eLpNorm (fun u ↦ K₂ v u - KHat₂ v u) 2
          (volume.restrict (Set.Ioo 0 v))).toReal ^ 2 := by
  let V₁ : ℝ → Lp ℝ 1 (volume.restrict (Set.Ioo 0 T)) := fun v ↦
    U₁.toBoundedContinuousFunction (Set.projIcc 0 T hT.le v) -
    UHat₁.toBoundedContinuousFunction (Set.projIcc 0 T hT.le v)
  let V₂ : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo 0 T)) := fun v ↦
    U₂.toBoundedContinuousFunction (Set.projIcc 0 T hT.le v) -
    UHat₂.toBoundedContinuousFunction (Set.projIcc 0 T hT.le v)
  have hV₁_cont : ContinuousOn V₁ (Set.Icc 0 T) :=
    ((U₁.toBoundedContinuousFunction.continuous.comp continuous_projIcc).sub
      (UHat₁.toBoundedContinuousFunction.continuous.comp continuous_projIcc)).continuousOn
  have hV₂_cont : ContinuousOn V₂ (Set.Icc 0 T) :=
    ((U₂.toBoundedContinuousFunction.continuous.comp continuous_projIcc).sub
      (UHat₂.toBoundedContinuousFunction.continuous.comp continuous_projIcc)).continuousOn
  let g₁ : ℝ → ℝ := fun v ↦ (eLpNorm (V₁ v) 1 (volume.restrict (Set.Ioo 0 v))).toReal
  let g₂ : ℝ → ℝ := fun v ↦ (eLpNorm (V₂ v) 2 (volume.restrict (Set.Ioo 0 v))).toReal
  have hdiag₁ : ContinuousOn g₁ (Set.Icc 0 T) := by
    have h := (continuousOn_eLpNorm_diag_volterraTriangle hT ENNReal.one_ne_top hV₁_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦ ⟨hv, ⟨le_rfl, hT.le⟩, hv.1⟩
    dsimp only [Function.comp_def] at h; exact h
  have hdiag₂ : ContinuousOn g₂ (Set.Icc 0 T) := by
    have h := (continuousOn_eLpNorm_diag_volterraTriangle hT ENNReal.ofNat_ne_top hV₂_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦ ⟨hv, ⟨le_rfl, hT.le⟩, hv.1⟩
    dsimp only [Function.comp_def] at h; exact h
  let f_cont : ℝ → ℝ := fun v ↦ C₁ * g₁ v ^ 2 + C₂ * g₂ v ^ 2
  refine ⟨f_cont, fun _ ↦ by positivity, ?_,
    (continuousOn_const.mul (hdiag₁.pow 2)).add (continuousOn_const.mul (hdiag₂.pow 2)), ?_⟩
  · dsimp only [f_cont, g₁, g₂]
    rw [Set.Ioo_self, Measure.restrict_empty, eLpNorm_measure_zero, eLpNorm_measure_zero]
    norm_num
  filter_upwards [hU₁, hUHat₁, hU₂, hUHat₂] with v ⟨hv1, h1⟩ ⟨_, h1hat⟩ ⟨_, h2⟩ ⟨_, h2hat⟩
  have hsub : Set.Ioo 0 v ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right hv1.2
  have hproj : Set.projIcc 0 T hT.le v = ⟨v, hv1⟩ := Set.projIcc_of_mem hT.le hv1
  have hae₁ : (V₁ v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 v)] fun u ↦ K₁ v u - KHat₁ v u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub
        (U₁.toBoundedContinuousFunction ⟨v, hv1⟩) (UHat₁.toBoundedContinuousFunction ⟨v, hv1⟩)),
      ae_restrict_of_ae_restrict_of_subset hsub h1,
      ae_restrict_of_ae_restrict_of_subset hsub h1hat] with u hsub_u hu₁ hu₁'
    dsimp only [V₁]; rw [hproj, hsub_u, Pi.sub_apply, ← hu₁, ← hu₁']
  have hae₂ : (V₂ v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 v)] fun u ↦ K₂ v u - KHat₂ v u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub
        (U₂.toBoundedContinuousFunction ⟨v, hv1⟩) (UHat₂.toBoundedContinuousFunction ⟨v, hv1⟩)),
      ae_restrict_of_ae_restrict_of_subset hsub h2,
      ae_restrict_of_ae_restrict_of_subset hsub h2hat] with u hsub_u hu₂ hu₂'
    dsimp only [V₂]; rw [hproj, hsub_u, Pi.sub_apply, ← hu₂, ← hu₂']
  dsimp only [f_cont, g₁, g₂]; rw [eLpNorm_congr_ae hae₁, eLpNorm_congr_ae hae₂]

private lemma csSup_abs_continuousOn_ae_eq_le {T R : ℝ} {f_cont f_diff : ℝ → ℝ}
    (hf_nn : ∀ v, 0 ≤ f_cont v) (hf0 : f_cont 0 = 0) (hf_cont : ContinuousOn f_cont (Set.Icc 0 T))
    (hf_ae : f_cont =ᵐ[volume.restrict (Set.Icc 0 T)] f_diff)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hR_nn : 0 ≤ R)
    (hf_diff_le : ∀ w ∈ Set.Icc 0 t, f_diff w ≤ R) :
    sSup ((fun v ↦ |f_cont v|) '' Set.Icc 0 t) ≤ R := by
  refine csSup_le ⟨|f_cont 0|, 0, ⟨le_rfl, ht.1⟩, rfl⟩ fun _ ⟨v, hv, hq⟩ ↦ ?_
  dsimp only at hq; rw [← hq, abs_of_nonneg (hf_nn v)]
  rcases ht.1.eq_or_lt with ht0 | ht_pos
  · rw [le_antisymm (hv.2.trans ht0.symm.le) hv.1, hf0]; exact hR_nn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hcf⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont v ⟨hv.1, hv.2.trans ht.2⟩) ε hε
  let U : Set ℝ := Set.Ioo (max 0 (v - δ / 2)) (min t (v + δ / 2))
  have hab : max 0 (v - δ / 2) < min t (v + δ / 2) :=
    lt_min (max_lt ht_pos (by linarith [hv.2])) (max_lt (by linarith [hv.1]) (by linarith))
  have hUs : U ⊆ Set.Icc 0 T := fun w hw ↦
    ⟨(le_max_left _ _).trans hw.1.le, hw.2.le.trans ((min_le_left _ _).trans ht.2)⟩
  have : NeZero (volume.restrict U) := ⟨fun h0 ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (by simpa [U, Real.volume_Ioo] using congr_arg (· Set.univ) h0)⟩
  obtain ⟨w, hwU, hweq⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hUs hf_ae)).exists
  have hw_t : w ∈ Set.Icc 0 t :=
    ⟨(le_max_left _ _).trans hwU.1.le, hwU.2.le.trans (min_le_left _ _)⟩
  have hdist : dist w v < δ := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right 0 (v - δ / 2), hwU.1],
      by linarith [min_le_right t (v + δ / 2), hwU.2]⟩
  have hfc := hcf ⟨hw_t.1, hw_t.2.trans ht.2⟩ hdist; rw [Real.dist_eq, abs_lt] at hfc
  have hfw : f_cont w ≤ R := hweq ▸ hf_diff_le w hw_t; linarith

private lemma eLpNorm_abs_kernel_le {f : ℝ → ℝ} {q : ℝ≥0∞} {t T η α : ℝ}
    (hm : MemLp f q (volume.restrict (Set.Ioo 0 t))) (ht : 0 ≤ t) (htT : t ≤ T) (hα : 0 ≤ α)
    (hη : 0 ≤ η) (hb : (eLpNorm f q (volume.restrict (Set.Ioo 0 t))).toReal ≤ η * t ^ α) :
    (eLpNorm (fun u ↦ |f u|) q (volume.restrict (Set.Ioo 0 t))).toReal ≤ η * T ^ α := by
  rw [show eLpNorm (fun u ↦ |f u|) q (volume.restrict (Set.Ioo 0 t)) =
      eLpNorm f q (volume.restrict (Set.Ioo 0 t)) by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm f hm.aestronglyMeasurable]
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htT hα) hη)

private lemma sve_sub_gronwall_pt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ KHat₁ KHat₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hK : HasNonConvKernelBounds K₁ K₂ η α) (hKHat : HasNonConvKernelBounds KHat₁ KHat₂ η α)
    {X XHat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X) (hXHat : IsContinuousSVE hW X₀ b σ KHat₁ KHat₂ XHat)
    {T bHat σHat : ℝ} (hT : 0 < T) (hc0_X : eC0LpNorm P X p T < ⊤)
    (hc0_ξ : eC0LpNorm P XHat p T < ⊤)
    (hb_unif : eC0LpNorm P (fun t ω ↦ b (XHat t ω)) p T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ b (XHat t ω)) p T ≤ bHat)
    (hσ_unif : eC0LpNorm P (fun t ω ↦ σ (XHat t ω)) p T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ σ (XHat t ω)) p T ≤ σHat)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let g : ℝ → ℝ :=
      fun u ↦ (eLpNorm (X u.toNNReal - XHat u.toNNReal) (ENNReal.ofReal p) P).toReal
    let κ := combVolterraKernel T (8 * L ^ 2 * η T * T ^ α T) (8 * sveBdgConst p * L ^ 2) K₁ K₂
    g t ^ 2 ≤ 4 * bHat ^ 2 * (eLpNorm (fun u ↦ K₁ t u - KHat₁ t u) 1
        (volume.restrict (Set.Ioo 0 t))).toReal ^ 2 +
      4 * sveBdgConst p * σHat ^ 2 * (eLpNorm (fun u ↦ K₂ t u - KHat₂ t u) 2
        (volume.restrict (Set.Ioo 0 t))).toReal ^ 2 +
      ∫ u in Set.Ioo 0 t, κ t u * g u ^ 2 := by
  intro g κ
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  rcases hK.1.2.2 T hT with ⟨hη, hαT, hK_slice⟩
  rcases hKHat.1.2.2 T hT with ⟨_, _, hξ_slice⟩
  rcases hK_slice 0 t le_rfl ht.1 ht.2 with ⟨⟨hK1_m, hK1_b⟩, ⟨hK2_m, hK2_b⟩⟩
  rcases hξ_slice 0 t le_rfl ht.1 ht.2 with ⟨⟨hK1ξ_m, _⟩, ⟨hK2ξ_m, _⟩⟩
  rw [sub_zero] at hK1_b hK2_b
  have hX_sp := hX.isStronglyPredictable.isStronglyProgressive
  have hXHat_sp := hXHat.isStronglyPredictable.isStronglyProgressive
  obtain ⟨hbX_prog, hσX_prog, hbX_ess, hσX_ess⟩ := sve_coeffs_prog_essSup hLip hp1 hX_sp hc0_X
  obtain ⟨hbXHat_prog, hσXHat_prog, hbXHat_ess, hσXHat_ess⟩ :=
    sve_coeffs_prog_essSup hLip hp1 hXHat_sp hc0_ξ
  have hgm : Measurable g := ((measurable_eLpNorm_of_isStronglyProgressive (P := P)
    (hX_sp.sub hXHat_sp) (ENNReal.ofReal p)).comp measurable_real_toNNReal).ennreal_toReal
  let Bg := c0LpNorm P X p T + c0LpNorm P XHat p T
  have hmem_u {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hc0 : eC0LpNorm P Z p T < ⊤) {u : ℝ}
      (hu : u ∈ Set.Ioo 0 t) : MemLp (Z u.toNNReal) (ENNReal.ofReal p) P :=
    memLp_iff.mpr
      ((eLpNorm_le_eC0LpNorm (Real.toNNReal_le_toNNReal (hu.2.le.trans ht.2))).trans_lt hc0)
  have hg_bd : ∀ u ∈ Set.Ioo 0 t, 0 ≤ g u ∧ g u ≤ Bg := fun u hu ↦ by
    have huT := Real.toNNReal_le_toNNReal (hu.2.le.trans ht.2)
    have hmX := hmem_u hc0_X hu; have hmXH := hmem_u hc0_ξ hu
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hmX.eLpNorm_ne_top, hmXH.eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp1))
    rw [ENNReal.toReal_add hmX.eLpNorm_ne_top hmXH.eLpNorm_ne_top] at hr
    exact ⟨ENNReal.toReal_nonneg, hr.trans (add_le_add
      (toReal_eLpNorm_le_c0LpNorm hc0_X huT) (toReal_eLpNorm_le_c0LpNorm hc0_ξ huT))⟩
  have hb_u_le (u : ℝ) (hu : u ∈ Set.Ioo 0 t) :
      (eLpNorm (fun ω ↦ b (XHat u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ bHat :=
    (toReal_eLpNorm_le_c0LpNorm hb_unif.1 (Real.toNNReal_le_toNNReal
      (hu.2.le.trans ht.2))).trans hb_unif.2
  have hσ_u_le (u : ℝ) (hu : u ∈ Set.Ioo 0 t) :
      (eLpNorm (fun ω ↦ σ (XHat u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ σHat :=
    (toReal_eLpNorm_le_c0LpNorm hσ_unif.1 (Real.toNNReal_le_toNNReal
      (hu.2.le.trans ht.2))).trans hσ_unif.2
  have hbX_int := (norm_lp_bochnerVolterra_le le_rfl ht.1 ht.2 hp1 hK.1.1.1.of_uncurry_left hK1_m
    hbX_prog hbX_ess).1
  have hbXHat_int := (norm_lp_bochnerVolterra_le le_rfl ht.1 ht.2 hp1
    (hKHat.1.1.1.of_uncurry_left) hK1ξ_m hbXHat_prog hbXHat_ess).1
  have hσX_int := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl ht.1 ht.2 hp
    hK.1.2.1.1.of_uncurry_left hK2_m hσX_prog hσX_ess).1
  have hσXHat_int := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl ht.1 ht.2 hp
    hKHat.1.2.1.1.of_uncurry_left hK2ξ_m hσXHat_prog hσXHat_ess).1
  have hσ_cross_int := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl ht.1 ht.2 hp
    hK.1.2.1.1.of_uncurry_left hK2_m hσXHat_prog hσXHat_ess).1
  obtain ⟨hT1_int, hT1_mem, hT1_sq⟩ := bochnerVolterra_const_sq_le
    (K := fun r u ↦ K₁ r u - KHat₁ r u) ht.1 ht.2 hp1
    (hK.1.1.1.of_uncurry_left.sub hKHat.1.1.1.of_uncurry_left) (hK1_m.sub hK1ξ_m) hbXHat_prog
    hbXHat_ess hb_u_le
  have hK1_abs_m : MemLp (fun u ↦ |K₁ t u|) 1 (volume.restrict (Set.Ioo 0 t)) := hK1_m.abs
  have hK2_abs_m : MemLp (fun u ↦ |K₂ t u|) 2 (volume.restrict (Set.Ioo 0 t)) := hK2_m.abs
  obtain ⟨hg_sq1, hT2_int, hT2_mem, hT2_sq⟩ := bochnerVolterra_linear_sq_le ht.1 ht.2 hp1
    hK.1.1.1.of_uncurry_left hK1_m hK1_abs_m (fun _ _ ↦ abs_nonneg _) (.of_forall fun _ ↦ le_rfl)
    (eLpNorm_abs_kernel_le hK1_m ht.1 ht.2 hαT.1.le hη.le hK1_b) le_rfl
    (hbX_prog.sub hbXHat_prog) (essSup_sub_lt_top hp1 hbX_ess hbXHat_ess)
    le_rfl hLip.pos.le hgm hg_bd fun u hu ↦ (le_of_le_of_eq (eLpNorm_sub_comp_le_mul hLip.pos.le
      hLip.continuous_drift (hasLipschitzSVECoeffs_iff.mp hLip).2.1
      (hmem_u hc0_X hu) (hmem_u hc0_ξ hu)) (zero_add _).symm)
  obtain ⟨hT3_int, hT3_mem, hT3_sq⟩ := volterraStoch_const_sq_le
    (K := fun r u ↦ K₂ r u - KHat₂ r u) hW hWc ht.1 ht.2 hp
    (hK.1.2.1.1.of_uncurry_left.sub hKHat.1.2.1.1.of_uncurry_left) (hK2_m.sub hK2ξ_m) hσXHat_prog
    hσXHat_ess hσ_u_le
  obtain ⟨hg_sq2, hT4_int, hT4_mem, hT4_sq⟩ := volterraStoch_linear_sq_le hW hWc ht.1 ht.2 hp
    hK.1.2.1.1.of_uncurry_left hK2_m hK2_abs_m (fun _ _ ↦ abs_nonneg _)
    (.of_forall fun _ ↦ le_rfl) (eLpNorm_abs_kernel_le hK2_m ht.1 ht.2 hαT.1.le hη.le hK2_b)
    (hσX_prog.sub hσXHat_prog) (essSup_sub_lt_top hp1 hσX_ess hσXHat_ess)
    hLip.pos.le hgm hg_bd fun u hu ↦
    (le_of_le_of_eq (eLpNorm_sub_comp_le_mul hLip.pos.le hLip.continuous_diffusion
      (hasLipschitzSVECoeffs_iff.mp hLip).2.2 (hmem_u hc0_X hu) (hmem_u hc0_ξ hu))
      (zero_add _).symm)
  let s : ℝ≥0 := t.toNNReal; have hs_coe : (s : ℝ) = t := Real.coe_toNNReal t ht.1
  have hloc_X : localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s =ᵐ[P]
      volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s :=
    localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc (by rwa [hs_coe])
  have hloc_XHat : localVolterraStochIntegral hW KHat₂ (fun u ω' ↦ σ (XHat u ω')) s =ᵐ[P]
      volterraStochIntegral hW KHat₂ (fun u ω' ↦ σ (XHat u ω')) s :=
    localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc (by rwa [hs_coe])
  have hst_int := volterraStochIntegralOn_sub_integrand_ae_eq hW hWc hσX_int hσ_cross_int
  have hst_ker := volterraStochIntegralOn_sub_kernel_ae_eq hW hWc hσ_cross_int hσXHat_int
  let T1 : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ ∫ u in Set.Ioo 0 t, (K₁ t u - KHat₁ t u) • b (XHat u.toNNReal ω)
  let T2 : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ ∫ u in Set.Ioo 0 t, K₁ t u • (b (X u.toNNReal ω) - b (XHat u.toNNReal ω))
  let T3 : Ω → EuclideanSpace ℝ (Fin m) :=
    volterraStochIntegralOn hW (fun r u ↦ K₂ r u - KHat₂ r u) (fun u ω' ↦ σ (XHat u ω')) 0 t
  let T4 : Ω → EuclideanSpace ℝ (Fin m) :=
    volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω') - σ (XHat u ω')) 0 t
  have hX_diff : X s - XHat s =ᵐ[P] T1 + T2 + T3 + T4 := by
    filter_upwards [(isContinuousSVE_iff.mp hX).2.2.2.2.2.2.2 s,
      (isContinuousSVE_iff.mp hXHat).2.2.2.2.2.2.2 s, hloc_X, hloc_XHat, hst_int, hst_ker,
      hbX_int, hbXHat_int, hT1_int, hT2_int] with ω hx hxhat hlx hlxhat hsi hsk
        hbi1 hbi2 hbi3 hbi4
    have hdrift_eq : sveDriftIntegral K₁ b X s ω - sveDriftIntegral KHat₁ b XHat s ω =
        T1 ω + T2 ω := by
      rw [sveDriftIntegral_apply, sveDriftIntegral_apply, hs_coe, ← integral_sub hbi1 hbi2]
      dsimp only [T1, T2]; rw [← integral_add hbi3 hbi4]
      refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only; rw [sub_smul, smul_sub]; abel
    have hstoch_eq : localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s ω -
        localVolterraStochIntegral hW KHat₂ (fun u ω' ↦ σ (XHat u ω')) s ω = T3 ω + T4 ω := by
      rw [hlx, hlxhat, volterraStochIntegral_apply, volterraStochIntegral_apply, hs_coe]
      have hsi' : T4 ω = _ := hsi; have hsk' : T3 ω = _ := hsk
      dsimp only [Pi.sub_apply] at hsi' hsk'; rw [hsi', hsk']; abel
    change X s ω - XHat s ω = T1 ω + T2 ω + T3 ω + T4 ω
    have hcancel : X s ω - XHat s ω =
        (sveDriftIntegral K₁ b X s ω - sveDriftIntegral KHat₁ b XHat s ω) +
        (localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s ω -
        localVolterraStochIntegral hW KHat₂ (fun u ω' ↦ σ (XHat u ω')) s ω) := by
      rw [hx, hxhat]; abel
    rw [hcancel, hdrift_eq, hstoch_eq]; abel
  have htri : g t ≤ (eLpNorm T1 (ENNReal.ofReal p) P).toReal +
      (eLpNorm T2 (ENNReal.ofReal p) P).toReal + (eLpNorm T3 (ENNReal.ofReal p) P).toReal +
      (eLpNorm T4 (ENNReal.ofReal p) P).toReal := by
    dsimp only [g]; rw [show t.toNNReal = s from rfl, eLpNorm_congr_ae hX_diff]
    exact eLpNorm_add_four_toReal_le hp1 hT1_mem hT2_mem hT3_mem hT4_mem
  have hgsq_le := (pow_le_pow_left₀ ENNReal.toReal_nonneg htri 2).trans (sq_add_four_le _ _ _ _)
  have hκ_int_eq : 8 * L ^ 2 * η T * T ^ α T * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u ^ 2) +
        8 * sveBdgConst p * L ^ 2 * (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) =
      ∫ u in Set.Ioo 0 t, κ t u * g u ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((by simpa only [abs_abs] using hg_sq1 :
          IntegrableOn (fun u ↦ |K₁ t u| * g u ^ 2) (Set.Ioo 0 t) volume).const_mul _)
      ((by simpa only [abs_abs] using hg_sq2 :
          IntegrableOn (fun u ↦ |K₂ t u| ^ 2 * g u ^ 2) (Set.Ioo 0 t) volume).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_; dsimp only [κ]
    rw [combVolterraKernel_of_mem ⟨ht, ⟨hu.1.le, hu.2.le.trans ht.2⟩, hu.2.le⟩]; ring
  simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_add, abs_abs] at hT2_sq hT4_sq
  have hsum := hgsq_le.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hT1_sq hT2_sq) hT3_sq) hT4_sq) (by norm_num))
  rw [← hκ_int_eq]; exact hsum.trans_eq (by ring)

private lemma bddAbove_image_eLpNorm_kernel_sub {K KHat : ℝ → ℝ → ℝ} {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    {η α T t : ℝ} (hη0 : 0 < η) (ht : t ≤ T) (hα0 : 0 ≤ α)
    (hbd : ∀ v ∈ Set.Icc 0 T, MemLp (K v) q (volume.restrict (Set.Ioo 0 v)) ∧
      (eLpNorm (K v) q (volume.restrict (Set.Ioo 0 v))).toReal ≤ η * v ^ α ∧
      MemLp (KHat v) q (volume.restrict (Set.Ioo 0 v)) ∧
      (eLpNorm (KHat v) q (volume.restrict (Set.Ioo 0 v))).toReal ≤ η * v ^ α) :
    BddAbove ((fun v ↦ (eLpNorm (fun u ↦ K v u - KHat v u) q
      (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t) := by
  refine ⟨2 * η * T ^ α, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  rcases hbd v ⟨hv.1, hv.2.trans ht⟩ with ⟨h1a, h1b, h2a, h2b⟩
  have htri := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨h1a.eLpNorm_ne_top, h2a.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (f := K v) (g := KHat v) hq1)
  dsimp only; rw [ENNReal.toReal_add h1a.eLpNorm_ne_top h2a.eLpNorm_ne_top] at htri
  have hpow := Real.rpow_le_rpow hv.1 (hv.2.trans ht) hα0; have hη := hη0.le
  calc (eLpNorm (fun u ↦ K v u - KHat v u) q (volume.restrict (Set.Ioo 0 v))).toReal
      ≤ η * v ^ α + η * v ^ α := htri.trans (add_le_add h1b h2b)
    _ ≤ η * T ^ α + η * T ^ α := by gcongr
    _ = 2 * η * T ^ α := by ring

/-- **Theorem 3.8** (Section 3.2): pointwise `L^p(Ω)` error bound between
continuous SVE solutions `X` and `XHat ξ` under non-convolution kernel regularity and uniform
approximation hypotheses (`2 ≤ p`, `α T ∈ (0, 1]`), with constant `C > 0` independent of `ξ`
and `t ∈ [0, T]`. -/
theorem c0LpNorm_sub_nonConv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hK : HasNonConvKernelBounds K₁ K₂ η α)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X)
    {Ξ : Type*} {KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ}
    (hKHat : HasUnifNonConvKernelApprox KHat₁ KHat₂ η α)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ ξ : Ξ, IsContinuousSVE hW X₀ b σ (KHat₁ ξ) (KHat₂ ξ) (XHat ξ)) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ ξ : Ξ, ∀ t ∈ Set.Icc 0 T,
      (eLpNorm (X t.toNNReal - XHat ξ t.toNNReal) (ENNReal.ofReal p) P).toReal ≤
        C * (sSup ((fun v ↦ (eLpNorm (fun u ↦ K₁ v u - KHat₁ ξ v u) 1
            (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t) +
          sSup ((fun v ↦ (eLpNorm (fun u ↦ K₂ v u - KHat₂ ξ v u) 2
            (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t)) := by
  classical
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  obtain ⟨KBar₁, KBar₂, hWith⟩ := hKHat; have hBounds := hWith.hasNonConvKernelBounds
  intro T hT
  obtain ⟨M, _, hM_unif⟩ := c0LpNorm_xi_unif_bound hW hWc hp hX₀_lp hLip
    ⟨KBar₁, KBar₂, hWith⟩ hXHat T hT
  have hc0_X := hX.eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip hK.1 hT
  have hhold_X := (hX.holderLpNorm_lt_top hW hWc hp hX₀_lp hLip hK hT).1
  let bHat := sveApproxCoeffBoundDrift P b L XHat p T
  let σHat := sveApproxCoeffBoundDiffusion P σ L XHat p T
  have hbdd_XHat : BddAbove (Set.range fun ξ : Ξ ↦ c0LpNorm P (XHat ξ) p T) :=
    ⟨M, by rintro _ ⟨ξ, rfl⟩; exact (hM_unif ξ).2⟩
  obtain ⟨hb_unif, hσ_unif⟩ :=
    hLip.c0LpNorm_approx_drift_and_diffusion_le hp1 (fun ξ ↦ (hM_unif ξ).1) hbdd_XHat
  rcases hK.1.2.2 T hT with ⟨hη, hαT, hK_slice⟩
  let c₁ := 8 * L ^ 2 * η T * T ^ α T; let c₂ := 8 * sveBdgConst p * L ^ 2
  have hc₁ : 0 ≤ c₁ := by have := Real.rpow_nonneg hT.le (α T); positivity
  have hc₂ : 0 ≤ c₂ := by have := (sveBdgConst_pos p).le; positivity
  let κ := combVolterraKernel T c₁ c₂ K₁ K₂
  obtain ⟨hκ_linf, hκ_slice⟩ :=
    isVolterraKernelLInfty_comb hc₁ hc₂ hη hαT hK.1.1 hK.1.2.1 hK_slice
  have hc_sl : 0 < (c₁ + c₂ * η T * T ^ α T) * η T := by
    have := sveBdgConst_pos p; have := hLip.pos; have := Real.rpow_pos_of_pos hT (α T)
    dsimp only [c₁, c₂]; positivity
  obtain ⟨C_κ, hC_κ, hgronw⟩ := volterra_gronwall_ineq hT hc_sl hαT hκ_linf
    (.of_forall fun q ↦ combVolterraKernel_nonneg hc₁ hc₂ K₁ K₂ q.1 q.2)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht s hs ↦ hκ_slice t ht s hs)
  rcases existsUnique_holder_rep_pair_of_ae_bounds hT hη hαT
    (hK.1.1.mono Set.Icc_subset_Ici_self) (hK.1.2.1.mono Set.Icc_subset_Ici_self)
    (hasNonConvKernelBounds_volterraSliceBounds hK hT).1
    (hasNonConvKernelBounds_volterraSliceBounds hK hT).2 with ⟨⟨U₁, hU₁, _⟩, ⟨U₂, hU₂, _⟩⟩
  let C := max 1 (Real.sqrt (4 * C_κ * max (bHat ^ 2) (sveBdgConst p * σHat ^ 2)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ ↦ ?_⟩
  have hc0_ξ := (hM_unif ξ).1
  have hhold_ξ := ((hXHat ξ).holderLpNorm_lt_top hW hWc hp hX₀_lp hLip (hBounds ξ) hT).1
  rcases existsUnique_holder_rep_pair_of_ae_bounds hT hη hαT
    ((hBounds ξ).1.1.mono Set.Icc_subset_Ici_self)
    ((hBounds ξ).1.2.1.mono Set.Icc_subset_Ici_self)
    (hasNonConvKernelBounds_volterraSliceBounds (hBounds ξ) hT).1
    (hasNonConvKernelBounds_volterraSliceBounds (hBounds ξ) hT).2 with
    ⟨⟨UHat₁, hUHat₁, _⟩, ⟨UHat₂, hUHat₂, _⟩⟩
  have hC2_nn : 0 ≤ 4 * sveBdgConst p * σHat ^ 2 := by have := (sveBdgConst_pos p).le; positivity
  obtain ⟨f_cont, hf_cont_nn, hf0, hf_cont_on, hf_ae_eq⟩ := continuousOn_holder_rep_diff_ae hT hαT
    (C₁ := 4 * bHat ^ 2) (C₂ := 4 * sveBdgConst p * σHat ^ 2)
    (by positivity) hC2_nn U₁ UHat₁ U₂ UHat₂ hU₁ hUHat₁ hU₂ hUHat₂
  let g : ℝ → ℝ :=
    fun u ↦ (eLpNorm (X u.toNNReal - XHat ξ u.toNNReal) (ENNReal.ofReal p) P).toReal
  have hx_cont := continuousOn_eLpNorm_sq_sub hp1 hαT.1 hαT.1 hhold_X hhold_ξ
  have hineq_cont : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      g t ^ 2 ≤ f_cont t + ∫ u in Set.Ioo 0 t, κ t u * g u ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae_eq] with t ht hfc
    rw [hfc]; exact sve_sub_gronwall_pt hW hWc hp hLip hK (hBounds ξ) hX (hXHat ξ) hT hc0_X hc0_ξ
      (hb_unif ξ) (hσ_unif ξ) ht
  have hgronw_ξ := hgronw f_cont (fun t ↦ g t ^ 2) hf_cont_on hx_cont hineq_cont
  intro t ht
  let S₁ : Set ℝ := (fun v ↦ (eLpNorm (fun u ↦ K₁ v u - KHat₁ ξ v u) 1
    (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t
  let S₂ : Set ℝ := (fun v ↦ (eLpNorm (fun u ↦ K₂ v u - KHat₂ ξ v u) 2
    (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t
  have hS₁_bdd := bddAbove_image_eLpNorm_kernel_sub (K := K₁) (KHat := KHat₁ ξ) le_rfl hη ht.2
    hαT.1.le fun v hv ↦ by
      rcases hK_slice 0 v le_rfl hv.1 hv.2 with ⟨⟨h1a, h1b⟩, _⟩
      rcases ((hBounds ξ).1.2.2 T hT).2.2 0 v le_rfl hv.1 hv.2 with ⟨⟨h2a, h2b⟩, _⟩
      rw [sub_zero] at h1b h2b; exact ⟨h1a, h1b, h2a, h2b⟩
  have hS₂_bdd := bddAbove_image_eLpNorm_kernel_sub (K := K₂) (KHat := KHat₂ ξ) one_le_two hη ht.2
    hαT.1.le fun v hv ↦ by
      rcases hK_slice 0 v le_rfl hv.1 hv.2 with ⟨_, ⟨h1a, h1b⟩⟩
      rcases ((hBounds ξ).1.2.2 T hT).2.2 0 v le_rfl hv.1 hv.2 with ⟨_, ⟨h2a, h2b⟩⟩
      rw [sub_zero] at h1b h2b; exact ⟨h1a, h1b, h2a, h2b⟩
  have hs₁_nn := le_trans ENNReal.toReal_nonneg (le_csSup hS₁_bdd ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hs₂_nn := le_trans ENNReal.toReal_nonneg (le_csSup hS₂_bdd ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
  let R := 4 * bHat ^ 2 * sSup S₁ ^ 2 + 4 * sveBdgConst p * σHat ^ 2 * sSup S₂ ^ 2
  have hR_nn : 0 ≤ R := by have := (sveBdgConst_pos p).le; positivity
  have hsup_cont_le : sSup ((fun v ↦ |f_cont v|) '' Set.Icc 0 t) ≤ R :=
    csSup_abs_continuousOn_ae_eq_le hf_cont_nn hf0 hf_cont_on hf_ae_eq ht hR_nn fun w hw ↦ by
      have := (sveBdgConst_pos p).le; dsimp only [R]
      gcongr <;> [exact le_csSup hS₁_bdd ⟨w, hw, rfl⟩; exact le_csSup hS₂_bdd ⟨w, hw, rfl⟩]
  have hR_le : R ≤ 4 * max (bHat ^ 2) (sveBdgConst p * σHat ^ 2) * (sSup S₁ + sSup S₂) ^ 2 := by
    let Mmax := max (bHat ^ 2) (sveBdgConst p * σHat ^ 2)
    have hMmax_nn : 0 ≤ Mmax := (sq_nonneg _).trans (le_max_left _ _)
    calc R ≤ 4 * Mmax * sSup S₁ ^ 2 + 4 * Mmax * sSup S₂ ^ 2 := by
          dsimp only [R]; rw [mul_assoc 4 (sveBdgConst p) (σHat ^ 2)]
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ ≤ 4 * Mmax * (sSup S₁ + sSup S₂) ^ 2 := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hsq_final : g t ^ 2 ≤
      (4 * C_κ * max (bHat ^ 2) (sveBdgConst p * σHat ^ 2)) * (sSup S₁ + sSup S₂) ^ 2 :=
    (hgronw_ξ t ht).trans ((mul_le_mul_of_nonneg_left (hsup_cont_le.trans hR_le)
      hC_κ.le).trans_eq (by ring))
  have hsqrt := (Real.sqrt_sq ENNReal.toReal_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq_final)
  rw [Real.sqrt_mul (by have := le_max_left (bHat ^ 2) (sveBdgConst p * σHat ^ 2); positivity),
    Real.sqrt_sq (add_nonneg hs₁_nn hs₂_nn)] at hsqrt
  exact hsqrt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hs₁_nn hs₂_nn))

/-! ### Corollary 3.9: Pointwise `L^p(Ω)` error bound for convolution kernels -/

private lemma eLpNorm_convVolterraKernel_sub {k kHat : ℝ → ℝ} (hk : Measurable k)
    (hkHat : Measurable kHat) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) {v : ℝ} :
    eLpNorm (fun u ↦ convVolterraKernel k v u - convVolterraKernel kHat v u) q
        (volume.restrict (Set.Ioo 0 v)) =
      eLpNorm (k - kHat) q (volume.restrict (Set.Ioo 0 v)) := by
  have hae : (fun u ↦ convVolterraKernel k v u - convVolterraKernel kHat v u) =ᵐ[
      volume.restrict (Set.Ioo 0 v)] fun u ↦ (k - kHat) (v - u) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      simp [hu.1.le, hu.2]
  have hm : Measurable fun u ↦ (k - kHat) (v - u) :=
    (hk.sub hkHat).comp (measurable_const.sub measurable_id)
  rw [eLpNorm_congr_ae hae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hk.sub hkHat).aestronglyMeasurable]
  congr 1; rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  conv_rhs => rw [← lintegral_sub_left_eq_self _ v]
  refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ Set.Ioo 0 v
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show v - u ∈ Set.Ioo 0 v from
      ⟨sub_pos.mpr hu.2, sub_lt_self v hu.1⟩)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem
      fun (h : v - u ∈ Set.Ioo 0 v) ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩]

private lemma eLpNorm_conv_sub_lt_top {k kHat : ℝ → ℝ} (hk : Measurable k)
    (hkHat : Measurable kHat) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) {t : ℝ}
    (h1 : MemLp (convVolterraKernel k t) q (volume.restrict (Set.Ioo 0 t)))
    (h2 : MemLp (convVolterraKernel kHat t) q (volume.restrict (Set.Ioo 0 t))) :
    eLpNorm (k - kHat) q (volume.restrict (Set.Ioo 0 t)) < ⊤ := by
  rw [← eLpNorm_convVolterraKernel_sub hk hkHat hq0 hqtop]
  exact (eLpNorm_sub_le hq1).trans_lt
    (ENNReal.add_lt_top.mpr ⟨h1.eLpNorm_lt_top, h2.eLpNorm_lt_top⟩)

private lemma sSup_convVolterraKernel_sub_le {k kHat : ℝ → ℝ} (hk : Measurable k)
    (hkHat : Measurable kHat) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t)
    (hfin : eLpNorm (k - kHat) q (volume.restrict (Set.Ioo 0 t)) < ⊤) :
    sSup ((fun v ↦ (eLpNorm (fun u ↦ convVolterraKernel k v u -
        convVolterraKernel kHat v u) q (volume.restrict (Set.Ioo 0 v))).toReal) ''
      Set.Icc 0 t) ≤ (eLpNorm (k - kHat) q (volume.restrict (Set.Ioo 0 t))).toReal := by
  refine csSup_le ⟨0, 0, ⟨le_rfl, ht0⟩, by simp⟩ ?_; rintro _ ⟨v, hv, rfl⟩; dsimp only
  rw [eLpNorm_convVolterraKernel_sub hk hkHat hq0 hqtop]
  exact ENNReal.toReal_mono hfin.ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (Set.Ioo_subset_Ioo_right hv.2)))

/-- **Corollary 3.9** (Section 3.2): pointwise `L^p(Ω)` error bound between
continuous convolution SVE solutions `X` and `XHat ξ` under `HasConvKernelBounds` and
`HasUnifConvKernelApprox` (`2 ≤ p`, `α T ∈ (0, 1]`), with `C > 0` independent of `ξ` and
`t ∈ [0, T]`. -/
theorem c0LpNorm_sub_conv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {k₁ k₂ : ℝ → ℝ} {η α : ℝ → ℝ}
    (hk : HasConvKernelBounds k₁ k₂ η α)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousConvSVE hW X₀ b σ k₁ k₂ X)
    {Ξ : Type*} {kHat₁ kHat₂ : Ξ → ℝ → ℝ}
    (hkHat : HasUnifConvKernelApprox kHat₁ kHat₂ η α)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ ξ : Ξ, IsContinuousConvSVE hW X₀ b σ (kHat₁ ξ) (kHat₂ ξ) (XHat ξ)) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ ξ : Ξ, ∀ t ∈ Set.Icc 0 T,
      (eLpNorm (X t.toNNReal - XHat ξ t.toNNReal) (ENNReal.ofReal p) P).toReal ≤
        C * ((eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 t))).toReal +
          (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 t))).toReal) := by
  have hK := hasNonConvKernelBounds_convVolterraKernel hk
  have hKHat := hasUnifNonConvKernelApprox_convVolterraKernel hkHat
  obtain ⟨_, _, hWithConv⟩ := hkHat; intro T hT
  obtain ⟨C, hC, hbound⟩ := c0LpNorm_sub_nonConv_le hW hWc hp hX₀_lp hLip hK
    (isContinuousConvSVE_iff.mp hX).2.2 hKHat (fun ξ ↦ (isContinuousConvSVE_iff.mp (hXHat ξ)).2.2)
    T hT
  refine ⟨C, hC, fun ξ t ht ↦ ?_⟩
  have h1t := (hK.1.2.2 T hT).2.2 0 t le_rfl ht.1 ht.2
  have h2t := ((hKHat.hasNonConvKernelBounds ξ).1.2.2 T hT).2.2 0 t le_rfl ht.1 ht.2
  exact (hbound ξ t ht).trans (mul_le_mul_of_nonneg_left (add_le_add
    (sSup_convVolterraKernel_sub_le hk.1 (hWithConv.2.1 ξ).1 one_ne_zero ENNReal.one_ne_top ht.1
      (eLpNorm_conv_sub_lt_top hk.1 (hWithConv.2.1 ξ).1 le_rfl one_ne_zero ENNReal.one_ne_top
        h1t.1.1 h2t.1.1))
    (sSup_convVolterraKernel_sub_le hk.2.1 (hWithConv.2.1 ξ).2.1 two_ne_zero ENNReal.ofNat_ne_top
      ht.1 (eLpNorm_conv_sub_lt_top hk.2.1 (hWithConv.2.1 ξ).2.1 one_le_two two_ne_zero
        ENNReal.ofNat_ne_top h1t.2.1 h2t.2.1))) hC.le)

/-! ### Corollary 3.10: `L^p(Ω; L^q(0, T))` pathwise error bound -/

private lemma memLp_eLpNorm_Ioo_rpow {f : ℝ → ℝ} {r : ℝ≥0∞} {T q : ℝ}
    (hfin : eLpNorm f r (volume.restrict (Set.Ioo 0 T)) < ⊤) :
    MemLp (fun u : ℝ ↦ (eLpNorm f r (volume.restrict (Set.Ioo 0 u))).toReal)
      (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) := by
  let φ : ℝ → ℝ := fun u ↦ (eLpNorm f r (volume.restrict (Set.Ioo 0 (min u T)))).toReal
  have hmono : Monotone φ := fun u v huv ↦ by
    dsimp only [φ]
    have hle : eLpNorm f r (volume.restrict (Set.Ioo 0 (min v T))) ≤
        eLpNorm f r (volume.restrict (Set.Ioo 0 T)) :=
      eLpNorm_mono_measure f
        (Measure.restrict_mono_set volume (Set.Ioo_subset_Ioo_right (min_le_right v T)))
    exact ENNReal.toReal_mono (hle.trans_lt hfin).ne (eLpNorm_mono_measure f
      (Measure.restrict_mono_set volume (Set.Ioo_subset_Ioo_right (min_le_min huv le_rfl))))
  have hae : (fun u : ℝ ↦ (eLpNorm f r (volume.restrict (Set.Ioo 0 u))).toReal) =ᵐ[
      volume.restrict (Set.Ioo 0 T)] φ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      dsimp only [φ]; rw [min_eq_left hu.2.le]
  let B := (eLpNorm f r (volume.restrict (Set.Ioo 0 T))).toReal
  have hbd : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 T), ‖φ u‖ ≤ B :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, min_eq_left hu.2.le]
      exact ENNReal.toReal_mono hfin.ne (eLpNorm_mono_measure _
        (Measure.restrict_mono_set volume (Set.Ioo_subset_Ioo_right hu.2.le)))
  have : Fact ((volume.restrict (Set.Ioo 0 T)) Set.univ < ⊤) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact (MemLp.of_bound hmono.measurable.aestronglyMeasurable B hbd).ae_eq hae.symm

/-- **Corollary 3.10** (Section 3.2): uniform `L^p(Ω; L^q(0, T))` error bound
for continuous convolution SVE approximations over all `q ∈ [1, p]` and `ξ ∈ Ξ` (`2 ≤ p`,
`α T ∈ (0, 1]`), via Corollary 3.9 and Minkowski's integral inequality. -/
theorem lpLqNorm_sub_conv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {k₁ k₂ : ℝ → ℝ} {η α : ℝ → ℝ}
    (hk : HasConvKernelBounds k₁ k₂ η α)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousConvSVE hW X₀ b σ k₁ k₂ X)
    {Ξ : Type*} {kHat₁ kHat₂ : Ξ → ℝ → ℝ}
    (hkHat : HasUnifConvKernelApprox kHat₁ kHat₂ η α)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ ξ : Ξ, IsContinuousConvSVE hW X₀ b σ (kHat₁ ξ) (kHat₂ ξ) (XHat ξ)) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Set.Icc 1 p, ∀ ξ : Ξ,
      eLpLqNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p q T < ⊤ ∧
      lpLqNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p q T ≤
        C * ((∫ u in Set.Ioo 0 T,
            (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 u))).toReal ^ q) ^ (1 / q) +
          (∫ u in Set.Ioo 0 T, (eLpNorm (k₂ - kHat₂ ξ) 2
            (volume.restrict (Set.Ioo 0 u))).toReal ^ q) ^ (1 / q)) := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  have hK := hasNonConvKernelBounds_convVolterraKernel hk
  have hKHat := hasUnifNonConvKernelApprox_convVolterraKernel hkHat
  obtain ⟨kBar₁, kBar₂, hWithConv⟩ := hkHat; intro T hT
  obtain ⟨C, hC, hpt⟩ := c0LpNorm_sub_conv_le hW hWc hp hX₀_lp hLip hk hX
    ⟨kBar₁, kBar₂, hWithConv⟩ hXHat T hT
  have hX_s := (isContinuousConvSVE_iff.mp hX).2.2
  have hc0_X := hX_s.eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip hK.1 hT
  refine ⟨C, hC, fun q hq ξ ↦ ?_⟩
  have hq0 := zero_lt_one.trans_le hq.1
  have hXHat_s := (isContinuousConvSVE_iff.mp (hXHat ξ)).2.2
  have hc0_ξ := hXHat_s.eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip
    (hKHat.hasNonConvKernelBounds ξ).1 hT
  have hprod := aestronglyMeasurable_prod_of_continuous (P := P)
    (X := fun t ω ↦ X t ω - XHat ξ t ω)
    (fun ω ↦ ((isContinuousSVE_iff.mp hX_s).2.2.2.2.2.2.1 ω).sub
      ((isContinuousSVE_iff.mp hXHat_s).2.2.2.2.2.2.1 ω))
    (fun t ↦ ((hX_s.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).sub
      ((hXHat_s.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t))) T
  let b₁ : ℝ → ℝ := fun u ↦ (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 u))).toReal
  let b₂ : ℝ → ℝ := fun u ↦ (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 u))).toReal
  let B : ℝ → ℝ := fun u ↦ C * (b₁ u + b₂ u)
  have h1T := (hK.1.2.2 T hT).2.2 0 T le_rfl hT.le le_rfl
  have h2T := ((hKHat.hasNonConvKernelBounds ξ).1.2.2 T hT).2.2 0 T le_rfl hT.le le_rfl
  have hb₁_mem := memLp_eLpNorm_Ioo_rpow (q := q) (eLpNorm_conv_sub_lt_top hk.1
    (hWithConv.2.1 ξ).1 le_rfl one_ne_zero ENNReal.one_ne_top h1T.1.1 h2T.1.1)
  have hb₂_mem := memLp_eLpNorm_Ioo_rpow (q := q) (eLpNorm_conv_sub_lt_top hk.2.1
    (hWithConv.2.1 ξ).2.1 one_le_two two_ne_zero ENNReal.ofNat_ne_top h1T.2.1 h2T.2.1)
  have hB_mem : MemLp B (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) := by
    simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using (hb₁_mem.add hb₂_mem).const_mul C
  have hB_nn : ∀ u, 0 ≤ B u := fun _ ↦
    mul_nonneg hC.le (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have heLp_int {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u)
      (hfm : MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T))) :
      IntegrableOn (fun u ↦ f u ^ q) (Set.Ioo 0 T) volume := by
    have h := hfm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at h
    exact IntegrableOn.congr_fun h (fun u _ ↦ by rw [Real.norm_of_nonneg (hf u)])
      measurableSet_Ioo
  have hbound_u (u : ℝ) (hu : u ∈ Set.Ioo 0 T) :
      eLpNorm ((fun t ω ↦ X t ω - XHat ξ t ω) u.toNNReal) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (B u) := by
    have huT := Real.toNNReal_le_toNNReal hu.2.le
    have hfin_u : eLpNorm (X u.toNNReal - XHat ξ u.toNNReal) (ENNReal.ofReal p) P < ⊤ :=
      (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp1)).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(eLpNorm_le_eC0LpNorm huT).trans_lt hc0_X, (eLpNorm_le_eC0LpNorm huT).trans_lt hc0_ξ⟩)
    change eLpNorm (X u.toNNReal - XHat ξ u.toNNReal) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B u)
    rw [← ENNReal.ofReal_toReal hfin_u.ne]
    exact ENNReal.ofReal_le_ofReal (hpt ξ u ⟨hu.1.le, hu.2.le⟩)
  obtain ⟨hlt, hle⟩ := lpLqNorm_le_rpow_integral (X := fun t ω ↦ X t ω - XHat ξ t ω) (B := B)
    hq.1 hq.2 hprod (fun u _ ↦ hB_nn u) (heLp_int hB_nn hB_mem) hbound_u
  refine ⟨hlt, hle.trans ?_⟩
  have heLp_eq {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u)
      (hfm : MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T))) :
      (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T))).toReal =
        (∫ u in Set.Ioo 0 T, f u ^ q) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hfm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
        fun u _ ↦ Real.rpow_nonneg (hf u) q), ofReal_integral_eq_lintegral_ofReal
        (heLp_int hf hfm) (.of_forall fun u ↦ Real.rpow_nonneg (hf u) q)]
    congr 2; exact lintegral_congr fun u ↦ by
      rw [Real.eNorm_eq_ofReal (hf u), ENNReal.ofReal_rpow_of_nonneg (hf u) hq0.le]
  have htri_B : eLpNorm B (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal C *
      (eLpNorm b₁ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) +
        eLpNorm b₂ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T))) := by
    rw [show B = C • (b₁ + b₂) by ext u; simp [B]]
    refine (eLpNorm_const_smul_le' (c := C) (f := b₁ + b₂)).trans ?_
    rw [Real.eNorm_eq_ofReal hC.le]
    exact mul_le_mul_of_nonneg_left (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq.1)) zero_le
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hb₁_mem.eLpNorm_ne_top, hb₂_mem.eLpNorm_ne_top⟩)) htri_B
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_add hb₁_mem.eLpNorm_ne_top hb₂_mem.eLpNorm_ne_top,
    heLp_eq (fun _ ↦ ENNReal.toReal_nonneg) hb₁_mem,
    heLp_eq (fun _ ↦ ENNReal.toReal_nonneg) hb₂_mem, ← (heLp_eq hB_nn hB_mem).symm] at hr

end Papers.arxiv_2609_17472

end
