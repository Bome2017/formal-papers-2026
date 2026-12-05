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

public import Papers.arxiv_2601_12944.CutoffDecay

import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex Poincaré Inequality and Low-Dimensional Annulus Cutoff Decay ($d = 0, 1, 2$)

Establishes the convex-domain Poincaré inequality on finite-dimensional Euclidean spaces `E` and
proves that the $C^2$ radial-cutoff Bochner error term
$$\frac{1}{R}\int_{R \le \|x\| \le 2R}
  \left(2\|D(\nabla u)(x)\| + 2|\Delta u(x)| + \frac{\|\nabla u(x)\|^2}{u(x)}\right)
  \|\nabla u(x)\|\,dx$$
vanishes along suitable sequences $R \to \infty$ in dimensions $d = 0$, $d = 1$, and $d = 2$ under
only $u \in C^2(E)$, $u > 0$, and the three integrability hypotheses `hint1, hint3, hint4`.

## Main declarations

- `poincare_convex`: Poincaré inequality on compact convex domains $S \subset E$.
- `cutoff_bochner_error_vanish_finrank_zero` ($d = 0$).
- `cutoff_bochner_error_tendsto_zero_finrank_one` ($d = 1$).
- `cutoff_bochner_error_exists_lt_finrank_two` ($d = 2$).

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary Euclidean estimates supporting `GeneralBochner`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section ConvexPoincare

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma lintegral_comp_smul_add_right {H : E → ℝ≥0∞} (hH : Measurable H)
    {a : ℝ} (ha : 0 < a) (b : E) :
    ∫⁻ x : E, H (a • x + b) = ENNReal.ofReal ((a ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w := by
  have hm : Measurable (fun z : E ↦ H (z + b)) := hH.comp (measurable_id.add_const b)
  calc ∫⁻ x : E, H (a • x + b)
      = ∫⁻ z : E, H (z + b) ∂(Measure.map (a • ·) volume) := by
          rw [lintegral_map hm (measurable_const_smul a)]
    _ = ENNReal.ofReal |(a ^ finrank ℝ E)⁻¹| * ∫⁻ z : E, H (z + b) := by
          rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal ((a ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w := by
          rw [abs_of_pos (inv_pos.mpr (pow_pos ha _)), lintegral_add_right_eq_self]

/-- **Convex-domain Poincaré inequality**: for a compact convex set $S \subset E$ with
$0 < \mathrm{volume}(S)$ and diameter $\sup_{x,y \in S} \|x - y\| \le D$, any $f \in C^1(E; F)$
with mean $m = (\mathrm{volume}_{\mathbb{R}}(S))^{-1} \int_S f\,dx$ satisfies
$$\int_S \|f(x) - m\|^2\,dx \le D^2 \cdot 2^{\dim E} \int_S \|D f(w)\|^2\,dw.$$ -/
theorem poincare_convex {S : Set E} (hs_comp : IsCompact S) (hs_conv : Convex ℝ S)
    (hs_pos : 0 < volume S) {D : ℝ} (hD : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D)
    {f : E → F} (hf : ContDiff ℝ 1 f) :
    let m : F := (volume.real S)⁻¹ • ∫ x in S, f x
    ∫ x in S, ‖f x - m‖ ^ 2 ≤
      D ^ 2 * (2 : ℝ) ^ finrank ℝ E * ∫ w in S, ‖fderiv ℝ f w‖ ^ 2 := by
  intro m
  have hs_meas : MeasurableSet S := hs_comp.isClosed.measurableSet
  have hs_lt : volume S < ⊤ := hs_comp.measure_lt_top
  have hs_real_pos : 0 < volume.real S := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hs_pos.ne' hs_lt.ne
  have hf_cont : Continuous f := hf.continuous
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hf_intOn : IntegrableOn f S volume := hf_cont.continuousOn.integrableOn_compact hs_comp
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfx_sq_int : IntegrableOn (fun x : E ↦ ‖f x - m‖ ^ 2) S volume :=
    ((hf_cont.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact hs_comp
  have hg_intOn : IntegrableOn (fun w : E ↦ ‖fderiv ℝ f w‖ ^ 2) S volume :=
    (hfd_cont.norm.pow 2).continuousOn.integrableOn_compact hs_comp
  have hm_eq : ∀ x : E, f x - m = (volume.real S)⁻¹ • ∫ y in S, (f x - f y) := by
    intro x
    have hsub : ∫ y in S, (f x - f y) = volume.real S • f x - ∫ y in S, f y := by
      rw [integral_sub (integrableOn_const hs_lt.ne) hf_intOn, setIntegral_const]
    rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hs_real_pos.ne', one_smul]
  have hpoint_sq : ∀ x ∈ S, ‖f x - m‖ ^ 2 ≤
      (volume.real S)⁻¹ * ∫ y in S, ‖f x - f y‖ ^ 2 := by
    intro x _
    have hdiff_int : IntegrableOn (fun y : E ↦ f x - f y) S volume :=
      (integrableOn_const hs_lt.ne).sub hf_intOn
    have hcs := (integrable_mul_of_sq_integrable (μ := volume.restrict S)
      (f := fun _ : E ↦ (1 : ℝ)) (g := fun y : E ↦ ‖f x - f y‖)
      (fun _ ↦ zero_le_one) (fun _ ↦ norm_nonneg _)
      aestronglyMeasurable_const hdiff_int.norm.aestronglyMeasurable
      (integrableOn_const hs_lt.ne)
      (((continuous_const.sub hf_cont).norm.pow 2).continuousOn.integrableOn_compact hs_comp)).2
    have h1_eq : ∫ y in S, ((1 : ℝ) ^ 2) = volume.real S := by
      simp [measureReal_def]
    have hnorm_le : ‖f x - m‖ ≤ (volume.real S)⁻¹ * ∫ y in S, ‖f x - f y‖ := by
      rw [hm_eq x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs_real_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (inv_nonneg.mpr hs_real_pos.le)
    have hsq1 : ‖f x - m‖ ^ 2 ≤ ((volume.real S)⁻¹ * ∫ y in S, ‖f x - f y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hsq2 : (∫ y in S, ‖f x - f y‖) ^ 2 ≤
        volume.real S * ∫ y in S, ‖f x - f y‖ ^ 2 := by
      have hcs' : ∫ y in S, (1 : ℝ) * ‖f x - f y‖ ≤
          √(volume.real S) * √(∫ y in S, ‖f x - f y‖ ^ 2) := by
        simpa [h1_eq] using hcs
      have h1 : ∫ y in S, ‖f x - f y‖ ≤ √(volume.real S) * √(∫ y in S, ‖f x - f y‖ ^ 2) := by
        simpa using hcs'
      have hint_nn : 0 ≤ ∫ y in S, ‖f x - f y‖ :=
        setIntegral_nonneg hs_meas fun _ _ ↦ norm_nonneg _
      have hint2_nn : 0 ≤ ∫ y in S, ‖f x - f y‖ ^ 2 :=
        setIntegral_nonneg hs_meas fun _ _ ↦ sq_nonneg _
      calc (∫ y in S, ‖f x - f y‖) ^ 2
          ≤ (√(volume.real S) * √(∫ y in S, ‖f x - f y‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hint_nn h1 2
        _ = volume.real S * ∫ y in S, ‖f x - f y‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hs_real_pos.le, Real.sq_sqrt hint2_nn]
    calc ‖f x - m‖ ^ 2
        ≤ ((volume.real S)⁻¹ * ∫ y in S, ‖f x - f y‖) ^ 2 := hsq1
      _ = ((volume.real S)⁻¹) ^ 2 * (∫ y in S, ‖f x - f y‖) ^ 2 := mul_pow _ _ _
      _ ≤ ((volume.real S)⁻¹) ^ 2 * (volume.real S * ∫ y in S, ‖f x - f y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ = (volume.real S)⁻¹ * ∫ y in S, ‖f x - f y‖ ^ 2 := by
          field_simp [hs_real_pos.ne']
  have hxy_bound : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ^ 2 ≤
      D ^ 2 * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f ((1 - t) • x + t • y)‖ ^ 2 := by
    intro x hx y hy
    let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
      have hlin : (fun s : ℝ ↦ x + id s • (y - x)) = γ := funext fun s ↦ by
        dsimp only [γ, id_eq]; module
      have hd := ((hasDerivAt_id t).smul_const (y - x)).const_add x
      rw [one_smul, hlin] at hd
      exact hd
    have hcomp_deriv : ∀ t : ℝ,
        HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (y - x)) t := fun t ↦
      (hf_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hcont_df : Continuous (fun t : ℝ ↦ fderiv ℝ f (γ t) (y - x)) :=
      ((hfd_cont.comp hγ_cont).clm_apply continuous_const)
    have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (y - x) = f y - f x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
        (hcont_df.intervalIntegrable 0 1)
      have h0 : (f ∘ γ) 0 = f x := by simp [γ]
      have h1 : (f ∘ γ) 1 = f y := by simp [γ]
      rwa [h0, h1] at h
    have hnorm_ftc : ‖f x - f y‖ ≤ D * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t)‖ := by
      rw [norm_sub_rev, ← hftc]
      calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (y - x)‖
          ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t) (y - x)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, D * ‖fderiv ℝ f (γ t)‖ := by
            refine intervalIntegral.integral_mono zero_le_one
              (hcont_df.norm.intervalIntegrable 0 1)
              ((continuous_const.mul (hfd_cont.comp hγ_cont).norm).intervalIntegrable 0 1)
              fun t ↦ ?_
            exact ((fderiv ℝ f (γ t)).le_opNorm (y - x)).trans
              ((mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hD x hx y hy)
                (norm_nonneg _)).trans_eq (mul_comm _ D))
        _ = D * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t)‖ :=
            intervalIntegral.integral_const_mul D _
    have hcs_t := (integrable_mul_of_sq_integrable (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ ‖fderiv ℝ f (γ t)‖)
      (fun _ ↦ zero_le_one) (fun _ ↦ norm_nonneg _)
      aestronglyMeasurable_const ((hfd_cont.comp hγ_cont).norm.aestronglyMeasurable)
      (integrableOn_const (by simp))
      (((hfd_cont.comp hγ_cont).norm.pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)).2
    have h1_t : ∫ t in Set.Ioc (0 : ℝ) 1, ((1 : ℝ) ^ 2) = 1 := by simp
    have hcs_sq : (∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t)‖) ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t)‖ ^ 2 := by
      have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ f (γ t)‖ ≤
          √(∫ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ f (γ t)‖ ^ 2) := by
        simpa [h1_t] using hcs_t
      have hint_nn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ f (γ t)‖ :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
      have hint2_nn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ f (γ t)‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      calc (∫ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ f (γ t)‖) ^ 2
          ≤ (√(∫ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ f (γ t)‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hint_nn h1 2
        _ = ∫ t in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ f (γ t)‖ ^ 2 := Real.sq_sqrt hint2_nn
    calc ‖f x - f y‖ ^ 2
        ≤ (D * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_ftc 2
      _ = D ^ 2 * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t)‖) ^ 2 := mul_pow _ _ _
      _ ≤ D ^ 2 * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg _)
  let H : E → ℝ≥0∞ := S.indicator (fun w : E ↦ ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2))
  have hH_meas : Measurable H :=
    ((hfd_cont.norm.pow 2).measurable.ennreal_ofReal).indicator hs_meas
  let lhs_rhs : ℝ := D ^ 2 * (2 : ℝ) ^ finrank ℝ E * ∫ w in S, ‖fderiv ℝ f w‖ ^ 2
  have hrhs_nn : 0 ≤ lhs_rhs := mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
    (setIntegral_nonneg hs_meas fun _ _ ↦ sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
  have hlhs_enn : ENNReal.ofReal (∫ x in S, ‖f x - m‖ ^ 2) =
      ∫⁻ x in S, ENNReal.ofReal (‖f x - m‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hfx_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hg_enn : ENNReal.ofReal (∫ w in S, ‖fderiv ℝ f w‖ ^ 2) = ∫⁻ w : E, H w := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_intOn (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← lintegral_indicator hs_meas]
  have hle_pt_enn : ∀ x ∈ S, ENNReal.ofReal (‖f x - m‖ ^ 2) ≤
      (volume S)⁻¹ * ENNReal.ofReal (D ^ 2) *
        ∫⁻ y in S, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • x + t • y) := by
    intro x hx
    have h1 := ENNReal.ofReal_le_ofReal (hpoint_sq x hx)
    have hxy_cont : Continuous (fun y : E ↦ ‖f x - f y‖ ^ 2) :=
      (continuous_const.sub hf_cont).norm.pow 2
    have hxy_intOn : IntegrableOn (fun y : E ↦ ‖f x - f y‖ ^ 2) S volume :=
      hxy_cont.continuousOn.integrableOn_compact hs_comp
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hs_real_pos.le),
      ofReal_integral_eq_lintegral_ofReal hxy_intOn (ae_of_all _ fun _ ↦ sq_nonneg _),
      show ENNReal.ofReal ((volume.real S)⁻¹) = (volume S)⁻¹ by
        rw [measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hs_pos.ne' hs_lt.ne),
          ENNReal.ofReal_toReal hs_lt.ne]] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hs_meas (Eventually.of_forall fun y hy ↦ ?_)
    have h2 := ENNReal.ofReal_le_ofReal (hxy_bound x hx y hy)
    have ht_cont : Continuous (fun t : ℝ ↦ ‖fderiv ℝ f ((1 - t) • x + t • y)‖ ^ 2) :=
      (hfd_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).norm.pow 2
    have ht_intOn : IntegrableOn (fun t : ℝ ↦ ‖fderiv ℝ f ((1 - t) • x + t • y)‖ ^ 2)
        (Set.Ioc (0 : ℝ) 1) volume :=
      ht_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [ENNReal.ofReal_mul (sq_nonneg D), intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal ht_intOn (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← setLIntegral_congr Ioo_ae_eq_Ioc] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
    have hmem : (1 - t) • x + t • y ∈ S :=
      hs_conv hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp [H, Set.indicator_of_mem hmem]
  have h3_bound : ∫⁻ x in S, ∫⁻ y in S, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • x + t • y) ≤
      volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
    have hswap_y : ∫⁻ x in S, ∫⁻ y in S, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • x + t • y) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y) := by
      have hm1 : ∀ x, Measurable (fun p : E × ℝ ↦ H ((1 - p.2) • x + p.2 • p.1)) := fun x ↦
        hH_meas.comp (((measurable_const.sub measurable_snd).smul measurable_const).add
          (measurable_snd.smul measurable_fst))
      have hm2 : Measurable (fun p : E × ℝ ↦
          ∫⁻ y in S, H ((1 - p.2) • p.1 + p.2 • y)) :=
        Measurable.lintegral_prod_right' (ν := volume.restrict S)
          (f := fun q : (E × ℝ) × E ↦ H ((1 - q.1.2) • q.1.1 + q.1.2 • q.2))
          (hH_meas.comp (((measurable_const.sub (measurable_snd.comp measurable_fst)).smul
            (measurable_fst.comp measurable_fst)).add
            ((measurable_snd.comp measurable_fst).smul measurable_snd)))
      calc ∫⁻ x in S, ∫⁻ y in S, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • x + t • y)
          = ∫⁻ x in S, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ y in S, H ((1 - t) • x + t • y) := by
              refine setLIntegral_congr_fun hs_meas fun x _ ↦ ?_
              exact lintegral_lintegral_swap (hm1 x).aemeasurable
        _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y) :=
              lintegral_lintegral_swap hm2.aemeasurable
    rw [hswap_y]
    have hsplit_t : Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
      ext t
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ⟨h0, h1⟩
        rcases le_or_gt t (1 / 2 : ℝ) with h | h
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h, h1⟩
      · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
        · exact ⟨h0, lt_of_le_of_lt h (by norm_num)⟩
        · exact ⟨lt_trans (by norm_num) h, h1⟩
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
    rw [hsplit_t, lintegral_union measurableSet_Ioo hdisj]
    have hhalf1 : ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
        ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y) ≤
        ENNReal.ofReal (1 / 2) * (volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
          ∫⁻ w : E, H w) := by
      have hsub1 : ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
          ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y) ≤
          ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / 2),
            volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t ht ↦ ?_)
        have ht1m_pos : 0 < 1 - t := by linarith [ht.2]
        have hswap_xy : ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y) =
            ∫⁻ y in S, ∫⁻ x in S, H ((1 - t) • x + t • y) := by
          refine lintegral_lintegral_swap ?_
          exact (hH_meas.comp (((measurable_const.sub measurable_const).smul measurable_fst).add
            (measurable_const.smul measurable_snd))).aemeasurable
        rw [hswap_xy]
        have hrow : ∀ y ∈ S, ∫⁻ x in S, H ((1 - t) • x + t • y) ≤
            ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
          intro y _
          calc ∫⁻ x in S, H ((1 - t) • x + t • y)
              ≤ ∫⁻ x : E, H ((1 - t) • x + t • y) := setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (((1 - t) ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w :=
                lintegral_comp_smul_add_right hH_meas ht1m_pos (t • y)
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
                gcongr
                rw [inv_le_iff_one_le_mul₀ (pow_pos ht1m_pos _), ← mul_pow]
                exact one_le_pow₀ (by linarith [ht.2])
        calc ∫⁻ y in S, ∫⁻ x in S, H ((1 - t) • x + t • y)
            ≤ ∫⁻ _ in S, ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w :=
              setLIntegral_mono_ae' hs_meas (Eventually.of_forall hrow)
          _ = volume S * (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w) := by
              rw [setLIntegral_const, mul_comm]
          _ = volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
              ring
      refine hsub1.trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    have hhalf2 : ∫⁻ t in Set.Ioo (1 / 2 : ℝ) 1,
        ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y) ≤
        ENNReal.ofReal (1 / 2) * (volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
          ∫⁻ w : E, H w) := by
      have hsub2 : ∫⁻ t in Set.Ioo (1 / 2 : ℝ) 1,
          ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y) ≤
          ∫⁻ _ in Set.Ioo (1 / 2 : ℝ) 1,
            volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
        have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
        have hrow : ∀ x ∈ S, ∫⁻ y in S, H ((1 - t) • x + t • y) ≤
            ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
          intro x _
          have hrew : (fun y : E ↦ H ((1 - t) • x + t • y)) =
              fun y : E ↦ H (t • y + (1 - t) • x) := funext fun y ↦ by rw [add_comm]
          calc ∫⁻ y in S, H ((1 - t) • x + t • y)
              ≤ ∫⁻ y : E, H ((1 - t) • x + t • y) := setLIntegral_le_lintegral _ _
            _ = ∫⁻ y : E, H (t • y + (1 - t) • x) := by rw [hrew]
            _ = ENNReal.ofReal ((t ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w :=
                lintegral_comp_smul_add_right hH_meas ht_pos ((1 - t) • x)
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
                gcongr
                rw [inv_le_iff_one_le_mul₀ (pow_pos ht_pos _), ← mul_pow]
                exact one_le_pow₀ (by linarith [ht.1])
        calc ∫⁻ x in S, ∫⁻ y in S, H ((1 - t) • x + t • y)
            ≤ ∫⁻ _ in S, ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w :=
              setLIntegral_mono_ae' hs_meas (Eventually.of_forall hrow)
          _ = volume S * (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w) := by
              rw [setLIntegral_const, mul_comm]
          _ = volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
              ring
      refine hsub2.trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioo, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_comm]
    calc _ ≤ ENNReal.ofReal (1 / 2) * (volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
            ∫⁻ w : E, H w) +
          ENNReal.ofReal (1 / 2) * (volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
            ∫⁻ w : E, H w) := add_le_add hhalf1 hhalf2
      _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) *
            (volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w) := by ring
      _ = volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  calc ENNReal.ofReal (∫ x in S, ‖f x - m‖ ^ 2)
      = ∫⁻ x in S, ENNReal.ofReal (‖f x - m‖ ^ 2) := hlhs_enn
    _ ≤ ∫⁻ x in S, (volume S)⁻¹ * ENNReal.ofReal (D ^ 2) *
          ∫⁻ y in S, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • x + t • y) :=
        setLIntegral_mono_ae' hs_meas (Eventually.of_forall hle_pt_enn)
    _ = (volume S)⁻¹ * ENNReal.ofReal (D ^ 2) *
          ∫⁻ x in S, ∫⁻ y in S, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • x + t • y) := by
        rw [lintegral_const_mul']
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs_pos.ne') ENNReal.ofReal_ne_top
    _ ≤ (volume S)⁻¹ * ENNReal.ofReal (D ^ 2) *
          (volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w) := by
        gcongr
    _ = ENNReal.ofReal (D ^ 2) * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w := by
        have hinv : (volume S)⁻¹ * volume S = 1 := ENNReal.inv_mul_cancel hs_pos.ne' hs_lt.ne
        calc (volume S)⁻¹ * ENNReal.ofReal (D ^ 2) *
              (volume S * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w : E, H w)
            = ((volume S)⁻¹ * volume S) *
                (ENNReal.ofReal (D ^ 2) * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
                  ∫⁻ w : E, H w) := by ring
          _ = ENNReal.ofReal (D ^ 2) * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
                ∫⁻ w : E, H w := by rw [hinv, one_mul]
    _ = ENNReal.ofReal lhs_rhs := by
        rw [← hg_enn, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]

end ConvexPoincare

section LowDimAnnulusDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- In dimension $d = 0$, the annulus integral $\int_{R \le \|x\| \le 2R} f(x)\,dx$ vanishes for
every $R > 0$. -/
theorem cutoff_bochner_error_vanish_finrank_zero (hd : finrank ℝ E = 0)
    (f : E → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, f x = 0 := by
  have : Subsingleton E := finrank_zero_iff.mp hd
  have hemp : closedBall (0 : E) (2 * R) \ ball (0 : E) R = ∅ := by
    ext x
    simp [Subsingleton.elim x 0, hR]
  rw [hemp, setIntegral_empty]

private lemma integrable_cutoff_rhs_sq_ld {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume) :
    let G : E → ℝ := fun x ↦ 2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
      ‖∇ u x‖ ^ 2 / u x
    Continuous G ∧ Integrable (fun x : E ↦ (G x) ^ 2) volume := by
  intro G
  have hnorm_fd := (integrable_hessianFrobNormSq_u_and_norm_fderiv_grad hu hu_pos hint3 hint4).2
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hG_cont : Continuous G :=
    (((hgrad_cd.continuous_fderiv one_ne_zero).norm.const_mul 2).add
      (hu.continuous_laplacian.abs.const_mul 2)).add
      ((hgrad_cd.continuous.norm.pow 2).div hu.continuous fun x ↦ (hu_pos x).ne')
  refine ⟨hG_cont, ?_⟩
  have hdom : Integrable (fun x : E ↦
      12 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 + 12 * (Δ u x) ^ 2 +
        3 * (‖∇ u x‖ ^ 4 / (u x) ^ 2)) volume :=
    ((hnorm_fd.const_mul 12).add (hint1.const_mul 12)).add (hint3.const_mul 3)
  refine hdom.mono' (hG_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hpow4 : (‖∇ u x‖ ^ 2 / u x) ^ 2 = ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
    rw [div_pow, ← pow_mul]
  have hsq_abs : |Δ u x| ^ 2 = (Δ u x) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ - 2 * |Δ u x|),
    sq_nonneg (2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ - ‖∇ u x‖ ^ 2 / u x),
    sq_nonneg (2 * |Δ u x| - ‖∇ u x‖ ^ 2 / u x), hpow4, hsq_abs]

/-- In dimension $d = 1$, for $u \in C^2(E)$ positive satisfying `hint1, hint3, hint4`,
$$\frac{1}{R}\int_{R \le \|x\| \le 2R} G(x)\,\|\nabla u(x)\|\,dx \to 0 \qquad (R \to \infty).$$ -/
theorem cutoff_bochner_error_tendsto_zero_finrank_one (hd : finrank ℝ E = 1) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume) :
    let G : E → ℝ := fun x ↦ 2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
      ‖∇ u x‖ ^ 2 / u x
    Tendsto (fun R : ℝ ↦ (1 / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
      G x * ‖∇ u x‖) atTop (𝓝 0) := by
  intro G
  obtain ⟨hG_cont, hG2_int⟩ := integrable_cutoff_rhs_sq_ld hu hu_pos hint1 hint3 hint4
  have hfd_int := (integrable_hessianFrobNormSq_u_and_norm_fderiv_grad hu hu_pos hint3 hint4).2
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hgrad_diff : Differentiable ℝ (fun z : E ↦ ∇ u z) := hgrad_cd.differentiable one_ne_zero
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (finrank ℝ E) := ⟨0, by omega⟩
  let e₀ : E := b i₀
  have he₀_norm : ‖e₀‖ = 1 := b.norm_eq_one i₀
  let Ψ : ℝ ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.toSpanUnitSingleton e₀ he₀_norm).trans
      (LinearIsometryEquiv.ofTop E (ℝ ∙ e₀) (by
        rw [Submodule.span_singleton_eq_top_iff]
        intro v
        have hrepr := (b.sum_repr' v).symm
        have hcard : Fintype.card (Fin (finrank ℝ E)) = 1 := by simp [hd]
        have : Subsingleton (Fin (finrank ℝ E)) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
        have huniv : (Finset.univ : Finset (Fin (finrank ℝ E))) = {i₀} := by
          ext i; simp [Subsingleton.elim i i₀]
        rw [huniv, Finset.sum_singleton] at hrepr
        exact ⟨⟪b i₀, v⟫_ℝ, hrepr.symm⟩))
  have hΨ_apply : ∀ s : ℝ, Ψ s = s • e₀ := fun s ↦ rfl
  have hmp : MeasurePreserving Ψ volume volume := Ψ.measurePreserving
  have hemb : MeasurableEmbedding Ψ := Ψ.toHomeomorph.measurableEmbedding
  have hI_int : Integrable (fun s : ℝ ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) (s • e₀)‖ ^ 2) volume :=
    (hmp.integrable_comp_emb hemb).mpr hfd_int
  set I : ℝ := ∫ s : ℝ, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (s • e₀)‖ ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt_grad : ∀ x : E, ‖∇ u x‖ ≤ ‖∇ u 0‖ + √(‖x‖ * I) := by
    intro x
    let s := Ψ.symm x
    have hs_eq : s • e₀ = x := by simp [s, ← hΨ_apply]
    have hnorm_s : |s| = ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact Ψ.symm.norm_map x
    have hftc : ∫ τ in (0 : ℝ)..s, fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀) e₀ =
        ∇ u x - ∇ u 0 := by
      have hderiv : ∀ τ : ℝ, HasDerivAt (fun r : ℝ ↦ ∇ u (r • e₀))
          (fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀) e₀) τ := fun τ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ r • e₀) e₀ τ := by
          simpa using (hasDerivAt_id τ).smul_const e₀
        exact (hgrad_diff (τ • e₀)).hasFDerivAt.comp_hasDerivAt τ hlin
      have hcont : Continuous (fun τ : ℝ ↦ fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀) e₀) :=
        ((hgrad_cd.continuous_fderiv one_ne_zero).comp
          (continuous_id.smul continuous_const)).clm_apply continuous_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
        (hcont.intervalIntegrable 0 s)
      simpa [hs_eq] using h
    have hdiff_le : ‖∇ u x - ∇ u 0‖ ≤ √(‖x‖ * I) := by
      have hnorm_i : ‖∇ u x - ∇ u 0‖ ≤ ∫ τ in Set.uIoc (0 : ℝ) s,
          ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ := by
        rw [← hftc]
        calc ‖∫ τ in (0 : ℝ)..s, fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀) e₀‖
            ≤ ∫ τ in Set.uIoc (0 : ℝ) s, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀) e₀‖ :=
              intervalIntegral.norm_integral_le_integral_norm_uIoc
          _ ≤ ∫ τ in Set.uIoc (0 : ℝ) s, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc fun τ _ ↦ ?_
              · exact (((hgrad_cd.continuous_fderiv one_ne_zero).comp
                  (continuous_id.smul continuous_const)).clm_apply continuous_const).norm
                  |>.continuousOn.integrableOn_Icc.mono_set uIoc_subset_uIcc
              · exact ((hgrad_cd.continuous_fderiv one_ne_zero).comp
                  (continuous_id.smul continuous_const)).norm.continuousOn.integrableOn_Icc
                  |>.mono_set uIoc_subset_uIcc
              · simpa [he₀_norm] using
                  (fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)).le_opNorm e₀
      have hcs := (integrable_mul_of_sq_integrable (μ := volume.restrict (Set.uIoc (0 : ℝ) s))
        (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := fun τ : ℝ ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖)
        (fun _ ↦ zero_le_one) (fun _ ↦ norm_nonneg _)
        aestronglyMeasurable_const
        ((hgrad_cd.continuous_fderiv one_ne_zero).comp
          (continuous_id.smul continuous_const)).norm.aestronglyMeasurable
        (integrableOn_const (by simp [Real.volume_uIoc]))
        (hI_int.integrableOn)).2
      have hvol : ∫ _ in Set.uIoc (0 : ℝ) s, ((1 : ℝ) ^ 2) = ‖x‖ := by
        simp [measureReal_def, Real.volume_uIoc, hnorm_s]
      have hset_le : ∫ τ in Set.uIoc (0 : ℝ) s, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ ^ 2 ≤ I :=
        setIntegral_le_integral hI_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hsq_mono : √(∫ τ in Set.uIoc (0 : ℝ) s,
          ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ ^ 2) ≤ √I :=
        Real.sqrt_le_sqrt hset_le
      have hcs' : ∫ τ in Set.uIoc (0 : ℝ) s, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ ≤
          √‖x‖ * √I := by
        have := hcs
        rw [hvol] at this
        calc ∫ τ in Set.uIoc (0 : ℝ) s, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖
            = ∫ τ in Set.uIoc (0 : ℝ) s, 1 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ := by simp
          _ ≤ √‖x‖ * √(∫ τ in Set.uIoc (0 : ℝ) s,
              ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ ^ 2) := this
          _ ≤ √‖x‖ * √I := mul_le_mul_of_nonneg_left hsq_mono (Real.sqrt_nonneg _)
      calc ‖∇ u x - ∇ u 0‖
          ≤ ∫ τ in Set.uIoc (0 : ℝ) s, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (τ • e₀)‖ := hnorm_i
        _ ≤ √‖x‖ * √I := hcs'
        _ = √(‖x‖ * I) := (Real.sqrt_mul (norm_nonneg x) I).symm
    calc ‖∇ u x‖ = ‖∇ u 0 + (∇ u x - ∇ u 0)‖ := by congr 1; abel
      _ ≤ ‖∇ u 0‖ + ‖∇ u x - ∇ u 0‖ := norm_add_le _ _
      _ ≤ ‖∇ u 0‖ + √(‖x‖ * I) := add_le_add le_rfl hdiff_le
  set C₁ : ℝ := 8 * ‖∇ u 0‖ ^ 2 + 16 * I
  have hmain_bound : ∀ R : ℝ, 1 ≤ R →
      (1 / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, G x * ‖∇ u x‖ ≤
        √C₁ * √(∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, (G x) ^ 2) := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    set A : Set E := closedBall (0 : E) (2 * R) \ ball (0 : E) R
    have hA_meas : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
    have hA_comp : IsCompact (closedBall (0 : E) (2 * R)) := isCompact_closedBall 0 (2 * R)
    have hG2_A : IntegrableOn (fun x : E ↦ (G x) ^ 2) A volume := hG2_int.integrableOn
    have hgrad2_A : IntegrableOn (fun x : E ↦ ‖∇ u x‖ ^ 2) A volume :=
      ((hgrad_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact hA_comp).mono_set
        Set.sdiff_subset
    have hcs := (integrable_mul_of_sq_integrable (μ := volume.restrict A)
      (f := G) (g := fun x : E ↦ ‖∇ u x‖)
      (fun x ↦ by
        dsimp only [G]
        exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
          (mul_nonneg zero_le_two (abs_nonneg _))) (div_nonneg (sq_nonneg _) (hu_pos x).le))
      (fun _ ↦ norm_nonneg _)
      hG_cont.aestronglyMeasurable hgrad_cd.continuous.norm.aestronglyMeasurable
      hG2_A hgrad2_A).2
    have hbox_eq : Ψ.symm ⁻¹' Set.Icc (-(2 * R)) (2 * R) = closedBall (0 : E) (2 * R) := by
      ext x
      have hnx : |Ψ.symm x| = ‖x‖ := by rw [← Real.norm_eq_abs]; exact Ψ.symm.norm_map x
      simp only [Set.mem_preimage, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right, ← abs_le,
        hnx]
    have hbox_meas : volume (closedBall (0 : E) (2 * R)) = ENNReal.ofReal (4 * R) := by
      rw [← hbox_eq, Ψ.symm.measurePreserving.measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      congr 1; ring
    have hvol_A : volume.real A ≤ 4 * R := by
      have h1 : volume.real A ≤ volume.real (closedBall (0 : E) (2 * R)) :=
        measureReal_mono Set.sdiff_subset measure_closedBall_lt_top.ne
      simp_rw [measureReal_def] at h1
      rw [hbox_meas, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hgrad2_bd : ∫ x in A, ‖∇ u x‖ ^ 2 ≤ R ^ 2 * C₁ := by
      have hpt : ∀ x ∈ A, ‖∇ u x‖ ^ 2 ≤ 2 * ‖∇ u 0‖ ^ 2 + 4 * R * I := by
        intro x hx
        have hx_le : ‖x‖ ≤ 2 * R := by
          simpa [A, Metric.mem_closedBall, dist_zero_right] using hx.1
        have h1 : ‖∇ u x‖ ≤ ‖∇ u 0‖ + √(2 * R * I) :=
          (hpt_grad x).trans (add_le_add le_rfl
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hx_le hI_nn)))
        have h2 : ‖∇ u x‖ ^ 2 ≤ (‖∇ u 0‖ + √(2 * R * I)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hsq_rt : √(2 * R * I) ^ 2 = 2 * R * I := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (‖∇ u 0‖ - √(2 * R * I)), hsq_rt]
      calc ∫ x in A, ‖∇ u x‖ ^ 2
          ≤ ∫ _ in A, (2 * ‖∇ u 0‖ ^ 2 + 4 * R * I) :=
            setIntegral_mono_on hgrad2_A (integrableOn_const
              ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne)
              hA_meas hpt
        _ = volume.real A * (2 * ‖∇ u 0‖ ^ 2 + 4 * R * I) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ (4 * R) * (2 * ‖∇ u 0‖ ^ 2 + 4 * R * I) :=
            mul_le_mul_of_nonneg_right hvol_A (by positivity)
        _ = 8 * R * ‖∇ u 0‖ ^ 2 + 16 * R ^ 2 * I := by ring
        _ ≤ 8 * R ^ 2 * ‖∇ u 0‖ ^ 2 + 16 * R ^ 2 * I := by
            have hrr : R ≤ R ^ 2 := by nlinarith
            nlinarith [sq_nonneg ‖∇ u 0‖]
        _ = R ^ 2 * C₁ := by dsimp only [C₁]; ring
    have hsqrt_grad2 : √(∫ x in A, ‖∇ u x‖ ^ 2) ≤ R * √C₁ := by
      calc √(∫ x in A, ‖∇ u x‖ ^ 2) ≤ √(R ^ 2 * C₁) := Real.sqrt_le_sqrt hgrad2_bd
        _ = R * √C₁ := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_pos.le]
    have hcs_nn : 0 ≤ √(∫ x in A, (G x) ^ 2) := Real.sqrt_nonneg _
    calc (1 / R) * ∫ x in A, G x * ‖∇ u x‖
        ≤ (1 / R) * (√(∫ x in A, (G x) ^ 2) * √(∫ x in A, ‖∇ u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (1 / R) * (√(∫ x in A, (G x) ^ 2) * (R * √C₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_grad2 hcs_nn) (by positivity)
      _ = √C₁ * √(∫ x in A, (G x) ^ 2) := by
          field_simp [hR_pos.ne']
  have htend_rhs : Tendsto (fun R : ℝ ↦ √C₁ * √(∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
      (G x) ^ 2)) atTop (𝓝 0) := by
    have hG2_zero := tendsto_setIntegral_annulus_zero hG2_int (fun _ ↦ sq_nonneg _)
    have hsqrt_zero : Tendsto (fun R : ℝ ↦ √(∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
        (G x) ^ 2)) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hG2_zero
    simpa using hsqrt_zero.const_mul (√C₁)
  refine squeeze_zero' ?_ ?_ htend_rhs
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have _hR_pos : 0 < R := by linarith
    refine mul_nonneg (by positivity) (setIntegral_nonneg
      (measurableSet_closedBall.diff measurableSet_ball) fun x _ ↦
        mul_nonneg (by
          dsimp only [G]
          exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
            (mul_nonneg zero_le_two (abs_nonneg _))) (div_nonneg (sq_nonneg _) (hu_pos x).le))
          (norm_nonneg _))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact hmain_bound R hR

private lemma dyadic_harmonic_diverges (c : ℝ) (hc : 0 < c) (K₀ : ℕ) (B : ℝ) :
    ∃ N : ℕ, K₀ ≤ N ∧ B < ∑ k ∈ Finset.Ico K₀ N, c / ((k : ℝ) + 1) := by
  let N₀ := max K₀ 1
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * max B 0 / c + 1)
  refine ⟨N₀ * 2 ^ m, (le_max_left K₀ 1).trans (Nat.le_mul_of_pos_right N₀ (by positivity)), ?_⟩
  have hsub : ∑ k ∈ Finset.Ico N₀ (N₀ * 2 ^ m), c / ((k : ℝ) + 1) ≤
      ∑ k ∈ Finset.Ico K₀ (N₀ * 2 ^ m), c / ((k : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (le_max_left K₀ 1) le_rfl) (fun _ _ _ ↦ by positivity)
  have hblock : ∀ j : ℕ,
      c / 2 ≤ ∑ k ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), c / ((k : ℝ) + 1) := by
    intro j
    have hcard : (Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1))).card = N₀ * 2 ^ j := by
      rw [Nat.card_Ico]
      ring_nf
      omega
    have hterm : ∀ k ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)),
        c / ((N₀ : ℝ) * 2 ^ (j + 1)) ≤ c / ((k : ℝ) + 1) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_le : (k : ℝ) + 1 ≤ (N₀ : ℝ) * 2 ^ (j + 1) := by
        exact_mod_cast hk.2
      exact div_le_div_of_nonneg_left hc.le (by positivity) hk_le
    calc c / 2 = ((N₀ * 2 ^ j : ℕ) : ℝ) * (c / ((N₀ : ℝ) * 2 ^ (j + 1))) := by
          push_cast; field_simp [(by positivity : (N₀ : ℝ) ≠ 0)]; ring
      _ = ∑ _ ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)),
            (c / ((N₀ : ℝ) * 2 ^ (j + 1))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), c / ((k : ℝ) + 1) :=
          Finset.sum_le_sum hterm
  have hblocks_eq : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        ∑ k ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), c / ((k : ℝ) + 1) =
      ∑ k ∈ Finset.Ico N₀ (N₀ * 2 ^ n), c / ((k : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih,
        Finset.sum_Ico_consecutive _ (Nat.le_mul_of_pos_right N₀ (by positivity))
          (Nat.mul_le_mul_left N₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))]
  have hsum_m : (m : ℝ) * (c / 2) ≤ ∑ k ∈ Finset.Ico N₀ (N₀ * 2 ^ m), c / ((k : ℝ) + 1) := by
    rw [← hblocks_eq m]
    calc (m : ℝ) * (c / 2) = ∑ _ ∈ Finset.range m, (c / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m,
            ∑ k ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), c / ((k : ℝ) + 1) :=
          Finset.sum_le_sum fun j _ ↦ hblock j
  have hB_lt : B < (m : ℝ) * (c / 2) := by
    have h1 : 2 * max B 0 / c < m := by linarith
    have h2 : max B 0 < (m : ℝ) * (c / 2) := by
      calc max B 0 = (2 * max B 0 / c) * (c / 2) := by field_simp [hc.ne']
        _ < (m : ℝ) * (c / 2) := mul_lt_mul_of_pos_right h1 (by positivity)
    exact lt_of_le_of_lt (le_max_left B 0) h2
  linarith

/-- In dimension $d = 2$, for $u \in C^2(E)$ positive satisfying `hint1, hint3, hint4`, for
every $K_0 \in \mathbb{N}$ and $\varepsilon > 0$ there exists $k \ge K_0$ such that at
$R = 2^k$ the $C^2$ annulus cutoff error satisfies
$$\frac{1}{2^k}\int_{2^k \le \|x\| \le 2^{k+1}} G(x)\,\|\nabla u(x)\|\,dx < \varepsilon.$$ -/
theorem cutoff_bochner_error_exists_lt_finrank_two (hd : finrank ℝ E = 2) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume)
    {ε : ℝ} (hε : 0 < ε) (K₀ : ℕ) :
    let G : E → ℝ := fun x ↦ 2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
      ‖∇ u x‖ ^ 2 / u x
    ∃ k : ℕ, K₀ ≤ k ∧
      (1 / ((2 : ℝ) ^ k)) *
        ∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
          G x * ‖∇ u x‖ < ε := by
  intro G
  obtain ⟨hG_cont, hG2_int⟩ := integrable_cutoff_rhs_sq_ld hu hu_pos hint1 hint3 hint4
  have hfd_int := (integrable_hessianFrobNormSq_u_and_norm_fderiv_grad hu hu_pos hint3 hint4).2
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  set I_g : ℝ := ∫ x : E, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ ↦ sq_nonneg _
  set I_G2 : ℝ := ∫ x : E, (G x) ^ 2
  let b := stdOrthonormalBasis ℝ E
  let σ : Bool → ℝ := fun fl ↦ if fl then 1 else -1
  have hσ_sq : ∀ fl : Bool, (σ fl) ^ 2 = 1 := fun fl ↦ by cases fl <;> simp [σ]
  have hσ_abs : ∀ fl : Bool, |σ fl| = 1 := fun fl ↦ by cases fl <;> simp [σ]
  let S : Fin (finrank ℝ E) × Bool → Set E := fun p ↦
    closedBall (0 : E) 2 ∩ {z : E | 1 / √2 ≤ σ p.2 * ⟪b p.1, z⟫_ℝ}
  let c : Fin (finrank ℝ E) × Bool → E := fun p ↦ (σ p.2 * (4 / 5 : ℝ)) • b p.1
  let B : Fin (finrank ℝ E) × Bool → Set E := fun p ↦ closedBall (c p) (1 / 20)
  have hsqrt2_lt : 1 / √2 < 3 / 4 := by
    have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmul : 4 < 3 * √2 := by nlinarith
    rw [div_lt_div_iff₀ h2pos (by norm_num)]
    linarith
  have hS_comp : ∀ p, IsCompact (S p) := fun p ↦ by
    refine (isCompact_closedBall (0 : E) 2).inter_right ?_
    exact isClosed_le continuous_const
      (continuous_const.mul ((innerSL ℝ (b p.1)).continuous))
  have hS_conv : ∀ p, Convex ℝ (S p) := fun p ↦ by
    refine (convex_closedBall (0 : E) 2).inter ?_
    intro x hx y hy a b' ha hb' hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, mul_add]
    nlinarith
  have hB_sub : ∀ p, B p ⊆ S p := fun p z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hc_norm : ‖c p‖ = 4 / 5 := by
      simp [c, norm_smul, Real.norm_eq_abs, hσ_abs, b.norm_eq_one]
    have hz_norm : ‖z‖ ≤ 17 / 20 := by
      calc ‖z‖ = ‖c p + (z - c p)‖ := by simp
        _ ≤ ‖c p‖ + ‖z - c p‖ := norm_add_le _ _
        _ ≤ 4 / 5 + 1 / 20 := add_le_add hc_norm.le hz
        _ = 17 / 20 := by norm_num
    have hinner_c : σ p.2 * ⟪b p.1, c p⟫_ℝ = 4 / 5 := by
      simp only [c, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one,
        one_pow, mul_one]
      calc σ p.2 * (σ p.2 * (4 / 5)) = (σ p.2) ^ 2 * (4 / 5) := by ring
        _ = 4 / 5 := by rw [hσ_sq, one_mul]
    have hinner_err : |σ p.2 * ⟪b p.1, z - c p⟫_ℝ| ≤ 1 / 20 := by
      rw [abs_mul, hσ_abs, one_mul]
      calc |⟪b p.1, z - c p⟫_ℝ| ≤ ‖b p.1‖ * ‖z - c p‖ := abs_real_inner_le_norm _ _
        _ = ‖z - c p‖ := by rw [b.norm_eq_one, one_mul]
        _ ≤ 1 / 20 := hz
    have hinner_z : 3 / 4 ≤ σ p.2 * ⟪b p.1, z⟫_ℝ := by
      have hsplit : σ p.2 * ⟪b p.1, z⟫_ℝ =
          σ p.2 * ⟪b p.1, c p⟫_ℝ + σ p.2 * ⟪b p.1, z - c p⟫_ℝ := by
        rw [← mul_add, ← inner_add_right]
        simp
      linarith [neg_abs_le (σ p.2 * ⟪b p.1, z - c p⟫_ℝ)]
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using (hz_norm.trans (by norm_num)),
      hsqrt2_lt.le.trans hinner_z⟩
  have h2B_sub : ∀ p, (2 : ℝ) • B p ⊆ S p := by
    intro p y hy
    rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
    have hzS := hB_sub p hz
    have hz_ball := hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
    have hc_norm : ‖c p‖ = 4 / 5 := by
      simp [c, norm_smul, Real.norm_eq_abs, hσ_abs, b.norm_eq_one]
    have hz_norm : ‖z‖ ≤ 17 / 20 := by
      calc ‖z‖ = ‖c p + (z - c p)‖ := by simp
        _ ≤ ‖c p‖ + ‖z - c p‖ := norm_add_le _ _
        _ ≤ 4 / 5 + 1 / 20 := add_le_add hc_norm.le hz_ball
        _ = 17 / 20 := by norm_num
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (zero_lt_two (α := ℝ))]
      linarith [hz_norm]
    · simp only [Set.mem_ofPred_eq, real_inner_smul_right]
      have hpos2 : 0 ≤ σ p.2 * ⟪b p.1, z⟫_ℝ :=
        (by positivity : (0 : ℝ) ≤ 1 / √2).trans hzS.2
      rw [mul_left_comm]
      exact (hzS.2).trans (le_mul_of_one_le_left hpos2 one_le_two)
  have hB_pos : ∀ p, 0 < volume (B p) := fun p ↦
    (Metric.measure_ball_pos volume (c p) (by norm_num)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hS_pos : ∀ p, 0 < volume (S p) := fun p ↦ (hB_pos p).trans_le (measure_mono (hB_sub p))
  have hB_lt : ∀ p, volume (B p) < ⊤ := fun _ ↦ measure_closedBall_lt_top
  have hB_real_pos : ∀ p, 0 < volume.real (B p) := fun p ↦ by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hB_pos p).ne' (hB_lt p).ne
  have hS_lt : ∀ p, volume (S p) < ⊤ := fun p ↦ (hS_comp p).measure_lt_top
  have hS_real_pos : ∀ p, 0 < volume.real (S p) := fun p ↦ by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hS_pos p).ne' (hS_lt p).ne
  have hS_ann : ∀ p z, z ∈ S p → 1 / √2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
    intro p z hz
    have hnorm2 : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hnorm_lo : 1 / √2 ≤ ‖z‖ := by
      have h1 : σ p.2 * ⟪b p.1, z⟫_ℝ ≤ |⟪b p.1, z⟫_ℝ| := by
        rw [← one_mul |⟪b p.1, z⟫_ℝ|, ← hσ_abs p.2, ← abs_mul]
        exact le_abs_self _
      have h2 : |⟪b p.1, z⟫_ℝ| ≤ ‖z‖ := by
        simpa [b.norm_eq_one] using abs_real_inner_le_norm (b p.1) z
      exact (h1.trans h2).trans' hz.2
    exact ⟨hnorm_lo, hnorm2⟩
  let Dset : ℕ → Set E := fun j ↦
    closedBall (0 : E) ((2 : ℝ) ^ (j + 2)) \ ball (0 : E) ((2 : ℝ) ^ j / √2)
  have hDset_meas : ∀ j, MeasurableSet (Dset j) := fun _ ↦
    measurableSet_closedBall.diff measurableSet_ball
  have hS_sub_D : ∀ p j, ((2 : ℝ) ^ j) • S p ⊆ Dset j := by
    intro p j x hx
    rcases Set.mem_smul_set.mp hx with ⟨z, hz, rfl⟩
    obtain ⟨hlo, hhi⟩ := hS_ann p z hz
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    simp only [Dset, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      not_lt, norm_smul, Real.norm_eq_abs, abs_of_pos h2j_pos]
    refine ⟨?_, ?_⟩
    · calc (2 : ℝ) ^ j * ‖z‖ ≤ (2 : ℝ) ^ j * 2 := by gcongr
        _ ≤ (2 : ℝ) ^ (j + 2) := by rw [pow_add]; nlinarith
    · calc (2 : ℝ) ^ j / √2 = (2 : ℝ) ^ j * (1 / √2) := by ring
        _ ≤ (2 : ℝ) ^ j * ‖z‖ := by gcongr
  have hS_succ_sub_D : ∀ p j, ((2 : ℝ) ^ (j + 1)) • S p ⊆ Dset j := by
    intro p j x hx
    rcases Set.mem_smul_set.mp hx with ⟨z, hz, rfl⟩
    obtain ⟨hlo, hhi⟩ := hS_ann p z hz
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    simp only [Dset, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      not_lt, norm_smul, Real.norm_eq_abs, abs_of_pos h2j1_pos]
    refine ⟨?_, ?_⟩
    · calc (2 : ℝ) ^ (j + 1) * ‖z‖ ≤ (2 : ℝ) ^ (j + 1) * 2 := by gcongr
        _ = (2 : ℝ) ^ (j + 2) := by ring
    · have h2j : (2 : ℝ) ^ j / √2 ≤ (2 : ℝ) ^ (j + 1) * (1 / √2) := by
        calc (2 : ℝ) ^ j / √2 = (2 : ℝ) ^ j * 1 * (1 / √2) := by ring
          _ ≤ (2 : ℝ) ^ j * 2 * (1 / √2) := by gcongr; norm_num
          _ = (2 : ℝ) ^ (j + 1) * (1 / √2) := by rw [pow_succ]
      calc (2 : ℝ) ^ j / √2 ≤ (2 : ℝ) ^ (j + 1) * (1 / √2) := h2j
        _ ≤ (2 : ℝ) ^ (j + 1) * ‖z‖ := by gcongr
  have hcov : ∀ (k : ℕ) (x : E),
      x ∈ closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k) →
        ∃ p, x ∈ ((2 : ℝ) ^ k) • S p := by
    intro k x hx
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let z : E := ((2 : ℝ) ^ k)⁻¹ • x
    have hx_le : ‖x‖ ≤ 2 * (2 : ℝ) ^ k := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx_ge : (2 : ℝ) ^ k ≤ ‖x‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2
    have hz_norm : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
      simp only [z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2k_pos)]
      refine ⟨(one_le_inv_mul₀ h2k_pos).mpr (by linarith), ?_⟩
      rw [inv_mul_le_iff₀ h2k_pos]
      linarith
    have hsum_ge : 1 ≤ ∑ i : Fin (finrank ℝ E), ⟪b i, z⟫_ℝ ^ 2 := by
      have hrepr := b.sum_sq_norm_inner_right z
      have h1 : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith [hz_norm.1]
      calc (1 : ℝ) ≤ ‖z‖ ^ 2 := h1
        _ = ∑ i : Fin (finrank ℝ E), ‖⟪b i, z⟫_ℝ‖ ^ 2 := hrepr.symm
        _ = ∑ i : Fin (finrank ℝ E), ⟪b i, z⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
    have hex_i : ∃ i : Fin (finrank ℝ E), 1 / 2 ≤ ⟪b i, z⟫_ℝ ^ 2 := by
      by_contra hnot
      push Not at hnot
      have hsum_lt : ∑ i : Fin (finrank ℝ E), ⟪b i, z⟫_ℝ ^ 2 < 1 := by
        calc ∑ i : Fin (finrank ℝ E), ⟪b i, z⟫_ℝ ^ 2
            < ∑ _ : Fin (finrank ℝ E), (1 / 2 : ℝ) := by
              refine Finset.sum_lt_sum_of_nonempty ?_ fun i _ ↦ hnot i
              rw [Finset.univ_nonempty_iff]
              exact ⟨⟨0, by omega⟩⟩
          _ = 1 := by simp [hd]
      linarith
    obtain ⟨i, hi⟩ := hex_i
    let fl : Bool := decide (0 ≤ ⟪b i, z⟫_ℝ)
    have hfl_ge : 1 / √2 ≤ σ fl * ⟪b i, z⟫_ℝ := by
      have hpos_prod : 0 ≤ σ fl * ⟪b i, z⟫_ℝ := by
        by_cases h : 0 ≤ ⟪b i, z⟫_ℝ
        · simp [fl, σ, h]
        · have _hneg : ⟪b i, z⟫_ℝ < 0 := lt_of_not_ge h
          simp only [fl, decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte, σ]
          linarith
      have hsq_ge : (1 / √2) ^ 2 ≤ (σ fl * ⟪b i, z⟫_ℝ) ^ 2 := by
        rw [mul_pow, hσ_sq, one_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        exact hi
      nlinarith [show (0 : ℝ) ≤ 1 / √2 by positivity]
    refine ⟨(i, fl), Set.mem_smul_set.mpr ⟨z, ?_, ?_⟩⟩
    · refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm.2, hfl_ge⟩
    · simp [z, smul_smul]
  have hoverlap_D : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 ≤ 3 * I_g := by
    intro N
    have hsub_int : ∀ j,
        ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 =
          ∫ x : E, (Dset j).indicator (fun w : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) w‖ ^ 2) x :=
      fun j ↦ (integral_indicator (hDset_meas j)).symm
    simp_rw [hsub_int]
    have hint_j : ∀ j ∈ Finset.range N, Integrable
        ((Dset j).indicator (fun w : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) w‖ ^ 2)) volume :=
      fun j _ ↦ hfd_int.indicator (hDset_meas j)
    rw [← integral_finsetSum _ hint_j]
    refine (integral_mono (integrable_finsetSum _ hint_j) (hfd_int.const_mul 3) fun x ↦
      ?_).trans_eq (integral_const_mul 3 _)
    classical
    let F_x := (Finset.range N).filter (fun j ↦ x ∈ Dset j)
    have hcard_le : F_x.card ≤ 3 := by
      by_cases hne : F_x.Nonempty
      · obtain ⟨j₀, hj₀, hj₀_min⟩ := F_x.exists_min_image id hne
        have hsub_rng : F_x ⊆ Finset.Ico j₀ (j₀ + 3) := by
          intro j hj
          rw [Finset.mem_Ico]
          refine ⟨hj₀_min j hj, ?_⟩
          by_contra! hge
          have hj₀' : j₀ ∈ (Finset.range N).filter (fun j ↦ x ∈ Dset j) := hj₀
          have hj' : j ∈ (Finset.range N).filter (fun j ↦ x ∈ Dset j) := hj
          have hx0 : x ∈ Dset j₀ := (Finset.mem_filter.mp hj₀').2
          have hxj : x ∈ Dset j := (Finset.mem_filter.mp hj').2
          have hx_le : ‖x‖ ≤ (2 : ℝ) ^ (j₀ + 2) := by
            simpa [Dset, Metric.mem_closedBall, dist_zero_right] using hx0.1
          have hx_ge : (2 : ℝ) ^ j / √2 ≤ ‖x‖ := by
            simpa [Dset, Metric.mem_ball, dist_zero_right] using hxj.2
          have h2_ge : (2 : ℝ) ^ (j₀ + 3) ≤ (2 : ℝ) ^ j :=
            pow_le_pow_right₀ one_le_two hge
          have hsqrt2_lt2 : √2 < 2 := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
          have hgap : (2 : ℝ) ^ (j₀ + 2) < (2 : ℝ) ^ (j₀ + 3) / √2 := by
            rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), pow_succ (2 : ℝ) (j₀ + 2)]
            exact mul_lt_mul_of_pos_left hsqrt2_lt2 (by positivity)
          have hgap2 : (2 : ℝ) ^ (j₀ + 3) / √2 ≤ (2 : ℝ) ^ j / √2 :=
            div_le_div_of_nonneg_right h2_ge (Real.sqrt_nonneg _)
          linarith
        exact (Finset.card_le_card hsub_rng).trans (by simp [Nat.card_Ico])
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hsum_eq : ∑ j ∈ Finset.range N,
        (Dset j).indicator (fun w : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) w‖ ^ 2) x =
        (F_x.card : ℝ) * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
      calc ∑ j ∈ Finset.range N,
            (Dset j).indicator (fun w : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) w‖ ^ 2) x
          = ∑ j ∈ Finset.range N,
              if x ∈ Dset j then ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 else 0 := by
            simp_rw [Set.indicator_apply]
        _ = ∑ _ ∈ F_x, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
            rw [← Finset.sum_filter (p := fun j ↦ x ∈ Dset j)]
        _ = (F_x.card : ℝ) * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hcard_r : (F_x.card : ℝ) ≤ 3 := by exact_mod_cast hcard_le
    exact mul_le_mul_of_nonneg_right hcard_r (sq_nonneg _)
  let m : (Fin (finrank ℝ E) × Bool) → ℕ → E := fun p k ↦
    (volume.real (S p))⁻¹ • ∫ z in S p, ∇ u (((2 : ℝ) ^ k) • z)
  have hpoinc : ∀ p k, ∫ z in S p, ‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ ^ 2 ≤
      64 * ∫ x in Dset k, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
    intro p k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hf_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u (((2 : ℝ) ^ k) • z)) :=
      hgrad_cd.comp (contDiff_const_smul ((2 : ℝ) ^ k : ℝ))
    have hpo := poincare_convex (hS_comp p) (hS_conv p) (hS_pos p)
      (fun x hx y hy ↦ by
        have hx2 := (hS_ann p x hx).2
        have hy2 := (hS_ann p y hy).2
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ 4 := by linarith) hf_cd
    have hfd_scale : ∀ z : E, ‖fderiv ℝ (fun w : E ↦ ∇ u (((2 : ℝ) ^ k) • w)) z‖ ^ 2 =
        ((2 : ℝ) ^ k) ^ 2 * ‖fderiv ℝ (fun w : E ↦ ∇ u w) (((2 : ℝ) ^ k) • z)‖ ^ 2 := by
      intro z
      have hfd_eq : fderiv ℝ (fun w : E ↦ ∇ u (((2 : ℝ) ^ k) • w)) z =
          ((2 : ℝ) ^ k) • fderiv ℝ (fun w : E ↦ ∇ u w) (((2 : ℝ) ^ k) • z) := by
        simpa using (fderiv_comp_smul (f := fun w : E ↦ ∇ u w) ((2 : ℝ) ^ k) (x := z))
      rw [hfd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h2k_pos, mul_pow]
    simp_rw [hfd_scale] at hpo
    have hconst_out : ∫ w in S p, ((2 : ℝ) ^ k) ^ 2 *
          ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ k) • w)‖ ^ 2 =
        ((2 : ℝ) ^ k) ^ 2 * ∫ w in S p,
          ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ k) • w)‖ ^ 2 := integral_const_mul _ _
    have hchg : ∫ w in S p, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ k) • w)‖ ^ 2 =
        (((2 : ℝ) ^ k) ^ 2)⁻¹ * ∫ x in ((2 : ℝ) ^ k) • S p,
          ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
      rw [Measure.setIntegral_comp_smul_of_pos volume
        (fun x ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) (S p) h2k_pos, hd, smul_eq_mul]
    rw [hconst_out, hchg, hd] at hpo
    have hcoeff : (4 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (((2 : ℝ) ^ k) ^ 2 *
          ((((2 : ℝ) ^ k) ^ 2)⁻¹ *
            ∫ x in ((2 : ℝ) ^ k) • S p, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2)) =
        64 * ∫ x in ((2 : ℝ) ^ k) • S p, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
      have hne : ((2 : ℝ) ^ k) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hcoeff] at hpo
    refine hpo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact setIntegral_mono_set hfd_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (hS_sub_D p k))
  have hm_step : ∀ p j, ‖m p (j + 1) - m p j‖ ^ 2 ≤
      (160 / volume.real (B p)) * ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
    intro p j
    have hpt : ∀ z ∈ B p, ‖m p (j + 1) - m p j‖ ^ 2 ≤
        2 * ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ ^ 2 +
          2 * ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖ ^ 2 := by
      intro z _
      have htri : ‖m p (j + 1) - m p j‖ ≤
          ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ +
            ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖ := by
        calc ‖m p (j + 1) - m p j‖
            = ‖(∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j) -
                (∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1))‖ := by
              congr 1; abel
          _ ≤ ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖ +
                ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have hsq : ‖m p (j + 1) - m p j‖ ^ 2 ≤
          (‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ +
            ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ -
        ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖)]
    have hB_meas : MeasurableSet (B p) := measurableSet_closedBall
    have hint1_B : IntegrableOn
        (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ ^ 2) (B p) volume :=
      (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
        |>.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    have hint2_B : IntegrableOn
        (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖ ^ 2) (B p) volume :=
      (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
        |>.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    have hint_lhs := setIntegral_mono_on (integrableOn_const (hB_lt p).ne)
      ((hint1_B.const_mul 2).add (hint2_B.const_mul 2)) hB_meas hpt
    rw [setIntegral_const, smul_eq_mul,
      integral_add' (hint1_B.const_mul 2) (hint2_B.const_mul 2),
      integral_const_mul, integral_const_mul] at hint_lhs
    have hterm1 : ∫ z in B p, ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ ^ 2 ≤
        64 * ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
      have hint_S1 : IntegrableOn
          (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ ^ 2) (S p) volume :=
        (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
          |>.continuousOn).integrableOn_compact (hS_comp p)
      have hm1 := setIntegral_mono_set hint_S1 (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (hB_sub p))
      have hp1 : ∫ z in S p, ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p (j + 1)‖ ^ 2 ≤
          64 * ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
        have hf_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u (((2 : ℝ) ^ (j + 1)) • z)) :=
          hgrad_cd.comp (contDiff_const_smul ((2 : ℝ) ^ (j + 1) : ℝ))
        have hpo := poincare_convex (hS_comp p) (hS_conv p) (hS_pos p)
          (fun x hx y hy ↦ by
            have hx2 := (hS_ann p x hx).2
            have hy2 := (hS_ann p y hy).2
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ 4 := by linarith) hf_cd
        have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        have hfd_scale : ∀ z : E,
            ‖fderiv ℝ (fun w : E ↦ ∇ u (((2 : ℝ) ^ (j + 1)) • w)) z‖ ^ 2 =
            ((2 : ℝ) ^ (j + 1)) ^ 2 *
              ‖fderiv ℝ (fun w : E ↦ ∇ u w) (((2 : ℝ) ^ (j + 1)) • z)‖ ^ 2 := by
          intro z
          have hfd_eq : fderiv ℝ (fun w : E ↦ ∇ u (((2 : ℝ) ^ (j + 1)) • w)) z =
              ((2 : ℝ) ^ (j + 1)) •
                fderiv ℝ (fun w : E ↦ ∇ u w) (((2 : ℝ) ^ (j + 1)) • z) := by
            simpa using (fderiv_comp_smul (f := fun w : E ↦ ∇ u w) ((2 : ℝ) ^ (j + 1)) (x := z))
          rw [hfd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h2j1_pos, mul_pow]
        simp_rw [hfd_scale] at hpo
        have hconst_out : ∫ w in S p, ((2 : ℝ) ^ (j + 1)) ^ 2 *
              ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ (j + 1)) • w)‖ ^ 2 =
            ((2 : ℝ) ^ (j + 1)) ^ 2 * ∫ w in S p,
              ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ (j + 1)) • w)‖ ^ 2 :=
          integral_const_mul _ _
        have hchg : ∫ w in S p, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ (j + 1)) • w)‖ ^ 2 =
            (((2 : ℝ) ^ (j + 1)) ^ 2)⁻¹ * ∫ x in ((2 : ℝ) ^ (j + 1)) • S p,
              ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
          rw [Measure.setIntegral_comp_smul_of_pos volume
            (fun x ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) (S p) h2j1_pos, hd, smul_eq_mul]
        rw [hconst_out, hchg, hd] at hpo
        have hcoeff : (4 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (((2 : ℝ) ^ (j + 1)) ^ 2 *
              ((((2 : ℝ) ^ (j + 1)) ^ 2)⁻¹ *
                ∫ x in ((2 : ℝ) ^ (j + 1)) • S p, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2)) =
            64 * ∫ x in ((2 : ℝ) ^ (j + 1)) • S p, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
          have hne : ((2 : ℝ) ^ (j + 1)) ^ 2 ≠ 0 := by positivity
          field_simp [hne]
          ring
        rw [hcoeff] at hpo
        refine hpo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact setIntegral_mono_set hfd_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (hS_succ_sub_D p j))
      exact hm1.trans hp1
    have hterm2 : ∫ z in B p, ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖ ^ 2 ≤
        16 * ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
      have hrew : (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (j + 1)) • z) - m p j‖ ^ 2) =
          fun z : E ↦ ‖∇ u (((2 : ℝ) ^ j) • ((2 : ℝ) • z)) - m p j‖ ^ 2 := by
        ext z
        rw [smul_smul, ← pow_succ]
      rw [hrew, Measure.setIntegral_comp_smul_of_pos volume
        (fun y : E ↦ ‖∇ u (((2 : ℝ) ^ j) • y) - m p j‖ ^ 2) (B p) zero_lt_two, hd, smul_eq_mul]
      have hint_S2 : IntegrableOn
          (fun y : E ↦ ‖∇ u (((2 : ℝ) ^ j) • y) - m p j‖ ^ 2) (S p) volume :=
        (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
          |>.continuousOn).integrableOn_compact (hS_comp p)
      have hm2 := setIntegral_mono_set hint_S2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (h2B_sub p))
      calc ((2 : ℝ) ^ 2)⁻¹ * ∫ y in (2 : ℝ) • B p, ‖∇ u (((2 : ℝ) ^ j) • y) - m p j‖ ^ 2
          ≤ ((2 : ℝ) ^ 2)⁻¹ * ∫ y in S p, ‖∇ u (((2 : ℝ) ^ j) • y) - m p j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hm2 (by norm_num)
        _ ≤ ((2 : ℝ) ^ 2)⁻¹ * (64 * ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hpoinc p j) (by norm_num)
        _ = 16 * ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by ring
    calc ‖m p (j + 1) - m p j‖ ^ 2
        = (volume.real (B p))⁻¹ * (volume.real (B p) * ‖m p (j + 1) - m p j‖ ^ 2) := by
          field_simp [(hB_real_pos p).ne']
      _ ≤ (volume.real (B p))⁻¹ *
            (160 * ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (hB_real_pos p).le)
      _ = (160 / volume.real (B p)) *
            ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by ring
  let C_cap : (Fin (finrank ℝ E) × Bool) → ℝ := fun p ↦
    2 * ‖m p 0‖ ^ 2 + 2 * (3 * (160 / volume.real (B p)) * I_g)
  have hm_sq_bd : ∀ p k, ‖m p k‖ ^ 2 ≤ C_cap p * ((k : ℝ) + 1) := by
    intro p k
    have htri : ‖m p k - m p 0‖ ≤ ∑ j ∈ Finset.range k, ‖m p (j + 1) - m p j‖ := by
      clear * -
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        calc ‖m p (k + 1) - m p 0‖
            = ‖(m p k - m p 0) + (m p (k + 1) - m p k)‖ := by congr 1; abel
          _ ≤ ‖m p k - m p 0‖ + ‖m p (k + 1) - m p k‖ := norm_add_le _ _
          _ ≤ (∑ j ∈ Finset.range k, ‖m p (j + 1) - m p j‖) + ‖m p (k + 1) - m p k‖ :=
              add_le_add ih le_rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖m p (j + 1) - m p j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    have hdiff_sq : ‖m p k - m p 0‖ ^ 2 ≤
        (k : ℝ) * (3 * (160 / volume.real (B p)) * I_g) := by
      calc ‖m p k - m p 0‖ ^ 2
          ≤ (∑ j ∈ Finset.range k, ‖m p (j + 1) - m p j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (k : ℝ) * ∑ j ∈ Finset.range k, ‖m p (j + 1) - m p j‖ ^ 2 := hcs
        _ ≤ (k : ℝ) * ∑ j ∈ Finset.range k, ((160 / volume.real (B p)) *
              ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hm_step p j)
              (Nat.cast_nonneg k)
        _ = (k : ℝ) * ((160 / volume.real (B p)) *
              ∑ j ∈ Finset.range k, ∫ x in Dset j, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) := by
            congr 1; rw [← Finset.mul_sum]
        _ ≤ (k : ℝ) * ((160 / volume.real (B p)) * (3 * I_g)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hoverlap_D k)
              (div_nonneg (by norm_num) (hB_real_pos p).le)) (Nat.cast_nonneg k)
        _ = (k : ℝ) * (3 * (160 / volume.real (B p)) * I_g) := by ring
    have hmk_tri : ‖m p k‖ ^ 2 ≤ 2 * ‖m p 0‖ ^ 2 + 2 * ‖m p k - m p 0‖ ^ 2 := by
      have h1 : ‖m p k‖ ≤ ‖m p 0‖ + ‖m p k - m p 0‖ := by
        calc ‖m p k‖ = ‖m p 0 + (m p k - m p 0)‖ := by congr 1; abel
          _ ≤ ‖m p 0‖ + ‖m p k - m p 0‖ := norm_add_le _ _
      have h2 : ‖m p k‖ ^ 2 ≤ (‖m p 0‖ + ‖m p k - m p 0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖m p 0‖ - ‖m p k - m p 0‖)]
    have _hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have _h1_le : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc2_nn : 0 ≤ 3 * (160 / volume.real (B p)) * I_g :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (hB_real_pos p).le)) hIg_nn
    calc ‖m p k‖ ^ 2 ≤ 2 * ‖m p 0‖ ^ 2 + 2 * ((k : ℝ) * (3 * (160 / volume.real (B p)) * I_g)) :=
          by linarith
      _ ≤ 2 * ‖m p 0‖ ^ 2 * ((k : ℝ) + 1) +
            2 * (3 * (160 / volume.real (B p)) * I_g) * ((k : ℝ) + 1) := by
          nlinarith [sq_nonneg ‖m p 0‖]
      _ = C_cap p * ((k : ℝ) + 1) := by dsimp only [C_cap]; ring
  let C₃ : ℝ := ∑ p : Fin (finrank ℝ E) × Bool, (128 * I_g + 2 * volume.real (S p) * C_cap p)
  have hC₃_nn : 0 ≤ C₃ := Finset.sum_nonneg fun p _ ↦
    add_nonneg (mul_nonneg (by norm_num) hIg_nn)
      (mul_nonneg (mul_nonneg zero_le_two (hS_real_pos p).le)
        (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by norm_num)
            (div_nonneg (by norm_num) (hB_real_pos p).le)) hIg_nn))))
  have hgrad2_ann : ∀ k : ℕ,
      (1 / ((2 : ℝ) ^ k) ^ 2) *
        ∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
          ‖∇ u x‖ ^ 2 ≤ C₃ * ((k : ℝ) + 1) := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    set A := closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k)
    have hA_meas : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
    have hS_meas : ∀ p : Fin (finrank ℝ E) × Bool, MeasurableSet (((2 : ℝ) ^ k) • S p) :=
      fun p ↦ ((hS_comp p).smul ((2 : ℝ) ^ k)).isClosed.measurableSet
    have hgrad2_A : IntegrableOn (fun x : E ↦ ‖∇ u x‖ ^ 2) A volume :=
      ((hgrad_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) _)).mono_set Set.sdiff_subset
    have hgrad2_p : ∀ p : Fin (finrank ℝ E) × Bool,
        IntegrableOn (fun x : E ↦ ‖∇ u x‖ ^ 2) (((2 : ℝ) ^ k) • S p) volume := fun p ↦
      (hgrad_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
        ((hS_comp p).smul ((2 : ℝ) ^ k))
    have hint_ind : ∀ p ∈ (Finset.univ : Finset (Fin (finrank ℝ E) × Bool)),
        Integrable ((((2 : ℝ) ^ k) • S p).indicator (fun w : E ↦ ‖∇ u w‖ ^ 2)) volume :=
      fun p _ ↦ (integrable_indicator_iff (hS_meas p)).mpr (hgrad2_p p)
    have hle_sum : ∫ x in A, ‖∇ u x‖ ^ 2 ≤
        ∑ p : Fin (finrank ℝ E) × Bool, ∫ x in ((2 : ℝ) ^ k) • S p, ‖∇ u x‖ ^ 2 := by
      calc ∫ x in A, ‖∇ u x‖ ^ 2
          = ∫ x : E, A.indicator (fun w : E ↦ ‖∇ u w‖ ^ 2) x :=
            (integral_indicator hA_meas).symm
        _ ≤ ∫ x : E, ∑ p : Fin (finrank ℝ E) × Bool,
              (((2 : ℝ) ^ k) • S p).indicator (fun w : E ↦ ‖∇ u w‖ ^ 2) x := by
            refine integral_mono ((integrable_indicator_iff hA_meas).mpr hgrad2_A)
              (integrable_finsetSum _ hint_ind) fun x ↦ ?_
            by_cases hxA : x ∈ A
            · rw [Set.indicator_of_mem hxA]
              obtain ⟨p, hp⟩ := hcov k x hxA
              calc ‖∇ u x‖ ^ 2
                  = (((2 : ℝ) ^ k) • S p).indicator (fun w : E ↦ ‖∇ u w‖ ^ 2) x :=
                    (Set.indicator_of_mem hp (fun w : E ↦ ‖∇ u w‖ ^ 2)).symm
                _ ≤ ∑ q : Fin (finrank ℝ E) × Bool,
                      (((2 : ℝ) ^ k) • S q).indicator (fun w : E ↦ ‖∇ u w‖ ^ 2) x :=
                    Finset.single_le_sum
                      (f := fun q ↦ (((2 : ℝ) ^ k) • S q).indicator
                        (fun w : E ↦ ‖∇ u w‖ ^ 2) x)
                      (fun q _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
                      (Finset.mem_univ p)
            · rw [Set.indicator_of_notMem hxA]
              exact Finset.sum_nonneg fun q _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
        _ = ∑ p : Fin (finrank ℝ E) × Bool,
              ∫ x : E, (((2 : ℝ) ^ k) • S p).indicator (fun w : E ↦ ‖∇ u w‖ ^ 2) x :=
            integral_finsetSum _ hint_ind
        _ = ∑ p : Fin (finrank ℝ E) × Bool, ∫ x in ((2 : ℝ) ^ k) • S p, ‖∇ u x‖ ^ 2 :=
            Finset.sum_congr rfl fun p _ ↦ integral_indicator (hS_meas p)
    have hcap_k : ∀ p, (1 / ((2 : ℝ) ^ k) ^ 2) *
          ∫ x in ((2 : ℝ) ^ k) • S p, ‖∇ u x‖ ^ 2 ≤
        (128 * I_g + 2 * volume.real (S p) * C_cap p) * ((k : ℝ) + 1) := by
      intro p
      have hchg : ∫ z in S p, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2 =
          (1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in ((2 : ℝ) ^ k) • S p, ‖∇ u x‖ ^ 2 := by
        rw [Measure.setIntegral_comp_smul_of_pos volume (fun x ↦ ‖∇ u x‖ ^ 2) (S p) h2k_pos,
          hd, smul_eq_mul, one_div]
      rw [← hchg]
      have hpt : ∀ z ∈ S p, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2 ≤
          2 * ‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ ^ 2 + 2 * ‖m p k‖ ^ 2 := by
        intro z _
        have h1 : ‖∇ u (((2 : ℝ) ^ k) • z)‖ ≤
            ‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ + ‖m p k‖ := by
          calc ‖∇ u (((2 : ℝ) ^ k) • z)‖
              = ‖(∇ u (((2 : ℝ) ^ k) • z) - m p k) + m p k‖ := by congr 1; abel
            _ ≤ ‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ + ‖m p k‖ := norm_add_le _ _
        have h2 : ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2 ≤
            (‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ + ‖m p k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ - ‖m p k‖)]
      have hint_z : IntegrableOn (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2) (S p) volume :=
        ((hgrad_cd.continuous.comp (continuous_const_smul _)).norm.pow 2
          |>.continuousOn).integrableOn_compact (hS_comp p)
      have hint_d : IntegrableOn (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ ^ 2) (S p)
          volume :=
        (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
          |>.continuousOn).integrableOn_compact (hS_comp p)
      have hmono := setIntegral_mono_on hint_z
        ((hint_d.const_mul 2).add (integrableOn_const (hS_lt p).ne))
        (hS_comp p).isClosed.measurableSet hpt
      rw [integral_add' (hint_d.const_mul 2) (integrableOn_const (hS_lt p).ne),
        integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
      have hD_le_Ig : ∫ x in Dset k, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 ≤ I_g :=
        setIntegral_le_integral hfd_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hpo_le : ∫ z in S p, ‖∇ u (((2 : ℝ) ^ k) • z) - m p k‖ ^ 2 ≤ 64 * I_g :=
        (hpoinc p k).trans (mul_le_mul_of_nonneg_left hD_le_Ig (by norm_num))
      have _h1_le : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc ∫ z in S p, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2
          ≤ 2 * (64 * I_g) + volume.real (S p) * (2 * ‖m p k‖ ^ 2) := by linarith
        _ ≤ 128 * I_g * ((k : ℝ) + 1) + 2 * volume.real (S p) * (C_cap p * ((k : ℝ) + 1)) := by
            have hmk := hm_sq_bd p k
            nlinarith [hS_real_pos p]
        _ = (128 * I_g + 2 * volume.real (S p) * C_cap p) * ((k : ℝ) + 1) := by ring
    calc (1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in A, ‖∇ u x‖ ^ 2
        ≤ (1 / ((2 : ℝ) ^ k) ^ 2) *
            ∑ p : Fin (finrank ℝ E) × Bool, ∫ x in ((2 : ℝ) ^ k) • S p, ‖∇ u x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ = ∑ p : Fin (finrank ℝ E) × Bool,
            (1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in ((2 : ℝ) ^ k) • S p, ‖∇ u x‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ p : Fin (finrank ℝ E) × Bool,
            (128 * I_g + 2 * volume.real (S p) * C_cap p) * ((k : ℝ) + 1) :=
          Finset.sum_le_sum fun p _ ↦ hcap_k p
      _ = C₃ * ((k : ℝ) + 1) := by rw [← Finset.sum_mul]
  let Aset : ℕ → Set E := fun k ↦
    closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k)
  have hAset_meas : ∀ k, MeasurableSet (Aset k) := fun _ ↦
    measurableSet_closedBall.diff measurableSet_ball
  have hoverlap_A : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ x in Aset k, (G x) ^ 2 ≤ 2 * I_G2 := by
    intro N
    have hsub_int : ∀ k, ∫ x in Aset k, (G x) ^ 2 =
        ∫ x : E, (Aset k).indicator (fun w : E ↦ (G w) ^ 2) x := fun k ↦
      (integral_indicator (hAset_meas k)).symm
    simp_rw [hsub_int]
    have hint_k : ∀ k ∈ Finset.range N, Integrable
        ((Aset k).indicator (fun w : E ↦ (G w) ^ 2)) volume :=
      fun k _ ↦ hG2_int.indicator (hAset_meas k)
    rw [← integral_finsetSum _ hint_k]
    refine (integral_mono (integrable_finsetSum _ hint_k) (hG2_int.const_mul 2) fun x ↦
      ?_).trans_eq (integral_const_mul 2 _)
    classical
    let F_x := (Finset.range N).filter (fun k ↦ x ∈ Aset k)
    have hcard_le : F_x.card ≤ 2 := by
      by_cases hne : F_x.Nonempty
      · obtain ⟨k₀, hk₀, hk₀_min⟩ := F_x.exists_min_image id hne
        have hsub_rng : F_x ⊆ Finset.Ico k₀ (k₀ + 2) := by
          intro k hk
          rw [Finset.mem_Ico]
          refine ⟨hk₀_min k hk, ?_⟩
          by_contra! hge
          have hk₀' : k₀ ∈ (Finset.range N).filter (fun k ↦ x ∈ Aset k) := hk₀
          have hk' : k ∈ (Finset.range N).filter (fun k ↦ x ∈ Aset k) := hk
          have hx0 : x ∈ Aset k₀ := (Finset.mem_filter.mp hk₀').2
          have hxk : x ∈ Aset k := (Finset.mem_filter.mp hk').2
          have hx_le : ‖x‖ ≤ 2 * (2 : ℝ) ^ k₀ := by
            simpa [Aset, Metric.mem_closedBall, dist_zero_right] using hx0.1
          have hx_ge : (2 : ℝ) ^ k ≤ ‖x‖ := by
            simpa [Aset, Metric.mem_ball, dist_zero_right] using hxk.2
          have h2_ge : (2 : ℝ) ^ (k₀ + 2) ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ one_le_two hge
          have h2_lt : 2 * (2 : ℝ) ^ k₀ < (2 : ℝ) ^ (k₀ + 2) := by
            rw [pow_add]
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity]
          linarith
        exact (Finset.card_le_card hsub_rng).trans (by simp [Nat.card_Ico])
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hsum_eq : ∑ k ∈ Finset.range N, (Aset k).indicator (fun w : E ↦ (G w) ^ 2) x =
        (F_x.card : ℝ) * (G x) ^ 2 := by
      calc ∑ k ∈ Finset.range N, (Aset k).indicator (fun w : E ↦ (G w) ^ 2) x
          = ∑ k ∈ Finset.range N, if x ∈ Aset k then (G x) ^ 2 else 0 := by
            simp_rw [Set.indicator_apply]
        _ = ∑ _ ∈ F_x, (G x) ^ 2 := by
            rw [← Finset.sum_filter (p := fun k ↦ x ∈ Aset k)]
        _ = (F_x.card : ℝ) * (G x) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hcard_r : (F_x.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    exact mul_le_mul_of_nonneg_right hcard_r (sq_nonneg _)
  let δ₀ : ℝ := ε ^ 2 / (C₃ + 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hex_k : ∃ k : ℕ, K₀ ≤ k ∧ ((k : ℝ) + 1) * ∫ x in Aset k, (G x) ^ 2 < δ₀ := by
    by_contra! hge
    obtain ⟨N, _, hN⟩ := dyadic_harmonic_diverges δ₀ hδ₀_pos K₀ (2 * I_G2)
    have hsum_le : ∑ k ∈ Finset.Ico K₀ N, δ₀ / ((k : ℝ) + 1) ≤
        ∑ k ∈ Finset.Ico K₀ N, ∫ x in Aset k, (G x) ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [div_le_iff₀ (by positivity)]
      exact (hge k (Finset.mem_Ico.mp hk).1).trans_eq (mul_comm _ _)
    have hsum_A : ∑ k ∈ Finset.Ico K₀ N, ∫ x in Aset k, (G x) ^ 2 ≤ 2 * I_G2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        (fun _ _ _ ↦ setIntegral_nonneg (hAset_meas _) fun _ _ ↦ sq_nonneg _)).trans
        (hoverlap_A N)
    linarith
  obtain ⟨k, hk0, hk_lt⟩ := hex_k
  refine ⟨k, hk0, ?_⟩
  have hG2_Ak : IntegrableOn (fun x : E ↦ (G x) ^ 2) (Aset k) volume := hG2_int.integrableOn
  have hgrad2_Ak : IntegrableOn (fun x : E ↦ ‖∇ u x‖ ^ 2) (Aset k) volume :=
    ((hgrad_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) _)).mono_set Set.sdiff_subset
  have hcs := (integrable_mul_of_sq_integrable (μ := volume.restrict (Aset k))
    (f := G) (g := fun x : E ↦ ‖∇ u x‖)
    (fun x ↦ by
      dsimp only [G]
      exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
        (mul_nonneg zero_le_two (abs_nonneg _))) (div_nonneg (sq_nonneg _) (hu_pos x).le))
    (fun _ ↦ norm_nonneg _)
    hG_cont.aestronglyMeasurable hgrad_cd.continuous.norm.aestronglyMeasurable
    hG2_Ak hgrad2_Ak).2
  have hgrad_bd := hgrad2_ann k
  have hsqrt_prod :
      (1 / (2 : ℝ) ^ k) * ∫ x in Aset k, G x * ‖∇ u x‖ ≤
        √((C₃ * ((k : ℝ) + 1)) * ∫ x in Aset k, (G x) ^ 2) := by
    have h1 : (1 / (2 : ℝ) ^ k) * ∫ x in Aset k, G x * ‖∇ u x‖ ≤
        (1 / (2 : ℝ) ^ k) * (√(∫ x in Aset k, (G x) ^ 2) * √(∫ x in Aset k, ‖∇ u x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h2 : (1 / (2 : ℝ) ^ k) * √(∫ x in Aset k, ‖∇ u x‖ ^ 2) =
        √((1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in Aset k, ‖∇ u x‖ ^ 2) := by
      have hsq1 : 1 / ((2 : ℝ) ^ k) ^ 2 = (1 / (2 : ℝ) ^ k) ^ 2 := by ring
      rw [Real.sqrt_mul (by positivity), hsq1, Real.sqrt_sq (by positivity)]
    have h3 : √((1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in Aset k, ‖∇ u x‖ ^ 2) ≤
        √(C₃ * ((k : ℝ) + 1)) := Real.sqrt_le_sqrt hgrad_bd
    calc (1 / (2 : ℝ) ^ k) * ∫ x in Aset k, G x * ‖∇ u x‖
        ≤ √(∫ x in Aset k, (G x) ^ 2) *
            ((1 / (2 : ℝ) ^ k) * √(∫ x in Aset k, ‖∇ u x‖ ^ 2)) := by
          linarith
      _ = √(∫ x in Aset k, (G x) ^ 2) *
            √((1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in Aset k, ‖∇ u x‖ ^ 2) := by rw [h2]
      _ ≤ √(∫ x in Aset k, (G x) ^ 2) * √(C₃ * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = √((C₃ * ((k : ℝ) + 1)) * ∫ x in Aset k, (G x) ^ 2) := by
          rw [mul_comm, ← Real.sqrt_mul (by positivity)]
  have hprod_lt : (C₃ * ((k : ℝ) + 1)) * ∫ x in Aset k, (G x) ^ 2 < ε ^ 2 := by
    have _hG2_Ak_nn : 0 ≤ ∫ x in Aset k, (G x) ^ 2 :=
      setIntegral_nonneg (hAset_meas k) fun _ _ ↦ sq_nonneg _
    have h1 : C₃ * (((k : ℝ) + 1) * ∫ x in Aset k, (G x) ^ 2) ≤ C₃ * δ₀ :=
      mul_le_mul_of_nonneg_left hk_lt.le hC₃_nn
    have h2 : C₃ * δ₀ < ε ^ 2 := by
      dsimp only [δ₀]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    calc (C₃ * ((k : ℝ) + 1)) * ∫ x in Aset k, (G x) ^ 2
        = C₃ * (((k : ℝ) + 1) * ∫ x in Aset k, (G x) ^ 2) := by ring
      _ ≤ C₃ * δ₀ := h1
      _ < ε ^ 2 := h2
  calc (1 / (2 : ℝ) ^ k) * ∫ x in Aset k, G x * ‖∇ u x‖
      ≤ √((C₃ * ((k : ℝ) + 1)) * ∫ x in Aset k, (G x) ^ 2) := hsqrt_prod
    _ < √(ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hprod_lt
    _ = ε := Real.sqrt_sq hε.le

end LowDimAnnulusDecay

end Papers.arxiv_2601_12944
