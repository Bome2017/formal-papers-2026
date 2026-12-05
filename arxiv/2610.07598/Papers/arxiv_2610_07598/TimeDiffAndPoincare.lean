module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.FunctionalInequalities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Leibniz Time Differentiation and Sharp Channel Poincaré Inequality

Time differentiation under `∫_D` for `TimeDiffL2` and `TimeDiffL2Real`, and the sharp Poincaré
inequality `‖g‖²_{L²[-1,1]} ≤ (1 / 2) ‖∂_y g‖²_{L²[-1,1]}` on the finite channel `[-1, 1]` for
Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `TimeDiffL2.hasDerivAt_yInnerRe`, `TimeDiffL2.hasDerivWithinAt_yInnerRe`,
  `TimeDiffL2.hasDerivAt_yNormSq`, `TimeDiffL2.hasDerivWithinAt_yNormSq`,
  `TimeDiffL2Real.hasDerivAt_yNormSq`, `TimeDiffL2Real.hasDerivWithinAt_yNormSq`:
  Leibniz time differentiation of `yInnerRe` and `yNormSq`.
* `yNormSq_channel_le_of_bdry_zero`, `yNormSq_channel_le_of_bdry_zero_real`: sharp channel Poincaré
  inequality `‖g‖²_{L²[-1,1]} ≤ (1/2) ‖∂_y g‖²_{L²[-1,1]}` for Dirichlet profiles on `[-1, 1]`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Sections 3 and 4, Leibniz identities for `\eqref{3.2}`–`\eqref{3.5}`, `\eqref{4.2}`–`\eqref{4.5}`,
  and `\eqref{4.46}`–`\eqref{4.50}`.
* Section 3, Poincaré inequality `\eqref{3.10}` on `[-1, 1]`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex
open scoped Topology Interval ENNReal

/-! ### 1. Leibniz Time Differentiation (`TimeDiffL2` & `TimeDiffL2Real`) -/

private theorem hasDerivAt_conj_t {g : ℝ → ℝ → ℂ} {t y : ℝ}
    (hg : DifferentiableAt ℝ (fun s ↦ g s y) t) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (g s y)) (starRingEnd ℂ (deriv (fun s ↦ g s y) t)) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt

private theorem memLp_ofReal_t {D : VerticalDomain} {g : ℝ → ℝ} (hg : MemLp g 2 D.measure) :
    MemLp (fun y ↦ (g y : ℂ)) 2 D.measure :=
  Complex.ofRealCLM.comp_memLp' hg

private theorem memLp_conj_t {D : VerticalDomain} {g : ℝ → ℂ} (hg : MemLp g 2 D.measure) :
    MemLp (fun y ↦ starRingEnd ℂ (g y)) 2 D.measure :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg

private theorem TimeDiffL2.hasDerivWithinAt_yInner {D : VerticalDomain} {f g : ℝ → ℝ → ℂ}
    (hf : TimeDiffL2 D f) (hg : TimeDiffL2 D g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ yInner D (f s) (g s))
      (yInner D (fun y ↦ deriv (fun τ ↦ f τ y) t) (g t) +
        yInner D (f t) (fun y ↦ deriv (fun τ ↦ g τ y) t)) (Set.Ici 0) t := by
  obtain ⟨ε₁, hε₁, B₁, hB₁, hdom₁⟩ := hf.dominated_loc t ht
  obtain ⟨ε₂, hε₂, B₂, hB₂, hdom₂⟩ := hg.dominated_loc t ht
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let F : ℝ → ℝ → ℂ := fun s y ↦ f s y * starRingEnd ℂ (g s y)
  let F' : ℝ → ℂ := fun y ↦
    deriv (fun τ ↦ f τ y) t * starRingEnd ℂ (g t y) +
      f t y * starRingEnd ℂ (deriv (fun τ ↦ g τ y) t)
  let bound : ℝ → ℝ := fun y ↦ 2 * (B₁ y * B₂ y)
  have hbound_int : Integrable bound D.measure :=
    (hB₁.integrable_mul hB₂).const_mul 2
  have hF_deriv : ∀ s : ℝ, |s - t| < ε → ∀ y : ℝ,
      HasDerivAt (fun τ ↦ F τ y)
        (deriv (fun τ ↦ f τ y) s * starRingEnd ℂ (g s y) +
          f s y * starRingEnd ℂ (deriv (fun τ ↦ g τ y) s)) s := by
    intro s hs y
    have hs₁ : |s - t| < ε₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs₂ : |s - t| < ε₂ := lt_of_lt_of_le hs (min_le_right _ _)
    have hdf := ((hdom₁ s hs₁).1 y).hasDerivAt
    have hdg := hasDerivAt_conj_t ((hdom₂ s hs₂).1 y)
    exact hdf.mul hdg
  have hF_lip : ∀ y ∈ D.domainSet, ∀ s : ℝ, |s - t| < ε →
      ‖F s y - F t y‖ ≤ bound y * |s - t| := by
    intro y hy s hs
    have hconv : Convex ℝ (Metric.ball t ε) := convex_ball t ε
    have hs_ball : s ∈ Metric.ball t ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have ht_ball : t ∈ Metric.ball t ε := Metric.mem_ball_self hε
    have hdiff_ball : ∀ τ ∈ Metric.ball t ε, HasDerivWithinAt (fun r ↦ F r y)
        (deriv (fun r ↦ f r y) τ * starRingEnd ℂ (g τ y) +
          f τ y * starRingEnd ℂ (deriv (fun r ↦ g r y) τ)) (Metric.ball t ε) τ := by
      intro τ hτ
      have hτt : |τ - t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
      exact (hF_deriv τ hτt y).hasDerivWithinAt
    have hbd_ball : ∀ τ ∈ Metric.ball t ε,
        ‖deriv (fun r ↦ f r y) τ * starRingEnd ℂ (g τ y) +
          f τ y * starRingEnd ℂ (deriv (fun r ↦ g r y) τ)‖ ≤ bound y := by
      intro τ hτ
      have hτt : |τ - t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
      have h1 := (hdom₁ τ (lt_of_lt_of_le hτt (min_le_left _ _))).2 y hy
      have h2 := (hdom₂ τ (lt_of_lt_of_le hτt (min_le_right _ _))).2 y hy
      calc
        ‖deriv (fun r ↦ f r y) τ * starRingEnd ℂ (g τ y) +
            f τ y * starRingEnd ℂ (deriv (fun r ↦ g r y) τ)‖
            ≤ ‖deriv (fun r ↦ f r y) τ * starRingEnd ℂ (g τ y)‖ +
              ‖f τ y * starRingEnd ℂ (deriv (fun r ↦ g r y) τ)‖ := norm_add_le _ _
        _ = ‖deriv (fun r ↦ f r y) τ‖ * ‖g τ y‖ +
              ‖f τ y‖ * ‖deriv (fun r ↦ g r y) τ‖ := by simp
        _ ≤ B₁ y * B₂ y + B₁ y * B₂ y := by
            have hB1 : 0 ≤ B₁ y := (norm_nonneg _).trans h1.1
            have hB2 : 0 ≤ B₂ y := (norm_nonneg _).trans h2.1
            gcongr
            · exact h1.2
            · exact h2.1
            · exact h1.1
            · exact h2.2
        _ = bound y := by simp [bound]; ring
    have hbound_nn : 0 ≤ bound y := by
      have h1 := (hdom₁ t (by simpa using hε₁)).2 y hy
      have h2 := (hdom₂ t (by simpa using hε₂)).2 y hy
      have hB1 : 0 ≤ B₁ y := (norm_nonneg _).trans h1.1
      have hB2 : 0 ≤ B₂ y := (norm_nonneg _).trans h2.1
      dsimp [bound]
      positivity
    let Cnn : NNReal := ⟨bound y, hbound_nn⟩
    have hlip := hconv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le hdiff_ball
      (C := Cnn) fun τ hτ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact hbd_ball τ hτ
    have hdist := hlip.norm_sub_le hs_ball ht_ball
    rw [Real.norm_eq_abs] at hdist
    exact hdist
  have hint1 : Integrable (fun y ↦ deriv (fun τ ↦ f τ y) t * starRingEnd ℂ (g t y)) D.measure :=
    integrable_mul_conj_of_memLp (hf.memLp_dt t ht) (hg.memLp_g t ht)
  have hint2 : Integrable (fun y ↦ f t y * starRingEnd ℂ (deriv (fun τ ↦ g τ y) t)) D.measure :=
    integrable_mul_conj_of_memLp (hf.memLp_g t ht) (hg.memLp_dt t ht)
  have hF'_int : Integrable F' D.measure := hint1.add hint2
  have hF_meas : ∀ s : ℝ, 0 ≤ s → AEStronglyMeasurable (F s) D.measure := fun s hs ↦
    ((hf.memLp_g s hs).aestronglyMeasurable.mul
      (memLp_conj_t (hg.memLp_g s hs)).aestronglyMeasurable)
  have hF_int_t : Integrable (F t) D.measure :=
    integrable_mul_conj_of_memLp (hf.memLp_g t ht) (hg.memLp_g t ht)
  have hF_int_nhds : ∀ s : ℝ, 0 ≤ s → |s - t| < ε → Integrable (F s) D.measure := by
    intro s hs hst
    refine ((hF_int_t.norm).add (hbound_int.const_mul |s - t|)).mono' (hF_meas s hs) ?_
    rw [VerticalDomain.measure_def]
    filter_upwards [ae_restrict_mem D.measurableSet_domainSet] with y hy
    calc
      ‖F s y‖ ≤ ‖F t y‖ + ‖F s y - F t y‖ := norm_le_insert' _ _
      _ ≤ ‖F t y‖ + bound y * |s - t| := add_le_add le_rfl (hF_lip y hy s hst)
      _ = ‖F t y‖ + |s - t| * bound y := by ring
  rw [hasDerivWithinAt_iff_tendsto]
  have hrew : ∀ s : ℝ, 0 ≤ s → |s - t| < ε →
      ‖s - t‖⁻¹ * ‖yInner D (f s) (g s) - yInner D (f t) (g t) -
          (s - t) • (yInner D (fun y ↦ deriv (fun τ ↦ f τ y) t) (g t) +
            yInner D (f t) (fun y ↦ deriv (fun τ ↦ g τ y) t))‖ =
        ‖∫ y, ‖s - t‖⁻¹ • (F s y - F t y - (s - t) • F' y) ∂D.measure‖ := by
    intro s hs hst
    have hFs_int := hF_int_nhds s hs hst
    have hsmul : ‖s - t‖⁻¹ • (∫ y, (F s y - F t y - (s - t) • F' y) ∂D.measure) =
        ∫ y, ‖s - t‖⁻¹ • (F s y - F t y - (s - t) • F' y) ∂D.measure :=
      (integral_smul (‖s - t‖⁻¹) _).symm
    rw [← hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    congr 2
    have hsub1 : (∫ y, F s y ∂D.measure) - (∫ y, F t y ∂D.measure) =
        ∫ y, (F s y - F t y) ∂D.measure := (integral_sub hFs_int hF_int_t).symm
    have hsmulF' : (s - t) • (∫ y, F' y ∂D.measure) = ∫ y, (s - t) • F' y ∂D.measure :=
      (integral_smul (s - t) F').symm
    have hsub2 : (∫ y, (F s y - F t y) ∂D.measure) - (∫ y, (s - t) • F' y ∂D.measure) =
        ∫ y, (F s y - F t y - (s - t) • F' y) ∂D.measure :=
      (integral_sub (hFs_int.sub hF_int_t) (hF'_int.smul (s - t))).symm
    rw [yInner_def, yInner_def, yInner_def, yInner_def, ← integral_add hint1 hint2]
    change (∫ y, F s y ∂D.measure) - (∫ y, F t y ∂D.measure) - (s - t) • ∫ y, F' y ∂D.measure =
      ∫ y, F s y - F t y - (s - t) • F' y ∂D.measure
    rw [hsub1, hsmulF', hsub2]
  let Q : ℝ → ℝ → ℂ := fun s y ↦ ‖s - t‖⁻¹ • (F s y - F t y - (s - t) • F' y)
  have htend_norm : Tendsto (fun s ↦ ‖∫ y, Q s y ∂D.measure‖) (𝓝[Set.Ici 0] t) (𝓝 0) := by
    rw [← tendsto_zero_iff_norm_tendsto_zero]
    have hzero_int : (∫ _ : ℝ, (0 : ℂ) ∂D.measure) = 0 := integral_zero _ _
    rw [← hzero_int]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ bound y + ‖F' y‖) ?_ ?_
      (hbound_int.add hF'_int.norm) ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds t hε] with s _ hs0
      exact (((hF_meas s hs0).sub hF_int_t.aestronglyMeasurable).sub
        (hF'_int.aestronglyMeasurable.const_smul (s - t))).const_smul (‖s - t‖⁻¹)
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs _
      have hst : |s - t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      rw [VerticalDomain.measure_def]
      filter_upwards [ae_restrict_mem D.measurableSet_domainSet] with y hy
      by_cases hst0 : s = t
      · subst hst0
        simp only [Q, sub_self, norm_zero, inv_zero, zero_smul]
        have h1 := (hdom₁ s (by simpa using hε₁)).2 y hy
        have h2 := (hdom₂ s (by simpa using hε₂)).2 y hy
        have hB1 : 0 ≤ B₁ y := (norm_nonneg _).trans h1.1
        have hB2 : 0 ≤ B₂ y := (norm_nonneg _).trans h2.1
        have hbn : 0 ≤ bound y := by dsimp [bound]; positivity
        linarith [norm_nonneg (F' y)]
      · have hnorm_pos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst0)
        calc
          ‖Q s y‖ = ‖s - t‖⁻¹ * ‖F s y - F t y - (s - t) • F' y‖ := by
              simp only [Q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          _ ≤ ‖s - t‖⁻¹ * (‖F s y - F t y‖ + ‖(s - t) • F' y‖) := by
              gcongr; exact norm_sub_le _ _
          _ = ‖s - t‖⁻¹ * ‖F s y - F t y‖ + ‖s - t‖⁻¹ * (‖s - t‖ * ‖F' y‖) := by
              rw [norm_smul, mul_add]
          _ ≤ ‖s - t‖⁻¹ * (bound y * |s - t|) + ‖F' y‖ := by
              have hc : ‖s - t‖⁻¹ * (‖s - t‖ * ‖F' y‖) = ‖F' y‖ := by
                rw [← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
              rw [hc]
              gcongr
              exact hF_lip y hy s hst
          _ = bound y + ‖F' y‖ := by
              rw [Real.norm_eq_abs]
              have habs : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hst0)
              field_simp
    · filter_upwards with y
      have hderiv_y : HasDerivAt (fun τ ↦ F τ y) (F' y) t := by
        simpa [F'] using hF_deriv t (by simpa using hε) y
      rw [hasDerivAt_iff_tendsto] at hderiv_y
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmono := hderiv_y.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0) (a := t))
      refine hmono.congr fun s ↦ ?_
      simp only [Q, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]
  refine htend_norm.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs hs0
  have hst : |s - t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  exact (hrew s hs0 hst).symm

/-- Leibniz time differentiation of `yInnerRe D (f t) (g t)` on `t ∈ [0, ∞)` for `TimeDiffL2`. -/
theorem TimeDiffL2.hasDerivWithinAt_yInnerRe {D : VerticalDomain} {f g : ℝ → ℝ → ℂ}
    (hf : TimeDiffL2 D f) (hg : TimeDiffL2 D g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ yInnerRe D (f s) (g s))
      (yInnerRe D (fun y ↦ deriv (fun τ ↦ f τ y) t) (g t) +
        yInnerRe D (f t) (fun y ↦ deriv (fun τ ↦ g τ y) t)) (Set.Ici 0) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hf.hasDerivWithinAt_yInner hg ht)
  simpa [Function.comp_def, yInnerRe_apply] using h

/-- Leibniz time differentiation of `yInnerRe D (f t) (g t)` at any `t > 0` for `TimeDiffL2`. -/
theorem TimeDiffL2.hasDerivAt_yInnerRe {D : VerticalDomain} {f g : ℝ → ℝ → ℂ}
    (hf : TimeDiffL2 D f) (hg : TimeDiffL2 D g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ yInnerRe D (f s) (g s))
      (yInnerRe D (fun y ↦ deriv (fun τ ↦ f τ y) t) (g t) +
        yInnerRe D (f t) (fun y ↦ deriv (fun τ ↦ g τ y) t)) t :=
  (hf.hasDerivWithinAt_yInnerRe hg ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Leibniz time differentiation of `yNormSq D (f t)` on `t ∈ [0, ∞)` for `TimeDiffL2`. -/
theorem TimeDiffL2.hasDerivWithinAt_yNormSq {D : VerticalDomain} {f : ℝ → ℝ → ℂ}
    (hf : TimeDiffL2 D f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ yNormSq D (f s))
      (2 * yInnerRe D (f t) (fun y ↦ deriv (fun τ ↦ f τ y) t)) (Set.Ici 0) t := by
  have h := (hf.hasDerivWithinAt_yInnerRe hf ht).congr
    (fun s _ ↦ (yInnerRe_self_eq_yNormSq D (f s)).symm)
    (yInnerRe_self_eq_yNormSq D (f t)).symm
  refine h.congr_deriv ?_
  rw [yInnerRe_comm D (fun y ↦ deriv (fun τ ↦ f τ y) t) (f t)]
  ring

/-- Leibniz time differentiation of `yNormSq D (f t)` at any `t > 0` for `TimeDiffL2`. -/
theorem TimeDiffL2.hasDerivAt_yNormSq {D : VerticalDomain} {f : ℝ → ℝ → ℂ}
    (hf : TimeDiffL2 D f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ yNormSq D (f s))
      (2 * yInnerRe D (f t) (fun y ↦ deriv (fun τ ↦ f τ y) t)) t :=
  (hf.hasDerivWithinAt_yNormSq ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Leibniz time differentiation of `yNormSq D (f t)` on `t ∈ [0, ∞)` for `TimeDiffL2Real`. -/
theorem TimeDiffL2Real.hasDerivWithinAt_yNormSq {D : VerticalDomain} {f : ℝ → ℝ → ℝ}
    (hf : TimeDiffL2Real D f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ yNormSq D (f s))
      (2 * ∫ y, f t y * deriv (fun τ ↦ f τ y) t ∂D.measure) (Set.Ici 0) t := by
  rw [timeDiffL2Real_def] at hf
  have h := (hf.hasDerivWithinAt_yNormSq ht).congr
    (fun s _ ↦ (yNormSq_ofReal D (f s)).symm)
    (yNormSq_ofReal D (f t)).symm
  refine h.congr_deriv ?_
  have hd : (fun y ↦ deriv (fun τ ↦ (f τ y : ℂ)) t) =
      fun y ↦ ((deriv (fun τ ↦ f τ y) t : ℝ) : ℂ) := by
    ext y
    by_cases hdiff : DifferentiableAt ℝ (fun τ ↦ f τ y) t
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
    · have hdiffC : ¬ DifferentiableAt ℝ (fun τ ↦ (f τ y : ℂ)) t := by
        intro hc
        apply hdiff
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).differentiableAt
      rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hdiffC,
        Complex.ofReal_zero]
  rw [hd, yInnerRe_ofReal]

/-- Leibniz time differentiation of `yNormSq D (f t)` at any `t > 0` for `TimeDiffL2Real`. -/
theorem TimeDiffL2Real.hasDerivAt_yNormSq {D : VerticalDomain} {f : ℝ → ℝ → ℝ}
    (hf : TimeDiffL2Real D f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ yNormSq D (f s))
      (2 * ∫ y, f t y * deriv (fun τ ↦ f τ y) t ∂D.measure) t :=
  (hf.hasDerivWithinAt_yNormSq ht.le).hasDerivAt (Ici_mem_nhds ht)

/-! ### 2. Sharp Channel Poincaré Inequality (`[-1, 1]`) -/

private theorem cs_interval_l2_bound {f : ℝ → ℂ} {s : Set ℝ} {len : ℝ}
    (hs_sub : s ⊆ Set.Icc (-1 : ℝ) 1) (hlen : volume.real s = len)
    (hf : MemLp f 2 VerticalDomain.channel.measure) :
    ∫ z in s, ‖f z‖ ≤ Real.sqrt len * Real.sqrt (∫ z in s, ‖f z‖ ^ 2) := by
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hf
  have hf_sub : MemLp f 2 (volume.restrict s) :=
    hf.mono_measure (Measure.restrict_mono hs_sub le_rfl)
  have hfin : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hs_sub).trans_lt (by simp)).ne
  have hone : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict s) := memLp_const (1 : ℝ)
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hone) (by simpa using hf_sub.norm)
  simp only [Real.norm_of_nonneg zero_le_one, one_pow, one_mul,
    Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two] at hcs
  have h1 : (∫ _ in s, (1 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt len := by
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      Set.univ_inter, hlen, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow]
  have h2 : (∫ z in s, ‖f z‖ ^ 2) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ z in s, ‖f z‖ ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
  rw [h1, h2] at hcs
  exact hcs

private theorem channel_poincare_pointwise {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure)
    (hm1 : g (-1) = 0) (hp1 : g 1 = 0) :
    (∀ y ∈ Set.Icc (-1 : ℝ) 0,
      ‖g y‖ ^ 2 ≤ (1 + y) * ∫ z in Set.Ioc (-1 : ℝ) 0, ‖dyFun g z‖ ^ 2) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖g y‖ ^ 2 ≤ (1 - y) * ∫ z in Set.Ioc (0 : ℝ) 1, ‖dyFun g z‖ ^ 2) := by
  have hint_dy2 : Integrable (fun z ↦ ‖dyFun g z‖ ^ 2) VerticalDomain.channel.measure :=
    integrable_norm_sq_of_memLp hdy
  have hint_dy : Integrable (dyFun g) VerticalDomain.channel.measure := by
    have hch : IsFiniteMeasure VerticalDomain.channel.measure := by
      rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
      exact isFiniteMeasure_restrict.mpr (by simp)
    exact hdy.integrable (by norm_num)
  have hint_dy_Icc : IntegrableOn (dyFun g) (Set.Icc (-1) 1) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hint_dy
  have hint_dy2_Icc : IntegrableOn (fun z ↦ ‖dyFun g z‖ ^ 2) (Set.Icc (-1) 1) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hint_dy2
  have hdy_eq : dyFun g = deriv g := funext fun z ↦ dyFun_apply g z
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hsub : Set.Ioc (-1 : ℝ) y ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun z hz ↦ ⟨le_of_lt hz.1, hz.2.trans (hy.2.trans zero_le_one)⟩
    have hsub0 : Set.Ioc (-1 : ℝ) y ⊆ Set.Ioc (-1 : ℝ) 0 := fun z hz ↦ ⟨hz.1, hz.2.trans hy.2⟩
    have hsub0_icc : Set.Ioc (-1 : ℝ) 0 ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun z hz ↦ ⟨le_of_lt hz.1, hz.2.trans zero_le_one⟩
    have hint_intv : IntervalIntegrable (deriv g) volume (-1) y := by
      rw [← hdy_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1]
      exact hint_dy_Icc.mono_set hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hg_diff z).hasDerivAt) hint_intv
    rw [hm1, sub_zero, intervalIntegral.integral_of_le hy.1] at hftc
    have hnorm : ‖g y‖ ≤ ∫ z in Set.Ioc (-1) y, ‖dyFun g z‖ := by
      rw [← hftc, hdy_eq]; exact norm_integral_le_integral_norm (f := deriv g)
    have hcs := cs_interval_l2_bound hsub (len := 1 + y)
      (by rw [Real.volume_real_Ioc_of_le hy.1]; ring) hdy
    have hle_tot := hnorm.trans hcs
    have hsq : ‖g y‖ ^ 2 ≤ (1 + y) * ∫ z in Set.Ioc (-1) y, ‖dyFun g z‖ ^ 2 := by
      calc
        ‖g y‖ ^ 2 ≤ (Real.sqrt (1 + y) * Real.sqrt (∫ z in Set.Ioc (-1) y, ‖dyFun g z‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle_tot 2
        _ = (Real.sqrt (1 + y)) ^ 2 * (Real.sqrt (∫ z in Set.Ioc (-1) y, ‖dyFun g z‖ ^ 2)) ^ 2 := by
              ring
        _ = (1 + y) * ∫ z in Set.Ioc (-1) y, ‖dyFun g z‖ ^ 2 := by
              rw [Real.sq_sqrt (by linarith [hy.1]),
                Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun z _ ↦ sq_nonneg _)]
    have hmono : ∫ z in Set.Ioc (-1) y, ‖dyFun g z‖ ^ 2 ≤ ∫ z in Set.Ioc (-1) 0, ‖dyFun g z‖ ^ 2 :=
      setIntegral_mono_set (hint_dy2_Icc.mono_set hsub0_icc)
        (ae_of_all _ fun z ↦ sq_nonneg _) hsub0.eventuallySubset
    exact hsq.trans (mul_le_mul_of_nonneg_left hmono (by linarith [hy.1]))
  · have hsub : Set.Ioc y 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun z hz ↦ ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hy.1.trans (le_of_lt hz.1)), hz.2⟩
    have hsub0 : Set.Ioc y 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun z hz ↦ ⟨hy.1.trans_lt hz.1, hz.2⟩
    have hsub0_icc : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun z hz ↦ ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_of_lt hz.1), hz.2⟩
    have hint_intv : IntervalIntegrable (deriv g) volume y 1 := by
      rw [← hdy_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le hy.2]
      exact hint_dy_Icc.mono_set hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hg_diff z).hasDerivAt) hint_intv
    rw [hp1, zero_sub, intervalIntegral.integral_of_le hy.2] at hftc
    have hnorm : ‖g y‖ ≤ ∫ z in Set.Ioc y 1, ‖dyFun g z‖ := by
      have hneg : g y = -∫ z in Set.Ioc y 1, deriv g z := by rw [hftc, neg_neg]
      rw [hneg, norm_neg, hdy_eq]; exact norm_integral_le_integral_norm (f := deriv g)
    have hcs := cs_interval_l2_bound hsub (Real.volume_real_Ioc_of_le hy.2) hdy
    have hle_tot := hnorm.trans hcs
    have hsq : ‖g y‖ ^ 2 ≤ (1 - y) * ∫ z in Set.Ioc y 1, ‖dyFun g z‖ ^ 2 := by
      calc
        ‖g y‖ ^ 2 ≤ (Real.sqrt (1 - y) * Real.sqrt (∫ z in Set.Ioc y 1, ‖dyFun g z‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle_tot 2
        _ = (Real.sqrt (1 - y)) ^ 2 * (Real.sqrt (∫ z in Set.Ioc y 1, ‖dyFun g z‖ ^ 2)) ^ 2 := by
              ring
        _ = (1 - y) * ∫ z in Set.Ioc y 1, ‖dyFun g z‖ ^ 2 := by
              rw [Real.sq_sqrt (by linarith [hy.2]),
                Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun z _ ↦ sq_nonneg _)]
    have hmono : ∫ z in Set.Ioc y 1, ‖dyFun g z‖ ^ 2 ≤ ∫ z in Set.Ioc 0 1, ‖dyFun g z‖ ^ 2 :=
      setIntegral_mono_set (hint_dy2_Icc.mono_set hsub0_icc)
        (ae_of_all _ fun z ↦ sq_nonneg _) hsub0.eventuallySubset
    exact hsq.trans (mul_le_mul_of_nonneg_left hmono (by linarith [hy.2]))

/-- Sharp channel Poincaré inequality `‖g‖²_{L²[-1,1]} ≤ (1 / 2) ‖∂_y g‖²_{L²[-1,1]}` for complex
functions `g` vanishing at `y = ±1`. -/
theorem yNormSq_channel_le_of_bdry_zero {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure)
    (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, g y = 0) :
    yNormSq .channel g ≤ (1 / 2 : ℝ) * yNormSq .channel (dyFun g) := by
  have hm1 : g (-1) = 0 := hbdry (-1) (by simp)
  have hp1 : g 1 = 0 := hbdry 1 (by simp)
  have hpt := channel_poincare_pointwise hg_diff hdy hm1 hp1
  have hint_dy2 : Integrable (fun z ↦ ‖dyFun g z‖ ^ 2) VerticalDomain.channel.measure :=
    integrable_norm_sq_of_memLp hdy
  have hint_dy2_Icc : IntegrableOn (fun z ↦ ‖dyFun g z‖ ^ 2) (Set.Icc (-1) 1) volume := by
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hint_dy2
  have hg_mem : MemLp g 2 VerticalDomain.channel.measure := by
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_diff.continuous.continuousOn
    exact MemLp.of_bound hg_diff.continuous.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun y hy ↦ hC y hy))
  have hint_g2_Icc : IntegrableOn (fun z ↦ ‖g z‖ ^ 2) (Set.Icc (-1) 1) volume := by
    have h := integrable_norm_sq_of_memLp hg_mem
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at h
  have hsub1 : Set.Ioc (-1 : ℝ) 0 ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun z hz ↦ ⟨le_of_lt hz.1, hz.2.trans zero_le_one⟩
  have hsub2 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun z hz ↦ ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_of_lt hz.1), hz.2⟩
  let A : ℝ := ∫ z in Set.Ioc (-1 : ℝ) 0, ‖dyFun g z‖ ^ 2
  let B : ℝ := ∫ z in Set.Ioc (0 : ℝ) 1, ‖dyFun g z‖ ^ 2
  have hint_g_left : IntegrableOn (fun y ↦ ‖g y‖ ^ 2) (Set.Ioc (-1) 0) volume :=
    hint_g2_Icc.mono_set hsub1
  have hint_g_right : IntegrableOn (fun y ↦ ‖g y‖ ^ 2) (Set.Ioc 0 1) volume :=
    hint_g2_Icc.mono_set hsub2
  have hint_lin1 : IntegrableOn (fun y : ℝ ↦ (1 + y) * A) (Set.Ioc (-1) 0) volume :=
    ((continuous_const.add continuous_id).mul continuous_const).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_lin2 : IntegrableOn (fun y : ℝ ↦ (1 - y) * B) (Set.Ioc 0 1) volume :=
    ((continuous_const.sub continuous_id).mul continuous_const).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hleft_int : ∫ y in Set.Ioc (-1 : ℝ) 0, ‖g y‖ ^ 2 ≤ (1 / 2 : ℝ) * A := by
    have hle : ∫ y in Set.Ioc (-1 : ℝ) 0, ‖g y‖ ^ 2 ≤
        ∫ y in Set.Ioc (-1 : ℝ) 0, (1 + y) * A :=
      setIntegral_mono_on hint_g_left hint_lin1 measurableSet_Ioc
        fun y hy ↦ hpt.1 y ⟨le_of_lt hy.1, hy.2⟩
    have heval : ∫ y in Set.Ioc (-1 : ℝ) 0, (1 + y) * A = (1 / 2 : ℝ) * A := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        intervalIntegral.integral_mul_const]
      have hprim : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2) (1 + y) y := by
        intro y
        have h1 : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
        have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
          have hs : (fun z : ℝ ↦ z ^ 2 / 2) = fun z ↦ (1 / 2 : ℝ) * (z * z) :=
            funext fun z ↦ by ring
          rw [hs]
          have hmul := ((hasDerivAt_id y).mul (hasDerivAt_id y)).const_mul (1 / 2 : ℝ)
          refine hmul.congr_deriv ?_
          simp only [id_eq]
          ring
        exact h1.add h2
      have hi : IntervalIntegrable (fun y : ℝ ↦ 1 + y) volume (-1) 0 :=
        (continuous_const.add continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y) hi]
      ring
    exact hle.trans_eq heval
  have hright_int : ∫ y in Set.Ioc (0 : ℝ) 1, ‖g y‖ ^ 2 ≤ (1 / 2 : ℝ) * B := by
    have hle : ∫ y in Set.Ioc (0 : ℝ) 1, ‖g y‖ ^ 2 ≤
        ∫ y in Set.Ioc (0 : ℝ) 1, (1 - y) * B :=
      setIntegral_mono_on hint_g_right hint_lin2 measurableSet_Ioc
        fun y hy ↦ hpt.2 y ⟨le_of_lt hy.1, hy.2⟩
    have heval : ∫ y in Set.Ioc (0 : ℝ) 1, (1 - y) * B = (1 / 2 : ℝ) * B := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_mul_const]
      have hprim : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - y) y := by
        intro y
        have h1 : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
        have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
          have hs : (fun z : ℝ ↦ z ^ 2 / 2) = fun z ↦ (1 / 2 : ℝ) * (z * z) :=
            funext fun z ↦ by ring
          rw [hs]
          have hmul := ((hasDerivAt_id y).mul (hasDerivAt_id y)).const_mul (1 / 2 : ℝ)
          refine hmul.congr_deriv ?_
          simp only [id_eq]
          ring
        exact h1.sub h2
      have hi : IntervalIntegrable (fun y : ℝ ↦ 1 - y) volume 0 1 :=
        (continuous_const.sub continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y) hi]
      ring
    exact hle.trans_eq heval
  have hdisj : Disjoint (Set.Ioc (-1 : ℝ) 0) (Set.Ioc (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2.1
  have hunion_g : ∫ y in Set.Icc (-1 : ℝ) 1, ‖g y‖ ^ 2 =
      (∫ y in Set.Ioc (-1 : ℝ) 0, ‖g y‖ ^ 2) + (∫ y in Set.Ioc (0 : ℝ) 1, ‖g y‖ ^ 2) := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union hdisj measurableSet_Ioc hint_g_left hint_g_right]
  have hunion_dy : ∫ z in Set.Icc (-1 : ℝ) 1, ‖dyFun g z‖ ^ 2 = A + B := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union hdisj measurableSet_Ioc
        (hint_dy2_Icc.mono_set hsub1) (hint_dy2_Icc.mono_set hsub2)]
  rw [yNormSq_def, yNormSq_def, VerticalDomain.measure_def, VerticalDomain.domainSet_channel,
    hunion_g, hunion_dy]
  linarith

private theorem dyFun_ofReal_tp (g : ℝ → ℝ) :
    dyFun (fun y : ℝ ↦ (g y : ℂ)) = fun y ↦ ((dyFun g y : ℝ) : ℂ) := by
  ext y
  rw [dyFun_apply, dyFun_apply]
  by_cases hd : DifferentiableAt ℝ g y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ (g z : ℂ)) y := fun hc ↦
      hd (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd',
      Complex.ofReal_zero]

/-- Sharp channel Poincaré inequality `‖g‖²_{L²[-1,1]} ≤ (1 / 2) ‖∂_y g‖²_{L²[-1,1]}` for real
functions `g` vanishing at `y = ±1`. -/
theorem yNormSq_channel_le_of_bdry_zero_real {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure)
    (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, g y = 0) :
    yNormSq .channel g ≤ (1 / 2 : ℝ) * yNormSq .channel (dyFun g) := by
  let gC : ℝ → ℂ := fun y ↦ (g y : ℂ)
  have hgC_diff : Differentiable ℝ gC := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).differentiableAt
  have hdyC : MemLp (dyFun gC) 2 VerticalDomain.channel.measure := by
    rw [dyFun_ofReal_tp]
    exact memLp_ofReal_t hdy
  have hC := yNormSq_channel_le_of_bdry_zero hgC_diff hdyC (fun y hy ↦ by simp [gC, hbdry y hy])
  have hdy_eq : dyFun gC = fun y ↦ ((dyFun g y : ℝ) : ℂ) := dyFun_ofReal_tp g
  rw [hdy_eq, yNormSq_ofReal, yNormSq_ofReal] at hC
  exact hC

end Papers.arxiv_2610_07598
