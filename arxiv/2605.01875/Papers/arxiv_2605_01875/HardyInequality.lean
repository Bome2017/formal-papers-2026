module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Hardy Criticality in
   Axisymmetric Swirl", arXiv:2605.01875, https://arxiv.org/abs/2605.01875. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_01875.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sharp Weighted Hardy Inequalities and Two-Scale Near-Extremizers

One- and two-dimensional weighted Hardy inequalities on the meridional half-plane
$(0, \infty) \times \mathbb{R}$ with sharp constant $4 / (\alpha - 1)^2$ for $\alpha > 1$,
together with the explicit smooth compactly supported tensor-product near-extremizer family
$H_{R, L}(r, z) = h_R(r)\,\eta(z / L)$ and its asymptotic diffusion-to-gradient ratios as
$R = L \to \infty$ and as $L \to 0^+$.

## Main declarations

* `Papers.arxiv_2605_01875.weighted_hardy_1d_interval`,
  `Papers.arxiv_2605_01875.weighted_hardy_1d_interval_le`,
  `Papers.arxiv_2605_01875.weighted_hardy_1d_Ioi`:
  exact 1D completing-the-square identity on $[a, b] \subset (0, \infty)$ and sharp 1D weighted
  Hardy inequality on $(0, \infty)$ for $\alpha > 1$.
* `Papers.arxiv_2605_01875.weighted_hardy_inequality_of_integrable`,
  `Papers.arxiv_2605_01875.weighted_hardy_inequality`:
  sharp 2D weighted Hardy inequality on $(0, \infty) \times \mathbb{R}$ for radially $C^1$
  weighted-integrable functions and for smooth compactly supported meridional functions.
* `Papers.arxiv_2605_01875.cutoffAwayFromAxis`,
  `Papers.arxiv_2605_01875.cutoffLargeRadius`,
  `Papers.arxiv_2605_01875.radialHardyExtremizer`,
  `Papers.arxiv_2605_01875.axialPlateau`,
  `Papers.arxiv_2605_01875.hardyNearExtremizer`:
  explicit cutoffs and two-scale near-extremizers $H_{R, L}(r, z) = h_R(r)\,\eta(z / L)$.
* `Papers.arxiv_2605_01875.radialHardyExtremizer_mass_bounds`,
  `Papers.arxiv_2605_01875.radialHardyExtremizer_grad_bounds`,
  `Papers.arxiv_2605_01875.radialHardyExtremizer_weightedL2_bound`,
  `Papers.arxiv_2605_01875.radialHardyExtremizer_weightedL2_pos`:
  asymptotic radial weighted integral bounds for $h_R$ ($R \ge 4$).
* `Papers.arxiv_2605_01875.weighted_hardy_sharp`:
  sharpness of the constant $4 / (\alpha - 1)^2$ on $C_c^\infty((0, \infty) \times \mathbb{R})$.
* `Papers.arxiv_2605_01875.hardyNearExtremizer_grad_pos`,
  `Papers.arxiv_2605_01875.tendsto_diffusionForm_div_grad_hardyNearExtremizer_large`,
  `Papers.arxiv_2605_01875.tendsto_diffusionForm_div_grad_hardyNearExtremizer_small_axial`:
  positivity and exact asymptotic limits of $\mathcal{D}_{\alpha, p}[H_{R, L}] /
  \int |\nabla H_{R, L}|^2\,d\mu_\alpha$ for the radial ($R = L \to \infty$) and axial
  ($R = 4, L \to 0^+$) regimes.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  * Section 2, Lemma 2.3:
    `weighted_hardy_inequality`, `weighted_hardy_sharp`, `radialHardyExtremizer`,
    `radialHardyExtremizer_mass_bounds`, `radialHardyExtremizer_grad_bounds`.
  * Section 3, Theorem 3.3 proof (`\label{thm:phase}`, `H_{R,L}(r,z) = h_R(r)\eta(z/L)`):
    `axialPlateau`, `hardyNearExtremizer`, `radialHardyExtremizer_weightedL2_bound`,
    `tendsto_diffusionForm_div_grad_hardyNearExtremizer_large`,
    `tendsto_diffusionForm_div_grad_hardyNearExtremizer_small_axial`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2605_01875

/-! ### Auxiliary measure-theoretic convergence helpers -/

private lemma tendsto_intervalIntegral_nhdsGT_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Ioc (0 : ℝ) b)) :
    Tendsto (fun a ↦ ∫ r in a..b, f r) (𝓝[>] 0) (𝓝 (∫ r in Ioc (0 : ℝ) b, f r)) := by
  have hdom : Tendsto (fun a ↦ ∫ r : ℝ, (Ioc a b).indicator f r) (𝓝[>] 0)
      (𝓝 (∫ r : ℝ, (Ioc (0 : ℝ) b).indicator f r)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ ‖(Ioc (0 : ℝ) b).indicator f r‖) ?_ ?_
      (hf.integrable_indicator measurableSet_Ioc).norm ?_
    · filter_upwards [Ioo_mem_nhdsGT hb] with a ha
      exact ((hf.mono_set (Ioc_subset_Ioc_left ha.1.le)).integrable_indicator
        measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hb] with a ha
      filter_upwards with r
      by_cases hr : r ∈ Ioc a b
      · have hr0 : r ∈ Ioc (0 : ℝ) b := ⟨ha.1.trans hr.1, hr.2⟩
        simp [hr, hr0]
      · simp [hr]
    · filter_upwards with r
      by_cases hr : r ∈ Ioc (0 : ℝ) b
      · have hev : (fun a ↦ (Ioc a b).indicator f r) =ᶠ[𝓝[>] 0] fun _ ↦ f r := by
          filter_upwards [Ioo_mem_nhdsGT hr.1] with a ha
          simp [ha.2, hr.2]
        simpa [hr] using hev.tendsto
      · have hev : (fun a ↦ (Ioc a b).indicator f r) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with a ha
          have hnot : r ∉ Ioc a b := fun hmem ↦ hr ⟨lt_trans ha hmem.1, hmem.2⟩
          simp [hnot]
        simpa [hr] using hev.tendsto
  rw [integral_indicator measurableSet_Ioc] at hdom
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with a ha
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha.2.le]

private lemma tendsto_setIntegral_Ioc_atTop {f : ℝ → ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Tendsto (fun n ↦ ∫ r in Ioc (0 : ℝ) (b n), f r) atTop (𝓝 (∫ r in Ioi (0 : ℝ), f r)) := by
  have hdom : Tendsto (fun n ↦ ∫ r : ℝ, (Ioc (0 : ℝ) (b n)).indicator f r) atTop
      (𝓝 (∫ r : ℝ, (Ioi (0 : ℝ)).indicator f r)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ ‖(Ioi (0 : ℝ)).indicator f r‖)
      (Eventually.of_forall fun n ↦
        ((hf.mono_set Ioc_subset_Ioi_self).integrable_indicator
          measurableSet_Ioc).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ Ioc (0 : ℝ) (b n)
        · simp [hr, Ioc_subset_Ioi_self hr]
        · simp [hr])
      (hf.integrable_indicator measurableSet_Ioi).norm ?_
    filter_upwards with r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · have hev : (fun n ↦ (Ioc (0 : ℝ) (b n)).indicator f r) =ᶠ[atTop] fun _ ↦ f r := by
        filter_upwards [hb (eventually_ge_atTop r)] with n hn
        have hmem : r ∈ Ioc (0 : ℝ) (b n) := ⟨hr, hn⟩
        simp [hmem]
      simpa [hr] using hev.tendsto
    · have hev : (fun n ↦ (Ioc (0 : ℝ) (b n)).indicator f r) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
        filter_upwards with n
        have hnot : r ∉ Ioc (0 : ℝ) (b n) := fun hmem ↦ hr hmem.1
        simp [hnot]
      simpa [hr] using hev.tendsto
  rw [integral_indicator measurableSet_Ioi] at hdom
  refine hdom.congr fun n ↦ ?_
  rw [integral_indicator measurableSet_Ioc]

/-! ### Sharp one- and two-dimensional weighted Hardy inequalities -/

/-- Exact completing-the-square identity for the one-dimensional weighted Hardy inequality on a
closed interval $[a, b] \subset (0, \infty)$ for any weight exponent $\alpha \in \mathbb{R}$. -/
theorem weighted_hardy_1d_interval (α a b : ℝ) (ha : 0 < a) (hab : a ≤ b) {h h' : ℝ → ℝ}
    (hh : ∀ r ∈ Icc a b, HasDerivAt h (h' r) r)
    (hh' : ContinuousOn h' (Icc a b)) :
    ((α - 1) ^ 2 / 4) * (∫ r in a..b, h r ^ 2 * r ^ (α - 2)) +
        (∫ r in a..b, (h' r + ((α - 1) / (2 * r)) * h r) ^ 2 * r ^ α) +
        ((α - 1) / 2) * a ^ (α - 1) * h a ^ 2 =
      (∫ r in a..b, h' r ^ 2 * r ^ α) + ((α - 1) / 2) * b ^ (α - 1) * h b ^ 2 := by
  have hcont_h : ContinuousOn h (Icc a b) := fun r hr ↦
    (hh r hr).continuousAt.continuousWithinAt
  have hpos_r : ∀ r ∈ Icc a b, 0 < r := fun r hr ↦ lt_of_lt_of_le ha hr.1
  have hne_r : ∀ r ∈ Icc a b, r ≠ 0 := fun r hr ↦ (hpos_r r hr).ne'
  have hint1 : IntervalIntegrable (fun r ↦ h r ^ 2 * r ^ (α - 2)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((hcont_h.pow 2).mul (continuousOn_id.rpow_const fun r hr ↦
      Or.inl (hne_r r hr))).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun r ↦ h' r ^ 2 * r ^ α) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((hh'.pow 2).mul (continuousOn_id.rpow_const fun r hr ↦
      Or.inl (hne_r r hr))).integrableOn_Icc
  have hint_cross : IntervalIntegrable (fun r ↦ (α - 1) * h r * h' r * r ^ (α - 1))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (((continuousOn_const.mul hcont_h).mul hh').mul (continuousOn_id.rpow_const fun r hr ↦
      Or.inl (hne_r r hr))).integrableOn_Icc
  have h_mul1 : IntervalIntegrable (fun r ↦ ((α - 1) ^ 2 / 2) * (h r ^ 2 * r ^ (α - 2)))
      volume a b := hint1.const_mul _
  have h_mul2 : IntervalIntegrable (fun r ↦ ((α - 1) ^ 2 / 4) * (h r ^ 2 * r ^ (α - 2)))
      volume a b := hint1.const_mul _
  have hftc : ∫ r in a..b,
      (((α - 1) ^ 2 / 2) * (h r ^ 2 * r ^ (α - 2)) + (α - 1) * h r * h' r * r ^ (α - 1)) =
      ((α - 1) / 2) * b ^ (α - 1) * h b ^ 2 - ((α - 1) / 2) * a ^ (α - 1) * h a ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r ↦ ((α - 1) / 2) * r ^ (α - 1) * h r ^ 2) hab ?_ ?_ (h_mul1.add hint_cross)
    · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (hne_r r hr))).mul (hcont_h.pow 2))
    · intro r hr
      have hrcc : r ∈ Icc a b := Ioo_subset_Icc_self hr
      have hdr := Real.hasDerivAt_rpow_const (x := r) (p := α - 1) (Or.inl (hne_r r hrcc))
      have hdh2 : HasDerivAt (fun x ↦ h x ^ 2) (2 * h r * h' r) r := by
        convert (hh r hrcc).pow 2 using 1
        ring
      convert (hdr.const_mul ((α - 1) / 2)).fun_mul hdh2 using 1
      have hsub : α - 1 - 1 = α - 2 := by ring
      rw [hsub]
      ring
  have hsq : ∫ r in a..b, (h' r + ((α - 1) / (2 * r)) * h r) ^ 2 * r ^ α =
      ∫ r in a..b, (h' r ^ 2 * r ^ α + (α - 1) * h r * h' r * r ^ (α - 1) +
        ((α - 1) ^ 2 / 4) * (h r ^ 2 * r ^ (α - 2))) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hab] at hr
    have hrpos := hpos_r r hr
    have hdiv1 : r ^ α / r = r ^ (α - 1) := by
      rw [Real.rpow_sub hrpos, Real.rpow_one]
    have hdiv2 : r ^ α / r ^ 2 = r ^ (α - 2) := by
      rw [Real.rpow_sub hrpos, Real.rpow_two]
    calc (h' r + ((α - 1) / (2 * r)) * h r) ^ 2 * r ^ α
        = h' r ^ 2 * r ^ α + (α - 1) * h r * h' r * (r ^ α / r) +
          ((α - 1) ^ 2 / 4) * (h r ^ 2 * (r ^ α / r ^ 2)) := by
            field_simp [hrpos.ne']
            ring
      _ = h' r ^ 2 * r ^ α + (α - 1) * h r * h' r * r ^ (α - 1) +
          ((α - 1) ^ 2 / 4) * (h r ^ 2 * r ^ (α - 2)) := by
            rw [hdiv1, hdiv2]
  rw [intervalIntegral.integral_add h_mul1 hint_cross, intervalIntegral.integral_const_mul] at hftc
  rw [hsq, intervalIntegral.integral_add (hint2.add hint_cross) h_mul2,
    intervalIntegral.integral_add hint2 hint_cross, intervalIntegral.integral_const_mul]
  linarith

/-- One-dimensional weighted Hardy inequality on a closed interval $[a, b] \subset (0, \infty)$
for $\alpha > 1$, with upper-endpoint boundary term $(2 / (\alpha - 1))\,b^{\alpha - 1} h(b)^2$. -/
theorem weighted_hardy_1d_interval_le {α a b : ℝ} (hα : 1 < α) (ha : 0 < a) (hab : a ≤ b)
    {h h' : ℝ → ℝ} (hh : ∀ r ∈ Icc a b, HasDerivAt h (h' r) r)
    (hh' : ContinuousOn h' (Icc a b)) :
    ∫ r in a..b, h r ^ 2 * r ^ (α - 2) ≤
      (4 / (α - 1) ^ 2) * (∫ r in a..b, h' r ^ 2 * r ^ α) +
        (2 / (α - 1)) * b ^ (α - 1) * h b ^ 2 := by
  have hid := weighted_hardy_1d_interval α a b ha hab hh hh'
  have hsq_nonneg : 0 ≤ ∫ r in a..b, (h' r + ((α - 1) / (2 * r)) * h r) ^ 2 * r ^ α := by
    refine intervalIntegral.integral_nonneg hab fun r hr ↦ ?_
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (ha.trans_le hr.1).le α)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have ha_nonneg : 0 ≤ ((α - 1) / 2) * a ^ (α - 1) * h a ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ha.le _)) (sq_nonneg _)
  have hbound : ((α - 1) ^ 2 / 4) * (∫ r in a..b, h r ^ 2 * r ^ (α - 2)) ≤
      (∫ r in a..b, h' r ^ 2 * r ^ α) + ((α - 1) / 2) * b ^ (α - 1) * h b ^ 2 := by
    linarith
  have hpos : 0 < (α - 1) ^ 2 / 4 := by positivity
  calc ∫ r in a..b, h r ^ 2 * r ^ (α - 2)
      ≤ ((∫ r in a..b, h' r ^ 2 * r ^ α) + ((α - 1) / 2) * b ^ (α - 1) * h b ^ 2) /
          ((α - 1) ^ 2 / 4) := (le_div_iff₀' hpos).mpr hbound
    _ = (4 / (α - 1) ^ 2) * (∫ r in a..b, h' r ^ 2 * r ^ α) +
          (2 / (α - 1)) * b ^ (α - 1) * h b ^ 2 := by
        field_simp [hα1.ne']
        ring

/-- One-dimensional sharp weighted Hardy inequality on $(0, \infty)$ for $\alpha > 1$ and any
$C^1((0, \infty))$ function with finite weighted $L^2$ and weighted derivative norms. -/
theorem weighted_hardy_1d_Ioi {α : ℝ} (hα : 1 < α) {h h' : ℝ → ℝ}
    (hh : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt h (h' r) r)
    (hh' : ContinuousOn h' (Ioi (0 : ℝ)))
    (hint0 : IntegrableOn (fun r ↦ h r ^ 2 * r ^ (α - 2)) (Ioi (0 : ℝ)))
    (hint1 : IntegrableOn (fun r ↦ h' r ^ 2 * r ^ α) (Ioi (0 : ℝ))) :
    ∫ r in Ioi (0 : ℝ), h r ^ 2 * r ^ (α - 2) ≤
      (4 / (α - 1) ^ 2) * ∫ r in Ioi (0 : ℝ), h' r ^ 2 * r ^ α := by
  have hIoc_b : ∀ b : ℝ, 1 ≤ b →
      ∫ r in Ioc (0 : ℝ) b, h r ^ 2 * r ^ (α - 2) ≤
        (4 / (α - 1) ^ 2) * (∫ r in Ioc (0 : ℝ) b, h' r ^ 2 * r ^ α) +
          (2 / (α - 1)) * b ^ (α - 1) * h b ^ 2 := by
    intro b hb
    have hbpos : 0 < b := zero_lt_one.trans_le hb
    have hlim_le : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        ∫ r in a..b, h r ^ 2 * r ^ (α - 2) ≤
          (4 / (α - 1) ^ 2) * (∫ r in a..b, h' r ^ 2 * r ^ α) +
            (2 / (α - 1)) * b ^ (α - 1) * h b ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT hbpos] with a ha
      exact weighted_hardy_1d_interval_le hα ha.1 ha.2.le
        (fun r hr ↦ hh r (lt_of_lt_of_le ha.1 hr.1))
        (hh'.mono fun r hr ↦ lt_of_lt_of_le ha.1 hr.1)
    have ht0 := tendsto_intervalIntegral_nhdsGT_zero hbpos (hint0.mono_set Ioc_subset_Ioi_self)
    have ht1 := tendsto_intervalIntegral_nhdsGT_zero hbpos (hint1.mono_set Ioc_subset_Ioi_self)
    have hrhs := (ht1.const_mul (4 / (α - 1) ^ 2)).add
      (tendsto_const_nhds (x := (2 / (α - 1)) * b ^ (α - 1) * h b ^ 2))
    exact le_of_tendsto_of_tendsto ht0 hrhs hlim_le
  have hex_b : ∀ N : ℕ, ∃ r : ℝ,
      (N : ℝ) + 1 ≤ r ∧ r ^ (α - 1) * h r ^ 2 < 1 / ((N : ℝ) + 1) := by
    intro N
    by_contra hno
    push Not at hno
    set R : ℝ := (N : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    have h_inv_le : ∀ M : ℝ, R ≤ M →
        (1 / R) * Real.log (M / R) ≤ ∫ r in Ioi (0 : ℝ), h r ^ 2 * r ^ (α - 2) := by
      intro M hRM
      have hM_pos : 0 < M := lt_of_lt_of_le hR_pos hRM
      have hlog : (1 / R) * Real.log (M / R) = ∫ r in R..M, (1 / R) * r⁻¹ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hR_pos hM_pos]
      rw [hlog, intervalIntegral.integral_of_le hRM]
      have hle_int : ∫ r in Ioc R M, (1 / R) * r⁻¹ ≤
          ∫ r in Ioc R M, h r ^ 2 * r ^ (α - 2) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun r hr ↦ ?_
        · exact ((continuousOn_id.inv₀ fun r (hr : r ∈ Icc R M) ↦
            (lt_of_lt_of_le hR_pos hr.1).ne').const_mul _).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        · exact hint0.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR_pos.le))
        · have hrpos : 0 < r := lt_trans hR_pos hr.1
          have hr1 : r ^ (α - 1) = r ^ (α - 2) * r := by
            conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hrpos, Real.rpow_one]
          calc (1 / R) * r⁻¹ ≤ (r ^ (α - 1) * h r ^ 2) * r⁻¹ :=
                mul_le_mul_of_nonneg_right (hno r hr.1.le) (inv_nonneg.mpr hrpos.le)
            _ = h r ^ 2 * r ^ (α - 2) := by
                rw [hr1]
                field_simp [hrpos.ne']
      refine hle_int.trans ?_
      exact setIntegral_mono_set hint0
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _))
        (Eventually.of_forall fun r hr ↦ Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR_pos.le) hr)
    set I0 : ℝ := ∫ r in Ioi (0 : ℝ), h r ^ 2 * r ^ (α - 2)
    have h_large : ∃ M : ℝ, R ≤ M ∧ I0 < (1 / R) * Real.log (M / R) := by
      refine ⟨R * Real.exp (R * (max I0 0 + 1)), ?_, ?_⟩
      · have hexp : 1 ≤ Real.exp (R * (max I0 0 + 1)) := Real.one_le_exp (by positivity)
        nlinarith
      · have hdiv : (R * Real.exp (R * (max I0 0 + 1))) / R = Real.exp (R * (max I0 0 + 1)) :=
          mul_div_cancel_left₀ _ hR_pos.ne'
        rw [hdiv, Real.log_exp, ← mul_assoc, one_div_mul_cancel hR_pos.ne', one_mul]
        linarith [le_max_left I0 0]
    obtain ⟨M, hRM, hlt⟩ := h_large
    exact absurd (h_inv_le M hRM) (not_le.mpr hlt)
  choose b hb_ge hb_lt using hex_b
  have hb_ge1 : ∀ n : ℕ, 1 ≤ b n := fun n ↦ by
    linarith [hb_ge n, Nat.cast_nonneg (α := ℝ) n]
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_atTop.mpr fun C ↦ ⟨Nat.ceil (max C 0), fun n hn ↦ by
      have h1 : max C 0 ≤ (n : ℝ) := Nat.ceil_le.mp hn
      linarith [le_max_left C 0, hb_ge n]⟩
  have hb_bd_tend : Tendsto (fun n ↦ b n ^ (α - 1) * h (b n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hb_ge1 n]) _)
      (sq_nonneg _)) (fun n ↦ (hb_lt n).le) ?_
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
    simpa [one_div] using ht
  have hlim0 := tendsto_setIntegral_Ioc_atTop hb_top hint0
  have hlim1 := tendsto_setIntegral_Ioc_atTop hb_top hint1
  have hrhs_tend : Tendsto (fun n ↦
      (4 / (α - 1) ^ 2) * (∫ r in Ioc (0 : ℝ) (b n), h' r ^ 2 * r ^ α) +
        (2 / (α - 1)) * (b n ^ (α - 1) * h (b n) ^ 2)) atTop
      (𝓝 ((4 / (α - 1) ^ 2) * (∫ r in Ioi (0 : ℝ), h' r ^ 2 * r ^ α) +
        (2 / (α - 1)) * 0)) :=
    (hlim1.const_mul (4 / (α - 1) ^ 2)).add (hb_bd_tend.const_mul (2 / (α - 1)))
  rw [mul_zero, add_zero] at hrhs_tend
  refine le_of_tendsto_of_tendsto hlim0 hrhs_tend (Eventually.of_forall fun n ↦ ?_)
  have hstep := hIoc_b (b n) (hb_ge1 n)
  linarith

/-- Two-dimensional weighted Hardy inequality on $(0, \infty) \times \mathbb{R}$ for $\alpha > 1$
and any function differentiable on $(0, \infty) \times \mathbb{R}$ with radially continuous
$\partial_r h$ and finite weighted $L^2$ and radial-derivative integrals. -/
theorem weighted_hardy_inequality_of_integrable {α : ℝ} (hα : 1 < α) {h : ℝ × ℝ → ℝ}
    (hh_diff : ∀ p ∈ meridionalHalfPlane, DifferentiableAt ℝ h p)
    (hh_cont : ∀ z : ℝ, ContinuousOn (fun r ↦ partialRho h (r, z)) (Ioi (0 : ℝ)))
    (hint0 : IntegrableOn (fun p ↦ h p ^ 2 * p.1 ^ (α - 2)) meridionalHalfPlane)
    (hint1 : IntegrableOn (fun p ↦ partialRho h p ^ 2 * p.1 ^ α) meridionalHalfPlane) :
    ∫ p, h p ^ 2 ∂(meridionalMeasure (α - 2)) ≤
      (4 / (α - 1) ^ 2) * ∫ p, partialRho h p ^ 2 ∂(meridionalMeasure α) := by
  rw [integral_meridionalMeasure_fubini_z (α - 2) hint0,
    integral_meridionalMeasure_fubini_z α hint1, ← integral_const_mul]
  have hint0_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint0
  have hint1_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint1
  have hI0 : Integrable (fun z ↦ ∫ r in Ioi (0 : ℝ), h (r, z) ^ 2 * r ^ (α - 2)) :=
    hint0_prod.integral_prod_right
  have hI1 : Integrable (fun z ↦ (4 / (α - 1) ^ 2) *
      ∫ r in Ioi (0 : ℝ), partialRho h (r, z) ^ 2 * r ^ α) :=
    hint1_prod.integral_prod_right.const_mul _
  refine integral_mono_ae hI0 hI1 ?_
  filter_upwards [hint0_prod.prod_left_ae, hint1_prod.prod_left_ae] with z hz0 hz1
  exact weighted_hardy_1d_Ioi hα
    (fun r (hr : 0 < r) ↦
      hasDerivAt_partialRho_slice (hh_diff (r, z) ((mem_meridionalHalfPlane_iff (r, z)).mpr hr)))
    (hh_cont z) hz0 hz1

/-- Two-dimensional weighted Hardy inequality on $(0, \infty) \times \mathbb{R}$ for $\alpha > 1$
and every smooth compactly supported meridional function $h \in C_c^\infty((0, \infty) \times
\mathbb{R})$. -/
theorem weighted_hardy_inequality {α : ℝ} (hα : 1 < α) {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) :
    ∫ p, h p ^ 2 ∂(meridionalMeasure (α - 2)) ≤
      (4 / (α - 1) ^ 2) * ∫ p, partialRho h p ^ 2 ∂(meridionalMeasure α) :=
  weighted_hardy_inequality_of_integrable hα
    (fun p _ ↦ hh.contDiff.differentiable (by simp) p)
    (fun _ ↦ (hh.partialRho_mem.contDiff.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    (hh.integrableOn_sq_mul_rpow (α - 2))
    (hh.partialRho_mem.integrableOn_sq_mul_rpow α)

/-! ### Explicit smooth cutoffs and two-scale near-extremizer family -/

/-- Smooth radial cutoff $\chi(r) = \psi_{\mathrm{st}}(2r - 1)$ vanishing on $(-\infty, 1/2]$ and
equal to $1$ on $[1, \infty)$. -/
def cutoffAwayFromAxis (r : ℝ) : ℝ :=
  Real.smoothTransition (2 * r - 1)

lemma cutoffAwayFromAxis_def (r : ℝ) :
    cutoffAwayFromAxis r = Real.smoothTransition (2 * r - 1) := by
  rfl

/-- Smooth large-radius cutoff $\psi(r) = 1 - \psi_{\mathrm{st}}(r - 1)$ equal to $1$ on
$(-\infty, 1]$ and vanishing on $[2, \infty)$. -/
def cutoffLargeRadius (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (r - 1)

lemma cutoffLargeRadius_def (r : ℝ) :
    cutoffLargeRadius r = 1 - Real.smoothTransition (r - 1) := by
  rfl

/-- Explicit one-dimensional radial Hardy near-extremizer
$h_R(r) = r^{-(\alpha - 1) / 2}\,\chi(r)\,\psi(r / R)$ for $R \ge 4$. -/
def radialHardyExtremizer (α R r : ℝ) : ℝ :=
  r ^ (-((α - 1) / 2)) * cutoffAwayFromAxis r * cutoffLargeRadius (r / R)

lemma radialHardyExtremizer_def (α R r : ℝ) :
    radialHardyExtremizer α R r =
      r ^ (-((α - 1) / 2)) * cutoffAwayFromAxis r * cutoffLargeRadius (r / R) := by
  rfl

/-- Explicit one-dimensional axial plateau
$\eta(z) = \psi_{\mathrm{st}}(z + 2)\,(1 - \psi_{\mathrm{st}}(z - 1))$, supported in $[-2, 2]$ and
equal to $1$ on $[-1, 1]$. -/
def axialPlateau (z : ℝ) : ℝ :=
  Real.smoothTransition (z + 2) * (1 - Real.smoothTransition (z - 1))

lemma axialPlateau_def (z : ℝ) :
    axialPlateau z = Real.smoothTransition (z + 2) * (1 - Real.smoothTransition (z - 1)) := by
  rfl

/-- Explicit two-dimensional tensor-product near-extremizer
$H_{R, L}(r, z) = h_R(r)\,\eta(z / L)$ in $C_c^\infty((0, \infty) \times \mathbb{R})$. -/
def hardyNearExtremizer (α R L : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialHardyExtremizer α R p.1 * axialPlateau (p.2 / L)

lemma hardyNearExtremizer_def (α R L : ℝ) (p : ℝ × ℝ) :
    hardyNearExtremizer α R L p = radialHardyExtremizer α R p.1 * axialPlateau (p.2 / L) := by
  rfl

lemma cutoffAwayFromAxis_nonneg (r : ℝ) : 0 ≤ cutoffAwayFromAxis r :=
  Real.smoothTransition.nonneg _

lemma cutoffAwayFromAxis_le_one (r : ℝ) : cutoffAwayFromAxis r ≤ 1 :=
  Real.smoothTransition.le_one _

lemma cutoffAwayFromAxis_eq_zero {r : ℝ} (hr : r ≤ 1 / 2) : cutoffAwayFromAxis r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutoffAwayFromAxis_eq_one {r : ℝ} (hr : 1 ≤ r) : cutoffAwayFromAxis r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma contDiff_cutoffAwayFromAxis : ContDiff ℝ ∞ cutoffAwayFromAxis := by
  have heq : cutoffAwayFromAxis = fun r ↦ Real.smoothTransition (2 * r - 1) :=
    funext cutoffAwayFromAxis_def
  rw [heq]
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma cutoffLargeRadius_nonneg (r : ℝ) : 0 ≤ cutoffLargeRadius r :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma cutoffLargeRadius_le_one (r : ℝ) : cutoffLargeRadius r ≤ 1 := by
  rw [cutoffLargeRadius_def]
  linarith [Real.smoothTransition.nonneg (r - 1)]

lemma cutoffLargeRadius_eq_one {r : ℝ} (hr : r ≤ 1) : cutoffLargeRadius r = 1 := by
  rw [cutoffLargeRadius_def, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma cutoffLargeRadius_eq_zero {r : ℝ} (hr : 2 ≤ r) : cutoffLargeRadius r = 0 := by
  rw [cutoffLargeRadius_def, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma contDiff_cutoffLargeRadius : ContDiff ℝ ∞ cutoffLargeRadius := by
  have heq : cutoffLargeRadius = fun r ↦ 1 - Real.smoothTransition (r - 1) :=
    funext cutoffLargeRadius_def
  rw [heq]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma radialHardyExtremizer_eq_zero_of_le {α R r : ℝ} (hr : r ≤ 1 / 2) :
    radialHardyExtremizer α R r = 0 := by
  rw [radialHardyExtremizer_def, cutoffAwayFromAxis_eq_zero hr, mul_zero, zero_mul]

lemma radialHardyExtremizer_eq_zero_of_ge {α R r : ℝ} (hR : 0 < R) (hr : 2 * R ≤ r) :
    radialHardyExtremizer α R r = 0 := by
  have hdiv : 2 ≤ r / R := (le_div_iff₀ hR).mpr hr
  rw [radialHardyExtremizer_def, cutoffLargeRadius_eq_zero hdiv, mul_zero]

lemma radialHardyExtremizer_eq_rpow {α R r : ℝ} (hR : 0 < R) (hr1 : 1 ≤ r) (hrR : r ≤ R) :
    radialHardyExtremizer α R r = r ^ (-((α - 1) / 2)) := by
  have hdiv : r / R ≤ 1 := (div_le_one hR).mpr hrR
  rw [radialHardyExtremizer_def, cutoffAwayFromAxis_eq_one hr1, cutoffLargeRadius_eq_one hdiv,
    mul_one, mul_one]

lemma radialHardyExtremizer_nonneg (α R r : ℝ) : 0 ≤ radialHardyExtremizer α R r := by
  rcases le_or_gt r (1 / 2) with hr | hr
  · rw [radialHardyExtremizer_eq_zero_of_le hr]
  · rw [radialHardyExtremizer_def]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (cutoffAwayFromAxis_nonneg r))
      (cutoffLargeRadius_nonneg (r / R))

lemma radialHardyExtremizer_le_rpow {α R r : ℝ} (hr : 0 < r) :
    radialHardyExtremizer α R r ≤ r ^ (-((α - 1) / 2)) := by
  rw [radialHardyExtremizer_def]
  have hrp : 0 ≤ r ^ (-((α - 1) / 2)) := Real.rpow_nonneg hr.le _
  have h1 : r ^ (-((α - 1) / 2)) * cutoffAwayFromAxis r ≤ r ^ (-((α - 1) / 2)) := by
    nlinarith [cutoffAwayFromAxis_le_one r]
  have h2 : 0 ≤ r ^ (-((α - 1) / 2)) * cutoffAwayFromAxis r :=
    mul_nonneg hrp (cutoffAwayFromAxis_nonneg r)
  nlinarith [cutoffLargeRadius_le_one (r / R)]

/-- Smoothness of the one-dimensional radial Hardy near-extremizer $h_R$ on $\mathbb{R}$. -/
theorem contDiff_radialHardyExtremizer (α R : ℝ) :
    ContDiff ℝ ∞ (radialHardyExtremizer α R) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r (1 / 2) with hr | hr
  · have hev : radialHardyExtremizer α R =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      exact radialHardyExtremizer_eq_zero_of_le hs.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr_ne : r ≠ 0 := by linarith
    have heq : radialHardyExtremizer α R =
        fun s ↦ s ^ (-((α - 1) / 2)) * cutoffAwayFromAxis s * cutoffLargeRadius (s / R) :=
      funext (radialHardyExtremizer_def α R)
    rw [heq]
    have h1 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ (-((α - 1) / 2))) r :=
      Real.contDiffAt_rpow_const_of_ne hr_ne
    have h2 : ContDiffAt ℝ ∞ cutoffAwayFromAxis r := contDiff_cutoffAwayFromAxis.contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ cutoffLargeRadius (s / R)) r :=
      contDiff_cutoffLargeRadius.contDiffAt.comp r (contDiffAt_id.div_const R)
    exact (h1.mul h2).mul h3

lemma deriv_radialHardyExtremizer_eq_zero_of_le {α R r : ℝ} (hr : r ≤ 1 / 2) :
    deriv (radialHardyExtremizer α R) r = 0 := by
  have hmin : IsLocalMin (radialHardyExtremizer α R) r :=
    Eventually.of_forall fun x ↦ by
      rw [radialHardyExtremizer_eq_zero_of_le hr]
      exact radialHardyExtremizer_nonneg α R x
  exact hmin.deriv_eq_zero

lemma deriv_radialHardyExtremizer_eq_zero_of_ge {α R r : ℝ} (hR : 0 < R) (hr : 2 * R ≤ r) :
    deriv (radialHardyExtremizer α R) r = 0 := by
  have hmin : IsLocalMin (radialHardyExtremizer α R) r :=
    Eventually.of_forall fun x ↦ by
      rw [radialHardyExtremizer_eq_zero_of_ge hR hr]
      exact radialHardyExtremizer_nonneg α R x
  exact hmin.deriv_eq_zero

/-- Smoothness of the one-dimensional axial plateau $\eta$ on $\mathbb{R}$. -/
theorem contDiff_axialPlateau : ContDiff ℝ ∞ axialPlateau := by
  have heq : axialPlateau =
      fun z ↦ Real.smoothTransition (z + 2) * (1 - Real.smoothTransition (z - 1)) :=
    funext axialPlateau_def
  rw [heq]
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

lemma axialPlateau_nonneg (z : ℝ) : 0 ≤ axialPlateau z := by
  rw [axialPlateau_def]
  exact mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))

lemma axialPlateau_le_one (z : ℝ) : axialPlateau z ≤ 1 := by
  rw [axialPlateau_def]
  have h1 : Real.smoothTransition (z + 2) ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ 1 - Real.smoothTransition (z - 1) :=
    sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have h3 : 1 - Real.smoothTransition (z - 1) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg (z - 1)]
  nlinarith

lemma axialPlateau_eq_zero {z : ℝ} (hz : 2 ≤ |z|) : axialPlateau z = 0 := by
  rw [axialPlateau_def]
  rcases le_abs.mp hz with h | h
  · rw [Real.smoothTransition.one_of_one_le (x := z - 1) (by linarith), sub_self, mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma axialPlateau_eq_one {z : ℝ} (hz : |z| ≤ 1) : axialPlateau z = 1 := by
  have hz' := abs_le.mp hz
  rw [axialPlateau_def, Real.smoothTransition.one_of_one_le (by linarith [hz'.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hz'.2]), sub_zero, mul_one]

/-- For $R \ge 4$ and $L > 0$, the tensor-product near-extremizer $H_{R, L}$ lies in
$C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem isSmoothCompactMeridional_hardyNearExtremizer {α R L : ℝ} (hR : 4 ≤ R) (hL : 0 < L) :
    IsSmoothCompactMeridional (hardyNearExtremizer α R L) := by
  have hRpos : 0 < R := by linarith
  rw [isSmoothCompactMeridional_iff]
  refine ⟨?_, ?_, ?_⟩
  · have heq : hardyNearExtremizer α R L =
        fun p ↦ radialHardyExtremizer α R p.1 * axialPlateau (p.2 / L) :=
      funext (hardyNearExtremizer_def α R L)
    rw [heq]
    exact ((contDiff_radialHardyExtremizer α R).comp contDiff_fst).mul
      (contDiff_axialPlateau.comp (contDiff_snd.div_const L))
  · refine HasCompactSupport.intro
      ((isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2 * R)).prod
        (isCompact_Icc (a := -2 * L) (b := 2 * L)))
      fun p hp ↦ ?_
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
    rcases hp with (hr | hr) | (hz | hz)
    · rw [hardyNearExtremizer_def, radialHardyExtremizer_eq_zero_of_le hr.le, zero_mul]
    · rw [hardyNearExtremizer_def, radialHardyExtremizer_eq_zero_of_ge hRpos hr.le, zero_mul]
    · have habs : 2 ≤ |p.2 / L| := by
        rw [abs_div, abs_of_pos hL, le_div_iff₀ hL]
        exact le_abs.mpr (Or.inr (by linarith))
      rw [hardyNearExtremizer_def, axialPlateau_eq_zero habs, mul_zero]
    · have habs : 2 ≤ |p.2 / L| := by
        rw [abs_div, abs_of_pos hL, le_div_iff₀ hL]
        exact le_abs.mpr (Or.inl (by linarith))
      rw [hardyNearExtremizer_def, axialPlateau_eq_zero habs, mul_zero]
  · have hclosed : IsClosed (Icc (1 / 2 : ℝ) (2 * R) ×ˢ Icc (-2 * L) (2 * L)) :=
      isClosed_Icc.prod isClosed_Icc
    refine Subset.trans (closure_minimal (fun p hp ↦ ?_) hclosed) ?_
    · rw [Function.mem_support, hardyNearExtremizer_def, mul_ne_zero_iff] at hp
      have hr1 : 1 / 2 < p.1 := by
        by_contra hle
        exact hp.1 (radialHardyExtremizer_eq_zero_of_le (not_lt.mp hle))
      have hr2 : p.1 < 2 * R := by
        by_contra hle
        exact hp.1 (radialHardyExtremizer_eq_zero_of_ge hRpos (not_lt.mp hle))
      have hz_abs : |p.2 / L| < 2 := by
        by_contra hle
        exact hp.2 (axialPlateau_eq_zero (not_lt.mp hle))
      rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL, abs_lt] at hz_abs
      exact ⟨⟨hr1.le, hr2.le⟩, ⟨by linarith [hz_abs.1], by linarith [hz_abs.2]⟩⟩
    · intro p hp
      rw [mem_meridionalHalfPlane_iff]
      linarith [hp.1.1]

/-! ### Axial plateau integrals and rescaling identities -/

/-- Integrability of $\eta^2$ on $\mathbb{R}$. -/
theorem axialPlateau_sq_integrable : Integrable (fun z : ℝ ↦ axialPlateau z ^ 2) := by
  refine (contDiff_axialPlateau.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun z hz ↦ ?_)
  have habs : 2 ≤ |z| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with h | h
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  simp [axialPlateau_eq_zero habs]

/-- Integrability of $(\eta')^2$ on $\mathbb{R}$. -/
theorem axialPlateau_deriv_sq_integrable : Integrable (fun z : ℝ ↦ deriv axialPlateau z ^ 2) := by
  have hcont : Continuous (fun z : ℝ ↦ deriv axialPlateau z ^ 2) :=
    (contDiff_axialPlateau.continuous_deriv (by simp)).pow 2
  have hsupp : HasCompactSupport (fun z : ℝ ↦ deriv axialPlateau z ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -3) (b := 3)) fun z hz ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    have hev : axialPlateau =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      rcases hz with h | h
      · filter_upwards [Iio_mem_nhds h] with w hw
        exact axialPlateau_eq_zero (le_abs.mpr (Or.inr (by linarith [hw.out])))
      · filter_upwards [Ioi_mem_nhds h] with w hw
        exact axialPlateau_eq_zero (le_abs.mpr (Or.inl (by linarith [hw.out])))
    simp [hev.deriv_eq]
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Strict positivity of $\int_{\mathbb{R}} \eta(z)^2\,dz$. -/
theorem axialPlateau_sq_integral_pos : 0 < ∫ z : ℝ, axialPlateau z ^ 2 := by
  have h1 : (2 : ℝ) ≤ ∫ z in Icc (-1 : ℝ) 1, axialPlateau z ^ 2 := by
    have hcongr : ∫ z in Icc (-1 : ℝ) 1, axialPlateau z ^ 2 =
        ∫ z in Icc (-1 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
      have habs : |z| ≤ 1 := abs_le.mpr ⟨hz.1, hz.2⟩
      simp [axialPlateau_eq_one habs]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have h2 : ∫ z in Icc (-1 : ℝ) 1, axialPlateau z ^ 2 ≤ ∫ z : ℝ, axialPlateau z ^ 2 :=
    setIntegral_le_integral axialPlateau_sq_integrable (Eventually.of_forall fun _ ↦ sq_nonneg _)
  linarith

/-- Strict positivity of $\int_{\mathbb{R}} (\eta'(z))^2\,dz$. -/
theorem axialPlateau_deriv_sq_integral_pos : 0 < ∫ z : ℝ, deriv axialPlateau z ^ 2 := by
  have hcont : Continuous (deriv axialPlateau) :=
    contDiff_axialPlateau.continuous_deriv (by simp)
  have hint1 : IntervalIntegrable (deriv axialPlateau) volume (0 : ℝ) 2 :=
    hcont.intervalIntegrable 0 2
  have hint2 : IntervalIntegrable (fun z ↦ deriv axialPlateau z ^ 2) volume (0 : ℝ) 2 :=
    (hcont.pow 2).intervalIntegrable 0 2
  have hftc : ∫ z in (0 : ℝ)..2, deriv axialPlateau z = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (contDiff_axialPlateau.differentiable (by simp) z).hasDerivAt) hint1,
      axialPlateau_eq_zero (by norm_num), axialPlateau_eq_one (by norm_num)]
    norm_num
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..2, (deriv axialPlateau z + 1 / 2) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hexp : ∫ z in (0 : ℝ)..2, (deriv axialPlateau z + 1 / 2) ^ 2 =
      (∫ z in (0 : ℝ)..2, deriv axialPlateau z ^ 2) +
        (∫ z in (0 : ℝ)..2, deriv axialPlateau z) + (∫ _ in (0 : ℝ)..2, (1 / 4 : ℝ)) := by
    have hcongr : ∫ z in (0 : ℝ)..2, (deriv axialPlateau z + 1 / 2) ^ 2 =
        ∫ z in (0 : ℝ)..2, (deriv axialPlateau z ^ 2 + deriv axialPlateau z + (1 / 4 : ℝ)) :=
      intervalIntegral.integral_congr fun z _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (hint2.add hint1) intervalIntegrable_const,
      intervalIntegral.integral_add hint2 hint1]
  rw [hexp, hftc, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hle_univ : ∫ z in (0 : ℝ)..2, deriv axialPlateau z ^ 2 ≤
      ∫ z : ℝ, deriv axialPlateau z ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral axialPlateau_deriv_sq_integrable
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  linarith

/-- Rescaling identity $\int_{\mathbb{R}} \eta(z / L)^2\,dz = L \int_{\mathbb{R}} \eta(z)^2\,dz$
for $L > 0$. -/
theorem integral_axialPlateau_div_sq {L : ℝ} (hL : 0 < L) :
    ∫ z : ℝ, axialPlateau (z / L) ^ 2 = L * ∫ z : ℝ, axialPlateau z ^ 2 := by
  simpa [abs_of_pos hL, smul_eq_mul] using
    Measure.integral_comp_div (fun y : ℝ ↦ axialPlateau y ^ 2) L

/-- Rescaling identity
$\int_{\mathbb{R}} \left(\frac{d}{dz}[\eta(z / L)]\right)^2\,dz = L^{-1} \int_{\mathbb{R}}
(\eta'(z))^2\,dz$ for $L > 0$. -/
theorem integral_deriv_axialPlateau_div_sq {L : ℝ} (hL : 0 < L) :
    ∫ z : ℝ, deriv (fun y ↦ axialPlateau (y / L)) z ^ 2 =
      L⁻¹ * ∫ z : ℝ, deriv axialPlateau z ^ 2 := by
  have hderiv : ∀ z : ℝ,
      deriv (fun y ↦ axialPlateau (y / L)) z = L⁻¹ * deriv axialPlateau (z / L) := by
    intro z
    have hd : HasDerivAt (fun y : ℝ ↦ axialPlateau (y / L))
        (deriv axialPlateau (z / L) * (1 / L)) z := by
      simpa [Function.comp_def] using
        ((contDiff_axialPlateau.differentiable (by simp) (z / L)).hasDerivAt).comp z
          ((hasDerivAt_id z).div_const L)
    rw [hd.deriv, one_div, mul_comm]
  have hcongr : (fun z : ℝ ↦ deriv (fun y ↦ axialPlateau (y / L)) z ^ 2) =
      fun z : ℝ ↦ L⁻¹ ^ 2 * deriv axialPlateau (z / L) ^ 2 := by
    ext z
    rw [hderiv z, mul_pow]
  rw [hcongr, integral_const_mul]
  have hcomp : ∫ z : ℝ, deriv axialPlateau (z / L) ^ 2 =
      L * ∫ z : ℝ, deriv axialPlateau z ^ 2 := by
    simpa [abs_of_pos hL, smul_eq_mul] using
      Measure.integral_comp_div (fun y : ℝ ↦ deriv axialPlateau y ^ 2) L
  rw [hcomp, ← mul_assoc]
  congr 1
  field_simp [hL.ne']

/-! ### Radial integral asymptotics for `radialHardyExtremizer` -/

private lemma integrableOn_Ioi_mul_rpow_of_support {f : ℝ → ℝ} {B : ℝ}
    (hf_cont : Continuous f)
    (hf_left : ∀ r ≤ 1 / 2, f r = 0) (hf_right : ∀ r, B ≤ r → f r = 0) (γ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ f r * r ^ γ) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun r : ℝ ↦ f r * r ^ γ) := by
    rw [continuous_iff_continuousAt]
    intro r
    rcases lt_or_ge r (1 / 2) with hr | hr
    · have hev : (fun s : ℝ ↦ f s * s ^ γ) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hr] with s hs
        rw [hf_left s hs.le, zero_mul]
      exact continuousAt_const.congr hev.symm
    · exact hf_cont.continuousAt.mul
        (continuousAt_id.rpow_const (Or.inl (by simp only [id_eq]; linarith)))
  have hsupp : HasCompactSupport (fun r : ℝ ↦ f r * r ^ γ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := B)) fun r hr ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · rw [hf_left r h.le, zero_mul]
    · rw [hf_right r h.le, zero_mul]
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma setIntegral_Ioi_split_radial {g : ℝ → ℝ} {R : ℝ} (hR : 4 ≤ R)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)))
    (hg_left : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), g r = 0)
    (hg_right : ∀ r ∈ Ioi (2 * R), g r = 0) :
    ∫ r in Ioi (0 : ℝ), g r =
      (∫ r in Ioc (1 / 2 : ℝ) 1, g r) + (∫ r in Ioc (1 : ℝ) R, g r) +
        (∫ r in Ioc R (2 * R), g r) := by
  have h1 : Ioi (0 : ℝ) = Ioc 0 (1 / 2) ∪ Ioi (1 / 2) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have h2 : Ioi (1 / 2 : ℝ) = Ioc (1 / 2) 1 ∪ Ioi 1 :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have h3 : Ioi (1 : ℝ) = Ioc 1 R ∪ Ioi R :=
    (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have h4 : Ioi R = Ioc R (2 * R) ∪ Ioi (2 * R) :=
    (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hi_half : IntegrableOn g (Ioi (1 / 2 : ℝ)) :=
    hg_int.mono_set (Ioi_subset_Ioi (by norm_num))
  have hi_one : IntegrableOn g (Ioi (1 : ℝ)) :=
    hg_int.mono_set (Ioi_subset_Ioi zero_le_one)
  have hi_R : IntegrableOn g (Ioi R) :=
    hg_int.mono_set (Ioi_subset_Ioi (by linarith))
  rw [h1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set Ioc_subset_Ioi_self) hi_half,
    setIntegral_eq_zero_of_forall_eq_zero hg_left, zero_add]
  rw [h2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi_half.mono_set Ioc_subset_Ioi_self) hi_one]
  rw [h3, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi_one.mono_set Ioc_subset_Ioi_self) hi_R]
  rw [h4, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi_R.mono_set Ioc_subset_Ioi_self) (hi_R.mono_set (Ioi_subset_Ioi (by linarith))),
    setIntegral_eq_zero_of_forall_eq_zero hg_right, add_zero, add_assoc]

private lemma rpow_sq_mul_rpow_inv {α r : ℝ} (hr : 0 < r) :
    (r ^ (-((α - 1) / 2))) ^ 2 * r ^ (α - 2) = r⁻¹ := by
  rw [sq, ← Real.rpow_add hr, ← Real.rpow_add hr]
  have hexp : -((α - 1) / 2) + -((α - 1) / 2) + (α - 2) = (-1 : ℝ) := by ring
  rw [hexp, Real.rpow_neg_one]

private lemma rpow_deriv_sq_mul_rpow_inv {α r : ℝ} (hr : 0 < r) :
    (r ^ (-((α - 1) / 2) - 1)) ^ 2 * r ^ α = r⁻¹ := by
  rw [sq, ← Real.rpow_add hr, ← Real.rpow_add hr]
  have hexp : (-((α - 1) / 2) - 1) + (-((α - 1) / 2) - 1) + α = (-1 : ℝ) := by ring
  rw [hexp, Real.rpow_neg_one]

private lemma integrableOn_inv_Ioc {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc a b) :=
  (continuousOn_id.inv₀ fun r (hr : r ∈ Icc a b) ↦
    (lt_of_lt_of_le ha hr.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma setIntegral_Ioc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Ioc a b, r⁻¹ = Real.log (b / a) := by
  rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Weighted radial integrability of $h_R(r)^2 r^\gamma$ on $(0, \infty)$ for any $R > 0$ and
$\gamma \in \mathbb{R}$. -/
theorem integrableOn_radialHardyExtremizer_sq_mul_rpow (α γ : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r ↦ radialHardyExtremizer α R r ^ 2 * r ^ γ) (Ioi (0 : ℝ)) := by
  refine integrableOn_Ioi_mul_rpow_of_support (B := max (2 * R) 1)
    ((contDiff_radialHardyExtremizer α R).continuous.pow 2)
    (fun r hr ↦ by simp [Pi.pow_apply, radialHardyExtremizer_eq_zero_of_le hr])
    (fun r hr ↦ by
      simp [Pi.pow_apply, radialHardyExtremizer_eq_zero_of_ge hR ((le_max_left _ _).trans hr)])
    γ

/-- Weighted radial integrability of $(h_R'(r))^2 r^\gamma$ on $(0, \infty)$ for any $R > 0$ and
$\gamma \in \mathbb{R}$. -/
theorem integrableOn_deriv_radialHardyExtremizer_sq_mul_rpow (α γ : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r ↦ deriv (radialHardyExtremizer α R) r ^ 2 * r ^ γ) (Ioi (0 : ℝ)) := by
  refine integrableOn_Ioi_mul_rpow_of_support (B := max (2 * R) 1)
    (((contDiff_radialHardyExtremizer α R).continuous_deriv (by simp)).pow 2)
    (fun r hr ↦ by simp [Pi.pow_apply, deriv_radialHardyExtremizer_eq_zero_of_le hr])
    (fun r hr ↦ by
      simp [Pi.pow_apply,
        deriv_radialHardyExtremizer_eq_zero_of_ge hR ((le_max_left _ _).trans hr)])
    γ

/-- Two-sided logarithmic bounds for the Hardy mass integral
$\int_0^\infty h_R(r)^2 r^{\alpha - 2}\,dr = \log R + O(1)$ uniformly for $R \ge 4$. -/
theorem radialHardyExtremizer_mass_bounds (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R →
      Real.log R ≤ ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ (α - 2) ∧
      ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ (α - 2) ≤ Real.log R + C := by
  refine ⟨2 * Real.log 2, by positivity, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set g : ℝ → ℝ := fun r ↦ radialHardyExtremizer α R r ^ 2 * r ^ (α - 2)
  have hint : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_radialHardyExtremizer_sq_mul_rpow α (α - 2) hRpos
  have hsplit : ∫ r in Ioi (0 : ℝ), g r =
      (∫ r in Ioc (1 / 2 : ℝ) 1, g r) + (∫ r in Ioc (1 : ℝ) R, g r) +
        (∫ r in Ioc R (2 * R), g r) :=
    setIntegral_Ioi_split_radial hR hint
      (fun r hr ↦ by simp [g, radialHardyExtremizer_eq_zero_of_le hr.2])
      (fun r hr ↦ by simp [g, radialHardyExtremizer_eq_zero_of_ge hRpos hr.le])
  have hpt_le : ∀ r : ℝ, 0 < r → g r ≤ r⁻¹ := fun r hr ↦ by
    have hle := radialHardyExtremizer_le_rpow (α := α) (R := R) hr
    have hnn := radialHardyExtremizer_nonneg α R r
    have hsq : radialHardyExtremizer α R r ^ 2 ≤ (r ^ (-((α - 1) / 2))) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    calc g r ≤ (r ^ (-((α - 1) / 2))) ^ 2 * r ^ (α - 2) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hr.le _)
      _ = r⁻¹ := rpow_sq_mul_rpow_inv hr
  have hmid : ∫ r in Ioc (1 : ℝ) R, g r = Real.log R := by
    have hcongr : ∫ r in Ioc (1 : ℝ) R, g r = ∫ r in Ioc (1 : ℝ) R, r⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hrpos : 0 < r := zero_lt_one.trans hr.1
      simp only [g, radialHardyExtremizer_eq_rpow hRpos hr.1.le hr.2, rpow_sq_mul_rpow_inv hrpos]
    rw [hcongr, setIntegral_Ioc_inv zero_lt_one (by linarith), div_one]
  have hnn1 : 0 ≤ ∫ r in Ioc (1 / 2 : ℝ) 1, g r :=
    setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hr.1]) _)
  have hnn3 : 0 ≤ ∫ r in Ioc R (2 * R), g r :=
    setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hr.1]) _)
  have hle1 : ∫ r in Ioc (1 / 2 : ℝ) 1, g r ≤ Real.log 2 := by
    calc ∫ r in Ioc (1 / 2 : ℝ) 1, g r
        ≤ ∫ r in Ioc (1 / 2 : ℝ) 1, r⁻¹ :=
          setIntegral_mono_on
            (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
            (integrableOn_inv_Ioc (by norm_num)) measurableSet_Ioc fun r hr ↦
              hpt_le r (by linarith [hr.1])
      _ = Real.log 2 := by
          rw [setIntegral_Ioc_inv (by norm_num) (by norm_num)]
          norm_num
  have hle3 : ∫ r in Ioc R (2 * R), g r ≤ Real.log 2 := by
    calc ∫ r in Ioc R (2 * R), g r
        ≤ ∫ r in Ioc R (2 * R), r⁻¹ :=
          setIntegral_mono_on (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hRpos.le)))
            (integrableOn_inv_Ioc hRpos) measurableSet_Ioc fun r hr ↦
              hpt_le r (by linarith [hr.1])
      _ = Real.log 2 := by
          rw [setIntegral_Ioc_inv hRpos (by linarith), mul_div_cancel_right₀ 2 hRpos.ne']
  constructor <;> linarith

/-- Two-sided logarithmic bounds for the radial derivative integral
$\int_0^\infty (h_R'(r))^2 r^\alpha\,dr = \frac{(\alpha - 1)^2}{4}\log R + O(1)$ uniformly for
$R \ge 4$. -/
theorem radialHardyExtremizer_grad_bounds (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R →
      ((α - 1) / 2) ^ 2 * Real.log R ≤
        ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α ∧
      ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α ≤
        ((α - 1) / 2) ^ 2 * Real.log R + C := by
  obtain ⟨M₀, hM₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ τ : ℝ, |deriv Real.smoothTransition τ| ≤ M := fun τ ↦
    (Real.norm_eq_abs _ ▸ hM₀ τ).trans (le_max_left _ _)
  set β : ℝ := (α - 1) / 2
  set C_in : ℝ := ∫ r in Ioc (1 / 2 : ℝ) 1, deriv (radialHardyExtremizer α 4) r ^ 2 * r ^ α
  have hC_in_nn : 0 ≤ C_in :=
    setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hr.1]) _)
  refine ⟨C_in + (|β| + 2 * M) ^ 2 * Real.log 2, by positivity, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set g : ℝ → ℝ := fun r ↦ deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α
  have hint : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_deriv_radialHardyExtremizer_sq_mul_rpow α α hRpos
  have hsplit : ∫ r in Ioi (0 : ℝ), g r =
      (∫ r in Ioc (1 / 2 : ℝ) 1, g r) + (∫ r in Ioc (1 : ℝ) R, g r) +
        (∫ r in Ioc R (2 * R), g r) :=
    setIntegral_Ioi_split_radial hR hint
      (fun r hr ↦ by simp [g, deriv_radialHardyExtremizer_eq_zero_of_le hr.2])
      (fun r hr ↦ by simp [g, deriv_radialHardyExtremizer_eq_zero_of_ge hRpos hr.le])
  have hmid : ∫ r in Ioc (1 : ℝ) R, g r = β ^ 2 * Real.log R := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ r in Ioo (1 : ℝ) R, g r = ∫ r in Ioo (1 : ℝ) R, β ^ 2 * r⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hrpos : 0 < r := zero_lt_one.trans hr.1
      have hev : radialHardyExtremizer α R =ᶠ[𝓝 r] fun s ↦ s ^ (-β) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
        exact radialHardyExtremizer_eq_rpow hRpos hs.1.le hs.2.le
      have hderiv : deriv (radialHardyExtremizer α R) r = (-β) * r ^ (-β - 1) := by
        rw [hev.deriv_eq]
        exact (Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')).deriv
      simp only [g, hderiv]
      calc ((-β) * r ^ (-β - 1)) ^ 2 * r ^ α
          = β ^ 2 * ((r ^ (-β - 1)) ^ 2 * r ^ α) := by ring
        _ = β ^ 2 * r⁻¹ := by rw [rpow_deriv_sq_mul_rpow_inv hrpos]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_const_mul,
      setIntegral_Ioc_inv zero_lt_one (by linarith), div_one]
  have h_in : ∫ r in Ioc (1 / 2 : ℝ) 1, g r = C_in := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ r in Ioo (1 / 2 : ℝ) 1, g r =
        ∫ r in Ioo (1 / 2 : ℝ) 1, deriv (radialHardyExtremizer α 4) r ^ 2 * r ^ α := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hev : radialHardyExtremizer α R =ᶠ[𝓝 r] radialHardyExtremizer α 4 := by
        filter_upwards [Iio_mem_nhds (by linarith [hr.2] : r < 4)] with s hs
        have hsR : s / R ≤ 1 := (div_le_one hRpos).mpr (by linarith [hs.out])
        have hs4 : s / 4 ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith [hs.out])
        simp only [radialHardyExtremizer_def, cutoffLargeRadius_eq_one hsR,
          cutoffLargeRadius_eq_one hs4]
      simp only [g, hev.deriv_eq]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have h_out : ∫ r in Ioc R (2 * R), g r ≤ (|β| + 2 * M) ^ 2 * Real.log 2 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hpt : ∀ r ∈ Ioo R (2 * R), g r ≤ (|β| + 2 * M) ^ 2 * r⁻¹ := by
      intro r hr
      have hrpos : 0 < r := hRpos.trans hr.1
      have hev : radialHardyExtremizer α R =ᶠ[𝓝 r]
          fun s ↦ s ^ (-β) * cutoffLargeRadius (s / R) := by
        filter_upwards [Ioi_mem_nhds (by linarith [hr.1] : (1 : ℝ) < r)] with s hs
        rw [radialHardyExtremizer_def, cutoffAwayFromAxis_eq_one hs.out.le, mul_one]
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-β)) ((-β) * r ^ (-β - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
      have hd2 : HasDerivAt (fun s : ℝ ↦ cutoffLargeRadius (s / R))
          (-(deriv Real.smoothTransition (r / R - 1) * (1 / R))) r := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s / R - 1) (1 / R) r :=
          ((hasDerivAt_id r).div_const R).sub_const 1
        have heq_cut : (fun s : ℝ ↦ cutoffLargeRadius (s / R)) =
            fun s ↦ 1 - Real.smoothTransition (s / R - 1) :=
          funext fun s ↦ cutoffLargeRadius_def (s / R)
        rw [heq_cut]
        exact hlin.smoothTransition.const_sub 1
      have hderiv : deriv (radialHardyExtremizer α R) r =
          (-β) * r ^ (-β - 1) * cutoffLargeRadius (r / R) +
            r ^ (-β) * (-(deriv Real.smoothTransition (r / R - 1) * (1 / R))) := by
        rw [hev.deriv_eq]
        exact (hd1.fun_mul hd2).deriv
      have hr_pow_nn : 0 ≤ r ^ (-β - 1) := Real.rpow_nonneg hrpos.le _
      have hr_pow_eq : r ^ (-β) * r⁻¹ = r ^ (-β - 1) := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hrpos, sub_eq_add_neg]
      have hinv_le : 1 / R ≤ 2 * r⁻¹ := by
        rw [one_div, inv_le_comm₀ hRpos (by positivity)]
        have : (2 * r⁻¹)⁻¹ = r / 2 := by field_simp [hrpos.ne']
        rw [this]
        linarith [hr.2]
      have habs_le : |deriv (radialHardyExtremizer α R) r| ≤ (|β| + 2 * M) * r ^ (-β - 1) := by
        rw [hderiv]
        have ht1 : |(-β) * r ^ (-β - 1) * cutoffLargeRadius (r / R)| ≤ |β| * r ^ (-β - 1) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hr_pow_nn,
            abs_of_nonneg (cutoffLargeRadius_nonneg _)]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg β) hr_pow_nn)
            (cutoffLargeRadius_le_one _)
        have ht2 : |r ^ (-β) * (-(deriv Real.smoothTransition (r / R - 1) * (1 / R)))| ≤
            (2 * M) * r ^ (-β - 1) := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (Real.rpow_nonneg hrpos.le _),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / R)]
          calc r ^ (-β) * (|deriv Real.smoothTransition (r / R - 1)| * (1 / R))
              ≤ r ^ (-β) * (M * (2 * r⁻¹)) := by
                gcongr
                exact hM_bound _
            _ = (2 * M) * (r ^ (-β) * r⁻¹) := by ring
            _ = (2 * M) * r ^ (-β - 1) := by rw [hr_pow_eq]
        calc |(-β) * r ^ (-β - 1) * cutoffLargeRadius (r / R) +
                r ^ (-β) * (-(deriv Real.smoothTransition (r / R - 1) * (1 / R)))|
            ≤ |(-β) * r ^ (-β - 1) * cutoffLargeRadius (r / R)| +
                |r ^ (-β) * (-(deriv Real.smoothTransition (r / R - 1) * (1 / R)))| :=
              abs_add_le _ _
          _ ≤ |β| * r ^ (-β - 1) + (2 * M) * r ^ (-β - 1) := add_le_add ht1 ht2
          _ = (|β| + 2 * M) * r ^ (-β - 1) := by ring
      have hsq : deriv (radialHardyExtremizer α R) r ^ 2 ≤
          ((|β| + 2 * M) * r ^ (-β - 1)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      calc g r ≤ ((|β| + 2 * M) * r ^ (-β - 1)) ^ 2 * r ^ α :=
            mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hrpos.le _)
        _ = (|β| + 2 * M) ^ 2 * ((r ^ (-β - 1)) ^ 2 * r ^ α) := by ring
        _ = (|β| + 2 * M) ^ 2 * r⁻¹ := by rw [rpow_deriv_sq_mul_rpow_inv hrpos]
    calc ∫ r in Ioo R (2 * R), g r
        ≤ ∫ r in Ioo R (2 * R), (|β| + 2 * M) ^ 2 * r⁻¹ :=
          setIntegral_mono_on
            (hint.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hRpos.le)))
            (((integrableOn_inv_Ioc hRpos).mono_set Ioo_subset_Ioc_self).const_mul _)
            measurableSet_Ioo hpt
      _ = (|β| + 2 * M) ^ 2 * Real.log 2 := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, integral_const_mul,
            setIntegral_Ioc_inv hRpos (by linarith), mul_div_cancel_right₀ 2 hRpos.ne']
  have hnn_out : 0 ≤ ∫ r in Ioc R (2 * R), g r :=
    setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hr.1]) _)
  constructor <;> linarith

/-- Quadratic upper bound $\int_0^\infty h_R(r)^2 r^\alpha\,dr \le 2 R^2$ for all $R \ge 4$. -/
theorem radialHardyExtremizer_weightedL2_bound (α : ℝ) {R : ℝ} (hR : 4 ≤ R) :
    ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ α ≤ 2 * R ^ 2 := by
  have hRpos : 0 < R := by linarith
  set g : ℝ → ℝ := fun r ↦ radialHardyExtremizer α R r ^ 2 * r ^ α
  have hint : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_radialHardyExtremizer_sq_mul_rpow α α hRpos
  have hsplit : ∫ r in Ioi (0 : ℝ), g r = ∫ r in Ioc (1 / 2 : ℝ) (2 * R), g r := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 (1 / 2) ∪ Ioi (1 / 2) :=
      (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have h2 : Ioi (1 / 2 : ℝ) = Ioc (1 / 2) (2 * R) ∪ Ioi (2 * R) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hi_half : IntegrableOn g (Ioi (1 / 2 : ℝ)) :=
      hint.mono_set (Ioi_subset_Ioi (by norm_num))
    have hleft : ∫ r in Ioc (0 : ℝ) (1 / 2), g r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [g, radialHardyExtremizer_eq_zero_of_le hr.2]
    have hright : ∫ r in Ioi (2 * R), g r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 2 * R < r) ↦ by
        simp [g, radialHardyExtremizer_eq_zero_of_ge hRpos hr.le]
    rw [h1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) hi_half, hleft, zero_add,
      h2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi_half.mono_set Ioc_subset_Ioi_self)
        (hi_half.mono_set (Ioi_subset_Ioi (by linarith))), hright, add_zero]
  rw [hsplit]
  have hpt : ∀ r ∈ Ioc (1 / 2 : ℝ) (2 * R), g r ≤ r := by
    intro r hr
    have hrpos : 0 < r := by linarith [hr.1]
    have hsq : radialHardyExtremizer α R r ^ 2 ≤ (r ^ (-((α - 1) / 2))) ^ 2 :=
      pow_le_pow_left₀ (radialHardyExtremizer_nonneg α R r)
        (radialHardyExtremizer_le_rpow hrpos) 2
    calc g r ≤ (r ^ (-((α - 1) / 2))) ^ 2 * r ^ α :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hrpos.le _)
      _ = r := by
          rw [sq, ← Real.rpow_add hrpos, ← Real.rpow_add hrpos]
          have hexp : -((α - 1) / 2) + -((α - 1) / 2) + α = 1 := by ring
          rw [hexp, Real.rpow_one]
  have hle : ∫ r in Ioc (1 / 2 : ℝ) (2 * R), g r ≤ ∫ r in Ioc (1 / 2 : ℝ) (2 * R), r :=
    setIntegral_mono_on
      (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
      (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hpt
  have hid : ∫ r in Ioc (1 / 2 : ℝ) (2 * R), r = ((2 * R) ^ 2 - (1 / 2) ^ 2) / 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith), integral_id]
  linarith

/-- Strict positivity of $\int_0^\infty h_R(r)^2 r^\alpha\,dr$ for all $R \ge 4$. -/
theorem radialHardyExtremizer_weightedL2_pos (α : ℝ) {R : ℝ} (hR : 4 ≤ R) :
    0 < ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ α := by
  have hRpos : 0 < R := by linarith
  set g : ℝ → ℝ := fun r ↦ radialHardyExtremizer α R r ^ 2 * r ^ α
  have hint : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_radialHardyExtremizer_sq_mul_rpow α α hRpos
  have hmid : ∫ r in Ioc (1 : ℝ) R, g r = (R ^ 2 - 1 ^ 2) / 2 := by
    have hcongr : ∫ r in Ioc (1 : ℝ) R, g r = ∫ r in Ioc (1 : ℝ) R, r := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hrpos : 0 < r := zero_lt_one.trans hr.1
      simp only [g, radialHardyExtremizer_eq_rpow hRpos hr.1.le hr.2]
      rw [sq, ← Real.rpow_add hrpos, ← Real.rpow_add hrpos]
      have hexp : -((α - 1) / 2) + -((α - 1) / 2) + α = 1 := by ring
      rw [hexp, Real.rpow_one]
    rw [hcongr, ← intervalIntegral.integral_of_le (by linarith), integral_id]
  have hle : ∫ r in Ioc (1 : ℝ) R, g r ≤ ∫ r in Ioi (0 : ℝ), g r :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _))
      (Eventually.of_forall fun r hr ↦ Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one) hr)
  nlinarith

/-! ### Factorization of 2D weighted integrals for `hardyNearExtremizer` -/

/-- Radial partial derivative of $H_{R, L}(r, z) = h_R(r)\,\eta(z / L)$. -/
theorem partialRho_hardyNearExtremizer (α R L : ℝ) (p : ℝ × ℝ) :
    partialRho (hardyNearExtremizer α R L) p =
      deriv (radialHardyExtremizer α R) p.1 * axialPlateau (p.2 / L) := by
  rw [partialRho_def]
  have heq : (fun r ↦ hardyNearExtremizer α R L (r, p.2)) =
      fun r ↦ radialHardyExtremizer α R r * axialPlateau (p.2 / L) :=
    funext fun r ↦ hardyNearExtremizer_def α R L (r, p.2)
  rw [heq, deriv_mul_const ((contDiff_radialHardyExtremizer α R).differentiable (by simp) p.1)]

/-- Axial partial derivative of $H_{R, L}(r, z) = h_R(r)\,\eta(z / L)$. -/
theorem partialZ_hardyNearExtremizer (α R L : ℝ) (p : ℝ × ℝ) :
    partialZ (hardyNearExtremizer α R L) p =
      radialHardyExtremizer α R p.1 * deriv (fun y ↦ axialPlateau (y / L)) p.2 := by
  rw [partialZ_def]
  have heq : (fun z ↦ hardyNearExtremizer α R L (p.1, z)) =
      fun z ↦ radialHardyExtremizer α R p.1 * axialPlateau (z / L) :=
    funext fun z ↦ hardyNearExtremizer_def α R L (p.1, z)
  have hdiff : DifferentiableAt ℝ (fun z : ℝ ↦ axialPlateau (z / L)) p.2 :=
    (contDiff_axialPlateau.comp (contDiff_id.div_const L)).differentiable (by simp) p.2
  rw [heq, deriv_const_mul _ hdiff]

/-- Factorization of the two-dimensional weighted mass integral of $H_{R, L}$ for $L > 0$. -/
theorem integral_hardyNearExtremizer_sq (α β R : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ q, hardyNearExtremizer α R L q ^ 2 ∂(meridionalMeasure β) =
      (∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ β) *
        (L * ∫ z : ℝ, axialPlateau z ^ 2) := by
  have heq : (fun q : ℝ × ℝ ↦ hardyNearExtremizer α R L q ^ 2) =
      fun q ↦ radialHardyExtremizer α R q.1 ^ 2 * axialPlateau (q.2 / L) ^ 2 := by
    ext q
    rw [hardyNearExtremizer_def, mul_pow]
  rw [heq, integral_meridionalMeasure_mul_prod β (fun r ↦ radialHardyExtremizer α R r ^ 2)
    (fun z ↦ axialPlateau (z / L) ^ 2), integral_axialPlateau_div_sq hL]

/-- Factorization of the two-dimensional radial-derivative energy of $H_{R, L}$ for $L > 0$. -/
theorem integral_partialRho_hardyNearExtremizer_sq (α β R : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ q, partialRho (hardyNearExtremizer α R L) q ^ 2 ∂(meridionalMeasure β) =
      (∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ β) *
        (L * ∫ z : ℝ, axialPlateau z ^ 2) := by
  have heq : (fun q : ℝ × ℝ ↦ partialRho (hardyNearExtremizer α R L) q ^ 2) =
      fun q ↦ deriv (radialHardyExtremizer α R) q.1 ^ 2 * axialPlateau (q.2 / L) ^ 2 := by
    ext q
    rw [partialRho_hardyNearExtremizer, mul_pow]
  rw [heq, integral_meridionalMeasure_mul_prod β (fun r ↦ deriv (radialHardyExtremizer α R) r ^ 2)
    (fun z ↦ axialPlateau (z / L) ^ 2), integral_axialPlateau_div_sq hL]

/-- Factorization of the two-dimensional axial-derivative energy of $H_{R, L}$ for $L > 0$. -/
theorem integral_partialZ_hardyNearExtremizer_sq (α β R : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ q, partialZ (hardyNearExtremizer α R L) q ^ 2 ∂(meridionalMeasure β) =
      (∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ β) *
        (L⁻¹ * ∫ z : ℝ, deriv axialPlateau z ^ 2) := by
  have heq : (fun q : ℝ × ℝ ↦ partialZ (hardyNearExtremizer α R L) q ^ 2) =
      fun q ↦ radialHardyExtremizer α R q.1 ^ 2 *
        deriv (fun y ↦ axialPlateau (y / L)) q.2 ^ 2 := by
    ext q
    rw [partialZ_hardyNearExtremizer, mul_pow]
  rw [heq, integral_meridionalMeasure_mul_prod β (fun r ↦ radialHardyExtremizer α R r ^ 2)
    (fun z ↦ deriv (fun y ↦ axialPlateau (y / L)) z ^ 2), integral_deriv_axialPlateau_div_sq hL]

/-- Exact split of the full weighted gradient integral $\int |\nabla H_{R, L}|^2\,d\mu_\alpha$
for $R \ge 4$ and $L > 0$. -/
theorem integral_gradSq2D_hardyNearExtremizer (α : ℝ) {R L : ℝ} (hR : 4 ≤ R) (hL : 0 < L) :
    ∫ q, gradSq2D (hardyNearExtremizer α R L) q ∂(meridionalMeasure α) =
      (∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α) *
          (L * ∫ z : ℝ, axialPlateau z ^ 2) +
        (∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ α) *
          (L⁻¹ * ∫ z : ℝ, deriv axialPlateau z ^ 2) := by
  have hh := isSmoothCompactMeridional_hardyNearExtremizer (α := α) hR hL
  have hint_r : Integrable (fun q ↦ partialRho (hardyNearExtremizer α R L) q ^ 2)
      (meridionalMeasure α) :=
    (integrable_meridionalMeasure_iff α _).mpr (hh.partialRho_mem.integrableOn_sq_mul_rpow α)
  have hint_z : Integrable (fun q ↦ partialZ (hardyNearExtremizer α R L) q ^ 2)
      (meridionalMeasure α) :=
    (integrable_meridionalMeasure_iff α _).mpr (hh.partialZ_mem.integrableOn_sq_mul_rpow α)
  simp only [gradSq2D_apply]
  rw [integral_add hint_r hint_z, integral_partialRho_hardyNearExtremizer_sq α α R hL,
    integral_partialZ_hardyNearExtremizer_sq α α R hL]

/-! ### Sharpness of the weighted Hardy constant and asymptotic diffusion ratios -/

/-- Sharpness of the weighted Hardy constant $4 / (\alpha - 1)^2$ for $\alpha > 1$: for every
$C < 4 / (\alpha - 1)^2$, there exists $h \in C_c^\infty((0, \infty) \times \mathbb{R})$ with
$\int |h_r|^2\,d\mu_\alpha > 0$ and
$C \int |h_r|^2\,d\mu_\alpha < \int h^2\,d\mu_{\alpha - 2}$. -/
theorem weighted_hardy_sharp {α : ℝ} (hα : 1 < α) {C : ℝ} (hC : C < 4 / (α - 1) ^ 2) :
    ∃ h : ℝ × ℝ → ℝ, IsSmoothCompactMeridional h ∧
      0 < ∫ p, partialRho h p ^ 2 ∂(meridionalMeasure α) ∧
      C * ∫ p, partialRho h p ^ 2 ∂(meridionalMeasure α) <
        ∫ p, h p ^ 2 ∂(meridionalMeasure (α - 2)) := by
  obtain ⟨_, _, hM⟩ := radialHardyExtremizer_mass_bounds α
  obtain ⟨C_D, hC_D_nn, hD⟩ := radialHardyExtremizer_grad_bounds α
  have hA_pos : 0 < ∫ z : ℝ, axialPlateau z ^ 2 := axialPlateau_sq_integral_pos
  have hβ_pos : 0 < ((α - 1) / 2) ^ 2 := by
    have : 0 < α - 1 := sub_pos.mpr hα
    positivity
  have hC_mul : C * ((α - 1) / 2) ^ 2 < 1 := by
    have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
    have h1 : C * ((α - 1) / 2) ^ 2 < (4 / (α - 1) ^ 2) * ((α - 1) / 2) ^ 2 :=
      mul_lt_mul_of_pos_right hC hβ_pos
    have h2 : (4 / (α - 1) ^ 2) * ((α - 1) / 2) ^ 2 = 1 := by
      field_simp [hα1]
      ring
    linarith
  set δ : ℝ := 1 - C * ((α - 1) / 2) ^ 2
  have hδ_pos : 0 < δ := sub_pos.mpr hC_mul
  set R : ℝ := max 4 (Real.exp ((max C 0 * C_D + 1) / δ))
  have hR4 : 4 ≤ R := le_max_left _ _
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogR_ge : (max C 0 * C_D + 1) / δ ≤ Real.log R := by
    calc (max C 0 * C_D + 1) / δ
        = Real.log (Real.exp ((max C 0 * C_D + 1) / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log R := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  refine ⟨hardyNearExtremizer α R 1,
    isSmoothCompactMeridional_hardyNearExtremizer hR4 zero_lt_one, ?_, ?_⟩
  · rw [integral_partialRho_hardyNearExtremizer_sq α α R zero_lt_one, one_mul]
    have hD_pos : 0 < ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α :=
      lt_of_lt_of_le (mul_pos hβ_pos hlogR_pos) (hD R hR4).1
    exact mul_pos hD_pos hA_pos
  · rw [integral_partialRho_hardyNearExtremizer_sq α α R zero_lt_one,
      integral_hardyNearExtremizer_sq α (α - 2) R zero_lt_one, one_mul, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hA_pos
    have hM_lo := (hM R hR4).1
    have hD_hi := (hD R hR4).2
    have hD_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α :=
      le_trans (by positivity) (hD R hR4).1
    have hδ_mul : max C 0 * C_D + 1 ≤ δ * Real.log R := (div_le_iff₀' hδ_pos).mp hlogR_ge
    rcases le_or_gt C 0 with hC0 | hC0
    · have : C * ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0 hD_nn
      linarith
    · have hmax : max C 0 = C := max_eq_left hC0.le
      rw [hmax] at hδ_mul
      dsimp only [δ] at hδ_mul
      have h1 : C * ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α ≤
          C * (((α - 1) / 2) ^ 2 * Real.log R + C_D) :=
        mul_le_mul_of_nonneg_left hD_hi hC0.le
      nlinarith

/-- Strict positivity of the full weighted gradient energy
$\int |\nabla H_{R, L}|^2\,d\mu_\alpha$ for every $\alpha \in \mathbb{R}$, $R \ge 4$, and
$L > 0$. -/
theorem hardyNearExtremizer_grad_pos {α R L : ℝ} (hR : 4 ≤ R) (hL : 0 < L) :
    0 < ∫ p, gradSq2D (hardyNearExtremizer α R L) p ∂(meridionalMeasure α) := by
  rw [integral_gradSq2D_hardyNearExtremizer α hR hL]
  have h1 : 0 ≤ (∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α) *
      (L * ∫ z : ℝ, axialPlateau z ^ 2) := by
    refine mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _))
      (mul_nonneg hL.le axialPlateau_sq_integral_pos.le)
  have h2 : 0 < (∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ α) *
      (L⁻¹ * ∫ z : ℝ, deriv axialPlateau z ^ 2) :=
    mul_pos (radialHardyExtremizer_weightedL2_pos α hR)
      (mul_pos (inv_pos.mpr hL) axialPlateau_deriv_sq_integral_pos)
  linarith

/-- Asymptotic limit of the diffusion-to-gradient ratio on the balanced radial Hardy sequence
$H_{R, R}$ as $R \to \infty$: for $\alpha > 1$ and $p > 1$, the ratio converges to the sharp
coercive gap $c_{\alpha, p} = \frac{4(2p + 1 - \alpha)}{p^2(\alpha - 1)}$. -/
theorem tendsto_diffusionForm_div_grad_hardyNearExtremizer_large {α p : ℝ}
    (hα : 1 < α) (hp : 1 < p) :
    Tendsto
      (fun R : ℝ ↦
        diffusionForm α p (hardyNearExtremizer α R R) /
          ∫ q, gradSq2D (hardyNearExtremizer α R R) q ∂(meridionalMeasure α))
      atTop (𝓝 (coercivityGap α p)) := by
  obtain ⟨C_M, hC_M_nn, hM⟩ := radialHardyExtremizer_mass_bounds α
  obtain ⟨C_D, hC_D_nn, hD⟩ := radialHardyExtremizer_grad_bounds α
  set A : ℝ := ∫ z : ℝ, axialPlateau z ^ 2
  set B : ℝ := ∫ z : ℝ, deriv axialPlateau z ^ 2
  have hA_pos : 0 < A := axialPlateau_sq_integral_pos
  have hB_pos : 0 < B := axialPlateau_deriv_sq_integral_pos
  set β : ℝ := (α - 1) / 2
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hp0 : p ≠ 0 := by linarith
  have hβ2_pos : 0 < β ^ 2 := by
    have : 0 < α - 1 := sub_pos.mpr hα
    positivity
  set M_rad : ℝ → ℝ := fun R ↦ ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ (α - 2)
  set D_rad : ℝ → ℝ := fun R ↦ ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α R) r ^ 2 * r ^ α
  set W_rad : ℝ → ℝ := fun R ↦ ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α R r ^ 2 * r ^ α
  have ht_M : Tendsto (fun R : ℝ ↦ M_rad R / Real.log R) atTop (𝓝 1) := by
    have hhi : Tendsto (fun R : ℝ ↦ 1 + C_M / Real.log R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      have hlog : 0 < Real.log R := Real.log_pos (by linarith)
      exact (le_div_iff₀ hlog).mpr (by simpa using (hM R hR).1)
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      have hlog : 0 < Real.log R := Real.log_pos (by linarith)
      rw [div_le_iff₀ hlog, add_mul, one_mul, div_mul_cancel₀ _ hlog.ne']
      exact (hM R hR).2
  have ht_D : Tendsto (fun R : ℝ ↦ D_rad R / Real.log R) atTop (𝓝 (β ^ 2)) := by
    have hhi : Tendsto (fun R : ℝ ↦ β ^ 2 + C_D / Real.log R) atTop (𝓝 (β ^ 2)) := by
      simpa using (tendsto_const_nhds (x := β ^ 2)).add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      have hlog : 0 < Real.log R := Real.log_pos (by linarith)
      exact (le_div_iff₀ hlog).mpr (hD R hR).1
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      have hlog : 0 < Real.log R := Real.log_pos (by linarith)
      rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
      exact (hD R hR).2
  have ht_W : Tendsto (fun R : ℝ ↦ W_rad R * B / (R ^ 2 * A * Real.log R)) atTop (𝓝 0) := by
    have hhi : Tendsto (fun R : ℝ ↦ (2 * B / A) / Real.log R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      have hlog : 0 < Real.log R := Real.log_pos (by linarith)
      have hW_nn : 0 ≤ W_rad R := (radialHardyExtremizer_weightedL2_pos α hR).le
      positivity
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      have hRpos : 0 < R := by linarith
      have hlog : 0 < Real.log R := Real.log_pos (by linarith)
      have hW_le : W_rad R ≤ 2 * R ^ 2 := radialHardyExtremizer_weightedL2_bound α hR
      calc W_rad R * B / (R ^ 2 * A * Real.log R)
          ≤ (2 * R ^ 2) * B / (R ^ 2 * A * Real.log R) := by gcongr
        _ = (2 * B / A) / Real.log R := by field_simp [hRpos.ne', hA_pos.ne', hlog.ne']
  have ht_den : Tendsto (fun R : ℝ ↦ D_rad R / Real.log R +
      W_rad R * B / (R ^ 2 * A * Real.log R)) atTop (𝓝 (β ^ 2)) := by
    simpa using ht_D.add ht_W
  have ht_num : Tendsto (fun R : ℝ ↦
      (4 * (p - 1) / p ^ 2) * (D_rad R / Real.log R + W_rad R * B / (R ^ 2 * A * Real.log R)) +
        ((3 - α) * (α - 1) / p) * (M_rad R / Real.log R)) atTop
      (𝓝 ((4 * (p - 1) / p ^ 2) * β ^ 2 + ((3 - α) * (α - 1) / p) * 1)) :=
    (ht_den.const_mul _).add (ht_M.const_mul _)
  have ht_quot := ht_num.div ht_den hβ2_pos.ne'
  have hlim_eq : ((4 * (p - 1) / p ^ 2) * β ^ 2 + ((3 - α) * (α - 1) / p) * 1) / β ^ 2 =
      coercivityGap α p := by
    rw [coercivityGap_apply]
    dsimp only [β]
    field_simp [hα1, hp0]
    ring
  rw [hlim_eq] at ht_quot
  refine ht_quot.congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
  have hRpos : 0 < R := by linarith
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hscale : R * A * Real.log R ≠ 0 := by positivity
  rw [diffusionForm_def, integral_gradSq2D_hardyNearExtremizer α hR hRpos,
    integral_hardyNearExtremizer_sq α (α - 2) R hRpos]
  have hG : D_rad R * (R * A) + W_rad R * (R⁻¹ * B) =
      (D_rad R / Real.log R + W_rad R * B / (R ^ 2 * A * Real.log R)) * (R * A * Real.log R) := by
    field_simp [hRpos.ne', hA_pos.ne', hlog.ne']
  have hM_eq : M_rad R * (R * A) = (M_rad R / Real.log R) * (R * A * Real.log R) := by
    field_simp [hlog.ne']
  change ((4 * (p - 1) / p ^ 2) * (D_rad R / Real.log R + W_rad R * B / (R ^ 2 * A * Real.log R)) +
      ((3 - α) * (α - 1) / p) * (M_rad R / Real.log R)) /
      (D_rad R / Real.log R + W_rad R * B / (R ^ 2 * A * Real.log R)) =
    ((4 * (p - 1) / p ^ 2) * (D_rad R * (R * A) + W_rad R * (R⁻¹ * B)) +
      ((3 - α) * (α - 1) / p) * (M_rad R * (R * A))) /
      (D_rad R * (R * A) + W_rad R * (R⁻¹ * B))
  rw [hG, hM_eq]
  have hnum :
      (4 * (p - 1) / p ^ 2) *
          ((D_rad R / Real.log R + W_rad R * B / (R ^ 2 * A * Real.log R)) *
            (R * A * Real.log R)) +
        ((3 - α) * (α - 1) / p) * ((M_rad R / Real.log R) * (R * A * Real.log R)) =
      ((4 * (p - 1) / p ^ 2) * (D_rad R / Real.log R + W_rad R * B / (R ^ 2 * A * Real.log R)) +
        ((3 - α) * (α - 1) / p) * (M_rad R / Real.log R)) * (R * A * Real.log R) := by
    ring
  rw [hnum, mul_div_mul_right _ _ hscale]

/-- Asymptotic limit of the diffusion-to-gradient ratio on the axially compressed sequence
$H_{4, L}$ as $L \to 0^+$: the axial derivative dominates the radial and zero-order terms, so the
ratio converges to $4(p - 1) / p^2$. -/
theorem tendsto_diffusionForm_div_grad_hardyNearExtremizer_small_axial (α p : ℝ) :
    Tendsto
      (fun L : ℝ ↦
        diffusionForm α p (hardyNearExtremizer α 4 L) /
          ∫ q, gradSq2D (hardyNearExtremizer α 4 L) q ∂(meridionalMeasure α))
      (𝓝[>] 0) (𝓝 (4 * (p - 1) / p ^ 2)) := by
  set A : ℝ := ∫ z : ℝ, axialPlateau z ^ 2
  set B : ℝ := ∫ z : ℝ, deriv axialPlateau z ^ 2
  set M4 : ℝ := ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α 4 r ^ 2 * r ^ (α - 2)
  set D4 : ℝ := ∫ r in Ioi (0 : ℝ), deriv (radialHardyExtremizer α 4) r ^ 2 * r ^ α
  set W4 : ℝ := ∫ r in Ioi (0 : ℝ), radialHardyExtremizer α 4 r ^ 2 * r ^ α
  have hB_pos : 0 < B := axialPlateau_deriv_sq_integral_pos
  have hW4_pos : 0 < W4 := radialHardyExtremizer_weightedL2_pos α le_rfl
  have hWB_pos : 0 < W4 * B := mul_pos hW4_pos hB_pos
  have ht_L2 : Tendsto (fun L : ℝ ↦ L ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto.pow 2
  have ht_den : Tendsto (fun L : ℝ ↦ D4 * A * L ^ 2 + W4 * B) (𝓝[>] 0) (𝓝 (W4 * B)) := by
    simpa using (ht_L2.const_mul (D4 * A)).add (tendsto_const_nhds (x := W4 * B))
  have ht_num : Tendsto (fun L : ℝ ↦
      (4 * (p - 1) / p ^ 2) * (D4 * A * L ^ 2 + W4 * B) +
        ((3 - α) * (α - 1) / p) * (M4 * A * L ^ 2)) (𝓝[>] 0)
      (𝓝 ((4 * (p - 1) / p ^ 2) * (W4 * B))) := by
    have ht_zero : Tendsto (fun L : ℝ ↦ ((3 - α) * (α - 1) / p) * (M4 * A * L ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (ht_L2.const_mul (M4 * A)).const_mul ((3 - α) * (α - 1) / p)
    simpa using (ht_den.const_mul (4 * (p - 1) / p ^ 2)).add ht_zero
  have ht_quot : Tendsto (fun L : ℝ ↦
      ((4 * (p - 1) / p ^ 2) * (D4 * A * L ^ 2 + W4 * B) +
          ((3 - α) * (α - 1) / p) * (M4 * A * L ^ 2)) /
        (D4 * A * L ^ 2 + W4 * B))
      (𝓝[>] 0) (𝓝 (4 * (p - 1) / p ^ 2)) := by
    have hq := ht_num.div ht_den hWB_pos.ne'
    rw [mul_div_cancel_right₀ _ hWB_pos.ne'] at hq
    exact hq
  refine ht_quot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
  rw [diffusionForm_def, integral_gradSq2D_hardyNearExtremizer α le_rfl hL,
    integral_hardyNearExtremizer_sq α (α - 2) 4 hL]
  have hG : D4 * (L * A) + W4 * (L⁻¹ * B) = (D4 * A * L ^ 2 + W4 * B) * L⁻¹ := by
    field_simp [hL.ne']
  have hM_eq : M4 * (L * A) = (M4 * A * L ^ 2) * L⁻¹ := by
    field_simp [hL.ne']
  change ((4 * (p - 1) / p ^ 2) * (D4 * A * L ^ 2 + W4 * B) +
      ((3 - α) * (α - 1) / p) * (M4 * A * L ^ 2)) / (D4 * A * L ^ 2 + W4 * B) =
    ((4 * (p - 1) / p ^ 2) * (D4 * (L * A) + W4 * (L⁻¹ * B)) +
      ((3 - α) * (α - 1) / p) * (M4 * (L * A))) /
      (D4 * (L * A) + W4 * (L⁻¹ * B))
  rw [hG, hM_eq]
  have hnum :
      (4 * (p - 1) / p ^ 2) * ((D4 * A * L ^ 2 + W4 * B) * L⁻¹) +
        ((3 - α) * (α - 1) / p) * ((M4 * A * L ^ 2) * L⁻¹) =
      ((4 * (p - 1) / p ^ 2) * (D4 * A * L ^ 2 + W4 * B) +
        ((3 - α) * (α - 1) / p) * (M4 * A * L ^ 2)) * L⁻¹ := by
    ring
  rw [hnum, mul_div_mul_right _ _ (inv_ne_zero hL.ne')]

end Papers.arxiv_2605_01875
