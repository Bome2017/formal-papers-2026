module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sushil Pandit, "On the pre-Schwarzian norm
estimate of special close-to-convex harmonic mappings", arXiv:2606.19022 (v1),
https://arxiv.org/abs/2606.19022. Original paper copyright (c) 2026 Sushil Pandit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2606.19022/README.md. -/

public import Papers.arxiv_2606_19022.Defs

import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Sharp Pre-Schwarzian Norm Estimates and Non-Bloch Witnesses in $\mathcal{H}_c$

This module formalizes the pre-Schwarzian norm theory and harmonic Bloch counterexample in the
first half of Section 2 (lines 256–324) of Sushil Pandit, *"On the pre-Schwarzian norm estimate of
special close-to-convex harmonic mappings"* (`arXiv:2606.19022v1`):

1. **Subordination and pre-Schwarzian modulus bound on $\mathcal{A}_c$**: for $h \in \mathcal{A}_c$,
   $1 + z h''(z) / h'(z) \prec (1 + (1 - 2c)z) / (1 - z)$,
   $z h''(z) / h'(z) \prec 2(1 - c)z / (1 - z)$, and
   $|h''(z) / h'(z)| \le 2(1 - c) / (1 - |z|)$, with radial equality for
   `Papers.arxiv_2606_19022.extremalAnalyticPart`.
2. **Sharp pre-Schwarzian norm bound on $\mathcal{H}_c$**: for $f \in \mathcal{H}_c$
   ($-1/2 \le c \le 0$), $\|P_f\| \le 4(1 - c) + 1$, together with the Möbius-dilatation extremal
   family $f_{c,d}$ ($d \in (0, 1)$), its complex and radial pre-Schwarzian formulas, and sharpness
   $\sup_{d \in (0, 1)} \|P_{f_{c,d}}\| = \sup_{f \in \mathcal{H}_c} \|P_f\| = 4(1 - c) + 1$ as
   $d \to 1^-$.
3. **Study's convexity equivalence and Corollary 2.1**: equivalence between geometric image
   convexity on $\mathcal{S}$ (`IsSchlicht h ∧ Convex ℝ (h '' ball 0 1)`) and Study's analytic
   criterion (`IsConvexAnalytic h`), yielding the sharp bound $\|P_f\| \le 5$ whenever $f \in
   \mathcal{H}$ has convex univalent analytic part.
4. **Non-harmonic-Bloch witness in $\mathcal{H}_c$ (Theorem 2.2)**: explicit construction of a
   mapping in $\mathcal{H}_c$ (`ω(z) = z`) whose radial harmonic Bloch weight equals
   $(1 + r)^2 / (1 - r)^{2(1 - c) - 1}$ on $(0, 1)$ and diverges as $r \to 1^-$.

## Main declarations

* `Papers.arxiv_2606_19022.IsConvexOfOrder.isSubordinate_one_add_mul_deriv_div`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.isSubordinate_mul_deriv_div`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_mul_analyticPreSchwarzian_le`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_analyticPreSchwarzian_le`,
  `Papers.arxiv_2606_19022.norm_mul_analyticPreSchwarzian_extremalAnalyticPart_ofReal`: Lindelöf
  subordinations and sharp pre-Schwarzian modulus bounds on $\mathcal{A}_c$.
* `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.harmonicPreSchwarzianWeight_le`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.bddAbove_harmonicPreSchwarzianWeight`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.harmonicPreSchwarzianNorm_le`: upper bound
  $\|P_f\| \le 4(1 - c) + 1$ on $\mathcal{H}_c$.
* `Papers.arxiv_2606_19022.extremalPreSchwarzianDilatation`,
  `Papers.arxiv_2606_19022.extremalPreSchwarzianHarmonic`,
  `Papers.arxiv_2606_19022.isSpecialCloseToConvexHarmonic_extremalPreSchwarzianHarmonic`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzian_extremalPreSchwarzianHarmonic`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianWeight_extremalPreSchwarzianHarmonic_ofReal`,
  `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_extremalFamily`,
  `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_specialCloseToConvex`: extremal family
  $f_{c,d}$ and sharpness of $4(1 - c) + 1$.
* `Papers.arxiv_2606_19022.IsSchlicht.isConvexAnalytic_of_convex_image`,
  `Papers.arxiv_2606_19022.isConvexAnalytic_iff_isSchlicht_and_convex_image`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm_le_five_of_convex_analyticPart`,
  `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_convex_analyticPart`: Study's convexity
  equivalence and sharp bound $\|P_f\| \le 5$ for harmonic mappings with convex analytic part.
* `Papers.arxiv_2606_19022.nonBlochHarmonicWitness`,
  `Papers.arxiv_2606_19022.isSpecialCloseToConvexHarmonic_nonBlochHarmonicWitness`,
  `Papers.arxiv_2606_19022.harmonicBlochWeight_nonBlochHarmonicWitness_ofReal`,
  `Papers.arxiv_2606_19022.not_isHarmonicBloch_nonBlochHarmonicWitness`,
  `Papers.arxiv_2606_19022.exists_isSpecialCloseToConvexHarmonic_not_isHarmonicBloch`: explicit
  non-Bloch mapping in $\mathcal{H}_c$.

## Source correspondence

In `8th.tex` (Section 2, lines 256–324):
* `\label{p805}` (lines 262–268):
  `Papers.arxiv_2606_19022.IsConvexOfOrder.isSubordinate_one_add_mul_deriv_div`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.isSubordinate_mul_deriv_div`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_mul_analyticPreSchwarzian_le`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_analyticPreSchwarzian_le`,
  `Papers.arxiv_2606_19022.norm_analyticPreSchwarzian_extremalAnalyticPart_ofReal`,
  `Papers.arxiv_2606_19022.norm_mul_analyticPreSchwarzian_extremalAnalyticPart_ofReal`.
* `\label{p807}` and `\label{HM-100}` (Theorem 2.1, lines 258–300):
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.harmonicPreSchwarzianWeight_le`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.bddAbove_harmonicPreSchwarzianWeight`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.harmonicPreSchwarzianNorm_le`,
  `Papers.arxiv_2606_19022.extremalPreSchwarzianDilatation`,
  `Papers.arxiv_2606_19022.extremalPreSchwarzianHarmonic`,
  `Papers.arxiv_2606_19022.isSpecialCloseToConvexHarmonic_extremalPreSchwarzianHarmonic`,
  `Papers.arxiv_2606_19022.conj_mul_deriv_div_extremalPreSchwarzianDilatation`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzian_extremalPreSchwarzianHarmonic`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianWeight_extremalPreSchwarzianHarmonic_ofReal`,
  `Papers.arxiv_2606_19022.bddAbove_harmonicPreSchwarzianNorm_extremalFamily`,
  `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_extremalFamily`,
  `Papers.arxiv_2606_19022.bddAbove_harmonicPreSchwarzianNorm_specialCloseToConvex`,
  `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_specialCloseToConvex`,
  `Papers.arxiv_2606_19022.bddAbove_radialWeight_at_half`,
  `Papers.arxiv_2606_19022.sSup_radialWeight_le_nine_halves_at_half`,
  `Papers.arxiv_2606_19022.sSup_radialWeight_lt_five_at_half`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm_extremal_zero_half_lt_five`.
* Corollary 2.1 (lines 302–307, with Section 1.1 lines 157–161):
  `Papers.arxiv_2606_19022.IsSchlicht.isConvexAnalytic_of_convex_image`,
  `Papers.arxiv_2606_19022.isConvexAnalytic_iff_isSchlicht_and_convex_image`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm_le_five_of_isConvexAnalytic_analyticPart`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm_le_five_of_convex_analyticPart`,
  `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_convex_analyticPart`.
* Theorem 2.2 (lines 310–323): `Papers.arxiv_2606_19022.nonBlochHarmonicWitness`,
  `Papers.arxiv_2606_19022.isSpecialCloseToConvexHarmonic_nonBlochHarmonicWitness`,
  `Papers.arxiv_2606_19022.harmonicBlochWeight_nonBlochHarmonicWitness_ofReal`,
  `Papers.arxiv_2606_19022.not_isHarmonicBloch_nonBlochHarmonicWitness`,
  `Papers.arxiv_2606_19022.exists_isSpecialCloseToConvexHarmonic_not_isHarmonicBloch`.
-/

public section

namespace Papers.arxiv_2606_19022

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Subordination and pre-Schwarzian modulus estimate on $\mathcal{A}_c$ -/

section ConvexOrderSubordination

private lemma exists_schwarz_of_isConvexOfOrder {c : ℝ} {h : ℂ → ℂ} (hh : IsConvexOfOrder c h) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        1 + z * deriv (deriv h) z / deriv h z =
          (1 + ((1 - 2 * c : ℝ) : ℂ) * ω z) / (1 - ω z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        z * deriv (deriv h) z / deriv h z =
          ((2 * (1 - c) : ℝ) : ℂ) * ω z / (1 - ω z) := by
  have hc_lt : c < 1 := hh.lt_one
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have h1mc_ne : ((1 - c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1mc_pos.ne'
  let p : ℂ → ℂ :=
    fun z ↦ (1 + z * deriv (deriv h) z / deriv h z - (c : ℂ)) / ((1 - c : ℝ) : ℂ)
  have hh1 : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) :=
    hh.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hh2 : DifferentiableOn ℂ (deriv (deriv h)) (ball (0 : ℂ) 1) := hh1.deriv isOpen_ball
  have hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1) :=
    ((((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_id.mul hh2).div hh1 fun _ hz ↦ hh.deriv_ne_zero hz)).sub
      (differentiableOn_const (c : ℂ))).div_const ((1 - c : ℝ) : ℂ))
  have hp_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (p z).re := fun z hz ↦ by
    have hgt := hh.re_one_add_mul_deriv_div_gt hz
    have heq : (p z).re = ((1 + z * deriv (deriv h) z / deriv h z).re - c) * (1 - c)⁻¹ := by
      dsimp only [p]
      rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, re_ofReal_mul, mul_comm, sub_re, ofReal_re]
    rw [heq]
    exact mul_nonneg (sub_nonneg.mpr hgt.le) (inv_nonneg.mpr h1mc_pos.le)
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    simp only [zero_mul, zero_div, add_zero]
    rw [show (1 : ℂ) - (c : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring, div_self h1mc_ne]
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, hp_re⟩, hp0⟩
  obtain ⟨ω, hω_diff, hω0, hω_norm, hp_eq⟩ := isNormalizedCaratheodory_iff_exists_schwarz.mp hp
  have hω_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ < 1 :=
    fun z hz ↦ (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
  have hω : IsSchwarzMap ω :=
    isSchwarzMap_iff.mpr ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr (hω_lt z hz), hω0⟩
  have h1 : ∀ z ∈ ball (0 : ℂ) 1,
      1 + z * deriv (deriv h) z / deriv h z =
        (1 + ((1 - 2 * c : ℝ) : ℂ) * ω z) / (1 - ω z) := fun z hz ↦ by
    have h1ω_ne : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hω_lt z hz)).ne_zero
    have hpz := hp_eq z hz
    dsimp only [p] at hpz
    have hmul : 1 + z * deriv (deriv h) z / deriv h z - (c : ℂ) =
        ((1 - c : ℝ) : ℂ) * ((1 + ω z) / (1 - ω z)) := by
      rw [← hpz, mul_div_cancel₀ _ h1mc_ne]
    calc
      1 + z * deriv (deriv h) z / deriv h z
          = (c : ℂ) + ((1 - c : ℝ) : ℂ) * ((1 + ω z) / (1 - ω z)) := by
              linear_combination hmul
      _ = (1 + ((1 - 2 * c : ℝ) : ℂ) * ω z) / (1 - ω z) := by
            push_cast; field_simp [h1ω_ne]; ring
  refine ⟨ω, hω, h1, fun z hz ↦ ?_⟩
  have h1ω_ne : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hω_lt z hz)).ne_zero
  calc
    z * deriv (deriv h) z / deriv h z
        = (1 + z * deriv (deriv h) z / deriv h z) - 1 := by ring
    _ = (1 + ((1 - 2 * c : ℝ) : ℂ) * ω z) / (1 - ω z) - 1 := by rw [h1 z hz]
    _ = ((2 * (1 - c) : ℝ) : ℂ) * ω z / (1 - ω z) := by
          push_cast; field_simp [h1ω_ne]; ring

/-- For any $h \in \mathcal{A}_c$ (`IsConvexOfOrder c h`), the expression
$1 + z h''(z) / h'(z)$ is Lindelöf subordinate on `Metric.ball (0 : ℂ) 1` to the half-plane Möbius
transform $z \mapsto (1 + (1 - 2c)z) / (1 - z)$. -/
theorem IsConvexOfOrder.isSubordinate_one_add_mul_deriv_div {c : ℝ} {h : ℂ → ℂ}
    (hh : IsConvexOfOrder c h) :
    IsSubordinate (fun z ↦ 1 + z * deriv (deriv h) z / deriv h z)
      (fun z ↦ (1 + ((1 - 2 * c : ℝ) : ℂ) * z) / (1 - z)) := by
  obtain ⟨ω, hω, h1, _⟩ := exists_schwarz_of_isConvexOfOrder hh
  exact isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ h1 z hz⟩

/-- For any $h \in \mathcal{A}_c$ (`IsConvexOfOrder c h`), the expression $z h''(z) / h'(z)$ is
Lindelöf subordinate on `Metric.ball (0 : ℂ) 1` to $z \mapsto 2(1 - c)z / (1 - z)$. -/
theorem IsConvexOfOrder.isSubordinate_mul_deriv_div {c : ℝ} {h : ℂ → ℂ}
    (hh : IsConvexOfOrder c h) :
    IsSubordinate (fun z ↦ z * deriv (deriv h) z / deriv h z)
      (fun z ↦ ((2 * (1 - c) : ℝ) : ℂ) * z / (1 - z)) := by
  obtain ⟨ω, hω, _, h2⟩ := exists_schwarz_of_isConvexOfOrder hh
  exact isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ h2 z hz⟩

/-- Modulus bound on $z h''(z) / h'(z)$ for $h \in \mathcal{A}_c$: on `Metric.ball (0 : ℂ) 1`,
`‖z * deriv (deriv h) z / deriv h z‖ ≤ 2 * ‖z‖ * (1 - c) / (1 - ‖z‖)`. -/
theorem IsConvexOfOrder.norm_mul_analyticPreSchwarzian_le {c : ℝ} {h : ℂ → ℂ}
    (hh : IsConvexOfOrder c h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z * deriv (deriv h) z / deriv h z‖ ≤ 2 * ‖z‖ * (1 - c) / (1 - ‖z‖) := by
  obtain ⟨ω, hω, _, h2⟩ := exists_schwarz_of_isConvexOfOrder hh
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hh.lt_one
  have hω_le : ‖ω z‖ ≤ ‖z‖ := hω.norm_le_norm hz
  have hden_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hden_le : 1 - ‖z‖ ≤ ‖1 - ω z‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - ω z‖ + ‖ω z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (1 - ω z) (ω z)
    rw [norm_one] at htri
    linarith
  rw [h2 z hz, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - c))]
  have hnum_le : 2 * (1 - c) * ‖ω z‖ ≤ 2 * ‖z‖ * (1 - c) := by nlinarith
  exact div_le_div₀ (by positivity) hnum_le hden_pos hden_le

/-- Analytic pre-Schwarzian modulus bound on $\mathcal{A}_c$: for every `h ∈ IsConvexOfOrder c` and
`z ∈ Metric.ball (0 : ℂ) 1`, `‖analyticPreSchwarzian h z‖ ≤ 2 * (1 - c) / (1 - ‖z‖)`. -/
theorem IsConvexOfOrder.norm_analyticPreSchwarzian_le {c : ℝ} {h : ℂ → ℂ}
    (hh : IsConvexOfOrder c h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖analyticPreSchwarzian h z‖ ≤ 2 * (1 - c) / (1 - ‖z‖) := by
  have hne_zero_bound : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 →
      ‖analyticPreSchwarzian h w‖ ≤ 2 * (1 - c) / (1 - ‖w‖) := fun w hw hw0 ↦ by
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hmul := IsConvexOfOrder.norm_mul_analyticPreSchwarzian_le hh hw
    rw [mul_div_assoc, ← analyticPreSchwarzian_apply, norm_mul] at hmul
    have hrhs : 2 * ‖w‖ * (1 - c) / (1 - ‖w‖) = ‖w‖ * (2 * (1 - c) / (1 - ‖w‖)) := by ring
    rw [hrhs] at hmul
    exact le_of_mul_le_mul_left hmul hw_pos
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hh1 : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) :=
      hh.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have hh2 : DifferentiableOn ℂ (deriv (deriv h)) (ball (0 : ℂ) 1) := hh1.deriv isOpen_ball
    have hpre_diff : DifferentiableOn ℂ (analyticPreSchwarzian h) (ball (0 : ℂ) 1) := by
      rw [analyticPreSchwarzian_def]
      exact hh2.div hh1 fun _ hw ↦ hh.deriv_ne_zero hw
    have hpre_cont : ContinuousAt (fun w : ℂ ↦ ‖analyticPreSchwarzian h w‖) 0 :=
      (hpre_diff.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.norm
    have hofReal_tend : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlhs : Tendsto (fun r : ℝ ↦ ‖analyticPreSchwarzian h (r : ℂ)‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖analyticPreSchwarzian h 0‖) := hpre_cont.tendsto.comp hofReal_tend
    have hrhs_cont : ContinuousAt (fun w : ℂ ↦ 2 * (1 - c) / (1 - ‖w‖)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuous_norm.continuousAt) (by simp)
    have hrhs : Tendsto (fun r : ℝ ↦ 2 * (1 - c) / (1 - ‖(r : ℂ)‖)) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * (1 - c) / (1 - ‖(0 : ℂ)‖))) := hrhs_cont.tendsto.comp hofReal_tend
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        ‖analyticPreSchwarzian h (r : ℂ)‖ ≤ 2 * (1 - c) / (1 - ‖(r : ℂ)‖) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2
      exact hne_zero_bound (r : ℂ) hr_mem (ofReal_ne_zero.mpr hr.1.ne')
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  · exact hne_zero_bound z hz hz0

/-- Radial equality in the analytic pre-Schwarzian modulus bound for `extremalAnalyticPart c`
(`c < 1 / 2`) at every `r ∈ Set.Ico 0 1`. -/
theorem norm_analyticPreSchwarzian_extremalAnalyticPart_ofReal {c r : ℝ}
    (hc : c < 1 / 2) (hr : r ∈ Ico (0 : ℝ) 1) :
    ‖analyticPreSchwarzian (extremalAnalyticPart c) (r : ℂ)‖ =
      2 * (1 - c) / (1 - ‖(r : ℂ)‖) := by
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  rw [analyticPreSchwarzian_extremalAnalyticPart hc hz, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 2 * (1 - c)), ← ofReal_one, ← ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le), Complex.norm_real,
    Real.norm_of_nonneg hr.1]

/-- Radial sharpness of the $z h''(z) / h'(z)$ modulus estimate for `extremalAnalyticPart c`
(`c < 1 / 2`) along `r ∈ Set.Ico 0 1`. -/
theorem norm_mul_analyticPreSchwarzian_extremalAnalyticPart_ofReal {c r : ℝ}
    (hc : c < 1 / 2) (hr : r ∈ Ico (0 : ℝ) 1) :
    ‖(r : ℂ) * deriv (deriv (extremalAnalyticPart c)) (r : ℂ) /
        deriv (extremalAnalyticPart c) (r : ℂ)‖ =
      2 * ‖(r : ℂ)‖ * (1 - c) / (1 - ‖(r : ℂ)‖) := by
  rw [mul_div_assoc, ← analyticPreSchwarzian_apply, norm_mul,
    norm_analyticPreSchwarzian_extremalAnalyticPart_ofReal hc hr]
  ring

end ConvexOrderSubordination

/-! ### Sharp pre-Schwarzian norm estimate on $\mathcal{H}_c$ -/

section PreSchwarzianNormEstimate

/-- Pointwise hyperbolic pre-Schwarzian weight bound on $\mathcal{H}_c$: for every
`f ∈ IsSpecialCloseToConvexHarmonic c` and `z ∈ Metric.ball (0 : ℂ) 1`,
`harmonicPreSchwarzianWeight f z ≤ 4 * (1 - c) + 1`. -/
theorem IsSpecialCloseToConvexHarmonic.harmonicPreSchwarzianWeight_le {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicPreSchwarzianWeight f z ≤ 4 * (1 - c) + 1 := by
  have hc : c ∈ Icc (-1 / 2 : ℝ) 0 := hf.mem_Icc
  have hf_norm : IsNormalizedSensePreservingHarmonic f := hf.isNormalizedSensePreservingHarmonic
  have hh : IsConvexOfOrder c (analyticPart f) := hf.isConvexOfOrder_analyticPart
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let ω : ℂ → ℂ := harmonicDilatation f
  have hω_lt : ‖ω z‖ < 1 := hf_norm.norm_harmonicDilatation_lt_one hz
  have h1ω2_pos : 0 < 1 - ‖ω z‖ ^ 2 := by nlinarith [norm_nonneg (ω z)]
  have hsp : ‖deriv ω z‖ / (1 - ‖ω z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2) :=
    TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_norm.differentiableOn_harmonicDilatation
      hf_norm.mapsTo_harmonicDilatation hz
  have hdil_le :
      ‖conj (ω z) * deriv ω z / (1 - (‖ω z‖ ^ 2 : ℂ))‖ ≤ 1 / (1 - ‖z‖ ^ 2) := by
    have hden_norm : ‖(1 : ℂ) - (‖ω z‖ ^ 2 : ℂ)‖ = 1 - ‖ω z‖ ^ 2 := by
      rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg h1ω2_pos.le]
    rw [norm_div, norm_mul, norm_conj, hden_norm]
    have hmul_le : ‖ω z‖ * ‖deriv ω z‖ ≤ ‖deriv ω z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hω_lt.le
    exact (div_le_div_of_nonneg_right hmul_le h1ω2_pos.le).trans hsp
  have hpre_le :
      ‖harmonicPreSchwarzian f z‖ ≤ 2 * (1 - c) / (1 - ‖z‖) + 1 / (1 - ‖z‖ ^ 2) := by
    rw [hf_norm.harmonicPreSchwarzian_eq_analyticPart hz, ← analyticPreSchwarzian_apply]
    exact (norm_sub_le _ _).trans
      (add_le_add (IsConvexOfOrder.norm_analyticPreSchwarzian_le hh hz) hdil_le)
  rw [harmonicPreSchwarzianWeight_apply]
  calc
    (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian f z‖
        ≤ (1 - ‖z‖ ^ 2) * (2 * (1 - c) / (1 - ‖z‖) + 1 / (1 - ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hpre_le h1z2_pos.le
    _ = 2 * (1 + ‖z‖) * (1 - c) + 1 := by
          have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
          rw [mul_add, mul_one_div_cancel h1z2_pos.ne', hfac]
          field_simp [h1z_pos.ne']
    _ ≤ 4 * (1 - c) + 1 := by nlinarith [hc.2]

/-- For every `f ∈ IsSpecialCloseToConvexHarmonic c`, the image of `Metric.ball (0 : ℂ) 1` under
`harmonicPreSchwarzianWeight f` is bounded above in `ℝ`. -/
theorem IsSpecialCloseToConvexHarmonic.bddAbove_harmonicPreSchwarzianWeight {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) :
    BddAbove (harmonicPreSchwarzianWeight f '' ball (0 : ℂ) 1) :=
  ⟨4 * (1 - c) + 1, by rintro _ ⟨z, hz, rfl⟩; exact hf.harmonicPreSchwarzianWeight_le hz⟩

/-- **Pre-Schwarzian norm bound on $\mathcal{H}_c$.** Every mapping
`f ∈ IsSpecialCloseToConvexHarmonic c` (`-1 / 2 ≤ c ≤ 0`) satisfies
`harmonicPreSchwarzianNorm f ≤ 4 * (1 - c) + 1`. -/
theorem IsSpecialCloseToConvexHarmonic.harmonicPreSchwarzianNorm_le {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) :
    harmonicPreSchwarzianNorm f ≤ 4 * (1 - c) + 1 := by
  rw [harmonicPreSchwarzianNorm_def]
  refine csSup_le ⟨harmonicPreSchwarzianWeight f 0, 0, mem_ball_self one_pos, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hf.harmonicPreSchwarzianWeight_le hz

/-- The real-centered unit-disk Möbius dilatation $\omega_d(z) = (z - d) / (1 - d z)$ used to prove
sharpness of the pre-Schwarzian norm bound on $\mathcal{H}_c$. -/
noncomputable def extremalPreSchwarzianDilatation (d : ℝ) (z : ℂ) : ℂ :=
  (z - (d : ℂ)) / (1 - (d : ℂ) * z)

/-- Function-level unfolding of `Papers.arxiv_2606_19022.extremalPreSchwarzianDilatation`. -/
theorem extremalPreSchwarzianDilatation_def (d : ℝ) :
    extremalPreSchwarzianDilatation d = fun z ↦ (z - (d : ℂ)) / (1 - (d : ℂ) * z) := by
  ext z; rw [extremalPreSchwarzianDilatation]

@[simp, grind =]
theorem extremalPreSchwarzianDilatation_apply (d : ℝ) (z : ℂ) :
    extremalPreSchwarzianDilatation d z = (z - (d : ℂ)) / (1 - (d : ℂ) * z) := by
  rw [extremalPreSchwarzianDilatation]

/-- Extremal harmonic mapping family $f_{c,d} = h_c + \overline{g_{c,d}}$ constructed from
`extremalAnalyticPart c` and `extremalPreSchwarzianDilatation d`. -/
noncomputable def extremalPreSchwarzianHarmonic (c d : ℝ) : ℂ → ℂ :=
  harmonicFromDilatation (extremalAnalyticPart c) (extremalPreSchwarzianDilatation d)

/-- Definitional unfolding of `Papers.arxiv_2606_19022.extremalPreSchwarzianHarmonic`. -/
theorem extremalPreSchwarzianHarmonic_def (c d : ℝ) :
    extremalPreSchwarzianHarmonic c d =
      harmonicFromDilatation (extremalAnalyticPart c) (extremalPreSchwarzianDilatation d) := by
  rw [extremalPreSchwarzianHarmonic]

@[simp, grind =]
theorem extremalPreSchwarzianHarmonic_apply (c d : ℝ) (z : ℂ) :
    extremalPreSchwarzianHarmonic c d z =
      harmonicFromDilatation (extremalAnalyticPart c) (extremalPreSchwarzianDilatation d) z := by
  rw [extremalPreSchwarzianHarmonic]

/-- For `d ∈ Set.Ioo 0 1`, `extremalPreSchwarzianDilatation d` is complex-differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_extremalPreSchwarzianDilatation {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (extremalPreSchwarzianDilatation d) (ball (0 : ℂ) 1) := by
  have hd_norm : ‖(d : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hd.1.le]
    exact hd.2
  simpa [extremalPreSchwarzianDilatation_def, conj_ofReal] using
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hd_norm

/-- For `d ∈ Set.Ioo 0 1`, `extremalPreSchwarzianDilatation d` maps `Metric.ball (0 : ℂ) 1` into
itself. -/
theorem mapsTo_extremalPreSchwarzianDilatation {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    MapsTo (extremalPreSchwarzianDilatation d) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hd_norm : ‖(d : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hd.1.le]
    exact hd.2
  simpa [extremalPreSchwarzianDilatation_def, conj_ofReal] using
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hd_norm

/-- For every `c ∈ Set.Icc (-1 / 2) 0` and `d ∈ Set.Ioo 0 1`, `extremalPreSchwarzianHarmonic c d`
belongs to `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic c`. -/
theorem isSpecialCloseToConvexHarmonic_extremalPreSchwarzianHarmonic {c d : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hd : d ∈ Ioo (0 : ℝ) 1) :
    IsSpecialCloseToConvexHarmonic c (extremalPreSchwarzianHarmonic c d) := by
  rw [extremalPreSchwarzianHarmonic_def]
  exact isSpecialCloseToConvexHarmonic_harmonicFromDilatation hc
    (isConvexOfOrder_extremalAnalyticPart (by linarith [hc.2]))
    (differentiableOn_extremalPreSchwarzianDilatation hd)
    (mapsTo_extremalPreSchwarzianDilatation hd)

private lemma one_sub_mul_ne_zero_of_mem_Ioo_of_mem_ball {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - (d : ℂ) * z ≠ 0 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hprod_lt : ‖(d : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.1.le]
    nlinarith [norm_nonneg z, hd.1, hd.2]
  exact (isUnit_one_sub_of_norm_lt_one hprod_lt).ne_zero

/-- Explicit Poincaré-derivative quotient of `extremalPreSchwarzianDilatation d` on
`Metric.ball (0 : ℂ) 1`:
$\overline{\omega_d(z)}\omega_d'(z) / (1 - |\omega_d(z)|^2)
  = (\overline{z} - d) / ((1 - dz)(1 - |z|^2))$. -/
theorem conj_mul_deriv_div_extremalPreSchwarzianDilatation {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conj (extremalPreSchwarzianDilatation d z) *
        deriv (extremalPreSchwarzianDilatation d) z /
        (1 - (‖extremalPreSchwarzianDilatation d z‖ ^ 2 : ℂ)) =
      (conj z - (d : ℂ)) / ((1 - (d : ℂ) * z) * (1 - (‖z‖ ^ 2 : ℂ))) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1dz : 1 - (d : ℂ) * z ≠ 0 := one_sub_mul_ne_zero_of_mem_Ioo_of_mem_ball hd hz
  have hconj_mem : conj z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_conj]; exact hz_lt
  have h1dcz : 1 - (d : ℂ) * conj z ≠ 0 :=
    one_sub_mul_ne_zero_of_mem_Ioo_of_mem_ball hd hconj_mem
  have h1d2 : (1 : ℂ) - (d : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < 1 - d ^ 2 := by nlinarith [hd.1, hd.2]
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.mpr hpos.ne'
  have h1z2 : (1 : ℂ) - (‖z‖ ^ 2 : ℂ) ≠ 0 := by
    have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.mpr hpos.ne'
  have hdω : deriv (extremalPreSchwarzianDilatation d) z =
      (1 - (d : ℂ) ^ 2) / (1 - (d : ℂ) * z) ^ 2 := by
    have h := TauCeti.hasDerivAt_unitDiscMoebiusFormula (d : ℂ) z
      (by simpa [conj_ofReal] using h1dz)
    rw [extremalPreSchwarzianDilatation_def]
    simpa [conj_ofReal, sq] using h.deriv
  have hden_prod : (1 - (d : ℂ) * z) * (1 - (d : ℂ) * conj z) ≠ 0 := mul_ne_zero h1dz h1dcz
  have hω_norm_sq :
      (1 : ℂ) - (‖extremalPreSchwarzianDilatation d z‖ ^ 2 : ℂ) =
        (1 - (d : ℂ) ^ 2) * (1 - (‖z‖ ^ 2 : ℂ)) /
          ((1 - (d : ℂ) * z) * (1 - (d : ℂ) * conj z)) := by
    have hmul_self : ∀ w : ℂ, (‖w‖ ^ 2 : ℂ) = w * conj w := fun w ↦ by
      rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    rw [hmul_self, hmul_self z, extremalPreSchwarzianDilatation_apply]
    simp only [map_div₀, map_sub, map_one, map_mul, conj_ofReal]
    rw [div_mul_div_comm, one_sub_div hden_prod]
    congr 1
    ring
  rw [hdω, hω_norm_sq, extremalPreSchwarzianDilatation_apply]
  simp only [map_div₀, map_sub, map_one, map_mul, conj_ofReal]
  have hdenL :
      (1 - (d : ℂ) * conj z) * (1 - (d : ℂ) * z) ^ 2 ≠ 0 :=
    mul_ne_zero h1dcz (pow_ne_zero 2 h1dz)
  have hdenB :
      (1 - (d : ℂ) ^ 2) * (1 - (‖z‖ ^ 2 : ℂ)) /
        ((1 - (d : ℂ) * z) * (1 - (d : ℂ) * conj z)) ≠ 0 :=
    div_ne_zero (mul_ne_zero h1d2 h1z2) hden_prod
  have hdenR :
      ((1 - (d : ℂ) * z) * (1 - (‖z‖ ^ 2 : ℂ))) *
        ((1 - (d : ℂ) * z) * (1 - (d : ℂ) * conj z)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1dz h1z2) hden_prod
  rw [div_mul_div_comm, div_eq_iff hdenB, div_mul_div_comm, div_eq_div_iff hdenL hdenR]
  ring

/-- Closed-form harmonic pre-Schwarzian derivative of `extremalPreSchwarzianHarmonic c d` on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicPreSchwarzian_extremalPreSchwarzianHarmonic {c d : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hd : d ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicPreSchwarzian (extremalPreSchwarzianHarmonic c d) z =
      ((2 * (1 - c) : ℝ) : ℂ) / (1 - z) -
        (conj z - (d : ℂ)) / ((1 - (d : ℂ) * z) * (1 - (‖z‖ ^ 2 : ℂ))) := by
  have hc_lt : c < 1 / 2 := by linarith [hc.2]
  have hh : IsConvexOfOrder c (extremalAnalyticPart c) := isConvexOfOrder_extremalAnalyticPart hc_lt
  obtain ⟨hf_norm, heq_h, _, hdil⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hw ↦ hh.deriv_ne_zero hw)
    (differentiableOn_extremalPreSchwarzianDilatation hd)
    (mapsTo_extremalPreSchwarzianDilatation hd)
  rw [extremalPreSchwarzianHarmonic_def, hf_norm.harmonicPreSchwarzian_eq_analyticPart hz]
  have hev_h : analyticPart (harmonicFromDilatation (extremalAnalyticPart c)
      (extremalPreSchwarzianDilatation d)) =ᶠ[𝓝 z] extremalAnalyticPart c :=
    heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hev_h' : deriv (analyticPart (harmonicFromDilatation (extremalAnalyticPart c)
      (extremalPreSchwarzianDilatation d))) =ᶠ[𝓝 z] deriv (extremalAnalyticPart c) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      (heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
  have hev_ω : harmonicDilatation (harmonicFromDilatation (extremalAnalyticPart c)
      (extremalPreSchwarzianDilatation d)) =ᶠ[𝓝 z] extremalPreSchwarzianDilatation d :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdil w hw
  rw [hev_h'.deriv_eq, hev_h.deriv_eq, ← analyticPreSchwarzian_apply,
    analyticPreSchwarzian_extremalAnalyticPart hc_lt hz, hdil z hz, hev_ω.deriv_eq,
    conj_mul_deriv_div_extremalPreSchwarzianDilatation hd hz]

/-- Radial hyperbolic pre-Schwarzian weight of `extremalPreSchwarzianHarmonic c d` for
`r ∈ Set.Ico 0 1`:
`harmonicPreSchwarzianWeight (extremalPreSchwarzianHarmonic c d) (r : ℂ) =
  |2 * (1 - c) * (1 + r) - (r - d) / (1 - d * r)|`. -/
theorem harmonicPreSchwarzianWeight_extremalPreSchwarzianHarmonic_ofReal {c d r : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hd : d ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    harmonicPreSchwarzianWeight (extremalPreSchwarzianHarmonic c d) (r : ℂ) =
      |2 * (1 - c) * (1 + r) - (r - d) / (1 - d * r)| := by
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have h1r_ne : (1 : ℝ) - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1dr_ne : (1 : ℝ) - d * r ≠ 0 := by nlinarith [hd.1, hd.2, hr.1, hr.2]
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
  rw [harmonicPreSchwarzianWeight_apply,
    harmonicPreSchwarzian_extremalPreSchwarzianHarmonic hc hd hz, hnorm_r, conj_ofReal]
  have h1rc_ne : (1 : ℂ) - (r : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr h1r_ne
  have h1drc_ne : (1 : ℂ) - (d : ℂ) * (r : ℂ) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr h1dr_ne
  have h1r2c_ne : (1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr h1r2_pos.ne'
  have hprod_eq :
      ((1 - r ^ 2 : ℝ) : ℂ) *
          (((2 * (1 - c) : ℝ) : ℂ) / (1 - (r : ℂ)) -
            ((r : ℂ) - (d : ℂ)) / ((1 - (d : ℂ) * (r : ℂ)) * (1 - ((r ^ 2 : ℝ) : ℂ)))) =
        ((2 * (1 - c) * (1 + r) - (r - d) / (1 - d * r) : ℝ) : ℂ) := by
    have hfac : ((1 - r ^ 2 : ℝ) : ℂ) = (1 - (r : ℂ)) * (1 + (r : ℂ)) := by push_cast; ring
    have hfirst :
        ((1 - r ^ 2 : ℝ) : ℂ) * (((2 * (1 - c) : ℝ) : ℂ) / (1 - (r : ℂ))) =
          ((2 * (1 - c) * (1 + r) : ℝ) : ℂ) := by
      rw [hfac]; field_simp [h1rc_ne]; push_cast; ring
    have hsecond :
        ((1 - r ^ 2 : ℝ) : ℂ) * (((r : ℂ) - (d : ℂ)) /
            ((1 - (d : ℂ) * (r : ℂ)) * (1 - ((r ^ 2 : ℝ) : ℂ)))) =
          (((r - d) / (1 - d * r) : ℝ) : ℂ) := by
      field_simp [h1drc_ne, h1r2c_ne, h1dr_ne]; push_cast; ring
    rw [mul_sub, hfirst, hsecond, ofReal_sub]
  have hnorm_mul := congrArg norm hprod_eq
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r2_pos.le, Complex.norm_real,
    Real.norm_eq_abs] at hnorm_mul
  simpa only [ofReal_pow] using hnorm_mul

/-- For every `c ∈ Set.Icc (-1 / 2) 0`, the pre-Schwarzian norms of the extremal family
`d ↦ extremalPreSchwarzianHarmonic c d` (`d ∈ Set.Ioo 0 1`) are bounded above in `ℝ`. -/
theorem bddAbove_harmonicPreSchwarzianNorm_extremalFamily {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    BddAbove ((fun d : ℝ ↦ harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic c d)) ''
      Ioo (0 : ℝ) 1) :=
  ⟨4 * (1 - c) + 1, by
    rintro _ ⟨d, hd, rfl⟩
    exact (isSpecialCloseToConvexHarmonic_extremalPreSchwarzianHarmonic hc hd)
      |>.harmonicPreSchwarzianNorm_le⟩

/-- **Sharpness of the pre-Schwarzian norm bound along the extremal family.** For every
`c ∈ Set.Icc (-1 / 2) 0`,
`sSup ((fun d ↦ harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic c d)) '' Ioo 0 1) =
  4 * (1 - c) + 1`. -/
theorem sSup_harmonicPreSchwarzianNorm_extremalFamily {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    sSup ((fun d : ℝ ↦ harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic c d)) ''
      Ioo (0 : ℝ) 1) = 4 * (1 - c) + 1 := by
  let S : Set ℝ :=
    (fun d : ℝ ↦ harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic c d)) '' Ioo (0 : ℝ) 1
  have hS_bdd : BddAbove S := bddAbove_harmonicPreSchwarzianNorm_extremalFamily hc
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hS_ne : S.Nonempty := ⟨_, 1 / 2, hhalf, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (isSpecialCloseToConvexHarmonic_extremalPreSchwarzianHarmonic hc hd)
      |>.harmonicPreSchwarzianNorm_le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hden_pos : 0 < 4 * (1 - c) + 4 := by linarith [hc.2]
    let δ : ℝ := min (1 / 4) (ε / (4 * (1 - c) + 4))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden_pos)
    have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (4 * (1 - c) + 4) := min_le_right _ _
    let r : ℝ := 1 - δ
    let d : ℝ := 1 - δ ^ 2
    have hr_mem : r ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hz_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_mem.1]
      exact hr_mem.2
    have hd_mem : d ∈ Ioo (0 : ℝ) 1 := by
      dsimp [d]
      exact ⟨by nlinarith, by nlinarith⟩
    have hq_pos : 0 < 1 + δ - δ ^ 2 := by nlinarith
    have hfrac_eq : (r - d) / (1 - d * r) = -(1 - δ) / (1 + δ - δ ^ 2) := by
      have hnum : r - d = -δ * (1 - δ) := by dsimp [r, d]; ring
      have hden : 1 - d * r = δ * (1 + δ - δ ^ 2) := by dsimp [r, d]; ring
      rw [hnum, hden]
      field_simp [hδ_pos.ne', hq_pos.ne']
    have hfrac_ge : 1 - 2 * δ ≤ (1 - δ) / (1 + δ - δ ^ 2) := by
      rw [le_div_iff₀ hq_pos]
      nlinarith [sq_nonneg δ]
    have hval_ge :
        4 * (1 - c) + 1 - ε ≤ |2 * (1 - c) * (1 + r) - (r - d) / (1 - d * r)| := by
      have hinner :
          4 * (1 - c) + 1 - ε ≤ 2 * (1 - c) * (1 + r) - (r - d) / (1 - d * r) := by
        rw [hfrac_eq, neg_div, sub_neg_eq_add]
        have hmul_eps : (2 * (1 - c) + 2) * δ ≤ ε := by
          have h1 : (2 * (1 - c) + 2) * δ ≤ (4 * (1 - c) + 4) * δ := by nlinarith [hc.2]
          have h2 : (4 * (1 - c) + 4) * δ ≤ ε := (le_div_iff₀' hden_pos).mp hδ_le_eps
          linarith
        dsimp [r]
        nlinarith [hc.2]
      exact hinner.trans (le_abs_self _)
    have hw_le_norm :
        harmonicPreSchwarzianWeight (extremalPreSchwarzianHarmonic c d) (r : ℂ) ≤
          harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic c d) := by
      rw [harmonicPreSchwarzianNorm_def]
      exact le_csSup
        (isSpecialCloseToConvexHarmonic_extremalPreSchwarzianHarmonic hc
          hd_mem).bddAbove_harmonicPreSchwarzianWeight
        ⟨(r : ℂ), hz_mem, rfl⟩
    have hnorm_le_sup :
        harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic c d) ≤ sSup S :=
      le_csSup hS_bdd ⟨d, hd_mem, rfl⟩
    rw [← harmonicPreSchwarzianWeight_extremalPreSchwarzianHarmonic_ofReal hc hd_mem hr_mem]
      at hval_ge
    linarith

/-- For every `c : ℝ`, the set of pre-Schwarzian norms across the class
`IsSpecialCloseToConvexHarmonic c` is bounded above in `ℝ`. -/
theorem bddAbove_harmonicPreSchwarzianNorm_specialCloseToConvex (c : ℝ) :
    BddAbove (harmonicPreSchwarzianNorm '' {f : ℂ → ℂ | IsSpecialCloseToConvexHarmonic c f}) :=
  ⟨4 * (1 - c) + 1, by rintro _ ⟨f, hf, rfl⟩; exact hf.harmonicPreSchwarzianNorm_le⟩

/-- **Sharp pre-Schwarzian norm supremum over $\mathcal{H}_c$.** For every
`c ∈ Set.Icc (-1 / 2) 0`,
`sSup (harmonicPreSchwarzianNorm '' {f | IsSpecialCloseToConvexHarmonic c f}) = 4 * (1 - c) + 1`. -/
theorem sSup_harmonicPreSchwarzianNorm_specialCloseToConvex {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    sSup (harmonicPreSchwarzianNorm '' {f : ℂ → ℂ | IsSpecialCloseToConvexHarmonic c f}) =
      4 * (1 - c) + 1 := by
  obtain ⟨f₀, hf₀, _⟩ := exists_nonholomorphic_isSpecialCloseToConvexHarmonic hc
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨harmonicPreSchwarzianNorm f₀, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hf.harmonicPreSchwarzianNorm_le
  · rw [← sSup_harmonicPreSchwarzianNorm_extremalFamily hc]
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    refine csSup_le_csSup (bddAbove_harmonicPreSchwarzianNorm_specialCloseToConvex c)
      ⟨_, 1 / 2, hhalf, rfl⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨extremalPreSchwarzianHarmonic c d,
      isSpecialCloseToConvexHarmonic_extremalPreSchwarzianHarmonic hc hd, rfl⟩

private lemma radialWeight_at_half_le_nine_halves {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    |2 * (1 - (0 : ℝ)) * (1 + r) - (r - 1 / 2) / (1 - (1 / 2) * r)| ≤ 9 / 2 := by
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * r := by linarith [hr.2]
  have h2r_pos : 0 < 2 - r := by linarith [hr.2]
  have hval_eq :
      2 * (1 - (0 : ℝ)) * (1 + r) - (r - 1 / 2) / (1 - (1 / 2) * r) =
        (5 - 2 * r ^ 2) / (2 - r) := by
    field_simp [hden_pos.ne', h2r_pos.ne']; ring
  have hpos : 0 ≤ (5 - 2 * r ^ 2) / (2 - r) :=
    div_nonneg (by nlinarith [hr.1, hr.2]) h2r_pos.le
  rw [hval_eq, abs_of_nonneg hpos, div_le_iff₀ h2r_pos]
  nlinarith [sq_nonneg (2 * r - 9 / 4)]

/-- Boundedness above of the fixed-$d$ radial pre-Schwarzian weight at `c = 0` and `d = 1 / 2`. -/
theorem bddAbove_radialWeight_at_half :
    BddAbove ((fun r : ℝ ↦
      |2 * (1 - (0 : ℝ)) * (1 + r) - (r - 1 / 2) / (1 - (1 / 2) * r)|) '' Ico (0 : ℝ) 1) :=
  ⟨9 / 2, by rintro _ ⟨r, hr, rfl⟩; exact radialWeight_at_half_le_nine_halves hr⟩

/-- At `c = 0` and `d = 1 / 2`, the radial supremum $L_{1/2}$ on `[0, 1)` satisfies
$L_{1/2} \le 9 / 2$. -/
theorem sSup_radialWeight_le_nine_halves_at_half :
    sSup ((fun r : ℝ ↦
      |2 * (1 - (0 : ℝ)) * (1 + r) - (r - 1 / 2) / (1 - (1 / 2) * r)|) '' Ico (0 : ℝ) 1) ≤
      9 / 2 := by
  refine csSup_le ⟨_, 0, left_mem_Ico.mpr zero_lt_one, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact radialWeight_at_half_le_nine_halves hr

/-- Clarifying fixed-$d$ bound at `c = 0` and `d = 1 / 2`: the radial supremum $L_{1/2}$ on
`[0, 1)` is strictly less than $5 = 4(1 - 0) + 1$. -/
theorem sSup_radialWeight_lt_five_at_half :
    sSup ((fun r : ℝ ↦
      |2 * (1 - (0 : ℝ)) * (1 + r) - (r - 1 / 2) / (1 - (1 / 2) * r)|) '' Ico (0 : ℝ) 1) < 5 :=
  sSup_radialWeight_le_nine_halves_at_half.trans_lt (by norm_num)

private lemma norm_extremal_zero_half_aux_of_re_gt {z : ℂ} (hz_lt : ‖z‖ < 1)
    (h1z_ne : 1 - z ≠ 0) (h1dz_ne : 1 - (((1 / 2 : ℝ) : ℂ)) * z ≠ 0) (hre : 3 / 4 < z.re) :
    ‖((2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) / (1 - z) -
        (conj z - (((1 / 2 : ℝ) : ℂ))) / (1 - (((1 / 2 : ℝ) : ℂ)) * z)‖ ≤ 9 / 2 := by
  let A : ℂ := ((2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) / (1 - z) - 1
  let B : ℂ := 1 - (conj z - (((1 / 2 : ℝ) : ℂ))) / (1 - (((1 / 2 : ℝ) : ℂ)) * z)
  have hsplit :
      ((2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) / (1 - z) -
          (conj z - (((1 / 2 : ℝ) : ℂ))) / (1 - (((1 / 2 : ℝ) : ℂ)) * z) = A + B := by
    dsimp [A, B]; ring
  have hnsq_lt : z.re ^ 2 + z.im ^ 2 < 1 := by
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rwa [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at hsq
  have hx_le : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have hx_ge : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  have hA_le : ‖A‖ ≤ 3 := by
    have hA_eq : A = (((2 * (1 - (z.re ^ 2 + z.im ^ 2)) : ℝ) : ℂ) - (1 - z)) / (1 - z) := by
      dsimp [A]
      rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq]
      field_simp [h1z_ne]
    rw [hA_eq, norm_div, div_le_iff₀ (norm_pos_iff.mpr h1z_ne),
      ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq]
    have hnum_nsq :
        normSq (((2 * (1 - (z.re ^ 2 + z.im ^ 2)) : ℝ) : ℂ) - (1 - z)) =
          (1 + z.re - 2 * (z.re ^ 2 + z.im ^ 2)) ^ 2 + z.im ^ 2 := by
      rw [normSq_apply]
      simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im]; ring
    have hden_nsq : normSq (1 - z) = (1 - z.re) ^ 2 + z.im ^ 2 := by
      rw [normSq_apply]; simp only [sub_re, one_re, sub_im, one_im]; ring
    rw [hnum_nsq, hden_nsq]
    have hid :
        (3 : ℝ) ^ 2 * ((1 - z.re) ^ 2 + z.im ^ 2) -
            ((1 + z.re - 2 * (z.re ^ 2 + z.im ^ 2)) ^ 2 + z.im ^ 2) =
          4 * ((1 - z.re) ^ 3 * (2 + z.re) +
            z.im ^ 2 * ((1 - (z.re ^ 2 + z.im ^ 2)) + (1 + z.re) * (2 - z.re))) := by ring
    have h1mx : 0 ≤ 1 - z.re := by linarith
    have h2px : 0 ≤ 2 + z.re := by linarith
    have h1x : 0 ≤ 1 + z.re := by linarith
    have h2x : 0 ≤ 2 - z.re := by linarith
    have h1s : 0 ≤ 1 - (z.re ^ 2 + z.im ^ 2) := by linarith
    have hdiff :
        0 ≤ 4 * ((1 - z.re) ^ 3 * (2 + z.re) +
          z.im ^ 2 * ((1 - (z.re ^ 2 + z.im ^ 2)) + (1 + z.re) * (2 - z.re))) := by positivity
    linarith
  have hB_le : ‖B‖ ≤ 3 / 2 := by
    have hB_eq :
        B = (((3 / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) : ℂ)) * z - conj z) /
            (1 - (((1 / 2 : ℝ) : ℂ)) * z) := by
      dsimp [B]; field_simp [h1dz_ne]; push_cast; ring
    have hden_ge : 1 / 2 ≤ ‖1 - (((1 / 2 : ℝ) : ℂ)) * z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - (((1 / 2 : ℝ) : ℂ)) * z‖ + ‖(((1 / 2 : ℝ) : ℂ)) * z‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (1 - (((1 / 2 : ℝ) : ℂ)) * z) ((((1 / 2 : ℝ) : ℂ)) * z)
      have hhalf_z : ‖(((1 / 2 : ℝ) : ℂ)) * z‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      rw [norm_one] at htri; linarith
    have hnum_le : ‖(((3 / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) : ℂ)) * z - conj z)‖ ≤ 3 / 4 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← normSq_eq_norm_sq, normSq_apply]
      simp only [sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, conj_re, sub_im,
        mul_im, add_zero, conj_im]
      nlinarith
    rw [hB_eq, norm_div]
    calc
      ‖(((3 / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) : ℂ)) * z - conj z)‖ /
          ‖1 - (((1 / 2 : ℝ) : ℂ)) * z‖
          ≤ (3 / 4) / (1 / 2) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ = 3 / 2 := by norm_num
  rw [hsplit]
  exact (norm_add_le A B).trans (by linarith)

/-- Clarifying fixed-$d$ bound on the full unit disk at `c = 0` and `d = 1 / 2`: the pre-Schwarzian
norm of `extremalPreSchwarzianHarmonic 0 (1 / 2)` is strictly less than $5 = 4(1 - 0) + 1$, showing
that sharpness in `sSup_harmonicPreSchwarzianNorm_extremalFamily` is achieved in the limit
$d \to 1^-$ rather than at a single fixed $d \in (0, 1)$. -/
theorem harmonicPreSchwarzianNorm_extremal_zero_half_lt_five :
    harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic 0 (1 / 2)) < 5 := by
  have hc : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) 0 := by constructor <;> norm_num
  have hd : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  suffices hle : harmonicPreSchwarzianNorm (extremalPreSchwarzianHarmonic 0 (1 / 2)) ≤ 19 / 4 from
    hle.trans_lt (by norm_num)
  rw [harmonicPreSchwarzianNorm_def]
  refine csSup_le ⟨_, 0, mem_ball_self one_pos, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_ne : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz_lt).ne_zero
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z2c_ne : (1 : ℂ) - (‖z‖ ^ 2 : ℂ) ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr h1z2_pos.ne'
  have h1dz_ne : 1 - (((1 / 2 : ℝ) : ℂ)) * z ≠ 0 :=
    one_sub_mul_ne_zero_of_mem_Ioo_of_mem_ball hd hz
  let W : ℂ :=
    ((2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) / (1 - z) -
      (conj z - (((1 / 2 : ℝ) : ℂ))) / (1 - (((1 / 2 : ℝ) : ℂ)) * z)
  have hW_eq : harmonicPreSchwarzianWeight (extremalPreSchwarzianHarmonic 0 (1 / 2)) z = ‖W‖ := by
    have hmul :
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
            harmonicPreSchwarzian (extremalPreSchwarzianHarmonic 0 (1 / 2)) z = W := by
      rw [harmonicPreSchwarzian_extremalPreSchwarzianHarmonic hc hd hz]
      dsimp only [W]
      have h2 : ((2 * (1 - (0 : ℝ)) : ℝ) : ℂ) = 2 := by norm_num
      rw [h2]; push_cast; field_simp [h1z_ne, h1dz_ne, h1z2c_ne]
    have hn := congrArg norm hmul
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1z2_pos.le] at hn
    rw [harmonicPreSchwarzianWeight_apply, hn]
  rw [hW_eq]
  have hdil_norm_lt : ‖(conj z - (((1 / 2 : ℝ) : ℂ))) / (1 - (((1 / 2 : ℝ) : ℂ)) * z)‖ < 1 := by
    have hm' := mapsTo_extremalPreSchwarzianDilatation hd hz
    rw [mem_ball_zero_iff, extremalPreSchwarzianDilatation_apply, norm_div] at hm'
    rw [norm_div]
    have hnum_eq : ‖conj z - (((1 / 2 : ℝ) : ℂ))‖ = ‖z - (((1 / 2 : ℝ) : ℂ))‖ := by
      rw [← norm_conj (z - (((1 / 2 : ℝ) : ℂ))), map_sub, conj_ofReal]
    rw [hnum_eq]; exact hm'
  by_cases hnorm : ‖z‖ ≤ 7 / 8
  · have h1z_ge : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (1 - z) z
      rw [norm_one] at htri; linarith
    have hfirst_le : ‖((2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) / (1 - z)‖ ≤ 2 * (1 + ‖z‖) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - ‖z‖ ^ 2))]
      have hpos1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
      calc
        2 * (1 - ‖z‖ ^ 2) / ‖1 - z‖
            ≤ 2 * (1 - ‖z‖ ^ 2) / (1 - ‖z‖) :=
              div_le_div_of_nonneg_left (by positivity) hpos1z h1z_ge
        _ = 2 * (1 + ‖z‖) := by
              have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
              rw [hfac]; field_simp [hpos1z.ne']
    have htot := (norm_sub_le _ _).trans (add_le_add hfirst_le hdil_norm_lt.le)
    dsimp only [W]; linarith
  · push Not at hnorm
    by_cases hre : z.re ≤ 3 / 4
    · have h1z_ge : 1 / 4 ≤ ‖1 - z‖ := by
        have hre_le : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
        rw [sub_re, one_re] at hre_le; linarith
      have hfirst_le : ‖((2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) / (1 - z)‖ ≤ 15 / 8 := by
        rw [norm_div, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - ‖z‖ ^ 2))]
        calc
          2 * (1 - ‖z‖ ^ 2) / ‖1 - z‖
              ≤ 2 * (1 - ‖z‖ ^ 2) / (1 / 4) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) h1z_ge
          _ ≤ 15 / 8 := by nlinarith
      have htot := (norm_sub_le _ _).trans (add_le_add hfirst_le hdil_norm_lt.le)
      dsimp only [W]; linarith
    · push Not at hre
      have h92 := norm_extremal_zero_half_aux_of_re_gt hz_lt h1z_ne h1dz_ne hre
      dsimp only [W]; linarith

end PreSchwarzianNormEstimate

/-! ### Study's convexity equivalence and the $c = 0$ corollary -/

section StudyConverseAndCorollary

private lemma not_isMaxOn_of_hasDerivAt_second_pos {ψ ψ' : ℝ → ℝ} {a b t₀ c : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hmax : IsMaxOn ψ (Icc a b) t₀)
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t) (hψ'0 : ψ' t₀ = 0)
    (hψ'' : HasDerivAt ψ' c t₀) (hc : 0 < c) : False := by
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (hasDerivAt_iff_tendsto_slope.mp hψ'').eventually (Ioi_mem_nhds hc)
  set t₁ : ℝ := min ((t₀ + b) / 2) (t₀ + δ / 2)
  have ht₀_lt : t₀ < t₁ := lt_min (by linarith [ht₀.2]) (by linarith)
  have ht₁_lt : t₁ < b := (min_le_left _ _).trans_lt (by linarith [ht₀.2])
  have hsub : Icc t₀ t₁ ⊆ Icc a b := fun _ hs ↦ ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_lt.le⟩
  obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_lt
    (fun s hs ↦ (hψ s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ s (hsub (Ioo_subset_Icc_self hs)))
  have hsl := hδ_spec (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [min_le_right ((t₀ + b) / 2) (t₀ + δ / 2), hs.2]) hs.1.ne'
  rw [slope_def_field, hψ'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at hsl
  linarith [div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax ⟨ht₀.1.le.trans ht₀_lt.le, ht₁_lt.le⟩)) (sub_nonneg.mpr ht₀_lt.le)]

private lemma hasDerivAt_normSq_comp_real {u u' : ℝ → ℂ} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (conj (u t) * u' t).re) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma hasDerivAt_two_mul_re_conj_mul {u u' : ℝ → ℂ} {u''₀ : ℂ} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u''₀ t) :
    HasDerivAt (fun s : ℝ ↦ 2 * (conj (u s) * u' s).re)
      (2 * (normSq (u' t) + (conj (u t) * u''₀).re)) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hre' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu'
  have him' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu'
  refine ((((hre.fun_mul hre').fun_add (him.fun_mul him')).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
        sub_neg_eq_add])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, normSq_apply, mul_re, conj_re, conj_im,
    neg_mul, sub_neg_eq_add]; ring

private lemma mul_exp_ofReal_mul_I_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    w * exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mem_ball_zero_iff.mp hw

private lemma midpoint_rot_mem_image {h : ℂ → ℂ} (hconv : Convex ℝ (h '' ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (δ : ℝ) :
    (2 : ℂ)⁻¹ * (h (w * exp ((δ : ℂ) * I)) + h (w * exp (((-δ : ℝ) : ℂ) * I))) ∈
      h '' ball (0 : ℂ) 1 := by
  have h1 : h (w * exp ((δ : ℂ) * I)) ∈ h '' ball (0 : ℂ) 1 :=
    mem_image_of_mem h (mul_exp_ofReal_mul_I_mem_ball hw δ)
  have h2 : h (w * exp (((-δ : ℝ) : ℂ) * I)) ∈ h '' ball (0 : ℂ) 1 :=
    mem_image_of_mem h (mul_exp_ofReal_mul_I_mem_ball hw (-δ))
  have hmid := hconv h1 h2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)
  refine (show (1 / 2 : ℝ) • h (w * exp ((δ : ℂ) * I)) +
      (1 / 2 : ℝ) • h (w * exp (((-δ : ℝ) : ℂ) * I)) =
      (2 : ℂ)⁻¹ * (h (w * exp ((δ : ℂ) * I)) + h (w * exp (((-δ : ℝ) : ℂ) * I))) from ?_) ▸ hmid
  simp only [Complex.real_smul]
  push_cast
  ring

private lemma normSq_invFunOn_midpoint_rot_le {h : ℂ → ℂ} (hs : IsSchlicht h)
    (hconv : Convex ℝ (h '' ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (δ : ℝ) :
    normSq (Function.invFunOn h (ball (0 : ℂ) 1) ((2 : ℂ)⁻¹ *
      (h (z * exp ((δ : ℂ) * I)) + h (z * exp (((-δ : ℝ) : ℂ) * I))))) ≤ normSq z := by
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hs.differentiableOn
  have hh_inj : InjOn h (ball (0 : ℂ) 1) := hs.injOn
  let U : Set ℂ := h '' ball (0 : ℂ) 1
  let inv_h : ℂ → ℂ := Function.invFunOn h (ball (0 : ℂ) 1)
  have hinv_diff : DifferentiableOn ℂ inv_h U := hh_diff.invFunOn isOpen_ball hh_inj
  let M : ℂ → ℂ := fun w ↦
    (2 : ℂ)⁻¹ * (h (w * exp ((δ : ℂ) * I)) + h (w * exp (((-δ : ℝ) : ℂ) * I)))
  have hM_diff : DifferentiableOn ℂ M (ball (0 : ℂ) 1) :=
    (differentiableOn_const (2 : ℂ)⁻¹).mul
      ((hh_diff.comp (differentiableOn_id.mul (differentiableOn_const _))
        fun _ hw ↦ mul_exp_ofReal_mul_I_mem_ball hw δ).add
       (hh_diff.comp (differentiableOn_id.mul (differentiableOn_const _))
        fun _ hw ↦ mul_exp_ofReal_mul_I_mem_ball hw (-δ)))
  have hM_maps : MapsTo M (ball (0 : ℂ) 1) U := fun _ hw ↦ midpoint_rot_mem_image hconv hw δ
  let K : ℂ → ℂ := inv_h ∘ M
  have hK_schwarz : IsSchwarzMap K := by
    rw [isSchwarzMap_iff]
    refine ⟨hinv_diff.comp hM_diff hM_maps, fun w hw ↦ Function.invFunOn_mem (hM_maps hw), ?_⟩
    have hM0 : M 0 = h 0 := by dsimp [M]; simp only [zero_mul]; ring
    dsimp [K]; rw [hM0]
    exact hh_inj.leftInvOn_invFunOn (mem_ball_self one_pos)
  have hnorm := hK_schwarz.norm_le_norm hz
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnorm

private lemma re_one_add_mul_deriv_div_nonneg_of_convex_image {h : ℂ → ℂ} (hs : IsSchlicht h)
    (hconv : Convex ℝ (h '' ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ (1 + z * deriv (deriv h) z / deriv h z).re := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  by_contra hneg
  push Not at hneg
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hs.differentiableOn
  have hh_inj : InjOn h (ball (0 : ℂ) 1) := hs.injOn
  have hh_deriv_ne : ∀ w ∈ ball (0 : ℂ) 1, deriv h w ≠ 0 :=
    fun _ hw ↦ TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_ball hh_inj hw
  have hh1 : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh_diff.deriv isOpen_ball
  let U : Set ℂ := h '' ball (0 : ℂ) 1
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hh_diff hh_inj
  let inv_h : ℂ → ℂ := Function.invFunOn h (ball (0 : ℂ) 1)
  have hinv_diff : DifferentiableOn ℂ inv_h U := hh_diff.invFunOn isOpen_ball hh_inj
  have hinv1 : DifferentiableOn ℂ (deriv inv_h) U := hinv_diff.deriv hU_open
  let Fz : ℂ := 1 + z * deriv (deriv h) z / deriv h z
  let w_pos : ℝ → ℂ := fun δ ↦ z * exp ((δ : ℂ) * I)
  let w_neg : ℝ → ℂ := fun δ ↦ z * exp (((-δ : ℝ) : ℂ) * I)
  let μ : ℝ → ℂ := fun δ ↦ (2 : ℂ)⁻¹ * (h (w_pos δ) + h (w_neg δ))
  let μ' : ℝ → ℂ :=
    fun δ ↦ (2 : ℂ)⁻¹ * (deriv h (w_pos δ) * (I * w_pos δ) +
      deriv h (w_neg δ) * (-I * w_neg δ))
  let u : ℝ → ℂ := fun δ ↦ inv_h (μ δ)
  let u' : ℝ → ℂ := fun δ ↦ deriv inv_h (μ δ) * μ' δ
  let ψ : ℝ → ℝ := fun δ ↦ normSq (u δ)
  let ψ' : ℝ → ℝ := fun δ ↦ 2 * (conj (u δ) * u' δ).re
  have hw_pos_mem : ∀ δ : ℝ, w_pos δ ∈ ball (0 : ℂ) 1 :=
    fun δ ↦ mul_exp_ofReal_mul_I_mem_ball hz δ
  have hw_neg_mem : ∀ δ : ℝ, w_neg δ ∈ ball (0 : ℂ) 1 :=
    fun δ ↦ mul_exp_ofReal_mul_I_mem_ball hz (-δ)
  have hw_pos_d : ∀ δ : ℝ, HasDerivAt w_pos (I * w_pos δ) δ := fun δ ↦
    ((((hasDerivAt_id δ).ofReal_comp.mul_const I).cexp).const_mul z).congr_deriv
      (by dsimp [w_pos]; ring)
  have hw_neg_d : ∀ δ : ℝ, HasDerivAt w_neg (-I * w_neg δ) δ := fun δ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((-s : ℝ) : ℂ) * I) (-I) δ := by
      simpa [ofReal_neg, neg_mul] using ((hasDerivAt_id δ).neg.ofReal_comp.mul_const I)
    exact ((hlin.cexp).const_mul z).congr_deriv (by dsimp [w_neg]; ring)
  have hμ_mem : ∀ δ : ℝ, μ δ ∈ U := fun δ ↦ midpoint_rot_mem_image hconv hz δ
  have hμ_d : ∀ δ : ℝ, HasDerivAt μ (μ' δ) δ := fun δ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ h (w_pos s)) (deriv h (w_pos δ) * (I * w_pos δ)) δ :=
      ((hh_diff.differentiableAt (isOpen_ball.mem_nhds (hw_pos_mem δ))).hasDerivAt.scomp δ
        (hw_pos_d δ)).congr_deriv (by rw [smul_eq_mul]; ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ h (w_neg s)) (deriv h (w_neg δ) * (-I * w_neg δ)) δ :=
      ((hh_diff.differentiableAt (isOpen_ball.mem_nhds (hw_neg_mem δ))).hasDerivAt.scomp δ
        (hw_neg_d δ)).congr_deriv (by rw [smul_eq_mul]; ring)
    exact (hd1.add hd2).const_mul (2 : ℂ)⁻¹
  have hμ0 : μ 0 = h z := by
    dsimp [μ, w_pos, w_neg]; simp only [ofReal_zero, zero_mul, exp_zero, mul_one, neg_zero]; ring
  have hμ'0 : μ' 0 = 0 := by
    dsimp [μ', w_pos, w_neg]; simp only [ofReal_zero, zero_mul, exp_zero, mul_one, neg_zero]; ring
  have hμ''0 : HasDerivAt μ' (-(z ^ 2 * deriv (deriv h) z + z * deriv h z)) 0 := by
    have hw_pos0 : w_pos 0 = z := by simp [w_pos]
    have hw_neg0 : w_neg 0 = z := by simp [w_neg]
    have hd1_left : HasDerivAt (fun s : ℝ ↦ deriv h (w_pos s)) (deriv (deriv h) z * (I * z)) 0 :=
      ((hh1.differentiableAt (isOpen_ball.mem_nhds (hw_pos_mem 0))).hasDerivAt.scomp 0
        (hw_pos_d 0)).congr_deriv (by rw [hw_pos0, smul_eq_mul]; ring)
    have hd1_right : HasDerivAt (fun s : ℝ ↦ I * w_pos s) (I * (I * z)) 0 := by
      simpa [hw_pos0] using (hw_pos_d 0).const_mul I
    have hd2_left : HasDerivAt (fun s : ℝ ↦ deriv h (w_neg s)) (deriv (deriv h) z * (-I * z)) 0 :=
      ((hh1.differentiableAt (isOpen_ball.mem_nhds (hw_neg_mem 0))).hasDerivAt.scomp 0
        (hw_neg_d 0)).congr_deriv (by rw [hw_neg0, smul_eq_mul]; ring)
    have hd2_right : HasDerivAt (fun s : ℝ ↦ -I * w_neg s) (-I * (-I * z)) 0 := by
      simpa [hw_neg0] using (hw_neg_d 0).const_mul (-I)
    refine (((hd1_left.mul hd1_right).add (hd2_left.mul hd2_right)).const_mul
      (2 : ℂ)⁻¹).congr_deriv ?_
    rw [hw_pos0, hw_neg0]
    linear_combination (z ^ 2 * deriv (deriv h) z + z * deriv h z) * Complex.I_sq
  have hu_d : ∀ δ : ℝ, HasDerivAt u (u' δ) δ := fun δ ↦
    ((hinv_diff.differentiableAt (hU_open.mem_nhds (hμ_mem δ))).hasDerivAt.scomp δ
      (hμ_d δ)).congr_deriv (by dsimp [u']; ring)
  have hu0 : u 0 = z := by dsimp [u]; rw [hμ0]; exact hh_inj.leftInvOn_invFunOn hz
  have hu'0 : u' 0 = 0 := by dsimp [u']; rw [hμ'0, mul_zero]
  have hu''0 : HasDerivAt u' (-z * Fz) 0 := by
    have hd_inv : HasDerivAt (fun s : ℝ ↦ deriv inv_h (μ s)) 0 0 :=
      ((hinv1.differentiableAt (hU_open.mem_nhds (hμ_mem 0))).hasDerivAt.scomp 0
        (hμ_d 0)).congr_deriv (by rw [hμ'0, zero_smul])
    refine (hd_inv.mul hμ''0).congr_deriv ?_
    have hinv_at_z : deriv inv_h (h z) = (deriv h z)⁻¹ :=
      (TauCeti.hasDerivAt_invFunOn hh_diff isOpen_ball hh_inj hz).deriv
    rw [hμ'0, zero_mul, zero_add, hμ0, hinv_at_z]
    dsimp [Fz]
    have hdh_ne := hh_deriv_ne z hz
    field_simp [hdh_ne]; ring
  have hψ_d : ∀ δ ∈ Icc (-1 : ℝ) 1, HasDerivAt ψ (ψ' δ) δ :=
    fun δ _ ↦ hasDerivAt_normSq_comp_real (hu_d δ)
  have hψ'0 : ψ' 0 = 0 := by dsimp [ψ']; rw [hu'0, mul_zero, zero_re, mul_zero]
  have hψ''0 : HasDerivAt ψ' (-2 * normSq z * Fz.re) 0 := by
    refine (hasDerivAt_two_mul_re_conj_mul (hu_d 0) hu''0).congr_deriv ?_
    rw [hu'0, Complex.normSq_zero, zero_add, hu0]
    have hcz : conj z * (-z * Fz) = ((-(normSq z : ℝ) : ℝ) : ℂ) * Fz := by
      have h1 : conj z * z = (normSq z : ℂ) := by rw [mul_comm, mul_conj]
      push_cast; linear_combination -Fz * h1
    rw [hcz, re_ofReal_mul]; ring
  have hmax : IsMaxOn ψ (Icc (-1 : ℝ) 1) 0 := fun δ _ ↦ by
    dsimp [ψ]; rw [hu0]; exact normSq_invFunOn_midpoint_rot_le hs hconv hz δ
  have hc_pos : 0 < -2 * normSq z * Fz.re := by
    have hnsq_pos : 0 < normSq z := normSq_pos.mpr hz0
    have hFz_neg : Fz.re < 0 := hneg
    nlinarith
  exact not_isMaxOn_of_hasDerivAt_second_pos (by constructor <;> norm_num) hmax hψ_d hψ'0
    hψ''0 hc_pos

/-- **Converse of Study's convexity criterion.** Every normalized univalent function
`h ∈ IsSchlicht` whose image `h '' Metric.ball (0 : ℂ) 1` is real-convex satisfies
`0 < (1 + z * h''(z) / h'(z)).re` throughout `Metric.ball (0 : ℂ) 1` and hence belongs to
`Complex.IsConvexAnalytic`. -/
theorem IsSchlicht.isConvexAnalytic_of_convex_image {h : ℂ → ℂ} (hs : IsSchlicht h)
    (hconv : Convex ℝ (h '' ball (0 : ℂ) 1)) : IsConvexAnalytic h := by
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hs.differentiableOn
  have hh_deriv_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 :=
    fun _ hz ↦ TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_ball hs.injOn hz
  have hh1 : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh_diff.deriv isOpen_ball
  have hh2 : DifferentiableOn ℂ (deriv (deriv h)) (ball (0 : ℂ) 1) := hh1.deriv isOpen_ball
  let F : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv h) z / deriv h z
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (differentiableOn_const (1 : ℂ)).add ((differentiableOn_id.mul hh2).div hh1 hh_deriv_ne)
  have hF_carath : IsNormalizedCaratheodory F :=
    isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr
        ⟨hF_diff, fun _ hz ↦ re_one_add_mul_deriv_div_nonneg_of_convex_image hs hconv hz⟩,
        by simp [F]⟩
  rw [isConvexAnalytic_iff]
  exact ⟨hs.isNormalizedAnalytic, hh_deriv_ne, fun z hz ↦ hF_carath.re_pos hz⟩

/-- **Study's convexity equivalence on $\mathcal{S}$.** A function `h : ℂ → ℂ` belongs to
`Complex.IsConvexAnalytic` if and only if `h ∈ Complex.IsSchlicht` and its unit-disk image
`h '' Metric.ball (0 : ℂ) 1` is real-convex. -/
theorem isConvexAnalytic_iff_isSchlicht_and_convex_image {h : ℂ → ℂ} :
    IsConvexAnalytic h ↔ IsSchlicht h ∧ Convex ℝ (h '' ball (0 : ℂ) 1) :=
  ⟨fun hh ↦ ⟨hh.isSchlicht, hh.convex_image_ball⟩,
    fun ⟨hs, hconv⟩ ↦ IsSchlicht.isConvexAnalytic_of_convex_image hs hconv⟩

/-- Pre-Schwarzian norm bound for normalized sense-preserving harmonic mappings whose canonical
analytic part belongs to `Complex.IsConvexAnalytic`: the pre-Schwarzian weight is bounded above on
`Metric.ball (0 : ℂ) 1` and `harmonicPreSchwarzianNorm f ≤ 5`. -/
theorem harmonicPreSchwarzianNorm_le_five_of_isConvexAnalytic_analyticPart {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) (hh : IsConvexAnalytic (analyticPart f)) :
    BddAbove (harmonicPreSchwarzianWeight f '' ball (0 : ℂ) 1) ∧
      harmonicPreSchwarzianNorm f ≤ 5 := by
  have hc0 : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) 0 := by constructor <;> norm_num
  have hf0 : IsSpecialCloseToConvexHarmonic 0 f :=
    isSpecialCloseToConvexHarmonic_iff.mpr
      ⟨hc0, hf, isConvexOfOrder_zero_iff_isConvexAnalytic.mpr hh⟩
  refine ⟨hf0.bddAbove_harmonicPreSchwarzianWeight, ?_⟩
  have hle := hf0.harmonicPreSchwarzianNorm_le
  linarith

/-- **Pre-Schwarzian norm bound for harmonic mappings with geometrically convex analytic part.** If
`f ∈ IsNormalizedSensePreservingHarmonic` and `analyticPart f` is univalent (`IsSchlicht`) with
convex image on `Metric.ball (0 : ℂ) 1`, then the pre-Schwarzian weight is bounded above on
`Metric.ball (0 : ℂ) 1` and `harmonicPreSchwarzianNorm f ≤ 5`. -/
theorem harmonicPreSchwarzianNorm_le_five_of_convex_analyticPart {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) (hh_sch : IsSchlicht (analyticPart f))
    (hh_conv : Convex ℝ (analyticPart f '' ball (0 : ℂ) 1)) :
    BddAbove (harmonicPreSchwarzianWeight f '' ball (0 : ℂ) 1) ∧
      harmonicPreSchwarzianNorm f ≤ 5 :=
  harmonicPreSchwarzianNorm_le_five_of_isConvexAnalytic_analyticPart hf
    (IsSchlicht.isConvexAnalytic_of_convex_image hh_sch hh_conv)

/-- **Sharpness of the pre-Schwarzian norm bound `5` for harmonic mappings with convex analytic
part.** The supremum of `harmonicPreSchwarzianNorm f` over all
`f ∈ IsNormalizedSensePreservingHarmonic` with univalent convex `analyticPart f` is bounded above
and equals `5`. -/
theorem sSup_harmonicPreSchwarzianNorm_convex_analyticPart :
    BddAbove (harmonicPreSchwarzianNorm '' {f : ℂ → ℂ |
        IsNormalizedSensePreservingHarmonic f ∧ IsSchlicht (analyticPart f) ∧
          Convex ℝ (analyticPart f '' ball (0 : ℂ) 1)}) ∧
      sSup (harmonicPreSchwarzianNorm '' {f : ℂ → ℂ |
        IsNormalizedSensePreservingHarmonic f ∧ IsSchlicht (analyticPart f) ∧
          Convex ℝ (analyticPart f '' ball (0 : ℂ) 1)}) = 5 := by
  have hc0 : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) 0 := by constructor <;> norm_num
  have hset_eq :
      {f : ℂ → ℂ | IsNormalizedSensePreservingHarmonic f ∧ IsSchlicht (analyticPart f) ∧
          Convex ℝ (analyticPart f '' ball (0 : ℂ) 1)} =
        {f : ℂ → ℂ | IsSpecialCloseToConvexHarmonic 0 f} := by
    ext f
    simp only [mem_ofPred_eq, isSpecialCloseToConvexHarmonic_iff, hc0, true_and,
      isConvexOfOrder_zero_iff_isConvexAnalytic,
      isConvexAnalytic_iff_isSchlicht_and_convex_image]
  rw [hset_eq]
  refine ⟨bddAbove_harmonicPreSchwarzianNorm_specialCloseToConvex 0, ?_⟩
  rw [sSup_harmonicPreSchwarzianNorm_specialCloseToConvex hc0]
  norm_num

end StudyConverseAndCorollary

/-! ### Non-harmonic-Bloch mapping in $\mathcal{H}_c$ -/

section NonBlochWitness

/-- Canonical harmonic mapping in $\mathcal{H}_c$ with analytic part `extremalAnalyticPart c` and
identity second dilatation $\omega(z) = z$, witnessing that $\mathcal{H}_c$ is not contained in the
harmonic Bloch class. -/
noncomputable def nonBlochHarmonicWitness (c : ℝ) : ℂ → ℂ :=
  harmonicFromDilatation (extremalAnalyticPart c) id

/-- Definitional unfolding of `Papers.arxiv_2606_19022.nonBlochHarmonicWitness`. -/
theorem nonBlochHarmonicWitness_def (c : ℝ) :
    nonBlochHarmonicWitness c = harmonicFromDilatation (extremalAnalyticPart c) id := by
  rw [nonBlochHarmonicWitness]

@[simp, grind =]
theorem nonBlochHarmonicWitness_apply (c : ℝ) (z : ℂ) :
    nonBlochHarmonicWitness c z = harmonicFromDilatation (extremalAnalyticPart c) id z := by
  rw [nonBlochHarmonicWitness]

/-- For every `c ∈ Set.Icc (-1 / 2) 0`, `nonBlochHarmonicWitness c` belongs to
`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic c`. -/
theorem isSpecialCloseToConvexHarmonic_nonBlochHarmonicWitness {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    IsSpecialCloseToConvexHarmonic c (nonBlochHarmonicWitness c) := by
  rw [nonBlochHarmonicWitness_def]
  exact isSpecialCloseToConvexHarmonic_harmonicFromDilatation hc
    (isConvexOfOrder_extremalAnalyticPart (by linarith [hc.2])) differentiableOn_id (mapsTo_id _)

/-- Exact radial harmonic Bloch weight of `nonBlochHarmonicWitness c` along `(0, 1)`: for
`c ∈ Set.Icc (-1 / 2) 0` and `r ∈ Set.Ioo 0 1`,
`harmonicBlochWeight (nonBlochHarmonicWitness c) (r : ℂ) =
  (1 + r) ^ 2 / (1 - r) ^ (2 * (1 - c) - 1)`. -/
theorem harmonicBlochWeight_nonBlochHarmonicWitness_ofReal {c r : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hr : r ∈ Ioo (0 : ℝ) 1) :
    harmonicBlochWeight (nonBlochHarmonicWitness c) (r : ℂ) =
      (1 + r) ^ 2 / (1 - r) ^ (2 * (1 - c) - 1) := by
  have hc_lt : c < 1 / 2 := by linarith [hc.2]
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hh : IsConvexOfOrder c (extremalAnalyticPart c) := isConvexOfOrder_extremalAnalyticPart hc_lt
  obtain ⟨hf_norm, heq_h, heq_g, _⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hw ↦ hh.deriv_ne_zero hw) differentiableOn_id (mapsTo_id _)
  rw [nonBlochHarmonicWitness_def, harmonicBlochWeight_eq_norm_deriv hf_norm.harmonicOnNhd hz]
  have hdh : deriv (analyticPart (harmonicFromDilatation (extremalAnalyticPart c) id)) (r : ℂ) =
      deriv (extremalAnalyticPart c) (r : ℂ) :=
    (heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hdg : deriv (coanalyticPart (harmonicFromDilatation (extremalAnalyticPart c) id)) (r : ℂ) =
      (r : ℂ) * deriv (extremalAnalyticPart c) (r : ℂ) := by
    rw [(heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    simpa using (hasDerivAt_coanalyticFromDilatation hh.isNormalizedAnalytic.differentiableOn
      differentiableOn_id hz).deriv
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hnorm_dh : ‖deriv (extremalAnalyticPart c) (r : ℂ)‖ = (1 - r) ^ (2 * c - 2) := by
    rw [deriv_extremalAnalyticPart hc_lt hz, ← ofReal_one, ← ofReal_sub,
      ← Complex.ofReal_cpow h1r_pos.le (2 * c - 2), Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos h1r_pos _).le]
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  rw [hdh, hdg, norm_mul, hnorm_r, hnorm_dh]
  have hrpow_mul : (1 - r) * (1 - r) ^ (2 * c - 2) = ((1 - r) ^ (2 * (1 - c) - 1))⁻¹ := by
    calc
      (1 - r) * (1 - r) ^ (2 * c - 2)
          = (1 - r) ^ (1 : ℝ) * (1 - r) ^ (2 * c - 2) := by rw [Real.rpow_one]
      _ = (1 - r) ^ (1 + (2 * c - 2)) := (Real.rpow_add h1r_pos 1 (2 * c - 2)).symm
      _ = (1 - r) ^ (-(2 * (1 - c) - 1)) := by congr 1; ring
      _ = ((1 - r) ^ (2 * (1 - c) - 1))⁻¹ := Real.rpow_neg h1r_pos.le _
  calc
    (1 - r ^ 2) * ((1 - r) ^ (2 * c - 2) + r * (1 - r) ^ (2 * c - 2))
        = (1 + r) ^ 2 * ((1 - r) * (1 - r) ^ (2 * c - 2)) := by ring
    _ = (1 + r) ^ 2 / (1 - r) ^ (2 * (1 - c) - 1) := by rw [hrpow_mul, div_eq_mul_inv]

/-- For every `c ∈ Set.Icc (-1 / 2) 0`, `nonBlochHarmonicWitness c` is not harmonic Bloch on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_isHarmonicBloch_nonBlochHarmonicWitness {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    ¬ IsHarmonicBloch (nonBlochHarmonicWitness c) := by
  rw [isHarmonicBloch_iff]
  rintro ⟨B, hB⟩
  rw [isHarmonicBlochBoundedBy_iff] at hB
  let M : ℝ := max B 1 + 2
  have hM_ge3 : 3 ≤ M := by
    have : (1 : ℝ) ≤ max B 1 := le_max_right B 1
    dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hinv_pos : 0 < 1 / M := div_pos one_pos hM_pos
  have hinv_lt1 : 1 / M < 1 := (div_lt_one hM_pos).mpr (by linarith)
  let r : ℝ := 1 - 1 / M
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have h1r_eq : 1 - r = 1 / M := by dsimp [r]; ring
  have hexp_ge1 : (1 : ℝ) ≤ 2 * (1 - c) - 1 := by linarith [hc.2]
  have hrpow_pos : 0 < (1 - r) ^ (2 * (1 - c) - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _
  have hrpow_le : (1 - r) ^ (2 * (1 - c) - 1) ≤ 1 / M := by
    calc
      (1 - r) ^ (2 * (1 - c) - 1)
          ≤ (1 - r) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hr.2) (by linarith [hr.1]) hexp_ge1
      _ = 1 / M := by rw [Real.rpow_one, h1r_eq]
  have hsq_ge1 : 1 ≤ (1 + r) ^ 2 := by nlinarith [hr.1]
  have hw_ge_M : M ≤ harmonicBlochWeight (nonBlochHarmonicWitness c) (r : ℂ) := by
    rw [harmonicBlochWeight_nonBlochHarmonicWitness_ofReal hc hr]
    calc
      M = 1 / (1 / M) := by field_simp [hM_pos.ne']
      _ ≤ 1 / (1 - r) ^ (2 * (1 - c) - 1) :=
            div_le_div_of_nonneg_left zero_le_one hrpow_pos hrpow_le
      _ ≤ (1 + r) ^ 2 / (1 - r) ^ (2 * (1 - c) - 1) :=
            div_le_div_of_nonneg_right hsq_ge1 hrpow_pos.le
  have hw_le_B : harmonicBlochWeight (nonBlochHarmonicWitness c) (r : ℂ) ≤ B := hB (r : ℂ) hz
  have hB_le_max : B ≤ max B 1 := le_max_left B 1
  dsimp [M] at hw_ge_M
  linarith

/-- **Existence of a non-Bloch mapping in $\mathcal{H}_c$.** For every `c ∈ Set.Icc (-1 / 2) 0`,
there exists `f ∈ IsSpecialCloseToConvexHarmonic c` that does not belong to
`Papers.arxiv_2606_19022.IsHarmonicBloch`. -/
theorem exists_isSpecialCloseToConvexHarmonic_not_isHarmonicBloch {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    ∃ f : ℂ → ℂ, IsSpecialCloseToConvexHarmonic c f ∧ ¬ IsHarmonicBloch f :=
  ⟨nonBlochHarmonicWitness c,
    isSpecialCloseToConvexHarmonic_nonBlochHarmonicWitness hc,
    not_isHarmonicBloch_nonBlochHarmonicWitness hc⟩

end NonBlochWitness

end Papers.arxiv_2606_19022
