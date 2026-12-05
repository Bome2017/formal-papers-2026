module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2604_17732.TemperedStableLaw

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.Moments.ConvolutionPower
import TauCeti.Probability.Moments.Determinacy

/-!
# Tempered Stable Support Dichotomy, Closure Laws, and Extensions

This module builds on `Papers.arxiv_2604_17732.TemperedStableLaw` to formalize the support
dichotomy, Brix rejection bound contrast, affine scaling and convolution closure, finite-sample
i.i.d. aggregation, and univariate right-skewed, classical two-sided, and discrete-spectral
multivariate tempered stable extensions from Sections 2, 5, and 6 of Michael Grabchak,
*Exact Simulation from Tempered Stable Distributions with Infinite Variation ($\alpha \ge 1$)*,
`arXiv:2604.17732v1`.

## Main declarations

- `support_leftStableMeasure_of_lt_one`, `leftStablePDFReal_eq_zero_of_nonneg`,
  `tsLeftPDFReal_le_tsNormConst_mul_leftStablePDFReal`: finite-variation ($\alpha \in (0, 1)$)
  negative half-line support and global Brix rejection envelope $g(x) \le C f(x)$.
- `support_leftStableMeasure_of_one_le`, `leftStablePDFReal_pos_of_one_le`,
  `not_exists_tsLeftPDFReal_le_mul_leftStablePDFReal`: infinite-variation ($\alpha \in [1, 2)$)
  full-line support, everywhere positivity of $f$, and nonexistence of any constant stable-density
  rejection bound $g(x) \le M f(x)$.
- `tsLeftMeasure_map_mul_of_ne_one`, `hasLaw_scale_tsLeftMeasure_of_ne_one`,
  `tsLeftMeasure_one_map_affine`, `hasLaw_scale_shift_tsLeftMeasure_one`,
  `tsLeftMeasure_conv_tsLeftMeasure`, `hasLaw_add_tsLeftMeasure`: affine scaling and
  independent-sum closure of $\mathrm{TS}_-(\alpha, \ell, \sigma)$.
- `not_hasLaw_add_tsLeftMeasure_dup_sigma`: explicit counterexample to the duplicated-subscript
  scale expression $(\sigma_1^\alpha + \sigma_1^\alpha)^{1/\alpha}$.
- `tsLeftMeasure_convolutionPower`, `hasLaw_iid_sum_tsLeftMeasure_of_ne_one`,
  `hasLaw_iid_sum_tsLeftMeasure_one`: finite-sample i.i.d. aggregation identities for simulating
  $\mathrm{TS}_-(\alpha, \ell, 1)$ from $m$ draws at tempering parameter $m^{1/\alpha} \ell$.
- `tsRightMeasure`, `hasLaw_tsRightMeasure_iff_neg_hasLaw_tsLeftMeasure`, `mgf_tsRightMeasure`,
  `ctsMeasure`, `hasLaw_ctsMeasure`, `mgf_ctsMeasure`, `multivariateDiscreteCTSMeasure`,
  `isProbabilityMeasure_multivariateDiscreteCTSMeasure`, `hasLaw_sum_smul_tsRightMeasure`:
  fully right-skewed tempered stable, classical tempered stable (CTS), and discrete-spectral
  multivariate CTS distributions on `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

- `SimInfVar.tex`:
  - Section 2, lines 93--94 (support and Brix rejection discussion):
    `support_leftStableMeasure_of_lt_one`, `leftStablePDFReal_eq_zero_of_nonneg`,
    `tsLeftPDFReal_le_tsNormConst_mul_leftStablePDFReal`, `support_leftStableMeasure_of_one_le`,
    `leftStablePDFReal_pos_of_one_le`, `not_exists_tsLeftPDFReal_le_mul_leftStablePDFReal`.
  - Section 2, Proposition 1: `tsLeftMeasure_map_mul_of_ne_one`,
    `hasLaw_scale_tsLeftMeasure_of_ne_one`, `tsLeftMeasure_one_map_affine`,
    `hasLaw_scale_shift_tsLeftMeasure_one`, `tsLeftMeasure_conv_tsLeftMeasure`,
    `hasLaw_add_tsLeftMeasure`.
  - Section 2, Remark 1: `tsRightMeasure`,
    `hasLaw_tsRightMeasure_iff_neg_hasLaw_tsLeftMeasure`.
  - Section 5 (`\label{sec: ref}`, Eq. (5) `\label{eq: ag}`): `tsLeftMeasure_convolutionPower`,
    `hasLaw_iid_sum_tsLeftMeasure_of_ne_one`, `hasLaw_iid_sum_tsLeftMeasure_one`.
  - Section 6: `tsRightMeasure`, `mgf_tsRightMeasure`, `ctsMeasure`,
    `hasLaw_ctsMeasure`, `mgf_ctsMeasure`, `multivariateDiscreteCTSMeasure`,
    `isProbabilityMeasure_multivariateDiscreteCTSMeasure`, `hasLaw_sum_smul_tsRightMeasure`.

## Formalization Notes

- Statement discrepancy in part 2 of Proposition 1 (`\label{prop: get sigma}`, `SimInfVar.tex`
  line 97, `arXiv:2604.17732v1`): the scale parameter of the independent sum $X_1 + X_2$ for
  independent $X_1 \sim \mathrm{TS}_-(\alpha, \ell, \sigma_1)$ and
  $X_2 \sim \mathrm{TS}_-(\alpha, \ell, \sigma_2)$ is printed with a duplicated subscript as
  $(\sigma_1^\alpha + \sigma_1^\alpha)^{1/\alpha}$ rather than
  $(\sigma_1^\alpha + \sigma_2^\alpha)^{1/\alpha}$. We prove the sharp statement with
  $(\sigma_1^\alpha + \sigma_2^\alpha)^{1/\alpha}$ in `hasLaw_add_tsLeftMeasure` and
  `tsLeftMeasure_conv_tsLeftMeasure`, and record a concrete counterexample to the literal
  duplicated-subscript formula at $\alpha = 1$, $\ell = 1$, $\sigma_1 = 1$, $\sigma_2 = 2$ in
  `not_hasLaw_add_tsLeftMeasure_dup_sigma`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal NNReal Topology

private lemma neg_one_div_lt_zero {ℓ : ℝ} (hℓ : 0 < ℓ) : -1 / ℓ < 0 := by
  rw [neg_div]
  exact neg_lt_zero.mpr (one_div_pos.mpr hℓ)

private lemma nonneg_add_one_div_of_le {ℓ z : ℝ} (hz : -1 / ℓ ≤ z) : 0 ≤ 1 / ℓ + z := by
  rw [neg_div] at hz
  linarith

/-! ### Support dichotomy and Brix rejection bound contrast -/

section SupportDichotomy

/-- In the finite-variation regime $\alpha \in (0, 1)$ with $\sigma > 0$, the topological
support of `leftStableMeasure α σ` is the negative half-line $(-\infty, 0]$. -/
theorem support_leftStableMeasure_of_lt_one {α σ : ℝ} (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) :
    (leftStableMeasure α σ).support = Iic 0 := by
  rw [leftStableMeasure_of_valid ⟨hα.1, hα.2.trans one_lt_two⟩ hσ,
    TauCeti.Probability.support_stableMeasure_neg_one_of_lt_one hα (Real.toNNReal_pos.mpr hσ),
    stableS1Location_leftStableS0Location hσ]

/-- In the finite-variation regime $\alpha \in (0, 1)$ with $\sigma > 0$, the continuous
density `leftStablePDFReal α σ` vanishes on $[0, \infty)$. -/
theorem leftStablePDFReal_eq_zero_of_nonneg {α σ x : ℝ} (hα : α ∈ Ioo 0 1) (hσ : 0 < σ)
    (hx : 0 ≤ x) : leftStablePDFReal α σ x = 0 := by
  refine le_antisymm ?_ (leftStablePDFReal_nonneg α σ x)
  by_contra hpos
  push Not at hpos
  rw [leftStablePDFReal_of_valid ⟨hα.1, hα.2.trans one_lt_two⟩ hσ,
    TauCeti.Probability.stablePDFReal_neg_one_pos_iff_of_lt_one hα
      (Real.toNNReal_pos.mpr hσ),
    stableS1Location_leftStableS0Location hσ] at hpos
  linarith

/-- **Brix finite-variation envelope bound.** For $\alpha \in (0, 1)$, $\ell > 0$, and
$\sigma > 0$, the tempered stable density is globally dominated by $C$ times the underlying
stable density: $g(x) \le C f(x)$ for all $x \in \mathbb{R}$. -/
theorem tsLeftPDFReal_le_tsNormConst_mul_leftStablePDFReal {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 1)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (x : ℝ) :
    tsLeftPDFReal α ℓ σ x ≤ tsNormConst α ℓ σ * leftStablePDFReal α σ x := by
  rw [tsLeftPDFReal_of_pos hℓ]
  rcases le_or_gt 0 x with hx | hx
  · simp [leftStablePDFReal_eq_zero_of_nonneg hα hσ hx]
  · have hexp : Real.exp (x / ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx.le hℓ.le)
    calc tsNormConst α ℓ σ * Real.exp (x / ℓ) * leftStablePDFReal α σ x
        ≤ tsNormConst α ℓ σ * 1 * leftStablePDFReal α σ x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (tsNormConst_pos α ℓ σ).le)
            (leftStablePDFReal_nonneg α σ x)
      _ = tsNormConst α ℓ σ * leftStablePDFReal α σ x := by ring

/-- In the infinite-variation regime $\alpha \in [1, 2)$ with $\sigma > 0$, the topological
support of `leftStableMeasure α σ` is the entire real line $\mathbb{R}$. -/
theorem support_leftStableMeasure_of_one_le {α σ : ℝ} (hα : α ∈ Ico 1 2) (hσ : 0 < σ) :
    (leftStableMeasure α σ).support = univ := by
  rw [leftStableMeasure_of_valid ⟨by linarith [hα.1], hα.2⟩ hσ]
  exact TauCeti.Probability.support_stableMeasure_of_one_le ⟨hα.1, hα.2.le⟩ (by simp)
    (Real.toNNReal_pos.mpr hσ) _

/-- In the infinite-variation regime $\alpha \in [1, 2)$ with $\sigma > 0$, the continuous
density `leftStablePDFReal α σ` is strictly positive everywhere on $\mathbb{R}$. -/
theorem leftStablePDFReal_pos_of_one_le {α σ : ℝ} (hα : α ∈ Ico 1 2) (hσ : 0 < σ) (x : ℝ) :
    0 < leftStablePDFReal α σ x := by
  rw [leftStablePDFReal_of_valid ⟨by linarith [hα.1], hα.2⟩ hσ]
  exact TauCeti.Probability.stablePDFReal_pos_of_one_le ⟨hα.1, hα.2.le⟩ (by simp)
    (Real.toNNReal_pos.mpr hσ) _ x

/-- **Impossibility of a pure-stable rejection envelope for $\alpha \in [1, 2)$.** When
$\alpha \in [1, 2)$, $\ell > 0$, and $\sigma > 0$, no constant $M \in \mathbb{R}$ satisfies
$g(x) \le M f(x)$ for all $x \in \mathbb{R}$. -/
theorem not_exists_tsLeftPDFReal_le_mul_leftStablePDFReal {α ℓ σ : ℝ} (hα : α ∈ Ico 1 2)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    ¬ ∃ M : ℝ, ∀ x : ℝ, tsLeftPDFReal α ℓ σ x ≤ M * leftStablePDFReal α σ x := by
  rintro ⟨M, hM⟩
  set C := tsNormConst α ℓ σ
  have hC : 0 < C := tsNormConst_pos α ℓ σ
  have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  let x₀ : ℝ := ℓ * (Real.log (max M 1 / C) + 1)
  have hfpos : 0 < leftStablePDFReal α σ x₀ := leftStablePDFReal_pos_of_one_le hα hσ x₀
  have hbound := hM x₀
  rw [tsLeftPDFReal_of_pos hℓ] at hbound
  have hcancel : C * Real.exp (x₀ / ℓ) ≤ M := le_of_mul_le_mul_right hbound hfpos
  have hxdiv : x₀ / ℓ = Real.log (max M 1 / C) + 1 := mul_div_cancel_left₀ _ hℓ.ne'
  have hexp : C * Real.exp (x₀ / ℓ) = max M 1 * Real.exp 1 := by
    rw [hxdiv, Real.exp_add, Real.exp_log (div_pos hM1 hC)]
    field_simp [hC.ne']
  have hgt : max M 1 < max M 1 * Real.exp 1 :=
    lt_mul_of_one_lt_right hM1 (Real.one_lt_exp_iff.mpr one_pos)
  linarith [le_max_left M 1]

end SupportDichotomy

/-! ### Scaling, convolution closure, and Proposition 1 counterexample -/

section ScalingAndConvolution

/-- Measure-level scaling of $\mathrm{TS}_-(\alpha, \ell / \sigma, 1)$ by $\sigma > 0$ for
$\alpha \in (0, 2)$, $\alpha \ne 1$, and $\ell > 0$. -/
theorem tsLeftMeasure_map_mul_of_ne_one {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    (tsLeftMeasure α (ℓ / σ) 1).map (fun x ↦ σ * x) = tsLeftMeasure α ℓ σ := by
  have := isProbabilityMeasure_tsLeftMeasure hα (div_pos hℓ hσ) one_pos
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσ
  symm
  refine TauCeti.Measure.ext_of_mgf
    (zero_mem_interior_integrableExpSet_tsLeftMeasure hα hℓ hσ) ?_
  filter_upwards [Ioo_mem_nhds (neg_one_div_lt_zero hℓ) (one_div_pos.mpr hℓ)] with z hz
  have hz_le : -1 / ℓ ≤ z := hz.1.le
  have hσz : -1 / (ℓ / σ) ≤ σ * z := by
    have hmul := mul_le_mul_of_nonneg_left hz_le hσ.le
    have heq : -1 / (ℓ / σ) = σ * (-1 / ℓ) := by field_simp [hℓ.ne', hσ.ne']
    linarith
  have hmap : (fun x : ℝ ↦ σ * x) = fun x ↦ 0 + σ * x := by ext x; ring
  rw [hmap, TauCeti.Probability.mgf_id_map_affine, zero_mul, Real.exp_zero, one_mul,
    mgf_tsLeftMeasure_of_ne_one hα hα1 hℓ hσ hz_le,
    mgf_tsLeftMeasure_of_ne_one hα hα1 (div_pos hℓ hσ) one_pos hσz]
  congr 1
  have h1 : (ℓ / σ) ^ (-α) = σ ^ α * ℓ ^ (-α) := by
    rw [Real.rpow_neg (div_pos hℓ hσ).le, Real.div_rpow hℓ.le hσ.le, inv_div, div_eq_mul_inv,
      ← Real.rpow_neg hℓ.le]
  have h2 : (σ * z + 1 / (ℓ / σ)) ^ α = σ ^ α * (z + 1 / ℓ) ^ α := by
    have hlin : σ * z + 1 / (ℓ / σ) = σ * (z + 1 / ℓ) := by field_simp [hℓ.ne', hσ.ne']
    have hz_nonneg : 0 ≤ z + 1 / ℓ := by linarith [nonneg_add_one_div_of_le hz_le]
    rw [hlin, Real.mul_rpow hσ.le hz_nonneg]
  rw [Real.one_rpow, h1, h2]; ring

/-- If $X \sim \mathrm{TS}_-(\alpha, \ell / \sigma, 1)$ with $\alpha \in (0, 2)$, $\alpha \ne 1$,
$\ell > 0$, and $\sigma > 0$, then $\sigma X \sim \mathrm{TS}_-(\alpha, \ell, \sigma)$. -/
theorem hasLaw_scale_tsLeftMeasure_of_ne_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hX : HasLaw X (tsLeftMeasure α (ℓ / σ) 1) P) :
    HasLaw (fun ω ↦ σ * X ω) (tsLeftMeasure α ℓ σ) P :=
  (HasLaw.mk (by fun_prop) (tsLeftMeasure_map_mul_of_ne_one hα hα1 hℓ hσ)).fun_comp hX

/-- Measure-level affine transport of $\mathrm{TS}_-(1, \ell / \sigma, 1)$ by
$x \mapsto \sigma x - (2 / \pi) \sigma \log \sigma$ for $\ell > 0$ and $\sigma > 0$. -/
theorem tsLeftMeasure_one_map_affine {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    (tsLeftMeasure 1 (ℓ / σ) 1).map (fun x ↦ σ * x - (2 / Real.pi) * σ * Real.log σ) =
      tsLeftMeasure 1 ℓ σ := by
  have h1 : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
  have := isProbabilityMeasure_tsLeftMeasure h1 (div_pos hℓ hσ) one_pos
  have := isProbabilityMeasure_tsLeftMeasure h1 hℓ hσ
  symm
  refine TauCeti.Measure.ext_of_mgf
    (zero_mem_interior_integrableExpSet_tsLeftMeasure h1 hℓ hσ) ?_
  filter_upwards [Ioo_mem_nhds (neg_one_div_lt_zero hℓ) (one_div_pos.mpr hℓ)] with z hz
  have hz_pos : 0 < z + 1 / ℓ := by
    have hlt := hz.1
    rw [neg_div] at hlt
    linarith
  have hσz : -1 / (ℓ / σ) ≤ σ * z := by
    have hmul := mul_le_mul_of_nonneg_left hz.1.le hσ.le
    have heq : -1 / (ℓ / σ) = σ * (-1 / ℓ) := by field_simp [hℓ.ne', hσ.ne']
    linarith
  have hmap : (fun x : ℝ ↦ σ * x - (2 / Real.pi) * σ * Real.log σ) =
      fun x ↦ (-(2 / Real.pi) * σ * Real.log σ) + σ * x := by ext x; ring
  rw [hmap, TauCeti.Probability.mgf_id_map_affine,
    mgf_tsLeftMeasure_one hℓ hσ hz.1.le,
    mgf_tsLeftMeasure_one (div_pos hℓ hσ) one_pos hσz, ← Real.exp_add]
  congr 1
  have hlin : σ * z + 1 / (ℓ / σ) = σ * (z + 1 / ℓ) := by field_simp [hℓ.ne', hσ.ne']
  rw [hlin, inv_div, Real.log_div hℓ.ne' hσ.ne', Real.log_mul hσ.ne' hz_pos.ne']
  field_simp [hℓ.ne', Real.pi_ne_zero]; ring

/-- If $X \sim \mathrm{TS}_-(1, \ell / \sigma, 1)$ with $\ell > 0$ and $\sigma > 0$, then
$\sigma X - (2 / \pi) \sigma \log \sigma \sim \mathrm{TS}_-(1, \ell, \sigma)$. -/
theorem hasLaw_scale_shift_tsLeftMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hX : HasLaw X (tsLeftMeasure 1 (ℓ / σ) 1) P) :
    HasLaw (fun ω ↦ σ * X ω - (2 / Real.pi) * σ * Real.log σ) (tsLeftMeasure 1 ℓ σ) P :=
  (HasLaw.mk (by fun_prop) (tsLeftMeasure_one_map_affine hℓ hσ)).fun_comp hX

/-- Convolution closure of $\mathrm{TS}_-(\alpha, \ell, \sigma)$ at common shape
$\alpha \in (0, 2)$ and tempering parameter $\ell > 0$: scales combine by
$(\sigma_1^\alpha + \sigma_2^\alpha)^{1 / \alpha}$. -/
theorem tsLeftMeasure_conv_tsLeftMeasure {α ℓ σ₁ σ₂ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    tsLeftMeasure α ℓ σ₁ ∗ tsLeftMeasure α ℓ σ₂ =
      tsLeftMeasure α ℓ ((σ₁ ^ α + σ₂ ^ α) ^ (1 / α)) := by
  set σ := (σ₁ ^ α + σ₂ ^ α) ^ (1 / α)
  have hsum : 0 < σ₁ ^ α + σ₂ ^ α :=
    add_pos (Real.rpow_pos_of_pos hσ₁ α) (Real.rpow_pos_of_pos hσ₂ α)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hsum (1 / α)
  have hpow : σ ^ α = σ₁ ^ α + σ₂ ^ α := by
    dsimp [σ]; rw [← Real.rpow_mul hsum.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσ₁
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσ₂
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσ
  symm
  refine TauCeti.Measure.ext_of_mgf
    (zero_mem_interior_integrableExpSet_tsLeftMeasure hα hℓ hσ) ?_
  filter_upwards [Ioo_mem_nhds (neg_one_div_lt_zero hℓ) (one_div_pos.mpr hℓ)] with z hz
  rw [TauCeti.mgf_id_conv, Pi.mul_apply, mgf_tsLeftMeasure hα hℓ hσ hz.1.le,
    mgf_tsLeftMeasure hα hℓ hσ₁ hz.1.le, mgf_tsLeftMeasure hα hℓ hσ₂ hz.1.le]
  split_ifs with hα1
  · subst hα1
    have hσ1 : σ = σ₁ + σ₂ := by simpa using hpow
    rw [← Real.exp_add, hσ1]; congr 1; ring
  · rw [← Real.exp_add, hpow]; congr 1; ring

/-- **Independent-sum closure of $\mathrm{TS}_-$.** If
$X_1 \sim \mathrm{TS}_-(\alpha, \ell, \sigma_1)$ and
$X_2 \sim \mathrm{TS}_-(\alpha, \ell, \sigma_2)$ are independent with $\alpha \in (0, 2)$,
$\ell > 0$, $\sigma_1 > 0$, and $\sigma_2 > 0$, then
$X_1 + X_2 \sim \mathrm{TS}_-(\alpha, \ell, (\sigma_1^\alpha + \sigma_2^\alpha)^{1 / \alpha})$. -/
theorem hasLaw_add_tsLeftMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {α ℓ σ₁ σ₂ : ℝ} (hXY : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (tsLeftMeasure α ℓ σ₁) P) (hX₂ : HasLaw X₂ (tsLeftMeasure α ℓ σ₂) P)
    (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    HasLaw (X₁ + X₂) (tsLeftMeasure α ℓ ((σ₁ ^ α + σ₂ ^ α) ^ (1 / α))) P := by
  rw [← tsLeftMeasure_conv_tsLeftMeasure hα hℓ hσ₁ hσ₂]
  exact hXY.hasLaw_add hX₁ hX₂

/-- **Counterexample to the duplicated-subscript scale formula.** On the product probability
space $P = \mathrm{TS}_-(1, 1, 1) \otimes \mathrm{TS}_-(1, 1, 2)$ with coordinate projections
$X_1 = \mathrm{fst}$ and $X_2 = \mathrm{snd}$, $X_1$ and $X_2$ are independent with laws
$\mathrm{TS}_-(1, 1, 1)$ and $\mathrm{TS}_-(1, 1, 2)$, yet $X_1 + X_2$ does not have law
$\mathrm{TS}_-(1, 1, (1^1 + 1^1)^{1/1})$. -/
theorem not_hasLaw_add_tsLeftMeasure_dup_sigma :
    let P := (tsLeftMeasure 1 1 1).prod (tsLeftMeasure 1 1 2)
    let X₁ : ℝ × ℝ → ℝ := Prod.fst
    let X₂ : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      IndepFun X₁ X₂ P ∧
      HasLaw X₁ (tsLeftMeasure 1 1 1) P ∧
      HasLaw X₂ (tsLeftMeasure 1 1 2) P ∧
      ¬ HasLaw (X₁ + X₂)
        (tsLeftMeasure 1 1 (((1 : ℝ) ^ (1 : ℝ) + (1 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)))) P := by
  have h1 : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
  have hprob₁ : IsProbabilityMeasure (tsLeftMeasure 1 1 1) :=
    isProbabilityMeasure_tsLeftMeasure h1 one_pos one_pos
  have hprob₂ : IsProbabilityMeasure (tsLeftMeasure 1 1 2) :=
    isProbabilityMeasure_tsLeftMeasure h1 one_pos two_pos
  let P := (tsLeftMeasure 1 1 1).prod (tsLeftMeasure 1 1 2)
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hX₁ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (tsLeftMeasure 1 1 1) P :=
    measurePreserving_fst.hasLaw
  have hX₂ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (tsLeftMeasure 1 1 2) P :=
    measurePreserving_snd.hasLaw
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hX₁ hX₂).mpr HasLaw.id
  refine ⟨hprobP, hindep, hX₁, hX₂, fun hbad ↦ ?_⟩
  have hgood := hasLaw_add_tsLeftMeasure hindep hX₁ hX₂ h1 one_pos one_pos two_pos
  have hscale_good : (((1 : ℝ) ^ (1 : ℝ) + (2 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 3 := by
    norm_num
  have hscale_bad : (((1 : ℝ) ^ (1 : ℝ) + (1 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 2 := by
    norm_num
  rw [hscale_good] at hgood
  rw [hscale_bad] at hbad
  have hmeas_eq : tsLeftMeasure 1 1 3 = tsLeftMeasure 1 1 2 :=
    hgood.map_eq.symm.trans hbad.map_eq
  have hmgf_eq : mgf id (tsLeftMeasure 1 1 3) 1 = mgf id (tsLeftMeasure 1 1 2) 1 :=
    congrArg (fun μ ↦ mgf id μ 1) hmeas_eq
  rw [mgf_tsLeftMeasure_one one_pos (by norm_num : (0 : ℝ) < 3) (by norm_num),
    mgf_tsLeftMeasure_one one_pos two_pos (by norm_num)] at hmgf_eq
  have hexp_eq := Real.exp_injective hmgf_eq
  norm_num at hexp_eq

end ScalingAndConvolution

/-! ### Finite-sample i.i.d. aggregation -/

section Aggregation

/-- The $m$-fold convolution power of $\mathrm{TS}_-(\alpha, \ell, \sigma)$ for $m \ge 1$ has
scale $m^{1 / \alpha} \sigma$. -/
theorem tsLeftMeasure_convolutionPower {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) {m : ℕ} (hm : 1 ≤ m) :
    (tsLeftMeasure α ℓ σ).convolutionPower m =
      tsLeftMeasure α ℓ ((m : ℝ) ^ (1 / α) * σ) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set σm := (m : ℝ) ^ (1 / α) * σ
  have hσm : 0 < σm := mul_pos (Real.rpow_pos_of_pos hm_pos (1 / α)) hσ
  have hpow : σm ^ α = (m : ℝ) * σ ^ α := by
    dsimp [σm]
    rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hσ.le, ← Real.rpow_mul hm_pos.le,
      one_div_mul_cancel hα.1.ne', Real.rpow_one]
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσ
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσm
  symm
  refine TauCeti.Measure.ext_of_mgf
    (zero_mem_interior_integrableExpSet_tsLeftMeasure hα hℓ hσm) ?_
  filter_upwards [Ioo_mem_nhds (neg_one_div_lt_zero hℓ) (one_div_pos.mpr hℓ)] with z hz
  have hconv_mgf : mgf id ((tsLeftMeasure α ℓ σ).convolutionPower m) z =
      (mgf id (tsLeftMeasure α ℓ σ) z) ^ m :=
    Measure.mgf_addMonoidHom_convolutionPower (tsLeftMeasure α ℓ σ) (AddMonoidHom.id ℝ)
      measurable_id m z
  rw [hconv_mgf, mgf_tsLeftMeasure hα hℓ hσm hz.1.le, mgf_tsLeftMeasure hα hℓ hσ hz.1.le]
  split_ifs with hα1
  · subst hα1
    have hσm1 : σm = (m : ℝ) * σ := by simpa using hpow
    rw [← Real.exp_nat_mul, hσm1]; congr 1; ring
  · rw [← Real.exp_nat_mul, hpow]; congr 1; ring

/-- **i.i.d. aggregation for $\alpha \ne 1$.** If $X_1, \dots, X_m$ ($m \ge 1$) are independent
with common law $\mathrm{TS}_-(\alpha, m^{1 / \alpha} \ell, 1)$ for $\alpha \in (0, 2)$,
$\alpha \ne 1$, and $\ell > 0$, then
$m^{-1 / \alpha} \sum_{i=1}^m X_i \sim \mathrm{TS}_-(\alpha, \ell, 1)$. -/
theorem hasLaw_iid_sum_tsLeftMeasure_of_ne_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {X : Fin m → Ω → ℝ} {α ℓ : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1) (hℓ : 0 < ℓ)
    (hm : 1 ≤ m) (hindep : iIndepFun X P)
    (hX : ∀ i : Fin m, HasLaw (X i) (tsLeftMeasure α ((m : ℝ) ^ (1 / α) * ℓ) 1) P) :
    HasLaw (fun ω ↦ (m : ℝ) ^ (-(1 / α)) * ∑ i, X i ω) (tsLeftMeasure α ℓ 1) P := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set c := (m : ℝ) ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos hm_pos (1 / α)
  have hsum : HasLaw (fun ω ↦ ∑ i, X i ω) (tsLeftMeasure α (c * ℓ) c) P := by
    have h := hindep.hasLaw_sum_convolutionPower hX
    simp only [Fintype.card_fin,
      tsLeftMeasure_convolutionPower hα (mul_pos hc hℓ) one_pos hm, mul_one] at h
    exact h.congr (ae_of_all _ fun ω ↦ (Finset.sum_apply ω Finset.univ X).symm)
  have hfwd := tsLeftMeasure_map_mul_of_ne_one hα hα1 (mul_pos hc hℓ) hc
  rw [mul_div_cancel_left₀ ℓ hc.ne'] at hfwd
  have hinv : (tsLeftMeasure α (c * ℓ) c).map (fun y ↦ (m : ℝ) ^ (-(1 / α)) * y) =
      tsLeftMeasure α ℓ 1 := by
    rw [← hfwd, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun y ↦ (m : ℝ) ^ (-(1 / α)) * y) ∘ fun x ↦ c * x) = id := by
      ext x
      simp only [Function.comp_apply, id_eq]
      rw [Real.rpow_neg hm_pos.le, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [hcomp, Measure.map_id]
  exact (HasLaw.mk (by fun_prop) hinv).fun_comp hsum

/-- **i.i.d. aggregation at shape $\alpha = 1$.** If $X_1, \dots, X_m$ ($m \ge 1$) are
independent with common law $\mathrm{TS}_-(1, m \ell, 1)$ for $\ell > 0$, then
$m^{-1} \sum_{i=1}^m X_i + (2 / \pi) \log m \sim \mathrm{TS}_-(1, \ell, 1)$. -/
theorem hasLaw_iid_sum_tsLeftMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {X : Fin m → Ω → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hm : 1 ≤ m) (hindep : iIndepFun X P)
    (hX : ∀ i : Fin m, HasLaw (X i) (tsLeftMeasure 1 ((m : ℝ) * ℓ) 1) P) :
    HasLaw (fun ω ↦ (m : ℝ)⁻¹ * ∑ i, X i ω + (2 / Real.pi) * Real.log m)
      (tsLeftMeasure 1 ℓ 1) P := by
  have h1 : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum : HasLaw (fun ω ↦ ∑ i, X i ω) (tsLeftMeasure 1 ((m : ℝ) * ℓ) m) P := by
    have h := hindep.hasLaw_sum_convolutionPower hX
    simp only [Fintype.card_fin,
      tsLeftMeasure_convolutionPower h1 (mul_pos hm_pos hℓ) one_pos hm,
      div_one, Real.rpow_one, mul_one] at h
    exact h.congr (ae_of_all _ fun ω ↦ (Finset.sum_apply ω Finset.univ X).symm)
  have hfwd := tsLeftMeasure_one_map_affine (mul_pos hm_pos hℓ) hm_pos
  rw [mul_div_cancel_left₀ ℓ hm_pos.ne'] at hfwd
  have hinv : (tsLeftMeasure 1 ((m : ℝ) * ℓ) m).map
        (fun y ↦ (m : ℝ)⁻¹ * y + (2 / Real.pi) * Real.log m) =
      tsLeftMeasure 1 ℓ 1 := by
    rw [← hfwd, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun y ↦ (m : ℝ)⁻¹ * y + (2 / Real.pi) * Real.log m) ∘
        fun x ↦ (m : ℝ) * x - (2 / Real.pi) * (m : ℝ) * Real.log m) = id := by
      ext x
      simp only [Function.comp_apply, id_eq]
      field_simp [hm_pos.ne', Real.pi_ne_zero]; ring
    rw [hcomp, Measure.map_id]
  exact (HasLaw.mk (by fun_prop) hinv).fun_comp hsum

end Aggregation

/-! ### Right-skewed, classical two-sided, and multivariate discrete-spectral CTS extensions -/

section Extensions

/-- Probability measure of the fully right-skewed tempered stable distribution
$\mathrm{TS}_+(\alpha, \ell, \sigma)$, defined as the pushforward of
$\mathrm{TS}_-(\alpha, \ell, \sigma)$ under negation $x \mapsto -x$. -/
def tsRightMeasure (α ℓ σ : ℝ) : Measure ℝ :=
  (tsLeftMeasure α ℓ σ).map Neg.neg

theorem tsRightMeasure_def (α ℓ σ : ℝ) :
    tsRightMeasure α ℓ σ = (tsLeftMeasure α ℓ σ).map Neg.neg := rfl

@[simp] theorem tsRightMeasure_map_neg (α ℓ σ : ℝ) :
    (tsRightMeasure α ℓ σ).map Neg.neg = tsLeftMeasure α ℓ σ := by
  rw [tsRightMeasure_def, Measure.map_map measurable_neg measurable_neg]
  have hcomp : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := funext neg_neg
  rw [hcomp, Measure.map_id]

/-- A real random variable $X$ has law $\mathrm{TS}_+(\alpha, \ell, \sigma)$ if and only if
$-X$ has law $\mathrm{TS}_-(\alpha, \ell, \sigma)$. -/
theorem hasLaw_tsRightMeasure_iff_neg_hasLaw_tsLeftMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {α ℓ σ : ℝ} :
    HasLaw X (tsRightMeasure α ℓ σ) P ↔ HasLaw (fun ω ↦ -X ω) (tsLeftMeasure α ℓ σ) P := by
  constructor
  · intro hX
    exact (HasLaw.mk measurable_neg.aemeasurable (tsRightMeasure_map_neg α ℓ σ)).fun_comp hX
  · intro hneg
    have h := (HasLaw.mk measurable_neg.aemeasurable (tsRightMeasure_def α ℓ σ).symm).fun_comp
      hneg
    simpa only [neg_neg] using h

/-- For $\alpha \in (0, 2)$, $\ell > 0$, and $\sigma > 0$, `tsRightMeasure α ℓ σ` is a
probability measure. -/
theorem isProbabilityMeasure_tsRightMeasure {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) : IsProbabilityMeasure (tsRightMeasure α ℓ σ) := by
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσ
  rw [tsRightMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

/-- `tsRightMeasure α ℓ σ` is a finite measure for all real parameters. -/
instance instIsFiniteMeasureTsRightMeasure (α ℓ σ : ℝ) :
    IsFiniteMeasure (tsRightMeasure α ℓ σ) := by
  rw [tsRightMeasure_def]
  infer_instance

/-- For $\alpha \in (0, 2)$, $\ell > 0$, and $\sigma > 0$, the exponential-integrability domain
of `tsRightMeasure α ℓ σ` is $(-\infty, 1 / \ell]$. -/
@[simp] theorem integrableExpSet_tsRightMeasure {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) :
    integrableExpSet id (tsRightMeasure α ℓ σ) = Iic (1 / ℓ) := by
  rw [tsRightMeasure_def, ← Measure.neg_def, TauCeti.Probability.integrableExpSet_id_neg,
    integrableExpSet_tsLeftMeasure hα hℓ hσ]
  ext z
  simp only [mem_preimage, mem_Ici, mem_Iic, neg_div]
  constructor <;> intro hz <;> linarith

/-- Moment-generating function of $\mathrm{TS}_+(\alpha, \ell, \sigma)$ for
$\alpha \in (0, 2)$, $\ell > 0$, $\sigma > 0$, and $z \le 1 / \ell$. -/
theorem mgf_tsRightMeasure {α ℓ σ z : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hz : z ≤ 1 / ℓ) :
    mgf id (tsRightMeasure α ℓ σ) z =
      if α = 1 then
        Real.exp (σ * (2 / Real.pi) *
          (ℓ⁻¹ * Real.log ℓ + (1 / ℓ - z) * Real.log (1 / ℓ - z)))
      else
        Real.exp ((σ ^ α / Real.cos (Real.pi * α / 2)) * (ℓ ^ (-α) - (1 / ℓ - z) ^ α)) := by
  have hneg : -1 / ℓ ≤ -z := by rw [neg_div]; linarith
  rw [tsRightMeasure_def, ← Measure.neg_def, TauCeti.Probability.mgf_id_neg,
    mgf_tsLeftMeasure hα hℓ hσ hneg, show -z + 1 / ℓ = 1 / ℓ - z by ring]

/-- Classical tempered stable distribution
$\mathrm{CTS}(\alpha, \ell_+, \sigma_+, \ell_-, \sigma_-, b)$, defined as the law of
$X_+ - X_- + b$ for independent $X_+ \sim \mathrm{TS}_+(\alpha, \ell_+, \sigma_+)$ and
$X_- \sim \mathrm{TS}_+(\alpha, \ell_-, \sigma_-)$. -/
def ctsMeasure (α ℓPos σPos ℓNeg σNeg b : ℝ) : Measure ℝ :=
  ((tsRightMeasure α ℓPos σPos) ∗ ((tsRightMeasure α ℓNeg σNeg).map Neg.neg)).map
    (fun x ↦ x + b)

theorem ctsMeasure_def (α ℓPos σPos ℓNeg σNeg b : ℝ) :
    ctsMeasure α ℓPos σPos ℓNeg σNeg b =
      ((tsRightMeasure α ℓPos σPos) ∗ ((tsRightMeasure α ℓNeg σNeg).map Neg.neg)).map
        (fun x ↦ x + b) := rfl

/-- If $X_+ \sim \mathrm{TS}_+(\alpha, \ell_+, \sigma_+)$ and
$X_- \sim \mathrm{TS}_+(\alpha, \ell_-, \sigma_-)$ are independent, then
$X_+ - X_- + b \sim \mathrm{CTS}(\alpha, \ell_+, \sigma_+, \ell_-, \sigma_-, b)$. -/
theorem hasLaw_ctsMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {XPos XNeg : Ω → ℝ} {α ℓPos σPos ℓNeg σNeg : ℝ} (hXY : IndepFun XPos XNeg P)
    (hPos : HasLaw XPos (tsRightMeasure α ℓPos σPos) P)
    (hNeg : HasLaw XNeg (tsRightMeasure α ℓNeg σNeg) P) (b : ℝ) :
    HasLaw (fun ω ↦ XPos ω - XNeg ω + b) (ctsMeasure α ℓPos σPos ℓNeg σNeg b) P := by
  have hNeg' : HasLaw (fun ω ↦ -XNeg ω) ((tsRightMeasure α ℓNeg σNeg).map Neg.neg) P :=
    (HasLaw.mk measurable_neg.aemeasurable rfl).fun_comp hNeg
  have hindep' : IndepFun XPos (fun ω ↦ -XNeg ω) P :=
    hXY.comp measurable_id measurable_neg
  have hdiff : HasLaw (fun ω ↦ XPos ω - XNeg ω)
      ((tsRightMeasure α ℓPos σPos) ∗ ((tsRightMeasure α ℓNeg σNeg).map Neg.neg)) P := by
    simpa only [sub_eq_add_neg] using hindep'.hasLaw_fun_add hPos hNeg'
  exact (HasLaw.mk (by fun_prop) (ctsMeasure_def α ℓPos σPos ℓNeg σNeg b).symm).fun_comp hdiff

/-- For $\alpha \in (0, 2)$ and positive tempering and scale parameters,
`ctsMeasure α ℓPos σPos ℓNeg σNeg b` is a probability measure. -/
theorem isProbabilityMeasure_ctsMeasure {α ℓPos σPos ℓNeg σNeg : ℝ} (hα : α ∈ Ioo 0 2)
    (hℓPos : 0 < ℓPos) (hσPos : 0 < σPos) (hℓNeg : 0 < ℓNeg) (hσNeg : 0 < σNeg) (b : ℝ) :
    IsProbabilityMeasure (ctsMeasure α ℓPos σPos ℓNeg σNeg b) := by
  have := isProbabilityMeasure_tsRightMeasure hα hℓPos hσPos
  have := isProbabilityMeasure_tsLeftMeasure hα hℓNeg hσNeg
  rw [ctsMeasure_def, tsRightMeasure_map_neg]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `ctsMeasure` is a finite measure for all real parameters. -/
instance instIsFiniteMeasureCtsMeasure (α ℓPos σPos ℓNeg σNeg b : ℝ) :
    IsFiniteMeasure (ctsMeasure α ℓPos σPos ℓNeg σNeg b) := by
  rw [ctsMeasure_def, tsRightMeasure_map_neg]
  infer_instance

/-- Moment-generating function of $\mathrm{CTS}(\alpha, \ell_+, \sigma_+, \ell_-, \sigma_-, b)$
on $[-1 / \ell_-, 1 / \ell_+]$. -/
theorem mgf_ctsMeasure {α ℓPos σPos ℓNeg σNeg : ℝ} (hα : α ∈ Ioo 0 2)
    (hℓPos : 0 < ℓPos) (hσPos : 0 < σPos) (hℓNeg : 0 < ℓNeg) (hσNeg : 0 < σNeg) (b : ℝ)
    {z : ℝ} (hz : z ∈ Icc (-1 / ℓNeg) (1 / ℓPos)) :
    mgf id (ctsMeasure α ℓPos σPos ℓNeg σNeg b) z =
      if α = 1 then
        Real.exp (b * z +
          σPos * (2 / Real.pi) *
            (ℓPos⁻¹ * Real.log ℓPos + (1 / ℓPos - z) * Real.log (1 / ℓPos - z)) +
          σNeg * (2 / Real.pi) *
            (ℓNeg⁻¹ * Real.log ℓNeg + (z + 1 / ℓNeg) * Real.log (z + 1 / ℓNeg)))
      else
        Real.exp (b * z +
          (σPos ^ α / Real.cos (Real.pi * α / 2)) * (ℓPos ^ (-α) - (1 / ℓPos - z) ^ α) +
          (σNeg ^ α / Real.cos (Real.pi * α / 2)) * (ℓNeg ^ (-α) - (z + 1 / ℓNeg) ^ α)) := by
  have hshift : (fun x : ℝ ↦ x + b) = fun x ↦ b + 1 * x := by ext x; ring
  rw [ctsMeasure_def, tsRightMeasure_map_neg, hshift, TauCeti.Probability.mgf_id_map_affine,
    one_mul, TauCeti.mgf_id_conv, Pi.mul_apply,
    mgf_tsRightMeasure hα hℓPos hσPos hz.2, mgf_tsLeftMeasure hα hℓNeg hσNeg hz.1]
  split_ifs <;> · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Discrete-spectral multivariate classical tempered stable distribution on
`EuclideanSpace ℝ (Fin d)` associated with unit-sphere directions
$s : \mathrm{Fin}\, k \to \mathbb{S}^{d - 1}$ and one-dimensional right-skewed tempered stable
parameters $\ell, \sigma : \mathrm{Fin}\, k \to \mathbb{R}$, returning the zero measure when
any $s_j$ does not have unit Euclidean norm. -/
def multivariateDiscreteCTSMeasure {d k : ℕ} (α : ℝ)
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (ℓ σ : Fin k → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  if ∀ j, ‖s j‖ = 1 then
    (Measure.pi fun j ↦ tsRightMeasure α (ℓ j) (σ j)).map (fun x ↦ ∑ j, x j • s j)
  else 0

theorem multivariateDiscreteCTSMeasure_def {d k : ℕ} (α : ℝ)
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (ℓ σ : Fin k → ℝ) :
    multivariateDiscreteCTSMeasure α s ℓ σ =
      if ∀ j, ‖s j‖ = 1 then
        (Measure.pi fun j ↦ tsRightMeasure α (ℓ j) (σ j)).map (fun x ↦ ∑ j, x j • s j)
      else 0 := rfl

@[simp, grind =] theorem multivariateDiscreteCTSMeasure_of_forall_norm_eq_one {d k : ℕ} (α : ℝ)
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hs : ∀ j, ‖s j‖ = 1) (ℓ σ : Fin k → ℝ) :
    multivariateDiscreteCTSMeasure α s ℓ σ =
      (Measure.pi fun j ↦ tsRightMeasure α (ℓ j) (σ j)).map (fun x ↦ ∑ j, x j • s j) := by
  rw [multivariateDiscreteCTSMeasure_def, ite_eq_left hs]

theorem multivariateDiscreteCTSMeasure_of_mem_sphere {d k : ℕ} (α : ℝ)
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hs : ∀ j, s j ∈ Metric.sphere 0 1)
    (ℓ σ : Fin k → ℝ) :
    multivariateDiscreteCTSMeasure α s ℓ σ =
      (Measure.pi fun j ↦ tsRightMeasure α (ℓ j) (σ j)).map (fun x ↦ ∑ j, x j • s j) :=
  multivariateDiscreteCTSMeasure_of_forall_norm_eq_one α
    (fun j ↦ mem_sphere_zero_iff_norm.mp (hs j)) ℓ σ

theorem multivariateDiscreteCTSMeasure_of_not_forall_mem_sphere {d k : ℕ}
    (α : ℝ) {s : Fin k → EuclideanSpace ℝ (Fin d)} (hs : ¬ ∀ j, s j ∈ Metric.sphere 0 1)
    (ℓ σ : Fin k → ℝ) :
    multivariateDiscreteCTSMeasure α s ℓ σ = 0 := by
  have hs' : ¬ ∀ j, ‖s j‖ = 1 := fun h ↦ hs fun j ↦ mem_sphere_zero_iff_norm.mpr (h j)
  rw [multivariateDiscreteCTSMeasure_def, ite_eq_right hs']

/-- For $\alpha \in (0, 2)$, unit-sphere directions $s_j \in \mathbb{S}^{d - 1}$, and positive
parameters $\ell_j, \sigma_j > 0$, `multivariateDiscreteCTSMeasure α s ℓ σ` is a probability
measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_multivariateDiscreteCTSMeasure {d k : ℕ} {α : ℝ}
    (hα : α ∈ Ioo 0 2) {s : Fin k → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ j, s j ∈ Metric.sphere 0 1) {ℓ σ : Fin k → ℝ}
    (hℓ : ∀ j, 0 < ℓ j) (hσ : ∀ j, 0 < σ j) :
    IsProbabilityMeasure (multivariateDiscreteCTSMeasure α s ℓ σ) := by
  have : ∀ j, IsProbabilityMeasure (tsRightMeasure α (ℓ j) (σ j)) :=
    fun j ↦ isProbabilityMeasure_tsRightMeasure hα (hℓ j) (hσ j)
  rw [multivariateDiscreteCTSMeasure_of_mem_sphere α hs ℓ σ]
  have hsum_meas : Measurable (fun x : Fin k → ℝ ↦ ∑ j, x j • s j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).smul_const (s j)
  exact (Measure.isProbabilityMeasure_map_iff hsum_meas.aemeasurable).mpr inferInstance

/-- **Linear-combination representation of discrete-spectral multivariate CTS laws.** If
$s_1, \dots, s_k \in \mathbb{S}^{d - 1}$ lie on the unit sphere in `EuclideanSpace ℝ (Fin d)`
and $X_1, \dots, X_k$ are independent random variables with
$X_j \sim \mathrm{TS}_+(\alpha, \ell_j, \sigma_j)$, then
$\sum_{j=1}^k X_j s_j$ has law `multivariateDiscreteCTSMeasure α s ℓ σ`. -/
theorem hasLaw_sum_smul_tsRightMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d k : ℕ} {α : ℝ} {s : Fin k → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ j, s j ∈ Metric.sphere 0 1) {ℓ σ : Fin k → ℝ} {X : Fin k → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (tsRightMeasure α (ℓ j) (σ j)) P) :
    HasLaw (fun ω ↦ ∑ j, X j ω • s j) (multivariateDiscreteCTSMeasure α s ℓ σ) P := by
  rw [multivariateDiscreteCTSMeasure_of_mem_sphere α hs ℓ σ]
  have hsum_meas : Measurable (fun x : Fin k → ℝ ↦ ∑ j, x j • s j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).smul_const (s j)
  exact (HasLaw.mk hsum_meas.aemeasurable rfl).fun_comp (hindep.hasLaw_pi hX)

end Extensions

end Papers.arxiv_2604_17732
