module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijiang Zhao, Yifeng Xiong, "Input
   Distribution Design for Ranging-Oriented OFDM-ISAC Systems Under Frequency-Selective Fading",
   arXiv:2604.26778 (v1), https://arxiv.org/abs/2604.26778. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import Papers.arxiv_2604_26778.MaxEntropyBase

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quartic-Exponential Maximum-Entropy Distributions and Natural-Parameter Gradients

Formalization of Section 4.1, Section 4.2,
Appendix B, and Appendix C of
`arXiv:2604.26778`, building on the error function, partition functions, complex polar reduction,
and PDFs in `Papers.arxiv_2604_26778.MaxEntropyBase`:

1. **Density Validity (`isProbDensity_quarticComplexPDF`)**:
   Verification that `quarticComplexPDF a c` is an `InformationTheory.IsProbDensity` for $c > 0$.
2. **Proposition 2 — Moments, Differential Entropy & Maximum-Entropy Optimality
   (`quarticMoment2`, `quarticMoment4`, `quarticDiffEntropy`)**:
   Integration-by-parts / fundamental theorem of calculus derivation of the closed-form second and
   fourth moments $M_2(a,c) = \frac{a}{2c} + \frac{1}{2c Z_1(a,c)}$ and
   $M_4(a,c) = \frac{1}{2c}(1 + a M_2(a,c))$ (eqs. (30a)–(30b), ),
   differential entropy formula (eq. (28) and Appendix B eqs. (36a)–(36d), (40a)–(40c),
   ):
   $$h(\rv{z}) = \ln \pi + \frac{1}{2} + \ln Z_1(a, c) - \frac{a}{4c Z_1(a, c)} - \frac{a^2}{4c},$$
   and maximum-entropy optimality and uniqueness for Problem (26) via
   Kullback-Leibler divergence `InformationTheory.densityRelEntropy`.
3. **Proposition 3 — Natural-Parameter Gradients, Moment Map & Pure-Quartic Kurtosis
   (`quarticEntropyGrad`, `quarticMomentMap`)**:
   Partial derivatives $\frac{\partial Z_1}{\partial a} = Z_1 M_2$ and
   $\frac{\partial Z_1}{\partial c} = -Z_1 M_4$, the natural-parameter gradient
   $\nabla_{\V{\theta}} h(\rv{z}) = \frac{1}{2c Z_1}[c M_4, -Z_1 - \frac{1}{2} a M_4]^{\mathrm{T}}$
   (eq. (31), ), the moment map $\V{f}(\V{\theta}) = (M_2, M_4)$ (eq. (32)), and
   the pure-quartic ($a = 0$) threshold kurtosis $\kappa(0, c) = \frac{\pi}{2} \approx 1.5708$
   (Section 5.1, Figure 1).

## Main declarations

- Probability density check: `Papers.arxiv_2604_26778.isProbDensity_quarticComplexPDF`.
- Moments, differential entropy, and MaxEnt optimality (Proposition 2):
  `Papers.arxiv_2604_26778.quarticMoment2`, `Papers.arxiv_2604_26778.quarticMoment4`,
  `Papers.arxiv_2604_26778.quarticMoment2_eq`, `Papers.arxiv_2604_26778.quarticMoment4_eq`,
  `Papers.arxiv_2604_26778.quarticMoment2_pos`, `Papers.arxiv_2604_26778.quarticMoment4_pos`,
  `Papers.arxiv_2604_26778.quarticDiffEntropy`,
  `Papers.arxiv_2604_26778.quarticDiffEntropy_eq_log_sub_add`,
  `Papers.arxiv_2604_26778.quarticDiffEntropy_eq`,
  `Papers.arxiv_2604_26778.quarticDiffEntropy_sub_densityDiffEntropy_eq_relEntropy`,
  `Papers.arxiv_2604_26778.densityDiffEntropy_le_quarticDiffEntropy`,
  `Papers.arxiv_2604_26778.densityDiffEntropy_eq_quarticDiffEntropy_iff`.
- Natural-parameter gradient, moment map, and pure-quartic kurtosis (Proposition 3):
  `Papers.arxiv_2604_26778.hasDerivAt_quarticRadialPartition_left`,
  `Papers.arxiv_2604_26778.hasDerivAt_quarticRadialPartition_right`,
  `Papers.arxiv_2604_26778.hasDerivAt_quarticDiffEntropy_left`,
  `Papers.arxiv_2604_26778.hasDerivAt_quarticDiffEntropy_right`,
  `Papers.arxiv_2604_26778.quarticEntropyGrad`,
  `Papers.arxiv_2604_26778.quarticEntropyGrad_eq`,
  `Papers.arxiv_2604_26778.quarticMomentMap`,
  `Papers.arxiv_2604_26778.quarticMomentMap_eq_moments`,
  `Papers.arxiv_2604_26778.quarticKurtosis_zero_left`.

## Source correspondence

- Section 4.1 eqs. (26)–(30), , ,
  , , and Appendix B
  eqs. (34a)–(40c), :
  `isProbDensity_quarticComplexPDF`, `quarticMoment2_eq`, `quarticMoment4_eq`,
  `quarticDiffEntropy_eq`, `densityDiffEntropy_le_quarticDiffEntropy`,
  `densityDiffEntropy_eq_quarticDiffEntropy_iff` (using `MaxEntropyBase` results).
- Section 4.2 eqs. (31)–(32), , , and Appendix C
   eqs. (41)–(45), , , :
  `hasDerivAt_quarticRadialPartition_left`, `hasDerivAt_quarticRadialPartition_right`,
  `hasDerivAt_quarticDiffEntropy_left`, `hasDerivAt_quarticDiffEntropy_right`,
  `quarticEntropyGrad_eq`, `quarticMomentMap_eq_moments`.
- Section 5.1 lines 455–465, Figure 1:
  `quarticRadialPartition_zero_left`, `quarticMoment2_zero_left`, `quarticMoment4_zero_left`,
  `quarticKurtosis_zero_left`.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2604_26778

/-- `quarticComplexPDF a c` satisfies `InformationTheory.IsProbDensity volume` for all $c > 0$. -/
theorem isProbDensity_quarticComplexPDF (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IsProbDensity volume (quarticComplexPDF a c) := by
  rw [isProbDensity_def]
  exact ⟨(continuous_quarticComplexPDF a c).aemeasurable,
    ae_of_all _ (quarticComplexPDF_nonneg a hc),
    integrable_quarticComplexPDF a hc,
    integral_quarticComplexPDF a hc⟩

/-! ### 3. Proposition 2: moments, differential entropy, and MaxEnt optimality -/

section Proposition2

/-- Second moment $M_2(a, c) = \int_{\mathbb{C}} \|z\|^2 p_{\rv{z}}(z)\,\mathrm{d}z$
(Section 4.1 eq. (26), Appendix B eq. (35a)). -/
noncomputable def quarticMoment2 (a c : ℝ) : ℝ :=
  ∫ z : ℂ, ‖z‖ ^ 2 * quarticComplexPDF a c z

/-- Definitional unfolding of `quarticMoment2`. -/
theorem quarticMoment2_def (a c : ℝ) :
    quarticMoment2 a c = ∫ z : ℂ, ‖z‖ ^ 2 * quarticComplexPDF a c z := by rfl

/-- Fourth moment $M_4(a, c) = \int_{\mathbb{C}} \|z\|^4 p_{\rv{z}}(z)\,\mathrm{d}z$
(Section 4.1 eq. (26), Appendix B line 608). -/
noncomputable def quarticMoment4 (a c : ℝ) : ℝ :=
  ∫ z : ℂ, ‖z‖ ^ 4 * quarticComplexPDF a c z

/-- Definitional unfolding of `quarticMoment4`. -/
theorem quarticMoment4_def (a c : ℝ) :
    quarticMoment4 a c = ∫ z : ℂ, ‖z‖ ^ 4 * quarticComplexPDF a c z := by rfl

/-- Integrability of `z ↦ ‖z‖ ^ 2 * quarticComplexPDF a c z` on `ℂ` for `c > 0`. -/
theorem integrable_norm_sq_mul_quarticComplexPDF (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * quarticComplexPDF a c z) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2 * quarticComplexPDF a c z) =
      fun z : ℂ ↦ (quarticComplexPartition a c)⁻¹ *
        ((‖z‖ ^ 2) ^ 1 * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) := by
    ext z; simp [quarticComplexPDF_def]; ring
  rw [heq]
  exact (integrable_complex_pow_mul_quarticExp 1 a hc).const_mul _

/-- Integrability of `z ↦ ‖z‖ ^ 4 * quarticComplexPDF a c z` on `ℂ` for `c > 0`. -/
theorem integrable_norm_pow_four_mul_quarticComplexPDF (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * quarticComplexPDF a c z) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 4 * quarticComplexPDF a c z) =
      fun z : ℂ ↦ (quarticComplexPartition a c)⁻¹ *
        ((‖z‖ ^ 2) ^ 2 * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) := by
    ext z; simp [quarticComplexPDF_def]; ring
  rw [heq]
  exact (integrable_complex_pow_mul_quarticExp 2 a hc).const_mul _

/-- Radial expression for $M_2(a, c)$:
$Z_1(a, c) M_2(a, c) = \int_0^\infty \eta e^{-c\eta^2 + a\eta}\,\mathrm{d}\eta$. -/
theorem quarticRadialPartition_mul_quarticMoment2 (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticRadialPartition a c * quarticMoment2 a c =
      ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-c * η ^ 2 + a * η) := by
  rw [quarticMoment2_def, integral_norm_sq_mul_quarticComplexPDF a hc]
  have heq : (fun η : ℝ ↦ η * ((quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η))) =
      fun η : ℝ ↦ (quarticRadialPartition a c)⁻¹ * (η * Real.exp (-c * η ^ 2 + a * η)) := by
    ext η; ring
  rw [heq, integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (quarticRadialPartition_pos a hc).ne', one_mul]

/-- Radial expression for $M_4(a, c)$:
$Z_1(a, c) M_4(a, c) = \int_0^\infty \eta^2 e^{-c\eta^2 + a\eta}\,\mathrm{d}\eta$. -/
theorem quarticRadialPartition_mul_quarticMoment4 (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticRadialPartition a c * quarticMoment4 a c =
      ∫ η in Set.Ioi (0 : ℝ), η ^ 2 * Real.exp (-c * η ^ 2 + a * η) := by
  rw [quarticMoment4_def, integral_norm_pow_four_mul_quarticComplexPDF a hc]
  have heq : (fun η : ℝ ↦ η ^ 2 * ((quarticRadialPartition a c)⁻¹ *
      Real.exp (-c * η ^ 2 + a * η))) =
      fun η : ℝ ↦ (quarticRadialPartition a c)⁻¹ * (η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) := by
    ext η; ring
  rw [heq, integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (quarticRadialPartition_pos a hc).ne', one_mul]

private lemma tendsto_pow_mul_quarticExp_atTop (k : ℕ) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun η : ℝ ↦ η ^ k * Real.exp (-c * η ^ 2 + a * η)) atTop (𝓝 0) := by
  have hsc : 0 < c / 2 := half_pos hc
  have hlim0 : Tendsto (fun η : ℝ ↦ Real.exp (a ^ 2 / (2 * c)) *
      ((η : ℝ) ^ (k : ℝ) * Real.exp (-(c / 2) * η))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (c / 2) hsc).const_mul
      (Real.exp (a ^ 2 / (2 * c)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη
    exact mul_nonneg (pow_nonneg hη k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη
    have hη0 : 0 ≤ η := le_trans zero_le_one hη
    have hη2 : η ≤ η ^ 2 := by nlinarith
    have hcsq : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt hsc.le
    have hne : Real.sqrt (c / 2) ≠ 0 := (Real.sqrt_pos.mpr hsc).ne'
    have hsq : 0 ≤ (Real.sqrt (c / 2) * η - a / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
    have hid : -c * η ^ 2 + a * η - (a ^ 2 / (2 * c) + -(c / 2) * η ^ 2) =
        -(Real.sqrt (c / 2) * η - a / (2 * Real.sqrt (c / 2))) ^ 2 := by
      calc -c * η ^ 2 + a * η - (a ^ 2 / (2 * c) + -(c / 2) * η ^ 2)
          = -(c / 2) * η ^ 2 + a * η - a ^ 2 / (4 * (c / 2)) := by ring
        _ = -(Real.sqrt (c / 2) ^ 2) * η ^ 2 + a * η -
              a ^ 2 / (4 * (Real.sqrt (c / 2) ^ 2)) := by rw [hcsq]
        _ = -(Real.sqrt (c / 2) * η - a / (2 * Real.sqrt (c / 2))) ^ 2 := by
              field_simp [hne]; ring
    have hexp_le : -c * η ^ 2 + a * η ≤ a ^ 2 / (2 * c) + -(c / 2) * η := by
      have h1 : -(c / 2) * η ^ 2 ≤ -(c / 2) * η := by nlinarith
      linarith
    calc η ^ k * Real.exp (-c * η ^ 2 + a * η)
        ≤ η ^ k * Real.exp (a ^ 2 / (2 * c) + -(c / 2) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (pow_nonneg hη0 k)
      _ = Real.exp (a ^ 2 / (2 * c)) * ((η : ℝ) ^ (k : ℝ) * Real.exp (-(c / 2) * η)) := by
          rw [Real.exp_add, Real.rpow_natCast]; ring

private lemma hasDerivAt_quarticExp (a c η : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t ^ 2 + a * t))
      ((-2 * c * η + a) * Real.exp (-c * η ^ 2 + a * η)) η := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -c * t ^ 2 + a * t) (-2 * c * η + a) η := by
    have hd := ((hasDerivAt_pow 2 η).const_mul (-c)).add ((hasDerivAt_id η).const_mul a)
    refine hd.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  exact h1.exp.congr_deriv (by ring)

private lemma hasDerivAt_id_mul_quarticExp (a c η : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2 + a * t))
      ((-2 * c * η ^ 2 + a * η + 1) * Real.exp (-c * η ^ 2 + a * η)) η :=
  ((hasDerivAt_id η).mul (hasDerivAt_quarticExp a c η)).congr_deriv (by simp; ring)

/-- **Proposition 2 (Closed-Form Second Moment, eq. (30a), )**:
For all $a \in \mathbb{R}$ and $c > 0$,
$$M_2(a, c) = \frac{a}{2c} + \frac{1}{2c Z_1(a, c)}.$$ -/
theorem quarticMoment2_eq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticMoment2 a c = a / (2 * c) + 1 / (2 * c * quarticRadialPartition a c) := by
  have hint0 : IntegrableOn (fun η : ℝ ↦ Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) :=
    integrableOn_Ioi_quarticExp a hc
  have hint1 : IntegrableOn (fun η : ℝ ↦ η * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_pow_mul_quarticExp 1 a hc
  have hderiv_int : IntegrableOn
      (fun η : ℝ ↦ (-2 * c * η + a) * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
    have heq : (fun η : ℝ ↦ (-2 * c * η + a) * Real.exp (-c * η ^ 2 + a * η)) =
        fun η : ℝ ↦ (-2 * c) * (η * Real.exp (-c * η ^ 2 + a * η)) +
          a * Real.exp (-c * η ^ 2 + a * η) := by ext η; ring
    rw [heq]; exact (hint1.const_mul _).add (hint0.const_mul _)
  have hlim : Tendsto (fun η : ℝ ↦ Real.exp (-c * η ^ 2 + a * η)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_quarticExp_atTop 0 a hc
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun η _ ↦ hasDerivAt_quarticExp a c η) hderiv_int hlim
  simp only [zero_pow two_ne_zero, mul_zero, add_zero, Real.exp_zero, zero_sub] at hftc
  have hsplit : ∫ η in Set.Ioi (0 : ℝ), (-2 * c * η + a) * Real.exp (-c * η ^ 2 + a * η) =
      ((-2 * c) * ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-c * η ^ 2 + a * η)) +
        a * ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η) := by
    calc ∫ η in Set.Ioi (0 : ℝ), (-2 * c * η + a) * Real.exp (-c * η ^ 2 + a * η)
        = ∫ η in Set.Ioi (0 : ℝ), ((-2 * c) * (η * Real.exp (-c * η ^ 2 + a * η)) +
            a * Real.exp (-c * η ^ 2 + a * η)) :=
          setIntegral_congr_fun measurableSet_Ioi (fun η _ ↦ by ring)
      _ = (∫ η in Set.Ioi (0 : ℝ), (-2 * c) * (η * Real.exp (-c * η ^ 2 + a * η))) +
            ∫ η in Set.Ioi (0 : ℝ), a * Real.exp (-c * η ^ 2 + a * η) :=
          integral_add (hint1.const_mul _) (hint0.const_mul _)
      _ = ((-2 * c) * ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-c * η ^ 2 + a * η)) +
            a * ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η) := by
          rw [integral_const_mul, integral_const_mul]
  rw [hsplit, ← quarticRadialPartition_def,
    ← quarticRadialPartition_mul_quarticMoment2 a hc] at hftc
  have hZpos : quarticRadialPartition a c ≠ 0 := (quarticRadialPartition_pos a hc).ne'
  have hcne : c ≠ 0 := hc.ne'
  field_simp [hZpos, hcne]; linarith

/-- Alternative factored form of `quarticMoment2_eq` (Appendix B line 651):
$M_2(a, c) = \frac{1}{2c} \left(a + \frac{1}{Z_1(a, c)}\right)$. -/
theorem quarticMoment2_eq' (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticMoment2 a c = (1 / (2 * c)) * (a + 1 / quarticRadialPartition a c) := by
  rw [quarticMoment2_eq a hc]
  have hcne : c ≠ 0 := hc.ne'
  have hZne : quarticRadialPartition a c ≠ 0 := (quarticRadialPartition_pos a hc).ne'
  field_simp [hcne, hZne]

/-- **Proposition 2 (Closed-Form Fourth Moment, eq. (30b), )**:
For all $a \in \mathbb{R}$ and $c > 0$,
$$M_4(a, c) = \frac{1}{2c} (1 + a M_2(a, c)).$$ -/
theorem quarticMoment4_eq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticMoment4 a c = (1 / (2 * c)) * (1 + a * quarticMoment2 a c) := by
  have hint0 : IntegrableOn (fun η : ℝ ↦ Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) :=
    integrableOn_Ioi_quarticExp a hc
  have hint1 : IntegrableOn (fun η : ℝ ↦ η * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_pow_mul_quarticExp 1 a hc
  have hint2 : IntegrableOn (fun η : ℝ ↦ η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) :=
    integrableOn_Ioi_pow_mul_quarticExp 2 a hc
  have hderiv_int : IntegrableOn
      (fun η : ℝ ↦ (-2 * c * η ^ 2 + a * η + 1) * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
    have heq : (fun η : ℝ ↦ (-2 * c * η ^ 2 + a * η + 1) * Real.exp (-c * η ^ 2 + a * η)) =
        fun η : ℝ ↦ ((-2 * c) * (η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) +
          a * (η * Real.exp (-c * η ^ 2 + a * η))) +
          Real.exp (-c * η ^ 2 + a * η) := by ext η; ring
    rw [heq]; exact ((hint2.const_mul _).add (hint1.const_mul _)).add hint0
  have hlim : Tendsto (fun η : ℝ ↦ η * Real.exp (-c * η ^ 2 + a * η)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_quarticExp_atTop 1 a hc
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun η _ ↦ hasDerivAt_id_mul_quarticExp a c η) hderiv_int hlim
  simp only [zero_mul, sub_zero] at hftc
  have hsplit : ∫ η in Set.Ioi (0 : ℝ),
      (-2 * c * η ^ 2 + a * η + 1) * Real.exp (-c * η ^ 2 + a * η) =
      ((-2 * c) * ∫ η in Set.Ioi (0 : ℝ), η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) +
        (a * ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-c * η ^ 2 + a * η)) +
        ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η) := by
    calc ∫ η in Set.Ioi (0 : ℝ), (-2 * c * η ^ 2 + a * η + 1) * Real.exp (-c * η ^ 2 + a * η)
        = ∫ η in Set.Ioi (0 : ℝ),
            (((-2 * c) * (η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) +
              a * (η * Real.exp (-c * η ^ 2 + a * η))) +
              Real.exp (-c * η ^ 2 + a * η)) :=
          setIntegral_congr_fun measurableSet_Ioi (fun η _ ↦ by ring)
      _ = (∫ η in Set.Ioi (0 : ℝ),
              ((-2 * c) * (η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) +
                a * (η * Real.exp (-c * η ^ 2 + a * η)))) +
            ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η) :=
          integral_add ((hint2.const_mul _).add (hint1.const_mul _)) hint0
      _ = ((∫ η in Set.Ioi (0 : ℝ), (-2 * c) * (η ^ 2 * Real.exp (-c * η ^ 2 + a * η))) +
              ∫ η in Set.Ioi (0 : ℝ), a * (η * Real.exp (-c * η ^ 2 + a * η))) +
            ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η) := by
          rw [integral_add (hint2.const_mul _) (hint1.const_mul _)]
      _ = ((-2 * c) * ∫ η in Set.Ioi (0 : ℝ), η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) +
            (a * ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-c * η ^ 2 + a * η)) +
            ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η) := by
          rw [integral_const_mul, integral_const_mul]
  rw [hsplit, ← quarticRadialPartition_def, ← quarticRadialPartition_mul_quarticMoment2 a hc,
    ← quarticRadialPartition_mul_quarticMoment4 a hc] at hftc
  have hZpos : quarticRadialPartition a c ≠ 0 := (quarticRadialPartition_pos a hc).ne'
  have hcne : c ≠ 0 := hc.ne'
  apply mul_left_cancel₀ hZpos
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hcne)
  calc (2 * c) * (quarticRadialPartition a c * quarticMoment4 a c)
      = quarticRadialPartition a c * (1 + a * quarticMoment2 a c) := by linarith
    _ = (2 * c) *
          (quarticRadialPartition a c * ((1 / (2 * c)) * (1 + a * quarticMoment2 a c))) := by
        field_simp [hcne]

/-- Strict positivity of the second moment $M_2(a, c)$ for all $a \in \mathbb{R}$ and $c > 0$. -/
theorem quarticMoment2_pos (a : ℝ) {c : ℝ} (hc : 0 < c) : 0 < quarticMoment2 a c := by
  have hZ : 0 < quarticRadialPartition a c := quarticRadialPartition_pos a hc
  have hint : IntegrableOn (fun η : ℝ ↦ η * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_pow_mul_quarticExp 1 a hc
  have hpos : 0 < ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (-c * η ^ 2 + a * η) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hsupp : Function.support (fun η : ℝ ↦ η * Real.exp (-c * η ^ 2 + a * η)) ∩
          Set.Ioi 0 = Set.Ioi 0 := by
        ext η
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioi,
          and_iff_right_iff_imp]
        exact fun hη ↦ mul_ne_zero hη.ne' (Real.exp_pos _).ne'
      rw [hsupp, Real.volume_Ioi]; exact bot_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
      exact mul_nonneg (le_of_lt hη) (Real.exp_pos _).le
  rw [← quarticRadialPartition_mul_quarticMoment2 a hc] at hpos
  exact pos_of_mul_pos_right hpos hZ.le

/-- Strict positivity of the fourth moment $M_4(a, c)$ for all $a \in \mathbb{R}$ and $c > 0$. -/
theorem quarticMoment4_pos (a : ℝ) {c : ℝ} (hc : 0 < c) : 0 < quarticMoment4 a c := by
  have hZ : 0 < quarticRadialPartition a c := quarticRadialPartition_pos a hc
  have hint : IntegrableOn (fun η : ℝ ↦ η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) :=
    integrableOn_Ioi_pow_mul_quarticExp 2 a hc
  have hpos : 0 < ∫ η in Set.Ioi (0 : ℝ), η ^ 2 * Real.exp (-c * η ^ 2 + a * η) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hsupp : Function.support (fun η : ℝ ↦ η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) ∩
          Set.Ioi 0 = Set.Ioi 0 := by
        ext η
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioi,
          and_iff_right_iff_imp]
        exact fun hη ↦ mul_ne_zero (pow_ne_zero 2 hη.ne') (Real.exp_pos _).ne'
      rw [hsupp, Real.volume_Ioi]; exact bot_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
      exact mul_nonneg (sq_nonneg η) (Real.exp_pos _).le
  rw [← quarticRadialPartition_mul_quarticMoment4 a hc] at hpos
  exact pos_of_mul_pos_right hpos hZ.le

/-- Differential entropy $h(\rv{z})$ of `quarticComplexPDF a c` via
`InformationTheory.densityDiffEntropy`. -/
noncomputable def quarticDiffEntropy (a c : ℝ) : ℝ :=
  densityDiffEntropy volume (quarticComplexPDF a c)

/-- Definitional unfolding of `quarticDiffEntropy`. -/
theorem quarticDiffEntropy_def (a c : ℝ) :
    quarticDiffEntropy a c = densityDiffEntropy volume (quarticComplexPDF a c) := by rfl

/-- Integrability of `z ↦ quarticComplexPDF a c z * Real.log (quarticComplexPDF a c z)`
for `c > 0`. -/
theorem integrable_quarticComplexPDF_mul_log (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ ↦ quarticComplexPDF a c z * Real.log (quarticComplexPDF a c z)) := by
  have hZpos : 0 < quarticComplexPartition a c := quarticComplexPartition_pos a hc
  have hlog : (fun z : ℂ ↦ quarticComplexPDF a c z * Real.log (quarticComplexPDF a c z)) =
      fun z : ℂ ↦ ((-Real.log (quarticComplexPartition a c)) * quarticComplexPDF a c z +
        a * (‖z‖ ^ 2 * quarticComplexPDF a c z)) +
          (-c) * (‖z‖ ^ 4 * quarticComplexPDF a c z) := by
    ext z
    conv_lhs => rhs; rw [quarticComplexPDF_def]
    rw [Real.log_mul (inv_pos.mpr hZpos).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  rw [hlog]
  exact (((integrable_quarticComplexPDF a hc).const_mul _).add
    ((integrable_norm_sq_mul_quarticComplexPDF a hc).const_mul _)).add
    ((integrable_norm_pow_four_mul_quarticComplexPDF a hc).const_mul _)

/-- Differential entropy in terms of $Z_0, M_2, M_4$ (Appendix B eqs. (36c)–(36d), (40a)):
$$h(\rv{z}) = \ln Z_0(a, c) - a M_2(a, c) + c M_4(a, c)
  = \ln \pi + \ln Z_1(a, c) - a M_2(a, c) + c M_4(a, c).$$ -/
theorem quarticDiffEntropy_eq_log_sub_add (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticDiffEntropy a c =
      Real.log (quarticComplexPartition a c) - a * quarticMoment2 a c + c * quarticMoment4 a c := by
  have hZpos : 0 < quarticComplexPartition a c := quarticComplexPartition_pos a hc
  have h0 : Integrable (fun z : ℂ ↦
      (-Real.log (quarticComplexPartition a c)) * quarticComplexPDF a c z) :=
    (integrable_quarticComplexPDF a hc).const_mul _
  have h2 : Integrable (fun z : ℂ ↦ a * (‖z‖ ^ 2 * quarticComplexPDF a c z)) :=
    (integrable_norm_sq_mul_quarticComplexPDF a hc).const_mul _
  have h4 : Integrable (fun z : ℂ ↦ (-c) * (‖z‖ ^ 4 * quarticComplexPDF a c z)) :=
    (integrable_norm_pow_four_mul_quarticComplexPDF a hc).const_mul _
  have hsplit : ∫ z : ℂ, quarticComplexPDF a c z * Real.log (quarticComplexPDF a c z) =
      (-Real.log (quarticComplexPartition a c)) * (∫ z : ℂ, quarticComplexPDF a c z) +
        a * (∫ z : ℂ, ‖z‖ ^ 2 * quarticComplexPDF a c z) +
        (-c) * (∫ z : ℂ, ‖z‖ ^ 4 * quarticComplexPDF a c z) := by
    calc ∫ z : ℂ, quarticComplexPDF a c z * Real.log (quarticComplexPDF a c z)
        = ∫ z : ℂ, (((-Real.log (quarticComplexPartition a c)) * quarticComplexPDF a c z +
            a * (‖z‖ ^ 2 * quarticComplexPDF a c z)) +
            (-c) * (‖z‖ ^ 4 * quarticComplexPDF a c z)) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          conv_lhs => rhs; rw [quarticComplexPDF_def]
          rw [Real.log_mul (inv_pos.mpr hZpos).ne' (Real.exp_pos _).ne',
            Real.log_inv, Real.log_exp]
          ring
      _ = (∫ z : ℂ, ((-Real.log (quarticComplexPartition a c)) * quarticComplexPDF a c z +
            a * (‖z‖ ^ 2 * quarticComplexPDF a c z))) +
            ∫ z : ℂ, (-c) * (‖z‖ ^ 4 * quarticComplexPDF a c z) :=
          integral_add (h0.add h2) h4
      _ = ((∫ z : ℂ, (-Real.log (quarticComplexPartition a c)) * quarticComplexPDF a c z) +
            ∫ z : ℂ, a * (‖z‖ ^ 2 * quarticComplexPDF a c z)) +
            ∫ z : ℂ, (-c) * (‖z‖ ^ 4 * quarticComplexPDF a c z) := by
          rw [integral_add h0 h2]
      _ = (-Real.log (quarticComplexPartition a c)) * (∫ z : ℂ, quarticComplexPDF a c z) +
            a * (∫ z : ℂ, ‖z‖ ^ 2 * quarticComplexPDF a c z) +
            (-c) * (∫ z : ℂ, ‖z‖ ^ 4 * quarticComplexPDF a c z) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [quarticDiffEntropy_def, densityDiffEntropy_def, hsplit,
    integral_quarticComplexPDF a hc, ← quarticMoment2_def, ← quarticMoment4_def]
  ring

/-- Radial-partition form of `quarticDiffEntropy_eq_log_sub_add` (Appendix B eq. (40a)):
$$h(\rv{z}) = \ln \pi + \ln Z_1(a, c) - a M_2(a, c) + c M_4(a, c).$$ -/
theorem quarticDiffEntropy_eq_log_pi_add_log_sub_add (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticDiffEntropy a c =
      Real.log Real.pi + Real.log (quarticRadialPartition a c) -
        a * quarticMoment2 a c + c * quarticMoment4 a c := by
  rw [quarticDiffEntropy_eq_log_sub_add a hc, quarticComplexPartition_eq_pi_mul a c,
    Real.log_mul Real.pi_pos.ne' (quarticRadialPartition_pos a hc).ne']

/-- **Proposition 2 (Closed-Form Differential Entropy, eq. (28) & Appendix B eq. (40c),
)**:
For all $a \in \mathbb{R}$ and $c > 0$,
$$h(\rv{z}) = \ln \pi + \frac{1}{2} + \ln Z_1(a, c) - \frac{a}{4c Z_1(a, c)} - \frac{a^2}{4c}.$$ -/
theorem quarticDiffEntropy_eq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticDiffEntropy a c =
      Real.log Real.pi + 1 / 2 + Real.log (quarticRadialPartition a c) -
        a / (4 * c * quarticRadialPartition a c) - a ^ 2 / (4 * c) := by
  rw [quarticDiffEntropy_eq_log_pi_add_log_sub_add a hc,
    quarticMoment4_eq a hc, quarticMoment2_eq a hc]
  have hcne : c ≠ 0 := hc.ne'
  have hZne : quarticRadialPartition a c ≠ 0 := (quarticRadialPartition_pos a hc).ne'
  field_simp [hcne, hZne]; ring

/-- **Exact cross-entropy identity for Problem (26)**:
For any integrable function `q : ℂ → ℝ` with $\int q(z)\,\mathrm{d}z = 1$,
$\int \|z\|^2 q(z)\,\mathrm{d}z = M_2(a, c)$, and $\int \|z\|^4 q(z)\,\mathrm{d}z = M_4(a, c)$,
the negative cross-entropy against $p_{\rv{z}}$ equals $h(\rv{z})$:
$$-\int_{\mathbb{C}} q(z) \ln p_{\rv{z}}(z)\,\mathrm{d}z = h(\rv{z}).$$ -/
theorem neg_integral_mul_log_quarticComplexPDF (a : ℝ) {c : ℝ} (hc : 0 < c) {q : ℂ → ℝ}
    (hq_int : Integrable q)
    (hq_m2_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * q z))
    (hq_m4_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * q z))
    (hq_mass : ∫ z : ℂ, q z = 1)
    (hq_m2 : ∫ z : ℂ, ‖z‖ ^ 2 * q z = quarticMoment2 a c)
    (hq_m4 : ∫ z : ℂ, ‖z‖ ^ 4 * q z = quarticMoment4 a c) :
    -∫ z : ℂ, q z * Real.log (quarticComplexPDF a c z) = quarticDiffEntropy a c := by
  have hZpos : 0 < quarticComplexPartition a c := quarticComplexPartition_pos a hc
  have h0 : Integrable (fun z : ℂ ↦ (-Real.log (quarticComplexPartition a c)) * q z) :=
    hq_int.const_mul _
  have h2 : Integrable (fun z : ℂ ↦ a * (‖z‖ ^ 2 * q z)) := hq_m2_int.const_mul _
  have h4 : Integrable (fun z : ℂ ↦ (-c) * (‖z‖ ^ 4 * q z)) := hq_m4_int.const_mul _
  have hsplit : ∫ z : ℂ, q z * Real.log (quarticComplexPDF a c z) =
      (-Real.log (quarticComplexPartition a c)) * (∫ z : ℂ, q z) +
        a * (∫ z : ℂ, ‖z‖ ^ 2 * q z) +
        (-c) * (∫ z : ℂ, ‖z‖ ^ 4 * q z) := by
    calc ∫ z : ℂ, q z * Real.log (quarticComplexPDF a c z)
        = ∫ z : ℂ, (((-Real.log (quarticComplexPartition a c)) * q z +
            a * (‖z‖ ^ 2 * q z)) + (-c) * (‖z‖ ^ 4 * q z)) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [quarticComplexPDF_def,
            Real.log_mul (inv_pos.mpr hZpos).ne' (Real.exp_pos _).ne',
            Real.log_inv, Real.log_exp]
          ring
      _ = (∫ z : ℂ, ((-Real.log (quarticComplexPartition a c)) * q z + a * (‖z‖ ^ 2 * q z))) +
            ∫ z : ℂ, (-c) * (‖z‖ ^ 4 * q z) :=
          integral_add (h0.add h2) h4
      _ = ((∫ z : ℂ, (-Real.log (quarticComplexPartition a c)) * q z) +
            ∫ z : ℂ, a * (‖z‖ ^ 2 * q z)) +
            ∫ z : ℂ, (-c) * (‖z‖ ^ 4 * q z) := by
          rw [integral_add h0 h2]
      _ = (-Real.log (quarticComplexPartition a c)) * (∫ z : ℂ, q z) +
            a * (∫ z : ℂ, ‖z‖ ^ 2 * q z) +
            (-c) * (∫ z : ℂ, ‖z‖ ^ 4 * q z) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit, hq_mass, hq_m2, hq_m4, quarticDiffEntropy_eq_log_sub_add a hc]
  ring

/-- **Exact KL divergence gap identity for Problem (26)**:
For any non-negative density `q : ℂ → ℝ` with $\int q = 1$, $\int \|z\|^2 q = M_2(a,c)$,
$\int \|z\|^4 q = M_4(a,c)$, and integrable $q \ln q$,
$$h(\rv{z}) - h(q) = D_{\mathrm{KL}}(q \parallel p_{\rv{z}}).$$ -/
theorem quarticDiffEntropy_sub_densityDiffEntropy_eq_relEntropy (a : ℝ) {c : ℝ} (hc : 0 < c)
    {q : ℂ → ℝ} (hq_nonneg : 0 ≤ᵐ[volume] q) (hq_int : Integrable q)
    (hq_log : Integrable (fun z : ℂ ↦ q z * Real.log (q z)))
    (hq_m2_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * q z))
    (hq_m4_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * q z))
    (hq_mass : ∫ z : ℂ, q z = 1)
    (hq_m2 : ∫ z : ℂ, ‖z‖ ^ 2 * q z = quarticMoment2 a c)
    (hq_m4 : ∫ z : ℂ, ‖z‖ ^ 4 * q z = quarticMoment4 a c) :
    quarticDiffEntropy a c - densityDiffEntropy volume q =
      densityRelEntropy volume q (quarticComplexPDF a c) := by
  have hZpos : 0 < quarticComplexPartition a c := quarticComplexPartition_pos a hc
  have hcross_int : Integrable (fun z : ℂ ↦ q z * Real.log (quarticComplexPDF a c z)) := by
    have hlog : (fun z : ℂ ↦ q z * Real.log (quarticComplexPDF a c z)) =
        fun z : ℂ ↦ ((-Real.log (quarticComplexPartition a c)) * q z +
          a * (‖z‖ ^ 2 * q z)) + (-c) * (‖z‖ ^ 4 * q z) := by
      ext z
      rw [quarticComplexPDF_def,
        Real.log_mul (inv_pos.mpr hZpos).ne' (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring
    rw [hlog]
    exact ((hq_int.const_mul _).add (hq_m2_int.const_mul _)).add (hq_m4_int.const_mul _)
  have hcross := neg_integral_mul_log_quarticComplexPDF a hc hq_int hq_m2_int hq_m4_int
    hq_mass hq_m2 hq_m4
  have hae : (fun z : ℂ ↦ q z * Real.log (q z / quarticComplexPDF a c z)) =ᵐ[volume]
      fun z : ℂ ↦ q z * Real.log (q z) - q z * Real.log (quarticComplexPDF a c z) := by
    filter_upwards [hq_nonneg] with z hqz
    rcases eq_or_lt_of_le hqz with hq0 | hqpos
    · simp [← hq0]
    · rw [Real.log_div hqpos.ne' (quarticComplexPDF_pos a hc z).ne', mul_sub]
  rw [densityDiffEntropy_def, densityRelEntropy_def, integral_congr_ae hae,
    integral_sub hq_log hcross_int]
  linarith

/-- **Maximum-Entropy Optimality (Problem (26), )**:
Every non-negative integrable density `q : ℂ → ℝ` matching the normalization and second/fourth
moment constraints $\int q = 1$, $\int \|z\|^2 q = M_2(a,c)$, $\int \|z\|^4 q = M_4(a,c)$
satisfies $h(q) \le h(\rv{z})$. -/
theorem densityDiffEntropy_le_quarticDiffEntropy (a : ℝ) {c : ℝ} (hc : 0 < c) {q : ℂ → ℝ}
    (hq_nonneg : 0 ≤ᵐ[volume] q) (hq_int : Integrable q)
    (hq_log : Integrable (fun z : ℂ ↦ q z * Real.log (q z)))
    (hq_m2_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * q z))
    (hq_m4_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * q z))
    (hq_mass : ∫ z : ℂ, q z = 1)
    (hq_m2 : ∫ z : ℂ, ‖z‖ ^ 2 * q z = quarticMoment2 a c)
    (hq_m4 : ∫ z : ℂ, ‖z‖ ^ 4 * q z = quarticMoment4 a c) :
    densityDiffEntropy volume q ≤ quarticDiffEntropy a c := by
  have hZpos : 0 < quarticComplexPartition a c := quarticComplexPartition_pos a hc
  have hkl_int : Integrable (fun z : ℂ ↦ q z * Real.log (q z / quarticComplexPDF a c z)) := by
    have hae : (fun z : ℂ ↦ q z * Real.log (q z / quarticComplexPDF a c z)) =
        fun z : ℂ ↦ q z * Real.log (q z) - ((-Real.log (quarticComplexPartition a c)) * q z +
          a * (‖z‖ ^ 2 * q z) + (-c) * (‖z‖ ^ 4 * q z)) := by
      ext z
      by_cases hqz : q z = 0
      · simp [hqz]
      · rw [Real.log_div hqz (quarticComplexPDF_pos a hc z).ne', quarticComplexPDF_def,
          Real.log_mul (inv_pos.mpr hZpos).ne' (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]
        ring
    rw [hae]
    exact hq_log.sub (((hq_int.const_mul _).add (hq_m2_int.const_mul _)).add
      (hq_m4_int.const_mul _))
  have hkl_nn := densityRelEntropy_nonneg hq_nonneg
    (ae_of_all _ (quarticComplexPDF_nonneg a hc))
    (ae_of_all _ fun z h0 ↦ absurd h0 (quarticComplexPDF_pos a hc z).ne')
    hq_int (integrable_quarticComplexPDF a hc)
    (hq_mass.trans (integral_quarticComplexPDF a hc).symm) hkl_int
  have hgap := quarticDiffEntropy_sub_densityDiffEntropy_eq_relEntropy a hc hq_nonneg hq_int
    hq_log hq_m2_int hq_m4_int hq_mass hq_m2 hq_m4
  linarith

/-- **Maximum-Entropy Uniqueness (Problem (26), )**:
Under the moment constraints $\int q = 1$, $\int \|z\|^2 q = M_2(a,c)$,
$\int \|z\|^4 q = M_4(a,c)$, equality $h(q) = h(\rv{z})$ holds if and only if
$q = p_{\rv{z}}$ almost everywhere. -/
theorem densityDiffEntropy_eq_quarticDiffEntropy_iff (a : ℝ) {c : ℝ} (hc : 0 < c) {q : ℂ → ℝ}
    (hq_nonneg : 0 ≤ᵐ[volume] q) (hq_int : Integrable q)
    (hq_log : Integrable (fun z : ℂ ↦ q z * Real.log (q z)))
    (hq_m2_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * q z))
    (hq_m4_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * q z))
    (hq_mass : ∫ z : ℂ, q z = 1)
    (hq_m2 : ∫ z : ℂ, ‖z‖ ^ 2 * q z = quarticMoment2 a c)
    (hq_m4 : ∫ z : ℂ, ‖z‖ ^ 4 * q z = quarticMoment4 a c) :
    densityDiffEntropy volume q = quarticDiffEntropy a c ↔
      q =ᵐ[volume] quarticComplexPDF a c := by
  have hZpos : 0 < quarticComplexPartition a c := quarticComplexPartition_pos a hc
  have hkl_int : Integrable (fun z : ℂ ↦ q z * Real.log (q z / quarticComplexPDF a c z)) := by
    have hae : (fun z : ℂ ↦ q z * Real.log (q z / quarticComplexPDF a c z)) =
        fun z : ℂ ↦ q z * Real.log (q z) - ((-Real.log (quarticComplexPartition a c)) * q z +
          a * (‖z‖ ^ 2 * q z) + (-c) * (‖z‖ ^ 4 * q z)) := by
      ext z
      by_cases hqz : q z = 0
      · simp [hqz]
      · rw [Real.log_div hqz (quarticComplexPDF_pos a hc z).ne', quarticComplexPDF_def,
          Real.log_mul (inv_pos.mpr hZpos).ne' (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]
        ring
    rw [hae]
    exact hq_log.sub (((hq_int.const_mul _).add (hq_m2_int.const_mul _)).add
      (hq_m4_int.const_mul _))
  have hkl_iff := densityRelEntropy_eq_zero_iff hq_nonneg
    (ae_of_all _ (quarticComplexPDF_nonneg a hc))
    (ae_of_all _ fun z h0 ↦ absurd h0 (quarticComplexPDF_pos a hc z).ne')
    hq_int (integrable_quarticComplexPDF a hc)
    (hq_mass.trans (integral_quarticComplexPDF a hc).symm) hkl_int
  have hgap := quarticDiffEntropy_sub_densityDiffEntropy_eq_relEntropy a hc hq_nonneg hq_int
    hq_log hq_m2_int hq_m4_int hq_mass hq_m2 hq_m4
  rw [← hkl_iff]
  constructor
  · intro heq; linarith
  · intro h0; linarith

end Proposition2

/-! ### 4. Proposition 3: natural-parameter gradients, moment map, and pure-quartic kurtosis -/

section Proposition3

private lemma quarticRadialPartition_formula_eq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticRadialPartition a c =
      (Real.sqrt Real.pi / 2) * (Real.sqrt c)⁻¹ * Real.exp (a ^ 2 / (4 * c)) *
        (1 + erf (a / (2 * Real.sqrt c))) := by
  rw [quarticRadialPartition_eq a hc]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, div_eq_mul_inv,
    mul_inv]
  ring

/-- Partial derivative of $Z_1(a, c)$ with respect to $a$ (Appendix C eqs. (42a)–(42d),
):
$$\frac{\partial Z_1}{\partial a}(a, c) = Z_1(a, c) M_2(a, c).$$ -/
theorem hasDerivAt_quarticRadialPartition_left (a : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun a' : ℝ ↦ quarticRadialPartition a' c)
      (quarticRadialPartition a c * quarticMoment2 a c) a := by
  let k : ℝ := Real.sqrt Real.pi / 2 * (Real.sqrt c)⁻¹
  let d : ℝ := 2 * Real.sqrt c
  have hd_ne : d ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hc).ne'
  have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let f : ℝ → ℝ := fun a' ↦ k * Real.exp (a' ^ 2 / (4 * c)) * (1 + erf (a' / d))
  have hf_eq : (fun a' : ℝ ↦ quarticRadialPartition a' c) = f := by
    ext a'; exact quarticRadialPartition_formula_eq a' hc
  rw [hf_eq]
  have hexp_d : HasDerivAt (fun a' : ℝ ↦ Real.exp (a' ^ 2 / (4 * c)))
      ((a / (2 * c)) * Real.exp (a ^ 2 / (4 * c))) a := by
    have hpow : HasDerivAt (fun a' : ℝ ↦ a' ^ 2 / (4 * c)) (a / (2 * c)) a := by
      convert ((hasDerivAt_pow 2 a).div_const (4 * c)) using 1
      field_simp [hc.ne']; ring
    simpa [mul_comm] using hpow.exp
  have herf_d : HasDerivAt (fun a' : ℝ ↦ 1 + erf (a' / d))
      ((2 / Real.sqrt Real.pi) * Real.exp (-((a / d) ^ 2)) * (1 / d)) a := by
    have hlin : HasDerivAt (fun a' : ℝ ↦ a' / d) (1 / d) a :=
      (hasDerivAt_id a).div_const d
    have hcomp := (hasDerivAt_erf (a / d)).comp a hlin
    simpa using hcomp.const_add (1 : ℝ)
  have hprod := (hexp_d.const_mul k).mul herf_d
  refine hprod.congr_deriv ?_
  have hZ : quarticRadialPartition a c = f a := quarticRadialPartition_formula_eq a hc
  have hZ_ne : quarticRadialPartition a c ≠ 0 := (quarticRadialPartition_pos a hc).ne'
  rw [quarticMoment2_eq a hc, hZ]
  have hexp_simpl : Real.exp (a ^ 2 / (4 * c)) * Real.exp (-((a / d) ^ 2)) = 1 := by
    rw [← Real.exp_add]
    have hzero : a ^ 2 / (4 * c) + -((a / d) ^ 2) = 0 := by
      dsimp only [d]
      rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hcsq]
      field_simp [hc.ne']
      ring
    rw [hzero, Real.exp_zero]
  have hsecond : k * Real.exp (a ^ 2 / (4 * c)) *
      ((2 / Real.sqrt Real.pi) * Real.exp (-((a / d) ^ 2)) * (1 / d)) = 1 / (2 * c) := by
    dsimp only [k, d]
    calc (Real.sqrt Real.pi / 2 * (Real.sqrt c)⁻¹) * Real.exp (a ^ 2 / (4 * c)) *
          ((2 / Real.sqrt Real.pi) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2)) *
            (1 / (2 * Real.sqrt c)))
        = (Real.sqrt Real.pi / 2 * (2 / Real.sqrt Real.pi)) *
            ((Real.sqrt c)⁻¹ * (1 / (2 * Real.sqrt c))) *
            (Real.exp (a ^ 2 / (4 * c)) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2))) := by ring
      _ = 1 * (1 / (2 * (Real.sqrt c ^ 2))) * 1 := by
            rw [hexp_simpl]; field_simp [hpi, (Real.sqrt_pos.mpr hc).ne']
      _ = 1 / (2 * c) := by rw [hcsq]; ring
  have hfne : f a ≠ 0 := by rw [← hZ]; exact hZ_ne
  have hlhs : k * (a / (2 * c) * Real.exp (a ^ 2 / (4 * c))) * (1 + erf (a / d)) +
      k * Real.exp (a ^ 2 / (4 * c)) *
        ((2 / Real.sqrt Real.pi) * Real.exp (-((a / d) ^ 2)) * (1 / d)) =
      f a * (a / (2 * c)) + 1 / (2 * c) := by
    rw [← hsecond]; dsimp only [f]; ring
  rw [hlhs]
  field_simp [hc.ne', hfne]

/-- Partial derivative of $Z_1(a, c)$ with respect to $c$ (Appendix C eqs. (43a)–(43d),
):
$$\frac{\partial Z_1}{\partial c}(a, c) = -Z_1(a, c) M_4(a, c).$$ -/
theorem hasDerivAt_quarticRadialPartition_right (a : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c' : ℝ ↦ quarticRadialPartition a c')
      (-quarticRadialPartition a c * quarticMoment4 a c) c := by
  let g : ℝ → ℝ := fun c' ↦ (Real.sqrt Real.pi / 2) * (Real.sqrt c')⁻¹ *
      Real.exp (a ^ 2 / (4 * c')) * (1 + erf (a / (2 * Real.sqrt c')))
  have hcongr : (fun c' : ℝ ↦ quarticRadialPartition a c') =ᶠ[𝓝 c] g := by
    refine eventually_of_mem (isOpen_Ioi.mem_nhds hc) (fun c' hc' ↦ ?_)
    exact quarticRadialPartition_formula_eq a hc'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_ne : Real.sqrt c ≠ 0 := hsc_pos.ne'
  have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsc_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c :=
    Real.hasDerivAt_sqrt hc.ne'
  have hinv_sc : HasDerivAt (fun c' : ℝ ↦ (Real.sqrt c')⁻¹)
      (-(1 / (2 * Real.sqrt c)) / (Real.sqrt c) ^ 2) c :=
    hsc_d.inv hsc_ne
  have hexp_d : HasDerivAt (fun c' : ℝ ↦ Real.exp (a ^ 2 / (4 * c')))
      ((-(a ^ 2 / (4 * c ^ 2))) * Real.exp (a ^ 2 / (4 * c))) c := by
    have hdiv : HasDerivAt (fun c' : ℝ ↦ a ^ 2 / (4 * c')) (-(a ^ 2 / (4 * c ^ 2))) c := by
      have h4c : HasDerivAt (fun c' : ℝ ↦ 4 * c') 4 c := by
        simpa using (hasDerivAt_id c).const_mul 4
      have hdiv' := (hasDerivAt_const c (a ^ 2)).div h4c (mul_ne_zero four_ne_zero hc.ne')
      refine hdiv'.congr_deriv ?_
      field_simp [hc.ne']
      ring
    simpa [mul_comm] using hdiv.exp
  have herf_d : HasDerivAt (fun c' : ℝ ↦ 1 + erf (a / (2 * Real.sqrt c')))
      ((2 / Real.sqrt Real.pi) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2)) *
        (-(a * (2 * (1 / (2 * Real.sqrt c)))) / (2 * Real.sqrt c) ^ 2)) c := by
    have h2sc : HasDerivAt (fun c' : ℝ ↦ 2 * Real.sqrt c') (2 * (1 / (2 * Real.sqrt c))) c :=
      hsc_d.const_mul 2
    have harg : HasDerivAt (fun c' : ℝ ↦ a / (2 * Real.sqrt c'))
        (-(a * (2 * (1 / (2 * Real.sqrt c)))) / (2 * Real.sqrt c) ^ 2) c := by
      have harg' := (hasDerivAt_const c a).div h2sc (mul_ne_zero two_ne_zero hsc_ne)
      refine harg'.congr_deriv ?_
      simp
    simpa using ((hasDerivAt_erf (a / (2 * Real.sqrt c))).comp c harg).const_add (1 : ℝ)
  have hprod := ((hinv_sc.const_mul (Real.sqrt Real.pi / 2)).mul hexp_d).mul herf_d
  refine hprod.congr_deriv ?_
  have hZ : quarticRadialPartition a c = g c := quarticRadialPartition_formula_eq a hc
  have hZ_ne : g c ≠ 0 := by rw [← hZ]; exact (quarticRadialPartition_pos a hc).ne'
  rw [quarticMoment4_eq a hc, quarticMoment2_eq a hc, hZ]
  have hexp_simpl : Real.exp (a ^ 2 / (4 * c)) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2)) = 1 := by
    rw [← Real.exp_add]
    have hzero : a ^ 2 / (4 * c) + -((a / (2 * Real.sqrt c)) ^ 2) = 0 := by
      rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hcsq]
      field_simp [hc.ne']
      ring
    rw [hzero, Real.exp_zero]
  have hprod_erf : Real.sqrt Real.pi / 2 * (Real.sqrt c)⁻¹ * Real.exp (a ^ 2 / (4 * c)) *
      ((2 / Real.sqrt Real.pi) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2)) *
        (-(a * (2 * (1 / (2 * Real.sqrt c)))) / (2 * Real.sqrt c) ^ 2)) =
      -(a / (4 * c ^ 2)) := by
    calc Real.sqrt Real.pi / 2 * (Real.sqrt c)⁻¹ * Real.exp (a ^ 2 / (4 * c)) *
          ((2 / Real.sqrt Real.pi) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2)) *
            (-(a * (2 * (1 / (2 * Real.sqrt c)))) / (2 * Real.sqrt c) ^ 2))
        = (Real.sqrt Real.pi / 2 * (2 / Real.sqrt Real.pi)) *
            (Real.exp (a ^ 2 / (4 * c)) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2))) *
            ((Real.sqrt c)⁻¹ * (-(a * (2 * (1 / (2 * Real.sqrt c)))) /
              (2 * Real.sqrt c) ^ 2)) := by ring
      _ = 1 * 1 * (-(a / (4 * (Real.sqrt c ^ 2) ^ 2))) := by
            rw [hexp_simpl]
            have hsub : (Real.sqrt c)⁻¹ *
                (-(a * (2 * (1 / (2 * Real.sqrt c)))) / (2 * Real.sqrt c) ^ 2) =
                -(a / (4 * (Real.sqrt c ^ 2) ^ 2)) := by
              field_simp [hsc_ne]; ring
            rw [hsub]; field_simp [hpi]
      _ = -(a / (4 * c ^ 2)) := by rw [hcsq]; ring
  have hterm1 : (Real.sqrt Real.pi / 2 * (-(1 / (2 * Real.sqrt c)) / Real.sqrt c ^ 2) *
        Real.exp (a ^ 2 / (4 * c)) +
      Real.sqrt Real.pi / 2 * (Real.sqrt c)⁻¹ *
        (-(a ^ 2 / (4 * c ^ 2)) * Real.exp (a ^ 2 / (4 * c)))) *
      (1 + erf (a / (2 * Real.sqrt c))) =
      (-1 / (2 * c) - a ^ 2 / (4 * c ^ 2)) * g c := by
    have hcoeff1 : -(1 / (2 * Real.sqrt c)) / Real.sqrt c ^ 2 =
        -(1 / (2 * c)) * (Real.sqrt c)⁻¹ := by
      calc -(1 / (2 * Real.sqrt c)) / Real.sqrt c ^ 2
          = -(1 / (2 * Real.sqrt c ^ 2)) * (Real.sqrt c)⁻¹ := by field_simp [hsc_ne]
        _ = -(1 / (2 * c)) * (Real.sqrt c)⁻¹ := by rw [hcsq]
    rw [hcoeff1]; dsimp only [g]; ring
  change (Real.sqrt Real.pi / 2 * (-(1 / (2 * Real.sqrt c)) / Real.sqrt c ^ 2) *
        Real.exp (a ^ 2 / (4 * c)) +
      Real.sqrt Real.pi / 2 * (Real.sqrt c)⁻¹ *
        (-(a ^ 2 / (4 * c ^ 2)) * Real.exp (a ^ 2 / (4 * c)))) *
      (1 + erf (a / (2 * Real.sqrt c))) +
      Real.sqrt Real.pi / 2 * (Real.sqrt c)⁻¹ * Real.exp (a ^ 2 / (4 * c)) *
        ((2 / Real.sqrt Real.pi) * Real.exp (-((a / (2 * Real.sqrt c)) ^ 2)) *
          (-(a * (2 * (1 / (2 * Real.sqrt c)))) / (2 * Real.sqrt c) ^ 2)) =
      -g c * (1 / (2 * c) * (1 + a * (a / (2 * c) + 1 / (2 * c * g c))))
  rw [hterm1, hprod_erf]
  field_simp [hc.ne', hZ_ne]
  ring

/-- Partial derivative of $h(\rv{z})$ with respect to $a$ (Proposition 3 eq. (31), Appendix C
eqs. (41), (44)):
$$\frac{\partial h(\rv{z})}{\partial a} = \frac{M_4(a, c)}{2 Z_1(a, c)}.$$ -/
theorem hasDerivAt_quarticDiffEntropy_left (a : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun a' : ℝ ↦ quarticDiffEntropy a' c)
      (quarticMoment4 a c / (2 * quarticRadialPartition a c)) a := by
  let f : ℝ → ℝ := fun a' ↦ Real.log Real.pi + 1 / 2 +
      Real.log (quarticRadialPartition a' c) -
      a' / (4 * c * quarticRadialPartition a' c) - a' ^ 2 / (4 * c)
  have hf_eq : (fun a' : ℝ ↦ quarticDiffEntropy a' c) = f := by
    ext a'; exact quarticDiffEntropy_eq a' hc
  rw [hf_eq]
  have hZpos : 0 < quarticRadialPartition a c := quarticRadialPartition_pos a hc
  have hZd := hasDerivAt_quarticRadialPartition_left a hc
  have hlogd : HasDerivAt (fun a' : ℝ ↦ Real.log (quarticRadialPartition a' c))
      ((quarticRadialPartition a c * quarticMoment2 a c) / quarticRadialPartition a c) a :=
    hZd.log hZpos.ne'
  have hden_d : HasDerivAt (fun a' : ℝ ↦ 4 * c * quarticRadialPartition a' c)
      (4 * c * (quarticRadialPartition a c * quarticMoment2 a c)) a :=
    hZd.const_mul (4 * c)
  have hquot_d : HasDerivAt (fun a' : ℝ ↦ a' / (4 * c * quarticRadialPartition a' c))
      ((1 * (4 * c * quarticRadialPartition a c) -
          a * (4 * c * (quarticRadialPartition a c * quarticMoment2 a c))) /
        (4 * c * quarticRadialPartition a c) ^ 2) a :=
    (hasDerivAt_id a).div hden_d (mul_ne_zero (mul_ne_zero four_ne_zero hc.ne') hZpos.ne')
  have hsq_d : HasDerivAt (fun a' : ℝ ↦ a' ^ 2 / (4 * c)) (a / (2 * c)) a := by
    convert ((hasDerivAt_pow 2 a).div_const (4 * c)) using 1
    field_simp [hc.ne']; ring
  have hfull := (((hlogd.const_add (Real.log Real.pi + 1 / 2)).sub hquot_d).sub hsq_d)
  refine hfull.congr_deriv ?_
  rw [quarticMoment4_eq a hc, quarticMoment2_eq a hc]
  field_simp [hc.ne', hZpos.ne']
  ring

/-- Partial derivative of $h(\rv{z})$ with respect to $c$ (Proposition 3 eq. (31), Appendix C
eqs. (41), (45)):
$$\frac{\partial h(\rv{z})}{\partial c} = -\frac{1}{2c} - \frac{a M_4(a, c)}{4c Z_1(a, c)}.$$ -/
theorem hasDerivAt_quarticDiffEntropy_right (a : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c' : ℝ ↦ quarticDiffEntropy a c')
      (-1 / (2 * c) - a * quarticMoment4 a c / (4 * c * quarticRadialPartition a c)) c := by
  let g : ℝ → ℝ := fun c' ↦ Real.log Real.pi + 1 / 2 +
      Real.log (quarticRadialPartition a c') -
      a / (4 * c' * quarticRadialPartition a c') - a ^ 2 / (4 * c')
  have hg_eq : (fun c' : ℝ ↦ quarticDiffEntropy a c') =ᶠ[𝓝 c] g := by
    refine eventually_of_mem (isOpen_Ioi.mem_nhds hc) (fun c' hc' ↦ ?_)
    exact quarticDiffEntropy_eq a hc'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hg_eq
  have hZpos : 0 < quarticRadialPartition a c := quarticRadialPartition_pos a hc
  have hZd := hasDerivAt_quarticRadialPartition_right a hc
  have hlogd : HasDerivAt (fun c' : ℝ ↦ Real.log (quarticRadialPartition a c'))
      ((-quarticRadialPartition a c * quarticMoment4 a c) / quarticRadialPartition a c) c :=
    hZd.log hZpos.ne'
  have hden_d : HasDerivAt (fun c' : ℝ ↦ 4 * c' * quarticRadialPartition a c')
      ((4 * quarticRadialPartition a c +
        4 * c * (-quarticRadialPartition a c * quarticMoment4 a c))) c := by
    have h4c : HasDerivAt (fun c' : ℝ ↦ 4 * c') 4 c := by
      simpa using (hasDerivAt_id c).const_mul 4
    exact h4c.mul hZd
  have hquot_d : HasDerivAt (fun c' : ℝ ↦ a / (4 * c' * quarticRadialPartition a c'))
      (-(a * (4 * quarticRadialPartition a c +
          4 * c * (-quarticRadialPartition a c * quarticMoment4 a c))) /
        (4 * c * quarticRadialPartition a c) ^ 2) c := by
    have hq := (hasDerivAt_const c a).div hden_d
      (mul_ne_zero (mul_ne_zero four_ne_zero hc.ne') hZpos.ne')
    refine hq.congr_deriv ?_
    simp
  have h4c_d : HasDerivAt (fun c' : ℝ ↦ a ^ 2 / (4 * c'))
      (-(a ^ 2 * 4) / (4 * c) ^ 2) c := by
    have h4c : HasDerivAt (fun c' : ℝ ↦ 4 * c') 4 c := by
      simpa using (hasDerivAt_id c).const_mul 4
    have hq := (hasDerivAt_const c (a ^ 2)).div h4c (mul_ne_zero four_ne_zero hc.ne')
    refine hq.congr_deriv ?_
    simp
  have hfull := (((hlogd.const_add (Real.log Real.pi + 1 / 2)).sub hquot_d).sub h4c_d)
  refine hfull.congr_deriv ?_
  rw [quarticMoment4_eq a hc, quarticMoment2_eq a hc]
  field_simp [hc.ne', hZpos.ne']
  ring

/-- Natural-parameter gradient $\nabla_{\V{\theta}} h(\rv{z}) =
\left(\frac{\partial h(\rv{z})}{\partial a}, \frac{\partial h(\rv{z})}{\partial c}\right)$
(Section 4.2 eq. (31), ). -/
noncomputable def quarticEntropyGrad (a c : ℝ) : ℝ × ℝ :=
  (deriv (fun a' : ℝ ↦ quarticDiffEntropy a' c) a,
    deriv (fun c' : ℝ ↦ quarticDiffEntropy a c') c)
/-- Definitional unfolding of `quarticEntropyGrad`. -/
theorem quarticEntropyGrad_def (a c : ℝ) :
    quarticEntropyGrad a c =
      (deriv (fun a' : ℝ ↦ quarticDiffEntropy a' c) a,
        deriv (fun c' : ℝ ↦ quarticDiffEntropy a c') c) := by rfl
/-- **Proposition 3 (Natural-Parameter Gradient Formula, eq. (31), )**:
For all $a \in \mathbb{R}$ and $c > 0$,
$$\nabla_{\V{\theta}} h(\rv{z}) = \frac{1}{2c Z_1(a, c)}
  \left(c M_4(a, c),\; -Z_1(a, c) - \frac{1}{2} a M_4(a, c)\right).$$ -/
theorem quarticEntropyGrad_eq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticEntropyGrad a c =
      ((1 / (2 * c * quarticRadialPartition a c)) * (c * quarticMoment4 a c),
        (1 / (2 * c * quarticRadialPartition a c)) *
          (-quarticRadialPartition a c - (1 / 2) * a * quarticMoment4 a c)) := by
  have hcne : c ≠ 0 := hc.ne'
  have hZne : quarticRadialPartition a c ≠ 0 := (quarticRadialPartition_pos a hc).ne'
  rw [quarticEntropyGrad_def, (hasDerivAt_quarticDiffEntropy_left a hc).deriv,
    (hasDerivAt_quarticDiffEntropy_right a hc).deriv]
  ext
  · dsimp only; field_simp [hcne, hZne]
  · dsimp only; field_simp [hcne, hZne]; ring

/-- Forward moment map $\V{f}(\theta_1, \theta_2)$ mapping natural parameters $(a, c)$ to
second and fourth moments $(M_2, M_4)$ (Section 4.2 eq. (32)). -/
noncomputable def quarticMomentMap (θ : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / (2 * θ.2)) * (θ.1 + (quarticRadialPartition θ.1 θ.2)⁻¹),
    (1 / (2 * θ.2)) * (1 + (θ.1 / (2 * θ.2)) * (θ.1 + (quarticRadialPartition θ.1 θ.2)⁻¹)))
/-- Definitional unfolding of `quarticMomentMap`. -/
theorem quarticMomentMap_def (θ : ℝ × ℝ) :
    quarticMomentMap θ =
      ((1 / (2 * θ.2)) * (θ.1 + (quarticRadialPartition θ.1 θ.2)⁻¹),
        (1 / (2 * θ.2)) *
          (1 + (θ.1 / (2 * θ.2)) * (θ.1 + (quarticRadialPartition θ.1 θ.2)⁻¹))) := by rfl
/-- Exact agreement of `quarticMomentMap (a, c)` with `(quarticMoment2 a c, quarticMoment4 a c)`
for all $a \in \mathbb{R}$ and $c > 0$ (Section 4.2 eq. (32)). -/
theorem quarticMomentMap_eq_moments (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticMomentMap (a, c) = (quarticMoment2 a c, quarticMoment4 a c) := by
  rw [quarticMomentMap_def, quarticMoment4_eq a hc, quarticMoment2_eq' a hc]
  ext
  · dsimp only; simp only [one_div]
  · dsimp only; simp only [one_div]; ring
/-- Pure-quartic ($a = 0$) radial partition function: $Z_1(0, c) = \sqrt{\frac{\pi}{4c}}$. -/
theorem quarticRadialPartition_zero_left {c : ℝ} (hc : 0 < c) :
    quarticRadialPartition 0 c = Real.sqrt (Real.pi / (4 * c)) := by
  rw [quarticRadialPartition_eq 0 hc]
  simp
/-- Pure-quartic ($a = 0$) second moment: $M_2(0, c) = \frac{1}{\sqrt{\pi c}}$. -/
theorem quarticMoment2_zero_left {c : ℝ} (hc : 0 < c) :
    quarticMoment2 0 c = 1 / Real.sqrt (Real.pi * c) := by
  rw [quarticMoment2_eq 0 hc, quarticRadialPartition_zero_left hc, zero_div, zero_add]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt : 2 * c * Real.sqrt (Real.pi / (4 * c)) = Real.sqrt (Real.pi * c) := by
    rw [Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4,
      Real.sqrt_mul hpi.le]
    have hcsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    calc 2 * c * (Real.sqrt Real.pi / (2 * Real.sqrt c))
        = (2 * (Real.sqrt c * Real.sqrt c)) * (Real.sqrt Real.pi / (2 * Real.sqrt c)) := by
            rw [hcsq]
      _ = Real.sqrt Real.pi * Real.sqrt c := by
            field_simp [(Real.sqrt_pos.mpr hc).ne']
  rw [hsqrt]
/-- Pure-quartic ($a = 0$) fourth moment: $M_4(0, c) = \frac{1}{2c}$. -/
theorem quarticMoment4_zero_left {c : ℝ} (hc : 0 < c) :
    quarticMoment4 0 c = 1 / (2 * c) := by
  rw [quarticMoment4_eq 0 hc, zero_mul, add_zero, mul_one]
/-- **Pure-Quartic Threshold Kurtosis (Section 5.1, Figure 1)**:
For the pure-quartic distribution $p_{\rv{z}}(z) \propto \exp(-c\|z\|^4)$ ($a = 0$, $c > 0$),
the kurtosis $\kappa(0, c) = \frac{M_4(0, c)}{M_2(0, c)^2}$ equals $\frac{\pi}{2} \approx 1.5708$.
-/
theorem quarticKurtosis_zero_left {c : ℝ} (hc : 0 < c) :
    quarticMoment4 0 c / (quarticMoment2 0 c) ^ 2 = Real.pi / 2 := by
  rw [quarticMoment4_zero_left hc, quarticMoment2_zero_left hc, div_pow, one_pow,
    Real.sq_sqrt (mul_pos Real.pi_pos hc).le]
  field_simp [hc.ne', Real.pi_pos.ne']

end Proposition3

end Papers.arxiv_2604_26778
