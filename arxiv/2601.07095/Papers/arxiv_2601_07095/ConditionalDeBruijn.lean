module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Score-Based VAMP with Fisher-Information-Based Onsager Correction", arXiv:2601.07095 (v1),
   https://arxiv.org/abs/2601.07095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07095.DeBruijnImmse

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Conditional de Bruijn, I–MMSE, and Onsager Identities (`arXiv:2601.07095v1`)

Formalizes the unconditional and conditional-on-$Y$ $N$-dimensional Euclidean AWGN mutual
information, de Bruijn (`\eqref{eq:de_Bruijins}`), I–MMSE (`\eqref{eq:immse}`), and Onsager
consistency (`\eqref{eq:Onsager_correction}`) identities (Section III-C7,
`main.tex` lines 760–800) for Tadashi Wadayama and Takumi
Takahashi, *"Score-Based VAMP with Fisher-Information-Based Onsager Correction"*
(`arXiv:2601.07095v1`), strictly under standard Lean axioms (`0` megatheorems).

## Main declarations

- **Unconditional $N$-dimensional AWGN MI, de Bruijn, and I–MMSE**: `euclideanAwgnMI`,
  `euclideanAwgnMI_def`, `euclideanAwgnMI_apply`, `euclideanAwgnMmse`, `euclideanAwgnMmse_def`,
  `euclideanAwgnMmse_apply`, `hasDerivAt_euclideanAwgnMI_deBruijn`,
  `hasDerivAt_euclideanAwgnMI_immse`.
- **Conditional-on-$Y$ de Bruijn (`eq:de_Bruijins`), I–MMSE (`eq:immse`), and Onsager consistency
  (`eq:Onsager_correction`)**: `condEuclideanAwgnMI`, `condEuclideanAwgnMI_def`,
  `condEuclideanAwgnMI_apply`, `condEuclideanAwgnMmse`, `condEuclideanAwgnMmse_def`,
  `condEuclideanAwgnMmse_apply`, `hasDerivAt_condEuclideanAwgnMI_deBruijn`,
  `hasDerivAt_condEuclideanAwgnMI_immse`, `condEuclideanAwgnMI_deBruijn_immse_onsager`,
  `witness_condEuclideanAwgnMI_onsager`.

## Source correspondence

- `main.tex`:
  - Section III-C7 (`\eqref{eq:de_Bruijins}`–`\eqref{eq:Onsager_correction}`, lines 760–800):
    `euclideanAwgnMI`, `euclideanAwgnMmse`, `hasDerivAt_euclideanAwgnMI_deBruijn`,
    `hasDerivAt_euclideanAwgnMI_immse`, `condEuclideanAwgnMI`, `condEuclideanAwgnMmse`,
    `hasDerivAt_condEuclideanAwgnMI_deBruijn`, `hasDerivAt_condEuclideanAwgnMI_immse`,
    `condEuclideanAwgnMI_deBruijn_immse_onsager`, `witness_condEuclideanAwgnMI_onsager`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2601_07095

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Unconditional & Conditional-on-$Y$ AWGN MI, de Bruijn, I–MMSE, and Onsager -/

section ConditionalDeBruijnAndImmse

/-- Mutual information $I(X; X_{\mathrm{in}}) = h(p_{X_{\mathrm{in}}}) -
\frac{N}{2}\log(2\pi e v)$ of the $N$-dimensional Euclidean AWGN channel $X_{\mathrm{in}} = X + Z$,
$Z \sim \mathcal{N}(\bm{0}, v\bm{I}_N)$. -/
noncomputable def euclideanAwgnMI {N : ℕ} (μX : Measure (Euc N)) (v : ℝ) : ℝ :=
  shannonDiffEntropy (condSmoothedJointDensity μX (fun _ ↦ 1) v) -
    (N : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v)

theorem euclideanAwgnMI_def {N : ℕ} (μX : Measure (Euc N)) :
    euclideanAwgnMI μX = fun v ↦
      shannonDiffEntropy (condSmoothedJointDensity μX (fun _ ↦ 1) v) -
        (N : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v) := by rfl

@[simp, grind =]
theorem euclideanAwgnMI_apply {N : ℕ} (μX : Measure (Euc N)) (v : ℝ) :
    euclideanAwgnMI μX v = shannonDiffEntropy (condSmoothedJointDensity μX (fun _ ↦ 1) v) -
      (N : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v) := by rfl

/-- Minimum mean-squared error
$\mathrm{mmse}(v) = \mathbb{E}[\|X - \mathbb{E}[X \mid X_{\mathrm{in}}]\|^2]$ of the
$N$-dimensional Euclidean AWGN channel $X_{\mathrm{in}} = X + Z$. -/
noncomputable def euclideanAwgnMmse {N : ℕ} (μX : Measure (Euc N)) (v : ℝ) : ℝ :=
  ∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) v
      (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) v) (x + z))‖ ^ 2 *
    isotropicGaussianPDF v z) ∂μX

theorem euclideanAwgnMmse_def {N : ℕ} (μX : Measure (Euc N)) :
    euclideanAwgnMmse μX = fun v ↦ ∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) v
        (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) v) (x + z))‖ ^ 2 *
      isotropicGaussianPDF v z) ∂μX := by rfl

@[simp, grind =]
theorem euclideanAwgnMmse_apply {N : ℕ} (μX : Measure (Euc N)) (v : ℝ) :
    euclideanAwgnMmse μX v = ∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) v
        (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) v) (x + z))‖ ^ 2 *
      isotropicGaussianPDF v z) ∂μX := by rfl

/-- Unconditional $N$-dimensional Euclidean de Bruijn identity:
`d/dv I(X; X_in) = (1/2) J(p_{v}) - N / (2v)`. -/
theorem hasDerivAt_euclideanAwgnMI_deBruijn {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (euclideanAwgnMI μX)
      ((1 / 2 : ℝ) * densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) v) -
        (N : ℝ) / (2 * v)) v := by
  rw [euclideanAwgnMI_def]
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Real.exp 1 * s)
      (2 * Real.pi * Real.exp 1) v := by
    simpa only [mul_one] using (hasDerivAt_id' v).const_mul (2 * Real.pi * Real.exp 1)
  have hd_log : HasDerivAt (fun s : ℝ ↦ (N : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * s))
      ((N : ℝ) / (2 * v)) v := by
    refine ((hd_lin.log (mul_pos hc hv).ne').const_mul ((N : ℝ) / 2)).congr_deriv ?_
    field_simp [hc.ne', hv.ne']
  exact (hasDerivAt_shannonDiffEntropy_condSmoothed_one μX hm2 hv).sub hd_log

/-- Unconditional $N$-dimensional Euclidean I–MMSE identity:
`d/dv I(X; X_in) = -(2 v^2)⁻¹ * mmse(v)`. -/
theorem hasDerivAt_euclideanAwgnMI_immse {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (euclideanAwgnMI μX) (-(2 * v ^ 2)⁻¹ * euclideanAwgnMmse μX v) v := by
  refine (hasDerivAt_euclideanAwgnMI_deBruijn μX hm2 hv).congr_deriv ?_
  rw [euclideanAwgnMmse_apply, mmse_condSmoothed_eq μX hv]
  field_simp [hv.ne']; ring

/-- Conditional-on-$Y$ AWGN mutual information $I(X; X_{\mathrm{in}} \mid Y) =
\int I(X; X_{\mathrm{in}} \mid Y = y) p_Y(y)\,\mathrm{d}y$. -/
noncomputable def condEuclideanAwgnMI {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (pY : Euc M → ℝ) (v : ℝ) : ℝ :=
  ∫ y, euclideanAwgnMI (μXGivenY y) v * pY y

theorem condEuclideanAwgnMI_def {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (pY : Euc M → ℝ) :
    condEuclideanAwgnMI μXGivenY pY = fun v ↦ ∫ y, euclideanAwgnMI (μXGivenY y) v * pY y := by rfl

@[simp, grind =]
theorem condEuclideanAwgnMI_apply {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (pY : Euc M → ℝ) (v : ℝ) :
    condEuclideanAwgnMI μXGivenY pY v = ∫ y, euclideanAwgnMI (μXGivenY y) v * pY y := by rfl

/-- Conditional-on-$Y$ AWGN minimum mean-squared error
$\mathrm{mmse}(v) = \mathbb{E}[\|X - \mathbb{E}[X \mid X_{\mathrm{in}}, Y]\|^2]$. -/
noncomputable def condEuclideanAwgnMmse {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (pY : Euc M → ℝ) (v : ℝ) : ℝ :=
  ∫ y, (∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) v
      (condScoreFn (condSmoothedSliceDensity μXGivenY v) (x + z) y)‖ ^ 2 *
    isotropicGaussianPDF v z) ∂(μXGivenY y)) * pY y

theorem condEuclideanAwgnMmse_def {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (pY : Euc M → ℝ) :
    condEuclideanAwgnMmse μXGivenY pY = fun v ↦ ∫ y, (∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) v
        (condScoreFn (condSmoothedSliceDensity μXGivenY v) (x + z) y)‖ ^ 2 *
      isotropicGaussianPDF v z) ∂(μXGivenY y)) * pY y := by rfl

@[simp, grind =]
theorem condEuclideanAwgnMmse_apply {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (pY : Euc M → ℝ) (v : ℝ) :
    condEuclideanAwgnMmse μXGivenY pY v = ∫ y, (∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) v
        (condScoreFn (condSmoothedSliceDensity μXGivenY v) (x + z) y)‖ ^ 2 *
      isotropicGaussianPDF v z) ∂(μXGivenY y)) * pY y := by rfl

private lemma dbSmoothed_secondMoment_eq {N : ℕ} (μX : Measure (Euc N)) [IsProbabilityMeasure μX]
    (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX) {v : ℝ} (hv : 0 < v) :
    ∫ u : Euc N, ‖u‖ ^ 2 * condSmoothedJointDensity μX (fun _ ↦ 1) v u =
      (∫ x : Euc N, ‖x‖ ^ 2 ∂μX) + (N : ℝ) * v := by
  have hprod : Integrable (fun q : Euc N × Euc N ↦
      ‖q.1‖ ^ 2 * gaussKernel N v q.1 q.2) (volume.prod μX) := by
    have hm : Continuous (fun q : Euc N × Euc N ↦ ‖q.1‖ ^ 2 * gaussKernel N v q.1 q.2) :=
      (continuous_fst.norm.pow 2).mul (dbContinuous_gaussKernel_uncurry v)
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun u ↦
      (dbIntegrable_gaussKernel μX hv u).const_mul (‖u‖ ^ 2), ?_⟩
    refine (dbIntegrable_norm_sq_mul_smoothed μX hm2 hv).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hnn : ∀ x, ‖‖u‖ ^ 2 * gaussKernel N v u x‖ = ‖u‖ ^ 2 * gaussKernel N v u x := fun x ↦
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_nonneg v u x))
    simp_rw [hnn, integral_const_mul]
    have hsm : condSmoothedJointDensity μX (fun _ ↦ 1) v u =
        ∫ x, gaussKernel N v u x ∂μX := by simp [condSmoothedJointDensity_apply]
    rw [hsm]
  rw [show (fun u : Euc N ↦ ‖u‖ ^ 2 * condSmoothedJointDensity μX (fun _ ↦ 1) v u) =
      fun u ↦ ∫ x, ‖u‖ ^ 2 * gaussKernel N v u x ∂μX from funext fun u ↦ by
        simp [condSmoothedJointDensity_apply, integral_const_mul],
    integral_integral_swap hprod]
  have hinner : ∀ x : Euc N, ∫ u, ‖u‖ ^ 2 * gaussKernel N v u x = ‖x‖ ^ 2 + (N : ℝ) * v := by
    intro x
    have hi_norm : Integrable (fun z : Euc N ↦ ‖z‖ * isotropicGaussianPDF v z) volume := by
      refine ((integrable_isotropicGaussianPDF v).add
        (integrable_norm_sq_mul_isotropicGaussianPDF v)).mono'
        (continuous_norm.mul (contDiff_isotropicGaussianPDF (E := Euc N) v (k := 0)).continuous
          ).measurable.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (isotropicGaussianPDF_nonneg v z))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖z‖ - 1 / 2), isotropicGaussianPDF_nonneg v z]
    have hi_vec : Integrable (fun z : Euc N ↦ isotropicGaussianPDF v z • z) volume :=
      hi_norm.mono'
        ((contDiff_isotropicGaussianPDF (E := Euc N) v (k := 0)).continuous.smul
          continuous_id).measurable.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [norm_smul, Real.norm_of_nonneg (isotropicGaussianPDF_nonneg v z), mul_comm])
    have hi1 : Integrable (fun z : Euc N ↦ ‖z‖ ^ 2 * isotropicGaussianPDF v z) volume :=
      integrable_norm_sq_mul_isotropicGaussianPDF v
    have hi2 : Integrable (fun z : Euc N ↦ 2 * ⟪x, isotropicGaussianPDF v z • z⟫) volume :=
      (hi_vec.const_inner (𝕜 := ℝ) x).const_mul 2
    have hi3 : Integrable (fun z : Euc N ↦ ‖x‖ ^ 2 * isotropicGaussianPDF v z) volume :=
      (integrable_isotropicGaussianPDF v).const_mul (‖x‖ ^ 2)
    have h12 : (∫ z : Euc N, ‖z‖ ^ 2 * isotropicGaussianPDF v z +
        2 * ⟪x, isotropicGaussianPDF v z • z⟫) =
        (∫ z : Euc N, ‖z‖ ^ 2 * isotropicGaussianPDF v z) +
          ∫ z : Euc N, 2 * ⟪x, isotropicGaussianPDF v z • z⟫ :=
      integral_add hi1 hi2
    have h123 : (∫ z : Euc N, (‖z‖ ^ 2 * isotropicGaussianPDF v z +
        2 * ⟪x, isotropicGaussianPDF v z • z⟫) +
        ‖x‖ ^ 2 * isotropicGaussianPDF v z) =
        (∫ z : Euc N, ‖z‖ ^ 2 * isotropicGaussianPDF v z +
          2 * ⟪x, isotropicGaussianPDF v z • z⟫) +
          ∫ z : Euc N, ‖x‖ ^ 2 * isotropicGaussianPDF v z :=
      integral_add (hi1.add hi2) hi3
    rw [show (fun u : Euc N ↦ ‖u‖ ^ 2 * gaussKernel N v u x) =
        fun u ↦ (‖u - x‖ ^ 2 * isotropicGaussianPDF v (u - x) +
          2 * ⟪x, isotropicGaussianPDF v (u - x) • (u - x)⟫) +
          ‖x‖ ^ 2 * isotropicGaussianPDF v (u - x) from funext fun u ↦ by
        rw [gaussKernel_apply, real_inner_smul_right, show ‖u‖ ^ 2 = ‖(u - x) + x‖ ^ 2 by
          rw [sub_add_cancel], norm_add_sq_real, real_inner_comm (u - x) x]; ring,
      integral_sub_right_eq_self (fun z : Euc N ↦ (‖z‖ ^ 2 * isotropicGaussianPDF v z +
        2 * ⟪x, isotropicGaussianPDF v z • z⟫) + ‖x‖ ^ 2 * isotropicGaussianPDF v z) x,
      h123, h12, integral_const_mul, integral_const_mul, integral_inner hi_vec x,
      ← densityFirstMoment_def, densityFirstMoment_isotropicGaussianPDF, inner_zero_right,
      mul_zero, add_zero, ← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF hv,
      finrank_euclideanSpace, Fintype.card_fin, integral_isotropicGaussianPDF hv, mul_one,
      add_comm]
  simp_rw [hinner]
  rw [integral_add hm2 (integrable_const ((N : ℝ) * v)), integral_const, probReal_univ, one_smul]

private lemma dbAbs_shannonDiffEntropy_le_linear {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v₁ v₂ v : ℝ} (hv₁ : 0 < v₁) (h1 : v₁ ≤ v) (h2 : v ≤ v₂) :
    |shannonDiffEntropy (condSmoothedJointDensity μX (fun _ ↦ 1) v)| ≤
      (|Real.log ((2 * Real.pi * v₁) ^ (-(N : ℝ) / 2))| +
        |Real.log ((2 * Real.pi * v₂) ^ (-(N : ℝ) / 2))| + (N : ℝ) * v₂ / v₁) +
        (2 / v₁) * (∫ x : Euc N, ‖x‖ ^ 2 ∂μX) := by
  have hv := hv₁.trans_le h1
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) v
  have hp := isProbabilityDensity_condSmoothedJointDensity_one μX hv
  set c₁ := |Real.log ((2 * Real.pi * v₁) ^ (-(N : ℝ) / 2))|
  set c₂ := |Real.log ((2 * Real.pi * v₂) ^ (-(N : ℝ) / 2))|
  set m₂ := ∫ x : Euc N, ‖x‖ ^ 2 ∂μX
  have hm2_nn : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_rhs : Integrable (fun u : Euc N ↦
      (c₁ + c₂ + m₂ / v₁) * p u + (v₁⁻¹) * (‖u‖ ^ 2 * p u)) volume :=
    (hp.integrable.const_mul _).add ((dbIntegrable_norm_sq_mul_smoothed μX hm2 hv).const_mul _)
  rw [shannonDiffEntropy_def, abs_neg]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_mul_log_condSmoothedJointDensity_one μX hm2 hv).abs hint_rhs fun u ↦ ?_).trans ?_)
  · dsimp only [Pi.add_apply]
    have hp_pos := condSmoothedJointDensity_one_pos μX hv u
    rw [abs_mul, abs_of_nonneg hp_pos.le]
    have hlog := dbAbs_log_smoothed_le_linear μX hm2 hv₁ h1 h2 u
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    exact hmul.trans_eq (by dsimp only [c₁, c₂, m₂]; ring)
  · rw [integral_add (hp.integrable.const_mul _)
      ((dbIntegrable_norm_sq_mul_smoothed μX hm2 hv).const_mul _),
      integral_const_mul, integral_const_mul, hp.integral_eq_one,
      dbSmoothed_secondMoment_eq μX hm2 hv, mul_one]
    have hnv : (N : ℝ) * v ≤ (N : ℝ) * v₂ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have hdiv : (N : ℝ) * v / v₁ ≤ (N : ℝ) * v₂ / v₁ := div_le_div_of_nonneg_right hnv hv₁.le
    linarith [show (c₁ + c₂ + m₂ / v₁) + v₁⁻¹ * (m₂ + (N : ℝ) * v) =
      (c₁ + c₂ + (N : ℝ) * v / v₁) + (2 / v₁) * m₂ by field_simp [hv₁.ne']; ring]

private lemma dbCond_meas_helpers {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (hμ_meas : Measurable μXGivenY) (hμ : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {v : ℝ} (hv : 0 < v) :
    AEStronglyMeasurable (fun y ↦ shannonDiffEntropy
      (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v)) volume ∧
    AEStronglyMeasurable (fun y ↦ densityFisherInfo
      (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v)) volume := by
  let κ : Kernel (Euc M × Euc N) (Euc N) :=
    ⟨fun q ↦ μXGivenY q.1, hμ_meas.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun q ↦ hμ q.1⟩
  have hgk_sm : StronglyMeasurable (fun q : (Euc M × Euc N) × Euc N ↦
      gaussKernel N v q.1.2 q.2) :=
    ((dbContinuous_gaussKernel_uncurry v).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).stronglyMeasurable
  have hp_sm : StronglyMeasurable (fun q : Euc M × Euc N ↦
      condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v q.2) := by
    have heq : (fun q : Euc M × Euc N ↦
        condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v q.2) =
        fun q ↦ ∫ x, gaussKernel N v q.2 x ∂(κ q) := by
      ext q; simp [condSmoothedJointDensity_apply, κ]
    rw [heq]; exact hgk_sm.integral_kernel_prod_right' (κ := κ)
  have hgrad_vec_sm : StronglyMeasurable (fun q : (Euc M × Euc N) × Euc N ↦
      gradient (fun z ↦ gaussKernel N v z q.2) q.1.2) := by
    have heq : (fun q : (Euc M × Euc N) × Euc N ↦
        gradient (fun z ↦ gaussKernel N v z q.2) q.1.2) =
        fun q ↦ -(v⁻¹ • gaussKernel N v q.1.2 q.2) • (q.1.2 - q.2) := by
      ext q
      rw [(hasGradientAt_gaussKernel hv q.1.2 q.2).gradient]
      simp [div_eq_inv_mul]
    rw [heq]
    exact ((hgk_sm.const_mul v⁻¹).neg).smul
      ((continuous_snd.comp continuous_fst).sub continuous_snd).stronglyMeasurable
  have hgrad_sm : StronglyMeasurable (fun q : Euc M × Euc N ↦
      gradient (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v) q.2) := by
    have heq : (fun q : Euc M × Euc N ↦
        gradient (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v) q.2) =
        fun q ↦ ∫ x, gradient (fun z ↦ gaussKernel N v z x) q.2 ∂(κ q) := by
      funext q
      let _ := hμ q.1
      exact (dbHasGrad_smoothed_one (μXGivenY q.1) hv q.2).gradient
    rw [heq]; exact hgrad_vec_sm.integral_kernel_prod_right' (κ := κ)
  have hscore_sm : StronglyMeasurable (fun q : Euc M × Euc N ↦
      scoreFn (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v) q.2) := by
    have heq : (fun q : Euc M × Euc N ↦
        scoreFn (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v) q.2) =
        fun q ↦ (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v q.2)⁻¹ •
          gradient (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v) q.2 := by
      funext q
      let _ := hμ q.1
      exact scoreFn_eq_inv_smul_gradient
        (dbHasGrad_smoothed_one (μXGivenY q.1) hv q.2).differentiableAt
        (condSmoothedJointDensity_one_pos (μXGivenY q.1) hv q.2)
    rw [heq]; exact hp_sm.measurable.inv.stronglyMeasurable.smul hgrad_sm
  have hEnt_sm : StronglyMeasurable (fun y : Euc M ↦ shannonDiffEntropy
      (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v)) := by
    have hlog_sm : StronglyMeasurable (fun q : Euc M × Euc N ↦
        Real.log (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v q.2)) :=
      (Real.measurable_log.comp hp_sm.measurable).stronglyMeasurable
    have hprod_sm : StronglyMeasurable (fun q : Euc M × Euc N ↦
        condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v q.2 *
          Real.log (condSmoothedJointDensity (μXGivenY q.1) (fun _ ↦ 1) v q.2)) :=
      hp_sm.mul hlog_sm
    have hint_sm := hprod_sm.integral_prod_right' (ν := volume)
    have heq : (fun y : Euc M ↦ shannonDiffEntropy
        (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v)) =
        -fun y : Euc M ↦ ∫ u : Euc N,
          condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v u *
            Real.log (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v u) := by
      funext y; exact shannonDiffEntropy_def _
    rw [heq]
    exact hint_sm.neg
  have hFish_sm : StronglyMeasurable (fun y : Euc M ↦ densityFisherInfo
      (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v)) := by
    have heq : (fun y : Euc M ↦ densityFisherInfo
        (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v)) =
        fun y ↦ ∫ u : Euc N,
          ‖scoreFn (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) u‖ ^ 2 *
            condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v u := by
      ext y; exact densityFisherInfo_eq_integral_norm_scoreFn_sq _
    rw [heq]
    exact ((hscore_sm.norm.pow 2).mul hp_sm).integral_prod_right' (ν := volume)
  exact ⟨hEnt_sm.aestronglyMeasurable, hFish_sm.aestronglyMeasurable⟩

private lemma dbIntegrable_condFisherInfo_mul {N M : ℕ} (μXGivenY : Euc M → Measure (Euc N))
    (hμ_meas : Measurable μXGivenY) (hμ : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {pY : Euc M → ℝ} (hpY : IsProbabilityDensity pY) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y ↦
      densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) * pY y) volume := by
  have hFish_sm := (dbCond_meas_helpers μXGivenY hμ_meas hμ hv).2
  refine (hpY.integrable.const_mul ((N : ℝ) / v)).mono'
    (hFish_sm.mul hpY.integrable.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  let _ := hμ y
  have hnn : 0 ≤ densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) :=
    fisherInfo_nonneg fun u ↦ (condSmoothedJointDensity_one_pos (μXGivenY y) hv u).le
  rw [Real.norm_of_nonneg (mul_nonneg hnn (hpY.nonneg y))]
  exact mul_le_mul_of_nonneg_right (densityFisherInfo_condSmoothed_le (μXGivenY y) hv)
    (hpY.nonneg y)

/-- Conditional-on-$Y$ $N$-dimensional Euclidean de Bruijn identity (`\eqref{eq:de_Bruijins}`):
for a measurable conditional prior family `μXGivenY`, observation density `pY`, finite expected
second moment `hm2_int`, and `v > 0`,
`d/dv I(X; X_in | Y) = (1/2) J_{X_in | Y} - N / (2v)`. -/
theorem hasDerivAt_condEuclideanAwgnMI_deBruijn {N M : ℕ}
    (μXGivenY : Euc M → Measure (Euc N)) (hμ_meas : Measurable μXGivenY)
    (hμ : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {pY : Euc M → ℝ} (hpY : IsProbabilityDensity pY)
    (hm2_slice : ∀ y, Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) (μXGivenY y))
    (hm2_int : Integrable (fun y ↦ (∫ x : Euc N, ‖x‖ ^ 2 ∂(μXGivenY y)) * pY y) volume)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (condEuclideanAwgnMI μXGivenY pY)
      ((1 / 2 : ℝ) * condFisherInfo (condSmoothedSliceDensity μXGivenY v) pY -
        (N : ℝ) / (2 * v)) v := by
  let v₁ := v / 2; let v₂ := 2 * v
  have hv₁ : 0 < v₁ := by positivity
  have hv₂ : 0 < v₂ := by positivity
  have hs_nhds := Icc_mem_nhds (by dsimp [v₁]; linarith : v₁ < v)
    (by dsimp [v₂]; linarith : v < v₂)
  set F : ℝ → Euc M → ℝ := fun s y ↦ euclideanAwgnMI (μXGivenY y) s * pY y
  set F' : ℝ → Euc M → ℝ := fun s y ↦
    ((1 / 2 : ℝ) * densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) s) -
      (N : ℝ) / (2 * s)) * pY y
  have hpY_meas : AEStronglyMeasurable pY volume := hpY.integrable.aestronglyMeasurable
  have hm_F : ∀ᶠ s in nhds v, AEStronglyMeasurable (F s) volume := by
    filter_upwards [Ioi_mem_nhds hv] with s hs
    have hE := (dbCond_meas_helpers μXGivenY hμ_meas hμ hs).1
    exact ((hE.sub aestronglyMeasurable_const).mul hpY_meas).congr (ae_of_all _ fun y ↦ by
      dsimp only [Pi.mul_apply, Pi.sub_apply, F]
      rw [euclideanAwgnMI_apply])
  have hFish_sm := (dbCond_meas_helpers μXGivenY hμ_meas hμ hv).2
  have hF'_meas : AEStronglyMeasurable (F' v) volume :=
    (((hFish_sm.const_mul (1 / 2 : ℝ)).sub aestronglyMeasurable_const).mul hpY_meas).congr
      (ae_of_all _ fun y ↦ rfl)
  have hF_int : Integrable (F v) volume := by
    set C0 : ℝ := |Real.log ((2 * Real.pi * v) ^ (-(N : ℝ) / 2))| +
      |Real.log ((2 * Real.pi * v) ^ (-(N : ℝ) / 2))| + (N : ℝ) * v / v +
      |(N : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v)|
    have hdom_int : Integrable (fun y : Euc M ↦
        C0 * pY y + (2 / v) * ((∫ x : Euc N, ‖x‖ ^ 2 ∂(μXGivenY y)) * pY y)) volume :=
      (hpY.integrable.const_mul C0).add (hm2_int.const_mul (2 / v))
    refine hdom_int.mono' hm_F.self_of_nhds (ae_of_all _ fun y ↦ ?_)
    let _ := hμ y
    have hbd := dbAbs_shannonDiffEntropy_le_linear (μXGivenY y) (hm2_slice y) hv le_rfl le_rfl
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpY.nonneg y)]
    have hle : |euclideanAwgnMI (μXGivenY y) v| ≤
        C0 + (2 / v) * (∫ x : Euc N, ‖x‖ ^ 2 ∂(μXGivenY y)) := by
      rw [euclideanAwgnMI_apply]
      have htri := abs_sub
        (shannonDiffEntropy (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v))
        ((N : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v))
      dsimp only [C0]; linarith
    exact (mul_le_mul_of_nonneg_right hle (hpY.nonneg y)).trans_eq (by ring)
  have hdom : ∀ y : Euc M, ∀ s : ℝ, s ∈ Set.Icc v₁ v₂ →
      ‖F' s y‖ ≤ ((N : ℝ) / v₁) * pY y := fun y s hs ↦ by
    have hs_pos : 0 < s := hv₁.trans_le hs.1
    let _ := hμ y
    have hJ_nn : 0 ≤ densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) s) :=
      fisherInfo_nonneg fun u ↦ (condSmoothedJointDensity_one_pos (μXGivenY y) hs_pos u).le
    have hJ_le : densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) s) ≤
        (N : ℝ) / s := densityFisherInfo_condSmoothed_le (μXGivenY y) hs_pos
    have hns : (N : ℝ) / s ≤ (N : ℝ) / v₁ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hv₁ hs.1
    have habs : |(1 / 2 : ℝ) *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) s) -
          (N : ℝ) / (2 * s)| ≤ (N : ℝ) / v₁ := by
      have hns2 : (N : ℝ) / (2 * s) ≤ (N : ℝ) / v₁ := by
        linarith [show (N : ℝ) / (2 * s) = (1 / 2 : ℝ) * ((N : ℝ) / s) by ring,
          show (0 : ℝ) ≤ (N : ℝ) / s by positivity]
      have hJ_half_nn : 0 ≤ (1 / 2 : ℝ) *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) s) := by positivity
      have h1 : -((N : ℝ) / v₁) ≤ (1 / 2 : ℝ) *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) s) -
          (N : ℝ) / (2 * s) := by linarith
      have h2 : (1 / 2 : ℝ) *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) s) -
          (N : ℝ) / (2 * s) ≤ (N : ℝ) / v₁ := by
        have hpos2 : 0 ≤ (N : ℝ) / (2 * s) := by positivity
        linarith
      exact abs_le.mpr ⟨h1, h2⟩
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpY.nonneg y)]
    exact mul_le_mul_of_nonneg_right habs (hpY.nonneg y)
  have hderiv : ∀ y : Euc M, ∀ s : ℝ, s ∈ Set.Icc v₁ v₂ →
      HasDerivAt (fun r ↦ F r y) (F' s y) s := fun y s hs ↦ by
    let _ := hμ y
    exact ((hasDerivAt_euclideanAwgnMI_deBruijn (μXGivenY y) (hm2_slice y)
      (hv₁.trans_le hs.1)).mul_const (pY y))
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hm_F hF_int
    hF'_meas (ae_of_all _ hdom) (hpY.integrable.const_mul ((N : ℝ) / v₁))
    (ae_of_all _ hderiv)).2
  rw [show (fun s ↦ ∫ y, F s y) = condEuclideanAwgnMI μXGivenY pY from funext fun s ↦ by
    simp [F, condEuclideanAwgnMI_apply]] at hd_int
  refine hd_int.congr_deriv ?_
  have hJ_int := dbIntegrable_condFisherInfo_mul μXGivenY hμ_meas hμ hpY hv
  have hslice_fn : ∀ y, (fun u ↦ condSmoothedSliceDensity μXGivenY v u y) =
      condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v :=
    fun y ↦ funext fun u ↦ condSmoothedSliceDensity_apply μXGivenY v u y
  have hJ_eq : condFisherInfo (condSmoothedSliceDensity μXGivenY v) pY =
      ∫ y, densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) * pY y := by
    rw [condFisherInfo_apply]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hslice_fn y])
  dsimp only [F']
  rw [show (fun y ↦ ((1 / 2 : ℝ) *
      densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) -
      (N : ℝ) / (2 * v)) * pY y) = fun y ↦
      (1 / 2 : ℝ) * (densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) *
        pY y) - ((N : ℝ) / (2 * v)) * pY y from funext fun _ ↦ by ring,
    integral_sub (hJ_int.const_mul (1 / 2 : ℝ)) (hpY.integrable.const_mul ((N : ℝ) / (2 * v))),
    integral_const_mul, integral_const_mul, hpY.integral_eq_one, mul_one, hJ_eq]

/-- Conditional-on-$Y$ $N$-dimensional Euclidean I–MMSE identity (`\eqref{eq:immse}`):
`d/dv I(X; X_in | Y) = -(2 v^2)⁻¹ * mmse(v)`. -/
theorem hasDerivAt_condEuclideanAwgnMI_immse {N M : ℕ}
    (μXGivenY : Euc M → Measure (Euc N)) (hμ_meas : Measurable μXGivenY)
    (hμ : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {pY : Euc M → ℝ} (hpY : IsProbabilityDensity pY)
    (hm2_slice : ∀ y, Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) (μXGivenY y))
    (hm2_int : Integrable (fun y ↦ (∫ x : Euc N, ‖x‖ ^ 2 ∂(μXGivenY y)) * pY y) volume)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (condEuclideanAwgnMI μXGivenY pY)
      (-(2 * v ^ 2)⁻¹ * condEuclideanAwgnMmse μXGivenY pY v) v := by
  have hJ_int := dbIntegrable_condFisherInfo_mul μXGivenY hμ_meas hμ hpY hv
  have hmmse_eq : condEuclideanAwgnMmse μXGivenY pY v =
      (N : ℝ) * v - v ^ 2 * condFisherInfo (condSmoothedSliceDensity μXGivenY v) pY := by
    have hslice_fn : ∀ y, (fun u ↦ condSmoothedSliceDensity μXGivenY v u y) =
        condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v :=
      fun y ↦ funext fun u ↦ condSmoothedSliceDensity_apply μXGivenY v u y
    have hJ_eq : condFisherInfo (condSmoothedSliceDensity μXGivenY v) pY =
        ∫ y, densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) * pY y := by
      rw [condFisherInfo_apply]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hslice_fn y])
    have hslice : ∀ y, (∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) v
        (condScoreFn (condSmoothedSliceDensity μXGivenY v) (x + z) y)‖ ^ 2 *
        isotropicGaussianPDF v z) ∂(μXGivenY y)) =
        (N : ℝ) * v - v ^ 2 *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) := fun y ↦ by
      let _ := hμ y
      have hscore : ∀ u, condScoreFn (condSmoothedSliceDensity μXGivenY v) u y =
          scoreFn (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) u :=
        fun u ↦ by rw [condScoreFn_apply, hslice_fn y]
      simp_rw [hscore]
      exact mmse_condSmoothed_eq (μXGivenY y) hv
    rw [condEuclideanAwgnMmse_apply]
    simp_rw [hslice]
    rw [show (fun y ↦ ((N : ℝ) * v - v ^ 2 *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v)) * pY y) =
        fun y ↦ ((N : ℝ) * v) * pY y - v ^ 2 *
          (densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) v) * pY y)
        from funext fun _ ↦ by ring,
      integral_sub (hpY.integrable.const_mul ((N : ℝ) * v)) (hJ_int.const_mul (v ^ 2)),
      integral_const_mul, integral_const_mul, hpY.integral_eq_one, mul_one, hJ_eq]
  refine (hasDerivAt_condEuclideanAwgnMI_deBruijn μXGivenY hμ_meas hμ hpY hm2_slice hm2_int
    hv).congr_deriv ?_
  rw [hmmse_eq]
  field_simp [hv.ne']; ring

/-- General conditional-on-$Y$ information-theoretic Onsager derivation
(`\eqref{eq:de_Bruijins}`–`\eqref{eq:Onsager_correction}`): equating the de Bruijn derivative
`hasDerivAt_condEuclideanAwgnMI_deBruijn` and the I–MMSE derivative
`hasDerivAt_condEuclideanAwgnMI_immse` of `condEuclideanAwgnMI μXGivenY pY` via `HasDerivAt.unique`
recovers `mmse = N * vIn - vIn^2 * J_{X_in | Y}` and per-symbol posterior variance
`vPost = sisoPosteriorVar vIn (onsagerCoeff N vIn J_{X_in | Y})`. -/
theorem condEuclideanAwgnMI_deBruijn_immse_onsager {N M : ℕ} (hN : 0 < N)
    (μXGivenY : Euc M → Measure (Euc N)) (hμ_meas : Measurable μXGivenY)
    (hμ : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {pY : Euc M → ℝ} (hpY : IsProbabilityDensity pY)
    (hm2_slice : ∀ y, Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) (μXGivenY y))
    (hm2_int : Integrable (fun y ↦ (∫ x : Euc N, ‖x‖ ^ 2 ∂(μXGivenY y)) * pY y) volume)
    {vIn : ℝ} (hv : 0 < vIn) :
    condEuclideanAwgnMmse μXGivenY pY vIn =
      (N : ℝ) * vIn - vIn ^ 2 * condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY ∧
    (N : ℝ)⁻¹ * condEuclideanAwgnMmse μXGivenY pY vIn =
      sisoPosteriorVar vIn
        (onsagerCoeff N vIn (condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY)) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  set J := condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY
  set mmse := condEuclideanAwgnMmse μXGivenY pY vIn
  have heq := (hasDerivAt_condEuclideanAwgnMI_deBruijn μXGivenY hμ_meas hμ hpY hm2_slice hm2_int
    hv).unique (hasDerivAt_condEuclideanAwgnMI_immse μXGivenY hμ_meas hμ hpY hm2_slice hm2_int hv)
  have hmul := congr_arg (fun t ↦ -(2 * vIn ^ 2) * t) heq
  have hmmse : mmse = (N : ℝ) * vIn - vIn ^ 2 * J := by
    have h1 : -(2 * vIn ^ 2) * (-(2 * vIn ^ 2)⁻¹ * mmse) = mmse := by field_simp [hv.ne']
    have h2 : -(2 * vIn ^ 2) * ((1 / 2 : ℝ) * J - (N : ℝ) / (2 * vIn)) =
        (N : ℝ) * vIn - vIn ^ 2 * J := by field_simp [hv.ne']; ring
    linarith
  exact ⟨hmmse, by rw [hmmse, sisoPosteriorVar_apply, onsagerCoeff_apply]; field_simp [hN_ne]⟩

/-- Concrete non-vacuity witness (`N = 2`, `M = 1`) jointly inhabiting all hypotheses of
`hasDerivAt_condEuclideanAwgnMI_deBruijn`, `hasDerivAt_condEuclideanAwgnMI_immse`, and
`condEuclideanAwgnMI_deBruijn_immse_onsager`: `μXGivenY y` is a smooth Dirac family concentrated at
`[y 0, 0]` weighted by the 1D isotropic Gaussian observation density `pY`, at `vIn = 1`. -/
theorem witness_condEuclideanAwgnMI_onsager :
    let μXGivenY : Euc 1 → Measure (Euc 2) :=
      fun y ↦ Measure.dirac (WithLp.toLp 2 ![y 0, 0])
    let pY : Euc 1 → ℝ := isotropicGaussianPDF (E := Euc 1) 1
    IsProbabilityDensity pY ∧
      (∀ y, Integrable (fun x : Euc 2 ↦ ‖x‖ ^ 2) (μXGivenY y)) ∧
      Integrable (fun y ↦ (∫ x : Euc 2, ‖x‖ ^ 2 ∂(μXGivenY y)) * pY y) volume ∧
      (HasDerivAt (condEuclideanAwgnMI μXGivenY pY)
        ((1 / 2 : ℝ) * condFisherInfo (condSmoothedSliceDensity μXGivenY 1) pY -
          (2 : ℝ) / (2 * 1)) 1) ∧
      (condEuclideanAwgnMmse μXGivenY pY 1 =
        (2 : ℝ) * 1 - 1 ^ 2 * condFisherInfo (condSmoothedSliceDensity μXGivenY 1) pY ∧
        (2 : ℝ)⁻¹ * condEuclideanAwgnMmse μXGivenY pY 1 =
          sisoPosteriorVar 1
            (onsagerCoeff 2 1 (condFisherInfo (condSmoothedSliceDensity μXGivenY 1) pY))) := by
  intro μXGivenY pY
  have hpY : IsProbabilityDensity pY := isProbabilityDensity_isotropicGaussianPDF one_pos
  have hf_cont : Continuous (fun y : Euc 1 ↦ (WithLp.toLp 2 ![y 0, 0] : Euc 2)) := by
    let proj0 : Euc 1 →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)) (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact proj0.continuous
    · exact continuous_const
  have hμ_meas : Measurable μXGivenY := Measure.measurable_dirac.comp hf_cont.measurable
  have hμ : ∀ y, IsProbabilityMeasure (μXGivenY y) := fun _ ↦ inferInstance
  have hm2_slice : ∀ y, Integrable (fun x : Euc 2 ↦ ‖x‖ ^ 2) (μXGivenY y) :=
    fun _ ↦ integrable_dirac (by simp)
  have hnorm_eq : ∀ y : Euc 1, ‖(WithLp.toLp 2 ![y 0, 0] : Euc 2)‖ ^ 2 = ‖y‖ ^ 2 := fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hm2_int : Integrable (fun y ↦ (∫ x : Euc 2, ‖x‖ ^ 2 ∂(μXGivenY y)) * pY y) volume := by
    refine (integrable_norm_sq_mul_isotropicGaussianPDF (E := Euc 1) 1).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [μXGivenY]
    rw [integral_dirac, hnorm_eq y]
  exact ⟨hpY, hm2_slice, hm2_int,
    hasDerivAt_condEuclideanAwgnMI_deBruijn μXGivenY hμ_meas hμ hpY hm2_slice hm2_int one_pos,
    condEuclideanAwgnMI_deBruijn_immse_onsager (by decide) μXGivenY hμ_meas hμ hpY
      hm2_slice hm2_int one_pos⟩

end ConditionalDeBruijnAndImmse

end Papers.arxiv_2601_07095
