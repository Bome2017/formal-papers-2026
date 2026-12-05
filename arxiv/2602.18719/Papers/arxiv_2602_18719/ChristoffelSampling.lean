module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_18719.SpectralSparsification

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Christoffel Sampling, Acceptance Probabilities, Woodbury Identities, and Runtime Tail Bounds

This module formalizes the Christoffel sampling measure, uniform-bound rejection-sampling
envelope, single-step acceptance probability guarantees (both shifted $\delta_\varepsilon$ and
unshifted $\delta$), modified-$\delta_\varepsilon$ dual-set spectral sparsification guarantees,
the Woodbury rank-$i$ matrix inversion, trace, and matrix-vector product identities, and the
sequential rejection-sampling execution and shifted-geometric runtime tail bounds for
`arXiv:2602.18719v1` (`arXiv:2602.18719`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.18719».christoffelDensity`,
  `Papers.«arxiv-2602.18719».christoffelMeasure`,
  `Papers.«arxiv-2602.18719».isProbabilityMeasure_christoffelMeasure`,
  `Papers.«arxiv-2602.18719».christoffelDensity_rejection_envelope`: Christoffel density
  $\frac{1}{m} \sum_j |a_j(x)|^2$, Christoffel probability measure, and uniform-bound
  rejection-sampling envelope $C_\eta^2 m^{2\theta - 1}$ with acceptance integral
  $C_\eta^{-2} m^{-(2\theta - 1)}$.
- `Papers.«arxiv-2602.18719».lowerVerifier_le_norm_sq_div`,
  `Papers.«arxiv-2602.18719».christoffel_accept_prob_ge`,
  `Papers.«arxiv-2602.18719».christoffel_accept_prob_scalar_ge`: pointwise upper bound on the
  shifted lower verifier and single-step Christoffel acceptance probability $\ge \varepsilon / m$
  in both the barrier-potential and scalar upper-verifier regimes.
- `Papers.«arxiv-2602.18719».christoffel_modified_delta_guarantee`,
  `Papers.«arxiv-2602.18719».spectralSparsification_modified_delta`,
  `Papers.«arxiv-2602.18719».spectralSparsification_modified_delta_half`: $n$-step invariant and
  spectral sparsification output guarantees under $\delta_\varepsilon = (1 - r - \varepsilon)/n$
  and at $\varepsilon = (1 - r)^2 / 2$.
- `Papers.«arxiv-2602.18719».christoffel_accept_prob_unshifted_ge`: unshifted
  $\delta = (1 - r)/n$ Christoffel acceptance probability bound $\ge r (1 - r)^2 / m^2$.
- `Papers.«arxiv-2602.18719».matrix_woodbury_sub`,
  `Papers.«arxiv-2602.18719».trace_mul_woodbury_sub`,
  `Papers.«arxiv-2602.18719».woodbury_sub_mulVec`: Woodbury matrix inversion, trace, and
  associative matrix-vector product identities for $(D - M M^*)^{-1}$.

## Source correspondence

- Algorithm 1 and Theorem 21 (`CDKU.tex`, Section 5, lines 1159–1183, 1223–1243).
- Section 5.1, Lemma 22 (`CDKU.tex`, lines 1255–1332, 1408–1435): `christoffelDensity`,
  `christoffelMeasure`, `isProbabilityMeasure_christoffelMeasure`,
  `christoffelDensity_rejection_envelope`, `lowerVerifier_le_norm_sq_div`,
  `christoffel_accept_prob_ge`, `christoffel_accept_prob_scalar_ge`,
  `christoffel_modified_delta_guarantee`, `spectralSparsification_modified_delta`,
  `spectralSparsification_modified_delta_half`, `christoffel_accept_prob_unshifted_ge`.
- Section 5.3 (`CDKU.tex`, lines 1576–1604): `matrix_woodbury_sub`, `trace_mul_woodbury_sub`,
  `woodbury_sub_mulVec`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function Matrix MeasureTheory Metric InnerProductSpace ProbabilityTheory
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal NNReal Matrix MatrixOrder
  InnerProductSpace lp Topology

/-! ### Christoffel Density, Probability Measure, and Rejection Envelope -/

section ChristoffelMeasure

/-- The Christoffel density
$x \mapsto \frac{1}{|\iota|} \sum_{j \in \iota} \|a_j(x)\|^2$ associated to a finite family
`a : ι → D → ℂ`. -/
noncomputable def christoffelDensity {D ι : Type*} [Fintype ι] (a : ι → D → ℂ) (x : D) : ℝ :=
  (∑ j : ι, ‖a j x‖ ^ 2) / Fintype.card ι

theorem christoffelDensity_def {D ι : Type*} [Fintype ι] (a : ι → D → ℂ) (x : D) :
    christoffelDensity a x = (∑ j : ι, ‖a j x‖ ^ 2) / Fintype.card ι := by rfl

theorem christoffelDensity_nonneg {D ι : Type*} [Fintype ι] (a : ι → D → ℂ) (x : D) :
    0 ≤ christoffelDensity a x := by
  rw [christoffelDensity_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- The Christoffel measure $d\rho(x) = \mathrm{christoffelDensity}(a, x)\,d\mu(x)$ on `D`. -/
noncomputable def christoffelMeasure {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    (μ : Measure D) (a : ι → D → ℂ) : Measure D :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (christoffelDensity a x))

theorem christoffelMeasure_def {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    (μ : Measure D) (a : ι → D → ℂ) :
    christoffelMeasure μ a = μ.withDensity (fun x ↦ ENNReal.ofReal (christoffelDensity a x)) := by
  rfl

private lemma integrable_christoffelDensity {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) :
    Integrable (christoffelDensity a) μ := by
  have hsum : Integrable (fun x ↦ ∑ j : ι, ‖a j x‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (ha j).integrable_norm_pow two_ne_zero
  exact (hsum.mul_const (Fintype.card ι : ℝ)⁻¹).congr
    (.of_forall fun x ↦ by simp [christoffelDensity_def, div_eq_mul_inv])

private lemma integral_norm_sq_eq_one_of_gramMatrix_eq_one {D ι : Type*} [MeasurableSpace D]
    [DecidableEq ι] {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ)
    (hI : gramMatrix μ a = 1) (j : ι) :
    ∫ x, ‖a j x‖ ^ 2 ∂μ = 1 := by
  have h1 := congrArg (fun M : Matrix ι ι ℂ ↦ (M j j).re) hI
  simp only [gramMatrix_apply, Matrix.one_apply_eq, Complex.one_re] at h1
  have hfun : (fun x ↦ (a j x * star (a j x)).re) = fun x ↦ ‖a j x‖ ^ 2 := by
    ext x; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change ∫ x, ‖a j x‖ ^ 2 ∂μ = 1; rw [← hfun]
  have hint : Integrable (fun x ↦ a j x * star (a j x)) μ :=
    (ha j).integrable_mul (ha j).star
  simpa [RCLike.re_eq_complex_re] using (integral_re hint).trans h1

theorem integral_christoffelDensity {D ι : Type*} [MeasurableSpace D] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ)
    (hI : gramMatrix μ a = 1) :
    ∫ x, christoffelDensity a x ∂μ = 1 := by
  have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [christoffelDensity_def, div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum Finset.univ
    (fun j _ ↦ (ha j).integrable_norm_pow two_ne_zero)]
  have hsum : ∑ j : ι, ∫ x, ‖a j x‖ ^ 2 ∂μ = Fintype.card ι := by
    simp_rw [integral_norm_sq_eq_one_of_gramMatrix_eq_one ha hI]
    simp
  rw [hsum, mul_inv_cancel₀ hm_pos.ne']

/-- When `a` has $L_2(\mu)$-Gram matrix equal to the identity on a nonempty finite index type,
`christoffelMeasure μ a` is a probability measure. -/
theorem isProbabilityMeasure_christoffelMeasure {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ)
    (hI : gramMatrix μ a = 1) : IsProbabilityMeasure (christoffelMeasure μ a) := by
  refine ⟨?_⟩
  rw [christoffelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (christoffelDensity a) μ := integrable_christoffelDensity ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ christoffelDensity_nonneg a x),
    integral_christoffelDensity ha hI, ENNReal.ofReal_one]

private lemma christoffelMeasure_real_eq_integral_indicator_toMeasurable {D ι : Type*}
    [MeasurableSpace D] [Fintype ι] {μ : Measure D} {a : ι → D → ℂ}
    (ha : ∀ j, MemLp (a j) 2 μ) (S : Set D) :
    (christoffelMeasure μ a).real S =
      ∫ x, (toMeasurable (christoffelMeasure μ a) S).indicator (christoffelDensity a) x ∂μ := by
  let T : Set D := toMeasurable (christoffelMeasure μ a) S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable (christoffelMeasure μ a) S
  have hint : Integrable (christoffelDensity a) μ := integrable_christoffelDensity ha
  have hT_apply : christoffelMeasure μ a T =
      ENNReal.ofReal (∫ x in T, christoffelDensity a x ∂μ) := by
    rw [christoffelMeasure_def, withDensity_apply _ hT_meas,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (.of_forall fun x ↦ christoffelDensity_nonneg a x)]
  rw [Measure.real, ← measure_toMeasurable S]
  change (christoffelMeasure μ a T).toReal = ∫ x, T.indicator (christoffelDensity a) x ∂μ
  rw [hT_apply,
    ENNReal.toReal_ofReal (setIntegral_nonneg hT_meas fun x _ ↦ christoffelDensity_nonneg a x),
    ← integral_indicator hT_meas]

/-- Uniform-bound rejection-sampling envelope for the Christoffel density: if
$\sum_j \|a_j(x)\|^2 \le C_\eta^2 m^{2\theta}$ with $m = |\iota| \ge 1$ and $C_\eta > 0$, then
$\mathrm{christoffelDensity}(a, x) \le C_\eta^2 m^{2\theta - 1}$ everywhere and the normalized
rejection-sampling ratio integrates to $C_\eta^{-2} m^{-(2\theta - 1)}$. -/
theorem christoffelDensity_rejection_envelope {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ)
    (hI : gramMatrix μ a = 1) {C_η θ : ℝ} (hC : 0 < C_η)
    (hbound : ∀ x : D, ∑ j : ι, ‖a j x‖ ^ 2 ≤ C_η ^ 2 * (Fintype.card ι : ℝ) ^ (2 * θ)) :
    (∀ x : D, christoffelDensity a x ≤ C_η ^ 2 * (Fintype.card ι : ℝ) ^ (2 * θ - 1)) ∧
      ∫ x, christoffelDensity a x / (C_η ^ 2 * (Fintype.card ι : ℝ) ^ (2 * θ - 1)) ∂μ =
        C_η⁻¹ ^ 2 * (Fintype.card ι : ℝ) ^ (-(2 * θ - 1)) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  have _ := hC
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow_div : m ^ (2 * θ) / m = m ^ (2 * θ - 1) := by
    rw [Real.rpow_sub hm_pos, Real.rpow_one]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [christoffelDensity_def]
    calc (∑ j : ι, ‖a j x‖ ^ 2) / m
        ≤ (C_η ^ 2 * m ^ (2 * θ)) / m :=
          div_le_div_of_nonneg_right (hbound x) hm_pos.le
      _ = C_η ^ 2 * (m ^ (2 * θ) / m) := mul_div_assoc _ _ _
      _ = C_η ^ 2 * m ^ (2 * θ - 1) := by rw [hrpow_div]
  · simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_christoffelDensity ha hI, one_mul,
      mul_inv, inv_pow, Real.rpow_neg hm_pos.le]

end ChristoffelMeasure

/-! ### Shifted-$\delta_\varepsilon$ Christoffel Acceptance Probability and Sparsification -/

section ShiftedAcceptance

private lemma re_trace_mul_le_mul_re_trace_of_posDef_posSemidef {ι : Type*} [Fintype ι]
    [Nonempty ι] {Y W : Matrix ι ι ℂ} (hY : Y.PosDef) (hW : W.PosSemidef) :
    (Y * W).trace.re ≤ Y.trace.re * W.trace.re := by
  classical
  have h_diff_psd : (((W.trace.re : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - W).PosSemidef :=
    (maxEigenvalue_le_iff hW.isHermitian W.trace.re).mp
      (maxEigenvalue_le_re_trace_of_posSemidef hW)
  obtain ⟨S, hS, hSS, -⟩ := exists_posDef_sq_eq hY
  have hconj_psd : (S * (((W.trace.re : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - W) * Sᴴ).PosSemidef :=
    h_diff_psd.mul_mul_conjTranspose_same S
  have htr_nn : 0 ≤ (S * (((W.trace.re : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - W) * Sᴴ).trace.re := by
    rw [hconj_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hconj_psd.eigenvalues_nonneg i
  have hconj_eq : S * (((W.trace.re : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - W) * Sᴴ =
      ((W.trace.re : ℝ) : ℂ) • Y - S * W * S := by
    rw [hS.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hSS]
  have htr_SWS : (S * W * S).trace = (Y * W).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSS]
  rw [hconj_eq, Matrix.trace_sub, Matrix.trace_smul, htr_SWS, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr_nn
  linarith

private lemma lt_inv_lowerPotential_of_le_div {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) {r δ : ℝ} (hr1 : r < 1) (hδ : 0 < δ)
    (hΦ : lowerPotential A ≤ r / δ) : δ < (lowerPotential A)⁻¹ := by
  have hΦ_pos : 0 < lowerPotential A := lowerPotential_pos hA
  have hmul : lowerPotential A * δ < 1 := ((le_div_iff₀ hδ).mp hΦ).trans_lt hr1
  have h1 : lowerPotential A < 1 / δ := (lt_div_iff₀ hδ).mpr hmul
  rw [one_div] at h1
  exact (lt_inv_comm₀ hδ hΦ_pos).mpr h1

/-- Pointwise quadratic upper bound on the lower verifier: whenever $A \succ 0$, $r < 1$,
$\delta_\varepsilon > 0$, and $\Phi(A) \le r / \delta_\varepsilon$, we have
$L_A^{\delta_\varepsilon}(v) \le \frac{1}{\delta_\varepsilon (1 - r)} \sum_j \|v_j\|^2$. -/
theorem lowerVerifier_le_norm_sq_div {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {r δ_ε : ℝ} (hr1 : r < 1) (hδ : 0 < δ_ε)
    (hΦ : lowerPotential A ≤ r / δ_ε) (v : ι → ℂ) :
    lowerVerifier A δ_ε v ≤ (1 / (δ_ε * (1 - r))) * ∑ j : ι, ‖v j‖ ^ 2 := by
  have hδ_ub : δ_ε < (lowerPotential A)⁻¹ := lt_inv_lowerPotential_of_le_div hA hr1 hδ hΦ
  have hAδ : (A - (δ_ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
    posDef_sub_smul_one_of_lt_inv_lowerPotential hA hδ_ub
  set Y : Matrix ι ι ℂ := A⁻¹
  set Z : Matrix ι ι ℂ := (A - (δ_ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  set ΔΦ : ℝ := lowerPotential (A - (δ_ε : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A
  have hΔΦ_pos : 0 < ΔΦ := sub_pos.mpr (lowerPotential_lt_lowerPotential_sub hA hδ hAδ)
  have hΔΦ_eq : ΔΦ = δ_ε * (Y * Z).trace.re := by
    dsimp [ΔΦ]
    rw [lowerPotential_def, lowerPotential_def]
    change Z.trace.re - Y.trace.re = δ_ε * (Y * Z).trace.re
    rw [← Complex.sub_re, ← Matrix.trace_sub, inv_sub_smul_one_sub_inv hA hAδ,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hZ_herm : Z.IsHermitian := hAδ.inv.isHermitian
  have hZ2_psd : (Z ^ 2).PosSemidef := by
    rw [sq]; nth_rw 2 [← hZ_herm.eq]
    exact Matrix.posSemidef_self_mul_conjTranspose Z
  have hZ2_tr_nn : 0 ≤ (Z ^ 2).trace.re :=
    (minEigenvalue_nonneg_of_posSemidef hZ2_psd).trans
      ((minEigenvalue_le_maxEigenvalue (Z ^ 2)).trans
        (maxEigenvalue_le_re_trace_of_posSemidef hZ2_psd))
  have hZ2_sub : (Z ^ 2).trace.re - (Y * Z).trace.re = δ_ε * (Y * Z ^ 2).trace.re := by
    have hsq := congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) (inv_sub_smul_one_sq hA hAδ)
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsq
    change (Z ^ 2).trace.re = (Y * Z).trace.re + δ_ε * (Y * Z ^ 2).trace.re at hsq
    linarith
  have hYZ2_le : (Y * Z ^ 2).trace.re ≤ lowerPotential A * (Z ^ 2).trace.re := by
    rw [lowerPotential_def]
    exact re_trace_mul_le_mul_re_trace_of_posDef_posSemidef hA.inv hZ2_psd
  have hΦδ_le : δ_ε * lowerPotential A ≤ r := by
    have := (le_div_iff₀ hδ).mp hΦ; linarith
  have h1r_Z2 : (1 - r) * (Z ^ 2).trace.re ≤ (Y * Z).trace.re := by
    have h1 : δ_ε * (Y * Z ^ 2).trace.re ≤ (δ_ε * lowerPotential A) * (Z ^ 2).trace.re := by
      have := mul_le_mul_of_nonneg_left hYZ2_le hδ.le; linarith
    have h2 : (δ_ε * lowerPotential A) * (Z ^ 2).trace.re ≤ r * (Z ^ 2).trace.re :=
      mul_le_mul_of_nonneg_right hΦδ_le hZ2_tr_nn
    linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hden_pos : 0 < δ_ε * (1 - r) := mul_pos hδ h1r_pos
  have hratio_le : (Z ^ 2).trace.re / ΔΦ ≤ 1 / (δ_ε * (1 - r)) := by
    rw [div_le_div_iff₀ hΔΦ_pos hden_pos, one_mul, hΔΦ_eq]
    have := mul_le_mul_of_nonneg_left h1r_Z2 hδ.le
    linarith
  have hZ_quad_nn : 0 ≤ (star v ⬝ᵥ (Z *ᵥ v)).re :=
    (RCLike.nonneg_iff.mp
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hAδ.inv.posSemidef).2 v)).1
  have hZ2_quad_le : (star v ⬝ᵥ ((Z ^ 2) *ᵥ v)).re ≤ (Z ^ 2).trace.re * ∑ j : ι, ‖v j‖ ^ 2 :=
    (re_dotProduct_le_maxEigenvalue_mul_sum_norm_sq hZ2_psd.isHermitian v).trans
      (mul_le_mul_of_nonneg_right (maxEigenvalue_le_re_trace_of_posSemidef hZ2_psd)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [lowerVerifier_def]
  calc (star v ⬝ᵥ ((Z ^ 2) *ᵥ v)).re / ΔΦ - (star v ⬝ᵥ (Z *ᵥ v)).re
      ≤ (star v ⬝ᵥ ((Z ^ 2) *ᵥ v)).re / ΔΦ := sub_le_self _ hZ_quad_nn
    _ ≤ ((Z ^ 2).trace.re * ∑ j : ι, ‖v j‖ ^ 2) / ΔΦ :=
          div_le_div_of_nonneg_right hZ2_quad_le hΔΦ_pos.le
    _ = ((Z ^ 2).trace.re / ΔΦ) * ∑ j : ι, ‖v j‖ ^ 2 :=
          (div_mul_eq_mul_div _ _ _).symm
    _ ≤ (1 / (δ_ε * (1 - r))) * ∑ j : ι, ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hratio_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma christoffel_accept_prob_of_upper_fn {D ι 𝕀 : Type*} [MeasurableSpace D]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Countable 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1)
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {n : ℕ} (hn : 1 ≤ n) {r ε : ℝ}
    (hε : 0 < ε) (hrε : r + ε < 1)
    (hΦ : lowerPotential A ≤ r / ((1 - r) / (n : ℝ)))
    {U : D → ℝ} (hU_nn : ∀ x, 0 ≤ U x) (hU_int : Integrable U μ)
    (hU_le : ∫ x, U x ∂μ ≤ ((1 - r) / (n : ℝ))⁻¹ - lowerPotential A) :
    ε / (Fintype.card ι : ℝ) ≤
      (christoffelMeasure μ a).real
        {x : D | Memℓp (fun k ↦ b k x) 2 ∧
          0 < lowerVerifier A ((1 - r - ε) / (n : ℝ)) (fun j ↦ a j x) ∧
          U x ≤ lowerVerifier A ((1 - r - ε) / (n : ℝ)) (fun j ↦ a j x)} := by
  set δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hr1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1rε_pos : 0 < 1 - r - ε := by linarith
  set δ : ℝ := (1 - r) / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos h1r_pos hn_pos
  have hδε_pos : 0 < δ_ε := div_pos h1rε_pos hn_pos
  have hΦ_pos : 0 < lowerPotential A := lowerPotential_pos hA
  have hr_pos : 0 < r := (div_pos_iff_of_pos_right hδ_pos).mp (hΦ_pos.trans_le hΦ)
  have hδε_lt_δ : δ_ε < δ := (div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith)
  have hΦ_ε : lowerPotential A ≤ r / δ_ε :=
    hΦ.trans ((div_le_div_iff_of_pos_left hr_pos hδ_pos hδε_pos).mpr hδε_lt_δ.le)
  have hδε_ub : δ_ε < (lowerPotential A)⁻¹ := lt_inv_lowerPotential_of_le_div hA hr1 hδε_pos hΦ_ε
  obtain ⟨hint_L, hlt_L⟩ :=
    sub_lowerPotential_lt_integral_lowerVerifier ha hI hA hδε_pos hδε_ub
  obtain ⟨hae_mem, -, -⟩ := ae_memℓp_and_integral_norm_sq_evalEll2 hb hsum
  set L : D → ℝ := fun x ↦ lowerVerifier A δ_ε (fun j ↦ a j x)
  set E_pos : Set D := {x : D | Memℓp (fun k ↦ b k x) 2 ∧ 0 < L x ∧ U x ≤ L x}
  set T : Set D := toMeasurable (christoffelMeasure μ a) E_pos
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable (christoffelMeasure μ a) E_pos
  have hE_sub_T : E_pos ⊆ T := subset_toMeasurable (christoffelMeasure μ a) E_pos
  set C : ℝ := (Fintype.card ι : ℝ) / (δ_ε * (1 - r))
  have hC_pos : 0 < C := div_pos hm_pos (mul_pos hδε_pos h1r_pos)
  have hae_bound : ∀ᵐ x ∂μ, L x - U x ≤ C * T.indicator (christoffelDensity a) x := by
    filter_upwards [hae_mem] with x hx_mem
    by_cases hxT : x ∈ T
    · rw [Set.indicator_of_mem hxT]
      calc L x - U x ≤ L x := sub_le_self _ (hU_nn x)
        _ ≤ (1 / (δ_ε * (1 - r))) * ∑ j : ι, ‖a j x‖ ^ 2 :=
              lowerVerifier_le_norm_sq_div hA hr1 hδε_pos hΦ_ε (fun j ↦ a j x)
        _ = C * christoffelDensity a x := by
              rw [christoffelDensity_def]; dsimp [C]; field_simp [hm_pos.ne']
    · rw [Set.indicator_of_notMem hxT, mul_zero]
      have hxE : x ∉ E_pos := fun h ↦ hxT (hE_sub_T h)
      by_cases hL_pos : 0 < L x
      · have hnot : ¬ (U x ≤ L x) := fun hUL ↦ hxE ⟨hx_mem, hL_pos, hUL⟩
        linarith
      · linarith [hU_nn x]
  have hint_ind : Integrable (fun x ↦ C * T.indicator (christoffelDensity a) x) μ :=
    ((integrable_christoffelDensity ha).indicator hT_meas).const_mul C
  have hint_le : (∫ x, (L x - U x) ∂μ) ≤ ∫ x, C * T.indicator (christoffelDensity a) x ∂μ :=
    integral_mono_ae (hint_L.sub hU_int) hint_ind hae_bound
  rw [integral_sub hint_L hU_int, integral_const_mul,
    ← christoffelMeasure_real_eq_integral_indicator_toMeasurable ha E_pos] at hint_le
  have hgap_diff : δ_ε⁻¹ - δ⁻¹ = ε / (δ_ε * (1 - r)) := by
    dsimp [δ, δ_ε]
    field_simp [hn_pos.ne', h1r_pos.ne', h1rε_pos.ne']
    ring
  have hlt_rhs : ε / (δ_ε * (1 - r)) < C * (christoffelMeasure μ a).real E_pos := by
    linarith
  have hdiv : (ε / (δ_ε * (1 - r))) / C ≤ (christoffelMeasure μ a).real E_pos :=
    ((div_lt_iff₀ hC_pos).mpr (by linarith)).le
  have hsimp : (ε / (δ_ε * (1 - r))) / C = ε / (Fintype.card ι : ℝ) := by
    dsimp [C]
    field_simp [hm_pos.ne', hδε_pos.ne', h1r_pos.ne']
  rwa [hsimp] at hdiv

/-- Single-step Christoffel acceptance probability in the barrier upper-verifier regime:
when $\Phi(A) \le r / \delta$ and $\zeta^{-1} + \Psi(B) \le \delta^{-1} - \Phi(A)$ for
$\delta = (1 - r) / n$, replacing $\delta$ by $\delta_\varepsilon = (1 - r - \varepsilon) / n$
yields acceptance probability at least $\varepsilon / |\iota|$ under `christoffelMeasure μ a`
(both with and without the strict positivity and `Memℓp` side conditions). -/
theorem christoffel_accept_prob_ge {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D} {a : ι → D → ℂ} {b : 𝕀 → D → ℂ}
    (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1) (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) {A : Matrix ι ι ℂ} (hA : A.PosDef)
    {B : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hB : IsCoercivePos B) {n : ℕ} (hn : 1 ≤ n) {r ε ζ : ℝ}
    (hε : 0 < ε) (hrε : r + ε < 1) (hζ : 0 < ζ)
    (hΦ : lowerPotential A ≤ r / ((1 - r) / (n : ℝ)))
    (hgap : ζ⁻¹ + upperPotential (gramOperator μ b) B ≤
      ((1 - r) / (n : ℝ))⁻¹ - lowerPotential A) :
    let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
    ε / (Fintype.card ι : ℝ) ≤
        (christoffelMeasure μ a).real
          {x : D | Memℓp (fun k ↦ b k x) 2 ∧
            0 < lowerVerifier A δ_ε (fun j ↦ a j x) ∧
            upperVerifier (gramOperator μ b) B ζ (evalEll2 b x) ≤
              lowerVerifier A δ_ε (fun j ↦ a j x)} ∧
      ε / (Fintype.card ι : ℝ) ≤
        (christoffelMeasure μ a).real
          {x : D | upperVerifier (gramOperator μ b) B ζ (evalEll2 b x) ≤
            lowerVerifier A δ_ε (fun j ↦ a j x)} := by
  intro δ_ε
  obtain ⟨hint_U, hlt_U⟩ := integral_upperVerifier_lt_add_upperPotential hb hsum hJ hB hζ
  have hstrong := christoffel_accept_prob_of_upper_fn ha hI hb hsum hA hn hε hrε hΦ
    (fun x ↦ upperVerifier_nonneg hJ hB hζ (evalEll2 b x)) hint_U (hlt_U.le.trans hgap)
  have _ : IsProbabilityMeasure (christoffelMeasure μ a) :=
    isProbabilityMeasure_christoffelMeasure ha hI
  exact ⟨hstrong, hstrong.trans (measureReal_mono fun x hx ↦ hx.2.2)⟩

private lemma nontrivial_ell2_local (𝕀 : Type*) [Nonempty 𝕀] : Nontrivial (Ell2 𝕀) := by
  classical
  let k₀ : 𝕀 := Classical.arbitrary 𝕀
  refine ⟨ell2Basis 𝕀 k₀, 0, fun h ↦ (one_ne_zero (α := ℂ)) ?_⟩
  have h1 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, (ell2Basis 𝕀).orthonormal.1 k₀]; simp
  have h2 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = 0 := by nth_rw 1 [h]; rw [inner_zero_left]
  exact h1.symm.trans h2

/-- Single-step Christoffel acceptance probability in the scalar upper-verifier regime
$U_{\mathrm{scal}}(x) = \frac{n}{\mathrm{Re}\,\mathrm{Tr}(J)} \|b(x)\|_{\ell_2}^2$. -/
theorem christoffel_accept_prob_scalar_ge {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1)
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) {A : Matrix ι ι ℂ} (hA : A.PosDef)
    {n : ℕ} (hn : 1 ≤ n) {r ε : ℝ} (hε : 0 < ε) (hrε : r + ε < 1)
    (hΦ : lowerPotential A ≤ r / ((1 - r) / (n : ℝ))) :
    let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
    let T : ℝ := realTrace (gramOperator μ b)
    ε / (Fintype.card ι : ℝ) ≤
        (christoffelMeasure μ a).real
          {x : D | Memℓp (fun k ↦ b k x) 2 ∧
            0 < lowerVerifier A δ_ε (fun j ↦ a j x) ∧
            ((n : ℝ) / T) * ‖evalEll2 b x‖ ^ 2 ≤ lowerVerifier A δ_ε (fun j ↦ a j x)} ∧
      ε / (Fintype.card ι : ℝ) ≤
        (christoffelMeasure μ a).real
          {x : D | ((n : ℝ) / T) * ‖evalEll2 b x‖ ^ 2 ≤ lowerVerifier A δ_ε (fun j ↦ a j x)} := by
  intro δ_ε T
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hT_pos : 0 < T := by
    have := nontrivial_ell2_local 𝕀
    have hone_ne : (1 : Ell2 𝕀 →L[ℂ] Ell2 𝕀) ≠ 0 := one_ne_zero
    have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one hone_ne
    change 0 < realTrace (gramOperator μ b ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
    simpa [T] using h1
  obtain ⟨-, hint_b, heq_b⟩ := ae_memℓp_and_integral_norm_sq_evalEll2 hb hsum
  have htr_b : ∫ y, ‖evalEll2 b y‖ ^ 2 ∂μ = T := heq_b.trans (realTrace_gramOperator hb hsum).symm
  have hint_U : Integrable (fun y ↦ ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2) μ := hint_b.const_mul _
  have hU_int_eq : ∫ y, ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2 ∂μ = (n : ℝ) := by
    rw [integral_const_mul, htr_b, div_mul_cancel₀ _ hT_pos.ne']
  have hn_le_gap : (n : ℝ) ≤ ((1 - r) / (n : ℝ))⁻¹ - lowerPotential A := by
    have h1 : ((1 - r) / (n : ℝ))⁻¹ - r / ((1 - r) / (n : ℝ)) = (n : ℝ) := by
      field_simp [hn_pos.ne', h1r_pos.ne']
    linarith
  have hstrong := christoffel_accept_prob_of_upper_fn ha hI hb hsum hA hn hε hrε hΦ
    (fun _ ↦ by positivity) hint_U (hU_int_eq.le.trans hn_le_gap)
  have _ : IsProbabilityMeasure (christoffelMeasure μ a) :=
    isProbabilityMeasure_christoffelMeasure ha hI
  exact ⟨hstrong, hstrong.trans (measureReal_mono fun x hx ↦ hx.2.2)⟩

private lemma r_add_eps_lt_one_of_lt_sq {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hε_lt : ε < (1 - r) ^ 2) : r + ε < 1 := by
  have hsq_le : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
  linarith

private lemma modified_delta_A0_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {n : ℕ} (hn : Fintype.card ι ≤ n) :
    let m : ℝ := Fintype.card ι
    let r : ℝ := √((m - 1) / (n : ℝ))
    let δ : ℝ := (1 - r) / (n : ℝ)
    let A₀ : Matrix ι ι ℂ := ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
    0 < r ∧ r < 1 ∧ 0 < δ ∧ A₀.PosDef ∧ lowerPotential A₀ = r / δ ∧
      δ⁻¹ - lowerPotential A₀ = (n : ℝ) := by
  intro m r δ A₀
  have hm_gt1 : (1 : ℝ) < m := by
    change (1 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (lt_of_lt_of_le one_lt_two hm)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (hm.trans hn))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hm_gt1) hn_pos)
  have hr_lt1 : r < 1 := by
    have hm_le : m ≤ (n : ℝ) := by
      change (Fintype.card ι : ℝ) ≤ (n : ℝ)
      exact_mod_cast hn
    have hlt1 : (m - 1) / (n : ℝ) < 1 ^ 2 := by rw [one_pow, div_lt_one hn_pos]; linarith
    exact (Real.sqrt_lt' one_pos).mpr hlt1
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr_lt1) hn_pos
  have hc_pos : 0 < δ * m / r := div_pos (mul_pos hδ_pos (by linarith)) hr_pos
  have hA₀_pos : A₀.PosDef := Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hc_pos)
  have hA₀_inv : A₀⁻¹ = (((δ * m / r : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
  have hΦ : lowerPotential A₀ = r / δ := by
    rw [lowerPotential_def, hA₀_inv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : ((Fintype.card ι : ℕ) : ℂ) = (m : ℂ) := by norm_cast
    change ((((δ * m / r : ℝ)⁻¹ : ℝ) : ℂ) * ((Fintype.card ι : ℕ) : ℂ)).re = r / δ
    rw [hcard, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hm0 : m ≠ 0 := by linarith
    field_simp [hδ_pos.ne', hr_pos.ne', hm0]
  have hgap : δ⁻¹ - lowerPotential A₀ = (n : ℝ) := by
    rw [hΦ]
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt1).ne'
    dsimp [δ]; field_simp [h1r, hn_pos.ne']
  exact ⟨hr_pos, hr_lt1, hδ_pos, hA₀_pos, hΦ, hgap⟩

private lemma modified_delta_B0_spec {𝕀 : Type*} [Nonempty 𝕀]
    {J : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hJ : IsTraceClassPosDef J) {n : ℕ} (hn : 1 ≤ n)
    (hM_ge : 1 + 1 / (n : ℝ) ≤ realTrace J / opMaxEigenvalue J) :
    let T : ℝ := realTrace J
    let M : ℝ := T / opMaxEigenvalue J
    let s : ℝ := √((M - 1) / (n : ℝ))
    let ζ : ℝ := (1 + s) / (n : ℝ)
    let B₀ : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)
    (n : ℝ)⁻¹ ≤ s ∧ 0 < s ∧ 0 < ζ ∧ IsCoercivePos B₀ ∧ upperPotential J B₀ = s / ζ ∧
      ζ⁻¹ + upperPotential J B₀ = (n : ℝ) := by
  intro T M s ζ B₀
  have := nontrivial_ell2_local 𝕀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hT_pos : 0 < T := by
    have hone_ne : (1 : Ell2 𝕀 →L[ℂ] Ell2 𝕀) ≠ 0 := one_ne_zero
    have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one hone_ne
    change 0 < realTrace (J ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
    simpa [T] using h1
  have hs_ge : (n : ℝ)⁻¹ ≤ s := by
    rw [show (n : ℝ)⁻¹ = √((n : ℝ)⁻¹ ^ 2) from (Real.sqrt_sq (inv_pos.mpr hn_pos).le).symm]
    refine Real.sqrt_le_sqrt ?_; rw [sq, div_eq_mul_inv]
    have h1 : (n : ℝ)⁻¹ ≤ M - 1 := by linarith [show 1 / (n : ℝ) = (n : ℝ)⁻¹ from one_div _]
    exact mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hn_pos).le
  have hs_pos : 0 < s := (inv_pos.mpr hn_pos).trans_le hs_ge
  have hζ_pos : 0 < ζ := div_pos (by linarith) hn_pos
  have hc_pos : 0 < ζ * T / s := div_pos (mul_pos hζ_pos hT_pos) hs_pos
  have hSA : IsSelfAdjoint B₀ :=
    IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (IsSelfAdjoint.one (Ell2 𝕀 →L[ℂ] Ell2 𝕀))
  have hcoerc : IsCoercivePos B₀ := by
    rw [isCoercivePos_def]
    refine ⟨hSA, ζ * T / s, hc_pos, fun v ↦ ?_⟩
    change (ζ * T / s) * ‖v‖ ^ 2 ≤ (⟪v, ((ζ * T / s : ℝ) : ℂ) • v⟫_ℂ).re
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    simp [← Complex.ofReal_pow]
  have hopInv : opInv B₀ = (((ζ * T / s : ℝ)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) := by
    let idE : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ContinuousLinearMap.id ℂ (Ell2 𝕀)
    have h1 : B₀ ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE) = idE := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [B₀, idE, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
        Complex.ofReal_one, one_smul]
    calc opInv B₀
        = opInv B₀ ∘L (B₀ ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE)) := by
            rw [h1, ContinuousLinearMap.comp_id]
      _ = (opInv B₀ ∘L B₀) ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE) :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE := by
            rw [opInv_comp hcoerc, ContinuousLinearMap.id_comp]
  have hΨ : upperPotential J B₀ = s / ζ := by
    rw [upperPotential_def, hopInv]
    have hcomp : J ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)) =
        (((ζ * T / s)⁻¹ : ℝ) : ℂ) • J := ContinuousLinearMap.ext fun v ↦ by simp
    rw [hcomp, realTrace_real_smul]
    change (ζ * T / s)⁻¹ * T = s / ζ; field_simp [hζ_pos.ne', hs_pos.ne', hT_pos.ne']
  have hgap : ζ⁻¹ + upperPotential J B₀ = (n : ℝ) := by
    rw [hΨ]; have h1s : 1 + s ≠ 0 := by linarith
    dsimp [ζ]; field_simp [h1s, hn_pos.ne']
  exact ⟨hs_ge, hs_pos, hζ_pos, hcoerc, hΨ, hgap⟩

private lemma minEigenvalue_of_modified_delta_final {D ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (a : ι → D → ℂ) (hm : 2 ≤ Fintype.card ι) {n : ℕ} (hn : Fintype.card ι ≤ n)
    {ε : ℝ} (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2)
    (x : Fin n → D) (w : Fin n → ℝ)
    (hAn_pos : (let m : ℝ := (Fintype.card ι : ℝ)
        let r : ℝ := √((m - 1) / (n : ℝ))
        let δ : ℝ := (1 - r) / (n : ℝ)
        let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
        let A₀ : Matrix ι ι ℂ := ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
        A₀ - ((n : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w).PosDef)
    (hΦn : (let m : ℝ := (Fintype.card ι : ℝ)
        let r : ℝ := √((m - 1) / (n : ℝ))
        let δ : ℝ := (1 - r) / (n : ℝ)
        let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
        let A₀ : Matrix ι ι ℂ := ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
        lowerPotential
          (A₀ - ((n : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w) ≤ r / δ)) :
    (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2 - ε ≤
      minEigenvalue (discreteGramMatrix a x w) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set r : ℝ := √((m - 1) / (n : ℝ))
  set δ : ℝ := (1 - r) / (n : ℝ)
  set δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  set A₀ : Matrix ι ι ℂ := ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  set An : Matrix ι ι ℂ := A₀ - ((n : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w
  have hAn_pos' : An.PosDef := hAn_pos
  have hΦn' : lowerPotential An ≤ r / δ := hΦn
  obtain ⟨hr_pos, -, hδ_pos, -, -, -⟩ := modified_delta_A0_spec (ι := ι) hm hn
  have hr_pos' : 0 < r := hr_pos
  have hδ_pos' : 0 < δ := hδ_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (hm.trans hn))
  have hm_gt1 : (1 : ℝ) < m := by
    change (1 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (lt_of_lt_of_le one_lt_two hm)
  have _ := hε_lt
  have h_invΦ : δ / r ≤ (lowerPotential An)⁻¹ := by
    rw [← inv_div r δ]
    exact (inv_le_inv₀ (div_pos hr_pos' hδ_pos') (lowerPotential_pos hAn_pos')).mpr hΦn'
  have hpsd : (An - ((δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    have heq : An - ((δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        (An - (((lowerPotential An)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) +
          (((lowerPotential An)⁻¹ - δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext j₁ j₂; simp [sub_smul]
    rw [heq]; exact (posSemidef_sub_inv_lowerPotential hAn_pos').add
      (Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr h_invΦ)))
  rw [le_minEigenvalue_iff_rayleigh (isHermitian_discreteGramMatrix a x w)]; intro v
  have hAn_ray := (posSemidef_sub_smul_one_iff_rayleigh hAn_pos'.isHermitian (δ / r)).mp hpsd v
  have h_eq : An = discreteGramMatrix a x w +
      ((δ * m / r - (n : ℝ) * δ_ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext j₁ j₂; simp [An, A₀, sub_smul]; ring
  have h_quad : (star v ⬝ᵥ (An *ᵥ v)).re = (star v ⬝ᵥ (discreteGramMatrix a x w *ᵥ v)).re +
      (δ * m / r - (n : ℝ) * δ_ε) * ∑ k : ι, ‖v k‖ ^ 2 := by
    rw [h_eq, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsv : (star v ⬝ᵥ v).re = ∑ k : ι, ‖v k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsv]
  have hcoeff : (1 - r) ^ 2 - ε = (δ / r) - (δ * m / r - (n : ℝ) * δ_ε) := by
    have hm_eq : m - 1 = (n : ℝ) * r ^ 2 := by
      dsimp [r]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hm_gt1.le) hn_pos.le)]
      field_simp [hn_pos.ne']
    have h1 : (δ / r) - (δ * m / r - (n : ℝ) * δ_ε) =
        (n : ℝ) * ((1 - r - ε) / (n : ℝ)) - (m - 1) * (((1 - r) / (n : ℝ)) / r) := by
      dsimp [δ, δ_ε]; ring
    rw [h1, hm_eq]; field_simp [hr_pos'.ne', hn_pos.ne']; ring
  have hnorm_nn : 0 ≤ ∑ k : ι, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma opMaxEigenvalue_of_final_upper_invariant {D 𝕀 : Type*} [Nonempty 𝕀]
    {J : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hJ : IsTraceClassPosDef J) (b : 𝕀 → D → ℂ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → D) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hUp :
      let T : ℝ := realTrace J
      let M : ℝ := T / opMaxEigenvalue J
      let s : ℝ := √((M - 1) / (n : ℝ))
      let ζ : ℝ := (1 + s) / (n : ℝ)
      let B₀ : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)
      if 1 + 1 / (n : ℝ) ≤ M then
        let Bn := B₀ + ((n : ℝ) * ζ : ℂ) • J - discreteGramOperator b x w
        IsCoercivePos Bn ∧ upperPotential J Bn ≤ s / ζ
      else ∀ i : Fin n, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / (n : ℝ)) :
    opMaxEigenvalue (discreteGramOperator b x w) ≤
      (1 + √((realTrace J / opMaxEigenvalue J - 1) / (n : ℝ))) ^ 2 * opMaxEigenvalue J := by
  have := nontrivial_ell2_local 𝕀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set T : ℝ := realTrace J
  set lmax : ℝ := opMaxEigenvalue J
  have hlmax_pos : 0 < lmax := by
    have htr_pos : 0 < T := by
      have hone_ne : (1 : Ell2 𝕀 →L[ℂ] Ell2 𝕀) ≠ 0 := one_ne_zero
      have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one hone_ne
      change 0 < realTrace (J ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
      simpa [T] using h1
    by_contra! hle
    have hle' : ‖J‖ ≤ 0 := by simpa [lmax, opMaxEigenvalue_def] using hle
    have hJ0 : J = 0 := norm_eq_zero.mp (le_antisymm hle' (norm_nonneg J))
    have hT0 : T = 0 := by simp [T, hJ0]
    linarith
  have hT_ge_lmax : lmax ≤ T :=
    opMaxEigenvalue_le_realTrace_of_isPositive hJ.isPositive hJ.nuclearENorm_lt_top
  have hT_pos : 0 < T := hlmax_pos.trans_le hT_ge_lmax
  set M : ℝ := T / lmax
  set s : ℝ := √((M - 1) / (n : ℝ))
  set ζ : ℝ := (1 + s) / (n : ℝ)
  set B₀ : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)
  set Γ := discreteGramOperator b x w
  have hΓ_pos : Γ.IsPositive := isPositive_discreteGramOperator b x fun i ↦ (hw i).le
  dsimp only at hUp
  split_ifs at hUp with hM_ge
  · obtain ⟨hs_ge_inv, hs_pos, hζ_pos, -, -, -⟩ := modified_delta_B0_spec hJ hn hM_ge
    have hs_ge_inv' : (n : ℝ)⁻¹ ≤ s := hs_ge_inv
    have hs_pos' : 0 < s := hs_pos
    have hζ_pos' : 0 < ζ := hζ_pos
    set Bn := B₀ + ((n : ℝ) * ζ : ℂ) • J - Γ
    have hUp_le : upperPotential J Bn ≤ s / ζ := hUp.2
    have h_invΨ : ζ / s ≤ (upperPotential J Bn)⁻¹ := by
      rw [← inv_div s ζ]
      exact (inv_le_inv₀ (div_pos hs_pos' hζ_pos') (upperPotential_pos hJ hUp.1)).mpr hUp_le
    have hBn_sub_J : (Bn - ((ζ / s : ℝ) : ℂ) • J).IsPositive := by
      have heq : Bn - ((ζ / s : ℝ) : ℂ) • J =
          (Bn - (((upperPotential J Bn)⁻¹ : ℝ) : ℂ) • J) +
            (((upperPotential J Bn)⁻¹ - ζ / s : ℝ) : ℂ) • J := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        change Bn v - ((ζ / s : ℝ) : ℂ) • J v =
          (Bn v - (((upperPotential J Bn)⁻¹ : ℝ) : ℂ) • J v) +
            (((upperPotential J Bn)⁻¹ - ζ / s : ℝ) : ℂ) • J v
        rw [Complex.ofReal_sub, sub_smul]; abel
      rw [heq]
      exact (isPositive_sub_inv_upperPotential hJ.isPositive hJ.nuclearENorm_lt_top hUp.1).add
        (hJ.isPositive.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr h_invΨ)))
    have hJ_le_id : (((lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - J).IsPositive :=
      (opMaxEigenvalue_le_iff_isPositive hJ.isPositive lmax).mp le_rfl
    have hcoeff_nn : 0 ≤ (n : ℝ) * ζ - ζ / s := by
      have h1 : ζ / s ≤ ζ * n := calc ζ / s = ζ * s⁻¹ := div_eq_mul_inv _ _
        _ ≤ ζ * n :=
          mul_le_mul_of_nonneg_left ((inv_le_comm₀ hs_pos' hn_pos).mpr hs_ge_inv') hζ_pos'.le
      linarith
    have hΓ_le : (((((1 + s) ^ 2 * lmax : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (Ell2 𝕀)) - Γ).IsPositive := by
      have hsum_pos :=
        hBn_sub_J.add (hJ_le_id.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hcoeff_nn))
      have hM_ge1 : 1 ≤ M := (one_le_div hlmax_pos).mpr hT_ge_lmax
      have hcoef_id : (ζ * T / s + ((n : ℝ) * ζ - ζ / s) * lmax) = (1 + s) ^ 2 * lmax := by
        have hT_eq : T = M * lmax := by dsimp [M]; field_simp [hlmax_pos.ne']
        have hM_eq : M = 1 + (n : ℝ) * s ^ 2 := by
          have h1 : M - 1 = (n : ℝ) * s ^ 2 := by
            dsimp [s]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le)]
            field_simp [hn_pos.ne']
          linarith
        rw [hT_eq, hM_eq]; dsimp [ζ]; field_simp [hs_pos'.ne', hn_pos.ne']; ring
      have h_id_eq : (Bn - ((ζ / s : ℝ) : ℂ) • J) + ((n : ℝ) * ζ - ζ / s : ℝ) •
              (((lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - J) =
            (((1 + s) ^ 2 * lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - Γ := by
        rw [← hcoef_id]; refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [Bn, B₀, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply]; module
      exact h_id_eq ▸ hsum_pos
    exact (opMaxEigenvalue_le_iff_isPositive hΓ_pos ((1 + s) ^ 2 * lmax)).mpr hΓ_le
  · have hΓ_le_T : opMaxEigenvalue Γ ≤ T := by
      rw [opMaxEigenvalue_le_iff_isPositive hΓ_pos T, ContinuousLinearMap.isPositive_def']
      refine ⟨(IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
        (IsSelfAdjoint.one (Ell2 𝕀 →L[ℂ] Ell2 𝕀))).sub hΓ_pos.isSelfAdjoint, fun v ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change 0 ≤ (⟪((T : ℝ) : ℂ) • v - Γ v, v⟫_ℂ).re
      rw [← inner_conj_symm, Complex.conj_re, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hre : (⟪v, Γ v⟫_ℂ).re ≤ T * ‖v‖ ^ 2 := by
        rw [re_inner_discreteGramOperator]
        calc ∑ i : Fin n, w i * ‖⟪evalEll2 b (x i), v⟫_ℂ‖ ^ 2
            ≤ ∑ i : Fin n, w i * (‖evalEll2 b (x i)‖ * ‖v‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2) (hw i).le
          _ = (∑ i : Fin n, w i * ‖evalEll2 b (x i)‖ ^ 2) * ‖v‖ ^ 2 := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ (∑ _i : Fin n, T / (n : ℝ)) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hUp i) (sq_nonneg _)
          _ = T * ‖v‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_div_cancel₀ _ hn_pos.ne']
      have hre_pow : (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      change 0 ≤ T * (((‖v‖ : ℝ) : ℂ) ^ 2).re - (⟪v, Γ v⟫_ℂ).re
      rw [hre_pow]; linarith
    have hM_lt : M < 1 + 1 / (n : ℝ) := not_le.mp hM_ge
    have hM_ge1 : 1 ≤ M := (one_le_div hlmax_pos).mpr hT_ge_lmax
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_lt_inv : s < (n : ℝ)⁻¹ := by
      rw [show (n : ℝ)⁻¹ = √((n : ℝ)⁻¹ ^ 2) from (Real.sqrt_sq (inv_pos.mpr hn_pos).le).symm]
      refine Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le) ?_
      rw [sq, div_eq_mul_inv]
      have h1 : M - 1 < (n : ℝ)⁻¹ := by linarith [show 1 / (n : ℝ) = (n : ℝ)⁻¹ from one_div _]
      exact mul_lt_mul_of_pos_right h1 (inv_pos.mpr hn_pos)
    have hM_le_sq : M ≤ (1 + s) ^ 2 := by
      have hM_eq : M = 1 + (n : ℝ) * s ^ 2 := by
        have h1 : M - 1 = (n : ℝ) * s ^ 2 := by
          dsimp [s]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le)]
          field_simp [hn_pos.ne']
        linarith
      have hns_le_1 : (n : ℝ) * s ≤ 1 := by
        have := mul_lt_mul_of_pos_left hs_lt_inv hn_pos
        rw [mul_inv_cancel₀ hn_pos.ne'] at this; exact this.le
      have hns2 : (n : ℝ) * s ^ 2 ≤ s := calc (n : ℝ) * s ^ 2 = ((n : ℝ) * s) * s := by ring
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right hns_le_1 hs_nn
        _ = s := one_mul s
      nlinarith
    have hT_eq : T = M * lmax := by dsimp [M]; field_simp [hlmax_pos.ne']
    exact hΓ_le_T.trans (hT_eq ▸ mul_le_mul_of_nonneg_right hM_le_sq hlmax_pos.le)

/-- Per-step invariant preservation and $n$-step output guarantee under the modified lower
increment $\delta_\varepsilon = (1 - r - \varepsilon)/n$ (with $A_0 = (\delta m / r) I$ using
the unshifted $\delta = (1 - r)/n$): every valid barrier state enjoys Christoffel acceptance
probability $\ge \varepsilon / m$, any accepted update preserves the original-$\delta$ potential
bounds, and any $n$-step accepted sequence satisfies
$\lambda_{\min}(\sum_i w_i a(x_i) a(x_i)^*) \ge (1 - r)^2 - \varepsilon$ together with the
effective-dimension upper operator bound. -/
theorem christoffel_modified_delta_guarantee {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1)
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2) :
    let m : ℝ := Fintype.card ι
    let r : ℝ := √((m - 1) / (n : ℝ))
    let δ : ℝ := (1 - r) / (n : ℝ)
    let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
    let J := gramOperator μ b
    let T : ℝ := realTrace J
    let M : ℝ := T / opMaxEigenvalue J
    let s : ℝ := √((M - 1) / (n : ℝ))
    let ζ : ℝ := (1 + s) / (n : ℝ)
    let A₀ : Matrix ι ι ℂ := ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
    let B₀ : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)
    (∀ (A : Matrix ι ι ℂ) (B : Ell2 𝕀 →L[ℂ] Ell2 𝕀),
        1 + 1 / (n : ℝ) ≤ M → A.PosDef → IsCoercivePos B →
        lowerPotential A ≤ r / δ → upperPotential J B ≤ s / ζ →
        ε / m ≤ (christoffelMeasure μ a).real
            {y : D | upperVerifier J B ζ (evalEll2 b y) ≤
              lowerVerifier A δ_ε (fun j ↦ a j y)} ∧
          ∀ (y : D) (w : ℝ), 0 < w →
            upperVerifier J B ζ (evalEll2 b y) ≤ w⁻¹ →
            w⁻¹ ≤ lowerVerifier A δ_ε (fun j ↦ a j y) →
            let A' := A - (δ_ε : ℂ) • (1 : Matrix ι ι ℂ) +
              (w : ℂ) • outerMatrix (fun j ↦ a j y)
            let B' := B + (ζ : ℂ) • J -
              (w : ℂ) • InnerProductSpace.rankOne ℂ (evalEll2 b y) (evalEll2 b y)
            A'.PosDef ∧ IsCoercivePos B' ∧
              lowerPotential A' ≤ lowerPotential A ∧ lowerPotential A' ≤ r / δ ∧
              upperPotential J B' ≤ upperPotential J B ∧ upperPotential J B' ≤ s / ζ ∧
              ζ⁻¹ + upperPotential J B' ≤ δ⁻¹ - lowerPotential A') ∧
      (∀ (x : Fin n → D) (w : Fin n → ℝ),
        (∀ i, 0 < w i) →
        (A₀ - ((n : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w).PosDef →
        lowerPotential
            (A₀ - ((n : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w) ≤
          r / δ →
        (if 1 + 1 / (n : ℝ) ≤ M then
            IsCoercivePos (B₀ + ((n : ℝ) * ζ : ℂ) • J - discreteGramOperator b x w) ∧
              upperPotential J (B₀ + ((n : ℝ) * ζ : ℂ) • J - discreteGramOperator b x w) ≤ s / ζ
          else ∀ i : Fin n, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / (n : ℝ)) →
        (1 - r) ^ 2 - ε ≤ minEigenvalue (discreteGramMatrix a x w) ∧
          opMaxEigenvalue (discreteGramOperator b x w) ≤ (1 + s) ^ 2 * opMaxEigenvalue J) := by
  intro m r δ δ_ε J T M s ζ A₀ B₀
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (hm.trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hr_pos, hr_lt1, hδ_pos, -, hΦ₀, hgap_A₀⟩ := modified_delta_A0_spec (ι := ι) hm hn
  have hr_pos' : 0 < r := hr_pos
  have hr_lt1' : r < 1 := hr_lt1
  have hδ_pos' : 0 < δ := hδ_pos
  have hΦ₀' : lowerPotential A₀ = r / δ := hΦ₀
  have hgap_A₀' : δ⁻¹ - lowerPotential A₀ = (n : ℝ) := hgap_A₀
  have hrε : r + ε < 1 := r_add_eps_lt_one_of_lt_sq hr_pos'.le hr_lt1' hε_lt
  have hδε_pos : 0 < δ_ε := div_pos (by linarith) hn_pos
  have hδε_lt_δ : δ_ε < δ := (div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith)
  refine ⟨fun A B hM_ge hA hB hΦA hΨB ↦ ?_, fun x w hw hAn hΦn hUp ↦
    ⟨minEigenvalue_of_modified_delta_final a hm hn hε_lt x w hAn hΦn,
      opMaxEigenvalue_of_final_upper_invariant hJ b hn1 x hw hUp⟩⟩
  obtain ⟨-, -, hζ_pos, -, hΨ₀, hgap_B₀⟩ := modified_delta_B0_spec hJ hn1 hM_ge
  have hζ_pos' : 0 < ζ := hζ_pos
  have hΨ₀' : upperPotential J B₀ = s / ζ := hΨ₀
  have hgap_B₀' : ζ⁻¹ + upperPotential J B₀ = (n : ℝ) := hgap_B₀
  have hgap_AB : ζ⁻¹ + upperPotential J B ≤ δ⁻¹ - lowerPotential A := by linarith
  have hprob := (christoffel_accept_prob_ge ha hI hb hsum hJ hA hB hn1 hε_pos hrε hζ_pos' hΦA
    hgap_AB).2
  refine ⟨hprob, fun y w hw hU hL ↦ ?_⟩
  have hΦA_ε : lowerPotential A ≤ r / δ_ε :=
    hΦA.trans ((div_le_div_iff_of_pos_left hr_pos' hδ_pos' hδε_pos).mpr hδε_lt_δ.le)
  have hδε_ub : δ_ε < (lowerPotential A)⁻¹ :=
    lt_inv_lowerPotential_of_le_div hA hr_lt1' hδε_pos hΦA_ε
  obtain ⟨hA', hΦ'⟩ := lowerPotential_rankOne_update hA hw hδε_pos hδε_ub hL
  obtain ⟨hB', -, hΨ'⟩ := upperPotential_rankOne_update hJ hB hw hζ_pos' hU
  exact ⟨hA', hB', hΦ', hΦ'.trans hΦA, hΨ', hΨ'.trans hΨB, by linarith⟩

private lemma memLp_finset_sum_christoffel {D ι : Type*} [MeasurableSpace D] {μ : Measure D}
    (s : Finset ι) {f : ι → D → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma spectralSparsification_modified_delta_orthonormal {D ι 𝕀 : Type*}
    [MeasurableSpace D] [Fintype ι] [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀]
    {μ : Measure D} {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ)
    (hI : gramMatrix μ a = 1) (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun k ↦ b k (x i)) 2) ∧
      (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2 - ε ≤
        minEigenvalue (discreteGramMatrix a x w) ∧
      opMaxEigenvalue (discreteGramOperator b x w) ≤
        (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) /
          (n : ℝ))) ^ 2 * opMaxEigenvalue (gramOperator μ b) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set r : ℝ := √((m - 1) / (n : ℝ))
  set δ : ℝ := (1 - r) / (n : ℝ)
  set δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  set J := gramOperator μ b
  set T : ℝ := realTrace J
  set M : ℝ := T / opMaxEigenvalue J
  set s : ℝ := √((M - 1) / (n : ℝ))
  set ζ : ℝ := (1 + s) / (n : ℝ)
  set A₀ : Matrix ι ι ℂ := ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  set B₀ : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (hm.trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hr_pos, hr_lt1, hδ_pos, hA₀_pos, hΦ₀, hgap_A₀⟩ := modified_delta_A0_spec (ι := ι) hm hn
  have hr_pos' : 0 < r := hr_pos
  have hr_lt1' : r < 1 := hr_lt1
  have hδ_pos' : 0 < δ := hδ_pos
  have hA₀_pos' : A₀.PosDef := hA₀_pos
  have hΦ₀' : lowerPotential A₀ = r / δ := hΦ₀
  have hgap_A₀' : δ⁻¹ - lowerPotential A₀ = (n : ℝ) := hgap_A₀
  have hrε : r + ε < 1 := r_add_eps_lt_one_of_lt_sq hr_pos'.le hr_lt1' hε_lt
  have hδε_pos : 0 < δ_ε := div_pos (by linarith) hn_pos
  have hδε_lt_δ : δ_ε < δ := (div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith)
  have hprob_pos : 0 < ε / m := div_pos hε_pos (Nat.cast_pos.mpr Fintype.card_pos)
  let LowInv (k : ℕ) (x : Fin k → D) (w : Fin k → ℝ) : Prop :=
    let Ak := A₀ - ((k : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w
    Ak.PosDef ∧ lowerPotential Ak ≤ r / δ
  let UpInv (k : ℕ) (x : Fin k → D) (w : Fin k → ℝ) : Prop :=
    if 1 + 1 / (n : ℝ) ≤ M then
      let Bk := B₀ + ((k : ℝ) * ζ : ℂ) • J - discreteGramOperator b x w
      IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ
    else ∀ i : Fin k, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / (n : ℝ)
  have h_ind : ∀ k : ℕ, ∃ (x : Fin k → D) (w : Fin k → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun j ↦ b j (x i)) 2) ∧ LowInv k x w ∧ UpInv k x w := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_⟩
      · simp only [LowInv, Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_smul, sub_zero,
          discreteGramMatrix_def, Fin.sum_univ_zero, add_zero]
        exact ⟨hA₀_pos', hΦ₀'.le⟩
      · dsimp [UpInv]; split_ifs with hM_ge
        · obtain ⟨-, -, -, hB₀_c, hΨ₀, -⟩ := modified_delta_B0_spec hJ hn1 hM_ge
          simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero,
            discreteGramOperator_def, Fin.sum_univ_zero, sub_zero]
          exact ⟨hB₀_c, hΨ₀.le⟩
        · exact fun i ↦ i.elim0
    | succ k ih =>
      obtain ⟨x, w, hw, hmem, hLow, hUp⟩ := ih
      set Ak := A₀ - ((k : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w
      set Bk := B₀ + ((k : ℝ) * ζ : ℂ) • J - discreteGramOperator b x w
      have hΦAk_ε : lowerPotential Ak ≤ r / δ_ε :=
        hLow.2.trans ((div_le_div_iff_of_pos_left hr_pos' hδ_pos' hδε_pos).mpr hδε_lt_δ.le)
      have hδε_ub : δ_ε < (lowerPotential Ak)⁻¹ :=
        lt_inv_lowerPotential_of_le_div hLow.1 hr_lt1' hδε_pos hΦAk_ε
      let U : D → ℝ := if 1 + 1 / (n : ℝ) ≤ M then fun y ↦ upperVerifier J Bk ζ (evalEll2 b y)
        else fun y ↦ ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2
      have hex_pt : ∃ x_new : D, Memℓp (fun j ↦ b j x_new) 2 ∧
          0 < lowerVerifier Ak δ_ε (fun j ↦ a j x_new) ∧
          U x_new ≤ lowerVerifier Ak δ_ε (fun j ↦ a j x_new) := by
        by_cases hM_ge : 1 + 1 / (n : ℝ) ≤ M
        · obtain ⟨-, -, hζ_pos, -, hΨ₀, hgap_B₀⟩ := modified_delta_B0_spec hJ hn1 hM_ge
          have hζ_pos' : 0 < ζ := hζ_pos
          have hΨ₀' : upperPotential J B₀ = s / ζ := hΨ₀
          have hgap_B₀' : ζ⁻¹ + upperPotential J B₀ = (n : ℝ) := hgap_B₀
          have hUp' : IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ := by
            simpa only [UpInv, hM_ge, ↓reduceIte] using hUp
          have hgap_k : ζ⁻¹ + upperPotential J Bk ≤ δ⁻¹ - lowerPotential Ak := by
            linarith [hLow.2, hUp'.2]
          have hacc := (christoffel_accept_prob_ge ha hI hb hsum hJ hLow.1 hUp'.1 hn1 hε_pos hrε
            hζ_pos' hLow.2 hgap_k).1
          have hpos_meas : 0 < (christoffelMeasure μ a).real
              {y : D | Memℓp (fun k ↦ b k y) 2 ∧
                0 < lowerVerifier Ak δ_ε (fun j ↦ a j y) ∧
                upperVerifier J Bk ζ (evalEll2 b y) ≤ lowerVerifier Ak δ_ε (fun j ↦ a j y)} :=
            hprob_pos.trans_le hacc
          have hne : {y : D | Memℓp (fun k ↦ b k y) 2 ∧
              0 < lowerVerifier Ak δ_ε (fun j ↦ a j y) ∧
              upperVerifier J Bk ζ (evalEll2 b y) ≤
                lowerVerifier Ak δ_ε (fun j ↦ a j y)}.Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hpos_meas
            linarith
          obtain ⟨y, hy⟩ := hne
          exact ⟨y, hy.1, hy.2.1, by simpa only [U, hM_ge, ↓reduceIte] using hy.2.2⟩
        · have hacc := (christoffel_accept_prob_scalar_ge ha hI hb hsum hJ hLow.1 hn1 hε_pos hrε
            hLow.2).1
          have hpos_meas : 0 < (christoffelMeasure μ a).real
              {y : D | Memℓp (fun k ↦ b k y) 2 ∧
                0 < lowerVerifier Ak δ_ε (fun j ↦ a j y) ∧
                ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2 ≤ lowerVerifier Ak δ_ε (fun j ↦ a j y)} :=
            hprob_pos.trans_le hacc
          have hne : {y : D | Memℓp (fun k ↦ b k y) 2 ∧
              0 < lowerVerifier Ak δ_ε (fun j ↦ a j y) ∧
              ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2 ≤
                lowerVerifier Ak δ_ε (fun j ↦ a j y)}.Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hpos_meas
            linarith
          obtain ⟨y, hy⟩ := hne
          exact ⟨y, hy.1, hy.2.1, by simpa only [U, hM_ge, ↓reduceIte] using hy.2.2⟩
      obtain ⟨x_new, hx_mem, hx_L_pos, hx_UL⟩ := hex_pt
      let w_new : ℝ := (lowerVerifier Ak δ_ε (fun j ↦ a j x_new))⁻¹
      have hw_new_pos : 0 < w_new := inv_pos.mpr hx_L_pos
      have hw_inv_eq : w_new⁻¹ = lowerVerifier Ak δ_ε (fun j ↦ a j x_new) := inv_inv _
      let x' : Fin (k + 1) → D := Fin.snoc x x_new
      let w' : Fin (k + 1) → ℝ := Fin.snoc w w_new
      have hw' : ∀ i, 0 < w' i := fun i ↦
        Fin.lastCases (by simpa [w'] using hw_new_pos) (fun j ↦ by simpa [w'] using hw j) i
      have hmem' : ∀ i, Memℓp (fun j ↦ b j (x' i)) 2 := fun i ↦
        Fin.lastCases (by simpa [x'] using hx_mem) (fun j ↦ by simpa [x'] using hmem j) i
      have hdisc_a : discreteGramMatrix a x' w' =
          discreteGramMatrix a x w + (w_new : ℂ) • outerMatrix (fun j ↦ a j x_new) := by
        rw [discreteGramMatrix_def, Fin.sum_univ_castSucc]; simp [x', w', discreteGramMatrix_def]
      have hdisc_b : discreteGramOperator b x' w' =
          discreteGramOperator b x w +
            (w_new : ℂ) • InnerProductSpace.rankOne ℂ (evalEll2 b x_new) (evalEll2 b x_new) := by
        rw [discreteGramOperator_def, Fin.sum_univ_castSucc]
        simp [x', w', discreteGramOperator_def]
      refine ⟨x', w', hw', hmem', ?_, ?_⟩
      · dsimp [LowInv]
        obtain ⟨hA_upd, hΦ_upd⟩ :=
          lowerPotential_rankOne_update hLow.1 hw_new_pos hδε_pos hδε_ub hw_inv_eq.le
        have hAk_eq : A₀ - (((k + 1 : ℕ) : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) +
            discreteGramMatrix a x' w' = Ak - (δ_ε : ℂ) • (1 : Matrix ι ι ℂ) +
              (w_new : ℂ) • outerMatrix (fun j ↦ a j x_new) := by
          rw [hdisc_a]; ext j₁ j₂; simp [Ak, add_mul, add_smul, sub_eq_add_neg]; ring
        exact hAk_eq ▸ ⟨hA_upd, hΦ_upd.trans hLow.2⟩
      · dsimp [UpInv]; split_ifs with hM_ge
        · obtain ⟨-, -, hζ_pos, -, -, -⟩ := modified_delta_B0_spec hJ hn1 hM_ge
          have hζ_pos' : 0 < ζ := hζ_pos
          have hUp' : IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ := by
            simpa only [UpInv, hM_ge, ↓reduceIte] using hUp
          have hU_bound : upperVerifier J Bk ζ (evalEll2 b x_new) ≤ w_new⁻¹ := by
            rw [hw_inv_eq]; simpa only [U, hM_ge, ↓reduceIte] using hx_UL
          obtain ⟨hB_upd, -, hΨ_upd⟩ :=
            upperPotential_rankOne_update hJ hUp'.1 hw_new_pos hζ_pos' hU_bound
          have hBk_eq : B₀ + (((k + 1 : ℕ) : ℝ) * ζ : ℂ) • J - discreteGramOperator b x' w' =
              Bk + (ζ : ℂ) • J - (w_new : ℂ) •
                InnerProductSpace.rankOne ℂ (evalEll2 b x_new) (evalEll2 b x_new) := by
            rw [hdisc_b]; refine ContinuousLinearMap.ext fun v ↦ ?_
            simp only [Bk, add_apply, sub_apply, smul_apply, Nat.cast_add, Nat.cast_one,
              Complex.ofReal_add]
            module
          exact hBk_eq ▸ ⟨hB_upd, hΨ_upd.trans hUp'.2⟩
        · have hUp' : ∀ i : Fin k, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / (n : ℝ) := by
            simpa only [UpInv, hM_ge, ↓reduceIte] using hUp
          have hT_pos : 0 < T := by
            have := nontrivial_ell2_local 𝕀
            have hone_ne : (1 : Ell2 𝕀 →L[ℂ] Ell2 𝕀) ≠ 0 := one_ne_zero
            have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one hone_ne
            change 0 < realTrace (J ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
            simpa [T] using h1
          intro i; refine Fin.lastCases ?_ (fun j ↦ by simpa [x', w'] using hUp' j) i
          simp only [x', w', Fin.snoc_last]
          have hU_bound : ((n : ℝ) / T) * ‖evalEll2 b x_new‖ ^ 2 ≤ w_new⁻¹ := by
            rw [hw_inv_eq]; simpa only [U, hM_ge, ↓reduceIte] using hx_UL
          have hmul := mul_le_mul_of_nonneg_left hU_bound hw_new_pos.le
          rw [mul_inv_cancel₀ hw_new_pos.ne'] at hmul; rw [le_div_iff₀ hn_pos]
          have hmul2 := mul_le_mul_of_nonneg_right hmul hT_pos.le
          have hsimp : w_new * (((n : ℝ) / T) * ‖evalEll2 b x_new‖ ^ 2) * T =
              w_new * ‖evalEll2 b x_new‖ ^ 2 * n := by field_simp [hT_pos.ne']
          linarith
  obtain ⟨x, w, hw, hmem, hLow, hUp⟩ := h_ind n
  obtain ⟨-, hout⟩ := christoffel_modified_delta_guarantee ha hI hb hsum hJ hm hn hε_pos hε_lt
  obtain ⟨hmin, hmax⟩ := hout x w hw hLow.1 hLow.2 hUp
  exact ⟨x, w, hw, hmem, hmin, hmax⟩

/-- Dual-set spectral sparsification under the modified lower increment
$\delta_\varepsilon = (1 - r - \varepsilon)/n$ for general positive-definite Gram matrices
$I = \int_D a(x) a(x)^* \, d\mu(x)$ of size $m \ge 2$ and $0 < \varepsilon < (1 - r)^2$. -/
theorem spectralSparsification_modified_delta {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D} {a : ι → D → ℂ} {b : 𝕀 → D → ℂ}
    (ha : ∀ j, MemLp (a j) 2 μ) (hb : ∀ k, MemLp (b k) 2 μ) (hI : (gramMatrix μ a).PosDef)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun k ↦ b k (x i)) 2) ∧
      ((1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2 - ε) *
          minEigenvalue (gramMatrix μ a) ≤
        minEigenvalue (discreteGramMatrix a x w) ∧
      opMaxEigenvalue (discreteGramOperator b x w) ≤
        (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) /
          (n : ℝ))) ^ 2 * opMaxEigenvalue (gramOperator μ b) := by
  classical
  obtain ⟨S, hS, hSS, hSinv⟩ := exists_posDef_sq_eq hI
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  let a_tilde : ι → D → ℂ := fun r y ↦ (S⁻¹ *ᵥ fun k ↦ a k y) r
  have ha_tilde : ∀ r, MemLp (a_tilde r) 2 μ := fun r ↦ by
    have hfun : a_tilde r = ∑ k : ι, S⁻¹ r k • a k := by ext y; simp [a_tilde, mulVec, dotProduct]
    rw [hfun]
    exact memLp_finset_sum_christoffel Finset.univ fun k _ ↦ (ha k).const_smul (S⁻¹ r k)
  have hI_tilde : gramMatrix μ a_tilde = 1 := by
    rw [← mul_gramMatrix_conjTranspose ha S⁻¹, hS.inv.isHermitian.eq, hSinv]
  obtain ⟨x, w, hw, hmem, hlow, hup⟩ :=
    spectralSparsification_modified_delta_orthonormal ha_tilde hI_tilde hb hsum hJ hm hn
      hε_pos hε_lt
  refine ⟨x, w, hw, hmem, ?_, hup⟩
  have hG_eq : S * discreteGramMatrix a_tilde x w * S = discreteGramMatrix a x w := by
    nth_rw 2 [← hS.isHermitian.eq]; rw [mul_discreteGramMatrix_conjTranspose S a_tilde x w]
    have ha_back : (fun r y ↦ (S *ᵥ fun k ↦ a_tilde k y) r) = a := by
      ext r y
      have h1 : (S *ᵥ fun k ↦ (S⁻¹ *ᵥ fun l ↦ a l y) k) = (S * S⁻¹) *ᵥ fun l ↦ a l y := by
        rw [mulVec_mulVec]
      simp [a_tilde, h1, Matrix.mul_nonsing_inv S hdetS]
    rw [ha_back]
  have hmin_I_pos : 0 < minEigenvalue (gramMatrix μ a) := minEigenvalue_pos_of_posDef hI
  have hconj := minEigenvalue_conj_posDef_sq_ge hI hS hSS
    (posSemidef_discreteGramMatrix a_tilde x fun i ↦ (hw i).le)
  rw [hG_eq] at hconj; exact (mul_le_mul_of_nonneg_right hlow hmin_I_pos.le).trans hconj

/-- Specialization of modified-$\delta_\varepsilon$ spectral sparsification and per-step
Christoffel acceptance probability at $\varepsilon = (1 - r)^2 / 2$, halving the lower eigenvalue
constant to $\frac{1}{2} (1 - r)^2$ while guaranteeing per-step Christoffel acceptance probability
at least $(1 - r)^2 / (2 m)$. -/
theorem spectralSparsification_modified_delta_half {D ι 𝕀 : Type*} [MeasurableSpace D]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hb : ∀ k, MemLp (b k) 2 μ)
    (hI : (gramMatrix μ a).PosDef) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) :
    let m : ℝ := Fintype.card ι
    let r : ℝ := √((m - 1) / (n : ℝ))
    let δ : ℝ := (1 - r) / (n : ℝ)
    let δ_half : ℝ := (1 - r - (1 - r) ^ 2 / 2) / (n : ℝ)
    (gramMatrix μ a = 1 →
        ∀ (A : Matrix ι ι ℂ) (B : Ell2 𝕀 →L[ℂ] Ell2 𝕀) (ζ : ℝ),
          A.PosDef → IsCoercivePos B → 0 < ζ →
          lowerPotential A ≤ r / δ →
          ζ⁻¹ + upperPotential (gramOperator μ b) B ≤ δ⁻¹ - lowerPotential A →
          (1 - r) ^ 2 / (2 * m) ≤
            (christoffelMeasure μ a).real
              {y : D | upperVerifier (gramOperator μ b) B ζ (evalEll2 b y) ≤
                lowerVerifier A δ_half (fun j ↦ a j y)}) ∧
      ∃ (x : Fin n → D) (w : Fin n → ℝ),
        (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun k ↦ b k (x i)) 2) ∧
        ((1 - r) ^ 2 / 2) * minEigenvalue (gramMatrix μ a) ≤
          minEigenvalue (discreteGramMatrix a x w) ∧
        opMaxEigenvalue (discreteGramOperator b x w) ≤
          (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) /
            (n : ℝ))) ^ 2 * opMaxEigenvalue (gramOperator μ b) := by
  intro m r δ δ_half
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (hm.trans hn)
  obtain ⟨hr_pos, hr_lt1, -, -, -, -⟩ := modified_delta_A0_spec (ι := ι) hm hn
  have hr_pos' : 0 < r := hr_pos
  have hr_lt1' : r < 1 := hr_lt1
  have h1r_sq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr_lt1')
  have hε_pos : 0 < (1 - r) ^ 2 / 2 := half_pos h1r_sq_pos
  have hε_lt : (1 - r) ^ 2 / 2 < (1 - r) ^ 2 := half_lt_self h1r_sq_pos
  have hrε : r + (1 - r) ^ 2 / 2 < 1 := r_add_eps_lt_one_of_lt_sq hr_pos'.le hr_lt1' hε_lt
  refine ⟨fun hI1 A B ζ hA hB hζ hΦ hgap ↦ ?_, ?_⟩
  · have hacc := (christoffel_accept_prob_ge ha hI1 hb hsum hJ hA hB hn1 hε_pos hrε hζ hΦ hgap).2
    have heq : ((1 - r) ^ 2 / 2) / m = (1 - r) ^ 2 / (2 * m) := by ring
    exact heq ▸ hacc
  · obtain ⟨x, w, hw, hmem, hlow, hup⟩ :=
      spectralSparsification_modified_delta ha hb hI hsum hJ hm hn hε_pos hε_lt
    refine ⟨x, w, hw, hmem, ?_, hup⟩
    have heq : (1 - r) ^ 2 - (1 - r) ^ 2 / 2 = (1 - r) ^ 2 / 2 := by ring
    exact heq ▸ hlow

end ShiftedAcceptance

/-! ### Unshifted-$\delta$ Christoffel Acceptance Probability -/

section UnshiftedAcceptance

private lemma mul_sub_lowerPotential_le_integral_lowerVerifier {D ι : Type*} [MeasurableSpace D]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] {μ : Measure D} {a : ι → D → ℂ}
    (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1) {A : Matrix ι ι ℂ}
    (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ) (hδ_ub : δ < (lowerPotential A)⁻¹) :
    (lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) / lowerPotential A) *
        (δ⁻¹ - lowerPotential A) ≤
      ∫ x, lowerVerifier A δ (fun j ↦ a j x) ∂μ := by
  have hAδ := posDef_sub_smul_one_of_lt_inv_lowerPotential hA hδ_ub
  set Y : Matrix ι ι ℂ := A⁻¹
  set Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  set ΔΦ : ℝ := lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A
  have hΔΦ_pos : 0 < ΔΦ := sub_pos.mpr (lowerPotential_lt_lowerPotential_sub hA hδ hAδ)
  have hZY_diff : Z - Y = (δ : ℂ) • (Y * Z) := inv_sub_smul_one_sub_inv hA hAδ
  have hΔΦ_eq : ΔΦ = δ * (Y * Z).trace.re := by
    dsimp [ΔΦ]
    rw [lowerPotential_def, lowerPotential_def]
    change Z.trace.re - Y.trace.re = δ * (Y * Z).trace.re
    rw [← Complex.sub_re, ← Matrix.trace_sub, hZY_diff, Matrix.trace_smul, smul_eq_mul]; simp
  have hZ2_eq : Z ^ 2 = Y * Z + (δ : ℂ) • (Y * Z ^ 2) := inv_sub_smul_one_sq hA hAδ
  have hcs := sq_re_trace_mul_le_mul_sq hA.inv hAδ.inv.isHermitian
  have htr_cs : Z.trace.re * (Y * Z).trace.re ≤ Y.trace.re * (Z ^ 2).trace.re := by
    have hZ_re : Z.trace.re = Y.trace.re + δ * (Y * Z).trace.re := by
      simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re]
        using congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) (sub_eq_iff_eq_add'.mp hZY_diff)
    have hZ2_re : (Z ^ 2).trace.re = (Y * Z).trace.re + δ * (Y * Z ^ 2).trace.re := by
      simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re]
        using congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) hZ2_eq
    have hcsδ := mul_le_mul_of_nonneg_left hcs hδ.le
    have hid : Y.trace.re * (Z ^ 2).trace.re - Z.trace.re * (Y * Z).trace.re =
        δ * (Y.trace.re * (Y * Z ^ 2).trace.re) - δ * ((Y * Z).trace.re) ^ 2 := by
      rw [hZ_re, hZ2_re]; ring
    linarith
  have hint_Z2 := integrable_re_dotProduct_mulVec ha (Z ^ 2)
  have hint_Z := integrable_re_dotProduct_mulVec ha Z
  have h_int_Z2 :
      (∫ x, (star (fun j ↦ a j x) ⬝ᵥ ((Z ^ 2) *ᵥ fun j ↦ a j x)).re ∂μ) = (Z ^ 2).trace.re := by
    rw [integral_re_dotProduct_mulVec_eq_trace ha (Z ^ 2), hI, Matrix.one_mul]
  have h_int_Z :
      (∫ x, (star (fun j ↦ a j x) ⬝ᵥ (Z *ᵥ fun j ↦ a j x)).re ∂μ) = Z.trace.re := by
    rw [integral_re_dotProduct_mulVec_eq_trace ha Z, hI, Matrix.one_mul]
  have h_int_L :
      ∫ x, lowerVerifier A δ (fun j ↦ a j x) ∂μ = (Z ^ 2).trace.re / ΔΦ - Z.trace.re := by
    simp_rw [lowerVerifier_def, div_eq_inv_mul]
    rw [integral_sub (hint_Z2.const_mul ΔΦ⁻¹) hint_Z, integral_const_mul, h_int_Z2, h_int_Z,
      mul_comm]
  have hY_pos_tr : 0 < Y.trace.re := by
    have hp := lowerPotential_pos hA; rwa [lowerPotential_def] at hp
  have hmul : (Z.trace.re * δ⁻¹ - Z.trace.re * Y.trace.re) * ΔΦ ≤
      ((Z ^ 2).trace.re - Z.trace.re * ΔΦ) * Y.trace.re := by
    rw [hΔΦ_eq]
    have h1 : (Z.trace.re * δ⁻¹ - Z.trace.re * Y.trace.re) * (δ * (Y * Z).trace.re) =
        Z.trace.re * (Y * Z).trace.re - δ * Z.trace.re * Y.trace.re * (Y * Z).trace.re := by
      field_simp [hδ.ne']
    have h2 : ((Z ^ 2).trace.re - Z.trace.re * (δ * (Y * Z).trace.re)) * Y.trace.re =
        Y.trace.re * (Z ^ 2).trace.re - δ * Z.trace.re * Y.trace.re * (Y * Z).trace.re := by ring
    linarith
  rw [h_int_L, lowerPotential_def, lowerPotential_def]
  change (Z.trace.re / Y.trace.re) * (δ⁻¹ - Y.trace.re) ≤ (Z ^ 2).trace.re / ΔΦ - Z.trace.re
  calc (Z.trace.re / Y.trace.re) * (δ⁻¹ - Y.trace.re)
      = (Z.trace.re * δ⁻¹ - Z.trace.re * Y.trace.re) / Y.trace.re := by
          field_simp [hY_pos_tr.ne']
    _ ≤ ((Z ^ 2).trace.re - Z.trace.re * ΔΦ) / ΔΦ :=
          (div_le_div_iff₀ hY_pos_tr hΔΦ_pos).mpr (by simpa [mul_comm] using hmul)
    _ = (Z ^ 2).trace.re / ΔΦ - Z.trace.re := by field_simp [hΔΦ_pos.ne']

/-- Unshifted Christoffel acceptance probability bound: keeping $\delta = (1 - r)/n$ with exact
potential preservation $\Phi(A) = r / \delta$ (so $\delta^{-1} - \Phi(A) = n$) and
$\zeta^{-1} + \Psi(B) \le n$ gives single-step Christoffel acceptance probability at least
$r (1 - r)^2 / |\iota|^2$. -/
theorem christoffel_accept_prob_unshifted_ge {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1)
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) {A : Matrix ι ι ℂ} (hA : A.PosDef)
    {B : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hB : IsCoercivePos B) {n : ℕ} (hn : 1 ≤ n) {r ζ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hζ : 0 < ζ)
    (hΦ : lowerPotential A = r / ((1 - r) / (n : ℝ)))
    (hΨ : ζ⁻¹ + upperPotential (gramOperator μ b) B ≤ (n : ℝ)) :
    let δ : ℝ := (1 - r) / (n : ℝ)
    r * (1 - r) ^ 2 / (Fintype.card ι : ℝ) ^ 2 ≤
      (christoffelMeasure μ a).real
        {x : D | upperVerifier (gramOperator μ b) B ζ (evalEll2 b x) ≤
          lowerVerifier A δ (fun j ↦ a j x)} := by
  intro δ
  set m : ℝ := (Fintype.card ι : ℝ)
  have _ := hr0
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hδ_pos : 0 < δ := div_pos h1r_pos hn_pos
  have hΦ_pos : 0 < lowerPotential A := lowerPotential_pos hA
  have hδ_ub : δ < (lowerPotential A)⁻¹ := lt_inv_lowerPotential_of_le_div hA hr1 hδ_pos hΦ.le
  have hAδ := posDef_sub_smul_one_of_lt_inv_lowerPotential hA hδ_ub
  set Y : Matrix ι ι ℂ := A⁻¹
  set Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  have hY_herm : Y.IsHermitian := hA.inv.isHermitian
  have hY2_pos : (Y ^ 2).PosDef := by
    have hY2_psd : (Y ^ 2).PosSemidef := by
      rw [sq]; nth_rw 2 [← hY_herm.eq]; exact Matrix.posSemidef_self_mul_conjTranspose Y
    have hdetY : Y.det ≠ 0 := (hA.inv.posSemidef.posDef_iff_det_ne_zero).mp hA.inv
    exact (hY2_psd.posDef_iff_det_ne_zero).mpr
      (by rw [sq, Matrix.det_mul]; exact mul_ne_zero hdetY hdetY)
  have hYZ_ge_Y2 : (Y ^ 2).trace.re ≤ (Y * Z).trace.re := by
    have hZY : Z - Y = (δ : ℂ) • (Y * Z) := inv_sub_smul_one_sub_inv hA hAδ
    have hmul : Y * Z - Y ^ 2 = (δ : ℂ) • (Y ^ 2 * Z) := by
      calc Y * Z - Y ^ 2 = Y * (Z - Y) := by rw [Matrix.mul_sub, sq]
        _ = (δ : ℂ) • (Y ^ 2 * Z) := by rw [hZY, Matrix.mul_smul, ← Matrix.mul_assoc, ← sq]
    have htr := congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) hmul
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr
    have hpos := mul_pos hδ_pos (re_trace_mul_pos_of_posDef hY2_pos hAδ.inv)
    linarith
  have hY2_cs : (Y.trace.re) ^ 2 / m ≤ (Y ^ 2).trace.re := by
    have hcs := sq_abs_trace_mul_le hA.inv.isHermitian Matrix.isHermitian_one
    have h1_tr : ((1 : Matrix ι ι ℂ) ^ 2).trace.re = m := by
      rw [one_pow, Matrix.trace_one]; simp [m]
    rw [Matrix.mul_one, sq_abs, h1_tr] at hcs
    exact (div_le_iff₀ hm_pos).mpr hcs
  have hY_tr_eq : Y.trace.re = r / δ := by rw [← lowerPotential_def, hΦ]
  have hY_tr_pos : 0 < Y.trace.re := by rw [← lowerPotential_def]; exact hΦ_pos
  have hZ_sub_Y : (r / m) * Y.trace.re ≤ Z.trace.re - Y.trace.re := by
    have hdiff : Z.trace.re - Y.trace.re = δ * (Y * Z).trace.re := by
      rw [← Complex.sub_re, ← Matrix.trace_sub, inv_sub_smul_one_sub_inv hA hAδ,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    calc (r / m) * Y.trace.re
        = (δ / m) * (Y.trace.re) ^ 2 := by
            rw [hY_tr_eq]; field_simp [hδ_pos.ne', hm_pos.ne']
      _ = δ * ((Y.trace.re) ^ 2 / m) := by ring
      _ ≤ δ * (Y ^ 2).trace.re := mul_le_mul_of_nonneg_left hY2_cs hδ_pos.le
      _ ≤ δ * (Y * Z).trace.re := mul_le_mul_of_nonneg_left hYZ_ge_Y2 hδ_pos.le
      _ = Z.trace.re - Y.trace.re := hdiff.symm
  have hratio_ge : 1 + r / m ≤ lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) /
      lowerPotential A := by
    rw [lowerPotential_def, lowerPotential_def]
    change 1 + r / m ≤ Z.trace.re / Y.trace.re
    have hdiv := div_le_div_of_nonneg_right hZ_sub_Y hY_tr_pos.le
    rw [mul_div_cancel_right₀ _ hY_tr_pos.ne', sub_div, div_self hY_tr_pos.ne'] at hdiv
    linarith
  have hgap_n : δ⁻¹ - lowerPotential A = (n : ℝ) := by
    rw [hΦ]; dsimp [δ]; field_simp [hn_pos.ne', h1r_pos.ne']
  have hint_L_ge := mul_sub_lowerPotential_le_integral_lowerVerifier ha hI hA hδ_pos hδ_ub
  rw [hgap_n] at hint_L_ge
  have hL_ge : (n : ℝ) + r * (n : ℝ) / m ≤ ∫ x, lowerVerifier A δ (fun j ↦ a j x) ∂μ := by
    have h1 : (1 + r / m) * (n : ℝ) = (n : ℝ) + r * (n : ℝ) / m := by ring
    exact h1 ▸ (mul_le_mul_of_nonneg_right hratio_ge hn_pos.le).trans hint_L_ge
  obtain ⟨hint_L, -⟩ := sub_lowerPotential_lt_integral_lowerVerifier ha hI hA hδ_pos hδ_ub
  obtain ⟨hint_U, hlt_U⟩ :=
    integral_upperVerifier_lt_add_upperPotential hb hsum hJ hB hζ
  set L : D → ℝ := fun x ↦ lowerVerifier A δ (fun j ↦ a j x)
  set U : D → ℝ := fun x ↦ upperVerifier (gramOperator μ b) B ζ (evalEll2 b x)
  set E : Set D := {x : D | U x ≤ L x}
  set T : Set D := toMeasurable (christoffelMeasure μ a) E
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable (christoffelMeasure μ a) E
  have hE_sub_T : E ⊆ T := subset_toMeasurable (christoffelMeasure μ a) E
  set C : ℝ := m / (δ * (1 - r))
  have hC_pos : 0 < C := div_pos hm_pos (mul_pos hδ_pos h1r_pos)
  have h_pw : ∀ x : D, L x - U x ≤ C * T.indicator (christoffelDensity a) x := fun x ↦ by
    by_cases hxT : x ∈ T
    · rw [Set.indicator_of_mem hxT]
      calc L x - U x
          ≤ L x := sub_le_self _ (upperVerifier_nonneg hJ hB hζ (evalEll2 b x))
        _ ≤ (1 / (δ * (1 - r))) * ∑ j : ι, ‖a j x‖ ^ 2 :=
              lowerVerifier_le_norm_sq_div hA hr1 hδ_pos hΦ.le (fun j ↦ a j x)
        _ = C * christoffelDensity a x := by
              rw [christoffelDensity_def]; dsimp [C, m]; field_simp [hm_pos.ne']
    · rw [Set.indicator_of_notMem hxT, mul_zero]
      have hxE : x ∉ E := fun h ↦ hxT (hE_sub_T h)
      have hgt : L x < U x := not_le.mp hxE
      linarith
  have hint_ind : Integrable (fun x ↦ C * T.indicator (christoffelDensity a) x) μ :=
    ((integrable_christoffelDensity ha).indicator hT_meas).const_mul C
  have hint_le : (∫ x, (L x - U x) ∂μ) ≤ ∫ x, C * T.indicator (christoffelDensity a) x ∂μ :=
    integral_mono (hint_L.sub hint_U) hint_ind h_pw
  rw [integral_sub hint_L hint_U, integral_const_mul,
    ← christoffelMeasure_real_eq_integral_indicator_toMeasurable ha E] at hint_le
  have hlt_rhs : r * (n : ℝ) / m < C * (christoffelMeasure μ a).real E := by linarith
  have hdiv : (r * (n : ℝ) / m) / C ≤ (christoffelMeasure μ a).real E :=
    ((div_lt_iff₀ hC_pos).mpr (by linarith)).le
  have hsimp : (r * (n : ℝ) / m) / C = r * (1 - r) ^ 2 / m ^ 2 := by
    dsimp [C, δ]
    field_simp [hm_pos.ne', hn_pos.ne', h1r_pos.ne']
  rwa [hsimp] at hdiv

end UnshiftedAcceptance

/-! ### Woodbury Identities for Fast Upper-Verifier Computation -/

section WoodburyIdentities

/-- Invertibility equivalence between $D - M M^*$ and its smaller capacitance matrix
$I - M^* D^{-1} M$. -/
theorem isUnit_sub_mul_conjTranspose_iff {κ ι' : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] {D_mat : Matrix κ κ ℂ} (hD : IsUnit D_mat)
    (M : Matrix κ ι' ℂ) :
    IsUnit (D_mat - M * Mᴴ) ↔ IsUnit ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M) := by
  have h1 : D_mat - M * Mᴴ = D_mat + (-M) * Mᴴ := by rw [Matrix.neg_mul, sub_eq_add_neg]
  have h2 : (1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M = 1 + Mᴴ * D_mat⁻¹ * (-M) := by
    rw [Matrix.mul_neg, sub_eq_add_neg]
  rw [h1, h2]
  exact Matrix.isUnit_add_mul_iff (-M) Mᴴ hD

/-- When both $D$ and $D - M M^*$ are positive definite, the capacitance matrix
$I - M^* D^{-1} M$ is automatically invertible. -/
theorem isUnit_one_sub_conjTranspose_mul_inv_mul_of_posDef {κ ι' : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] {D_mat : Matrix κ κ ℂ} {M : Matrix κ ι' ℂ}
    (hD : D_mat.PosDef) (hDM : (D_mat - M * Mᴴ).PosDef) :
    IsUnit ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M) :=
  (isUnit_sub_mul_conjTranspose_iff hD.isUnit M).mp hDM.isUnit

/-- Subtractive Woodbury matrix identity:
$(D - M M^*)^{-1} = D^{-1} + D^{-1} M (I - M^* D^{-1} M)^{-1} M^* D^{-1}$. -/
theorem matrix_woodbury_sub {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι']
    [DecidableEq ι'] {D_mat : Matrix κ κ ℂ} (hD : IsUnit D_mat) {M : Matrix κ ι' ℂ}
    (hC : IsUnit ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)) :
    IsUnit (D_mat - M * Mᴴ) ∧
      (D_mat - M * Mᴴ)⁻¹ =
        D_mat⁻¹ + D_mat⁻¹ * M * ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)⁻¹ * Mᴴ * D_mat⁻¹ := by
  have hDM : IsUnit (D_mat - M * Mᴴ) := (isUnit_sub_mul_conjTranspose_iff hD M).mpr hC
  refine ⟨hDM, ?_⟩
  have h1 : D_mat - M * Mᴴ = D_mat + (-M) * Mᴴ := by rw [Matrix.neg_mul, sub_eq_add_neg]
  have h2 : (1 : Matrix ι' ι' ℂ) + Mᴴ * D_mat⁻¹ * (-M) = 1 - Mᴴ * D_mat⁻¹ * M := by
    rw [Matrix.mul_neg, sub_eq_add_neg]
  have hC' : IsUnit ((1 : Matrix ι' ι' ℂ) + Mᴴ * D_mat⁻¹ * (-M)) := h2.symm ▸ hC
  rw [h1, Matrix.woodbury_inv_add_mul hD hC', h2, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]

/-- Positive-definite form of the subtractive Woodbury identity requiring no separate
capacitance-invertibility hypothesis. -/
theorem matrix_woodbury_sub_of_posDef {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι']
    [DecidableEq ι'] {D_mat : Matrix κ κ ℂ} {M : Matrix κ ι' ℂ}
    (hD : D_mat.PosDef) (hDM : (D_mat - M * Mᴴ).PosDef) :
    (D_mat - M * Mᴴ)⁻¹ =
      D_mat⁻¹ + D_mat⁻¹ * M * ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)⁻¹ * Mᴴ * D_mat⁻¹ :=
  (matrix_woodbury_sub hD.isUnit (isUnit_one_sub_conjTranspose_mul_inv_mul_of_posDef hD hDM)).2

/-- Woodbury trace identity:
$\mathrm{Tr}(J (D - M M^*)^{-1}) = \mathrm{Tr}(J D^{-1})
  + \mathrm{Tr}((I - M^* D^{-1} M)^{-1} (M^* D^{-1} J D^{-1} M))$. -/
theorem trace_mul_woodbury_sub {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι']
    [DecidableEq ι'] (J_mat : Matrix κ κ ℂ) {D_mat : Matrix κ κ ℂ} (hD : IsUnit D_mat)
    {M : Matrix κ ι' ℂ} (hC : IsUnit ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)) :
    (J_mat * (D_mat - M * Mᴴ)⁻¹).trace =
      (J_mat * D_mat⁻¹).trace +
        (((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)⁻¹ *
          (Mᴴ * D_mat⁻¹ * J_mat * D_mat⁻¹ * M)).trace := by
  set K : Matrix ι' ι' ℂ := ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)⁻¹
  rw [(matrix_woodbury_sub hD hC).2, Matrix.mul_add, Matrix.trace_add]
  congr 1
  have h_assoc1 : J_mat * (D_mat⁻¹ * M * K * Mᴴ * D_mat⁻¹) =
      (J_mat * D_mat⁻¹ * M) * (K * Mᴴ * D_mat⁻¹) := by
    simp only [Matrix.mul_assoc]
  have h_assoc2 : (K * Mᴴ * D_mat⁻¹) * (J_mat * D_mat⁻¹ * M) =
      K * (Mᴴ * D_mat⁻¹ * J_mat * D_mat⁻¹ * M) := by
    simp only [Matrix.mul_assoc]
  rw [h_assoc1, Matrix.trace_mul_comm, h_assoc2]

/-- Associative $O(N i)$ Woodbury matrix-vector product identity:
$(D - M M^*)^{-1} v = D^{-1} v + D^{-1} (M ((I - M^* D^{-1} M)^{-1} (M^* (D^{-1} v))))$. -/
theorem woodbury_sub_mulVec {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι']
    [DecidableEq ι'] {D_mat : Matrix κ κ ℂ} (hD : IsUnit D_mat) {M : Matrix κ ι' ℂ}
    (hC : IsUnit ((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)) (v : κ → ℂ) :
    (D_mat - M * Mᴴ)⁻¹ *ᵥ v =
      D_mat⁻¹ *ᵥ v +
        D_mat⁻¹ *ᵥ (M *ᵥ (((1 : Matrix ι' ι' ℂ) - Mᴴ * D_mat⁻¹ * M)⁻¹ *ᵥ
          (Mᴴ *ᵥ (D_mat⁻¹ *ᵥ v)))) := by
  rw [(matrix_woodbury_sub hD hC).2, Matrix.add_mulVec]
  simp only [← Matrix.mulVec_mulVec]

end WoodburyIdentities

end Papers.arxiv_2602_18719
