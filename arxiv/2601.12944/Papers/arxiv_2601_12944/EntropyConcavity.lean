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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2601_12944.DirichletMonotonicity
public import Papers.arxiv_2601_12944.SharpnessFunctional

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Concavity of Tsallis Entropy along the Heat Flow (Theorem 1 & Corollary 2)

Second-order temporal convexity of $\int_E u_t^2\,dx$, main Theorem 1,
Corollary 2 (generalized de Bruijn identity and $q$-Fisher monotonicity), and sharpness of the
endpoint $q = 3$ from Lukang Sun, *Concavity of Tsallis Entropy and Tsallis Entropy Power along Heat
Flow* (`arXiv:2601.12944v3`):
- $\frac{d^2}{dt^2} \int_E u_t(x)^2\,dx \ge 0$ for $\delta \in [-1/3, 1]$ ($d = 1$ and general
  finite-dimensional $E$) and $\frac{d^2}{dt^2} \int_E u_t(x)^2\,dx \le 0$ for $\delta > 1$
  ($d = 1$ under $u_s^2 \in L^1(E)$);
- Generalized de Bruijn identity $\frac{d}{dt} S_q(\phi_t) = I_q(\phi_t)$
  (`hasDerivAt_tsallisEntropyReal_heatFlow`) and $q$-Fisher monotonicity $\frac{d}{dt} I_q(\phi_t)
  \le 0$ (Corollary 2);
- $\frac{d^2}{dt^2} S_q(\phi_t) \le 0$ and `ConcaveOn ℝ (Set.Ioi 0)` of $t \mapsto S_q(\phi_t)$
  for $q \in (0, 3]$ ($d = 1$) and $q \in [1, 3]$ (general finite-dimensional $E$), with Shannon
  boundary $q = 1$ assuming $\phi_s \log \phi_s \in L^1(E)$ ($s > 0$) and sub-unit $q \in (0, 1)$
  ($d = 1$) assuming $\phi_s^q \in L^1(E)$ ($s > 0$), plus polynomial-moment and
  `HasFiniteSecondMoment` corollaries;
- Endpoint sharpness at $q = 3$ (`sharpness_tsallisEntropy_endpoint_three`) via
  `sharpness_functional_endpoint_three`;
- One-sided Shannon limit $\lim_{q \to 1^+} S_q(\phi_t) = H(\phi_t)$ along the heat flow;
- Witness `cauchy1D_finite_heatFlow_entropy_witness` showing the 1D Cauchy density satisfies
  finite heat-flow entropy and concavity despite infinite second moment, and counterexample
  `erratum_heavyTail_shannon_counterexample` showing $\phi_t \log \phi_t \notin L^1$ for all
  $t > 0$ when $\phi_0(x) = (2(|x| + e)(\log(|x| + e))^2)^{-1}$;
- Non-vacuity witness on 1D/2D Gaussians and a $C^2$ periodic function on
  `MeasureTheory.unitCube 2`.

## Main declarations

- `secondDeriv_integral_sq_transformedDensity_nonneg_oneDim`,
  `secondDeriv_integral_sq_transformedDensity_nonneg_multiDim`,
  `secondDeriv_integral_sq_transformedDensity_nonpos_oneDim_of_one_lt`.
- `qFisherInfo_one_heatFlow_eq`, `hasDerivAt_tsallisEntropyReal_heatFlow_of_ne_one`,
  `hasDerivAt_tsallisEntropyReal_heatFlow`, `deriv_qFisherInfo_heatFlow_nonpos_multiDim`,
  `deriv_qFisherInfo_heatFlow_nonpos_oneDim`, `deriv_qFisherInfo_heatFlow_nonpos_oneDim_of_moment`,
  `deriv_qFisherInfo_heatFlow_nonpos_oneDim_of_hasFiniteSecondMoment`.
- `secondDeriv_shannonDiffEntropy_nonpos`, `shannonDiffEntropy_concave`,
  `secondDeriv_shannonDiffEntropy_nonpos_of_hasFiniteSecondMoment`,
  `shannonDiffEntropy_concave_of_hasFiniteSecondMoment`.
- `tsallisEntropy_concave_of_one_lt_oneDim`, `tsallisEntropy_concave_of_one_lt_multiDim`,
  `tsallisEntropy_concave_and_secondDeriv_of_lt_one_oneDim`,
  `secondDeriv_tsallisEntropyReal_nonpos_oneDim`, `secondDeriv_tsallisEntropyReal_nonpos_multiDim`,
  `tsallisEntropy_concave_oneDim`, `tsallisEntropy_concave_multiDim`,
  `*_of_moment`, and `*_of_hasFiniteSecondMoment` corollaries.
- `sharpness_tsallisEntropy_endpoint_three`.
- `tendsto_tsallisEntropyReal_heatFlow_nhdsGT_one`,
  `tendsto_tsallisEntropyReal_heatFlow_nhdsGT_one_of_hasFiniteSecondMoment`.
- `tsallisEntropyReal_heatFlow_eq_diffTsallisEntropy`.
- `cauchy1D_finite_heatFlow_entropy_witness`, `erratum_heavyTail_shannon_counterexample`,
  `nonVacuity_gaussian_witness`.

## Source correspondence

- `mm.tex`, Section 2 & Section 4:
  - Theorem 1 (`\label{thm:ieee1}`, `mm.tex:226-237`):
    `secondDeriv_tsallisEntropyReal_nonpos_oneDim`,
    `secondDeriv_tsallisEntropyReal_nonpos_multiDim`, `tsallisEntropy_concave_oneDim`,
    `tsallisEntropy_concave_multiDim`, and `*_of_moment` / `*_of_hasFiniteSecondMoment`.
  - Corollary 2 (`mm.tex:248-254`): `hasDerivAt_tsallisEntropyReal_heatFlow`,
    `deriv_qFisherInfo_heatFlow_nonpos_multiDim`, `deriv_qFisherInfo_heatFlow_nonpos_oneDim`,
    and `*_of_moment` / `*_of_hasFiniteSecondMoment`.
  - Sharpness at $q = 3$ (`mm.tex:236, 1407-1425`): `sharpness_tsallisEntropy_endpoint_three`.
  - Shannon limit $\lim_{q \to 1^+} S_q(\phi_t) = H(\phi_t)$ (`mm.tex:221`):
    `tendsto_tsallisEntropyReal_heatFlow_nhdsGT_one`.
- `erratum_heavyTail_shannon_counterexample` documents the boundary phenomenon at $q = 1$
  (`mm.tex:216, 220-237, 248-254`).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section SecondDerivTransformedDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Second-order convexity of $\int_E u_t^2\,dx$ in $d = 1$**: for `finrank ℝ E = 1`,
$\delta \in [-1/3, 1]$, and $t > 0$,
$$\frac{d^2}{dt^2}\int_E u_t(x)^2\,dx \ge 0.$$ -/
theorem secondDeriv_integral_sq_transformedDensity_nonneg_oneDim
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ_lo : -(1 / 3 : ℝ) ≤ δ)
    (hδ_hi : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) t := by
  have hδ0 : -1 < δ := by linarith
  have heq : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -4 * (1 - δ) *
        ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_integral_sq_transformedDensity hφ hδ0 hδ_hi hs).deriv]
    ring
  rw [heq.deriv_eq, deriv_const_mul _ ((hasDerivAt_half_integral_norm_grad_sq_transformedDensity
    hφ hδ0 hδ_hi ht).differentiableAt)]
  have hd_nonpos := deriv_half_integral_norm_grad_sq_nonpos_oneDim_of_le_one hd hφ hδ_lo hδ_hi ht
  nlinarith

/-- **Second-order convexity of $\int_E u_t^2\,dx$ in arbitrary dimension**:
for $\delta \in [-1/3, 1]$ and $t > 0$,
$$\frac{d^2}{dt^2}\int_E u_t(x)^2\,dx \ge 0.$$ -/
theorem secondDeriv_integral_sq_transformedDensity_nonneg_multiDim {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ}
    (hδ_lo : -(1 / 3 : ℝ) ≤ δ) (hδ_hi : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) t := by
  have hδ0 : -1 < δ := by linarith
  have heq : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -4 * (1 - δ) *
        ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_integral_sq_transformedDensity hφ hδ0 hδ_hi hs).deriv]
    ring
  rw [heq.deriv_eq, deriv_const_mul _ ((hasDerivAt_half_integral_norm_grad_sq_transformedDensity
    hφ hδ0 hδ_hi ht).differentiableAt)]
  have hd_nonpos := deriv_half_integral_norm_grad_sq_nonpos_multiDim hφ hδ_lo hδ_hi ht
  nlinarith

/-- **Second-order concavity of $\int_E u_t^2\,dx$ in $d = 1$ for $\delta > 1$**:
for `finrank ℝ E = 1`, $\delta > 1$, $u_s^2 \in L^1(E)$ ($s > 0$), and $t > 0$,
$$\frac{d^2}{dt^2}\int_E u_t(x)^2\,dx \le 0.$$ -/
theorem secondDeriv_integral_sq_transformedDensity_nonpos_oneDim_of_one_lt
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : 1 < δ)
    (h_int : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ (transformedDensity δ φ₀ s x) ^ 2) volume)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) t ≤ 0 := by
  have hδ0 : -1 < δ := by linarith
  have hδ_lo : -(1 / 3 : ℝ) ≤ δ := by linarith
  have heq : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity δ φ₀ τ x) ^ 2) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -4 * (1 - δ) *
        ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_integral_sq_transformedDensity_of_integrable hφ hδ0 hs
      (Or.inr (h_int (2 * s) (mul_pos zero_lt_two hs)))).deriv]
    ring
  rw [heq.deriv_eq, deriv_const_mul _
    ((hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable hφ hδ0 ht
      (Or.inr (h_int (2 * t) (by positivity)))).differentiableAt)]
  have hd_nonpos := deriv_half_integral_norm_grad_sq_nonpos_oneDim hd hφ hδ_lo ht
    (Or.inr (h_int (2 * t) (by positivity)))
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hd_nonpos

end SecondDerivTransformedDensity

section TheoremOneAndWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma transformedDensity_sq_eq_heatFlow_rpow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq : 0 < q) {t : ℝ}
    (ht : 0 < t) :
    (fun x : E ↦ (transformedDensity (2 / q - 1) φ₀ t x) ^ 2) =
      fun x : E ↦ (heatFlow φ₀ t x) ^ q := by
  ext x
  rw [transformedDensity_apply, ← Real.rpow_natCast,
    ← Real.rpow_mul (heatFlow_nonneg hφ ht x), Nat.cast_ofNat]
  congr 1
  have hq0 : q ≠ 0 := hq.ne'
  have h1d : 1 + (2 / q - 1) = 2 / q := by ring
  rw [h1d]
  field_simp

private lemma qFisherInfo_heatFlow_eq {φ₀ : E → ℝ} {q : ℝ} (hq0 : 0 < q) (s : ℝ) :
    qFisherInfo q (heatFlow φ₀ s) =
      (8 / q) * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity (2 / q - 1) φ₀ s) x‖ ^ 2) := by
  have heq : (fun y : E ↦ (heatFlow φ₀ s y) ^ (q / 2)) =
      transformedDensity (2 / q - 1) φ₀ s := by
    ext y
    rw [transformedDensity_apply]
    congr 1
    have hq0' : q ≠ 0 := hq0.ne'
    have h1d : 1 + (2 / q - 1) = 2 / q := by ring
    rw [h1d]
    field_simp
  rw [qFisherInfo_def, heq]
  ring

private lemma delta_bounds_of_pos_le_three {q : ℝ} (hq_pos : 0 < q) (hq_hi : q ≤ 3) :
    -(1 / 3 : ℝ) ≤ 2 / q - 1 := by
  have h1 : 2 / 3 ≤ 2 / q := div_le_div_of_nonneg_left (by norm_num) hq_pos hq_hi
  linarith

private lemma delta_le_one_of_one_le {q : ℝ} (hq_lo : 1 ≤ q) : 2 / q - 1 ≤ 1 := by
  have hq_pos : 0 < q := by linarith
  have h2 : 2 / q ≤ 2 := by rw [div_le_iff₀ hq_pos]; linarith
  linarith

private lemma delta_bounds_of_one_lt_le_three {q : ℝ} (hq_lo : 1 < q) (hq_hi : q ≤ 3) :
    -(1 / 3 : ℝ) ≤ 2 / q - 1 ∧ 2 / q - 1 ≤ 1 :=
  ⟨delta_bounds_of_pos_le_three (by linarith) hq_hi, delta_le_one_of_one_le hq_lo.le⟩

private lemma tsallisEntropy_concave_and_secondDeriv_of_delta {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq : 1 < q)
    (hsecond : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ deriv (fun s : ℝ ↦
        deriv (fun τ : ℝ ↦ ∫ x : E, (transformedDensity (2 / q - 1) φ₀ τ x) ^ 2) s) t) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) ∧
      ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ τ)) s) t ≤ 0 := by
  set δ := 2 / q - 1
  have hq_pos : 0 < q := by linarith
  have hq_ne1 : q ≠ 1 := hq.ne'
  have hqm1_pos : 0 < q - 1 := by linarith
  have hδ0 : -1 < δ := by
    dsimp only [δ]
    have : 0 < 2 / q := by positivity
    linarith
  have hδ1 : δ ≤ 1 := delta_le_one_of_one_le hq.le
  set S : ℝ → ℝ := fun t ↦ tsallisEntropyReal q (heatFlow φ₀ t)
  set J : ℝ → ℝ := fun t ↦ ∫ x : E, (transformedDensity δ φ₀ t x) ^ 2
  have hS_eq : ∀ t ∈ Set.Ioi (0 : ℝ), S t = (1 - J t) / (q - 1) := by
    intro t ht
    dsimp only [S, J]
    rw [tsallisEntropyReal_of_ne_one hq_ne1, transformedDensity_sq_eq_heatFlow_rpow hφ hq_pos ht]
  have hS_ev : ∀ t ∈ Set.Ioi (0 : ℝ), S =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - J s) / (q - 1) := by
    intro t ht
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hS_eq s hs
  have hS_diff : DifferentiableOn ℝ S (Set.Ioi 0) := by
    intro t ht
    have hJ_diff : DifferentiableAt ℝ J t :=
      (hasDerivAt_integral_sq_transformedDensity hφ hδ0 hδ1 ht).differentiableAt
    have hdiv_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (1 - J s) / (q - 1)) t :=
      ((differentiableAt_const 1).sub hJ_diff).div_const (q - 1)
    exact (hdiv_diff.congr_of_eventuallyEq (hS_ev t ht)).differentiableWithinAt
  have hdS_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv S t = (-deriv J t) / (q - 1) := by
    intro t ht
    rw [(hS_ev t ht).deriv_eq, deriv_div_const, deriv_const_sub]
  have hdS_ev : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv S =ᶠ[𝓝 t] fun s : ℝ ↦ (-deriv J s) / (q - 1) := by
    intro t ht
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hdS_eq s hs
  have hdS_diff : DifferentiableOn ℝ (deriv S) (Set.Ioi 0) := by
    intro t ht
    have hdJ_diff : DifferentiableAt ℝ (deriv J) t :=
      (hasDerivAt_deriv_integral_sq_transformedDensity hφ hδ0 hδ1 ht).differentiableAt
    have hdiv_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (-deriv J s) / (q - 1)) t :=
      hdJ_diff.neg.div_const (q - 1)
    exact (hdiv_diff.congr_of_eventuallyEq (hdS_ev t ht)).differentiableWithinAt
  have hd2_nonpos : ∀ t ∈ Set.Ioi (0 : ℝ), deriv (deriv S) t ≤ 0 := by
    intro t ht
    have hneg_fn : (fun s : ℝ ↦ -deriv J s) = -(deriv J) := rfl
    rw [(hdS_ev t ht).deriv_eq, deriv_div_const, hneg_fn, deriv.neg]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hsecond t ht)) hqm1_pos.le
  exact ⟨concaveOn_of_deriv2_nonpos' (convex_Ioi 0) hS_diff hdS_diff hd2_nonpos, hd2_nonpos⟩

/-- At $q = 1$, the Tsallis--Fisher information `qFisherInfo 1 (heatFlow φ₀ t)` coincides with the
classical Fisher information `InformationTheory.densityFisherInfo (heatFlow φ₀ t)`. -/
theorem qFisherInfo_one_heatFlow_eq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    qFisherInfo 1 (heatFlow φ₀ t) = InformationTheory.densityFisherInfo (heatFlow φ₀ t) := by
  rw [qFisherInfo_def, densityFisherInfo_heatFlow_eq hφ ht, div_one]
  have heq : (fun y : E ↦ (heatFlow φ₀ t y) ^ ((1 : ℝ) / 2)) = transformedDensity 1 φ₀ t := by
    ext y
    rw [transformedDensity_apply]
    norm_num
  rw [heq]

/-- **Generalized de Bruijn identity ($q \in (0, 1) \cup (1, \infty)$, Corollary 2,
`mm.tex:248-254`)**: for $q > 0$, $q \ne 1$, $t > 0$, and either $q > 1$ or
$\phi_{2t}^q \in L^1(E)$,
$$\frac{d}{dt} S_q(\phi_t) = I_q(\phi_t) =
  \frac{4}{q} \int_E \|\nabla (\phi_t^{q/2})(x)\|^2\,dx.$$ -/
theorem hasDerivAt_tsallisEntropyReal_heatFlow_of_ne_one {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {t : ℝ} (ht : 0 < t)
    (h_int : 1 < q ∨ Integrable (fun x : E ↦ (heatFlow φ₀ (2 * t) x) ^ q) volume) :
    HasDerivAt (fun s : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ s))
      (qFisherInfo q (heatFlow φ₀ t)) t := by
  set δ : ℝ := 2 / q - 1
  have h1d : 1 + δ = 2 / q := by dsimp only [δ]; ring
  have h1d_pos : 0 < 1 + δ := by rw [h1d]; positivity
  have hδ0 : -1 < δ := by linarith
  have h2t_pos : 0 < 2 * t := by positivity
  have h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume := by
    rcases h_int with hq_gt | hint
    · exact Or.inl (delta_le_one_of_one_le hq_gt.le)
    · refine Or.inr (hint.congr (Eventually.of_forall fun x ↦ ?_))
      exact (congrFun (transformedDensity_sq_eq_heatFlow_rpow hφ hq0 h2t_pos) x).symm
  have hJ := hasDerivAt_integral_sq_transformedDensity_of_integrable hφ hδ0 ht h2t
  have hS_ev : (fun s : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ s)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (1 + -(∫ x : E, (transformedDensity δ φ₀ s x) ^ 2)) / (q - 1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [tsallisEntropyReal_of_ne_one hq1,
      transformedDensity_sq_eq_heatFlow_rpow hφ hq0 hs, sub_eq_add_neg]
  have hS_deriv := ((hJ.neg.const_add (1 : ℝ)).div_const (q - 1)).congr_of_eventuallyEq hS_ev
  refine hS_deriv.congr_deriv ?_
  rw [qFisherInfo_heatFlow_eq hq0 t]
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hq_ne : q ≠ 0 := hq0.ne'
  dsimp only [δ]
  field_simp
  ring

/-- **Generalized de Bruijn identity (full $q > 0$, Corollary 2, `mm.tex:248-254`)**: for $q > 0$
and $t > 0$, assuming $\phi_{2t}^q \in L^1(E)$ when $q < 1$ and $\phi_{2t}\log\phi_{2t} \in L^1(E)$
when $q = 1$,
$$\frac{d}{dt} S_q(\phi_t) = I_q(\phi_t).$$ -/
theorem hasDerivAt_tsallisEntropyReal_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq0 : 0 < q)
    {t : ℝ} (ht : 0 < t)
    (hq_lt1 : q < 1 → Integrable (fun x : E ↦ (heatFlow φ₀ (2 * t) x) ^ q) volume)
    (hq1 : q = 1 → Integrable
      (fun x : E ↦ heatFlow φ₀ (2 * t) x * Real.log (heatFlow φ₀ (2 * t) x)) volume) :
    HasDerivAt (fun s : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ s))
      (qFisherInfo q (heatFlow φ₀ t)) t := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact hasDerivAt_tsallisEntropyReal_heatFlow_of_ne_one hφ hq0 hq_lt.ne ht
      (Or.inr (hq_lt1 hq_lt))
  · rw [qFisherInfo_one_heatFlow_eq hφ ht]
    exact (hasDerivAt_shannonDiffEntropy_heatFlow hφ ht (hq1 rfl)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ tsallisEntropyReal_one (heatFlow φ₀ s))
  · exact hasDerivAt_tsallisEntropyReal_heatFlow_of_ne_one hφ hq0 hq_gt.ne' ht (Or.inl hq_gt)

/-- **Corollary 2 ($q$-Fisher monotonicity, multi-dim, $q \in [1, 3]$, `mm.tex:248-254`)**:
for any probability density $\phi_0$ on $E$, $1 \le q \le 3$, and $t > 0$,
$$\frac{d}{dt} I_q(\phi_t) \le 0$$
(unconditional even at $q = 1$). -/
theorem deriv_qFisherInfo_heatFlow_nonpos_multiDim {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 1 ≤ q) (hq_hi : q ≤ 3)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s)) t ≤ 0 := by
  have hq0 : 0 < q := by linarith
  set δ : ℝ := 2 / q - 1
  have hδ_lo : -(1 / 3 : ℝ) ≤ δ := delta_bounds_of_pos_le_three hq0 hq_hi
  have hδ_hi : δ ≤ 1 := delta_le_one_of_one_le hq_lo
  have hδ0 : -1 < δ := by linarith
  have hfun : (fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s)) =
      fun s : ℝ ↦ (8 / q) * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) :=
    funext fun s ↦ qFisherInfo_heatFlow_eq hq0 s
  have hd_diff : DifferentiableAt ℝ
      (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) t :=
    (hasDerivAt_half_integral_norm_grad_sq_transformedDensity hφ hδ0 hδ_hi ht).differentiableAt
  rw [hfun, deriv_const_mul _ hd_diff]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (deriv_half_integral_norm_grad_sq_nonpos_multiDim hφ hδ_lo hδ_hi ht)

/-- **Corollary 2 ($q$-Fisher monotonicity, 1D, $q \in (0, 3]$, `mm.tex:248-254`)**:
for `finrank ℝ E = 1`, any probability density $\phi_0$, $0 < q \le 3$, and $t > 0$, assuming
$\phi_{2t}^q \in L^1(E)$ when $q < 1$,
$$\frac{d}{dt} I_q(\phi_t) \le 0.$$ -/
theorem deriv_qFisherInfo_heatFlow_nonpos_oneDim (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 0 < q) (hq_hi : q ≤ 3)
    {t : ℝ} (ht : 0 < t)
    (hq_lt1 : q < 1 → Integrable (fun x : E ↦ (heatFlow φ₀ (2 * t) x) ^ q) volume) :
    deriv (fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s)) t ≤ 0 := by
  set δ : ℝ := 2 / q - 1
  have hδ_lo : -(1 / 3 : ℝ) ≤ δ := delta_bounds_of_pos_le_three hq_lo hq_hi
  have hδ0 : -1 < δ := by linarith
  have h2t_pos : 0 < 2 * t := by positivity
  have h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume := by
    rcases lt_or_ge q 1 with hq_lt | hq_ge
    · refine Or.inr ((hq_lt1 hq_lt).congr (Eventually.of_forall fun x ↦ ?_))
      exact (congrFun (transformedDensity_sq_eq_heatFlow_rpow hφ hq_lo h2t_pos) x).symm
    · exact Or.inl (delta_le_one_of_one_le hq_ge)
  have hfun : (fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s)) =
      fun s : ℝ ↦ (8 / q) * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) :=
    funext fun s ↦ qFisherInfo_heatFlow_eq hq_lo s
  have hd_diff : DifferentiableAt ℝ
      (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) t :=
    (hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable
      hφ hδ0 ht h2t).differentiableAt
  rw [hfun, deriv_const_mul _ hd_diff]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (deriv_half_integral_norm_grad_sq_nonpos_oneDim hd hφ hδ_lo ht h2t)

/-- **Corollary 2 ($q$-Fisher monotonicity, 1D, $q \in (0, 1)$, polynomial moment)**:
for `finrank ℝ E = 1`, $0 < q < 1$, and $\int_E (1 + \|x\|)^k \phi_0(x)\,dx < \infty$ with
$k > (1 - q)/q$, $\frac{d}{dt} I_q(\phi_t) \le 0$ for all $t > 0$. -/
theorem deriv_qFisherInfo_heatFlow_nonpos_oneDim_of_moment
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℝ} (hk : (1 - q) / q < k)
    (hmom : Integrable (fun x : E ↦ (1 + ‖x‖) ^ k * φ₀ x) volume)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s)) t ≤ 0 := by
  have hk' : ((finrank ℝ E : ℝ) * (1 - q)) / q < k := by
    rwa [hd, Nat.cast_one, one_mul]
  exact deriv_qFisherInfo_heatFlow_nonpos_oneDim hd hφ hq0 (by linarith) ht
    (fun _ ↦ integrable_heatFlow_rpow_of_moment hφ hq0 hq1 hk' hmom (by positivity))

/-- **Corollary 2 ($q$-Fisher monotonicity, 1D, $q \in (1/3, 3]$, finite second moment)**:
for `finrank ℝ E = 1`, $\phi_0$ with finite second moment, $1/3 < q \le 3$, and $t > 0$,
$\frac{d}{dt} I_q(\phi_t) \le 0$. -/
theorem deriv_qFisherInfo_heatFlow_nonpos_oneDim_of_hasFiniteSecondMoment
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ} (hφ : InformationTheory.HasFiniteSecondMoment φ₀)
    {q : ℝ} (hq_lo : 1 / 3 < q) (hq_hi : q ≤ 3) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s)) t ≤ 0 :=
  deriv_qFisherInfo_heatFlow_nonpos_oneDim hd hφ.isProbabilityDensity (by linarith) hq_hi ht
    fun hq_lt ↦ integrable_heatFlow_rpow_of_hasFiniteSecondMoment_oneDim hd hφ hq_lo hq_lt
      (by positivity)

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D, $q \in (1, 3]$)**: for `finrank ℝ E = 1`, any
probability density $\phi_0$, and $1 < q \le 3$, $t \mapsto S_q(\phi_t)$ is concave on
$(0, \infty)$. -/
theorem tsallisEntropy_concave_of_one_lt_oneDim (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 1 < q) (hq_hi : q ≤ 3) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) := by
  obtain ⟨hδ_lo, hδ_hi⟩ := delta_bounds_of_one_lt_le_three hq_lo hq_hi
  exact (tsallisEntropy_concave_and_secondDeriv_of_delta hφ hq_lo fun _ ht ↦
    secondDeriv_integral_sq_transformedDensity_nonneg_oneDim hd hφ hδ_lo hδ_hi ht).1

/-- **Theorem 1 (`\label{thm:ieee1}`, multi-dim, $q \in (1, 3]$)**: for any probability density
$\phi_0$ on $E$ and $1 < q \le 3$, $t \mapsto S_q(\phi_t)$ is concave on $(0, \infty)$. -/
theorem tsallisEntropy_concave_of_one_lt_multiDim {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 1 < q) (hq_hi : q ≤ 3) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) := by
  obtain ⟨hδ_lo, hδ_hi⟩ := delta_bounds_of_one_lt_le_three hq_lo hq_hi
  exact (tsallisEntropy_concave_and_secondDeriv_of_delta hφ hq_lo fun _ ht ↦
    secondDeriv_integral_sq_transformedDensity_nonneg_multiDim hφ hδ_lo hδ_hi ht).1

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D sub-unit $q \in (0, 1)$)**: for `finrank ℝ E = 1`,
any probability density $\phi_0$, and $0 < q < 1$ with $\phi_s^q \in L^1(E)$ for all $s > 0$,
$t \mapsto S_q(\phi_t)$ is concave on $(0, \infty)$ and $\frac{d^2}{dt^2} S_q(\phi_t) \le 0$ for
all $t > 0$. -/
theorem tsallisEntropy_concave_and_secondDeriv_of_lt_one_oneDim (hd : finrank ℝ E = 1)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (h_int : ∀ s : ℝ, 0 < s → Integrable (fun x : E ↦ (heatFlow φ₀ s x) ^ q) volume) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) ∧
      ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ τ)) s) t ≤ 0 := by
  set δ : ℝ := 2 / q - 1
  have hq_ne1 : q ≠ 1 := hq1.ne
  have hδ0 : -1 < δ := by
    dsimp only [δ]
    have : 0 < 2 / q := by positivity
    linarith
  set S : ℝ → ℝ := fun t ↦ tsallisEntropyReal q (heatFlow φ₀ t)
  have hS_diff : DifferentiableOn ℝ S (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_tsallisEntropyReal_heatFlow_of_ne_one hφ hq0 hq_ne1 ht
      (Or.inr (h_int (2 * t) (mul_pos zero_lt_two ht)))).differentiableAt.differentiableWithinAt
  have hdS_ev : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv S =ᶠ[𝓝 t] fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s) := by
    intro t ht
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_tsallisEntropyReal_heatFlow_of_ne_one hφ hq0 hq_ne1 hs
      (Or.inr (h_int (2 * s) (mul_pos zero_lt_two hs)))).deriv
  have hdS_diff : DifferentiableOn ℝ (deriv S) (Set.Ioi 0) := by
    intro t ht
    have h2t_pos : 0 < 2 * t := mul_pos zero_lt_two ht
    have h2t_sq : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume := by
      refine (h_int (2 * t) h2t_pos).congr (Eventually.of_forall fun x ↦ ?_)
      exact (congrFun (transformedDensity_sq_eq_heatFlow_rpow hφ hq0 h2t_pos) x).symm
    have hd_G : DifferentiableAt ℝ
        (fun s : ℝ ↦ (8 / q) * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2))
        t :=
      ((hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable
        hφ hδ0 ht (Or.inr h2t_sq)).const_mul (8 / q)).differentiableAt
    have hfun : (fun s : ℝ ↦ qFisherInfo q (heatFlow φ₀ s)) =
        fun s : ℝ ↦ (8 / q) * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) :=
      funext fun s ↦ qFisherInfo_heatFlow_eq hq0 s
    rw [← hfun] at hd_G
    exact (hd_G.congr_of_eventuallyEq (hdS_ev t ht)).differentiableWithinAt
  have hd2_nonpos : ∀ t ∈ Set.Ioi (0 : ℝ), deriv (deriv S) t ≤ 0 := by
    intro t ht
    rw [(hdS_ev t ht).deriv_eq]
    exact deriv_qFisherInfo_heatFlow_nonpos_oneDim hd hφ hq0 (by linarith) ht
      (fun _ ↦ h_int (2 * t) (mul_pos zero_lt_two ht))
  exact ⟨concaveOn_of_deriv2_nonpos' (convex_Ioi 0) hS_diff hdS_diff hd2_nonpos, hd2_nonpos⟩

/-- **Theorem 1 (`\label{thm:ieee1}`, Shannon case $q = 1$, second derivative)**: for any
probability density $\phi_0$ satisfying $\phi_s \log \phi_s \in L^1(E)$ for $s > 0$,
$\frac{d^2}{dt^2} H(\phi_t) \le 0$ for all $t > 0$. -/
theorem secondDeriv_shannonDiffEntropy_nonpos {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (hφ_ent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
      InformationTheory.shannonDiffEntropy (heatFlow φ₀ τ)) s) t ≤ 0 := by
  have hdH_ev : deriv (fun τ : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ₀ τ)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ InformationTheory.densityFisherInfo (heatFlow φ₀ s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_shannonDiffEntropy_heatFlow hφ hs
      (hφ_ent (2 * s) (mul_pos zero_lt_two hs))).deriv
  rw [hdH_ev.deriv_eq]
  exact deriv_densityFisherInfo_heatFlow_nonpos hφ ht

/-- **Theorem 1 (`\label{thm:ieee1}`, Shannon case $q = 1$, second derivative, finite second
moment)**: corollary for initial densities with `InformationTheory.HasFiniteSecondMoment`. -/
theorem secondDeriv_shannonDiffEntropy_nonpos_of_hasFiniteSecondMoment {φ₀ : E → ℝ}
    (hφ : InformationTheory.HasFiniteSecondMoment φ₀) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦
      InformationTheory.shannonDiffEntropy (heatFlow φ₀ τ)) s) t ≤ 0 :=
  secondDeriv_shannonDiffEntropy_nonpos hφ.isProbabilityDensity
    (fun _ hs ↦ integrable_heatFlow_mul_log_of_hasFiniteSecondMoment hφ hs) ht

/-- **Theorem 1 (`\label{thm:ieee1}`, Shannon case $q = 1$)**: for any probability density
$\phi_0$ satisfying $\phi_s \log \phi_s \in L^1(E)$ for all $s > 0$, $t \mapsto H(\phi_t)$ is
concave on $(0, \infty)$. -/
theorem shannonDiffEntropy_concave {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (hφ_ent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume) :
    ConcaveOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ₀ t)) := by
  set H : ℝ → ℝ := fun t ↦ InformationTheory.shannonDiffEntropy (heatFlow φ₀ t)
  have hH_diff : DifferentiableOn ℝ H (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_shannonDiffEntropy_heatFlow hφ ht
      (hφ_ent (2 * t) (mul_pos zero_lt_two ht))).differentiableAt.differentiableWithinAt
  have hdH_ev : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv H =ᶠ[𝓝 t] fun s : ℝ ↦ InformationTheory.densityFisherInfo (heatFlow φ₀ s) := by
    intro t ht
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_shannonDiffEntropy_heatFlow hφ hs
      (hφ_ent (2 * s) (mul_pos zero_lt_two hs))).deriv
  have hdH_diff : DifferentiableOn ℝ (deriv H) (Set.Ioi 0) := by
    intro t ht
    have heq_f : (fun s : ℝ ↦ InformationTheory.densityFisherInfo (heatFlow φ₀ s)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ 8 * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity 1 φ₀ s) x‖ ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [densityFisherInfo_heatFlow_eq hφ hs]
      ring
    have hd_f : DifferentiableAt ℝ
        (fun s : ℝ ↦ 8 * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity 1 φ₀ s) x‖ ^ 2)) t :=
      ((hasDerivAt_half_integral_norm_grad_sq_transformedDensity hφ
        (by norm_num : (-1 : ℝ) < 1) le_rfl ht).const_mul 8).differentiableAt
    exact ((hd_f.congr_of_eventuallyEq heq_f).congr_of_eventuallyEq
      (hdH_ev t ht)).differentiableWithinAt
  refine concaveOn_of_deriv2_nonpos' (convex_Ioi 0) hH_diff hdH_diff fun t ht ↦ ?_
  exact secondDeriv_shannonDiffEntropy_nonpos hφ hφ_ent ht

/-- **Theorem 1 (`\label{thm:ieee1}`, Shannon case $q = 1$, finite second moment)**: corollary
for initial densities with `InformationTheory.HasFiniteSecondMoment`. -/
theorem shannonDiffEntropy_concave_of_hasFiniteSecondMoment {φ₀ : E → ℝ}
    (hφ : InformationTheory.HasFiniteSecondMoment φ₀) :
    ConcaveOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ₀ t)) :=
  shannonDiffEntropy_concave hφ.isProbabilityDensity
    (fun _ hs ↦ integrable_heatFlow_mul_log_of_hasFiniteSecondMoment hφ hs)

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D pointwise second derivative, $q \in (0, 3]$)**: for
`finrank ℝ E = 1`, any probability density $\phi_0$ (with $\phi_s^q \in L^1(E)$ for $s > 0$ when
$q < 1$ and $\phi_s \log \phi_s \in L^1(E)$ for $s > 0$ when $q = 1$), $q \in (0, 3]$, and
$t > 0$, $\frac{d^2}{dt^2} S_q(\phi_t) \le 0$. -/
theorem secondDeriv_tsallisEntropyReal_nonpos_oneDim (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 0 < q) (hq_hi : q ≤ 3)
    (hq_lt1 : q < 1 → ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ (heatFlow φ₀ s x) ^ q) volume)
    (hq1 : q = 1 → ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ τ)) s) t ≤ 0 := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact (tsallisEntropy_concave_and_secondDeriv_of_lt_one_oneDim hd hφ hq_lo hq_lt
      (hq_lt1 hq_lt)).2 t ht
  · simpa [tsallisEntropyReal_one] using secondDeriv_shannonDiffEntropy_nonpos hφ (hq1 rfl) ht
  · obtain ⟨hδ_lo, hδ_hi⟩ := delta_bounds_of_one_lt_le_three hq_gt hq_hi
    exact (tsallisEntropy_concave_and_secondDeriv_of_delta hφ hq_gt fun _ hs ↦
      secondDeriv_integral_sq_transformedDensity_nonneg_oneDim hd hφ hδ_lo hδ_hi hs).2 t ht

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D pointwise second derivative, finite second moment)**:
for `finrank ℝ E = 1`, $q \in (1/3, 3]$, and `HasFiniteSecondMoment φ₀` when $q \le 1$,
$\frac{d^2}{dt^2} S_q(\phi_t) \le 0$. -/
theorem secondDeriv_tsallisEntropyReal_nonpos_oneDim_of_hasFiniteSecondMoment
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {q : ℝ} (hq_lo : 1 / 3 < q) (hq_hi : q ≤ 3)
    (hq1 : q ≤ 1 → InformationTheory.HasFiniteSecondMoment φ₀) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ τ)) s) t ≤ 0 :=
  secondDeriv_tsallisEntropyReal_nonpos_oneDim hd hφ (by linarith) hq_hi
    (fun hq_lt _ hs ↦
      integrable_heatFlow_rpow_of_hasFiniteSecondMoment_oneDim hd (hq1 hq_lt.le) hq_lo hq_lt hs)
    (fun hq_eq _ hs ↦
      integrable_heatFlow_mul_log_of_hasFiniteSecondMoment (hq1 hq_eq.le) hs)
    ht

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D pointwise second derivative, $q \in (0, 1)$, polynomial
moment)**: for `finrank ℝ E = 1`, $0 < q < 1$, and
$\int_E (1 + \|x\|)^k \phi_0(x)\,dx < \infty$ with $k > (1 - q)/q$,
$\frac{d^2}{dt^2} S_q(\phi_t) \le 0$ for all $t > 0$. -/
theorem secondDeriv_tsallisEntropyReal_nonpos_oneDim_of_moment
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℝ} (hk : (1 - q) / q < k)
    (hmom : Integrable (fun x : E ↦ (1 + ‖x‖) ^ k * φ₀ x) volume)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ τ)) s) t ≤ 0 := by
  have hk' : ((finrank ℝ E : ℝ) * (1 - q)) / q < k := by
    rwa [hd, Nat.cast_one, one_mul]
  exact secondDeriv_tsallisEntropyReal_nonpos_oneDim hd hφ hq0 (by linarith)
    (fun _ _ hs ↦ integrable_heatFlow_rpow_of_moment hφ hq0 hq1 hk' hmom hs)
    (fun h ↦ absurd h hq1.ne) ht

/-- **Theorem 1 (`\label{thm:ieee1}`, multi-dim pointwise second derivative, $q \in [1, 3]$)**:
for any probability density $\phi_0$ (with $\phi_s \log \phi_s \in L^1(E)$ for $s > 0$ when
$q = 1$), $q \in [1, 3]$, and $t > 0$, $\frac{d^2}{dt^2} S_q(\phi_t) \le 0$. -/
theorem secondDeriv_tsallisEntropyReal_nonpos_multiDim {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 1 ≤ q)
    (hq_hi : q ≤ 3)
    (hq1 : q = 1 → ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ τ)) s) t ≤ 0 := by
  rcases eq_or_lt_of_le hq_lo with rfl | hq_lt
  · simpa [tsallisEntropyReal_one] using secondDeriv_shannonDiffEntropy_nonpos hφ (hq1 rfl) ht
  · obtain ⟨hδ_lo, hδ_hi⟩ := delta_bounds_of_one_lt_le_three hq_lt hq_hi
    exact (tsallisEntropy_concave_and_secondDeriv_of_delta hφ hq_lt fun _ hs ↦
      secondDeriv_integral_sq_transformedDensity_nonneg_multiDim hφ hδ_lo hδ_hi hs).2 t ht

/-- **Theorem 1 (`\label{thm:ieee1}`, multi-dim pointwise second derivative, finite second
moment)**: corollary with `HasFiniteSecondMoment φ₀` at $q = 1$. -/
theorem secondDeriv_tsallisEntropyReal_nonpos_multiDim_of_hasFiniteSecondMoment {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 1 ≤ q)
    (hq_hi : q ≤ 3)
    (hq1 : q = 1 → InformationTheory.HasFiniteSecondMoment φ₀) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ τ)) s) t ≤ 0 :=
  secondDeriv_tsallisEntropyReal_nonpos_multiDim hφ hq_lo hq_hi
    (fun h _ hs ↦ integrable_heatFlow_mul_log_of_hasFiniteSecondMoment (hq1 h) hs) ht

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D, $q \in (0, 3]$)**: for `finrank ℝ E = 1`, any
probability density $\phi_0$ (with $\phi_s^q \in L^1(E)$ for $s > 0$ at $q < 1$ and
$\phi_s \log \phi_s \in L^1(E)$ for $s > 0$ at $q = 1$), and $q \in (0, 3]$,
$t \mapsto S_q(\phi_t)$ is concave on $(0, \infty)$. -/
theorem tsallisEntropy_concave_oneDim (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 0 < q) (hq_hi : q ≤ 3)
    (hq_lt1 : q < 1 → ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ (heatFlow φ₀ s x) ^ q) volume)
    (hq1 : q = 1 → ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact (tsallisEntropy_concave_and_secondDeriv_of_lt_one_oneDim hd hφ hq_lo hq_lt
      (hq_lt1 hq_lt)).1
  · simpa [tsallisEntropyReal_one] using shannonDiffEntropy_concave hφ (hq1 rfl)
  · exact tsallisEntropy_concave_of_one_lt_oneDim hd hφ hq_gt hq_hi

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D, $q \in (1/3, 3]$, finite second moment)**:
corollary with `HasFiniteSecondMoment φ₀` for $q \le 1$. -/
theorem tsallisEntropy_concave_oneDim_of_hasFiniteSecondMoment (hd : finrank ℝ E = 1)
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {q : ℝ} (hq_lo : 1 / 3 < q) (hq_hi : q ≤ 3)
    (hq1 : q ≤ 1 → InformationTheory.HasFiniteSecondMoment φ₀) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) :=
  tsallisEntropy_concave_oneDim hd hφ (by linarith) hq_hi
    (fun hq_lt _ hs ↦
      integrable_heatFlow_rpow_of_hasFiniteSecondMoment_oneDim hd (hq1 hq_lt.le) hq_lo hq_lt hs)
    (fun hq_eq _ hs ↦
      integrable_heatFlow_mul_log_of_hasFiniteSecondMoment (hq1 hq_eq.le) hs)

/-- **Theorem 1 (`\label{thm:ieee1}`, 1D, $q \in (0, 1)$, polynomial moment)**: for
`finrank ℝ E = 1`, $0 < q < 1$, and $\int_E (1 + \|x\|)^k \phi_0(x)\,dx < \infty$ with
$k > (1 - q)/q$, $t \mapsto S_q(\phi_t)$ is concave on $(0, \infty)$. -/
theorem tsallisEntropy_concave_oneDim_of_moment (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℝ} (hk : (1 - q) / q < k)
    (hmom : Integrable (fun x : E ↦ (1 + ‖x‖) ^ k * φ₀ x) volume) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) := by
  have hk' : ((finrank ℝ E : ℝ) * (1 - q)) / q < k := by
    rwa [hd, Nat.cast_one, one_mul]
  exact tsallisEntropy_concave_oneDim hd hφ hq0 (by linarith)
    (fun _ _ hs ↦ integrable_heatFlow_rpow_of_moment hφ hq0 hq1 hk' hmom hs)
    (fun h ↦ absurd h hq1.ne)

/-- **Theorem 1 (`\label{thm:ieee1}`, multi-dim, $q \in [1, 3]$)**: for any probability density
$\phi_0$ on $E$ (with $\phi_s \log \phi_s \in L^1(E)$ for $s > 0$ at $q = 1$) and
$q \in [1, 3]$, $t \mapsto S_q(\phi_t)$ is concave on $(0, \infty)$. -/
theorem tsallisEntropy_concave_multiDim {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 1 ≤ q)
    (hq_hi : q ≤ 3)
    (hq1 : q = 1 → ∀ s : ℝ, 0 < s →
      Integrable (fun x : E ↦ heatFlow φ₀ s x * Real.log (heatFlow φ₀ s x)) volume) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) := by
  rcases eq_or_lt_of_le hq_lo with rfl | hq_lt
  · simpa [tsallisEntropyReal_one] using shannonDiffEntropy_concave hφ (hq1 rfl)
  · exact tsallisEntropy_concave_of_one_lt_multiDim hφ hq_lt hq_hi

/-- **Theorem 1 (`\label{thm:ieee1}`, multi-dim, finite second moment)**: corollary with
`HasFiniteSecondMoment φ₀` at $q = 1$. -/
theorem tsallisEntropy_concave_multiDim_of_hasFiniteSecondMoment {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq_lo : 1 ≤ q)
    (hq_hi : q ≤ 3)
    (hq1 : q = 1 → InformationTheory.HasFiniteSecondMoment φ₀) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) :=
  tsallisEntropy_concave_multiDim hφ hq_lo hq_hi
    (fun h _ hs ↦ integrable_heatFlow_mul_log_of_hasFiniteSecondMoment (hq1 h) hs)

/-- **One-sided Shannon limit along the heat flow ($\lim_{q \to 1^+} S_q(\phi_t) = H(\phi_t)$)**:
valid for every probability density $\phi_0$ and $t > 0$ with
$\phi_t \log \phi_t \in L^1(E)$. -/
theorem tendsto_tsallisEntropyReal_heatFlow_nhdsGT_one {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    (hφ_ent : Integrable (fun x : E ↦ heatFlow φ₀ t x * Real.log (heatFlow φ₀ t x)) volume) :
    Tendsto (fun q : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) (𝓝[>] 1)
      (𝓝 (InformationTheory.shannonDiffEntropy (heatFlow φ₀ t))) :=
  tendsto_tsallisEntropyReal_nhdsGT_one (isProbabilityDensity_heatFlow hφ ht)
    (by norm_num : (1 : ℝ) < 2) (integrable_heatFlow_rpow hφ ht (by norm_num : (1 : ℝ) ≤ 2))
    hφ_ent

/-- **One-sided Shannon limit along the heat flow (finite second moment)**: corollary for initial
densities with `InformationTheory.HasFiniteSecondMoment`. -/
theorem tendsto_tsallisEntropyReal_heatFlow_nhdsGT_one_of_hasFiniteSecondMoment {φ₀ : E → ℝ}
    (hφ : InformationTheory.HasFiniteSecondMoment φ₀) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun q : ℝ ↦ tsallisEntropyReal q (heatFlow φ₀ t)) (𝓝[>] 1)
      (𝓝 (InformationTheory.shannonDiffEntropy (heatFlow φ₀ t))) :=
  tendsto_tsallisEntropyReal_heatFlow_nhdsGT_one hφ.isProbabilityDensity ht
    (integrable_heatFlow_mul_log_of_hasFiniteSecondMoment hφ ht)

/-- Bridge along the heat flow to `InformationTheory.diffTsallisEntropy`: for $q > 1$ and
$t > 0$, $(S_q(\phi_t) : \overline{\mathbb{R}}) = T_q(\phi_t)$. -/
theorem tsallisEntropyReal_heatFlow_eq_diffTsallisEntropy {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq : 1 < q) {t : ℝ}
    (ht : 0 < t) :
    (tsallisEntropyReal q (heatFlow φ₀ t) : EReal) =
      InformationTheory.diffTsallisEntropy (ENNReal.ofReal q) (heatFlow φ₀ t) :=
  tsallisEntropyReal_eq_diffTsallisEntropy (by linarith) hq.ne' (heatFlow_nonneg hφ ht)
    (integrable_heatFlow_rpow hφ ht hq.le)

/-- **Cauchy 1D sharp witness**: the 1D Cauchy density $\phi_c(x) = (\pi (1 + x^2))^{-1}$ fails
`HasFiniteSecondMoment`, yet satisfies $\phi_s \log \phi_s \in L^1(\mathbb{R})$ for every $s > 0$,
and therefore has concave Shannon entropy and $S_1(\phi_t)$ along the heat flow. -/
theorem cauchy1D_finite_heatFlow_entropy_witness :
    let φ_c : ℝ → ℝ := fun x ↦ (π * (1 + x ^ 2))⁻¹
    InformationTheory.IsProbabilityDensity φ_c ∧
    ¬ InformationTheory.HasFiniteSecondMoment φ_c ∧
    (∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ ↦ heatFlow φ_c s x * Real.log (heatFlow φ_c s x)) volume) ∧
    ConcaveOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ_c t)) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal 1 (heatFlow φ_c t)) := by
  intro φ_c
  have hcw := InformationTheory.isProbabilityDensity_cauchy_not_hasFiniteSecondMoment
  have hpd : InformationTheory.IsProbabilityDensity φ_c := hcw.1
  have hno2 : ¬ InformationTheory.HasFiniteSecondMoment φ_c := hcw.2
  have hent : ∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ ↦ heatFlow φ_c s x * Real.log (heatFlow φ_c s x)) volume := by
    intro s hs
    have hk0 : Integrable (heatKernel s : ℝ → ℝ) volume := integrable_heatKernel hs
    have hk2 : Integrable (fun z : ℝ ↦ z ^ 2 * heatKernel s z) volume := by
      refine (integrable_norm_rpow_mul_heatKernel (E := ℝ) hs (α := 2) (by norm_num)).congr
        (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    have hkz : Integrable (fun z : ℝ ↦ (1 + z ^ 2) * heatKernel s z) volume := by
      have hsum : (fun z : ℝ ↦ (1 + z ^ 2) * heatKernel s z) =
          fun z ↦ heatKernel s z + z ^ 2 * heatKernel s z := funext fun z ↦ by ring
      rw [hsum]
      exact hk0.add hk2
    set I₂ : ℝ := ∫ z : ℝ, (1 + z ^ 2) * heatKernel s z
    have hI₂_nn : 0 ≤ I₂ :=
      integral_nonneg fun z ↦ mul_nonneg (by positivity) (heatKernel_pos hs z).le
    set C_hi : ℝ := (2 / π) * I₂ + 1
    have hC_pos : 0 < C_hi := by positivity
    have hup : ∀ x : ℝ, heatFlow φ_c s x ≤ C_hi / (1 + x ^ 2) := by
      intro x
      have hden_pos : 0 < 1 + x ^ 2 := by positivity
      rw [le_div_iff₀' hden_pos]
      have hquad : ∀ y : ℝ, 1 + x ^ 2 ≤ 2 * (1 + (x - y) ^ 2) * (1 + y ^ 2) := fun y ↦ by
        nlinarith [sq_nonneg ((x - y) - y), sq_nonneg ((x - y) * y)]
      have hpt : ∀ y : ℝ,
          (1 + x ^ 2) * (heatKernel s (x - y) * φ_c y) ≤
            (2 / π) * ((1 + (x - y) ^ 2) * heatKernel s (x - y)) := fun y ↦ by
        have hy_pos : 0 < π * (1 + y ^ 2) := by positivity
        have hq := hquad y
        have hdiv : (1 + x ^ 2) * φ_c y ≤ (2 / π) * (1 + (x - y) ^ 2) := by
          dsimp only [φ_c]
          rw [← div_eq_mul_inv, div_le_iff₀ hy_pos]
          calc 1 + x ^ 2 ≤ 2 * (1 + (x - y) ^ 2) * (1 + y ^ 2) := hq
            _ = (2 / π) * (1 + (x - y) ^ 2) * (π * (1 + y ^ 2)) := by
                field_simp [Real.pi_ne_zero]
        have hmul := mul_le_mul_of_nonneg_right hdiv (heatKernel_pos hs (x - y)).le
        linarith
      have hint_l : Integrable (fun y : ℝ ↦ (1 + x ^ 2) * (heatKernel s (x - y) * φ_c y))
          volume := by
        set M := (4 * π * s) ^ (-(finrank ℝ ℝ : ℝ) / 2)
        refine (hpd.integrable.const_mul ((1 + x ^ 2) * M)).mono'
          ((((contDiff_heatKernel s (k := 0)).continuous.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hpd.integrable.aestronglyMeasurable).const_mul _)
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hden_pos.le
          (mul_nonneg (heatKernel_pos hs _).le (hpd.nonneg y)))]
        calc (1 + x ^ 2) * (heatKernel s (x - y) * φ_c y)
            ≤ (1 + x ^ 2) * (M * φ_c y) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (heatKernel_le hs _) (hpd.nonneg y)) hden_pos.le
          _ = (1 + x ^ 2) * M * φ_c y := by ring
      have hint_r : Integrable (fun y : ℝ ↦ (2 / π) * ((1 + (x - y) ^ 2) * heatKernel s (x - y)))
          volume :=
        ((volume.measurePreserving_sub_left x).integrable_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr hkz).const_mul (2 / π)
      have hint_eq : ∫ y : ℝ, (1 + (x - y) ^ 2) * heatKernel s (x - y) = I₂ :=
        integral_sub_left_eq_self (fun z : ℝ ↦ (1 + z ^ 2) * heatKernel s z) volume x
      calc (1 + x ^ 2) * heatFlow φ_c s x
          = ∫ y : ℝ, (1 + x ^ 2) * (heatKernel s (x - y) * φ_c y) := by
              rw [heatFlow_apply, integral_const_mul]
        _ ≤ ∫ y : ℝ, (2 / π) * ((1 + (x - y) ^ 2) * heatKernel s (x - y)) :=
              integral_mono hint_l hint_r hpt
        _ = (2 / π) * I₂ := by rw [integral_const_mul, hint_eq]
        _ ≤ C_hi := by dsimp only [C_hi]; linarith
    have hlog_bound : ∀ {u : ℝ}, 0 < u →
        u * |Real.log u| ≤ 4 * u ^ (5 / 4 : ℝ) + 4 * u ^ (3 / 4 : ℝ) := by
      intro u hu
      have h1 : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
        have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
        rw [Real.log_rpow hu] at hl
        linarith
      have h2 : -Real.log u ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by
        have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-(1 / 4 : ℝ)))
        rw [Real.log_rpow hu] at hl
        linarith
      have habs : |Real.log u| ≤ 4 * u ^ (1 / 4 : ℝ) + 4 * u ^ (-(1 / 4 : ℝ)) := by
        rw [abs_le]
        have hp1 : 0 ≤ u ^ (1 / 4 : ℝ) := (Real.rpow_pos_of_pos hu _).le
        have hp2 : 0 ≤ u ^ (-(1 / 4 : ℝ)) := (Real.rpow_pos_of_pos hu _).le
        exact ⟨by linarith, by linarith⟩
      have hm1 : u * u ^ (1 / 4 : ℝ) = u ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_one_add' hu.le (by norm_num : (1 : ℝ) + 1 / 4 ≠ 0)]
        norm_num
      have hm2 : u * u ^ (-(1 / 4 : ℝ)) = u ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_one_add' hu.le (by norm_num : (1 : ℝ) + -(1 / 4) ≠ 0)]
        norm_num
      calc u * |Real.log u|
          ≤ u * (4 * u ^ (1 / 4 : ℝ) + 4 * u ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left habs hu.le
        _ = 4 * (u * u ^ (1 / 4 : ℝ)) + 4 * (u * u ^ (-(1 / 4 : ℝ))) := by ring
        _ = 4 * u ^ (5 / 4 : ℝ) + 4 * u ^ (3 / 4 : ℝ) := by rw [hm1, hm2]
    have hdom_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
      have hcont : Continuous (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) :=
        (continuous_const.add (continuous_pow 2)).rpow_const fun x ↦
          Or.inl (by positivity : 1 + x ^ 2 ≠ 0)
      have hIcc : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Icc 0 1) volume :=
        hcont.continuousOn.integrableOn_compact isCompact_Icc
      have hIoi : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) volume := by
        have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one
        refine hpow.mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : (1 : ℝ) < x := hx
        have hx0 : 0 < x := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have hle1 : (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (x ^ 2) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        have hle2 : (x ^ 2) ^ (-(3 / 4 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
          norm_num
        rwa [← hle2]
      have hIci : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Ici 0) volume := by
        rw [← Set.Icc_union_Ioi_eq_Ici (by norm_num : (0 : ℝ) ≤ 1)]
        exact hIcc.union hIoi
      have hIic : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Iic 0) volume := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (f := fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) (s := Set.Ici 0)
        have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici 0) = Set.Iic 0 := by
          ext x
          simp
        have hcomp : (fun x : ℝ ↦ (1 + (-x) ^ 2) ^ (-(3 / 4 : ℝ))) =
            fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by
          ext x
          ring_nf
        change IntegrableOn (fun x : ℝ ↦ (1 + (-x) ^ 2) ^ (-(3 / 4 : ℝ))) _ volume ↔ _ at hmp
        rw [hpre, hcomp] at hmp
        exact hmp.mpr hIci
      rw [← integrableOn_univ, ← Set.Iic_union_Ici]
      exact hIic.union hIci
    set K := 4 * C_hi ^ (5 / 4 : ℝ) + 4 * C_hi ^ (3 / 4 : ℝ)
    refine (hdom_int.const_mul K).mono'
      (((contDiff_heatFlow hpd.integrable hs).continuous.mul
        ((contDiff_heatFlow hpd.integrable hs).continuous.log
          (fun x ↦ (heatFlow_pos hpd hs x).ne'))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hu_pos : 0 < heatFlow φ_c s x := heatFlow_pos hpd hs x
    have hden_ge : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hden_pos : 0 < 1 + x ^ 2 := by positivity
    have h54 : (heatFlow φ_c s x) ^ (5 / 4 : ℝ) ≤
        C_hi ^ (5 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by
      calc (heatFlow φ_c s x) ^ (5 / 4 : ℝ)
          ≤ (C_hi / (1 + x ^ 2)) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le (hup x) (by norm_num)
        _ = C_hi ^ (5 / 4 : ℝ) * ((1 + x ^ 2)⁻¹) ^ (5 / 4 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hC_pos.le (inv_nonneg.mpr hden_pos.le)]
        _ = C_hi ^ (5 / 4 : ℝ) * (1 + x ^ 2) ^ (-(5 / 4 : ℝ)) := by
            rw [Real.inv_rpow hden_pos.le, ← Real.rpow_neg hden_pos.le]
        _ ≤ C_hi ^ (5 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hden_ge (by norm_num)) (by positivity)
    have h34 : (heatFlow φ_c s x) ^ (3 / 4 : ℝ) ≤
        C_hi ^ (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by
      calc (heatFlow φ_c s x) ^ (3 / 4 : ℝ)
          ≤ (C_hi / (1 + x ^ 2)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le (hup x) (by norm_num)
        _ = C_hi ^ (3 / 4 : ℝ) * ((1 + x ^ 2)⁻¹) ^ (3 / 4 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hC_pos.le (inv_nonneg.mpr hden_pos.le)]
        _ = C_hi ^ (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by
            rw [Real.inv_rpow hden_pos.le, ← Real.rpow_neg hden_pos.le]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu_pos]
    calc heatFlow φ_c s x * |Real.log (heatFlow φ_c s x)|
        ≤ 4 * (heatFlow φ_c s x) ^ (5 / 4 : ℝ) + 4 * (heatFlow φ_c s x) ^ (3 / 4 : ℝ) :=
          hlog_bound hu_pos
      _ ≤ 4 * (C_hi ^ (5 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) +
            4 * (C_hi ^ (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = K * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by dsimp only [K]; ring
  have hconc := shannonDiffEntropy_concave hpd hent
  have hconc_ts : ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal 1 (heatFlow φ_c t)) := by
    simpa [tsallisEntropyReal_one] using hconc
  exact ⟨hpd, hno2, hent, hconc, hconc_ts⟩

/-- **Counterexample for the $q = 1$ / $\delta = 1$ boundary (`mm.tex:216, 220-237, 248-254`)**:
the genuine heavy-tailed probability density
$$\phi_h(x) = \bigl(2(|x| + e)(\log(|x| + e))^2\bigr)^{-1}$$
on $\mathbb{R}$ satisfies `IsProbabilityDensity φ_h`, yet for **every** $t > 0$:
1. $\phi_t \log \phi_t \notin L^1(\mathbb{R})$ (so the Shannon entropy fails to be finite);
2. Lean's Bochner totalization gives $H(\phi_t) = 0$ identically for $t > 0$;
3. $I(\phi_t) > 0$, so de Bruijn's identity $\frac{d}{dt} H(\phi_t) = I(\phi_t)$ fails without an
   explicit finite-entropy assumption along the heat flow. -/
theorem erratum_heavyTail_shannon_counterexample :
    let φ_h : ℝ → ℝ := fun x ↦
      (2 * (|x| + Real.exp 1) * (Real.log (|x| + Real.exp 1)) ^ 2)⁻¹
    InformationTheory.IsProbabilityDensity φ_h ∧
    (∀ t : ℝ, 0 < t →
      ¬ Integrable (fun x : ℝ ↦ heatFlow φ_h t x * Real.log (heatFlow φ_h t x)) volume) ∧
    (∀ t : ℝ, 0 < t →
      InformationTheory.shannonDiffEntropy (heatFlow φ_h t) = 0) ∧
    (∀ t : ℝ, 0 < t →
      0 < InformationTheory.densityFisherInfo (heatFlow φ_h t)) ∧
    (∀ t : ℝ, 0 < t →
      deriv (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ_h s)) t ≠
        InformationTheory.densityFisherInfo (heatFlow φ_h t)) := by
  intro φ_h
  have he_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_ge1 : ∀ x : ℝ, 1 ≤ Real.log (|x| + Real.exp 1) := fun x ↦ by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg x])
  have hφ_pos : ∀ x : ℝ, 0 < φ_h x := fun x ↦ by
    dsimp only [φ_h]
    have hlog_pos : 0 < Real.log (|x| + Real.exp 1) := by linarith [hlog_ge1 x]
    positivity
  have hφ_even : ∀ x : ℝ, φ_h (-x) = φ_h x := fun x ↦ by
    dsimp only [φ_h]
    rw [abs_neg]
  have hpd : InformationTheory.IsProbabilityDensity φ_h := by
    let g : ℝ → ℝ := fun x ↦ -(2 * Real.log (x + Real.exp 1))⁻¹
    have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (φ_h x) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx
      have harg_pos : 0 < x + Real.exp 1 := by linarith [Real.exp_pos 1]
      have hlog_pos : 0 < Real.log (x + Real.exp 1) := by
        have hge : 1 ≤ Real.log (x + Real.exp 1) := by
          simpa [abs_of_nonneg hx0] using hlog_ge1 x
        linarith
      have h1 : HasDerivAt (fun z : ℝ ↦ 2 * Real.log (z + Real.exp 1))
          (2 * (x + Real.exp 1)⁻¹) x := by
        have hlin : HasDerivAt (fun z : ℝ ↦ z + Real.exp 1) 1 x :=
          (hasDerivAt_id x).add_const (Real.exp 1)
        have hlg := (Real.hasDerivAt_log harg_pos.ne').comp x hlin
        simpa [mul_one] using hlg.const_mul 2
      have h2 := (h1.inv (by positivity)).neg
      refine h2.congr_deriv ?_
      dsimp only [φ_h]
      rw [abs_of_nonneg hx0]
      field_simp
    have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
      (hg_deriv 0 (le_refl 0)).continuousAt.continuousWithinAt
    have hg_lim : Tendsto g atTop (𝓝 (0 : ℝ)) := by
      have hadd : Tendsto (fun x : ℝ ↦ x + Real.exp 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - Real.exp 1, fun x hx ↦ by linarith⟩
      have hlg : Tendsto (fun x : ℝ ↦ 2 * Real.log (x + Real.exp 1)) atTop atTop :=
        (Real.tendsto_log_atTop.comp hadd).const_mul_atTop zero_lt_two
      dsimp only [g]
      simpa using (tendsto_inv_atTop_zero.comp hlg).neg
    have hIoi_int : IntegrableOn φ_h (Set.Ioi 0) volume :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hg_cont
        (fun x hx ↦ hg_deriv x hx.le) (fun x _ ↦ (hφ_pos x).le) hg_lim
    have hIoi_val : ∫ x in Set.Ioi (0 : ℝ), φ_h x = 1 / 2 := by
      have hv := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hg_cont
        (fun x hx ↦ hg_deriv x hx.le) (fun x _ ↦ (hφ_pos x).le) hg_lim
      rw [hv]
      dsimp only [g]
      rw [zero_add, Real.log_exp]
      norm_num
    have hIci_int : IntegrableOn φ_h (Set.Ici 0) volume :=
      hIoi_int.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
    have hIic_int : IntegrableOn φ_h (Set.Iic 0) volume := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := φ_h) (s := Set.Ici 0)
      have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici 0) = Set.Iic 0 := by
        ext x
        simp
      have hcomp : φ_h ∘ (Neg.neg : ℝ → ℝ) = φ_h := funext hφ_even
      rw [hpre, hcomp] at hmp
      exact hmp.mpr hIci_int
    have hφ_int : Integrable φ_h volume := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ici]
      exact hIic_int.union hIci_int
    have hIic_val : ∫ x in Set.Iic (0 : ℝ), φ_h x = 1 / 2 := by
      have hcomp : (∫ x in Set.Iic (0 : ℝ), φ_h x) = ∫ x in Set.Iic (0 : ℝ), φ_h (-x) := by
        refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ (hφ_even x).symm
      rw [hcomp, integral_comp_neg_Iic 0 φ_h, neg_zero, hIoi_val]
    have htot : ∫ x : ℝ, φ_h x = 1 := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hIoi_int,
        hIic_val, hIoi_val]
      norm_num
    exact ⟨fun x ↦ (hφ_pos x).le, hφ_int, htot⟩
  have hnot_int : ∀ t : ℝ, 0 < t →
      ¬ Integrable (fun x : ℝ ↦ heatFlow φ_h t x * Real.log (heatFlow φ_h t x)) volume := by
    intro t ht hint
    set c_k : ℝ := (4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2) * Real.exp (-1 / (4 * t))
    have _hc_k_pos : 0 < c_k := by positivity
    set c₀ : ℝ := c_k / 4
    have hc₀_pos : 0 < c₀ := by positivity
    have hlow : ∀ x : ℝ, 0 ≤ x → c₀ * φ_h x ≤ heatFlow φ_h t x := by
      intro x hx
      have hpt_bd : ∀ y ∈ Set.Icc (x - 1) (x + 1),
          c_k * ((1 / 8 : ℝ) * φ_h x) ≤ heatKernel t (x - y) * φ_h y := by
        intro y hy
        have hxy : ‖x - y‖ ^ 2 ≤ 1 := by
          have habs : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x - y)]
        have hk_ge : c_k ≤ heatKernel t (x - y) := by
          rw [heatKernel_apply]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hxy (by positivity)
        have hy_abs : |y| ≤ x + 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        have hlin_le : |y| + Real.exp 1 ≤ 2 * (x + Real.exp 1) := by linarith
        have hlog_le : Real.log (|y| + Real.exp 1) ≤ 2 * Real.log (x + Real.exp 1) := by
          have h1 : Real.log (|y| + Real.exp 1) ≤ Real.log (2 * (x + Real.exp 1)) :=
            Real.log_le_log (by positivity) hlin_le
          have h2 : Real.log (2 * (x + Real.exp 1)) =
              Real.log 2 + Real.log (x + Real.exp 1) :=
            Real.log_mul (by norm_num) (by positivity)
          have h3 : Real.log 2 ≤ Real.log (x + Real.exp 1) :=
            Real.log_le_log (by norm_num) (by linarith)
          linarith
        have hden_le : 2 * (|y| + Real.exp 1) * (Real.log (|y| + Real.exp 1)) ^ 2 ≤
            8 * (2 * (x + Real.exp 1) * (Real.log (x + Real.exp 1)) ^ 2) := by
          have hl_pos : 0 < Real.log (|y| + Real.exp 1) := by linarith [hlog_ge1 y]
          have hsq : (Real.log (|y| + Real.exp 1)) ^ 2 ≤ (2 * Real.log (x + Real.exp 1)) ^ 2 :=
            pow_le_pow_left₀ hl_pos.le hlog_le 2
          calc 2 * (|y| + Real.exp 1) * (Real.log (|y| + Real.exp 1)) ^ 2
              ≤ 2 * (2 * (x + Real.exp 1)) * (2 * Real.log (x + Real.exp 1)) ^ 2 := by gcongr
            _ = 8 * (2 * (x + Real.exp 1) * (Real.log (x + Real.exp 1)) ^ 2) := by ring
        have hφ_ge : (1 / 8 : ℝ) * φ_h x ≤ φ_h y := by
          dsimp only [φ_h]
          rw [abs_of_nonneg hx]
          have hd1 : 0 < 2 * (|y| + Real.exp 1) * (Real.log (|y| + Real.exp 1)) ^ 2 := by
            have := hlog_ge1 y
            positivity
          have _hd2 : 0 < 2 * (x + Real.exp 1) * (Real.log (x + Real.exp 1)) ^ 2 := by
            have := hlog_ge1 x
            rw [abs_of_nonneg hx] at this
            positivity
          rw [one_div, ← mul_inv]
          exact inv_anti₀ hd1 hden_le
        exact mul_le_mul hk_ge hφ_ge (by positivity) (heatKernel_pos ht _).le
      have hint_y : Integrable (fun y : ℝ ↦ heatKernel t (x - y) * φ_h y) volume := by
        set M := (4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2)
        refine (hpd.integrable.const_mul M).mono'
          ((((contDiff_heatKernel t (k := 0)).continuous.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hpd.integrable.aestronglyMeasurable))
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (hpd.nonneg y))]
        exact mul_le_mul_of_nonneg_right (heatKernel_le ht _) (hpd.nonneg y)
      have hset_le : ∫ y in Set.Icc (x - 1) (x + 1), heatKernel t (x - y) * φ_h y ≤
          heatFlow φ_h t x := by
        rw [heatFlow_apply]
        exact MeasureTheory.setIntegral_le_integral hint_y
          (Eventually.of_forall fun y ↦ mul_nonneg (heatKernel_pos ht _).le (hpd.nonneg y))
      have hconst_le : c₀ * φ_h x ≤
          ∫ y in Set.Icc (x - 1) (x + 1), heatKernel t (x - y) * φ_h y := by
        have hconst_val : ∫ _y in Set.Icc (x - 1) (x + 1), c_k * ((1 / 8 : ℝ) * φ_h x) =
            c₀ * φ_h x := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          dsimp only [c₀]
          ring
        rw [← hconst_val]
        exact setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          hint_y.integrableOn measurableSet_Icc hpt_bd
      exact hconst_le.trans hset_le
    have htend0 : Tendsto (fun x : ℝ ↦ heatFlow φ_h t x) atTop (𝓝 0) := by
      simp_rw [heatFlow_apply]
      set M := (4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2)
      have h0 : ∫ _y : ℝ, (0 : ℝ) = 0 := integral_zero ℝ ℝ
      rw [← h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * φ_h y)
        (Eventually.of_forall fun x ↦
          ((contDiff_heatKernel t (k := 0)).continuous.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hpd.integrable.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ ?_)
        (hpd.integrable.const_mul M) (Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (hpd.nonneg y))]
        exact mul_le_mul_of_nonneg_right (heatKernel_le ht _) (hpd.nonneg y)
      · have hsub : Tendsto (fun x : ℝ ↦ x - y) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + y, fun x hx ↦ by linarith⟩
        have hsq : Tendsto (fun x : ℝ ↦ (x - y) ^ 2) atTop atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
        have hdiv : Tendsto (fun x : ℝ ↦ -((x - y) ^ 2) / (4 * t)) atTop atBot := by
          have hd := Filter.Tendsto.atTop_div_const_of_neg (by linarith : -(4 * t) < 0) hsq
          refine hd.congr fun x ↦ ?_
          ring
        have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-((x - y) ^ 2) / (4 * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hdiv
        have hker : Tendsto (fun x : ℝ ↦ heatKernel t (x - y)) atTop (𝓝 0) := by
          have hmul := hexp.const_mul ((4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2))
          rw [mul_zero] at hmul
          refine hmul.congr fun x ↦ ?_
          rw [heatKernel_apply]
          simp [Real.norm_eq_abs, sq_abs]
        simpa using hker.mul_const (φ_h y)
    have hmono_ulog : MonotoneOn (fun u : ℝ ↦ -(u * Real.log u)) (Set.Ioc 0 (Real.exp (-1))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp (-1))) ?_ ?_ ?_
      · intro u hu
        exact ((continuousAt_id.mul (Real.continuousAt_log hu.1.ne')).neg).continuousWithinAt
      · rw [interior_Ioc]
        intro u hu
        exact (((hasDerivAt_id u).mul
          (Real.hasDerivAt_log hu.1.ne')).neg).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro u hu
        have hder : HasDerivAt (fun w : ℝ ↦ -(w * Real.log w)) (-(Real.log u + 1)) u := by
          have h := ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.1.ne')).neg
          refine h.congr_deriv ?_
          dsimp only [id_eq]
          have hu_ne : u ≠ 0 := hu.1.ne'
          field_simp
        rw [hder.deriv]
        have hlu : Real.log u ≤ -1 := (Real.log_le_iff_le_exp hu.1).mpr hu.2.le
        linarith
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htend0.eventually (Iic_mem_nhds (Real.exp_pos (-1))))
    have hlog_atTop : Tendsto (fun x : ℝ ↦ 2 * (Real.log (x + Real.exp 1)) ^ 2) atTop atTop := by
      have hadd : Tendsto (fun x : ℝ ↦ x + Real.exp 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - Real.exp 1, fun x hx ↦ by linarith⟩
      exact ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp hadd)).const_mul_atTop zero_lt_two
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hlog_atTop.eventually_ge_atTop c₀)
    set R₁ : ℝ := max (max R₀ R₂) 0
    have hR₁_nn : 0 ≤ R₁ := le_max_right _ _
    set M_int : ℝ := ∫ x : ℝ, |heatFlow φ_h t x * Real.log (heatFlow φ_h t x)|
    have hbd_B : ∀ B : ℝ, R₁ ≤ B →
        (c₀ / 2) * (Real.log (Real.log (B + Real.exp 1)) -
          Real.log (Real.log (R₁ + Real.exp 1))) ≤ M_int := by
      intro B hB
      let H : ℝ → ℝ := fun x ↦ Real.log (Real.log (x + Real.exp 1))
      have hH_deriv : ∀ x ∈ Set.uIcc R₁ B,
          HasDerivAt H (((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹) x := by
        intro x hx
        rw [Set.uIcc_of_le hB] at hx
        have hx0 : 0 ≤ x := hR₁_nn.trans hx.1
        have harg_pos : 0 < x + Real.exp 1 := by linarith [Real.exp_pos 1]
        have hlg_ge : 1 ≤ Real.log (x + Real.exp 1) := by
          simpa [abs_of_nonneg hx0] using hlog_ge1 x
        have hlg_pos : 0 < Real.log (x + Real.exp 1) := by linarith
        have hinner : HasDerivAt (fun z : ℝ ↦ Real.log (z + Real.exp 1))
            ((x + Real.exp 1)⁻¹) x := by
          have hlin : HasDerivAt (fun z : ℝ ↦ z + Real.exp 1) 1 x :=
            (hasDerivAt_id x).add_const (Real.exp 1)
          have hlg := (Real.hasDerivAt_log harg_pos.ne').comp x hlin
          exact hlg.congr_deriv (by ring)
        have hcomp := (Real.hasDerivAt_log hlg_pos.ne').comp x hinner
        refine hcomp.congr_deriv ?_
        field_simp
      have hH_cont : ContinuousOn (fun x : ℝ ↦ ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹)
          (Set.uIcc R₁ B) := by
        refine ContinuousOn.inv₀
          ((continuousOn_id.add continuousOn_const).mul
            (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const)
              fun x hx ↦ by
                rw [Set.uIcc_of_le hB] at hx
                have : 0 ≤ x := hR₁_nn.trans hx.1
                have hpos : 0 < x + Real.exp 1 := by linarith [Real.exp_pos 1]
                exact hpos.ne'))
          fun x hx ↦ ?_
        rw [Set.uIcc_of_le hB] at hx
        have hx0 : 0 ≤ x := hR₁_nn.trans hx.1
        have harg_pos : 0 < x + Real.exp 1 := by linarith [Real.exp_pos 1]
        have hlg_ge : 1 ≤ Real.log (x + Real.exp 1) := by
          simpa [abs_of_nonneg hx0] using hlog_ge1 x
        exact mul_ne_zero harg_pos.ne' (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
        hH_cont.intervalIntegrable
      have hpt_bd : ∀ x ∈ Set.Ioc R₁ B,
          (c₀ / 2) * ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹ ≤
            |heatFlow φ_h t x * Real.log (heatFlow φ_h t x)| := by
        intro x hx
        have hx0 : 0 ≤ x := hR₁_nn.trans hx.1.le
        have hx_R0 : R₀ ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx.1.le
        have hx_R2 : R₂ ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx.1.le
        have hφ_x : c₀ * φ_h x ≤ heatFlow φ_h t x := hlow x hx0
        have hht_le : heatFlow φ_h t x ≤ Real.exp (-1) := hR₀ x hx_R0
        have hlog_neg : Real.log (heatFlow φ_h t x) ≤ 0 := by
          have hl : Real.log (heatFlow φ_h t x) ≤ -1 :=
            (Real.log_le_iff_le_exp (heatFlow_pos hpd ht x)).mpr hht_le
          linarith
        have habs_eq : |heatFlow φ_h t x * Real.log (heatFlow φ_h t x)| =
            -(heatFlow φ_h t x * Real.log (heatFlow φ_h t x)) :=
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (heatFlow_nonneg hpd ht x) hlog_neg)
        have hmono := hmono_ulog ⟨mul_pos hc₀_pos (hφ_pos x), hφ_x.trans hht_le⟩
          ⟨heatFlow_pos hpd ht x, hht_le⟩ hφ_x
        have hc0_le : c₀ ≤ 2 * (Real.log (x + Real.exp 1)) ^ 2 := hR₂ x hx_R2
        have hlg_ge : 1 ≤ Real.log (x + Real.exp 1) := by
          simpa [abs_of_nonneg hx0] using hlog_ge1 x
        have harg_pos : 0 < x + Real.exp 1 := by linarith [Real.exp_pos 1]
        have hlg_pos : 0 < Real.log (x + Real.exp 1) := by linarith
        have hcφ_le : c₀ * φ_h x ≤ (x + Real.exp 1)⁻¹ := by
          dsimp only [φ_h]
          rw [abs_of_nonneg hx0, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
            le_div_iff₀ harg_pos]
          calc c₀ * (x + Real.exp 1)
              ≤ (2 * (Real.log (x + Real.exp 1)) ^ 2) * (x + Real.exp 1) :=
                mul_le_mul_of_nonneg_right hc0_le harg_pos.le
            _ = 2 * (x + Real.exp 1) * (Real.log (x + Real.exp 1)) ^ 2 := by ring
        have hneg_log : Real.log (x + Real.exp 1) ≤ -Real.log (c₀ * φ_h x) := by
          have hl := Real.log_le_log (mul_pos hc₀_pos (hφ_pos x)) hcφ_le
          rw [Real.log_inv] at hl
          linarith
        have hprod_ge : (c₀ / 2) * ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹ ≤
            -(c₀ * φ_h x * Real.log (c₀ * φ_h x)) := by
          have h1 : (c₀ * φ_h x) * Real.log (x + Real.exp 1) ≤
              (c₀ * φ_h x) * (-Real.log (c₀ * φ_h x)) :=
            mul_le_mul_of_nonneg_left hneg_log (mul_pos hc₀_pos (hφ_pos x)).le
          have h2 : (c₀ / 2) * ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹ =
              (c₀ * φ_h x) * Real.log (x + Real.exp 1) := by
            dsimp only [φ_h]
            rw [abs_of_nonneg hx0]
            field_simp [harg_pos.ne', hlg_pos.ne']
          linarith
        rw [habs_eq]
        exact hprod_ge.trans hmono
      have hIoc_int : IntegrableOn
          (fun x : ℝ ↦ (c₀ / 2) * ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹)
          (Set.Ioc R₁ B) volume := by
        have hi : IntervalIntegrable
            (fun x : ℝ ↦ (c₀ / 2) * ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹)
            volume R₁ B :=
          (hH_cont.const_mul (c₀ / 2)).intervalIntegrable
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp hi
      have hIoc_val : ∫ x in Set.Ioc R₁ B,
          (c₀ / 2) * ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹ =
          (c₀ / 2) * (H B - H R₁) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hB, hftc]
      have hmono_int : ∫ x in Set.Ioc R₁ B,
          (c₀ / 2) * ((x + Real.exp 1) * Real.log (x + Real.exp 1))⁻¹ ≤
          ∫ x in Set.Ioc R₁ B, |heatFlow φ_h t x * Real.log (heatFlow φ_h t x)| :=
        setIntegral_mono_on hIoc_int hint.abs.integrableOn measurableSet_Ioc hpt_bd
      have hfull_le : ∫ x in Set.Ioc R₁ B, |heatFlow φ_h t x * Real.log (heatFlow φ_h t x)| ≤
          M_int :=
        MeasureTheory.setIntegral_le_integral hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      exact (hIoc_val ▸ hmono_int).trans hfull_le
    have hH_tend : Tendsto (fun B : ℝ ↦
        (c₀ / 2) * (Real.log (Real.log (B + Real.exp 1)) -
          Real.log (Real.log (R₁ + Real.exp 1)))) atTop atTop := by
      have hadd : Tendsto (fun B : ℝ ↦ B + Real.exp 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - Real.exp 1, fun x hx ↦ by linarith⟩
      have hll : Tendsto (fun B : ℝ ↦ Real.log (Real.log (B + Real.exp 1))) atTop atTop :=
        Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hadd)
      have hsub : Tendsto (fun B : ℝ ↦ Real.log (Real.log (B + Real.exp 1)) -
          Real.log (Real.log (R₁ + Real.exp 1))) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ by
          obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hll.eventually_ge_atTop
            (b + Real.log (Real.log (R₁ + Real.exp 1))))
          exact ⟨B₀, fun B hB ↦ by linarith [hB₀ B hB]⟩
      exact hsub.const_mul_atTop (by positivity : 0 < c₀ / 2)
    obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp (hH_tend.eventually_ge_atTop (M_int + 1))
    have hlt := hbd_B (max R₁ B₁) (le_max_left _ _)
    have hgt := hB₁ (max R₁ B₁) (le_max_right _ _)
    linarith
  have hsh0 : ∀ t : ℝ, 0 < t → InformationTheory.shannonDiffEntropy (heatFlow φ_h t) = 0 := by
    intro t ht
    rw [InformationTheory.shannonDiffEntropy_def, integral_undef (hnot_int t ht), neg_zero]
  have hfish_pos : ∀ t : ℝ, 0 < t →
      0 < InformationTheory.densityFisherInfo (heatFlow φ_h t) := by
    intro t ht
    rw [densityFisherInfo_heatFlow_eq hpd ht]
    set u := transformedDensity 1 φ_h t
    have hu_cd := contDiff_transformedDensity hpd 1 ht
    have hgrad_cont : Continuous (fun x : ℝ ↦ ‖∇ u x‖ ^ 2) :=
      ((InnerProductSpace.toDual ℝ ℝ).symm.continuous.comp
        (hu_cd.continuous_fderiv (by simp))).norm.pow 2
    have hgrad_int : Integrable (fun x : ℝ ↦ ‖∇ u x‖ ^ 2) volume := by
      have h2 := integrable_norm_iteratedFDeriv_transformedDensity_rpow hpd (δ := 1)
        (by norm_num) ht (p := 2) (by norm_num) (m := 1) le_rfl (by norm_num)
      refine h2.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.rpow_two, norm_iteratedFDeriv_one]
      congr 1
      change ‖fderiv ℝ u x‖ = ‖(InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ u x)‖
      rw [LinearIsometryEquiv.norm_map]
    have hI_nn : 0 ≤ ∫ x : ℝ, ‖∇ u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rcases lt_or_eq_of_le hI_nn with hlt | heq0
    · linarith
    · exfalso
      have hae0 : (fun x : ℝ ↦ ‖∇ u x‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hgrad_int).mp heq0.symm
      have hfun0 : (fun x : ℝ ↦ ‖∇ u x‖ ^ 2) = 0 :=
        Measure.eq_of_ae_eq hae0 hgrad_cont continuous_zero
      have hfd0 : ∀ x : ℝ, fderiv ℝ u x = 0 := by
        intro x
        have hnx : ‖∇ u x‖ ^ 2 = 0 := congrFun hfun0 x
        have hgrad0 : ∇ u x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnx)
        have hnorm0 : ‖fderiv ℝ u x‖ = 0 := by
          have hng : ‖∇ u x‖ = 0 := by rw [hgrad0, norm_zero]
          change ‖(InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ u x)‖ = 0 at hng
          rwa [LinearIsometryEquiv.norm_map] at hng
        exact norm_eq_zero.mp hnorm0
      have hu_const : ∀ x : ℝ, u x = u 0 := fun x ↦
        is_const_of_fderiv_eq_zero (hu_cd.differentiable (by simp)) hfd0 x 0
      have hφ_const : ∀ x : ℝ, heatFlow φ_h t x = heatFlow φ_h t 0 := by
        intro x
        have hx := congrArg (fun a : ℝ ↦ a ^ 2) (hu_const x)
        have hsq : ∀ y : ℝ, (u y) ^ 2 = heatFlow φ_h t y := fun y ↦ by
          dsimp only [u]
          rw [transformedDensity_apply, ← Real.rpow_natCast,
            ← Real.rpow_mul (heatFlow_nonneg hpd ht y), Nat.cast_ofNat]
          norm_num
        simpa [hsq] using hx
      set c := heatFlow φ_h t 0
      have hc_pos : 0 < c := heatFlow_pos hpd ht 0
      have hset_le := MeasureTheory.setIntegral_le_integral (integrable_heatFlow hpd ht)
        (Eventually.of_forall (heatFlow_nonneg hpd ht)) (s := Set.Icc 0 (2 / c))
      have hlhs : ∫ x in Set.Icc 0 (2 / c), heatFlow φ_h t x = 2 := by
        have heq_c : ∫ x in Set.Icc 0 (2 / c), heatFlow φ_h t x = ∫ _x in Set.Icc 0 (2 / c), c :=
          setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hφ_const x
        rw [heq_c, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by positivity : (0 : ℝ) ≤ 2 / c), sub_zero]
        field_simp [hc_pos.ne']
      rw [hlhs, integral_heatFlow hpd ht] at hset_le
      linarith
  have hderiv_ne : ∀ t : ℝ, 0 < t →
      deriv (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ_h s)) t ≠
        InformationTheory.densityFisherInfo (heatFlow φ_h t) := by
    intro t ht
    have hev : (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ_h s)) =ᶠ[𝓝 t]
        fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hsh0 s hs
    rw [hev.deriv_eq, deriv_const]
    exact (hfish_pos t ht).ne
  exact ⟨hpd, hnot_int, hsh0, hfish_pos, hderiv_ne⟩

/-- **Sharpness of the upper endpoint $q = 3$ (`\label{thm:ieee1}`, `mm.tex:236, 1407-1425`)**:
for every positive dimension `0 < finrank ℝ E` and every $q > 3$ (so $\delta = 2/q - 1 < -1/3$),
there exists a strictly positive smooth admissible test profile $u : E \to \mathbb{R}$ with all
positive powers and Bochner-inequality terms integrable such that
$$\int_E (\Delta u(x))^2\,dx + \left(\frac{2}{q} - 1\right)
  \int_E \Delta u(x)\,\frac{\|\nabla u(x)\|^2}{u(x)}\,dx < 0.$$ -/
theorem sharpness_tsallisEntropy_endpoint_three
    (hd : 0 < finrank ℝ E) {q : ℝ} (hq : 3 < q) :
    ∃ u : E → ℝ, ContDiff ℝ ⊤ u ∧ (∀ x : E, 0 < u x) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun x : E ↦ (u x) ^ p) volume) ∧
      Integrable (fun x : E ↦ (Δ u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
      Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume ∧
      0 < ∫ x : E, (Δ u x) ^ 2 ∧
      (∫ x : E, (Δ u x) ^ 2) + (2 / q - 1) * (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) < 0 := by
  have hq_pos : 0 < q := by linarith
  have hlt : 2 / q < 2 / 3 := by
    rw [div_lt_div_iff₀ hq_pos (by norm_num)]
    linarith
  exact sharpness_functional_endpoint_three hd (by linarith : 2 / q - 1 < -(1 / 3 : ℝ))

/-- **Non-vacuity witness**: verifies all main hypotheses jointly on concrete non-degenerate
objects:
1. the 2D standard isotropic Gaussian `φ₀₂` on `EuclideanSpace ℝ (Fin 2)` satisfies
   `HasFiniteSecondMoment`, hence concavity of $S_q(\phi_t)$ at $q = 2$, $q = 1$, and at the
   sharp multidimensional endpoint $q = 3$, with
   `φ₀₂ 0 ≠ φ₀₂ (EuclideanSpace.single 0 1)`;
2. the 1D standard isotropic Gaussian `φ₀₁` on `EuclideanSpace ℝ (Fin 1)` satisfies concavity of
   $S_{1/2}(\phi_t)$ (via `HasFiniteSecondMoment`) and $S_3(\phi_t)$ at the 1D endpoint $q = 3$;
3. `sharpness_tsallisEntropy_endpoint_three` fails for $q = 4 > 3$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonVacuity_gaussian_witness :
    let φ₀₂ : EuclideanSpace ℝ (Fin 2) → ℝ := InformationTheory.isotropicGaussianPDF 1
    let φ₀₁ : EuclideanSpace ℝ (Fin 1) → ℝ := InformationTheory.isotropicGaussianPDF 1
    InformationTheory.HasFiniteSecondMoment φ₀₂ ∧
    φ₀₂ 0 ≠ φ₀₂ (EuclideanSpace.single 0 1) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal 2 (heatFlow φ₀₂ t)) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal 3 (heatFlow φ₀₂ t)) ∧
    ConcaveOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ InformationTheory.shannonDiffEntropy (heatFlow φ₀₂ t)) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal (1 / 2 : ℝ) (heatFlow φ₀₁ t)) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ tsallisEntropyReal 3 (heatFlow φ₀₁ t)) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ω u ∧ (∀ x, 0 < u x) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun x ↦ (u x) ^ p) volume) ∧
      Integrable (fun x ↦ (Δ u x) ^ 2) volume ∧
      Integrable (fun x ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
      Integrable (fun x ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume ∧
      Integrable (fun x ↦ u x * hessianFrobNormSq (fun y ↦ √(u y)) x) volume ∧
      0 < ∫ x, (Δ u x) ^ 2 ∧
      (∫ x, (Δ u x) ^ 2) + ((2 : ℝ) / 4 - 1) * (∫ x, Δ u x * (‖∇ u x‖ ^ 2 / u x)) < 0) := by
  intro φ₀₂ φ₀₁
  have hfm2 : InformationTheory.HasFiniteSecondMoment φ₀₂ :=
    InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF zero_lt_one
  have hfm1 : InformationTheory.HasFiniteSecondMoment φ₀₁ :=
    InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF zero_lt_one
  have hpd1 : InformationTheory.IsProbabilityDensity φ₀₁ := hfm1.isProbabilityDensity
  have hdim1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hdim2 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hne_gauss : φ₀₂ 0 ≠ φ₀₂ (EuclideanSpace.single 0 1) := by
    dsimp only [φ₀₂]
    rw [InformationTheory.isotropicGaussianPDF_apply zero_lt_one,
      InformationTheory.isotropicGaussianPDF_apply zero_lt_one]
    have hnorm0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by simp
    have hnorm1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      simp
    rw [hnorm0, hnorm1]
    intro heq
    have hpref : (0 : ℝ) < (2 * π * 1) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) := by
      positivity
    have hexp := mul_left_cancel₀ hpref.ne' heq
    have harg := Real.exp_injective hexp
    norm_num at harg
  exact ⟨hfm2, hne_gauss,
    tsallisEntropy_concave_multiDim hfm2.isProbabilityDensity (by norm_num) (by norm_num)
      (fun h ↦ by norm_num at h),
    tsallisEntropy_concave_multiDim hfm2.isProbabilityDensity (by norm_num) le_rfl
      (fun h ↦ by norm_num at h),
    shannonDiffEntropy_concave_of_hasFiniteSecondMoment hfm2,
    tsallisEntropy_concave_oneDim_of_hasFiniteSecondMoment hdim1 hpd1 (by norm_num) (by norm_num)
      (fun _ ↦ hfm1),
    tsallisEntropy_concave_oneDim hdim1 hpd1 (by norm_num) le_rfl (fun h ↦ by norm_num at h)
      (fun h ↦ by norm_num at h),
    sharpness_tsallisEntropy_endpoint_three hdim2 (by norm_num : (3 : ℝ) < 4)⟩

end TheoremOneAndWitness

end Papers.arxiv_2601_12944
