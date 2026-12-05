module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Simone Warzel, "Lower
   bound on the mixing time of $p$-spin glasses", arXiv:2605.14681,
   https://arxiv.org/abs/2605.14681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14681.Defs
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Probability.ConfigurationModel.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gaussian Tail Estimates, Binary Entropy Bounds, and Overlap-Sphere Control

Analytic Gaussian tail bounds, expected size of the large negative fluctuation set, binary
entropy inequalities, and the union-bound estimate on the Gaussian energy decomposition over
Hamming spheres for the Ising $p$-spin glass (`arXiv:2605.14681`, Kouraich–Warzel), formalized in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14681.gaussianQ_eq_measureReal_neg_pSpinHamiltonian_gt`,
  `Papers.arxiv_2605_14681.gaussianQ_le_inv_sqrt_two_pi_mul_exp`,
  `Papers.arxiv_2605_14681.inv_sqrt_two_pi_mul_one_sub_le_gaussianQ`:
  exact Gaussian tail law for $-H(\sigma)$ and classical two-sided Gaussian tail bounds.
- `Papers.arxiv_2605_14681.integral_card_largeFluctuationSet_eq`,
  `Papers.arxiv_2605_14681.integral_card_largeFluctuationSet_ge`:
  exact formula and exponential lower bound for $\mathbb{E}[|\mathcal{L}_\varepsilon|]$.
- `Papers.arxiv_2605_14681.binEntropy_two_mul_le`,
  `Papers.arxiv_2605_14681.binEntropy_le_two_mul_log_inv`,
  `Papers.arxiv_2605_14681.binEntropy_one_sub_div_two_le`:
  analytic upper bounds for binary entropy.
- `Papers.arxiv_2605_14681.measureReal_exists_gaussianDecomp_lt_le`:
  exponential upper bound on the probability that some $\sigma_0 \in \mathcal{L}_\varepsilon$
  admits $\tau \in S_r(\sigma_0)$ with atypically negative $G_{\sigma_0}(\tau)$.

## Source correspondence

In `main.tex` (`arXiv:2605.14681`, Section 2.2):
- `main.tex:350-352`: `gaussianQ_eq_measureReal_neg_pSpinHamiltonian_gt`.
- Eq. `(2.8)` (`\label{eq:errorint}`, `main.tex:354-356`):
  `gaussianQ_le_inv_sqrt_two_pi_mul_exp`, `inv_sqrt_two_pi_mul_one_sub_le_gaussianQ`.
- Eq. `(2.9)` (`\label{eq:Llower}`, `main.tex:358-360`):
  `integral_card_largeFluctuationSet_eq`, `integral_card_largeFluctuationSet_ge`.
- Lemma (`\label{lem:P2}`, `main.tex:411-427`):
  `measureReal_exists_gaussianDecomp_lt_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_14681

open Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal Topology

/-! ### 1. Gaussian tail identities and two-sided tail bounds -/

section GaussianTailBounds

private lemma gaussianQ_eq_measureReal_lt_neg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hX : HasLaw X (gaussianReal 0 v) μ) (u : ℝ) :
    μ.real {ω | X ω < -(u * Real.sqrt (v : ℝ))} = ProbabilityTheory.gaussianQ u := by
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv
  let c : ℝ := (Real.sqrt (v : ℝ))⁻¹
  have hneg : HasLaw (fun ω ↦ -X ω) (gaussianReal 0 v) μ := by
    simpa [Pi.neg_def] using gaussianReal_neg hX
  have hscaled : HasLaw (fun ω ↦ c * (-X ω)) (gaussianReal 0 1) μ := by
    have hmul := gaussianReal_const_mul hneg c
    have hc_var : NNReal.mk (c ^ 2) (sq_nonneg c) * v = 1 := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c, inv_pow,
        Real.sq_sqrt hv.le]
      exact inv_mul_cancel₀ hv.ne'
    rwa [mul_zero, hc_var] at hmul
  have hset : {ω | X ω < -(u * Real.sqrt (v : ℝ))} = {ω | u < c * (-X ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, c, lt_neg]
    rw [mul_comm u]
    exact (lt_inv_mul_iff₀ hs_pos).symm
  rw [hset, hscaled.measureReal_eq (p := fun x ↦ u < x) measurableSet_Ioi,
    ProbabilityTheory.gaussianQ_eq_measureReal_Ioi u]
  rfl

/-- For $N > 0$, $\mathbb{P}(-H(\sigma) > u \sqrt{N}) = \Phi(u)$ for every spin configuration
$\sigma$. -/
theorem gaussianQ_eq_measureReal_neg_pSpinHamiltonian_gt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ} (hN : 0 < N)
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (σ : Fin N → Bool) (u : ℝ) :
    μ.real {ω | u * Real.sqrt (N : ℝ) < -pSpinHamiltonian (g ω) σ} =
      ProbabilityTheory.gaussianQ u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hset : {ω | u * Real.sqrt (N : ℝ) < -pSpinHamiltonian (g ω) σ} =
      {ω | pSpinHamiltonian (g ω) σ < -(u * Real.sqrt ((N : ℝ≥0) : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, NNReal.coe_natCast, lt_neg]
  rw [hset]
  exact gaussianQ_eq_measureReal_lt_neg_of_hasLaw (v := (N : ℝ≥0)) hN_pos
    (hasLaw_pSpinHamiltonian hN hg σ) u

/-- Classical Gaussian upper tail bound: for $u > 0$,
$\Phi(u) \le \frac{1}{\sqrt{2\pi} u} e^{-u^2/2}$. -/
theorem gaussianQ_le_inv_sqrt_two_pi_mul_exp {u : ℝ} (hu : 0 < u) :
    ProbabilityTheory.gaussianQ u ≤
      (Real.sqrt (2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2) := by
  have h := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal u
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at h
  have h' : ProbabilityTheory.gaussianQ u <
      u⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) :=
    (lt_inv_mul_iff₀ hu).mpr (by simpa [mul_comm] using h)
  have heq : u⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) =
      (Real.sqrt (2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2) := by
    rw [mul_inv_rev, mul_assoc, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]
  exact heq ▸ h'.le

private lemma hasDerivAt_millsApprox_diff {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ (t⁻¹ - t⁻¹ ^ 3) * gaussianPDFReal 0 1 t - ProbabilityTheory.gaussianQ t)
      (3 * u⁻¹ ^ 4 * gaussianPDFReal 0 1 u) u := by
  have hinv := hasDerivAt_inv hu.ne'
  have hpoly : HasDerivAt (fun t : ℝ ↦ t⁻¹ - t⁻¹ ^ 3)
      (-(u ^ 2)⁻¹ - 3 * u⁻¹ ^ 2 * -(u ^ 2)⁻¹) u :=
    hinv.fun_sub (hinv.pow 3)
  have hφ : HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
    simpa [sub_zero, NNReal.coe_one, div_one] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u
  refine ((hpoly.fun_mul hφ).fun_sub (ProbabilityTheory.hasDerivAt_gaussianQ u)).congr_deriv ?_
  have hu0 : u ≠ 0 := hu.ne'
  field_simp [hu0]
  ring

private lemma tendsto_millsApprox_diff_atTop :
    Tendsto (fun t ↦ (t⁻¹ - t⁻¹ ^ 3) * gaussianPDFReal 0 1 t - ProbabilityTheory.gaussianQ t)
      atTop (𝓝 0) := by
  have hmaj : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (Real.sqrt (2 * Real.pi))⁻¹
  have hterm : Tendsto (fun t ↦ (t⁻¹ - t⁻¹ ^ 3) * gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
      have hinv3 : t⁻¹ ^ 3 ≤ t⁻¹ := by
        nlinarith [sq_nonneg t⁻¹, inv_nonneg.mpr ht_pos.le]
      exact mul_nonneg (sub_nonneg.mpr hinv3) (gaussianPDFReal_nonneg 0 1 t)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hpoly_le : t⁻¹ - t⁻¹ ^ 3 ≤ t⁻¹ := by
        linarith [pow_nonneg (inv_nonneg.mpr ht_pos.le) 3]
      have hφ_le : gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        exact mul_le_of_le_one_right (by positivity) hexp
      exact mul_le_mul hpoly_le hφ_le (gaussianPDFReal_nonneg 0 1 t)
        (inv_nonneg.mpr ht_pos.le)
  simpa using hterm.sub ProbabilityTheory.tendsto_gaussianQ_atTop

/-- Classical Gaussian lower tail bound: for $u > 0$,
$\frac{1}{\sqrt{2\pi} u} (1 - u^{-2}) e^{-u^2/2} \le \Phi(u)$. -/
theorem inv_sqrt_two_pi_mul_one_sub_le_gaussianQ {u : ℝ} (hu : 0 < u) :
    (Real.sqrt (2 * Real.pi) * u)⁻¹ * (1 - (u ^ 2)⁻¹) * Real.exp (-u ^ 2 / 2) ≤
      ProbabilityTheory.gaussianQ u := by
  let f : ℝ → ℝ := fun t ↦
    (t⁻¹ - t⁻¹ ^ 3) * gaussianPDFReal 0 1 t - ProbabilityTheory.gaussianQ t
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_millsApprox_diff ht).differentiableAt.differentiableWithinAt
  have hf_mono : StrictMonoOn f (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hf_diff.continuousOn fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_millsApprox_diff ht).deriv]
    have hφ : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have ht0 : 0 < t := ht
    positivity
  have hle_zero : f u ≤ 0 :=
    ge_of_tendsto tendsto_millsApprox_diff_atTop
      (eventually_atTop.mpr ⟨u, fun y hy ↦ hf_mono.monotoneOn hu (lt_of_lt_of_le hu hy) hy⟩)
  have hrew : (Real.sqrt (2 * Real.pi) * u)⁻¹ * (1 - (u ^ 2)⁻¹) * Real.exp (-u ^ 2 / 2) -
      ProbabilityTheory.gaussianQ u = f u := by
    dsimp only [f]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv_rev]
    rw [show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]
    have hu0 : u ≠ 0 := hu.ne'
    field_simp [hu0]
  linarith

end GaussianTailBounds

/-! ### 2. Expected size of the large negative fluctuation set -/

section LargeFluctuationExpectation

/-- Exact expectation of $|\mathcal{L}_\varepsilon|$: for $N > 0$,
$\mathbb{E}[|\mathcal{L}_\varepsilon|] = 2^N \Phi(\sqrt{N} \beta_c (1 - \varepsilon))$. -/
theorem integral_card_largeFluctuationSet_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ} (hN : 0 < N)
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g) (ε : ℝ) :
    (∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ) =
      (2 : ℝ) ^ N *
        ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) := by
  have := hg.isProbabilityMeasure
  let c : ℝ := criticalBeta * (1 - ε) * (N : ℝ)
  have hcard : ∀ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) =
      ∑ σ : Fin N → Bool, if c < -pSpinHamiltonian (g ω) σ then (1 : ℝ) else 0 := fun ω ↦ by
    simp only [largeFluctuationSet_def, c, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  simp_rw [hcard]
  have hint : ∀ σ : Fin N → Bool,
      Integrable (fun ω ↦ if c < -pSpinHamiltonian (g ω) σ then (1 : ℝ) else 0) μ := by
    intro σ
    have hX : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) σ) μ :=
      (hasLaw_neg_pSpinHamiltonian hN hg σ).aemeasurable
    let X' : Ω → ℝ := hX.mk (fun ω ↦ -pSpinHamiltonian (g ω) σ)
    have hX' : Measurable X' := hX.measurable_mk
    have hae : (fun ω ↦ -pSpinHamiltonian (g ω) σ) =ᵐ[μ] X' := hX.ae_eq_mk
    have hind : Integrable (Set.indicator {ω | c < X' ω} (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hX')
    refine hind.congr ?_
    filter_upwards [hae] with ω hω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω]
  rw [integral_finsetSum Finset.univ fun σ _ ↦ hint σ]
  have hterm : ∀ σ : Fin N → Bool,
      (∫ ω, (if c < -pSpinHamiltonian (g ω) σ then (1 : ℝ) else 0) ∂μ) =
        ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) := by
    intro σ
    have hX : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) σ) μ :=
      (hasLaw_neg_pSpinHamiltonian hN hg σ).aemeasurable
    let X' : Ω → ℝ := hX.mk (fun ω ↦ -pSpinHamiltonian (g ω) σ)
    have hX' : Measurable X' := hX.measurable_mk
    have hae : (fun ω ↦ -pSpinHamiltonian (g ω) σ) =ᵐ[μ] X' := hX.ae_eq_mk
    have h_eq1 : (∫ ω, (if c < -pSpinHamiltonian (g ω) σ then (1 : ℝ) else 0) ∂μ) =
        ∫ ω, Set.indicator {ω | c < X' ω} (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω]
    have h_eq2 : (∫ ω, Set.indicator {ω | c < X' ω} (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        μ.real {ω | c < X' ω} := by
      rw [integral_indicator (measurableSet_lt measurable_const hX'), setIntegral_const,
        smul_eq_mul, mul_one]
    have h_eq3 : μ.real {ω | c < X' ω} = μ.real {ω | c < -pSpinHamiltonian (g ω) σ} := by
      have hset : ({ω | c < X' ω} : Set Ω) =ᵐ[μ] {ω | c < -pSpinHamiltonian (g ω) σ} := by
        filter_upwards [hae] with ω hω
        simp only [hω]
      simpa [measureReal_def] using congrArg ENNReal.toReal (measure_congr hset)
    have hc_eq : c = (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) * Real.sqrt (N : ℝ) := by
      dsimp only [c]
      rw [mul_assoc (Real.sqrt (N : ℝ)), mul_assoc (Real.sqrt (N : ℝ)),
        mul_left_comm (Real.sqrt (N : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg N)]
    rw [h_eq1, h_eq2, h_eq3, hc_eq]
    exact gaussianQ_eq_measureReal_neg_pSpinHamiltonian_gt hN hg σ _
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Lower bound on $\mathbb{E}[|\mathcal{L}_\varepsilon|]$ for $N > 0$ and $\varepsilon < 1$. -/
theorem integral_card_largeFluctuationSet_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ} (hN : 0 < N)
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    {ε : ℝ} (hε : ε < 1) :
    (Real.sqrt (2 * Real.pi * (N : ℝ)) * criticalBeta * (1 - ε))⁻¹ *
        (1 - (criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ))⁻¹) *
        Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))) ≤
      ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ := by
  rw [integral_card_largeFluctuationSet_eq hN hg ε]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let u : ℝ := Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)
  have hu : 0 < u := by
    have := criticalBeta_pos
    have : 0 < 1 - ε := sub_pos.mpr hε
    positivity
  have hq := mul_le_mul_of_nonneg_left (inv_sqrt_two_pi_mul_one_sub_le_gaussianQ hu)
    (by positivity : 0 ≤ (2 : ℝ) ^ N)
  have hsqrt : Real.sqrt (2 * Real.pi) * u =
      Real.sqrt (2 * Real.pi * (N : ℝ)) * criticalBeta * (1 - ε) := by
    dsimp only [u]
    rw [← mul_assoc, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hu2 : u ^ 2 = criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ) := by
    dsimp only [u]
    rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    ring
  have hexp : (2 : ℝ) ^ N * Real.exp (-u ^ 2 / 2) =
      Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))) := by
    have h2N : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2)) := by
      have hlog2 : Real.log 2 = criticalBeta ^ 2 / 2 := by
        rw [criticalBeta_sq]
        ring
      rw [← Real.rpow_natCast (2 : ℝ) N, Real.rpow_def_of_pos two_pos, hlog2]
      ring_nf
    rw [h2N, ← Real.exp_add, hu2]
    congr 1
    ring
  calc (Real.sqrt (2 * Real.pi * (N : ℝ)) * criticalBeta * (1 - ε))⁻¹ *
          (1 - (criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ))⁻¹) *
          Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε)))
      = (2 : ℝ) ^ N * ((Real.sqrt (2 * Real.pi) * u)⁻¹ * (1 - (u ^ 2)⁻¹) *
          Real.exp (-u ^ 2 / 2)) := by
        rw [← hsqrt, ← hu2, ← hexp]
        ring
    _ ≤ (2 : ℝ) ^ N * ProbabilityTheory.gaussianQ u := hq

end LargeFluctuationExpectation

/-! ### 3. Analytic bounds for binary entropy -/

section BinaryEntropyBounds

/-- Subadditivity of binary entropy at $r \in [0, 1/2]$: $\gamma(2r) \le 2 \gamma(r)$. -/
theorem binEntropy_two_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    Real.binEntropy (2 * r) ≤ 2 * Real.binEntropy r := by
  have hconc := Real.strictConcave_binEntropy.concaveOn.2
    (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (⟨by linarith, by linarith⟩ : 2 * r ∈ Set.Icc (0 : ℝ) 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero] at hconc
  rw [show (1 / 2 : ℝ) * (2 * r) = r by ring] at hconc
  linarith

private lemma hasDerivAt_negMulLog_sub {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun t ↦ Real.negMulLog t - Real.negMulLog (1 - t))
      (-Real.log r - Real.log (1 - r) - 2) r := by
  have hr1 : r ≠ 0 := hr.1.ne'
  have hr2 : 1 - r ≠ 0 := by linarith [hr.2]
  have hd1 := Real.hasDerivAt_negMulLog hr1
  have hd2 := (Real.hasDerivAt_negMulLog hr2).comp r ((hasDerivAt_id' r).const_sub 1)
  refine (hd1.fun_sub hd2).congr_deriv ?_
  ring

private lemma hasDerivAt_negMulLog_sub_deriv {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun t ↦ -Real.log t - Real.log (1 - t) - 2) ((1 - r)⁻¹ - r⁻¹) r := by
  have hr1 : r ≠ 0 := hr.1.ne'
  have hr2 : 1 - r ≠ 0 := by linarith [hr.2]
  have hd1 := (Real.hasDerivAt_log hr1).neg
  have hd2 := (Real.hasDerivAt_log hr2).comp r ((hasDerivAt_id' r).const_sub 1)
  refine ((hd1.fun_sub hd2).sub_const 2).congr_deriv ?_
  ring

/-- Entropy linear-logarithmic upper bound: for $0 \le r \le 1/2$,
$\gamma(r) \le 2 r \log(r^{-1})$. -/
theorem binEntropy_le_two_mul_log_inv {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    Real.binEntropy r ≤ 2 * r * Real.log r⁻¹ := by
  let f : ℝ → ℝ := fun t ↦ Real.negMulLog t - Real.negMulLog (1 - t)
  let f' : ℝ → ℝ := fun t ↦ -Real.log t - Real.log (1 - t) - 2
  let f'' : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ - t⁻¹
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := by
    dsimp only [f]
    fun_prop
  have hf_conc : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'')
      (convex_Icc 0 (1 / 2)) hf_cont ?_ ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_negMulLog_sub hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_negMulLog_sub_deriv hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      dsimp only [f'']
      have hx1 : x < 1 - x := by linarith [hx.2]
      have hinv : (1 - x)⁻¹ < x⁻¹ := inv_strictAnti₀ hx.1 hx1
      linarith
  have hconc_pt := hf_conc.2
    (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2))
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2))
    (by linarith : 0 ≤ 1 - 2 * r)
    (by linarith : 0 ≤ 2 * r)
    (by ring : (1 - 2 * r) + 2 * r = 1)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_half : f (1 / 2) = 0 := by simp [f]; norm_num
  have hpt : (1 - 2 * r) • (0 : ℝ) + (2 * r) • (1 / 2 : ℝ) = r := by
    simp only [smul_eq_mul]
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul, hf0, hf_half, mul_zero, mul_zero, zero_add] at hconc_pt
  have hdiff : 2 * r * Real.log r⁻¹ - Real.binEntropy r = f r := by
    dsimp only [f]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv]
    ring
  linarith

private lemma binEntropy_one_sub_div_two_aux {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy ((1 - s) / 2) ≤ Real.log 2 - s ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.log 2 - t ^ 2 / 2 - Real.binEntropy ((1 - t) / 2)
  let h : ℝ → ℝ := fun t ↦ (Real.log (1 + t) - Real.log (1 - t)) / 2 - t
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (h t) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hp0 : (1 - t) / 2 ≠ 0 := by linarith [ht.2]
    have hp1 : (1 - t) / 2 ≠ 1 := by linarith [ht.1]
    have harg : HasDerivAt (fun u : ℝ ↦ (1 - u) / 2) (-1 / 2) t := by
      simpa using (((hasDerivAt_id' t).const_sub 1).div_const 2)
    have hbin : HasDerivAt (fun u ↦ Real.binEntropy ((1 - u) / 2))
        ((Real.log (1 - (1 - t) / 2) - Real.log ((1 - t) / 2)) * (-1 / 2)) t :=
      (Real.hasDerivAt_binEntropy hp0 hp1).comp t harg
    have hsq : HasDerivAt (fun u : ℝ ↦ Real.log 2 - u ^ 2 / 2) (-t) t := by
      have h2 := ((hasDerivAt_pow 2 t).div_const 2).const_sub (Real.log 2)
      refine h2.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    refine (hsq.fun_sub hbin).congr_deriv ?_
    rw [show 1 - (1 - t) / 2 = (1 + t) / 2 by ring,
      Real.log_div ht1.ne' two_ne_zero, Real.log_div ht2.ne' two_ne_zero]
    dsimp only [h]
    ring
  have hh_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ h t := by
    intro t ht
    have hh_cont : ContinuousOn h (Set.Icc 0 t) := by
      dsimp only [h]
      refine ContinuousOn.sub (ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2)
        continuousOn_id
      · exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
          fun u hu ↦ ne_of_gt (by linarith [hu.1])
      · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun u hu ↦ ne_of_gt (by linarith [hu.2, ht.2])
    have hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt h (u ^ 2 / (1 - u ^ 2)) u := by
      intro u hu
      have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
      have hu2 : 1 - u ≠ 0 := by linarith [hu.2, ht.2]
      have hu3 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, ht.2]
      have hd1 := (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id' u).const_add 1)
      have hd2 := (Real.hasDerivAt_log hu2).comp u ((hasDerivAt_id' u).const_sub 1)
      have hlin := ((hd1.fun_sub hd2).div_const 2).sub (hasDerivAt_id' u)
      refine hlin.congr_deriv ?_
      field_simp [hu1, hu2, hu3]
      ring
    have hh_mono : MonotoneOn h (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hh_cont ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hh_deriv u hu).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hh_deriv u hu).deriv]
        have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, ht.2]
        exact div_nonneg (sq_nonneg u) hu1.le
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hh_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    dsimp only [g]
    exact (continuousOn_const.sub ((continuousOn_pow 2).div_const 2)).sub
      (Real.binEntropy_continuous.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).div_const (2 : ℝ)))
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t ht).deriv]
      exact hh_nonneg t ht
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [sub_zero, zero_pow two_ne_zero, zero_div, sub_zero, one_div, Real.binEntropy_two_inv,
      sub_self]
  have hle := hg_mono ⟨le_rfl, zero_le_one⟩ hs hs.1
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- Quadratic upper bound on centered binary entropy: for $s \in [-1, 1]$,
$\gamma((1 - s) / 2) \le \log 2 - s^2 / 2$. -/
theorem binEntropy_one_sub_div_two_le {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    Real.binEntropy ((1 - s) / 2) ≤ Real.log 2 - s ^ 2 / 2 := by
  rcases le_or_gt 0 s with hs0 | hs0
  · exact binEntropy_one_sub_div_two_aux ⟨hs0, hs.2⟩
  · have hsym : Real.binEntropy ((1 - s) / 2) = Real.binEntropy ((1 - (-s)) / 2) := by
      rw [← Real.binEntropy_one_sub ((1 - s) / 2)]
      congr 1
      ring
    rw [hsym, ← neg_sq s]
    exact binEntropy_one_sub_div_two_aux ⟨by linarith, by linarith [hs.1]⟩

end BinaryEntropyBounds

/-! ### 4. Probabilistic upper bound over Hamming spheres -/

section LemmaP2

private lemma choose_le_exp_binEntropy_aux {N k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ N) :
    (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) := by
  have h := ProbabilityTheory.ConfigurationModel.choose_le_inv_binaryEntropyFactor_pow hk1 hkn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (k : ℝ) / (N : ℝ)
  have hx0 : 0 < x := div_pos hk_pos hN_pos
  have hx1 : x < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hkn)
  have hpos := ProbabilityTheory.ConfigurationModel.binaryEntropyFactor_pos hx0.le hx1
  have hlog : Real.log (ProbabilityTheory.ConfigurationModel.binaryEntropyFactor x) =
      -Real.binEntropy x := by
    rw [ProbabilityTheory.ConfigurationModel.binaryEntropyFactor_def,
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hx0, Real.log_rpow (sub_pos.mpr hx1),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    ring
  have hexp : ProbabilityTheory.ConfigurationModel.binaryEntropyFactor x =
      Real.exp (-Real.binEntropy x) := by
    rw [← Real.exp_log hpos, hlog]
  have hrhs : 1 / (ProbabilityTheory.ConfigurationModel.binaryEntropyFactor x) ^ N =
      Real.exp ((N : ℝ) * Real.binEntropy x) := by
    rw [hexp, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    ring
  exact h.trans_eq hrhs

private lemma card_hammingSphere_le_exp_binEntropy {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (1 / 2)) (σ₀ : Fin N → Bool) :
    ((hammingSphere r σ₀).card : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy r) := by
  by_cases hk : ∃ k : ℕ, (k : ℝ) = r * (N : ℝ)
  · obtain ⟨k, hkr⟩ := hk
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hk_pos : (0 : ℝ) < k := by
      rw [hkr]
      exact mul_pos hr.1 hN_pos
    have hk_lt : (k : ℝ) < (N : ℝ) := by
      rw [hkr]
      nlinarith [hr.2, hN_pos]
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos)
    have hkn : k + 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast hk_lt)
    have hxr : (k : ℝ) / (N : ℝ) = r := by
      rw [hkr, mul_div_cancel_right₀ _ hN_pos.ne']
    rw [card_hammingSphere_eq_choose hkr σ₀, ← hxr]
    exact choose_le_exp_binEntropy_aux hk1 hkn
  · have hempty : hammingSphere r σ₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      exact hk ⟨hammingDist τ σ₀, (mem_hammingSphere_iff.mp hτ)⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (F : ι → Set Ω) :
    μ.real (⋃ i ∈ s, F i) ≤ ∑ i ∈ s, μ.real (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma measureReal_iUnion_fintype_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (F : ι → Set Ω) :
    μ.real (⋃ i : ι, F i) ≤ ∑ i : ι, μ.real (F i) := by
  have h := measureReal_biUnion_finset_le (μ := μ) Finset.univ F
  simpa using h

/-- Upper bound on the probability that some $\sigma_0 \in \mathcal{L}_\varepsilon$ admits
$\tau \in S_r(\sigma_0)$ with $G_{\sigma_0}(\tau) < -N \beta_c (1 - \varepsilon) \delta
(1 - c_p(r))$. -/
theorem measureReal_exists_gaussianDecomp_lt_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ} (hN : 0 < N) (hp : 1 ≤ p)
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    {ε δ r : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 (1 / 2)) :
    μ.real {ω | ∃ σ₀ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)),
      ∃ τ ∈ hammingSphere r σ₀,
        gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ <
          -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p r))} ≤
      Real.sqrt (1 + covarianceProfile p r) /
        (2 * Real.pi * (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
          Real.sqrt (1 - covarianceProfile p r)) *
        Real.exp (-((N : ℝ) / 2) *
          (criticalBeta ^ 2 *
            ((1 - ε) ^ 2 * δ ^ 2 * ((1 - covarianceProfile p r) / (1 + covarianceProfile p r)) -
              2 * ε * (1 - ε / 2)) - 2 * Real.binEntropy r)) := by
  have := hg.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_pos : 0 < covarianceProfile p r := covarianceProfile_pos_of_mem_Ioo hr
  have hc_lt1 : covarianceProfile p r < 1 := covarianceProfile_lt_one_of_mem_Ioo hp hr
  have h1mc_pos : 0 < 1 - covarianceProfile p r := sub_pos.mpr hc_lt1
  have h1pc_pos : 0 < 1 + covarianceProfile p r := by linarith
  have h1mc2_pos : 0 < 1 - covarianceProfile p r ^ 2 := by nlinarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hβ_pos : 0 < criticalBeta := criticalBeta_pos
  have hδ_pos : 0 < δ := hδ.1
  let c : ℝ := covarianceProfile p r
  let t₁ : ℝ := criticalBeta * (1 - ε) * (N : ℝ)
  let t₂ : ℝ := (N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - c)
  let u₁ : ℝ := Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)
  let u₂ : ℝ :=
    Real.sqrt (N : ℝ) * criticalBeta * (1 - ε) * δ * Real.sqrt ((1 - c) / (1 + c))
  have hu₁ : 0 < u₁ := by positivity
  have hu₂ : 0 < u₂ := by positivity
  let A : (Fin N → Bool) → Set Ω :=
    fun σ₀ ↦ {ω | pSpinHamiltonian (g ω) σ₀ < -t₁}
  let B : (Fin N → Bool) → (Fin N → Bool) → Set Ω :=
    fun σ₀ τ ↦ {ω | gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ < -t₂}
  have hevent :
      {ω | ∃ σ₀ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω)),
        ∃ τ ∈ hammingSphere r σ₀,
          gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ < -t₂} =
        ⋃ σ₀ : Fin N → Bool, ⋃ τ ∈ hammingSphere r σ₀, A σ₀ ∩ B σ₀ τ := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_largeFluctuationSet_iff, Set.mem_iUnion,
      Set.mem_inter_iff, exists_prop, A, B, t₁]
    refine exists_congr fun σ₀ ↦ ⟨?_, ?_⟩
    · rintro ⟨hσ₀, τ, hτ, hB⟩
      exact ⟨τ, hτ, lt_neg.mpr hσ₀, hB⟩
    · rintro ⟨τ, hτ, hA, hB⟩
      exact ⟨lt_neg.mp hA, τ, hτ, hB⟩
  rw [hevent]
  have hA_bound : ∀ σ₀ : Fin N → Bool,
      μ.real (A σ₀) ≤ (Real.sqrt (2 * Real.pi) * u₁)⁻¹ * Real.exp (-u₁ ^ 2 / 2) := by
    intro σ₀
    have ht₁_eq : t₁ = u₁ * Real.sqrt (N : ℝ) := by
      dsimp only [t₁, u₁]
      rw [mul_assoc (Real.sqrt (N : ℝ)), mul_assoc (Real.sqrt (N : ℝ)),
        mul_left_comm (Real.sqrt (N : ℝ)), Real.mul_self_sqrt hN_pos.le]
    have hlaw_eq : μ.real (A σ₀) = ProbabilityTheory.gaussianQ u₁ := by
      dsimp only [A]
      rw [ht₁_eq]
      exact gaussianQ_eq_measureReal_lt_neg_of_hasLaw (v := (N : ℝ≥0)) hN_pos
        (hasLaw_pSpinHamiltonian hN hg σ₀) u₁
    rw [hlaw_eq]
    exact gaussianQ_le_inv_sqrt_two_pi_mul_exp hu₁
  have hB_bound : ∀ (σ₀ : Fin N → Bool) (τ : Fin N → Bool), τ ∈ hammingSphere r σ₀ →
      μ.real (B σ₀ τ) ≤ (Real.sqrt (2 * Real.pi) * u₂)⁻¹ * Real.exp (-u₂ ^ 2 / 2) := by
    intro σ₀ τ hτ
    have hdist : (hammingDist σ₀ τ : ℝ) / (N : ℝ) = r := by
      rw [hammingDist_comm, mem_hammingSphere_iff.mp hτ, mul_div_cancel_right₀ _ hN_pos.ne']
    let v : ℝ≥0 := ((N : ℝ) * (1 - c ^ 2)).toNNReal
    have hv_coe : (v : ℝ) = (N : ℝ) * (1 - c ^ 2) :=
      Real.coe_toNNReal _ (mul_nonneg hN_pos.le h1mc2_pos.le)
    have hv_pos : 0 < (v : ℝ) := by rw [hv_coe]; positivity
    have hlaw : HasLaw (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ)
        (gaussianReal 0 v) μ := by
      simpa [hdist, c, v] using hasLaw_gaussianDecomp hN hg σ₀ τ
    have ht₂_eq : t₂ = u₂ * Real.sqrt (v : ℝ) := by
      dsimp only [t₂, u₂]
      rw [hv_coe, Real.sqrt_mul hN_pos.le,
        show 1 - c ^ 2 = (1 - c) * (1 + c) by ring,
        Real.sqrt_mul h1mc_pos.le, Real.sqrt_div h1mc_pos.le]
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hN_pos.le
      have hsq1mc : Real.sqrt (1 - c) * Real.sqrt (1 - c) = 1 - c :=
        Real.mul_self_sqrt h1mc_pos.le
      have hsq1pc_ne : Real.sqrt (1 + c) ≠ 0 := (Real.sqrt_pos.mpr h1pc_pos).ne'
      calc (N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - c)
          = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * criticalBeta * (1 - ε) * δ *
              (Real.sqrt (1 - c) * Real.sqrt (1 - c)) *
              (Real.sqrt (1 + c) / Real.sqrt (1 + c)) := by
            rw [hsqN, hsq1mc, div_self hsq1pc_ne, mul_one]
        _ = Real.sqrt (N : ℝ) * criticalBeta * (1 - ε) * δ *
              (Real.sqrt (1 - c) / Real.sqrt (1 + c)) *
              (Real.sqrt (N : ℝ) * (Real.sqrt (1 - c) * Real.sqrt (1 + c))) := by
            ring
    have hlaw_eq : μ.real (B σ₀ τ) = ProbabilityTheory.gaussianQ u₂ := by
      dsimp only [B]
      rw [ht₂_eq]
      exact gaussianQ_eq_measureReal_lt_neg_of_hasLaw hv_pos hlaw u₂
    rw [hlaw_eq]
    exact gaussianQ_le_inv_sqrt_two_pi_mul_exp hu₂
  have hAB_indep : ∀ σ₀ τ : Fin N → Bool,
      μ.real (A σ₀ ∩ B σ₀ τ) = μ.real (A σ₀) * μ.real (B σ₀ τ) := by
    intro σ₀ τ
    have hind := indepFun_pSpinHamiltonian_gaussianDecomp hN hg σ₀ τ
    have hmeas : μ (A σ₀ ∩ B σ₀ τ) = μ (A σ₀) * μ (B σ₀ τ) :=
      hind.meas_inter ⟨Set.Iio (-t₁), measurableSet_Iio, rfl⟩
        ⟨Set.Iio (-t₂), measurableSet_Iio, rfl⟩
    simp only [measureReal_def, hmeas, ENNReal.toReal_mul]
  have hunion :
      μ.real (⋃ σ₀ : Fin N → Bool, ⋃ τ ∈ hammingSphere r σ₀, A σ₀ ∩ B σ₀ τ) ≤
        ∑ σ₀ : Fin N → Bool, ∑ τ ∈ hammingSphere r σ₀, μ.real (A σ₀) * μ.real (B σ₀ τ) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine Finset.sum_le_sum fun σ₀ _ ↦ ?_
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine Finset.sum_le_sum fun τ _ ↦ (hAB_indep σ₀ τ).le
  have hsum_le :
      (∑ σ₀ : Fin N → Bool, ∑ τ ∈ hammingSphere r σ₀, μ.real (A σ₀) * μ.real (B σ₀ τ)) ≤
        (2 : ℝ) ^ N *
          ((Real.sqrt (2 * Real.pi) * u₁)⁻¹ * Real.exp (-u₁ ^ 2 / 2)) *
          Real.exp ((N : ℝ) * Real.binEntropy r) *
          ((Real.sqrt (2 * Real.pi) * u₂)⁻¹ * Real.exp (-u₂ ^ 2 / 2)) := by
    let M₁ : ℝ := (Real.sqrt (2 * Real.pi) * u₁)⁻¹ * Real.exp (-u₁ ^ 2 / 2)
    let M₂ : ℝ := (Real.sqrt (2 * Real.pi) * u₂)⁻¹ * Real.exp (-u₂ ^ 2 / 2)
    have hM₁_nn : 0 ≤ M₁ := by positivity
    have hM₂_nn : 0 ≤ M₂ := by positivity
    have hinner : ∀ σ₀ : Fin N → Bool,
        (∑ τ ∈ hammingSphere r σ₀, μ.real (A σ₀) * μ.real (B σ₀ τ)) ≤
          M₁ * Real.exp ((N : ℝ) * Real.binEntropy r) * M₂ := by
      intro σ₀
      calc (∑ τ ∈ hammingSphere r σ₀, μ.real (A σ₀) * μ.real (B σ₀ τ))
          ≤ ∑ _τ ∈ hammingSphere r σ₀, M₁ * M₂ := by
            refine Finset.sum_le_sum fun τ hτ ↦
              mul_le_mul (hA_bound σ₀) (hB_bound σ₀ τ hτ) measureReal_nonneg hM₁_nn
        _ = ((hammingSphere r σ₀).card : ℝ) * (M₁ * M₂) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp ((N : ℝ) * Real.binEntropy r) * (M₁ * M₂) :=
            mul_le_mul_of_nonneg_right (card_hammingSphere_le_exp_binEntropy hN hr σ₀)
              (mul_nonneg hM₁_nn hM₂_nn)
        _ = M₁ * Real.exp ((N : ℝ) * Real.binEntropy r) * M₂ := by ring
    calc (∑ σ₀ : Fin N → Bool, ∑ τ ∈ hammingSphere r σ₀, μ.real (A σ₀) * μ.real (B σ₀ τ))
        ≤ ∑ _σ₀ : Fin N → Bool, M₁ * Real.exp ((N : ℝ) * Real.binEntropy r) * M₂ :=
          Finset.sum_le_sum fun σ₀ _ ↦ hinner σ₀
      _ = (2 : ℝ) ^ N * M₁ * Real.exp ((N : ℝ) * Real.binEntropy r) * M₂ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul, mul_assoc]
  have hpref :
      (Real.sqrt (2 * Real.pi) * u₁)⁻¹ * (Real.sqrt (2 * Real.pi) * u₂)⁻¹ =
        Real.sqrt (1 + c) /
          (2 * Real.pi * (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
            Real.sqrt (1 - c)) := by
    dsimp only [u₁, u₂]
    rw [← mul_inv, Real.sqrt_div h1mc_pos.le]
    have hsq2p : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt hN_pos.le
    have hprod :
        Real.sqrt (2 * Real.pi) * (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) *
          (Real.sqrt (2 * Real.pi) *
            (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε) * δ *
              (Real.sqrt (1 - c) / Real.sqrt (1 + c)))) =
          2 * Real.pi * (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
            Real.sqrt (1 - c) / Real.sqrt (1 + c) := by
      calc Real.sqrt (2 * Real.pi) * (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) *
              (Real.sqrt (2 * Real.pi) *
                (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε) * δ *
                  (Real.sqrt (1 - c) / Real.sqrt (1 + c))))
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
              criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
              (Real.sqrt (1 - c) / Real.sqrt (1 + c)) := by ring
        _ = 2 * Real.pi * (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
              (Real.sqrt (1 - c) / Real.sqrt (1 + c)) := by rw [hsq2p, hsqN]
        _ = 2 * Real.pi * (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
              Real.sqrt (1 - c) / Real.sqrt (1 + c) := by ring
    rw [hprod, inv_div]
  have hexp_eq :
      (2 : ℝ) ^ N * Real.exp (-u₁ ^ 2 / 2) * Real.exp ((N : ℝ) * Real.binEntropy r) *
          Real.exp (-u₂ ^ 2 / 2) =
        Real.exp (-((N : ℝ) / 2) *
          (criticalBeta ^ 2 *
            ((1 - ε) ^ 2 * δ ^ 2 * ((1 - c) / (1 + c)) - 2 * ε * (1 - ε / 2)) -
            2 * Real.binEntropy r)) := by
    have h2N : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2)) := by
      have hlog2 : Real.log 2 = criticalBeta ^ 2 / 2 := by
        rw [criticalBeta_sq]
        ring
      rw [← Real.rpow_natCast (2 : ℝ) N, Real.rpow_def_of_pos two_pos, hlog2]
      ring_nf
    have hu₁_sq : u₁ ^ 2 = (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 := by
      dsimp only [u₁]
      rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    have hu₂_sq : u₂ ^ 2 =
        (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ ^ 2 * ((1 - c) / (1 + c)) := by
      dsimp only [u₂]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le,
        Real.sq_sqrt (div_nonneg h1mc_pos.le h1pc_pos.le)]
    rw [h2N, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hu₁_sq, hu₂_sq]
    congr 1
    ring
  refine hunion.trans (hsum_le.trans_eq ?_)
  calc (2 : ℝ) ^ N * ((Real.sqrt (2 * Real.pi) * u₁)⁻¹ * Real.exp (-u₁ ^ 2 / 2)) *
          Real.exp ((N : ℝ) * Real.binEntropy r) *
          ((Real.sqrt (2 * Real.pi) * u₂)⁻¹ * Real.exp (-u₂ ^ 2 / 2))
      = ((Real.sqrt (2 * Real.pi) * u₁)⁻¹ * (Real.sqrt (2 * Real.pi) * u₂)⁻¹) *
          ((2 : ℝ) ^ N * Real.exp (-u₁ ^ 2 / 2) * Real.exp ((N : ℝ) * Real.binEntropy r) *
            Real.exp (-u₂ ^ 2 / 2)) := by ring
    _ = Real.sqrt (1 + c) /
          (2 * Real.pi * (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
            Real.sqrt (1 - c)) *
          Real.exp (-((N : ℝ) / 2) *
            (criticalBeta ^ 2 *
              ((1 - ε) ^ 2 * δ ^ 2 * ((1 - c) / (1 + c)) - 2 * ε * (1 - ε / 2)) -
              2 * Real.binEntropy r)) := by rw [hpref, hexp_eq]

end LemmaP2

end Papers.arxiv_2605_14681
