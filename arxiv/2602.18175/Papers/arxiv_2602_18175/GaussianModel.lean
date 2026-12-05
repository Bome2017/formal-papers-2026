module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nyanga Honda Masasila and István Fazekas,
"Strong law of large numbers for φ-sub-Gaussian random variables under sub-linear expectation
spaces", arXiv:2602.18175 (v1), https://arxiv.org/abs/2602.18175v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2602_18175/README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Extended
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Credal Sublinear Expectation Models and Counterexamples

This module constructs the single-variable and infinite-product Gaussian credal sublinear
expectation models on `ℝ` and `ℕ → ℝ` from `arXiv:2602.18175v1`, establishes their supermean,
submean, exponential moment-generating, and Huber negative-dependence product properties, and
records concrete Gaussian credal counterexamples for minor statement discrepancies in the preprint.

Specifically, we establish:
1. **Gaussian probability measures and extended moment-generating integrals**: for mean `m : ℝ` and
   scale `σ : ℝ`, `gaussianMeasure m σ` wraps `gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩` with Bochner
   and `EReal`-valued `extendedIntegral` formulas for linear and shifted exponential observables.
2. **Single-variable Gaussian credal space on `ℝ`**: for a nonempty bounded mean set `M : Set ℝ`,
   `gaussianUpperExp M σ` and `gaussianUpperProb M σ` form an axiomatic extended sublinear
   expectation and subadditive probability with supermean `sSup M`, submean `sInf M`, exact
   one-sided sub-Gaussian exponential moments at `sSup M` (`0 < lam`) and `sInf M` (`lam < 0`),
   and strict optimality of `sSup M` and `sInf M`.
3. **Infinite-product Gaussian credal space on `ℕ → ℝ`**: `gaussianProductMeasure m σ` realizes
   independent and identically distributed Gaussian coordinate projections `gaussianCoord i` under
   each `m ∈ M`, inducing `gaussianProductUpperExp M σ` and `gaussianProductUpperProb M σ` and
   satisfying Huber's negative-dependence product inequality across coordinate observables.
4. **Gaussian credal counterexamples**: concrete witnesses on bounded intervals `Set.Icc a b`
   documenting parenthesization of shifted exponential moments, symmetric mean ambiguity where
   submean equals negated supermean despite strict gap, and the lower-tail center in the one-sided
   exponential tail bound.

## Main declarations

* `Papers.arxiv_2602_18175.gaussianMeasure`,
  `Papers.arxiv_2602_18175.integral_id_gaussianMeasure`,
  `Papers.arxiv_2602_18175.integral_exp_mul_gaussianMeasure`,
  `Papers.arxiv_2602_18175.extendedIntegral_exp_mul_gaussianMeasure`,
  `Papers.arxiv_2602_18175.extendedIntegral_exp_mul_sub_gaussianMeasure`: Gaussian law on `ℝ`
  with mean `m` and variance `σ ^ 2` and its Bochner and extended exponential integrals.
* `Papers.arxiv_2602_18175.gaussianCredalSet`, `Papers.arxiv_2602_18175.gaussianUpperExp`,
  `Papers.arxiv_2602_18175.gaussianUpperProb`,
  `Papers.arxiv_2602_18175.isExtendedSublinearExpectation_gaussianUpperExp`,
  `Papers.arxiv_2602_18175.isSubadditiveProb_gaussianUpperProb`,
  `Papers.arxiv_2602_18175.gaussianUpperExp_id`,
  `Papers.arxiv_2602_18175.extendedLowerExpectation_gaussianUpperExp_id`,
  `Papers.arxiv_2602_18175.gaussianUpperExp_exp_mul_sub_sSup`,
  `Papers.arxiv_2602_18175.gt_exp_of_lt_sSup_gaussianUpperExp`,
  `Papers.arxiv_2602_18175.gaussianUpperExp_exp_mul_sub_sInf`,
  `Papers.arxiv_2602_18175.gt_exp_of_sInf_lt_gaussianUpperExp`: single-variable Gaussian credal
  space on `ℝ`, supermean/submean identities, and optimal one-sided sub-Gaussian bounds.
* `Papers.arxiv_2602_18175.gaussianProductMeasure`, `Papers.arxiv_2602_18175.gaussianCoord`,
  `Papers.arxiv_2602_18175.gaussianProductCredalSet`,
  `Papers.arxiv_2602_18175.gaussianProductUpperExp`,
  `Papers.arxiv_2602_18175.gaussianProductUpperProb`,
  `Papers.arxiv_2602_18175.iIndepFun_gaussianCoord`,
  `Papers.arxiv_2602_18175.map_gaussianCoord_gaussianProductMeasure`,
  `Papers.arxiv_2602_18175.gaussianProductUpperExp_comp_nonneg`,
  `Papers.arxiv_2602_18175.gaussianProductUpperExp_prod_nonneg_le`,
  `Papers.arxiv_2602_18175.gaussianProductUpperExp_prod_exp_sub_le`,
  `Papers.arxiv_2602_18175.gaussianProductUpperExp_coord`,
  `Papers.arxiv_2602_18175.extendedLowerExpectation_gaussianProductUpperExp_coord`,
  `Papers.arxiv_2602_18175.gaussianProductUpperExp_exp_mul_sub_sSup`,
  `Papers.arxiv_2602_18175.gaussianProductUpperExp_exp_mul_sub_sInf`: infinite-product Gaussian
  credal model on `ℕ → ℝ` and Huber negative-dependence product inequalities.
* `Papers.arxiv_2602_18175.gaussianMeasure_unparenthesized_mgf_ne`,
  `Papers.arxiv_2602_18175.gaussianUpperExp_unparenthesized_mgf_ne`,
  `Papers.arxiv_2602_18175.gaussianUpperExp_unparenthesized_mgf_neg_ne`,
  `Papers.arxiv_2602_18175.gaussianUpperExp_id_strict_gap_and_eq_neg`,
  `Papers.arxiv_2602_18175.gaussianUpperProb_sub_sSup_lt_gt_exp`: concrete Gaussian credal
  witnesses for formalization notes on parenthesization, symmetric mean uncertainty, and
  lower-tail centering.

## Source correspondence

Reference: Nyanga Honda Masasila and István Fazekas, `arXiv:2602.18175v1` (`openwork.tex`).

* Section 5, Gaussian MGF display and Example 5.2 (`\label{SLLNex}`,
  single-variable part):
  `gaussianMeasure`, `gaussianMeasure_def`, `gaussianMeasure_eq`,
  `instIsProbabilityMeasureGaussianMeasure`, `integrable_id_gaussianMeasure`,
  `integral_id_gaussianMeasure`, `integrable_exp_mul_gaussianMeasure`,
  `integral_exp_mul_gaussianMeasure`, `extendedIntegral_exp_mul_gaussianMeasure`,
  `extendedIntegral_exp_mul_sub_gaussianMeasure`, `gaussianCredalSet`, `gaussianCredalSet_def`,
  `mem_gaussianCredalSet_iff`, `gaussianUpperExp`, `gaussianUpperExp_def`,
  `gaussianUpperExp_apply`, `gaussianUpperProb`, `gaussianUpperProb_def`,
  `gaussianUpperProb_apply`, `isExtendedSublinearExpectation_gaussianUpperExp`,
  `isSubadditiveProb_gaussianUpperProb`, `gaussianUpperExp_indicator_one`,
  `id_mem_credalExtendedDom_gaussianCredalSet`, `neg_id_mem_credalExtendedDom_gaussianCredalSet`,
  `gaussianUpperExp_id`, `extendedLowerExpectation_gaussianUpperExp_id`,
  `gaussianUpperExp_exp_mul_sub_sSup`, `gt_exp_of_lt_sSup_gaussianUpperExp`,
  `gaussianUpperExp_exp_mul_sub_sInf`, `gt_exp_of_sInf_lt_gaussianUpperExp`.
* Section 5, Example 5.2 (`\label{SLLNex}`, infinite-product construction and
  `\label{subIndep}` verification):
  `gaussianProductMeasure`, `gaussianProductMeasure_def`, `gaussianProductMeasure_eq`,
  `instIsProbabilityMeasureGaussianProductMeasure`, `gaussianCoord`, `gaussianCoord_def`,
  `gaussianCoord_apply`, `measurable_gaussianCoord`, `gaussianProductCredalSet`,
  `gaussianProductCredalSet_def`, `mem_gaussianProductCredalSet_iff`, `gaussianProductUpperExp`,
  `gaussianProductUpperExp_def`, `gaussianProductUpperExp_apply`, `gaussianProductUpperProb`,
  `gaussianProductUpperProb_def`, `gaussianProductUpperProb_apply`, `iIndepFun_gaussianCoord`,
  `map_gaussianCoord_gaussianProductMeasure`,
  `isExtendedSublinearExpectation_gaussianProductUpperExp`,
  `isSubadditiveProb_gaussianProductUpperProb`, `gaussianProductUpperExp_indicator_one`,
  `gaussianProductUpperExp_comp_nonneg`, `gaussianCoord_mem_credalExtendedDom`,
  `neg_gaussianCoord_mem_credalExtendedDom`, `gaussianProductUpperExp_prod_nonneg_le`,
  `gaussianProductUpperExp_prod_exp_sub_le`, `gaussianProductUpperExp_coord`,
  `extendedLowerExpectation_gaussianProductUpperExp_coord`,
  `gaussianProductUpperExp_exp_mul_sub_sSup`, `gaussianProductUpperExp_exp_mul_sub_sInf`.
* Statement discrepancy witnesses (Section 2 `\label{sublinear}`, Section 3 `\label{mainLemma}`,
  and Section 5 `\label{SLLNex}`):
  `gaussianMeasure_unparenthesized_mgf_ne`, `gaussianUpperExp_unparenthesized_mgf_ne`,
  `gaussianUpperExp_unparenthesized_mgf_neg_ne`, `gaussianUpperExp_id_strict_gap_and_eq_neg`,
  `gaussianUpperProb_sub_sSup_lt_gt_exp`.

## Formalization Notes

1. **Parenthesization in Example 5.2 exponential moments**: In `openwork.tex` lines 576, 578, and
   583, the exponents are typeset as `e^{\lambda \xi - \overline{m}}` and
   `e^{\lambda X - \underline{m}}` rather than `e^{\lambda (\xi - \overline{m})}` and
   `e^{\lambda (\xi - \underline{m})}` matching `\eqref{upGa}`. The theorems
   `gaussianUpperExp_exp_mul_sub_sSup` and `gaussianUpperExp_exp_mul_sub_sInf` formalize the
   intended parenthesized identities, while `gaussianMeasure_unparenthesized_mgf_ne`,
   `gaussianUpperExp_unparenthesized_mgf_ne`, and `gaussianUpperExp_unparenthesized_mgf_neg_ne`
   record that the unparenthesized expressions differ on `Set.Icc 1 2` with `σ = 1`.
2. **Mean-uncertainty prose remark in Section 2**: Line 230 writes `\mathcal{E}(X) \ne -\hat{E}(X)`
   for mean uncertainty instead of `\mathcal{E}(X) \ne \hat{E}(X)` (i.e., `-\hat{E}(-X) \ne
   \hat{E}(X)`). On `Set.Icc (-1) 1` with `σ = 1`, `gaussianUpperExp_id_strict_gap_and_eq_neg`
   shows that the identity observable has a strict gap `-1 < 1` between submean and supermean while
   satisfying `\mathcal{E}(\xi) = -\hat{E}(\xi)`.
3. **Lower-tail center in Lemma 3.3 equation (3.8)**: Line 363 prints `\hat{V}(\xi - \overline{m}
   < \varepsilon) \le e^{-\varphi^*(\varepsilon / a)}` for `\varepsilon < 0` in place of
   `\hat{V}(\xi - \underline{m} < \varepsilon)` from the preceding display. On `Set.Icc 0 10` with
   `σ = 1` and `\varepsilon = -5`, `gaussianUpperProb_sub_sSup_lt_gt_exp` shows that the upper
   probability centered at `\overline{m} = 10` exceeds `1 / 2 > e^{-25 / 2}`.
-/

public section

namespace Papers.arxiv_2602_18175

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Gaussian probability measure on `ℝ` and exponential moments -/

section GaussianMeasure

/-- **Real Gaussian probability measure** `N(m, σ ^ 2)` on `ℝ` with mean `m` and scale `σ`,
defined as `gaussianReal m (.mk (σ ^ 2) (sq_nonneg σ))`. -/
noncomputable def gaussianMeasure (m σ : ℝ) : Measure ℝ :=
  gaussianReal m (.mk (σ ^ 2) (sq_nonneg σ))
/-- Definitional unfolding of `gaussianMeasure m σ`. -/
theorem gaussianMeasure_def (m σ : ℝ) :
    gaussianMeasure m σ = gaussianReal m (.mk (σ ^ 2) (sq_nonneg σ)) := by rfl
/-- Evaluation of `gaussianMeasure m σ` as `gaussianReal m (.mk (σ ^ 2) (sq_nonneg σ))`. -/
@[simp, grind =] theorem gaussianMeasure_eq (m σ : ℝ) :
    gaussianMeasure m σ = gaussianReal m (.mk (σ ^ 2) (sq_nonneg σ)) := by rfl
/-- `gaussianMeasure m σ` is a countably additive probability measure on `ℝ` for all `m σ : ℝ`. -/
scoped instance instIsProbabilityMeasureGaussianMeasure (m σ : ℝ) :
    IsProbabilityMeasure (gaussianMeasure m σ) := by
  rw [gaussianMeasure_def]; infer_instance

/-- The identity map `fun x : ℝ ↦ x` is Bochner integrable under `gaussianMeasure m σ`. -/
theorem integrable_id_gaussianMeasure (m σ : ℝ) :
    Integrable (fun x : ℝ ↦ x) (gaussianMeasure m σ) := by
  rw [gaussianMeasure_def]; exact (memLp_id_gaussianReal 1).integrable le_rfl

/-- The Bochner expectation of the identity map under `gaussianMeasure m σ` equals `m`. -/
theorem integral_id_gaussianMeasure (m σ : ℝ) :
    ∫ x, x ∂gaussianMeasure m σ = m := by
  rw [gaussianMeasure_def, integral_id_gaussianReal]

/-- Every exponential function `fun x : ℝ ↦ Real.exp (lam * x)` is Bochner integrable under
`gaussianMeasure m σ`. -/
theorem integrable_exp_mul_gaussianMeasure (m σ lam : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (lam * x)) (gaussianMeasure m σ) := by
  rw [gaussianMeasure_def]; exact integrable_exp_mul_gaussianReal lam

/-- **Gaussian moment-generating function**: under `gaussianMeasure m σ`, the Bochner integral of
`Real.exp (lam * x)` equals `Real.exp (lam ^ 2 * σ ^ 2 / 2 + lam * m)`. -/
theorem integral_exp_mul_gaussianMeasure (m σ lam : ℝ) :
    ∫ x, Real.exp (lam * x) ∂gaussianMeasure m σ =
      Real.exp (lam ^ 2 * σ ^ 2 / 2 + lam * m) := by
  have hmgf :=
    congrFun (mgf_fun_id_gaussianReal (μ := m) (v := .mk (σ ^ 2) (sq_nonneg σ))) lam
  rw [gaussianMeasure_def]
  change mgf (fun x ↦ x) (gaussianReal m (.mk (σ ^ 2) (sq_nonneg σ))) lam = _
  rw [hmgf]
  simp only [NNReal.coe_mk]
  congr 1
  ring

/-- **Extended Gaussian moment-generating integral**: `extendedIntegral (gaussianMeasure m σ)` on
`fun x : ℝ ↦ (Real.exp (lam * x) : EReal)` equals
`(Real.exp (lam ^ 2 * σ ^ 2 / 2 + lam * m) : EReal)`. -/
theorem extendedIntegral_exp_mul_gaussianMeasure (m σ lam : ℝ) :
    extendedIntegral (gaussianMeasure m σ) (fun x : ℝ ↦ (Real.exp (lam * x) : EReal)) =
      (Real.exp (lam ^ 2 * σ ^ 2 / 2 + lam * m) : EReal) := by
  rw [extendedIntegral_coe_of_integrable (integrable_exp_mul_gaussianMeasure m σ lam),
    integral_exp_mul_gaussianMeasure]

/-- **Shifted extended Gaussian moment-generating integral**: under `gaussianMeasure m σ`,
`extendedIntegral` of `fun x : ℝ ↦ (Real.exp (lam * (x - c)) : EReal)` equals
`(Real.exp (lam ^ 2 * σ ^ 2 / 2 + lam * (m - c)) : EReal)`. -/
theorem extendedIntegral_exp_mul_sub_gaussianMeasure (m σ lam c : ℝ) :
    extendedIntegral (gaussianMeasure m σ) (fun x : ℝ ↦ (Real.exp (lam * (x - c)) : EReal)) =
      (Real.exp (lam ^ 2 * σ ^ 2 / 2 + lam * (m - c)) : EReal) := by
  have hfun : (fun x : ℝ ↦ Real.exp (lam * (x - c))) =
      fun x : ℝ ↦ Real.exp (-lam * c) * Real.exp (lam * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (lam * (x - c))) (gaussianMeasure m σ) := by
    rw [hfun]
    exact (integrable_exp_mul_gaussianMeasure m σ lam).const_mul (Real.exp (-lam * c))
  rw [extendedIntegral_coe_of_integrable hint, hfun, integral_const_mul,
    integral_exp_mul_gaussianMeasure, ← Real.exp_add]
  congr 2
  ring

end GaussianMeasure

/-! ### 2. Single-variable Gaussian credal space on `ℝ` -/

section SingleVariableCredal

/-- Helper placing any measurable real observable integrable across `𝓟` into
`credalExtendedDom 𝓟`. -/
private lemma coe_mem_credalExtendedDom_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (Measure Ω)} {f : Ω → ℝ} (hf : Measurable f) (hint : ∀ Q ∈ 𝓟, Integrable f Q) :
    (fun ω ↦ (f ω : EReal)) ∈ credalExtendedDom 𝓟 := by
  refine mem_credalExtendedDom_iff.mpr ⟨hf.coe_real_ereal, fun ω ↦ EReal.coe_ne_bot (f ω), ?_⟩
  intro Q hQ
  have hle : ∀ ω, (-(f ω : EReal)).toENNReal ≤ ‖-f ω‖ₑ := fun ω ↦ by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    exact Real.ofReal_le_eNorm (-f ω)
  exact (lintegral_mono hle).trans_lt (hint Q hQ).neg.hasFiniteIntegral

private lemma biSup_coe_eq_coe_sSup {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    (⨆ x ∈ S, (x : EReal)) = ((sSup S : ℝ) : EReal) := by
  have hle : (⨆ x ∈ S, (x : EReal)) ≤ ((sSup S : ℝ) : EReal) :=
    iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd hx)
  apply le_antisymm hle
  obtain ⟨x₀, hx₀⟩ := hne
  set u : EReal := ⨆ x ∈ S, (x : EReal)
  have hx₀_le : (x₀ : EReal) ≤ u :=
    le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ S) ↦ (x : EReal)) x₀ hx₀
  have hbot : u ≠ ⊥ := ((EReal.bot_lt_coe x₀).trans_le hx₀_le).ne'
  have htop : u ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top (sSup S))).ne
  have hucoe : (u.toReal : EReal) = u := EReal.coe_toReal htop hbot
  rw [← hucoe, EReal.coe_le_coe_iff]
  refine csSup_le ⟨x₀, hx₀⟩ fun x hx ↦ ?_
  rw [← EReal.coe_le_coe_iff, hucoe]
  exact le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ S) ↦ (y : EReal)) x hx

private lemma biSup_exp_add_mul_sub_sSup {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (⨆ m ∈ S, (Real.exp (a + lam * (m - sSup S)) : EReal)) = (Real.exp a : EReal) := by
  have hle : (⨆ m ∈ S, (Real.exp (a + lam * (m - sSup S)) : EReal)) ≤ (Real.exp a : EReal) := by
    refine iSup₂_le fun m hm ↦ EReal.coe_le_coe_iff.mpr (Real.exp_le_exp.mpr ?_)
    have hm_le : m - sSup S ≤ 0 := sub_nonpos.mpr (le_csSup hbdd hm)
    linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le hm_le]
  apply le_antisymm hle
  obtain ⟨m₀, hm₀⟩ := hne
  set u : EReal := ⨆ m ∈ S, (Real.exp (a + lam * (m - sSup S)) : EReal)
  have hm₀_le : (Real.exp (a + lam * (m₀ - sSup S)) : EReal) ≤ u :=
    le_iSup₂
      (f := fun (m : ℝ) (_ : m ∈ S) ↦ (Real.exp (a + lam * (m - sSup S)) : EReal)) m₀ hm₀
  have hbot : u ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le hm₀_le).ne'
  have htop : u ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top _)).ne
  have hucoe : (u.toReal : EReal) = u := EReal.coe_toReal htop hbot
  have hupos : 0 < u.toReal :=
    (Real.exp_pos (a + lam * (m₀ - sSup S))).trans_le
      (EReal.coe_le_coe_iff.mp (hm₀_le.trans_eq hucoe.symm))
  have hsup_le : sSup S ≤ sSup S + (Real.log u.toReal - a) / lam := by
    refine csSup_le ⟨m₀, hm₀⟩ fun m hm ↦ ?_
    have hexp_le : Real.exp (a + lam * (m - sSup S)) ≤ u.toReal := by
      rw [← EReal.coe_le_coe_iff, hucoe]
      exact le_iSup₂
        (f := fun (x : ℝ) (_ : x ∈ S) ↦ (Real.exp (a + lam * (x - sSup S)) : EReal)) m hm
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    have hmul : lam * (m - sSup S) ≤ Real.log u.toReal - a := by linarith
    have hdiv : m - sSup S ≤ (Real.log u.toReal - a) / lam := (le_div_iff₀' hlam).mpr hmul
    linarith
  have hdiv_nonneg : 0 ≤ (Real.log u.toReal - a) / lam := by linarith
  have ha_le : a ≤ Real.log u.toReal := by
    have hsub_nonneg : 0 ≤ Real.log u.toReal - a := by
      have h := mul_nonneg hlam.le hdiv_nonneg
      rwa [mul_div_cancel₀ _ hlam.ne'] at h
    linarith
  rw [← hucoe, EReal.coe_le_coe_iff, ← Real.exp_log hupos]
  exact Real.exp_le_exp.mpr ha_le

/-- **Single-variable Gaussian credal set** `{gaussianMeasure m σ | m ∈ M}` on `ℝ` with uncertain
mean `m ∈ M` and fixed scale `σ`. -/
noncomputable def gaussianCredalSet (M : Set ℝ) (σ : ℝ) : Set (Measure ℝ) :=
  (fun m : ℝ ↦ gaussianMeasure m σ) '' M
/-- Definitional unfolding of `gaussianCredalSet M σ`. -/
theorem gaussianCredalSet_def (M : Set ℝ) (σ : ℝ) :
    gaussianCredalSet M σ = (fun m : ℝ ↦ gaussianMeasure m σ) '' M := by rfl
/-- Membership characterization for `gaussianCredalSet M σ`. -/
@[simp, grind =] theorem mem_gaussianCredalSet_iff {M : Set ℝ} {σ : ℝ} {Q : Measure ℝ} :
    Q ∈ gaussianCredalSet M σ ↔ ∃ m ∈ M, gaussianMeasure m σ = Q := by
  simp [gaussianCredalSet_def]

private lemma isProbabilityMeasure_of_mem_gaussianCredalSet {M : Set ℝ} {σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ gaussianCredalSet M σ) : IsProbabilityMeasure Q := by
  obtain ⟨m, _, rfl⟩ := mem_gaussianCredalSet_iff.mp hQ; infer_instance

/-- **Single-variable Gaussian upper expectation** `credalExtendedUpperExpectation` over
`gaussianCredalSet M σ` on `ℝ → EReal`. -/
noncomputable def gaussianUpperExp (M : Set ℝ) (σ : ℝ) : (ℝ → EReal) → EReal :=
  credalExtendedUpperExpectation (gaussianCredalSet M σ)
/-- Function-level unfolding of `gaussianUpperExp M σ`. -/
theorem gaussianUpperExp_def (M : Set ℝ) (σ : ℝ) :
    gaussianUpperExp M σ = credalExtendedUpperExpectation (gaussianCredalSet M σ) := by rfl
/-- Pointwise evaluation of `gaussianUpperExp M σ X`. -/
@[simp, grind =] theorem gaussianUpperExp_apply (M : Set ℝ) (σ : ℝ) (X : ℝ → EReal) :
    gaussianUpperExp M σ X = credalExtendedUpperExpectation (gaussianCredalSet M σ) X := by rfl

/-- **Single-variable Gaussian upper probability** `upperProb (gaussianCredalSet M σ)` on events in
`ℝ`. -/
noncomputable def gaussianUpperProb (M : Set ℝ) (σ : ℝ) : Set ℝ → ℝ :=
  upperProb (gaussianCredalSet M σ)
/-- Function-level unfolding of `gaussianUpperProb M σ`. -/
theorem gaussianUpperProb_def (M : Set ℝ) (σ : ℝ) :
    gaussianUpperProb M σ = upperProb (gaussianCredalSet M σ) := by rfl
/-- Pointwise evaluation of `gaussianUpperProb M σ A`. -/
@[simp, grind =] theorem gaussianUpperProb_apply (M : Set ℝ) (σ : ℝ) (A : Set ℝ) :
    gaussianUpperProb M σ A = upperProb (gaussianCredalSet M σ) A := by rfl

/-- For any nonempty mean set `M : Set ℝ`, `(credalExtendedDom (gaussianCredalSet M σ),
gaussianUpperExp M σ)` is an axiomatic extended sublinear expectation on `ℝ`. -/
theorem isExtendedSublinearExpectation_gaussianUpperExp {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ) :
    IsExtendedSublinearExpectation
      (credalExtendedDom (gaussianCredalSet M σ)) (gaussianUpperExp M σ) := by
  rw [gaussianUpperExp_def]
  exact isExtendedSublinearExpectation_credalExtendedUpperExpectation
    (gaussianCredalSet_def M σ ▸ hMne.image _)
    fun _ hQ ↦ isProbabilityMeasure_of_mem_gaussianCredalSet hQ

/-- For any nonempty mean set `M : Set ℝ`, `gaussianUpperProb M σ` is an axiomatic subadditive
probability on `ℝ`. -/
theorem isSubadditiveProb_gaussianUpperProb {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ) :
    IsSubadditiveProb (gaussianUpperProb M σ) := by
  rw [gaussianUpperProb_def]
  exact isSubadditiveProb_upperProb
    (gaussianCredalSet_def M σ ▸ hMne.image _)
    fun _ hQ ↦ isProbabilityMeasure_of_mem_gaussianCredalSet hQ

/-- Indicator compatibility `(gaussianUpperProb M σ A : EReal) = gaussianUpperExp M σ (A.indicator
1)` for every measurable set `A : Set ℝ` and nonempty `M`. -/
theorem gaussianUpperExp_indicator_one {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ) ⦃A : Set ℝ⦄
    (hA : MeasurableSet A) :
    (gaussianUpperProb M σ A : EReal) = gaussianUpperExp M σ (A.indicator 1) := by
  rw [gaussianUpperProb_apply, gaussianUpperExp_apply]
  exact (credalExtendedUpperExpectation_indicator_one
    (gaussianCredalSet_def M σ ▸ hMne.image _)
    (fun _ hQ ↦ isProbabilityMeasure_of_mem_gaussianCredalSet hQ) hA).symm

/-- The coerced identity observable `fun ω : ℝ ↦ (ω : EReal)` belongs to
`credalExtendedDom (gaussianCredalSet M σ)`. -/
theorem id_mem_credalExtendedDom_gaussianCredalSet (M : Set ℝ) (σ : ℝ) :
    (fun ω : ℝ ↦ (ω : EReal)) ∈ credalExtendedDom (gaussianCredalSet M σ) := by
  refine coe_mem_credalExtendedDom_of_integrable measurable_id fun Q hQ ↦ ?_
  obtain ⟨m, _, rfl⟩ := mem_gaussianCredalSet_iff.mp hQ
  exact integrable_id_gaussianMeasure m σ

/-- The negated identity observable `fun ω : ℝ ↦ (-ω : EReal)` belongs to
`credalExtendedDom (gaussianCredalSet M σ)`. -/
theorem neg_id_mem_credalExtendedDom_gaussianCredalSet (M : Set ℝ) (σ : ℝ) :
    (fun ω : ℝ ↦ (-ω : EReal)) ∈ credalExtendedDom (gaussianCredalSet M σ) := by
  have hcast : (fun ω : ℝ ↦ (-ω : EReal)) = fun ω : ℝ ↦ ((-ω : ℝ) : EReal) := by
    ext ω
    rw [EReal.coe_neg]
  rw [hcast]
  refine coe_mem_credalExtendedDom_of_integrable measurable_id.neg fun Q hQ ↦ ?_
  obtain ⟨m, _, rfl⟩ := mem_gaussianCredalSet_iff.mp hQ
  exact (integrable_id_gaussianMeasure m σ).neg

/-- **Gaussian supermean of the identity**: for nonempty bounded `M : Set ℝ`,
`gaussianUpperExp M σ (fun ω : ℝ ↦ (ω : EReal)) = ((sSup M : ℝ) : EReal)`. -/
theorem gaussianUpperExp_id {M : Set ℝ} (hMne : M.Nonempty) (hMbdd : Bornology.IsBounded M)
    (σ : ℝ) :
    gaussianUpperExp M σ (fun ω : ℝ ↦ (ω : EReal)) = ((sSup M : ℝ) : EReal) := by
  rw [gaussianUpperExp_apply, credalExtendedUpperExpectation_apply, gaussianCredalSet_def,
    iSup_image]
  have heval : ∀ m : ℝ,
      extendedIntegral (gaussianMeasure m σ) (fun ω : ℝ ↦ (ω : EReal)) = (m : EReal) := fun m ↦ by
    rw [extendedIntegral_coe_of_integrable (integrable_id_gaussianMeasure m σ),
      integral_id_gaussianMeasure]
  simp_rw [heval]
  exact biSup_coe_eq_coe_sSup hMne hMbdd.bddAbove

/-- **Gaussian submean of the identity**: for nonempty bounded `M : Set ℝ`,
`extendedLowerExpectation (gaussianUpperExp M σ) (fun ω : ℝ ↦ (ω : EReal))` equals
`((sInf M : ℝ) : EReal)`. -/
theorem extendedLowerExpectation_gaussianUpperExp_id {M : Set ℝ} (hMne : M.Nonempty)
    (hMbdd : Bornology.IsBounded M) (σ : ℝ) :
    extendedLowerExpectation (gaussianUpperExp M σ) (fun ω : ℝ ↦ (ω : EReal)) =
      ((sInf M : ℝ) : EReal) := by
  rw [extendedLowerExpectation_apply, gaussianUpperExp_apply, credalExtendedUpperExpectation_apply,
    gaussianCredalSet_def, iSup_image]
  have heval : ∀ m : ℝ,
      extendedIntegral (gaussianMeasure m σ) (-(fun ω : ℝ ↦ (ω : EReal))) =
        ((-m : ℝ) : EReal) := fun m ↦ by
    have hneg : -(fun ω : ℝ ↦ (ω : EReal)) = fun ω : ℝ ↦ ((-ω : ℝ) : EReal) := by
      ext ω
      simp
    have hint : Integrable (fun ω : ℝ ↦ -ω) (gaussianMeasure m σ) :=
      (integrable_id_gaussianMeasure m σ).neg
    rw [hneg, extendedIntegral_coe_of_integrable hint, integral_neg, integral_id_gaussianMeasure]
  simp_rw [heval]
  set T : Set ℝ := (fun m : ℝ ↦ -m) '' M
  have hTne : T.Nonempty := hMne.image _
  have hTbdd : BddAbove T := by
    obtain ⟨b, hb⟩ := hMbdd.bddBelow
    refine ⟨-b, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact neg_le_neg (hb hm)
  have hsup : (⨆ m ∈ M, ((-m : ℝ) : EReal)) = ((sSup T : ℝ) : EReal) := by
    rw [← biSup_coe_eq_coe_sSup hTne hTbdd, iSup_image]
  have hsInf : -sSup T = sInf M := by
    apply le_antisymm
    · exact le_csInf hMne fun m hm ↦ by linarith [le_csSup hTbdd ⟨m, hm, rfl⟩]
    · have hle : sSup T ≤ -sInf M := by
        refine csSup_le hTne ?_
        rintro _ ⟨m, hm, rfl⟩
        linarith [csInf_le hMbdd.bddBelow hm]
      linarith
  rw [hsup, ← EReal.coe_neg, hsInf]

/-- **Exact upper sub-Gaussian moment at `sSup M`**: for nonempty bounded `M : Set ℝ` and
`0 < lam`, `gaussianUpperExp M σ` of `Real.exp (lam * (ω - sSup M))` equals
`Real.exp (lam ^ 2 * σ ^ 2 / 2)`. -/
theorem gaussianUpperExp_exp_mul_sub_sSup {M : Set ℝ} (hMne : M.Nonempty)
    (hMbdd : Bornology.IsBounded M) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    gaussianUpperExp M σ (fun ω : ℝ ↦ (Real.exp (lam * (ω - sSup M)) : EReal)) =
      (Real.exp (lam ^ 2 * σ ^ 2 / 2) : EReal) := by
  rw [gaussianUpperExp_apply, credalExtendedUpperExpectation_apply, gaussianCredalSet_def,
    iSup_image]
  simp_rw [extendedIntegral_exp_mul_sub_gaussianMeasure]
  exact biSup_exp_add_mul_sub_sSup hMne hMbdd.bddAbove (lam ^ 2 * σ ^ 2 / 2) hlam

/-- **Optimality of `sSup M` in the upper sub-Gaussian condition**: for nonempty `M : Set ℝ`,
`m' < sSup M`, and `0 < lam`, `gaussianUpperExp M σ` of `Real.exp (lam * (ω - m'))` strictly
exceeds `Real.exp (lam ^ 2 * σ ^ 2 / 2)`. -/
theorem gt_exp_of_lt_sSup_gaussianUpperExp {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ)
    {m' lam : ℝ} (hm' : m' < sSup M) (hlam : 0 < lam) :
    (Real.exp (lam ^ 2 * σ ^ 2 / 2) : EReal) <
      gaussianUpperExp M σ (fun ω : ℝ ↦ (Real.exp (lam * (ω - m')) : EReal)) := by
  obtain ⟨m, hm, hm'_lt⟩ := exists_lt_of_lt_csSup hMne hm'
  rw [gaussianUpperExp_apply, credalExtendedUpperExpectation_apply]
  have hmem : gaussianMeasure m σ ∈ gaussianCredalSet M σ :=
    mem_gaussianCredalSet_iff.mpr ⟨m, hm, rfl⟩
  refine lt_of_lt_of_le ?_
    (le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q _) (gaussianMeasure m σ) hmem)
  rw [extendedIntegral_exp_mul_sub_gaussianMeasure, EReal.coe_lt_coe_iff, Real.exp_lt_exp]
  have hpos : 0 < lam * (m - m') := mul_pos hlam (sub_pos.mpr hm'_lt)
  linarith

/-- **Exact lower sub-Gaussian moment at `sInf M`**: for nonempty bounded `M : Set ℝ` and
`lam < 0`, `gaussianUpperExp M σ` of `Real.exp (lam * (ω - sInf M))` equals
`Real.exp (lam ^ 2 * σ ^ 2 / 2)`. -/
theorem gaussianUpperExp_exp_mul_sub_sInf {M : Set ℝ} (hMne : M.Nonempty)
    (hMbdd : Bornology.IsBounded M) (σ : ℝ) {lam : ℝ} (hlam : lam < 0) :
    gaussianUpperExp M σ (fun ω : ℝ ↦ (Real.exp (lam * (ω - sInf M)) : EReal)) =
      (Real.exp (lam ^ 2 * σ ^ 2 / 2) : EReal) := by
  rw [gaussianUpperExp_apply, credalExtendedUpperExpectation_apply, gaussianCredalSet_def,
    iSup_image]
  simp_rw [extendedIntegral_exp_mul_sub_gaussianMeasure]
  set T : Set ℝ := (fun m : ℝ ↦ -m) '' M
  have hTne : T.Nonempty := hMne.image _
  have hTbdd : BddAbove T := by
    obtain ⟨b, hb⟩ := hMbdd.bddBelow
    refine ⟨-b, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact neg_le_neg (hb hm)
  have hsSupT : sSup T = -sInf M := by
    apply le_antisymm
    · refine csSup_le hTne ?_
      rintro _ ⟨m, hm, rfl⟩
      linarith [csInf_le hMbdd.bddBelow hm]
    · refine le_of_neg_le_neg ?_
      rw [neg_neg]
      exact le_csInf hMne fun m hm ↦ by linarith [le_csSup hTbdd ⟨m, hm, rfl⟩]
  have hrew : ∀ m : ℝ, lam ^ 2 * σ ^ 2 / 2 + lam * (m - sInf M) =
      lam ^ 2 * σ ^ 2 / 2 + (-lam) * (-m - sSup T) := fun m ↦ by
    rw [hsSupT]
    ring
  simp_rw [hrew]
  have himg : (⨆ x ∈ T, (Real.exp (lam ^ 2 * σ ^ 2 / 2 + (-lam) * (x - sSup T)) : EReal)) =
      ⨆ m ∈ M, (Real.exp (lam ^ 2 * σ ^ 2 / 2 + (-lam) * (-m - sSup T)) : EReal) := iSup_image
  rw [← himg]
  exact biSup_exp_add_mul_sub_sSup hTne hTbdd (lam ^ 2 * σ ^ 2 / 2) (neg_pos.mpr hlam)

/-- **Optimality of `sInf M` in the lower sub-Gaussian condition**: for nonempty `M : Set ℝ`,
`sInf M < m'`, and `lam < 0`, `gaussianUpperExp M σ` of `Real.exp (lam * (ω - m'))` strictly
exceeds `Real.exp (lam ^ 2 * σ ^ 2 / 2)`. -/
theorem gt_exp_of_sInf_lt_gaussianUpperExp {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ)
    {m' lam : ℝ} (hm' : sInf M < m') (hlam : lam < 0) :
    (Real.exp (lam ^ 2 * σ ^ 2 / 2) : EReal) <
      gaussianUpperExp M σ (fun ω : ℝ ↦ (Real.exp (lam * (ω - m')) : EReal)) := by
  obtain ⟨m, hm, hlt_m'⟩ := exists_lt_of_csInf_lt hMne hm'
  rw [gaussianUpperExp_apply, credalExtendedUpperExpectation_apply]
  have hmem : gaussianMeasure m σ ∈ gaussianCredalSet M σ :=
    mem_gaussianCredalSet_iff.mpr ⟨m, hm, rfl⟩
  refine lt_of_lt_of_le ?_
    (le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q _) (gaussianMeasure m σ) hmem)
  rw [extendedIntegral_exp_mul_sub_gaussianMeasure, EReal.coe_lt_coe_iff, Real.exp_lt_exp]
  have hpos : 0 < lam * (m - m') := mul_pos_of_neg_of_neg hlam (sub_neg.mpr hlt_m')
  linarith

end SingleVariableCredal

/-! ### 3. Infinite-product Gaussian credal space on `ℕ → ℝ` -/

section ProductCredal

/-- **Infinite-product Gaussian probability measure** `∏_{i : ℕ} N(m, σ ^ 2)` on `ℕ → ℝ` generated
by independent copies of `gaussianMeasure m σ`. -/
noncomputable def gaussianProductMeasure (m σ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianMeasure m σ)
/-- Definitional unfolding of `gaussianProductMeasure m σ`. -/
theorem gaussianProductMeasure_def (m σ : ℝ) :
    gaussianProductMeasure m σ = Measure.infinitePi (fun _ : ℕ ↦ gaussianMeasure m σ) := by rfl
/-- Evaluation of `gaussianProductMeasure m σ` as `Measure.infinitePi`. -/
@[simp, grind =] theorem gaussianProductMeasure_eq (m σ : ℝ) :
    gaussianProductMeasure m σ = Measure.infinitePi (fun _ : ℕ ↦ gaussianMeasure m σ) := by rfl
/-- `gaussianProductMeasure m σ` is a probability measure on `ℕ → ℝ` for all `m σ : ℝ`. -/
scoped instance instIsProbabilityMeasureGaussianProductMeasure (m σ : ℝ) :
    IsProbabilityMeasure (gaussianProductMeasure m σ) := by
  rw [gaussianProductMeasure_def]; infer_instance

/-- **`i`-th coordinate random variable** `ω ↦ ω i` on the sample path space `ℕ → ℝ`. -/
def gaussianCoord (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i
/-- Function-level unfolding of `gaussianCoord i`. -/
theorem gaussianCoord_def (i : ℕ) : gaussianCoord i = fun ω : ℕ → ℝ ↦ ω i := by rfl
/-- Pointwise evaluation `gaussianCoord i ω = ω i`. -/
@[simp, grind =] theorem gaussianCoord_apply (i : ℕ) (ω : ℕ → ℝ) : gaussianCoord i ω = ω i := by rfl
/-- Every coordinate projection `gaussianCoord i` is measurable on `ℕ → ℝ`. -/
theorem measurable_gaussianCoord (i : ℕ) : Measurable (gaussianCoord i) := by
  rw [gaussianCoord_def]; exact measurable_pi_apply i

/-- **Infinite-product Gaussian credal set** `{gaussianProductMeasure m σ | m ∈ M}` on `ℕ → ℝ`. -/
noncomputable def gaussianProductCredalSet (M : Set ℝ) (σ : ℝ) : Set (Measure (ℕ → ℝ)) :=
  (fun m : ℝ ↦ gaussianProductMeasure m σ) '' M
/-- Definitional unfolding of `gaussianProductCredalSet M σ`. -/
theorem gaussianProductCredalSet_def (M : Set ℝ) (σ : ℝ) :
    gaussianProductCredalSet M σ = (fun m : ℝ ↦ gaussianProductMeasure m σ) '' M := by rfl
/-- Membership characterization for `gaussianProductCredalSet M σ`. -/
@[simp, grind =] theorem mem_gaussianProductCredalSet_iff {M : Set ℝ} {σ : ℝ}
    {Q : Measure (ℕ → ℝ)} :
    Q ∈ gaussianProductCredalSet M σ ↔ ∃ m ∈ M, gaussianProductMeasure m σ = Q := by
  simp [gaussianProductCredalSet_def]

private lemma isProbabilityMeasure_of_mem_gaussianProductCredalSet {M : Set ℝ} {σ : ℝ}
    {Q : Measure (ℕ → ℝ)} (hQ : Q ∈ gaussianProductCredalSet M σ) :
    IsProbabilityMeasure Q := by
  obtain ⟨m, _, rfl⟩ := mem_gaussianProductCredalSet_iff.mp hQ; infer_instance

/-- **Infinite-product Gaussian upper expectation** `credalExtendedUpperExpectation` over
`gaussianProductCredalSet M σ` on `(ℕ → ℝ) → EReal`. -/
noncomputable def gaussianProductUpperExp (M : Set ℝ) (σ : ℝ) : ((ℕ → ℝ) → EReal) → EReal :=
  credalExtendedUpperExpectation (gaussianProductCredalSet M σ)
/-- Function-level unfolding of `gaussianProductUpperExp M σ`. -/
theorem gaussianProductUpperExp_def (M : Set ℝ) (σ : ℝ) :
    gaussianProductUpperExp M σ =
      credalExtendedUpperExpectation (gaussianProductCredalSet M σ) := by rfl
/-- Pointwise evaluation of `gaussianProductUpperExp M σ X`. -/
@[simp, grind =] theorem gaussianProductUpperExp_apply (M : Set ℝ) (σ : ℝ)
    (X : (ℕ → ℝ) → EReal) :
    gaussianProductUpperExp M σ X =
      credalExtendedUpperExpectation (gaussianProductCredalSet M σ) X := by rfl

/-- **Infinite-product Gaussian upper probability** `upperProb (gaussianProductCredalSet M σ)` on
events in `ℕ → ℝ`. -/
noncomputable def gaussianProductUpperProb (M : Set ℝ) (σ : ℝ) : Set (ℕ → ℝ) → ℝ :=
  upperProb (gaussianProductCredalSet M σ)
/-- Function-level unfolding of `gaussianProductUpperProb M σ`. -/
theorem gaussianProductUpperProb_def (M : Set ℝ) (σ : ℝ) :
    gaussianProductUpperProb M σ = upperProb (gaussianProductCredalSet M σ) := by rfl
/-- Pointwise evaluation of `gaussianProductUpperProb M σ A`. -/
@[simp, grind =] theorem gaussianProductUpperProb_apply (M : Set ℝ) (σ : ℝ) (A : Set (ℕ → ℝ)) :
    gaussianProductUpperProb M σ A = upperProb (gaussianProductCredalSet M σ) A := by rfl

/-- Under each product measure `gaussianProductMeasure m σ`, the coordinate projections
`gaussianCoord` form an independent sequence of random variables. -/
theorem iIndepFun_gaussianCoord (m σ : ℝ) :
    iIndepFun gaussianCoord (gaussianProductMeasure m σ) := by
  rw [gaussianProductMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianMeasure m σ) (X := fun _ x ↦ x)
    fun _ ↦ measurable_id

/-- Each coordinate projection `gaussianCoord i` pushes `gaussianProductMeasure m σ` forward to the
marginal `gaussianMeasure m σ`. -/
theorem map_gaussianCoord_gaussianProductMeasure (m σ : ℝ) (i : ℕ) :
    (gaussianProductMeasure m σ).map (gaussianCoord i) = gaussianMeasure m σ := by
  rw [gaussianProductMeasure_def, gaussianCoord_def, Measure.infinitePi_map_eval]

private lemma extendedIntegral_gaussianProductMeasure_comp (m σ : ℝ) (i : ℕ) {g : ℝ → EReal}
    (hg : Measurable g) :
    extendedIntegral (gaussianProductMeasure m σ) (fun ω ↦ g (gaussianCoord i ω)) =
      extendedIntegral (gaussianMeasure m σ) g := by
  rw [extendedIntegral_apply, extendedIntegral_apply,
    ← map_gaussianCoord_gaussianProductMeasure m σ i,
    lintegral_map (f := fun x ↦ (g x).toENNReal) hg.ereal_toENNReal (measurable_gaussianCoord i),
    lintegral_map (f := fun x ↦ (-g x).toENNReal) hg.neg.ereal_toENNReal
      (measurable_gaussianCoord i)]

private lemma gaussianProductUpperExp_comp (M : Set ℝ) (σ : ℝ) (i : ℕ) {g : ℝ → EReal}
    (hg : Measurable g) :
    gaussianProductUpperExp M σ (fun ω ↦ g (gaussianCoord i ω)) =
      gaussianUpperExp M σ g := by
  rw [gaussianProductUpperExp_apply, gaussianUpperExp_apply, credalExtendedUpperExpectation_apply,
    credalExtendedUpperExpectation_apply, gaussianProductCredalSet_def, gaussianCredalSet_def,
    iSup_image, iSup_image]
  simp_rw [extendedIntegral_gaussianProductMeasure_comp _ σ i hg]

/-- For any nonempty mean set `M : Set ℝ`, `(credalExtendedDom (gaussianProductCredalSet M σ),
gaussianProductUpperExp M σ)` is an axiomatic extended sublinear expectation on `ℕ → ℝ`. -/
theorem isExtendedSublinearExpectation_gaussianProductUpperExp {M : Set ℝ} (hMne : M.Nonempty)
    (σ : ℝ) :
    IsExtendedSublinearExpectation
      (credalExtendedDom (gaussianProductCredalSet M σ)) (gaussianProductUpperExp M σ) := by
  rw [gaussianProductUpperExp_def]
  exact isExtendedSublinearExpectation_credalExtendedUpperExpectation
    (gaussianProductCredalSet_def M σ ▸ hMne.image _)
    fun _ hQ ↦ isProbabilityMeasure_of_mem_gaussianProductCredalSet hQ

/-- For any nonempty mean set `M : Set ℝ`, `gaussianProductUpperProb M σ` is an axiomatic
subadditive probability on `ℕ → ℝ`. -/
theorem isSubadditiveProb_gaussianProductUpperProb {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ) :
    IsSubadditiveProb (gaussianProductUpperProb M σ) := by
  rw [gaussianProductUpperProb_def]
  exact isSubadditiveProb_upperProb
    (gaussianProductCredalSet_def M σ ▸ hMne.image _)
    fun _ hQ ↦ isProbabilityMeasure_of_mem_gaussianProductCredalSet hQ

/-- Indicator compatibility `(gaussianProductUpperProb M σ A : EReal) = gaussianProductUpperExp M σ
(A.indicator 1)` for every measurable event `A : Set (ℕ → ℝ)` and nonempty `M`. -/
theorem gaussianProductUpperExp_indicator_one {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ)
    ⦃A : Set (ℕ → ℝ)⦄ (hA : MeasurableSet A) :
    (gaussianProductUpperProb M σ A : EReal) =
      gaussianProductUpperExp M σ (A.indicator 1) := by
  rw [gaussianProductUpperProb_apply, gaussianProductUpperExp_apply]
  exact (credalExtendedUpperExpectation_indicator_one
    (gaussianProductCredalSet_def M σ ▸ hMne.image _)
    (fun _ hQ ↦ isProbabilityMeasure_of_mem_gaussianProductCredalSet hQ) hA).symm

/-- **Marginal reduction of `gaussianProductUpperExp`**: for any measurable nonnegative observable
`g : ℝ → EReal`, evaluating `gaussianProductUpperExp M σ` on `fun ω ↦ g (gaussianCoord i ω)`
coincides with the single-variable upper expectation `gaussianUpperExp M σ g`. -/
theorem gaussianProductUpperExp_comp_nonneg (M : Set ℝ) (σ : ℝ) (i : ℕ) {g : ℝ → EReal}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    gaussianProductUpperExp M σ (fun ω ↦ g (gaussianCoord i ω)) =
      gaussianUpperExp M σ g := by
  rw [gaussianProductUpperExp_apply, gaussianUpperExp_apply,
    credalExtendedUpperExpectation_of_nonneg fun ω ↦ hg0 (gaussianCoord i ω),
    credalExtendedUpperExpectation_of_nonneg hg0,
    gaussianProductCredalSet_def, gaussianCredalSet_def, iSup_image, iSup_image]
  congr! 3 with m _
  rw [← map_gaussianCoord_gaussianProductMeasure m σ i,
    lintegral_map hg.ereal_toENNReal (measurable_gaussianCoord i)]

/-- Every coerced coordinate `fun ω : ℕ → ℝ ↦ (gaussianCoord i ω : EReal)` belongs to
`credalExtendedDom (gaussianProductCredalSet M σ)`. -/
theorem gaussianCoord_mem_credalExtendedDom (M : Set ℝ) (σ : ℝ) (i : ℕ) :
    (fun ω : ℕ → ℝ ↦ (gaussianCoord i ω : EReal)) ∈
      credalExtendedDom (gaussianProductCredalSet M σ) := by
  refine coe_mem_credalExtendedDom_of_integrable (measurable_gaussianCoord i) fun Q hQ ↦ ?_
  obtain ⟨m, _, rfl⟩ := mem_gaussianProductCredalSet_iff.mp hQ
  have hint : Integrable (fun x : ℝ ↦ x) ((gaussianProductMeasure m σ).map (gaussianCoord i)) := by
    rw [map_gaussianCoord_gaussianProductMeasure]
    exact integrable_id_gaussianMeasure m σ
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurable_gaussianCoord i).aemeasurable).mp hint

/-- Every negated coordinate `fun ω : ℕ → ℝ ↦ (-gaussianCoord i ω : EReal)` belongs to
`credalExtendedDom (gaussianProductCredalSet M σ)`. -/
theorem neg_gaussianCoord_mem_credalExtendedDom (M : Set ℝ) (σ : ℝ) (i : ℕ) :
    (fun ω : ℕ → ℝ ↦ (-gaussianCoord i ω : EReal)) ∈
      credalExtendedDom (gaussianProductCredalSet M σ) := by
  have hcast : (fun ω : ℕ → ℝ ↦ (-gaussianCoord i ω : EReal)) =
      fun ω : ℕ → ℝ ↦ ((-gaussianCoord i ω : ℝ) : EReal) := by
    ext ω
    rw [EReal.coe_neg]
  rw [hcast]
  refine coe_mem_credalExtendedDom_of_integrable (measurable_gaussianCoord i).neg fun Q hQ ↦ ?_
  obtain ⟨m, _, rfl⟩ := mem_gaussianProductCredalSet_iff.mp hQ
  have hint : Integrable (fun x : ℝ ↦ -x)
      ((gaussianProductMeasure m σ).map (gaussianCoord i)) := by
    rw [map_gaussianCoord_gaussianProductMeasure]
    exact (integrable_id_gaussianMeasure m σ).neg
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurable_gaussianCoord i).aemeasurable).mp hint

private lemma toENNReal_prod_of_nonneg {ι : Type*} (s : Finset ι) {u : ι → EReal}
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∏ i ∈ s, u i).toENNReal = ∏ i ∈ s, (u i).toENNReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← EReal.coe_one, EReal.real_coe_toENNReal,
      ENNReal.ofReal_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, EReal.toENNReal_mul (hu a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi), Finset.prod_insert hat]

private lemma coe_prod_real {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    ((∏ i ∈ s, v i : ℝ) : EReal) = ∏ i ∈ s, (v i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, EReal.coe_mul, ih, Finset.prod_insert hat]

/-- **Huber negative-dependence product inequality**: for any nonempty mean set `M : Set ℝ`,
`k : ℕ`, and nonnegative measurable functions `f : ℕ → ℝ → EReal`, the product upper expectation
`gaussianProductUpperExp M σ` of `∏ i ∈ Finset.range k, f i (gaussianCoord i ω)` is bounded above
by the product of the individual upper expectations. -/
theorem gaussianProductUpperExp_prod_nonneg_le {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ) (k : ℕ)
    {f : ℕ → ℝ → EReal} (hf : ∀ i, Measurable (f i)) (hf0 : ∀ i x, 0 ≤ f i x) :
    gaussianProductUpperExp M σ (fun ω ↦ ∏ i ∈ Finset.range k, f i (gaussianCoord i ω)) ≤
      ∏ i ∈ Finset.range k,
        gaussianProductUpperExp M σ (fun ω ↦ f i (gaussianCoord i ω)) := by
  set u : ℕ → EReal := fun i ↦
    gaussianProductUpperExp M σ (fun ω ↦ f i (gaussianCoord i ω))
  have hEh := isExtendedSublinearExpectation_gaussianProductUpperExp hMne σ
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦
    hEh.nonneg_of_nonneg
      (hEh.nonneg_mem ((hf i).comp (measurable_gaussianCoord i)) fun ω ↦ hf0 i _)
      fun ω ↦ hf0 i _
  have hprod0 : 0 ≤ ∏ i ∈ Finset.range k, u i := Finset.prod_nonneg fun i _ ↦ hu0 i
  rw [gaussianProductUpperExp_apply,
    credalExtendedUpperExpectation_of_nonneg fun ω ↦
      Finset.prod_nonneg fun i _ ↦ hf0 i (gaussianCoord i ω),
    gaussianProductCredalSet_def, iSup_image]
  refine iSup₂_le fun m hm ↦ ?_
  have hindep : iIndepFun (fun i ω ↦ (f i (gaussianCoord i ω)).toENNReal)
      (gaussianProductMeasure m σ) :=
    (iIndepFun_gaussianCoord m σ).comp (fun i x ↦ (f i x).toENNReal)
      fun i ↦ (hf i).ereal_toENNReal
  have hfun : (fun ω : ℕ → ℝ ↦
      (∏ i ∈ Finset.range k, f i (gaussianCoord i ω)).toENNReal) =
      fun ω ↦ ∏ i ∈ Finset.range k, (f i (gaussianCoord i ω)).toENNReal :=
    funext fun ω ↦ toENNReal_prod_of_nonneg (Finset.range k) fun i _ ↦ hf0 i _
  rw [hfun, lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range k) _ hindep
    (fun i ↦ ((hf i).comp (measurable_gaussianCoord i)).ereal_toENNReal)]
  have hfactor : ∀ i ∈ Finset.range k,
      (∫⁻ ω, (f i (gaussianCoord i ω)).toENNReal ∂gaussianProductMeasure m σ) ≤
        (u i).toENNReal := by
    intro i _
    have hmem : gaussianProductMeasure m σ ∈ gaussianProductCredalSet M σ :=
      mem_gaussianProductCredalSet_iff.mpr ⟨m, hm, rfl⟩
    have hle_er : ((∫⁻ ω, (f i (gaussianCoord i ω)).toENNReal ∂gaussianProductMeasure m σ :
        ℝ≥0∞) : EReal) ≤ u i := by
      dsimp only [u]
      rw [gaussianProductUpperExp_apply,
        credalExtendedUpperExpectation_of_nonneg fun ω ↦ hf0 i _]
      exact le_iSup₂
        (f := fun Q _ ↦ ((∫⁻ ω, (f i (gaussianCoord i ω)).toENNReal ∂Q : ℝ≥0∞) : EReal))
        (gaussianProductMeasure m σ) hmem
    have hle_enn := EReal.toENNReal_le_toENNReal hle_er
    rwa [EReal.toENNReal_coe] at hle_enn
  calc ((∏ i ∈ Finset.range k,
          ∫⁻ ω, (f i (gaussianCoord i ω)).toENNReal ∂gaussianProductMeasure m σ : ℝ≥0∞) : EReal)
      ≤ ((∏ i ∈ Finset.range k, (u i).toENNReal : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr (Finset.prod_le_prod hfactor)
    _ = ((∏ i ∈ Finset.range k, u i).toENNReal : EReal) := by
        rw [toENNReal_prod_of_nonneg (Finset.range k) fun i _ ↦ hu0 i]
    _ = ∏ i ∈ Finset.range k, u i := EReal.coe_toENNReal hprod0

/-- **Sub-independence exponential product inequality**: for any nonempty mean set `M : Set ℝ`,
`σ lam c : ℝ`, and `k : ℕ`, `gaussianProductUpperExp M σ` of the finite product of
`Real.exp (lam * (gaussianCoord i ω - c))` over `i ∈ Finset.range k` is at most the product of the
coordinate upper expectations. -/
theorem gaussianProductUpperExp_prod_exp_sub_le {M : Set ℝ} (hMne : M.Nonempty) (σ lam c : ℝ)
    (k : ℕ) :
    gaussianProductUpperExp M σ
        (fun ω ↦ ((∏ i ∈ Finset.range k, Real.exp (lam * (gaussianCoord i ω - c)) : ℝ) : EReal)) ≤
      ∏ i ∈ Finset.range k,
        gaussianProductUpperExp M σ
          (fun ω ↦ (Real.exp (lam * (gaussianCoord i ω - c)) : EReal)) := by
  have hcast : (fun ω : ℕ → ℝ ↦
      ((∏ i ∈ Finset.range k, Real.exp (lam * (gaussianCoord i ω - c)) : ℝ) : EReal)) =
      fun ω ↦ ∏ i ∈ Finset.range k, (Real.exp (lam * (gaussianCoord i ω - c)) : EReal) :=
    funext fun ω ↦ coe_prod_real (Finset.range k) fun i ↦ Real.exp (lam * (gaussianCoord i ω - c))
  rw [hcast]
  exact gaussianProductUpperExp_prod_nonneg_le hMne σ k
    (f := fun _ x ↦ (Real.exp (lam * (x - c)) : EReal))
    (fun _ ↦ (((measurable_id.sub measurable_const).const_mul lam).exp).coe_real_ereal)
    (fun _ x ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le)

/-- **Supermean of each coordinate projection**: for nonempty bounded `M : Set ℝ` and `i : ℕ`,
`gaussianProductUpperExp M σ (fun ω ↦ (gaussianCoord i ω : EReal)) = ((sSup M : ℝ) : EReal)`. -/
theorem gaussianProductUpperExp_coord {M : Set ℝ} (hMne : M.Nonempty)
    (hMbdd : Bornology.IsBounded M) (σ : ℝ) (i : ℕ) :
    gaussianProductUpperExp M σ (fun ω ↦ (gaussianCoord i ω : EReal)) =
      ((sSup M : ℝ) : EReal) := by
  rw [gaussianProductUpperExp_comp M σ i (g := fun x : ℝ ↦ (x : EReal)) (by fun_prop),
    gaussianUpperExp_id hMne hMbdd σ]

/-- **Submean of each coordinate projection**: for nonempty bounded `M : Set ℝ` and `i : ℕ`,
`extendedLowerExpectation (gaussianProductUpperExp M σ)` of `gaussianCoord i` equals
`((sInf M : ℝ) : EReal)`. -/
theorem extendedLowerExpectation_gaussianProductUpperExp_coord {M : Set ℝ} (hMne : M.Nonempty)
    (hMbdd : Bornology.IsBounded M) (σ : ℝ) (i : ℕ) :
    extendedLowerExpectation (gaussianProductUpperExp M σ)
        (fun ω ↦ (gaussianCoord i ω : EReal)) =
      ((sInf M : ℝ) : EReal) := by
  rw [extendedLowerExpectation_apply]
  have hneg : -(fun ω : ℕ → ℝ ↦ (gaussianCoord i ω : EReal)) =
      fun ω ↦ (-(fun x : ℝ ↦ (x : EReal))) (gaussianCoord i ω) := rfl
  rw [hneg, gaussianProductUpperExp_comp M σ i (g := -(fun x : ℝ ↦ (x : EReal))) (by fun_prop),
    ← extendedLowerExpectation_apply, extendedLowerExpectation_gaussianUpperExp_id hMne hMbdd σ]

/-- **Upper sub-Gaussian coordinate bound on `ℕ → ℝ`**: for nonempty bounded `M : Set ℝ`, `i : ℕ`,
and `0 < lam`, `gaussianProductUpperExp M σ` of `Real.exp (lam * (gaussianCoord i ω - sSup M))`
equals `Real.exp (lam ^ 2 * σ ^ 2 / 2)`. -/
theorem gaussianProductUpperExp_exp_mul_sub_sSup {M : Set ℝ} (hMne : M.Nonempty)
    (hMbdd : Bornology.IsBounded M) (σ : ℝ) (i : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    gaussianProductUpperExp M σ
        (fun ω ↦ (Real.exp (lam * (gaussianCoord i ω - sSup M)) : EReal)) =
      (Real.exp (lam ^ 2 * σ ^ 2 / 2) : EReal) := by
  rw [gaussianProductUpperExp_comp_nonneg M σ i
    (g := fun x : ℝ ↦ (Real.exp (lam * (x - sSup M)) : EReal)) (by fun_prop)
    (fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le),
    gaussianUpperExp_exp_mul_sub_sSup hMne hMbdd σ hlam]

/-- **Lower sub-Gaussian coordinate bound on `ℕ → ℝ`**: for nonempty bounded `M : Set ℝ`, `i : ℕ`,
and `lam < 0`, `gaussianProductUpperExp M σ` of `Real.exp (lam * (gaussianCoord i ω - sInf M))`
equals `Real.exp (lam ^ 2 * σ ^ 2 / 2)`. -/
theorem gaussianProductUpperExp_exp_mul_sub_sInf {M : Set ℝ} (hMne : M.Nonempty)
    (hMbdd : Bornology.IsBounded M) (σ : ℝ) (i : ℕ) {lam : ℝ} (hlam : lam < 0) :
    gaussianProductUpperExp M σ
        (fun ω ↦ (Real.exp (lam * (gaussianCoord i ω - sInf M)) : EReal)) =
      (Real.exp (lam ^ 2 * σ ^ 2 / 2) : EReal) := by
  rw [gaussianProductUpperExp_comp_nonneg M σ i
    (g := fun x : ℝ ↦ (Real.exp (lam * (x - sInf M)) : EReal)) (by fun_prop)
    (fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le),
    gaussianUpperExp_exp_mul_sub_sInf hMne hMbdd σ hlam]

end ProductCredal

/-! ### 4. Concrete Gaussian credal counterexamples for statement discrepancies -/

section Counterexamples

/-- On `M = Set.Icc 1 2` with `σ = 1`, `m = 2`, and `lam = 2`, the unparenthesized exponential
integral `extendedIntegral (gaussianMeasure 2 1) (exp (2 * ω - sSup (Icc 1 2)))` evaluates to
`exp 4` rather than the parenthesized value `exp (2 ^ 2 * 1 ^ 2 / 2 + 2 * (2 - sSup (Icc 1 2))) =
exp 2`. -/
theorem gaussianMeasure_unparenthesized_mgf_ne :
    extendedIntegral (gaussianMeasure 2 1)
        (fun ω : ℝ ↦ (Real.exp (2 * ω - sSup (Set.Icc (1 : ℝ) 2)) : EReal)) ≠
      (Real.exp (2 ^ 2 * 1 ^ 2 / 2 + 2 * (2 - sSup (Set.Icc (1 : ℝ) 2))) : EReal) := by
  have hsSup : sSup (Set.Icc (1 : ℝ) 2) = 2 := csSup_Icc (by norm_num)
  have hfun : (fun ω : ℝ ↦ (Real.exp (2 * ω - 2) : EReal)) =
      fun ω : ℝ ↦ (Real.exp (2 * (ω - 1)) : EReal) := by
    ext ω
    congr 2
    ring
  rw [hsSup, hfun, extendedIntegral_exp_mul_sub_gaussianMeasure]
  intro heq
  have hlin := Real.exp_injective (EReal.coe_eq_coe_iff.mp heq)
  norm_num at hlin

/-- On `M = Set.Icc 1 2` with `σ = 1` and `lam = 2 > 0`, the unparenthesized upper expectation
`gaussianUpperExp (Set.Icc 1 2) 1 (exp (2 * ω - sSup (Icc 1 2)))` is at least `exp 4` and hence
differs from `exp (2 ^ 2 * 1 ^ 2 / 2) = exp 2`. -/
theorem gaussianUpperExp_unparenthesized_mgf_ne :
    gaussianUpperExp (Set.Icc (1 : ℝ) 2) 1
        (fun ω : ℝ ↦ (Real.exp (2 * ω - sSup (Set.Icc (1 : ℝ) 2)) : EReal)) ≠
      (Real.exp (2 ^ 2 * 1 ^ 2 / 2) : EReal) := by
  have hsSup : sSup (Set.Icc (1 : ℝ) 2) = 2 := csSup_Icc (by norm_num)
  have hmem : gaussianMeasure 2 1 ∈ gaussianCredalSet (Set.Icc (1 : ℝ) 2) 1 :=
    mem_gaussianCredalSet_iff.mpr ⟨2, by norm_num, rfl⟩
  have hfun : (fun ω : ℝ ↦ (Real.exp (2 * ω - 2) : EReal)) =
      fun ω : ℝ ↦ (Real.exp (2 * (ω - 1)) : EReal) := by
    ext ω
    congr 2
    ring
  rw [hsSup, hfun, gaussianUpperExp_apply, credalExtendedUpperExpectation_apply]
  refine ne_of_gt (lt_of_lt_of_le ?_
    (le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q _) (gaussianMeasure 2 1) hmem))
  rw [extendedIntegral_exp_mul_sub_gaussianMeasure, EReal.coe_lt_coe_iff, Real.exp_lt_exp]
  norm_num

/-- On `M = Set.Icc 1 2` with `σ = 1` and `lam = -2 < 0`, the unparenthesized upper expectation
`gaussianUpperExp (Set.Icc 1 2) 1 (exp ((-2) * ω - sInf (Icc 1 2)))` is at most `exp (-1)` and
hence differs from `exp ((-2) ^ 2 * 1 ^ 2 / 2) = exp 2`. -/
theorem gaussianUpperExp_unparenthesized_mgf_neg_ne :
    gaussianUpperExp (Set.Icc (1 : ℝ) 2) 1
        (fun ω : ℝ ↦ (Real.exp ((-2) * ω - sInf (Set.Icc (1 : ℝ) 2)) : EReal)) ≠
      (Real.exp ((-2) ^ 2 * 1 ^ 2 / 2) : EReal) := by
  have hsInf : sInf (Set.Icc (1 : ℝ) 2) = 1 := csInf_Icc (by norm_num)
  have hfun : (fun ω : ℝ ↦ (Real.exp ((-2) * ω - 1) : EReal)) =
      fun ω : ℝ ↦ (Real.exp ((-2) * (ω - (-1 / 2))) : EReal) := by
    ext ω
    congr 2
    ring
  rw [hsInf, hfun, gaussianUpperExp_apply, credalExtendedUpperExpectation_apply,
    gaussianCredalSet_def, iSup_image]
  have hle : (⨆ m ∈ Set.Icc (1 : ℝ) 2,
      extendedIntegral (gaussianMeasure m 1)
        (fun ω : ℝ ↦ (Real.exp ((-2) * (ω - (-1 / 2))) : EReal))) ≤
      (Real.exp (-1) : EReal) := by
    refine iSup₂_le fun m hm ↦ ?_
    rw [extendedIntegral_exp_mul_sub_gaussianMeasure, EReal.coe_le_coe_iff, Real.exp_le_exp]
    linarith [hm.1]
  refine ne_of_lt (lt_of_le_of_lt hle ?_)
  rw [EReal.coe_lt_coe_iff, Real.exp_lt_exp]
  norm_num

/-- On the symmetric interval `M = Set.Icc (-1) 1` with `σ = 1`, the identity observable exhibits a
strict gap `-1 < 1` between `extendedLowerExpectation` and `gaussianUpperExp` while simultaneously
satisfying `extendedLowerExpectation = -gaussianUpperExp`. -/
theorem gaussianUpperExp_id_strict_gap_and_eq_neg :
    extendedLowerExpectation (gaussianUpperExp (Set.Icc (-1 : ℝ) 1) 1)
          (fun ω : ℝ ↦ (ω : EReal)) <
        gaussianUpperExp (Set.Icc (-1 : ℝ) 1) 1 (fun ω : ℝ ↦ (ω : EReal)) ∧
      extendedLowerExpectation (gaussianUpperExp (Set.Icc (-1 : ℝ) 1) 1)
          (fun ω : ℝ ↦ (ω : EReal)) =
        -gaussianUpperExp (Set.Icc (-1 : ℝ) 1) 1 (fun ω : ℝ ↦ (ω : EReal)) := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hbdd : Bornology.IsBounded (Set.Icc (-1 : ℝ) 1) := Metric.isBounded_Icc (-1 : ℝ) 1
  rw [gaussianUpperExp_id hne hbdd 1, extendedLowerExpectation_gaussianUpperExp_id hne hbdd 1,
    csSup_Icc (by norm_num), csInf_Icc (by norm_num)]
  refine ⟨EReal.coe_lt_coe_iff.mpr (by norm_num), ?_⟩
  rw [EReal.coe_neg]

/-- On `M = Set.Icc 0 10` with `σ = 1` and `ε = -5 < 0`, the lower-tail upper probability centered
at `sSup (Set.Icc 0 10) = 10` satisfies
`Real.exp (-((-5 : ℝ) / 1) ^ 2 / 2) < gaussianUpperProb (Set.Icc 0 10) 1 {ω | ω - sSup M < -5}`,
illustrating that the lower-tail bound requires centering at `sInf M` rather than `sSup M`. -/
theorem gaussianUpperProb_sub_sSup_lt_gt_exp :
    Real.exp (-((-5 : ℝ) / 1) ^ 2 / 2) <
      gaussianUpperProb (Set.Icc (0 : ℝ) 10) 1
        {ω : ℝ | ω - sSup (Set.Icc (0 : ℝ) 10) < -5} := by
  have hsSup : sSup (Set.Icc (0 : ℝ) 10) = 10 := csSup_Icc (by norm_num)
  set A : Set ℝ := {ω : ℝ | ω < 5}
  set B : Set ℝ := {ω : ℝ | -5 < ω}
  have hAmeas : MeasurableSet A := measurableSet_Iio
  have hset : {ω : ℝ | ω - 10 < -5} = A := by
    ext ω
    simp only [A, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hsSup, hset]
  set P₀ : Measure ℝ := gaussianMeasure 0 1
  have hP₀mem : P₀ ∈ gaussianCredalSet (Set.Icc (0 : ℝ) 10) 1 :=
    mem_gaussianCredalSet_iff.mpr ⟨0, by norm_num, rfl⟩
  have hmap : P₀.map (fun x : ℝ ↦ -x) = P₀ := by
    dsimp only [P₀]
    rw [gaussianMeasure_def, gaussianReal_map_neg, neg_zero]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' A = B := by
    ext ω
    simp only [A, B, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hBA : P₀.real B = P₀.real A := by
    have hmeas : P₀ B = P₀ A := by
      rw [← hpre, ← Measure.map_apply (f := fun x : ℝ ↦ -x) measurable_neg hAmeas, hmap]
    simp only [Measure.real, hmeas]
  have hcov : (Set.univ : Set ℝ) ⊆ A ∪ B := by
    intro ω _
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    rcases lt_or_ge ω 5 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hhalf : (1 / 2 : ℝ) ≤ P₀.real A := by
    have huniv : (1 : ℝ) ≤ P₀.real A + P₀.real B := by
      calc (1 : ℝ)
          = P₀.real Set.univ := probReal_univ.symm
        _ ≤ P₀.real (A ∪ B) := measureReal_mono hcov
        _ ≤ P₀.real A + P₀.real B := measureReal_union_le A B
    linarith [hBA]
  have hP₀_le : P₀.real A ≤ gaussianUpperProb (Set.Icc (0 : ℝ) 10) 1 A := by
    rw [gaussianUpperProb_apply]
    exact le_upperProb_of_mem (fun _ hQ ↦ isProbabilityMeasure_of_mem_gaussianCredalSet hQ)
      hP₀mem A
  have hexp_lt : Real.exp (-((-5 : ℝ) / 1) ^ 2 / 2) < 1 / 2 := by
    have hval : -((-5 : ℝ) / 1) ^ 2 / 2 = -(25 / 2 : ℝ) := by norm_num
    rw [hval, Real.exp_neg, one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    linarith [Real.add_one_le_exp (25 / 2 : ℝ)]
  exact hexp_lt.trans_le (hhalf.trans hP₀_le)

end Counterexamples

end Papers.arxiv_2602_18175
