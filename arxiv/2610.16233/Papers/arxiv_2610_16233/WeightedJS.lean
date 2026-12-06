module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Kernel.Mixture

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Prior-Weighted Jensen–Shannon Divergence, Binary Contraction, and the Sparse KL Limit

This module formalizes weighted Jensen–Shannon divergence $J_\rho(P, Q)$ (on the canonical convex
mixture `ProbabilityTheory.binaryMixtureMeasure` $M_\rho = \rho P + (1 - \rho) Q$), clamped
Bernoulli measures, scalar binary weighted Jensen–Shannon divergence $d_{\mathrm{JS},\rho}(a, b)$,
binary randomization contraction, and the sparse-limit convergence
$J_\rho(P, Q) / \rho \to D_{\mathrm{KL}}(P \Vert Q)$ and
$D_{\mathrm{KL}}(M_\rho \Vert Q) / \rho \to 0$ as $\rho \downarrow 0$ for *Learning Rules,
Memorizing Facts: An Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.weightedJSDiv`, `Papers.arxiv_2610_16233.weightedJSDivReal`,
  `Papers.arxiv_2610_16233.probTVDist`:
  weighted Jensen–Shannon divergence on `ProbabilityTheory.binaryMixtureMeasure`, finiteness,
  binary-entropy upper bound and mutual-singularity attainment, data-processing inequalities, and
  weighted Pinsker bounds.
* `Papers.arxiv_2610_16233.bernoulliProb`, `Papers.arxiv_2610_16233.binaryWeightedJSDiv`:
  clamped Bernoulli probability measure on `Bool`, scalar binary weighted Jensen–Shannon divergence,
  binary-entropy closed form, binary Pinsker bound, one-sided Bernoulli KL lower bound, event
  contraction, and binary randomization contraction.
* `Papers.arxiv_2610_16233.tendsto_weightedJSDiv_div_ofReal`,
  `Papers.arxiv_2610_16233.tendsto_weightedJSDivReal_div`,
  `Papers.arxiv_2610_16233.tendsto_toReal_klDiv_binaryMixtureMeasure_div`:
  sparse-limit convergence $J_\rho(P, Q) / \rho \to D_{\mathrm{KL}}(P \Vert Q)$ (in `ℝ≥0∞` covering
  both finite and `∞` KL divergence, and in `ℝ` when `klDiv P Q ≠ ∞`) and
  $D_{\mathrm{KL}}(M_\rho \Vert Q) / \rho \to 0$ as $\rho \downarrow 0$.

## Source correspondence

* `Preliminaries.tex` (Section 2): `weightedJSDiv`,
  `weightedJSDivReal`, `weightedJSDiv_eq_zero_iff`, `weightedJSDivReal_le_binEntropy`,
  `weightedJSDivReal_eq_binEntropy_of_mutuallySingular`.
* `CMI_framework.tex` and
  `Appendix.tex` (Lines 294–352):
  `tendsto_weightedJSDiv_div_ofReal`, `tendsto_weightedJSDivReal_div`,
  `tendsto_toReal_klDiv_binaryMixtureMeasure_div`.
* `Appendix.tex` (Lines 63–77, 127–128, 163–174, 191–206):
  `binaryWeightedJSDiv`, `two_mul_measureReal_sub_sq_le_weightedJSDivReal`,
  `half_mul_tvDist_sq_le_weightedJSDivReal`, `two_mul_probTVDist_sq_le_weightedJSDivReal`,
  `binaryWeightedJSDiv_integral_le_weightedJSDivReal`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Weighted Jensen–Shannon divergence -/

section WeightedJS

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma binaryMixtureMeasure_real_apply {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (s : Set α) :
    (binaryMixtureMeasure ρ P Q).real s = ρ * P.real s + (1 - ρ) * Q.real s := by
  have h1 := ENNReal.mul_ne_top (a := ENNReal.ofReal ρ) ENNReal.ofReal_ne_top (measure_ne_top P s)
  have h2 := ENNReal.mul_ne_top (a := ENNReal.ofReal (1 - ρ))
    ENNReal.ofReal_ne_top (measure_ne_top Q s)
  rw [Measure.real, binaryMixtureMeasure_apply, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hρ.2),
    Measure.real, Measure.real]

@[local simp]
private lemma binaryMixtureMeasure_zero (P Q : Measure α) : binaryMixtureMeasure 0 P Q = Q := by
  simp [binaryMixtureMeasure_def]

@[local simp]
private lemma binaryMixtureMeasure_one (P Q : Measure α) : binaryMixtureMeasure 1 P Q = P := by
  simp [binaryMixtureMeasure_def]

private lemma binaryMixtureMeasure_self {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (P : Measure α) :
    binaryMixtureMeasure ρ P P = P := by
  rw [binaryMixtureMeasure_def, ← add_smul, ← ENNReal.ofReal_add hρ.1 (sub_nonneg.mpr hρ.2),
    add_sub_cancel, ENNReal.ofReal_one, one_smul]

private lemma binaryMixtureMeasure_one_sub (ρ : ℝ) (P Q : Measure α) :
    binaryMixtureMeasure (1 - ρ) P Q = binaryMixtureMeasure ρ Q P := by
  rw [binaryMixtureMeasure_def, binaryMixtureMeasure_def, sub_sub_cancel, add_comm]

local instance instIsFiniteMeasureBinaryMixtureMeasure (ρ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : IsFiniteMeasure (binaryMixtureMeasure ρ P Q) where
  measure_univ_lt_top := by
    rw [binaryMixtureMeasure_apply]; exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)⟩

private lemma isProbabilityMeasure_binaryMixtureMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (binaryMixtureMeasure ρ P Q) where
  measure_univ := by
    rw [binaryMixtureMeasure_apply, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hρ.1 (sub_nonneg.mpr hρ.2), add_sub_cancel, ENNReal.ofReal_one]

private lemma absolutelyContinuous_binaryMixtureMeasure_left {ρ : ℝ} (hρ : 0 < ρ)
    (P Q : Measure α) :
    P ≪ binaryMixtureMeasure ρ P Q :=
  (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hρ).ne').trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      rw [binaryMixtureMeasure_def]; exact le_self_add)

private lemma absolutelyContinuous_binaryMixtureMeasure_right {ρ : ℝ} (hρ : ρ < 1)
    (P Q : Measure α) :
    Q ≪ binaryMixtureMeasure ρ P Q := by
  rw [← sub_sub_cancel 1 ρ, binaryMixtureMeasure_one_sub]
  exact absolutelyContinuous_binaryMixtureMeasure_left (sub_pos.mpr hρ) Q P

private lemma binaryMixtureMeasure_map (ρ : ℝ) (P Q : Measure α) {f : α → β} (hf : Measurable f) :
    (binaryMixtureMeasure ρ P Q).map f = binaryMixtureMeasure ρ (P.map f) (Q.map f) := by
  ext s hs; simp [Measure.map_apply hf hs, binaryMixtureMeasure_apply]

private lemma binaryMixtureMeasure_comp_right (ρ : ℝ) (P Q : Measure α) (κ : Kernel α β) :
    κ ∘ₘ binaryMixtureMeasure ρ P Q = binaryMixtureMeasure ρ (κ ∘ₘ P) (κ ∘ₘ Q) := by
  rw [binaryMixtureMeasure_def, binaryMixtureMeasure_def, Measure.comp_add, Measure.comp_smul,
    Measure.comp_smul]

private lemma rnDeriv_binaryMixtureMeasure_left_le (ρ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∀ᵐ x ∂binaryMixtureMeasure ρ P Q,
      P.rnDeriv (binaryMixtureMeasure ρ P Q) x ≤ (ENNReal.ofReal ρ)⁻¹ := by
  set M := binaryMixtureMeasure ρ P Q
  have hle : ENNReal.ofReal ρ • P ≤ M := fun s ↦ by
    change (ENNReal.ofReal ρ • P) s ≤ binaryMixtureMeasure ρ P Q s
    rw [binaryMixtureMeasure_def]
    exact le_self_add
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top P M (r := ENNReal.ofReal ρ)
      ENNReal.ofReal_ne_top, Measure.rnDeriv_le_one_of_le hle] with x hsmul h1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hsmul h1; rw [hsmul] at h1
  exact ENNReal.le_inv_iff_mul_le.mpr (by rwa [mul_comm])

private lemma toReal_rnDeriv_binaryMixtureMeasure_left_le {ρ : ℝ} (hρ : 0 < ρ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∀ᵐ x ∂binaryMixtureMeasure ρ P Q,
      (P.rnDeriv (binaryMixtureMeasure ρ P Q) x).toReal ≤ ρ⁻¹ := by
  filter_upwards [rnDeriv_binaryMixtureMeasure_left_le ρ P Q] with x hx
  exact (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hρ).ne') hx).trans_eq
    (by rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hρ.le])

/-- Prior-weighted Jensen–Shannon divergence in `ℝ≥0∞`:
$J_\rho(P, Q) = \rho D_{\mathrm{KL}}(P \Vert M_\rho) + (1 - \rho) D_{\mathrm{KL}}(Q \Vert M_\rho)$,
where $M_\rho = \rho P + (1 - \rho) Q$ is `ProbabilityTheory.binaryMixtureMeasure ρ P Q`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedJSDiv (ρ : ℝ) (P Q : Measure α) : ℝ≥0∞ :=
  ENNReal.ofReal ρ * klDiv P (binaryMixtureMeasure ρ P Q) +
    ENNReal.ofReal (1 - ρ) * klDiv Q (binaryMixtureMeasure ρ P Q)

/-- Definitional unfolding of `weightedJSDiv`. -/
theorem weightedJSDiv_def (ρ : ℝ) (P Q : Measure α) :
    weightedJSDiv ρ P Q = ENNReal.ofReal ρ * klDiv P (binaryMixtureMeasure ρ P Q) +
      ENNReal.ofReal (1 - ρ) * klDiv Q (binaryMixtureMeasure ρ P Q) := by rfl

/-- Real-valued prior-weighted Jensen–Shannon divergence `(weightedJSDiv ρ P Q).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedJSDivReal (ρ : ℝ) (P Q : Measure α) : ℝ := (weightedJSDiv ρ P Q).toReal

/-- Definitional unfolding of `weightedJSDivReal`. -/
theorem weightedJSDivReal_def (ρ : ℝ) (P Q : Measure α) :
    weightedJSDivReal ρ P Q = (weightedJSDiv ρ P Q).toReal := by rfl

/-- Nonnegativity of `weightedJSDivReal`. -/
theorem weightedJSDivReal_nonneg (ρ : ℝ) (P Q : Measure α) : 0 ≤ weightedJSDivReal ρ P Q :=
  ENNReal.toReal_nonneg

/-- At `ρ = 0` on `σ`-finite `Q`, `weightedJSDiv 0 P Q = 0`. -/
@[simp, grind =]
theorem weightedJSDiv_zero_left (P Q : Measure α) [SigmaFinite Q] : weightedJSDiv 0 P Q = 0 := by
  simp [weightedJSDiv_def]

/-- At `ρ = 1` on `σ`-finite `P`, `weightedJSDiv 1 P Q = 0`. -/
@[simp, grind =]
theorem weightedJSDiv_one_left (P Q : Measure α) [SigmaFinite P] : weightedJSDiv 1 P Q = 0 := by
  simp [weightedJSDiv_def]

/-- At `ρ = 0` on `σ`-finite `Q`, `weightedJSDivReal 0 P Q = 0`. -/
@[simp, grind =]
theorem weightedJSDivReal_zero_left (P Q : Measure α) [SigmaFinite Q] :
    weightedJSDivReal 0 P Q = 0 := by simp [weightedJSDivReal_def]

/-- At `ρ = 1` on `σ`-finite `P`, `weightedJSDivReal 1 P Q = 0`. -/
@[simp, grind =]
theorem weightedJSDivReal_one_left (P Q : Measure α) [SigmaFinite P] :
    weightedJSDivReal 1 P Q = 0 := by simp [weightedJSDivReal_def]

/-- Symmetry of `weightedJSDiv` under `(ρ, P, Q) ↦ (1 - ρ, Q, P)`. -/
theorem weightedJSDiv_one_sub (ρ : ℝ) (P Q : Measure α) :
    weightedJSDiv (1 - ρ) Q P = weightedJSDiv ρ P Q := by
  rw [weightedJSDiv_def, weightedJSDiv_def, binaryMixtureMeasure_one_sub, sub_sub_cancel, add_comm]

/-- Symmetry of `weightedJSDivReal` under `(ρ, P, Q) ↦ (1 - ρ, Q, P)`. -/
theorem weightedJSDivReal_one_sub (ρ : ℝ) (P Q : Measure α) :
    weightedJSDivReal (1 - ρ) Q P = weightedJSDivReal ρ P Q := by
  rw [weightedJSDivReal_def, weightedJSDivReal_def, weightedJSDiv_one_sub]

/-- Self-divergence vanishes for `ρ ∈ Set.Icc 0 1` and `σ`-finite `P`. -/
@[simp, grind =]
theorem weightedJSDiv_self {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (P : Measure α) [SigmaFinite P] :
    weightedJSDiv ρ P P = 0 := by simp [weightedJSDiv_def, binaryMixtureMeasure_self hρ]

/-- Real-valued self-divergence vanishes for `ρ ∈ Set.Icc 0 1` and `σ`-finite `P`. -/
@[simp, grind =]
theorem weightedJSDivReal_self {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (P : Measure α) [SigmaFinite P] :
    weightedJSDivReal ρ P P = 0 := by simp [weightedJSDivReal_def, hρ]

private lemma binEntropy_eq_neg_mul_log_sub (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

private lemma klDiv_binaryMixtureMeasure_left_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P (binaryMixtureMeasure ρ P Q) ≤ ENNReal.ofReal (-Real.log ρ) := by
  have : IsProbabilityMeasure (binaryMixtureMeasure ρ P Q) :=
    isProbabilityMeasure_binaryMixtureMeasure ⟨hρ0.le, hρ1⟩ P Q
  set M := binaryMixtureMeasure ρ P Q
  have hac : P ≪ M := absolutelyContinuous_binaryMixtureMeasure_left hρ0 P Q
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hpt : ∀ᵐ x ∂M, klFun (P.rnDeriv M x).toReal ≤
      (P.rnDeriv M x).toReal * (-Real.log ρ) + 1 - (P.rnDeriv M x).toReal := by
    filter_upwards [toReal_rnDeriv_binaryMixtureMeasure_left_le hρ0 P Q] with x hx
    set u := (P.rnDeriv M x).toReal
    have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
    rw [klFun_apply]
    rcases hu0.eq_or_lt with h0 | hu_pos
    · simp [← h0]
    · have hlog : Real.log u ≤ -Real.log ρ := by
        rw [← Real.log_inv]; exact Real.log_le_log hu_pos hx
      nlinarith
  have hint_u : Integrable (fun x ↦ (P.rnDeriv M x).toReal) M := Measure.integrable_toReal_rnDeriv
  have hint_1 : Integrable (fun x ↦ (P.rnDeriv M x).toReal * (-Real.log ρ) + 1) M :=
    (hint_u.mul_const (-Real.log ρ)).add (integrable_const 1)
  have hint_rhs : Integrable
      (fun x ↦ (P.rnDeriv M x).toReal * (-Real.log ρ) + 1 - (P.rnDeriv M x).toReal) M :=
    hint_1.sub hint_u
  have hnn_rhs : ∀ᵐ x ∂M,
      0 ≤ (P.rnDeriv M x).toReal * (-Real.log ρ) + 1 - (P.rnDeriv M x).toReal :=
    hpt.mono fun x hx ↦ (klFun_nonneg ENNReal.toReal_nonneg).trans hx
  refine (lintegral_mono_ae (hpt.mono fun _ ↦ ENNReal.ofReal_le_ofReal)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_sub hint_1 hint_u,
    integral_add (hint_u.mul_const (-Real.log ρ)) (integrable_const 1),
    integral_mul_const, Measure.integral_toReal_rnDeriv hac, probReal_univ, integral_const,
    probReal_univ, smul_eq_mul]
  linarith

private lemma klDiv_binaryMixtureMeasure_right_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv Q (binaryMixtureMeasure ρ P Q) ≤ ENNReal.ofReal (-Real.log (1 - ρ)) := by
  rw [← sub_sub_cancel 1 ρ, binaryMixtureMeasure_one_sub]
  simpa only [sub_sub_cancel] using
    klDiv_binaryMixtureMeasure_left_le (sub_pos.mpr hρ1) (by linarith) Q P

private lemma klDiv_binaryMixtureMeasure_left_ne_top {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P (binaryMixtureMeasure ρ P Q) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_binaryMixtureMeasure_left_le hρ0 hρ1 P Q)

private lemma klDiv_binaryMixtureMeasure_right_ne_top {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv Q (binaryMixtureMeasure ρ P Q) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_binaryMixtureMeasure_right_le hρ0 hρ1 P Q)

/-- Binary-entropy upper bound in `ℝ≥0∞`: for `ρ ∈ Set.Icc 0 1` and probability measures `P, Q`,
`weightedJSDiv ρ P Q ≤ ENNReal.ofReal (Real.binEntropy ρ)`. -/
theorem weightedJSDiv_le_ofReal_binEntropy {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDiv ρ P Q ≤ ENNReal.ofReal (Real.binEntropy ρ) := by
  rcases hρ.1.eq_or_lt with rfl | hρ0; · simp
  rcases hρ.2.eq_or_lt with rfl | hρ1; · simp
  have hlogρ : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ0.le hρ1.le)
  have hlog1ρ : 0 ≤ -Real.log (1 - ρ) :=
    neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hρ1).le (by linarith))
  calc weightedJSDiv ρ P Q
      ≤ ENNReal.ofReal ρ * ENNReal.ofReal (-Real.log ρ) +
          ENNReal.ofReal (1 - ρ) * ENNReal.ofReal (-Real.log (1 - ρ)) := by
        rw [weightedJSDiv_def]; gcongr
        · exact klDiv_binaryMixtureMeasure_left_le hρ0 hρ1.le P Q
        · exact klDiv_binaryMixtureMeasure_right_le hρ0.le hρ1 P Q
    _ = ENNReal.ofReal (Real.binEntropy ρ) := by
        rw [← ENNReal.ofReal_mul hρ0.le, ← ENNReal.ofReal_mul (sub_pos.mpr hρ1).le,
          ← ENNReal.ofReal_add (mul_nonneg hρ0.le hlogρ) (mul_nonneg (sub_pos.mpr hρ1).le hlog1ρ)]
        congr 1; rw [binEntropy_eq_neg_mul_log_sub]; ring

/-- Universal finiteness of `weightedJSDiv` for `ρ ∈ Set.Icc 0 1` and probability measures. -/
theorem weightedJSDiv_ne_top {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDiv ρ P Q ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (weightedJSDiv_le_ofReal_binEntropy hρ P Q)

/-- Exact real-valued decomposition of `weightedJSDivReal` for `ρ ∈ Set.Icc 0 1`. -/
theorem toReal_weightedJSDiv_eq {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDivReal ρ P Q =
      ρ * (klDiv P (binaryMixtureMeasure ρ P Q)).toReal +
        (1 - ρ) * (klDiv Q (binaryMixtureMeasure ρ P Q)).toReal := by
  rcases hρ.1.eq_or_lt with rfl | hρ0; · simp [weightedJSDivReal_def]
  rcases hρ.2.eq_or_lt with rfl | hρ1; · simp [weightedJSDivReal_def]
  have h1 : ENNReal.ofReal ρ * klDiv P (binaryMixtureMeasure ρ P Q) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_binaryMixtureMeasure_left_ne_top hρ0 hρ1.le P Q)
  have h2 : ENNReal.ofReal (1 - ρ) * klDiv Q (binaryMixtureMeasure ρ P Q) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_binaryMixtureMeasure_right_ne_top hρ0.le hρ1 P Q)
  rw [weightedJSDivReal_def, weightedJSDiv_def, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0.le, ENNReal.toReal_ofReal (sub_pos.mpr hρ1).le]

/-- `ENNReal.ofReal (weightedJSDivReal ρ P Q)` recovers `weightedJSDiv ρ P Q` for `ρ ∈ Set.Icc 0 1`.
-/
theorem ofReal_weightedJSDivReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (weightedJSDivReal ρ P Q) = weightedJSDiv ρ P Q :=
  ENNReal.ofReal_toReal (weightedJSDiv_ne_top hρ P Q)

/-- Binary-entropy upper bound on `weightedJSDivReal` for `ρ ∈ Set.Icc 0 1`. -/
theorem weightedJSDivReal_le_binEntropy {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDivReal ρ P Q ≤ Real.binEntropy ρ := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedJSDiv_le_ofReal_binEntropy hρ P Q)
  rwa [ENNReal.toReal_ofReal (Real.binEntropy_nonneg hρ.1 hρ.2), ← weightedJSDivReal_def] at h

/-- Strict-interior Gibbs characterization: for `ρ ∈ Set.Ioo 0 1` and probability measures `P, Q`,
`weightedJSDiv ρ P Q = 0 ↔ P = Q`. -/
theorem weightedJSDiv_eq_zero_iff {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDiv ρ P Q = 0 ↔ P = Q := by
  have : IsProbabilityMeasure (binaryMixtureMeasure ρ P Q) :=
    isProbabilityMeasure_binaryMixtureMeasure ⟨hρ.1.le, hρ.2.le⟩ P Q
  have hρ_ne : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ.1).ne'
  have h1ρ_ne : ENNReal.ofReal (1 - ρ) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ.2)).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedJSDiv_self ⟨hρ.1.le, hρ.2.le⟩ P⟩
  rw [weightedJSDiv_def, add_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right hρ_ne, or_iff_right h1ρ_ne, klDiv_eq_zero_iff, klDiv_eq_zero_iff] at h
  exact h.1.trans h.2.symm

/-- Real-valued strict-interior Gibbs characterization for `ρ ∈ Set.Ioo 0 1`. -/
theorem weightedJSDivReal_eq_zero_iff {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDivReal ρ P Q = 0 ↔ P = Q := by
  rw [weightedJSDivReal_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (weightedJSDiv_ne_top ⟨hρ.1.le, hρ.2.le⟩ P Q), weightedJSDiv_eq_zero_iff hρ]

/-- When `P` and `Q` are mutually singular probability measures and `ρ ∈ Set.Icc 0 1`, the weighted
Jensen–Shannon divergence attains its maximum `Real.binEntropy ρ`. -/
theorem weightedJSDivReal_eq_binEntropy_of_mutuallySingular {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hms : Measure.MutuallySingular P Q) :
    weightedJSDivReal ρ P Q = Real.binEntropy ρ := by
  rcases hρ.1.eq_or_lt with rfl | hρ0; · simp
  rcases hρ.2.eq_or_lt with rfl | hρ1; · simp
  rcases hms with ⟨s, hs, hPs0, hQs0⟩
  set M := binaryMixtureMeasure ρ P Q
  have : IsProbabilityMeasure M := isProbabilityMeasure_binaryMixtureMeasure hρ P Q
  have hkl_part {R : Measure α} [IsProbabilityMeasure R] {r : ℝ} {t : Set α}
      (hr : 0 < r) (ht : MeasurableSet t) (hR_ac : R ≪ M)
      (hRt : R t = 1) (hMt : M t = ENNReal.ofReal r * R t)
      (hM_eq : M.withDensity (t.indicator (fun _ ↦ (ENNReal.ofReal r)⁻¹)) = R) :
      (klDiv R M).toReal = -Real.log r := by
    classical
    have hrn : R.rnDeriv M =ᵐ[M] t.indicator (fun _ ↦ (ENNReal.ofReal r)⁻¹) := by
      rw [← hM_eq]; exact Measure.rnDeriv_withDensity M (measurable_const.indicator ht)
    rw [toReal_klDiv_eq_integral_klFun hR_ac]
    have hae : (fun x ↦ klFun (R.rnDeriv M x).toReal) =ᵐ[M]
        fun x ↦ 1 + t.indicator (fun _ ↦ klFun (r⁻¹) - 1) x := by
      filter_upwards [hrn] with x hx
      rw [hx]; by_cases hxt : x ∈ t
      · simp [hxt, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
      · simp [hxt, klFun_zero]
    rw [integral_congr_ae hae,
      integral_add (integrable_const 1) ((integrable_const _).indicator ht),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_indicator_const _ ht,
      smul_eq_mul]
    have hM_real : M.real t = r := by
      rw [Measure.real, hMt, hRt, mul_one, ENNReal.toReal_ofReal hr.le]
    rw [hM_real, klFun_apply, Real.log_inv]; field_simp [hr.ne']; ring
  have hPs_compl : P sᶜ = 1 := by
    have h := prob_add_prob_compl (μ := P) hs; rwa [hPs0, zero_add] at h
  have hQs : Q s = 1 := by
    have h := prob_add_prob_compl (μ := Q) hs; rwa [hQs0, add_zero] at h
  classical
  have hP_eq : M.withDensity (sᶜ.indicator (fun _ ↦ (ENNReal.ofReal ρ)⁻¹)) = P := by
    ext t ht
    rw [withDensity_apply _ ht, lintegral_indicator hs.compl, setLIntegral_const,
      Measure.restrict_apply hs.compl, inter_comm, binaryMixtureMeasure_apply,
      measure_mono_null inter_subset_right hQs0, mul_zero, add_zero]
    have hsplit := measure_inter_add_sdiff (μ := P) t hs
    rw [measure_mono_null inter_subset_right hPs0, zero_add, Set.sdiff_eq] at hsplit
    rw [hsplit, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hρ0).ne' ENNReal.ofReal_ne_top, one_mul]
  have hQ_eq : M.withDensity (s.indicator (fun _ ↦ (ENNReal.ofReal (1 - ρ))⁻¹)) = Q := by
    ext t ht
    rw [withDensity_apply _ ht, lintegral_indicator hs, setLIntegral_const,
      Measure.restrict_apply hs, inter_comm, binaryMixtureMeasure_apply,
      measure_mono_null inter_subset_right hPs0, mul_zero, zero_add]
    have hsplit := measure_inter_add_sdiff (μ := Q) t hs.compl
    rw [measure_mono_null inter_subset_right hQs0, zero_add, Set.sdiff_eq, compl_compl] at hsplit
    rw [hsplit, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ1)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hklP := hkl_part hρ0 hs.compl
    (absolutelyContinuous_binaryMixtureMeasure_left hρ0 P Q) hPs_compl
    (by simp [M, binaryMixtureMeasure_apply, hQs0]) hP_eq
  have hklQ := hkl_part (sub_pos.mpr hρ1) hs
    (absolutelyContinuous_binaryMixtureMeasure_right hρ1 P Q) hQs
    (by simp [M, binaryMixtureMeasure_apply, hPs0]) hQ_eq
  rw [toReal_weightedJSDiv_eq hρ P Q, hklP, hklQ, binEntropy_eq_neg_mul_log_sub]; ring

/-- Data-processing inequality for `weightedJSDiv` along measurable maps. -/
theorem weightedJSDiv_map_le (ρ : ℝ) (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : α → β} (hf : Measurable f) :
    weightedJSDiv ρ (P.map f) (Q.map f) ≤ weightedJSDiv ρ P Q := by
  rw [weightedJSDiv_def, weightedJSDiv_def, ← binaryMixtureMeasure_map ρ P Q hf]
  gcongr <;> exact klDiv_map_le _ _ hf

/-- Data-processing inequality for `weightedJSDivReal` along measurable maps (`ρ ∈ Set.Icc 0 1`). -/
theorem weightedJSDivReal_map_le {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → β} (hf : Measurable f) :
    weightedJSDivReal ρ (P.map f) (Q.map f) ≤ weightedJSDivReal ρ P Q :=
  ENNReal.toReal_mono (weightedJSDiv_ne_top hρ P Q) (weightedJSDiv_map_le ρ P Q hf)

/-- Data-processing inequality for `weightedJSDiv` along Markov kernels. -/
theorem weightedJSDiv_comp_right_le (ρ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (κ : Kernel α β) [IsMarkovKernel κ] :
    weightedJSDiv ρ (κ ∘ₘ P) (κ ∘ₘ Q) ≤ weightedJSDiv ρ P Q := by
  rw [weightedJSDiv_def, weightedJSDiv_def, ← binaryMixtureMeasure_comp_right ρ P Q κ]
  gcongr <;> exact klDiv_comp_right_le _ _ κ

/-- Data-processing inequality for `weightedJSDivReal` along Markov kernels (`ρ ∈ Set.Icc 0 1`). -/
theorem weightedJSDivReal_comp_right_le {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    weightedJSDivReal ρ (κ ∘ₘ P) (κ ∘ₘ Q) ≤ weightedJSDivReal ρ P Q :=
  ENNReal.toReal_mono (weightedJSDiv_ne_top hρ P Q) (weightedJSDiv_comp_right_le ρ P Q κ)

/-- **Weighted Pinsker inequality for events**: for `ρ ∈ Set.Icc 0 1`, probability measures `P, Q`,
and any measurable event `s`,
`2 * ρ * (1 - ρ) * (P.real s - Q.real s) ^ 2 ≤ weightedJSDivReal ρ P Q`. -/
theorem two_mul_measureReal_sub_sq_le_weightedJSDivReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set α} (hs : MeasurableSet s) :
    2 * ρ * (1 - ρ) * (P.real s - Q.real s) ^ 2 ≤ weightedJSDivReal ρ P Q := by
  rcases hρ.1.eq_or_lt with rfl | hρ0; · simp
  rcases hρ.2.eq_or_lt with rfl | hρ1; · simp
  set M := binaryMixtureMeasure ρ P Q
  have : IsProbabilityMeasure M := isProbabilityMeasure_binaryMixtureMeasure hρ P Q
  have hp1 := (ENNReal.ofReal_le_iff_le_toReal
    (klDiv_binaryMixtureMeasure_left_ne_top hρ0 hρ1.le P Q)).mp
    (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := P) (ν := M) hs)
  have hp2 := (ENNReal.ofReal_le_iff_le_toReal
    (klDiv_binaryMixtureMeasure_right_ne_top hρ0.le hρ1 P Q)).mp
    (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := Q) (ν := M) hs)
  rw [show P.real s - M.real s = (1 - ρ) * (P.real s - Q.real s) by
    rw [binaryMixtureMeasure_real_apply hρ P Q s]; ring] at hp1
  rw [show Q.real s - M.real s = -ρ * (P.real s - Q.real s) by
    rw [binaryMixtureMeasure_real_apply hρ P Q s]; ring] at hp2
  rw [toReal_weightedJSDiv_eq hρ P Q]
  have hmul1 := mul_le_mul_of_nonneg_left hp1 hρ0.le
  have hmul2 := mul_le_mul_of_nonneg_left hp2 (sub_pos.mpr hρ1).le
  linarith [show ρ * (2 * ((1 - ρ) * (P.real s - Q.real s)) ^ 2) +
      (1 - ρ) * (2 * (-ρ * (P.real s - Q.real s)) ^ 2) =
      2 * ρ * (1 - ρ) * (P.real s - Q.real s) ^ 2 by ring]

/-- **Weighted Pinsker inequality in Mathlib's `[0, 2]` total-variation normalization**:
`2⁻¹ * ρ * (1 - ρ) * tvDist P Q ^ 2 ≤ weightedJSDivReal ρ P Q`. -/
theorem half_mul_tvDist_sq_le_weightedJSDivReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    2⁻¹ * ρ * (1 - ρ) * tvDist P Q ^ 2 ≤ weightedJSDivReal ρ P Q := by
  have hC_nn : 0 ≤ weightedJSDivReal ρ P Q := weightedJSDivReal_nonneg ρ P Q
  rcases hρ.1.eq_or_lt with rfl | hρ0; · simp
  rcases hρ.2.eq_or_lt with rfl | hρ1; · simp
  have h2ρ_pos : 0 < 2 * ρ * (1 - ρ) := by positivity
  set c : ℝ := Real.sqrt (weightedJSDivReal ρ P Q / (2 * ρ * (1 - ρ)))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hetv : etvDist P Q ≤ 2 * ENNReal.ofReal c := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A hA
    by_cases hle : Q A ≤ P A
    · have hsub_nn : 0 ≤ P.real A - Q.real A :=
        sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top P A) hle)
      have hsq : (P.real A - Q.real A) ^ 2 ≤ weightedJSDivReal ρ P Q / (2 * ρ * (1 - ρ)) :=
        (le_div_iff₀' h2ρ_pos).mpr (two_mul_measureReal_sub_sq_le_weightedJSDivReal hρ P Q hA)
      have hdiff_le : P.real A - Q.real A ≤ c := by
        rw [← Real.sqrt_sq hsub_nn]; exact Real.sqrt_le_sqrt hsq
      rw [← ofReal_measureReal (μ := P) (s := A), ← ofReal_measureReal (μ := Q) (s := A),
        ← ENNReal.ofReal_add measureReal_nonneg hc_nn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact (le_of_not_ge hle).trans le_self_add
  have htv : tvDist P Q ≤ 2 * c := by
    simpa only [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc_nn]
      using ENNReal.toReal_mono (by finiteness) hetv
  have hc_sq : c ^ 2 = weightedJSDivReal ρ P Q / (2 * ρ * (1 - ρ)) :=
    Real.sq_sqrt (div_nonneg hC_nn h2ρ_pos.le)
  calc 2⁻¹ * ρ * (1 - ρ) * tvDist P Q ^ 2
      ≤ 2⁻¹ * ρ * (1 - ρ) * (2 * c) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tvDist_nonneg htv 2) (by positivity)
    _ = 2 * ρ * (1 - ρ) * c ^ 2 := by ring
    _ = weightedJSDivReal ρ P Q := by rw [hc_sq]; field_simp [h2ρ_pos.ne']

/-- Paper-convention `[0, 1]` total variation distance $\mathrm{TV}(P, Q) = \frac{1}{2}
\mathrm{tvDist}(P, Q) = \sup_A |P(A) - Q(A)|$. -/
@[nolint defsWithUnderscore]
noncomputable def probTVDist (P Q : Measure α) : ℝ := 2⁻¹ * tvDist P Q

/-- Definitional unfolding of `probTVDist`. -/
theorem probTVDist_def (P Q : Measure α) : probTVDist P Q = 2⁻¹ * tvDist P Q := by rfl

/-- **Weighted Pinsker inequality in `[0, 1]` total-variation convention**:
`2 * ρ * (1 - ρ) * probTVDist P Q ^ 2 ≤ weightedJSDivReal ρ P Q`. -/
theorem two_mul_probTVDist_sq_le_weightedJSDivReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    2 * ρ * (1 - ρ) * probTVDist P Q ^ 2 ≤ weightedJSDivReal ρ P Q := by
  refine (le_of_eq ?_).trans (half_mul_tvDist_sq_le_weightedJSDivReal hρ P Q)
  rw [probTVDist_def]; ring

end WeightedJS

/-! ### 2. Bernoulli probability measures and binary weighted Jensen–Shannon divergence -/

section BinaryWeightedJS

/-- Clamped Bernoulli probability measure on `Bool` assigning mass `min 1 (max 0 p)` to `true` and
`1 - min 1 (max 0 p)` to `false`. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliProb (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (min 1 (max 0 p)) • Measure.dirac true +
    ENNReal.ofReal (1 - min 1 (max 0 p)) • Measure.dirac false

/-- Definitional unfolding of `bernoulliProb`. -/
theorem bernoulliProb_def (p : ℝ) :
    bernoulliProb p =
      ENNReal.ofReal (min 1 (max 0 p)) • Measure.dirac true +
        ENNReal.ofReal (1 - min 1 (max 0 p)) • Measure.dirac false := by rfl

private lemma clamp01_mem_Icc (p : ℝ) : min 1 (max 0 p) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left 0 p), min_le_left 1 _⟩

private lemma clamp01_eq_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    min 1 (max 0 p) = p := by rw [max_eq_right hp.1, min_eq_right hp.2]

/-- `bernoulliProb p` is a probability measure for every `p : ℝ`. -/
instance isProbabilityMeasure_bernoulliProb (p : ℝ) : IsProbabilityMeasure (bernoulliProb p) := by
  rw [bernoulliProb_def, ← binaryMixtureMeasure_def]
  exact isProbabilityMeasure_binaryMixtureMeasure (clamp01_mem_Icc p)
    (Measure.dirac true) (Measure.dirac false)

/-- Bridge from `bernoulliProb` to `ProbabilityTheory.bernoulliMeasure` for `p : unitInterval`. -/
theorem bernoulliProb_eq_bernoulliMeasure (p : unitInterval) :
    bernoulliProb (p : ℝ) = bernoulliMeasure true false p := by
  rw [bernoulliProb_def, clamp01_eq_of_mem_Icc ⟨p.2.1, p.2.2⟩, bernoulliMeasure_def]
  have h1 : ENNReal.ofReal (p : ℝ) = (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
  have h2 : ENNReal.ofReal (1 - (p : ℝ)) =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl
  rw [h1, h2, ENNReal.smul_def, ENNReal.smul_def, Measure.coe_nnreal_smul,
    Measure.coe_nnreal_smul]

/-- At `p = 0`, `bernoulliProb 0 = Measure.dirac false`. -/
@[simp, grind =]
theorem bernoulliProb_zero : bernoulliProb 0 = Measure.dirac false := by simp [bernoulliProb_def]

/-- At `p = 1`, `bernoulliProb 1 = Measure.dirac true`. -/
@[simp, grind =]
theorem bernoulliProb_one : bernoulliProb 1 = Measure.dirac true := by simp [bernoulliProb_def]

/-- Mass of `{true}` under `bernoulliProb p` for `p ∈ Set.Icc 0 1`. -/
@[simp, grind =]
theorem bernoulliProb_apply_true {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bernoulliProb p {true} = ENNReal.ofReal p := by
  simp [bernoulliProb_def, clamp01_eq_of_mem_Icc hp]

/-- Mass of `{false}` under `bernoulliProb p` for `p ∈ Set.Icc 0 1`. -/
@[simp, grind =]
theorem bernoulliProb_apply_false {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bernoulliProb p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliProb_def, clamp01_eq_of_mem_Icc hp]

/-- Real mass of `{true}` under `bernoulliProb p` for `p ∈ Set.Icc 0 1`. -/
@[simp, grind =]
theorem bernoulliProb_real_true {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p).real {true} = p := by
  rw [Measure.real, bernoulliProb_apply_true hp, ENNReal.toReal_ofReal hp.1]

/-- Real mass of `{false}` under `bernoulliProb p` for `p ∈ Set.Icc 0 1`. -/
@[simp, grind =]
theorem bernoulliProb_real_false {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p).real {false} = 1 - p := by
  rw [Measure.real, bernoulliProb_apply_false hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Characterization of any probability measure on `Bool` as `bernoulliProb (μ.real {true})`. -/
theorem measure_bool_eq_bernoulliProb (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ = bernoulliProb (μ.real {true}) := by
  have hp : μ.real {true} ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsum : μ.real {true} + μ.real {false} = 1 := by
    have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    have h := probReal_univ (μ := μ)
    rwa [huniv, measureReal_union (by simp) (measurableSet_singleton false)] at h
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases b
  · rw [bernoulliProb_apply_false hp, show 1 - μ.real {true} = μ.real {false} by linarith,
      ofReal_measureReal]
  · rw [bernoulliProb_apply_true hp, ofReal_measureReal]

/-- Convex mixture of two Bernoulli probability measures for `ρ, a, b ∈ Set.Icc 0 1`. -/
theorem binaryMixtureMeasure_bernoulliProb {ρ a b : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    binaryMixtureMeasure ρ (bernoulliProb a) (bernoulliProb b) =
      bernoulliProb (ρ * a + (1 - ρ) * b) := by
  have : IsProbabilityMeasure (binaryMixtureMeasure ρ (bernoulliProb a) (bernoulliProb b)) :=
    isProbabilityMeasure_binaryMixtureMeasure hρ _ _
  rw [measure_bool_eq_bernoulliProb (binaryMixtureMeasure ρ (bernoulliProb a) (bernoulliProb b)),
    binaryMixtureMeasure_real_apply hρ, bernoulliProb_real_true ha, bernoulliProb_real_true hb]

/-- Closed-form KL divergence between Bernoulli probability measures when `q ∈ Set.Ioo 0 1`. -/
theorem klDiv_bernoulliProb_of_mem_Ioo {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    klDiv (bernoulliProb p) (bernoulliProb q) =
      ENNReal.ofReal (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) := by
  rw [bernoulliProb_eq_bernoulliMeasure ⟨p, hp⟩,
    bernoulliProb_eq_bernoulliMeasure ⟨q, hq.1.le, hq.2.le⟩, ← binaryKL_def]
  exact binaryKL_of_pos_of_lt_one ⟨p, hp⟩ hq.1 hq.2

/-- Scalar binary weighted Jensen–Shannon divergence
$d_{\mathrm{JS},\rho}(a, b) = J_\rho(\mathrm{Bern}(a), \mathrm{Bern}(b))$. -/
@[nolint defsWithUnderscore]
noncomputable def binaryWeightedJSDiv (ρ a b : ℝ) : ℝ :=
  weightedJSDivReal ρ (bernoulliProb a) (bernoulliProb b)

/-- Definitional unfolding of `binaryWeightedJSDiv`. -/
theorem binaryWeightedJSDiv_def (ρ a b : ℝ) :
    binaryWeightedJSDiv ρ a b = weightedJSDivReal ρ (bernoulliProb a) (bernoulliProb b) := by rfl

/-- `binaryWeightedJSDiv ρ a a = 0` for `ρ ∈ Set.Icc 0 1`. -/
@[simp, grind =]
theorem binaryWeightedJSDiv_self {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (a : ℝ) :
    binaryWeightedJSDiv ρ a a = 0 := weightedJSDivReal_self hρ (bernoulliProb a)

/-- Nonnegativity of `binaryWeightedJSDiv`. -/
theorem binaryWeightedJSDiv_nonneg (ρ a b : ℝ) : 0 ≤ binaryWeightedJSDiv ρ a b :=
  weightedJSDivReal_nonneg ρ (bernoulliProb a) (bernoulliProb b)

/-- Binary-entropy closed form for `binaryWeightedJSDiv`: for `ρ, a, b ∈ Set.Icc 0 1`,
`binaryWeightedJSDiv ρ a b = h(ρ a + (1 - ρ) b) - (ρ h(a) + (1 - ρ) h(b))`. -/
theorem binaryWeightedJSDiv_eq_binEntropy_sub {ρ a b : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    binaryWeightedJSDiv ρ a b =
      Real.binEntropy (ρ * a + (1 - ρ) * b) -
        (ρ * Real.binEntropy a + (1 - ρ) * Real.binEntropy b) := by
  rcases hρ.1.eq_or_lt with rfl | hρ0; · simp [binaryWeightedJSDiv_def]
  rcases hρ.2.eq_or_lt with rfl | hρ1; · simp [binaryWeightedJSDiv_def]
  set m := ρ * a + (1 - ρ) * b
  have hm_mem : m ∈ Set.Icc 0 1 :=
    ⟨add_nonneg (mul_nonneg hρ.1 ha.1) (mul_nonneg (sub_nonneg.mpr hρ.2) hb.1),
     by nlinarith [hρ.1, hρ.2, ha.2, hb.2]⟩
  rcases hm_mem.1.eq_or_lt with hm0 | hm_pos
  · have ha0 : a = 0 := by nlinarith [ha.1, hb.1, sub_pos.mpr hρ1]
    have hb0 : b = 0 := by nlinarith [ha.1, hb.1, sub_pos.mpr hρ1]
    subst ha0 hb0; simp [m, hρ]
  rcases hm_mem.2.eq_or_lt with hm1 | hm_lt1
  · have ha1 : a = 1 := by nlinarith [ha.2, hb.2, sub_pos.mpr hρ1]
    have hb1 : b = 1 := by nlinarith [ha.2, hb.2, sub_pos.mpr hρ1]
    subst ha1 hb1; rw [binaryWeightedJSDiv_self hρ 1, hm1, Real.binEntropy_one]; simp
  have hkl_toReal (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
      (klDiv (bernoulliProb p) (bernoulliProb m)).toReal =
        -Real.binEntropy p - p * Real.log m - (1 - p) * Real.log (1 - m) := by
    have hnn : 0 ≤ p * Real.log (p / m) + (1 - p) * Real.log ((1 - p) / (1 - m)) := by
      have hle := ofReal_two_mul_sq_sub_le_binaryKL ⟨p, hp⟩ ⟨m, hm_mem⟩
      rw [binaryKL_of_pos_of_lt_one ⟨p, hp⟩ hm_pos hm_lt1] at hle
      by_contra! hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      have hpm : p = m := by nlinarith [sq_nonneg (p - m)]
      subst hpm; simp [hm_pos.ne', (sub_pos.mpr hm_lt1).ne'] at hneg
    rw [klDiv_bernoulliProb_of_mem_Ioo hp ⟨hm_pos, hm_lt1⟩, ENNReal.toReal_ofReal hnn]
    have h1 : p * Real.log (p / m) = p * Real.log p - p * Real.log m := by
      rcases hp.1.eq_or_lt with rfl | hp0; · simp
      rw [Real.log_div hp0.ne' hm_pos.ne']; ring
    have h2 : (1 - p) * Real.log ((1 - p) / (1 - m)) =
        (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - m) := by
      rcases hp.2.eq_or_lt with rfl | hp1; · simp
      rw [Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hm_lt1).ne']; ring
    rw [h1, h2, binEntropy_eq_neg_mul_log_sub]; ring
  rw [binaryWeightedJSDiv_def, toReal_weightedJSDiv_eq hρ,
    binaryMixtureMeasure_bernoulliProb hρ ha hb,
    hkl_toReal a ha, hkl_toReal b hb, binEntropy_eq_neg_mul_log_sub m]
  dsimp [m]; ring

/-- Binary Pinsker inequality for `binaryWeightedJSDiv`: for `ρ, a, b ∈ Set.Icc 0 1`,
`2 * ρ * (1 - ρ) * (a - b) ^ 2 ≤ binaryWeightedJSDiv ρ a b`. -/
theorem two_mul_sq_sub_le_binaryWeightedJSDiv {ρ a b : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    2 * ρ * (1 - ρ) * (a - b) ^ 2 ≤ binaryWeightedJSDiv ρ a b := by
  have h := two_mul_measureReal_sub_sq_le_weightedJSDivReal hρ
    (bernoulliProb a) (bernoulliProb b) (measurableSet_singleton true)
  rwa [bernoulliProb_real_true ha, bernoulliProb_real_true hb, ← binaryWeightedJSDiv_def] at h

/-- One-sided Bernoulli KL lower bound: for `ρ, a, b ∈ Set.Icc 0 1`,
`ρ * (klDiv (bernoulliProb a) (bernoulliProb (ρ * a + (1 - ρ) * b))).toReal ≤
binaryWeightedJSDiv ρ a b`. -/
theorem mul_klDiv_bernoulliProb_le_binaryWeightedJSDiv {ρ a b : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    ρ * (klDiv (bernoulliProb a) (bernoulliProb (ρ * a + (1 - ρ) * b))).toReal ≤
      binaryWeightedJSDiv ρ a b := by
  rw [binaryWeightedJSDiv_def, toReal_weightedJSDiv_eq hρ,
    binaryMixtureMeasure_bernoulliProb hρ ha hb]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hρ.2) ENNReal.toReal_nonneg)

/-- Event data-processing contraction for `weightedJSDivReal`: for `ρ ∈ Set.Icc 0 1`, probability
measures `P, Q`, and measurable event `s`,
`binaryWeightedJSDiv ρ (P.real s) (Q.real s) ≤ weightedJSDivReal ρ P Q`. -/
theorem binaryWeightedJSDiv_measureReal_le {α : Type*} [MeasurableSpace α]
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : Set α} (hs : MeasurableSet s) :
    binaryWeightedJSDiv ρ (P.real s) (Q.real s) ≤ weightedJSDivReal ρ P Q := by
  let ind : α → ℕ := s.indicator (fun _ ↦ 1)
  let toBool : ℕ → Bool := (· == 1)
  let f : α → Bool := toBool ∘ ind
  have htoBool : Measurable toBool := fun _ _ ↦ trivial
  have hind : Measurable ind := measurable_const.indicator hs
  have hf : Measurable f := htoBool.comp hind
  have hmap (μ : Measure α) [IsProbabilityMeasure μ] : μ.map f = bernoulliProb (μ.real s) := by
    have : IsProbabilityMeasure (μ.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    rw [measure_bool_eq_bernoulliProb (μ.map f)]
    have hpre : f ⁻¹' ({true} : Set Bool) = s := by
      ext x; by_cases hx : x ∈ s <;> simp [f, ind, toBool, hx]
    rw [map_measureReal_apply hf (measurableSet_singleton true), hpre]
  rw [binaryWeightedJSDiv_def, ← hmap P, ← hmap Q]
  exact weightedJSDivReal_map_le hρ P Q hf

/-- Markov kernel `t ↦ bernoulliProb t` on `ℝ` realizing binary randomization. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliKernel : Kernel ℝ Bool where
  toFun := bernoulliProb
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hm1 : Measurable (fun x : ℝ ↦ min 1 (max 0 x)) :=
      measurable_const.min (measurable_const.max measurable_id)
    have htrue : Measurable (fun x : ℝ ↦ bernoulliProb x {true}) := by
      rw [show (fun x : ℝ ↦ bernoulliProb x {true}) =
        fun x ↦ ENNReal.ofReal (min 1 (max 0 x)) by ext x; simp [bernoulliProb_def]]
      exact ENNReal.measurable_ofReal.comp hm1
    have hfalse : Measurable (fun x : ℝ ↦ bernoulliProb x {false}) := by
      rw [show (fun x : ℝ ↦ bernoulliProb x {false}) =
        fun x ↦ ENNReal.ofReal (1 - min 1 (max 0 x)) by ext x; simp [bernoulliProb_def]]
      exact ENNReal.measurable_ofReal.comp (measurable_const.sub hm1)
    classical
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · rw [show s = Set.univ by ext b; cases b <;> simp [ht, hf],
        show (fun x : ℝ ↦ bernoulliProb x Set.univ) = fun _ ↦ 1 from funext fun _ ↦ measure_univ]
      exact measurable_const
    · rw [show s = {true} by ext b; cases b <;> simp [ht, hf]]; exact htrue
    · rw [show s = {false} by ext b; cases b <;> simp [ht, hf]]; exact hfalse
    · rw [show s = ∅ by ext b; cases b <;> simp [ht, hf],
        show (fun x : ℝ ↦ bernoulliProb x ∅) = fun _ ↦ 0 by ext x; simp]
      exact measurable_const

/-- Evaluation of `bernoulliKernel` at `t : ℝ`. -/
@[simp, grind =]
theorem bernoulliKernel_apply (t : ℝ) : bernoulliKernel t = bernoulliProb t := by
  change (Kernel.mk bernoulliProb _ : Kernel ℝ Bool) t = bernoulliProb t; rfl

/-- `bernoulliKernel` is a Markov kernel. -/
instance isMarkovKernel_bernoulliKernel : IsMarkovKernel bernoulliKernel :=
  ⟨fun t ↦ by rw [bernoulliKernel_apply]; infer_instance⟩

/-- Pushforward of a `[0, 1]`-supported probability measure `μ` on `ℝ` through `bernoulliKernel`
equals `bernoulliProb (∫ t, t ∂μ)`. -/
theorem bernoulliKernel_comp_eq_bernoulliProb {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliKernel ∘ₘ μ = bernoulliProb (∫ t, t ∂μ) := by
  rw [measure_bool_eq_bernoulliProb (bernoulliKernel ∘ₘ μ)]
  congr 1
  have hint : Integrable (fun t : ℝ ↦ t) μ := Integrable.of_mem_Icc 0 1 aemeasurable_id hμ
  rw [Measure.real, Measure.bind_apply (measurableSet_singleton true)
    (Kernel.aemeasurable bernoulliKernel)]
  have hae : (fun t : ℝ ↦ bernoulliKernel t {true}) =ᵐ[μ] fun t ↦ ENNReal.ofReal t := by
    filter_upwards [hμ] with t ht; rw [bernoulliKernel_apply, bernoulliProb_apply_true ht]
  have hnn : ∀ᵐ t ∂μ, 0 ≤ t := hμ.mono fun _ ht ↦ ht.1
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)

/-- **Binary randomization contraction**: for `ρ ∈ Set.Icc 0 1` and probability measures `P, Q` on
`ℝ` supported almost everywhere in `Set.Icc 0 1`,
`binaryWeightedJSDiv ρ (∫ t, t ∂P) (∫ t, t ∂Q) ≤ weightedJSDivReal ρ P Q`. -/
theorem binaryWeightedJSDiv_integral_le_weightedJSDivReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ t ∂P, t ∈ Set.Icc (0 : ℝ) 1) (hQ : ∀ᵐ t ∂Q, t ∈ Set.Icc (0 : ℝ) 1) :
    binaryWeightedJSDiv ρ (∫ t, t ∂P) (∫ t, t ∂Q) ≤ weightedJSDivReal ρ P Q := by
  rw [binaryWeightedJSDiv_def, ← bernoulliKernel_comp_eq_bernoulliProb hP,
    ← bernoulliKernel_comp_eq_bernoulliProb hQ]
  exact weightedJSDivReal_comp_right_le hρ P Q bernoulliKernel

end BinaryWeightedJS

/-! ### 3. Sparse KL limit of weighted Jensen–Shannon divergence -/

section SparseKLLimit

variable {α : Type*} [MeasurableSpace α]

/-- Non-asymptotic convexity sandwich: for `ρ ∈ Set.Icc 0 1` and probability measures `P, Q`,
`weightedJSDiv ρ P Q + klDiv (binaryMixtureMeasure ρ P Q) Q ≤ ENNReal.ofReal ρ * klDiv P Q`. -/
theorem weightedJSDiv_add_klDiv_binaryMixtureMeasure_le {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDiv ρ P Q + klDiv (binaryMixtureMeasure ρ P Q) Q ≤
      ENNReal.ofReal ρ * klDiv P Q := by
  rcases hρ.1.eq_or_lt with rfl | hρ0; · simp [binaryMixtureMeasure_zero]
  rcases hρ.2.eq_or_lt with rfl | hρ1; · simp [binaryMixtureMeasure_one]
  by_cases htop : klDiv P Q = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hρ0).ne']; exact le_top
  · set M := binaryMixtureMeasure ρ P Q
    have : IsProbabilityMeasure M := isProbabilityMeasure_binaryMixtureMeasure hρ P Q
    have hacPQ : P ≪ Q := (klDiv_ne_top_iff.mp htop).1
    have hacPM : P ≪ M := absolutelyContinuous_binaryMixtureMeasure_left hρ0 P Q
    have hacQM : Q ≪ M := absolutelyContinuous_binaryMixtureMeasure_right hρ1 P Q
    have hacMQ : M ≪ Q :=
      (hacPQ.smul_left (ENNReal.ofReal ρ)).add_left
        (Measure.AbsolutelyContinuous.rfl.smul_left (ENNReal.ofReal (1 - ρ)))
    have hklMQ_le : klDiv M Q ≤ ENNReal.ofReal ρ * klDiv P Q := by
      let a : ℝ≥0 := ⟨ρ, hρ.1⟩
      let b : ℝ≥0 := ⟨1 - ρ, sub_nonneg.mpr hρ.2⟩
      have hab : a + b = 1 := by ext; change ρ + (1 - ρ) = 1; ring
      have hM_nn : M = a • P + b • Q := by
        change binaryMixtureMeasure ρ P Q = a • P + b • Q
        rw [binaryMixtureMeasure_def, ENNReal.ofReal_eq_coe_nnreal hρ.1,
          ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hρ.2),
          ENNReal.smul_def, ENNReal.smul_def, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
        rfl
      have hQ_nn : Q = a • Q + b • Q := by rw [← add_smul, hab, one_smul]
      have hconv := klDiv_smul_add_smul_le_add (μ₁ := P) (μ₂ := Q) (ν₁ := Q) (ν₂ := Q) hab
      rw [← hM_nn, ← hQ_nn, klDiv_self, mul_zero, add_zero] at hconv
      rwa [ENNReal.ofReal_eq_coe_nnreal hρ.1]
    have hMQ_ne_top : klDiv M Q ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hklMQ_le
    rw [ ← ofReal_weightedJSDivReal hρ P Q, ← ENNReal.ofReal_toReal hMQ_ne_top,
      ← ENNReal.ofReal_add (weightedJSDivReal_nonneg ρ P Q) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hρ.1]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [toReal_weightedJSDiv_eq hρ P Q, toReal_klDiv_eq_integral_klFun hacPM,
      toReal_klDiv_eq_integral_klFun hacQM, toReal_klDiv_eq_integral_klFun hacMQ,
      toReal_klDiv_eq_integral_klFun hacPQ]
    have hae_kl : ∀ᵐ x ∂Q,
        ρ * (M.rnDeriv Q x).toReal * klFun (P.rnDeriv M x).toReal +
          (1 - ρ) * (M.rnDeriv Q x).toReal * klFun (Q.rnDeriv M x).toReal +
            klFun (M.rnDeriv Q x).toReal =
              ρ * klFun (P.rnDeriv Q x).toReal +
                (ρ * (P.rnDeriv Q x).toReal - (M.rnDeriv Q x).toReal + (1 - ρ)) := by
      have : IsFiniteMeasure (ENNReal.ofReal ρ • P) := by
        refine ⟨?_⟩; simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)
      have : IsFiniteMeasure (ENNReal.ofReal (1 - ρ) • Q) := by
        refine ⟨?_⟩; simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)
      filter_upwards [Measure.rnDeriv_add' (ENNReal.ofReal ρ • P) (ENNReal.ofReal (1 - ρ) • Q) Q,
        Measure.rnDeriv_smul_left_of_ne_top P Q (r := ENNReal.ofReal ρ) ENNReal.ofReal_ne_top,
        Measure.rnDeriv_smul_left_of_ne_top Q Q (r := ENNReal.ofReal (1 - ρ)) ENNReal.ofReal_ne_top,
        Q.rnDeriv_self, Measure.rnDeriv_lt_top P Q, Measure.rnDeriv_lt_top M Q,
        hacQM.ae_le (Measure.rnDeriv_lt_top P M), hacQM.ae_le (Measure.rnDeriv_lt_top Q M),
        Measure.rnDeriv_mul_rnDeriv (ν := M) (κ := Q) hacPM,
        Measure.rnDeriv_mul_rnDeriv (ν := M) (κ := Q) hacQM]
        with x hadd hPsm hQsm hQself hPQ_lt hMQ_lt hPM_lt hQM_lt hchP hchQ
      set r := (P.rnDeriv Q x).toReal
      set m := (M.rnDeriv Q x).toReal
      set u := (P.rnDeriv M x).toReal
      set v := (Q.rnDeriv M x).toReal
      have hm_eq : m = ρ * r + (1 - ρ) := by
        have h1 : M.rnDeriv Q x = ENNReal.ofReal ρ * P.rnDeriv Q x + ENNReal.ofReal (1 - ρ) := by
          have hP' : (ENNReal.ofReal ρ • P).rnDeriv Q x = ENNReal.ofReal ρ * P.rnDeriv Q x := hPsm
          have hQ' : (ENNReal.ofReal (1 - ρ) • Q).rnDeriv Q x =
              ENNReal.ofReal (1 - ρ) * Q.rnDeriv Q x := hQsm
          have hadd' : M.rnDeriv Q x =
              (ENNReal.ofReal ρ • P).rnDeriv Q x + (ENNReal.ofReal (1 - ρ) • Q).rnDeriv Q x := hadd
          rw [hadd', hP', hQ', hQself, mul_one]
        have h1' := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPQ_lt.ne)
            ENNReal.ofReal_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.1,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hρ.2)] at h1'
      have hr0_nn : 0 ≤ r := ENNReal.toReal_nonneg
      have hm_pos : 0 < m := by nlinarith [sub_pos.mpr hρ1]
      have hur : u * m = r := by
        have h := congrArg ENNReal.toReal hchP
        rwa [Pi.mul_apply, ENNReal.toReal_mul] at h
      have hvm : v * m = 1 := by
        have h := congrArg ENNReal.toReal (hchQ.trans hQself)
        rwa [Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_one] at h
      rw [klFun_apply, klFun_apply, klFun_apply, klFun_apply]
      have hlog_v : Real.log v = -Real.log m := by
        rw [eq_inv_of_mul_eq_one_left hvm, Real.log_inv]
      have h2 : m * v = 1 := by linarith [hvm]
      rcases hr0_nn.eq_or_lt with hr0 | hr_pos
      · have hu0 : u = 0 := by nlinarith
        rw [← hr0, hu0, hlog_v]; simp only [zero_mul, zero_add, mul_zero, sub_zero, mul_one]
        calc ρ * m + (1 - ρ) * m * (v * -Real.log m + 1 - v) + (m * Real.log m + 1 - m)
            = ρ * m + (1 - ρ) * (-(m * v) * Real.log m + m - (m * v)) +
                (m * Real.log m + 1 - m) := by ring
          _ = ρ * m + (1 - ρ) * (-1 * Real.log m + m - 1) +
                (m * Real.log m + 1 - m) := by rw [h2]
          _ = ρ + (0 - m + (1 - ρ)) + (m - (1 - ρ)) * (Real.log m + 1) := by ring
          _ = ρ + (0 - m + (1 - ρ)) := by rw [hm_eq, ← hr0]; ring
      · have hlog_u : Real.log u = Real.log r - Real.log m := by
          rw [eq_div_of_mul_eq hm_pos.ne' hur, Real.log_div hr_pos.ne' hm_pos.ne']
        rw [hlog_u, hlog_v]
        have h1 : m * u = r := by linarith [hur]
        calc ρ * m * (u * (Real.log r - Real.log m) + 1 - u) +
              (1 - ρ) * m * (v * -Real.log m + 1 - v) + (m * Real.log m + 1 - m)
            = ρ * ((m * u) * Real.log r - (m * u) * Real.log m + m - (m * u)) +
                (1 - ρ) * (-(m * v) * Real.log m + m - (m * v)) +
                (m * Real.log m + 1 - m) := by ring
          _ = ρ * (r * Real.log r - r * Real.log m + m - r) +
                (1 - ρ) * (-1 * Real.log m + m - 1) +
                (m * Real.log m + 1 - m) := by rw [h1, h2]
          _ = ρ * (r * Real.log r + 1 - r) + (ρ * r - m + (1 - ρ)) +
                (m - (ρ * r + (1 - ρ))) * (Real.log m + 1) := by ring
          _ = ρ * (r * Real.log r + 1 - r) + (ρ * r - m + (1 - ρ)) := by rw [hm_eq]; ring
    have hint_PM : Integrable (fun x ↦ klFun (P.rnDeriv M x).toReal) M :=
      (integrable_klFun_rnDeriv_iff hacPM).mpr
        (klDiv_ne_top_iff.mp (klDiv_binaryMixtureMeasure_left_ne_top hρ0 hρ1.le P Q)).2
    have hint_QM : Integrable (fun x ↦ klFun (Q.rnDeriv M x).toReal) M :=
      (integrable_klFun_rnDeriv_iff hacQM).mpr
        (klDiv_ne_top_iff.mp (klDiv_binaryMixtureMeasure_right_ne_top hρ0.le hρ1 P Q)).2
    have hint_MQ : Integrable (fun x ↦ klFun (M.rnDeriv Q x).toReal) Q :=
      (integrable_klFun_rnDeriv_iff hacMQ).mpr (klDiv_ne_top_iff.mp hMQ_ne_top).2
    have hint_PQ : Integrable (fun x ↦ klFun (P.rnDeriv Q x).toReal) Q :=
      (integrable_klFun_rnDeriv_iff hacPQ).mpr (klDiv_ne_top_iff.mp htop).2
    have hchg_P : ∫ x, klFun (P.rnDeriv M x).toReal ∂M =
        ∫ x, (M.rnDeriv Q x).toReal * klFun (P.rnDeriv M x).toReal ∂Q := by
      have h := integral_rnDeriv_smul hacMQ (f := fun x ↦ klFun (P.rnDeriv M x).toReal)
      simpa only [smul_eq_mul] using h.symm
    have hchg_Q : ∫ x, klFun (Q.rnDeriv M x).toReal ∂M =
        ∫ x, (M.rnDeriv Q x).toReal * klFun (Q.rnDeriv M x).toReal ∂Q := by
      have h := integral_rnDeriv_smul hacMQ (f := fun x ↦ klFun (Q.rnDeriv M x).toReal)
      simpa only [smul_eq_mul] using h.symm
    have hint1 : Integrable (fun x ↦ (M.rnDeriv Q x).toReal * klFun (P.rnDeriv M x).toReal) Q := by
      have h := (integrable_rnDeriv_smul_iff hacMQ
        (f := fun x ↦ klFun (P.rnDeriv M x).toReal)).mpr hint_PM
      simpa only [smul_eq_mul] using h
    have hint2 : Integrable (fun x ↦ (M.rnDeriv Q x).toReal * klFun (Q.rnDeriv M x).toReal) Q := by
      have h := (integrable_rnDeriv_smul_iff hacMQ
        (f := fun x ↦ klFun (Q.rnDeriv M x).toReal)).mpr hint_QM
      simpa only [smul_eq_mul] using h
    rw [hchg_P, hchg_Q, ← integral_const_mul, ← integral_const_mul]
    have hlhs_int :
        (∫ x, ρ * ((M.rnDeriv Q x).toReal * klFun (P.rnDeriv M x).toReal) ∂Q) +
          (∫ x, (1 - ρ) * ((M.rnDeriv Q x).toReal * klFun (Q.rnDeriv M x).toReal) ∂Q) +
            ∫ x, klFun (M.rnDeriv Q x).toReal ∂Q =
          ∫ x, (ρ * (M.rnDeriv Q x).toReal * klFun (P.rnDeriv M x).toReal +
            (1 - ρ) * (M.rnDeriv Q x).toReal * klFun (Q.rnDeriv M x).toReal +
              klFun (M.rnDeriv Q x).toReal) ∂Q := by
      have hsum1 := integral_add (hint1.const_mul ρ) (hint2.const_mul (1 - ρ))
      have hsum2 := integral_add ((hint1.const_mul ρ).add (hint2.const_mul (1 - ρ))) hint_MQ
      dsimp only [Pi.add_apply] at hsum1 hsum2
      rw [← hsum1, ← hsum2]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hlhs_int, integral_congr_ae hae_kl]
    have hint_rem1 : Integrable (fun x ↦ ρ * (P.rnDeriv Q x).toReal - (M.rnDeriv Q x).toReal) Q :=
      (Measure.integrable_toReal_rnDeriv.const_mul ρ).sub Measure.integrable_toReal_rnDeriv
    have hint_rem : Integrable
        (fun x ↦ ρ * (P.rnDeriv Q x).toReal - (M.rnDeriv Q x).toReal + (1 - ρ)) Q :=
      hint_rem1.add (integrable_const (1 - ρ))
    rw [integral_add (hint_PQ.const_mul ρ) hint_rem, integral_const_mul]
    have hrem0 : ∫ x, (ρ * (P.rnDeriv Q x).toReal - (M.rnDeriv Q x).toReal + (1 - ρ)) ∂Q = 0 := by
      have ha1 := integral_add hint_rem1 (integrable_const (1 - ρ))
      have ha2 := integral_sub
        ((Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)).const_mul ρ)
        (Measure.integrable_toReal_rnDeriv (μ := M) (ν := Q))
      rw [ha1, ha2, integral_const_mul, Measure.integral_toReal_rnDeriv hacPQ,
        Measure.integral_toReal_rnDeriv hacMQ, integral_const]
      simp only [probReal_univ, smul_eq_mul]; ring
    rw [hrem0, add_zero]

/-- Upper bound `weightedJSDiv ρ P Q ≤ ENNReal.ofReal ρ * klDiv P Q` for `ρ ∈ Set.Icc 0 1`. -/
theorem weightedJSDiv_le_ofReal_mul_klDiv {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDiv ρ P Q ≤ ENNReal.ofReal ρ * klDiv P Q :=
  le_self_add.trans (weightedJSDiv_add_klDiv_binaryMixtureMeasure_le hρ P Q)

/-- Normalized upper bound `weightedJSDiv ρ P Q / ENNReal.ofReal ρ ≤ klDiv P Q` for
`ρ ∈ Set.Ioc 0 1`. -/
theorem weightedJSDiv_div_ofReal_le_klDiv {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedJSDiv ρ P Q / ENNReal.ofReal ρ ≤ klDiv P Q := by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hρ.1).ne' ENNReal.ofReal_ne_top, mul_comm]
  exact weightedJSDiv_le_ofReal_mul_klDiv ⟨hρ.1.le, hρ.2⟩ P Q

/-- Real-valued normalized upper bound `weightedJSDivReal ρ P Q / ρ ≤ (klDiv P Q).toReal` when
`ρ ∈ Set.Ioc 0 1` and `klDiv P Q ≠ ∞`. -/
theorem weightedJSDivReal_div_le_toReal_klDiv {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    weightedJSDivReal ρ P Q / ρ ≤ (klDiv P Q).toReal := by
  have h := ENNReal.toReal_mono hkl (weightedJSDiv_div_ofReal_le_klDiv hρ P Q)
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hρ.1.le, ← weightedJSDivReal_def] at h

/-- **Sparse KL limit in `ℝ≥0∞`**: for any probability measures `P, Q`,
$\lim_{\rho \to 0^+} J_\rho(P, Q) / \rho = D_{\mathrm{KL}}(P \Vert Q)$ in `ℝ≥0∞` (holding whether
`klDiv P Q` is finite or `∞`). -/
theorem tendsto_weightedJSDiv_div_ofReal (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun ρ : ℝ ↦ weightedJSDiv ρ P Q / ENNReal.ofReal ρ)
      (𝓝[>] 0) (𝓝 (klDiv P Q)) := by
  have h_ev_Ioo : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hlimsup : limsup (fun ρ : ℝ ↦ weightedJSDiv ρ P Q / ENNReal.ofReal ρ) (𝓝[>] 0) ≤
      klDiv P Q := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h_ev_Ioo] with ρ hρ
    exact weightedJSDiv_div_ofReal_le_klDiv ⟨hρ.1, hρ.2.le⟩ P Q
  refine tendsto_of_le_liminf_of_limsup_le ?_ hlimsup (by isBoundedDefault) (by isBoundedDefault)
  by_cases hac : P ≪ Q
  · rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have h_lower_ev : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        ∫⁻ x, ENNReal.ofReal ((ρ * (P.rnDeriv Q x).toReal + (1 - ρ)) *
            klFun ((P.rnDeriv Q x).toReal / (ρ * (P.rnDeriv Q x).toReal + (1 - ρ)))) ∂Q ≤
          weightedJSDiv ρ P Q / ENNReal.ofReal ρ := by
      filter_upwards [h_ev_Ioo] with ρ hρ
      have hρ_ne0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ.1).ne'
      have hdiv_ge :
          klDiv P (binaryMixtureMeasure ρ P Q) ≤ weightedJSDiv ρ P Q / ENNReal.ofReal ρ := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hρ_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
          weightedJSDiv_def]
        exact le_self_add
      refine le_trans ?_ hdiv_ge
      set M := binaryMixtureMeasure ρ P Q
      have : IsProbabilityMeasure M :=
        isProbabilityMeasure_binaryMixtureMeasure ⟨hρ.1.le, hρ.2.le⟩ P Q
      have hacPM : P ≪ M := absolutelyContinuous_binaryMixtureMeasure_left hρ.1 P Q
      have hacMQ : M ≪ Q :=
        (hac.smul_left (ENNReal.ofReal ρ)).add_left
          (Measure.AbsolutelyContinuous.rfl.smul_left (ENNReal.ofReal (1 - ρ)))
      rw [klDiv_eq_lintegral_klFun_of_ac hacPM,
        ← lintegral_rnDeriv_mul hacMQ (by fun_prop)]
      refine lintegral_mono_ae ?_
      have : IsFiniteMeasure (ENNReal.ofReal ρ • P) := by
        refine ⟨?_⟩; simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)
      have : IsFiniteMeasure (ENNReal.ofReal (1 - ρ) • Q) := by
        refine ⟨?_⟩; simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)
      filter_upwards [Measure.rnDeriv_add' (ENNReal.ofReal ρ • P) (ENNReal.ofReal (1 - ρ) • Q) Q,
        Measure.rnDeriv_smul_left_of_ne_top P Q (r := ENNReal.ofReal ρ) ENNReal.ofReal_ne_top,
        Measure.rnDeriv_smul_left_of_ne_top Q Q (r := ENNReal.ofReal (1 - ρ)) ENNReal.ofReal_ne_top,
        Q.rnDeriv_self, Measure.rnDeriv_lt_top P Q, Measure.rnDeriv_lt_top M Q,
        Measure.rnDeriv_mul_rnDeriv (ν := M) (κ := Q) hacPM]
        with x hadd hPsm hQsm hQself hPQ_lt hMQ_lt hchP
      set r := (P.rnDeriv Q x).toReal
      set m := (M.rnDeriv Q x).toReal
      have hm_eq : m = ρ * r + (1 - ρ) := by
        have h1 : M.rnDeriv Q x = ENNReal.ofReal ρ * P.rnDeriv Q x + ENNReal.ofReal (1 - ρ) := by
          have hP' : (ENNReal.ofReal ρ • P).rnDeriv Q x = ENNReal.ofReal ρ * P.rnDeriv Q x := hPsm
          have hQ' : (ENNReal.ofReal (1 - ρ) • Q).rnDeriv Q x =
              ENNReal.ofReal (1 - ρ) * Q.rnDeriv Q x := hQsm
          have hadd' : M.rnDeriv Q x =
              (ENNReal.ofReal ρ • P).rnDeriv Q x + (ENNReal.ofReal (1 - ρ) • Q).rnDeriv Q x := hadd
          rw [hadd', hP', hQ', hQself, mul_one]
        have h1' := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPQ_lt.ne)
            ENNReal.ofReal_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.1.le,
          ENNReal.toReal_ofReal (sub_pos.mpr hρ.2).le] at h1'
      have hr0_nn : 0 ≤ r := ENNReal.toReal_nonneg
      have hm_pos : 0 < m := by nlinarith [hρ.1, sub_pos.mpr hρ.2]
      have hu_eq : (P.rnDeriv M x).toReal = r / m := by
        have h := congrArg ENNReal.toReal hchP
        rw [Pi.mul_apply, ENNReal.toReal_mul] at h
        exact eq_div_of_mul_eq hm_pos.ne' h
      rw [← hm_eq, ← hu_eq,
        ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_toReal hMQ_lt.ne]
    refine le_trans ?_ (liminf_le_liminf h_lower_ev)
    let F : ℝ → α → ℝ≥0∞ := fun ρ x ↦
      if ρ ∈ Set.Ioo (0 : ℝ) 1 then
        ENNReal.ofReal ((ρ * (P.rnDeriv Q x).toReal + (1 - ρ)) *
          klFun ((P.rnDeriv Q x).toReal / (ρ * (P.rnDeriv Q x).toReal + (1 - ρ))))
      else 0
    have hF_meas (ρ : ℝ) : AEMeasurable (F ρ) Q := by
      by_cases hρ : ρ ∈ Set.Ioo (0 : ℝ) 1
      · simp only [F, hρ, ↓reduceIte]
        have hr_meas : Measurable (fun x ↦ (P.rnDeriv Q x).toReal) :=
          (Measure.measurable_rnDeriv P Q).ennreal_toReal
        exact (ENNReal.measurable_ofReal.comp
          (((measurable_const.mul hr_meas).add measurable_const).mul
            (measurable_klFun.comp (hr_meas.div
              ((measurable_const.mul hr_meas).add measurable_const))))).aemeasurable
      · simp only [F, hρ, ↓reduceIte]; exact aemeasurable_const
    have hpt_lim : ∀ x,
        ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal) ≤ liminf (fun ρ ↦ F ρ x) (𝓝[>] 0) := by
      intro x
      suffices h_tend : Tendsto (fun ρ ↦ F ρ x) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal))) by
        rw [h_tend.liminf_eq]
      set r := (P.rnDeriv Q x).toReal
      have hcont_m : ContinuousAt (fun ρ : ℝ ↦ ρ * r + (1 - ρ)) 0 := by fun_prop
      have hm0 : (0 : ℝ) * r + (1 - 0) = 1 := by ring
      have hcont_real : ContinuousAt
          (fun ρ : ℝ ↦ (ρ * r + (1 - ρ)) * klFun (r / (ρ * r + (1 - ρ)))) 0 := by
        refine hcont_m.mul ( continuous_klFun.continuousAt.comp ?_ )
        exact continuousAt_const.div hcont_m (by linarith)
      have hval0 : ((0 : ℝ) * r + (1 - 0)) * klFun (r / ((0 : ℝ) * r + (1 - 0))) = klFun r := by
        simp
      have htend_real : Tendsto
          (fun ρ : ℝ ↦ ENNReal.ofReal ((ρ * r + (1 - ρ)) * klFun (r / (ρ * r + (1 - ρ)))))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (klFun r))) := by
        rw [← hval0]
        exact (ENNReal.continuous_ofReal.continuousAt.comp hcont_real).tendsto.mono_left
          nhdsWithin_le_nhds
      refine htend_real.congr' ?_
      filter_upwards [h_ev_Ioo] with ρ hρ
      simp only [F, hρ, ↓reduceIte, r]
    calc ∫⁻ x, ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal) ∂Q
        ≤ ∫⁻ x, liminf (fun ρ ↦ F ρ x) (𝓝[>] 0) ∂Q := lintegral_mono hpt_lim
      _ ≤ liminf (fun ρ ↦ ∫⁻ x, F ρ x ∂Q) (𝓝[>] 0) := lintegral_liminf_le' hF_meas
      _ = liminf (fun ρ ↦ ∫⁻ x,
            ENNReal.ofReal ((ρ * (P.rnDeriv Q x).toReal + (1 - ρ)) *
              klFun ((P.rnDeriv Q x).toReal / (ρ * (P.rnDeriv Q x).toReal + (1 - ρ)))) ∂Q)
            (𝓝[>] 0) := by
          refine liminf_congr ?_
          filter_upwards [h_ev_Ioo] with ρ hρ
          refine lintegral_congr fun x ↦ ?_
          simp only [F, hρ, ↓reduceIte]
  · rw [klDiv_of_not_ac hac]
    obtain ⟨A, hA_meas, hQA0, hPA_pos⟩ : ∃ A, MeasurableSet A ∧ Q A = 0 ∧ 0 < P A := by
      have hnot : ¬ ∀ ⦃s : Set α⦄, Q s = 0 → P s = 0 := fun h ↦ hac (Measure.AbsolutelyContinuous.mk
        fun s _ hs ↦ h hs)
      push Not at hnot
      rcases hnot with ⟨A, hQA, hPA⟩
      exact ⟨toMeasurable Q A, measurableSet_toMeasurable Q A, by rw [measure_toMeasurable, hQA],
        pos_iff_ne_zero.mpr fun h0 ↦ hPA (measure_mono_null (subset_toMeasurable Q A) h0)⟩
    have hPA_real_pos : 0 < P.real A :=
      ENNReal.toReal_pos hPA_pos.ne' (measure_ne_top P A)
    have hQA_real : Q.real A = 0 := by simp [Measure.real, hQA0]
    set p0 := P.real A
    have hp0_le1 : p0 ≤ 1 := measureReal_le_one
    have hlim_top : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (p0 * (-Real.log ρ) - 1))
        (𝓝[>] 0) (𝓝 ∞) := by
      have hlog : Tendsto (fun ρ : ℝ ↦ -Real.log ρ) (𝓝[>] 0) atTop :=
        tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
      have hmul : Tendsto (fun ρ : ℝ ↦ p0 * (-Real.log ρ) - 1) (𝓝[>] 0) atTop :=
        (Tendsto.const_mul_atTop hPA_real_pos hlog).atTop_add tendsto_const_nhds
      exact ENNReal.tendsto_ofReal_atTop.comp hmul
    have hle_ev : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        ENNReal.ofReal (p0 * (-Real.log ρ) - 1) ≤ weightedJSDiv ρ P Q / ENNReal.ofReal ρ := by
      filter_upwards [h_ev_Ioo] with ρ hρ
      have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
      have hev := binaryWeightedJSDiv_measureReal_le hρ_cc P Q hA_meas
      rw [hQA_real] at hev
      have h_one_side := mul_klDiv_bernoulliProb_le_binaryWeightedJSDiv hρ_cc
        ⟨hPA_real_pos.le, hp0_le1⟩ ⟨le_rfl, zero_le_one⟩
      simp only [mul_zero, add_zero] at h_one_side
      have hdiv_real : (klDiv (bernoulliProb p0) (bernoulliProb (ρ * p0))).toReal ≤
          weightedJSDivReal ρ P Q / ρ := by
        rw [le_div_iff₀' hρ.1]; exact h_one_side.trans hev
      have hm_lt1 : ρ * p0 < 1 :=
        (mul_le_of_le_one_right hρ.1.le hp0_le1).trans_lt hρ.2
      have hm_ioo : ρ * p0 ∈ Set.Ioo 0 1 := ⟨mul_pos hρ.1 hPA_real_pos, hm_lt1⟩
      have hkl_ge : p0 * (-Real.log ρ) - 1 ≤
          (klDiv (bernoulliProb p0) (bernoulliProb (ρ * p0))).toReal := by
        have hnn : 0 ≤ p0 * Real.log (p0 / (ρ * p0)) +
            (1 - p0) * Real.log ((1 - p0) / (1 - ρ * p0)) := by
          have hle := ofReal_two_mul_sq_sub_le_binaryKL ⟨p0, hPA_real_pos.le, hp0_le1⟩
            ⟨ρ * p0, hm_ioo.1.le, hm_ioo.2.le⟩
          rw [binaryKL_of_pos_of_lt_one _ hm_ioo.1 hm_ioo.2] at hle
          by_contra! hneg
          rw [ENNReal.ofReal_of_nonpos hneg.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
          have hle' : 2 * (p0 - ρ * p0) ^ 2 ≤ 0 := hle
          have heq : p0 = ρ * p0 := by nlinarith [sq_nonneg (p0 - ρ * p0)]
          have hlt : ρ * p0 < p0 := mul_lt_of_lt_one_left hPA_real_pos hρ.2
          linarith
        rw [klDiv_bernoulliProb_of_mem_Ioo ⟨hPA_real_pos.le, hp0_le1⟩ hm_ioo,
          ENNReal.toReal_ofReal hnn]
        have h1 : p0 * Real.log (p0 / (ρ * p0)) = p0 * (-Real.log ρ) := by
          rw [div_mul_cancel_right₀ hPA_real_pos.ne', Real.log_inv, mul_neg]
        have h2 : -1 ≤ (1 - p0) * Real.log ((1 - p0) / (1 - ρ * p0)) := by
          rcases hp0_le1.eq_or_lt with hp1 | hp1
          · rw [hp1]; norm_num
          · have h1mp : 0 < 1 - p0 := sub_pos.mpr hp1
            have h1mrp : 0 < 1 - ρ * p0 := sub_pos.mpr hm_ioo.2
            have hkl_1mp := klFun_nonneg (div_nonneg h1mp.le h1mrp.le)
            rw [klFun_apply] at hkl_1mp
            have hmul_m := mul_le_mul_of_nonneg_left hkl_1mp h1mrp.le
            have hsimp : (1 - ρ * p0) *
                ((1 - p0) / (1 - ρ * p0) * Real.log ((1 - p0) / (1 - ρ * p0)) + 1 -
                  (1 - p0) / (1 - ρ * p0)) =
                (1 - p0) * Real.log ((1 - p0) / (1 - ρ * p0)) + p0 * (1 - ρ) := by
              field_simp [h1mrp.ne']; ring
            rw [mul_zero, hsimp] at hmul_m
            have hp_prod : p0 * (1 - ρ) ≤ 1 := by nlinarith [hρ.1, hρ.2, hp0_le1]
            linarith
        linarith
      have h_ofReal := ENNReal.ofReal_le_ofReal (hkl_ge.trans hdiv_real)
      rwa [ENNReal.ofReal_div_of_pos hρ.1, ofReal_weightedJSDivReal hρ_cc P Q] at h_ofReal
    rw [← hlim_top.liminf_eq]
    exact liminf_le_liminf hle_ev

/-- **Real-valued sparse KL limit**: when `klDiv P Q ≠ ∞`,
$\lim_{\rho \to 0^+} J_\rho(P, Q) / \rho = D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem tendsto_weightedJSDivReal_div {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    Tendsto (fun ρ : ℝ ↦ weightedJSDivReal ρ P Q / ρ)
      (𝓝[>] 0) (𝓝 (klDiv P Q).toReal) := by
  have ht := (ENNReal.tendsto_toReal hkl).comp (tendsto_weightedJSDiv_div_ofReal P Q)
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  simp [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal hρ.1.le,
    weightedJSDivReal_def]

/-- **Vanishing of `D_KL(M_ρ ‖ Q) / ρ` in the sparse limit**: when `klDiv P Q ≠ ∞`,
$\lim_{\rho \to 0^+} D_{\mathrm{KL}}(M_\rho \Vert Q) / \rho = 0$. -/
theorem tendsto_toReal_klDiv_binaryMixtureMeasure_div {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    Tendsto (fun ρ : ℝ ↦ (klDiv (binaryMixtureMeasure ρ P Q) Q).toReal / ρ)
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm'
    (a := fun ρ : ℝ ↦ (klDiv P Q).toReal - weightedJSDivReal ρ P Q / ρ) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
    have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
    have hnn : 0 ≤ (klDiv (binaryMixtureMeasure ρ P Q) Q).toReal / ρ :=
      div_nonneg ENNReal.toReal_nonneg hρ.1.le
    rw [Real.norm_of_nonneg hnn]
    have hsum_le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl)
      (weightedJSDiv_add_klDiv_binaryMixtureMeasure_le hρ_cc P Q)
    have hMQ_ne : klDiv (binaryMixtureMeasure ρ P Q) Q ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl)
        (le_add_self.trans (weightedJSDiv_add_klDiv_binaryMixtureMeasure_le hρ_cc P Q))
    rw [ENNReal.toReal_add (weightedJSDiv_ne_top hρ_cc P Q) hMQ_ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.1.le, ← weightedJSDivReal_def] at hsum_le
    rw [div_le_iff₀ hρ.1]
    have : ((klDiv P Q).toReal - weightedJSDivReal ρ P Q / ρ) * ρ =
        ρ * (klDiv P Q).toReal - weightedJSDivReal ρ P Q := by
      field_simp [hρ.1.ne']
    linarith
  · simpa only [sub_self] using
      (tendsto_const_nhds (x := (klDiv P Q).toReal)).sub (tendsto_weightedJSDivReal_div hkl)

end SparseKLLimit

end Papers.arxiv_2610_16233
