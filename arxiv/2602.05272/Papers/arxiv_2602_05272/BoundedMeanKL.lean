module

/- Source paper attribution (adapted work):
Title: Asymptotically optimal sequential change detection for bounded means
Authors: Ashwin Ram, Aaditya Ramdas
Source: arXiv:2602.05272 (v1), https://arxiv.org/abs/2602.05272
Copyright: Copyright (c) 2026 Ashwin Ram, Aaditya Ramdas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2602_05272.SequentialModel

import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Bounded-Mean Sequential Classes, Betting E-Variables, and Pinsker Separation

This module formalizes the bounded-mean distribution classes on `[0, 1]`, the linear betting
e-variables, the event-supremum total variation distance and Pinsker mean-separation inequality,
and the finiteness, strict positivity, and uniform quadratic separation of `KL_inf(Q; m)` for
`arXiv:2602.05272v1`:

1. **Bounded-mean distribution classes and betting e-variables**: `unitMean` on
   `Set.Icc (0 : ℝ) 1`, the pre-change class `preChangeBoundedMean m`, the post-change class
   `postChangeBoundedMean m`, the composite separation `klInfBoundedMean Q m`, and the linear
   betting payoff `bettingFactor m lam x` (`1 + lam * (x / m - 1)`), with uniform bounds and
   `IsEVariable` calibration over `preChangeBoundedMean m`.
2. **Event-supremum total variation distance and Pinsker mean-difference inequality**:
   `probTVDist P Q` (`sup_{A measurable} |P(A) - Q(A)|`), its half-norm identity
   `probTVDist P Q = tvDist P Q / 2` for probability measures, Pinsker's inequality
   `ofReal (2 * probTVDist Q P ^ 2) ≤ klDiv Q P`, and the Fubini layer-cake mean bound
   `|unitMean Q - unitMean P| ≤ probTVDist Q P`.
3. **Subprobability density KL bound, finiteness, strict positivity, and uniform gap**:
   the subprobability Radon–Nikodym KL bound `klDiv_le_ofReal_integral_neg_log_of_withDensity_le`,
   finiteness `klInfBoundedMean Q m < ⊤`, strict positivity `0 < klInfBoundedMean Q m`, and the
   uniform gap `2 * Δ ^ 2 ≤ inf KL_inf(Q; m)` over `postChangeBoundedMean (m + Δ)`.

The Honda–Takemura one-dimensional variational duality and dense-subset approximation are
developed in `Papers.arxiv_2602_05272.BoundedMeanDuality`.

## Main declarations

* `Papers.arxiv_2602_05272.unitMean`,
  `Papers.arxiv_2602_05272.integrable_coe_unitInterval`,
  `Papers.arxiv_2602_05272.preChangeBoundedMean`,
  `Papers.arxiv_2602_05272.postChangeBoundedMean`,
  `Papers.arxiv_2602_05272.klInfBoundedMean`.
* `Papers.arxiv_2602_05272.bettingFactor`,
  `Papers.arxiv_2602_05272.one_sub_le_bettingFactor`,
  `Papers.arxiv_2602_05272.bettingFactor_le_one_div`,
  `Papers.arxiv_2602_05272.log_bettingFactor_mem_Icc`,
  `Papers.arxiv_2602_05272.isEVariable_bettingFactor`.
* `Papers.arxiv_2602_05272.probTVDist`,
  `Papers.arxiv_2602_05272.probTVDist_eq_tvDist_div_two`,
  `Papers.arxiv_2602_05272.ofReal_two_mul_probTVDist_sq_le_klDiv`,
  `Papers.arxiv_2602_05272.probTVDist_le_sqrt_toReal_klDiv_div_two`,
  `Papers.arxiv_2602_05272.abs_unitMean_sub_le_probTVDist`.
* `Papers.arxiv_2602_05272.klDiv_le_ofReal_integral_neg_log_of_withDensity_le`,
  `Papers.arxiv_2602_05272.klInfBoundedMean_lt_top`,
  `Papers.arxiv_2602_05272.klInfBoundedMean_pos`,
  `Papers.arxiv_2602_05272.klInfBoundedMean_toReal_pos`,
  `Papers.arxiv_2602_05272.ofReal_two_mul_sq_le_klInfBoundedMean`,
  `Papers.arxiv_2602_05272.two_mul_sq_le_iInf_klInfBoundedMean`,
  `Papers.arxiv_2602_05272.two_mul_sq_le_sInf_toReal_klInfBoundedMean`.

## Source correspondence

From `arXiv:2602.05272v1` (`miscellaneous/bounded_mean.tex` and
`colt_appendix/omitted_proofs.tex`):

* `\label{sec:bounded-mean}`: `Papers.arxiv_2602_05272.unitMean`,
  `Papers.arxiv_2602_05272.preChangeBoundedMean`,
  `Papers.arxiv_2602_05272.postChangeBoundedMean`,
  `Papers.arxiv_2602_05272.klInfBoundedMean`.
* `\label{eq:bm-Llambda}`: `Papers.arxiv_2602_05272.bettingFactor`,
  `Papers.arxiv_2602_05272.bettingFactor_eq_one_sub_add`,
  `Papers.arxiv_2602_05272.one_sub_le_bettingFactor`,
  `Papers.arxiv_2602_05272.bettingFactor_le_one_sub_add_div`,
  `Papers.arxiv_2602_05272.bettingFactor_le_one_div`,
  `Papers.arxiv_2602_05272.log_bettingFactor_mem_Icc`,
  `Papers.arxiv_2602_05272.isEVariable_bettingFactor`.
* `\label{def:TV}`: `Papers.arxiv_2602_05272.probTVDist`,
  `Papers.arxiv_2602_05272.abs_measureReal_sub_le_probTVDist`,
  `Papers.arxiv_2602_05272.probTVDist_eq_tvDist_div_two`,
  `Papers.arxiv_2602_05272.ofReal_two_mul_probTVDist_sq_le_klDiv`,
  `Papers.arxiv_2602_05272.probTVDist_le_sqrt_toReal_klDiv_div_two`,
  `Papers.arxiv_2602_05272.abs_unitMean_sub_le_probTVDist`.
* `\label{lem:bm-pos-fin}`: `Papers.arxiv_2602_05272.klInfBoundedMean_lt_top`,
  `Papers.arxiv_2602_05272.klInfBoundedMean_pos`,
  `Papers.arxiv_2602_05272.ofReal_two_mul_sq_le_klInfBoundedMean`,
  `Papers.arxiv_2602_05272.two_mul_sq_le_iInf_klInfBoundedMean`,
  `Papers.arxiv_2602_05272.two_mul_sq_le_sInf_toReal_klInfBoundedMean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05272

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Bounded-mean classes on `[0, 1]` and linear betting e-variables -/

section BoundedMeanDefs

/-- Expected value `∫ x, (x : ℝ) ∂P` of a measure `P` supported on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitMean (P : Measure (Set.Icc (0 : ℝ) 1)) : ℝ :=
  ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂P

/-- Definitional expansion of `unitMean`. -/
theorem unitMean_def (P : Measure (Set.Icc (0 : ℝ) 1)) :
    unitMean P = ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂P := by rfl

@[simp, grind =] theorem unitMean_zero : unitMean 0 = 0 := by simp [unitMean_def]

@[simp, grind =] theorem unitMean_dirac (x : Set.Icc (0 : ℝ) 1) :
    unitMean (Measure.dirac x) = (x : ℝ) := by rw [unitMean_def, integral_dirac]

/-- The coordinate inclusion `x ↦ (x : ℝ)` on `Set.Icc (0 : ℝ) 1` is integrable under any finite
measure. -/
theorem integrable_coe_unitInterval (P : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure P] :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) P :=
  Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1 <|
    Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]; exact x.2.2

/-- The mean `unitMean P` of any measure `P` on `Set.Icc (0 : ℝ) 1` is nonnegative. -/
theorem unitMean_nonneg (P : Measure (Set.Icc (0 : ℝ) 1)) : 0 ≤ unitMean P := by
  rw [unitMean_def]; exact integral_nonneg fun x ↦ x.2.1

/-- Under any probability measure `P` on `Set.Icc (0 : ℝ) 1`, `unitMean P ≤ 1`. -/
theorem unitMean_le_one (P : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure P] :
    unitMean P ≤ 1 := by
  rw [unitMean_def]
  exact (integral_mono (integrable_coe_unitInterval P) (integrable_const 1) fun x ↦ x.2.2).trans_eq
    (by simp)

/-- Under any probability measure `P` on `Set.Icc (0 : ℝ) 1`, `unitMean P ∈ Set.Icc 0 1`. -/
theorem unitMean_mem_Icc (P : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure P] :
    unitMean P ∈ Set.Icc (0 : ℝ) 1 := ⟨unitMean_nonneg P, unitMean_le_one P⟩

/-- Pre-change bounded-mean distribution class
`𝒫_m = {P ∈ Δ([0, 1]) : E_P[X_1] ≤ m}` on `Set.Icc (0 : ℝ) 1`. -/
def preChangeBoundedMean (m : ℝ) : Set (Measure (Set.Icc (0 : ℝ) 1)) :=
  {P | IsProbabilityMeasure P ∧ unitMean P ≤ m}

/-- Definitional expansion of `preChangeBoundedMean`. -/
theorem preChangeBoundedMean_def (m : ℝ) :
    preChangeBoundedMean m = {P | IsProbabilityMeasure P ∧ unitMean P ≤ m} := by rfl

@[simp, grind =] theorem mem_preChangeBoundedMean_iff {m : ℝ}
    {P : Measure (Set.Icc (0 : ℝ) 1)} :
    P ∈ preChangeBoundedMean m ↔ IsProbabilityMeasure P ∧ unitMean P ≤ m := by
  rw [preChangeBoundedMean_def]; rfl

/-- For `0 ≤ m`, the point mass at `0` belongs to `preChangeBoundedMean m`. -/
theorem dirac_zero_mem_preChangeBoundedMean {m : ℝ} (hm : 0 ≤ m) :
    Measure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ preChangeBoundedMean m := by
  rw [mem_preChangeBoundedMean_iff]; exact ⟨inferInstance, by simpa using hm⟩

/-- Whenever `0 ≤ m`, `preChangeBoundedMean m` is nonempty. -/
theorem nonempty_preChangeBoundedMean {m : ℝ} (hm : 0 ≤ m) :
    (preChangeBoundedMean m).Nonempty := ⟨_, dirac_zero_mem_preChangeBoundedMean hm⟩

/-- Post-change bounded-mean distribution class
`𝒬_m = {Q ∈ Δ([0, 1]) : m < E_Q[X_1]}` on `Set.Icc (0 : ℝ) 1`. -/
def postChangeBoundedMean (m : ℝ) : Set (Measure (Set.Icc (0 : ℝ) 1)) :=
  {Q | IsProbabilityMeasure Q ∧ m < unitMean Q}

/-- Definitional expansion of `postChangeBoundedMean`. -/
theorem postChangeBoundedMean_def (m : ℝ) :
    postChangeBoundedMean m = {Q | IsProbabilityMeasure Q ∧ m < unitMean Q} := by rfl

@[simp, grind =] theorem mem_postChangeBoundedMean_iff {m : ℝ}
    {Q : Measure (Set.Icc (0 : ℝ) 1)} :
    Q ∈ postChangeBoundedMean m ↔ IsProbabilityMeasure Q ∧ m < unitMean Q := by
  rw [postChangeBoundedMean_def]; rfl

/-- For `m < 1`, the point mass at `1` belongs to `postChangeBoundedMean m`. -/
theorem dirac_one_mem_postChangeBoundedMean {m : ℝ} (hm : m < 1) :
    Measure.dirac ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∈ postChangeBoundedMean m := by
  rw [mem_postChangeBoundedMean_iff]; exact ⟨inferInstance, by simpa using hm⟩

/-- Whenever `m < 1`, `postChangeBoundedMean m` is nonempty. -/
theorem nonempty_postChangeBoundedMean {m : ℝ} (hm : m < 1) :
    (postChangeBoundedMean m).Nonempty := ⟨_, dirac_one_mem_postChangeBoundedMean hm⟩

/-- `postChangeBoundedMean` is antitone in the baseline threshold `m`. -/
theorem postChangeBoundedMean_anti {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    postChangeBoundedMean m₂ ⊆ postChangeBoundedMean m₁ := by
  rw [postChangeBoundedMean_def]
  exact fun _ ⟨hQ, hmean⟩ ↦ ⟨hQ, hm.trans_lt hmean⟩

/-- Composite Kullback–Leibler separation `KL_inf(Q; m) = inf_{P ∈ 𝒫_m} KL(Q ‖ P)` on
`Set.Icc (0 : ℝ) 1`. -/
noncomputable def klInfBoundedMean (Q : Measure (Set.Icc (0 : ℝ) 1)) (m : ℝ) : ℝ≥0∞ :=
  klInf Q (preChangeBoundedMean m)

/-- Definitional expansion of `klInfBoundedMean`. -/
theorem klInfBoundedMean_def (Q : Measure (Set.Icc (0 : ℝ) 1)) (m : ℝ) :
    klInfBoundedMean Q m = klInf Q (preChangeBoundedMean m) := by rfl

/-- For any `P ∈ preChangeBoundedMean m`, `klInfBoundedMean Q m ≤ klDiv Q P`. -/
theorem klInfBoundedMean_le_klDiv {Q P : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hP : P ∈ preChangeBoundedMean m) :
    klInfBoundedMean Q m ≤ InformationTheory.klDiv Q P := by
  rw [klInfBoundedMean_def]; exact klInf_le_klDiv hP

/-- Linear betting factor `L_λ(x) = 1 + λ (x / m - 1)` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def bettingFactor (m lam : ℝ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 + lam * ((x : ℝ) / m - 1)

/-- Definitional expansion of `bettingFactor`. -/
theorem bettingFactor_def (m lam : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    bettingFactor m lam x = 1 + lam * ((x : ℝ) / m - 1) := by rfl

@[simp, grind =] theorem bettingFactor_zero_right (m : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    bettingFactor m 0 x = 1 := by simp [bettingFactor_def]

@[simp, grind =] theorem bettingFactor_one_right (m : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    bettingFactor m 1 x = (x : ℝ) / m := by rw [bettingFactor_def]; ring

/-- Convex-combination rewrite `L_λ(x) = (1 - λ) + (λ / m) x`. -/
theorem bettingFactor_eq_one_sub_add (m lam : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    bettingFactor m lam x = (1 - lam) + (lam / m) * (x : ℝ) := by rw [bettingFactor_def]; ring

/-- `bettingFactor m lam` is continuous on `Set.Icc (0 : ℝ) 1`. -/
@[fun_prop] theorem continuous_bettingFactor (m lam : ℝ) : Continuous (bettingFactor m lam) := by
  rw [funext (bettingFactor_def m lam)]; fun_prop

/-- `bettingFactor m lam` is measurable on `Set.Icc (0 : ℝ) 1`. -/
@[fun_prop] theorem measurable_bettingFactor (m lam : ℝ) : Measurable (bettingFactor m lam) :=
  (continuous_bettingFactor m lam).measurable

/-- Lower bound `1 - lam ≤ bettingFactor m lam x` for `0 < m` and `0 ≤ lam`. -/
theorem one_sub_le_bettingFactor {m lam : ℝ} (hm : 0 < m) (hlam : 0 ≤ lam)
    (x : Set.Icc (0 : ℝ) 1) : 1 - lam ≤ bettingFactor m lam x := by
  rw [bettingFactor_eq_one_sub_add]
  linarith [mul_nonneg (div_nonneg hlam hm.le) x.2.1]

/-- Upper bound `bettingFactor m lam x ≤ (1 - lam) + lam / m` for `0 < m` and `0 ≤ lam`. -/
theorem bettingFactor_le_one_sub_add_div {m lam : ℝ} (hm : 0 < m) (hlam : 0 ≤ lam)
    (x : Set.Icc (0 : ℝ) 1) : bettingFactor m lam x ≤ (1 - lam) + lam / m := by
  rw [bettingFactor_eq_one_sub_add]
  linarith [mul_le_mul_of_nonneg_left x.2.2 (div_nonneg hlam hm.le)]

/-- Uniform upper bound `bettingFactor m lam x ≤ 1 / m` for `m ∈ (0, 1)` and `lam ∈ [0, 1]`. -/
theorem bettingFactor_le_one_div {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (x : Set.Icc (0 : ℝ) 1) :
    bettingFactor m lam x ≤ 1 / m := by
  refine (bettingFactor_le_one_sub_add_div hm.1 hlam.1 x).trans ?_
  have hdiff : 0 ≤ (1 - lam) * (1 / m - 1) :=
    mul_nonneg (sub_nonneg.mpr hlam.2) (sub_nonneg.mpr (one_le_one_div hm.1 hm.2.le))
  linarith [show 1 / m - ((1 - lam) + lam / m) = (1 - lam) * (1 / m - 1) by ring]

/-- Nonnegativity of `bettingFactor m lam x` for `0 < m` and `lam ∈ [0, 1]`. -/
theorem bettingFactor_nonneg {m lam : ℝ} (hm : 0 < m) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (x : Set.Icc (0 : ℝ) 1) : 0 ≤ bettingFactor m lam x :=
  (sub_nonneg.mpr hlam.2).trans (one_sub_le_bettingFactor hm hlam.1 x)

/-- Strict positivity of `bettingFactor m lam x` for `0 < m` and `lam ∈ [0, 1)`. -/
theorem bettingFactor_pos {m lam : ℝ} (hm : 0 < m) (hlam : lam ∈ Set.Ico (0 : ℝ) 1)
    (x : Set.Icc (0 : ℝ) 1) : 0 < bettingFactor m lam x :=
  (sub_pos.mpr hlam.2).trans_le (one_sub_le_bettingFactor hm hlam.1 x)

/-- Uniform logarithmic bounds `log (1 - lam) ≤ log L_lam(x) ≤ log (1 / m)` for `m ∈ (0, 1)` and
`lam ∈ [0, 1)`. -/
theorem log_bettingFactor_mem_Icc {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (x : Set.Icc (0 : ℝ) 1) :
    Real.log (bettingFactor m lam x) ∈ Set.Icc (Real.log (1 - lam)) (Real.log (1 / m)) :=
  ⟨Real.log_le_log (sub_pos.mpr hlam.2) (one_sub_le_bettingFactor hm.1 hlam.1 x),
    Real.log_le_log (bettingFactor_pos hm.1 hlam x)
      (bettingFactor_le_one_div hm ⟨hlam.1, hlam.2.le⟩ x)⟩

/-- `bettingFactor m lam` is integrable under any finite measure on `Set.Icc (0 : ℝ) 1`. -/
theorem integrable_bettingFactor (P : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure P]
    (m lam : ℝ) : Integrable (bettingFactor m lam) P := by
  rw [funext (bettingFactor_eq_one_sub_add m lam)]
  exact (integrable_const (1 - lam)).add ((integrable_coe_unitInterval P).const_mul (lam / m))

/-- Under any probability measure `P` on `Set.Icc (0 : ℝ) 1`, the expectation of
`bettingFactor m lam` equals `1 + lam * (unitMean P / m - 1)`. -/
theorem integral_bettingFactor (P : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure P]
    (m lam : ℝ) : ∫ x, bettingFactor m lam x ∂P = 1 + lam * (unitMean P / m - 1) := by
  rw [funext (bettingFactor_eq_one_sub_add m lam), integral_add (integrable_const (1 - lam))
    ((integrable_coe_unitInterval P).const_mul (lam / m)),
    integral_const, integral_const_mul, probReal_univ, smul_eq_mul, one_mul, ← unitMean_def]
  ring

/-- For `m ∈ (0, 1)`, `lam ∈ [0, 1]`, and `P ∈ preChangeBoundedMean m`, `bettingFactor m lam` is
an e-variable under `P`. -/
theorem isEVariable_bettingFactor {m lam : ℝ} {P : Measure (Set.Icc (0 : ℝ) 1)}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hP : P ∈ preChangeBoundedMean m) : IsEVariable (bettingFactor m lam) P := by
  obtain ⟨hPprob, hPmean⟩ := mem_preChangeBoundedMean_iff.mp hP
  refine isEVariable_iff.mpr ⟨integrable_bettingFactor P m lam,
    Eventually.of_forall (bettingFactor_nonneg hm.1 hlam), ?_⟩
  rw [integral_bettingFactor]
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam.1 (sub_nonpos.mpr ((div_le_one hm.1).mpr hPmean))]

end BoundedMeanDefs

/-! ### 2. Event-supremum total variation distance, Pinsker bridge, and mean separation -/

section TotalVariationAndPinsker

/-- Event-supremum total variation distance
`‖P - Q‖_TV = sup_{A measurable} |P.real A - Q.real A|` between measures on `𝓧`. -/
noncomputable def probTVDist {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧) : ℝ :=
  sSup ((fun A : Set 𝓧 ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A})

/-- Definitional expansion of `probTVDist`. -/
theorem probTVDist_def {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧) :
    probTVDist P Q =
      sSup ((fun A : Set 𝓧 ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A}) := by rfl

/-- Symmetry of `probTVDist`. -/
theorem probTVDist_comm {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧) :
    probTVDist P Q = probTVDist Q P := by simp_rw [probTVDist_def, abs_sub_comm]

@[simp, grind =] theorem probTVDist_self {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧) :
    probTVDist P P = 0 := by
  have himg : ((fun A : Set 𝓧 ↦ |P.real A - P.real A|) '' {A | MeasurableSet A}) = {0} := by
    ext r; simp only [mem_image, mem_ofPred_eq, sub_self, abs_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨∅, MeasurableSet.empty, hr.symm⟩⟩
  rw [probTVDist_def, himg, csSup_singleton]

/-- Nonnegativity of `probTVDist`. -/
theorem probTVDist_nonneg {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧) :
    0 ≤ probTVDist P Q := by
  rw [probTVDist_def]; exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

private lemma bddAbove_probTVDist_image {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    BddAbove ((fun A : Set 𝓧 ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A}) :=
  ⟨tvDist P Q, by rintro _ ⟨A, hA, rfl⟩; exact abs_measureReal_sub_le_tvDist hA⟩

/-- For finite measures `P` and `Q`, the real mass difference on every measurable event `A` is
bounded by `probTVDist P Q`. -/
theorem abs_measureReal_sub_le_probTVDist {𝓧 : Type*} [MeasurableSpace 𝓧]
    {P Q : Measure 𝓧} [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set 𝓧}
    (hA : MeasurableSet A) : |P.real A - Q.real A| ≤ probTVDist P Q :=
  le_csSup (bddAbove_probTVDist_image P Q) ⟨A, hA, rfl⟩

/-- For probability measures `P` and `Q`, `probTVDist P Q` equals half the signed-measure total
variation distance `tvDist P Q / 2`. -/
theorem probTVDist_eq_tvDist_div_two {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTVDist P Q = tvDist P Q / 2 := by
  have hsub_le : ∀ A : Set 𝓧, MeasurableSet A → P.real A - Q.real A ≤ tvDist P Q / 2 := by
    intro A hA
    by_cases hQP : Q A ≤ P A
    · have h1 : 2 * (P A - Q A) ≤ etvDist P Q := by
        rw [etvDist_eq_two_mul_iSup_sub (by simp)]
        gcongr; exact le_iSup₂ (f := fun (B : Set 𝓧) (_ : MeasurableSet B) ↦ P B - Q B) A hA
      have h2 := ENNReal.toReal_mono (etvDist_ne_top P Q) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_sub_of_le hQP (measure_ne_top P A)] at h2
      change 2 * (P.real A - Q.real A) ≤ tvDist P Q at h2; linarith
    · have hle : P.real A ≤ Q.real A :=
        ENNReal.toReal_mono (measure_ne_top Q A) (le_of_not_ge hQP)
      have htv : 0 ≤ tvDist P Q / 2 := div_nonneg ENNReal.toReal_nonneg zero_le_two
      linarith
  apply le_antisymm
  · rw [probTVDist_def]
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    refine abs_le.mpr ⟨?_, hsub_le A hA⟩
    have hc := hsub_le Aᶜ hA.compl
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hc; linarith
  · have hetv : etvDist P Q ≤ ENNReal.ofReal (2 * probTVDist P Q) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, etvDist_le_two_mul_iff (by simp)]
      intro A hA
      by_cases hQP : Q A ≤ P A
      · have hdiff : P.real A - Q.real A ≤ probTVDist P Q :=
          (le_abs_self _).trans (abs_measureReal_sub_le_probTVDist hA)
        calc P A = Q A + (P A - Q A) := (add_tsub_cancel_of_le hQP).symm
          _ = Q A + ENNReal.ofReal (P.real A - Q.real A) := by
            rw [Measure.real, Measure.real, ← ENNReal.toReal_sub_of_le hQP (measure_ne_top P A),
              ENNReal.ofReal_toReal (ne_top_of_le_ne_top (measure_ne_top P A) tsub_le_self)]
          _ ≤ Q A + ENNReal.ofReal (probTVDist P Q) := by gcongr
      · exact (le_of_not_ge hQP).trans le_self_add
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv
    rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (probTVDist_nonneg P Q))] at htr
    change tvDist P Q ≤ 2 * probTVDist P Q at htr; linarith

/-- **Pinsker's inequality** for `probTVDist` between probability measures:
`ENNReal.ofReal (2 * probTVDist Q P ^ 2) ≤ InformationTheory.klDiv Q P`. -/
theorem ofReal_two_mul_probTVDist_sq_le_klDiv {𝓧 : Type*} [MeasurableSpace 𝓧]
    (Q P : Measure 𝓧) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    ENNReal.ofReal (2 * probTVDist Q P ^ 2) ≤ InformationTheory.klDiv Q P := by
  have hetv : etvDist Q P = ENNReal.ofReal (2 * probTVDist Q P) := by
    have htv : tvDist Q P = 2 * probTVDist Q P := by rw [probTVDist_eq_tvDist_div_two Q P]; ring
    rw [← htv]; exact (ENNReal.ofReal_toReal (etvDist_ne_top Q P)).symm
  have hsq : 2 * ENNReal.ofReal (2 * probTVDist Q P ^ 2) ≤ 2 * InformationTheory.klDiv Q P := by
    calc 2 * ENNReal.ofReal (2 * probTVDist Q P ^ 2)
        = ENNReal.ofReal ((2 * probTVDist Q P) ^ 2) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
      _ = etvDist Q P ^ 2 := by
          rw [ENNReal.ofReal_pow (mul_nonneg zero_le_two (probTVDist_nonneg Q P)), hetv]
      _ ≤ 2 * InformationTheory.klDiv Q P := TauCeti.etvDist_sq_le_two_mul_klDiv
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hsq

/-- Real-valued **Pinsker's inequality** for `probTVDist` when `klDiv Q P ≠ ⊤`:
`probTVDist Q P ≤ Real.sqrt ((klDiv Q P).toReal / 2)`. -/
theorem probTVDist_le_sqrt_toReal_klDiv_div_two {𝓧 : Type*} [MeasurableSpace 𝓧]
    {Q P : Measure 𝓧} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hfin : InformationTheory.klDiv Q P ≠ ⊤) :
    probTVDist Q P ≤ Real.sqrt ((InformationTheory.klDiv Q P).toReal / 2) := by
  have hle := ENNReal.toReal_mono hfin (ofReal_two_mul_probTVDist_sq_le_klDiv Q P)
  rw [ENNReal.toReal_ofReal (by positivity)] at hle
  exact (Real.le_sqrt (probTVDist_nonneg Q P) (div_nonneg ENNReal.toReal_nonneg zero_le_two)).mpr
    (by linarith)

private lemma unitMean_eq_setIntegral_tail (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    unitMean μ = ∫ t in Set.Icc (0 : ℝ) 1, μ.real {x : Set.Icc (0 : ℝ) 1 | t ≤ (x : ℝ)} := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let S : Set ((Set.Icc (0 : ℝ) 1) × ℝ) := {p | p.2 ≤ (p.1 : ℝ)}
  let f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ≥0∞ := fun x t ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t)
  have hS : MeasurableSet S :=
    measurableSet_le measurable_snd (continuous_subtype_val.measurable.comp measurable_fst)
  have hf : Measurable (uncurry f) := measurable_const.indicator hS
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := ν) hf.aemeasurable
  have hlhs : (∫⁻ x, ∫⁻ t, f x t ∂ν ∂μ) = ENNReal.ofReal (unitMean μ) := by
    have hinner : ∀ x : Set.Icc (0 : ℝ) 1, (∫⁻ t, f x t ∂ν) = ENNReal.ofReal (x : ℝ) := by
      intro x
      have heq : f x = (Set.Iic (x : ℝ)).indicator (1 : ℝ → ℝ≥0∞) :=
        funext fun t ↦ by simp [f, S, Set.indicator]
      have hinter : Set.Iic (x : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (x : ℝ) := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans x.2.2⟩⟩
      rw [heq, lintegral_indicator_one measurableSet_Iic,
        Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coe_unitInterval μ)
      (Eventually.of_forall fun x ↦ x.2.1), unitMean_def]
  let g : ℝ → ℝ := fun t ↦ μ.real {x : Set.Icc (0 : ℝ) 1 | t ≤ (x : ℝ)}
  have hg_anti : Antitone g := fun _ _ ht ↦
    measureReal_mono (fun _ hx ↦ ht.trans hx) (measure_ne_top μ _)
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_anti.measurable.aestronglyMeasurable (μ.real Set.univ) <|
      Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _) (measure_ne_top μ _)
  have hrhs : (∫⁻ t, ∫⁻ x, f x t ∂μ ∂ν) = ENNReal.ofReal (∫ t, g t ∂ν) := by
    have hinner : ∀ t : ℝ, (∫⁻ x, f x t ∂μ) = ENNReal.ofReal (g t) := by
      intro t
      have hmeas_t : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | t ≤ (x : ℝ)} :=
        measurableSet_le measurable_const continuous_subtype_val.measurable
      have heq : (fun x ↦ f x t) =
          {x : Set.Icc (0 : ℝ) 1 | t ≤ (x : ℝ)}.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞) :=
        funext fun x ↦ by simp [f, S, Set.indicator]
      rw [heq, lintegral_indicator_one hmeas_t, ofReal_measureReal (measure_ne_top μ _)]
    simp_rw [hinner]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)).symm
  rw [hlhs, hrhs] at hswap
  have h1 := congrArg ENNReal.toReal hswap
  rwa [ENNReal.toReal_ofReal (unitMean_nonneg μ),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)] at h1

/-- For finite measures `P` and `Q` on `Set.Icc (0 : ℝ) 1`, the difference of their means is
bounded by `probTVDist Q P`. -/
theorem abs_unitMean_sub_le_probTVDist (P Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : |unitMean Q - unitMean P| ≤ probTVDist Q P := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let g (μ : Measure (Set.Icc (0 : ℝ) 1)) (t : ℝ) : ℝ :=
    μ.real {x : Set.Icc (0 : ℝ) 1 | t ≤ (x : ℝ)}
  have hg_int (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] : Integrable (g μ) ν := by
    have hanti : Antitone (g μ) := fun _ _ ht ↦
      measureReal_mono (fun _ hx ↦ ht.trans hx) (measure_ne_top μ _)
    exact Integrable.of_bound hanti.measurable.aestronglyMeasurable (μ.real Set.univ) <|
      Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _) (measure_ne_top μ _)
  rw [unitMean_eq_setIntegral_tail Q, unitMean_eq_setIntegral_tail P]
  change |∫ t, g Q t ∂ν - ∫ t, g P t ∂ν| ≤ probTVDist Q P
  rw [← integral_sub (hg_int Q) (hg_int P)]
  calc |∫ t, (g Q t - g P t) ∂ν|
      ≤ ∫ t, |g Q t - g P t| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ g Q t - g P t)
    _ ≤ ∫ _t, probTVDist Q P ∂ν :=
        integral_mono ((hg_int Q).sub (hg_int P)).abs (integrable_const _) fun _ ↦
          abs_measureReal_sub_le_probTVDist
            (measurableSet_le measurable_const continuous_subtype_val.measurable)
    _ = probTVDist Q P := by simp

end TotalVariationAndPinsker

/-! ### 3. Subprobability density KL bound, finiteness, strict positivity, and uniform gap -/

section BoundedMeanKLBounds

private lemma isFiniteMeasure_ofReal_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩

/-- If a probability measure `Q` dominates a subprobability density `p > 0` (`Q`-a.e.) with
`Q.withDensity (fun x ↦ ENNReal.ofReal (p x)) ≤ P` for a probability measure `P` and
`x ↦ -Real.log (p x)` is `Q`-integrable, then
`klDiv Q P ≤ ENNReal.ofReal (∫ x, -Real.log (p x) ∂Q)`. -/
theorem klDiv_le_ofReal_integral_neg_log_of_withDensity_le
    {Q P : Measure (Set.Icc (0 : ℝ) 1)} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {p : Set.Icc (0 : ℝ) 1 → ℝ} (hp_meas : Measurable p) (hp_pos : ∀ᵐ x ∂Q, 0 < p x)
    (hlog : Integrable (fun x ↦ -Real.log (p x)) Q)
    (hle : Q.withDensity (fun x ↦ ENNReal.ofReal (p x)) ≤ P) :
    InformationTheory.klDiv Q P ≤ ENNReal.ofReal (∫ x, -Real.log (p x) ∂Q) := by
  have hQP : Q ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
    have hwd : Q.withDensity (fun x ↦ ENNReal.ofReal (p x)) s = 0 :=
      le_antisymm ((hle s).trans hPs.le) zero_le
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hp_meas.ennreal_ofReal] at hwd
    have hae : ∀ᵐ x ∂Q, x ∉ s := by
      filter_upwards [hp_pos, hwd] with x hpx hxs hxmem
      exact (ENNReal.ofReal_pos.mpr hpx).ne' (hxs hxmem)
    simpa using ae_iff.mp hae
  have hprod_le : ∀ᵐ x ∂Q, ENNReal.ofReal (p x) * Q.rnDeriv P x ≤ 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (hp_meas.ennreal_ofReal.mul (Q.measurable_rnDeriv P)) fun s hs _ ↦ ?_
    calc ∫⁻ x in s, ENNReal.ofReal (p x) * Q.rnDeriv P x ∂Q
        = ∫⁻ x, ENNReal.ofReal (p x) * s.indicator (Q.rnDeriv P) x ∂Q := by
          rw [← lintegral_indicator hs]; congr 1; ext x; by_cases hxs : x ∈ s <;> simp [hxs]
      _ = ∫⁻ x, s.indicator (Q.rnDeriv P) x ∂Q.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
          (lintegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
            ((Q.measurable_rnDeriv P).indicator hs).aemeasurable).symm
      _ = ∫⁻ x in s, Q.rnDeriv P x ∂Q.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
          lintegral_indicator hs _
      _ ≤ ∫⁻ x in s, Q.rnDeriv P x ∂P :=
          lintegral_mono' (Measure.restrict_mono subset_rfl hle) le_rfl
      _ ≤ Q s := Measure.setLIntegral_rnDeriv_le s
      _ = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂Q := by rw [setLIntegral_one]
  have hrn_pos : ∀ᵐ x ∂Q, 0 < Q.rnDeriv P x := Measure.rnDeriv_pos hQP
  have hrn_fin : ∀ᵐ x ∂Q, Q.rnDeriv P x < ⊤ := hQP.ae_le (Measure.rnDeriv_lt_top Q P)
  have hllr_le : ∀ᵐ x ∂Q, llr Q P x ≤ -Real.log (p x) := by
    filter_upwards [hp_pos, hprod_le, hrn_pos, hrn_fin] with x hpx hprod hpos hfin
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hprod
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpx.le, ENNReal.toReal_one] at htr
    have hrpos : 0 < (Q.rnDeriv P x).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hrle : (Q.rnDeriv P x).toReal ≤ (p x)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hpx]; linarith
    rw [llr_def, ← Real.log_inv]; exact Real.log_le_log hrpos hrle
  have hinv_lint : (∫⁻ x, (Q.rnDeriv P x)⁻¹ ∂Q) ≤ 1 := by
    calc ∫⁻ x, (Q.rnDeriv P x)⁻¹ ∂Q
        = ∫⁻ x, (Q.rnDeriv P x)⁻¹ ∂P.withDensity (Q.rnDeriv P) := by
          rw [Measure.withDensity_rnDeriv_eq Q P hQP]
      _ = ∫⁻ x, Q.rnDeriv P x * (Q.rnDeriv P x)⁻¹ ∂P :=
          lintegral_withDensity_eq_lintegral_mul₀ (Q.measurable_rnDeriv P).aemeasurable
            (Q.measurable_rnDeriv P).inv.aemeasurable
      _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top Q P] with x hx
          by_cases hx0 : Q.rnDeriv P x = 0
          · simp [hx0]
          · exact (ENNReal.mul_inv_cancel hx0 hx.ne).le
      _ = 1 := by simp
  have hint_llr : Integrable (llr Q P) Q := by
    refine ⟨(stronglyMeasurable_llr Q P).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hbound : ∀ᵐ x ∂Q, ENNReal.ofReal ‖llr Q P x‖ ≤
        ENNReal.ofReal ‖-Real.log (p x)‖ + (Q.rnDeriv P x)⁻¹ := by
      filter_upwards [hllr_le, hrn_pos, hrn_fin] with x hle_x hpos hfin
      have hrpos : 0 < (Q.rnDeriv P x).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h0 : 0 ≤ llr Q P x
      · rw [abs_of_nonneg h0]
        exact (ENNReal.ofReal_le_ofReal (hle_x.trans (le_abs_self _))).trans le_self_add
      · push Not at h0
        rw [abs_of_neg h0, llr_def, ← Real.log_inv]
        have hinv_le : Real.log ((Q.rnDeriv P x).toReal)⁻¹ ≤ ((Q.rnDeriv P x).toReal)⁻¹ := by
          linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)]
        calc ENNReal.ofReal (Real.log ((Q.rnDeriv P x).toReal)⁻¹)
            ≤ ENNReal.ofReal ((Q.rnDeriv P x).toReal)⁻¹ := ENNReal.ofReal_le_ofReal hinv_le
          _ = (Q.rnDeriv P x)⁻¹ := by
              rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hpos.ne')]
          _ ≤ ENNReal.ofReal |-Real.log (p x)| + (Q.rnDeriv P x)⁻¹ := le_add_self
    calc ∫⁻ x, ENNReal.ofReal ‖llr Q P x‖ ∂Q
        ≤ ∫⁻ x, (ENNReal.ofReal ‖-Real.log (p x)‖ + (Q.rnDeriv P x)⁻¹) ∂Q :=
          lintegral_mono_ae hbound
      _ = (∫⁻ x, ENNReal.ofReal ‖-Real.log (p x)‖ ∂Q) + ∫⁻ x, (Q.rnDeriv P x)⁻¹ ∂Q :=
          lintegral_add_left (by fun_prop) _
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨(hasFiniteIntegral_iff_norm _).mp hlog.2, hinv_lint.trans_lt ENNReal.one_lt_top⟩
  rw [InformationTheory.klDiv_of_ac_of_integrable hQP hint_llr]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae hint_llr hlog hllr_le)

/-- **Finiteness of `klInfBoundedMean`**: for `m ∈ (0, 1)` and `Q ∈ postChangeBoundedMean m`,
`klInfBoundedMean Q m < ⊤`. -/
theorem klInfBoundedMean_lt_top {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m) :
    klInfBoundedMean Q m < ⊤ := by
  obtain ⟨hQprob, hQmean⟩ := mem_postChangeBoundedMean_iff.mp hQ
  have hq_pos : 0 < unitMean Q := hm.1.trans hQmean
  let ε : ℝ := 1 - m / unitMean Q
  have hε0 : 0 < ε := sub_pos.mpr ((div_lt_one hq_pos).mpr hQmean)
  have h1ε_pos : 0 < 1 - ε := by
    rw [show 1 - ε = m / unitMean Q by ring]; exact div_pos hm.1 hq_pos
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let P_ε : Measure (Set.Icc (0 : ℝ) 1) :=
    ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Measure.dirac z0
  have hP_prob : IsProbabilityMeasure P_ε :=
    ⟨by simp only [P_ε, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
          ← ENNReal.ofReal_add h1ε_pos.le hε0.le]; norm_num⟩
  have hP_mem : P_ε ∈ preChangeBoundedMean m := by
    refine mem_preChangeBoundedMean_iff.mpr ⟨hP_prob, ?_⟩
    have hf1 := isFiniteMeasure_ofReal_smul Q (1 - ε)
    have hf2 := isFiniteMeasure_ofReal_smul (Measure.dirac z0) ε
    rw [unitMean_def, integral_add_measure (integrable_coe_unitInterval _)
      (integrable_coe_unitInterval _), integral_smul_measure, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal h1ε_pos.le, smul_eq_mul, smul_eq_mul]
    simp only [z0, mul_zero, add_zero, ← unitMean_def]
    exact (show (1 - ε) * unitMean Q = m by dsimp [ε]; field_simp [hq_pos.ne']; ring).le
  have hwd_le : Q.withDensity (fun _ ↦ ENNReal.ofReal (1 - ε)) ≤ P_ε := by
    rw [withDensity_const]; exact Measure.le_add_right le_rfl
  exact (klInfBoundedMean_le_klDiv hP_mem).trans_lt <|
    (klDiv_le_ofReal_integral_neg_log_of_withDensity_le measurable_const
      (Eventually.of_forall fun _ ↦ h1ε_pos) (integrable_const _) hwd_le).trans_lt
      ENNReal.ofReal_lt_top

/-- Quantitative Pinsker lower bound `ofReal (2 * (unitMean Q - m) ^ 2) ≤ klInfBoundedMean Q m`
whenever `m ≤ unitMean Q`. -/
theorem ofReal_two_mul_sq_sub_le_klInfBoundedMean {Q : Measure (Set.Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure Q] {m : ℝ} (hmQ : m ≤ unitMean Q) :
    ENNReal.ofReal (2 * (unitMean Q - m) ^ 2) ≤ klInfBoundedMean Q m := by
  rw [klInfBoundedMean_def, klInf_def]
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨hPprob, hPmean⟩ := mem_preChangeBoundedMean_iff.mp hP
  have hdiff : unitMean Q - m ≤ probTVDist Q P :=
    (by linarith : unitMean Q - m ≤ unitMean Q - unitMean P).trans
      ((le_abs_self _).trans (abs_unitMean_sub_le_probTVDist P Q))
  have hsq : (unitMean Q - m) ^ 2 ≤ probTVDist Q P ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hmQ) hdiff 2
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ofReal_two_mul_probTVDist_sq_le_klDiv Q P)

/-- **Strict positivity of `klInfBoundedMean`**: for `Q ∈ postChangeBoundedMean m`,
`0 < klInfBoundedMean Q m`. -/
theorem klInfBoundedMean_pos {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hQ : Q ∈ postChangeBoundedMean m) : 0 < klInfBoundedMean Q m := by
  obtain ⟨hQprob, hQmean⟩ := mem_postChangeBoundedMean_iff.mp hQ
  have hd : 0 < unitMean Q - m := sub_pos.mpr hQmean
  exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
    (ofReal_two_mul_sq_sub_le_klInfBoundedMean hQmean.le)

/-- For `m ∈ (0, 1)` and `Q ∈ postChangeBoundedMean m`, `0 < (klInfBoundedMean Q m).toReal`. -/
theorem klInfBoundedMean_toReal_pos {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m) :
    0 < (klInfBoundedMean Q m).toReal :=
  ENNReal.toReal_pos (klInfBoundedMean_pos hQ).ne' (klInfBoundedMean_lt_top hm hQ).ne

/-- Pointwise separation bound: for any probability measure `Q` with `m + Δ ≤ unitMean Q` and
`0 ≤ Δ`, `ENNReal.ofReal (2 * Δ ^ 2) ≤ klInfBoundedMean Q m`. -/
theorem ofReal_two_mul_sq_le_klInfBoundedMean {Q : Measure (Set.Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure Q] {m Δ : ℝ} (hΔ : 0 ≤ Δ) (hQm : m + Δ ≤ unitMean Q) :
    ENNReal.ofReal (2 * Δ ^ 2) ≤ klInfBoundedMean Q m := by
  have hsq : Δ ^ 2 ≤ (unitMean Q - m) ^ 2 := pow_le_pow_left₀ hΔ (by linarith) 2
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (ofReal_two_mul_sq_sub_le_klInfBoundedMean (by linarith))

/-- Uniform information gap in `ℝ≥0∞` over `postChangeBoundedMean (m + Δ)`. -/
theorem two_mul_sq_le_iInf_klInfBoundedMean (m : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ENNReal.ofReal (2 * Δ ^ 2) ≤ ⨅ Q ∈ postChangeBoundedMean (m + Δ), klInfBoundedMean Q m :=
  le_iInf₂ fun Q hQ ↦
    @ofReal_two_mul_sq_le_klInfBoundedMean Q (mem_postChangeBoundedMean_iff.mp hQ).1 m Δ hΔ
      (mem_postChangeBoundedMean_iff.mp hQ).2.le

/-- Uniform information gap in `ℝ≥0∞` over `{Q | IsProbabilityMeasure Q ∧ m + Δ ≤ unitMean Q}`. -/
theorem two_mul_sq_le_iInf_klInfBoundedMean_le (m : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ENNReal.ofReal (2 * Δ ^ 2) ≤
      ⨅ Q ∈ {Q : Measure (Set.Icc (0 : ℝ) 1) | IsProbabilityMeasure Q ∧ m + Δ ≤ unitMean Q},
        klInfBoundedMean Q m :=
  le_iInf₂ fun Q hQ ↦ @ofReal_two_mul_sq_le_klInfBoundedMean Q hQ.1 m Δ hΔ hQ.2

/-- Uniform information gap in `ℝ` over `postChangeBoundedMean (m + Δ)` for `m ∈ (0, 1)` and
`Δ ∈ (0, 1 - m)`. -/
theorem two_mul_sq_le_sInf_toReal_klInfBoundedMean {m Δ : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) (1 - m)) :
    2 * Δ ^ 2 ≤
      sInf ((fun Q ↦ (klInfBoundedMean Q m).toReal) '' postChangeBoundedMean (m + Δ)) := by
  refine le_csInf ((nonempty_postChangeBoundedMean (by linarith [hΔ.2])).image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hQ' := mem_postChangeBoundedMean_iff.mp hQ
  have hfin := (klInfBoundedMean_lt_top hm (postChangeBoundedMean_anti (by linarith [hΔ.1]) hQ)).ne
  have hle := ENNReal.toReal_mono hfin
    (@ofReal_two_mul_sq_le_klInfBoundedMean Q hQ'.1 m Δ hΔ.1.le hQ'.2.le)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

/-- Uniform information gap in `ℝ` over `{Q | IsProbabilityMeasure Q ∧ m + Δ ≤ unitMean Q}` for
`m ∈ (0, 1)` and `Δ ∈ (0, 1 - m]`. -/
theorem two_mul_sq_le_sInf_toReal_klInfBoundedMean_le {m Δ : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : Δ ∈ Set.Ioc (0 : ℝ) (1 - m)) :
    2 * Δ ^ 2 ≤ sInf ((fun Q ↦ (klInfBoundedMean Q m).toReal) ''
      {Q : Measure (Set.Icc (0 : ℝ) 1) | IsProbabilityMeasure Q ∧ m + Δ ≤ unitMean Q}) := by
  let Q₁ : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hQ₁ : Q₁ ∈ {Q : Measure (Set.Icc (0 : ℝ) 1) |
      IsProbabilityMeasure Q ∧ m + Δ ≤ unitMean Q} :=
    ⟨inferInstance, by simpa [Q₁] using by linarith [hΔ.2]⟩
  refine le_csInf ⟨_, Q₁, hQ₁, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hfin := (klInfBoundedMean_lt_top hm
    (mem_postChangeBoundedMean_iff.mpr ⟨hQ.1, by linarith [hΔ.1, hQ.2]⟩)).ne
  have hle := ENNReal.toReal_mono hfin
    (@ofReal_two_mul_sq_le_klInfBoundedMean Q hQ.1 m Δ hΔ.1.le hQ.2)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

end BoundedMeanKLBounds

end Papers.arxiv_2602_05272
