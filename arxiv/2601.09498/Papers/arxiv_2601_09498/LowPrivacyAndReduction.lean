module

/-
Source paper attribution (adapted work):
- Authors: Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund
- Title: "Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy"
- Source: arXiv:2601.09498 (v2), https://arxiv.org/abs/2601.09498
  DOI: 10.1109/ISIT62367.2026.11653807
- Copyright © 2026 Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 license).
- Adaptation notice: This Lean 4 formalization module is an AI-generated mathematical adaptation
  of definitions and results from the source paper above.
- Non-endorsement notice: Neither the original authors nor any attribution parties endorse this
  adaptation or its use.
-/

public import Papers.arxiv_2601_09498.PrivacyRegions

/-!
# Dobrushin Upper Bounds, Low-Privacy Collapse, and Binary Output Reduction

This module formalizes Sections III-A (`\label{thm:summary}` upper bound), III-B, III-C, and
Appendix C (together with auxiliary binary-mechanism decomposition helpers) of Leonhard Grosse,
Sara Saeidian, Tobias J. Oechtering, and Mikael Skoglund, *Dobrushin Coefficients of Private
Mechanisms Beyond Local Differential Privacy* (`arXiv:2601.09498v2`):

1. **Universal pairwise TV and Dobrushin upper bounds (`\label{thm:summary}`, upper direction)**:
   `sum_max_eq_one_add_finTvDist`, `finTvDist_eq_sum_filter_sub`,
   `finTvDist_le_of_mem_pmlMechanismClass`, `discreteDobrushinCoeff_le_of_mem_pmlMechanismClass`,
   `discreteDobrushinCoeff_le_xiCoeff_of_mem_pmlMechanismClass`,
   `tvContraction_le_xiCoeff_of_mem_pmlMechanismClass`, `xiCoeff_nonneg`, and
   `maxTVContraction_le_xiCoeff`.
2. **Data processing inequality and Theorem 2**:
   `discreteFDiv_nonneg`, `outputMarginal_absCont`, `discreteFDiv_outputMarginal_le`,
   `fDivContractionOn_le_one`, `fDivContraction_le_one`, `decomposableKernel`,
   `thm2_literal_counterexample_zero`, `thm2_literal_counterexample_zero_fin2` (zero generator
   counterexamples to the literal statement omitting non-affinity),
   `sSup_fDivContraction_eq_one_of_nonAffine`, `sSup_fDivContraction_eq_one_of_secondDeriv_ne_zero`,
   `sSup_fDivContraction_eq_one_of_strictConvexOn`, `sSup_fDivContraction_chiSqGen_eq_one`,
   and `maxTVContraction_eq_one_of_log_two_div_le`.
3. **Markov post-processing and Lemma 3**:
   `isDiscreteMarkovKernel_compKernel`, `outputMarginal_compKernel`, `satisfiesPMLOn_compKernel`,
   `compKernel_mem_pmlMechanismClass`, `eventIndicatorKernel`,
   `finTvDist_compKernel_eventIndicatorKernel`, and `maxTVContraction_eq_maxTVContraction_fin2`
   built directly on `InformationTheory.compKernel`.
4. **Binary-output kernel parameterization**:
   `binaryVecKernel`, `discreteDobrushinCoeff_binaryVecKernel`, `binaryF1`, `binaryF2`,
   `binaryF2_eq_binaryF1_one_sub`, `binaryF1_add_binaryF2`, `binaryFeasibleSet`, and
   `binaryVecKernel_mem_pmlMechanismClass_iff`.

## Source correspondence

- Section III-A (`sections/privacyregions.tex:56-62`, `\label{thm:summary}` upper bound):
  `finTvDist_le_of_mem_pmlMechanismClass`,
  `discreteDobrushinCoeff_le_xiCoeff_of_mem_pmlMechanismClass`,
  `tvContraction_le_xiCoeff_of_mem_pmlMechanismClass`, `maxTVContraction_le_xiCoeff`.
- Section III-B (`sections/lowprivacy.tex:3-10`, `12-23`, decomposable matrix at
  `sections/lowprivacy.tex:12`):
  `discreteFDiv_nonneg`, `discreteFDiv_outputMarginal_le`, `decomposableKernel`,
  `thm2_literal_counterexample_zero`, `thm2_literal_counterexample_zero_fin2`,
  `sSup_fDivContraction_eq_one_of_nonAffine`,
  `sSup_fDivContraction_eq_one_of_secondDeriv_ne_zero`,
  `sSup_fDivContraction_eq_one_of_strictConvexOn`, `sSup_fDivContraction_chiSqGen_eq_one`,
  `maxTVContraction_eq_one_of_log_two_div_le`.
- Section III-C and Appendix C (`sections/higherprivacy.tex`, `sections/appendix.tex`):
  `isDiscreteMarkovKernel_compKernel`, `outputMarginal_compKernel`, `satisfiesPMLOn_compKernel`,
  `compKernel_mem_pmlMechanismClass`, `eventIndicatorKernel`,
  `finTvDist_compKernel_eventIndicatorKernel`, `maxTVContraction_eq_maxTVContraction_fin2`,
  `binaryVecKernel`, `binaryF1`, `binaryF2`, `binaryFeasibleSet`,
  `binaryVecKernel_mem_pmlMechanismClass_iff`.

## Formalization notes

- `sections/lowprivacy.tex:3-10` (Theorem 2): the prose hypothesis requires only that `f` be
  convex and twice differentiable (with `f 1 = 0`), which admits the constant zero generator
  `f = 0` whose contraction coefficient is `0 ≠ 1`; `thm2_literal_counterexample_zero` and
  `thm2_literal_counterexample_zero_fin2` exhibit this literal failure, while
  `sSup_fDivContraction_eq_one_of_nonAffine` and
  `sSup_fDivContraction_eq_one_of_secondDeriv_ne_zero` formalize the sharp repairs assuming
  non-affinity on `(0, ∞)` (in particular, `∃ t₀ > 0, deriv (deriv f) t₀ ≠ 0` or
  `StrictConvexOn`).
-/

public section

open ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2601_09498

/-! ### 1. Fundamental Pairwise Total Variation and Dobrushin Upper Bounds -/

section FundamentalUpperBound

variable {X Y : Type*}

/-- For probability distributions `P, Q` on `Y`,
`∑ y, max (P y) (Q y) = 1 + finTvDist P Q`. -/
theorem sum_max_eq_one_add_finTvDist [Fintype Y] {P Q : Y → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    ∑ y : Y, max (P y) (Q y) = 1 + finTvDist P Q := by
  have hsum : (∑ y : Y, max (P y) (Q y)) + ∑ y : Y, min (P y) (Q y) =
      (∑ y : Y, P y) + ∑ y : Y, Q y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ max_add_min (P y) (Q y)
  rw [sum_min_eq_one_sub_finTvDist hP hQ, hP.sum_eq_one, hQ.sum_eq_one] at hsum; linarith

/-- Scheffe positive-part formula `finTvDist P Q = ∑ y with Q y ≤ P y, (P y - Q y)`. -/
theorem finTvDist_eq_sum_filter_sub [Fintype Y] {P Q : Y → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    finTvDist P Q = ∑ y : Y with Q y ≤ P y, (P y - Q y) := by
  have hmax : ∀ y : Y, (if Q y ≤ P y then P y - Q y else 0) = max (P y) (Q y) - Q y := fun y ↦ by
    by_cases h : Q y ≤ P y
    · simp [h]
    · simp [h, le_of_not_ge h]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun y _ ↦ hmax y,
    Finset.sum_sub_distrib, sum_max_eq_one_add_finTvDist hP hQ, hQ.sum_eq_one]; ring

/-- Universal pairwise row total variation upper bound for `K ∈ ℳ(ε, c)`:
`finTvDist (K x) (K x') ≤ (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem finTvDist_le_of_mem_pmlMechanismClass [Fintype X] [Nonempty X] [Fintype Y]
    {K : X → Y → ℝ} {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hK_mem : K ∈ pmlMechanismClass X Y ε c) (x x' : X) :
    finTvDist (K x) (K x') ≤
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hdenom : 0 < Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1 := by
    positivity [Real.exp_pos ε]
  obtain ⟨hK, hLin⟩ := (mem_pmlMechanismClass_iff hc0 hc1).mp hK_mem
  have hpoint : ∀ y : Y, max (K x y) (K x' y) ≤
      Real.exp ε * (c * (∑ z : X, K z y) +
        (1 - (Fintype.card X : ℝ) * c) * min (K x y) (K x' y)) := fun y ↦ by
    rcases le_total (K x' y) (K x y) with hle | hle
    · rw [max_eq_left hle, min_eq_right hle]; exact hLin y x x'
    · rw [max_eq_right hle, min_eq_left hle]; exact hLin y x' x
  have hsum_K : ∑ y : Y, ∑ z : X, K z y = (Fintype.card X : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [hK.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsum_le : (∑ y : Y, max (K x y) (K x' y)) ≤
      Real.exp ε * (c * (∑ y : Y, ∑ z : X, K z y) +
        (1 - (Fintype.card X : ℝ) * c) * ∑ y : Y, min (K x y) (K x' y)) := by
    calc ∑ y : Y, max (K x y) (K x' y)
        ≤ ∑ y : Y, Real.exp ε * (c * (∑ z : X, K z y) +
            (1 - (Fintype.card X : ℝ) * c) * min (K x y) (K x' y)) :=
          Finset.sum_le_sum fun y _ ↦ hpoint y
      _ = Real.exp ε * (c * (∑ y : Y, ∑ z : X, K z y) +
            (1 - (Fintype.card X : ℝ) * c) * ∑ y : Y, min (K x y) (K x' y)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_max_eq_one_add_finTvDist (hK x) (hK x'), hsum_K,
    sum_min_eq_one_sub_finTvDist (hK x) (hK x')] at hsum_le
  rw [le_div_iff₀ hdenom]; linarith

/-- Universal Dobrushin upper bound for `K ∈ ℳ(ε, c)`:
`discreteDobrushinCoeff K ≤ (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem discreteDobrushinCoeff_le_of_mem_pmlMechanismClass [Fintype X] [Nonempty X] [Fintype Y]
    {K : X → Y → ℝ} {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hK_mem : K ∈ pmlMechanismClass X Y ε c) :
    discreteDobrushinCoeff K ≤
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) :=
  discreteDobrushinCoeff_le_iff.mpr (finTvDist_le_of_mem_pmlMechanismClass hc0 hc1 hK_mem)

/-- For `0 ≤ c ≤ 1 / |X|` and `K ∈ ℳ(ε, c)`, `discreteDobrushinCoeff K ≤ xiCoeff X ε c`. -/
theorem discreteDobrushinCoeff_le_xiCoeff_of_mem_pmlMechanismClass [Fintype X] [Nonempty X]
    [Fintype Y] {K : X → Y → ℝ} {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hK_mem : K ∈ pmlMechanismClass X Y ε c) :
    discreteDobrushinCoeff K ≤ xiCoeff X ε c := by
  rw [xiCoeff_apply]
  exact le_min (discreteDobrushinCoeff_le_of_mem_pmlMechanismClass hc0 hc1 hK_mem)
    (discreteDobrushinCoeff_le_one (mem_pmlMechanismClass_def_iff.mp hK_mem).1)

/-- For `0 ≤ c ≤ 1 / |X|` and `K ∈ ℳ(ε, c)`, `tvContraction K ≤ xiCoeff X ε c`. -/
theorem tvContraction_le_xiCoeff_of_mem_pmlMechanismClass [Fintype X] [Nonempty X] [Fintype Y]
    {K : X → Y → ℝ} {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hK_mem : K ∈ pmlMechanismClass X Y ε c) :
    tvContraction K ≤ xiCoeff X ε c := by
  rw [tvContraction_eq_discreteDobrushinCoeff]
  exact discreteDobrushinCoeff_le_xiCoeff_of_mem_pmlMechanismClass hc0 hc1 hK_mem

/-- For `0 ≤ ε` and `c ≤ 1 / |X|` on nonempty `X`, `0 ≤ xiCoeff X ε c`. -/
lemma xiCoeff_nonneg [Fintype X] [Nonempty X] {ε c : ℝ}
    (hε : 0 ≤ ε) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    0 ≤ xiCoeff X ε c := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  rw [xiCoeff_apply]
  exact le_min
    (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by positivity [Real.exp_pos ε]))
    zero_le_one

/-- **Theorem 1 upper bound (Section III-A,
`sections/privacyregions.tex:56-62`)**: for `0 ≤ ε` and `0 ≤ c ≤ 1 / |X|` on nonempty `X`,
`maxTVContraction X Y ε c ≤ xiCoeff X ε c`. -/
theorem maxTVContraction_le_xiCoeff [Fintype X] [Nonempty X] [Fintype Y]
    {ε c : ℝ} (hε : 0 ≤ ε) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    maxTVContraction X Y ε c ≤ xiCoeff X ε c := by
  rw [maxTVContraction_def]
  set S : Set ℝ := {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = tvContraction K}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact xiCoeff_nonneg hε hc1
  · refine csSup_le hne ?_
    rintro r ⟨K, hK, rfl⟩
    exact tvContraction_le_xiCoeff_of_mem_pmlMechanismClass hc0 hc1 hK

end FundamentalUpperBound

/-! ### 2. Data Processing Inequality and Theorem 2 -/

section LowPrivacyRegime

variable {X Y : Type*}

/-- Nonnegativity `0 ≤ discreteFDiv f P Q` for `P ≪ Q` and convex `f` on `[0, ∞)` with
`f 1 = 0`. -/
theorem discreteFDiv_nonneg [Fintype X] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    0 ≤ discreteFDiv f P Q := by
  classical
  rw [discreteFDiv_def]
  set S := Finset.univ.filter (fun x : X ↦ 0 < Q x)
  have hQ_zero : ∀ x : X, x ∉ S → Q x = 0 := fun x hx ↦
    le_antisymm
      (not_lt.mp fun hpos ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩))
      (hQ.nonneg x)
  have hsum_Q : ∑ x ∈ S, Q x = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hQ_zero x hx]; exact hQ.sum_eq_one
  have hsum_P : ∑ x ∈ S, Q x • (P x / Q x) = 1 := by
    have hcongr : ∑ x ∈ S, Q x • (P x / Q x) = ∑ x ∈ S, P x :=
      Finset.sum_congr rfl fun x hx ↦ mul_div_cancel₀ (P x) (Finset.mem_filter.mp hx).2.ne'
    rw [hcongr, Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hPQ x (hQ_zero x hx)]
    exact hP.sum_eq_one
  have hjensen := hf.map_sum_le (t := S) (w := Q) (p := fun x ↦ P x / Q x)
    (fun x _ ↦ hQ.nonneg x) hsum_Q
    (fun x hx ↦ div_nonneg (hP.nonneg x) (Finset.mem_filter.mp hx).2.le)
  rw [hsum_P, hf1] at hjensen
  simpa only [smul_eq_mul] using hjensen

/-- Absolute continuity preservation under `outputMarginal`: if `P ≪ Q`, then
`outputMarginal P K ≪ outputMarginal Q K`. -/
lemma outputMarginal_absCont [Fintype X] [Fintype Y] {K : X → Y → ℝ} {P Q : X → ℝ}
    (hK : IsDiscreteMarkovKernel K) (hQ : IsProbDist Q)
    (hPQ : ∀ x : X, Q x = 0 → P x = 0) (y : Y)
    (hy : outputMarginal Q K y = 0) :
    outputMarginal P K y = 0 := by
  rw [outputMarginal_apply] at hy ⊢
  have hterm : ∀ x : X, Q x * K x y = 0 := fun x ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_nonneg (hQ.nonneg z) (hK.nonneg z y)).mp
      hy x (Finset.mem_univ x)
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases mul_eq_zero.mp (hterm x) with hQx | hKxy
  · rw [hPQ x hQx, zero_mul]
  · rw [hKxy, mul_zero]

/-- **Data processing inequality for discrete $f$-divergences**: for any discrete Markov kernel
`K`, probability distributions `P ≪ Q`, and convex generator `f` on `[0, ∞)`,
`discreteFDiv f (outputMarginal P K) (outputMarginal Q K) ≤ discreteFDiv f P Q`. -/
theorem discreteFDiv_outputMarginal_le [Fintype X] [Fintype Y] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K)
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    discreteFDiv f (outputMarginal P K) (outputMarginal Q K) ≤ discreteFDiv f P Q := by
  classical
  rw [discreteFDiv_def, discreteFDiv_def]
  set SX := Finset.univ.filter (fun x : X ↦ 0 < Q x)
  set SY := Finset.univ.filter (fun y : Y ↦ 0 < outputMarginal Q K y)
  have hQ_zero : ∀ x : X, x ∉ SX → Q x = 0 := fun x hx ↦
    le_antisymm
      (not_lt.mp fun hpos ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩))
      (hQ.nonneg x)
  have hKQ_eq : ∀ y : Y, outputMarginal Q K y = ∑ x ∈ SX, K x y * Q x := fun y ↦ by
    rw [outputMarginal_apply,
      ← Finset.sum_subset (Finset.subset_univ SX) fun x _ hx ↦ by rw [hQ_zero x hx, zero_mul]]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hKP_eq : ∀ y : Y, outputMarginal P K y = ∑ x ∈ SX, K x y * P x := fun y ↦ by
    rw [outputMarginal_apply, ← Finset.sum_subset (Finset.subset_univ SX)
      fun x _ hx ↦ by rw [hPQ x (hQ_zero x hx), zero_mul]]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hpoint : ∀ y ∈ SY,
      outputMarginal Q K y * f (outputMarginal P K y / outputMarginal Q K y) ≤
        ∑ x ∈ SX, K x y * Q x * f (P x / Q x) := fun y hy ↦ by
    set qy := outputMarginal Q K y
    have hy_pos : 0 < qy := (Finset.mem_filter.mp hy).2
    let w : X → ℝ := fun x ↦ (K x y * Q x) / qy
    have hw_nn : ∀ x ∈ SX, 0 ≤ w x := fun x _ ↦
      div_nonneg (mul_nonneg (hK.nonneg x y) (hQ.nonneg x)) hy_pos.le
    have hw_sum : ∑ x ∈ SX, w x = 1 := by
      change (∑ x ∈ SX, (K x y * Q x) / qy) = 1
      rw [← Finset.sum_div, ← hKQ_eq y, div_self hy_pos.ne']
    have hz_mem : ∀ x ∈ SX, P x / Q x ∈ Set.Ici (0 : ℝ) := fun x hx ↦
      div_nonneg (hP.nonneg x) (Finset.mem_filter.mp hx).2.le
    have hj := hf.map_sum_le hw_nn hw_sum hz_mem
    have hcomb : ∑ x ∈ SX, w x • (P x / Q x) = outputMarginal P K y / qy := by
      change (∑ x ∈ SX, ((K x y * Q x) / qy) * (P x / Q x)) = outputMarginal P K y / qy
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1; rw [hKP_eq y]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mul_assoc, mul_div_cancel₀ _ (Finset.mem_filter.mp hx).2.ne']
    rw [hcomb] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hy_pos.le
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    change qy * (((K x y * Q x) / qy) * f (P x / Q x)) = K x y * Q x * f (P x / Q x)
    rw [← mul_assoc, mul_div_cancel₀ _ hy_pos.ne']
  have hK_sum_SY : ∀ x ∈ SX, ∑ y ∈ SY, K x y = 1 := fun x hx ↦ by
    have hx_pos : 0 < Q x := (Finset.mem_filter.mp hx).2
    rw [Finset.sum_subset (Finset.subset_univ SY)]
    · exact hK.sum_eq_one x
    · intro y _ hy
      have hKQ0 : outputMarginal Q K y = 0 :=
        le_antisymm
          (not_lt.mp fun hpos ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩))
          (outputMarginal_nonneg hQ.nonneg hK.nonneg y)
      have hle : Q x * K x y ≤ outputMarginal Q K y :=
        Finset.single_le_sum (fun z _ ↦ mul_nonneg (hQ.nonneg z) (hK.nonneg z y))
          (Finset.mem_univ x)
      have hprod0 : Q x * K x y = 0 :=
        le_antisymm (hle.trans hKQ0.le) (mul_nonneg hx_pos.le (hK.nonneg x y))
      exact (mul_eq_zero.mp hprod0).resolve_left hx_pos.ne'
  calc ∑ y ∈ SY, outputMarginal Q K y * f (outputMarginal P K y / outputMarginal Q K y)
      ≤ ∑ y ∈ SY, ∑ x ∈ SX, K x y * Q x * f (P x / Q x) := Finset.sum_le_sum hpoint
    _ = ∑ x ∈ SX, (∑ y ∈ SY, K x y) * (Q x * f (P x / Q x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ x ∈ SX, Q x * f (P x / Q x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hK_sum_SY x hx, one_mul]

/-- For any discrete Markov kernel `K`, probability family `𝒮`, and convex `f` on `[0, ∞)` with
`f 1 = 0`, `fDivContractionOn f 𝒮 K ≤ 1`. -/
theorem fDivContractionOn_le_one [Fintype X] [Fintype Y] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) {𝒮 : Set (X → ℝ)}
    (h𝒮 : ∀ P ∈ 𝒮, IsProbDist P) {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) :
    fDivContractionOn f 𝒮 K ≤ 1 := by
  rw [fDivContractionOn_def]
  set S : Set ℝ := {r : ℝ | ∃ P ∈ 𝒮, ∃ Q ∈ 𝒮, (∀ x : X, Q x = 0 → P x = 0) ∧
    discreteFDiv f P Q ≠ 0 ∧
    r = discreteFDiv f (outputMarginal P K) (outputMarginal Q K) / discreteFDiv f P Q}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact zero_le_one
  · refine csSup_le hne ?_
    rintro r ⟨P, hP, Q, hQ, hPQ, hne_div, rfl⟩
    have hpos : 0 < discreteFDiv f P Q :=
      lt_of_le_of_ne (discreteFDiv_nonneg hf hf1 (h𝒮 P hP) (h𝒮 Q hQ) hPQ) (Ne.symm hne_div)
    rw [div_le_one hpos]
    exact discreteFDiv_outputMarginal_le hf hK (h𝒮 P hP) (h𝒮 Q hQ) hPQ

/-- For any discrete Markov kernel `K` and convex `f` on `[0, ∞)` with `f 1 = 0`,
`fDivContraction f K ≤ 1`. -/
theorem fDivContraction_le_one [Fintype X] [Fintype Y] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) {K : X → Y → ℝ}
    (hK : IsDiscreteMarkovKernel K) :
    fDivContraction f K ≤ 1 := by
  rw [fDivContraction_def]; exact fDivContractionOn_le_one hf hf1 (fun _ hP ↦ hP) hK

/-- Decomposable low-privacy mechanism sending `x₀` to `diracDist y₀`, `x₁` to `diracDist y₁`,
and every `x ∉ {x₀, x₁}` to `(1 / 2) * diracDist y₀ + (1 / 2) * diracDist y₁`. -/
noncomputable def decomposableKernel [DecidableEq X] [DecidableEq Y] (x₀ x₁ : X) (y₀ y₁ : Y)
    (x : X) (y : Y) : ℝ :=
  if x = x₀ then diracDist y₀ y
  else if x = x₁ then diracDist y₁ y
  else (1 / 2 : ℝ) * diracDist y₀ y + (1 / 2 : ℝ) * diracDist y₁ y

/-- Definitional unfolding of `decomposableKernel`. -/
lemma decomposableKernel_def [DecidableEq X] [DecidableEq Y] (x₀ x₁ : X) (y₀ y₁ : Y) :
    decomposableKernel x₀ x₁ y₀ y₁ = fun x y ↦
      if x = x₀ then diracDist y₀ y
      else if x = x₁ then diracDist y₁ y
      else (1 / 2 : ℝ) * diracDist y₀ y + (1 / 2 : ℝ) * diracDist y₁ y := by rfl

/-- Pointwise evaluation of `decomposableKernel`. -/
@[simp, grind =]
lemma decomposableKernel_apply [DecidableEq X] [DecidableEq Y] (x₀ x₁ : X) (y₀ y₁ : Y)
    (x : X) (y : Y) :
    decomposableKernel x₀ x₁ y₀ y₁ x y =
      if x = x₀ then diracDist y₀ y
      else if x = x₁ then diracDist y₁ y
      else (1 / 2 : ℝ) * diracDist y₀ y + (1 / 2 : ℝ) * diracDist y₁ y := by rfl

/-- Row evaluation of `decomposableKernel` at `x₀`. -/
@[simp]
lemma decomposableKernel_first [DecidableEq X] [DecidableEq Y] (x₀ x₁ : X) (y₀ y₁ : Y) :
    decomposableKernel x₀ x₁ y₀ y₁ x₀ = diracDist y₀ := by ext y; simp

/-- Row evaluation of `decomposableKernel` at `x₁` when `x₀ ≠ x₁`. -/
@[simp]
lemma decomposableKernel_second [DecidableEq X] [DecidableEq Y] {x₀ x₁ : X}
    (hx : x₀ ≠ x₁) (y₀ y₁ : Y) :
    decomposableKernel x₀ x₁ y₀ y₁ x₁ = diracDist y₁ := by
  ext y; simp only [decomposableKernel_apply, hx.symm, ↓reduceIte]

/-- `decomposableKernel x₀ x₁ y₀ y₁` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_decomposableKernel [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (x₀ x₁ : X) (y₀ y₁ : Y) :
    IsDiscreteMarkovKernel (decomposableKernel x₀ x₁ y₀ y₁) := by
  rw [isDiscreteMarkovKernel_iff]; intro x
  by_cases hx0 : x = x₀
  · subst hx0; rw [decomposableKernel_first]; exact isProbDist_diracDist y₀
  · by_cases hx1 : x = x₁
    · subst hx1
      have hrow : decomposableKernel x₀ x y₀ y₁ x = diracDist y₁ := by
        ext y; simp only [decomposableKernel_apply, hx0, ↓reduceIte]
      rw [hrow]; exact isProbDist_diracDist y₁
    · have hrow : decomposableKernel x₀ x₁ y₀ y₁ x =
          fun y ↦ (1 / 2 : ℝ) * diracDist y₀ y + (1 / 2 : ℝ) * diracDist y₁ y := by
        ext y; simp only [decomposableKernel_apply, hx0, hx1, ↓reduceIte]
      rw [hrow, isProbDist_iff]
      refine ⟨fun y ↦ add_nonneg (mul_nonneg (by norm_num) ((isProbDist_diracDist y₀).nonneg y))
        (mul_nonneg (by norm_num) ((isProbDist_diracDist y₁).nonneg y)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (isProbDist_diracDist y₀).sum_eq_one, (isProbDist_diracDist y₁).sum_eq_one]; norm_num

/-- Column sum formula for `decomposableKernel`: for `x₀ ≠ x₁`,
`∑ x, decomposableKernel x₀ x₁ y₀ y₁ x y = (|X| / 2) * (diracDist y₀ y + diracDist y₁ y)`. -/
theorem sum_decomposableKernel [Fintype X] [DecidableEq X] [DecidableEq Y]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) (y₀ y₁ : Y) (y : Y) :
    ∑ x : X, decomposableKernel x₀ x₁ y₀ y₁ x y =
      ((Fintype.card X : ℝ) / 2) * (diracDist y₀ y + diracDist y₁ y) := by
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun x : X ↦ decomposableKernel x₀ x₁ y₀ y₁ x y) (Finset.mem_univ x₀)).symm
  have hx1_mem : x₁ ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hx.symm, Finset.mem_univ x₁⟩
  have h2 := (Finset.add_sum_erase (Finset.univ.erase x₀)
    (fun x : X ↦ decomposableKernel x₀ x₁ y₀ y₁ x y) hx1_mem).symm
  have hrest : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, decomposableKernel x₀ x₁ y₀ y₁ x y =
      ∑ _ ∈ (Finset.univ.erase x₀).erase x₁,
        ((1 / 2 : ℝ) * diracDist y₀ y + (1 / 2 : ℝ) * diracDist y₁ y) :=
    Finset.sum_congr rfl fun x hx_mem ↦ by
      have hne1 : x ≠ x₁ := (Finset.mem_erase.mp hx_mem).1
      have hne0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
      simp only [decomposableKernel_apply, hne0, hne1, ↓reduceIte]
  rw [Finset.sum_const, nsmul_eq_mul] at hrest
  have hcard : (((Finset.univ.erase x₀).erase x₁).card : ℝ) + 2 = (Fintype.card X : ℝ) := by
    have hc1 := Finset.card_erase_add_one hx1_mem
    have hc0 := Finset.card_erase_add_one (Finset.mem_univ x₀)
    rw [Finset.card_univ] at hc0; exact_mod_cast by omega
  have h0 : decomposableKernel x₀ x₁ y₀ y₁ x₀ y = diracDist y₀ y := by simp
  have h1' : decomposableKernel x₀ x₁ y₀ y₁ x₁ y = diracDist y₁ y := by
    simp only [decomposableKernel_apply, hx.symm, ↓reduceIte]
  rw [h1, h2, hrest, h0, h1', ← hcard]; ring

/-- For `x₀ ≠ x₁`, `0 < c ≤ 1 / |X|`, and `log (2 / (|X| * c)) ≤ ε`,
`decomposableKernel x₀ x₁ y₀ y₁ ∈ pmlMechanismClass X Y ε c`. -/
theorem decomposableKernel_mem_pmlMechanismClass [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {x₀ x₁ : X} (hx : x₀ ≠ x₁) (y₀ y₁ : Y)
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε) :
    decomposableKernel x₀ x₁ y₀ y₁ ∈ pmlMechanismClass X Y ε c := by
  have : Nonempty X := ⟨x₀⟩
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hK := isDiscreteMarkovKernel_decomposableKernel x₀ x₁ y₀ y₁
  rw [mem_pmlMechanismClass_iff hc0.le hc1]
  refine ⟨hK, fun y x x' ↦ ?_⟩
  have hexp_ge : 2 / ((Fintype.card X : ℝ) * c) ≤ Real.exp ε := by
    rw [← Real.exp_log (div_pos two_pos (mul_pos hN hc0))]; exact Real.exp_le_exp.mpr hε
  have h1_le : 1 ≤ Real.exp ε * c * ((Fintype.card X : ℝ) / 2) := by
    have hhalf : 0 ≤ ((Fintype.card X : ℝ) * c) / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hhalf
    have hleft : (2 / ((Fintype.card X : ℝ) * c)) * (((Fintype.card X : ℝ) * c) / 2) = 1 := by
      field_simp [hN.ne', hc0.ne']
    linarith
  have hpoint_le : decomposableKernel x₀ x₁ y₀ y₁ x y ≤ diracDist y₀ y + diracDist y₁ y := by
    have hd0 : 0 ≤ diracDist y₀ y := (isProbDist_diracDist y₀).nonneg y
    have hd1 : 0 ≤ diracDist y₁ y := (isProbDist_diracDist y₁).nonneg y
    rw [decomposableKernel_apply]; split_ifs <;> linarith
  have hsum_nn : 0 ≤ diracDist y₀ y + diracDist y₁ y :=
    add_nonneg ((isProbDist_diracDist y₀).nonneg y) ((isProbDist_diracDist y₁).nonneg y)
  calc decomposableKernel x₀ x₁ y₀ y₁ x y
      ≤ 1 * (diracDist y₀ y + diracDist y₁ y) := by linarith
    _ ≤ (Real.exp ε * c * ((Fintype.card X : ℝ) / 2)) * (diracDist y₀ y + diracDist y₁ y) :=
        mul_le_mul_of_nonneg_right h1_le hsum_nn
    _ = Real.exp ε * (c * ∑ z : X, decomposableKernel x₀ x₁ y₀ y₁ z y) := by
        rw [sum_decomposableKernel hx]; ring
    _ ≤ Real.exp ε * (c * (∑ z : X, decomposableKernel x₀ x₁ y₀ y₁ z y) +
          (1 - (Fintype.card X : ℝ) * c) * decomposableKernel x₀ x₁ y₀ y₁ x' y) := by
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (Real.exp_pos ε).le
        exact mul_nonneg h1Nc (hK.nonneg x' y)

/-- For `x₀ ≠ x₁` and `y₀ ≠ y₁`,
`discreteDobrushinCoeff (decomposableKernel x₀ x₁ y₀ y₁) = 1`. -/
theorem discreteDobrushinCoeff_decomposableKernel [Finite X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) :
    discreteDobrushinCoeff (decomposableKernel x₀ x₁ y₀ y₁) = 1 := by
  apply le_antisymm
    (discreteDobrushinCoeff_le_one (isDiscreteMarkovKernel_decomposableKernel x₀ x₁ y₀ y₁))
  have htv : finTvDist (decomposableKernel x₀ x₁ y₀ y₁ x₀)
      (decomposableKernel x₀ x₁ y₀ y₁ x₁) = 1 := by
    rw [decomposableKernel_first, decomposableKernel_second hx, finTvDist_diracDist_of_ne hy]
  rw [← htv]; exact finTvDist_le_discreteDobrushinCoeff (decomposableKernel x₀ x₁ y₀ y₁) x₀ x₁

private lemma isProbDist_twoPointMix [Fintype X] [DecidableEq X] (x₀ x₁ : X)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (fun x : X ↦ p * diracDist x₀ x + (1 - p) * diracDist x₁ x) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ add_nonneg
    (mul_nonneg hp0 ((isProbDist_diracDist x₀).nonneg x))
    (mul_nonneg (sub_nonneg.mpr hp1) ((isProbDist_diracDist x₁).nonneg x)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (isProbDist_diracDist x₀).sum_eq_one, (isProbDist_diracDist x₁).sum_eq_one]; ring

private lemma discreteFDiv_twoPointMix [Fintype X] [DecidableEq X] {x₀ x₁ : X}
    (hx : x₀ ≠ x₁) (f : ℝ → ℝ) (p : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    discreteFDiv f (fun x : X ↦ p * diracDist x₀ x + (1 - p) * diracDist x₁ x)
      (fun x : X ↦ q * diracDist x₀ x + (1 - q) * diracDist x₁ x) =
      q * f (p / q) + (1 - q) * f ((1 - p) / (1 - q)) := by
  classical
  rw [discreteFDiv_def]
  set Q : X → ℝ := fun x ↦ q * diracDist x₀ x + (1 - q) * diracDist x₁ x
  set P : X → ℝ := fun x ↦ p * diracDist x₀ x + (1 - p) * diracDist x₁ x
  have hfilter : Finset.univ.filter (fun x : X ↦ 0 < Q x) = ({x₀, x₁} : Finset X) := by
    ext x
    by_cases hx0 : x = x₀
    · subst hx0; simp [Q, hx, hq0]
    · by_cases hx1 : x = x₁
      · subst hx1; simp [Q, hx.symm, hq1]
      · simp [Q, hx0, hx1]
  change ∑ x ∈ Finset.univ.filter (fun x : X ↦ 0 < Q x), Q x * f (P x / Q x) = _
  rw [hfilter, Finset.sum_pair hx]
  have hQ0 : Q x₀ = q := by simp [Q, hx]
  have hQ1 : Q x₁ = 1 - q := by simp [Q, hx.symm]
  have hP0 : P x₀ = p := by simp [P, hx]
  have hP1 : P x₁ = 1 - p := by simp [P, hx.symm]
  rw [hQ0, hQ1, hP0, hP1]

private lemma exists_twoPoint_ne_zero_of_nonAffine {f : ℝ → ℝ}
    (hf1 : f 1 = 0) (hnl : ¬ ∃ a : ℝ, ∀ t > 0, f t = a * (t - 1)) :
    ∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      q * f (p / q) + (1 - q) * f ((1 - p) / (1 - q)) ≠ 0 := by
  by_contra! hzero
  have hrel : ∀ r R : ℝ, 0 < r → r < 1 → 1 < R →
      (1 - r) * f R + (R - 1) * f r = 0 := by
    intro r R hr0 hr1 hR1
    have hRr_pos : 0 < R - r := by linarith
    set q := (1 - r) / (R - r)
    set p := R * q
    have hq0 : 0 < q := div_pos (sub_pos.mpr hr1) hRr_pos
    have hq1 : q < 1 := (div_lt_one hRr_pos).mpr (by linarith)
    have hp0 : 0 < p := mul_pos (by linarith) hq0
    have hp1 : p < 1 := by
      change R * ((1 - r) / (R - r)) < 1
      rw [mul_div_assoc', div_lt_one hRr_pos]
      nlinarith
    have hpq : p / q = R := mul_div_cancel_right₀ R hq0.ne'
    have h1pq : (1 - p) / (1 - q) = r := by
      have h1q : 1 - q = (R - 1) / (R - r) := by dsimp [q]; field_simp; ring
      have h1p : 1 - p = r * (R - 1) / (R - r) := by dsimp [p, q]; field_simp; ring
      rw [h1p, h1q]
      field_simp [hRr_pos.ne', (sub_pos.mpr hR1).ne']
    have heq := hzero p q hp0 hp1 hq0 hq1
    rw [hpq, h1pq] at heq
    have h1q : 1 - q = (R - 1) / (R - r) := by dsimp [q]; field_simp; ring
    dsimp [q] at heq; rw [h1q] at heq
    have hmul : (R - r) * (((1 - r) / (R - r)) * f R + ((R - 1) / (R - r)) * f r) = 0 := by
      rw [heq, mul_zero]
    have hlhs : (R - r) * (((1 - r) / (R - r)) * f R + ((R - 1) / (R - r)) * f r) =
        (1 - r) * f R + (R - 1) * f r := by
      field_simp [hRr_pos.ne']
    linarith
  refine hnl ⟨f 2, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have h := hrel t 2 ht ht1 (by norm_num)
    linarith
  · rw [hf1, sub_self, mul_zero]
  · have hhalf : (1 - (1 / 2 : ℝ)) * f 2 + ((2 : ℝ) - 1) * f (1 / 2) = 0 :=
      hrel (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)
    have h := hrel (1 / 2) t (by norm_num) (by norm_num) ht1
    have h1 : f (1 / 2) = -(1 / 2 : ℝ) * f 2 := by linarith
    have h2 : (t - 1) * f (1 / 2) = -(1 / 2 : ℝ) * (f 2 * (t - 1)) := by rw [h1]; ring
    linarith

/-- For any convex generator `f` on `[0, ∞)` with `f 1 = 0` that is not affine on `(0, ∞)`,
`fDivContraction f (decomposableKernel x₀ x₁ y₀ y₁) = 1`. -/
theorem fDivContraction_decomposableKernel_of_nonAffine [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hnl : ¬ ∃ a : ℝ, ∀ t > 0, f t = a * (t - 1)) :
    fDivContraction f (decomposableKernel x₀ x₁ y₀ y₁) = 1 := by
  set K := decomposableKernel x₀ x₁ y₀ y₁
  apply le_antisymm
    (fDivContraction_le_one hf hf1 (isDiscreteMarkovKernel_decomposableKernel x₀ x₁ y₀ y₁))
  rw [fDivContraction_def, fDivContractionOn_def]
  set S : Set ℝ := {r : ℝ | ∃ P ∈ {P : X → ℝ | IsProbDist P}, ∃ Q ∈ {P : X → ℝ | IsProbDist P},
    (∀ x : X, Q x = 0 → P x = 0) ∧ discreteFDiv f P Q ≠ 0 ∧
    r = discreteFDiv f (outputMarginal P K) (outputMarginal Q K) / discreteFDiv f P Q}
  have hbdd : BddAbove S := ⟨1, by
    rintro r ⟨P, hP, Q, hQ, hPQ, hne_div, rfl⟩
    have hpos : 0 < discreteFDiv f P Q :=
      lt_of_le_of_ne (discreteFDiv_nonneg hf hf1 hP hQ hPQ) (Ne.symm hne_div)
    exact (div_le_one hpos).mpr (discreteFDiv_outputMarginal_le hf
      (isDiscreteMarkovKernel_decomposableKernel x₀ x₁ y₀ y₁) hP hQ hPQ)⟩
  refine le_csSup hbdd ?_
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hne⟩ := exists_twoPoint_ne_zero_of_nonAffine hf1 hnl
  let P : X → ℝ := fun x ↦ p * diracDist x₀ x + (1 - p) * diracDist x₁ x
  let Q : X → ℝ := fun x ↦ q * diracDist x₀ x + (1 - q) * diracDist x₁ x
  have hP : IsProbDist P := isProbDist_twoPointMix x₀ x₁ hp0.le hp1.le
  have hQ : IsProbDist Q := isProbDist_twoPointMix x₀ x₁ hq0.le hq1.le
  have hPQ : ∀ x : X, Q x = 0 → P x = 0 := fun x hQx ↦ by
    dsimp [Q, P] at hQx ⊢
    by_cases hx0 : x = x₀
    · subst hx0; simp [hx] at hQx; linarith
    · by_cases hx1 : x = x₁
      · subst hx1; simp [hx.symm] at hQx; linarith
      · simp [hx0, hx1]
  have hKx0 : K x₀ = diracDist y₀ := decomposableKernel_first x₀ x₁ y₀ y₁
  have hKx1 : K x₁ = diracDist y₁ := decomposableKernel_second hx y₀ y₁
  have hpushP : outputMarginal P K =
      fun y : Y ↦ p * diracDist y₀ y + (1 - p) * diracDist y₁ y := by
    ext y
    change outputMarginal (fun x ↦ p * diracDist x₀ x + (1 - p) * diracDist x₁ x) K y = _
    rw [outputMarginal_smul_add, outputMarginal_diracDist, outputMarginal_diracDist, hKx0, hKx1]
  have hpushQ : outputMarginal Q K =
      fun y : Y ↦ q * diracDist y₀ y + (1 - q) * diracDist y₁ y := by
    ext y
    change outputMarginal (fun x ↦ q * diracDist x₀ x + (1 - q) * diracDist x₁ x) K y = _
    rw [outputMarginal_smul_add, outputMarginal_diracDist, outputMarginal_diracDist, hKx0, hKx1]
  have hdivP : discreteFDiv f P Q = q * f (p / q) + (1 - q) * f ((1 - p) / (1 - q)) :=
    discreteFDiv_twoPointMix hx f p hq0 hq1
  have hdivKP : discreteFDiv f (outputMarginal P K) (outputMarginal Q K) =
      discreteFDiv f P Q := by
    rw [hpushP, hpushQ, hdivP]
    exact discreteFDiv_twoPointMix hy f p hq0 hq1
  have hdiv_ne : discreteFDiv f P Q ≠ 0 := by rwa [hdivP]
  exact ⟨P, hP, Q, hQ, hPQ, hdiv_ne, by rw [hdivKP, div_self hdiv_ne]⟩

/-- **Literal Theorem 2 counterexample (`sections/lowprivacy.tex:3-10`)**: the constant zero
generator `f = 0` is convex on `[0, ∞)`, infinitely differentiable (`ContDiff ℝ 2 f`), and satisfies
`f 1 = 0`, yet `sup_{K ∈ ℳ(ε, c)} η_f(K) = 0 ≠ 1` because every `discreteFDiv f P Q = 0`. -/
theorem thm2_literal_counterexample_zero [Fintype X] [Fintype Y] (ε c : ℝ) :
    let f : ℝ → ℝ := fun _ ↦ 0
    ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ ContDiff ℝ 2 f ∧
      sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = fDivContraction f K} = 0 := by
  refine ⟨convexOn_const 0 (convex_Ici 0), rfl, contDiff_const, ?_⟩
  have hzero : ∀ K : X → Y → ℝ, fDivContraction (fun _ : ℝ ↦ (0 : ℝ)) K = 0 := fun K ↦ by
    rw [fDivContraction_def, fDivContractionOn_def]
    have hemp : {r : ℝ | ∃ P ∈ {P : X → ℝ | IsProbDist P}, ∃ Q ∈ {P : X → ℝ | IsProbDist P},
        (∀ x : X, Q x = 0 → P x = 0) ∧ discreteFDiv (fun _ ↦ 0) P Q ≠ 0 ∧
        r = discreteFDiv (fun _ ↦ 0) (outputMarginal P K) (outputMarginal Q K) /
          discreteFDiv (fun _ ↦ 0) P Q} = ∅ := by
      ext r; simp [discreteFDiv_def]
    rw [hemp, Real.sSup_empty]
  set S : Set ℝ := {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c,
    r = fDivContraction (fun _ : ℝ ↦ (0 : ℝ)) K}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
  · have hsub : S = {0} := by
      ext r; refine ⟨?_, ?_⟩
      · rintro ⟨K, _, rfl⟩; simp [hzero K]
      · rintro rfl; obtain ⟨r₀, K, hK, hr₀⟩ := hne
        exact ⟨K, hK, by simp [hzero K]⟩
    rw [hsub, csSup_singleton]

/-- **Concrete `Fin 2` literal Theorem 2 counterexample (`sections/lowprivacy.tex:3-10`)**:
instantiates `thm2_literal_counterexample_zero` on `X = Fin 2`, `Y = Fin 2`, `c = 1 / 4`, and
`ε = Real.log 4`, showing that all stated Theorem 2 hypotheses hold while `sSup ... = 0`. -/
theorem thm2_literal_counterexample_zero_fin2 :
    let c : ℝ := 1 / 4
    let ε : ℝ := Real.log 4
    let f : ℝ → ℝ := fun _ ↦ 0
    1 < Fintype.card (Fin 2) ∧ 0 < c ∧ c ≤ 1 / 2 ∧ Real.log (2 / (2 * c)) ≤ ε ∧
      ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ ContDiff ℝ 2 f ∧
      sSup {r : ℝ | ∃ K ∈ pmlMechanismClass (Fin 2) (Fin 2) ε c,
        r = fDivContraction f K} = 0 := by
  dsimp only
  have hbase := thm2_literal_counterexample_zero (X := Fin 2) (Y := Fin 2) (Real.log 4) (1 / 4)
  dsimp only at hbase
  exact ⟨by decide, by norm_num, by norm_num, le_of_eq (congrArg Real.log (by norm_num)),
    hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2⟩

/-- **Repaired Theorem 2 (`\label{thm:fdivcontraction}`, general non-affine form)**: for
`1 < |X|`, `1 < |Y|`, `0 < c ≤ 1 / |X|`, and `log (2 / (|X| * c)) ≤ ε`, any convex generator `f`
on `[0, ∞)` with `f 1 = 0` that is not affine on `(0, ∞)` satisfies
`sSup {r | ∃ K ∈ ℳ(ε, c), r = fDivContraction f K} = 1`. -/
theorem sSup_fDivContraction_eq_one_of_nonAffine [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hnl : ¬ ∃ a : ℝ, ∀ t > 0, f t = a * (t - 1)) :
    sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = fDivContraction f K} = 1 := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := Fintype.exists_pair_of_one_lt_card hX
  obtain ⟨y₀, y₁, hy⟩ := Fintype.exists_pair_of_one_lt_card hY
  set S : Set ℝ := {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = fDivContraction f K}
  have hle : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨K, hK_mem, rfl⟩
    exact fDivContraction_le_one hf hf1 (mem_pmlMechanismClass_def_iff.mp hK_mem).1
  have hmem : (1 : ℝ) ∈ S :=
    ⟨decomposableKernel x₀ x₁ y₀ y₁,
      decomposableKernel_mem_pmlMechanismClass hx y₀ y₁ hc0 hc1 hε,
      (fDivContraction_decomposableKernel_of_nonAffine hx hy hf hf1 hnl).symm⟩
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hle) (le_csSup ⟨1, hle⟩ hmem)

/-- **Repaired Theorem 2 (`\label{thm:fdivcontraction}`, second-derivative non-degenerate form)**:
for convex `f` on `[0, ∞)` with `f 1 = 0` and non-vanishing second derivative
`∃ t₀ > 0, deriv (deriv f) t₀ ≠ 0`, `sSup {r | ∃ K ∈ ℳ(ε, c), r = fDivContraction f K} = 1`. -/
theorem sSup_fDivContraction_eq_one_of_secondDeriv_ne_zero [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf'' : ∃ t₀ > 0, deriv (deriv f) t₀ ≠ 0) :
    sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = fDivContraction f K} = 1 := by
  refine sSup_fDivContraction_eq_one_of_nonAffine hX hY hc0 hc1 hε hf hf1 ?_
  rintro ⟨a, ha⟩
  obtain ⟨t₀, ht₀, ht₀_ne⟩ := hf''
  have hderiv1 : ∀ t > 0, deriv f t = a := fun t ht ↦ by
    have hev : f =ᶠ[𝓝 t] fun u ↦ a * (u - 1) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun u hu ↦ ha u hu
    have hlin : HasDerivAt (fun u : ℝ ↦ a * (u - 1)) a t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul a
    exact hev.deriv_eq.trans hlin.deriv
  have hev1 : deriv f =ᶠ[𝓝 t₀] fun _ ↦ a :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht₀) fun t ht ↦ hderiv1 t ht
  exact ht₀_ne (hev1.deriv_eq.trans (deriv_const t₀ a))

/-- Any generator `f` with `f (3 / 2) + f (1 / 2) ≠ 0` is not affine with `f 1 = 0` on `(0, ∞)`. -/
lemma nonAffine_of_add_ne_zero {f : ℝ → ℝ} (hf_ne : f (3 / 2) + f (1 / 2) ≠ 0) :
    ¬ ∃ a : ℝ, ∀ t > 0, f t = a * (t - 1) := by
  rintro ⟨a, ha⟩
  apply hf_ne
  have h1 := ha (3 / 2) (by norm_num)
  have h2 := ha (1 / 2) (by norm_num)
  linarith

/-- Any strictly convex function `f` on `[0, ∞)` with `f 1 = 0` satisfies
`f (3 / 2) + f (1 / 2) ≠ 0`. -/
lemma add_ne_zero_of_strictConvexOn {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    f (3 / 2) + f (1 / 2) ≠ 0 := by
  have hlt := hf.2 (by norm_num : (3 / 2 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0) (by norm_num : (3 / 2 : ℝ) ≠ 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (3 / 2 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ) = 1 := by norm_num
  rw [hmid, hf1] at hlt; simp only [smul_eq_mul] at hlt; linarith

/-- Low-privacy $f$-divergence contraction theorem for generators with `f (3 / 2) + f (1 / 2) ≠ 0`.
-/
theorem sSup_fDivContraction_eq_one [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf_ne : f (3 / 2) + f (1 / 2) ≠ 0) :
    sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = fDivContraction f K} = 1 :=
  sSup_fDivContraction_eq_one_of_nonAffine hX hY hc0 hc1 hε hf hf1
    (nonAffine_of_add_ne_zero hf_ne)

/-- Low-privacy $f$-divergence contraction theorem for strictly convex generators on `[0, ∞)`. -/
theorem sSup_fDivContraction_eq_one_of_strictConvexOn [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = fDivContraction f K} = 1 :=
  sSup_fDivContraction_eq_one hX hY hc0 hc1 hε hf.convexOn hf1
    (add_ne_zero_of_strictConvexOn hf hf1)

/-- Convexity of the Pearson `χ²`-divergence generator `chiSqGen t = (t - 1)^2` on `[0, ∞)`. -/
lemma convexOn_chiSqGen : ConvexOn ℝ (Set.Ici 0) chiSqGen := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [chiSqGen_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
      a * b * (x - y) ^ 2 := by rw [hb_eq]; ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  linarith

/-- In the low-privacy regime `log (2 / (|X| * c)) ≤ ε`,
`sSup {r | ∃ K ∈ ℳ(ε, c), r = fDivContraction chiSqGen K} = 1`. -/
theorem sSup_fDivContraction_chiSqGen_eq_one [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε) :
    sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = fDivContraction chiSqGen K} = 1 :=
  sSup_fDivContraction_eq_one hX hY hc0 hc1 hε convexOn_chiSqGen
    (by simp [chiSqGen_apply]) (by simp [chiSqGen_apply]; norm_num)

/-- **Low-privacy TV contraction (`\label{thm:summary}`, low-privacy case)**:
in the regime `log (2 / (|X| * c)) ≤ ε`, `maxTVContraction X Y ε c = 1`. -/
theorem maxTVContraction_eq_one_of_log_two_div_le [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε) :
    maxTVContraction X Y ε c = 1 := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := Fintype.exists_pair_of_one_lt_card hX
  obtain ⟨y₀, y₁, hy⟩ := Fintype.exists_pair_of_one_lt_card hY
  have : Nonempty X := ⟨x₀⟩
  rw [maxTVContraction_eq_sSup_discreteDobrushinCoeff]
  set S : Set ℝ := {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = discreteDobrushinCoeff K}
  have hle : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨K, hK_mem, rfl⟩
    exact discreteDobrushinCoeff_le_one (mem_pmlMechanismClass_def_iff.mp hK_mem).1
  have hmem : (1 : ℝ) ∈ S :=
    ⟨decomposableKernel x₀ x₁ y₀ y₁,
      decomposableKernel_mem_pmlMechanismClass hx y₀ y₁ hc0 hc1 hε,
      (discreteDobrushinCoeff_decomposableKernel hx hy).symm⟩
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hle) (le_csSup ⟨1, hle⟩ hmem)

end LowPrivacyRegime

/-! ### 3. Markov Post-Processing and Binary Output Reduction -/

section BinaryOutputReduction

variable {X Y Z : Type*}

/-- Row evaluation of `InformationTheory.compKernel K K'` as `outputMarginal (K x) K'`. -/
lemma compKernel_row_eq_outputMarginal [Fintype Y] (K : X → Y → ℝ) (K' : Y → Z → ℝ) (x : X) :
    compKernel K K' x = outputMarginal (K x) K' := by
  ext z; rw [compKernel_apply, outputMarginal_apply]

/-- The composition `compKernel K K'` of two discrete Markov kernels is a discrete Markov
kernel. -/
theorem isDiscreteMarkovKernel_compKernel [Fintype Y] [Fintype Z]
    {K : X → Y → ℝ} {K' : Y → Z → ℝ}
    (hK : IsDiscreteMarkovKernel K) (hK' : IsDiscreteMarkovKernel K') :
    IsDiscreteMarkovKernel (compKernel K K') :=
  isDiscreteMarkovKernel_iff.mpr fun x ↦ by
    rw [compKernel_row_eq_outputMarginal]; exact isProbDist_outputMarginal (hK x) hK'

/-- Associativity of `outputMarginal` with `InformationTheory.compKernel`:
`outputMarginal P (compKernel K K') = outputMarginal (outputMarginal P K) K'`. -/
theorem outputMarginal_compKernel [Fintype X] [Fintype Y]
    (P : X → ℝ) (K : X → Y → ℝ) (K' : Y → Z → ℝ) :
    outputMarginal P (compKernel K K') = outputMarginal (outputMarginal P K) K' := by
  ext z
  simp_rw [outputMarginal_apply, compKernel_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Post-processing invariance of `satisfiesPMLOn`**: if `K` satisfies `ε`-PML on `𝒮` and
`K'` is a discrete Markov kernel, then `compKernel K K'` satisfies `ε`-PML on `𝒮`. -/
theorem satisfiesPMLOn_compKernel [Fintype X] [Fintype Y] [Fintype Z]
    {K : X → Y → ℝ} {K' : Y → Z → ℝ} {𝒮 : Set (X → ℝ)} {ε : ℝ}
    (hPML : satisfiesPMLOn K 𝒮 ε) (hK' : IsDiscreteMarkovKernel K') :
    satisfiesPMLOn (compKernel K K') 𝒮 ε := by
  rw [satisfiesPMLOn_iff] at hPML ⊢
  intro P hP x z
  rw [compKernel_apply, outputMarginal_compKernel, outputMarginal_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  calc K x y * K' y z
      ≤ (Real.exp ε * outputMarginal P K y) * K' y z :=
        mul_le_mul_of_nonneg_right (hPML P hP x y) (hK'.nonneg y z)
    _ = Real.exp ε * (outputMarginal P K y * K' y z) := by ring

/-- **Post-processing preservation of `pmlMechanismClass`**: if `K ∈ ℳ(ε, c)` and `K'` is a
discrete Markov kernel, then `compKernel K K' ∈ ℳ(ε, c)`. -/
theorem compKernel_mem_pmlMechanismClass [Fintype X] [Fintype Y] [Fintype Z]
    {K : X → Y → ℝ} {K' : Y → Z → ℝ} {ε c : ℝ}
    (hK_mem : K ∈ pmlMechanismClass X Y ε c) (hK' : IsDiscreteMarkovKernel K') :
    compKernel K K' ∈ pmlMechanismClass X Z ε c := by
  obtain ⟨hK, hPML⟩ := mem_pmlMechanismClass_def_iff.mp hK_mem
  exact mem_pmlMechanismClass_def_iff.mpr
    ⟨isDiscreteMarkovKernel_compKernel hK hK',
      by rw [satisfiesEpscPML_def] at hPML ⊢; exact satisfiesPMLOn_compKernel hPML hK'⟩

/-- Deterministic binary indicator kernel `K'_E : Y → Fin 2 → ℝ` mapping `y ∈ E` to `0` and
`y ∉ E` to `1`. -/
def eventIndicatorKernel [DecidableEq Y] (E : Finset Y) (y : Y) (z : Fin 2) : ℝ :=
  if z = 0 then (if y ∈ E then 1 else 0) else (if y ∈ E then 0 else 1)

/-- Definitional unfolding of `eventIndicatorKernel`. -/
lemma eventIndicatorKernel_def [DecidableEq Y] (E : Finset Y) :
    eventIndicatorKernel E = fun y z ↦
      if z = 0 then (if y ∈ E then 1 else 0) else (if y ∈ E then 0 else 1) := by rfl

/-- Pointwise evaluation of `eventIndicatorKernel`. -/
@[simp, grind =]
lemma eventIndicatorKernel_apply [DecidableEq Y] (E : Finset Y) (y : Y) (z : Fin 2) :
    eventIndicatorKernel E y z =
      if z = 0 then (if y ∈ E then 1 else 0) else (if y ∈ E then 0 else 1) := by rfl

/-- `eventIndicatorKernel E` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_eventIndicatorKernel [DecidableEq Y] (E : Finset Y) :
    IsDiscreteMarkovKernel (eventIndicatorKernel E) := by
  rw [isDiscreteMarkovKernel_iff]; intro y; rw [isProbDist_iff]
  refine ⟨fun z ↦ by rw [eventIndicatorKernel_apply]; split_ifs <;> norm_num, ?_⟩
  rw [Fin.sum_univ_two, eventIndicatorKernel_apply, eventIndicatorKernel_apply]
  by_cases hy : y ∈ E <;> simp [hy]

/-- Evaluation of `compKernel K (eventIndicatorKernel E) x 0` as `∑ y ∈ E, K x y`. -/
lemma compKernel_eventIndicatorKernel_zero [Fintype Y] [DecidableEq Y]
    (E : Finset Y) (K : X → Y → ℝ) (x : X) :
    compKernel K (eventIndicatorKernel E) x 0 = ∑ y ∈ E, K x y := by
  rw [compKernel_apply, ← Finset.sum_subset (Finset.subset_univ E)]
  · exact Finset.sum_congr rfl fun y hy ↦ by simp [eventIndicatorKernel_apply, hy]
  · intro y _ hy; simp [eventIndicatorKernel_apply, hy]

/-- For a discrete Markov kernel `K`, `compKernel K (eventIndicatorKernel E) x 1` equals
`1 - ∑ y ∈ E, K x y`. -/
lemma compKernel_eventIndicatorKernel_one [Fintype Y] [DecidableEq Y]
    (E : Finset Y) {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) (x : X) :
    compKernel K (eventIndicatorKernel E) x 1 = 1 - ∑ y ∈ E, K x y := by
  have hprob : IsProbDist (compKernel K (eventIndicatorKernel E) x) :=
    (isDiscreteMarkovKernel_compKernel hK (isDiscreteMarkovKernel_eventIndicatorKernel E)) x
  have hsum := hprob.sum_eq_one
  rw [Fin.sum_univ_two, compKernel_eventIndicatorKernel_zero] at hsum; linarith

/-- Total variation distance on `Fin 2` between binary probability distributions `P, Q` equals
`|P 0 - Q 0|`. -/
lemma finTvDist_fin2_eq_abs_sub_zero {P Q : Fin 2 → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    finTvDist P Q = |P 0 - Q 0| := by
  have hPsum := hP.sum_eq_one
  have hQsum := hQ.sum_eq_one
  rw [Fin.sum_univ_two] at hPsum hQsum
  have h1 : P 1 - Q 1 = -(P 0 - Q 0) := by linarith
  rw [finTvDist_apply, Fin.sum_univ_two, h1, abs_neg]; ring

/-- **Scheffe event binary reduction**: for any discrete Markov kernel `K` and `x, x' : X`,
composing `K` with `eventIndicatorKernel` for `E = {y | K x' y ≤ K x y}` preserves
`finTvDist (K x) (K x')`. -/
theorem finTvDist_compKernel_eventIndicatorKernel [Fintype Y] [DecidableEq Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) (x x' : X) :
    let E := Finset.univ.filter (fun y : Y ↦ K x' y ≤ K x y)
    finTvDist (compKernel K (eventIndicatorKernel E) x)
      (compKernel K (eventIndicatorKernel E) x') =
      finTvDist (K x) (K x') := by
  intro E
  have hE : IsDiscreteMarkovKernel (eventIndicatorKernel E) :=
    isDiscreteMarkovKernel_eventIndicatorKernel E
  have hKB := isDiscreteMarkovKernel_compKernel hK hE
  rw [finTvDist_fin2_eq_abs_sub_zero (hKB x) (hKB x'),
    compKernel_eventIndicatorKernel_zero, compKernel_eventIndicatorKernel_zero,
    ← Finset.sum_sub_distrib, ← finTvDist_eq_sum_filter_sub (hK x) (hK x'),
    abs_of_nonneg (finTvDist_nonneg (K x) (K x'))]

/-- **Lemma 3**: for any nonempty finite input alphabet `X` and finite
output alphabet `Y` with `1 < |Y|`, `maxTVContraction X Y ε c = maxTVContraction X (Fin 2) ε c`. -/
theorem maxTVContraction_eq_maxTVContraction_fin2 [Fintype X] [Nonempty X] [Fintype Y]
    (hY : 1 < Fintype.card Y) (ε c : ℝ) :
    maxTVContraction X Y ε c = maxTVContraction X (Fin 2) ε c := by
  classical
  rw [maxTVContraction_eq_sSup_discreteDobrushinCoeff,
    maxTVContraction_eq_sSup_discreteDobrushinCoeff]
  set SY : Set ℝ := {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = discreteDobrushinCoeff K}
  set S2 : Set ℝ :=
    {r : ℝ | ∃ K ∈ pmlMechanismClass X (Fin 2) ε c, r = discreteDobrushinCoeff K}
  have hSY_bdd : BddAbove SY := ⟨1, by
    rintro r ⟨K, hK, rfl⟩
    exact discreteDobrushinCoeff_le_one (mem_pmlMechanismClass_def_iff.mp hK).1⟩
  have hS2_bdd : BddAbove S2 := ⟨1, by
    rintro r ⟨K, hK, rfl⟩
    exact discreteDobrushinCoeff_le_one (mem_pmlMechanismClass_def_iff.mp hK).1⟩
  obtain ⟨y₀, y₁, hy⟩ := Fintype.exists_pair_of_one_lt_card hY
  let Kemb : Fin 2 → Y → ℝ := fun z y ↦ if z = 0 then diracDist y₀ y else diracDist y₁ y
  have hKemb : IsDiscreteMarkovKernel Kemb := by
    rw [isDiscreteMarkovKernel_iff]; intro z
    fin_cases z
    · exact isProbDist_diracDist y₀
    · exact isProbDist_diracDist y₁
  have hS2_sub_SY : S2 ⊆ SY := by
    rintro r ⟨Kbin, hKbin_mem, rfl⟩
    refine ⟨compKernel Kbin Kemb, compKernel_mem_pmlMechanismClass hKbin_mem hKemb, ?_⟩
    have htv_eq : ∀ x x' : X,
        finTvDist (compKernel Kbin Kemb x) (compKernel Kbin Kemb x') =
          finTvDist (Kbin x) (Kbin x') := fun x x' ↦ by
      have h1 := (Finset.add_sum_erase Finset.univ
        (fun y : Y ↦ |compKernel Kbin Kemb x y - compKernel Kbin Kemb x' y|)
        (Finset.mem_univ y₀)).symm
      have hy1_mem : y₁ ∈ Finset.univ.erase y₀ :=
        Finset.mem_erase.mpr ⟨hy.symm, Finset.mem_univ y₁⟩
      have h2 := (Finset.add_sum_erase (Finset.univ.erase y₀)
        (fun y : Y ↦ |compKernel Kbin Kemb x y - compKernel Kbin Kemb x' y|)
        hy1_mem).symm
      have hrest : ∑ y ∈ (Finset.univ.erase y₀).erase y₁,
          |compKernel Kbin Kemb x y - compKernel Kbin Kemb x' y| = 0 :=
        Finset.sum_eq_zero fun y hy_mem ↦ by
          have hne1 : y ≠ y₁ := (Finset.mem_erase.mp hy_mem).1
          have hne0 : y ≠ y₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
          simp [compKernel_apply, Kemb, diracDist_apply, hne0, hne1]
      have hy0_eq : ∀ z : X, compKernel Kbin Kemb z y₀ = Kbin z 0 := fun z ↦ by
        simp [compKernel_apply, Kemb, diracDist_apply, hy]
      have hy1_eq : ∀ z : X, compKernel Kbin Kemb z y₁ = Kbin z 1 := fun z ↦ by
        simp [compKernel_apply, Kemb, diracDist_apply, hy.symm]
      rw [finTvDist_apply (compKernel Kbin Kemb x), h1, h2, hrest, add_zero,
        hy0_eq x, hy0_eq x', hy1_eq x, hy1_eq x', finTvDist_apply (Kbin x), Fin.sum_univ_two]
    rw [discreteDobrushinCoeff_def, discreteDobrushinCoeff_def]; congr 1; ext s; simp_rw [htv_eq]
  rcases SY.eq_empty_or_nonempty with hemp | hSY_ne
  · have hS2_emp : S2 = ∅ := Set.eq_empty_of_subset hS2_sub_SY hemp
    rw [hemp, hS2_emp]
  · refine le_antisymm (csSup_le hSY_ne ?_) (csSup_le_csSup hSY_bdd ?_ hS2_sub_SY)
    · rintro r ⟨K, hK_mem, rfl⟩
      have hK : IsDiscreteMarkovKernel K := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
      obtain ⟨x, x', hEq⟩ := exists_eq_discreteDobrushinCoeff K
      let E := Finset.univ.filter (fun y : Y ↦ K x' y ≤ K x y)
      let Kbin := compKernel K (eventIndicatorKernel E)
      have hKbin_mem : Kbin ∈ pmlMechanismClass X (Fin 2) ε c :=
        compKernel_mem_pmlMechanismClass hK_mem (isDiscreteMarkovKernel_eventIndicatorKernel E)
      rw [hEq, ← finTvDist_compKernel_eventIndicatorKernel hK x x']
      exact (finTvDist_le_discreteDobrushinCoeff Kbin x x').trans
        (le_csSup hS2_bdd ⟨Kbin, hKbin_mem, rfl⟩)
    · rcases hSY_ne with ⟨r, K, hK_mem, rfl⟩
      let Kbin := compKernel K (eventIndicatorKernel (∅ : Finset Y))
      exact ⟨discreteDobrushinCoeff Kbin, Kbin,
        compKernel_mem_pmlMechanismClass hK_mem (isDiscreteMarkovKernel_eventIndicatorKernel ∅),
        rfl⟩

end BinaryOutputReduction

/-! ### 4. Binary-Output Kernel Parameterization -/

section BinaryMechanismParameterization

variable {X Y : Type*}

/-- Binary-output kernel `[p, 1 - p] : X → Fin 2 → ℝ` parameterized by its first column
`p : X → ℝ`. -/
def binaryVecKernel (p : X → ℝ) (x : X) (y : Fin 2) : ℝ :=
  if y = 0 then p x else 1 - p x

/-- Definitional unfolding of `binaryVecKernel`. -/
lemma binaryVecKernel_def (p : X → ℝ) :
    binaryVecKernel p = fun x y ↦ if y = 0 then p x else 1 - p x := by rfl

/-- Pointwise evaluation of `binaryVecKernel`. -/
@[simp, grind =]
lemma binaryVecKernel_apply (p : X → ℝ) (x : X) (y : Fin 2) :
    binaryVecKernel p x y = if y = 0 then p x else 1 - p x := by rfl

/-- Evaluation of `binaryVecKernel p x` at output `0 : Fin 2`. -/
lemma binaryVecKernel_zero (p : X → ℝ) (x : X) : binaryVecKernel p x 0 = p x := by rfl

/-- Evaluation of `binaryVecKernel p x` at output `1 : Fin 2`. -/
lemma binaryVecKernel_one (p : X → ℝ) (x : X) : binaryVecKernel p x 1 = 1 - p x := by rfl

/-- `binaryVecKernel p` is a discrete Markov kernel iff `0 ≤ p x ∧ p x ≤ 1` for all `x`. -/
theorem isDiscreteMarkovKernel_binaryVecKernel_iff {p : X → ℝ} :
    IsDiscreteMarkovKernel (binaryVecKernel p) ↔ ∀ x : X, 0 ≤ p x ∧ p x ≤ 1 := by
  rw [isDiscreteMarkovKernel_iff]
  refine forall_congr' fun x ↦ ?_
  rw [isProbDist_iff]
  refine ⟨fun ⟨hnn, _⟩ ↦
      ⟨by simpa using hnn 0, by linarith [show 0 ≤ 1 - p x by simpa using hnn 1]⟩,
    fun ⟨hp0, hp1⟩ ↦ ⟨fun y ↦ by fin_cases y <;> simp [hp0, hp1], by simp [Fin.sum_univ_two]⟩⟩

/-- Every discrete Markov kernel `K : X → Fin 2 → ℝ` equals `binaryVecKernel (fun x ↦ K x 0)`. -/
lemma eq_binaryVecKernel_of_isDiscreteMarkovKernel {K : X → Fin 2 → ℝ}
    (hK : IsDiscreteMarkovKernel K) :
    K = binaryVecKernel (fun x ↦ K x 0) := by
  ext x y
  have hsum := (hK x).sum_eq_one
  rw [Fin.sum_univ_two] at hsum
  fin_cases y <;> simp; linarith

/-- Pairwise row total variation distance for `binaryVecKernel p`:
`finTvDist (binaryVecKernel p x) (binaryVecKernel p x') = |p x - p x'|`. -/
@[simp]
theorem finTvDist_binaryVecKernel (p : X → ℝ) (x x' : X) :
    finTvDist (binaryVecKernel p x) (binaryVecKernel p x') = |p x - p x'| := by
  rw [finTvDist_apply, Fin.sum_univ_two, binaryVecKernel_zero, binaryVecKernel_zero,
    binaryVecKernel_one, binaryVecKernel_one,
    show 1 - p x - (1 - p x') = -(p x - p x') by ring, abs_neg]; ring

/-- Dobrushin coefficient of `binaryVecKernel p` on nonempty finite `X`:
`discreteDobrushinCoeff (binaryVecKernel p) = sup' p - inf' p`. -/
theorem discreteDobrushinCoeff_binaryVecKernel [Fintype X] [Nonempty X] (p : X → ℝ) :
    discreteDobrushinCoeff (binaryVecKernel p) =
      Finset.sup' Finset.univ Finset.univ_nonempty p -
        Finset.inf' Finset.univ Finset.univ_nonempty p := by
  apply le_antisymm
  · rw [discreteDobrushinCoeff_le_iff]; intro x x'
    rw [finTvDist_binaryVecKernel, abs_sub_le_iff]
    have hx_le : p x ≤ Finset.sup' Finset.univ Finset.univ_nonempty p :=
      Finset.le_sup' p (Finset.mem_univ x)
    have hx'_le : p x' ≤ Finset.sup' Finset.univ Finset.univ_nonempty p :=
      Finset.le_sup' p (Finset.mem_univ x')
    have hinf_x : Finset.inf' Finset.univ Finset.univ_nonempty p ≤ p x :=
      Finset.inf'_le p (Finset.mem_univ x)
    have hinf_x' : Finset.inf' Finset.univ Finset.univ_nonempty p ≤ p x' :=
      Finset.inf'_le p (Finset.mem_univ x')
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨xMax, _, hxMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
    obtain ⟨xMin, _, hxMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
    have hle : Finset.inf' Finset.univ Finset.univ_nonempty p ≤
        Finset.sup' Finset.univ Finset.univ_nonempty p := by
      rw [hxMin]; exact Finset.le_sup' p (Finset.mem_univ xMin)
    have htv : finTvDist (binaryVecKernel p xMax) (binaryVecKernel p xMin) =
        Finset.sup' Finset.univ Finset.univ_nonempty p -
          Finset.inf' Finset.univ Finset.univ_nonempty p := by
      rw [finTvDist_binaryVecKernel, ← hxMax, ← hxMin, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [← htv]; exact finTvDist_le_discreteDobrushinCoeff (binaryVecKernel p) xMax xMin

/-- First column PML constraint functional
`F₁(p) = sup' p - exp ε * (c * ∑ x, p x + (1 - |X| * c) * inf' p)`. -/
noncomputable def binaryF1 (X : Type*) [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty p -
    Real.exp ε * (c * (∑ x : X, p x) +
      (1 - (Fintype.card X : ℝ) * c) * Finset.inf' Finset.univ Finset.univ_nonempty p)

/-- Definitional unfolding of `binaryF1`. -/
lemma binaryF1_def (X : Type*) [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) :
    binaryF1 X ε c p =
      Finset.sup' Finset.univ Finset.univ_nonempty p -
        Real.exp ε * (c * (∑ x : X, p x) +
          (1 - (Fintype.card X : ℝ) * c) *
            Finset.inf' Finset.univ Finset.univ_nonempty p) := by rfl

/-- Pointwise evaluation of `binaryF1`. -/
@[simp, grind =]
lemma binaryF1_apply [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) :
    binaryF1 X ε c p =
      Finset.sup' Finset.univ Finset.univ_nonempty p -
        Real.exp ε * (c * (∑ x : X, p x) +
          (1 - (Fintype.card X : ℝ) * c) *
            Finset.inf' Finset.univ Finset.univ_nonempty p) := by rfl

/-- Second column PML constraint functional
`F₂(p) = (1 - inf' p) - exp ε * (c * ∑ x, (1 - p x) + (1 - |X| * c) * (1 - sup' p))`. -/
noncomputable def binaryF2 (X : Type*) [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) : ℝ :=
  (1 - Finset.inf' Finset.univ Finset.univ_nonempty p) -
    Real.exp ε * (c * (∑ x : X, (1 - p x)) +
      (1 - (Fintype.card X : ℝ) * c) * (1 - Finset.sup' Finset.univ Finset.univ_nonempty p))

/-- Definitional unfolding of `binaryF2`. -/
lemma binaryF2_def (X : Type*) [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) :
    binaryF2 X ε c p =
      (1 - Finset.inf' Finset.univ Finset.univ_nonempty p) -
        Real.exp ε * (c * (∑ x : X, (1 - p x)) +
          (1 - (Fintype.card X : ℝ) * c) *
            (1 - Finset.sup' Finset.univ Finset.univ_nonempty p)) := by rfl

/-- Pointwise evaluation of `binaryF2`. -/
@[simp, grind =]
lemma binaryF2_apply [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) :
    binaryF2 X ε c p =
      (1 - Finset.inf' Finset.univ Finset.univ_nonempty p) -
        Real.exp ε * (c * (∑ x : X, (1 - p x)) +
          (1 - (Fintype.card X : ℝ) * c) *
            (1 - Finset.sup' Finset.univ Finset.univ_nonempty p)) := by rfl

private lemma sup'_one_sub [Fintype X] [Nonempty X] (p : X → ℝ) :
    Finset.sup' Finset.univ Finset.univ_nonempty (fun x ↦ 1 - p x) =
      1 - Finset.inf' Finset.univ Finset.univ_nonempty p := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro x hx; linarith [Finset.inf'_le p hx]
  · obtain ⟨xMin, hxMin_mem, hxMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
    rw [hxMin]; exact Finset.le_sup' (fun x ↦ 1 - p x) hxMin_mem

private lemma inf'_one_sub [Fintype X] [Nonempty X] (p : X → ℝ) :
    Finset.inf' Finset.univ Finset.univ_nonempty (fun x ↦ 1 - p x) =
      1 - Finset.sup' Finset.univ Finset.univ_nonempty p := by
  apply le_antisymm
  · obtain ⟨xMax, hxMax_mem, hxMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
    rw [hxMax]; exact Finset.inf'_le (fun x ↦ 1 - p x) hxMax_mem
  · rw [Finset.le_inf'_iff]; intro x hx; linarith [Finset.le_sup' p hx]

/-- Column-complement symmetry `binaryF2 X ε c p = binaryF1 X ε c (fun x ↦ 1 - p x)`. -/
theorem binaryF2_eq_binaryF1_one_sub [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) :
    binaryF2 X ε c p = binaryF1 X ε c (fun x ↦ 1 - p x) := by
  rw [binaryF1_apply, binaryF2_apply, sup'_one_sub, inf'_one_sub]

/-- Exact sum identity `F₁(p) + F₂(p) = (1 + exp ε * (1 - |X| * c)) * (sup' p - inf' p) -
(exp ε - 1)`. -/
theorem binaryF1_add_binaryF2 [Fintype X] [Nonempty X] (ε c : ℝ) (p : X → ℝ) :
    binaryF1 X ε c p + binaryF2 X ε c p =
      (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c)) *
        (Finset.sup' Finset.univ Finset.univ_nonempty p -
          Finset.inf' Finset.univ Finset.univ_nonempty p) -
        (Real.exp ε - 1) := by
  have hsum : ∑ x : X, (1 - p x) = (Fintype.card X : ℝ) - ∑ x : X, p x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [binaryF1_apply, binaryF2_apply, hsum]; ring

/-- Binary feasible set `ℱ(ε, c) = {p ∈ [0, 1]^X | F₁(p) ≤ 0 ∧ F₂(p) ≤ 0}` characterizing
binary-output `(ε, c)`-PML mechanisms. -/
def binaryFeasibleSet (X : Type*) [Fintype X] [Nonempty X] (ε c : ℝ) : Set (X → ℝ) :=
  {p | (∀ x : X, 0 ≤ p x ∧ p x ≤ 1) ∧ binaryF1 X ε c p ≤ 0 ∧ binaryF2 X ε c p ≤ 0}

/-- Definitional unfolding of `binaryFeasibleSet`. -/
lemma binaryFeasibleSet_def (X : Type*) [Fintype X] [Nonempty X] (ε c : ℝ) :
    binaryFeasibleSet X ε c =
      {p | (∀ x : X, 0 ≤ p x ∧ p x ≤ 1) ∧ binaryF1 X ε c p ≤ 0 ∧
        binaryF2 X ε c p ≤ 0} := by rfl

/-- Membership characterization for `binaryFeasibleSet`. -/
@[simp, grind =]
lemma mem_binaryFeasibleSet_iff [Fintype X] [Nonempty X] {ε c : ℝ} {p : X → ℝ} :
    p ∈ binaryFeasibleSet X ε c ↔
      (∀ x : X, 0 ≤ p x ∧ p x ≤ 1) ∧ binaryF1 X ε c p ≤ 0 ∧ binaryF2 X ε c p ≤ 0 := Iff.rfl

/-- For `0 ≤ c ≤ 1 / |X|`, `binaryVecKernel p ∈ pmlMechanismClass X (Fin 2) ε c` iff
`p ∈ binaryFeasibleSet X ε c`. -/
theorem binaryVecKernel_mem_pmlMechanismClass_iff [Fintype X] [Nonempty X]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) {p : X → ℝ} :
    binaryVecKernel p ∈ pmlMechanismClass X (Fin 2) ε c ↔ p ∈ binaryFeasibleSet X ε c := by
  rw [mem_pmlMechanismClass_iff_sup'_le hc0 hc1, mem_binaryFeasibleSet_iff,
    isDiscreteMarkovKernel_binaryVecKernel_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Fin.forall_fin_two, binaryF1_apply, binaryF2_eq_binaryF1_one_sub, binaryF1_apply,
    sub_nonpos, sub_nonpos]
  simp_rw [binaryVecKernel_zero, binaryVecKernel_one]

end BinaryMechanismParameterization

end Papers.arxiv_2601_09498
