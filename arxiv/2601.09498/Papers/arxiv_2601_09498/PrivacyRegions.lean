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

public import Papers.arxiv_2601_09498.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.Defs
public import Mathlib.Analysis.Convex.Hull

/-!
# Local Privacy Regions, $(\varepsilon, c)$-PML Mechanisms, and Contraction Invariance

This module formalizes Sections I, II-B, III-A, and Appendices A, B, and D (Lemma 4) of
Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, and Mikael Skoglund, *Dobrushin Coefficients
of Private Mechanisms Beyond Local Differential Privacy* (`arXiv:2601.09498v2`):

1. **Local differential privacy, Kairouz--Oh--Viswanath bound, and Section I kernels**:
   `ldpPairRatio`, `ldpMaxRatio`, `satisfiesLDP` (with equivalences to
   `InformationTheory.IsPureLocalDP` and `InformationTheory.IsPureDP`),
   `discreteDobrushinCoeff_le_of_satisfiesLDP`, and the $4 \times 4$
   kernels `introK1` and `introK2` (`introK1_mem_pmlMechanismClass`,
   `not_introK2_mem_pmlMechanismClass`).
2. **Pointwise maximal leakage, Definition 1, and Proposition 1**:
   `pmlRatioENNReal`, `pmlOutcomeMaxRatio` (bridged to `InformationTheory.pmlLikelihoodSup`),
   `pointwiseMaximalLeakage_eq_gainFuncView`, `pointwiseMaximalLeakage_eq_randFuncView`,
   `satisfiesPMLOn` (bridged to `InformationTheory.IsEpsPML`), `interiorSimplex`,
   `satisfiesLDP_iff_satisfiesPMLOn_interiorSimplex`, and `ldpMaxRatio_eq_iSup_pmlOutcomeMaxRatio`.
3. **Prior regions $\mathcal{Q}_X(c)$, Definition 2, Lemma 4,
   Proposition 3, and Lemma 1**:
   `priorRegion`, `vertexPrior`, `localLeakageCapacity`, `satisfiesEpscPML`, `pmlMechanismClass`,
   linear and extreme-point characterizations, subset-disclosure limits, column-zero bounds
   (`\label{lem:privacyregion}`,
   `card_zero_column_lt_of_lt_neg_log`, `card_zero_column_lt_of_mem_pmlMechanismClass`) together
   with the literal zero-column counterexample (`lemma1_literal_counterexample_zero_column`).
4. **Maximal TV contraction and Lemma 2**:
   `maxTVContraction`, `tvContractionOn_priorRegion_eq_tvContraction`,
   `maxTVContraction_eq_sSup_tvContractionOn_priorRegion`, and `xiCoeff`.

## Source correspondence

- Section I (`sections/intro.tex`, $K_1, K_2$):
  `ldpPairRatio`, `ldpMaxRatio`, `satisfiesLDP`, `introK1`, `introK2`,
  `introK1_mem_pmlMechanismClass`, `not_introK2_mem_pmlMechanismClass`.
- Section II (`sections/preliminaries.tex`, Definition 1 `\label{def:PMLgainfunc}` at lines 23--30
  and footnote 1 at line 32):
  `discreteDobrushinCoeff_le_of_satisfiesLDP`, `pointwiseMaximalLeakage_eq_gainFuncView`,
  `pointwiseMaximalLeakage_eq_randFuncView`, `satisfiesLDP_iff_satisfiesPMLOn_interiorSimplex`,
  `ldpMaxRatio_eq_iSup_pmlOutcomeMaxRatio`.
- Section III-A (`sections/privacyregions.tex`, Definition 2 `\label{def:epscPML}` at lines 6--16,
  Lemma 1 `\label{lem:privacyregion}` at lines 20--23) and Appendices A, B, D
  (`sections/appendix.tex`):
  `priorRegion`, `localLeakageCapacity`, `satisfiesEpscPML`, `pmlMechanismClass`,
  `mem_pmlMechanismClass_iff`, `mem_pmlMechanismClass_iff_sup'_le`,
  `outputMarginal_eq_zero_of_isEpsPML_subset_disclosure`,
  `eq_zero_of_isEpsPML_subset_disclosure`, `subset_disclosure_zero_of_pml`,
  `card_zero_column_lt_of_lt_neg_log`, `card_zero_column_lt_of_mem_pmlMechanismClass`,
  `lemma1_literal_counterexample_zero_column`, `maxTVContraction`,
  `tvContractionOn_priorRegion_eq_tvContraction`, `xiCoeff`.

## Formalization notes

- `sections/privacyregions.tex:20-23` (Lemma 1): the prose statement omits the non-trivial column
  assumption `∃ x, 0 < K x y` (and `1 ≤ l`); `lemma1_literal_counterexample_zero_column` exhibits
  an all-zero unused column on `Fin 2`, while `card_zero_column_lt_of_lt_neg_log` and
  `card_zero_column_lt_of_mem_pmlMechanismClass` give the sharp repaired statements.
-/

public section

open ProbabilityTheory InformationTheory PaperLib.InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_09498

/-! ### 1. Local Differential Privacy, Kairouz Bound, and Section I $4 \times 4$ Kernels -/

section LocalDifferentialPrivacy

variable {X Y : Type*}

/-- Extended-nonnegative pairwise likelihood ratio `K x y / K x' y ∈ [0, ∞]` with zero guard
(`0` when `K x y ≤ 0`, `⊤` when `K x y > 0 ≥ K x' y`). -/
noncomputable def ldpPairRatio (K : X → Y → ℝ) (x x' : X) (y : Y) : ℝ≥0∞ :=
  if K x y ≤ 0 then 0 else if K x' y ≤ 0 then ⊤ else ENNReal.ofReal (K x y / K x' y)

/-- Definitional unfolding of `ldpPairRatio`. -/
lemma ldpPairRatio_def (K : X → Y → ℝ) (x x' : X) (y : Y) :
    ldpPairRatio K x x' y =
      if K x y ≤ 0 then 0 else if K x' y ≤ 0 then ⊤ else ENNReal.ofReal (K x y / K x' y) := by
  rfl

/-- Supremum pairwise likelihood ratio `⨆ x x' y, ldpPairRatio K x x' y` in `[0, ∞]`. -/
noncomputable def ldpMaxRatio (K : X → Y → ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (x' : X) (y : Y), ldpPairRatio K x x' y

/-- Definitional unfolding of `ldpMaxRatio`. -/
lemma ldpMaxRatio_def (K : X → Y → ℝ) :
    ldpMaxRatio K = ⨆ (x : X) (x' : X) (y : Y), ldpPairRatio K x x' y := by rfl

/-- A kernel `K : X → Y → ℝ` satisfies `ε`-local differential privacy (`ε`-LDP) if
`K x y ≤ Real.exp ε * K x' y` for all `x, x' : X` and `y : Y`. -/
def satisfiesLDP (K : X → Y → ℝ) (ε : ℝ) : Prop :=
  ∀ x x' : X, ∀ y : Y, K x y ≤ Real.exp ε * K x' y

/-- Definitional unfolding of `satisfiesLDP`. -/
lemma satisfiesLDP_def (K : X → Y → ℝ) (ε : ℝ) :
    satisfiesLDP K ε = (∀ x x' : X, ∀ y : Y, K x y ≤ Real.exp ε * K x' y) := by rfl

/-- Pointwise characterization of `satisfiesLDP`. -/
@[simp, grind =]
lemma satisfiesLDP_iff {K : X → Y → ℝ} {ε : ℝ} :
    satisfiesLDP K ε ↔ ∀ x x' : X, ∀ y : Y, K x y ≤ Real.exp ε * K x' y := Iff.rfl

/-- Equivalence between `satisfiesLDP K ε` and `InformationTheory.IsPureLocalDP K ε`. -/
theorem satisfiesLDP_iff_isPureLocalDP (K : X → Y → ℝ) (ε : ℝ) :
    satisfiesLDP K ε ↔ IsPureLocalDP K ε := by
  rw [satisfiesLDP_iff, isPureLocalDP_iff_pointwise]

/-- Equivalence between `satisfiesLDP K ε` and `InformationTheory.IsPureDP` under universal
adjacency. -/
theorem satisfiesLDP_iff_isPureDP (K : X → Y → ℝ) (ε : ℝ) :
    satisfiesLDP K ε ↔ IsPureDP (fun _ _ : X ↦ True) K ε := by
  rw [satisfiesLDP_iff_isPureLocalDP, isPureLocalDP_iff, isLocalDP_iff_isApproxDP, isPureDP_iff]

/-- For a discrete Markov kernel `K`, `satisfiesLDP K ε ↔ ldpMaxRatio K ≤ ofReal (exp ε)`. -/
theorem satisfiesLDP_iff_ldpMaxRatio_le [Fintype Y] {K : X → Y → ℝ}
    (hK : IsDiscreteMarkovKernel K) (ε : ℝ) :
    satisfiesLDP K ε ↔ ldpMaxRatio K ≤ ENNReal.ofReal (Real.exp ε) := by
  rw [satisfiesLDP_iff, ldpMaxRatio_def, iSup_le_iff]; simp_rw [iSup_le_iff]
  refine forall₃_congr fun x x' y ↦ ?_
  rw [ldpPairRatio_def]
  by_cases hxy : K x y ≤ 0
  · simp only [hxy, ↓reduceIte, zero_le, iff_true]
    exact hxy.trans (mul_nonneg (Real.exp_pos ε).le (hK.nonneg x' y))
  · push Not at hxy
    simp only [not_le.mpr hxy, ↓reduceIte]
    by_cases hx'y : K x' y ≤ 0
    · have hx'0 : K x' y = 0 := le_antisymm hx'y (hK.nonneg x' y)
      simp [hx'0, not_le.mpr hxy, ENNReal.ofReal_ne_top]
    · push Not at hx'y
      simp only [not_le.mpr hx'y, ↓reduceIte]
      rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos ε).le, div_le_iff₀ hx'y]

/-- **Kairouz--Oh--Viswanath LDP contraction bound**:
if `K` is `ε`-LDP, then `discreteDobrushinCoeff K ≤ (exp ε - 1) / (exp ε + 1)`. -/
theorem discreteDobrushinCoeff_le_of_satisfiesLDP [Finite X] [Nonempty X] [Fintype Y]
    {K : X → Y → ℝ} {ε : ℝ} (hK : IsDiscreteMarkovKernel K) (hLDP : satisfiesLDP K ε) :
    discreteDobrushinCoeff K ≤ (Real.exp ε - 1) / (Real.exp ε + 1) := by
  have hPure : IsPureDP (fun _ _ : X ↦ True) K ε := (satisfiesLDP_iff_isPureDP K ε).mp hLDP
  exact discreteDobrushinCoeff_le_iff.mpr fun x x' ↦
    hPure.finTvDist_le trivial trivial (hK x) (hK x')

/-- Section I $4 \times 4$ Markov kernel `K₁` (`sections/intro.tex:21-26`), placing `0` at
`y = (x + 3) % 4` (`(0, 3), (1, 0), (2, 1), (3, 2)`) and `1 / 3` elsewhere. -/
noncomputable def introK1 (x y : Fin 4) : ℝ :=
  if (y : ℕ) = ((x : ℕ) + 3) % 4 then 0 else 1 / 3

/-- Definitional unfolding of `introK1`. -/
lemma introK1_def :
    introK1 = fun x y : Fin 4 ↦ if (y : ℕ) = ((x : ℕ) + 3) % 4 then 0 else 1 / 3 := by rfl

/-- Section I $4 \times 4$ identity Markov kernel `K₂ = I₄` (`sections/intro.tex:27-32`). -/
def introK2 (x y : Fin 4) : ℝ := if x = y then 1 else 0

/-- Definitional unfolding of `introK2`. -/
lemma introK2_def : introK2 = fun x y : Fin 4 ↦ if x = y then 1 else 0 := by rfl

/-- `introK2` agrees pointwise with `InformationTheory.idKernel` on `Fin 4`. -/
lemma introK2_eq_idKernel (x y : Fin 4) : introK2 x y = idKernel x y := by
  rw [introK2_def, idKernel_eq_ite]

/-- `introK1` is a discrete Markov kernel on `Fin 4`. -/
lemma isDiscreteMarkovKernel_introK1 : IsDiscreteMarkovKernel introK1 := by
  rw [isDiscreteMarkovKernel_iff]; intro x; rw [isProbDist_iff]
  refine ⟨fun y ↦ by dsimp [introK1]; split_ifs <;> norm_num, ?_⟩
  fin_cases x <;> simp [Fin.sum_univ_four, introK1] <;> norm_num

/-- `introK2` is a discrete Markov kernel on `Fin 4`. -/
lemma isDiscreteMarkovKernel_introK2 : IsDiscreteMarkovKernel introK2 := by
  rw [isDiscreteMarkovKernel_iff]; intro x; rw [isProbDist_iff]
  refine ⟨fun y ↦ by dsimp [introK2]; split_ifs <;> norm_num, ?_⟩
  fin_cases x <;> simp [introK2]

/-- `introK1` has infinite LDP max-ratio (`ldpMaxRatio introK1 = ⊤`) because it has zeros. -/
lemma ldpMaxRatio_introK1 : ldpMaxRatio introK1 = ⊤ := by
  rw [eq_top_iff, ldpMaxRatio_def]
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le 0 le_rfl)))
  simp [ldpPairRatio_def, introK1]

/-- `introK2` has infinite LDP max-ratio (`ldpMaxRatio introK2 = ⊤`). -/
lemma ldpMaxRatio_introK2 : ldpMaxRatio introK2 = ⊤ := by
  rw [eq_top_iff, ldpMaxRatio_def]
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le 0 le_rfl)))
  simp [ldpPairRatio_def, introK2]

/-- `introK1` does not satisfy `ε`-LDP for any finite `ε : ℝ`. -/
lemma not_satisfiesLDP_introK1 (ε : ℝ) : ¬ satisfiesLDP introK1 ε := by
  rw [satisfiesLDP_iff_ldpMaxRatio_le isDiscreteMarkovKernel_introK1, ldpMaxRatio_introK1]
  simp [ENNReal.ofReal_ne_top]

/-- `introK2` does not satisfy `ε`-LDP for any finite `ε : ℝ`. -/
lemma not_satisfiesLDP_introK2 (ε : ℝ) : ¬ satisfiesLDP introK2 ε := by
  rw [satisfiesLDP_iff_ldpMaxRatio_le isDiscreteMarkovKernel_introK2, ldpMaxRatio_introK2]
  simp [ENNReal.ofReal_ne_top]

/-- The Dobrushin coefficient of `introK1` is `1 / 3`. -/
theorem discreteDobrushinCoeff_introK1 : discreteDobrushinCoeff introK1 = 1 / 3 := by
  apply le_antisymm
  · rw [discreteDobrushinCoeff_le_iff]; intro x x'
    fin_cases x <;> fin_cases x' <;>
      simp [finTvDist_apply, Fin.sum_univ_four, introK1] <;> norm_num
  · refine le_trans ?_ (finTvDist_le_discreteDobrushinCoeff introK1 0 1)
    simp [finTvDist_apply, Fin.sum_univ_four, introK1]; norm_num

/-- The Dobrushin coefficient of `introK2` is `1`. -/
theorem discreteDobrushinCoeff_introK2 : discreteDobrushinCoeff introK2 = 1 := by
  apply le_antisymm (discreteDobrushinCoeff_le_one isDiscreteMarkovKernel_introK2)
  refine le_trans ?_ (finTvDist_le_discreteDobrushinCoeff introK2 0 1)
  simp [finTvDist_apply, Fin.sum_univ_four, introK2]; norm_num

end LocalDifferentialPrivacy

/-! ### 2. Pointwise Maximal Leakage, Definition 1, and Proposition 1 -/

section PointwiseMaximalLeakage

variable {X Y : Type*}

/-- Extended-nonnegative outcome leakage ratio `K x y / outputMarginal P K y ∈ [0, ∞]` with
support guard (`0` when `K x y * P x ≤ 0`, `⊤` when `K x y * P x > 0 ≥ outputMarginal P K y`). -/
noncomputable def pmlRatioENNReal [Fintype X] (K : X → Y → ℝ) (P : X → ℝ) (x : X) (y : Y) :
    ℝ≥0∞ :=
  if K x y * P x ≤ 0 then 0
  else if outputMarginal P K y ≤ 0 then ⊤
  else ENNReal.ofReal (K x y / outputMarginal P K y)

/-- Definitional unfolding of `pmlRatioENNReal`. -/
lemma pmlRatioENNReal_def [Fintype X] (K : X → Y → ℝ) (P : X → ℝ) (x : X) (y : Y) :
    pmlRatioENNReal K P x y =
      if K x y * P x ≤ 0 then 0
      else if outputMarginal P K y ≤ 0 then ⊤
      else ENNReal.ofReal (K x y / outputMarginal P K y) := by rfl

/-- Outcome-level maximal leakage ratio `⨆ x, pmlRatioENNReal K P x y ∈ [0, ∞]`. -/
noncomputable def pmlOutcomeMaxRatio [Fintype X] (K : X → Y → ℝ) (P : X → ℝ) (y : Y) : ℝ≥0∞ :=
  ⨆ x : X, pmlRatioENNReal K P x y

/-- Definitional unfolding of `pmlOutcomeMaxRatio`. -/
lemma pmlOutcomeMaxRatio_def [Fintype X] (K : X → Y → ℝ) (P : X → ℝ) (y : Y) :
    pmlOutcomeMaxRatio K P y = ⨆ x : X, pmlRatioENNReal K P x y := by rfl

/-- Exact bridge relating `pmlOutcomeMaxRatio` to `InformationTheory.pmlLikelihoodSup` and
`InformationTheory.pointwiseMaximalLeakage` whenever `0 < outputMarginal P K y`. -/
theorem pmlOutcomeMaxRatio_eq_ofReal_pmlLikelihoodSup [Fintype X] {K : X → Y → ℝ} {P : X → ℝ}
    {y : Y} (hP : IsProbDist P) (hK : ∀ x y, 0 ≤ K x y) (hy : 0 < outputMarginal P K y) :
    pmlOutcomeMaxRatio K P y = ENNReal.ofReal (pmlLikelihoodSup P K y) := by
  rw [pmlOutcomeMaxRatio_def]
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    rw [pmlRatioENNReal_def]
    by_cases hprod : K x y * P x ≤ 0
    · simp [hprod]
    · push Not at hprod
      have hx : 0 < P x := pos_of_mul_pos_right hprod (hK x y)
      simp only [not_le.mpr hprod, not_le.mpr hy, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (div_le_pmlLikelihoodSup hy hx)
  · obtain ⟨xStar, hxStar_pos, hxStar_eq⟩ := exists_eq_pmlLikelihoodSup hP hy
    have hK_pos : 0 < K xStar y := by
      have hsup_pos : 0 < pmlLikelihoodSup P K y :=
        lt_of_lt_of_le zero_lt_one (one_le_pmlLikelihoodSup hP hy)
      rw [hxStar_eq] at hsup_pos
      exact (div_pos_iff_of_pos_right hy).mp hsup_pos
    have hprod_pos : 0 < K xStar y * P xStar := mul_pos hK_pos hxStar_pos
    refine le_trans ?_ (le_iSup_of_le xStar le_rfl)
    rw [pmlRatioENNReal_def, ite_eq_right (not_le.mpr hprod_pos),
      ite_eq_right (not_le.mpr hy), hxStar_eq]

/-- Logarithmic bridge: `pmlOutcomeMaxRatio K P y = ofReal (exp (pointwiseMaximalLeakage P K y))`
whenever `0 < outputMarginal P K y`. -/
theorem pmlOutcomeMaxRatio_eq_ofReal_exp_pointwiseMaximalLeakage [Fintype X] {K : X → Y → ℝ}
    {P : X → ℝ} {y : Y} (hP : IsProbDist P) (hK : ∀ x y, 0 ≤ K x y)
    (hy : 0 < outputMarginal P K y) :
    pmlOutcomeMaxRatio K P y = ENNReal.ofReal (Real.exp (pointwiseMaximalLeakage P K y)) := by
  rw [pmlOutcomeMaxRatio_eq_ofReal_pmlLikelihoodSup hP hK hy, pointwiseMaximalLeakage_def,
    Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_pmlLikelihoodSup hP hy))]

/-- **Definition 1 (`\label{def:PMLgainfunc}`, `sections/preliminaries.tex:23-35`)**:
operational gain-function formulation of `pointwiseMaximalLeakage P K y` over any finite nonempty
guessing space `G`. -/
theorem pointwiseMaximalLeakage_eq_gainFuncView {G : Type*} [Fintype X] [Fintype G]
    [Nonempty G] {K : X → Y → ℝ} {P : X → ℝ} {y : Y}
    (hP : IsProbDist P) (hK : ∀ x y, 0 ≤ K x y) (hy : 0 < outputMarginal P K y) :
    pointwiseMaximalLeakage P K y =
      Real.log (⨆ (g : {g : X → G → ℝ // (∀ x xhat, 0 ≤ g x xhat) ∧
        ∃ xhat, 0 < ∑ x : X, P x * g x xhat}), pmlGainFuncRatio P K y g.1) :=
  pointwiseMaximalLeakage_eq_log_iSup_gainFunc hP hK hy

/-- **Definition 1, footnote 1 (`sections/preliminaries.tex:32-35`)**:
operational randomized-function formulation of `pointwiseMaximalLeakage P K y` over all
finite-alphabet randomized functions of `X`. -/
theorem pointwiseMaximalLeakage_eq_randFuncView [Fintype X] {K : X → Y → ℝ} {P : X → ℝ} {y : Y}
    (hP : IsProbDist P) (hK : ∀ x y, 0 ≤ K x y) (hy : 0 < outputMarginal P K y) :
    pointwiseMaximalLeakage P K y =
      Real.log (⨆ (p : Σ k : ℕ, {R : X → Fin (k + 1) → ℝ // IsDiscreteMarkovKernel R}),
        pmlRandFuncRatio P K y p.2.1) :=
  pointwiseMaximalLeakage_eq_log_iSup_randFunc hP hK hy

/-- A kernel `K` satisfies `ε`-PML on a prior family `𝒮` if
`K x y ≤ Real.exp ε * outputMarginal P K y` for all `P ∈ 𝒮`, `x : X`, and `y : Y`. -/
def satisfiesPMLOn [Fintype X] (K : X → Y → ℝ) (𝒮 : Set (X → ℝ)) (ε : ℝ) : Prop :=
  ∀ P ∈ 𝒮, ∀ x : X, ∀ y : Y, K x y ≤ Real.exp ε * outputMarginal P K y

/-- Definitional unfolding of `satisfiesPMLOn`. -/
lemma satisfiesPMLOn_def [Fintype X] (K : X → Y → ℝ) (𝒮 : Set (X → ℝ)) (ε : ℝ) :
    satisfiesPMLOn K 𝒮 ε =
      (∀ P ∈ 𝒮, ∀ x : X, ∀ y : Y, K x y ≤ Real.exp ε * outputMarginal P K y) := by rfl

/-- Pointwise characterization of `satisfiesPMLOn`. -/
@[simp, grind =]
lemma satisfiesPMLOn_iff [Fintype X] {K : X → Y → ℝ} {𝒮 : Set (X → ℝ)} {ε : ℝ} :
    satisfiesPMLOn K 𝒮 ε ↔
      ∀ P ∈ 𝒮, ∀ x : X, ∀ y : Y, K x y ≤ Real.exp ε * outputMarginal P K y := Iff.rfl

/-- Strictly positive interior `interiorSimplex X` of the probability simplex on `X`. -/
def interiorSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {P | IsProbDist P ∧ ∀ x : X, 0 < P x}

/-- Definitional unfolding of `interiorSimplex`. -/
lemma interiorSimplex_def (X : Type*) [Fintype X] :
    interiorSimplex X = {P | IsProbDist P ∧ ∀ x : X, 0 < P x} := by rfl

/-- Membership characterization for `interiorSimplex`. -/
@[simp, grind =]
lemma mem_interiorSimplex_iff [Fintype X] {P : X → ℝ} :
    P ∈ interiorSimplex X ↔ IsProbDist P ∧ ∀ x : X, 0 < P x := Iff.rfl

/-- Every `ε`-PML guarantee on `{P}` implies `InformationTheory.IsEpsPML P K ε`. -/
lemma satisfiesPMLOn_singleton_imp_isEpsPML [Fintype X] {K : X → Y → ℝ} {P : X → ℝ} {ε : ℝ}
    (hP : ∀ x, 0 ≤ P x) (hK : ∀ x y, 0 ≤ K x y) (hε : 0 ≤ ε)
    (h : satisfiesPMLOn K {P} ε) :
    IsEpsPML P K ε := by
  rw [isEpsPML_iff_linear hP hK hε]
  intro x _ y
  exact h P rfl x y

/-- On any full-support prior `P ∈ interiorSimplex X`, `satisfiesPMLOn K {P} ε` is equivalent to
`InformationTheory.IsEpsPML P K ε`. -/
theorem satisfiesPMLOn_singleton_iff_isEpsPML [Fintype X] {K : X → Y → ℝ} {P : X → ℝ} {ε : ℝ}
    (hP : P ∈ interiorSimplex X) (hK : ∀ x y, 0 ≤ K x y) (hε : 0 ≤ ε) :
    satisfiesPMLOn K {P} ε ↔ IsEpsPML P K ε := by
  rw [satisfiesPMLOn_iff, isEpsPML_iff_linear hP.1.nonneg hK hε]
  refine ⟨fun h x _ y ↦ h P rfl x y, fun h Q hQ x y ↦ ?_⟩
  rcases hQ with rfl
  exact h x (hP.2 x) y

private lemma mixUniform_mem_interiorSimplex [Fintype X] [DecidableEq X] [Nonempty X]
    (x' : X) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun z ↦ (1 - α) * diracDist x' z + α * uniformDist X z) ∈ interiorSimplex X := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : ∀ z : X, 0 < (1 - α) * diracDist x' z + α * uniformDist X z := fun z ↦ by
    have h1 : 0 ≤ (1 - α) * diracDist x' z :=
      mul_nonneg (sub_nonneg.mpr hα1.le) ((isProbDist_diracDist x').nonneg z)
    have h2 : 0 < α * uniformDist X z := by
      rw [uniformDist_apply X z]; exact mul_pos hα0 (inv_pos.mpr hN)
    linarith
  refine ⟨isProbDist_iff.mpr ⟨fun z ↦ (hpos z).le, ?_⟩, hpos⟩
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    (isProbDist_diracDist x').sum_eq_one, (isProbDist_uniformDist X).sum_eq_one]
  ring

private lemma le_of_forall_pos_lt_one_add {A B C : ℝ}
    (h : ∀ α : ℝ, 0 < α → α < 1 → A ≤ B + α * C) : A ≤ B := by
  by_contra! hlt
  rcases le_or_gt C 0 with hC | hC
  · nlinarith [h (1 / 2) (by norm_num) (by norm_num)]
  · set α := min (1 / 2 : ℝ) ((A - B) / (2 * C))
    have hα0 : 0 < α := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by linarith))
    have hα1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hαC : α * C ≤ (A - B) / 2 := by
      calc α * C ≤ ((A - B) / (2 * C)) * C :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
        _ = (A - B) / 2 := by field_simp
    linarith [h α hα0 hα1]

/-- **Proposition 1**: `K` satisfies `ε`-LDP if and only if it satisfies
`ε`-PML on `interiorSimplex X`. -/
theorem satisfiesLDP_iff_satisfiesPMLOn_interiorSimplex [Fintype X] [Nonempty X]
    (K : X → Y → ℝ) (ε : ℝ) :
    satisfiesLDP K ε ↔ satisfiesPMLOn K (interiorSimplex X) ε := by
  classical
  refine ⟨fun hLDP P ⟨hP, _⟩ x y ↦ ?_, fun hPML x x' y ↦ ?_⟩
  · calc K x y = ∑ x' : X, P x' * K x y := by rw [← Finset.sum_mul, hP.sum_eq_one, one_mul]
      _ ≤ ∑ x' : X, P x' * (Real.exp ε * K x' y) :=
        Finset.sum_le_sum fun x' _ ↦
          mul_le_mul_of_nonneg_left (hLDP x x' y) (hP.nonneg x')
      _ = Real.exp ε * outputMarginal P K y := by
        rw [outputMarginal_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine le_of_forall_pos_lt_one_add
        (C := Real.exp ε * (outputMarginal (uniformDist X) K y - K x' y))
        fun α hα0 hα1 ↦ ?_
    let Pα : X → ℝ := fun z ↦ (1 - α) * diracDist x' z + α * uniformDist X z
    have hmem : Pα ∈ interiorSimplex X := mixUniform_mem_interiorSimplex x' hα0 hα1
    have hbound := hPML Pα hmem x y
    have hpush : outputMarginal Pα K y =
        (1 - α) * K x' y + α * outputMarginal (uniformDist X) K y := by
      change outputMarginal (fun z ↦ (1 - α) * diracDist x' z + α * uniformDist X z) K y = _
      rw [outputMarginal_smul_add, outputMarginal_diracDist]
    rw [hpush] at hbound
    calc K x y ≤ Real.exp ε * ((1 - α) * K x' y + α * outputMarginal (uniformDist X) K y) :=
          hbound
      _ = Real.exp ε * K x' y +
          α * (Real.exp ε * (outputMarginal (uniformDist X) K y - K x' y)) := by ring

/-- **Proposition 1 in supremum form**: for a discrete Markov
kernel `K`, `ldpMaxRatio K` equals `⨆ P ∈ interiorSimplex X, ⨆ y : Y, pmlOutcomeMaxRatio K P y`. -/
theorem ldpMaxRatio_eq_iSup_pmlOutcomeMaxRatio [Fintype X] [Nonempty X] [Fintype Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) :
    ldpMaxRatio K = ⨆ P ∈ interiorSimplex X, ⨆ y : Y, pmlOutcomeMaxRatio K P y := by
  classical
  apply le_antisymm
  · rw [ldpMaxRatio_def]
    refine iSup_le fun x ↦ iSup_le fun x' ↦ iSup_le fun y ↦ ?_
    rw [ldpPairRatio_def]
    by_cases hxy : K x y ≤ 0
    · simp [hxy]
    · push Not at hxy
      simp only [not_le.mpr hxy, ↓reduceIte]
      have hratio_le : ∀ α : ℝ, 0 < α → α < 1 →
          ENNReal.ofReal
            (K x y / ((1 - α) * K x' y + α * outputMarginal (uniformDist X) K y)) ≤
            ⨆ P ∈ interiorSimplex X, ⨆ y' : Y, pmlOutcomeMaxRatio K P y' := by
        intro α hα0 hα1
        let Pα : X → ℝ := fun z ↦ (1 - α) * diracDist x' z + α * uniformDist X z
        have hmem : Pα ∈ interiorSimplex X := mixUniform_mem_interiorSimplex x' hα0 hα1
        have hprod_pos : 0 < K x y * Pα x := mul_pos hxy (hmem.2 x)
        have hpush_pos : 0 < outputMarginal Pα K y := by
          rw [outputMarginal_apply]
          exact lt_of_lt_of_le (mul_pos (hmem.2 x) hxy)
            (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hmem.1.nonneg z) (hK.nonneg z y))
              (Finset.mem_univ x))
        have hpush_eq : outputMarginal Pα K y =
            (1 - α) * K x' y + α * outputMarginal (uniformDist X) K y := by
          change outputMarginal (fun z ↦ (1 - α) * diracDist x' z + α * uniformDist X z) K y = _
          rw [outputMarginal_smul_add, outputMarginal_diracDist]
        have hpml : pmlRatioENNReal K Pα x y =
            ENNReal.ofReal
              (K x y / ((1 - α) * K x' y + α * outputMarginal (uniformDist X) K y)) := by
          rw [pmlRatioENNReal_def, ite_eq_right (not_le.mpr hprod_pos),
            ite_eq_right (not_le.mpr hpush_pos), hpush_eq]
        rw [← hpml]
        exact le_iSup_of_le Pα (le_iSup_of_le hmem (le_iSup_of_le y (le_iSup_of_le x le_rfl)))
      by_cases hx'y : K x' y ≤ 0
      · simp only [hx'y, ↓reduceIte]
        have hx'0 : K x' y = 0 := le_antisymm hx'y (hK.nonneg x' y)
        set U := outputMarginal (uniformDist X) K y
        have hU_pos : 0 < U := by
          have hP_pos : 0 < uniformDist X x := by
            rw [uniformDist_apply X x]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
          exact lt_of_lt_of_le (mul_pos hP_pos hxy)
            (Finset.single_le_sum
              (fun z _ ↦ mul_nonneg ((isProbDist_uniformDist X).nonneg z) (hK.nonneg z y))
              (Finset.mem_univ x))
        by_cases htop :
            (⨆ P ∈ interiorSimplex X, ⨆ y' : Y, pmlOutcomeMaxRatio K P y') = ⊤
        · rw [htop]
        · exfalso
          set B := (⨆ P ∈ interiorSimplex X, ⨆ y' : Y, pmlOutcomeMaxRatio K P y').toReal
          set α := min (1 / 2 : ℝ) (K x y / (2 * U * (max B 0 + 1)))
          have hB1_pos : 0 < max B 0 + 1 := by positivity
          have hα0 : 0 < α := lt_min (by norm_num) (div_pos hxy (by positivity))
          have hα1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
          have hle := hratio_le α hα0 hα1
          rw [hx'0, mul_zero, zero_add] at hle
          have htoReal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
          have hαU_le : α * U ≤ K x y / (2 * (max B 0 + 1)) := by
            calc α * U ≤ (K x y / (2 * U * (max B 0 + 1))) * U :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hU_pos.le
              _ = K x y / (2 * (max B 0 + 1)) := by field_simp [hU_pos.ne']
          have hdiv_ge : 2 * (max B 0 + 1) ≤ K x y / (α * U) := by
            rw [le_div_iff₀ (mul_pos hα0 hU_pos)]
            have h1 := mul_le_mul_of_nonneg_left hαU_le (by positivity : 0 ≤ 2 * (max B 0 + 1))
            rwa [mul_div_cancel₀ _ (by positivity)] at h1
          linarith [le_max_left B 0]
      · push Not at hx'y
        simp only [not_le.mpr hx'y, ↓reduceIte]
        by_cases htop :
            (⨆ P ∈ interiorSimplex X, ⨆ y' : Y, pmlOutcomeMaxRatio K P y') = ⊤
        · rw [htop]; exact le_top
        · rw [ENNReal.ofReal_le_iff_le_toReal htop]
          set B := (⨆ P ∈ interiorSimplex X, ⨆ y' : Y, pmlOutcomeMaxRatio K P y').toReal
          set U := outputMarginal (uniformDist X) K y
          have hB_ge : ∀ α : ℝ, 0 < α → α < 1 →
              K x y ≤ B * K x' y + α * (B * (U - K x' y)) := by
            intro α hα0 hα1
            have hle := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hratio_le α hα0 hα1)
            have hdenom_pos : 0 < (1 - α) * K x' y + α * U :=
              add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hα1) hx'y)
                (mul_nonneg hα0.le
                  (outputMarginal_nonneg (isProbDist_uniformDist X).nonneg hK.nonneg y))
            linarith [(div_le_iff₀ hdenom_pos).mp hle]
          exact (div_le_iff₀ hx'y).mpr (le_of_forall_pos_lt_one_add hB_ge)
  · refine iSup_le fun P ↦ iSup_le fun hP ↦ iSup_le fun y ↦ iSup_le fun x ↦ ?_
    rw [pmlRatioENNReal_def]
    by_cases hprod : K x y * P x ≤ 0
    · simp [hprod]
    · push Not at hprod
      have hKxy_pos : 0 < K x y := pos_of_mul_pos_left hprod (hP.2 x).le
      have hpush_pos : 0 < outputMarginal P K y := by
        rw [outputMarginal_apply]
        exact lt_of_lt_of_le (mul_pos (hP.2 x) hKxy_pos)
          (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hP.1.nonneg z) (hK.nonneg z y))
            (Finset.mem_univ x))
      simp only [not_le.mpr hprod, not_le.mpr hpush_pos, ↓reduceIte]
      obtain ⟨x', _, hx'min⟩ := Finset.exists_min_image Finset.univ (fun z ↦ K z y)
        Finset.univ_nonempty
      have hx'_le_push : K x' y ≤ outputMarginal P K y := by
        calc K x' y = ∑ z : X, P z * K x' y := by rw [← Finset.sum_mul, hP.1.sum_eq_one, one_mul]
          _ ≤ ∑ z : X, P z * K z y :=
            Finset.sum_le_sum fun z hz ↦
              mul_le_mul_of_nonneg_left (hx'min z hz) (hP.1.nonneg z)
          _ = outputMarginal P K y := rfl
      rw [ldpMaxRatio_def]
      refine le_iSup_of_le x (le_iSup_of_le x' (le_iSup_of_le y ?_))
      rw [ldpPairRatio_def, ite_eq_right (not_le.mpr hKxy_pos)]
      by_cases hx'0 : K x' y ≤ 0
      · simp [hx'0]
      · push Not at hx'0
        rw [ite_eq_right (not_le.mpr hx'0)]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hKxy_pos.le hx'0 hx'_le_push)

end PointwiseMaximalLeakage

/-! ### 3. Prior Region $\mathcal{Q}_X(c)$, Definition 2, Lemma 4, Proposition 3, and Lemma 1 -/

section PriorRegionAndPMLClass

variable {X Y : Type*}

/-- Thresholded prior uncertainty region
`𝒬_X(c) = {P | IsProbDist P ∧ ∀ x : X, c ≤ P x}`. -/
def priorRegion (X : Type*) [Fintype X] (c : ℝ) : Set (X → ℝ) :=
  {P | IsProbDist P ∧ ∀ x : X, c ≤ P x}

/-- Definitional unfolding of `priorRegion`. -/
lemma priorRegion_def (X : Type*) [Fintype X] (c : ℝ) :
    priorRegion X c = {P | IsProbDist P ∧ ∀ x : X, c ≤ P x} := by rfl

/-- Membership characterization for `priorRegion`. -/
@[simp, grind =]
lemma mem_priorRegion_iff [Fintype X] {c : ℝ} {P : X → ℝ} :
    P ∈ priorRegion X c ↔ IsProbDist P ∧ ∀ x : X, c ≤ P x := Iff.rfl

/-- When `c ≤ 1 / |X|` on nonempty `X`, `uniformDist X ∈ priorRegion X c`. -/
lemma uniformDist_mem_priorRegion [Fintype X] [Nonempty X] {c : ℝ}
    (hc : c ≤ 1 / (Fintype.card X : ℝ)) :
    uniformDist X ∈ priorRegion X c :=
  ⟨isProbDist_uniformDist X, fun x ↦ by rw [uniformDist_apply X x, ← one_div]; exact hc⟩

/-- When `c ≤ 1 / |X|` on nonempty `X`, `priorRegion X c` is nonempty. -/
lemma priorRegion_nonempty [Fintype X] [Nonempty X] {c : ℝ}
    (hc : c ≤ 1 / (Fintype.card X : ℝ)) :
    (priorRegion X c).Nonempty := ⟨uniformDist X, uniformDist_mem_priorRegion hc⟩

/-- When `1 / |X| < c` on nonempty `X`, `priorRegion X c = ∅`. -/
lemma priorRegion_eq_empty [Fintype X] [Nonempty X] {c : ℝ}
    (hc : 1 / (Fintype.card X : ℝ) < c) :
    priorRegion X c = ∅ := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hNc : 1 < (Fintype.card X : ℝ) * c := (div_lt_iff₀' hN).mp hc
  ext P; simp only [mem_priorRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hP hmin
  have hsum : (Fintype.card X : ℝ) * c ≤ ∑ x : X, P x := by
    calc (Fintype.card X : ℝ) * c = ∑ _ : X, c := by simp
      _ ≤ ∑ x : X, P x := Finset.sum_le_sum fun x _ ↦ hmin x
  linarith [hP.sum_eq_one]

/-- For `0 < c`, `priorRegion X c ⊆ interiorSimplex X`. -/
lemma priorRegion_subset_interiorSimplex [Fintype X] {c : ℝ} (hc : 0 < c) :
    priorRegion X c ⊆ interiorSimplex X :=
  fun _ ⟨hP, hmin⟩ ↦ ⟨hP, fun x ↦ hc.trans_le (hmin x)⟩

/-- Antitonicity of `priorRegion X c` in `c`. -/
lemma priorRegion_antitone [Fintype X] {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    priorRegion X c₂ ⊆ priorRegion X c₁ :=
  fun _ ⟨hP, hmin⟩ ↦ ⟨hP, fun x ↦ hc.trans (hmin x)⟩

/-- **Affine representation of `priorRegion X c`**: for `0 ≤ c ≤ 1 / |X|` on nonempty `X`,
`Q ∈ priorRegion X c` iff `∃ P, IsProbDist P ∧ ∀ x, Q x = (1 - |X| * c) * P x + c`. -/
theorem mem_priorRegion_iff_exists_affine [Fintype X] [Nonempty X] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) {Q : X → ℝ} :
    Q ∈ priorRegion X c ↔
      ∃ P : X → ℝ, IsProbDist P ∧ ∀ x : X, Q x = (1 - (Fintype.card X : ℝ) * c) * P x + c := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by
    linarith [(le_div_iff₀' hN).mp hc1]
  refine ⟨fun ⟨hQ, hmin⟩ ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le h1Nc with hzero | hpos
    · have hc_eq : c = 1 / (Fintype.card X : ℝ) := by rw [eq_div_iff hN.ne']; linarith
      refine ⟨uniformDist X, isProbDist_uniformDist X, fun x ↦ ?_⟩
      rw [← hzero, zero_mul, zero_add]; by_contra hne
      have hgt : c < Q x := lt_of_le_of_ne (hmin x) (Ne.symm hne)
      have hsum : (∑ _ : X, c) < ∑ z : X, Q z :=
        Finset.sum_lt_sum (fun z _ ↦ hmin z) ⟨x, Finset.mem_univ x, hgt⟩
      have hsum_c : (∑ _ : X, c) = 1 := by simp [hc_eq, hN.ne']
      linarith [hQ.sum_eq_one]
    · let P : X → ℝ := fun x ↦ (Q x - c) / (1 - (Fintype.card X : ℝ) * c)
      refine ⟨P, isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (sub_nonneg.mpr (hmin x)) hpos.le, ?_⟩,
        fun x ↦ ?_⟩
      · dsimp [P]; rw [← Finset.sum_div, Finset.sum_sub_distrib, hQ.sum_eq_one]; simp [hpos.ne']
      · dsimp [P]; rw [mul_div_cancel₀ _ hpos.ne', sub_add_cancel]
  · rintro ⟨P, hP, hQeq⟩
    refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun x ↦ ?_⟩
    · rw [hQeq x]; exact add_nonneg (mul_nonneg h1Nc (hP.nonneg x)) hc0
    · simp_rw [hQeq]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP.sum_eq_one]; simp
    · rw [hQeq x]; exact le_add_of_nonneg_left (mul_nonneg h1Nc (hP.nonneg x))

/-- Convexity of `priorRegion X c`. -/
lemma convex_priorRegion [Fintype X] (c : ℝ) : Convex ℝ (priorRegion X c) := by
  intro P₁ ⟨hP₁, hmin₁⟩ P₂ ⟨hP₂, hmin₂⟩ a b ha hb hab
  refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun x ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hP₁.nonneg x)) (mul_nonneg hb (hP₂.nonneg x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hP₁.sum_eq_one, hP₂.sum_eq_one]; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ ≤ a * P₁ x + b * P₂ x :=
        add_le_add (mul_le_mul_of_nonneg_left (hmin₁ x) ha)
          (mul_le_mul_of_nonneg_left (hmin₂ x) hb)

/-- Extreme vertex prior `(1 - |X| * c) * diracDist x₀ x + c` of `priorRegion X c`. -/
def vertexPrior [Fintype X] [DecidableEq X] (c : ℝ) (x₀ : X) (x : X) : ℝ :=
  (1 - (Fintype.card X : ℝ) * c) * diracDist x₀ x + c

/-- Definitional unfolding of `vertexPrior`. -/
lemma vertexPrior_def [Fintype X] [DecidableEq X] (c : ℝ) (x₀ : X) :
    vertexPrior c x₀ = fun x ↦ (1 - (Fintype.card X : ℝ) * c) * diracDist x₀ x + c := by rfl

/-- Pointwise evaluation of `vertexPrior`. -/
@[simp, grind =]
lemma vertexPrior_apply [Fintype X] [DecidableEq X] (c : ℝ) (x₀ x : X) :
    vertexPrior c x₀ x = (1 - (Fintype.card X : ℝ) * c) * diracDist x₀ x + c := by rfl

/-- For `0 ≤ c ≤ 1 / |X|`, `vertexPrior c x₀ ∈ priorRegion X c`. -/
lemma vertexPrior_mem_priorRegion [Fintype X] [DecidableEq X] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (x₀ : X) :
    vertexPrior c x₀ ∈ priorRegion X c := by
  have : Nonempty X := ⟨x₀⟩
  exact (mem_priorRegion_iff_exists_affine hc0 hc1).mpr
    ⟨diracDist x₀, isProbDist_diracDist x₀, fun _ ↦ rfl⟩

/-- Output marginal of `vertexPrior c x₀` through `K`. -/
lemma outputMarginal_vertexPrior [Fintype X] [DecidableEq X] (K : X → Y → ℝ)
    (c : ℝ) (x₀ : X) (y : Y) :
    outputMarginal (vertexPrior c x₀) K y =
      c * (∑ z : X, K z y) + (1 - (Fintype.card X : ℝ) * c) * K x₀ y := by
  rw [vertexPrior_def, outputMarginal_affine_const, outputMarginal_diracDist, add_comm]

/-- **Convex-hull representation of `priorRegion X c`**: for `0 ≤ c ≤ 1 / |X|` on nonempty `X`,
`priorRegion X c = convexHull ℝ (Set.range (vertexPrior c))`. -/
theorem priorRegion_eq_convexHull_vertexPrior [Fintype X] [DecidableEq X] [Nonempty X]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    priorRegion X c = convexHull ℝ (Set.range (vertexPrior c)) := by
  apply le_antisymm
  · intro Q hQ
    obtain ⟨P, hP, hQeq⟩ := (mem_priorRegion_iff_exists_affine hc0 hc1).mp hQ
    have hcomb : ∑ x₀ : X, P x₀ • vertexPrior c x₀ = Q := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertexPrior_apply]
      have h1 :
          ∑ x₀ : X, P x₀ * ((1 - (Fintype.card X : ℝ) * c) * diracDist x₀ x + c) =
            (1 - (Fintype.card X : ℝ) * c) * (∑ x₀ : X, P x₀ * diracDist x₀ x) +
              c * ∑ x₀ : X, P x₀ := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hP.sum_eq_one, mul_one, hQeq x]; simp [diracDist_apply]
    rw [← hcomb]
    exact (convex_convexHull ℝ (Set.range (vertexPrior c))).sum_mem
      (fun x₀ _ ↦ hP.nonneg x₀) hP.sum_eq_one
      (fun x₀ _ ↦ subset_convexHull ℝ _ ⟨x₀, rfl⟩)
  · refine convexHull_min ?_ (convex_priorRegion c)
    rintro _ ⟨x₀, rfl⟩; exact vertexPrior_mem_priorRegion hc0 hc1 x₀

/-- **Convex-hull invariance of `satisfiesPMLOn`**. -/
theorem satisfiesPMLOn_convexHull_iff [Fintype X] (K : X → Y → ℝ) (𝒮 : Set (X → ℝ)) (ε : ℝ) :
    satisfiesPMLOn K (convexHull ℝ 𝒮) ε ↔ satisfiesPMLOn K 𝒮 ε := by
  refine ⟨fun h P hP ↦ h P (subset_convexHull ℝ 𝒮 hP), fun h P hP x y ↦ ?_⟩
  let S : Set (X → ℝ) := {Q | K x y ≤ Real.exp ε * outputMarginal Q K y}
  have hS_conv : Convex ℝ S := by
    intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
    change K x y ≤ Real.exp ε * outputMarginal (fun z ↦ a * Q₁ z + b * Q₂ z) K y
    rw [outputMarginal_smul_add]
    calc K x y = (a + b) * K x y := by rw [hab, one_mul]
      _ = a * K x y + b * K x y := add_mul a b (K x y)
      _ ≤ a * (Real.exp ε * outputMarginal Q₁ K y) +
          b * (Real.exp ε * outputMarginal Q₂ K y) :=
        add_le_add (mul_le_mul_of_nonneg_left hQ₁ ha) (mul_le_mul_of_nonneg_left hQ₂ hb)
      _ = Real.exp ε * (a * outputMarginal Q₁ K y + b * outputMarginal Q₂ K y) := by ring
  exact convexHull_min (fun Q hQ ↦ h Q hQ x y) hS_conv hP

/-- **`𝒫`-local leakage capacity** `C(K, 𝒫) = sup_{P ∈ 𝒫, y : P_Y(y) > 0} ℓ_{K × P}(X → y)`
(`Definition 2`, `sections/privacyregions.tex:6-16`). -/
noncomputable def localLeakageCapacity [Fintype X]
    (K : X → Y → ℝ) (𝒮 : Set (X → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ P ∈ 𝒮, ∃ y : Y,
    0 < outputMarginal P K y ∧ r = pointwiseMaximalLeakage P K y}

/-- Definitional unfolding of `localLeakageCapacity`. -/
lemma localLeakageCapacity_def [Fintype X] (K : X → Y → ℝ) (𝒮 : Set (X → ℝ)) :
    localLeakageCapacity K 𝒮 =
      sSup {r : ℝ | ∃ P ∈ 𝒮, ∃ y : Y,
        0 < outputMarginal P K y ∧ r = pointwiseMaximalLeakage P K y} := by rfl

/-- A kernel `K` satisfies `(ε, c)`-PML if `satisfiesPMLOn K (priorRegion X c) ε`. -/
def satisfiesEpscPML [Fintype X] (K : X → Y → ℝ) (ε c : ℝ) : Prop :=
  satisfiesPMLOn K (priorRegion X c) ε

/-- Definitional unfolding of `satisfiesEpscPML`. -/
lemma satisfiesEpscPML_def [Fintype X] (K : X → Y → ℝ) (ε c : ℝ) :
    satisfiesEpscPML K ε c = satisfiesPMLOn K (priorRegion X c) ε := by rfl

/-- Characterization of `satisfiesEpscPML`. -/
@[simp, grind =]
lemma satisfiesEpscPML_iff [Fintype X] {K : X → Y → ℝ} {ε c : ℝ} :
    satisfiesEpscPML K ε c ↔
      ∀ P ∈ priorRegion X c, ∀ x : X, ∀ y : Y, K x y ≤ Real.exp ε * outputMarginal P K y :=
  Iff.rfl

/-- **Equivalence with Definition 2**: for `0 < c ≤ 1 / |X|`, `0 ≤ ε`, and
any discrete Markov kernel `K`,
`satisfiesEpscPML K ε c ↔ localLeakageCapacity K (priorRegion X c) ≤ ε`. -/
theorem satisfiesEpscPML_iff_localLeakageCapacity_le [Fintype X] [Nonempty X] [Fintype Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    satisfiesEpscPML K ε c ↔ localLeakageCapacity K (priorRegion X c) ≤ ε := by
  set S : Set ℝ := {r : ℝ | ∃ P ∈ priorRegion X c, ∃ y : Y,
    0 < outputMarginal P K y ∧ r = pointwiseMaximalLeakage P K y}
  have hS_ne : S.Nonempty := by
    let P := uniformDist X
    have hP_mem : P ∈ priorRegion X c := uniformDist_mem_priorRegion hc1
    have hPY : IsProbDist (outputMarginal P K) := isProbDist_outputMarginal hP_mem.1 hK
    obtain ⟨y, hy⟩ := hPY.exists_pos
    exact ⟨pointwiseMaximalLeakage P K y, P, hP_mem, y, hy, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨-Real.log c, ?_⟩
    rintro r ⟨P, hP_mem, y, hy, rfl⟩
    have hc_le : c ≤ minPriorProb P := by
      obtain ⟨x₀, _, hx₀_eq⟩ := exists_eq_minPriorProb hP_mem.1
      rw [← hx₀_eq]
      exact hP_mem.2 x₀
    have hmax_le : maxPMLLeakage P ≤ -Real.log c := by
      rw [maxPMLLeakage_def, neg_le_neg_iff]
      exact Real.log_le_log hc0 hc_le
    exact (pointwiseMaximalLeakage_le_max hP_mem.1 hK.nonneg y).trans hmax_le
  have hcap_le : localLeakageCapacity K (priorRegion X c) ≤ ε ↔
      ∀ P ∈ priorRegion X c, IsEpsPML P K ε := by
    rw [localLeakageCapacity_def]
    refine ⟨fun h P hP y hy ↦ (le_csSup hS_bdd ⟨P, hP, y, hy, rfl⟩).trans h, fun h ↦ ?_⟩
    refine csSup_le hS_ne ?_
    rintro r ⟨P, hP, y, hy, rfl⟩
    exact h P hP y hy
  rw [hcap_le, satisfiesEpscPML_iff]
  refine ⟨fun h P hP ↦ ?_, fun h P hP x y ↦ ?_⟩
  · have hP_int : P ∈ interiorSimplex X := priorRegion_subset_interiorSimplex hc0 hP
    exact (satisfiesPMLOn_singleton_iff_isEpsPML hP_int hK.nonneg hε).mp
      (fun Q hQ x y ↦ hQ ▸ h P hP x y)
  · have hP_int : P ∈ interiorSimplex X := priorRegion_subset_interiorSimplex hc0 hP
    exact ((satisfiesPMLOn_singleton_iff_isEpsPML hP_int hK.nonneg hε).mpr (h P hP)) P rfl x y

/-- The class `ℳ(ε, c)` of discrete Markov kernels `K : X → Y → ℝ` satisfying `(ε, c)`-PML. -/
def pmlMechanismClass (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) : Set (X → Y → ℝ) :=
  {K | IsDiscreteMarkovKernel K ∧ satisfiesEpscPML K ε c}

/-- Definitional unfolding of `pmlMechanismClass`. -/
lemma pmlMechanismClass_def (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) :
    pmlMechanismClass X Y ε c = {K | IsDiscreteMarkovKernel K ∧ satisfiesEpscPML K ε c} := by rfl

/-- Membership characterization for `pmlMechanismClass`. -/
@[simp, grind =]
lemma mem_pmlMechanismClass_def_iff [Fintype X] [Fintype Y] {ε c : ℝ} {K : X → Y → ℝ} :
    K ∈ pmlMechanismClass X Y ε c ↔ IsDiscreteMarkovKernel K ∧ satisfiesEpscPML K ε c := Iff.rfl

/-- **Lemma 4**: for `0 ≤ c ≤ 1 / |X|` on nonempty `X`,
`K ∈ ℳ(ε, c)` iff `K` is a discrete Markov kernel and
`K x y ≤ exp ε * (c * ∑ z, K z y + (1 - |X| * c) * K x' y)` for all `y, x, x'`. -/
theorem mem_pmlMechanismClass_iff [Fintype X] [Nonempty X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) {K : X → Y → ℝ} :
    K ∈ pmlMechanismClass X Y ε c ↔
      IsDiscreteMarkovKernel K ∧
        ∀ y : Y, ∀ x x' : X,
          K x y ≤ Real.exp ε *
            (c * (∑ z : X, K z y) + (1 - (Fintype.card X : ℝ) * c) * K x' y) := by
  classical
  rw [mem_pmlMechanismClass_def_iff, satisfiesEpscPML_def,
    priorRegion_eq_convexHull_vertexPrior hc0 hc1, satisfiesPMLOn_convexHull_iff]
  refine and_congr_right fun _ ↦ ?_; rw [satisfiesPMLOn_iff]
  refine ⟨fun h y x x' ↦ ?_, fun h P hP x y ↦ ?_⟩
  · have hv := h (vertexPrior c x') ⟨x', rfl⟩ x y
    rwa [outputMarginal_vertexPrior] at hv
  · rcases hP with ⟨x', rfl⟩; rw [outputMarginal_vertexPrior]; exact h y x x'

/-- **Extremal `sup'`/`inf'` characterization of `pmlMechanismClass`**: for `0 ≤ c ≤ 1 / |X|` on
nonempty `X`, `K ∈ ℳ(ε, c)` iff `K` is a discrete Markov kernel and for every `y : Y`,
`max_x K x y ≤ exp ε * (c * ∑ z, K z y + (1 - |X| * c) * min_x' K x' y)`. -/
theorem mem_pmlMechanismClass_iff_sup'_le [Fintype X] [Nonempty X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) {K : X → Y → ℝ} :
    K ∈ pmlMechanismClass X Y ε c ↔
      IsDiscreteMarkovKernel K ∧
        ∀ y : Y,
          Finset.sup' Finset.univ Finset.univ_nonempty (fun x ↦ K x y) ≤
            Real.exp ε * (c * (∑ z : X, K z y) +
              (1 - (Fintype.card X : ℝ) * c) *
                Finset.inf' Finset.univ Finset.univ_nonempty (fun x' ↦ K x' y)) := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  rw [mem_pmlMechanismClass_iff hc0 hc1]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [Finset.sup'_le_iff]
  refine ⟨fun h x _ ↦ ?_, fun h x x' ↦ ?_⟩
  · obtain ⟨x', _, hx'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun z ↦ K z y)
    rw [hx']; exact h x x'
  · refine (h x (Finset.mem_univ x)).trans ?_
    have hinf : Finset.inf' Finset.univ Finset.univ_nonempty (fun z ↦ K z y) ≤ K x' y :=
      Finset.inf'_le (fun z ↦ K z y) (Finset.mem_univ x')
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hinf h1Nc) _) (Real.exp_pos ε).le

/-- Monotonicity of `pmlMechanismClass X Y ε c` in `ε`. -/
theorem pmlMechanismClass_mono_eps [Fintype X] [Fintype Y] {ε₁ ε₂ c : ℝ} (hε : ε₁ ≤ ε₂) :
    pmlMechanismClass X Y ε₁ c ⊆ pmlMechanismClass X Y ε₂ c := by
  rintro K ⟨hK, hPML⟩
  refine ⟨hK, fun P hP x y ↦ (hPML P hP x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε)
    (outputMarginal_nonneg hP.1.nonneg hK.nonneg y)

/-- Monotonicity of `pmlMechanismClass X Y ε c` in `c`. -/
theorem pmlMechanismClass_mono_c [Fintype X] [Fintype Y] {ε c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    pmlMechanismClass X Y ε c₁ ⊆ pmlMechanismClass X Y ε c₂ :=
  fun _ ⟨hK, hPML⟩ ↦ ⟨hK, fun P hP ↦ hPML P (priorRegion_antitone hc hP)⟩

/-- If `0 < c` and `Real.log (1 / c) ≤ ε`, then every discrete Markov kernel satisfies
`(ε, c)`-PML. -/
theorem pmlMechanismClass_eq_all_of_log_one_div_le [Fintype X] [Fintype Y] {ε c : ℝ}
    (hc0 : 0 < c) (hε : Real.log (1 / c) ≤ ε) :
    pmlMechanismClass X Y ε c = {K | IsDiscreteMarkovKernel K} := by
  ext K; refine ⟨fun h ↦ h.1, fun hK ↦ ⟨hK, fun P ⟨hP, hmin⟩ x y ↦ ?_⟩⟩
  have hexp_ge : 1 / c ≤ Real.exp ε := by
    rw [← Real.exp_log (one_div_pos.mpr hc0)]; exact Real.exp_le_exp.mpr hε
  have hpush_ge : c * K x y ≤ outputMarginal P K y := by
    calc c * K x y ≤ P x * K x y := mul_le_mul_of_nonneg_right (hmin x) (hK.nonneg x y)
      _ ≤ ∑ z : X, P z * K z y :=
        Finset.single_le_sum (fun z _ ↦ mul_nonneg (hP.nonneg z) (hK.nonneg z y))
          (Finset.mem_univ x)
      _ = outputMarginal P K y := rfl
  calc K x y = (1 / c) * (c * K x y) := by field_simp [hc0.ne']
    _ ≤ Real.exp ε * outputMarginal P K y :=
      mul_le_mul hexp_ge hpush_ge (mul_nonneg hc0.le (hK.nonneg x y)) (Real.exp_pos ε).le

/-- Every discrete Markov kernel—and in particular `InformationTheory.idKernel`—belongs to
`pmlMechanismClass X Y (-Real.log c) c` (`sections/privacyregions.tex:17`). -/
theorem idKernel_mem_pmlMechanismClass_neg_log [Fintype X] {c : ℝ} (hc0 : 0 < c) :
    (idKernel : X → X → ℝ) ∈ pmlMechanismClass X X (-Real.log c) c := by
  classical
  have hEq := pmlMechanismClass_eq_all_of_log_one_div_le (X := X) (Y := X) hc0
    (by rw [one_div, Real.log_inv])
  rw [hEq]
  intro x
  refine isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
  · by_cases h : x = y
    · subst h; simp
    · simp [idKernel_of_ne h]
  · simp_rw [idKernel_eq_ite]; simp

/-- For every `0 < c ≤ 1 / 4`, the $4 \times 4$ Section I kernel `introK1` belongs to
`ℳ(log (1 / (3 * c)), c)` with privacy threshold `log (1 / (3 * c)) < -log c`
(strictly below the disclosure ceiling where `introK2 = I₄` fails). -/
theorem introK1_mem_pmlMechanismClass {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) :
    introK1 ∈ pmlMechanismClass (Fin 4) (Fin 4) (Real.log (1 / (3 * c))) c ∧
      0 < Real.log (1 / (3 * c)) ∧ Real.log (1 / (3 * c)) < -Real.log c := by
  have hc1' : c ≤ 1 / (Fintype.card (Fin 4) : ℝ) := by simpa using hc1
  rw [mem_pmlMechanismClass_iff hc0.le hc1']
  refine ⟨⟨isDiscreteMarkovKernel_introK1, fun y x x' ↦ ?_⟩,
    Real.log_pos (by rw [one_lt_div (by positivity)]; linarith), ?_⟩
  · have hexp : Real.exp (Real.log (1 / (3 * c))) = 1 / (3 * c) :=
      Real.exp_log (one_div_pos.mpr (by positivity))
    have hcol : ∑ z : Fin 4, introK1 z y = 1 := by
      fin_cases y <;> simp [Fin.sum_univ_four, introK1] <;> norm_num
    have hle : introK1 x y ≤ 1 / 3 := by dsimp [introK1]; split_ifs <;> norm_num
    have h14c : 0 ≤ (1 - (Fintype.card (Fin 4) : ℝ) * c) * introK1 x' y := by
      refine mul_nonneg ?_ (isDiscreteMarkovKernel_introK1.nonneg x' y)
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      linarith
    have h3c_nn : (0 : ℝ) ≤ 1 / (3 * c) := (one_div_pos.mpr (by positivity)).le
    rw [hexp, hcol]
    calc introK1 x y ≤ 1 / 3 := hle
      _ = (1 / (3 * c)) * (c * 1) := by field_simp [hc0.ne']
      _ ≤ (1 / (3 * c)) * (c * 1 + (1 - (Fintype.card (Fin 4) : ℝ) * c) * introK1 x' y) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h14c) h3c_nn
  · rw [← Real.log_inv, ← one_div]
    exact Real.log_lt_log (one_div_pos.mpr (by positivity))
      (one_div_lt_one_div_of_lt hc0 (by linarith))

/-- For `0 < c ≤ 1 / 4` and any `ε < -log c`, the Section I identity kernel `introK2`
fails to satisfy `(ε, c)`-PML. -/
theorem not_introK2_mem_pmlMechanismClass {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hε : ε < -Real.log c) :
    introK2 ∉ pmlMechanismClass (Fin 4) (Fin 4) ε c := by
  intro hmem
  have hc1' : c ≤ 1 / (Fintype.card (Fin 4) : ℝ) := by simpa using hc1
  have hbound := ((mem_pmlMechanismClass_iff hc0.le hc1').mp hmem).2 0 0 1
  have hcol : ∑ z : Fin 4, introK2 z 0 = 1 := by simp [introK2]
  have h00 : introK2 0 0 = 1 := by simp [introK2]
  have h10 : introK2 1 0 = 0 := by simp [introK2]
  rw [h00, hcol, h10, mul_one, mul_zero, add_zero] at hbound
  have hexp_lt : Real.exp ε < 1 / c := by
    rw [← Real.log_inv, ← one_div] at hε
    rw [← Real.exp_log (one_div_pos.mpr hc0)]
    exact Real.exp_lt_exp.mpr hε
  have hlt1 : Real.exp ε * c < 1 := (lt_div_iff₀ hc0).mp hexp_lt
  linarith

/-- **Proposition 3 (`\label{prop:disclosureprevgeneralization}`, `sections/appendix.tex:5-30`)**:
for any discrete Markov kernel `K`, any probability distribution `P` on `X`, any subset
`S : Finset X` with `0 < ∑ x ∈ S, P x`, and any `ε < -Real.log (∑ x ∈ S, P x)`, if `K` satisfies
`InformationTheory.IsEpsPML P K ε` and `K x y = 0` for every `x ∉ S` in the support of `P`, then
`outputMarginal P K y = 0` (so outcome `y` has probability `0` and `K` cannot deterministically
disclose `X ∈ S` via `y`). -/
theorem outputMarginal_eq_zero_of_isEpsPML_subset_disclosure [Fintype X] [Fintype Y]
    {K : X → Y → ℝ} {P : X → ℝ} {S : Finset X} {ε : ℝ} {y : Y}
    (hK : IsDiscreteMarkovKernel K) (hP : IsProbDist P)
    (hPML : IsEpsPML P K ε) (hS_pos : 0 < ∑ x ∈ S, P x)
    (hε : ε < -Real.log (∑ x ∈ S, P x))
    (hzero : ∀ x : X, x ∉ S → 0 < P x → K x y = 0) :
    outputMarginal P K y = 0 := by
  classical
  by_contra hne
  have hy_pos : 0 < outputMarginal P K y :=
    lt_of_le_of_ne (outputMarginal_nonneg hP.nonneg hK.nonneg y) (Ne.symm hne)
  let pS : ℝ := ∑ x ∈ S, P x
  have hpS_pos : 0 < pS := hS_pos
  have hpS_ne : pS ≠ 0 := hpS_pos.ne'
  let Q : X → ℝ := fun x ↦ if x ∈ S then P x / pS else 0
  have hQ : IsProbDist Q := by
    rw [isProbDist_iff]
    refine ⟨fun x ↦ by
      dsimp [Q]; by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]; exact div_nonneg (hP.nonneg x) hpS_pos.le
      · simp [hx], ?_⟩
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · calc ∑ x ∈ S, Q x = ∑ x ∈ S, P x / pS := Finset.sum_congr rfl fun x hx ↦ by simp [Q, hx]
        _ = (∑ x ∈ S, P x) / pS := (Finset.sum_div S P pS).symm
        _ = 1 := div_self hpS_ne
    · intro x _ hxS; simp [Q, hxS]
  have hpush : outputMarginal P K y = pS * outputMarginal Q K y := by
    rw [outputMarginal_apply, outputMarginal_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxS : x ∈ S
    · simp only [Q, hxS, ↓reduceIte]
      field_simp [hpS_ne]
    · simp only [Q, hxS, ↓reduceIte, zero_mul, mul_zero]
      rcases eq_or_lt_of_le (hP.nonneg x) with hPx0 | hPx_pos
      · rw [← hPx0, zero_mul]
      · rw [hzero x hxS hPx_pos, mul_zero]
  have hyQ_pos : 0 < outputMarginal Q K y := by
    rcases lt_or_ge 0 (outputMarginal Q K y) with h | h
    · exact h
    · linarith [mul_nonpos_of_nonneg_of_nonpos hpS_pos.le h]
  obtain ⟨xStar, hxStar_Qpos, hxStar_eq⟩ := exists_eq_pmlLikelihoodSup hQ hyQ_pos
  have hxStar_Ppos : 0 < P xStar := by
    dsimp [Q] at hxStar_Qpos
    split_ifs at hxStar_Qpos with hxS
    · exact (div_pos_iff_of_pos_right hpS_pos).mp hxStar_Qpos
    · exact absurd hxStar_Qpos (lt_irrefl 0)
  have h1_le : (1 : ℝ) ≤ pS * pmlLikelihoodSup P K y := by
    have hQ1 : 1 ≤ pmlLikelihoodSup Q K y := one_le_pmlLikelihoodSup hQ hyQ_pos
    rw [hxStar_eq] at hQ1
    have hdiv_eq :
        K xStar y / outputMarginal Q K y = pS * (K xStar y / outputMarginal P K y) := by
      rw [hpush]; field_simp [hpS_ne, hyQ_pos.ne']
    rw [hdiv_eq] at hQ1
    exact hQ1.trans
      (mul_le_mul_of_nonneg_left (div_le_pmlLikelihoodSup hy_pos hxStar_Ppos) hpS_pos.le)
  have hsup_pos : 0 < pmlLikelihoodSup P K y :=
    lt_of_lt_of_le zero_lt_one (one_le_pmlLikelihoodSup hP hy_pos)
  have hlog_ge : -Real.log pS ≤ pointwiseMaximalLeakage P K y := by
    rw [pointwiseMaximalLeakage_def]
    have hlog_mul := Real.log_le_log zero_lt_one h1_le
    rw [Real.log_one, Real.log_mul hpS_ne hsup_pos.ne'] at hlog_mul
    linarith
  have hpml_le : pointwiseMaximalLeakage P K y ≤ ε := (isEpsPML_iff.mp hPML) y hy_pos
  linarith

/-- Corollary of Proposition 3: under `IsEpsPML P K ε`
with `ε < -Real.log (∑ x ∈ S, P x)`, if `K x y = 0` for all `x ∉ S` with `0 < P x`, then
`K x y = 0` for every `x` in the support of `P`. -/
theorem eq_zero_of_isEpsPML_subset_disclosure [Fintype X] [Fintype Y]
    {K : X → Y → ℝ} {P : X → ℝ} {S : Finset X} {ε : ℝ} {y : Y}
    (hK : IsDiscreteMarkovKernel K) (hP : IsProbDist P)
    (hPML : IsEpsPML P K ε) (hS_pos : 0 < ∑ x ∈ S, P x)
    (hε : ε < -Real.log (∑ x ∈ S, P x))
    (hzero : ∀ x : X, x ∉ S → 0 < P x → K x y = 0) {x : X} (hx : 0 < P x) :
    K x y = 0 := by
  have hmarg := outputMarginal_eq_zero_of_isEpsPML_subset_disclosure hK hP hPML hS_pos hε hzero
  rw [outputMarginal_apply] at hmarg
  have hterm : P x * K x y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_nonneg (hP.nonneg z) (hK.nonneg z y)).mp
      hmarg x (Finset.mem_univ x)
  exact (mul_eq_zero.mp hterm).resolve_left hx.ne'

/-- Full-support linear-inequality form of Proposition 3: if `K x y ≤ Real.exp ε *
outputMarginal P K y` for
all `x`, `exp ε * ∑ x ∈ S, P x < 1`, and `K x y = 0` outside `S`, then `K x y = 0` for all
`x : X`. -/
theorem subset_disclosure_zero_of_pml [Fintype X] [Fintype Y] {K : X → Y → ℝ} {P : X → ℝ}
    {S : Finset X} {ε : ℝ} {y : Y} (hK : IsDiscreteMarkovKernel K) (hP : IsProbDist P)
    (hPML : ∀ x : X, K x y ≤ Real.exp ε * outputMarginal P K y)
    (hε : Real.exp ε * (∑ x ∈ S, P x) < 1)
    (hzero : ∀ x : X, x ∉ S → K x y = 0) (x : X) :
    K x y = 0 := by
  have : Nonempty X := hP.nonempty
  obtain ⟨xStar, _, hxStar⟩ := Finset.exists_max_image Finset.univ (fun z ↦ K z y)
    Finset.univ_nonempty
  have hpush_le : outputMarginal P K y ≤ K xStar y * ∑ z ∈ S, P z := by
    rw [outputMarginal_apply, ← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ ↦ by
        rw [mul_comm (P z)]
        exact mul_le_mul_of_nonneg_right (hxStar z (Finset.mem_univ z)) (hP.nonneg z)
    · intro z _ hzS; rw [hzero z hzS, mul_zero]
  have hbound : K xStar y ≤ (Real.exp ε * ∑ z ∈ S, P z) * K xStar y := by
    calc K xStar y ≤ Real.exp ε * outputMarginal P K y := hPML xStar
      _ ≤ Real.exp ε * (K xStar y * ∑ z ∈ S, P z) :=
        mul_le_mul_of_nonneg_left hpush_le (Real.exp_pos ε).le
      _ = (Real.exp ε * ∑ z ∈ S, P z) * K xStar y := by ring
  have hxStar_zero : K xStar y = 0 := by
    by_contra hne
    have hpos : 0 < K xStar y := lt_of_le_of_ne (hK.nonneg xStar y) (Ne.symm hne)
    linarith [mul_lt_mul_of_pos_right hε hpos]
  exact le_antisymm ((hxStar x (Finset.mem_univ x)).trans hxStar_zero.le) (hK.nonneg x y)

/-- **Repaired Lemma 1**: if `K ∈ ℳ(ε, c)` with `0 < c ≤ 1 / |X|`,
`1 ≤ l`, and `exp ε * ((|X| - l) * c) < 1`, then every nontrivial column `y` (`∃ x, 0 < K x y`)
has strictly fewer than `l` zeros. -/
theorem card_zero_column_lt_of_mem_pmlMechanismClass [Fintype X] [Fintype Y]
    {K : X → Y → ℝ} {ε c : ℝ} {l : ℕ} {y : Y}
    (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hl : 1 ≤ l)
    (hε : Real.exp ε * (((Fintype.card X : ℝ) - (l : ℝ)) * c) < 1)
    (hy : ∃ x : X, 0 < K x y) :
    (Finset.univ.filter (fun x : X ↦ K x y = 0)).card < l := by
  classical
  rcases hy with ⟨x₀, hx₀_pos⟩
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨hK, hLin⟩ := (mem_pmlMechanismClass_iff hc0.le hc1).mp hK_mem
  by_contra! hle
  set Z := Finset.univ.filter (fun x : X ↦ K x y = 0)
  obtain ⟨x', hx'Z⟩ := Finset.card_pos.mp (hl.trans hle)
  have hx'0 : K x' y = 0 := (Finset.mem_filter.mp hx'Z).2
  obtain ⟨xStar, _, hxStar⟩ := Finset.exists_max_image Finset.univ (fun z ↦ K z y)
    Finset.univ_nonempty
  have hxStar_pos : 0 < K xStar y := hx₀_pos.trans_le (hxStar x₀ (Finset.mem_univ x₀))
  have hsum_le : ∑ z : X, K z y ≤ ((Fintype.card X : ℝ) - (l : ℝ)) * K xStar y := by
    have hsplit : (∑ z : X, K z y) = ∑ z ∈ Finset.univ \ Z, K z y := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Z)]
      have hZ_sum : ∑ z ∈ Z, K z y = 0 :=
        Finset.sum_eq_zero fun z hz ↦ (Finset.mem_filter.mp hz).2
      linarith
    rw [hsplit]
    calc ∑ z ∈ Finset.univ \ Z, K z y ≤ ∑ _ ∈ Finset.univ \ Z, K xStar y :=
        Finset.sum_le_sum fun z _ ↦ hxStar z (Finset.mem_univ z)
      _ = ((Finset.univ \ Z).card : ℝ) * K xStar y := by simp
      _ ≤ ((Fintype.card X : ℝ) - (l : ℝ)) * K xStar y := by
        refine mul_le_mul_of_nonneg_right ?_ hxStar_pos.le
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ,
          Nat.cast_sub (Finset.card_le_univ Z)]
        have hle_cast : (l : ℝ) ≤ (Z.card : ℝ) := Nat.cast_le.mpr hle
        linarith
  have hbound := hLin y xStar x'
  rw [hx'0, mul_zero, add_zero] at hbound
  have hlt : Real.exp ε * (c * ∑ z : X, K z y) < K xStar y := by
    calc Real.exp ε * (c * ∑ z : X, K z y) ≤
          Real.exp ε * (c * (((Fintype.card X : ℝ) - (l : ℝ)) * K xStar y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hc0.le) (Real.exp_pos ε).le
      _ = (Real.exp ε * (((Fintype.card X : ℝ) - (l : ℝ)) * c)) * K xStar y := by ring
      _ < 1 * K xStar y := mul_lt_mul_of_pos_right hε hxStar_pos
      _ = K xStar y := one_mul _
  linarith

/-- **Lemma 1 (`\label{lem:privacyregion}`, `sections/privacyregions.tex:20-23`)**: exact
paper-hypothesis wrapper for `card_zero_column_lt_of_mem_pmlMechanismClass`. If
`K ∈ ℳ(ε, c)` with `0 < c ≤ 1 / |X|`, `1 ≤ l < |X|`, and `ε < -log ((|X| - l) * c)`, then
every nontrivial column `y` (`∃ x, 0 < K x y`) has strictly fewer than `l` zero entries. -/
theorem card_zero_column_lt_of_lt_neg_log [Fintype X] [Fintype Y]
    {K : X → Y → ℝ} {ε c : ℝ} {l : ℕ} {y : Y}
    (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hl : 1 ≤ l) (hlN : l < Fintype.card X)
    (hε : ε < -Real.log (((Fintype.card X : ℝ) - (l : ℝ)) * c))
    (hy : ∃ x : X, 0 < K x y) :
    (Finset.univ.filter (fun x : X ↦ K x y = 0)).card < l := by
  have hlN' : (l : ℝ) < (Fintype.card X : ℝ) := Nat.cast_lt.mpr hlN
  have hpos : 0 < ((Fintype.card X : ℝ) - (l : ℝ)) * c := mul_pos (sub_pos.mpr hlN') hc0
  have hexp_lt : Real.exp ε < (((Fintype.card X : ℝ) - (l : ℝ)) * c)⁻¹ := by
    rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_lt_exp.mpr hε
  have hbound : Real.exp ε * (((Fintype.card X : ℝ) - (l : ℝ)) * c) < 1 :=
    (mul_lt_mul_of_pos_right hexp_lt hpos).trans_eq (inv_mul_cancel₀ hpos.ne')
  exact card_zero_column_lt_of_mem_pmlMechanismClass hK_mem hc0 hc1 hl hbound hy

/-- **Literal Lemma 1 counterexample (`sections/privacyregions.tex:20-23`)**: without ruling out
an all-zero unused output column, the constant deterministic kernel `K x y = 1` for `y = 0` and
`0` for `y = 1` on `Fin 2` belongs to `ℳ(0, 1 / 4)` with `0 < -log ((2 - 1) * (1 / 4))`, yet
column `y = 1` has `2 > 1 - 1` zero entries. -/
theorem lemma1_literal_counterexample_zero_column :
    ∃ K : Fin 2 → Fin 2 → ℝ,
      K ∈ pmlMechanismClass (Fin 2) (Fin 2) 0 (1 / 4) ∧
      (0 : ℝ) < -Real.log (((2 : ℝ) - (1 : ℕ)) * (1 / 4)) ∧
      1 ≤ (Finset.univ.filter (fun x : Fin 2 ↦ K x 1 = 0)).card := by
  let K : Fin 2 → Fin 2 → ℝ := fun _ y ↦ if y = 0 then 1 else 0
  have hK : IsDiscreteMarkovKernel K := by
    rw [isDiscreteMarkovKernel_iff]; intro x; rw [isProbDist_iff]
    refine ⟨fun y ↦ by dsimp [K]; split_ifs <;> norm_num, ?_⟩
    simp [K]
  have hmem : K ∈ pmlMechanismClass (Fin 2) (Fin 2) 0 (1 / 4) := by
    refine ⟨hK, fun P ⟨hP, _⟩ x y ↦ ?_⟩
    rw [Real.exp_zero, one_mul, outputMarginal_apply]
    fin_cases y
    · change K x 0 ≤ ∑ z : Fin 2, P z * K z 0
      have h0 : ∀ z : Fin 2, K z 0 = 1 := fun _ ↦ rfl
      simp_rw [h0, mul_one]; exact hP.sum_eq_one.ge
    · change K x 1 ≤ ∑ z : Fin 2, P z * K z 1
      simp [K]
  have hlog : (0 : ℝ) < -Real.log (((2 : ℝ) - (1 : ℕ)) * (1 / 4)) := by
    rw [lt_neg, neg_zero]
    exact Real.log_neg (by norm_num) (by norm_num)
  have hcard : 1 ≤ (Finset.univ.filter (fun x : Fin 2 ↦ K x 1 = 0)).card := by
    have hflt : Finset.univ.filter (fun x : Fin 2 ↦ K x 1 = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun x _ ↦ by simp [K]
    rw [hflt, Finset.card_univ]; decide
  exact ⟨K, hmem, hlog, hcard⟩

end PriorRegionAndPMLClass

/-! ### 4. Maximal TV Contraction $\eta_{\mathrm{TV}}(\varepsilon, c)$, Lemma 2, and `xiCoeff` -/

section MaxTVContractionAndLemma2

variable {X Y : Type*}

/-- Maximal total variation contraction coefficient
`η_TV(ε, c) = sup_{K ∈ ℳ(ε, c)} η_TV(K)`. By Lemma 2
(`tvContractionOn_priorRegion_eq_tvContraction`), this equals
`sSup {r | ∃ K ∈ ℳ(ε, c), r = tvContractionOn (priorRegion X c) K}` for `0 ≤ c < 1 / |X|`, while
remaining well-defined at the singleton endpoint `c = 1 / |X|` where `priorRegion X (1 / |X|)` is
`{uniformDist X}`. -/
noncomputable def maxTVContraction (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = tvContraction K}

/-- Definitional unfolding of `maxTVContraction`. -/
lemma maxTVContraction_def (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) :
    maxTVContraction X Y ε c =
      sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = tvContraction K} := by rfl

/-- On nonempty `X`, `maxTVContraction X Y ε c` equals the supremum of `discreteDobrushinCoeff K`
over `K ∈ pmlMechanismClass X Y ε c`. -/
theorem maxTVContraction_eq_sSup_discreteDobrushinCoeff [Fintype X] [Nonempty X] [Fintype Y]
    (ε c : ℝ) :
    maxTVContraction X Y ε c =
      sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = discreteDobrushinCoeff K} := by
  rw [maxTVContraction_def]; congr 1; ext r; simp_rw [tvContraction_eq_discreteDobrushinCoeff]

/-- **Lemma 2 pointwise form**: for `0 ≤ c < 1 / |X|` on
nonempty `X`, restricting inputs to `priorRegion X c` leaves `tvContraction` unchanged. -/
theorem tvContractionOn_priorRegion_eq_tvContraction [Fintype X] [Nonempty X] [Fintype Y]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / (Fintype.card X : ℝ)) (K : X → Y → ℝ) :
    tvContractionOn (priorRegion X c) K = tvContraction K := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 < 1 - (Fintype.card X : ℝ) * c := by linarith [(lt_div_iff₀' hN).mp hc1]
  let Φ : (X → ℝ) → (X → ℝ) := fun P x ↦ (1 - (Fintype.card X : ℝ) * c) * P x + c
  have htv_Φ : ∀ P Q : X → ℝ,
      finTvDist (Φ P) (Φ Q) = (1 - (Fintype.card X : ℝ) * c) * finTvDist P Q := fun P Q ↦ by
    rw [finTvDist_apply, finTvDist_apply, ← mul_left_comm (1 / 2 : ℝ)]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp [Φ]
    rw [show (1 - (Fintype.card X : ℝ) * c) * P x + c -
        ((1 - (Fintype.card X : ℝ) * c) * Q x + c) =
        (1 - (Fintype.card X : ℝ) * c) * (P x - Q x) by ring, abs_mul, abs_of_pos h1Nc]
  have htv_out_Φ : ∀ P Q : X → ℝ,
      finTvDist (outputMarginal (Φ P) K) (outputMarginal (Φ Q) K) =
        (1 - (Fintype.card X : ℝ) * c) *
          finTvDist (outputMarginal P K) (outputMarginal Q K) := fun P Q ↦ by
    rw [finTvDist_apply, finTvDist_apply, ← mul_left_comm (1 / 2 : ℝ)]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [outputMarginal_affine_const, outputMarginal_affine_const,
      show (1 - (Fintype.card X : ℝ) * c) * outputMarginal P K y + c * (∑ x : X, K x y) -
        ((1 - (Fintype.card X : ℝ) * c) * outputMarginal Q K y + c * (∑ x : X, K x y)) =
        (1 - (Fintype.card X : ℝ) * c) * (outputMarginal P K y - outputMarginal Q K y) by ring,
      abs_mul, abs_of_pos h1Nc]
  rw [tvContraction_def, tvContractionOn_def, tvContractionOn_def]; congr 1; ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨Q₁, hQ₁, Q₂, hQ₂, hne, rfl⟩
    obtain ⟨P₁, hP₁, hQ₁_eq⟩ := (mem_priorRegion_iff_exists_affine hc0 hc1.le).mp hQ₁
    obtain ⟨P₂, hP₂, hQ₂_eq⟩ := (mem_priorRegion_iff_exists_affine hc0 hc1.le).mp hQ₂
    have hΦ₁ : Q₁ = Φ P₁ := funext hQ₁_eq
    have hΦ₂ : Q₂ = Φ P₂ := funext hQ₂_eq
    rw [hΦ₁, hΦ₂, htv_Φ] at hne; rw [hΦ₁, hΦ₂, htv_Φ, htv_out_Φ]
    exact ⟨P₁, hP₁, P₂, hP₂, right_ne_zero_of_mul hne, mul_div_mul_left _ _ h1Nc.ne'⟩
  · rintro ⟨P₁, hP₁, P₂, hP₂, hne, rfl⟩
    have hΦ₁ : Φ P₁ ∈ priorRegion X c :=
      (mem_priorRegion_iff_exists_affine hc0 hc1.le).mpr ⟨P₁, hP₁, fun _ ↦ rfl⟩
    have hΦ₂ : Φ P₂ ∈ priorRegion X c :=
      (mem_priorRegion_iff_exists_affine hc0 hc1.le).mpr ⟨P₂, hP₂, fun _ ↦ rfl⟩
    refine ⟨Φ P₁, hΦ₁, Φ P₂, hΦ₂, ?_, ?_⟩
    · rw [htv_Φ]; exact mul_ne_zero h1Nc.ne' hne
    · rw [htv_Φ, htv_out_Φ, mul_div_mul_left _ _ h1Nc.ne']

/-- For `0 ≤ c < 1 / |X|` on nonempty `X`,
`tvContractionOn (priorRegion X c) K = discreteDobrushinCoeff K`. -/
theorem tvContractionOn_priorRegion_eq_discreteDobrushinCoeff [Fintype X] [Nonempty X] [Fintype Y]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / (Fintype.card X : ℝ)) (K : X → Y → ℝ) :
    tvContractionOn (priorRegion X c) K = discreteDobrushinCoeff K :=
  (tvContractionOn_priorRegion_eq_tvContraction hc0 hc1 K).trans
    (tvContraction_eq_discreteDobrushinCoeff K)

/-- **Lemma 2**: for `0 ≤ c < 1 / |X|` on nonempty `X`,
`maxTVContraction X Y ε c = sSup {r | ∃ K ∈ ℳ(ε, c), r = tvContractionOn (priorRegion X c) K}`. -/
theorem maxTVContraction_eq_sSup_tvContractionOn_priorRegion [Fintype X] [Nonempty X] [Fintype Y]
    (ε : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / (Fintype.card X : ℝ)) :
    maxTVContraction X Y ε c =
      sSup {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = tvContractionOn (priorRegion X c) K} := by
  rw [maxTVContraction_def]; congr 1; ext r
  simp_rw [tvContractionOn_priorRegion_eq_tvContraction hc0 hc1]

/-- Closed-form private Dobrushin bound
`Ξ(ε, c) = min ((exp ε - 1) / (exp ε * (1 - |X| * c) + 1)) 1`. -/
noncomputable def xiCoeff (X : Type*) [Fintype X] (ε c : ℝ) : ℝ :=
  min ((Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1)) 1

/-- Definitional unfolding of `xiCoeff`. -/
lemma xiCoeff_def (X : Type*) [Fintype X] (ε c : ℝ) :
    xiCoeff X ε c =
      min ((Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1)) 1 := by rfl

/-- Pointwise evaluation of `xiCoeff`. -/
@[simp, grind =]
lemma xiCoeff_apply [Fintype X] (ε c : ℝ) :
    xiCoeff X ε c =
      min ((Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1)) 1 := by rfl

end MaxTVContractionAndLemma2

end Papers.arxiv_2601_09498
