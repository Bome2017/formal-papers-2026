module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justice Owusu Agyemang, Jerry John Kponyo,
   Kwame Opuni-Boachie Obour Agyekum, Francisca Adoma Acheampong, Kwame Agyeman-Prempeh Agyekum,
   James Dzisi Gadze, "Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in
   LLM Pipelines", arXiv:2606.03739 (v1), https://arxiv.org/abs/2606.03739v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Sort
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Factor Information Energy and Budget Optimality

Formalization of multi-factor token information energy, self-calibrating domain energy, frozen
tokens, and budget-constrained mutual information optimality from Agyemang, Kponyo, Obour Agyekum,
Acheampong, Agyekum, and Gadze, *Entropy Gate: Entropy Quenching for Near-Lossless Token
Compression in LLM Pipelines* (`arXiv:2606.03739v1`).

## Main declarations

* `Papers.arxiv_2606_03739.EnergyWeights`, `Papers.arxiv_2606_03739.defaultEnergyWeights`,
  `Papers.arxiv_2606_03739.ablationNoStatWeights`,
  `Papers.arxiv_2606_03739.ablationNoStructWeights`,
  `Papers.arxiv_2606_03739.ablationNoPosWeights`: normalized convex energy weights.
* `Papers.arxiv_2606_03739.SyntacticRole`, `Papers.arxiv_2606_03739.roleWeight`,
  `Papers.arxiv_2606_03739.structEnergy`, `Papers.arxiv_2606_03739.structEnergy_injective`,
  `Papers.arxiv_2606_03739.structEnergy_strict_chain`: ten-class syntactic taxonomy and bounds.
* `Papers.arxiv_2606_03739.rawPosEnergy`, `Papers.arxiv_2606_03739.posEnergy`,
  `Papers.arxiv_2606_03739.posEnergy_mem_Icc`, `Papers.arxiv_2606_03739.posEnergy_strictAnti`:
  exponential positional decay scaled to `[0.1, 0.9]`.
* `Papers.arxiv_2606_03739.tokenFreq`, `Papers.arxiv_2606_03739.termFreq`,
  `Papers.arxiv_2606_03739.chunkDocFreq`, `Papers.arxiv_2606_03739.inverseDocFreq`,
  `Papers.arxiv_2606_03739.statEnergy`, `Papers.arxiv_2606_03739.overlappingChunk`,
  `Papers.arxiv_2606_03739.statEnergy_antitone_docFreq`,
  `Papers.arxiv_2606_03739.statEnergy_antitone_chunks`: multi-chunk TF-IDF statistical energy.
* `Papers.arxiv_2606_03739.posDist`, `Papers.arxiv_2606_03739.domainEnergy`,
  `Papers.arxiv_2606_03739.effectiveStructEnergy`,
  `Papers.arxiv_2606_03739.domainEnergy_eq_exp_neg_inf`,
  `Papers.arxiv_2606_03739.domainEnergy_gt_three_tenths`,
  `Papers.arxiv_2606_03739.effectiveStructEnergy_gt_three_tenths`: self-calibrating domain
  energy.
* `Papers.arxiv_2606_03739.multiFactorEnergy`, `Papers.arxiv_2606_03739.extendedEnergy`,
  `Papers.arxiv_2606_03739.extendedEnergy_frozen_gt_nonfrozen`: convex energy and `WithTop ℝ`
  frozen-token extension.
* `Papers.arxiv_2606_03739.sortedEnergyList`, `Papers.arxiv_2606_03739.topKIndices`,
  `Papers.arxiv_2606_03739.topKIndices_preserves_frozen`,
  `Papers.arxiv_2606_03739.topKIndices_maximizes_sum`,
  `Papers.arxiv_2606_03739.topKIndices_maximizes_surprisal_sum`,
  `Papers.arxiv_2606_03739.energy_optimality_mutualInfo`: descending-energy top-`B` selection
  and mutual information optimality.
* `Papers.arxiv_2606_03739.exists_distinct_energyWeights`,
  `Papers.arxiv_2606_03739.exists_domainEnergy_gt_three_tenths`,
  `Papers.arxiv_2606_03739.exists_topKIndices_preserves_frozen_and_maximizes`,
  `Papers.arxiv_2606_03739.exists_energy_optimality_mutualInfo`: domain-authentic non-vacuity
  witnesses.

## Source correspondence

* Multi-Factor Information Energy (`\mathrm{eq:multi-factor}`): `EnergyWeights`,
  `defaultEnergyWeights`, `multiFactorEnergy`, `multiFactorEnergy_mem_Icc`.
* Statistical Energy (`\mathrm{def:stat-energy}`): `tokenFreq`, `termFreq`, `chunkDocFreq`,
  `inverseDocFreq`, `statEnergy`, `overlappingChunk`, `statEnergy_pos`,
  `statEnergy_antitone_docFreq`, `statEnergy_antitone_chunks`.
* Structural Energy (`\mathrm{def:struct-energy}`): `SyntacticRole`, `roleWeight`,
  `structEnergy`, `structEnergy_nonneg`, `structEnergy_le_one`, `structEnergy_injective`,
  `structEnergy_strict_chain`.
* Positional Energy (`\mathrm{def:pos-energy}`): `rawPosEnergy`, `posEnergy`, `posEnergy_mem_Icc`,
  `posEnergy_strictAnti`.
* Frozen Tokens (`\mathrm{def:frozen}`): `extendedEnergy`, `extendedEnergy_of_mem`,
  `extendedEnergy_of_notMem`, `extendedEnergy_frozen_gt_nonfrozen`.
* Energy Optimality (`\mathrm{thm:optimality}`): `sortedEnergyList`, `topKIndices`,
  `topKIndices_card`, `topKIndices_mono`, `topKIndices_ge_of_notMem`,
  `topKIndices_preserves_frozen`, `topKIndices_maximizes_sum`,
  `topKIndices_maximizes_surprisal_sum`, `compression_mutualInfoRV_le`,
  `energy_optimality_mutualInfo`.
* Self-Calibrating Domain Energy (`\mathrm{sec:domain-energy}`, `\mathrm{lem:domain-energy}`):
  `posDist`, `domainEnergy`, `effectiveStructEnergy`, `domainEnergy_ge_exp_of_mem`,
  `domainEnergy_eq_exp_neg_inf`, `domainEnergy_gt_three_tenths`,
  `effectiveStructEnergy_gt_three_tenths`.
* Ablation Methodology (`\mathrm{sec:evaluation}`): `ablationNoStatWeights`,
  `ablationNoStructWeights`, `ablationNoPosWeights`.
* Domain-Authentic Non-Vacuity Witnesses: `exists_distinct_energyWeights`,
  `exists_domainEnergy_gt_three_tenths`, `exists_topKIndices_preserves_frozen_and_maximizes`,
  `exists_energy_optimality_mutualInfo`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_03739

/-! ### Convex Energy Weights and Ablation Configurations -/

/-- Normalized convex combination weights `(wStat, wStruct, wPos)` for statistical, structural,
and positional information energy components. -/
@[ext]
structure EnergyWeights where
  /-- Statistical TF-IDF weight. -/
  wStat : ℝ
  /-- Structural syntactic weight. -/
  wStruct : ℝ
  /-- Positional decay weight. -/
  wPos : ℝ
  /-- Nonnegativity of `wStat`. -/
  wStat_nonneg : 0 ≤ wStat
  /-- Nonnegativity of `wStruct`. -/
  wStruct_nonneg : 0 ≤ wStruct
  /-- Nonnegativity of `wPos`. -/
  wPos_nonneg : 0 ≤ wPos
  /-- Convex normalization `wStat + wStruct + wPos = 1`. -/
  sum_eq_one : wStat + wStruct + wPos = 1

/-- Upper bound `w.wStat ≤ 1`. -/
theorem EnergyWeights.wStat_le_one (w : EnergyWeights) : w.wStat ≤ 1 := by
  linarith [w.wStruct_nonneg, w.wPos_nonneg, w.sum_eq_one]

/-- Upper bound `w.wStruct ≤ 1`. -/
theorem EnergyWeights.wStruct_le_one (w : EnergyWeights) : w.wStruct ≤ 1 := by
  linarith [w.wStat_nonneg, w.wPos_nonneg, w.sum_eq_one]

/-- Upper bound `w.wPos ≤ 1`. -/
theorem EnergyWeights.wPos_le_one (w : EnergyWeights) : w.wPos ≤ 1 := by
  linarith [w.wStat_nonneg, w.wStruct_nonneg, w.sum_eq_one]

/-- Default multi-factor energy weights `(0.5, 0.3, 0.2)`. -/
def defaultEnergyWeights : EnergyWeights :=
  ⟨0.5, 0.3, 0.2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Definitional unfolding of `defaultEnergyWeights`. -/
theorem defaultEnergyWeights_def :
    defaultEnergyWeights = ⟨0.5, 0.3, 0.2, by norm_num, by norm_num, by norm_num, by norm_num⟩ :=
  rfl

@[simp, grind =] theorem defaultEnergyWeights_wStat : defaultEnergyWeights.wStat = 0.5 := rfl
@[simp, grind =] theorem defaultEnergyWeights_wStruct : defaultEnergyWeights.wStruct = 0.3 := rfl
@[simp, grind =] theorem defaultEnergyWeights_wPos : defaultEnergyWeights.wPos = 0.2 := rfl

/-- Ablation weights without statistical energy: `(0, 0.6, 0.4)`. -/
def ablationNoStatWeights : EnergyWeights :=
  ⟨0, 0.6, 0.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Definitional unfolding of `ablationNoStatWeights`. -/
theorem ablationNoStatWeights_def :
    ablationNoStatWeights = ⟨0, 0.6, 0.4, by norm_num, by norm_num, by norm_num, by norm_num⟩ :=
  rfl

@[simp, grind =] theorem ablationNoStatWeights_wStat : ablationNoStatWeights.wStat = 0 := rfl
@[simp, grind =] theorem ablationNoStatWeights_wStruct : ablationNoStatWeights.wStruct = 0.6 := rfl
@[simp, grind =] theorem ablationNoStatWeights_wPos : ablationNoStatWeights.wPos = 0.4 := rfl

/-- Ablation weights without structural energy: `(0.65, 0, 0.35)`. -/
def ablationNoStructWeights : EnergyWeights :=
  ⟨0.65, 0, 0.35, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Definitional unfolding of `ablationNoStructWeights`. -/
theorem ablationNoStructWeights_def :
    ablationNoStructWeights =
      ⟨0.65, 0, 0.35, by norm_num, by norm_num, by norm_num, by norm_num⟩ := rfl

@[simp, grind =] theorem ablationNoStructWeights_wStat :
    ablationNoStructWeights.wStat = 0.65 := rfl
@[simp, grind =] theorem ablationNoStructWeights_wStruct :
    ablationNoStructWeights.wStruct = 0 := rfl
@[simp, grind =] theorem ablationNoStructWeights_wPos :
    ablationNoStructWeights.wPos = 0.35 := rfl

/-- Ablation weights without positional energy: `(0.55, 0.45, 0)`. -/
def ablationNoPosWeights : EnergyWeights :=
  ⟨0.55, 0.45, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Definitional unfolding of `ablationNoPosWeights`. -/
theorem ablationNoPosWeights_def :
    ablationNoPosWeights =
      ⟨0.55, 0.45, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩ := rfl

@[simp, grind =] theorem ablationNoPosWeights_wStat :
    ablationNoPosWeights.wStat = 0.55 := rfl
@[simp, grind =] theorem ablationNoPosWeights_wStruct :
    ablationNoPosWeights.wStruct = 0.45 := rfl
@[simp, grind =] theorem ablationNoPosWeights_wPos :
    ablationNoPosWeights.wPos = 0 := rfl

/-! ### Syntactic Roles and Structural Energy -/

/-- Ten-class syntactic role classification assigned to prompt tokens. -/
inductive SyntacticRole where
  | keyword | identifier | builtinConstant | numericLiteral | stringLiteral
  | operator | comment | punctuation | whitespace | other
  deriving DecidableEq, Repr

/-- AST-derived importance weight `ρ` associated with each `SyntacticRole`. -/
def roleWeight : SyntacticRole → ℝ
  | .keyword => 0.85 | .identifier => 0.65 | .builtinConstant => 0.55
  | .numericLiteral => 0.45 | .stringLiteral => 0.40 | .operator => 0.30
  | .comment => 0.20 | .punctuation => 0.15 | .whitespace => 0 | .other => 0.10

/-- Definitional unfolding of `roleWeight`. -/
theorem roleWeight_def (r : SyntacticRole) :
    roleWeight r = match r with
      | .keyword => 0.85 | .identifier => 0.65 | .builtinConstant => 0.55
      | .numericLiteral => 0.45 | .stringLiteral => 0.40 | .operator => 0.30
      | .comment => 0.20 | .punctuation => 0.15 | .whitespace => 0 | .other => 0.10 := by
  cases r <;> rfl

/-- Structural energy `E^struct(r)` of a token with syntactic role `r`. -/
def structEnergy (r : SyntacticRole) : ℝ := roleWeight r

/-- Definitional unfolding of `structEnergy` as `roleWeight r`. -/
theorem structEnergy_def (r : SyntacticRole) : structEnergy r = roleWeight r := rfl

@[simp, grind =] theorem structEnergy_keyword : structEnergy .keyword = 0.85 := rfl
@[simp, grind =] theorem structEnergy_identifier : structEnergy .identifier = 0.65 := rfl
@[simp, grind =] theorem structEnergy_builtinConstant :
    structEnergy .builtinConstant = 0.55 := rfl
@[simp, grind =] theorem structEnergy_numericLiteral : structEnergy .numericLiteral = 0.45 := rfl
@[simp, grind =] theorem structEnergy_stringLiteral : structEnergy .stringLiteral = 0.40 := rfl
@[simp, grind =] theorem structEnergy_operator : structEnergy .operator = 0.30 := rfl
@[simp, grind =] theorem structEnergy_comment : structEnergy .comment = 0.20 := rfl
@[simp, grind =] theorem structEnergy_punctuation : structEnergy .punctuation = 0.15 := rfl
@[simp, grind =] theorem structEnergy_whitespace : structEnergy .whitespace = 0 := rfl
@[simp, grind =] theorem structEnergy_other : structEnergy .other = 0.10 := rfl

/-- Structural energy is nonnegative for every syntactic role. -/
theorem structEnergy_nonneg (r : SyntacticRole) : 0 ≤ structEnergy r := by cases r <;> norm_num

/-- Structural energy is bounded above by `1` for every syntactic role. -/
theorem structEnergy_le_one (r : SyntacticRole) : structEnergy r ≤ 1 := by cases r <;> norm_num

/-- Structural energy lies in `[0, 1]` for every syntactic role. -/
theorem structEnergy_mem_Icc (r : SyntacticRole) : structEnergy r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨structEnergy_nonneg r, structEnergy_le_one r⟩

/-- Keywords attain the maximum structural energy among all syntactic roles. -/
theorem structEnergy_le_keyword (r : SyntacticRole) :
    structEnergy r ≤ structEnergy .keyword := by cases r <;> norm_num

/-- Whitespace attains the minimum structural energy among all syntactic roles. -/
theorem structEnergy_whitespace_le (r : SyntacticRole) :
    structEnergy .whitespace ≤ structEnergy r := by cases r <;> norm_num

/-- Distinct syntactic roles have distinct structural energies. -/
theorem structEnergy_injective : Function.Injective structEnergy := by
  intro r₁ r₂ h; cases r₁ <;> cases r₂ <;> simp_all <;> norm_num at h

/-- Strict ordering: whitespace (`0.00`) < other (`0.10`). -/
theorem structEnergy_whitespace_lt_other :
    structEnergy .whitespace < structEnergy .other := by norm_num

/-- Strict ordering: other (`0.10`) < punctuation (`0.15`). -/
theorem structEnergy_other_lt_punctuation :
    structEnergy .other < structEnergy .punctuation := by norm_num

/-- Strict ordering: punctuation (`0.15`) < comment (`0.20`). -/
theorem structEnergy_punctuation_lt_comment :
    structEnergy .punctuation < structEnergy .comment := by norm_num

/-- Strict ordering: comment (`0.20`) < operator (`0.30`). -/
theorem structEnergy_comment_lt_operator :
    structEnergy .comment < structEnergy .operator := by norm_num

/-- Strict ordering: operator (`0.30`) < string literal (`0.40`). -/
theorem structEnergy_operator_lt_stringLiteral :
    structEnergy .operator < structEnergy .stringLiteral := by norm_num

/-- Strict ordering: string literal (`0.40`) < numeric literal (`0.45`). -/
theorem structEnergy_stringLiteral_lt_numericLiteral :
    structEnergy .stringLiteral < structEnergy .numericLiteral := by norm_num

/-- Strict ordering: numeric literal (`0.45`) < built-in constant (`0.55`). -/
theorem structEnergy_numericLiteral_lt_builtinConstant :
    structEnergy .numericLiteral < structEnergy .builtinConstant := by norm_num

/-- Strict ordering: built-in constant (`0.55`) < identifier (`0.65`). -/
theorem structEnergy_builtinConstant_lt_identifier :
    structEnergy .builtinConstant < structEnergy .identifier := by norm_num

/-- Strict ordering: identifier (`0.65`) < keyword (`0.85`). -/
theorem structEnergy_identifier_lt_keyword :
    structEnergy .identifier < structEnergy .keyword := by norm_num

/-- Complete strict ordering chain across all ten syntactic roles. -/
theorem structEnergy_strict_chain :
    structEnergy .whitespace < structEnergy .other ∧
      structEnergy .other < structEnergy .punctuation ∧
      structEnergy .punctuation < structEnergy .comment ∧
      structEnergy .comment < structEnergy .operator ∧
      structEnergy .operator < structEnergy .stringLiteral ∧
      structEnergy .stringLiteral < structEnergy .numericLiteral ∧
      structEnergy .numericLiteral < structEnergy .builtinConstant ∧
      structEnergy .builtinConstant < structEnergy .identifier ∧
      structEnergy .identifier < structEnergy .keyword := by norm_num

/-! ### Positional Energy -/

/-- Unscaled exponential positional decay `exp(-i / (0.15 * n))`. -/
noncomputable def rawPosEnergy (n i : ℕ) : ℝ := Real.exp (-(i : ℝ) / (0.15 * (n : ℝ)))

/-- Definitional unfolding of `rawPosEnergy`. -/
theorem rawPosEnergy_def (n i : ℕ) :
    rawPosEnergy n i = Real.exp (-(i : ℝ) / (0.15 * (n : ℝ))) := rfl

/-- Affine-scaled positional energy `0.1 + 0.8 * rawPosEnergy n i`. -/
noncomputable def posEnergy (n i : ℕ) : ℝ := 0.1 + 0.8 * rawPosEnergy n i

/-- Definitional unfolding of `posEnergy`. -/
theorem posEnergy_def (n i : ℕ) : posEnergy n i = 0.1 + 0.8 * rawPosEnergy n i := rfl

/-- Raw positional energy is strictly positive. -/
theorem rawPosEnergy_pos (n i : ℕ) : 0 < rawPosEnergy n i := by
  rw [rawPosEnergy_def]; exact Real.exp_pos _

/-- Raw positional energy is at most `1` when `0 < n`. -/
theorem rawPosEnergy_le_one {n : ℕ} (hn : 0 < n) (i : ℕ) : rawPosEnergy n i ≤ 1 := by
  rw [rawPosEnergy_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg i)) (by positivity)

/-- At position `0` in a nonempty prompt (`0 < n`), positional energy equals `0.9`. -/
theorem posEnergy_zero {n : ℕ} (hn : 0 < n) : posEnergy n 0 = 0.9 := by
  have hne : (0.15 * (n : ℝ)) ≠ 0 := by positivity
  rw [posEnergy_def, rawPosEnergy_def]
  simp only [CharP.cast_eq_zero, neg_zero, zero_div, Real.exp_zero]; norm_num

/-- Positional energy strictly exceeds `0.1`. -/
theorem posEnergy_gt_tenth (n i : ℕ) : 0.1 < posEnergy n i := by
  rw [posEnergy_def]; linarith [rawPosEnergy_pos n i]

/-- For a nonempty prompt (`0 < n`), positional energy lies in `[0.1, 0.9]`. -/
theorem posEnergy_mem_Icc {n : ℕ} (hn : 0 < n) (i : ℕ) :
    posEnergy n i ∈ Set.Icc (0.1 : ℝ) 0.9 := by
  refine ⟨(posEnergy_gt_tenth n i).le, ?_⟩
  rw [posEnergy_def]; linarith [rawPosEnergy_le_one hn i]

/-- For a nonempty prompt (`0 < n`), positional energy lies in `[0, 1]`. -/
theorem posEnergy_mem_unit_Icc {n : ℕ} (hn : 0 < n) (i : ℕ) :
    posEnergy n i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := posEnergy_mem_Icc hn i; exact ⟨by linarith, by linarith⟩

/-- For a nonempty prompt (`0 < n`), positional energy is strictly decreasing in `i`. -/
theorem posEnergy_strictAnti {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i < j) :
    posEnergy n j < posEnergy n i := by
  have harg : -(j : ℝ) / (0.15 * (n : ℝ)) < -(i : ℝ) / (0.15 * (n : ℝ)) :=
    div_lt_div_of_pos_right (neg_lt_neg (Nat.cast_lt.mpr hij)) (by positivity)
  have hraw : rawPosEnergy n j < rawPosEnergy n i := by
    rw [rawPosEnergy_def, rawPosEnergy_def]; exact Real.exp_lt_exp.mpr harg
  rw [posEnergy_def, posEnergy_def]; linarith

/-- For a nonempty prompt (`0 < n`), positional energy is antitone in `i`. -/
theorem posEnergy_antitone {n : ℕ} (hn : 0 < n) : Antitone (posEnergy n) :=
  fun _ _ hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl)
    (fun h ↦ (posEnergy_strictAnti hn h).le)

/-! ### Statistical Energy (Multi-Chunk TF-IDF) -/

/-- Raw frequency count of token `t` in prompt `p : Fin n → V`. -/
def tokenFreq {n : ℕ} {V : Type*} [DecidableEq V] (p : Fin n → V) (t : V) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ p i = t).card

/-- Definitional unfolding of `tokenFreq`. -/
theorem tokenFreq_def {n : ℕ} {V : Type*} [DecidableEq V] (p : Fin n → V) (t : V) :
    tokenFreq p t = (Finset.univ.filter fun i : Fin n ↦ p i = t).card := rfl

/-- Token frequency in a length-`n` prompt never exceeds `n`. -/
theorem tokenFreq_le {n : ℕ} {V : Type*} [DecidableEq V] (p : Fin n → V) (t : V) :
    tokenFreq p t ≤ n := by
  rw [tokenFreq_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Laplace-smoothed term frequency `(f(t) + 1) / (n + |V|)`. -/
noncomputable def termFreq {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (t : V) : ℝ :=
  ((tokenFreq p t : ℝ) + 1) / ((n : ℝ) + (Fintype.card V : ℝ))

/-- Definitional unfolding of `termFreq`. -/
theorem termFreq_def {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (p : Fin n → V) (t : V) :
    termFreq p t = ((tokenFreq p t : ℝ) + 1) / ((n : ℝ) + (Fintype.card V : ℝ)) := rfl

/-- Number of chunks `k : Fin K` containing token `t`. -/
def chunkDocFreq {K : ℕ} {V : Type*} [DecidableEq V] (chunks : Fin K → Finset V) (t : V) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ t ∈ chunks k).card

/-- Definitional unfolding of `chunkDocFreq`. -/
theorem chunkDocFreq_def {K : ℕ} {V : Type*} [DecidableEq V] (chunks : Fin K → Finset V) (t : V) :
    chunkDocFreq chunks t = (Finset.univ.filter fun k : Fin K ↦ t ∈ chunks k).card := rfl

/-- Chunk document frequency never exceeds `K`. -/
theorem chunkDocFreq_le {K : ℕ} {V : Type*} [DecidableEq V] (chunks : Fin K → Finset V) (t : V) :
    chunkDocFreq chunks t ≤ K := by
  rw [chunkDocFreq_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)

/-- Smoothed inverse document frequency `log((K + 1) / (df(t) + 1)) + 1`. -/
noncomputable def inverseDocFreq {K : ℕ} {V : Type*} [DecidableEq V]
    (chunks : Fin K → Finset V) (t : V) : ℝ :=
  Real.log (((K : ℝ) + 1) / ((chunkDocFreq chunks t : ℝ) + 1)) + 1

/-- Definitional unfolding of `inverseDocFreq`. -/
theorem inverseDocFreq_def {K : ℕ} {V : Type*} [DecidableEq V]
    (chunks : Fin K → Finset V) (t : V) :
    inverseDocFreq chunks t =
      Real.log (((K : ℝ) + 1) / ((chunkDocFreq chunks t : ℝ) + 1)) + 1 := rfl

/-- Multi-chunk TF-IDF statistical energy `TF(t) * IDF(t)`. -/
noncomputable def statEnergy {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (t : V) : ℝ :=
  termFreq p t * inverseDocFreq chunks t

/-- Definitional unfolding of `statEnergy`. -/
theorem statEnergy_def {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (t : V) :
    statEnergy p chunks t = termFreq p t * inverseDocFreq chunks t := rfl

/-- Distinct tokens in positions `[k * stride, k * stride + size)` of prompt `p`. -/
noncomputable def overlappingChunk {n : ℕ} {V : Type*}
    (p : Fin n → V) (size stride k : ℕ) : Finset V :=
  have := Classical.decEq V
  (Finset.univ.filter fun i : Fin n ↦ k * stride ≤ i.1 ∧ i.1 < k * stride + size).image p

/-- Definitional unfolding of `overlappingChunk`. -/
theorem overlappingChunk_def {n : ℕ} {V : Type*} (p : Fin n → V) (size stride k : ℕ) :
    overlappingChunk p size stride k =
      @Finset.image (Fin n) V (Classical.decEq V) p
        (Finset.univ.filter fun i : Fin n ↦ k * stride ≤ i.1 ∧ i.1 < k * stride + size) := rfl

/-- Membership characterization for `overlappingChunk`. -/
@[simp, grind =]
theorem mem_overlappingChunk {n : ℕ} {V : Type*} (p : Fin n → V) (size stride k : ℕ) (t : V) :
    t ∈ overlappingChunk p size stride k ↔
      ∃ i : Fin n, k * stride ≤ i.1 ∧ i.1 < k * stride + size ∧ p i = t := by
  classical
  rw [overlappingChunk_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

/-- Laplace-smoothed term frequency is strictly positive. -/
theorem termFreq_pos {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (t : V) : 0 < termFreq p t := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  rw [termFreq_def]; positivity

/-- Laplace-smoothed term frequency is bounded above by `1`. -/
theorem termFreq_le_one {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (t : V) : termFreq p t ≤ 1 := by
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨t⟩
  have hfreq : (tokenFreq p t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (tokenFreq_le p t)
  rw [termFreq_def, div_le_one (by linarith)]; linarith

/-- Laplace-smoothed term frequency lies in `[0, 1]`. -/
theorem termFreq_mem_Icc {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (t : V) : termFreq p t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(termFreq_pos p t).le, termFreq_le_one p t⟩

/-- Smoothed inverse document frequency is at least `1`. -/
theorem inverseDocFreq_ge_one {K : ℕ} {V : Type*} [DecidableEq V]
    (chunks : Fin K → Finset V) (t : V) : 1 ≤ inverseDocFreq chunks t := by
  have hdoc : (chunkDocFreq chunks t : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (chunkDocFreq_le chunks t)
  have hratio : (1 : ℝ) ≤ ((K : ℝ) + 1) / ((chunkDocFreq chunks t : ℝ) + 1) :=
    (one_le_div (by positivity)).mpr (by linarith)
  rw [inverseDocFreq_def]; linarith [Real.log_nonneg hratio]

/-- Smoothed inverse document frequency is strictly positive. -/
theorem inverseDocFreq_pos {K : ℕ} {V : Type*} [DecidableEq V]
    (chunks : Fin K → Finset V) (t : V) : 0 < inverseDocFreq chunks t := by
  linarith [inverseDocFreq_ge_one chunks t]

/-- Strictly fewer chunks containing a token implies strictly higher inverse document frequency. -/
theorem inverseDocFreq_strictAnti_docFreq {K : ℕ} {V : Type*} [DecidableEq V]
    (chunks₁ chunks₂ : Fin K → Finset V) {t₁ t₂ : V}
    (hdoc : chunkDocFreq chunks₁ t₁ < chunkDocFreq chunks₂ t₂) :
    inverseDocFreq chunks₂ t₂ < inverseDocFreq chunks₁ t₁ := by
  have hlt : (chunkDocFreq chunks₁ t₁ : ℝ) + 1 < (chunkDocFreq chunks₂ t₂ : ℝ) + 1 := by
    have : (chunkDocFreq chunks₁ t₁ : ℝ) < (chunkDocFreq chunks₂ t₂ : ℝ) := Nat.cast_lt.mpr hdoc
    linarith
  have hdiv : ((K : ℝ) + 1) / ((chunkDocFreq chunks₂ t₂ : ℝ) + 1) <
      ((K : ℝ) + 1) / ((chunkDocFreq chunks₁ t₁ : ℝ) + 1) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hlt
  rw [inverseDocFreq_def, inverseDocFreq_def]; linarith [Real.log_lt_log (by positivity) hdiv]

/-- Multi-chunk TF-IDF statistical energy is strictly positive. -/
theorem statEnergy_pos {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (t : V) : 0 < statEnergy p chunks t := by
  rw [statEnergy_def]; exact mul_pos (termFreq_pos p t) (inverseDocFreq_pos chunks t)

/-- Equal prompt frequency and strictly fewer chunks implies strictly higher `statEnergy`. -/
theorem statEnergy_antitone_docFreq {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) {t₁ t₂ : V}
    (hfreq : tokenFreq p t₁ = tokenFreq p t₂)
    (hdoc : chunkDocFreq chunks t₁ < chunkDocFreq chunks t₂) :
    statEnergy p chunks t₂ < statEnergy p chunks t₁ := by
  have htf : termFreq p t₁ = termFreq p t₂ := by rw [termFreq_def, termFreq_def, hfreq]
  rw [statEnergy_def, statEnergy_def, ← htf]
  exact mul_lt_mul_of_pos_left (inverseDocFreq_strictAnti_docFreq chunks chunks hdoc)
    (termFreq_pos p t₁)

/-- For fixed `t` and `p`, appearing in strictly fewer chunks yields strictly higher
`statEnergy`. -/
theorem statEnergy_antitone_chunks {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks₁ chunks₂ : Fin K → Finset V) (t : V)
    (hdoc : chunkDocFreq chunks₁ t < chunkDocFreq chunks₂ t) :
    statEnergy p chunks₂ t < statEnergy p chunks₁ t := by
  rw [statEnergy_def, statEnergy_def]
  exact mul_lt_mul_of_pos_left (inverseDocFreq_strictAnti_docFreq chunks₁ chunks₂ hdoc)
    (termFreq_pos p t)

/-! ### Self-Calibrating Domain Energy -/

/-- Symmetric discrete position distance `|i - j|` on `ℕ`. -/
def posDist (i j : ℕ) : ℕ := (i - j) + (j - i)

/-- Definitional unfolding of `posDist`. -/
theorem posDist_def (i j : ℕ) : posDist i j = (i - j) + (j - i) := rfl

/-- Distance from a position to itself is zero. -/
@[simp, grind =]
theorem posDist_self (i : ℕ) : posDist i i = 0 := by simp [posDist_def]

/-- Symmetry of discrete position distance. -/
theorem posDist_comm (i j : ℕ) : posDist i j = posDist j i := by
  rw [posDist_def, posDist_def, add_comm]

/-- Discrete position distance vanishes if and only if positions coincide. -/
theorem posDist_eq_zero_iff (i j : ℕ) : posDist i j = 0 ↔ i = j := by rw [posDist_def]; omega

/-- Triangle inequality for discrete position distance. -/
theorem posDist_triangle (i j k : ℕ) : posDist i k ≤ posDist i j + posDist j k := by
  simp only [posDist_def]; omega

/-- Self-calibrating domain energy `max_{j ∈ T} exp(-|i - j| / ω)` (`0` when `T = ∅`). -/
noncomputable def domainEnergy {n : ℕ} (taskVerbs : Finset (Fin n)) (ω : ℝ) (i : Fin n) : ℝ :=
  if h : taskVerbs.Nonempty then
    taskVerbs.sup' h fun j ↦ Real.exp (-((posDist i.1 j.1 : ℕ) : ℝ) / ω)
  else 0

/-- Definitional unfolding of `domainEnergy`. -/
theorem domainEnergy_def {n : ℕ} (taskVerbs : Finset (Fin n)) (ω : ℝ) (i : Fin n) :
    domainEnergy taskVerbs ω i =
      if h : taskVerbs.Nonempty then
        taskVerbs.sup' h fun j ↦ Real.exp (-((posDist i.1 j.1 : ℕ) : ℝ) / ω)
      else 0 := rfl

/-- Effective structural energy `max(E^struct(role), E_dom)`. -/
def effectiveStructEnergy (role : SyntacticRole) (domE : ℝ) : ℝ := max (structEnergy role) domE

/-- Definitional unfolding of `effectiveStructEnergy`. -/
theorem effectiveStructEnergy_def (role : SyntacticRole) (domE : ℝ) :
    effectiveStructEnergy role domE = max (structEnergy role) domE := rfl

/-- Domain energy vanishes when the task-verb set is empty. -/
@[simp, grind =]
theorem domainEnergy_empty {n : ℕ} (ω : ℝ) (i : Fin n) :
    domainEnergy (∅ : Finset (Fin n)) ω i = 0 := by rw [domainEnergy_def]; simp

/-- Every task verb `j ∈ taskVerbs` witnesses `exp(-|i - j| / ω) ≤ domainEnergy taskVerbs ω i`. -/
theorem domainEnergy_ge_exp_of_mem {n : ℕ} {taskVerbs : Finset (Fin n)} {ω : ℝ} {i j : Fin n}
    (hj : j ∈ taskVerbs) :
    Real.exp (-((posDist i.1 j.1 : ℕ) : ℝ) / ω) ≤ domainEnergy taskVerbs ω i := by
  rw [domainEnergy_def]
  split_ifs with h
  · exact Finset.le_sup' (fun k ↦ Real.exp (-((posDist i.1 k.1 : ℕ) : ℝ) / ω)) hj
  · exact absurd ⟨j, hj⟩ h

/-- For `0 < ω` and nonempty `taskVerbs`, `domainEnergy` equals
`exp(-min_{j ∈ taskVerbs} |i - j| / ω)`. -/
theorem domainEnergy_eq_exp_neg_inf {n : ℕ} (taskVerbs : Finset (Fin n))
    (h : taskVerbs.Nonempty) {ω : ℝ} (hω : 0 < ω) (i : Fin n) :
    domainEnergy taskVerbs ω i =
      Real.exp (-((taskVerbs.inf' h fun j ↦ posDist i.1 j.1 : ℕ) : ℝ) / ω) := by
  rw [domainEnergy_def]
  split_ifs
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le h _ fun j hj ↦ Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Nat.cast_le.mpr (Finset.inf'_le (fun k ↦ posDist i.1 k.1) hj))) hω.le
  · obtain ⟨j₀, hj₀, hj₀_eq⟩ :=
      Finset.exists_mem_eq_inf' h (fun j : Fin n ↦ posDist i.1 j.1)
    rw [hj₀_eq]
    exact Finset.le_sup' (fun j ↦ Real.exp (-((posDist i.1 j.1 : ℕ) : ℝ) / ω)) hj₀

/-- Domain energy is nonnegative. -/
theorem domainEnergy_nonneg {n : ℕ} (taskVerbs : Finset (Fin n)) (ω : ℝ) (i : Fin n) :
    0 ≤ domainEnergy taskVerbs ω i := by
  by_cases h : taskVerbs.Nonempty
  · obtain ⟨j, hj⟩ := h
    exact (Real.exp_pos (-((posDist i.1 j.1 : ℕ) : ℝ) / ω)).le.trans
      (domainEnergy_ge_exp_of_mem hj)
  · rw [domainEnergy_def, dite_eq_right_iff.mpr fun hne ↦ absurd hne h]

/-- For `ω ≥ 0`, domain energy is bounded above by `1`. -/
theorem domainEnergy_le_one {n : ℕ} (taskVerbs : Finset (Fin n)) {ω : ℝ} (hω : 0 ≤ ω)
    (i : Fin n) : domainEnergy taskVerbs ω i ≤ 1 := by
  rw [domainEnergy_def]
  split_ifs with h
  · refine Finset.sup'_le h _ fun j _ ↦ ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hω
  · norm_num

/-- For `ω ≥ 0`, domain energy lies in `[0, 1]`. -/
theorem domainEnergy_mem_Icc {n : ℕ} (taskVerbs : Finset (Fin n)) {ω : ℝ} (hω : 0 ≤ ω)
    (i : Fin n) : domainEnergy taskVerbs ω i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨domainEnergy_nonneg taskVerbs ω i, domainEnergy_le_one taskVerbs hω i⟩

/-- **Domain Energy Universality**: any token within distance `5` of a task-defining verb receives
domain energy strictly exceeding `0.3` at window width `ω = 5`. -/
theorem domainEnergy_gt_three_tenths {n : ℕ} (taskVerbs : Finset (Fin n)) (i : Fin n)
    (h : ∃ j ∈ taskVerbs, posDist i.1 j.1 ≤ 5) :
    (0.3 : ℝ) < domainEnergy taskVerbs 5 i := by
  obtain ⟨j, hj, hdist⟩ := h
  have hdist_real : ((posDist i.1 j.1 : ℕ) : ℝ) ≤ 5 := Nat.cast_le.mpr hdist
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-((posDist i.1 j.1 : ℕ) : ℝ) / 5) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_bound : (0.3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  exact hexp_bound.trans_le (hexp_ge.trans (domainEnergy_ge_exp_of_mem hj))

/-- Effective structural energy dominates syntactic structural energy. -/
theorem le_effectiveStructEnergy_left (role : SyntacticRole) (domE : ℝ) :
    structEnergy role ≤ effectiveStructEnergy role domE := by
  rw [effectiveStructEnergy_def]; exact le_max_left _ _

/-- Effective structural energy dominates domain energy. -/
theorem le_effectiveStructEnergy_right (role : SyntacticRole) (domE : ℝ) :
    domE ≤ effectiveStructEnergy role domE := by
  rw [effectiveStructEnergy_def]; exact le_max_right _ _

/-- Effective structural energy lies in `[0, 1]` whenever `domE ∈ [0, 1]`. -/
theorem effectiveStructEnergy_mem_Icc (role : SyntacticRole) {domE : ℝ}
    (hdom : domE ∈ Set.Icc (0 : ℝ) 1) :
    effectiveStructEnergy role domE ∈ Set.Icc (0 : ℝ) 1 := by
  rw [effectiveStructEnergy_def]
  exact ⟨le_max_of_le_left (structEnergy_nonneg role), max_le (structEnergy_le_one role) hdom.2⟩

/-- Any token within distance `5` of a task-defining verb has effective structural energy strictly
exceeding `0.3` at window width `ω = 5`. -/
theorem effectiveStructEnergy_gt_three_tenths {n : ℕ} (role : SyntacticRole)
    (taskVerbs : Finset (Fin n)) (i : Fin n)
    (h : ∃ j ∈ taskVerbs, posDist i.1 j.1 ≤ 5) :
    (0.3 : ℝ) < effectiveStructEnergy role (domainEnergy taskVerbs 5 i) :=
  (domainEnergy_gt_three_tenths taskVerbs i h).trans_le (le_effectiveStructEnergy_right _ _)

/-! ### Multi-Factor Information Energy and Frozen Tokens -/

/-- Weighted convex combination `wStat * eStat + wStruct * eStruct + wPos * ePos`. -/
def multiFactorEnergy (w : EnergyWeights) (eStat eStruct ePos : ℝ) : ℝ :=
  w.wStat * eStat + w.wStruct * eStruct + w.wPos * ePos

/-- Definitional unfolding of `multiFactorEnergy`. -/
theorem multiFactorEnergy_def (w : EnergyWeights) (eStat eStruct ePos : ℝ) :
    multiFactorEnergy w eStat eStruct ePos =
      w.wStat * eStat + w.wStruct * eStruct + w.wPos * ePos := rfl

/-- Multi-factor energy is nonnegative when all three components are nonnegative. -/
theorem multiFactorEnergy_nonneg (w : EnergyWeights) {eStat eStruct ePos : ℝ}
    (h₁ : 0 ≤ eStat) (h₂ : 0 ≤ eStruct) (h₃ : 0 ≤ ePos) :
    0 ≤ multiFactorEnergy w eStat eStruct ePos := by
  rw [multiFactorEnergy_def]
  have hp₁ := mul_nonneg w.wStat_nonneg h₁
  have hp₂ := mul_nonneg w.wStruct_nonneg h₂
  have hp₃ := mul_nonneg w.wPos_nonneg h₃
  linarith

/-- Convex combinations preserve arbitrary closed intervals `[a, b]`. -/
theorem multiFactorEnergy_mem_Icc_of_mem_Icc (w : EnergyWeights) {a b eStat eStruct ePos : ℝ}
    (h₁ : eStat ∈ Set.Icc a b) (h₂ : eStruct ∈ Set.Icc a b) (h₃ : ePos ∈ Set.Icc a b) :
    multiFactorEnergy w eStat eStruct ePos ∈ Set.Icc a b := by
  rw [multiFactorEnergy_def]
  refine ⟨?_, ?_⟩
  · have ha : a = w.wStat * a + w.wStruct * a + w.wPos * a := by
      calc a = (w.wStat + w.wStruct + w.wPos) * a := by rw [w.sum_eq_one, one_mul]
        _ = w.wStat * a + w.wStruct * a + w.wPos * a := by ring
    linarith [mul_le_mul_of_nonneg_left h₁.1 w.wStat_nonneg,
      mul_le_mul_of_nonneg_left h₂.1 w.wStruct_nonneg,
      mul_le_mul_of_nonneg_left h₃.1 w.wPos_nonneg]
  · have hb : b = w.wStat * b + w.wStruct * b + w.wPos * b := by
      calc b = (w.wStat + w.wStruct + w.wPos) * b := by rw [w.sum_eq_one, one_mul]
        _ = w.wStat * b + w.wStruct * b + w.wPos * b := by ring
    linarith [mul_le_mul_of_nonneg_left h₁.2 w.wStat_nonneg,
      mul_le_mul_of_nonneg_left h₂.2 w.wStruct_nonneg,
      mul_le_mul_of_nonneg_left h₃.2 w.wPos_nonneg]

/-- When each component lies in `[0, 1]`, the multi-factor energy also lies in `[0, 1]`. -/
theorem multiFactorEnergy_mem_Icc (w : EnergyWeights) {eStat eStruct ePos : ℝ}
    (h₁ : eStat ∈ Set.Icc (0 : ℝ) 1) (h₂ : eStruct ∈ Set.Icc (0 : ℝ) 1)
    (h₃ : ePos ∈ Set.Icc (0 : ℝ) 1) :
    multiFactorEnergy w eStat eStruct ePos ∈ Set.Icc (0 : ℝ) 1 :=
  multiFactorEnergy_mem_Icc_of_mem_Icc w h₁ h₂ h₃

/-- Extended energy assignment in `WithTop ℝ` assigning `⊤` to frozen tokens and `↑(E i)`
otherwise. -/
def extendedEnergy {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n)) (i : Fin n) : WithTop ℝ :=
  if i ∈ frozen then ⊤ else ↑(E i)

/-- Definitional unfolding of `extendedEnergy`. -/
theorem extendedEnergy_def {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n)) (i : Fin n) :
    extendedEnergy E frozen i = if i ∈ frozen then ⊤ else ↑(E i) := rfl

/-- Evaluation of `extendedEnergy` on a protected frozen token. -/
@[simp, grind =]
theorem extendedEnergy_of_mem {n : ℕ} (E : Fin n → ℝ) {frozen : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ frozen) : extendedEnergy E frozen i = ⊤ := by
  rw [extendedEnergy_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Evaluation of `extendedEnergy` on a non-frozen token. -/
@[simp, grind =]
theorem extendedEnergy_of_notMem {n : ℕ} (E : Fin n → ℝ) {frozen : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ frozen) : extendedEnergy E frozen i = ↑(E i) := by
  rw [extendedEnergy_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- Every frozen token strictly dominates every non-frozen token under `extendedEnergy`. -/
theorem extendedEnergy_frozen_gt_nonfrozen {n : ℕ} (E : Fin n → ℝ) {frozen : Finset (Fin n)}
    {i j : Fin n} (hi : i ∈ frozen) (hj : j ∉ frozen) :
    extendedEnergy E frozen j < extendedEnergy E frozen i := by
  rw [extendedEnergy_of_mem E hi, extendedEnergy_of_notMem E hj]
  exact WithTop.coe_lt_top (E j)

/-! ### Canonical Top-B Selection and Energy Optimality -/

/-- Canonical list of token indices `Fin n` sorted in descending order of energy `E`. -/
noncomputable def sortedEnergyList {n : ℕ} (E : Fin n → ℝ) : List (Fin n) :=
  (List.finRange n).mergeSort (fun i j ↦ decide (E j ≤ E i))

/-- Definitional unfolding of `sortedEnergyList`. -/
theorem sortedEnergyList_def {n : ℕ} (E : Fin n → ℝ) :
    sortedEnergyList E = (List.finRange n).mergeSort (fun i j ↦ decide (E j ≤ E i)) := rfl

/-- `sortedEnergyList E` is a permutation of `List.finRange n`. -/
theorem sortedEnergyList_perm {n : ℕ} (E : Fin n → ℝ) :
    (sortedEnergyList E).Perm (List.finRange n) := by
  rw [sortedEnergyList_def]
  exact List.mergeSort_perm (List.finRange n) (fun i j ↦ decide (E j ≤ E i))

/-- Length of `sortedEnergyList E` equals `n`. -/
theorem sortedEnergyList_length {n : ℕ} (E : Fin n → ℝ) : (sortedEnergyList E).length = n :=
  (sortedEnergyList_perm E).length_eq.trans List.length_finRange

/-- `sortedEnergyList E` has no duplicate token indices. -/
theorem sortedEnergyList_nodup {n : ℕ} (E : Fin n → ℝ) : (sortedEnergyList E).Nodup :=
  (sortedEnergyList_perm E).nodup_iff.mpr (List.nodup_finRange n)

/-- Every token index `i : Fin n` belongs to `sortedEnergyList E`. -/
theorem mem_sortedEnergyList {n : ℕ} (E : Fin n → ℝ) (i : Fin n) : i ∈ sortedEnergyList E :=
  (sortedEnergyList_perm E).mem_iff.mpr (List.mem_finRange i)

/-- `sortedEnergyList E` is pairwise sorted in descending order of `E`. -/
theorem sortedEnergyList_pairwise {n : ℕ} (E : Fin n → ℝ) :
    (sortedEnergyList E).Pairwise (fun i j ↦ E j ≤ E i) := by
  rw [sortedEnergyList_def]
  have hpair : ((List.finRange n).mergeSort (fun i j ↦ decide (E j ≤ E i))).Pairwise
      (fun i j ↦ decide (E j ≤ E i) = true) := by
    refine List.pairwise_mergeSort ?_ ?_ (List.finRange n)
    · intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab
    · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (E b) (E a)
  exact hpair.imp fun h ↦ decide_eq_true_eq.mp h

/-- Canonical top-`k` surviving token index set selected by descending energy `E`. -/
noncomputable def topKIndices {n : ℕ} (E : Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  ((sortedEnergyList E).take k).toFinset

/-- Definitional unfolding of `topKIndices`. -/
theorem topKIndices_def {n : ℕ} (E : Fin n → ℝ) (k : ℕ) :
    topKIndices E k = ((sortedEnergyList E).take k).toFinset := rfl

/-- Cardinality of `topKIndices E k` equals `min k n`. -/
theorem topKIndices_card {n : ℕ} (E : Fin n → ℝ) (k : ℕ) :
    (topKIndices E k).card = min k n := by
  rw [topKIndices_def, List.toFinset_card_of_nodup (sortedEnergyList_nodup E).take,
    List.length_take, sortedEnergyList_length]

/-- Selecting `0` tokens yields the empty set. -/
@[simp, grind =]
theorem topKIndices_zero {n : ℕ} (E : Fin n → ℝ) : topKIndices E 0 = ∅ := by
  rw [topKIndices_def]; simp

/-- Selecting at least `n` tokens retains all indices in `Fin n`. -/
theorem topKIndices_univ_of_le {n : ℕ} (E : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    topKIndices E k = Finset.univ := by
  apply Finset.eq_univ_of_card; rw [topKIndices_card, min_eq_right hk, Fintype.card_fin]

/-- Nested monotonicity: larger token budgets produce supersets of surviving indices. -/
theorem topKIndices_mono {n : ℕ} (E : Fin n → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    topKIndices E k₁ ⊆ topKIndices E k₂ := by
  intro i hi
  rw [topKIndices_def, List.mem_toFinset, List.mem_take_iff_getElem] at hi ⊢
  obtain ⟨idx, hidx, rfl⟩ := hi
  exact ⟨idx, lt_of_lt_of_le hidx (le_min (le_trans (min_le_left _ _) hk) (min_le_right _ _)), rfl⟩

/-- Every selected token in `topKIndices E k` has energy at least that of every unselected
token. -/
theorem topKIndices_ge_of_notMem {n : ℕ} (E : Fin n → ℝ) (k : ℕ)
    {i j : Fin n} (hi : i ∈ topKIndices E k) (hj : j ∉ topKIndices E k) : E j ≤ E i := by
  rw [topKIndices_def, List.mem_toFinset, List.mem_take_iff_getElem] at hi
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp (mem_sortedEnergyList E j)
  have hab : a < b := by
    by_contra hle
    have hb_lt : b < min k (sortedEnergyList E).length := lt_of_le_of_lt (Nat.le_of_not_lt hle) ha
    apply hj; rw [topKIndices_def, List.mem_toFinset, List.mem_take_iff_getElem]
    exact ⟨b, hb_lt, rfl⟩
  exact List.pairwise_iff_getElem.mp (sortedEnergyList_pairwise E) a b
    (lt_of_lt_of_le ha (min_le_right _ _)) hb hab

/-- When every frozen token strictly exceeds every non-frozen token and `frozen.card ≤ k`,
`topKIndices E k` preserves all frozen tokens. -/
theorem topKIndices_preserves_frozen {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    {k : ℕ} (hfrozen : ∀ i ∈ frozen, ∀ j ∉ frozen, E j < E i) (hk : frozen.card ≤ k) :
    frozen ⊆ topKIndices E k := by
  intro i hi; by_contra hi_not
  have hcard_le : frozen.card ≤ (topKIndices E k).card := by
    rw [topKIndices_card]; exact le_min hk (frozen.card_le_univ.trans_eq (Fintype.card_fin n))
  have hex_nonfrozen : ∃ j ∈ topKIndices E k, j ∉ frozen := by
    by_contra hsub; push Not at hsub
    exact (Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨i, hi, hi_not⟩)).not_ge hcard_le
  obtain ⟨j, hj_top, hj_non⟩ := hex_nonfrozen
  linarith [topKIndices_ge_of_notMem E k hj_top hi_not, hfrozen i hi j hj_non]

/-- **Sum Optimality (Exact Budget)**: among all index subsets `S` of cardinality `min k n`,
`topKIndices E k` maximizes the total energy `∑ i ∈ S, E i`. -/
theorem topKIndices_maximizes_sum {n : ℕ} (E : Fin n → ℝ) (k : ℕ) (S : Finset (Fin n))
    (hS : S.card = min k n) : ∑ i ∈ S, E i ≤ ∑ i ∈ topKIndices E k, E i := by
  set T := topKIndices E k
  have hcard_eq : (S \ T).card = (T \ S).card := by
    have h₁ : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    have h₂ : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at h₂
    have hST : S.card = T.card := hS.trans (topKIndices_card E k).symm
    omega
  have hsdiff_le : ∑ j ∈ S \ T, E j ≤ ∑ i ∈ T \ S, E i := by
    by_cases hne : (S \ T).Nonempty
    · have hT_ne : (T \ S).Nonempty := by
        rw [← Finset.card_pos, ← hcard_eq, Finset.card_pos]; exact hne
      set c := (T \ S).inf' hT_ne E
      have hlow : ∑ j ∈ S \ T, E j ≤ (S \ T).card • c :=
        Finset.sum_le_card_nsmul (S \ T) E c fun j hj ↦ Finset.le_inf' hT_ne E fun i hi ↦
          topKIndices_ge_of_notMem E k (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).2
      have hhigh : (T \ S).card • c ≤ ∑ i ∈ T \ S, E i :=
        Finset.card_nsmul_le_sum (T \ S) E c fun i hi ↦ Finset.inf'_le E hi
      rw [hcard_eq] at hlow; exact hlow.trans hhigh
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hT_empty : T \ S = ∅ := by
        rw [← Finset.card_eq_zero, ← hcard_eq, hne, Finset.card_empty]
      rw [hne, hT_empty]
  have hsum_S : (∑ j ∈ S \ T, E j) + ∑ x ∈ S ∩ T, E x = ∑ j ∈ S, E j := by
    have h := Finset.sum_sdiff (f := E) (Finset.inter_subset_left : S ∩ T ⊆ S)
    rwa [Finset.sdiff_inter_self_left] at h
  have hsum_T : (∑ i ∈ T \ S, E i) + ∑ x ∈ T ∩ S, E x = ∑ i ∈ T, E i := by
    have h := Finset.sum_sdiff (f := E) (Finset.inter_subset_left : T ∩ S ⊆ T)
    rwa [Finset.sdiff_inter_self_left] at h
  rw [Finset.inter_comm T S] at hsum_T
  linarith

/-- **Sum Optimality (Upper-Bounded Budget)**: when all token energies are nonnegative,
`topKIndices E k` maximizes `∑ i ∈ S, E i` over all subsets `S` of cardinality at most `k`. -/
theorem topKIndices_maximizes_sum_of_nonneg {n : ℕ} (E : Fin n → ℝ)
    (hE : ∀ i, 0 ≤ E i) (k : ℕ) (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∑ i ∈ S, E i ≤ ∑ i ∈ topKIndices E k, E i := by
  have hle_min : S.card ≤ min k n := le_min hS (S.card_le_univ.trans_eq (Fintype.card_fin n))
  have hle_univ : min k n ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact min_le_right k n
  obtain ⟨S', hSS', hS'_card⟩ := Finset.exists_superset_card_eq hle_min hle_univ
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSS' fun i _ _ ↦ hE i).trans
    (topKIndices_maximizes_sum E k S' hS'_card)

/-- **Surprisal Sum Optimality**: when `E(i) = -log P_LLM(t_i | context)` with
`0 < P_LLM(t_i | context) ≤ 1`, `topKIndices` maximizes total surprisal for `S.card ≤ k`. -/
theorem topKIndices_maximizes_surprisal_sum {n : ℕ} (pLLM : Fin n → ℝ)
    (hp_pos : ∀ i, 0 < pLLM i) (hp_le : ∀ i, pLLM i ≤ 1)
    (k : ℕ) (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∑ i ∈ S, -Real.log (pLLM i) ≤
      ∑ i ∈ topKIndices (fun i ↦ -Real.log (pLLM i)) k, -Real.log (pLLM i) :=
  topKIndices_maximizes_sum_of_nonneg (fun i ↦ -Real.log (pLLM i))
    (fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hp_pos i).le (hp_le i))) k S hS

/-- **Data Processing Inequality for Prompt Compression**: any measurable compression function
`compress : α → γ` applied to prompt `X` cannot increase mutual information with `R`. -/
theorem compression_mutualInfoRV_le {α γ Resp Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace Resp] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {R : Ω → Resp} (hX : AEMeasurable X P) (hR : AEMeasurable R P)
    {compress : α → γ} (hcompress : Measurable compress) :
    InformationTheory.mutualInfoRV (compress ∘ X) R P ≤ InformationTheory.mutualInfoRV X R P :=
  InformationTheory.mutualInfoRV_comp_le hX hR hcompress measurable_id

/-- **Energy Optimality**: for log-probability energies `E(i) = -log P_LLM(t_i | context)`
(`0 < P_LLM ≤ 1`) and additive token mutual information with response `R`, keeping the `B` tokens
with highest energy (`topKIndices`) maximizes `I(S; R)` among all `S` with `S.card ≤ B` and
satisfies the data processing inequality `I(S_opt; R) ≤ I(X; R)`. -/
theorem energy_optimality_mutualInfo {n : ℕ} {V Resp Ω : Type*}
    [MeasurableSpace V] [MeasurableSpace Resp] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → (Fin n → V)} {R : Ω → Resp} (hX : AEMeasurable X P) (hR : AEMeasurable R P)
    (pLLM : Fin n → ℝ) (hp_pos : ∀ i, 0 < pLLM i) (hp_le : ∀ i, pLLM i ≤ 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hadd : ∀ S : Finset (Fin n),
      InformationTheory.mutualInfoRV ((fun x (i : S) ↦ x i.1) ∘ X) R P =
        ENNReal.ofReal (c * ∑ i ∈ S, -Real.log (pLLM i)))
    (B : ℕ) :
    (∀ S : Finset (Fin n), S.card ≤ B →
      InformationTheory.mutualInfoRV ((fun x (i : S) ↦ x i.1) ∘ X) R P ≤
        InformationTheory.mutualInfoRV
          ((fun x (i : topKIndices (fun i ↦ -Real.log (pLLM i)) B) ↦ x i.1) ∘ X) R P) ∧
      InformationTheory.mutualInfoRV
        ((fun x (i : topKIndices (fun i ↦ -Real.log (pLLM i)) B) ↦ x i.1) ∘ X) R P ≤
        InformationTheory.mutualInfoRV X R P := by
  set S_opt := topKIndices (fun i ↦ -Real.log (pLLM i)) B
  refine ⟨fun S hS ↦ ?_, ?_⟩
  · rw [hadd S, hadd S_opt]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (topKIndices_maximizes_surprisal_sum pLLM hp_pos hp_le B S hS) hc)
  · exact compression_mutualInfoRV_le hX hR (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)

/-! ### Domain-Authentic Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `EnergyWeights`: default and ablation configurations are distinct. -/
theorem exists_distinct_energyWeights :
    defaultEnergyWeights ≠ ablationNoStatWeights ∧
      defaultEnergyWeights ≠ ablationNoStructWeights ∧
      defaultEnergyWeights ≠ ablationNoPosWeights := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have hw := congrArg EnergyWeights.wStat h; norm_num at hw
  · have hw := congrArg EnergyWeights.wStruct h; norm_num at hw
  · have hw := congrArg EnergyWeights.wPos h; norm_num at hw

/-- Non-vacuity witness for Domain Energy Universality within proximity window `5`. -/
theorem exists_domainEnergy_gt_three_tenths :
    ∃ (taskVerbs : Finset (Fin 8)) (i : Fin 8), (0.3 : ℝ) < domainEnergy taskVerbs 5 i := by
  refine ⟨{⟨1, by omega⟩}, ⟨5, by omega⟩, ?_⟩
  refine domainEnergy_gt_three_tenths _ _ ⟨⟨1, by omega⟩, Finset.mem_singleton_self _, ?_⟩
  rw [posDist_def]; dsimp; omega

/-- Non-vacuity witness for frozen-token preservation and sum optimality on `Fin 4`. -/
theorem exists_topKIndices_preserves_frozen_and_maximizes :
    let E : Fin 4 → ℝ := ![0.95, 0.60, 0.25, 0.10]
    let frozen : Finset (Fin 4) := {0}
    let suboptimal : Finset (Fin 4) := {2, 3}
    frozen ⊆ topKIndices E 2 ∧ (topKIndices E 2).card = 2 ∧
      ∑ i ∈ suboptimal, E i < ∑ i ∈ topKIndices E 2, E i := by
  intro E frozen suboptimal
  have hfrozen : ∀ i ∈ frozen, ∀ j ∉ frozen, E j < E i := by
    intro i hi j hj; rw [Finset.mem_singleton] at hi hj; subst hi
    fin_cases j
    · exact absurd rfl hj
    · norm_num [E]
    · norm_num [E]
    · norm_num [E]
  have hpres : frozen ⊆ topKIndices E 2 :=
    topKIndices_preserves_frozen E frozen hfrozen (by simp [frozen])
  have hcard : (topKIndices E 2).card = 2 := by rw [topKIndices_card]; norm_num
  have h01 : ({0, 1} : Finset (Fin 4)) ⊆ topKIndices E 2 := by
    refine topKIndices_preserves_frozen E {0, 1} (fun i hi j hj ↦ ?_) (by decide)
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> norm_num [E]
  have htop_eq : topKIndices E 2 = {0, 1} :=
    (Finset.eq_of_subset_of_card_le h01 (by rw [hcard]; decide)).symm
  have h01_ne : (0 : Fin 4) ≠ 1 := by decide
  have h23_ne : (2 : Fin 4) ≠ 3 := by decide
  have htop_sum : ∑ i ∈ topKIndices E 2, E i = 1.55 := by
    rw [htop_eq, Finset.sum_insert (Finset.notMem_singleton.mpr h01_ne), Finset.sum_singleton]
    norm_num [E]
  have hsub_sum : ∑ i ∈ suboptimal, E i = 0.35 := by
    simp only [suboptimal, Finset.sum_insert (Finset.notMem_singleton.mpr h23_ne),
      Finset.sum_singleton]
    norm_num [E]
  exact ⟨hpres, hcard, by linarith⟩

private lemma mutualInfoRV_const_bool_proj {S : Finset (Fin 1)} (h0 : (0 : Fin 1) ∈ S) :
    InformationTheory.mutualInfoRV
      ((fun x (i : S) ↦ x i.1) ∘ (fun (b : Bool) (_ : Fin 1) ↦ b))
      (id : Bool → Bool) InformationTheory.uniformBoolMeasure =
      ENNReal.ofReal (Real.log 2) := by
  have hdiag : InformationTheory.mutualInfoRV (id : Bool → Bool) (id : Bool → Bool)
      InformationTheory.uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
    rw [InformationTheory.mutualInfoRV_def]
    change InformationTheory.mutualInfo
      (InformationTheory.uniformBoolMeasure.map fun b : Bool ↦ (b, b)) = _
    rw [← InformationTheory.diagonalBoolMeasure_def,
      InformationTheory.mutualInfo_diagonalBoolMeasure]
  rw [← hdiag]
  refine le_antisymm ?_ ?_
  · have hcomp : ((fun x (i : S) ↦ x i.1) ∘ (fun (b : Bool) (_ : Fin 1) ↦ b)) =
        (fun (b : Bool) (_ : S) ↦ b) ∘ (id : Bool → Bool) := rfl
    rw [hcomp]
    exact compression_mutualInfoRV_le measurable_id.aemeasurable measurable_id.aemeasurable
      (Measurable.of_eval fun _ ↦ measurable_id)
  · have hcomp : (id : Bool → Bool) =
        (fun (u : S → Bool) ↦ u ⟨0, h0⟩) ∘
          ((fun x (i : S) ↦ x i.1) ∘ (fun (b : Bool) (_ : Fin 1) ↦ b)) := rfl
    nth_rw 1 [hcomp]
    exact compression_mutualInfoRV_le (Measurable.of_eval fun _ ↦ measurable_id).aemeasurable
      measurable_id.aemeasurable (measurable_pi_apply (⟨0, h0⟩ : S))

/-- Non-vacuity witness for `energy_optimality_mutualInfo` with positive mutual information. -/
theorem exists_energy_optimality_mutualInfo :
    ∃ (pLLM : Fin 1 → ℝ), (∀ i, 0 < pLLM i) ∧ (∀ i, pLLM i ≤ 1) ∧
      (∀ S : Finset (Fin 1),
        InformationTheory.mutualInfoRV
          ((fun x (i : S) ↦ x i.1) ∘ (fun (b : Bool) (_ : Fin 1) ↦ b))
          (id : Bool → Bool) InformationTheory.uniformBoolMeasure =
          ENNReal.ofReal (1 * ∑ i ∈ S, -Real.log (pLLM i))) ∧
      0 < InformationTheory.mutualInfoRV
        ((fun x (i : topKIndices (fun i ↦ -Real.log (pLLM i)) 1) ↦ x i.1) ∘
          (fun (b : Bool) (_ : Fin 1) ↦ b))
        (id : Bool → Bool) InformationTheory.uniformBoolMeasure := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_⟩
  · intro S
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = Finset.univ := by
        ext i; fin_cases i; exact ⟨fun _ ↦ Finset.mem_univ 0, fun _ ↦ h0⟩
      subst hS
      have hsum : (1 : ℝ) * ∑ _i : Fin 1, -Real.log (1 / 2 : ℝ) = Real.log 2 := by
        simp [Real.log_inv]
      rw [hsum]; exact mutualInfoRV_const_bool_proj (Finset.mem_univ 0)
    · have hS : S = ∅ := by
        ext i; fin_cases i
        exact ⟨fun hi ↦ absurd hi h0, fun hi ↦ absurd hi (Finset.notMem_empty 0)⟩
      subst hS
      simp only [Finset.sum_empty, mul_zero, ENNReal.ofReal_zero]
      have hconst : ((fun x (i : (∅ : Finset (Fin 1))) ↦ x i.1) ∘
          (fun (b : Bool) (_ : Fin 1) ↦ b)) =
          fun _ ↦ (fun _ : (∅ : Finset (Fin 1)) ↦ false) := by
        ext b i; exact absurd i.2 (Finset.notMem_empty i.1)
      rw [hconst]
      let P := InformationTheory.uniformBoolMeasure
      have hiff : InformationTheory.mutualInfoRV
          (fun (_ : Bool) (_ : (∅ : Finset (Fin 1))) ↦ false) (id : Bool → Bool) P = 0 ↔
          (fun (_ : Bool) (_ : (∅ : Finset (Fin 1))) ↦ false) ⟂ᵢ[P] (id : Bool → Bool) :=
        InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
          (Measurable.of_eval fun i ↦ absurd i.2 (Finset.notMem_empty i.1)).aemeasurable
          measurable_id.aemeasurable
      exact hiff.mpr
        (ProbabilityTheory.indepFun_const_left
          (fun _ : ↥(∅ : Finset (Fin 1)) ↦ false) (id : Bool → Bool))
  · have h0 : (0 : Fin 1) ∈ topKIndices (fun _ : Fin 1 ↦ -Real.log (1 / 2 : ℝ)) 1 := by
      rw [topKIndices_univ_of_le _ le_rfl]; exact Finset.mem_univ 0
    rw [mutualInfoRV_const_bool_proj h0, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two

end Papers.arxiv_2606_03739
