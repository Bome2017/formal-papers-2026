module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import PaperLib.Geometry.Metric.TreeMetric.Buneman
public import Papers.arxiv_2602_21023.Defs

/-!
# MILP Formulation and Four-Point Condition for Real-Tree Valid Drawings

This module formalizes the mixed-integer linear programming (`LP1`) characterization of
real-tree valid drawings for finite dissimilarity spaces, alongside the literal source
formulations documenting two statement discrepancies, the inclusion of caterpillar valid
drawings inside real-tree valid drawings, and concrete positive and negative witnesses.

## Main declarations

- **Literal four-point condition**: `RobinsonSpace.LiteralFourPointCondition`,
  `RobinsonSpace.literalFourPointCondition_def`, `RobinsonSpace.literalFourPointCondition_iff`,
  and `RobinsonSpace.not_literalFourPointCondition_real`.
- **Literal `LP1` formulation**: `RobinsonSpace.LiteralLP1Feasible`,
  `RobinsonSpace.literalLP1Feasible_def`, `RobinsonSpace.literalLP1Feasible_iff`,
  `RobinsonSpace.exists_metric_literalLP1_of_pos`, and
  `RobinsonSpace.literalLP1Feasible_of_pos`.
- **Repaired `LP1` formulation and real-tree characterization**: `RobinsonSpace.LP1Feasible`,
  `RobinsonSpace.lp1Feasible_def`, `RobinsonSpace.lp1Feasible_iff`,
  `RobinsonSpace.admitsRealTreeValidDrawing_of_lp1Feasible`,
  `RobinsonSpace.exists_lp1Feasible_of_admitsRealTreeValidDrawing`, and
  `RobinsonSpace.admitsRealTreeValidDrawing_iff_exists_lp1Feasible`.
- **Caterpillar containment**:
  `RobinsonSpace.AdmitsCaterpillarValidDrawing.admitsRealTreeValidDrawing`.
- **Concrete witnesses**: `RobinsonSpace.linearDissimilarity`,
  `RobinsonSpace.isDissimilarity_linearDissimilarity`,
  `RobinsonSpace.isRobinsonWithOrder_linearDissimilarity`,
  `RobinsonSpace.lp1Feasible_linearDissimilarity_four`,
  `RobinsonSpace.admitsRealTreeValidDrawing_linearDissimilarity`,
  `RobinsonSpace.cycleFourDissimilarity`, `RobinsonSpace.isDissimilarity_cycleFourDissimilarity`,
  `RobinsonSpace.not_lp1Feasible_cycleFourDissimilarity`,
  `RobinsonSpace.not_admitsRealTreeValidDrawing_cycleFourDissimilarity`, and
  `RobinsonSpace.literalLP1Feasible_cycleFourDissimilarity`.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 4:
  - `Definition 5`: `Metric.FourPointCondition` (canonical, imported from
    `PaperLib.Geometry.Metric.TreeMetric.Buneman`) and `RobinsonSpace.LiteralFourPointCondition`.
  - `Theorem 6` (Buneman's theorem): `Metric.fourPointCondition_iff_exists_isometry_weightedMetric`
    and `Metric.fourPointCondition_iff_exists_isometry_isRealTree` (imported from
    `PaperLib.Geometry.Metric.TreeMetric.Buneman`).
  - `\label{milp1}` (`LP1`): `RobinsonSpace.LiteralLP1Feasible` (literal) and
    `RobinsonSpace.LP1Feasible` / `RobinsonSpace.admitsRealTreeValidDrawing_iff_exists_lp1Feasible`
    (repaired equivalence).

## Formalization Notes

- In `\eqref{eq:fpc}` (line 437 of `sn-article.tex`), the right-hand side reads
  `\max \{ d(x, u) + d(y, u), d(x, v) + d(y, u) \}` with `d(y, u)` in place of `d(y, v)` in the
  first term. The literal inequality fails even on `ℝ`
  (`RobinsonSpace.not_literalFourPointCondition_real`).
- In `\eqref{milp1}` (`LP1`, lines 472–473 of `sn-article.tex`), the valid-drawing constraints are
  written `d_{ij} ≤ d_{ik} + ε` (when `ρ(i, j) < ρ(i, k)`) and `d_{ik} ≤ d_{ij} + ε` (when
  `ρ(i, j) > ρ(i, k)`) with `+ ε` rather than `- ε` (i.e. `d_{ij} + ε ≤ d_{ik}` and
  `d_{ik} + ε ≤ d_{ij}`). With `+ ε`, every `(S, ρ)` and `ε, M > 0` admits a strict-metric
  solution `d_{ij} = ε / 2` for `i ≠ j` (`RobinsonSpace.exists_metric_literalLP1_of_pos`,
  `RobinsonSpace.literalLP1Feasible_of_pos`), even for spaces admitting no real-tree valid
  drawing (`RobinsonSpace.literalLP1Feasible_cycleFourDissimilarity`).
-/

@[expose] public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

section LiteralFourPoint

/-- Literal transcription of the four-point inequality from the source text, containing `dist y u`
in both branches of `max` instead of `dist y v` in the first branch. -/
def LiteralFourPointCondition (X : Type*) [Dist X] : Prop :=
  ∀ x y u v : X, dist x y + dist u v ≤ max (dist x u + dist y u) (dist x v + dist y u)

/-- Definitional unfolding of `RobinsonSpace.LiteralFourPointCondition`. -/
theorem literalFourPointCondition_def (X : Type*) [Dist X] :
    LiteralFourPointCondition X =
      ∀ x y u v : X, dist x y + dist u v ≤ max (dist x u + dist y u) (dist x v + dist y u) :=
  rfl

@[simp, grind =]
theorem literalFourPointCondition_iff {X : Type*} [Dist X] :
    LiteralFourPointCondition X ↔
      ∀ x y u v : X, dist x y + dist u v ≤ max (dist x u + dist y u) (dist x v + dist y u) :=
  Iff.rfl

/-- The literal four-point inequality fails on `ℝ` (at `(x, y, u, v) = (0, 3, 2, 1)`). -/
theorem not_literalFourPointCondition_real : ¬ LiteralFourPointCondition ℝ := by
  intro h
  have h03 := h 0 3 2 1
  simp only [Real.dist_eq] at h03
  norm_num at h03

end LiteralFourPoint

section LiteralLP1

/-- Literal feasibility predicate for the `LP1` mixed-integer linear program as written in the
source text (with `+ ε` in the valid-drawing inequalities). -/
def LiteralLP1Feasible {S : Type*} (ρ : S → S → ℝ) (ε M : ℝ) : Prop :=
  0 < ε ∧ 0 < M ∧
    ∃ (d : S → S → ℝ) (x₁ x₂ x₃ : S → S → S → S → ℝ),
      (∀ i : S, d i i = 0) ∧
      (∀ i j : S, 0 ≤ d i j) ∧
      (∀ i j : S, d i j = d j i) ∧
      (∀ i j k : S, d i k ≤ d i j + d j k) ∧
      (∀ i j k : S, ρ i j < ρ i k → d i j ≤ d i k + ε) ∧
      (∀ i j k : S, ρ i k < ρ i j → d i k ≤ d i j + ε) ∧
      ∀ i j k l : S, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
        (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
        (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
        x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
        |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
        (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
        (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
        |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
        (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
        (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
        |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
        (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
        (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l)

/-- Definitional unfolding of `RobinsonSpace.LiteralLP1Feasible`. -/
theorem literalLP1Feasible_def {S : Type*} (ρ : S → S → ℝ) (ε M : ℝ) :
    LiteralLP1Feasible ρ ε M =
      (0 < ε ∧ 0 < M ∧
        ∃ (d : S → S → ℝ) (x₁ x₂ x₃ : S → S → S → S → ℝ),
          (∀ i : S, d i i = 0) ∧
          (∀ i j : S, 0 ≤ d i j) ∧
          (∀ i j : S, d i j = d j i) ∧
          (∀ i j k : S, d i k ≤ d i j + d j k) ∧
          (∀ i j k : S, ρ i j < ρ i k → d i j ≤ d i k + ε) ∧
          (∀ i j k : S, ρ i k < ρ i j → d i k ≤ d i j + ε) ∧
          ∀ i j k l : S, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
            (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
            (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
            (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
            x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
            |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
            (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
            (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
            |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
            (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
            (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
            |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
            (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
            (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l)) :=
  rfl

@[simp, grind =]
theorem literalLP1Feasible_iff {S : Type*} (ρ : S → S → ℝ) (ε M : ℝ) :
    LiteralLP1Feasible ρ ε M ↔
      0 < ε ∧ 0 < M ∧
        ∃ (d : S → S → ℝ) (x₁ x₂ x₃ : S → S → S → S → ℝ),
          (∀ i : S, d i i = 0) ∧
          (∀ i j : S, 0 ≤ d i j) ∧
          (∀ i j : S, d i j = d j i) ∧
          (∀ i j k : S, d i k ≤ d i j + d j k) ∧
          (∀ i j k : S, ρ i j < ρ i k → d i j ≤ d i k + ε) ∧
          (∀ i j k : S, ρ i k < ρ i j → d i k ≤ d i j + ε) ∧
          ∀ i j k l : S, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
            (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
            (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
            (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
            x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
            |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
            (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
            (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
            |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
            (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
            (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
            |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
            (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
            (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l) :=
  Iff.rfl

/-- For any `S`, `ρ`, `0 < ε`, and `0 < M`, the constant off-diagonal metric
`d i j = if i = j then 0 else ε / 2` (with `x₁ = 1`, `x₂ = 0`, `x₃ = 0`) satisfies every constraint
of the literal `LP1` formulation, including strict positivity `∀ i ≠ j, 0 < d i j`. -/
theorem exists_metric_literalLP1_of_pos {S : Type*} (ρ : S → S → ℝ) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) :
    ∃ (d : S → S → ℝ) (x₁ x₂ x₃ : S → S → S → S → ℝ),
      (∀ i : S, d i i = 0) ∧
      (∀ i j : S, 0 ≤ d i j) ∧
      (∀ i j : S, i ≠ j → 0 < d i j) ∧
      (∀ i j : S, d i j = d j i) ∧
      (∀ i j k : S, d i k ≤ d i j + d j k) ∧
      (∀ i j k : S, ρ i j < ρ i k → d i j ≤ d i k + ε) ∧
      (∀ i j k : S, ρ i k < ρ i j → d i k ≤ d i j + ε) ∧
      ∀ i j k l : S, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
        (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
        (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
        x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
        |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
        (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
        (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
        |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
        (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
        (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
        |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
        (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
        (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l) := by
  classical
  let d : S → S → ℝ := fun i j ↦ if i = j then 0 else ε / 2
  refine ⟨d, fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i j k l hij hik hil hjk hjl hkl ↦ ?_⟩
  · intro i
    simp [d]
  · intro i j
    dsimp only [d]
    split_ifs <;> linarith
  · intro i j hij
    dsimp only [d]
    simp only [hij, ↓reduceIte]
    linarith
  · intro i j
    dsimp only [d]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro i j k
    dsimp only [d]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases hij : i = j
      · subst hij
        simp only [hik, ↓reduceIte]
        linarith
      · by_cases hjk : j = k
        · subst hjk
          simp only [hik, ↓reduceIte]
          linarith
        · simp only [hik, hij, hjk, ↓reduceIte]
          linarith
  · intro i j k _
    dsimp only [d]
    split_ifs <;> linarith
  · intro i j k _
    dsimp only [d]
    split_ifs <;> linarith
  · refine ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl, by norm_num, ?_⟩
    simp only [d, hij, hik, hil, hjk, hjl, hkl, ↓reduceIte, sub_self, abs_zero, sub_zero,
      mul_zero, mul_one, le_rfl, hM.le, and_self]

/-- Every `(S, ρ)` satisfies `RobinsonSpace.LiteralLP1Feasible` for every `0 < ε` and `0 < M`. -/
theorem literalLP1Feasible_of_pos {S : Type*} (ρ : S → S → ℝ) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) : LiteralLP1Feasible ρ ε M := by
  obtain ⟨d, x₁, x₂, x₃, h1, h2, -, h4, h5, h6, h7, h8⟩ :=
    exists_metric_literalLP1_of_pos ρ hε hM
  exact (literalLP1Feasible_iff ρ ε M).mpr ⟨hε, hM, d, x₁, x₂, x₃, h1, h2, h4, h5, h6, h7, h8⟩

end LiteralLP1

section RepairedLP1

/-- Repaired feasibility predicate for the `LP1` mixed-integer linear program, enforcing
`d i j + ε ≤ d i k` when `ρ i j < ρ i k` (and symmetrically `d i k + ε ≤ d i j` when
`ρ i k < ρ i j`) alongside the metric and big-`M` four-point constraints. -/
def LP1Feasible {S : Type*} (ρ : S → S → ℝ) (ε M : ℝ) : Prop :=
  ∃ (d : S → S → ℝ) (x₁ x₂ x₃ : S → S → S → S → ℝ),
    (∀ i : S, d i i = 0) ∧
    (∀ i j : S, 0 ≤ d i j) ∧
    (∀ i j : S, d i j = d j i) ∧
    (∀ i j k : S, d i k ≤ d i j + d j k) ∧
    (∀ i j k : S, ρ i j < ρ i k → d i j + ε ≤ d i k) ∧
    (∀ i j k : S, ρ i k < ρ i j → d i k + ε ≤ d i j) ∧
    ∀ i j k l : S, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
      (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
      (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
      x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
      |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
      (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
      (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
      |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
      (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
      (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
      |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
      (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
      (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l)

/-- Definitional unfolding of `RobinsonSpace.LP1Feasible`. -/
theorem lp1Feasible_def {S : Type*} (ρ : S → S → ℝ) (ε M : ℝ) :
    LP1Feasible ρ ε M =
      ∃ (d : S → S → ℝ) (x₁ x₂ x₃ : S → S → S → S → ℝ),
        (∀ i : S, d i i = 0) ∧
        (∀ i j : S, 0 ≤ d i j) ∧
        (∀ i j : S, d i j = d j i) ∧
        (∀ i j k : S, d i k ≤ d i j + d j k) ∧
        (∀ i j k : S, ρ i j < ρ i k → d i j + ε ≤ d i k) ∧
        (∀ i j k : S, ρ i k < ρ i j → d i k + ε ≤ d i j) ∧
        ∀ i j k l : S, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
          (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
          (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
          x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
          |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
          (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
          (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
          |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
          (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
          (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
          |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
          (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
          (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l) :=
  rfl

@[simp, grind =]
theorem lp1Feasible_iff {S : Type*} (ρ : S → S → ℝ) (ε M : ℝ) :
    LP1Feasible ρ ε M ↔
      ∃ (d : S → S → ℝ) (x₁ x₂ x₃ : S → S → S → S → ℝ),
        (∀ i : S, d i i = 0) ∧
        (∀ i j : S, 0 ≤ d i j) ∧
        (∀ i j : S, d i j = d j i) ∧
        (∀ i j k : S, d i k ≤ d i j + d j k) ∧
        (∀ i j k : S, ρ i j < ρ i k → d i j + ε ≤ d i k) ∧
        (∀ i j k : S, ρ i k < ρ i j → d i k + ε ≤ d i j) ∧
        ∀ i j k l : S, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
          (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
          (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
          x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
          |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
          (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
          (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
          |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
          (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
          (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
          |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
          (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
          (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l) :=
  Iff.rfl

private lemma bigM_witness_of_fourPoint {S : Type*} (d : S → S → ℝ)
    (hd_nonneg : ∀ i j : S, 0 ≤ d i j) (hd_symm : ∀ i j : S, d i j = d j i)
    (hfp : ∀ i j k l : S, d i j + d k l ≤ max (d i k + d j l) (d i l + d j k))
    {M : ℝ} (hM : ∀ i j k l : S, d i j + d k l ≤ M) :
    ∃ x₁ x₂ x₃ : S → S → S → S → ℝ,
      ∀ i j k l : S,
        (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
        (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
        (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
        x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
        |(d i k + d j l) - (d i l + d j k)| ≤ M * (1 - x₁ i j k l) ∧
        (d i j + d k l) - (d i k + d j l) ≤ M * (1 - x₁ i j k l) ∧
        (d i j + d k l) - (d i l + d j k) ≤ M * (1 - x₁ i j k l) ∧
        |(d i j + d k l) - (d i l + d j k)| ≤ M * (1 - x₂ i j k l) ∧
        (d i k + d j l) - (d i j + d k l) ≤ M * (1 - x₂ i j k l) ∧
        (d i k + d j l) - (d i l + d j k) ≤ M * (1 - x₂ i j k l) ∧
        |(d i j + d k l) - (d i k + d j l)| ≤ M * (1 - x₃ i j k l) ∧
        (d i l + d j k) - (d i j + d k l) ≤ M * (1 - x₃ i j k l) ∧
        (d i l + d j k) - (d i k + d j l) ≤ M * (1 - x₃ i j k l) := by
  classical
  let s₁ : S → S → S → S → ℝ := fun i j k l ↦ d i j + d k l
  let s₂ : S → S → S → S → ℝ := fun i j k l ↦ d i k + d j l
  let s₃ : S → S → S → S → ℝ := fun i j k l ↦ d i l + d j k
  let x₁ : S → S → S → S → ℝ :=
    fun i j k l ↦ if s₁ i j k l ≤ s₂ i j k l ∧ s₁ i j k l ≤ s₃ i j k l then 1 else 0
  let x₂ : S → S → S → S → ℝ :=
    fun i j k l ↦
      if ¬ (s₁ i j k l ≤ s₂ i j k l ∧ s₁ i j k l ≤ s₃ i j k l) ∧ s₂ i j k l ≤ s₃ i j k l
      then 1 else 0
  let x₃ : S → S → S → S → ℝ :=
    fun i j k l ↦
      if ¬ (s₁ i j k l ≤ s₂ i j k l ∧ s₁ i j k l ≤ s₃ i j k l) ∧ ¬ s₂ i j k l ≤ s₃ i j k l
      then 1 else 0
  refine ⟨x₁, x₂, x₃, fun i j k l ↦ ?_⟩
  have h1 : s₁ i j k l ≤ max (s₂ i j k l) (s₃ i j k l) := hfp i j k l
  have h2 : s₂ i j k l ≤ max (s₁ i j k l) (s₃ i j k l) := by
    simpa only [s₁, s₂, s₃, hd_symm k j] using hfp i k j l
  have h3 : s₃ i j k l ≤ max (s₁ i j k l) (s₂ i j k l) := by
    simpa only [s₁, s₂, s₃, hd_symm l k, hd_symm l j] using hfp i l j k
  have hs10 : 0 ≤ s₁ i j k l := add_nonneg (hd_nonneg i j) (hd_nonneg k l)
  have hs20 : 0 ≤ s₂ i j k l := add_nonneg (hd_nonneg i k) (hd_nonneg j l)
  have hs30 : 0 ≤ s₃ i j k l := add_nonneg (hd_nonneg i l) (hd_nonneg j k)
  have hs1M : s₁ i j k l ≤ M := hM i j k l
  have hs2M : s₂ i j k l ≤ M := hM i k j l
  have hs3M : s₃ i j k l ≤ M := hM i l j k
  have hdiff : ∀ a b : ℝ, 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → |a - b| ≤ M ∧ a - b ≤ M :=
    fun a b ha0 haM hb0 hbM ↦ ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  have hM0 : 0 ≤ M := hs10.trans hs1M
  have h12 := hdiff _ _ hs10 hs1M hs20 hs2M
  have h13 := hdiff _ _ hs10 hs1M hs30 hs3M
  have h31 := hdiff _ _ hs30 hs3M hs10 hs1M
  have h23 := hdiff _ _ hs20 hs2M hs30 hs3M
  have h32 := hdiff _ _ hs30 hs3M hs20 hs2M
  change (x₁ i j k l = 0 ∨ x₁ i j k l = 1) ∧
    (x₂ i j k l = 0 ∨ x₂ i j k l = 1) ∧
    (x₃ i j k l = 0 ∨ x₃ i j k l = 1) ∧
    x₁ i j k l + x₂ i j k l + x₃ i j k l = 1 ∧
    |s₂ i j k l - s₃ i j k l| ≤ M * (1 - x₁ i j k l) ∧
    s₁ i j k l - s₂ i j k l ≤ M * (1 - x₁ i j k l) ∧
    s₁ i j k l - s₃ i j k l ≤ M * (1 - x₁ i j k l) ∧
    |s₁ i j k l - s₃ i j k l| ≤ M * (1 - x₂ i j k l) ∧
    s₂ i j k l - s₁ i j k l ≤ M * (1 - x₂ i j k l) ∧
    s₂ i j k l - s₃ i j k l ≤ M * (1 - x₂ i j k l) ∧
    |s₁ i j k l - s₂ i j k l| ≤ M * (1 - x₃ i j k l) ∧
    s₃ i j k l - s₁ i j k l ≤ M * (1 - x₃ i j k l) ∧
    s₃ i j k l - s₂ i j k l ≤ M * (1 - x₃ i j k l)
  by_cases h1min : s₁ i j k l ≤ s₂ i j k l ∧ s₁ i j k l ≤ s₃ i j k l
  · have h23_eq : s₂ i j k l = s₃ i j k l := by
      have h2' : s₂ i j k l ≤ s₃ i j k l := by rwa [max_eq_right h1min.2] at h2
      have h3' : s₃ i j k l ≤ s₂ i j k l := by rwa [max_eq_right h1min.1] at h3
      exact le_antisymm h2' h3'
    have hx1 : x₁ i j k l = 1 := by simp [x₁, h1min]
    have hx2 : x₂ i j k l = 0 := by simp [x₂, h1min]
    have hx3 : x₃ i j k l = 0 := by simp [x₃, h1min]
    rw [hx1, hx2, hx3, h23_eq]
    refine ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl, by norm_num, ?_⟩
    simp only [sub_self, sub_zero, mul_zero, mul_one, abs_zero]
    exact ⟨le_rfl, sub_nonpos.mpr h1min.2, sub_nonpos.mpr h1min.2, h13.1, h31.2, hM0,
      h13.1, h31.2, hM0⟩
  · by_cases h23_le : s₂ i j k l ≤ s₃ i j k l
    · have h21_lt : s₂ i j k l < s₁ i j k l := by
        by_contra h12_le
        exact h1min ⟨not_lt.mp h12_le, (not_lt.mp h12_le).trans h23_le⟩
      have h13_eq : s₁ i j k l = s₃ i j k l := by
        have h1' : s₁ i j k l ≤ s₃ i j k l := by rwa [max_eq_right h23_le] at h1
        have h3' : s₃ i j k l ≤ s₁ i j k l := by rwa [max_eq_left h21_lt.le] at h3
        exact le_antisymm h1' h3'
      have hx1 : x₁ i j k l = 0 := by simp [x₁, h1min]
      have hx2 : x₂ i j k l = 1 := by simp [x₂, h1min, h23_le]
      have hx3 : x₃ i j k l = 0 := by simp [x₃, h23_le]
      rw [hx1, hx2, hx3, h13_eq]
      refine ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, by norm_num, ?_⟩
      simp only [sub_zero, sub_self, mul_one, mul_zero, abs_zero]
      exact ⟨h23.1, h32.2, hM0, le_rfl, sub_nonpos.mpr h23_le, sub_nonpos.mpr h23_le,
        h32.1, hM0, h32.2⟩
    · have h32_lt : s₃ i j k l < s₂ i j k l := lt_of_not_ge h23_le
      have h31_le : s₃ i j k l ≤ s₁ i j k l := by
        by_contra h13_lt
        exact h1min ⟨(lt_of_not_ge h13_lt).le.trans h32_lt.le, (lt_of_not_ge h13_lt).le⟩
      have h12_eq : s₁ i j k l = s₂ i j k l := by
        have h1' : s₁ i j k l ≤ s₂ i j k l := by rwa [max_eq_left h32_lt.le] at h1
        have h2' : s₂ i j k l ≤ s₁ i j k l := by rwa [max_eq_left h31_le] at h2
        exact le_antisymm h1' h2'
      have hx1 : x₁ i j k l = 0 := by simp [x₁, h1min]
      have hx2 : x₂ i j k l = 0 := by simp [x₂, h23_le]
      have hx3 : x₃ i j k l = 1 := by simp [x₃, h1min, h23_le]
      rw [hx1, hx2, hx3, h12_eq]
      refine ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, by norm_num, ?_⟩
      simp only [sub_zero, sub_self, mul_one, mul_zero, abs_zero]
      exact ⟨h23.1, hM0, h23.2, h23.1, hM0, h23.2, le_rfl,
        sub_nonpos.mpr h32_lt.le, sub_nonpos.mpr h32_lt.le⟩

universe u

/-- Any finite dissimilarity space `(S, ρ)` for which the repaired `LP1` formulation is feasible
at some `ε > 0` admits a real-tree valid drawing. -/
theorem admitsRealTreeValidDrawing_of_lp1Feasible {S : Type u} [Finite S] {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) {ε M : ℝ} (hε : 0 < ε) (hLP : LP1Feasible ρ ε M) :
    AdmitsRealTreeValidDrawing ρ := by
  rw [lp1Feasible_iff] at hLP
  rcases hLP with ⟨d, x₁, x₂, x₃, hd_self, _, hd_symm, hd_tri, h_lt, _, h_quad⟩
  let _ : MetricSpace S :=
    { dist := d
      dist_self := hd_self
      dist_comm := hd_symm
      dist_triangle := hd_tri
      eq_of_dist_eq_zero := fun {x y} hxy ↦ by
        by_contra hne
        have hlt : ρ x x < ρ x y := by
          rw [hρ.self x]
          exact hρ.pos_of_ne hne
        have hle : d x x + ε ≤ d x y := h_lt x x y hlt
        change d x y = 0 at hxy
        rw [hd_self x, hxy] at hle
        linarith }
  have hfp : Metric.FourPointCondition S := by
    refine Metric.fourPointCondition_of_pairwise_ne fun i j k l hij hik hil hjk hjl hkl ↦ ?_
    obtain ⟨hx₁, hx₂, hx₃, hsum, hm1, hm2, hm3, hm4, _, _, hm7, _, _⟩ :=
      h_quad i j k l hij hik hil hjk hjl hkl
    change d i j + d k l ≤ max (d i k + d j l) (d i l + d j k)
    rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2 <;> rcases hx₃ with h3 | h3
    · exfalso; linarith
    · rw [h3, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hm7
      exact le_max_of_le_left hm7.le
    · rw [h2, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hm4
      exact le_max_of_le_right hm4.le
    · exfalso; linarith
    · rw [h1, sub_self, mul_zero] at hm2
      exact le_max_of_le_left (sub_nonpos.mp hm2)
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  obtain ⟨T, instT, hT, f, hf⟩ := Metric.exists_isometry_isRealTree_of_fourPointCondition S hfp
  let _ := instT
  let _ := hT
  refine AdmitsRealTreeValidDrawing.of_validDrawing ((validDrawing_iff ρ f).mpr ⟨hf.injective, ?_⟩)
  intro x y z hlt
  rw [hf.dist_eq, hf.dist_eq]
  change d x y < d x z
  linarith [h_lt x y z hlt]

/-- If a finite space `(S, ρ)` admits a real-tree valid drawing, then for every `ε > 0` there
exists `M > 0` such that the repaired `LP1` formulation is feasible. -/
theorem exists_lp1Feasible_of_admitsRealTreeValidDrawing {S : Type u} [Finite S]
    {ρ : S → S → ℝ} {ε : ℝ} (hε : 0 < ε) (hDraw : AdmitsRealTreeValidDrawing ρ) :
    ∃ M : ℝ, 0 < M ∧ LP1Feasible ρ ε M := by
  classical
  let _ := Fintype.ofFinite S
  rw [admitsRealTreeValidDrawing_iff] at hDraw
  rcases hDraw with ⟨T, instT, hT, I, hI⟩
  let _ := instT
  let _ := hT
  let triples : Finset (S × S × S) := Finset.univ.filter fun t ↦ ρ t.1 t.2.1 < ρ t.1 t.2.2
  let gaps : Finset ℝ :=
    triples.image fun t ↦ dist (I t.1) (I t.2.2) - dist (I t.1) (I t.2.1)
  let δ : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · refine (Finset.lt_min'_iff gaps h).mpr fun g hg ↦ ?_
      simp only [gaps, triples, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hg
      rcases hg with ⟨⟨i, j, k⟩, hlt, rfl⟩
      exact sub_pos.mpr (hI.dist_lt hlt)
    · exact one_pos
  have hδ_le : ∀ i j k : S, ρ i j < ρ i k → δ ≤ dist (I i) (I k) - dist (I i) (I j) := by
    intro i j k hlt
    have hmem : dist (I i) (I k) - dist (I i) (I j) ∈ gaps := by
      simp only [gaps, triples, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(i, j, k), hlt, rfl⟩
    have hne : gaps.Nonempty := ⟨_, hmem⟩
    dsimp only [δ]
    simp only [hne, ↓reduceDIte]
    exact Finset.min'_le gaps _ hmem
  let c : ℝ := ε / δ
  have hc_pos : 0 < c := div_pos hε hδ_pos
  let d : S → S → ℝ := fun i j ↦ c * dist (I i) (I j)
  have hd_nonneg : ∀ i j : S, 0 ≤ d i j := fun i j ↦ mul_nonneg hc_pos.le dist_nonneg
  have hd_symm : ∀ i j : S, d i j = d j i := fun i j ↦ by simp [d, dist_comm]
  have hfpT : Metric.FourPointCondition T :=
    (Metric.fourPointCondition_iff_isGromovHyperbolicWith_zero T).mpr
      Metric.IsRealTree.isGromovHyperbolicWith_zero
  have hfp_d : ∀ i j k l : S, d i j + d k l ≤ max (d i k + d j l) (d i l + d j k) := by
    intro i j k l
    have hmul := mul_le_mul_of_nonneg_left (hfpT (I i) (I j) (I k) (I l)) hc_pos.le
    simpa only [d, mul_add, mul_max_of_nonneg _ _ hc_pos.le] using hmul
  let D : ℝ := ∑ p : S × S, d p.1 p.2
  have hD_le : ∀ i j : S, d i j ≤ D := fun i j ↦
    Finset.single_le_sum (fun p _ ↦ hd_nonneg p.1 p.2) (Finset.mem_univ (i, j))
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun p _ ↦ hd_nonneg p.1 p.2
  let M : ℝ := 1 + 4 * D
  have hM_pos : 0 < M := by linarith
  have hM_bound : ∀ i j k l : S, d i j + d k l ≤ M := fun i j k l ↦ by
    linarith [hD_le i j, hD_le k l]
  obtain ⟨x₁, x₂, x₃, hx⟩ := bigM_witness_of_fourPoint d hd_nonneg hd_symm hfp_d hM_bound
  refine ⟨M, hM_pos, (lp1Feasible_iff ρ ε M).mpr ⟨d, x₁, x₂, x₃, fun i ↦ by simp [d], hd_nonneg,
    hd_symm, ?_, ?_, ?_, fun i j k l _ _ _ _ _ _ ↦ hx i j k l⟩⟩
  · intro i j k
    have htri := mul_le_mul_of_nonneg_left (dist_triangle (I i) (I j) (I k)) hc_pos.le
    dsimp only [d]
    linarith
  · intro i j k hlt
    have hmul := mul_le_mul_of_nonneg_left (hδ_le i j k hlt) hc_pos.le
    have hcδ : c * δ = ε := div_mul_cancel₀ ε hδ_pos.ne'
    dsimp only [d] at *
    linarith
  · intro i j k hlt
    have hmul := mul_le_mul_of_nonneg_left (hδ_le i k j hlt) hc_pos.le
    have hcδ : c * δ = ε := div_mul_cancel₀ ε hδ_pos.ne'
    dsimp only [d] at *
    linarith

/-- For any finite dissimilarity space `(S, ρ)` and any `ε > 0`, `(S, ρ)` admits a real-tree
valid drawing if and only if the repaired `LP1` formulation is feasible for some `M > 0`. -/
theorem admitsRealTreeValidDrawing_iff_exists_lp1Feasible {S : Type u} [Finite S]
    {ρ : S → S → ℝ} (hρ : IsDissimilarity ρ) {ε : ℝ} (hε : 0 < ε) :
    AdmitsRealTreeValidDrawing ρ ↔ ∃ M : ℝ, 0 < M ∧ LP1Feasible ρ ε M :=
  ⟨exists_lp1Feasible_of_admitsRealTreeValidDrawing hε,
    fun ⟨_, _, hLP⟩ ↦ admitsRealTreeValidDrawing_of_lp1Feasible hρ hε hLP⟩

end RepairedLP1

section CaterpillarInclusion

universe u

/-- Every dissimilarity space admitting a caterpillar valid drawing admits a real-tree valid
drawing. -/
theorem AdmitsCaterpillarValidDrawing.admitsRealTreeValidDrawing {S : Type u} {ρ : S → S → ℝ}
    (h : AdmitsCaterpillarValidDrawing ρ) : AdmitsRealTreeValidDrawing ρ := by
  obtain ⟨V, instV, G, instLF, hG, w, hw, I, hI⟩ := h.exists_validDrawing
  obtain ⟨R, instR, hR, f, hf⟩ := hG.isTree.exists_isometry_isRealTree_weightedMetric hw
  let _ := instR
  let _ := hR
  have hus : Isometry (ULift.up : R → ULift.{u} R) := Isometry.of_dist_eq fun _ _ ↦ rfl
  exact AdmitsRealTreeValidDrawing.of_validDrawing ((hI.comp_isometry hf).comp_isometry hus)

end CaterpillarInclusion

section Witnesses

/-- Linear Euclidean dissimilarity `|(i.val : ℝ) - (j.val : ℝ)|` on `Fin n`. -/
def linearDissimilarity (n : ℕ) (i j : Fin n) : ℝ :=
  |(i.val : ℝ) - (j.val : ℝ)|

/-- Definitional unfolding of `RobinsonSpace.linearDissimilarity`. -/
theorem linearDissimilarity_def (n : ℕ) (i j : Fin n) :
    linearDissimilarity n i j = |(i.val : ℝ) - (j.val : ℝ)| :=
  rfl

@[simp, grind =]
theorem linearDissimilarity_apply (n : ℕ) (i j : Fin n) :
    linearDissimilarity n i j = |(i.val : ℝ) - (j.val : ℝ)| :=
  rfl

/-- `RobinsonSpace.linearDissimilarity n` is a dissimilarity on `Fin n`. -/
theorem isDissimilarity_linearDissimilarity (n : ℕ) :
    IsDissimilarity (linearDissimilarity n) := by
  refine (isDissimilarity_iff _).mpr ⟨fun i j ↦ abs_nonneg _, fun i j ↦ abs_sub_comm _ _, ?_⟩
  intro i j
  simp only [linearDissimilarity_apply, abs_eq_zero, sub_eq_zero, Nat.cast_inj, Fin.ext_iff]

/-- The standard order `<` on `Fin n` is compatible with `RobinsonSpace.linearDissimilarity n`. -/
theorem isRobinsonWithOrder_linearDissimilarity (n : ℕ) :
    IsRobinsonWithOrder (linearDissimilarity n) (· < ·) := by
  refine (isRobinsonWithOrder_iff _ _).mpr ⟨inferInstance, fun x y z hxy hyz ↦ ?_⟩
  have hx : (x.val : ℝ) < (y.val : ℝ) := Nat.cast_lt.mpr hxy
  have hy : (y.val : ℝ) < (z.val : ℝ) := Nat.cast_lt.mpr hyz
  simp only [linearDissimilarity_apply]
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
  exact max_le (by linarith) (by linarith)

/-- Positive witness on `Fin 4` (with nonempty set of distinct quadruples):
`linearDissimilarity 4` satisfies `LP1Feasible (linearDissimilarity 4) 1 10`. -/
theorem lp1Feasible_linearDissimilarity_four :
    LP1Feasible (linearDissimilarity 4) 1 10 := by
  let d : Fin 4 → Fin 4 → ℝ := linearDissimilarity 4
  have hstep : ∀ i j k : Fin 4, d i j < d i k → d i j + 1 ≤ d i k := by
    intro i j k hlt
    have hcast : ∀ a b : Fin 4, d a b = ((Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) : ℕ) : ℝ) := by
      intro a b
      simp only [d, linearDissimilarity_apply]
      have hab : ((a.val : ℝ) - (b.val : ℝ)) = (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hab, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast i j, hcast i k] at hlt ⊢
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hlt))
  have hfpT : Metric.FourPointCondition ℝ :=
    (Metric.fourPointCondition_iff_isGromovHyperbolicWith_zero ℝ).mpr
      Metric.IsRealTree.isGromovHyperbolicWith_zero
  have hfp_d : ∀ i j k l : Fin 4, d i j + d k l ≤ max (d i k + d j l) (d i l + d j k) := by
    intro i j k l
    simpa only [d, linearDissimilarity_apply, Real.dist_eq] using
      hfpT (i.val : ℝ) (j.val : ℝ) (k.val : ℝ) (l.val : ℝ)
  have hM : ∀ i j k l : Fin 4, d i j + d k l ≤ 10 := by
    intro i j k l
    have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hk : (k.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hl : (l.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
    have h1 : d i j ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : d k l ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨x₁, x₂, x₃, hx⟩ := bigM_witness_of_fourPoint d
    (fun i j ↦ abs_nonneg _) (fun i j ↦ abs_sub_comm _ _) hfp_d hM
  refine (lp1Feasible_iff _ _ _).mpr ⟨d, x₁, x₂, x₃, fun i ↦ by simp [d],
    fun i j ↦ abs_nonneg _, fun i j ↦ abs_sub_comm _ _, ?_, hstep, fun i j k h ↦ hstep i k j h,
    fun i j k l _ _ _ _ _ _ ↦ hx i j k l⟩
  intro i j k
  simpa only [d, linearDissimilarity_apply, Real.dist_eq] using
    dist_triangle (i.val : ℝ) (j.val : ℝ) (k.val : ℝ)

/-- Positive witness: `linearDissimilarity n` admits a real-tree valid drawing for every `n`. -/
theorem admitsRealTreeValidDrawing_linearDissimilarity (n : ℕ) :
    AdmitsRealTreeValidDrawing (linearDissimilarity n) := by
  refine AdmitsRealTreeValidDrawing.of_validDrawing (T := ℝ) (I := fun i : Fin n ↦ (i.val : ℝ)) ?_
  refine (validDrawing_iff _ _).mpr ⟨?_, ?_⟩
  · intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  · intro i j k hlt
    simpa only [linearDissimilarity_apply, Real.dist_eq] using hlt

/-- The unit $4$-cycle graph dissimilarity on `Fin 4`, assigning `0` on the diagonal, `1` on
adjacent cycle pairs, and `2` on opposite cycle pairs. -/
def cycleFourDissimilarity (i j : Fin 4) : ℝ :=
  if i = j then 0 else if (i.val + j.val) % 2 = 0 then 2 else 1

/-- Definitional unfolding of `RobinsonSpace.cycleFourDissimilarity`. -/
theorem cycleFourDissimilarity_def (i j : Fin 4) :
    cycleFourDissimilarity i j =
      if i = j then 0 else if (i.val + j.val) % 2 = 0 then 2 else 1 :=
  rfl

@[simp, grind =]
theorem cycleFourDissimilarity_apply (i j : Fin 4) :
    cycleFourDissimilarity i j =
      if i = j then 0 else if (i.val + j.val) % 2 = 0 then 2 else 1 :=
  rfl

/-- `RobinsonSpace.cycleFourDissimilarity` is a dissimilarity on `Fin 4`. -/
theorem isDissimilarity_cycleFourDissimilarity :
    IsDissimilarity cycleFourDissimilarity := by
  refine (isDissimilarity_iff _).mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [cycleFourDissimilarity_apply]
    split_ifs <;> norm_num
  · dsimp only [cycleFourDissimilarity_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, Ne.symm hij, Nat.add_comm i.val j.val]
  · dsimp only [cycleFourDissimilarity_apply]
    split_ifs with h1 h2 <;> norm_num [h1]

/-- Negative witness: `cycleFourDissimilarity` fails `LP1Feasible` for every `ε > 0` and `M`. -/
theorem not_lp1Feasible_cycleFourDissimilarity {ε M : ℝ} (hε : 0 < ε) :
    ¬ LP1Feasible cycleFourDissimilarity ε M := by
  intro hLP
  rw [lp1Feasible_iff] at hLP
  rcases hLP with ⟨d, x₁, x₂, x₃, _, _, hd_symm, _, h_lt, _, h_quad⟩
  have h01 : d 0 1 + ε ≤ d 0 2 := h_lt 0 1 2 (by simp)
  have h03 : d 0 3 + ε ≤ d 0 2 := h_lt 0 3 2 (by simp)
  have h12 : d 1 2 + ε ≤ d 1 3 := h_lt 1 2 3 (by simp)
  have h32 : d 3 2 + ε ≤ d 3 1 := h_lt 3 2 1 (by simp)
  have h23 : d 2 3 + ε ≤ d 1 3 := by rw [hd_symm 2 3, hd_symm 1 3]; exact h32
  have hlt1 : d 0 1 + d 2 3 < d 0 2 + d 1 3 := by linarith
  have hlt2 : d 0 3 + d 2 1 < d 0 2 + d 1 3 := by rw [hd_symm 2 1]; linarith
  obtain ⟨hx₁, hx₂, hx₃, hsum, _, hm2, _, hm4, _, _, hm7, _, _⟩ :=
    h_quad 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2 <;> rcases hx₃ with h3 | h3
  · linarith
  · rw [h3, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hm7
    linarith
  · rw [h2, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hm4
    linarith
  · linarith
  · rw [h1, sub_self, mul_zero] at hm2
    linarith
  · linarith
  · linarith
  · linarith

/-- Negative witness: `cycleFourDissimilarity` admits no real-tree valid drawing. -/
theorem not_admitsRealTreeValidDrawing_cycleFourDissimilarity :
    ¬ AdmitsRealTreeValidDrawing cycleFourDissimilarity := by
  intro hDraw
  obtain ⟨M, _, hLP⟩ := exists_lp1Feasible_of_admitsRealTreeValidDrawing zero_lt_one hDraw
  exact not_lp1Feasible_cycleFourDissimilarity zero_lt_one hLP

/-- Contrasting erratum witness: despite admitting no real-tree valid drawing,
`cycleFourDissimilarity` satisfies `LiteralLP1Feasible` for all `ε > 0` and `M > 0`. -/
theorem literalLP1Feasible_cycleFourDissimilarity {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    LiteralLP1Feasible cycleFourDissimilarity ε M :=
  literalLP1Feasible_of_pos cycleFourDissimilarity hε hM

end Witnesses

end RobinsonSpace

end Papers.arxiv_2602_21023
