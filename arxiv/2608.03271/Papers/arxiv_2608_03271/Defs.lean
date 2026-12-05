module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LeastEigenvalue
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Definitions for `arXiv:2608.03271`

This module defines the target spectral-chromatic inequality, extremal graph characterization, and
auxiliary algebraic expressions used throughout the proof of Conjecture 1 / Theorem 1 in
`proofte.tex` (`arXiv:2608.03271`).

## Main declarations

- `Papers.arxiv_2608_03271.tangElphickBound`: the spectral-chromatic inequality of Conjecture 1.
- `Papers.arxiv_2608_03271.tangElphickEq`: the equality condition in Conjecture 1.
- `Papers.arxiv_2608_03271.isExtremalGraph`: characterization of the extremal graphs
  `K_χ ∪ (n - χ)K_1` and `K_{a,b} ∪ (n - a - b)K_1` (`χ = 2`, `a, b ≥ 1`) in Theorem 1.
- `Papers.arxiv_2608_03271.upperEigenSqBound`, `cliqueTau`, `cliqueThreshA`,
  `cutDeficiencyB`, `cliqueThreshR`, `nonCliqueGapD`, `nonCliqueThreshL`, `quadraticP`:
  auxiliary algebraic threshold functions from Section 3.

## Source correspondence

Corresponds to `proofte.tex` (`arXiv:2608.03271`):
- `\label{con,eq:main}`: `tangElphickBound`.
- `\label{X}`: `tangElphickBound`, `tangElphickEq`, `isExtremalGraph`.
- `\label{c1}` / Section 3 case thresholds: `upperEigenSqBound`, `cliqueTau`, `cliqueThreshA`,
  `cutDeficiencyB`, `cliqueThreshR`, `nonCliqueGapD`, `nonCliqueThreshL`, `quadraticP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03271

section MainPredicates

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Tang--Elphick spectral-chromatic inequality on a finite simple graph `G`:
`χ(χ - 1) ≤ (m + 1 - λ^2) + √((m + 1 - λ^2)^2 - 4(λ^2 - 1)(λ^2 - m))`,
where `χ` is the chromatic number, `m = |E(G)|`, and `λ` is the least adjacency eigenvalue. -/
noncomputable def tangElphickBound : Prop :=
  ((G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) : ℕ) : ℝ) ≤
    ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) +
      Real.sqrt (((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
        4 * (G.leastAdjEigenvalue ^ 2 - 1) *
          (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)))

/-- Definitional expansion of `tangElphickBound`. -/
lemma tangElphickBound_def :
    tangElphickBound G =
      (((G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) : ℕ) : ℝ) ≤
        ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) +
          Real.sqrt (((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
            4 * (G.leastAdjEigenvalue ^ 2 - 1) *
              (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)))) := by
  rfl

/-- Characterization of `tangElphickBound`. -/
@[simp]
lemma tangElphickBound_iff :
    tangElphickBound G ↔
      ((G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) : ℕ) : ℝ) ≤
        ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) +
          Real.sqrt (((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
            4 * (G.leastAdjEigenvalue ^ 2 - 1) *
              (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ))) := by
  rw [tangElphickBound_def]

/-- Equality in the Tang--Elphick spectral-chromatic inequality on a finite simple graph `G`. -/
noncomputable def tangElphickEq : Prop :=
  ((G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) : ℕ) : ℝ) =
    ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) +
      Real.sqrt (((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
        4 * (G.leastAdjEigenvalue ^ 2 - 1) *
          (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)))

/-- Definitional expansion of `tangElphickEq`. -/
lemma tangElphickEq_def :
    tangElphickEq G =
      (((G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) : ℕ) : ℝ) =
        ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) +
          Real.sqrt (((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
            4 * (G.leastAdjEigenvalue ^ 2 - 1) *
              (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)))) := by
  rfl

/-- Characterization of `tangElphickEq`. -/
@[simp]
lemma tangElphickEq_iff :
    tangElphickEq G ↔
      ((G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) : ℕ) : ℝ) =
        ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) +
          Real.sqrt (((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
            4 * (G.leastAdjEigenvalue ^ 2 - 1) *
              (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ))) := by
  rw [tangElphickEq_def]

end MainPredicates

section ExtremalFamily

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Extremal graph families for equality in Theorem 1: either `K_χ ∪ (n - χ)K_1`, or `χ = 2` and
`K_{a,b} ∪ (n - a - b)K_1` for some `a, b ≥ 1` with `a + b ≤ n`. -/
def isExtremalGraph : Prop :=
  (G.chromaticNumber.toNat ≤ Fintype.card V ∧
    Nonempty (G ≃g SimpleGraph.completeGraph (Fin G.chromaticNumber.toNat) ⊕g
      (⊥ : SimpleGraph (Fin (Fintype.card V - G.chromaticNumber.toNat))))) ∨
  (G.chromaticNumber.toNat = 2 ∧
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ Fintype.card V ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - a - b)))))

/-- Definitional expansion of `isExtremalGraph`. -/
lemma isExtremalGraph_def :
    isExtremalGraph G =
      ((G.chromaticNumber.toNat ≤ Fintype.card V ∧
        Nonempty (G ≃g SimpleGraph.completeGraph (Fin G.chromaticNumber.toNat) ⊕g
          (⊥ : SimpleGraph (Fin (Fintype.card V - G.chromaticNumber.toNat))))) ∨
      (G.chromaticNumber.toNat = 2 ∧
        ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ Fintype.card V ∧
          Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b) ⊕g
            (⊥ : SimpleGraph (Fin (Fintype.card V - a - b)))))) := by
  rfl

/-- Characterization of `isExtremalGraph`. -/
@[simp]
lemma isExtremalGraph_iff :
    isExtremalGraph G ↔
      (G.chromaticNumber.toNat ≤ Fintype.card V ∧
        Nonempty (G ≃g SimpleGraph.completeGraph (Fin G.chromaticNumber.toNat) ⊕g
          (⊥ : SimpleGraph (Fin (Fintype.card V - G.chromaticNumber.toNat))))) ∨
      (G.chromaticNumber.toNat = 2 ∧
        ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ Fintype.card V ∧
          Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b) ⊕g
            (⊥ : SimpleGraph (Fin (Fintype.card V - a - b))))) := by
  rw [isExtremalGraph_def]

end ExtremalFamily

section AuxiliaryThresholds

/-- The quadratic upper bound `U_χ(s) = (s + 1 + √((s - 1)^2 + 2χ(χ - 1)s)) / 2` on `λ^2` for
`χ ≥ 3`, where `s = m - C(χ, 2)`. -/
noncomputable def upperEigenSqBound (χ : ℕ) (s : ℝ) : ℝ :=
  (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s)) / 2

/-- Definitional expansion of `upperEigenSqBound`. -/
lemma upperEigenSqBound_def (χ : ℕ) :
    upperEigenSqBound χ = fun s : ℝ ↦
      (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s)) / 2 := by
  rfl

/-- Evaluation formula for `upperEigenSqBound`. -/
@[simp]
lemma upperEigenSqBound_apply (χ : ℕ) (s : ℝ) :
    upperEigenSqBound χ s =
      (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s)) / 2 := by
  rfl

/-- The positive root `τ = (1 + √(1 + 4s)) / 2` of `τ(τ - 1) = s` used in Claim 1. -/
noncomputable def cliqueTau (s : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * s)) / 2

/-- Definitional expansion of `cliqueTau`. -/
lemma cliqueTau_def :
    cliqueTau = fun s : ℝ ↦ (1 + Real.sqrt (1 + 4 * s)) / 2 := by
  rfl

/-- Evaluation formula for `cliqueTau`. -/
@[simp]
lemma cliqueTau_apply (s : ℝ) :
    cliqueTau s = (1 + Real.sqrt (1 + 4 * s)) / 2 := by
  rfl

/-- The threshold `A_χ = ((χ(χ - 1) - 3)^2 - 1) / 4` splitting Case 1 into small and large `s`. -/
noncomputable def cliqueThreshA (χ : ℕ) : ℝ :=
  (((χ : ℝ) * ((χ : ℝ) - 1) - 3) ^ 2 - 1) / 4

/-- Evaluation formula for `cliqueThreshA`. -/
@[simp]
lemma cliqueThreshA_apply (χ : ℕ) :
    cliqueThreshA χ = (((χ : ℝ) * ((χ : ℝ) - 1) - 3) ^ 2 - 1) / 4 := by
  rfl

/-- The cut-deficiency lower bound `B_χ = ⌊(χ - 1)^2 / 4⌋ + ⌊χ / 2⌋ - 1` from Claim 2. -/
def cutDeficiencyB (χ : ℕ) : ℕ :=
  (χ - 1) ^ 2 / 4 + χ / 2 - 1

/-- Definitional expansion of `cutDeficiencyB`. -/
lemma cutDeficiencyB_def (χ : ℕ) :
    cutDeficiencyB χ = (χ - 1) ^ 2 / 4 + χ / 2 - 1 := by
  rfl

/-- The threshold `R_χ` for the max-cut bound in Case 1 when `s > A_χ`. -/
noncomputable def cliqueThreshR (χ : ℕ) : ℝ :=
  let q : ℝ := (((χ - 1) ^ 2 / 4 : ℕ) : ℝ)
  (((χ : ℝ) * ((χ : ℝ) - 1) - 2 * q) * ((χ : ℝ) * ((χ : ℝ) - 1) - 2 * q - 2)) / (4 * q)

/-- Evaluation formula for `cliqueThreshR`. -/
@[simp]
lemma cliqueThreshR_apply (χ : ℕ) :
    cliqueThreshR χ =
      let q : ℝ := (((χ - 1) ^ 2 / 4 : ℕ) : ℝ)
      (((χ : ℝ) * ((χ : ℝ) - 1) - 2 * q) * ((χ : ℝ) * ((χ : ℝ) - 1) - 2 * q - 2)) /
        (4 * q) := by
  rfl

/-- The gap parameter `d_χ = C(χ, 2) - B_χ` in Case 2.2. -/
def nonCliqueGapD (χ : ℕ) : ℕ :=
  Nat.choose χ 2 - cutDeficiencyB χ

/-- Definitional expansion of `nonCliqueGapD`. -/
lemma nonCliqueGapD_def (χ : ℕ) :
    nonCliqueGapD χ = Nat.choose χ 2 - cutDeficiencyB χ := by
  rfl

/-- The threshold `L_χ = d_χ(d_χ - 1) / B_χ` separating Cases 2.2.1 and 2.2.2. -/
noncomputable def nonCliqueThreshL (χ : ℕ) : ℝ :=
  ((nonCliqueGapD χ : ℝ) * ((nonCliqueGapD χ : ℝ) - 1)) / (cutDeficiencyB χ : ℝ)

/-- Evaluation formula for `nonCliqueThreshL`. -/
@[simp]
lemma nonCliqueThreshL_apply (χ : ℕ) :
    nonCliqueThreshL χ =
      ((nonCliqueGapD χ : ℝ) * ((nonCliqueGapD χ : ℝ) - 1)) / (cutDeficiencyB χ : ℝ) := by
  rfl

/-- The convex quadratic `P_χ(s) = 324 s^2 - (81 χ^2 - 243 χ + 378)s + 18χ^2 - 102χ + 104`
used in Case 2.2.2 for `χ ≥ 8`. -/
noncomputable def quadraticP (χ : ℕ) (s : ℝ) : ℝ :=
  324 * s ^ 2 - (81 * (χ : ℝ) ^ 2 - 243 * (χ : ℝ) + 378) * s +
    (18 * (χ : ℝ) ^ 2 - 102 * (χ : ℝ) + 104)

/-- Definitional expansion of `quadraticP`. -/
lemma quadraticP_def (χ : ℕ) :
    quadraticP χ = fun s : ℝ ↦
      324 * s ^ 2 - (81 * (χ : ℝ) ^ 2 - 243 * (χ : ℝ) + 378) * s +
        (18 * (χ : ℝ) ^ 2 - 102 * (χ : ℝ) + 104) := by
  rfl

/-- Evaluation formula for `quadraticP`. -/
@[simp]
lemma quadraticP_apply (χ : ℕ) (s : ℝ) :
    quadraticP χ s =
      324 * s ^ 2 - (81 * (χ : ℝ) ^ 2 - 243 * (χ : ℝ) + 378) * s +
        (18 * (χ : ℝ) ^ 2 - 102 * (χ : ℝ) + 104) := by
  rfl

end AuxiliaryThresholds

end Papers.arxiv_2608_03271
