module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Fabien Feschet,
   Yan Gerard, "Shadoks Approach to Parallel Reconfiguration of Triangulations",
   arXiv:2603.21293, https://arxiv.org/abs/2603.21293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21293.Flips

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cycle Packing Lower Bound (Theorem 2)

This module formalizes Section 2.3 (`\label{s:lowerbound}`, `main.tex:210-222`) of the paper:
cycle packings in the complete directed distance graph `G(I)` on the input triangulations of a
reconfiguration instance `I`, and **Theorem 2**: the objective value of
any solution to `I` is at least half the length of any cycle packing of `G(I)`.

## Main definitions

* `Papers.arxiv_2603_21293.IsCyclePacking`: directed arc subset `E` of `Fin m × Fin m` with no
  self-loops where each vertex has at most one outgoing and at most one incoming arc
  (`main.tex:212`).
* `Papers.arxiv_2603_21293.IsStrictCyclePacking`: collection of vertex-disjoint directed cycles
  (every vertex has equal in-degree and out-degree in `{0, 1}`).
* `Papers.arxiv_2603_21293.cyclePackingLength`: sum of pairwise parallel flip distances along `E`.

## Main results

* `Papers.arxiv_2603_21293.cyclePackingLength_le_two_mul_objectiveValue`:
  **Theorem 2**: `cyclePackingLength I E ≤ 2 * sol.objectiveValue`.
* `Papers.arxiv_2603_21293.cyclePackingLength_div_two_le_objectiveValue`: real-valued form
  `(cyclePackingLength I E : ℝ) / 2 ≤ (sol.objectiveValue : ℝ)`.
* `Papers.arxiv_2603_21293.objectiveValue_le_of_eq_ceil_half_cyclePacking`: optimality
  certificate used by the exact solver (`main.tex:235`).
-/

public section

namespace Papers.arxiv_2603_21293

/-- A **cycle packing** (`main.tex:212`) on `m` vertices: a set of directed non-loop arcs where each
vertex has at most one outgoing arc and at most one incoming arc. -/
@[expose] def IsCyclePacking (m : ℕ) (E : Finset (Fin m × Fin m)) : Prop :=
  (∀ a ∈ E, a.1 ≠ a.2) ∧
  (∀ i : Fin m, (E.filter (fun a ↦ a.1 = i)).card ≤ 1) ∧
  (∀ j : Fin m, (E.filter (fun a ↦ a.2 = j)).card ≤ 1)

/-- A **strict cycle packing**: a collection of vertex-disjoint directed cycles (no open paths),
i.e., a non-loop arc subset where every vertex has equal in-degree and out-degree at most `1`. -/
@[expose] def IsStrictCyclePacking (m : ℕ) (E : Finset (Fin m × Fin m)) : Prop :=
  IsCyclePacking m E ∧
  ∀ i : Fin m, (E.filter (fun a ↦ a.1 = i)).card = (E.filter (fun a ↦ a.2 = i)).card

/-- Every strict cycle packing is a cycle packing. -/
theorem IsStrictCyclePacking.isCyclePacking {m : ℕ} {E : Finset (Fin m × Fin m)}
    (h : IsStrictCyclePacking m E) : IsCyclePacking m E :=
  h.1

/-- A 2-cycle `{(i, j), (j, i)}` on distinct indices `i ≠ j` is a strict cycle packing
(`main.tex:212`: "The graph is directed to allow for cycles with only `2` edges"). -/
theorem isStrictCyclePacking_twoCycle {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    IsStrictCyclePacking m ({(i, j), (j, i)} : Finset (Fin m × Fin m)) := by
  classical
  have h1 : ∀ a ∈ ({(i, j), (j, i)} : Finset (Fin m × Fin m)), a.1 ≠ a.2 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hij
    · exact hij.symm
  have hout : ∀ v : Fin m,
      (({(i, j), (j, i)} : Finset (Fin m × Fin m)).filter (fun a ↦ a.1 = v)).card ≤ 1 := by
    intro v
    by_cases hvi : i = v
    · subst hvi
      have : (({(i, j), (j, i)} : Finset (Fin m × Fin m)).filter (fun a ↦ a.1 = i)) = {(i, j)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd h hij.symm
        · rintro ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      rw [this]; simp
    · by_cases hvj : j = v
      · subst hvj
        have : (({(i, j), (j, i)} : Finset (Fin m × Fin m)).filter (fun a ↦ a.1 = j)) =
            {(j, i)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
            · exact absurd h hij
            · exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
        rw [this]; simp
      · have : (({(i, j), (j, i)} : Finset (Fin m × Fin m)).filter (fun a ↦ a.1 = v)) = ∅ := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Finset.notMem_empty, iff_false, not_and]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hvi
          · exact hvj
        rw [this]; simp
  have hin_eq : ∀ v : Fin m,
      (({(i, j), (j, i)} : Finset (Fin m × Fin m)).filter (fun a ↦ a.1 = v)).card =
      (({(i, j), (j, i)} : Finset (Fin m × Fin m)).filter (fun a ↦ a.2 = v)).card := by
    intro v
    refine Finset.card_bij (fun a _ ↦ (a.2, a.1)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with ⟨rfl | rfl, hv⟩
      · exact ⟨Or.inr rfl, hv⟩
      · exact ⟨Or.inl rfl, hv⟩
    · intro a₁ _ a₂ _ h
      cases a₁; cases a₂; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with ⟨rfl | rfl, hv⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨by simp, hv⟩, rfl⟩
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨by simp, hv⟩, rfl⟩
  refine ⟨⟨h1, hout, fun v ↦ ?_⟩, hin_eq⟩
  rw [← hin_eq v]; exact hout v

/-- The **length of a cycle packing** `E` in the complete directed distance graph `G(I)`
(`main.tex:212`): the sum of `flipDist (I.inputs a.1) (I.inputs a.2)` over all `a ∈ E`. -/
@[expose] noncomputable def cyclePackingLength (I : ReconfigInstance)
    (E : Finset (Fin I.numInputs × Fin I.numInputs)) : ℕ :=
  ∑ a ∈ E, flipDist (I.inputs a.1) (I.inputs a.2)

/-- Length of a two-arc set `{a, b}` with `a ≠ b`. -/
theorem cyclePackingLength_pair (I : ReconfigInstance)
    {a b : Fin I.numInputs × Fin I.numInputs} (hab : a ≠ b) :
    cyclePackingLength I {a, b} =
      flipDist (I.inputs a.1) (I.inputs a.2) + flipDist (I.inputs b.1) (I.inputs b.2) :=
  Finset.sum_pair hab

/-- **Theorem 2 (`\label{t:cyclepacking}`, `main.tex:215-222`)**: for any reconfiguration instance
`I`, any solution `sol` of `I`, and any cycle packing `E` of `G(I)`, the length of `E` is at most
twice the objective value of `sol`. -/
theorem cyclePackingLength_le_two_mul_objectiveValue {I : ReconfigInstance}
    (sol : ReconfigSolution I) {E : Finset (Fin I.numInputs × Fin I.numInputs)}
    (hE : IsCyclePacking I.numInputs E) :
    cyclePackingLength I E ≤ 2 * sol.objectiveValue := by
  classical
  -- Step 1: by triangle inequality through `sol.center`, `d(T_i, T_j) ≤ ℓ_i + ℓ_j`
  have htri : ∀ a ∈ E, flipDist (I.inputs a.1) (I.inputs a.2) ≤
      sol.lengths a.1 + sol.lengths a.2 := fun a _ ↦
    flipDist_le ((sol.paths a.1).trans ((sol.paths a.2).symm I.generalPosition))
  -- Step 2: sum over `E` and group by first and second coordinates
  have hsum_le : cyclePackingLength I E ≤
      (∑ a ∈ E, sol.lengths a.1) + (∑ a ∈ E, sol.lengths a.2) := by
    rw [cyclePackingLength, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum htri
  have hfst : ∑ a ∈ E, sol.lengths a.1 ≤ sol.objectiveValue :=
    sol.sum_lengths_le_objectiveValue E Prod.fst hE.2.1
  have hsnd : ∑ a ∈ E, sol.lengths a.2 ≤ sol.objectiveValue :=
    sol.sum_lengths_le_objectiveValue E Prod.snd hE.2.2
  omega

/-- Real-valued form of **Theorem 2 (`\label{t:cyclepacking}`, `main.tex:216`)**:
`(cyclePackingLength I E : ℝ) / 2 ≤ (sol.objectiveValue : ℝ)`. -/
theorem cyclePackingLength_div_two_le_objectiveValue {I : ReconfigInstance}
    (sol : ReconfigSolution I) {E : Finset (Fin I.numInputs × Fin I.numInputs)}
    (hE : IsCyclePacking I.numInputs E) :
    (cyclePackingLength I E : ℝ) / 2 ≤ (sol.objectiveValue : ℝ) := by
  have h := cyclePackingLength_le_two_mul_objectiveValue sol hE
  have hR : (cyclePackingLength I E : ℝ) ≤ 2 * (sol.objectiveValue : ℝ) := by exact_mod_cast h
  linarith

/-- Integer ceiling lower bound `(cyclePackingLength I E + 1) / 2 ≤ sol.objectiveValue`. -/
theorem ceil_half_cyclePackingLength_le_objectiveValue {I : ReconfigInstance}
    (sol : ReconfigSolution I) {E : Finset (Fin I.numInputs × Fin I.numInputs)}
    (hE : IsCyclePacking I.numInputs E) :
    (cyclePackingLength I E + 1) / 2 ≤ sol.objectiveValue := by
  have h := cyclePackingLength_le_two_mul_objectiveValue sol hE
  omega

/-- **Exact-solver optimality certificate (`main.tex:235`)**: any solution whose objective value
equals `⌈cyclePackingLength I E / 2⌉` for some cycle packing `E` is globally optimal. -/
theorem objectiveValue_le_of_eq_ceil_half_cyclePacking {I : ReconfigInstance}
    (sol : ReconfigSolution I) {E : Finset (Fin I.numInputs × Fin I.numInputs)}
    (hE : IsCyclePacking I.numInputs E)
    (hatt : sol.objectiveValue = (cyclePackingLength I E + 1) / 2)
    (sol' : ReconfigSolution I) :
    sol.objectiveValue ≤ sol'.objectiveValue := by
  rw [hatt]
  exact ceil_half_cyclePackingLength_le_objectiveValue sol' hE

end Papers.arxiv_2603_21293
