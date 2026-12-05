module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab Akramov, Carsten Trunk, Davron
   Matrasulov, "Discrete Dirac equation on quantum graphs: A model of a Dirac particle in a
   branched lattice", arXiv:2609.07539 (v1), https://arxiv.org/abs/2609.07539v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07539.ContinuousQuantumGraph
public import Papers.arxiv_2609_07539.DiscreteQuantumGraph
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Dirac Equation on a Quantum Star Branched Lattice

Formalization of Section 5.2 ("Star branched lattice", Eqs. (33)-(35)) and the secular-matrix /
star-secular continuum limits of `arXiv:2609.07539v1`.

## Main declarations

- `DiscreteStarGraph4VertexBC`, `discreteStarGraph4VertexBC_iff_continuity_and_currentConservation`
- `DiscreteStarSecularSystem`, `discreteStarSecularSystem_iff_secularEqAt`,
  `discreteStarGraph4VertexBC_discreteGraph_iff`, `discreteStarSecularSystem_iff_mulVec_eq_zero`
- `discreteStarSecularSum`, `discreteSecularMatrix_starGraph4_det_eq`,
  `discreteSecularMatrix_starGraph4_det`, `discreteSecularMatrix_starGraph4_det_eq_zero_iff`,
  `exists_nontrivial_discreteStarGraph4VertexBC_iff`
- `tendsto_discreteSecularMatrix`, `tendsto_discreteSecularMatrix_det`,
  `tendsto_discreteSecularMatrix_div`, `tendsto_discreteSecularMatrix_det_div`
- `tendsto_discreteStarSecularSum`, `tendsto_discreteStarSecularSum_div`
- `discreteStarWitnessN`, `discreteStarWitnessStep`, `discreteStar_witness_joint_satisfiability`,
  `exists_nontrivial_discreteStar_eigenmode`

## Source correspondence

- `main.tex` (`arXiv:2609.07539v1`):
  - Subsection `Star branched lattice` (Eq. (33)): `starGraph4_adjMatrix_eq`.
  - Eq. `\label{bc7}` (34): `DiscreteStarGraph4VertexBC`,
    `discreteStarGraph4VertexBC_iff_continuity_and_currentConservation`.
  - Unnumbered `align*` (`L499-506`): `DiscreteStarSecularSystem`,
    `discreteStarSecularSystem_iff_secularEqAt`, `discreteStarGraph4VertexBC_discreteGraph_iff`,
    `discreteStarSecularSystem_iff_mulVec_eq_zero`.
  - Eq. (35): `discreteStarSecularSum`, `discreteSecularMatrix_starGraph4_det_eq`,
    `discreteSecularMatrix_starGraph4_det`, `discreteSecularMatrix_starGraph4_det_eq_zero_iff`,
    `exists_nontrivial_discreteStarGraph4VertexBC_iff`.
  - Continuum limits `m(k) -> M(k)` and `(35) -> (25)`:
    `tendsto_discreteSecularMatrix`, `tendsto_discreteSecularMatrix_det`,
    `tendsto_discreteStarSecularSum`, `tendsto_discreteStarSecularSum_div`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_07539

open Filter Function Set
open scoped Matrix Topology

public section

/-! ### 1. Discrete Star Graph Vertex Boundary Conditions (Eq. (34)) -/

/-- Discrete star-graph vertex continuity and Kirchhoff current conservation on `starGraph4`
(`λ_i = 0`). -/
def DiscreteStarGraph4VertexBC (N : Fin 4 → Fin 4 → ℕ) (φ : Fin 4 → ℂ)
    (φ_edge χ_edge : Fin 4 → Fin 4 → ℕ → ℂ) : Prop :=
  (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
    φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (N 0 j - 1) = φ j ∧ χ_edge 0 j (N 0 j) = 0) ∧
  ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 1 = 0

/-- Definitional unfolding of `DiscreteStarGraph4VertexBC`. -/
lemma discreteStarGraph4VertexBC_def (N : Fin 4 → Fin 4 → ℕ) (φ : Fin 4 → ℂ)
    (φ_edge χ_edge : Fin 4 → Fin 4 → ℕ → ℂ) :
    DiscreteStarGraph4VertexBC N φ φ_edge χ_edge =
      ((∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (N 0 j - 1) = φ j ∧ χ_edge 0 j (N 0 j) = 0) ∧
      ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 1 = 0) := by
  rw [DiscreteStarGraph4VertexBC]

/-- Characterization of `DiscreteStarGraph4VertexBC`. -/
@[simp, grind =] lemma discreteStarGraph4VertexBC_iff (N : Fin 4 → Fin 4 → ℕ) (φ : Fin 4 → ℂ)
    (φ_edge χ_edge : Fin 4 → Fin 4 → ℕ → ℂ) :
    DiscreteStarGraph4VertexBC N φ φ_edge χ_edge ↔
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (N 0 j - 1) = φ j ∧ χ_edge 0 j (N 0 j) = 0) ∧
      ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 1 = 0 := by
  rw [discreteStarGraph4VertexBC_def]

/-- `DiscreteStarGraph4VertexBC` is the specialization of general discrete vertex continuity and
`DiscreteCurrentConservation` (`λ = 0`) to `starGraph4`. -/
theorem discreteStarGraph4VertexBC_iff_continuity_and_currentConservation
    (N : Fin 4 → Fin 4 → ℕ) (φ : Fin 4 → ℂ) (φ_edge χ_edge : Fin 4 → Fin 4 → ℕ → ℂ) :
    ((∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → i < j →
        φ_edge i j 0 = φ i ∧ φ_edge i j (N i j - 1) = φ j) ∧
      DiscreteCurrentConservation starGraph4 N 0 φ χ_edge) ↔
    DiscreteStarGraph4VertexBC N φ φ_edge χ_edge := by
  rw [discreteCurrentConservation_iff, discreteStarGraph4VertexBC_iff]
  have hcont : (∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → i < j →
        φ_edge i j 0 = φ i ∧ φ_edge i j (N i j - 1) = φ j) ↔
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (N 0 j - 1) = φ j) := by
    refine ⟨fun h j hj ↦ ?_, fun h i j hadj hij ↦ ?_⟩
    · fin_cases hj <;> exact h (by simp) (by decide)
    · rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
      · exact h j (by fin_cases j <;> simp_all)
      · exact absurd hij (Fin.not_lt.mpr (Fin.zero_le i))
  have hcur : (∀ i : Fin 4,
        (∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ i < j),
          starGraph4.adjMatrix ℂ i j * χ_edge i j 1) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j < i),
          starGraph4.adjMatrix ℂ i j * χ_edge j i (N j i)) =
        ((0 : Fin 4 → ℝ) i : ℂ) * φ i) ↔
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 1 = 0) ∧
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j (N 0 j) = 0) := by
    refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨h0, hend⟩ i ↦ ?_⟩
    · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT, add_assoc] using h 0
    · fin_cases hj <;> [have hi := h 1; have hi := h 2; have hi := h 3] <;>
        simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hi
    · fin_cases i
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT, add_assoc] using h0
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hend 1 (by simp)
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hend 2 (by simp)
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hend 3 (by simp)
  rw [hcont, hcur]
  exact ⟨fun ⟨hc, hs, he⟩ ↦ ⟨fun j hj ↦ ⟨(hc j hj).1, (hc j hj).2, he j hj⟩, hs⟩,
    fun ⟨hm, hs⟩ ↦ ⟨fun j hj ↦ ⟨(hm j hj).1, (hm j hj).2.1⟩, hs, fun j hj ↦ (hm j hj).2.2⟩⟩

/-! ### 2. Discrete Star Secular System and Determinant Factorization (Eq. (35)) -/

/-- Explicit star-graph secular linear system obtained by substituting the discrete edge spinor
ansatz into `DiscreteStarGraph4VertexBC`. -/
noncomputable def DiscreteStarSecularSystem (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4 → Fin 4 → ℝ)
    (k : ℝ) (φ : Fin 4 → ℂ) : Prop :=
  (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
    (φ j * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j - discreteShift k (a 0 j)) : ℂ) -
      φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 2) +
        discreteShift k (a 0 j)) : ℂ)) /
    (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) = 0 ∧
  ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
    (φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j - discreteShift k (a 0 j)) : ℂ) -
      φ j * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) : ℂ)) /
    (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ) = 0

/-- Definitional unfolding of `DiscreteStarSecularSystem`. -/
lemma discreteStarSecularSystem_def (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4 → Fin 4 → ℝ)
    (k : ℝ) (φ : Fin 4 → ℂ) :
    DiscreteStarSecularSystem N a k φ =
      ((∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (φ j * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ) -
          φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 2) +
            discreteShift k (a 0 j)) : ℂ)) /
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) = 0 ∧
      ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ) -
          φ j * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
            discreteShift k (a 0 j)) : ℂ)) /
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ) = 0) :=
  by rw [DiscreteStarSecularSystem]

/-- Characterization of `DiscreteStarSecularSystem`. -/
@[simp, grind =] lemma discreteStarSecularSystem_iff (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (k : ℝ) (φ : Fin 4 → ℂ) :
    DiscreteStarSecularSystem N a k φ ↔
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (φ j * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ) -
          φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 2) +
            discreteShift k (a 0 j)) : ℂ)) /
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) = 0 ∧
      ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ) -
          φ j * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
            discreteShift k (a 0 j)) : ℂ)) /
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ) = 0 :=
  by rw [discreteStarSecularSystem_def]

private lemma starGraph4_N_symm_of_leaves {N : Fin 4 → Fin 4 → ℕ}
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0) :
    ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → N i j = N j i := by
  intro i j hadj; rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
  · exact hN j (by fin_cases j <;> simp_all)
  · exact (hN i (by fin_cases i <;> simp_all)).symm

private lemma starGraph4_a_symm_of_leaves {a : Fin 4 → Fin 4 → ℝ}
    (ha : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0) :
    ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → a i j = a j i := by
  intro i j hadj; rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
  · exact ha j (by fin_cases j <;> simp_all)
  · exact (ha i (by fin_cases i <;> simp_all)).symm

private lemma starGraph4_two_le_of_leaves {N : Fin 4 → Fin 4 → ℕ}
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j) :
    ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → 2 ≤ N i j := by
  intro i j hadj; rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
  · exact hN j (by fin_cases j <;> simp_all)
  · have hi : i ∈ ({1, 2, 3} : Finset (Fin 4)) := by fin_cases i <;> simp_all
    rw [← hN_symm i hi]; exact hN i hi

private lemma starGraph4_discreteSecularEqAt_zero (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ) (φ : Fin 4 → ℂ) :
    DiscreteSecularEqAt starGraph4 N a 0 m k ε φ 0 ↔
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (φ j * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ) -
          φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 2) +
            discreteShift k (a 0 j)) : ℂ)) /
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) = 0 := by
  rw [discreteSecularEqAt_iff]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j < 0),
      starGraph4.adjMatrix ℂ 0 j * (φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) *
        latticePoint (a 0 j) (N 0 j) - discreteShift k (a 0 j)) : ℂ) - φ j * (Real.cos
        (discreteWaveNumber k (a 0 j) * a 0 j - discreteShift k (a 0 j)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero _)
  have hfilt : Finset.univ.filter (fun j : Fin 4 ↦ (0 : Fin 4) < j) = {1, 2, 3} := by
    decide
  rw [hzero, sub_zero, hfilt]
  have hsum : (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      starGraph4.adjMatrix ℂ 0 j * (φ j * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
        discreteShift k (a 0 j)) : ℂ) - φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) *
        latticePoint (a 0 j) (N 0 j - 2) + discreteShift k (a 0 j)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) =
      ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (φ j * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ) -
          φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 2) +
            discreteShift k (a 0 j)) : ℂ)) /
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : starGraph4.Adj 0 j := by
      rw [starGraph4_adj_iff]
      refine ⟨?_, Or.inl rfl⟩
      intro h0
      rw [← h0] at hj
      simp at hj
    simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, one_mul]
  rw [hsum]
  simp

private lemma starGraph4_discreteSecularEqAt_leaf (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ) (φ : Fin 4 → ℂ) {j : Fin 4} (hj0 : j ≠ 0)
    (hNj : N 0 j = N j 0) (haj : a 0 j = a j 0) :
    DiscreteSecularEqAt starGraph4 N a 0 m k ε φ j ↔
      (φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
        discreteShift k (a 0 j)) : ℂ) -
        φ j * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
          discreteShift k (a 0 j)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ) = 0 := by
  rw [discreteSecularEqAt_iff]
  have hgt : (∑ l ∈ Finset.univ.filter (fun l : Fin 4 ↦ j < l),
      starGraph4.adjMatrix ℂ j l * (φ l * (Real.cos (discreteWaveNumber k (a j l) * a j l -
        discreteShift k (a j l)) : ℂ) - φ j * (Real.cos (discreteWaveNumber k (a j l) *
        latticePoint (a j l) (N j l - 2) + discreteShift k (a j l)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a j l) * latticePoint (a j l) (N j l - 1)) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl0 : l ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) (Finset.mem_filter.mp hl).2)
    have hnadj : ¬ starGraph4.Adj j l := by
      rw [starGraph4_adj_iff]
      intro ⟨_, h⟩
      exact h.elim hj0 hl0
    simp only [SimpleGraph.adjMatrix_apply, hnadj, ↓reduceIte, zero_mul, zero_div]
  have hlt : (∑ l ∈ Finset.univ.filter (fun l : Fin 4 ↦ l < j),
      starGraph4.adjMatrix ℂ j l * (φ j * (Real.cos (discreteWaveNumber k (a j l) *
        latticePoint (a j l) (N j l) - discreteShift k (a j l)) : ℂ) - φ l * (Real.cos
        (discreteWaveNumber k (a j l) * a j l - discreteShift k (a j l)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a j l) * latticePoint (a j l) (N j l - 1)) : ℂ)) =
      (φ j * (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) : ℂ) -
        φ 0 * (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · have hadj : starGraph4.Adj j 0 := by rw [starGraph4_adj_iff]; exact ⟨hj0, Or.inr rfl⟩
      simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, one_mul, hNj, haj]
    · intro l _ hl0
      have hnadj : ¬ starGraph4.Adj j l := by
        rw [starGraph4_adj_iff]
        intro ⟨_, h⟩
        exact h.elim hj0 hl0
      simp only [SimpleGraph.adjMatrix_apply, hnadj, ↓reduceIte, zero_mul, zero_div]
    · intro h0
      exfalso
      exact h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.pos_of_ne_zero hj0⟩)
  rw [hgt, hlt, zero_sub]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_div, zero_mul, neg_eq_zero]
  constructor <;> intro h <;> linear_combination -h

/-- Equivalence between `DiscreteStarSecularSystem` and the general vertex secular system
`DiscreteSecularEqAt` on `starGraph4` (`λ = 0`). -/
theorem discreteStarSecularSystem_iff_secularEqAt (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ) (φ : Fin 4 → ℂ)
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0) :
    DiscreteStarSecularSystem N a k φ ↔
      ∀ i : Fin 4, DiscreteSecularEqAt starGraph4 N a 0 m k ε φ i := by
  rw [discreteStarSecularSystem_iff]
  refine ⟨fun ⟨hsum, hleaf⟩ i ↦ ?_, fun h ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · exact (starGraph4_discreteSecularEqAt_zero N a m k ε φ).mpr hsum
    · have hi : i ∈ ({1, 2, 3} : Finset (Fin 4)) := by
        fin_cases i <;> simp_all
      exact (starGraph4_discreteSecularEqAt_leaf N a m k ε φ hi0
        (hN_symm i hi) (ha_symm i hi)).mpr (hleaf i hi)
  · exact (starGraph4_discreteSecularEqAt_zero N a m k ε φ).mp (h 0)
  · have hj0 : j ≠ 0 := by intro h0; rw [h0] at hj; simp at hj
    exact (starGraph4_discreteSecularEqAt_leaf N a m k ε φ hj0
      (hN_symm j hj) (ha_symm j hj)).mp (h j)

/-- Matrix-vector characterization of `DiscreteStarSecularSystem`. -/
theorem discreteStarSecularSystem_iff_mulVec_eq_zero (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ) (φ : Fin 4 → ℂ)
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0) :
    DiscreteStarSecularSystem N a k φ ↔
      discreteSecularMatrix starGraph4 N a 0 m k ε *ᵥ φ = 0 :=
  (discreteStarSecularSystem_iff_secularEqAt N a m k ε φ hN_symm ha_symm).trans
    (discreteSecularMatrix_mulVec_eq_zero_iff starGraph4 N a 0 m k ε φ).symm

/-- Equivalence between `DiscreteStarGraph4VertexBC` for `(discreteGraphPhi, discreteGraphChi)`
and `DiscreteStarSecularSystem`. -/
theorem discreteStarGraph4VertexBC_discreteGraph_iff (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ) (φ : Fin 4 → ℂ)
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0)
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0)
    (hγ : diracGamma m k ε ≠ 0) :
    DiscreteStarGraph4VertexBC N φ (discreteGraphPhi starGraph4 N a φ k)
        (discreteGraphChi starGraph4 N a φ m k ε) ↔
      DiscreteStarSecularSystem N a k φ := by
  have hN' := starGraph4_two_le_of_leaves hN_symm hN
  have hNs := starGraph4_N_symm_of_leaves hN_symm
  have has := starGraph4_a_symm_of_leaves ha_symm
  rw [← discreteStarGraph4VertexBC_iff_continuity_and_currentConservation]
  have hcont : ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → i < j →
      discreteGraphPhi starGraph4 N a φ k i j 0 = φ i ∧
        discreteGraphPhi starGraph4 N a φ k i j (N i j - 1) = φ j := by
    intro i j hadj hij
    rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
    · have hj : j ∈ ({1, 2, 3} : Finset (Fin 4)) := by fin_cases j <;> simp_all
      exact ⟨discreteGraphPhi_zero starGraph4 N a φ hadj (hsin j hj),
        discreteGraphPhi_end starGraph4 N a φ hadj (hsin j hj)⟩
    · exact absurd hij (Fin.not_lt.mpr (Fin.zero_le i))
  rw [and_iff_right hcont]
  exact (discreteCurrentConservation_iff_secularEqAt starGraph4 N a 0 m k ε φ
    (fun {i j} hadj ↦ hNs hadj) (fun {i j} hadj ↦ has hadj)
    (fun {i j} hadj ↦ hN' hadj) hγ).trans
    (discreteStarSecularSystem_iff_secularEqAt N a m k ε φ hN_symm ha_symm).symm

/-- Scalar secular sum `∑_{j=1}^3 sin(g x_{N-1}) / cos(g x_N - r)` for the discrete quantum star
graph. -/
noncomputable def discreteStarSecularSum (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4 → Fin 4 → ℝ)
    (k : ℝ) : ℝ :=
  ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
    Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) /
      Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j))

/-- Definitional unfolding of `discreteStarSecularSum`. -/
lemma discreteStarSecularSum_def (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4 → Fin 4 → ℝ) (k : ℝ) :
    discreteStarSecularSum N a k = ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) /
        Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
          discreteShift k (a 0 j)) := by
  rw [discreteStarSecularSum]

/-- Evaluation of `discreteStarSecularSum`. -/
@[simp, grind =] lemma discreteStarSecularSum_apply (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (k : ℝ) :
    discreteStarSecularSum N a k = ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) /
        Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
          discreteShift k (a 0 j)) := by
  rw [discreteStarSecularSum_def]

private def discreteStarArrowhead (c₀ : ℂ) (d s : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then c₀
    else if i = 0 then -s j
    else if j = 0 then -s i
    else if i = j then d i
    else 0

private lemma det_discreteStarArrowhead (c₀ : ℂ) (d s : Fin 4 → ℂ) :
    (discreteStarArrowhead c₀ d s).det =
      c₀ * d 1 * d 2 * d 3 - s 1 ^ 2 * d 2 * d 3 - s 2 ^ 2 * d 1 * d 3 -
        s 3 ^ 2 * d 1 * d 2 := by
  simp [discreteStarArrowhead, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.succAbove]
  ring

/-- Pairwise product expansion of `(discreteSecularMatrix starGraph4 N a 0 m k ε).det`. -/
theorem discreteSecularMatrix_starGraph4_det_eq (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4 → Fin 4 → ℝ)
    (m k ε : ℝ)
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0)
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j)
    (ha : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j ≠ 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0) :
    let d₂ : Fin 4 → ℂ := fun j ↦
      (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) : ℂ) /
      (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)
    (discreteSecularMatrix starGraph4 N a 0 m k ε).det =
      -(d₂ 2 * d₂ 3 + d₂ 1 * d₂ 3 + d₂ 1 * d₂ 2) := by
  intro d₂
  let d₁ : Fin 4 → ℂ := fun j ↦
    (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 2) +
      discreteShift k (a 0 j)) : ℂ) /
    (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)
  let s : Fin 4 → ℂ := fun j ↦
    (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j - discreteShift k (a 0 j)) : ℂ) /
    (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)
  have h1 := hN_symm 1 (by simp); have h2 := hN_symm 2 (by simp); have h3 := hN_symm 3 (by simp)
  have a1 := ha_symm 1 (by simp); have a2 := ha_symm 2 (by simp); have a3 := ha_symm 3 (by simp)
  have hmat : discreteSecularMatrix starGraph4 N a 0 m k ε =
      discreteStarArrowhead (d₁ 1 + d₁ 2 + d₁ 3) d₂ s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [discreteStarArrowhead, discreteSecularMatrix_apply, Finset.sum_filter,
        Fin.sum_univ_four, Fin.reduceLT, SimpleGraph.adjMatrix_apply, starGraph4_adj_iff,
        d₁, d₂, s, ← h1, ← h2, ← h3, ← a1, ← a2, ← a3]
  have hpair (j : Fin 4) (hj : j ∈ ({1, 2, 3} : Finset (Fin 4))) :
      d₁ j * d₂ j - s j ^ 2 = -1 := by
    have hs : (Real.sin (discreteWaveNumber k (a 0 j) *
        latticePoint (a 0 j) (N 0 j - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsin j hj)
    have hid : (Real.cos (discreteWaveNumber k (a 0 j) * a 0 j -
          discreteShift k (a 0 j)) : ℂ) ^ 2 -
        (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 2) +
          discreteShift k (a 0 j)) : ℂ) *
        (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
          discreteShift k (a 0 j)) : ℂ) =
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ) ^ 2 := by
      exact_mod_cast cos_discreteWaveNumber_sub_mul_cos_add (k := k) (hN j hj) (ha j hj)
    dsimp only [d₁, d₂, s]
    field_simp
    linear_combination -hid
  rw [hmat, det_discreteStarArrowhead]
  have hp1 := hpair 1 (by simp); have hp2 := hpair 2 (by simp); have hp3 := hpair 3 (by simp)
  linear_combination d₂ 2 * d₂ 3 * hp1 + d₂ 1 * d₂ 3 * hp2 + d₂ 1 * d₂ 2 * hp3

/-- Exact determinant factorization of `(discreteSecularMatrix starGraph4 N a 0 m k ε).det` in
terms of `discreteStarSecularSum N a k`. -/
theorem discreteSecularMatrix_starGraph4_det (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4 → Fin 4 → ℝ)
    (m k ε : ℝ)
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0)
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j)
    (ha : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j ≠ 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) ≠ 0) :
    (discreteSecularMatrix starGraph4 N a 0 m k ε).det =
      -(∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
          discreteShift k (a 0 j)) : ℂ) /
        (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) *
      (discreteStarSecularSum N a k : ℂ) := by
  rw [discreteSecularMatrix_starGraph4_det_eq N a m k ε hN_symm ha_symm hN ha hsin,
    discreteStarSecularSum_apply]
  have hs1 := Complex.ofReal_ne_zero.mpr (hsin 1 (by simp))
  have hs2 := Complex.ofReal_ne_zero.mpr (hsin 2 (by simp))
  have hs3 := Complex.ofReal_ne_zero.mpr (hsin 3 (by simp))
  have hc1 := Complex.ofReal_ne_zero.mpr (hcos 1 (by simp))
  have hc2 := Complex.ofReal_ne_zero.mpr (hcos 2 (by simp))
  have hc3 := Complex.ofReal_ne_zero.mpr (hcos 3 (by simp))
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.prod_singleton, Finset.sum_insert, Finset.sum_singleton,
    Complex.ofReal_add, Complex.ofReal_div]
  field_simp
  ring

/-- Equivalence between vanishing of `(discreteSecularMatrix starGraph4 N a 0 m k ε).det` and
`discreteStarSecularSum N a k = 0`. -/
theorem discreteSecularMatrix_starGraph4_det_eq_zero_iff (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ)
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0)
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j)
    (ha : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j ≠ 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) ≠ 0) :
    (discreteSecularMatrix starGraph4 N a 0 m k ε).det = 0 ↔
      discreteStarSecularSum N a k = 0 := by
  rw [discreteSecularMatrix_starGraph4_det N a m k ε hN_symm ha_symm hN ha hsin hcos,
    neg_mul, neg_eq_zero, mul_eq_zero]
  have hprod : (∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      (Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) : ℂ) /
      (Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      div_ne_zero (Complex.ofReal_ne_zero.mpr (hcos j hj))
        (Complex.ofReal_ne_zero.mpr (hsin j hj))
  rw [or_iff_right hprod, Complex.ofReal_eq_zero]

/-- Existence of a nontrivial discrete star-graph spinor satisfying `DiscreteStarGraph4VertexBC`
iff `discreteStarSecularSum N a k = 0`. -/
theorem exists_nontrivial_discreteStarGraph4VertexBC_iff (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) {m k ε : ℝ}
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0)
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j)
    (ha : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j ≠ 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) ≠ 0)
    (hγ : diracGamma m k ε ≠ 0) :
    (∃ φ : Fin 4 → ℂ, φ ≠ 0 ∧ DiscreteStarGraph4VertexBC N φ
        (discreteGraphPhi starGraph4 N a φ k) (discreteGraphChi starGraph4 N a φ m k ε)) ↔
      discreteStarSecularSum N a k = 0 := by
  refine (exists_congr fun φ ↦ and_congr_right fun _ ↦
    (discreteStarGraph4VertexBC_discreteGraph_iff N a m k ε φ hN_symm ha_symm hN hsin hγ).trans
      (discreteStarSecularSystem_iff_mulVec_eq_zero N a m k ε φ hN_symm ha_symm)).trans ?_
  exact Matrix.exists_mulVec_eq_zero_iff.trans
    (discreteSecularMatrix_starGraph4_det_eq_zero_iff N a m k ε hN_symm ha_symm hN ha hsin hcos)

/-- Specialization of `exists_nontrivial_discreteStarGraph4VertexBC_iff` for `k ≠ 0` and
`ε ^ 2 = k ^ 2 + m ^ 2`. -/
theorem exists_nontrivial_discreteStarGraph4VertexBC_iff_of_sq (N : Fin 4 → Fin 4 → ℕ)
    (a : Fin 4 → Fin 4 → ℝ) {m k ε : ℝ}
    (hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0)
    (ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0)
    (hN : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j)
    (ha : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j ≠ 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift k (a 0 j)) ≠ 0)
    (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    (∃ φ : Fin 4 → ℂ, φ ≠ 0 ∧ DiscreteStarGraph4VertexBC N φ
        (discreteGraphPhi starGraph4 N a φ k) (discreteGraphChi starGraph4 N a φ m k ε)) ↔
      discreteStarSecularSum N a k = 0 :=
  exists_nontrivial_discreteStarGraph4VertexBC_iff N a hN_symm ha_symm hN ha hsin hcos
    (diracGamma_ne_zero_of_sq m hk hε)

/-! ### 3. Continuum Limits of Secular Matrix and Star Secular Equation -/

private lemma tendsto_finset_sum' {ι κ M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] {l : Filter ι} (s : Finset κ) (f : κ → ι → M) (g : κ → M)
    (hf : ∀ x ∈ s, Tendsto (f x) l (𝓝 (g x))) :
    Tendsto (fun t ↦ ∑ x ∈ s, f x t) l (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma tendsto_latticePoint_sub_const {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {a : ι → ℝ} {L : ℝ} (c : ℕ) (hL : 0 < L)
    (ha : Tendsto a l (𝓝[≠] 0)) (hNa : Tendsto (fun t ↦ (N t : ℝ) * a t) l (𝓝 L)) :
    Tendsto (fun t ↦ latticePoint (a t) (N t - c)) l (𝓝 L) := by
  have ha0 : Tendsto a l (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have hsub : Tendsto (fun t ↦ (N t : ℝ) * a t - (c : ℝ) * a t) l (𝓝 L) := by
    simpa using hNa.sub (tendsto_const_nhds.mul ha0)
  have hev_Na : ∀ᶠ t in l, L / 2 < (N t : ℝ) * a t := hNa.eventually (Ioi_mem_nhds (by linarith))
  have hev_a : ∀ᶠ t in l, a t ∈ Metric.ball (0 : ℝ) (L / (2 * (c + 1))) :=
    ha0.eventually (Metric.ball_mem_nhds 0 (by positivity))
  refine hsub.congr' ?_
  filter_upwards [hev_Na, hev_a] with t htNa hta
  have hta_abs : |a t| < L / (2 * (c + 1)) := by simpa [Real.dist_eq] using hta
  have hcN : c ≤ N t := by
    by_contra hlt
    push Not at hlt
    have hNle : (N t : ℝ) ≤ (c : ℝ) + 1 := by exact_mod_cast (by omega : N t ≤ c + 1)
    have ha_abs : (N t : ℝ) * a t ≤ (N t : ℝ) * |a t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    have hmul : (N t : ℝ) * |a t| ≤ ((c : ℝ) + 1) * (L / (2 * ((c : ℝ) + 1))) :=
      mul_le_mul hNle hta_abs.le (abs_nonneg _) (by positivity)
    have hbound : ((c : ℝ) + 1) * (L / (2 * ((c : ℝ) + 1))) = L / 2 := by field_simp
    linarith
  rw [latticePoint_def, Nat.cast_sub hcN]
  ring

private lemma tendsto_latticePoint_nat {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {a : ι → ℝ} {L : ℝ} (hNa : Tendsto (fun t ↦ (N t : ℝ) * a t) l (𝓝 L)) :
    Tendsto (fun t ↦ latticePoint (a t) (N t)) l (𝓝 L) := by
  simpa [latticePoint_def] using hNa

private lemma tendsto_edge_cos_div_sin {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {a : ι → ℝ} {k L : ℝ} (c : ℕ) (s : ℝ) (hL : 0 < L)
    (hsin : Real.sin (k * L) ≠ 0) (ha : Tendsto a l (𝓝[≠] 0))
    (hNa : Tendsto (fun t ↦ (N t : ℝ) * a t) l (𝓝 L)) :
    Tendsto (fun t ↦ (Real.cos (discreteWaveNumber k (a t) * latticePoint (a t) (N t - c) +
        s * discreteShift k (a t)) /
      Real.sin (discreteWaveNumber k (a t) * latticePoint (a t) (N t - 1)) : ℂ)) l
      (𝓝 (Complex.cos (k * L) / Complex.sin (k * L))) := by
  have hg := (tendsto_discreteWaveNumber k).comp ha
  have hr := (tendsto_discreteShift k).comp (ha.mono_right nhdsWithin_le_nhds)
  have hx1 := tendsto_latticePoint_sub_const c hL ha hNa
  have hx2 := tendsto_latticePoint_sub_const 1 hL ha hNa
  have hnum : Tendsto (fun t ↦ Real.cos (discreteWaveNumber k (a t) * latticePoint (a t) (N t - c) +
      s * discreteShift k (a t))) l (𝓝 (Real.cos (k * L))) := by
    refine Real.continuous_cos.continuousAt.tendsto.comp ?_
    simpa using (hg.mul hx1).add (tendsto_const_nhds.mul hr)
  have hden : Tendsto (fun t ↦ Real.sin (discreteWaveNumber k (a t) *
      latticePoint (a t) (N t - 1))) l (𝓝 (Real.sin (k * L))) :=
    Real.continuous_sin.continuousAt.tendsto.comp (hg.mul hx2)
  have hq : Tendsto (fun t ↦ Real.cos (discreteWaveNumber k (a t) *
        latticePoint (a t) (N t - c) + s * discreteShift k (a t)) /
      Real.sin (discreteWaveNumber k (a t) * latticePoint (a t) (N t - 1))) l
      (𝓝 (Real.cos (k * L) / Real.sin (k * L))) :=
    hnum.div hden hsin
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_mul] using Complex.continuous_ofReal.continuousAt.tendsto.comp hq

private lemma tendsto_edge_step_cos_div_sin {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {a : ι → ℝ} {k L : ℝ} (hL : 0 < L) (hsin : Real.sin (k * L) ≠ 0)
    (ha : Tendsto a l (𝓝[≠] 0)) (hNa : Tendsto (fun t ↦ (N t : ℝ) * a t) l (𝓝 L)) :
    Tendsto (fun t ↦ (Real.cos (discreteWaveNumber k (a t) * a t - discreteShift k (a t)) /
      Real.sin (discreteWaveNumber k (a t) * latticePoint (a t) (N t - 1)) : ℂ)) l
      (𝓝 (1 / Complex.sin (k * L))) := by
  have hg := (tendsto_discreteWaveNumber k).comp ha
  have ha0 := ha.mono_right nhdsWithin_le_nhds
  have hr := (tendsto_discreteShift k).comp ha0
  have hx := tendsto_latticePoint_sub_const 1 hL ha hNa
  have harg : Tendsto (fun t ↦ discreteWaveNumber k (a t) * a t - discreteShift k (a t)) l
      (𝓝 0) := by
    simpa using (hg.mul ha0).sub hr
  have hnum : Tendsto (fun t ↦ Real.cos (discreteWaveNumber k (a t) * a t -
      discreteShift k (a t))) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using
      Real.continuous_cos.continuousAt.tendsto.comp harg
  have hden : Tendsto (fun t ↦ Real.sin (discreteWaveNumber k (a t) *
      latticePoint (a t) (N t - 1))) l (𝓝 (Real.sin (k * L))) :=
    Real.continuous_sin.continuousAt.tendsto.comp (hg.mul hx)
  have hq : Tendsto (fun t ↦ Real.cos (discreteWaveNumber k (a t) * a t -
        discreteShift k (a t)) /
      Real.sin (discreteWaveNumber k (a t) * latticePoint (a t) (N t - 1))) l
      (𝓝 (1 / Real.sin (k * L))) :=
    hnum.div hden hsin
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sin,
    Complex.ofReal_mul] using Complex.continuous_ofReal.continuousAt.tendsto.comp hq

/-- Entrywise continuum limit of the discrete secular matrix `m(k)` to the continuous secular
matrix `M(k)`. -/
theorem tendsto_discreteSecularMatrix {V ι : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : Filter ι}
    (N : ι → V → V → ℕ) (a : ι → V → V → ℝ) (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ)
    (hL : ∀ ⦃i j : V⦄, G.Adj i j → 0 < L i j)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0)
    (ha : ∀ ⦃i j : V⦄, G.Adj i j → Tendsto (fun t ↦ a t i j) l (𝓝[≠] 0))
    (hNa : ∀ ⦃i j : V⦄, G.Adj i j → Tendsto (fun t ↦ (N t i j : ℝ) * a t i j) l (𝓝 (L i j))) :
    Tendsto (fun t ↦ discreteSecularMatrix G (N t) (a t) lam m k ε) l
      (𝓝 (contSecularMatrix G L lam m k ε)) := by
  have hof : Continuous (Matrix.of : (V → V → ℂ) → Matrix V V ℂ) :=
    continuous_matrixOf.mpr continuous_id
  have hfun : Tendsto (fun t (i j : V) ↦ discreteSecularMatrix G (N t) (a t) lam m k ε i j) l
      (𝓝 fun i j ↦ contSecularMatrix G L lam m k ε i j) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro j
    by_cases hij : i = j
    · subst hij
      simp_rw [discreteSecularMatrix_apply, contSecularMatrix_apply]
      simp only [↓reduceIte]
      have hsplit : ∑ x : V, G.adjMatrix ℂ i x *
          (Complex.cos (k * L i x) / Complex.sin (k * L i x)) =
        (∑ x ∈ Finset.univ.filter (fun x : V ↦ i < x), G.adjMatrix ℂ i x *
          (Complex.cos (k * L i x) / Complex.sin (k * L i x))) +
        (∑ x ∈ Finset.univ.filter (fun x : V ↦ x < i), G.adjMatrix ℂ i x *
          (Complex.cos (k * L i x) / Complex.sin (k * L i x))) := by
        have huniv : Finset.univ.erase i =
            (Finset.univ.filter fun x : V ↦ i < x) ∪ (Finset.univ.filter fun x : V ↦ x < i) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]; exact (@ne_iff_lt_or_gt V _ x i).trans or_comm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          show G.adjMatrix ℂ i i * (Complex.cos (k * L i i) / Complex.sin (k * L i i)) = 0 by
            simp [SimpleGraph.adjMatrix_apply], zero_add, huniv,
          Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
      rw [hsplit, ← add_assoc]
      refine ((tendsto_const_nhds (x := (lam i / diracGamma m k ε : ℂ))).add
        (tendsto_finset_sum' _ _ _ fun x _ ↦ ?_)).add
        (tendsto_finset_sum' _ _ _ fun x _ ↦ ?_)
      · by_cases hadj : G.Adj i x
        · simpa only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, one_mul,
            Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin] using
            tendsto_edge_cos_div_sin 2 1 (hL hadj) (hsin hadj) (ha hadj) (hNa hadj)
        · simpa [SimpleGraph.adjMatrix_apply, hadj] using tendsto_const_nhds
      · by_cases hadj : G.Adj i x
        · simpa only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, one_mul, neg_one_mul,
            sub_eq_add_neg, Nat.sub_zero, Complex.ofReal_div, Complex.ofReal_cos,
            Complex.ofReal_sin] using
            tendsto_edge_cos_div_sin 0 (-1) (hL hadj) (hsin hadj) (ha hadj) (hNa hadj)
        · simpa [SimpleGraph.adjMatrix_apply, hadj] using tendsto_const_nhds
    · simp_rw [discreteSecularMatrix_apply, contSecularMatrix_apply]
      simp only [hij, ↓reduceIte]
      by_cases hadj : G.Adj i j
      · simpa only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, neg_mul, one_mul, neg_div] using
          (tendsto_edge_step_cos_div_sin (hL hadj) (hsin hadj) (ha hadj) (hNa hadj)).neg
      · simpa [SimpleGraph.adjMatrix_apply, hadj] using tendsto_const_nhds
  exact hof.continuousAt.tendsto.comp hfun

/-- Continuum limit of the discrete secular determinant `det(m(k)) → det(M(k))`. -/
theorem tendsto_discreteSecularMatrix_det {V ι : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : Filter ι}
    (N : ι → V → V → ℕ) (a : ι → V → V → ℝ) (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ)
    (hL : ∀ ⦃i j : V⦄, G.Adj i j → 0 < L i j)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0)
    (ha : ∀ ⦃i j : V⦄, G.Adj i j → Tendsto (fun t ↦ a t i j) l (𝓝[≠] 0))
    (hNa : ∀ ⦃i j : V⦄, G.Adj i j → Tendsto (fun t ↦ (N t i j : ℝ) * a t i j) l (𝓝 (L i j))) :
    Tendsto (fun t ↦ (discreteSecularMatrix G (N t) (a t) lam m k ε).det) l
      (𝓝 (contSecularMatrix G L lam m k ε).det) :=
  (continuous_id.matrix_det.continuousAt.tendsto.comp
    (tendsto_discreteSecularMatrix G N a L lam m k ε hL hsin ha hNa))

private lemma tendsto_div_nat_nhdsWithin' {L : ℝ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ L / (N : ℝ)) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
     eventually_ge_atTop 1 |>.mono fun _ hN ↦
       div_ne_zero hL.ne' (Nat.cast_pos.mpr (by omega)).ne'⟩

private lemma tendsto_nat_mul_div' {L : ℝ} :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (L / (N : ℝ))) atTop (𝓝 L) :=
  tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp)

/-- Continuum limit of `discreteSecularMatrix` along `a = L / N` as `N → ∞`. -/
theorem tendsto_discreteSecularMatrix_div {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ)
    (hL : ∀ ⦃i j : V⦄, G.Adj i j → 0 < L i j)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0) :
    Tendsto (fun n : ℕ ↦ discreteSecularMatrix G (fun _ _ ↦ n) (fun i j ↦ L i j / (n : ℝ))
        lam m k ε) atTop (𝓝 (contSecularMatrix G L lam m k ε)) :=
  tendsto_discreteSecularMatrix G (fun n _ _ ↦ n) (fun n i j ↦ L i j / (n : ℝ)) L lam m k ε
    hL hsin (fun _ _ hadj ↦ tendsto_div_nat_nhdsWithin' (hL hadj))
    (fun _ _ _ ↦ tendsto_nat_mul_div')

/-- Continuum limit of `(discreteSecularMatrix ...).det` along `a = L / N` as `N → ∞`. -/
theorem tendsto_discreteSecularMatrix_det_div {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ)
    (hL : ∀ ⦃i j : V⦄, G.Adj i j → 0 < L i j)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0) :
    Tendsto (fun n : ℕ ↦ (discreteSecularMatrix G (fun _ _ ↦ n) (fun i j ↦ L i j / (n : ℝ))
        lam m k ε).det) atTop (𝓝 (contSecularMatrix G L lam m k ε).det) :=
  tendsto_discreteSecularMatrix_det G (fun n _ _ ↦ n) (fun n i j ↦ L i j / (n : ℝ)) L lam m k ε
    hL hsin (fun _ _ hadj ↦ tendsto_div_nat_nhdsWithin' (hL hadj))
    (fun _ _ _ ↦ tendsto_nat_mul_div')

/-- Continuum limit of `discreteStarSecularSum` to the continuous star secular sum:
`∑_{j=1}^3 sin(...) / cos(...) → ∑_{j=1}^3 tan(k * L_{0,j})`. -/
theorem tendsto_discreteStarSecularSum {ι : Type*} {l : Filter ι}
    (N : ι → Fin 4 → Fin 4 → ℕ) (a : ι → Fin 4 → Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (k : ℝ)
    (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 0 < L 0 j)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.cos (k * L 0 j) ≠ 0)
    (ha : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Tendsto (fun t ↦ a t 0 j) l (𝓝[≠] 0))
    (hNa : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Tendsto (fun t ↦ (N t 0 j : ℝ) * a t 0 j) l (𝓝 (L 0 j))) :
    Tendsto (fun t ↦ discreteStarSecularSum (N t) (a t) k) l
      (𝓝 (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * L 0 j))) := by
  simp_rw [discreteStarSecularSum_apply]
  refine tendsto_finset_sum' _ _ _ fun j hj ↦ ?_
  have hg := (tendsto_discreteWaveNumber k).comp (ha j hj)
  have hr := (tendsto_discreteShift k).comp ((ha j hj).mono_right nhdsWithin_le_nhds)
  have hx1 := tendsto_latticePoint_sub_const 1 (hL j hj) (ha j hj) (hNa j hj)
  have hx2 := tendsto_latticePoint_nat (hNa j hj)
  have hnum : Tendsto (fun t ↦ Real.sin (discreteWaveNumber k (a t 0 j) *
      latticePoint (a t 0 j) (N t 0 j - 1))) l (𝓝 (Real.sin (k * L 0 j))) :=
    Real.continuous_sin.continuousAt.tendsto.comp (hg.mul hx1)
  have hden : Tendsto (fun t ↦ Real.cos (discreteWaveNumber k (a t 0 j) *
      latticePoint (a t 0 j) (N t 0 j) - discreteShift k (a t 0 j))) l
      (𝓝 (Real.cos (k * L 0 j))) := by
    refine Real.continuous_cos.continuousAt.tendsto.comp ?_
    simpa using (hg.mul hx2).sub hr
  rw [Real.tan_eq_sin_div_cos]
  exact hnum.div hden (hcos j hj)

/-- Specialization of `tendsto_discreteStarSecularSum` along `a_{0,j} = L_{0,j} / n`. -/
theorem tendsto_discreteStarSecularSum_div (L : Fin 4 → Fin 4 → ℝ) (k : ℝ)
    (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 0 < L 0 j)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.cos (k * L 0 j) ≠ 0) :
    Tendsto (fun n : ℕ ↦ discreteStarSecularSum (fun _ _ ↦ n) (fun i j ↦ L i j / (n : ℝ)) k)
      atTop (𝓝 (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * L 0 j))) :=
  tendsto_discreteStarSecularSum (fun n _ _ ↦ n) (fun n i j ↦ L i j / (n : ℝ)) L k hL hcos
    (fun j hj ↦ tendsto_div_nat_nhdsWithin' (hL j hj)) (fun _ _ ↦ tendsto_nat_mul_div')

/-! ### 4. Joint Non-Vacuity Witness on the Discrete Star Graph -/

/-- Edge lattice counts `(12, 17, 21)` on `starGraph4` matching step size `a = 0.1` and edge
lengths `(1.2, 1.7, 2.1)`. -/
def discreteStarWitnessN (i j : Fin 4) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 12
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 17
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 21 else 2

/-- Definitional unfolding of `discreteStarWitnessN`. -/
lemma discreteStarWitnessN_def (i j : Fin 4) : discreteStarWitnessN i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 12
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 17
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 21 else 2 := by
  rw [discreteStarWitnessN]

/-- Uniform lattice step size `a = 1 / 10` (`0.1`) on `starGraph4`. -/
noncomputable def discreteStarWitnessStep (_ _ : Fin 4) : ℝ := 1 / 10

/-- Definitional unfolding of `discreteStarWitnessStep`. -/
lemma discreteStarWitnessStep_def (i j : Fin 4) :
    discreteStarWitnessStep i j = 1 / 10 := by
  rw [discreteStarWitnessStep]

private lemma discreteShift_one_tenth_bounds :
    1 / 20 ≤ discreteShift 1 (1 / 10) ∧ discreteShift 1 (1 / 10) ≤ 51 / 1000 := by
  rw [discreteShift_def, one_mul]
  have h1 : (1 / 10 : ℝ) / 2 = 1 / 20 := by norm_num
  rw [h1]
  refine ⟨?_, ?_⟩
  · have hsin := Real.sin_le (x := (1 / 20 : ℝ)) (by norm_num)
    calc (1 / 20 : ℝ) = Real.arcsin (Real.sin (1 / 20)) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2])).symm
      _ ≤ Real.arcsin (1 / 20) := Real.arcsin_le_arcsin hsin
  · have hgt := Real.sin_gt_sub_cube (x := (51 / 1000 : ℝ)) (by norm_num)
    have hlt : (1 / 20 : ℝ) < Real.sin (51 / 1000) := by linarith
    calc Real.arcsin (1 / 20)
        ≤ Real.arcsin (Real.sin (51 / 1000)) := Real.arcsin_le_arcsin hlt.le
      _ = 51 / 1000 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2])

private lemma discreteShift_witness_bounds_at_08 :
    (0.04 : ℝ) ≤ discreteShift 0.8 (1 / 10) ∧ discreteShift 0.8 (1 / 10) ≤ 0.0401 := by
  rw [discreteShift_def, show (0.8 : ℝ) * (1 / 10) / 2 = 0.04 by norm_num]
  refine ⟨?_, ?_⟩
  · have hsin := Real.sin_le (x := (0.04 : ℝ)) (by norm_num)
    calc (0.04 : ℝ) = Real.arcsin (Real.sin 0.04) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2])).symm
      _ ≤ Real.arcsin 0.04 := Real.arcsin_le_arcsin hsin
  · have hgt := Real.sin_gt_sub_cube (x := (0.0401 : ℝ)) (by norm_num)
    have hlt : (0.04 : ℝ) < Real.sin 0.0401 := by linarith
    calc Real.arcsin 0.04
        ≤ Real.arcsin (Real.sin 0.0401) := Real.arcsin_le_arcsin hlt.le
      _ = 0.0401 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2])

private lemma discreteShift_witness_bounds_at_09 :
    (0.045 : ℝ) ≤ discreteShift 0.9 (1 / 10) ∧ discreteShift 0.9 (1 / 10) ≤ 0.0451 := by
  rw [discreteShift_def, show (0.9 : ℝ) * (1 / 10) / 2 = 0.045 by norm_num]
  refine ⟨?_, ?_⟩
  · have hsin := Real.sin_le (x := (0.045 : ℝ)) (by norm_num)
    calc (0.045 : ℝ) = Real.arcsin (Real.sin 0.045) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2])).symm
      _ ≤ Real.arcsin 0.045 := Real.arcsin_le_arcsin hsin
  · have hgt := Real.sin_gt_sub_cube (x := (0.0451 : ℝ)) (by norm_num)
    have hlt : (0.045 : ℝ) < Real.sin 0.0451 := by linarith
    calc Real.arcsin 0.045
        ≤ Real.arcsin (Real.sin 0.0451) := Real.arcsin_le_arcsin hlt.le
      _ = 0.0451 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2])

private lemma discreteShift_witness_bounds {k : ℝ} (hk : k ∈ Set.Icc (0.8 : ℝ) 0.9) :
    (0.04 : ℝ) ≤ discreteShift k (1 / 10) ∧ discreteShift k (1 / 10) ≤ 0.0451 := by
  have h08 := discreteShift_witness_bounds_at_08
  have h09 := discreteShift_witness_bounds_at_09
  rw [discreteShift_def] at h08 h09 ⊢
  refine ⟨h08.1.trans (Real.arcsin_le_arcsin ?_), (Real.arcsin_le_arcsin ?_).trans h09.2⟩
  · linarith [hk.1]
  · linarith [hk.2]

private lemma discreteWaveNumber_mul_latticePoint_of_ne (k : ℝ) {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    discreteWaveNumber k a * latticePoint a n = 2 * (n : ℝ) * discreteShift k a := by
  rw [latticePoint_def, show discreteWaveNumber k a * ((n : ℝ) * a) =
    (n : ℝ) * (discreteWaveNumber k a * a) by ring, discreteWaveNumber_mul_step ha]; ring

private lemma discreteStarWitness_trig_ne_zero {k : ℝ} (hk : k ∈ Set.Icc (0.8 : ℝ) 0.9) :
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber k (discreteStarWitnessStep 0 j) *
        latticePoint (discreteStarWitnessStep 0 j) (discreteStarWitnessN 0 j - 1)) ≠ 0) ∧
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.cos (discreteWaveNumber k (discreteStarWitnessStep 0 j) *
        latticePoint (discreteStarWitnessStep 0 j) (discreteStarWitnessN 0 j) -
        discreteShift k (discreteStarWitnessStep 0 j)) ≠ 0) := by
  have ha0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hr := discreteShift_witness_bounds hk
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hs : ∀ n : ℕ, discreteWaveNumber k (1 / 10 : ℝ) * latticePoint (1 / 10 : ℝ) n =
      2 * (n : ℝ) * discreteShift k (1 / 10) :=
    discreteWaveNumber_mul_latticePoint_of_ne k ha0
  have ha_eq : ∀ u : Fin 4, discreteStarWitnessStep 0 u = 1 / 10 := discreteStarWitnessStep_def 0
  have h01 : discreteStarWitnessN 0 1 = 12 := by simp [discreteStarWitnessN_def]
  have h02 : discreteStarWitnessN 0 2 = 17 := by simp [discreteStarWitnessN_def]
  have h03 : discreteStarWitnessN 0 3 = 21 := by simp [discreteStarWitnessN_def]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases hj
    · rw [ha_eq 1, h01, hs]
      exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith) (by norm_num; linarith)).ne'
    · rw [ha_eq 2, h02, hs]
      exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith) (by norm_num; linarith)).ne'
    · rw [ha_eq 3, h03, hs]
      exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith) (by norm_num; linarith)).ne'
  · fin_cases hj
    · rw [ha_eq 1, h01, hs]
      exact (Real.cos_pos_of_mem_Ioo ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'
    · rw [ha_eq 2, h02, hs]
      exact (Real.cos_pos_of_mem_Ioo ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'
    · rw [ha_eq 3, h03, hs]
      exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by norm_num; linarith) (by norm_num; linarith)).ne

private lemma discreteStarWitness_secularSum_neg :
    discreteStarSecularSum discreteStarWitnessN discreteStarWitnessStep 0.8 < 0 := by
  have ha0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hr := discreteShift_witness_bounds_at_08
  set r := discreteShift 0.8 (1 / 10)
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hs : ∀ n : ℕ, discreteWaveNumber 0.8 (1 / 10 : ℝ) * latticePoint (1 / 10 : ℝ) n =
      2 * (n : ℝ) * r := discreteWaveNumber_mul_latticePoint_of_ne 0.8 ha0
  have ha_eq : ∀ u : Fin 4, discreteStarWitnessStep 0 u = 1 / 10 := discreteStarWitnessStep_def 0
  have h01 : discreteStarWitnessN 0 1 = 12 := by simp [discreteStarWitnessN_def]
  have h02 : discreteStarWitnessN 0 2 = 17 := by simp [discreteStarWitnessN_def]
  have h03 : discreteStarWitnessN 0 3 = 21 := by simp [discreteStarWitnessN_def]
  rw [discreteStarSecularSum_apply]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.sum_singleton, ha_eq 1, ha_eq 2, ha_eq 3,
    h01, h02, h03, hs]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [show (2 : ℝ) * 11 * r = 22 * r by ring,
    show (2 : ℝ) * 12 * r - discreteShift 0.8 (1 / 10) = 23 * r by dsimp only [r]; ring,
    show (2 : ℝ) * 16 * r = 32 * r by ring,
    show (2 : ℝ) * 17 * r - discreteShift 0.8 (1 / 10) = 33 * r by dsimp only [r]; ring,
    show (2 : ℝ) * 20 * r = 40 * r by ring,
    show (2 : ℝ) * 21 * r - discreteShift 0.8 (1 / 10) = 41 * r by dsimp only [r]; ring]
  have ht1 : Real.sin (22 * r) / Real.cos (23 * r) < 1.67 := by
    have hs1 : Real.sin (22 * r) ≤ 1 := Real.sin_le_one _
    have hgt := Real.sin_gt_sub_cube (x := Real.pi / 2 - 23 * r) (by linarith)
    have hpow : (Real.pi / 2 - 23 * r) ^ 3 ≤ (0.655 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hc1 : (0.60 : ℝ) < Real.cos (23 * r) := by rw [← Real.sin_pi_div_two_sub]; linarith
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have ht2 : Real.sin (32 * r) / Real.cos (33 * r) < 4.17 := by
    have hs2 : Real.sin (32 * r) ≤ 1 := Real.sin_le_one _
    have hgt := Real.sin_gt_sub_cube (x := Real.pi / 2 - 33 * r) (by linarith)
    have hpow : (Real.pi / 2 - 33 * r) ^ 3 ≤ (0.255 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hc2 : (0.24 : ℝ) < Real.cos (33 * r) := by rw [← Real.sin_pi_div_two_sub]; linarith
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have ht3 : Real.sin (40 * r) / Real.cos (41 * r) < -13.3 := by
    have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := 40 * r - Real.pi / 2)
    have hpow : (40 * r - Real.pi / 2) ^ 2 ≤ (0.034 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hs3 : (0.99 : ℝ) < Real.sin (40 * r) := by
      have heq : Real.sin (40 * r) = Real.cos (40 * r - Real.pi / 2) := by
        rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
      rw [heq]; linarith
    have hlt := Real.sin_lt (x := 41 * r - Real.pi / 2) (by linarith)
    have hc_neg : Real.cos (41 * r) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hc_gt : (-0.0741 : ℝ) < Real.cos (41 * r) := by
      have heq : Real.cos (41 * r) = -Real.sin (41 * r - Real.pi / 2) := by
        rw [← Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
      rw [heq]; linarith
    rw [div_lt_iff_of_neg hc_neg]; nlinarith
  linarith

private lemma discreteStarWitness_secularSum_pos :
    0 < discreteStarSecularSum discreteStarWitnessN discreteStarWitnessStep 0.9 := by
  have ha0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hr := discreteShift_witness_bounds_at_09
  set r := discreteShift 0.9 (1 / 10)
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hs : ∀ n : ℕ, discreteWaveNumber 0.9 (1 / 10 : ℝ) * latticePoint (1 / 10 : ℝ) n =
      2 * (n : ℝ) * r := discreteWaveNumber_mul_latticePoint_of_ne 0.9 ha0
  have ha_eq : ∀ u : Fin 4, discreteStarWitnessStep 0 u = 1 / 10 := discreteStarWitnessStep_def 0
  have h01 : discreteStarWitnessN 0 1 = 12 := by simp [discreteStarWitnessN_def]
  have h02 : discreteStarWitnessN 0 2 = 17 := by simp [discreteStarWitnessN_def]
  have h03 : discreteStarWitnessN 0 3 = 21 := by simp [discreteStarWitnessN_def]
  rw [discreteStarSecularSum_apply]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.sum_singleton, ha_eq 1, ha_eq 2, ha_eq 3,
    h01, h02, h03, hs]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [show (2 : ℝ) * 11 * r = 22 * r by ring,
    show (2 : ℝ) * 12 * r - discreteShift 0.9 (1 / 10) = 23 * r by dsimp only [r]; ring,
    show (2 : ℝ) * 16 * r = 32 * r by ring,
    show (2 : ℝ) * 17 * r - discreteShift 0.9 (1 / 10) = 33 * r by dsimp only [r]; ring,
    show (2 : ℝ) * 20 * r = 40 * r by ring,
    show (2 : ℝ) * 21 * r - discreteShift 0.9 (1 / 10) = 41 * r by dsimp only [r]; ring]
  have ht1 : (1.5 : ℝ) < Real.sin (22 * r) / Real.cos (23 * r) := by
    have hgt := Real.sin_gt_sub_cube (x := 22 * r) (by linarith)
    have hpow : (22 * r) ^ 3 ≤ (0.9922 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hs1 : (0.82 : ℝ) < Real.sin (22 * r) := by linarith
    have hlt := Real.sin_lt (x := Real.pi / 2 - 23 * r) (by linarith)
    have hc_pos : 0 < Real.cos (23 * r) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc_lt : Real.cos (23 * r) < 0.54 := by rw [← Real.sin_pi_div_two_sub]; linarith
    exact (lt_div_iff₀ hc_pos).mpr (by nlinarith)
  have ht2 : (11 : ℝ) < Real.sin (32 * r) / Real.cos (33 * r) := by
    have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - 32 * r)
    have hpow : (Real.pi / 2 - 32 * r) ^ 2 ≤ (0.135 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hs2 : (0.99 : ℝ) < Real.sin (32 * r) := by rw [← Real.cos_pi_div_two_sub]; linarith
    have hlt := Real.sin_lt (x := Real.pi / 2 - 33 * r) (by linarith)
    have hc_pos : 0 < Real.cos (33 * r) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc_lt : Real.cos (33 * r) < 0.09 := by rw [← Real.sin_pi_div_two_sub]; linarith
    exact (lt_div_iff₀ hc_pos).mpr (by nlinarith)
  have ht3 : (-3.9 : ℝ) < Real.sin (40 * r) / Real.cos (41 * r) := by
    have hs3 : Real.sin (40 * r) ≤ 1 := Real.sin_le_one _
    have hgt := Real.sin_gt_sub_cube (x := 41 * r - Real.pi / 2) (by linarith)
    have hpow : (41 * r - Real.pi / 2) ^ 3 ≤ (0.2791 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hc_neg : Real.cos (41 * r) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hc_lt : Real.cos (41 * r) < -0.26 := by
      have heq : Real.cos (41 * r) = -Real.sin (41 * r - Real.pi / 2) := by
        rw [← Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
      rw [heq]; linarith
    rw [lt_div_iff_of_neg hc_neg]; nlinarith
  linarith

/-- Joint satisfiability of all discrete branched-lattice and discrete star-graph hypotheses at
`m = 1`, `k = 1`, `a = 1/10`, `N = (12, 17, 21)`, and `L = (1.2, 1.7, 2.1)`. -/
theorem discreteStar_witness_joint_satisfiability :
    let N := discreteStarWitnessN
    let a := discreteStarWitnessStep
    let ε := diracEnergy 1 1
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), (N 0 j : ℝ) * a 0 j = starGraph4WitnessLen 0 j) ∧
    (∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j →
      2 ≤ N i j ∧ N i j = N j i ∧ a i j = a j i ∧ a i j ≠ 0 ∧ |(1 : ℝ) * a i j| ≤ 2) ∧
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber 1 (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0 ∧
      Real.cos (discreteWaveNumber 1 (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift 1 (a 0 j)) ≠ 0) ∧
    ((1 : ℝ) ≠ 0 ∧ ε ^ 2 = 1 ^ 2 + 1 ^ 2 ∧ diracGamma 1 1 ε ≠ 0) ∧
    (discreteSecularMatrix starGraph4 N a 0 1 1 ε).IsSymm ∧
    (∀ φ : Fin 4 → ℂ, ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j →
      IsDiscreteDiracSol 1 ε (a i j) (N i j)
        (discreteGraphPhi starGraph4 N a φ 1 i j)
        (discreteGraphChi starGraph4 N a φ 1 1 ε i j)) ∧
    (∀ φ : Fin 4 → ℂ,
      DiscreteCurrentConservation starGraph4 N 0 φ
        (discreteGraphChi starGraph4 N a φ 1 1 ε) ↔
      discreteSecularMatrix starGraph4 N a 0 1 1 ε *ᵥ φ = 0) ∧
    ((discreteSecularMatrix starGraph4 N a 0 1 1 ε).det = 0 ↔
      discreteStarSecularSum N a 1 = 0) := by
  intro N a ε
  have ha0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have ha_abs : |(1 : ℝ) * (1 / 10)| ≤ 2 := by norm_num
  have hN_symm : ∀ i j : Fin 4, N i j = N j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [N, discreteStarWitnessN_def]
  have hN_le : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j := fun j hj ↦ by
    fin_cases hj <;> simp [N, discreteStarWitnessN_def]
  have hN01 : N 0 1 = 12 := by simp [N, discreteStarWitnessN_def]
  have hN02 : N 0 2 = 17 := by simp [N, discreteStarWitnessN_def]
  have hN03 : N 0 3 = 21 := by simp [N, discreteStarWitnessN_def]
  have hr := discreteShift_one_tenth_bounds
  have hpi1 := Real.pi_gt_d2; have hpi2 := Real.pi_lt_d2
  have hs : ∀ n : ℕ, discreteWaveNumber 1 (1 / 10 : ℝ) * latticePoint (1 / 10 : ℝ) n =
      2 * (n : ℝ) * discreteShift 1 (1 / 10) := fun n ↦ by
    rw [latticePoint_def, show discreteWaveNumber 1 (1 / 10) * ((n : ℝ) * (1 / 10)) =
      (n : ℝ) * (discreteWaveNumber 1 (1 / 10) * (1 / 10)) by ring,
      discreteWaveNumber_mul_step ha0]; ring
  have htrig : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.sin (discreteWaveNumber 1 (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) ≠ 0 ∧
      Real.cos (discreteWaveNumber 1 (a 0 j) * latticePoint (a 0 j) (N 0 j) -
        discreteShift 1 (a 0 j)) ≠ 0 := by
    intro j hj
    have ha_eq : ∀ u : Fin 4, a 0 u = 1 / 10 := discreteStarWitnessStep_def 0
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [ha_eq 1, hN01, hs, hs]
      exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith) (by norm_num; linarith)).ne',
        (Real.cos_pos_of_mem_Ioo ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'⟩
    · rcases Finset.mem_insert.mp hj' with rfl | hj''
      · rw [ha_eq 2, hN02, hs, hs]
        exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith) (by norm_num; linarith)).ne',
          (Real.cos_neg_of_pi_div_two_lt_of_lt (by norm_num; linarith) (by norm_num; linarith)).ne⟩
      · rw [Finset.mem_singleton.mp hj'', ha_eq 3, hN03, hs, hs]
        exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith) (by norm_num; linarith)).ne',
          (Real.cos_neg_of_pi_div_two_lt_of_lt (by norm_num; linarith) (by norm_num; linarith)).ne⟩
  have hε : ε ^ 2 = 1 ^ 2 + 1 ^ 2 := diracEnergy_sq 1 1
  have hγ : diracGamma 1 1 ε ≠ 0 := diracGamma_ne_zero 1 one_ne_zero
  have hlen : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), (N 0 j : ℝ) * a 0 j = starGraph4WitnessLen 0 j :=
    fun j hj ↦ by
      fin_cases hj <;>
        simp [N, a, discreteStarWitnessN_def, discreteStarWitnessStep_def, starGraph4WitnessLen_def]
      <;> norm_num
  have hadj_props : ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j →
      2 ≤ N i j ∧ N i j = N j i ∧ a i j = a j i ∧ a i j ≠ 0 ∧ |(1 : ℝ) * a i j| ≤ 2 := by
    intro i j hadj
    exact ⟨starGraph4_two_le_of_leaves (fun j _ ↦ hN_symm 0 j) hN_le hadj,
      hN_symm i j, rfl, ha0, ha_abs⟩
  refine ⟨hlen, hadj_props, htrig, ⟨one_ne_zero, hε, hγ⟩,
    discreteSecularMatrix_isSymm starGraph4 N a 0 1 1 ε (fun {i j} _ ↦ hN_symm i j)
      (fun {_ _} _ ↦ rfl),
    fun φ i j _ ↦ discreteGraph_isDiscreteDiracSol starGraph4 N a φ ha0 ha_abs one_ne_zero hε,
    fun φ ↦ (discreteCurrentConservation_iff_secularEqAt starGraph4 N a 0 1 1 ε φ
      (fun {i j} _ ↦ hN_symm i j) (fun {_ _} _ ↦ rfl)
      (fun {i j} hadj ↦ (hadj_props hadj).1) hγ).trans
      (discreteSecularMatrix_mulVec_eq_zero_iff starGraph4 N a 0 1 1 ε φ).symm,
    discreteSecularMatrix_starGraph4_det_eq_zero_iff N a 1 1 ε (fun j _ ↦ hN_symm 0 j)
      (fun _ _ ↦ rfl) hN_le (fun _ _ ↦ ha0) (fun j hj ↦ (htrig j hj).1)
      (fun j hj ↦ (htrig j hj).2)⟩

/-- Existence of a nontrivial discrete star-graph Dirac eigenmode on `(discreteStarWitnessN,
discreteStarWitnessStep)` (`N = (12, 17, 21)`, `a = 1 / 10`, `m = 1`) with wave number
`k ∈ (0.8, 0.9)`. -/
theorem exists_nontrivial_discreteStar_eigenmode :
    let N := discreteStarWitnessN
    let a := discreteStarWitnessStep
    ∃ k ∈ Set.Ioo (0.8 : ℝ) 0.9,
      discreteStarSecularSum N a k = 0 ∧
      (discreteSecularMatrix starGraph4 N a 0 1 k (diracEnergy 1 k)).det = 0 ∧
      ∃ φ : Fin 4 → ℂ, φ ≠ 0 ∧
        DiscreteStarGraph4VertexBC N φ (discreteGraphPhi starGraph4 N a φ k)
          (discreteGraphChi starGraph4 N a φ 1 k (diracEnergy 1 k)) ∧
        ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j →
          IsDiscreteDiracSol 1 (diracEnergy 1 k) (a i j) (N i j)
            (discreteGraphPhi starGraph4 N a φ k i j)
            (discreteGraphChi starGraph4 N a φ 1 k (diracEnergy 1 k) i j) := by
  intro N a
  have ha0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hshift_cont : Continuous (fun k : ℝ ↦ discreteShift k (1 / 10)) := by
    simp_rw [discreteShift_def]
    exact Real.continuous_arcsin.comp ((continuous_id.mul continuous_const).div_const 2)
  have hterm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), ContinuousOn (fun k : ℝ ↦
      Real.sin (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j - 1)) /
        Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
          discreteShift k (a 0 j))) (Set.Icc (0.8 : ℝ) 0.9) := by
    intro j hj
    have heq : (fun k : ℝ ↦ Real.sin (discreteWaveNumber k (a 0 j) *
          latticePoint (a 0 j) (N 0 j - 1)) /
        Real.cos (discreteWaveNumber k (a 0 j) * latticePoint (a 0 j) (N 0 j) -
          discreteShift k (a 0 j))) =
        fun k : ℝ ↦ Real.sin (2 * ((N 0 j - 1 : ℕ) : ℝ) * discreteShift k (1 / 10)) /
          Real.cos (2 * (N 0 j : ℝ) * discreteShift k (1 / 10) - discreteShift k (1 / 10)) := by
      ext k
      dsimp only [a]
      rw [discreteStarWitnessStep_def, discreteWaveNumber_mul_latticePoint_of_ne k ha0,
        discreteWaveNumber_mul_latticePoint_of_ne k ha0]
    rw [heq]
    refine ((Real.continuous_sin.comp (continuous_const.mul hshift_cont)).continuousOn).div
      ((Real.continuous_cos.comp
        ((continuous_const.mul hshift_cont).sub hshift_cont)).continuousOn)
      fun k hk ↦ ?_
    have hcos := (discreteStarWitness_trig_ne_zero hk).2 j hj
    rwa [discreteStarWitnessStep_def, discreteWaveNumber_mul_latticePoint_of_ne k ha0] at hcos
  have hf_cont :
      ContinuousOn (fun k : ℝ ↦ discreteStarSecularSum N a k) (Set.Icc (0.8 : ℝ) 0.9) := by
    simp_rw [discreteStarSecularSum_apply]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    exact (hterm 1 (by simp)).add ((hterm 2 (by simp)).add (hterm 3 (by simp)))
  have hneg := discreteStarWitness_secularSum_neg
  have hpos := discreteStarWitness_secularSum_pos
  obtain ⟨k, hkIcc, hk0⟩ := intermediate_value_Icc (by norm_num : (0.8 : ℝ) ≤ 0.9) hf_cont
    ⟨hneg.le, hpos.le⟩
  have hk08 : k ≠ 0.8 := fun h ↦ by rw [h] at hk0; linarith
  have hk09 : k ≠ 0.9 := fun h ↦ by rw [h] at hk0; linarith
  have hkIoo : k ∈ Set.Ioo (0.8 : ℝ) 0.9 :=
    ⟨lt_of_le_of_ne hkIcc.1 hk08.symm, lt_of_le_of_ne hkIcc.2 hk09⟩
  have hN_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), N 0 j = N j 0 := fun j _ ↦ by
    fin_cases j <;> simp [N, discreteStarWitnessN_def]
  have hN_le : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), 2 ≤ N 0 j := fun j hj ↦ by
    fin_cases hj <;> simp [N, discreteStarWitnessN_def]
  have ha_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j = a j 0 := fun _ _ ↦ rfl
  have ha_ne : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), a 0 j ≠ 0 := fun _ _ ↦ ha0
  obtain ⟨hsin, hcos⟩ := discreteStarWitness_trig_ne_zero hkIcc
  have hdet : (discreteSecularMatrix starGraph4 N a 0 1 k (diracEnergy 1 k)).det = 0 :=
    (discreteSecularMatrix_starGraph4_det_eq_zero_iff N a 1 k (diracEnergy 1 k)
      hN_symm ha_symm hN_le ha_ne hsin hcos).mpr hk0
  have hk_ne : k ≠ 0 := by linarith [hkIoo.1]
  have hε : diracEnergy 1 k ^ 2 = k ^ 2 + 1 ^ 2 := diracEnergy_sq 1 k
  obtain ⟨φ, hφ_ne, hbc⟩ :=
    (exists_nontrivial_discreteStarGraph4VertexBC_iff_of_sq N a hN_symm ha_symm hN_le ha_ne
      hsin hcos hk_ne hε).mpr hk0
  have hka : ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → |k * a i j| ≤ 2 := fun i j _ ↦ by
    dsimp only [a]
    rw [discreteStarWitnessStep_def, abs_mul, abs_of_pos (by linarith [hkIoo.1] : 0 < k),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [hkIoo.2]
  exact ⟨k, hkIoo, hk0, hdet, φ, hφ_ne, hbc, fun i j hadj ↦
    discreteGraph_isDiscreteDiracSol starGraph4 N a φ ha0 (hka hadj) hk_ne hε⟩

end

end Papers.arxiv_2609_07539
