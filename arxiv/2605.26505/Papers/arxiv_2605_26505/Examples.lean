module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Narayanan, Tamon Stephen, "A note
   on the exact partition polytope of Frieze and Teng", arXiv:2605.26505,
   https://arxiv.org/abs/2605.26505. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26505.Degeneracy
public import Papers.arxiv_2605_26505.Skeleton

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Minimal Counterexample $A = \{3, 3, 4, 2\}$ and Shifted Instance $A' = \{2, 2, 3, 1\}$

Formalization of Section 3.1, Figure 1, and Figure 2 of Narayanan and Stephen:

1. **Minimal degenerate instance $A = \{3, 3, 4, 2\}$**: $m = 2$, $2m = 4$, $S = 12$,
   $s_{\max} = s_3 = 4$, $s_4 = 2 = s_{\max}/2$, $M = 13$, $\epsilon = \frac{1}{26}$, exact
   partition $\{3, 3\} \sqcup \{4, 2\}$, and the degenerate vertex
   $\mathbf{x}^* = (1, 1, 0, \frac{1}{390}) \in V_1$ lying on $5 = 2m + 1$ irredundant active
   constraints ($x_1 \le 1$, $x_2 \le 1$, $x_3 \ge 0$, `(K1)`, `(K2)`), refuting
   `Claim \ref{nondegLPre}` of Frieze and Teng.
2. **Exact 1-skeleton degree $6$ at $\mathbf{x}^*$ (`Figure \ref{fig:p1_full}`)**: complete
   determination of the neighbor set of $\mathbf{x}^*$ in `skeletonGraph`, consisting of the six
   adjacent vertices
   - $v_0 = (1, 0, 0, \frac{73}{78})$,
   - $v_1 = (1, 0, \frac{1}{2}, \frac{98}{195})$,
   - $v_3 = (1, 1, 0, 0)$,
   - $v_6 = (1, 1, \frac{1}{442}, 0)$,
   - $v_{16} = (0, 1, \frac{1}{2}, \frac{98}{195})$,
   - $v_{17} = (0, 1, 0, \frac{73}{78})$,
   establishing degree $6$ (rather than $4$).
3. **Shifted non-degenerate instance $A' = \{2, 2, 3, 1\}$ (`Figure \ref{fig:p2_full}`)**:
   translating $A$ by $-1$ produces a positive `Exact Partition` YES-instance with odd
   $s'_{\max} = 3$ whose polytope $P_R(A')$ is both `IsSimpleHPolytope` and
   `IsCompactSimpleHPolytope`, resolving the degenerate cluster into the non-degenerate vertices
   $v_3 = (1, 1, 0, 0) \in V_0$, $v_6 = (1, 1, \frac{1}{216}, 0) \in V_1$,
   $v_7 = (1, 1, \frac{1}{756}, \frac{1}{252}) \in V_2$, and
   $v_8 = (1, 1, 0, \frac{1}{198}) \in V_1$, each on $4$ facets and of 1-skeleton degree $4$.

## Main declarations

- `counterExWeights`, `counterExVertex`: the instance $A = (3, 3, 4, 2)$ and degenerate vertex
  $\mathbf{x}^* = (1, 1, 0, \frac{1}{390})$.
- `isDegenerateVertex_counterExVertex`, `not_isSimpleHPolytope_counterExWeights`,
  `isDegenerateHPolytope_counterExWeights`,
  `exists_pos_not_isSimpleHPolytope_friezeTengPolytope`: degeneracy of $\mathbf{x}^*$ ($5$
  irredundant active facets) and refutation of Frieze–Teng's simplicity claim.
- `counterExNeighborV0`, `counterExNeighborV1`, `counterExNeighborV3`, `counterExNeighborV6`,
  `counterExNeighborV16`, `counterExNeighborV17`, `counterEx_skeletonAdj_iff`,
  `counterEx_degree_eq_six`: exact characterization of all six neighbors of $\mathbf{x}^*$ in
  `skeletonGraph` and proof that $\deg(\mathbf{x}^*) = 6$.
- `shiftedWeights`, `isSimpleHPolytope_shiftedWeights`,
  `isCompactSimpleHPolytope_shiftedWeights`, `shiftedWeights_degree_eq_four`: simplicity,
  compact-simplicity, and 4-regularity of the 1-skeleton of the shifted instance
  $A' = (2, 2, 3, 1)$ together with verification of the resolved cluster vertices.

## Source correspondence

- `main_1_.tex` (`arXiv:2605.26505v1`): Section 2
  (`\label{nondegLPre}`, lines 193--195), Section 3.1 (`\label{counter}`, lines 303--506),
  Figure 1 (`\label{fig:p1_full}`, lines 313--496), and Figure 2 (`\label{fig:p2_full}`,
  lines 508--669).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_26505

section Examples

private lemma ft_dot_boxLower {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m))
    (x : Fin (2 * m) → ℝ) :
    (friezeTengPolytope s).normal (.boxLower i) ⬝ᵥ x = -x i := by
  simp [dotProduct]

private lemma ft_dot_boxUpper {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m))
    (x : Fin (2 * m) → ℝ) :
    (friezeTengPolytope s).normal (.boxUpper i) ⬝ᵥ x = x i := by
  simp [dotProduct]

private lemma ft_dot_knapsack1 {m : ℕ} (s : Fin (2 * m) → ℤ) (x : Fin (2 * m) → ℝ) :
    (friezeTengPolytope s).normal .knapsack1 ⬝ᵥ x =
      ∑ i, ((bigM s + s i : ℤ) : ℝ) * x i := rfl

private lemma ft_dot_knapsack2 {m : ℕ} (s : Fin (2 * m) → ℤ) (x : Fin (2 * m) → ℝ) :
    (friezeTengPolytope s).normal .knapsack2 ⬝ᵥ x =
      ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * x i := rfl

private lemma sum_fin4_eq (f : Fin (2 * 2) → ℝ) :
    (∑ i : Fin (2 * 2), f i) = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-! ### 1. Minimal degenerate instance $A = \{3, 3, 4, 2\}$ -/

/-- Minimal `Exact Partition` counterexample instance `A = (3, 3, 4, 2)` (`m = 2`, `2m = 4`). -/
@[expose]
def counterExWeights : Fin (2 * 2) → ℤ := ![3, 3, 4, 2]

private lemma counterExWeights_apply (i : Fin 4) : counterExWeights i = ![3, 3, 4, 2] i := rfl

lemma counterExWeights_pos : ∀ i, 0 < counterExWeights i := by
  intro i
  fin_cases i <;> decide

@[simp]
lemma instanceTotal_counterExWeights : instanceTotal counterExWeights = 12 := by
  rw [instanceTotal_def]
  decide

@[simp]
lemma instanceMax_counterExWeights : instanceMax counterExWeights = 4 := by
  decide

@[simp]
lemma bigM_counterExWeights : bigM counterExWeights = 13 := by
  rw [bigM_def, instanceTotal_counterExWeights]
  norm_num

@[simp]
lemma complementWeight_counterExWeights (i : Fin 4) :
    complementWeight counterExWeights i = ![1, 1, 0, 2] i := by
  fin_cases i <;> decide

private lemma sum_complementWeight_counterExWeights :
    (∑ i : Fin 4, complementWeight counterExWeights i) = 4 := by
  decide

@[simp]
lemma epsParam_counterExWeights : epsParam counterExWeights = (1 : ℝ) / 26 := by
  rw [epsParam_def, bigM_counterExWeights]
  norm_num

/-- The exact partition subset `{0, 1}` corresponding to `{3, 3}` in `A = {3, 3, 4, 2}`. -/
theorem isExactPartitionSet_counterExWeights :
    IsExactPartitionSet counterExWeights ({0, 1} : Finset (Fin 4)) := by
  rw [isExactPartitionSet_iff]
  decide

/-- `A = {3, 3, 4, 2}` is a YES-instance of `Exact Partition`. -/
theorem hasExactPartition_counterExWeights : HasExactPartition counterExWeights :=
  hasExactPartition_iff.mpr ⟨{0, 1}, isExactPartitionSet_counterExWeights⟩

/-- The degenerate vertex `x* = (1, 1, 0, 1 / 390)` of `P_R` for `A = {3, 3, 4, 2}`. -/
@[expose]
noncomputable def counterExVertex : Fin 4 → ℝ := ![1, 1, 0, 1 / 390]

lemma counterExVertex_eq_degenerateVertexPoint :
    counterExVertex = degenerateVertexPoint counterExWeights ({0, 1} : Finset (Fin 4)) 3 := by
  ext i
  fin_cases i <;> dsimp
  · rw [degenerateVertexPoint_apply_mem _ (by decide)]; simp [counterExVertex]
  · rw [degenerateVertexPoint_apply_mem _ (by decide)]; simp [counterExVertex]
  · rw [degenerateVertexPoint_apply_zero _ (by decide) (by decide)]; simp [counterExVertex]
  · rw [degenerateVertexPoint_apply_self (j := 3) _ (by decide)]
    simp [counterExVertex, epsParam_counterExWeights]; norm_num

/-- `counterExVertex = (1, 1, 0, 1 / 390)` belongs to `V₁`, lies on `5` active facets (all
irredundant), and is a degenerate vertex of `P_R(A)`. -/
theorem isDegenerateVertex_counterExVertex :
    counterExVertex ∈ vertexClass1 counterExWeights ∧
      ((friezeTengPolytope counterExWeights).activeFacets counterExVertex).card = 5 ∧
      IsDegenerateVertex (friezeTengPolytope counterExWeights) counterExVertex := by
  rw [counterExVertex_eq_degenerateVertexPoint]
  have hhalf : 2 * counterExWeights 3 = instanceMax counterExWeights := by decide
  have hj_not : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  exact isDegenerateVertex_degenerateVertexPoint
    (fun i ↦ (counterExWeights_pos i).le) isExactPartitionSet_counterExWeights hj_not hhalf

/-- Every constraint active at `counterExVertex` is an irredundant facet of `P_R(A)`. -/
theorem isIrredundantFacet_counterExVertex {f : FriezeTengFacet 2}
    (hf : f ∈ (friezeTengPolytope counterExWeights).activeFacets counterExVertex) :
    IsIrredundantFacet (friezeTengPolytope counterExWeights) f := by
  rw [counterExVertex_eq_degenerateVertexPoint] at hf
  have hhalf : 2 * counterExWeights 3 = instanceMax counterExWeights := by decide
  have hj_not : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  exact isIrredundantFacet_of_mem_activeFacets_degenerateVertexPoint
    counterExWeights_pos isExactPartitionSet_counterExWeights hj_not hhalf hf

/-- Direct refutation of simplicity for the Frieze–Teng polytope `P_R(A)` of
`A = (3, 3, 4, 2)`. -/
theorem not_isSimpleHPolytope_counterExWeights :
    ¬ IsSimpleHPolytope (friezeTengPolytope counterExWeights) :=
  (not_isSimpleHPolytope_iff_exists_isDegenerateVertex (friezeTengPolytope counterExWeights)).mpr
    ⟨counterExVertex, isDegenerateVertex_counterExVertex.2.2⟩

/-- The Frieze–Teng polytope `P_R(A)` for `A = (3, 3, 4, 2)` is a degenerate $\mathcal{H}$-polytope.
-/
theorem isDegenerateHPolytope_counterExWeights :
    IsDegenerateHPolytope (friezeTengPolytope counterExWeights) :=
  (isDegenerateHPolytope_iff_not_isSimpleHPolytope _).mpr not_isSimpleHPolytope_counterExWeights

/-- General existential refutation of Frieze and Teng's non-degeneracy claim: there exists a
strictly positive `Exact Partition` instance whose LP relaxation polytope `P_R` is not simple
(and hence degenerate). -/
theorem exists_pos_not_isSimpleHPolytope_friezeTengPolytope :
    ∃ (m : ℕ) (s : Fin (2 * m) → ℤ),
      0 < m ∧ (∀ i, 0 < s i) ∧ ¬ IsSimpleHPolytope (friezeTengPolytope s) :=
  ⟨2, counterExWeights, by omega, counterExWeights_pos, not_isSimpleHPolytope_counterExWeights⟩

/-- `P_R(A)` for `A = (3, 3, 4, 2)` is not a `GeomHPolytope.IsCompactSimpleHPolytope`. -/
theorem not_isCompactSimpleHPolytope_counterExWeights :
    ¬ (friezeTengPolytope counterExWeights).IsCompactSimpleHPolytope := by
  rw [isCompactSimpleHPolytope_iff_isSimpleHPolytope]
  exact fun h ↦ not_isSimpleHPolytope_counterExWeights h.2.2.2

/-- Exact active facet finset at `counterExVertex`: `{x₀ ≤ 1, x₁ ≤ 1, x₂ ≥ 0, K1, K2}`. -/
lemma activeFacets_counterExVertex :
    (friezeTengPolytope counterExWeights).activeFacets counterExVertex =
      {.boxUpper 0, .boxUpper 1, .boxLower 2, .knapsack1, .knapsack2} := by
  ext f
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases f with i | i | _ | _
  · rw [boxLower_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExVertex]
  · rw [boxUpper_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExVertex]
  · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
    simp [counterExVertex, counterExWeights_apply]
    norm_num
  · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExVertex]
    norm_num

/-! ### 2. The six adjacent vertices of `x*` in the 1-skeleton (`Figure \ref{fig:p1_full}`) -/

/-- Adjacent vertex `v₀ = (1, 0, 0, 73 / 78)` of `x*` in the 1-skeleton of `P_R(A)`. -/
@[expose]
noncomputable def counterExNeighborV0 : Fin 4 → ℝ := ![1, 0, 0, 73 / 78]

/-- Adjacent vertex `v₁ = (1, 0, 1 / 2, 98 / 195)` of `x*` in the 1-skeleton of `P_R(A)`. -/
@[expose]
noncomputable def counterExNeighborV1 : Fin 4 → ℝ := ![1, 0, 1 / 2, 98 / 195]

/-- Adjacent vertex `v₃ = (1, 1, 0, 0)` of `x*` in the 1-skeleton of `P_R(A)`. -/
@[expose]
noncomputable def counterExNeighborV3 : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Adjacent vertex `v₆ = (1, 1, 1 / 442, 0)` of `x*` in the 1-skeleton of `P_R(A)`. -/
@[expose]
noncomputable def counterExNeighborV6 : Fin 4 → ℝ := ![1, 1, 1 / 442, 0]

/-- Adjacent vertex `v₁₆ = (0, 1, 1 / 2, 98 / 195)` of `x*` in the 1-skeleton of `P_R(A)`. -/
@[expose]
noncomputable def counterExNeighborV16 : Fin 4 → ℝ := ![0, 1, 1 / 2, 98 / 195]

/-- Adjacent vertex `v₁₇ = (0, 1, 0, 73 / 78)` of `x*` in the 1-skeleton of `P_R(A)`. -/
@[expose]
noncomputable def counterExNeighborV17 : Fin 4 → ℝ := ![0, 1, 0, 73 / 78]

lemma mem_polytopeVertices_counterExNeighborV0 :
    counterExNeighborV0 ∈ polytopeVertices (friezeTengPolytope counterExWeights) := by
  rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [counterExNeighborV0]; norm_num, ?_, ?_⟩, ?_⟩
  · rw [sum_fin4_eq]; simp [counterExNeighborV0, counterExWeights_apply]; norm_num
  · rw [sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV0]; norm_num
  · intro w hw
    have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV0])
    have h1 := hw (.boxLower 1) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV0])
    have h2 := hw (.boxLower 2) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV0])
    have hk2 := hw .knapsack2 (by
      rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
      simp [counterExNeighborV0]; norm_num)
    rw [ft_dot_boxUpper] at h0
    rw [ft_dot_boxLower] at h1 h2
    rw [ft_dot_knapsack2, sum_fin4_eq] at hk2
    simp at h0 h1 h2 hk2
    ext i
    fin_cases i <;> (simp; linarith)

lemma mem_polytopeVertices_counterExNeighborV1 :
    counterExNeighborV1 ∈ polytopeVertices (friezeTengPolytope counterExWeights) := by
  rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [counterExNeighborV1] <;> norm_num, ?_, ?_⟩, ?_⟩
  · rw [sum_fin4_eq]; simp [counterExNeighborV1, counterExWeights_apply]; norm_num
  · rw [sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV1]; norm_num
  · intro w hw
    have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV1])
    have h1 := hw (.boxLower 1) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV1])
    have hk1 := hw .knapsack1 (by
      rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
      simp [counterExNeighborV1, counterExWeights_apply]; norm_num)
    have hk2 := hw .knapsack2 (by
      rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
      simp [counterExNeighborV1]; norm_num)
    rw [ft_dot_boxUpper] at h0
    rw [ft_dot_boxLower] at h1
    rw [ft_dot_knapsack1, sum_fin4_eq] at hk1
    rw [ft_dot_knapsack2, sum_fin4_eq] at hk2
    simp [counterExWeights_apply] at h0 h1 hk1 hk2
    ext i
    fin_cases i <;> (simp; linarith)

lemma mem_polytopeVertices_counterExNeighborV3 :
    counterExNeighborV3 ∈ polytopeVertices (friezeTengPolytope counterExWeights) := by
  rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [counterExNeighborV3], ?_, ?_⟩, ?_⟩
  · rw [sum_fin4_eq]; simp [counterExNeighborV3, counterExWeights_apply]; norm_num
  · rw [sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV3]; norm_num
  · intro w hw
    have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV3])
    have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV3])
    have h2 := hw (.boxLower 2) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV3])
    have h3 := hw (.boxLower 3) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV3])
    rw [ft_dot_boxUpper] at h0 h1
    rw [ft_dot_boxLower] at h2 h3
    ext i
    fin_cases i <;> (simp; linarith)

lemma mem_polytopeVertices_counterExNeighborV6 :
    counterExNeighborV6 ∈ polytopeVertices (friezeTengPolytope counterExWeights) := by
  rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [counterExNeighborV6]; norm_num, ?_, ?_⟩, ?_⟩
  · rw [sum_fin4_eq]; simp [counterExNeighborV6, counterExWeights_apply]; norm_num
  · rw [sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV6]; norm_num
  · intro w hw
    have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV6])
    have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV6])
    have h3 := hw (.boxLower 3) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV6])
    have hk1 := hw .knapsack1 (by
      rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
      simp [counterExNeighborV6, counterExWeights_apply]; norm_num)
    rw [ft_dot_boxUpper] at h0 h1
    rw [ft_dot_boxLower] at h3
    rw [ft_dot_knapsack1, sum_fin4_eq] at hk1
    simp [counterExWeights_apply] at h0 h1 h3 hk1
    ext i
    fin_cases i <;> (simp; linarith)

lemma mem_polytopeVertices_counterExNeighborV16 :
    counterExNeighborV16 ∈ polytopeVertices (friezeTengPolytope counterExWeights) := by
  rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [counterExNeighborV16] <;> norm_num, ?_, ?_⟩, ?_⟩
  · rw [sum_fin4_eq]; simp [counterExNeighborV16, counterExWeights_apply]; norm_num
  · rw [sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV16]; norm_num
  · intro w hw
    have h0 := hw (.boxLower 0) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV16])
    have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV16])
    have hk1 := hw .knapsack1 (by
      rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
      simp [counterExNeighborV16, counterExWeights_apply]; norm_num)
    have hk2 := hw .knapsack2 (by
      rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
      simp [counterExNeighborV16]; norm_num)
    rw [ft_dot_boxLower] at h0
    rw [ft_dot_boxUpper] at h1
    rw [ft_dot_knapsack1, sum_fin4_eq] at hk1
    rw [ft_dot_knapsack2, sum_fin4_eq] at hk2
    simp [counterExWeights_apply] at h0 h1 hk1 hk2
    ext i
    fin_cases i <;> (simp; linarith)

lemma mem_polytopeVertices_counterExNeighborV17 :
    counterExNeighborV17 ∈ polytopeVertices (friezeTengPolytope counterExWeights) := by
  rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [counterExNeighborV17]; norm_num, ?_, ?_⟩, ?_⟩
  · rw [sum_fin4_eq]; simp [counterExNeighborV17, counterExWeights_apply]; norm_num
  · rw [sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV17]; norm_num
  · intro w hw
    have h0 := hw (.boxLower 0) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV17])
    have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [counterExNeighborV17])
    have h2 := hw (.boxLower 2) (by rw [boxLower_mem_activeFacets_iff]; simp [counterExNeighborV17])
    have hk2 := hw .knapsack2 (by
      rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
      simp [counterExNeighborV17]; norm_num)
    rw [ft_dot_boxLower] at h0 h2
    rw [ft_dot_boxUpper] at h1
    rw [ft_dot_knapsack2, sum_fin4_eq] at hk2
    simp at h0 h1 h2 hk2
    ext i
    fin_cases i <;> (simp; linarith)

private lemma mem_faceSet_counterExVertex {σ : Finset (FriezeTengFacet 2)}
    (hσ : σ ⊆ {.boxUpper 0, .boxUpper 1, .boxLower 2, .knapsack1, .knapsack2}) :
    counterExVertex ∈ (friezeTengPolytope counterExWeights).faceSet σ :=
  (GeomHPolytope.subset_activeFacets_iff_mem_faceSet
    (mem_polytopeVertices_iff.mp isDegenerateVertex_counterExVertex.1.1).1).mp
    (activeFacets_counterExVertex ▸ hσ)

private lemma faceSet_eq_segment_of_mem {σ : Finset (FriezeTengFacet 2)} {v : Fin 4 → ℝ}
    (hxF : counterExVertex ∈ (friezeTengPolytope counterExWeights).faceSet σ)
    (hvF : v ∈ (friezeTengPolytope counterExWeights).faceSet σ)
    (hsub : ∀ y ∈ (friezeTengPolytope counterExWeights).carrier,
      (∀ f ∈ σ, (friezeTengPolytope counterExWeights).normal f ⬝ᵥ y =
        (friezeTengPolytope counterExWeights).bound f) →
      y ∈ segment ℝ counterExVertex v) :
    (friezeTengPolytope counterExWeights).faceSet σ = segment ℝ counterExVertex v := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_)
    (((friezeTengPolytope counterExWeights).convex_faceSet _).segment_subset hxF hvF)
  rw [GeomHPolytope.mem_faceSet_iff] at hy
  exact hsub y hy.1 hy.2

private lemma counterEx_boxUpper_eq {y : Fin 4 → ℝ} {i : Fin 4}
    (h : (friezeTengPolytope counterExWeights).normal (.boxUpper i) ⬝ᵥ y =
      (friezeTengPolytope counterExWeights).bound (.boxUpper i)) : y i = 1 := by
  rwa [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper] at h

private lemma counterEx_boxLower_eq {y : Fin 4 → ℝ} {i : Fin 4}
    (h : (friezeTengPolytope counterExWeights).normal (.boxLower i) ⬝ᵥ y =
      (friezeTengPolytope counterExWeights).bound (.boxLower i)) : y i = 0 := by
  rw [ft_dot_boxLower, friezeTengPolytope_bound_boxLower] at h
  linarith

private lemma counterEx_knapsack1_eq {y : Fin 4 → ℝ}
    (h : (friezeTengPolytope counterExWeights).normal .knapsack1 ⬝ᵥ y =
      (friezeTengPolytope counterExWeights).bound .knapsack1) :
    16 * y 0 + 16 * y 1 + 17 * y 2 + 15 * y 3 = 833 / 26 := by
  rw [ft_dot_knapsack1, friezeTengPolytope_bound_knapsack1, sum_fin4_eq] at h
  simp [counterExWeights_apply] at h
  linarith

private lemma counterEx_knapsack2_eq {y : Fin 4 → ℝ}
    (h : (friezeTengPolytope counterExWeights).normal .knapsack2 ⬝ᵥ y =
      (friezeTengPolytope counterExWeights).bound .knapsack2) :
    14 * y 0 + 14 * y 1 + 13 * y 2 + 15 * y 3 = 729 / 26 := by
  rw [ft_dot_knapsack2, friezeTengPolytope_bound_knapsack2,
    sum_complementWeight_counterExWeights, sum_fin4_eq] at h
  simp at h
  linarith

private lemma faceSet_eq_segment_v0 :
    (friezeTengPolytope counterExWeights).faceSet
        ({.boxUpper 0, .boxLower 2, .knapsack2} : Finset (FriezeTengFacet 2)) =
      segment ℝ counterExVertex counterExNeighborV0 := by
  have hvP : counterExNeighborV0 ∈ (friezeTengPolytope counterExWeights).carrier :=
    (mem_polytopeVertices_iff.mp mem_polytopeVertices_counterExNeighborV0).1
  have hvF : counterExNeighborV0 ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxUpper 0, .boxLower 2, .knapsack2} : Finset (FriezeTengFacet 2)) := by
    rw [GeomHPolytope.mem_faceSet_iff]
    refine ⟨hvP, fun f hf ↦ ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV0]
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [ft_dot_boxLower, friezeTengPolytope_bound_boxLower]; simp [counterExNeighborV0]
      · rw [Finset.mem_singleton] at hf; subst hf
        rw [ft_dot_knapsack2, friezeTengPolytope_bound_knapsack2,
          sum_complementWeight_counterExWeights, sum_fin4_eq]
        simp [counterExNeighborV0]; norm_num
  refine faceSet_eq_segment_of_mem (mem_faceSet_counterExVertex (by simp [Finset.subset_iff])) hvF
    fun y hyP hyf ↦ ?_
  have hbox := (mem_friezeTengPolytope_iff.mp hyP).1
  have hy0 := counterEx_boxUpper_eq (hyf (.boxUpper 0) (by simp))
  have hy2 := counterEx_boxLower_eq (hyf (.boxLower 2) (by simp))
  have hk2 := counterEx_knapsack2_eq (hyf .knapsack2 (by simp))
  refine ⟨y 1, 1 - y 1, (hbox 1).1, sub_nonneg.mpr (hbox 1).2, add_sub_cancel _ _, ?_⟩
  ext i
  fin_cases i <;>
    simp [counterExVertex, counterExNeighborV0] <;> linarith

private lemma faceSet_eq_segment_v17 :
    (friezeTengPolytope counterExWeights).faceSet
        ({.boxUpper 1, .boxLower 2, .knapsack2} : Finset (FriezeTengFacet 2)) =
      segment ℝ counterExVertex counterExNeighborV17 := by
  have hvP : counterExNeighborV17 ∈ (friezeTengPolytope counterExWeights).carrier :=
    (mem_polytopeVertices_iff.mp mem_polytopeVertices_counterExNeighborV17).1
  have hvF : counterExNeighborV17 ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxUpper 1, .boxLower 2, .knapsack2} : Finset (FriezeTengFacet 2)) := by
    rw [GeomHPolytope.mem_faceSet_iff]
    refine ⟨hvP, fun f hf ↦ ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV17]
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [ft_dot_boxLower, friezeTengPolytope_bound_boxLower]; simp [counterExNeighborV17]
      · rw [Finset.mem_singleton] at hf; subst hf
        rw [ft_dot_knapsack2, friezeTengPolytope_bound_knapsack2,
          sum_complementWeight_counterExWeights, sum_fin4_eq]
        simp [counterExNeighborV17]; norm_num
  refine faceSet_eq_segment_of_mem (mem_faceSet_counterExVertex (by simp [Finset.subset_iff])) hvF
    fun y hyP hyf ↦ ?_
  have hbox := (mem_friezeTengPolytope_iff.mp hyP).1
  have hy1 := counterEx_boxUpper_eq (hyf (.boxUpper 1) (by simp))
  have hy2 := counterEx_boxLower_eq (hyf (.boxLower 2) (by simp))
  have hk2 := counterEx_knapsack2_eq (hyf .knapsack2 (by simp))
  refine ⟨y 0, 1 - y 0, (hbox 0).1, sub_nonneg.mpr (hbox 0).2, add_sub_cancel _ _, ?_⟩
  ext i
  fin_cases i <;>
    simp [counterExVertex, counterExNeighborV17] <;> linarith

private lemma faceSet_eq_segment_v1 :
    (friezeTengPolytope counterExWeights).faceSet
        ({.boxUpper 0, .knapsack1, .knapsack2} : Finset (FriezeTengFacet 2)) =
      segment ℝ counterExVertex counterExNeighborV1 := by
  have hvP : counterExNeighborV1 ∈ (friezeTengPolytope counterExWeights).carrier :=
    (mem_polytopeVertices_iff.mp mem_polytopeVertices_counterExNeighborV1).1
  have hvF : counterExNeighborV1 ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxUpper 0, .knapsack1, .knapsack2} : Finset (FriezeTengFacet 2)) := by
    rw [GeomHPolytope.mem_faceSet_iff]
    refine ⟨hvP, fun f hf ↦ ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV1]
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [ft_dot_knapsack1, friezeTengPolytope_bound_knapsack1, sum_fin4_eq]
        simp [counterExNeighborV1, counterExWeights_apply]; norm_num
      · rw [Finset.mem_singleton] at hf; subst hf
        rw [ft_dot_knapsack2, friezeTengPolytope_bound_knapsack2,
          sum_complementWeight_counterExWeights, sum_fin4_eq]
        simp [counterExNeighborV1]; norm_num
  refine faceSet_eq_segment_of_mem (mem_faceSet_counterExVertex (by simp [Finset.subset_iff])) hvF
    fun y hyP hyf ↦ ?_
  have hbox := (mem_friezeTengPolytope_iff.mp hyP).1
  have hy0 := counterEx_boxUpper_eq (hyf (.boxUpper 0) (by simp))
  have hk1 := counterEx_knapsack1_eq (hyf .knapsack1 (by simp))
  have hk2 := counterEx_knapsack2_eq (hyf .knapsack2 (by simp))
  refine ⟨1 - 2 * y 2, 2 * y 2, by linarith [(hbox 1).1], by linarith [(hbox 2).1],
    sub_add_cancel _ _, ?_⟩
  ext i
  fin_cases i <;>
    simp [counterExVertex, counterExNeighborV1] <;> linarith

private lemma faceSet_eq_segment_v16 :
    (friezeTengPolytope counterExWeights).faceSet
        ({.boxUpper 1, .knapsack1, .knapsack2} : Finset (FriezeTengFacet 2)) =
      segment ℝ counterExVertex counterExNeighborV16 := by
  have hvP : counterExNeighborV16 ∈ (friezeTengPolytope counterExWeights).carrier :=
    (mem_polytopeVertices_iff.mp mem_polytopeVertices_counterExNeighborV16).1
  have hvF : counterExNeighborV16 ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxUpper 1, .knapsack1, .knapsack2} : Finset (FriezeTengFacet 2)) := by
    rw [GeomHPolytope.mem_faceSet_iff]
    refine ⟨hvP, fun f hf ↦ ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV16]
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [ft_dot_knapsack1, friezeTengPolytope_bound_knapsack1, sum_fin4_eq]
        simp [counterExNeighborV16, counterExWeights_apply]; norm_num
      · rw [Finset.mem_singleton] at hf; subst hf
        rw [ft_dot_knapsack2, friezeTengPolytope_bound_knapsack2,
          sum_complementWeight_counterExWeights, sum_fin4_eq]
        simp [counterExNeighborV16]; norm_num
  refine faceSet_eq_segment_of_mem (mem_faceSet_counterExVertex (by simp [Finset.subset_iff])) hvF
    fun y hyP hyf ↦ ?_
  have hbox := (mem_friezeTengPolytope_iff.mp hyP).1
  have hy1 := counterEx_boxUpper_eq (hyf (.boxUpper 1) (by simp))
  have hk1 := counterEx_knapsack1_eq (hyf .knapsack1 (by simp))
  have hk2 := counterEx_knapsack2_eq (hyf .knapsack2 (by simp))
  refine ⟨1 - 2 * y 2, 2 * y 2, by linarith [(hbox 0).1], by linarith [(hbox 2).1],
    sub_add_cancel _ _, ?_⟩
  ext i
  fin_cases i <;>
    simp [counterExVertex, counterExNeighborV16] <;> linarith

private lemma faceSet_eq_segment_v3 :
    (friezeTengPolytope counterExWeights).faceSet
        ({.boxUpper 0, .boxUpper 1, .boxLower 2} : Finset (FriezeTengFacet 2)) =
      segment ℝ counterExVertex counterExNeighborV3 := by
  have hvP : counterExNeighborV3 ∈ (friezeTengPolytope counterExWeights).carrier :=
    (mem_polytopeVertices_iff.mp mem_polytopeVertices_counterExNeighborV3).1
  have hvF : counterExNeighborV3 ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxUpper 0, .boxUpper 1, .boxLower 2} : Finset (FriezeTengFacet 2)) := by
    rw [GeomHPolytope.mem_faceSet_iff]
    refine ⟨hvP, fun f hf ↦ ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV3]
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV3]
      · rw [Finset.mem_singleton] at hf; subst hf
        rw [ft_dot_boxLower, friezeTengPolytope_bound_boxLower]; simp [counterExNeighborV3]
  refine faceSet_eq_segment_of_mem (mem_faceSet_counterExVertex (by simp [Finset.subset_iff])) hvF
    fun y hyP hyf ↦ ?_
  obtain ⟨hbox, hk1, _⟩ := mem_friezeTengPolytope_iff.mp hyP
  have hy0 := counterEx_boxUpper_eq (hyf (.boxUpper 0) (by simp))
  have hy1 := counterEx_boxUpper_eq (hyf (.boxUpper 1) (by simp))
  have hy2 := counterEx_boxLower_eq (hyf (.boxLower 2) (by simp))
  have hk1' : 16 * y 0 + 16 * y 1 + 17 * y 2 + 15 * y 3 ≤ 12 / 2 + 2 * 13 + 26⁻¹ := by
    rw [sum_fin4_eq] at hk1
    simpa [counterExWeights_apply] using hk1
  refine ⟨390 * y 3, 1 - 390 * y 3, by linarith [(hbox 3).1], by linarith,
    add_sub_cancel _ _, ?_⟩
  ext i
  fin_cases i <;>
    simp [counterExVertex, counterExNeighborV3] <;> linarith

private lemma faceSet_eq_segment_v6 :
    (friezeTengPolytope counterExWeights).faceSet
        ({.boxUpper 0, .boxUpper 1, .knapsack1} : Finset (FriezeTengFacet 2)) =
      segment ℝ counterExVertex counterExNeighborV6 := by
  have hvP : counterExNeighborV6 ∈ (friezeTengPolytope counterExWeights).carrier :=
    (mem_polytopeVertices_iff.mp mem_polytopeVertices_counterExNeighborV6).1
  have hvF : counterExNeighborV6 ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxUpper 0, .boxUpper 1, .knapsack1} : Finset (FriezeTengFacet 2)) := by
    rw [GeomHPolytope.mem_faceSet_iff]
    refine ⟨hvP, fun f hf ↦ ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV6]
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [ft_dot_boxUpper, friezeTengPolytope_bound_boxUpper]; simp [counterExNeighborV6]
      · rw [Finset.mem_singleton] at hf; subst hf
        rw [ft_dot_knapsack1, friezeTengPolytope_bound_knapsack1, sum_fin4_eq]
        simp [counterExNeighborV6, counterExWeights_apply]; norm_num
  refine faceSet_eq_segment_of_mem (mem_faceSet_counterExVertex (by simp [Finset.subset_iff])) hvF
    fun y hyP hyf ↦ ?_
  have hbox := (mem_friezeTengPolytope_iff.mp hyP).1
  have hy0 := counterEx_boxUpper_eq (hyf (.boxUpper 0) (by simp))
  have hy1 := counterEx_boxUpper_eq (hyf (.boxUpper 1) (by simp))
  have hk1 := counterEx_knapsack1_eq (hyf .knapsack1 (by simp))
  refine ⟨1 - 442 * y 2, 442 * y 2, by linarith [(hbox 3).1], by linarith [(hbox 2).1],
    sub_add_cancel _ _, ?_⟩
  ext i
  fin_cases i <;>
    simp [counterExVertex, counterExNeighborV6] <;> linarith

private lemma faceSet_collapsed_L2_K1 {y : Fin 4 → ℝ}
    (hy : y ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxLower 2, .knapsack1} : Finset (FriezeTengFacet 2))) :
    y = counterExVertex := by
  rw [GeomHPolytope.mem_faceSet_iff] at hy
  obtain ⟨hyP, hyf⟩ := hy
  obtain ⟨hbox, _, hk2⟩ := mem_friezeTengPolytope_iff.mp hyP
  have hy2 := counterEx_boxLower_eq (hyf (.boxLower 2) (by simp))
  have hk1 := counterEx_knapsack1_eq (hyf .knapsack1 (by simp))
  rw [sum_complementWeight_counterExWeights, sum_fin4_eq] at hk2
  simp at hk2
  have h0_le : y 0 ≤ 1 := (hbox 0).2
  have h1_le : y 1 ≤ 1 := (hbox 1).2
  ext i
  fin_cases i <;> simp [counterExVertex] <;> linarith

private lemma faceSet_collapsed_U0_U1_K2 {y : Fin 4 → ℝ}
    (hy : y ∈ (friezeTengPolytope counterExWeights).faceSet
      ({.boxUpper 0, .boxUpper 1, .knapsack2} : Finset (FriezeTengFacet 2))) :
    y = counterExVertex := by
  rw [GeomHPolytope.mem_faceSet_iff] at hy
  obtain ⟨hyP, hyf⟩ := hy
  obtain ⟨hbox, hk1, _⟩ := mem_friezeTengPolytope_iff.mp hyP
  have hy0 := counterEx_boxUpper_eq (hyf (.boxUpper 0) (by simp))
  have hy1 := counterEx_boxUpper_eq (hyf (.boxUpper 1) (by simp))
  have hk2 := counterEx_knapsack2_eq (hyf .knapsack2 (by simp))
  rw [sum_fin4_eq] at hk1
  simp [counterExWeights_apply] at hk1
  have h2_ge : 0 ≤ y 2 := (hbox 2).1
  ext i
  fin_cases i <;> simp [counterExVertex] <;> linarith

private lemma eq_of_segment_eq_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x u v : E} (hux : u ≠ x) (hseg : segment ℝ x u = segment ℝ x v) : u = v := by
  have hu_mem : u ∈ segment ℝ x v := hseg ▸ right_mem_segment ℝ x u
  have hv_mem : v ∈ segment ℝ x u := hseg.symm ▸ right_mem_segment ℝ x v
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, huv⟩ := hu_mem
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hvu⟩ := hv_mem
  have huv_sub : u - x = b₁ • (v - x) := by
    rw [← huv, show a₁ = 1 - b₁ by linarith, sub_smul, one_smul, smul_sub]
    abel
  have hvu_sub : v - x = b₂ • (u - x) := by
    rw [← hvu, show a₂ = 1 - b₂ by linarith, sub_smul, one_smul, smul_sub]
    abel
  have hmul_sub : (1 - b₁ * b₂) • (u - x) = 0 := by
    rw [sub_smul, one_smul, mul_smul, ← hvu_sub, ← huv_sub, sub_self]
  have hux0 : u - x ≠ 0 := sub_ne_zero.mpr hux
  have h1 : 1 - b₁ * b₂ = 0 := (smul_eq_zero.mp hmul_sub).resolve_right hux0
  have hb1_le : b₁ ≤ 1 := by linarith
  have hb2_le : b₂ ≤ 1 := by linarith
  have hb1_eq : b₁ = 1 := by nlinarith
  rw [hb1_eq, one_smul] at huv_sub
  exact sub_left_inj.mp huv_sub

private lemma not_faceSet_eq_segment_of_two_mem {F : Type*} {d : ℕ} {P : GeomHPolytope F d}
    {σ : Finset F} {x u w₁ w₂ : Fin d → ℝ}
    (hw₁ : w₁ ∈ P.faceSet σ) (hw₂ : w₂ ∈ P.faceSet σ)
    (hnc : ∀ t₁ t₂ : ℝ, w₁ - x = t₁ • (u - x) → w₂ - x = t₂ • (u - x) → False) :
    P.faceSet σ ≠ segment ℝ x u := by
  intro hseg
  have hs₁ : w₁ ∈ segment ℝ x u := hseg ▸ hw₁
  have hs₂ : w₂ ∈ segment ℝ x u := hseg ▸ hw₂
  obtain ⟨a₁, t₁, _, _, hab₁, hw₁_eq⟩ := hs₁
  obtain ⟨a₂, t₂, _, _, hab₂, hw₂_eq⟩ := hs₂
  have h1 : w₁ - x = t₁ • (u - x) := by
    rw [← hw₁_eq, show a₁ = 1 - t₁ by linarith, sub_smul, one_smul, smul_sub]
    abel
  have h2 : w₂ - x = t₂ • (u - x) := by
    rw [← hw₂_eq, show a₂ = 1 - t₂ by linarith, sub_smul, one_smul, smul_sub]
    abel
  exact hnc t₁ t₂ h1 h2

private lemma not_collinear_2d {x u w₁ w₂ : Fin 4 → ℝ} (i j : Fin 4)
    (hdet : (w₁ i - x i) * (w₂ j - x j) ≠ (w₂ i - x i) * (w₁ j - x j))
    (t₁ t₂ : ℝ) (h1 : w₁ - x = t₁ • (u - x)) (h2 : w₂ - x = t₂ • (u - x)) : False := by
  have h1i := congr_fun h1 i; have h1j := congr_fun h1 j
  have h2i := congr_fun h2 i; have h2j := congr_fun h2 j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1i h1j h2i h2j
  apply hdet
  rw [h1i, h1j, h2i, h2j]
  ring

private lemma activeFacets_inter_v0 :
    (friezeTengPolytope counterExWeights).activeFacets counterExVertex ∩
        (friezeTengPolytope counterExWeights).activeFacets counterExNeighborV0 =
      {.boxUpper 0, .boxLower 2, .knapsack2} := by
  rw [activeFacets_counterExVertex]
  ext f
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  rcases f with i | i | _ | _
  · rw [boxLower_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV0]
  · rw [boxUpper_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV0]
  · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
    simp [counterExNeighborV0, counterExWeights_apply]
    norm_num
  · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV0]
    norm_num

private lemma activeFacets_inter_v1 :
    (friezeTengPolytope counterExWeights).activeFacets counterExVertex ∩
        (friezeTengPolytope counterExWeights).activeFacets counterExNeighborV1 =
      {.boxUpper 0, .knapsack1, .knapsack2} := by
  rw [activeFacets_counterExVertex]
  ext f
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  rcases f with i | i | _ | _
  · rw [boxLower_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV1]
  · rw [boxUpper_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV1]
  · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
    simp [counterExNeighborV1, counterExWeights_apply]
    norm_num
  · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV1]
    norm_num

private lemma activeFacets_inter_v3 :
    (friezeTengPolytope counterExWeights).activeFacets counterExVertex ∩
        (friezeTengPolytope counterExWeights).activeFacets counterExNeighborV3 =
      {.boxUpper 0, .boxUpper 1, .boxLower 2} := by
  rw [activeFacets_counterExVertex]
  ext f
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  rcases f with i | i | _ | _
  · rw [boxLower_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV3]
  · rw [boxUpper_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV3]
  · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
    simp [counterExNeighborV3, counterExWeights_apply]
    norm_num
  · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV3]
    norm_num

private lemma activeFacets_inter_v6 :
    (friezeTengPolytope counterExWeights).activeFacets counterExVertex ∩
        (friezeTengPolytope counterExWeights).activeFacets counterExNeighborV6 =
      {.boxUpper 0, .boxUpper 1, .knapsack1} := by
  rw [activeFacets_counterExVertex]
  ext f
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  rcases f with i | i | _ | _
  · rw [boxLower_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV6]
  · rw [boxUpper_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV6]
  · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
    simp [counterExNeighborV6, counterExWeights_apply]
    norm_num
  · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV6]
    norm_num

private lemma activeFacets_inter_v16 :
    (friezeTengPolytope counterExWeights).activeFacets counterExVertex ∩
        (friezeTengPolytope counterExWeights).activeFacets counterExNeighborV16 =
      {.boxUpper 1, .knapsack1, .knapsack2} := by
  rw [activeFacets_counterExVertex]
  ext f
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  rcases f with i | i | _ | _
  · rw [boxLower_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV16]
  · rw [boxUpper_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV16]
  · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
    simp [counterExNeighborV16, counterExWeights_apply]
    norm_num
  · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV16]
    norm_num

private lemma activeFacets_inter_v17 :
    (friezeTengPolytope counterExWeights).activeFacets counterExVertex ∩
        (friezeTengPolytope counterExWeights).activeFacets counterExNeighborV17 =
      {.boxUpper 1, .boxLower 2, .knapsack2} := by
  rw [activeFacets_counterExVertex]
  ext f
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  rcases f with i | i | _ | _
  · rw [boxLower_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV17]
  · rw [boxUpper_mem_activeFacets_iff]
    fin_cases i <;> simp [counterExNeighborV17]
  · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
    simp [counterExNeighborV17, counterExWeights_apply]
    norm_num
  · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_counterExWeights, sum_fin4_eq]
    simp [counterExNeighborV17]
    norm_num

private lemma subset_five_cases {α : Type*} [DecidableEq α] {a b c d e : α}
    {σ : Finset α} (hσ : σ ⊆ {a, b, c, d, e}) :
    ({c, d} ⊆ σ) ∨ ({a, b, e} ⊆ σ) ∨
    σ = {a, c, e} ∨ σ = {a, d, e} ∨ σ = {a, b, c} ∨
    σ = {a, b, d} ∨ σ = {b, d, e} ∨ σ = {b, c, e} ∨
    σ ⊆ {a, b} ∨ σ ⊆ {a, c} ∨ σ ⊆ {a, d} ∨ σ ⊆ {a, e} ∨
    σ ⊆ {b, c} ∨ σ ⊆ {b, d} ∨ σ ⊆ {b, e} ∨ σ ⊆ {c, e} ∨ σ ⊆ {d, e} := by
  have hmem : ∀ x ∈ σ, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := fun x hx ↦ by
    have := hσ hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  by_cases hcd : c ∈ σ ∧ d ∈ σ
  · exact Or.inl (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto)
  by_cases habe : a ∈ σ ∧ b ∈ σ ∧ e ∈ σ
  · exact Or.inr (Or.inl (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> tauto))
  by_cases hc : c ∈ σ
  · have hd : d ∉ σ := fun h ↦ hcd ⟨hc, h⟩
    by_cases he : e ∈ σ
    · have hab : ¬ (a ∈ σ ∧ b ∈ σ) := fun h ↦ habe ⟨h.1, h.2, he⟩
      by_cases ha : a ∈ σ
      · have hb : b ∉ σ := fun h ↦ hab ⟨ha, h⟩
        refine Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_))))
        · rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      · by_cases hb : b ∈ σ
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)))))))))
          · rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl fun x hx ↦ ?_)))))))))))))))
          rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
    · by_cases ha : a ∈ σ
      · by_cases hb : b ∈ σ
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_))))))
          · rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl fun x hx ↦ ?_)))))))))
          rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x hx ↦ ?_))))))))))))
        rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · by_cases hd : d ∈ σ
    · by_cases he : e ∈ σ
      · have hab : ¬ (a ∈ σ ∧ b ∈ σ) := fun h ↦ habe ⟨h.1, h.2, he⟩
        by_cases ha : a ∈ σ
        · have hb : b ∉ σ := fun h ↦ hab ⟨ha, h⟩
          refine Or.inr (Or.inr (Or.inr (Or.inl
            (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)))))
          · rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        · by_cases hb : b ∈ σ
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_))))))))
            · rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                fun x hx ↦ ?_)))))))))))))))
            rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
      · by_cases ha : a ∈ σ
        · by_cases hb : b ∈ σ
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)))))))
            · rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl fun x hx ↦ ?_))))))))))
            rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x hx ↦ ?_)))))))))))))
          rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
    · by_cases ha : a ∈ σ
      · by_cases hb : b ∈ σ
        · have he : e ∉ σ := fun h ↦ habe ⟨ha, hb, h⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl fun x hx ↦ ?_))))))))
          rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl fun x hx ↦ ?_)))))))))))
          rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x hx ↦ ?_))))))))))))))
        rcases hmem x hx with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma mem_faceSet_of_segment_eq {P : GeomHPolytope (FriezeTengFacet 2) 4}
    {σ₁ σ₂ : Finset (FriezeTengFacet 2)} {x w : Fin 4 → ℝ}
    (hsub : σ₁ ⊆ σ₂) (hseg : P.faceSet σ₂ = segment ℝ x w) :
    w ∈ P.faceSet σ₁ :=
  P.faceSet_anti hsub (hseg ▸ right_mem_segment ℝ x w)

/-- Exact characterization of adjacency to `x* = (1, 1, 0, 1 / 390)` in the 1-skeleton of
`P_R(A)` for `A = {3, 3, 4, 2}`: `u` is adjacent to `x*` if and only if `u` is one of the
six vertices `v₀, v₁, v₃, v₆, v₁₆, v₁₇`. -/
theorem counterEx_skeletonAdj_iff (u : Fin 4 → ℝ) :
    skeletonAdj (friezeTengPolytope counterExWeights) counterExVertex u ↔
      u = counterExNeighborV0 ∨ u = counterExNeighborV1 ∨ u = counterExNeighborV3 ∨
      u = counterExNeighborV6 ∨ u = counterExNeighborV16 ∨ u = counterExNeighborV17 := by
  have hx_vert : counterExVertex ∈ polytopeVertices (friezeTengPolytope counterExWeights) :=
    isDegenerateVertex_counterExVertex.1.1
  constructor
  · intro hadj
    rw [skeletonAdj_iff_faceSet_eq_segment] at hadj
    obtain ⟨_, _, hxu, hseg⟩ := hadj
    have hux : u ≠ counterExVertex := hxu.symm
    let σ := (friezeTengPolytope counterExWeights).activeFacets counterExVertex ∩
      (friezeTengPolytope counterExWeights).activeFacets u
    change (friezeTengPolytope counterExWeights).faceSet σ = segment ℝ counterExVertex u at hseg
    have hu_mem_face : u ∈ (friezeTengPolytope counterExWeights).faceSet σ :=
      hseg ▸ right_mem_segment ℝ counterExVertex u
    have hσ_sub : σ ⊆
        ({.boxUpper 0, .boxUpper 1, .boxLower 2, .knapsack1, .knapsack2} :
          Finset (FriezeTengFacet 2)) := by
      rw [← activeFacets_counterExVertex]
      exact Finset.inter_subset_left
    rcases subset_five_cases hσ_sub with
      hsub | hsub | hσeq | hσeq | hσeq | hσeq | hσeq | hσeq |
      hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub
    · exact absurd (faceSet_collapsed_L2_K1
        ((friezeTengPolytope counterExWeights).faceSet_anti hsub hu_mem_face)) hux
    · exact absurd (faceSet_collapsed_U0_U1_K2
        ((friezeTengPolytope counterExWeights).faceSet_anti hsub hu_mem_face)) hux
    · rw [hσeq] at hseg
      exact Or.inl (eq_of_segment_eq_left hux (hseg.symm.trans faceSet_eq_segment_v0))
    · rw [hσeq] at hseg
      exact Or.inr (Or.inl (eq_of_segment_eq_left hux (hseg.symm.trans faceSet_eq_segment_v1)))
    · rw [hσeq] at hseg
      exact Or.inr (Or.inr (Or.inl
        (eq_of_segment_eq_left hux (hseg.symm.trans faceSet_eq_segment_v3))))
    · rw [hσeq] at hseg
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (eq_of_segment_eq_left hux (hseg.symm.trans faceSet_eq_segment_v6)))))
    · rw [hσeq] at hseg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_of_segment_eq_left hux (hseg.symm.trans faceSet_eq_segment_v16))))))
    · rw [hσeq] at hseg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (eq_of_segment_eq_left hux (hseg.symm.trans faceSet_eq_segment_v17))))))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v3)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v6)
        (not_collinear_2d 2 3 (by
          simp [counterExVertex, counterExNeighborV3, counterExNeighborV6])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v3)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v0)
        (not_collinear_2d 1 3 (by
          simp [counterExVertex, counterExNeighborV3, counterExNeighborV0])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v6)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v1)
        (not_collinear_2d 1 2 (by
          simp [counterExVertex, counterExNeighborV6, counterExNeighborV1])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v0)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v1)
        (not_collinear_2d 1 2 (by
          simp [counterExVertex, counterExNeighborV0, counterExNeighborV1])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v3)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v17)
        (not_collinear_2d 0 3 (by
          simp [counterExVertex, counterExNeighborV3, counterExNeighborV17])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v6)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v16)
        (not_collinear_2d 0 2 (by
          simp [counterExVertex, counterExNeighborV6, counterExNeighborV16])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v17)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v16)
        (not_collinear_2d 0 2 (by
          simp [counterExVertex, counterExNeighborV17, counterExNeighborV16])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v0)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v17)
        (not_collinear_2d 0 1 (by
          simp [counterExVertex, counterExNeighborV0, counterExNeighborV17])))
    · refine absurd hseg (not_faceSet_eq_segment_of_two_mem
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v1)
        (mem_faceSet_of_segment_eq (Finset.Subset.trans hsub (by simp)) faceSet_eq_segment_v16)
        (not_collinear_2d 0 1 (by
          simp [counterExVertex, counterExNeighborV1, counterExNeighborV16])))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [skeletonAdj_iff_faceSet_eq_segment]
      refine ⟨hx_vert, mem_polytopeVertices_counterExNeighborV0, fun h ↦ ?_,
        by rw [activeFacets_inter_v0, faceSet_eq_segment_v0]⟩
      have h1 := congr_fun h 1
      simp [counterExVertex, counterExNeighborV0] at h1
    · rw [skeletonAdj_iff_faceSet_eq_segment]
      refine ⟨hx_vert, mem_polytopeVertices_counterExNeighborV1, fun h ↦ ?_,
        by rw [activeFacets_inter_v1, faceSet_eq_segment_v1]⟩
      have h1 := congr_fun h 1
      simp [counterExVertex, counterExNeighborV1] at h1
    · rw [skeletonAdj_iff_faceSet_eq_segment]
      refine ⟨hx_vert, mem_polytopeVertices_counterExNeighborV3, fun h ↦ ?_,
        by rw [activeFacets_inter_v3, faceSet_eq_segment_v3]⟩
      have h3 := congr_fun h 3
      simp [counterExVertex, counterExNeighborV3] at h3
    · rw [skeletonAdj_iff_faceSet_eq_segment]
      refine ⟨hx_vert, mem_polytopeVertices_counterExNeighborV6, fun h ↦ ?_,
        by rw [activeFacets_inter_v6, faceSet_eq_segment_v6]⟩
      have h2 := congr_fun h 2
      simp [counterExVertex, counterExNeighborV6] at h2
    · rw [skeletonAdj_iff_faceSet_eq_segment]
      refine ⟨hx_vert, mem_polytopeVertices_counterExNeighborV16, fun h ↦ ?_,
        by rw [activeFacets_inter_v16, faceSet_eq_segment_v16]⟩
      have h0 := congr_fun h 0
      simp [counterExVertex, counterExNeighborV16] at h0
    · rw [skeletonAdj_iff_faceSet_eq_segment]
      refine ⟨hx_vert, mem_polytopeVertices_counterExNeighborV17, fun h ↦ ?_,
        by rw [activeFacets_inter_v17, faceSet_eq_segment_v17]⟩
      have h0 := congr_fun h 0
      simp [counterExVertex, counterExNeighborV17] at h0

/-- The six-element finset of vertices adjacent to `counterExVertex` in `skeletonGraph`. -/
@[expose]
noncomputable def counterExNeighborFinset :
    Finset (polytopeVertices (friezeTengPolytope counterExWeights)) :=
  { ⟨counterExNeighborV0, mem_polytopeVertices_counterExNeighborV0⟩,
    ⟨counterExNeighborV1, mem_polytopeVertices_counterExNeighborV1⟩,
    ⟨counterExNeighborV3, mem_polytopeVertices_counterExNeighborV3⟩,
    ⟨counterExNeighborV6, mem_polytopeVertices_counterExNeighborV6⟩,
    ⟨counterExNeighborV16, mem_polytopeVertices_counterExNeighborV16⟩,
    ⟨counterExNeighborV17, mem_polytopeVertices_counterExNeighborV17⟩ }

lemma mem_counterExNeighborFinset_iff
    (u : polytopeVertices (friezeTengPolytope counterExWeights)) :
    u ∈ counterExNeighborFinset ↔
      (skeletonGraph (friezeTengPolytope counterExWeights)).Adj
        ⟨counterExVertex, isDegenerateVertex_counterExVertex.1.1⟩ u := by
  rw [skeletonGraph_adj, counterEx_skeletonAdj_iff]
  simp [counterExNeighborFinset, Subtype.ext_iff, or_comm, or_left_comm]

/-- The degenerate vertex `x* = (1, 1, 0, 1 / 390)` has degree `6` (rather than `4`) in the
1-skeleton of `P_R(A)` for `A = {3, 3, 4, 2}`. -/
theorem counterEx_degree_eq_six :
    (skeletonGraph (friezeTengPolytope counterExWeights)).degree
        ⟨counterExVertex, isDegenerateVertex_counterExVertex.1.1⟩ = 6 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_of_finset' counterExNeighborFinset fun u ↦ mem_counterExNeighborFinset_iff u]
  have h01 : counterExNeighborV0 ≠ counterExNeighborV1 := fun h ↦ by
    have := congr_fun h 2; simp [counterExNeighborV0, counterExNeighborV1] at this
  have h03 : counterExNeighborV0 ≠ counterExNeighborV3 := fun h ↦ by
    have := congr_fun h 1; simp [counterExNeighborV0, counterExNeighborV3] at this
  have h06 : counterExNeighborV0 ≠ counterExNeighborV6 := fun h ↦ by
    have := congr_fun h 1; simp [counterExNeighborV0, counterExNeighborV6] at this
  have h016 : counterExNeighborV0 ≠ counterExNeighborV16 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV0, counterExNeighborV16] at this
  have h017 : counterExNeighborV0 ≠ counterExNeighborV17 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV0, counterExNeighborV17] at this
  have h13 : counterExNeighborV1 ≠ counterExNeighborV3 := fun h ↦ by
    have := congr_fun h 1; simp [counterExNeighborV1, counterExNeighborV3] at this
  have h16 : counterExNeighborV1 ≠ counterExNeighborV6 := fun h ↦ by
    have := congr_fun h 1; simp [counterExNeighborV1, counterExNeighborV6] at this
  have h116 : counterExNeighborV1 ≠ counterExNeighborV16 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV1, counterExNeighborV16] at this
  have h117 : counterExNeighborV1 ≠ counterExNeighborV17 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV1, counterExNeighborV17] at this
  have h36 : counterExNeighborV3 ≠ counterExNeighborV6 := fun h ↦ by
    have := congr_fun h 2; simp [counterExNeighborV3, counterExNeighborV6] at this
  have h316 : counterExNeighborV3 ≠ counterExNeighborV16 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV3, counterExNeighborV16] at this
  have h317 : counterExNeighborV3 ≠ counterExNeighborV17 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV3, counterExNeighborV17] at this
  have h616 : counterExNeighborV6 ≠ counterExNeighborV16 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV6, counterExNeighborV16] at this
  have h617 : counterExNeighborV6 ≠ counterExNeighborV17 := fun h ↦ by
    have := congr_fun h 0; simp [counterExNeighborV6, counterExNeighborV17] at this
  have h1617 : counterExNeighborV16 ≠ counterExNeighborV17 := fun h ↦ by
    have := congr_fun h 2; simp [counterExNeighborV16, counterExNeighborV17] at this
  rw [counterExNeighborFinset,
    Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h01, h03, h06, h016, h017]),
    Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h13, h16, h116, h117]),
    Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h36, h316, h317]),
    Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h616, h617]),
    Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h1617]),
    Finset.card_singleton]

/-! ### 3. Shifted non-degenerate instance $A' = \{2, 2, 3, 1\}$ (`Figure \ref{fig:p2_full}`) -/

/-- Shifted `Exact Partition` instance `A' = (2, 2, 3, 1)` obtained by subtracting `1` from
each element of `A = (3, 3, 4, 2)`. -/
@[expose]
def shiftedWeights : Fin (2 * 2) → ℤ := ![2, 2, 3, 1]

private lemma shiftedWeights_apply (i : Fin 4) : shiftedWeights i = ![2, 2, 3, 1] i := rfl

lemma shiftedWeights_pos : ∀ i, 0 < shiftedWeights i := by
  intro i
  fin_cases i <;> decide

lemma counterExWeights_eq_shiftedWeights_add_one :
    counterExWeights = fun i ↦ shiftedWeights i + 1 := by
  ext i
  fin_cases i <;> decide

@[simp]
lemma instanceTotal_shiftedWeights : instanceTotal shiftedWeights = 8 := by
  rw [instanceTotal_def]
  decide

@[simp]
lemma instanceMax_shiftedWeights : instanceMax shiftedWeights = 3 := by
  decide

@[simp]
lemma bigM_shiftedWeights : bigM shiftedWeights = 9 := by
  rw [bigM_def, instanceTotal_shiftedWeights]
  norm_num

@[simp]
lemma complementWeight_shiftedWeights (i : Fin 4) :
    complementWeight shiftedWeights i = ![1, 1, 0, 2] i := by
  fin_cases i <;> decide

private lemma sum_complementWeight_shiftedWeights :
    (∑ i : Fin 4, complementWeight shiftedWeights i) = 4 := by
  decide

@[simp]
lemma epsParam_shiftedWeights : epsParam shiftedWeights = (1 : ℝ) / 18 := by
  rw [epsParam_def, bigM_shiftedWeights]
  norm_num

/-- `A' = {2, 2, 3, 1}` preserves the exact partition `{0, 1}` (`{2, 2}` vs `{3, 1}`) and has
odd maximum weight `s'_max = 3`, so its polytope `P_R(A')` is simple. -/
theorem hasExactPartition_shiftedWeights : HasExactPartition shiftedWeights := by
  have h := hasExactPartition_counterExWeights
  rw [counterExWeights_eq_shiftedWeights_add_one, hasExactPartition_add_one] at h
  exact h

/-- The shifted instance `A' = {2, 2, 3, 1}` has odd `s'_max = 3`, so its Frieze–Teng polytope
`P_R(A')` is simple. -/
theorem isSimpleHPolytope_shiftedWeights :
    IsSimpleHPolytope (friezeTengPolytope shiftedWeights) :=
  isSimpleHPolytope_of_no_half_max (fun i ↦ (shiftedWeights_pos i).le) (by decide)

/-- Cluster vertex `v₃ = (1, 1, 0, 0)` of `P_R(A')`. -/
@[expose]
noncomputable def shiftedVertexV3 : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Cluster vertex `v₆ = (1, 1, 1 / 216, 0)` of `P_R(A')`. -/
@[expose]
noncomputable def shiftedVertexV6 : Fin 4 → ℝ := ![1, 1, 1 / 216, 0]

/-- Cluster vertex `v₇ = (1, 1, 1 / 756, 1 / 252)` of `P_R(A')`. -/
@[expose]
noncomputable def shiftedVertexV7 : Fin 4 → ℝ := ![1, 1, 1 / 756, 1 / 252]

/-- Cluster vertex `v₈ = (1, 1, 0, 1 / 198)` of `P_R(A')`. -/
@[expose]
noncomputable def shiftedVertexV8 : Fin 4 → ℝ := ![1, 1, 0, 1 / 198]

lemma mem_polytopeVertices_shiftedVertexV7 :
    shiftedVertexV7 ∈ polytopeVertices (friezeTengPolytope shiftedWeights) := by
  rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [shiftedVertexV7] <;> norm_num, ?_, ?_⟩, ?_⟩
  · rw [sum_fin4_eq]; simp [shiftedVertexV7, shiftedWeights_apply]; norm_num
  · rw [sum_complementWeight_shiftedWeights, sum_fin4_eq]; simp [shiftedVertexV7]; norm_num
  · intro w hw
    have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV7])
    have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV7])
    have hk1 := hw .knapsack1 (by
      rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
      simp [shiftedVertexV7, shiftedWeights_apply]; norm_num)
    have hk2 := hw .knapsack2 (by
      rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_shiftedWeights, sum_fin4_eq]
      simp [shiftedVertexV7]; norm_num)
    simp only [ft_dot_boxUpper, ft_dot_knapsack1, ft_dot_knapsack2, sum_fin4_eq,
      shiftedWeights_apply, complementWeight_shiftedWeights, bigM_shiftedWeights] at h0 h1 hk1 hk2
    simp at h0 h1 hk1 hk2
    ext i
    fin_cases i <;> (simp; linarith)

/-- Vertex-class memberships of the four resolved cluster vertices `v₃ ∈ V₀`, `v₆ ∈ V₁`,
`v₇ ∈ V₂`, and `v₈ ∈ V₁` of `P_R(A')`. -/
theorem shiftedVertex_cluster_memberships :
    shiftedVertexV3 ∈ vertexClass0 shiftedWeights ∧
      shiftedVertexV6 ∈ vertexClass1 shiftedWeights ∧
      shiftedVertexV7 ∈ vertexClass2 shiftedWeights ∧
      shiftedVertexV8 ∈ vertexClass1 shiftedWeights := by
  have hv3 : shiftedVertexV3 ∈ polytopeVertices (friezeTengPolytope shiftedWeights) := by
    rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [shiftedVertexV3], ?_, ?_⟩, ?_⟩
    · rw [sum_fin4_eq]; simp [shiftedVertexV3, shiftedWeights_apply]; norm_num
    · rw [sum_complementWeight_shiftedWeights, sum_fin4_eq]; simp [shiftedVertexV3]; norm_num
    · intro w hw
      have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV3])
      have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV3])
      have h2 := hw (.boxLower 2) (by rw [boxLower_mem_activeFacets_iff]; simp [shiftedVertexV3])
      have h3 := hw (.boxLower 3) (by rw [boxLower_mem_activeFacets_iff]; simp [shiftedVertexV3])
      simp only [ft_dot_boxUpper, ft_dot_boxLower] at h0 h1 h2 h3
      ext i; fin_cases i <;> (simp; linarith)
  have hv6 : shiftedVertexV6 ∈ polytopeVertices (friezeTengPolytope shiftedWeights) := by
    rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [shiftedVertexV6]; norm_num, ?_, ?_⟩, ?_⟩
    · rw [sum_fin4_eq]; simp [shiftedVertexV6, shiftedWeights_apply]; norm_num
    · rw [sum_complementWeight_shiftedWeights, sum_fin4_eq]; simp [shiftedVertexV6]; norm_num
    · intro w hw
      have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV6])
      have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV6])
      have h3 := hw (.boxLower 3) (by rw [boxLower_mem_activeFacets_iff]; simp [shiftedVertexV6])
      have hk1 := hw .knapsack1 (by
        rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
        simp [shiftedVertexV6, shiftedWeights_apply]; norm_num)
      simp only [ft_dot_boxUpper, ft_dot_boxLower, ft_dot_knapsack1, sum_fin4_eq,
        shiftedWeights_apply, bigM_shiftedWeights] at h0 h1 h3 hk1
      simp at h0 h1 h3 hk1
      ext i; fin_cases i <;> (simp; linarith)
  have hv8 : shiftedVertexV8 ∈ polytopeVertices (friezeTengPolytope shiftedWeights) := by
    rw [mem_polytopeVertices_iff, mem_friezeTengPolytope_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [shiftedVertexV8]; norm_num, ?_, ?_⟩, ?_⟩
    · rw [sum_fin4_eq]; simp [shiftedVertexV8, shiftedWeights_apply]; norm_num
    · rw [sum_complementWeight_shiftedWeights, sum_fin4_eq]; simp [shiftedVertexV8]; norm_num
    · intro w hw
      have h0 := hw (.boxUpper 0) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV8])
      have h1 := hw (.boxUpper 1) (by rw [boxUpper_mem_activeFacets_iff]; simp [shiftedVertexV8])
      have h2 := hw (.boxLower 2) (by rw [boxLower_mem_activeFacets_iff]; simp [shiftedVertexV8])
      have hk2 := hw .knapsack2 (by
        rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_shiftedWeights, sum_fin4_eq]
        simp [shiftedVertexV8]; norm_num)
      simp only [ft_dot_boxUpper, ft_dot_boxLower, ft_dot_knapsack2, sum_fin4_eq,
        complementWeight_shiftedWeights, bigM_shiftedWeights] at h0 h1 h2 hk2
      simp at h0 h1 h2 hk2
      ext i; fin_cases i <;> (simp; linarith)
  refine ⟨⟨hv3, ?_⟩, ⟨hv6, ?_⟩, ⟨mem_polytopeVertices_shiftedVertexV7, ?_⟩, ⟨hv8, ?_⟩⟩
  · have h1 : oneSupport (m := 2) shiftedVertexV3 = {0, 1} := by
      ext i; rw [mem_oneSupport_iff]; fin_cases i <;> simp [shiftedVertexV3]
    have h0 : zeroSupport (m := 2) shiftedVertexV3 = {2, 3} := by
      ext i; rw [mem_zeroSupport_iff]; fin_cases i <;> simp [shiftedVertexV3]
    rw [h1, h0]
    decide
  · have h1 : oneSupport (m := 2) shiftedVertexV6 = {0, 1} := by
      ext i; rw [mem_oneSupport_iff]; fin_cases i <;> simp [shiftedVertexV6]
    have h0 : zeroSupport (m := 2) shiftedVertexV6 = {3} := by
      ext i; rw [mem_zeroSupport_iff]; fin_cases i <;> simp [shiftedVertexV6]
    rw [h1, h0]
    decide
  · have h1 : oneSupport (m := 2) shiftedVertexV7 = {0, 1} := by
      ext i; rw [mem_oneSupport_iff]; fin_cases i <;> simp [shiftedVertexV7]
    have h0 : zeroSupport (m := 2) shiftedVertexV7 = ∅ := by
      ext i; rw [mem_zeroSupport_iff]; fin_cases i <;> simp [shiftedVertexV7]
    rw [h1, h0]
    decide
  · have h1 : oneSupport (m := 2) shiftedVertexV8 = {0, 1} := by
      ext i; rw [mem_oneSupport_iff]; fin_cases i <;> simp [shiftedVertexV8]
    have h0 : zeroSupport (m := 2) shiftedVertexV8 = {2} := by
      ext i; rw [mem_zeroSupport_iff]; fin_cases i <;> simp [shiftedVertexV8]
    rw [h1, h0]
    decide

/-- All `10` facets of `P_R(A')` for `A' = {2, 2, 3, 1}` are irredundant, so `P_R(A')` is a
compact simple facet $\mathcal{H}$-polytope (`GeomHPolytope.IsCompactSimpleHPolytope`). -/
theorem isCompactSimpleHPolytope_shiftedWeights :
    (friezeTengPolytope shiftedWeights).IsCompactSimpleHPolytope := by
  have hs_nn : ∀ i, 0 ≤ shiftedWeights i := fun i ↦ (shiftedWeights_pos i).le
  rw [isCompactSimpleHPolytope_iff_isSimpleHPolytope]
  refine ⟨isBounded_friezeTengPolytope shiftedWeights,
    ⟨_, half_mem_strictInterior_friezeTengPolytope hs_nn⟩, ?_,
    isSimpleHPolytope_shiftedWeights⟩
  have hv7_card : ((friezeTengPolytope shiftedWeights).activeFacets shiftedVertexV7).card = 4 := by
    have h := isSimpleHPolytope_iff.mp isSimpleHPolytope_shiftedWeights
      shiftedVertexV7 mem_polytopeVertices_shiftedVertexV7
    rwa [polytopeDim_friezeTengPolytope hs_nn] at h
  intro f
  rcases f with i | i | _ | _
  · rw [isIrredundantFacet_iff]
    let x : Fin 4 → ℝ := fun k ↦ if k = i then 0 else 1 / 2
    have hxP : x ∈ (friezeTengPolytope shiftedWeights).carrier := by
      rw [mem_friezeTengPolytope_iff]
      refine ⟨fun k ↦ by dsimp only [x]; split_ifs <;> norm_num, ?_, ?_⟩
      · rw [sum_fin4_eq]
        fin_cases i <;> (simp [x, shiftedWeights_apply]; norm_num)
      · rw [sum_complementWeight_shiftedWeights, sum_fin4_eq]
        fin_cases i <;> (simp [x]; norm_num)
    refine ⟨x, hxP, Finset.ext fun g ↦ ?_⟩
    rw [Finset.mem_singleton]
    rcases g with k | k | _ | _
    · rw [boxLower_mem_activeFacets_iff, FriezeTengFacet.boxLower.injEq]
      dsimp only [x]
      split_ifs with hki
      · simp [hki]
      · simp [hki]
    · rw [boxUpper_mem_activeFacets_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      dsimp only [x] at h
      split_ifs at h <;> norm_num at h
    · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      fin_cases i <;> (simp [x, shiftedWeights_apply] at h; norm_num at h)
    · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_shiftedWeights, sum_fin4_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      fin_cases i <;> (simp [x] at h; norm_num at h)
  · rw [isIrredundantFacet_iff]
    let x : Fin 4 → ℝ := fun k ↦ if k = i then 1 else 1 / 4
    have hxP : x ∈ (friezeTengPolytope shiftedWeights).carrier := by
      rw [mem_friezeTengPolytope_iff]
      refine ⟨fun k ↦ by dsimp only [x]; split_ifs <;> norm_num, ?_, ?_⟩
      · rw [sum_fin4_eq]
        fin_cases i <;> (simp [x, shiftedWeights_apply]; norm_num)
      · rw [sum_complementWeight_shiftedWeights, sum_fin4_eq]
        fin_cases i <;> (simp [x]; norm_num)
    refine ⟨x, hxP, Finset.ext fun g ↦ ?_⟩
    rw [Finset.mem_singleton]
    rcases g with k | k | _ | _
    · rw [boxLower_mem_activeFacets_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      dsimp only [x] at h
      split_ifs at h <;> norm_num at h
    · rw [boxUpper_mem_activeFacets_iff, FriezeTengFacet.boxUpper.injEq]
      dsimp only [x]
      split_ifs with hki
      · simp [hki]
      · simp [hki]
    · rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      fin_cases i <;> (simp [x, shiftedWeights_apply] at h; norm_num at h)
    · rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_shiftedWeights, sum_fin4_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      fin_cases i <;> (simp [x] at h; norm_num at h)
  · exact isIrredundantFacet_of_mem_activeFacets_of_card_eq mem_polytopeVertices_shiftedVertexV7
      hv7_card (by
        rw [knapsack1_mem_activeFacets_iff, sum_fin4_eq]
        simp [shiftedVertexV7, shiftedWeights_apply]
        norm_num)
  · exact isIrredundantFacet_of_mem_activeFacets_of_card_eq mem_polytopeVertices_shiftedVertexV7
      hv7_card (by
        rw [knapsack2_mem_activeFacets_iff, sum_complementWeight_shiftedWeights, sum_fin4_eq]
        simp [shiftedVertexV7]
        norm_num)

/-- Every vertex of the shifted polytope `P_R(A')` for `A' = {2, 2, 3, 1}` has degree `4` in
`skeletonGraph` (contrasting with degree `6` at `counterExVertex` in `P_R(A)`). -/
theorem shiftedWeights_degree_eq_four
    (v : polytopeVertices (friezeTengPolytope shiftedWeights)) :
    (skeletonGraph (friezeTengPolytope shiftedWeights)).degree v = 4 := by
  have hs_nn : ∀ i, 0 ≤ shiftedWeights i := fun i ↦ (shiftedWeights_pos i).le
  exact (skeletonGraph_degree_eq_polytopeDim_of_isSimpleHPolytope
    (isBounded_friezeTengPolytope shiftedWeights)
    ⟨_, half_mem_strictInterior_friezeTengPolytope hs_nn⟩
    isSimpleHPolytope_shiftedWeights v).trans
    (polytopeDim_friezeTengPolytope hs_nn)

end Examples

end Papers.arxiv_2605_26505
