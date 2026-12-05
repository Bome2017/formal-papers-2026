module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Fei, Jiangying Luo, "Rank-Three
   Projections and Minimal Multiplicity Bipartitions of Path Complements", arXiv:2608.27227
   (v1), https://arxiv.org/abs/2608.27227v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27227.AnchorAbsorption
public import Papers.arxiv_2608_27227.FaithfulPathChains
public import Papers.arxiv_2608_27227.SixVectorAnchor

/-!
# Rank-Three Projections and Minimal Multiplicity Bipartitions for $n \ge 6$

This module formalizes Section 4 (the proof of Theorem 1.1 and Remark 4.2) of Jintao Fei and
Jiangying Luo, *"Rank-Three Projections and Minimal Multiplicity Bipartitions of Path Complements"*
(`arXiv:2608.27227v1`):

1. **Local orthogonality and non-isolation in path complements**:
   - For $n \ge 3$, $(P_n)^c$ is non-edgeless (`compl_pathGraph_ne_bot`).
   - For $n \ge 4$, $(P_n)^c$ has no isolated vertices (`exists_compl_pathGraph_adj`), so every row
     of any matrix $U$ with $U U^{\mathsf T} \in \mathcal{S}(\overline{P_n})$ is nonzero
     (`row_ne_zero_of_mul_transpose_mem_symmPattern`), while consecutive rows are orthogonal
     (`row_dot_eq_zero_of_pathGraph_adj`, `row_dot_succ_eq_zero`, equation `(4.8)`).
2. **Rank-one and rank-two projection obstructions for $n \ge 4$**:
   - Rank $1$ is impossible because two nonzero vectors in $\mathbb{R}^1$ cannot be orthogonal
     (`not_exists_mul_transpose_mem_symmPattern_fin1`,
     `not_isParsevalFrameMatrix_compl_pathGraph_one`,
     `not_isOrthogonalProjectionRealization_compl_pathGraph_one`,
     `not_isAchievableBipartition_compl_pathGraph_one`).
   - Rank $2$ is impossible for $n \ge 4$ because in $\mathbb{R}^2$, $u_1 \perp u_2$ and
     $u_3 \perp u_2$ with $u_2 \ne 0$ force $u_1 \parallel u_3$, which together with
     $u_3 \perp u_4$ and $u_3 \ne 0$ forces $u_1 \perp u_4$, contradicting the edge $\{1, 4\}$ of
     $\overline{P_n}$ (`vec2_cross_eq_zero_of_dot_eq_zero`, `vec2_dot_eq_zero_of_cross_eq_zero`,
     `not_exists_mul_transpose_mem_symmPattern_fin2`,
     `not_isParsevalFrameMatrix_compl_pathGraph_two`,
     `not_isOrthogonalProjectionRealization_compl_pathGraph_two`,
     `not_isAchievableBipartition_compl_pathGraph_two`).
3. **Constructive rank-three Parseval frame realization and Theorem 1.1 ($n \ge 6$)**:
   - Combining Corollary 3.2 (`exists_seedVector_extension`), Proposition 4.1 (`seedAnchor_spec`),
     and Lemma 2.2 (`exists_pos_weights_sum_vecMulVec_eq_one_of_le`) yields strictly positive
     weights $w_1, \ldots, w_n > 0$ (which can be chosen rational across a nonempty open interval
     by Remark 4.2, `exists_rat_pos_weights_interval_faithfulPathChain` and
     `exists_rat_pos_weights_faithfulPathChain`), strict scalability
     (`isStrictlyScalable_faithfulPathChain_of_six_le`), a rank-three Parseval frame matrix
     $U \in \mathbb{R}^{n \times 3}$, and a rank-three orthogonal projection
     $P = U U^{\mathsf T} \in \mathcal{S}(\overline{P_n})$.
   - Consequently, for all $n \ge 6$:
     - `isAchievableBipartition_compl_pathGraph_three`: $[n - 3, 3]$ is achievable by
       $\overline{P_n}$.
     - `minDistinctEigenvalues_compl_pathGraph_of_six_le`: $q(\overline{P_n}) = 2$.
     - `minMultiplicityBipartition_compl_pathGraph_of_six_le`: $MB(\overline{P_n}) = 3$.
     - `minMultiplicityBipartition?_compl_pathGraph_of_six_le`:
       `minMultiplicityBipartition? (pathGraph n)ᶜ = some 3`.
     - `main_theorem_compl_pathGraph`: complete statement of Theorem 1.1.
     - `minMultiplicityBipartition_compl_pathGraph_three_mul`: generalized specialization
       $MB(\overline{P_{3m}}) = 3$ for all $m \ge 2$ (covering the paper's display $m \ge 3$).

## Source correspondence

- Section 1, Theorem 1.1 and display $n = 3m$:
  `minMultiplicityBipartition_compl_pathGraph_of_six_le`,
  `minMultiplicityBipartition?_compl_pathGraph_of_six_le`,
  `main_theorem_compl_pathGraph`,
  `minMultiplicityBipartition_compl_pathGraph_three_mul`.
- Section 4, Proof of Theorem 1.1, equations `(4.6)`,
  `(4.7)`, `(4.8)`:
  `exists_pos_weights_faithfulPathChain`, `isStrictlyScalable_faithfulPathChain_of_six_le`,
  `exists_isParsevalFrameMatrix_compl_pathGraph_three`,
  `exists_isOrthogonalProjectionRealization_compl_pathGraph_three`,
  `isAchievableBipartition_compl_pathGraph_three`,
  `minDistinctEigenvalues_compl_pathGraph_of_six_le`,
  `row_dot_succ_eq_zero`,
  `not_isOrthogonalProjectionRealization_compl_pathGraph_one`,
  `not_isOrthogonalProjectionRealization_compl_pathGraph_two`.
- Section 4, Remark 4.2:
  `exists_rat_pos_weights_interval_faithfulPathChain`, `exists_rat_pos_weights_faithfulPathChain`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_27227

/-! ### 1. Non-Isolation and Consecutive Row Orthogonality in Path Complements -/

/-- For $n \ge 3$, vertices $0$ and $2$ are adjacent in the path complement
`(SimpleGraph.pathGraph n)ᶜ`. -/
theorem compl_pathGraph_adj_zero_two {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.pathGraph n)ᶜ).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
  refine ⟨?_, by simp⟩
  intro h
  have hval : (0 : ℕ) = 2 := congrArg Fin.val h
  omega

/-- For $n \ge 3$, the path complement `(SimpleGraph.pathGraph n)ᶜ` has at least one edge and is
not the edgeless graph `⊥`. -/
theorem compl_pathGraph_ne_bot {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n)ᶜ ≠ ⊥ := by
  intro hbot
  have hadj := compl_pathGraph_adj_zero_two hn
  rw [hbot] at hadj
  exact hadj

/-- For $n \ge 4$, vertices $0$ and $3$ (representing $1$ and $4$ in $1$-indexed notation) are
adjacent in the path complement `(SimpleGraph.pathGraph n)ᶜ`. -/
theorem compl_pathGraph_adj_zero_three {n : ℕ} (hn : 4 ≤ n) :
    ((SimpleGraph.pathGraph n)ᶜ).Adj ⟨0, by omega⟩ ⟨3, by omega⟩ := by
  rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
  refine ⟨?_, by simp⟩
  intro h
  have hval : (0 : ℕ) = 3 := congrArg Fin.val h
  omega

/-- For $n \ge 4$, the path complement `(SimpleGraph.pathGraph n)ᶜ` has no isolated vertices:
every vertex $i \in \mathrm{Fin}\ n$ is adjacent to at least one vertex $j \in \mathrm{Fin}\ n$. -/
theorem exists_compl_pathGraph_adj {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ∃ j : Fin n, ((SimpleGraph.pathGraph n)ᶜ).Adj i j := by
  by_cases hi : i.val < 2
  · refine ⟨⟨3, by omega⟩, ?_⟩
    rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
    refine ⟨?_, by simp; omega⟩
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
    refine ⟨?_, by simp; omega⟩
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega

private lemma mul_transpose_apply_eq_dotProduct {V : Type*} {r : ℕ}
    (U : Matrix V (Fin r) ℝ) (i j : V) :
    (U * Uᵀ) i j = U i ⬝ᵥ U j := by
  simp [Matrix.mul_apply, dotProduct]

/-- For $n \ge 4$, if $U U^{\mathsf T} \in \mathcal{S}(\overline{P_n})$, then every row $U_i$ of
$U$ is nonzero because $\overline{P_n}$ has no isolated vertex. -/
theorem row_ne_zero_of_mul_transpose_mem_symmPattern {n r : ℕ} (hn : 4 ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U * Uᵀ ∈ ((SimpleGraph.pathGraph n)ᶜ).symmPattern ℝ) (i : Fin n) :
    U i ≠ 0 := by
  obtain ⟨j, hadj⟩ := exists_compl_pathGraph_adj hn i
  have hij : i ≠ j := ((SimpleGraph.pathGraph n)ᶜ).ne_of_adj hadj
  have hmem := (SimpleGraph.mem_symmPattern_iff ((SimpleGraph.pathGraph n)ᶜ) ℝ).mp hU
  have hne : (U * Uᵀ) i j ≠ 0 := (hmem.2 i j hij).mpr hadj
  rw [mul_transpose_apply_eq_dotProduct] at hne
  intro hzero
  apply hne
  rw [hzero, zero_dotProduct]

/-- If $U U^{\mathsf T} \in \mathcal{S}(\overline{P_n})$, then for every pair of adjacent
path vertices $\{i, j\} \in E(P_n)$, the corresponding rows of $U$ are orthogonal
($U_i \cdot U_j = 0$). -/
theorem row_dot_eq_zero_of_pathGraph_adj {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U * Uᵀ ∈ ((SimpleGraph.pathGraph n)ᶜ).symmPattern ℝ)
    {i j : Fin n} (hadj : (SimpleGraph.pathGraph n).Adj i j) :
    U i ⬝ᵥ U j = 0 := by
  have hij : i ≠ j := (SimpleGraph.pathGraph n).ne_of_adj hadj
  have hnadj : ¬ ((SimpleGraph.pathGraph n)ᶜ).Adj i j := by
    rw [SimpleGraph.compl_adj]
    exact fun h ↦ h.2 hadj
  have hmem := (SimpleGraph.mem_symmPattern_iff ((SimpleGraph.pathGraph n)ᶜ) ℝ).mp hU
  have hzero : (U * Uᵀ) i j = 0 := not_ne_iff.mp ((hmem.2 i j hij).not.mpr hnadj)
  rwa [mul_transpose_apply_eq_dotProduct] at hzero

/-- Consecutive-row orthogonality: if $U U^{\mathsf T} \in \mathcal{S}(\overline{P_n})$, then
$U_k \cdot U_{k+1} = 0$ for every $k + 1 < n$. -/
theorem row_dot_succ_eq_zero {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U * Uᵀ ∈ ((SimpleGraph.pathGraph n)ᶜ).symmPattern ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    U ⟨k, by omega⟩ ⬝ᵥ U ⟨k + 1, hk⟩ = 0 := by
  apply row_dot_eq_zero_of_pathGraph_adj hU
  rw [SimpleGraph.pathGraph_adj]
  left
  rfl

/-! ### 2. Rank-One and Rank-Two Obstructions ($n \ge 4$) -/

private lemma vec1_self_dot_ne_zero {v : Fin 1 → ℝ} (hv : v ≠ 0) :
    v 0 ≠ 0 := by
  intro h0
  apply hv
  ext i
  fin_cases i
  exact h0

private lemma vec2_dot_self_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
  intro hsq
  apply hv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- In $\mathbb{R}^2$, if $u_1 \perp u_2$ and $u_3 \perp u_2$ with $u_2 \ne 0$, then $u_1$ and
$u_3$ are parallel ($u_{1,0} u_{3,1} - u_{1,1} u_{3,0} = 0$). -/
theorem vec2_cross_eq_zero_of_dot_eq_zero {u₁ u₂ u₃ : Fin 2 → ℝ}
    (hu₂ : u₂ ≠ 0) (h12 : u₁ ⬝ᵥ u₂ = 0) (h32 : u₃ ⬝ᵥ u₂ = 0) :
    u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0 = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue] at h12 h32
  have hid :
      (u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0) * (u₂ 0 ^ 2 + u₂ 1 ^ 2) =
        (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1) * (u₃ 1 * u₂ 0 - u₃ 0 * u₂ 1) -
          (u₃ 0 * u₂ 0 + u₃ 1 * u₂ 1) * (u₁ 1 * u₂ 0 - u₁ 0 * u₂ 1) := by
    ring
  rw [h12, h32, zero_mul, zero_mul, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_right (vec2_dot_self_ne_zero hu₂)

/-- In $\mathbb{R}^2$, if $u_1$ and $u_3$ are parallel ($u_{1,0} u_{3,1} - u_{1,1} u_{3,0} = 0$)
and $u_3 \perp u_4$ with $u_3 \ne 0$, then $u_1 \perp u_4$. -/
theorem vec2_dot_eq_zero_of_cross_eq_zero {u₁ u₃ u₄ : Fin 2 → ℝ}
    (hu₃ : u₃ ≠ 0) (hpar : u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0 = 0) (h34 : u₃ ⬝ᵥ u₄ = 0) :
    u₁ ⬝ᵥ u₄ = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue] at h34 ⊢
  have hid :
      (u₁ 0 * u₄ 0 + u₁ 1 * u₄ 1) * (u₃ 0 ^ 2 + u₃ 1 ^ 2) =
        (u₃ 0 * u₄ 0 + u₃ 1 * u₄ 1) * (u₁ 0 * u₃ 0 + u₁ 1 * u₃ 1) -
          (u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0) * (u₃ 0 * u₄ 1 - u₃ 1 * u₄ 0) := by
    ring
  rw [h34, hpar, zero_mul, zero_mul, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_right (vec2_dot_self_ne_zero hu₃)

/-- **Rank-one Gram obstruction**: for $n \ge 4$, no $n \times 1$ real matrix $U$ satisfies
$U U^{\mathsf T} \in \mathcal{S}(\overline{P_n})$. -/
theorem not_exists_mul_transpose_mem_symmPattern_fin1 {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ U : Matrix (Fin n) (Fin 1) ℝ,
        U * Uᵀ ∈ ((SimpleGraph.pathGraph n)ᶜ).symmPattern ℝ := by
  rintro ⟨U, hU⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h0 : U i₀ 0 ≠ 0 :=
    vec1_self_dot_ne_zero (row_ne_zero_of_mul_transpose_mem_symmPattern hn hU i₀)
  have h1 : U i₁ 0 ≠ 0 :=
    vec1_self_dot_ne_zero (row_ne_zero_of_mul_transpose_mem_symmPattern hn hU i₁)
  have horth : U i₀ ⬝ᵥ U i₁ = 0 := row_dot_succ_eq_zero hU 0 (by omega)
  simp only [dotProduct, Fin.sum_univ_one, Fin.isValue] at horth
  exact mul_ne_zero h0 h1 horth

/-- **Rank-two Gram obstruction**: for $n \ge 4$, no $n \times 2$ real matrix $U$ satisfies
$U U^{\mathsf T} \in \mathcal{S}(\overline{P_n})$. -/
theorem not_exists_mul_transpose_mem_symmPattern_fin2 {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ U : Matrix (Fin n) (Fin 2) ℝ,
        U * Uᵀ ∈ ((SimpleGraph.pathGraph n)ᶜ).symmPattern ℝ := by
  rintro ⟨U, hU⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let i₃ : Fin n := ⟨3, by omega⟩
  have hu₁ : U i₁ ≠ 0 := row_ne_zero_of_mul_transpose_mem_symmPattern hn hU i₁
  have hu₂ : U i₂ ≠ 0 := row_ne_zero_of_mul_transpose_mem_symmPattern hn hU i₂
  have h01 : U i₀ ⬝ᵥ U i₁ = 0 := row_dot_succ_eq_zero hU 0 (by omega)
  have h12 : U i₂ ⬝ᵥ U i₁ = 0 := by
    rw [dotProduct_comm]
    exact row_dot_succ_eq_zero hU 1 (by omega)
  have h23 : U i₂ ⬝ᵥ U i₃ = 0 := row_dot_succ_eq_zero hU 2 (by omega)
  have hpar : U i₀ 0 * U i₂ 1 - U i₀ 1 * U i₂ 0 = 0 :=
    vec2_cross_eq_zero_of_dot_eq_zero hu₁ h01 h12
  have h03_zero : U i₀ ⬝ᵥ U i₃ = 0 :=
    vec2_dot_eq_zero_of_cross_eq_zero hu₂ hpar h23
  have hadj03 : ((SimpleGraph.pathGraph n)ᶜ).Adj i₀ i₃ := compl_pathGraph_adj_zero_three hn
  have hne03 : i₀ ≠ i₃ := ((SimpleGraph.pathGraph n)ᶜ).ne_of_adj hadj03
  have hmem := (SimpleGraph.mem_symmPattern_iff ((SimpleGraph.pathGraph n)ᶜ) ℝ).mp hU
  have h03_ne : (U * Uᵀ) i₀ i₃ ≠ 0 := (hmem.2 i₀ i₃ hne03).mpr hadj03
  rw [mul_transpose_apply_eq_dotProduct] at h03_ne
  exact h03_ne h03_zero

/-- For $n \ge 4$, $\overline{P_n}$ admits no rank-one Parseval frame matrix. -/
theorem not_isParsevalFrameMatrix_compl_pathGraph_one {n : ℕ} (hn : 4 ≤ n)
    (U : Matrix (Fin n) (Fin 1) ℝ) :
    ¬ IsParsevalFrameMatrix ((SimpleGraph.pathGraph n)ᶜ) 1 U :=
  fun hU ↦ not_exists_mul_transpose_mem_symmPattern_fin1 hn ⟨U, hU.2⟩

/-- For $n \ge 4$, $\overline{P_n}$ admits no rank-two Parseval frame matrix. -/
theorem not_isParsevalFrameMatrix_compl_pathGraph_two {n : ℕ} (hn : 4 ≤ n)
    (U : Matrix (Fin n) (Fin 2) ℝ) :
    ¬ IsParsevalFrameMatrix ((SimpleGraph.pathGraph n)ᶜ) 2 U :=
  fun hU ↦ not_exists_mul_transpose_mem_symmPattern_fin2 hn ⟨U, hU.2⟩

/-- For $n \ge 4$, $\overline{P_n}$ has no realization by a rank-one orthogonal projection. -/
theorem not_isOrthogonalProjectionRealization_compl_pathGraph_one {n : ℕ} (hn : 4 ≤ n)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsOrthogonalProjectionRealization ((SimpleGraph.pathGraph n)ᶜ) 1 P := by
  intro hP
  obtain ⟨U, hU, _⟩ := exists_isParsevalFrameMatrix_of_isOrthogonalProjectionRealization hP
  exact not_isParsevalFrameMatrix_compl_pathGraph_one hn U hU

/-- For $n \ge 4$, $\overline{P_n}$ has no realization by a rank-two orthogonal projection. -/
theorem not_isOrthogonalProjectionRealization_compl_pathGraph_two {n : ℕ} (hn : 4 ≤ n)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsOrthogonalProjectionRealization ((SimpleGraph.pathGraph n)ᶜ) 2 P := by
  intro hP
  obtain ⟨U, hU, _⟩ := exists_isParsevalFrameMatrix_of_isOrthogonalProjectionRealization hP
  exact not_isParsevalFrameMatrix_compl_pathGraph_two hn U hU

/-- For $n \ge 4$, the multiplicity bipartition $[n - 1, 1]$ is not achievable by
$\overline{P_n}$. -/
theorem not_isAchievableBipartition_compl_pathGraph_one {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsAchievableBipartition ((SimpleGraph.pathGraph n)ᶜ) 1 := by
  rw [isAchievableBipartition_iff_orthogonalProjectionRealization]
  rintro ⟨_, _, P, hP⟩
  exact not_isOrthogonalProjectionRealization_compl_pathGraph_one hn P hP

/-- For $n \ge 4$, the multiplicity bipartition $[n - 2, 2]$ is not achievable by
$\overline{P_n}$. -/
theorem not_isAchievableBipartition_compl_pathGraph_two {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsAchievableBipartition ((SimpleGraph.pathGraph n)ᶜ) 2 := by
  rw [isAchievableBipartition_iff_orthogonalProjectionRealization]
  rintro ⟨_, _, P, hP⟩
  exact not_isOrthogonalProjectionRealization_compl_pathGraph_two hn P hP

/-- For $n \ge 4$, any achievable multiplicity bipartition $[n - k, k]$ of $\overline{P_n}$ has
$k \ge 3$. -/
theorem three_le_of_isAchievableBipartition_compl_pathGraph {n k : ℕ} (hn : 4 ≤ n)
    (hk : IsAchievableBipartition ((SimpleGraph.pathGraph n)ᶜ) k) :
    3 ≤ k := by
  have hk1 : 1 ≤ k := hk.1
  have hne1 : k ≠ 1 := by
    rintro rfl
    exact not_isAchievableBipartition_compl_pathGraph_one hn hk
  have hne2 : k ≠ 2 := by
    rintro rfl
    exact not_isAchievableBipartition_compl_pathGraph_two hn hk
  omega

/-! ### 3. Constructive Rank-Three Realization, Exact Rational Weights, and Theorem 1.1 -/

/-- For every $n \ge 6$, there exist an integral pairwise nonparallel faithful path chain
$d : \mathrm{Fin}\ n \to \mathrm{Fin}\ 3 \to \mathbb{R}$ extending `seedVector` and strictly
positive weights $w : \mathrm{Fin}\ n \to \mathbb{R}$ such that
$\sum_{i=1}^n w_i d_i d_i^{\mathsf T} = I_3$. -/
theorem exists_pos_weights_faithfulPathChain {n : ℕ} (hn : 6 ≤ n) :
    ∃ (d : Fin n → Fin 3 → ℝ) (w : Fin n → ℝ),
      IsFaithfulPathChain d ∧
      IsPairwiseNonparallel d ∧
      IsIntegralChain d ∧
      (∀ i : Fin 6, d (Fin.castLE hn i) = seedVector i) ∧
      (∀ i : Fin n, 0 < w i) ∧
      ∑ i : Fin n, w i • Matrix.vecMulVec (d i) (d i) = 1 := by
  obtain ⟨d, hd, hnp, hint, hinit⟩ := exists_seedVector_extension hn
  have hrange :
      (fun i : Fin 6 ↦ Matrix.vecMulVec (d (Fin.castLE hn i)) (d (Fin.castLE hn i))) =
        fun i : Fin 6 ↦ Matrix.vecMulVec (seedVector i) (seedVector i) := by
    ext i r c
    rw [hinit i]
  have hspan :
      Submodule.span ℝ
        (Set.range fun i : Fin 6 ↦
          Matrix.vecMulVec (d (Fin.castLE hn i)) (d (Fin.castLE hn i))) =
        Matrix.symmMatrixSubmodule (Fin 3) ℝ := by
    rw [hrange, span_seedOuter_eq_symmMatrixSubmodule]
  have hparseval :
      ∑ i : Fin 6,
        seedWeight i • Matrix.vecMulVec (d (Fin.castLE hn i)) (d (Fin.castLE hn i)) = 1 := by
    have hcongr :
        (∑ i : Fin 6,
          seedWeight i • Matrix.vecMulVec (d (Fin.castLE hn i)) (d (Fin.castLE hn i))) =
          ∑ i : Fin 6, seedWeight i • Matrix.vecMulVec (seedVector i) (seedVector i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hinit i]
    rw [hcongr, sum_seedWeight_vecMulVec_seedVector]
  obtain ⟨w, hw_pos, hw_sum⟩ :=
    exists_pos_weights_sum_vecMulVec_eq_one_of_le hn d hspan seedWeight_pos hparseval
  exact ⟨d, w, hd, hnp, hint, hinit, hw_pos, hw_sum⟩

/-- Any family `d : Fin n → Fin 3 → ℝ` (`n ≥ 6`) extending `seedVector` forms a strictly scalable
frame `fun i ↦ WithLp.toLp 2 (d i)` in `EuclideanSpace ℝ (Fin 3)`
(`FiniteFrame.IsStrictlyScalable ℝ`). -/
theorem isStrictlyScalable_faithfulPathChain_of_six_le {n : ℕ} (hn : 6 ≤ n)
    {d : Fin n → Fin 3 → ℝ} (hinit : ∀ i : Fin 6, d (Fin.castLE hn i) = seedVector i) :
    FiniteFrame.IsStrictlyScalable ℝ (fun i : Fin n ↦ WithLp.toLp 2 (d i)) := by
  refine isStrictlyScalable_of_le_span_symmMatrixSubmodule hn d ?_ ?_
  · have hrange :
        (fun i : Fin 6 ↦ Matrix.vecMulVec (d (Fin.castLE hn i)) (d (Fin.castLE hn i))) =
          fun i : Fin 6 ↦ Matrix.vecMulVec (seedVector i) (seedVector i) := by
      ext i r c
      rw [hinit i]
    rw [hrange, span_seedOuter_eq_symmMatrixSubmodule]
  · have hfun :
        (fun i : Fin 6 ↦ WithLp.toLp 2 (d (Fin.castLE hn i))) =
          fun i : Fin 6 ↦ WithLp.toLp 2 (seedVector i) := by
      funext i
      rw [hinit i]
    rw [hfun]
    exact isStrictlyScalable_seedVector

/-- **Open-interval rationality**: for every integral vector chain
`d : Fin n → Fin 3 → ℝ` (`n ≥ 6`) extending `seedVector`, there exist rational correction
coefficients `c : Fin 6 → ℚ` and a positive rational bound `ε₀ : ℚ` (`0 < ε₀`) such that for
every rational `ε ∈ Set.Ioo (0 : ℚ) ε₀`, the perturbed anchor weights `(seedIntWeight i / 24) +
ε * c i` and tail weights `ε` are strictly positive rationals whose weighted outer-product sum
equals `1`. -/
theorem exists_rat_pos_weights_interval_faithfulPathChain {n : ℕ} (hn : 6 ≤ n)
    {d : Fin n → Fin 3 → ℝ} (hint : IsIntegralChain d)
    (hinit : ∀ i : Fin 6, d (Fin.castLE hn i) = seedVector i) :
    ∃ (c : Fin 6 → ℚ) (ε₀ : ℚ), 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo (0 : ℚ) ε₀,
        let w : Fin n → ℚ := fun i ↦
          if hi : (i : ℕ) < 6 then (seedIntWeight ⟨i, hi⟩ : ℚ) / 24 + ε * c ⟨i, hi⟩ else ε
        (∀ i : Fin n, 0 < w i) ∧
        ∑ i : Fin n, (w i : ℝ) • Matrix.vecMulVec (d i) (d i) = 1 := by
  let e : Fin 6 ⊕ Fin (n - 6) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have he_inl : ∀ i : Fin 6, e (Sum.inl i) = Fin.castLE hn i := by
    intro i
    ext
    simp [e, finSumFinEquiv_apply_left]
  let dInt : Fin n → Fin 3 → ℤ := fun i m ↦ (hint i m).choose
  have hdInt : ∀ i m, d i m = (dInt i m : ℝ) := fun i m ↦ (hint i m).choose_spec
  let TInt : Matrix (Fin 3) (Fin 3) ℤ :=
    ∑ j : Fin (n - 6), Matrix.vecMulVec (dInt (e (Sum.inr j))) (dInt (e (Sum.inr j)))
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    ∑ j : Fin (n - 6), Matrix.vecMulVec (d (e (Sum.inr j))) (d (e (Sum.inr j)))
  have hT_eq : T = TInt.map (Int.castRingHom ℝ) := by
    ext r c
    simp [T, TInt, Matrix.sum_apply, Matrix.vecMulVec_apply, hdInt]
  let cRat : Fin 6 → ℚ := fun i ↦
    -((288 : ℚ)⁻¹ *
      ((veroneseSeedAdjIntMatrix *ᵥ symmCoordVec TInt) i : ℚ))
  have hc_real :
      ∀ i : Fin 6, (cRat i : ℝ) = (veroneseSeedInvMatrix *ᵥ symmCoordVec (-T)) i := by
    intro i
    simp [cRat, veroneseSeedInvMatrix_def, symmCoordVec_def, hT_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, mul_add]
    ring
  have hnegT_symm : (-T).IsSymm :=
    (sum_vecMulVec_isSymm Finset.univ (fun j : Fin (n - 6) ↦ d (e (Sum.inr j)))).neg
  have hc_sum :
      ∑ i : Fin 6, (cRat i : ℝ) • Matrix.vecMulVec (seedVector i) (seedVector i) = -T := by
    simp only [hc_real]
    exact sum_seedOuter_eq_of_isSymm hnegT_symm
  let aRat : Fin 6 → ℚ := fun i ↦ (seedIntWeight i : ℚ) / 24
  have haRat_pos : ∀ i : Fin 6, 0 < aRat i := by
    intro i
    fin_cases i <;> norm_num [aRat, seedIntWeight_def]
  have haRat_real : ∀ i : Fin 6, (aRat i : ℝ) = seedWeight i := by
    intro i
    rw [seedWeight_eq_div]
    push_cast [aRat]
    rfl
  let SRat : ℚ := ∑ i : Fin 6, |cRat i| / aRat i
  have hSRat_nonneg : 0 ≤ SRat :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg (cRat i)) (haRat_pos i).le
  have hdenom_pos : 0 < 1 + SRat := by linarith
  let ε₀ : ℚ := (1 + SRat)⁻¹
  have hε₀_pos : 0 < ε₀ := inv_pos.mpr hdenom_pos
  refine ⟨cRat, ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < ε₀ := hε.2
  let αRat : Fin 6 → ℚ := fun i ↦ aRat i + ε * cRat i
  let βRat : Fin (n - 6) → ℚ := fun _ ↦ ε
  have hαRat_pos : ∀ i : Fin 6, 0 < αRat i := by
    intro i
    have hterm_nonneg : 0 ≤ |cRat i| / aRat i := div_nonneg (abs_nonneg (cRat i)) (haRat_pos i).le
    have hterm_le : |cRat i| / aRat i ≤ SRat :=
      Finset.single_le_sum (fun k _ ↦ div_nonneg (abs_nonneg (cRat k)) (haRat_pos k).le)
        (Finset.mem_univ i)
    have hterm_lt : |cRat i| / aRat i < 1 + SRat := by linarith
    have hmul1 : ε * (|cRat i| / aRat i) < 1 := by
      calc
        ε * (|cRat i| / aRat i) ≤ ε₀ * (|cRat i| / aRat i) :=
          mul_le_mul_of_nonneg_right hε_lt.le hterm_nonneg
        _ < ε₀ * (1 + SRat) := mul_lt_mul_of_pos_left hterm_lt hε₀_pos
        _ = 1 := inv_mul_cancel₀ hdenom_pos.ne'
    have hmul2 : ε * |cRat i| < aRat i := by
      have h := (mul_lt_mul_iff_left₀ (haRat_pos i)).mpr hmul1
      rwa [mul_assoc, div_mul_cancel₀ _ (haRat_pos i).ne', one_mul] at h
    have hneg_abs : -(ε * |cRat i|) ≤ ε * cRat i := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le (cRat i)) hε_pos.le
    dsimp [αRat]
    linarith
  let wRat : Fin n → ℚ := Sum.elim αRat βRat ∘ e.symm
  have hw_eq : ∀ k : Fin n,
      (if hi : (k : ℕ) < 6 then (seedIntWeight ⟨k, hi⟩ : ℚ) / 24 + ε * cRat ⟨k, hi⟩ else ε) =
        wRat k := by
    intro k
    split_ifs with hk
    · have hk_eq : k = e (Sum.inl ⟨k, hk⟩) := by
        rw [he_inl]
        rfl
      dsimp [wRat]
      conv_rhs => rw [hk_eq]
      rw [Equiv.symm_apply_apply, Sum.elim_inl]
    · have hk_ge : 6 ≤ (k : ℕ) := Nat.le_of_not_lt hk
      have hk_eq : k = e (Sum.inr ⟨(k : ℕ) - 6, by omega⟩) := by
        ext
        simp [e, finSumFinEquiv_apply_right, hk_ge]
      dsimp [wRat]
      rw [hk_eq, Equiv.symm_apply_apply, Sum.elim_inr]
  dsimp only
  simp only [hw_eq]
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp [wRat]
    rcases e.symm k with i | j
    · exact hαRat_pos i
    · exact hε_pos
  · rw [← e.sum_comp]
    simp only [wRat, Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, he_inl, hinit]
    have hα_sum :
        ∑ i : Fin 6, (αRat i : ℝ) • Matrix.vecMulVec (seedVector i) (seedVector i) =
          (∑ i : Fin 6, seedWeight i • Matrix.vecMulVec (seedVector i) (seedVector i)) +
            (ε : ℝ) • ∑ i : Fin 6,
              (cRat i : ℝ) • Matrix.vecMulVec (seedVector i) (seedVector i) := by
      simp only [αRat, Rat.cast_add, Rat.cast_mul, haRat_real, add_smul,
        Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    have hβ_sum :
        ∑ j : Fin (n - 6),
          (βRat j : ℝ) • Matrix.vecMulVec (d (e (Sum.inr j))) (d (e (Sum.inr j))) =
          (ε : ℝ) • T := by
      simp only [βRat, ← Finset.smul_sum, T]
    rw [hα_sum, hβ_sum, sum_seedWeight_vecMulVec_seedVector, hc_sum, smul_neg, add_assoc,
      neg_add_cancel, add_zero]

/-- For every integral vector chain $d : \mathrm{Fin}\ n \to \mathrm{Fin}\ 3 \to \mathbb{R}$
($n \ge 6$) whose first six vectors are `seedVector`, there exist strictly positive rational
Parseval weights $w : \mathrm{Fin}\ n \to \mathbb{Q}$ such that
$\sum_{i=1}^n w_i d_i d_i^{\mathsf T} = I_3$. -/
theorem exists_rat_pos_weights_faithfulPathChain {n : ℕ} (hn : 6 ≤ n)
    {d : Fin n → Fin 3 → ℝ} (hint : IsIntegralChain d)
    (hinit : ∀ i : Fin 6, d (Fin.castLE hn i) = seedVector i) :
    ∃ w : Fin n → ℚ,
      (∀ i : Fin n, 0 < w i) ∧
      ∑ i : Fin n, (w i : ℝ) • Matrix.vecMulVec (d i) (d i) = 1 := by
  obtain ⟨c, ε₀, hε₀, hstab⟩ :=
    exists_rat_pos_weights_interval_faithfulPathChain hn hint hinit
  obtain ⟨hpos, hsum⟩ := hstab (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
  exact ⟨_, hpos, hsum⟩

/-- For every $n \ge 6$, $\overline{P_n}$ admits a rank-three Parseval frame matrix
$U \in \mathbb{R}^{n \times 3}$. -/
theorem exists_isParsevalFrameMatrix_compl_pathGraph_three {n : ℕ} (hn : 6 ≤ n) :
    ∃ U : Matrix (Fin n) (Fin 3) ℝ,
      IsParsevalFrameMatrix ((SimpleGraph.pathGraph n)ᶜ) 3 U := by
  obtain ⟨d, w, hd, _, _, _, hw_pos, hw_sum⟩ := exists_pos_weights_faithfulPathChain hn
  exact ⟨weightedFrameMatrix w d,
    isParsevalFrameMatrix_weightedFrameMatrix hw_pos hw_sum
      (fun i j hij ↦ hd.dot_ne_zero_iff_compl_adj hij)⟩

/-- For every $n \ge 6$, $\overline{P_n}$ admits a realization that is a rank-three orthogonal
projection $P \in \mathcal{S}(\overline{P_n})$. -/
theorem exists_isOrthogonalProjectionRealization_compl_pathGraph_three {n : ℕ} (hn : 6 ≤ n) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsOrthogonalProjectionRealization ((SimpleGraph.pathGraph n)ᶜ) 3 P := by
  obtain ⟨U, hU⟩ := exists_isParsevalFrameMatrix_compl_pathGraph_three hn
  exact ⟨U * Uᵀ, isOrthogonalProjectionRealization_mul_transpose_self hU⟩

/-- For every $n \ge 6$, the multiplicity bipartition $[n - 3, 3]$ is achievable by
$\overline{P_n}$. -/
theorem isAchievableBipartition_compl_pathGraph_three {n : ℕ} (hn : 6 ≤ n) :
    IsAchievableBipartition ((SimpleGraph.pathGraph n)ᶜ) 3 := by
  rw [isAchievableBipartition_iff_parsevalFrameMatrix]
  refine ⟨by decide, ?_, exists_isParsevalFrameMatrix_compl_pathGraph_three hn⟩
  rw [Fintype.card_fin]
  omega

/-- For every $n \ge 6$, $MB(\overline{P_n}) \le 3$. -/
theorem minMultiplicityBipartition_compl_pathGraph_le_three {n : ℕ} (hn : 6 ≤ n) :
    minMultiplicityBipartition ((SimpleGraph.pathGraph n)ᶜ) ≤ 3 :=
  minMultiplicityBipartition_le_of_isAchievableBipartition
    (isAchievableBipartition_compl_pathGraph_three hn)

/-- For every $n \ge 6$, $3 \le MB(\overline{P_n})$. -/
theorem three_le_minMultiplicityBipartition_compl_pathGraph {n : ℕ} (hn : 6 ≤ n) :
    3 ≤ minMultiplicityBipartition ((SimpleGraph.pathGraph n)ᶜ) := by
  rw [le_minMultiplicityBipartition_iff ⟨3, isAchievableBipartition_compl_pathGraph_three hn⟩]
  intro k hk
  exact three_le_of_isAchievableBipartition_compl_pathGraph (by omega) hk

/-- For every $n \ge 6$, the minimum number of distinct eigenvalues of $\overline{P_n}$ is
$q(\overline{P_n}) = 2$. -/
theorem minDistinctEigenvalues_compl_pathGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    ((SimpleGraph.pathGraph n)ᶜ).minDistinctEigenvalues = 2 :=
  minDistinctEigenvalues_eq_two_of_isAchievableBipartition
    (compl_pathGraph_ne_bot (by omega))
    (isAchievableBipartition_compl_pathGraph_three hn)

/-- For every integer $n \ge 6$, $MB(\overline{P_n}) = 3$. -/
theorem minMultiplicityBipartition_compl_pathGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    minMultiplicityBipartition ((SimpleGraph.pathGraph n)ᶜ) = 3 :=
  le_antisymm
    (minMultiplicityBipartition_compl_pathGraph_le_three hn)
    (three_le_minMultiplicityBipartition_compl_pathGraph hn)

/-- Partial-parameter form for $n \ge 6$:
`minMultiplicityBipartition? ((SimpleGraph.pathGraph n)ᶜ) = some 3`. -/
theorem minMultiplicityBipartition?_compl_pathGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph n)ᶜ) = some 3 := by
  rw [minMultiplicityBipartition?_eq_some_iff]
  exact ⟨minDistinctEigenvalues_compl_pathGraph_of_six_le hn,
    minMultiplicityBipartition_compl_pathGraph_of_six_le hn⟩

/-- **Main classification for $n \ge 6$**: for every integer $n \ge 6$, $MB(\overline{P_n}) = 3$;
equivalently, $\overline{P_n}$ has a realization that is a rank-three orthogonal projection, and
it has no realization by an orthogonal projection of rank one or two. -/
theorem main_theorem_compl_pathGraph {n : ℕ} (hn : 6 ≤ n) :
    minMultiplicityBipartition ((SimpleGraph.pathGraph n)ᶜ) = 3 ∧
      (∃ P : Matrix (Fin n) (Fin n) ℝ,
        IsOrthogonalProjectionRealization ((SimpleGraph.pathGraph n)ᶜ) 3 P) ∧
      (¬ ∃ P : Matrix (Fin n) (Fin n) ℝ,
        IsOrthogonalProjectionRealization ((SimpleGraph.pathGraph n)ᶜ) 1 P) ∧
      (¬ ∃ P : Matrix (Fin n) (Fin n) ℝ,
        IsOrthogonalProjectionRealization ((SimpleGraph.pathGraph n)ᶜ) 2 P) :=
  ⟨minMultiplicityBipartition_compl_pathGraph_of_six_le hn,
    exists_isOrthogonalProjectionRealization_compl_pathGraph_three hn,
    fun ⟨P, hP⟩ ↦ not_isOrthogonalProjectionRealization_compl_pathGraph_one (by omega) P hP,
    fun ⟨P, hP⟩ ↦ not_isOrthogonalProjectionRealization_compl_pathGraph_two (by omega) P hP⟩

/-- Specialization to multiples of three ($n = 3m$): $MB(\overline{P_{3m}}) = 3$ for every
integer $m \ge 2$ (covering $m = 2$, $n = 6$, as well as all $m \ge 3$). -/
theorem minMultiplicityBipartition_compl_pathGraph_three_mul {m : ℕ} (hm : 2 ≤ m) :
    minMultiplicityBipartition ((SimpleGraph.pathGraph (3 * m))ᶜ) = 3 :=
  minMultiplicityBipartition_compl_pathGraph_of_six_le (by omega)

/-- Partial-parameter specialization to multiples of three ($n = 3m$):
`minMultiplicityBipartition? ((SimpleGraph.pathGraph (3 * m))ᶜ) = some 3` for every integer
$m \ge 2$. -/
theorem minMultiplicityBipartition?_compl_pathGraph_three_mul {m : ℕ} (hm : 2 ≤ m) :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph (3 * m))ᶜ) = some 3 :=
  minMultiplicityBipartition?_compl_pathGraph_of_six_le (by omega)

end Papers.arxiv_2608_27227
