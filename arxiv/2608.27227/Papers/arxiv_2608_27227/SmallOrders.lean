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

public import PaperLib.LinearAlgebra.LeonardPair.Defs
public import PaperLib.LinearAlgebra.LeonardPair.SimpleSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2608_27227.MainTheorem

/-!
# Small Orders ($n \le 5$) and the Complete Classification

This module formalizes Section 5 ("Small orders and the complete classification") of Jintao Fei and
Jiangying Luo, *"Rank-Three Projections and Minimal Multiplicity Bipartitions of Path Complements"*
(`arXiv:2608.27227v1`):

1. **Edgeless orders $n \in \{0, 1, 2\}$**:
   - For $n \in \{0, 1, 2\}$, `(SimpleGraph.pathGraph n)ᶜ = ⊥`.
   - For $n \in \{1, 2\}$, $q(\overline{P_n}) = 1$ and `minMultiplicityBipartition?` is `none`.
2. **Order $n = 3$**:
   - The explicit rank-one orthogonal projection
     $P_3 = \frac{1}{2} \begin{pmatrix} 1 & 0 & 1 \\ 0 & 0 & 0 \\ 1 & 0 & 1 \end{pmatrix}
     \in \mathcal{S}(\overline{P_3})$ (`p3ComplProjection`) and rank-one Parseval frame matrix
     `p3ComplFrameMatrix` establish $q(\overline{P_3}) = 2$, $MB(\overline{P_3}) = 1$, and
     `minMultiplicityBipartition? ((SimpleGraph.pathGraph 3)ᶜ) = some 1`.
3. **Order $n = 4$**:
   - The self-complementary vertex permutation $(3, 1, 4, 2)$ ($0$-indexed: `![2, 0, 3, 1]`) gives
     an explicit graph isomorphism `pathComplFourIso : (SimpleGraph.pathGraph 4)ᶜ ≃g
     SimpleGraph.pathGraph 4`.
   - Every matrix in $\mathcal{S}(P_n)$ is a real symmetric irreducible tridiagonal matrix
     (`mem_symmPattern_pathGraph_iff_isSymm_isIrredTridiagonal`), so eigenvector coordinate
     recursion forces every eigenspace to have dimension $\le 1$
     (`finrank_eigenspace_le_one_of_isSymm_of_isIrredTridiagonal`) and symmetry implies simple
     spectrum (`hasSimpleSpectrum_of_isSymm_of_isIrredTridiagonal`), yielding
     `minDistinctEigenvalues_pathGraph_direct`, $q(\overline{P_4}) = 4$, and
     `minMultiplicityBipartition? ((SimpleGraph.pathGraph 4)ᶜ) = none`.
4. **Order $n = 5$**:
   - Lower bound $q(\overline{P_5}) \ge 3$: if $q(\overline{P_5}) = 2$, Proposition 2.1 would yield
     an achievable bipartition $k \le \lfloor 5 / 2 \rfloor = 2$, ruled out by the rank-one and
     rank-two obstructions for $n \ge 4$.
   - Upper bound $q(\overline{P_5}) \le 3$: the explicit matrix `p5ComplMatrix` in
     $\mathcal{S}(\overline{P_5})$ has characteristic polynomial
     $\chi_A(t) = (t - \frac{5}{2})(t^2 + \frac{5}{4}t - \frac{5}{8})^2$ (`p5ComplMatrix_charpoly`)
     and three strictly distinct real eigenvalues
     $(-5 - \sqrt{65})/8 < (-5 + \sqrt{65})/8 < 5/2$ (`p5ComplMatrix_eigenvalues_strictMono`,
     `ncard_spectrum_p5ComplMatrix_mulVecLin`), yielding $q(\overline{P_5}) = 3$ and
     `minMultiplicityBipartition? ((SimpleGraph.pathGraph 5)ᶜ) = none`.
5. **Complete classification**:
   - Proposition 5.1: `small_orders_compl_pathGraph`.
   - Equation `(5.2)`:
     `minMultiplicityBipartition?_compl_pathGraph_of_three_le`,
     `minMultiplicityBipartition?_compl_pathGraph`,
     `minDistinctEigenvalues_compl_pathGraph_of_pos`.

## Source correspondence

- Section 5, Proposition 5.1, equation `(5.1)`:
  `p3ComplProjection`, `isOrthogonalProjectionRealization_p3ComplProjection`,
  `minDistinctEigenvalues_compl_pathGraph_three`,
  `minMultiplicityBipartition_compl_pathGraph_three`,
  `pathComplFourIso`, `mem_symmPattern_pathGraph_iff_isSymm_isIrredTridiagonal`,
  `eigenvector_coord_eq_zero_of_zero_eq_zero_of_isSymm_of_isIrredTridiagonal`,
  `finrank_eigenspace_le_one_of_isSymm_of_isIrredTridiagonal`,
  `eigenvalues_injective_of_isSymm_of_isIrredTridiagonal`,
  `hasSimpleSpectrum_of_isSymm_of_isIrredTridiagonal`,
  `minDistinctEigenvalues_pathGraph_direct`, `minDistinctEigenvalues_compl_pathGraph_four`,
  `p5ComplMatrix`, `p5ComplMatrix_mem_symmPattern`, `p5ComplMatrix_charpoly`,
  `spectrum_p5ComplMatrix_mulVecLin`, `p5ComplMatrix_eigenvalues_strictMono`,
  `ncard_spectrum_p5ComplMatrix_mulVecLin`, `minDistinctEigenvalues_compl_pathGraph_five`,
  `small_orders_compl_pathGraph`.
- Section 5, Equation `(5.2)` and $n = 1, 2$:
  `minMultiplicityBipartition?_compl_pathGraph_of_three_le`,
  `minMultiplicityBipartition?_compl_pathGraph`,
  `minDistinctEigenvalues_compl_pathGraph_one`,
  `minDistinctEigenvalues_compl_pathGraph_two`,
  `minDistinctEigenvalues_compl_pathGraph_of_pos`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_27227

/-! ### 1. Edgeless Small Orders ($n \le 2$) -/

/-- For $n \le 2$, the path complement `(SimpleGraph.pathGraph n)ᶜ` is the edgeless graph `⊥`. -/
theorem compl_pathGraph_eq_bot_of_le_two {n : ℕ} (hn : n ≤ 2) :
    (SimpleGraph.pathGraph n)ᶜ = ⊥ := by
  ext i j
  simp only [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj, SimpleGraph.bot_adj, iff_false,
    not_and, not_not]
  intro hij
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  omega

private lemma compl_pathGraph_one_eq_bot : (SimpleGraph.pathGraph 1)ᶜ = ⊥ :=
  compl_pathGraph_eq_bot_of_le_two (by decide)

private lemma compl_pathGraph_two_eq_bot : (SimpleGraph.pathGraph 2)ᶜ = ⊥ :=
  compl_pathGraph_eq_bot_of_le_two (by decide)

/-- For $n = 1$, $q(\overline{P_1}) = 1$. -/
theorem minDistinctEigenvalues_compl_pathGraph_one :
    ((SimpleGraph.pathGraph 1)ᶜ).minDistinctEigenvalues = 1 := by
  rw [compl_pathGraph_one_eq_bot, SimpleGraph.minDistinctEigenvalues_bot]

/-- For $n = 2$, $q(\overline{P_2}) = 1$. -/
theorem minDistinctEigenvalues_compl_pathGraph_two :
    ((SimpleGraph.pathGraph 2)ᶜ).minDistinctEigenvalues = 1 := by
  rw [compl_pathGraph_two_eq_bot, SimpleGraph.minDistinctEigenvalues_bot]

/-- For $n \le 2$, $MB(\overline{P_n})$ is undefined (`none`). -/
theorem minMultiplicityBipartition?_compl_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph n)ᶜ) = none := by
  rw [minMultiplicityBipartition?_eq_none_iff]
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;>
    simp [compl_pathGraph_one_eq_bot, compl_pathGraph_two_eq_bot]

/-! ### 2. Order $n = 3$: Rank-One Orthogonal Projection and $MB(\overline{P_3}) = 1$ -/

/-- The $3 \times 1$ Parseval frame matrix $U_3 = (1/\sqrt{2}, 0, 1/\sqrt{2})^{\mathsf T}$ for
$\overline{P_3}$. -/
@[expose] noncomputable def p3ComplFrameMatrix : Matrix (Fin 3) (Fin 1) ℝ :=
  !![1 / Real.sqrt 2; 0; 1 / Real.sqrt 2]

/-- The explicit rank-one orthogonal projection
$P_3 = \frac{1}{2} \begin{pmatrix} 1 & 0 & 1 \\ 0 & 0 & 0 \\ 1 & 0 & 1 \end{pmatrix}$ in
$\mathcal{S}(\overline{P_3})$. -/
@[expose] noncomputable def p3ComplProjection : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • !![1, 0, 1; 0, 0, 0; 1, 0, 1]

/-- The column Gram matrix $U_3^{\mathsf T} U_3$ equals $I_1$. -/
theorem transpose_p3ComplFrameMatrix_mul_self :
    p3ComplFrameMatrixᵀ * p3ComplFrameMatrix = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [p3ComplFrameMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Fin.isValue, Matrix.one_apply_eq]
  calc
    1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 0 * 0 + 1 / Real.sqrt 2 * (1 / Real.sqrt 2)
      = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = 1 := by rw [hsq]; norm_num

/-- The outer product $U_3 U_3^{\mathsf T}$ equals `p3ComplProjection`. -/
theorem p3ComplFrameMatrix_mul_transpose :
    p3ComplFrameMatrix * p3ComplFrameMatrixᵀ = p3ComplProjection := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhalf : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hsq]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [p3ComplFrameMatrix, p3ComplProjection, Matrix.mul_apply, hhalf]

/-- `p3ComplProjection` belongs to $\mathcal{S}(\overline{P_3})$. -/
theorem p3ComplProjection_mem_symmPattern :
    p3ComplProjection ∈ ((SimpleGraph.pathGraph 3)ᶜ).symmPattern ℝ := by
  rw [SimpleGraph.mem_symmPattern_iff]
  refine ⟨?_, ?_⟩
  · rw [← p3ComplFrameMatrix_mul_transpose]
    exact mul_transpose_self_isSymm p3ComplFrameMatrix
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;>
      · intro hij
        first
        | exact False.elim (hij rfl)
        | simp [p3ComplProjection, SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]

/-- `p3ComplFrameMatrix` is a rank-one Parseval frame matrix for $\overline{P_3}$. -/
theorem isParsevalFrameMatrix_p3ComplFrameMatrix :
    IsParsevalFrameMatrix ((SimpleGraph.pathGraph 3)ᶜ) 1 p3ComplFrameMatrix := by
  refine ⟨transpose_p3ComplFrameMatrix_mul_self, ?_⟩
  rw [p3ComplFrameMatrix_mul_transpose]
  exact p3ComplProjection_mem_symmPattern

/-- `p3ComplProjection` is a rank-one orthogonal projection realization of $\overline{P_3}$. -/
theorem isOrthogonalProjectionRealization_p3ComplProjection :
    IsOrthogonalProjectionRealization ((SimpleGraph.pathGraph 3)ᶜ) 1 p3ComplProjection := by
  rw [← p3ComplFrameMatrix_mul_transpose]
  exact isOrthogonalProjectionRealization_mul_transpose_self
    isParsevalFrameMatrix_p3ComplFrameMatrix

/-- The multiplicity bipartition $[2, 1]$ ($k = 1$) is achievable by $\overline{P_3}$. -/
theorem isAchievableBipartition_compl_pathGraph_three_one :
    IsAchievableBipartition ((SimpleGraph.pathGraph 3)ᶜ) 1 := by
  rw [isAchievableBipartition_iff_orthogonalProjectionRealization]
  exact ⟨le_rfl, by simp, p3ComplProjection, isOrthogonalProjectionRealization_p3ComplProjection⟩

/-- For $n = 3$, $q(\overline{P_3}) = 2$. -/
theorem minDistinctEigenvalues_compl_pathGraph_three :
    ((SimpleGraph.pathGraph 3)ᶜ).minDistinctEigenvalues = 2 :=
  minDistinctEigenvalues_eq_two_of_isAchievableBipartition
    (compl_pathGraph_ne_bot (by decide))
    isAchievableBipartition_compl_pathGraph_three_one

/-- For $n = 3$, $MB(\overline{P_3}) = 1$. -/
@[simp]
theorem minMultiplicityBipartition_compl_pathGraph_three :
    minMultiplicityBipartition ((SimpleGraph.pathGraph 3)ᶜ) = 1 :=
  le_antisymm
    (minMultiplicityBipartition_le_of_isAchievableBipartition
      isAchievableBipartition_compl_pathGraph_three_one)
    (one_le_minMultiplicityBipartition ⟨1, isAchievableBipartition_compl_pathGraph_three_one⟩)

/-- For $n = 3$, `minMultiplicityBipartition? ((SimpleGraph.pathGraph 3)ᶜ) = some 1`. -/
theorem minMultiplicityBipartition?_compl_pathGraph_three :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph 3)ᶜ) = some 1 := by
  rw [minMultiplicityBipartition?_eq_some_iff]
  exact ⟨minDistinctEigenvalues_compl_pathGraph_three,
    minMultiplicityBipartition_compl_pathGraph_three⟩

/-! ### 3. Order $n = 4$: Self-Complementary Isomorphism and $q(\overline{P_4}) = 4$ -/

/-- The self-complementary vertex permutation $(3, 1, 4, 2)$ ($0$-indexed: `![2, 0, 3, 1]`) on
`Fin 4`. -/
@[expose] def pathComplFourEquiv : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Explicit graph isomorphism $\overline{P_4} \simeq_g P_4$ induced by the vertex order
$3, 1, 4, 2$. -/
@[expose] def pathComplFourIso : (SimpleGraph.pathGraph 4)ᶜ ≃g SimpleGraph.pathGraph 4 where
  toEquiv := pathComplFourEquiv
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- The minimum rank of $\overline{P_4}$ over any field $K$ is $3$. -/
theorem minRank_compl_pathGraph_four (K : Type*) [Field K] :
    ((SimpleGraph.pathGraph 4)ᶜ).minRank K = 3 := by
  rw [SimpleGraph.minRank_iso_eq pathComplFourIso K, SimpleGraph.minRank_pathGraph]

/-- A matrix `A : Matrix (Fin n) (Fin n) R` belongs to `(SimpleGraph.pathGraph n).symmPattern R`
if and only if `A` is symmetric and irreducible tridiagonal (`Matrix.IsIrredTridiagonal`). -/
theorem mem_symmPattern_pathGraph_iff_isSymm_isIrredTridiagonal
    {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R} :
    A ∈ (SimpleGraph.pathGraph n).symmPattern R ↔ A.IsSymm ∧ A.IsIrredTridiagonal := by
  rw [SimpleGraph.mem_symmPattern_iff, Matrix.isIrredTridiagonal_iff, Matrix.isTridiagonal_iff]
  constructor
  · rintro ⟨hSymm, hpat⟩
    refine ⟨hSymm, ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · have hne : i ≠ j := fun h ↦ by
        subst h
        exact absurd hij (by omega)
      have hnadj : ¬ (SimpleGraph.pathGraph n).Adj i j := by
        rw [SimpleGraph.pathGraph_adj]
        omega
      exact not_ne_iff.mp ((hpat i j hne).not.mpr hnadj)
    · have hne : i ≠ j := fun h ↦ by
        subst h
        omega
      exact (hpat i j hne).mpr (by rw [SimpleGraph.pathGraph_adj]; exact Or.inl hij)
    · have hne : i ≠ j := fun h ↦ by
        subst h
        omega
      exact (hpat i j hne).mpr (by rw [SimpleGraph.pathGraph_adj]; exact Or.inr hij)
  · rintro ⟨hSymm, htri, hsup, hsub⟩
    refine ⟨hSymm, fun i j hij ↦ ?_⟩
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · intro hne
      by_contra hnadj
      have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have hdist : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by omega
      exact hne (htri i j hdist)
    · rintro (h | h)
      · exact hsup i j h
      · exact hsub i j h

/-- **Eigenvector coordinate recursion** for a symmetric irreducible tridiagonal real matrix:
for fixed eigenvalue `μ`, if the first coordinate `v ⟨0, hn⟩` of a `μ`-eigenvector `v` vanishes,
then the nonzero subdiagonal/superdiagonal entries force every subsequent coordinate to vanish. -/
theorem eigenvector_coord_eq_zero_of_zero_eq_zero_of_isSymm_of_isIrredTridiagonal
    {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : A.IsSymm) (hIrr : A.IsIrredTridiagonal) {μ : ℝ} {v : Fin n → ℝ}
    (hv : A *ᵥ v = μ • v) (hv0 : v ⟨0, hn⟩ = 0) :
    ∀ k : Fin n, v k = 0 := by
  have hcoord : ∀ (m k : ℕ) (hk : k < n), k ≤ m → v ⟨k, hk⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk hkm
      have hk0 : k = 0 := by omega
      subst hk0
      exact hv0
    | succ m ih =>
      intro k hk hkm
      by_cases hkm' : k ≤ m
      · exact ih k hk hkm'
      · have hk_eq : k = m + 1 := by omega
        subst hk_eq
        let im : Fin n := ⟨m, by omega⟩
        let im1 : Fin n := ⟨m + 1, hk⟩
        have hrow := congrFun hv im
        have hvim : v im = 0 := ih m (by omega) le_rfl
        have hsum : (A *ᵥ v) im = A im im1 * v im1 := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single im1]
          · intro j _ hjne
            by_cases hjle : (j : ℕ) ≤ m
            · have hvj : v j = 0 := ih j.val j.isLt hjle
              rw [hvj, mul_zero]
            · have hjne_val : (j : ℕ) ≠ m + 1 := fun h ↦ hjne (Fin.ext h)
              have hdist : (im : ℕ) + 1 < (j : ℕ) := by
                dsimp [im]
                omega
              have hA0 : A im j = 0 :=
                (Matrix.isTridiagonal_iff.mp hIrr.isTridiagonal) im j (Or.inl hdist)
              rw [hA0, zero_mul]
          · simp
        have hrhs : (μ • v) im = 0 := by
          simp [hvim]
        rw [hsum, hrhs] at hrow
        have hsub : A im1 im ≠ 0 := hIrr.subdiag_ne_zero rfl
        have hsup_eq : A im im1 = A im1 im := congrFun (congrFun hSymm.eq im1) im
        rw [hsup_eq] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left hsub
  intro k
  exact hcoord k.val k.val k.isLt le_rfl

/-- Every eigenspace of a real symmetric irreducible tridiagonal matrix has dimension at most
one. -/
theorem finrank_eigenspace_le_one_of_isSymm_of_isIrredTridiagonal
    {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : A.IsSymm) (hIrr : A.IsIrredTridiagonal) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace A.mulVecLin μ) ≤ 1 := by
  let eval0 : Module.End.eigenspace A.mulVecLin μ →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.1 ⟨0, hn⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective eval0 := by
    rw [injective_iff_map_eq_zero]
    intro v hv0
    have hv_eig : A *ᵥ v.1 = μ • v.1 := by
      simpa [Matrix.mulVecLin_apply] using (Module.End.mem_eigenspace_iff).mp v.2
    have hcoord := eigenvector_coord_eq_zero_of_zero_eq_zero_of_isSymm_of_isIrredTridiagonal
      hn hSymm hIrr hv_eig hv0
    exact Subtype.ext (funext hcoord)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Symmetry plus at-most-one-dimensional eigenspaces implies all eigenvalues of a real symmetric
irreducible tridiagonal matrix are pairwise distinct. -/
theorem eigenvalues_injective_of_isSymm_of_isIrredTridiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hIrr : A.IsIrredTridiagonal) :
    Function.Injective
      (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_iff_isSymm.mpr hSymm)) := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  intro j k hjk_eig
  by_contra hjk
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    exact Fin.elim0 j
  let Q : Matrix (Fin n) (Fin n) ℝ := hHerm.eigenvectorUnitary
  have hstarQ : star Q = Qᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQTQ : Qᵀ * Q = 1 := by
    rw [← hstarQ]
    exact Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hspec : A = Q * Matrix.diagonal hHerm.eigenvalues * Qᵀ := by
    have hst := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    change A = Q * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * star Q at hst
    rwa [hstarQ] at hst
  have hAQ : A * Q = Q * Matrix.diagonal hHerm.eigenvalues := by
    calc
      A * Q = (Q * Matrix.diagonal hHerm.eigenvalues * Qᵀ) * Q := congrArg (· * Q) hspec
      _ = Q * Matrix.diagonal hHerm.eigenvalues * (Qᵀ * Q) := by rw [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal hHerm.eigenvalues := by rw [hQTQ, Matrix.mul_one]
  let colVec : Fin n → Fin n → ℝ := fun idx r ↦ Q r idx
  have hcol_eig : ∀ idx : Fin n, A *ᵥ colVec idx = hHerm.eigenvalues idx • colVec idx := by
    intro idx
    ext r
    have h := congrFun (congrFun hAQ r) idx
    simpa [colVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
      using h
  have hcol_dot : ∀ i₁ i₂ : Fin n, colVec i₁ ⬝ᵥ colVec i₂ = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    have h := congrFun (congrFun hQTQ i₁) i₂
    simpa [colVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using h
  let μ : ℝ := hHerm.eigenvalues j
  have hvj_mem : colVec j ∈ Module.End.eigenspace A.mulVecLin μ := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact hcol_eig j
  have hvk_mem : colVec k ∈ Module.End.eigenspace A.mulVecLin μ := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    dsimp [μ]
    rw [hjk_eig]
    exact hcol_eig k
  let ej : Module.End.eigenspace A.mulVecLin μ := ⟨colVec j, hvj_mem⟩
  let ek : Module.End.eigenspace A.mulVecLin μ := ⟨colVec k, hvk_mem⟩
  have hkj : k ≠ j := fun h ↦ hjk h.symm
  have hli : LinearIndependent ℝ ![ej, ek] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_vec : c 0 • colVec j + c 1 • colVec k = 0 := by
      have hc' := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, ej, ek] using hc'
    have hc0 : c 0 = 0 := by
      have hdot := congrArg (· ⬝ᵥ colVec j) hc_vec
      simpa [add_dotProduct, smul_dotProduct, zero_dotProduct, hcol_dot, hkj] using hdot
    have hc1 : c 1 = 0 := by
      have hdot := congrArg (· ⬝ᵥ colVec k) hc_vec
      simpa [add_dotProduct, smul_dotProduct, zero_dotProduct, hcol_dot, hjk] using hdot
    intro idx
    fin_cases idx
    · exact hc0
    · exact hc1
  have hcard_le : 2 ≤ Module.finrank ℝ (Module.End.eigenspace A.mulVecLin μ) := by
    simpa using hli.fintype_card_le_finrank
  have hle_one := finrank_eigenspace_le_one_of_isSymm_of_isIrredTridiagonal hn hSymm hIrr μ
  omega

/-- Every real symmetric irreducible tridiagonal matrix has algebraically simple spectrum
(`Module.End.HasSimpleSpectrum`). -/
theorem hasSimpleSpectrum_of_isSymm_of_isIrredTridiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hIrr : A.IsIrredTridiagonal) :
    Module.End.HasSimpleSpectrum A.mulVecLin := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hinj := eigenvalues_injective_of_isSymm_of_isIrredTridiagonal hSymm hIrr
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) A.mulVecLin =
      A := by
    ext i j
    simp [Matrix.mulVec_single]
  have hcp : A.mulVecLin.charpoly = ∏ i : Fin n, (X - C (hHerm.eigenvalues i)) := by
    rw [← LinearMap.charpoly_toMatrix A.mulVecLin (Pi.basisFun ℝ (Fin n)), hmat, hHerm.charpoly_eq]
    simp
  rw [Module.End.hasSimpleSpectrum_iff, hcp]
  exact ⟨Splits.prod fun i _ ↦ Splits.X_sub_C _, separable_prod_X_sub_C_iff.mpr hinj⟩

/-- Every real symmetric irreducible tridiagonal `n × n` matrix has exactly `n` distinct real
eigenvalues. -/
theorem ncard_spectrum_eq_card_of_isSymm_of_isIrredTridiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hIrr : A.IsIrredTridiagonal) :
    (spectrum ℝ A.mulVecLin).ncard = n := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hinj := eigenvalues_injective_of_isSymm_of_isIrredTridiagonal hSymm hIrr
  rw [Matrix.spectrum_real_mulVecLin_eq, hHerm.spectrum_real_eq_range_eigenvalues,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Direct tridiagonal proof that $q(P_n) = n$ for all $n \in \mathbb{N}$ via eigenvector
recursion and spectral simplicity. -/
theorem minDistinctEigenvalues_pathGraph_direct (n : ℕ) :
    (SimpleGraph.pathGraph n).minDistinctEigenvalues = n := by
  refine le_antisymm ?_ ?_
  · simp
  · rw [SimpleGraph.le_minDistinctEigenvalues_iff]
    intro A hA
    obtain ⟨hSymm, hIrr⟩ := mem_symmPattern_pathGraph_iff_isSymm_isIrredTridiagonal.mp hA
    rw [ncard_spectrum_eq_card_of_isSymm_of_isIrredTridiagonal hSymm hIrr]

/-- For $n = 4$, $q(\overline{P_4}) = 4$. -/
theorem minDistinctEigenvalues_compl_pathGraph_four :
    ((SimpleGraph.pathGraph 4)ᶜ).minDistinctEigenvalues = 4 := by
  rw [pathComplFourIso.minDistinctEigenvalues_eq, minDistinctEigenvalues_pathGraph_direct]

/-- Every matrix $A \in \mathcal{S}(\overline{P_4})$ has simple spectrum (four distinct real
eigenvalues). -/
theorem ncard_spectrum_eq_four_of_mem_symmPattern_compl_pathGraph_four
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ ((SimpleGraph.pathGraph 4)ᶜ).symmPattern ℝ) :
    (spectrum ℝ A.mulVecLin).ncard = 4 := by
  refine le_antisymm ?_ ?_
  · simpa using Matrix.ncard_spectrum_real_mulVecLin_le_card A
  · have hle := SimpleGraph.minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hA
    rwa [minDistinctEigenvalues_compl_pathGraph_four] at hle

/-- No multiplicity bipartition is achievable by $\overline{P_4}$. -/
theorem not_isAchievableBipartition_compl_pathGraph_four (k : ℕ) :
    ¬ IsAchievableBipartition ((SimpleGraph.pathGraph 4)ᶜ) k := by
  intro hk
  have h2 := minDistinctEigenvalues_eq_two_of_isAchievableBipartition
    (compl_pathGraph_ne_bot (by decide)) hk
  rw [minDistinctEigenvalues_compl_pathGraph_four] at h2
  norm_num at h2

/-- For $n = 4$, $MB(\overline{P_4})$ is undefined (`none`). -/
@[simp]
theorem minMultiplicityBipartition?_compl_pathGraph_four :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph 4)ᶜ) = none := by
  rw [minMultiplicityBipartition?_eq_none_iff, minDistinctEigenvalues_compl_pathGraph_four]
  decide

/-! ### 4. Order $n = 5$: Projection Obstruction, Matrix `(5.1)`, and $q(\overline{P_5}) = 3$ -/

/-- No multiplicity bipartition is achievable by $\overline{P_5}$ because any achievable
bipartition $[5 - k, k]$ satisfies $k \le \lfloor 5 / 2 \rfloor = 2$, whereas the rank-one and
rank-two obstructions require $k \ge 3$. -/
theorem not_isAchievableBipartition_compl_pathGraph_five (k : ℕ) :
    ¬ IsAchievableBipartition ((SimpleGraph.pathGraph 5)ᶜ) k := by
  intro hk
  have hle : k ≤ 2 := by
    have h := hk.2.1
    rw [Fintype.card_fin] at h
    omega
  have hge : 3 ≤ k :=
    three_le_of_isAchievableBipartition_compl_pathGraph (by decide) hk
  omega

/-- $q(\overline{P_5}) \ne 2$, since $q(\overline{P_5}) = 2$ would produce an achievable
multiplicity bipartition of $\overline{P_5}$. -/
theorem minDistinctEigenvalues_compl_pathGraph_five_ne_two :
    ((SimpleGraph.pathGraph 5)ᶜ).minDistinctEigenvalues ≠ 2 := by
  intro h2
  obtain ⟨k, hk⟩ := exists_isAchievableBipartition_of_minDistinctEigenvalues_eq_two h2
  exact not_isAchievableBipartition_compl_pathGraph_five k hk

/-- $q(\overline{P_5}) \ge 3$. -/
theorem three_le_minDistinctEigenvalues_compl_pathGraph_five :
    3 ≤ ((SimpleGraph.pathGraph 5)ᶜ).minDistinctEigenvalues := by
  have hge1 : 1 ≤ ((SimpleGraph.pathGraph 5)ᶜ).minDistinctEigenvalues :=
    SimpleGraph.one_le_minDistinctEigenvalues _
  have hne1 : ((SimpleGraph.pathGraph 5)ᶜ).minDistinctEigenvalues ≠ 1 := by
    rw [ne_eq, SimpleGraph.minDistinctEigenvalues_eq_one_iff_eq_bot]
    exact compl_pathGraph_ne_bot (by decide)
  have hne2 := minDistinctEigenvalues_compl_pathGraph_five_ne_two
  omega

/-- The integer matrix $4A$ realizing $\overline{P_5}$ with three distinct eigenvalues. -/
@[expose] def p5ComplIntMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 5, 4, 3;
     0, 0, 0, 2, 4;
     5, 0, 0, 0, 5;
     4, 2, 0, 0, 0;
     3, 4, 5, 0, 0]

/-- The exact realization matrix $A = \frac{1}{4}$ `p5ComplIntMatrix` $\in
\mathcal{S}(\overline{P_5})$ on five vertices. -/
@[expose] noncomputable def p5ComplMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 4 : ℝ) • p5ComplIntMatrix.map (Int.castRingHom ℝ)

private lemma p5ComplIntMatrix_isSymm : p5ComplIntMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma p5ComplIntMatrix_ne_zero_iff (i j : Fin 5) (hij : i ≠ j) :
    p5ComplIntMatrix i j ≠ 0 ↔ ((SimpleGraph.pathGraph 5)ᶜ).Adj i j := by
  revert hij
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix `p5ComplMatrix` belongs to $\mathcal{S}(\overline{P_5})$. -/
theorem p5ComplMatrix_mem_symmPattern :
    p5ComplMatrix ∈ ((SimpleGraph.pathGraph 5)ᶜ).symmPattern ℝ := by
  refine SimpleGraph.smul_mem_symmPattern _ ℝ (by norm_num) ?_
  rw [SimpleGraph.mem_symmPattern_iff]
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · ext r c
    have h := congrFun (congrFun p5ComplIntMatrix_isSymm r) c
    simpa using congrArg (Int.cast : ℤ → ℝ) h
  · change (p5ComplIntMatrix i j : ℝ) ≠ 0 ↔ ((SimpleGraph.pathGraph 5)ᶜ).Adj i j
    rw [ne_eq, Int.cast_eq_zero, ← ne_eq]
    exact p5ComplIntMatrix_ne_zero_iff i j hij

private def p5BasisIntMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2, -1,  1,  1,  0;
      1,  2, -1, -2,  1;
      2,  0,  0,  0, -1;
      1, -2,  1, -2,  1;
      2,  1, -1,  1,  0]

private def p5BasisAdjIntMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 4,   2,   4,   2,   4;
     14,  14,   0, -14, -14;
     28,  14,   0, -14, -28;
      6,  -4,  -8,  -4,   6;
      8,   4, -20,   4,   8]

private def p5BlockIntMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![10,   0,  0,   0,  0;
      0,  -5, -1,   0,  0;
      0, -10,  0,   0,  0;
      0,   0,  0,  -5, -1;
      0,   0,  0, -10,  0]

private lemma p5BasisAdjIntMatrix_mul :
    p5BasisAdjIntMatrix * p5BasisIntMatrix =
      (28 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide

private lemma p5BasisAdjIntMatrix_conj :
    p5BasisAdjIntMatrix * p5ComplIntMatrix * p5BasisIntMatrix =
      (28 : ℤ) • p5BlockIntMatrix := by
  decide

private noncomputable def p5Block0 : Matrix (Fin 1) (Fin 1) ℝ :=
  !![5 / 2]

private noncomputable def p5Block1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-5 / 4, -1 / 4;
     -5 / 2,      0]

private noncomputable def p5BlockMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 4 : ℝ) • p5BlockIntMatrix.map (Int.castRingHom ℝ)

private def p5BlockEquiv : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 5 where
  toFun
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr 0) => 1
    | Sum.inl (Sum.inr 1) => 2
    | Sum.inr 0 => 3
    | Sum.inr 1 => 4
  invFun :=
    ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr 0, Sum.inr 1]
  left_inv x := by rcases x with (x | x) | x <;> fin_cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma p5BlockMatrix_eq_reindex_fromBlocks :
    p5BlockMatrix =
      (Matrix.fromBlocks (Matrix.fromBlocks p5Block0 0 0 p5Block1) 0 0 p5Block1).reindex
        p5BlockEquiv p5BlockEquiv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p5BlockMatrix, p5BlockIntMatrix, p5Block0, p5Block1, p5BlockEquiv] <;>
    norm_num

private lemma p5Block0_charpoly :
    p5Block0.charpoly = X - C (5 / 2 : ℝ) := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [p5Block0, Matrix.charmatrix]

private lemma p5Block1_charpoly :
    p5Block1.charpoly = X ^ 2 + C (5 / 4 : ℝ) * X - C (5 / 8 : ℝ) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [p5Block1, Matrix.charmatrix, Fin.isValue, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
    one_ne_zero, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sub_zero, zero_sub]
  have h1 : C (-5 / 4 : ℝ) = -C (5 / 4 : ℝ) := by rw [← C_neg]; norm_num
  have h2 : -C (-1 / 4 : ℝ) * -C (-5 / 2 : ℝ) = C (5 / 8 : ℝ) := by
    rw [neg_mul_neg, ← C_mul]
    norm_num
  rw [h1, h2]
  ring

private lemma p5BlockMatrix_charpoly :
    p5BlockMatrix.charpoly =
      (X - C (5 / 2 : ℝ)) * (X ^ 2 + C (5 / 4 : ℝ) * X - C (5 / 8 : ℝ)) ^ 2 := by
  rw [p5BlockMatrix_eq_reindex_fromBlocks, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
    p5Block0_charpoly, p5Block1_charpoly]
  ring

private lemma charpoly_eq_of_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A D P PInv : Matrix n n ℝ} (hInv : PInv * P = 1) (hConj : PInv * A * P = D) :
    A.charpoly = D.charpoly := by
  have hP : (C.mapMatrix PInv : Matrix n n ℝ[X]) * C.mapMatrix P = 1 := by
    rw [← map_mul, hInv, map_one]
  have hD : (C.mapMatrix PInv : Matrix n n ℝ[X]) * C.mapMatrix A * C.mapMatrix P =
      C.mapMatrix D := by
    rw [← map_mul, ← map_mul, hConj]
  have hcm : (C.mapMatrix PInv : Matrix n n ℝ[X]) * A.charmatrix * C.mapMatrix P =
      D.charmatrix := by
    simp only [Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul]
    rw [hD]
    congr 1
    rw [Matrix.mul_assoc,
      Matrix.scalar_commute X (fun p ↦ Commute.all X p) (C.mapMatrix P), ← Matrix.mul_assoc, hP,
      Matrix.one_mul]
  have hdet := congrArg Matrix.det hcm
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm _ A.charmatrix.det _, ← Matrix.det_mul, hP,
    Matrix.det_one, one_mul] at hdet
  exact hdet

/-- Characteristic polynomial of the matrix `p5ComplMatrix`:
$\chi_A(t) = (t - \frac{5}{2})(t^2 + \frac{5}{4}t - \frac{5}{8})^2$. -/
theorem p5ComplMatrix_charpoly :
    p5ComplMatrix.charpoly =
      (X - C (5 / 2 : ℝ)) * (X ^ 2 + C (5 / 4 : ℝ) * X - C (5 / 8 : ℝ)) ^ 2 := by
  have hInv :
      ((28 : ℝ)⁻¹ • p5BasisAdjIntMatrix.map (Int.castRingHom ℝ)) *
        p5BasisIntMatrix.map (Int.castRingHom ℝ) = 1 := by
    have hmul :
        (p5BasisAdjIntMatrix * p5BasisIntMatrix).map (Int.castRingHom ℝ) =
          ((28 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ)).map (Int.castRingHom ℝ) :=
      congrArg (Matrix.map · (Int.castRingHom ℝ)) p5BasisAdjIntMatrix_mul
    rw [Matrix.map_mul] at hmul
    rw [Matrix.smul_mul, hmul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num
  have hConj :
      ((28 : ℝ)⁻¹ • p5BasisAdjIntMatrix.map (Int.castRingHom ℝ)) * p5ComplMatrix *
        p5BasisIntMatrix.map (Int.castRingHom ℝ) = p5BlockMatrix := by
    have hmul :
        (p5BasisAdjIntMatrix * p5ComplIntMatrix * p5BasisIntMatrix).map (Int.castRingHom ℝ) =
          ((28 : ℤ) • p5BlockIntMatrix).map (Int.castRingHom ℝ) :=
      congrArg (Matrix.map · (Int.castRingHom ℝ)) p5BasisAdjIntMatrix_conj
    rw [Matrix.map_mul, Matrix.map_mul] at hmul
    rw [p5ComplMatrix, p5BlockMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, hmul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
    ring
  rw [charpoly_eq_of_conj hInv hConj, p5BlockMatrix_charpoly]

private lemma quad_factor_eq_zero_iff (μ : ℝ) :
    μ ^ 2 + 5 / 4 * μ - 5 / 8 = 0 ↔
      μ = (-5 + Real.sqrt 65) / 8 ∨ μ = (-5 - Real.sqrt 65) / 8 := by
  have hsq : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hfac :
      μ ^ 2 + 5 / 4 * μ - 5 / 8 =
        (μ - (-5 + Real.sqrt 65) / 8) * (μ - (-5 - Real.sqrt 65) / 8) := by
    calc
      μ ^ 2 + 5 / 4 * μ - 5 / 8
        = (μ + 5 / 8) ^ 2 - 65 / 64 := by ring
      _ = (μ + 5 / 8) ^ 2 - (Real.sqrt 65 ^ 2) / 64 := by rw [hsq]
      _ = (μ - (-5 + Real.sqrt 65) / 8) * (μ - (-5 - Real.sqrt 65) / 8) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The operator spectrum of `p5ComplMatrix` consists of the three eigenvalues
$5/2$, $(-5 + \sqrt{65})/8$, and $(-5 - \sqrt{65})/8$. -/
theorem spectrum_p5ComplMatrix_mulVecLin :
    spectrum ℝ p5ComplMatrix.mulVecLin =
      {5 / 2, (-5 + Real.sqrt 65) / 8, (-5 - Real.sqrt 65) / 8} := by
  ext μ
  rw [Matrix.mem_spectrum_real_mulVecLin_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    p5ComplMatrix_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [sub_eq_zero, quad_factor_eq_zero_iff]

private lemma eight_lt_sqrt_65 : (8 : ℝ) < Real.sqrt 65 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt_65_lt_nine : Real.sqrt 65 < 9 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- The three eigenvalues of `p5ComplMatrix` are strictly increasing and therefore pairwise
distinct: `(-5 - √65) / 8 < (-5 + √65) / 8 < 5 / 2`. -/
theorem p5ComplMatrix_eigenvalues_strictMono :
    StrictMono ![(-5 - Real.sqrt 65) / 8, (-5 + Real.sqrt 65) / 8, (5 / 2 : ℝ)] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp; linarith [eight_lt_sqrt_65, sqrt_65_lt_nine])

/-- The operator spectrum of `p5ComplMatrix` has exact cardinality `3`. -/
theorem ncard_spectrum_p5ComplMatrix_mulVecLin :
    (spectrum ℝ p5ComplMatrix.mulVecLin).ncard = 3 := by
  have hrange :
      spectrum ℝ p5ComplMatrix.mulVecLin =
        Set.range ![(-5 - Real.sqrt 65) / 8, (-5 + Real.sqrt 65) / 8, (5 / 2 : ℝ)] := by
    ext μ
    rw [spectrum_p5ComplMatrix_mulVecLin]
    simp
  rw [hrange, Set.ncard_range_of_injective p5ComplMatrix_eigenvalues_strictMono.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For $n = 5$, $q(\overline{P_5}) \le 3$, witnessed by `p5ComplMatrix`. -/
theorem minDistinctEigenvalues_compl_pathGraph_five_le_three :
    ((SimpleGraph.pathGraph 5)ᶜ).minDistinctEigenvalues ≤ 3 := by
  have hle :=
    SimpleGraph.minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin p5ComplMatrix_mem_symmPattern
  rwa [ncard_spectrum_p5ComplMatrix_mulVecLin] at hle

/-- For $n = 5$, $q(\overline{P_5}) = 3$. -/
theorem minDistinctEigenvalues_compl_pathGraph_five :
    ((SimpleGraph.pathGraph 5)ᶜ).minDistinctEigenvalues = 3 :=
  le_antisymm
    minDistinctEigenvalues_compl_pathGraph_five_le_three
    three_le_minDistinctEigenvalues_compl_pathGraph_five

/-- For $n = 5$, $MB(\overline{P_5})$ is undefined (`none`). -/
theorem minMultiplicityBipartition?_compl_pathGraph_five :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph 5)ᶜ) = none := by
  rw [minMultiplicityBipartition?_eq_none_iff, minDistinctEigenvalues_compl_pathGraph_five]
  decide

/-! ### 5. Proposition 5.1 and Complete Classification (Equation 5.2) -/

/-- **Small orders summary**: for paths of orders $3, 4, 5$,
$q(\overline{P_3}) = 2$ and $MB(\overline{P_3}) = 1$, whereas $q(\overline{P_4}) = 4$ and
$q(\overline{P_5}) = 3$, so $MB(\overline{P_4})$ and $MB(\overline{P_5})$ are undefined
(`none`). -/
theorem small_orders_compl_pathGraph :
    (((SimpleGraph.pathGraph 3)ᶜ).minDistinctEigenvalues = 2 ∧
      minMultiplicityBipartition ((SimpleGraph.pathGraph 3)ᶜ) = 1 ∧
      minMultiplicityBipartition? ((SimpleGraph.pathGraph 3)ᶜ) = some 1) ∧
    (((SimpleGraph.pathGraph 4)ᶜ).minDistinctEigenvalues = 4 ∧
      minMultiplicityBipartition? ((SimpleGraph.pathGraph 4)ᶜ) = none) ∧
    (((SimpleGraph.pathGraph 5)ᶜ).minDistinctEigenvalues = 3 ∧
      minMultiplicityBipartition? ((SimpleGraph.pathGraph 5)ᶜ) = none) :=
  ⟨⟨minDistinctEigenvalues_compl_pathGraph_three,
    minMultiplicityBipartition_compl_pathGraph_three,
    minMultiplicityBipartition?_compl_pathGraph_three⟩,
   ⟨minDistinctEigenvalues_compl_pathGraph_four,
    minMultiplicityBipartition?_compl_pathGraph_four⟩,
   ⟨minDistinctEigenvalues_compl_pathGraph_five,
    minMultiplicityBipartition?_compl_pathGraph_five⟩⟩

/-- Complete classification of $MB(\overline{P_n})$ for $n \ge 3$:
- `some 1` for $n = 3$;
- `none` (undefined) for $n = 4, 5$;
- `some 3` for $n \ge 6$. -/
theorem minMultiplicityBipartition?_compl_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph n)ᶜ) =
      if n = 3 then some 1
      else if n = 4 ∨ n = 5 then none
      else some 3 := by
  by_cases h3 : n = 3
  · subst h3
    simp [minMultiplicityBipartition?_compl_pathGraph_three]
  by_cases h45 : n = 4 ∨ n = 5
  · rcases h45 with rfl | rfl <;>
      simp [minMultiplicityBipartition?_compl_pathGraph_four,
        minMultiplicityBipartition?_compl_pathGraph_five]
  · have hn6 : 6 ≤ n := by omega
    simp [h3, h45, minMultiplicityBipartition?_compl_pathGraph_of_six_le hn6]

/-- Complete classification of `minMultiplicityBipartition? ((SimpleGraph.pathGraph n)ᶜ)` for all
$n \in \mathbb{N}$:
- `some 1` for $n = 3$;
- `some 3` for $n \ge 6$;
- `none` for $n \in \{0, 1, 2, 4, 5\}$. -/
theorem minMultiplicityBipartition?_compl_pathGraph (n : ℕ) :
    minMultiplicityBipartition? ((SimpleGraph.pathGraph n)ᶜ) =
      if n = 3 then some 1
      else if 6 ≤ n then some 3
      else none := by
  by_cases h3 : n = 3
  · subst h3
    simp [minMultiplicityBipartition?_compl_pathGraph_three]
  by_cases h6 : 6 ≤ n
  · simp [h3, h6, minMultiplicityBipartition?_compl_pathGraph_of_six_le h6]
  · simp only [h3, h6, ↓reduceIte]
    have hcases : n ≤ 2 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with hle2 | rfl | rfl
    · exact minMultiplicityBipartition?_compl_pathGraph_of_le_two hle2
    · exact minMultiplicityBipartition?_compl_pathGraph_four
    · exact minMultiplicityBipartition?_compl_pathGraph_five

/-- Complete classification of $q(\overline{P_n})$ (`minDistinctEigenvalues`) for all positive
orders $n \ge 1$:
- $1$ for $n \in \{1, 2\}$;
- $4$ for $n = 4$;
- $3$ for $n = 5$;
- $2$ for $n = 3$ and all $n \ge 6$. -/
theorem minDistinctEigenvalues_compl_pathGraph_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ((SimpleGraph.pathGraph n)ᶜ).minDistinctEigenvalues =
      if n ≤ 2 then 1
      else if n = 4 then 4
      else if n = 5 then 3
      else 2 := by
  by_cases h2 : n ≤ 2
  · have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl <;>
      simp [minDistinctEigenvalues_compl_pathGraph_one, minDistinctEigenvalues_compl_pathGraph_two]
  by_cases h4 : n = 4
  · subst h4
    simp [minDistinctEigenvalues_compl_pathGraph_four]
  by_cases h5 : n = 5
  · subst h5
    simp [minDistinctEigenvalues_compl_pathGraph_five]
  · simp only [h2, h4, h5, ↓reduceIte]
    have h36 : n = 3 ∨ 6 ≤ n := by omega
    rcases h36 with rfl | h6
    · exact minDistinctEigenvalues_compl_pathGraph_three
    · exact minDistinctEigenvalues_compl_pathGraph_of_six_le h6

end Papers.arxiv_2608_27227
