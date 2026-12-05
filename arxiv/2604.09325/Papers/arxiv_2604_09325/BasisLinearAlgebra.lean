module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elise Bonnet-Weill, Virginie Ehrlacher,
   and Luca Nenna, "A reduced-order model for parametrized Optimal Transport problems",
   arXiv:2604.09325v1, https://arxiv.org/abs/2604.09325v1. Original paper copyright (c) 2026
   Elise Bonnet-Weill, Virginie Ehrlacher, Luca Nenna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Deim

/-!
# Reduced-Basis Linear Algebra, Gram–Schmidt Orthogonalization, and EIM

Linear-algebraic foundations for reduced-order modeling of parametrized discrete optimal
transport problems: column-family matrix builders, rank-preserving right/left factorization and
composition invariance, the recursive Gram–Schmidt algorithm with upper-triangular full-rank
projections, and the Empirical Interpolation Method (EIM) with unit lower-triangular systems,
greedy offline basis and source-index selection, and $O(M^{\mathrm{eim}} K_y)$ online pairing
algebra.

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- **Column-family matrices & rank-preserving factorizations**:
  `colMatrix`, `colMatrix_def`, `colMatrix_apply`, `col_colMatrix`,
  `colMatrix_mulVec`, `colMatrix_mulVec_eq_sum`, `transpose_colMatrix_mulVec`,
  `transpose_colMatrix_mul_colMatrix`, `exists_mul_eq_self_of_rank_eq`,
  `iff_exists_mul_eq_self`, `exists_left_mul_eq_self_of_rank_eq`,
  `iff_exists_left_mul_eq_self`, `ker_mulVecLin_eq_of_rank_mul_eq`,
  `rank_mul_mul_eq_of_rank_mul_eq`.
- **Gram–Schmidt algorithm & rank preservation**:
  `gramSchmidtVec`, `gramSchmidtVec_def`, `gramSchmidtVec_eq_sub_sum`,
  `gramSchmidtVec_zero`, `gramSchmidtMatrix`, `gramSchmidtMatrix_def`,
  `gramSchmidtMatrix_apply`, `col_gramSchmidtMatrix`,
  `gramSchmidtVec_dotProduct_eq_zero_of_ne`, `span_gramSchmidtVec_Iic_eq`,
  `span_gramSchmidtVec_Iio_eq`, `span_gramSchmidtVec_eq`,
  `gramSchmidtVec_dotProduct_lt_eq_zero`, `gramSchmidtVec_mem_orthogonal_span_Iio`,
  `gramSchmidtVec_dotProduct_self_eq_norm_sq`, `gramSchmidtVec_ne_zero`,
  `gramSchmidtVec_linearIndependent`, `gramSchmidtVec_dotProduct_self_pos`,
  `gramSchmidtVec_dotProduct_self_ne_zero`,
  `blockTriangular_transpose_gramSchmidtMatrix_mul_colMatrix`,
  `isUnit_transpose_gramSchmidtMatrix_mul_colMatrix`,
  `rank_transpose_gramSchmidtMatrix_mul_colMatrix`,
  `rank_transpose_gramSchmidtMatrix_mul_colMatrix_eq_rank`,
  `rank_transpose_gramSchmidtMatrix_mul_of_col_mem_span`.
- **Empirical Interpolation Method (EIM)**:
  `IsEIMTriangularBasis`, `isEIMTriangularBasis_def`,
  `IsEIMTriangularBasis.diag`, `IsEIMTriangularBasis.offDiag`,
  `isEIMTriangularBasis_fin_zero`, `eimSystemMatrix`, `eimSystemMatrix_def`,
  `eimSystemMatrix_apply`, `eimSystemMatrix_eq_transpose_deimSelectionMatrix_mul`,
  `isLowerTriangular_eimSystemMatrix`, `det_eimSystemMatrix_eq_one`,
  `isUnit_eimSystemMatrix`, `IsEIMTriangularBasis.injective_indices`,
  `IsEIMTriangularBasis.linearIndependent`, `eimCoeffs`, `eimCoeffs_def`,
  `eimInterpolantFromVals`, `eimInterpolantFromVals_def`,
  `eimInterpolantFromVals_eq_sum`, `eimInterpolant`, `eimInterpolant_def`,
  `eimInterpolant_eq_sum`, `eimSystemMatrix_mulVec_eimCoeffs`,
  `eimInterpolantFromVals_apply_magic`, `eimInterpolant_apply_magic`,
  `eimInterpolant_mem_span`, `eimInterpolant_eq_self_of_mem_span`,
  `eimInterpolant_basis`, `eimInterpolant_idempotent`,
  `eimInterpolant_eq_deimProj_mulVec`, `eimResidual`, `eimResidual_def`,
  `eimResidual_apply`, `eimResidual_apply_magic`,
  `eimResidual_eq_zero_iff_mem_span`, `eimGreedyStep`, `eimGreedyStep_def`,
  `isEIMTriangularBasis_snoc`, `isEIMTriangularBasis_eimGreedyStep`,
  `span_eimGreedyStep_eq`, `eimGreedyMaxIdx`, `eimOfflinePrefix`,
  `isEIMTriangularBasis_eimOfflinePrefix`, `eimSourceArgmin`,
  `eimSourceArgmin_le`, `eimSourceIndexSet`, `mem_eimSourceIndexSet`,
  `card_eimSourceIndexSet_le`, `eimSourceIndexSet_inf'_eq_univ_inf'`,
  `eimInterpolantFromVals_dotProduct_sum`, `eimInterpolant_dotProduct_sum`.
- **Non-vacuity witnesses**: `gramSchmidtVec_witness_fin_two`, `eim_witness_fin_two`.

## Source correspondence

- `main.tex` (`arXiv:2604.09325v1`, Sections 3.4 & 4.1):
  - `\label{lemma: A = ABC}`: `exists_mul_eq_self_of_rank_eq`,
    `iff_exists_mul_eq_self`, `exists_left_mul_eq_self_of_rank_eq`,
    `iff_exists_left_mul_eq_self`.
  - `\label{alg: Gram-Schmidt}`: `gramSchmidtVec`, `gramSchmidtVec_eq_sub_sum`,
    `gramSchmidtVec_zero`, `gramSchmidtMatrix`.
  - `\label{lemma: Gram-Schmidt}`: `gramSchmidtVec_dotProduct_eq_zero_of_ne`,
    `span_gramSchmidtVec_Iic_eq`, `span_gramSchmidtVec_eq`,
    `gramSchmidtVec_mem_orthogonal_span_Iio`, `gramSchmidtVec_dotProduct_lt_eq_zero`,
    `gramSchmidtVec_dotProduct_self_eq_norm_sq`, `gramSchmidtVec_dotProduct_self_pos`,
    `gramSchmidtVec_dotProduct_self_ne_zero`.
  - `\label{corollary: GS rk K0}`:
    `blockTriangular_transpose_gramSchmidtMatrix_mul_colMatrix`,
    `isUnit_transpose_gramSchmidtMatrix_mul_colMatrix`,
    `rank_transpose_gramSchmidtMatrix_mul_colMatrix`,
    `rank_transpose_gramSchmidtMatrix_mul_colMatrix_eq_rank`.
  - `\label{lemma: rank condition stable by composition}`: `ker_mulVecLin_eq_of_rank_mul_eq`,
    `rank_mul_mul_eq_of_rank_mul_eq`.
  - `\label{corollary: GS satisfies rank condition}` (algebraic core):
    `rank_transpose_gramSchmidtMatrix_mul_of_col_mem_span`.
  - `\label{alg: EIM}`: `IsEIMTriangularBasis`, `eimSystemMatrix`,
    `det_eimSystemMatrix_eq_one`, `isUnit_eimSystemMatrix`, `eimCoeffs`,
    `eimInterpolantFromVals`, `eimInterpolant`, `eimInterpolant_apply_magic`,
    `eimInterpolant_basis`, `eimInterpolant_eq_deimProj_mulVec`,
    `eimGreedyStep`, `isEIMTriangularBasis_snoc`,
    `isEIMTriangularBasis_eimGreedyStep`, `eimOfflinePrefix`,
    `isEIMTriangularBasis_eimOfflinePrefix`, `eimSourceIndexSet`.
  - `\label{eq: EIM cost}`: `eimInterpolantFromVals_dotProduct_sum`,
    `eimInterpolant_dotProduct_sum`.

## Formalization Notes

Statement and notation discrepancies in `main.tex`
(`arXiv:2604.09325v1`):
1. In the proof of `\label{lemma: A = ABC}`, the index range of $\{\mathbf{f}_i\}$ is printed
   as $1 \le i \le m$ instead of $1 \le d \le D_2$.
2. In the proof of `\label{prop: U and V low rank}` and Section 3.4.2, the ambient transpose
   dimensions of $\widehat{\mathbf{U}}$ are written $\mathbb{R}^{K_x \times \mathcal{N}_x}$ rather
   than $\mathbb{R}^{\mathcal{N}_x \times K_x}$, and `\widehat{\mathbf{U}}` is occasionally written
   `\mathbf{U}` or `\mathbf{W}` for `\widehat{\mathbf{W}}`.
3. In `\label{corollary: GS rk K0}` and `\label{corollary: GS satisfies rank condition}`, the
   basis matrix is printed 0-indexed as
   $(\boldsymbol{\mu}_0 \mid \dots \mid \boldsymbol{\mu}_{K_x})$ (with $K_x + 1$ columns) and
   described as applied to $\{\boldsymbol{\mu}(\boldsymbol{\alpha})\}$, whereas the display and
   proof index the $K_x$ independent basis vectors $1 \le k \le K_x$.
4. In Section 4.1 (`\label{alg: EIM}` and fast $c$-transform), `\arg\min` is written in place of
   `\min` in $\widehat{\boldsymbol{\varphi}}^{\mathrm{Fast-C}}_{*j}$, step 11 of `\label{alg: EIM}`
   (line 1363) maximizes $|\mathbf{g}^{m^{\mathrm{eim}}}_j|$ instead of the residual
   $|(\mathbf{g}^{m^{\mathrm{eim}}} -
   \mathcal{I}_{m^{\mathrm{eim}}-1}[\mathbf{g}^{m^{\mathrm{eim}}}])_j|$ (required so the
   normalization denominator is nonzero; see
   `erratum_alg_EIM_step11_counterexample` in `GaussianBenchmark.lean` for a
   concrete counterexample on $c$-transforms of dual-optimal Kantorovich potentials), line 1373
   subtracts $\mathbf{g}^{m_1}_{j_{m_2}}$ instead of evaluating the $i$-indexed primal potential,
   and line 1374 writes $I^{\mathrm{eim}} \leftarrow \{i_{m_1,m_2}\}$ instead of inserting into
   $I^{\mathrm{eim}}$. Equation `\label{eq: EIM cost}` is an exact equality when
   $\widehat{\boldsymbol{\varphi}}^c$ is replaced by its EIM interpolant.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2604_09325

/-! ### 1. Column-Family Matrices and Rank Factorization Lemmas -/

section ColMatrix

/-- Matrix whose columns are the indexed family of vectors `v : κ → ι → R`. -/
def colMatrix {ι κ R : Type*} (v : κ → ι → R) : Matrix ι κ R :=
  Matrix.of fun i k ↦ v k i

/-- Unfolded definition of `colMatrix`. -/
theorem colMatrix_def {ι κ R : Type*} (v : κ → ι → R) :
    colMatrix v = Matrix.of fun i k ↦ v k i := by rfl

/-- Entrywise evaluation of `colMatrix`. -/
@[simp, grind =] theorem colMatrix_apply {ι κ R : Type*} (v : κ → ι → R) (i : ι) (k : κ) :
    colMatrix v i k = v k i := by rfl

/-- The columns of `colMatrix v` recover `v`. -/
@[simp, grind =] theorem col_colMatrix {ι κ R : Type*} (v : κ → ι → R) :
    (colMatrix v).col = v := by rfl

/-- Multiplying `colMatrix v` on the right by `c` forms the linear combination
`fun i ↦ ∑ k, c k * v k i`. -/
theorem colMatrix_mulVec {ι κ R : Type*} [Fintype κ] [CommSemiring R]
    (v : κ → ι → R) (c : κ → R) :
    colMatrix v *ᵥ c = fun i ↦ ∑ k, c k * v k i := by
  ext i
  simp only [mulVec, dotProduct, colMatrix_apply, mul_comm]

/-- Multiplying `colMatrix v` on the right by `c` equals the vector sum
`∑ k, c k • v k`. -/
theorem colMatrix_mulVec_eq_sum {ι κ R : Type*} [Fintype κ] [CommSemiring R]
    (v : κ → ι → R) (c : κ → R) :
    colMatrix v *ᵥ c = ∑ k, c k • v k := by
  ext i
  simp only [colMatrix_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Multiplying `(colMatrix v)ᵀ` by `x` computes the vector of dot products
`fun k ↦ v k ⬝ᵥ x`. -/
theorem transpose_colMatrix_mulVec {ι κ R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    (v : κ → ι → R) (x : ι → R) :
    (colMatrix v)ᵀ *ᵥ x = fun k ↦ v k ⬝ᵥ x := by
  ext k
  simp only [mulVec, dotProduct, transpose_apply, colMatrix_apply]

/-- Product `(colMatrix u)ᵀ * colMatrix v` has entries `u k₁ ⬝ᵥ v k₂`. -/
theorem transpose_colMatrix_mul_colMatrix {ι κ₁ κ₂ R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] (u : κ₁ → ι → R) (v : κ₂ → ι → R) :
    (colMatrix u)ᵀ * colMatrix v = Matrix.of fun k₁ k₂ ↦ u k₁ ⬝ᵥ v k₂ := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, transpose_apply, colMatrix_apply, of_apply, dotProduct]

end ColMatrix

section RankFactorization

/-- If `(B * E).rank = B.rank` over a field `K`, then `B` factors on the right through `B * E`:
there exists `F` with `B * E * F = B`. -/
theorem exists_mul_eq_self_of_rank_eq {d1 d2 d3 K : Type*} [Field K]
    [Fintype d2] [Fintype d3] {B : Matrix d1 d2 K} {E : Matrix d2 d3 K}
    (hrank : (B * E).rank = B.rank) :
    ∃ F : Matrix d3 d2 K, B * E * F = B := by
  classical
  have hle : LinearMap.range (B * E).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range E.mulVecLin B.mulVecLin
  have : Module.Finite K (LinearMap.range B.mulVecLin) := Module.Finite.range B.mulVecLin
  have hrange : LinearMap.range (B * E).mulVecLin = LinearMap.range B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hrank
  have hcol : ∀ j : d2, ∃ f : d3 → K, (B * E) *ᵥ f = B *ᵥ Pi.single j 1 := fun j ↦ by
    have hmem : B *ᵥ Pi.single j 1 ∈ LinearMap.range (B * E).mulVecLin := by
      rw [hrange]
      exact ⟨Pi.single j 1, rfl⟩
    exact hmem
  choose f hf using hcol
  refine ⟨colMatrix f, ?_⟩
  ext i j
  have hij := congrFun (hf j) i
  simpa only [Matrix.mul_apply, mulVec, dotProduct, colMatrix_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hij

/-- Over a field `K`, `(B * E).rank = B.rank` holds if and only if there exists `F` with
`B * E * F = B`. -/
theorem iff_exists_mul_eq_self {d1 d2 d3 K : Type*} [Field K]
    [Fintype d2] [Fintype d3] (B : Matrix d1 d2 K) (E : Matrix d2 d3 K) :
    (B * E).rank = B.rank ↔ ∃ F : Matrix d3 d2 K, B * E * F = B := by
  refine ⟨exists_mul_eq_self_of_rank_eq, fun ⟨F, hF⟩ ↦ ?_⟩
  refine le_antisymm (Matrix.rank_mul_le_left B E) ?_
  calc B.rank = (B * E * F).rank := by rw [hF]
    _ ≤ (B * E).rank := Matrix.rank_mul_le_left (B * E) F

/-- Left-multiplication transpose corollary: if `(E * B).rank = B.rank` over a field `K`, then
there exists `G` such that `G * (E * B) = B`. -/
theorem exists_left_mul_eq_self_of_rank_eq {d1 d2 d3 K : Type*} [Field K]
    [Fintype d1] [Fintype d2] [Fintype d3] {E : Matrix d1 d2 K} {B : Matrix d2 d3 K}
    (hrank : (E * B).rank = B.rank) :
    ∃ G : Matrix d2 d1 K, G * (E * B) = B := by
  have htr : (Bᵀ * Eᵀ).rank = Bᵀ.rank := by
    rw [← Matrix.transpose_mul, Matrix.rank_transpose, Matrix.rank_transpose, hrank]
  obtain ⟨F, hF⟩ := exists_mul_eq_self_of_rank_eq htr
  refine ⟨Fᵀ, ?_⟩
  have hFtr := congrArg Matrix.transpose hF
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hFtr

/-- Over a field `K`, `(E * B).rank = B.rank` holds if and only if there exists `G` with
`G * (E * B) = B`. -/
theorem iff_exists_left_mul_eq_self {d1 d2 d3 K : Type*} [Field K]
    [Fintype d1] [Fintype d2] [Fintype d3] (E : Matrix d1 d2 K) (B : Matrix d2 d3 K) :
    (E * B).rank = B.rank ↔ ∃ G : Matrix d2 d1 K, G * (E * B) = B := by
  refine ⟨exists_left_mul_eq_self_of_rank_eq, fun ⟨G, hG⟩ ↦ ?_⟩
  refine le_antisymm (Matrix.rank_mul_le_right E B) ?_
  calc B.rank = (G * (E * B)).rank := by rw [hG]
    _ ≤ (E * B).rank := Matrix.rank_mul_le_right G (E * B)

/-- If `(E * F).rank = F.rank` over a field `K`, then `E * F` and `F` have equal `mulVecLin`
kernels. -/
theorem ker_mulVecLin_eq_of_rank_mul_eq {d1 d2 d3 K : Type*} [Field K]
    [Fintype d2] [Fintype d3] {E : Matrix d1 d2 K} {F : Matrix d2 d3 K}
    (hrank : (E * F).rank = F.rank) :
    LinearMap.ker (E * F).mulVecLin = LinearMap.ker F.mulVecLin := by
  have hle : LinearMap.ker F.mulVecLin ≤ LinearMap.ker (E * F).mulVecLin := by
    intro x hx
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hdimF := F.mulVecLin.finrank_range_add_finrank_ker
  have hdimEF := (E * F).mulVecLin.finrank_range_add_finrank_ker
  change F.rank + Module.finrank K (LinearMap.ker F.mulVecLin) =
    Module.finrank K (d3 → K) at hdimF
  change (E * F).rank + Module.finrank K (LinearMap.ker (E * F).mulVecLin) =
    Module.finrank K (d3 → K) at hdimEF
  have hfin : Module.finrank K (LinearMap.ker F.mulVecLin) =
      Module.finrank K (LinearMap.ker (E * F).mulVecLin) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- Stability of rank preservation under right composition: if `(E * F).rank = F.rank` over a
field `K`, then `(E * F * M).rank = (F * M).rank` for every matrix `M`. -/
theorem rank_mul_mul_eq_of_rank_mul_eq {d1 d2 d3 q K : Type*} [Field K]
    [Fintype d2] [Fintype d3] [Fintype q]
    {E : Matrix d1 d2 K} {F : Matrix d2 d3 K}
    (hrank : (E * F).rank = F.rank) (M : Matrix d3 q K) :
    (E * F * M).rank = (F * M).rank := by
  have hker : LinearMap.ker (E * F * M).mulVecLin = LinearMap.ker (F * M).mulVecLin := by
    rw [Matrix.mulVecLin_mul (E * F) M, Matrix.mulVecLin_mul F M,
      LinearMap.ker_comp, LinearMap.ker_comp, ker_mulVecLin_eq_of_rank_mul_eq hrank]
  have hdimFM := (F * M).mulVecLin.finrank_range_add_finrank_ker
  have hdimEFM := (E * F * M).mulVecLin.finrank_range_add_finrank_ker
  change (F * M).rank + Module.finrank K (LinearMap.ker (F * M).mulVecLin) =
    Module.finrank K (q → K) at hdimFM
  change (E * F * M).rank + Module.finrank K (LinearMap.ker (E * F * M).mulVecLin) =
    Module.finrank K (q → K) at hdimEFM
  rw [hker] at hdimEFM
  omega

end RankFactorization

/-! ### 2. Gram–Schmidt Algorithm and Rank Preservation -/

section GramSchmidt

private lemma inner_toLp {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

private lemma norm_sq_toLp {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]

/-- Gram–Schmidt orthogonalization of an indexed family `μ : Fin K → ι → ℝ`. -/
noncomputable def gramSchmidtVec {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) : Fin K → ι → ℝ :=
  fun k ↦ WithLp.ofLp (InnerProductSpace.gramSchmidt ℝ (fun j ↦ WithLp.toLp 2 (μ j)) k)

/-- Unfolded definition of `gramSchmidtVec`. -/
theorem gramSchmidtVec_def {ι : Type*} [Fintype ι] {K : ℕ} (μ : Fin K → ι → ℝ) (k : Fin K) :
    gramSchmidtVec μ k =
      WithLp.ofLp (InnerProductSpace.gramSchmidt ℝ (fun j ↦ WithLp.toLp 2 (μ j)) k) := by rfl

/-- Recursive Gram–Schmidt subtraction formula:
`gramSchmidtVec μ k = μ k - ∑ z ∈ Finset.univ.filter (· < k), ...`. -/
theorem gramSchmidtVec_eq_sub_sum {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) (k : Fin K) :
    gramSchmidtVec μ k = μ k - ∑ z ∈ Finset.univ.filter (· < k),
      ((gramSchmidtVec μ z ⬝ᵥ μ k) / (gramSchmidtVec μ z ⬝ᵥ gramSchmidtVec μ z)) •
        gramSchmidtVec μ z := by
  let f : Fin K → EuclideanSpace ℝ ι := fun j ↦ WithLp.toLp 2 (μ j)
  have hdef := InnerProductSpace.gramSchmidt_def'' ℝ f k
  have hgs : InnerProductSpace.gramSchmidt ℝ f k =
      f k - ∑ z ∈ Finset.Iio k,
        (inner ℝ (InnerProductSpace.gramSchmidt ℝ f z) (f k) /
          ‖InnerProductSpace.gramSchmidt ℝ f z‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ f z :=
    eq_sub_of_add_eq hdef.symm
  have hof := congrArg WithLp.ofLp hgs
  rw [WithLp.ofLp_sub, WithLp.ofLp_sum] at hof
  have hIio : Finset.Iio k = Finset.univ.filter (· < k) := by
    ext z
    simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hIio]
  refine hof.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [WithLp.ofLp_smul]
  have hinner : inner ℝ (InnerProductSpace.gramSchmidt ℝ f z) (f k) =
      gramSchmidtVec μ z ⬝ᵥ μ k := by
    simpa only [f, gramSchmidtVec_def] using inner_toLp (gramSchmidtVec μ z) (μ k)
  have hnorm : ‖InnerProductSpace.gramSchmidt ℝ f z‖ ^ 2 =
      gramSchmidtVec μ z ⬝ᵥ gramSchmidtVec μ z := by
    simpa only [f, gramSchmidtVec_def] using norm_sq_toLp (gramSchmidtVec μ z)
  rw [hinner, hnorm]
  rfl

/-- Base step of the Gram–Schmidt recursion: `gramSchmidtVec μ 0 = μ 0`. -/
@[simp, grind =] theorem gramSchmidtVec_zero {ι : Type*} [Fintype ι] {K : ℕ} [NeZero K]
    (μ : Fin K → ι → ℝ) : gramSchmidtVec μ 0 = μ 0 := by
  rw [gramSchmidtVec_eq_sub_sum]
  have hzero : Finset.univ.filter (· < (0 : Fin K)) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt, Fin.zero_le]
  rw [hzero, Finset.sum_empty, sub_zero]

/-- Matrix whose columns are the Gram–Schmidt vectors `gramSchmidtVec μ`. -/
noncomputable def gramSchmidtMatrix {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) : Matrix ι (Fin K) ℝ :=
  colMatrix (gramSchmidtVec μ)

/-- Unfolded definition of `gramSchmidtMatrix`. -/
theorem gramSchmidtMatrix_def {ι : Type*} [Fintype ι] {K : ℕ} (μ : Fin K → ι → ℝ) :
    gramSchmidtMatrix μ = colMatrix (gramSchmidtVec μ) := by rfl

/-- Entrywise evaluation of `gramSchmidtMatrix`. -/
@[simp, grind =] theorem gramSchmidtMatrix_apply {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) (i : ι) (k : Fin K) :
    gramSchmidtMatrix μ i k = gramSchmidtVec μ k i := by rfl

/-- Columns of `gramSchmidtMatrix μ` recover `gramSchmidtVec μ`. -/
@[simp, grind =] theorem col_gramSchmidtMatrix {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) :
    (gramSchmidtMatrix μ).col = gramSchmidtVec μ := by rfl

/-- Distinct Gram–Schmidt vectors are orthogonal. -/
theorem gramSchmidtVec_dotProduct_eq_zero_of_ne {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) {k k' : Fin K} (hne : k ≠ k') :
    gramSchmidtVec μ k ⬝ᵥ gramSchmidtVec μ k' = 0 := by
  have horth := InnerProductSpace.gramSchmidt_orthogonal ℝ (fun j ↦ WithLp.toLp 2 (μ j)) hne
  simpa only [gramSchmidtVec_def] using
    (inner_toLp (gramSchmidtVec μ k) (gramSchmidtVec μ k')).symm.trans horth

/-- Prefix span preservation: for every `k : Fin K`, the first `k + 1` input vectors and the
first `k + 1` Gram–Schmidt vectors have the same linear span. -/
theorem span_gramSchmidtVec_Iic_eq {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) (k : Fin K) :
    Submodule.span ℝ (μ '' Set.Iic k) =
      Submodule.span ℝ (gramSchmidtVec μ '' Set.Iic k) := by
  have hspan := InnerProductSpace.span_gramSchmidt_Iic ℝ (fun j ↦ WithLp.toLp 2 (μ j)) k
  have hmap := congrArg (Submodule.map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap) hspan
  simp only [LinearMap.map_span, Set.image_image] at hmap
  exact hmap.symm

/-- Strict prefix span preservation: for every `k : Fin K`, the vectors indexed by `< k` and
their Gram–Schmidt vectors have the same linear span. -/
theorem span_gramSchmidtVec_Iio_eq {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) (k : Fin K) :
    Submodule.span ℝ (μ '' Set.Iio k) =
      Submodule.span ℝ (gramSchmidtVec μ '' Set.Iio k) := by
  have hspan := InnerProductSpace.span_gramSchmidt_Iio ℝ (fun j ↦ WithLp.toLp 2 (μ j)) k
  have hmap := congrArg (Submodule.map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap) hspan
  simp only [LinearMap.map_span, Set.image_image] at hmap
  exact hmap.symm

/-- Full span preservation: `μ` and `gramSchmidtVec μ` span the same subspace. -/
theorem span_gramSchmidtVec_eq {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) :
    Submodule.span ℝ (Set.range μ) = Submodule.span ℝ (Set.range (gramSchmidtVec μ)) := by
  have hspan := InnerProductSpace.span_gramSchmidt ℝ (fun j ↦ WithLp.toLp 2 (μ j))
  have hmap := congrArg (Submodule.map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap) hspan
  simp only [LinearMap.map_span, ← Set.range_comp] at hmap
  exact hmap.symm

/-- Every Gram–Schmidt vector `gramSchmidtVec μ k` is orthogonal to all earlier input vectors
`μ k'` with `k' < k`. -/
theorem gramSchmidtVec_dotProduct_lt_eq_zero {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) {k k' : Fin K} (hlt : k' < k) :
    gramSchmidtVec μ k ⬝ᵥ μ k' = 0 := by
  have htri := InnerProductSpace.gramSchmidt_inv_triangular ℝ (fun j ↦ WithLp.toLp 2 (μ j)) hlt
  simpa only [gramSchmidtVec_def] using
    (inner_toLp (gramSchmidtVec μ k) (μ k')).symm.trans htri

/-- Every Gram–Schmidt vector `gramSchmidtVec μ k` is orthogonal to the span of
`{μ k' | k' < k}`. -/
theorem gramSchmidtVec_mem_orthogonal_span_Iio {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) (k : Fin K) :
    ∀ v ∈ Submodule.span ℝ (μ '' Set.Iio k), gramSchmidtVec μ k ⬝ᵥ v = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k', hk', rfl⟩
    exact gramSchmidtVec_dotProduct_lt_eq_zero μ hk'
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- Diagonal pairing identity:
`gramSchmidtVec μ k ⬝ᵥ μ k = gramSchmidtVec μ k ⬝ᵥ gramSchmidtVec μ k`. -/
theorem gramSchmidtVec_dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → ι → ℝ) (k : Fin K) :
    gramSchmidtVec μ k ⬝ᵥ μ k = gramSchmidtVec μ k ⬝ᵥ gramSchmidtVec μ k := by
  have hμk : μ k = gramSchmidtVec μ k + ∑ z ∈ Finset.univ.filter (· < k),
      ((gramSchmidtVec μ z ⬝ᵥ μ k) / (gramSchmidtVec μ z ⬝ᵥ gramSchmidtVec μ z)) •
        gramSchmidtVec μ z :=
    sub_eq_iff_eq_add.mp (gramSchmidtVec_eq_sub_sum μ k).symm
  conv_lhs => rw [hμk]
  rw [dotProduct_add, dotProduct_sum]
  have hsum : ∑ z ∈ Finset.univ.filter (· < k), gramSchmidtVec μ k ⬝ᵥ
      (((gramSchmidtVec μ z ⬝ᵥ μ k) / (gramSchmidtVec μ z ⬝ᵥ gramSchmidtVec μ z)) •
        gramSchmidtVec μ z) = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hlt : z < k := (Finset.mem_filter.mp hz).2
    rw [dotProduct_smul, gramSchmidtVec_dotProduct_eq_zero_of_ne μ hlt.ne', smul_zero]
  rw [hsum, add_zero]

private lemma linearIndependent_toLp {ι : Type*} {K : ℕ}
    {μ : Fin K → ι → ℝ} (hμ : LinearIndependent ℝ μ) :
    LinearIndependent ℝ (fun j ↦ (WithLp.toLp 2 (μ j) : EuclideanSpace ℝ ι)) := by
  have hlin : (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ μ =
      fun j ↦ (WithLp.toLp 2 (μ j) : EuclideanSpace ℝ ι) := rfl
  rw [← hlin]
  exact ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.linearIndependent_iff
    (LinearEquiv.ker _)).mpr hμ

/-- When `μ` is linearly independent, every Gram–Schmidt vector is nonzero. -/
theorem gramSchmidtVec_ne_zero {ι : Type*} [Fintype ι] {K : ℕ}
    {μ : Fin K → ι → ℝ} (hμ : LinearIndependent ℝ μ) (k : Fin K) :
    gramSchmidtVec μ k ≠ 0 := by
  have hne := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ)
    (f := fun j ↦ (WithLp.toLp 2 (μ j) : EuclideanSpace ℝ ι)) k (linearIndependent_toLp hμ)
  intro h0
  apply hne
  ext i
  exact congrFun h0 i

/-- When `μ` is linearly independent, the Gram–Schmidt family is linearly independent. -/
theorem gramSchmidtVec_linearIndependent {ι : Type*} [Fintype ι] {K : ℕ}
    {μ : Fin K → ι → ℝ} (hμ : LinearIndependent ℝ μ) :
    LinearIndependent ℝ (gramSchmidtVec μ) := by
  have hli := InnerProductSpace.gramSchmidt_linearIndependent (𝕜 := ℝ)
    (f := fun j ↦ (WithLp.toLp 2 (μ j) : EuclideanSpace ℝ ι)) (linearIndependent_toLp hμ)
  have hlin : (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap ∘
      (InnerProductSpace.gramSchmidt ℝ
        (fun j ↦ (WithLp.toLp 2 (μ j) : EuclideanSpace ℝ ι))) = gramSchmidtVec μ := rfl
  rw [← hlin]
  exact ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.linearIndependent_iff
    (LinearEquiv.ker _)).mpr hli

/-- When `μ` is linearly independent, `0 < gramSchmidtVec μ k ⬝ᵥ μ k` for every `k`. -/
theorem gramSchmidtVec_dotProduct_self_pos {ι : Type*} [Fintype ι] {K : ℕ}
    {μ : Fin K → ι → ℝ} (hμ : LinearIndependent ℝ μ) (k : Fin K) :
    0 < gramSchmidtVec μ k ⬝ᵥ μ k := by
  rw [gramSchmidtVec_dotProduct_self_eq_norm_sq, ← norm_sq_toLp]
  have hne : WithLp.toLp 2 (gramSchmidtVec μ k) ≠ 0 := by
    intro h0
    apply gramSchmidtVec_ne_zero hμ k
    ext i
    exact congrFun (congrArg WithLp.ofLp h0) i
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- When `μ` is linearly independent, `gramSchmidtVec μ k ⬝ᵥ μ k ≠ 0` for every `k`. -/
theorem gramSchmidtVec_dotProduct_self_ne_zero {ι : Type*} [Fintype ι] {K : ℕ}
    {μ : Fin K → ι → ℝ} (hμ : LinearIndependent ℝ μ) (k : Fin K) :
    gramSchmidtVec μ k ⬝ᵥ μ k ≠ 0 :=
  (gramSchmidtVec_dotProduct_self_pos hμ k).ne'

/-- Upper-triangularity of `(gramSchmidtMatrix μ)ᵀ * colMatrix μ`. -/
theorem blockTriangular_transpose_gramSchmidtMatrix_mul_colMatrix
    {ι : Type*} [Fintype ι] {K : ℕ} (μ : Fin K → ι → ℝ) :
    ((gramSchmidtMatrix μ)ᵀ * colMatrix μ).BlockTriangular id := by
  intro k k' hk
  rw [gramSchmidtMatrix_def, transpose_colMatrix_mul_colMatrix, of_apply]
  exact gramSchmidtVec_dotProduct_lt_eq_zero μ hk

/-- When `μ` is linearly independent, `(gramSchmidtMatrix μ)ᵀ * colMatrix μ` is invertible. -/
theorem isUnit_transpose_gramSchmidtMatrix_mul_colMatrix
    {ι : Type*} [Fintype ι] {K : ℕ} {μ : Fin K → ι → ℝ}
    (hμ : LinearIndependent ℝ μ) :
    IsUnit ((gramSchmidtMatrix μ)ᵀ * colMatrix μ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : ((gramSchmidtMatrix μ)ᵀ * colMatrix μ).IsUpperTriangular :=
    blockTriangular_transpose_gramSchmidtMatrix_mul_colMatrix μ
  rw [Matrix.det_of_isUpperTriangular htri]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
  rw [gramSchmidtMatrix_def, transpose_colMatrix_mul_colMatrix, of_apply]
  exact gramSchmidtVec_dotProduct_self_ne_zero hμ k

/-- When `μ : Fin K → ι → ℝ` is linearly independent,
`((gramSchmidtMatrix μ)ᵀ * colMatrix μ).rank = K`. -/
theorem rank_transpose_gramSchmidtMatrix_mul_colMatrix
    {ι : Type*} [Fintype ι] {K : ℕ} {μ : Fin K → ι → ℝ}
    (hμ : LinearIndependent ℝ μ) :
    ((gramSchmidtMatrix μ)ᵀ * colMatrix μ).rank = K := by
  rw [Matrix.rank_of_isUnit _ (isUnit_transpose_gramSchmidtMatrix_mul_colMatrix hμ),
    Fintype.card_fin]

/-- When `μ` is linearly independent,
`((gramSchmidtMatrix μ)ᵀ * colMatrix μ).rank = (colMatrix μ).rank`. -/
theorem rank_transpose_gramSchmidtMatrix_mul_colMatrix_eq_rank
    {ι : Type*} [Fintype ι] {K : ℕ} {μ : Fin K → ι → ℝ}
    (hμ : LinearIndependent ℝ μ) :
    ((gramSchmidtMatrix μ)ᵀ * colMatrix μ).rank = (colMatrix μ).rank := by
  rw [rank_transpose_gramSchmidtMatrix_mul_colMatrix hμ, Matrix.rank_eq_finrank_span_cols,
    col_colMatrix, finrank_span_eq_card hμ, Fintype.card_fin]

/-- For linearly independent `μ` and any matrix `B` whose columns lie in `span ℝ (Set.range μ)`,
left-multiplying by `(gramSchmidtMatrix μ)ᵀ` preserves the rank:
`((gramSchmidtMatrix μ)ᵀ * B).rank = B.rank`. -/
theorem rank_transpose_gramSchmidtMatrix_mul_of_col_mem_span
    {ι q : Type*} [Fintype ι] [Fintype q] {K : ℕ} {μ : Fin K → ι → ℝ}
    (hμ : LinearIndependent ℝ μ) {B : Matrix ι q ℝ}
    (hB : ∀ j : q, B.col j ∈ Submodule.span ℝ (Set.range μ)) :
    ((gramSchmidtMatrix μ)ᵀ * B).rank = B.rank := by
  have hcoeff : ∀ j : q, ∃ c : Fin K → ℝ, colMatrix μ *ᵥ c = B.col j := fun j ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hB j)
    exact ⟨c, by rw [colMatrix_mulVec_eq_sum, hc]⟩
  choose c hc using hcoeff
  have hBM : B = colMatrix μ * colMatrix c := by
    ext i j
    have hij := congrFun (hc j) i
    simpa only [Matrix.mul_apply, colMatrix_apply, Matrix.col_apply, mulVec, dotProduct,
      mul_comm] using hij.symm
  rw [hBM, ← Matrix.mul_assoc]
  exact rank_mul_mul_eq_of_rank_mul_eq
    (rank_transpose_gramSchmidtMatrix_mul_colMatrix_eq_rank hμ) (colMatrix c)

end GramSchmidt

/-! ### 3. Empirical Interpolation Method (EIM) and Fast Evaluation -/

section EIM

section CoreEIM

variable {ι : Type*} {M : ℕ}

/-- A basis family `q : Fin M → ι → ℝ` and index selection `j : Fin M → ι` form a triangular EIM
system if `q m (j m) = 1` for every `m` and `q m (j l) = 0` whenever `l < m`. -/
@[expose] def IsEIMTriangularBasis (q : Fin M → ι → ℝ) (j : Fin M → ι) : Prop :=
  (∀ m, q m (j m) = 1) ∧ ∀ m l, l < m → q m (j l) = 0

/-- Definitional characterization of `IsEIMTriangularBasis`. -/
theorem isEIMTriangularBasis_def (q : Fin M → ι → ℝ) (j : Fin M → ι) :
    IsEIMTriangularBasis q j ↔
      (∀ m, q m (j m) = 1) ∧ ∀ m l, l < m → q m (j l) = 0 := Iff.rfl

/-- Diagonal normalization `q m (j m) = 1` for a triangular EIM basis. -/
theorem IsEIMTriangularBasis.diag {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) (m : Fin M) : q m (j m) = 1 := hq.1 m

/-- Strict lower-triangular vanishing `q m (j l) = 0` for `l < m`. -/
theorem IsEIMTriangularBasis.offDiag {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) {m l : Fin M} (hlm : l < m) : q m (j l) = 0 := hq.2 m l hlm

/-- Empty `Fin 0` EIM system is vacuously triangular. -/
theorem isEIMTriangularBasis_fin_zero :
    IsEIMTriangularBasis (Fin.elim0 : Fin 0 → ι → ℝ) (Fin.elim0 : Fin 0 → ι) :=
  ⟨fun m ↦ m.elim0, fun m _ _ ↦ m.elim0⟩

/-- The `M × M` EIM interpolation system matrix with `(l, ℓ)`-entry `q ℓ (j l)`. -/
def eimSystemMatrix (q : Fin M → ι → ℝ) (j : Fin M → ι) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun l ℓ ↦ q ℓ (j l)

/-- Unfolded definition of `eimSystemMatrix`. -/
theorem eimSystemMatrix_def (q : Fin M → ι → ℝ) (j : Fin M → ι) :
    eimSystemMatrix q j = Matrix.of fun l ℓ ↦ q ℓ (j l) := by rfl

/-- Entrywise evaluation of `eimSystemMatrix`. -/
@[simp, grind =] theorem eimSystemMatrix_apply (q : Fin M → ι → ℝ) (j : Fin M → ι)
    (l ℓ : Fin M) : eimSystemMatrix q j l ℓ = q ℓ (j l) := by rfl

/-- Over finite `ι`, `eimSystemMatrix q j = (deimSelectionMatrix j)ᵀ * colMatrix q`. -/
theorem eimSystemMatrix_eq_transpose_deimSelectionMatrix_mul [Fintype ι] [DecidableEq ι]
    (q : Fin M → ι → ℝ) (j : Fin M → ι) :
    eimSystemMatrix q j = (deimSelectionMatrix j)ᵀ * colMatrix q := by
  rw [transpose_deimSelectionMatrix_mul]
  ext l ℓ
  rfl

/-- For any triangular EIM system, `eimSystemMatrix q j` is lower triangular. -/
theorem isLowerTriangular_eimSystemMatrix {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) : (eimSystemMatrix q j).IsLowerTriangular := by
  intro l ℓ hlt
  exact hq.offDiag hlt

/-- For any triangular EIM system, `(eimSystemMatrix q j).det = 1`. -/
theorem det_eimSystemMatrix_eq_one {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) : (eimSystemMatrix q j).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_eimSystemMatrix hq)]
  exact Finset.prod_eq_one fun m _ ↦ hq.diag m

/-- For any triangular EIM system, `eimSystemMatrix q j` is a unit matrix. -/
theorem isUnit_eimSystemMatrix {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) : IsUnit (eimSystemMatrix q j) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_eimSystemMatrix_eq_one hq]; exact isUnit_one)

/-- Injectivity of the magic-point map `j` for any triangular EIM system. -/
theorem IsEIMTriangularBasis.injective_indices {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) : Function.Injective j := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h0 : q b (j a) = 0 := hq.offDiag hlt
    rw [hab, hq.diag b] at h0
    exact absurd h0 one_ne_zero
  · rfl
  · have h0 : q a (j b) = 0 := hq.offDiag hgt
    rw [← hab, hq.diag a] at h0
    exact absurd h0 one_ne_zero

/-- Linear independence of the EIM basis `q` for any triangular EIM system. -/
theorem IsEIMTriangularBasis.linearIndependent {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) : LinearIndependent ℝ q := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have hmul : eimSystemMatrix q j *ᵥ c = eimSystemMatrix q j *ᵥ 0 := by
    rw [mulVec_zero]
    ext l
    have hval := congrFun hc (j l)
    simpa only [mulVec, dotProduct, eimSystemMatrix_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm, Pi.zero_apply] using hval
  exact congrFun (Matrix.mulVec_injective_of_isUnit (isUnit_eimSystemMatrix hq) hmul) m

/-- EIM expansion coefficients solving `(eimSystemMatrix q j) *ᵥ β = rhs`. -/
noncomputable def eimCoeffs (q : Fin M → ι → ℝ) (j : Fin M → ι) (rhs : Fin M → ℝ) :
    Fin M → ℝ :=
  (eimSystemMatrix q j)⁻¹ *ᵥ rhs

/-- Unfolded definition of `eimCoeffs`. -/
theorem eimCoeffs_def (q : Fin M → ι → ℝ) (j : Fin M → ι) (rhs : Fin M → ℝ) :
    eimCoeffs q j rhs = (eimSystemMatrix q j)⁻¹ *ᵥ rhs := by rfl

/-- EIM interpolant reconstructed from selected-coordinate values `rhs : Fin M → ℝ`. -/
noncomputable def eimInterpolantFromVals (q : Fin M → ι → ℝ) (j : Fin M → ι)
    (rhs : Fin M → ℝ) : ι → ℝ :=
  colMatrix q *ᵥ eimCoeffs q j rhs

/-- Unfolded definition of `eimInterpolantFromVals`. -/
theorem eimInterpolantFromVals_def (q : Fin M → ι → ℝ) (j : Fin M → ι) (rhs : Fin M → ℝ) :
    eimInterpolantFromVals q j rhs = colMatrix q *ᵥ eimCoeffs q j rhs := by rfl

/-- Expansion of `eimInterpolantFromVals` as a linear combination of basis vectors `q`. -/
theorem eimInterpolantFromVals_eq_sum (q : Fin M → ι → ℝ) (j : Fin M → ι) (rhs : Fin M → ℝ) :
    eimInterpolantFromVals q j rhs = ∑ ℓ : Fin M, eimCoeffs q j rhs ℓ • q ℓ := by
  rw [eimInterpolantFromVals_def, colMatrix_mulVec_eq_sum]

/-- EIM interpolant `I_M[g]` of a vector `g : ι → ℝ`. -/
noncomputable def eimInterpolant (q : Fin M → ι → ℝ) (j : Fin M → ι) (g : ι → ℝ) : ι → ℝ :=
  eimInterpolantFromVals q j (g ∘ j)

/-- Unfolded definition of `eimInterpolant`. -/
theorem eimInterpolant_def (q : Fin M → ι → ℝ) (j : Fin M → ι) (g : ι → ℝ) :
    eimInterpolant q j g = eimInterpolantFromVals q j (g ∘ j) := by rfl

/-- Expansion of `eimInterpolant` as a linear combination of basis vectors `q`. -/
theorem eimInterpolant_eq_sum (q : Fin M → ι → ℝ) (j : Fin M → ι) (g : ι → ℝ) :
    eimInterpolant q j g = ∑ ℓ : Fin M, eimCoeffs q j (g ∘ j) ℓ • q ℓ :=
  eimInterpolantFromVals_eq_sum q j (g ∘ j)

/-- On `Fin 0`, the EIM interpolant vanishes identically. -/
@[simp, grind =] theorem eimInterpolant_fin_zero (q : Fin 0 → ι → ℝ) (j : Fin 0 → ι)
    (g : ι → ℝ) : eimInterpolant q j g = 0 := by
  rw [eimInterpolant_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]

/-- Exact linear-system satisfaction for `eimCoeffs`:
`(eimSystemMatrix q j) *ᵥ eimCoeffs q j rhs = rhs`. -/
theorem eimSystemMatrix_mulVec_eimCoeffs {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) (rhs : Fin M → ℝ) :
    eimSystemMatrix q j *ᵥ eimCoeffs q j rhs = rhs := by
  rw [eimCoeffs_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_eimSystemMatrix hq)),
    one_mulVec]

/-- Exact interpolation at the magic points from values `rhs`. -/
theorem eimInterpolantFromVals_apply_magic {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) (rhs : Fin M → ℝ) (l : Fin M) :
    eimInterpolantFromVals q j rhs (j l) = rhs l := by
  rw [eimInterpolantFromVals_def, colMatrix_mulVec]
  have hsys := congrFun (eimSystemMatrix_mulVec_eimCoeffs hq rhs) l
  simpa only [mulVec, dotProduct, eimSystemMatrix_apply, mul_comm] using hsys

/-- Exact interpolation of `g` at the magic points `j l`. -/
theorem eimInterpolant_apply_magic {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) (g : ι → ℝ) (l : Fin M) :
    eimInterpolant q j g (j l) = g (j l) :=
  eimInterpolantFromVals_apply_magic hq (g ∘ j) l

/-- Every EIM interpolant lies in `Submodule.span ℝ (Set.range q)`. -/
theorem eimInterpolant_mem_span (q : Fin M → ι → ℝ) (j : Fin M → ι) (g : ι → ℝ) :
    eimInterpolant q j g ∈ Submodule.span ℝ (Set.range q) := by
  rw [eimInterpolant_eq_sum]
  exact Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)

/-- Reproducing property: `eimInterpolant q j` fixes every vector in `span ℝ (Set.range q)`. -/
theorem eimInterpolant_eq_self_of_mem_span {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) {g : ι → ℝ} (hg : g ∈ Submodule.span ℝ (Set.range q)) :
    eimInterpolant q j g = g := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
  have hgj : g ∘ j = eimSystemMatrix q j *ᵥ c := by
    ext l
    have hl := congrFun hc (j l)
    simpa only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec,
      dotProduct, eimSystemMatrix_apply, mul_comm] using hl.symm
  have hcoeff : eimCoeffs q j (g ∘ j) = c := by
    rw [eimCoeffs_def, hgj, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_eimSystemMatrix hq)),
      one_mulVec]
  rw [eimInterpolant_def, eimInterpolantFromVals_def, hcoeff, colMatrix_mulVec_eq_sum, hc]

/-- Basis exactness: `eimInterpolant q j (q ℓ) = q ℓ`. -/
theorem eimInterpolant_basis {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) (ℓ : Fin M) :
    eimInterpolant q j (q ℓ) = q ℓ :=
  eimInterpolant_eq_self_of_mem_span hq (Submodule.subset_span ⟨ℓ, rfl⟩)

/-- Idempotence of the EIM interpolation operator. -/
theorem eimInterpolant_idempotent {q : Fin M → ι → ℝ} {j : Fin M → ι}
    (hq : IsEIMTriangularBasis q j) (g : ι → ℝ) :
    eimInterpolant q j (eimInterpolant q j g) = eimInterpolant q j g :=
  eimInterpolant_eq_self_of_mem_span hq (eimInterpolant_mem_span q j g)

/-- Equivalence with the oblique DEIM projector:
`eimInterpolant q j g = deimProj (colMatrix q) (deimSelectionMatrix j) *ᵥ g`. -/
theorem eimInterpolant_eq_deimProj_mulVec [Fintype ι] [DecidableEq ι]
    (q : Fin M → ι → ℝ) (j : Fin M → ι) (g : ι → ℝ) :
    eimInterpolant q j g = deimProj (colMatrix q) (deimSelectionMatrix j) *ᵥ g := by
  rw [deimProj_def, ← mulVec_mulVec, ← mulVec_mulVec, transpose_deimSelectionMatrix_mulVec,
    ← eimSystemMatrix_eq_transpose_deimSelectionMatrix_mul]
  rfl

end CoreEIM

section GreedyOfflineEIM

variable {ι : Type*}

/-- EIM interpolation residual `g - eimInterpolant q j g`. -/
noncomputable def eimResidual {m : ℕ} (q : Fin m → ι → ℝ) (j : Fin m → ι) (g : ι → ℝ) :
    ι → ℝ :=
  g - eimInterpolant q j g

/-- Unfolded definition of `eimResidual`. -/
theorem eimResidual_def {m : ℕ} (q : Fin m → ι → ℝ) (j : Fin m → ι) (g : ι → ℝ) :
    eimResidual q j g = g - eimInterpolant q j g := by rfl

/-- Entrywise evaluation of `eimResidual`. -/
@[simp, grind =] theorem eimResidual_apply {m : ℕ} (q : Fin m → ι → ℝ) (j : Fin m → ι)
    (g : ι → ℝ) (i : ι) :
    eimResidual q j g i = g i - eimInterpolant q j g i := by rfl

/-- The EIM residual vanishes at all already-selected magic points `j l`. -/
theorem eimResidual_apply_magic {m : ℕ} {q : Fin m → ι → ℝ} {j : Fin m → ι}
    (hq : IsEIMTriangularBasis q j) (g : ι → ℝ) (l : Fin m) :
    eimResidual q j g (j l) = 0 := by
  rw [eimResidual_apply, eimInterpolant_apply_magic hq, sub_self]

/-- The EIM residual vanishes identically iff `g` lies in `span ℝ (Set.range q)`. -/
theorem eimResidual_eq_zero_iff_mem_span {m : ℕ} {q : Fin m → ι → ℝ} {j : Fin m → ι}
    (hq : IsEIMTriangularBasis q j) (g : ι → ℝ) :
    eimResidual q j g = 0 ↔ g ∈ Submodule.span ℝ (Set.range q) := by
  rw [eimResidual_def, sub_eq_zero]
  refine ⟨fun h ↦ h ▸ eimInterpolant_mem_span q j g,
    fun hg ↦ (eimInterpolant_eq_self_of_mem_span hq hg).symm⟩

/-- One offline greedy EIM step: selects `jNew = deimArgmax (eimResidual q j g)` and appends the
normalized residual `(r jNew)⁻¹ • r` and `jNew` to `(q, j)`. -/
noncomputable def eimGreedyStep [Fintype ι] [Nonempty ι] {m : ℕ}
    (q : Fin m → ι → ℝ) (j : Fin m → ι) (g : ι → ℝ) :
    (Fin (m + 1) → ι → ℝ) × (Fin (m + 1) → ι) :=
  let r := eimResidual q j g
  let jNew := deimArgmax r
  (Fin.snoc q ((r jNew)⁻¹ • r), Fin.snoc j jNew)

/-- Unfolded definition of `eimGreedyStep`. -/
theorem eimGreedyStep_def [Fintype ι] [Nonempty ι] {m : ℕ}
    (q : Fin m → ι → ℝ) (j : Fin m → ι) (g : ι → ℝ) :
    eimGreedyStep q j g =
      (Fin.snoc q ((eimResidual q j g (deimArgmax (eimResidual q j g)))⁻¹ •
        eimResidual q j g), Fin.snoc j (deimArgmax (eimResidual q j g))) := by rfl

/-- Snoc preservation of triangularity: appending `(r jNew)⁻¹ • r` and `jNew` preserves
`IsEIMTriangularBasis` whenever `r jNew ≠ 0`. -/
theorem isEIMTriangularBasis_snoc {m : ℕ} {q : Fin m → ι → ℝ} {j : Fin m → ι}
    (hq : IsEIMTriangularBasis q j) (g : ι → ℝ) {jNew : ι}
    (hr : eimResidual q j g jNew ≠ 0) :
    IsEIMTriangularBasis
      (Fin.snoc q ((eimResidual q j g jNew)⁻¹ • eimResidual q j g))
      (Fin.snoc j jNew) := by
  refine ⟨fun a ↦ ?_, fun a l hla ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hr]
    · simp only [Fin.snoc_castSucc]
      exact hq.diag a'
  · revert hla
    refine Fin.lastCases (fun hla' ↦ ?_) (fun a' hla' ↦ ?_) a
    · have hl_lt : l.val < m := Fin.lt_def.mp hla'
      have hl_eq : l = Fin.castSucc ⟨l.val, hl_lt⟩ := Fin.ext rfl
      rw [hl_eq]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul,
        eimResidual_apply_magic hq g ⟨l.val, hl_lt⟩, mul_zero]
    · have hl_lt : l.val < a'.val := Fin.lt_def.mp hla'
      have hl_fin : l.val < m := lt_trans hl_lt a'.isLt
      have hl_eq : l = Fin.castSucc ⟨l.val, hl_fin⟩ := Fin.ext rfl
      rw [hl_eq]
      simp only [Fin.snoc_castSucc]
      exact hq.offDiag hl_lt

/-- One greedy EIM step preserves `IsEIMTriangularBasis` whenever `eimResidual q j g ≠ 0`. -/
theorem isEIMTriangularBasis_eimGreedyStep [Fintype ι] [Nonempty ι] {m : ℕ}
    {q : Fin m → ι → ℝ} {j : Fin m → ι} (hq : IsEIMTriangularBasis q j)
    {g : ι → ℝ} (hr : eimResidual q j g ≠ 0) :
    IsEIMTriangularBasis (eimGreedyStep q j g).1 (eimGreedyStep q j g).2 :=
  isEIMTriangularBasis_snoc hq g (deimArgmax_apply_ne_zero hr)

/-- Span invariance of one greedy EIM step: the new basis spans `insert g (Set.range q)`. -/
theorem span_eimGreedyStep_eq [Fintype ι] [Nonempty ι] {m : ℕ}
    (q : Fin m → ι → ℝ) (j : Fin m → ι)
    {g : ι → ℝ} (hr : eimResidual q j g ≠ 0) :
    Submodule.span ℝ (Set.range (eimGreedyStep q j g).1) =
      Submodule.span ℝ (insert g (Set.range q)) := by
  let r := eimResidual q j g
  let jNew := deimArgmax r
  have hr_ne : r jNew ≠ 0 := deimArgmax_apply_ne_zero hr
  have hrange : Set.range (eimGreedyStep q j g).1 = insert ((r jNew)⁻¹ • r) (Set.range q) := by
    ext v
    simp only [eimGreedyStep_def, r, jNew, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine Fin.lastCases (Or.inl ?_) (fun a' ↦ Or.inr ⟨a', ?_⟩) a
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    · rintro (rfl | ⟨a', rfl⟩)
      · exact ⟨Fin.last m, by simp⟩
      · exact ⟨a'.castSucc, by simp⟩
  rw [hrange]
  refine Submodule.span_eq_span ?_ ?_
  · rw [Set.insert_subset_iff]
    refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.span_mono (Set.subset_insert _ _) (eimInterpolant_mem_span q j g))), ?_⟩
    exact Set.Subset.trans (Set.subset_insert _ _) Submodule.subset_span
  · rw [Set.insert_subset_iff]
    refine ⟨?_, Set.Subset.trans (Set.subset_insert _ _) Submodule.subset_span⟩
    have hg : g = r jNew • ((r jNew)⁻¹ • r) + eimInterpolant q j g := by
      rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
      dsimp only [r]
      rw [eimResidual_def, sub_add_cancel]
    rw [hg]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.span_mono (Set.subset_insert _ _) (eimInterpolant_mem_span q j g))

/-- Snapshot index maximizing the $\ell_1$ EIM residual norm among `G : κ → ι → ℝ`. -/
noncomputable def eimGreedyMaxIdx [Fintype ι] {κ : Type*} [Fintype κ] [Nonempty κ]
    {m : ℕ} (q : Fin m → ι → ℝ) (j : Fin m → ι) (G : κ → ι → ℝ) : κ :=
  (Finset.exists_max_image Finset.univ
    (fun k : κ ↦ ∑ i : ι, |eimResidual q j (G k) i|) Finset.univ_nonempty).choose

/-- Maximality of `eimGreedyMaxIdx`. -/
theorem le_eimGreedyMaxIdx [Fintype ι] {κ : Type*} [Fintype κ] [Nonempty κ]
    {m : ℕ} (q : Fin m → ι → ℝ) (j : Fin m → ι) (G : κ → ι → ℝ) (k : κ) :
    ∑ i : ι, |eimResidual q j (G k) i| ≤
      ∑ i : ι, |eimResidual q j (G (eimGreedyMaxIdx q j G)) i| :=
  (Finset.exists_max_image Finset.univ
    (fun k' : κ ↦ ∑ i : ι, |eimResidual q j (G k') i|) Finset.univ_nonempty).choose_spec.2
    k (Finset.mem_univ k)

/-- Inductive offline EIM construction over a finite snapshot dictionary `G : κ → ι → ℝ`. -/
noncomputable def eimOfflinePrefix [Fintype ι] [Nonempty ι] {κ : Type*} [Fintype κ] [Nonempty κ]
    (G : κ → ι → ℝ) : (m : ℕ) → (Fin m → ι → ℝ) × (Fin m → ι)
  | 0 => (Fin.elim0, Fin.elim0)
  | m + 1 =>
    let prev := eimOfflinePrefix G m
    eimGreedyStep prev.1 prev.2 (G (eimGreedyMaxIdx prev.1 prev.2 G))

/-- Whenever `m ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range G))`, the `m`-step offline
greedy EIM algorithm produces a triangular EIM basis spanning inside `span ℝ (Set.range G)`. -/
theorem isEIMTriangularBasis_eimOfflinePrefix [Fintype ι] [Nonempty ι]
    {κ : Type*} [Fintype κ] [Nonempty κ] (G : κ → ι → ℝ) :
    ∀ m : ℕ, m ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range G)) →
      IsEIMTriangularBasis (eimOfflinePrefix G m).1 (eimOfflinePrefix G m).2 ∧
        Submodule.span ℝ (Set.range (eimOfflinePrefix G m).1) ≤ Submodule.span ℝ (Set.range G)
  | 0, _ => by
    refine ⟨isEIMTriangularBasis_fin_zero, ?_⟩
    rw [eimOfflinePrefix, Set.range_eq_empty, Submodule.span_empty]
    exact bot_le
  | m + 1, hm => by
    have hm_le : m ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range G)) := Nat.le_of_succ_le hm
    obtain ⟨hqm, hspan⟩ := isEIMTriangularBasis_eimOfflinePrefix G m hm_le
    let prev := eimOfflinePrefix G m
    let kMax := eimGreedyMaxIdx prev.1 prev.2 G
    have hr : eimResidual prev.1 prev.2 (G kMax) ≠ 0 := by
      intro h0
      have hall : ∀ k : κ, G k ∈ Submodule.span ℝ (Set.range prev.1) := fun k ↦ by
        have hle := le_eimGreedyMaxIdx prev.1 prev.2 G k
        change ∑ i : ι, |eimResidual prev.1 prev.2 (G k) i| ≤
          ∑ i : ι, |eimResidual prev.1 prev.2 (G kMax) i| at hle
        rw [h0] at hle
        simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hle
        have hsum0 : ∑ i : ι, |eimResidual prev.1 prev.2 (G k) i| = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have hpt : eimResidual prev.1 prev.2 (G k) = 0 := by
          ext i
          exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 i
            (Finset.mem_univ i))
        exact (eimResidual_eq_zero_iff_mem_span hqm (G k)).mp hpt
      have hGsub : Submodule.span ℝ (Set.range G) ≤ Submodule.span ℝ (Set.range prev.1) :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)
      have hrank_le : Module.finrank ℝ (Submodule.span ℝ (Set.range G)) ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range prev.1)) :=
        Submodule.finrank_mono hGsub
      have hcard_le : Module.finrank ℝ (Submodule.span ℝ (Set.range prev.1)) ≤ m := by
        simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) prev.1
      omega
    refine ⟨isEIMTriangularBasis_eimGreedyStep hqm hr, ?_⟩
    change Submodule.span ℝ (Set.range (eimGreedyStep prev.1 prev.2 (G kMax)).1) ≤ _
    rw [span_eimGreedyStep_eq prev.1 prev.2 hr, Submodule.span_le]
    exact Set.insert_subset_iff.mpr
      ⟨Submodule.subset_span ⟨kMax, rfl⟩, Submodule.span_le.mp hspan⟩

end GreedyOfflineEIM

section SourceIndexAndOnlinePairing

/-- Minimizer index `argmin_i (C i j - φ i)` for building the EIM source-index set. -/
noncomputable def eimSourceArgmin {ιX ιY : Type*} [Fintype ιX] [Nonempty ιX]
    (C : Matrix ιX ιY ℝ) (φ : ιX → ℝ) (j : ιY) : ιX :=
  (Finset.exists_min_image Finset.univ (fun i : ιX ↦ C i j - φ i) Finset.univ_nonempty).choose

/-- Minimality of `eimSourceArgmin`. -/
theorem eimSourceArgmin_le {ιX ιY : Type*} [Fintype ιX] [Nonempty ιX]
    (C : Matrix ιX ιY ℝ) (φ : ιX → ℝ) (j : ιY) (i : ιX) :
    C (eimSourceArgmin C φ j) j - φ (eimSourceArgmin C φ j) ≤ C i j - φ i :=
  (Finset.exists_min_image Finset.univ (fun i' : ιX ↦ C i' j - φ i')
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Reduced source-index candidate set `I^eim` collected by minimizing `C i (j l) - φ k i` over
`i` for all snapshot potentials `φ k` and selected magic target indices `j l`. -/
noncomputable def eimSourceIndexSet {ιX ιY κ κ' : Type*} [Fintype ιX] [Nonempty ιX]
    [DecidableEq ιX] [Fintype κ] [Fintype κ']
    (C : Matrix ιX ιY ℝ) (φ : κ → ιX → ℝ) (j : κ' → ιY) : Finset ιX :=
  (Finset.univ : Finset (κ × κ')).image fun p ↦ eimSourceArgmin C (φ p.1) (j p.2)

/-- Membership of each snapshot-magic-point minimizer in `eimSourceIndexSet`. -/
theorem mem_eimSourceIndexSet {ιX ιY κ κ' : Type*} [Fintype ιX] [Nonempty ιX]
    [DecidableEq ιX] [Fintype κ] [Fintype κ']
    (C : Matrix ιX ιY ℝ) (φ : κ → ιX → ℝ) (j : κ' → ιY) (k : κ) (l : κ') :
    eimSourceArgmin C (φ k) (j l) ∈ eimSourceIndexSet C φ j :=
  Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))

/-- Cardinality bound `(eimSourceIndexSet C φ j).card ≤ Fintype.card κ * Fintype.card κ'`. -/
theorem card_eimSourceIndexSet_le {ιX ιY κ κ' : Type*} [Fintype ιX] [Nonempty ιX]
    [DecidableEq ιX] [Fintype κ] [Fintype κ']
    (C : Matrix ιX ιY ℝ) (φ : κ → ιX → ℝ) (j : κ' → ιY) :
    (eimSourceIndexSet C φ j).card ≤ Fintype.card κ * Fintype.card κ' := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ (α := κ × κ'), Fintype.card_prod]

/-- Exactness of the reduced-index minimum over `eimSourceIndexSet` at every training
potential `φ k` and every magic target index `j l`. -/
theorem eimSourceIndexSet_inf'_eq_univ_inf' {ιX ιY κ κ' : Type*} [Fintype ιX] [Nonempty ιX]
    [DecidableEq ιX] [Fintype κ] [Fintype κ']
    (C : Matrix ιX ιY ℝ) (φ : κ → ιX → ℝ) (j : κ' → ιY) (k : κ) (l : κ')
    (hI : (eimSourceIndexSet C φ j).Nonempty) :
    (eimSourceIndexSet C φ j).inf' hI (fun i ↦ C i (j l) - φ k i) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ C i (j l) - φ k i) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    exact (Finset.inf'_le (fun i' ↦ C i' (j l) - φ k i')
      (mem_eimSourceIndexSet C φ j k l)).trans (eimSourceArgmin_le C (φ k) (j l) i)
  · exact Finset.le_inf' hI _ fun i _ ↦
      Finset.inf'_le (fun i' ↦ C i' (j l) - φ k i') (Finset.mem_univ i)

/-- Online EIM pairing decomposition: pairing an EIM interpolant `eimInterpolantFromVals q j rhs`
against a parametrized marginal `∑ l, αy l * ν l` factors as a double sum over `l` and `ℓ`
with precomputable pairings `q ℓ ⬝ᵥ ν l`. -/
theorem eimInterpolantFromVals_dotProduct_sum {ι κy : Type*} [Fintype ι] [Fintype κy]
    {M : ℕ} (q : Fin M → ι → ℝ) (j : Fin M → ι) (rhs : Fin M → ℝ)
    (αy : κy → ℝ) (ν : κy → ι → ℝ) :
    eimInterpolantFromVals q j rhs ⬝ᵥ (fun y ↦ ∑ l : κy, αy l * ν l y) =
      ∑ l : κy, ∑ ℓ : Fin M, eimCoeffs q j rhs ℓ * αy l * (q ℓ ⬝ᵥ ν l) := by
  rw [eimInterpolantFromVals_def, colMatrix_mulVec]
  simp only [dotProduct]
  calc ∑ y : ι, (∑ ℓ : Fin M, eimCoeffs q j rhs ℓ * q ℓ y) * (∑ l : κy, αy l * ν l y)
      = ∑ y : ι, ∑ l : κy, ∑ ℓ : Fin M,
          eimCoeffs q j rhs ℓ * αy l * (q ℓ y * ν l y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ = ∑ l : κy, ∑ ℓ : Fin M, ∑ y : ι,
          eimCoeffs q j rhs ℓ * αy l * (q ℓ y * ν l y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ l : κy, ∑ ℓ : Fin M, eimCoeffs q j rhs ℓ * αy l * (∑ y : ι, q ℓ y * ν l y) := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ℓ _ ↦
          (Finset.mul_sum ..).symm

/-- Specialized online EIM pairing decomposition for `eimInterpolant q j g`. -/
theorem eimInterpolant_dotProduct_sum {ι κy : Type*} [Fintype ι] [Fintype κy]
    {M : ℕ} (q : Fin M → ι → ℝ) (j : Fin M → ι) (g : ι → ℝ)
    (αy : κy → ℝ) (ν : κy → ι → ℝ) :
    eimInterpolant q j g ⬝ᵥ (fun y ↦ ∑ l : κy, αy l * ν l y) =
      ∑ l : κy, ∑ ℓ : Fin M, eimCoeffs q j (g ∘ j) ℓ * αy l * (q ℓ ⬝ᵥ ν l) :=
  eimInterpolantFromVals_dotProduct_sum q j (g ∘ j) αy ν

end SourceIndexAndOnlinePairing

end EIM

/-! ### 4. Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness for Gram–Schmidt on `Fin 2`: applied to `![![1, 1], ![1, 0]]`,
`gramSchmidtVec` produces orthogonal nonzero vectors with unit-rank-2 upper-triangular pairing. -/
theorem gramSchmidtVec_witness_fin_two :
    let μ : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]
    LinearIndependent ℝ μ ∧
      gramSchmidtVec μ 0 = ![1, 1] ∧
      gramSchmidtVec μ 1 = ![1 / 2, -1 / 2] ∧
      gramSchmidtVec μ 0 ⬝ᵥ gramSchmidtVec μ 1 = 0 ∧
      ((gramSchmidtMatrix μ)ᵀ * colMatrix μ).rank = 2 := by
  dsimp only
  let μ : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]
  have hμ : LinearIndependent ℝ μ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [μ, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    fin_cases k <;> dsimp <;> linarith
  have hu0 : gramSchmidtVec μ 0 = ![1, 1] := gramSchmidtVec_zero μ
  have hu1 : gramSchmidtVec μ 1 = ![1 / 2, -1 / 2] := by
    rw [gramSchmidtVec_eq_sub_sum]
    have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, hu0]
    ext i
    fin_cases i <;> simp [μ, dotProduct, Fin.sum_univ_two] <;> norm_num
  refine ⟨hμ, hu0, hu1, ?_, rank_transpose_gramSchmidtMatrix_mul_colMatrix hμ⟩
  rw [hu0, hu1]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Non-vacuity witness for greedy EIM on `Fin 2`: running two steps of `eimGreedyStep` on
`g₀ = ![1, 2]` and `g₁ = ![2, 1]` yields a nontrivial triangular EIM basis (`s₂.1 0 = ![1/2, 1]`,
`s₂.2 = ![1, 0]`) with unit determinant, invertibility, and exact interpolation on `Fin 2 → ℝ`. -/
theorem eim_witness_fin_two :
    let g₀ : Fin 2 → ℝ := ![1, 2]
    let g₁ : Fin 2 → ℝ := ![2, 1]
    let s₁ := eimGreedyStep (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₀
    let s₂ := eimGreedyStep s₁.1 s₁.2 g₁
    IsEIMTriangularBasis s₂.1 s₂.2 ∧
      (eimSystemMatrix s₂.1 s₂.2).det = 1 ∧
      IsUnit (eimSystemMatrix s₂.1 s₂.2) ∧
      s₂.2 0 = 1 ∧
      ∀ g : Fin 2 → ℝ, eimInterpolant s₂.1 s₂.2 g = g := by
  dsimp only
  let g₀ : Fin 2 → ℝ := ![1, 2]
  let g₁ : Fin 2 → ℝ := ![2, 1]
  let s₁ := eimGreedyStep (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₀
  let s₂ := eimGreedyStep s₁.1 s₁.2 g₁
  have hr₁ : eimResidual (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [g₀] at h1
  have hq₁ : IsEIMTriangularBasis s₁.1 s₁.2 :=
    isEIMTriangularBasis_eimGreedyStep isEIMTriangularBasis_fin_zero hr₁
  have hs_eq : s₁.2 0 =
      deimArgmax (eimResidual (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₀) := by
    dsimp only [s₁]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, eimGreedyStep_def]
    dsimp only
    rw [Fin.snoc_last]
  have hs1_idx : s₁.2 0 = 1 := by
    have hmax := le_abs_deimArgmax (eimResidual (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₀) 1
    rw [← hs_eq] at hmax
    have hres : ∀ i : Fin 2,
        eimResidual (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₀ i = g₀ i := fun i ↦ by
      simp [eimResidual_apply]
    rw [hres 1, hres (s₁.2 0)] at hmax
    match h : s₁.2 0 with
    | 0 => rw [h] at hmax; simp [g₀] at hmax
    | 1 => rfl
  have hr₂ : eimResidual s₁.1 s₁.2 g₁ ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    rw [eimResidual_apply, eimInterpolant_eq_sum, Fin.sum_univ_one] at h0'
    have hmat : eimSystemMatrix s₁.1 s₁.2 = 1 := by
      ext a b
      fin_cases a; fin_cases b
      simp only [eimSystemMatrix_apply, Matrix.one_apply_eq]
      exact hq₁.diag 0
    have hcoeff : eimCoeffs s₁.1 s₁.2 (g₁ ∘ s₁.2) 0 = 1 := by
      rw [eimCoeffs_def, hmat, inv_one, one_mulVec, Function.comp_apply, hs1_idx]
      simp [g₁]
    have hs10 : s₁.1 0 0 = 1 / 2 := by
      have hres : eimResidual (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₀ = g₀ := by
        ext i; simp [eimResidual_apply]
      dsimp only [s₁]
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, eimGreedyStep_def]
      dsimp only
      rw [Fin.snoc_last, hres]
      have hd : deimArgmax g₀ = 1 := by simpa only [hres] using hs_eq.symm.trans hs1_idx
      simp [hd, g₀]
    rw [hcoeff, Pi.smul_apply, smul_eq_mul, one_mul, hs10] at h0'
    simp only [g₁, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0'
    norm_num at h0'
  have hq₂ : IsEIMTriangularBasis s₂.1 s₂.2 := isEIMTriangularBasis_eimGreedyStep hq₁ hr₂
  have hs2_idx : s₂.2 0 = 1 := by
    dsimp only [s₂]
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, eimGreedyStep_def]
    dsimp only
    rw [Fin.snoc_castSucc]
    exact hs1_idx
  refine ⟨hq₂, det_eimSystemMatrix_eq_one hq₂, isUnit_eimSystemMatrix hq₂, hs2_idx, fun g ↦ ?_⟩
  ext i
  obtain ⟨l, rfl⟩ := Finite.injective_iff_surjective.mp hq₂.injective_indices i
  exact eimInterpolant_apply_magic hq₂ g l

end Witnesses

end Papers.arxiv_2604_09325
