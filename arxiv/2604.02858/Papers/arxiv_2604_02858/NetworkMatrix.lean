module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Communication Graph Laplacian, Pinned Network Matrix, and Spectral Contraction

Formalization of the pinned network matrix $H = \mathcal{L} \otimes I_n + \Delta$ built from the
weighted digraph out-Laplacian `Matrix.outLaplacian` and pinning diagonal $\Delta$, positive
definiteness under symmetry, connectivity of `A.supportDigraph.toSimpleGraphInclusive`, and pinning
(including automatic pinning from connectivity when $n \ge 2$), and spectral contraction bounds for
$I - w H$ over `PaperLib.Analysis.Matrix.HermitianInverse` (`minEigenvalue`, `maxEigenvalue`),
reusing `PaperLib.Combinatorics.Digraph.WeightedLaplacian`.

## Main declarations

- `pinDiagMatrix`, `networkMatrix`, `supportDigraph_toSimpleGraphInclusive_adj`: pinning diagonal,
  pinned network matrix $H = \mathcal{L} \otimes I_n + \Delta$ using `Matrix.outLaplacian` (with
  `_def` and `@[simp, grind =]` `_apply` APIs), and symmetric adjacency characterization for
  `A.supportDigraph.toSimpleGraphInclusive`.
- `isHermitian_networkMatrix`, `networkMatrix_mulVec_apply`, `dotProduct_networkMatrix_mulVec`,
  `posDef_networkMatrix`, `posDef_networkMatrix_of_connected_edges`: symmetry, action formula,
  quadratic decomposition, and positive definiteness of $H$.
- `networkMatrix_diag_le_maxEigenvalue`, `minEigenvalue_le_one_le_maxEigenvalue_of_rowSum_one`,
  `norm_sub_smul_mat_sq_le`, `norm_sub_smul_mat_sq_le_of_rowSum_one`,
  `norm_sub_smul_mat_le_of_eig`, `contraction_factor_lt_one_of_pos_lt`,
  `uniform_contraction_of_Icc`: diagonal eigenvalue bounds, row-sum-one spectral bracket
  $\lambda_{\min}(H) \le 1 \le \lambda_{\max}(H)$, quadratic/linear contraction bounds, and
  uniform spectral contraction on $[w_{\mathrm{lo}}, w_{\mathrm{hi}}] \subset (0,
  2/\lambda_{\max})$.

## Source correspondence

Corresponds to `autosam1.tex` (`arXiv:2604.02858v2`):
- Section 3.1, Assumption 4 (`\label{ass:communication}`, lines 357–364) and Algorithm 1
  (`\label{partialinformation}`, lines 365–421): `Matrix.outLaplacian`,
  `A.supportDigraph.toSimpleGraphInclusive` (`supportDigraph_toSimpleGraphInclusive_adj`),
  `pinDiagMatrix`, `networkMatrix`, `posDef_networkMatrix`,
  `posDef_networkMatrix_of_connected_edges`, `networkMatrix_mulVec_apply`.
- Section 3.1, compact disagreement dynamics (`\label{eq:partial_disagreement_inner}` and lines
  522–536): `isHermitian_networkMatrix`, `dotProduct_networkMatrix_mulVec`,
  `networkMatrix_diag_le_maxEigenvalue`, `minEigenvalue_le_one_le_maxEigenvalue_of_rowSum_one`,
  `norm_sub_smul_mat_sq_le`, `norm_sub_smul_mat_sq_le_of_rowSum_one`,
  `norm_sub_smul_mat_le_of_eig`, `contraction_factor_lt_one_of_pos_lt`,
  `uniform_contraction_of_Icc`.
-/

public section

namespace Papers.arxiv_2604_02858

open scoped InnerProductSpace Matrix

/-! ### Graph Laplacian and Pinned Network Matrix -/

section NetworkMatrix

/-- Pinning diagonal matrix $\Delta = \mathrm{diag}(A_{i,j})_{(i,j)}$ on `Fin n × Fin n`. -/
def pinDiagMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun p : Fin n × Fin n ↦ A p.1 p.2

/-- Definitional unfolding of `pinDiagMatrix`. -/
theorem pinDiagMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    pinDiagMatrix A = Matrix.diagonal fun p : Fin n × Fin n ↦ A p.1 p.2 := by rfl

@[simp, grind =]
theorem pinDiagMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n × Fin n) :
    pinDiagMatrix A p q = if p = q then A p.1 p.2 else 0 := by rfl

/-- Pinned network matrix $H = \mathcal{L} \otimes I_n + \Delta$ on `Fin n × Fin n`. -/
def networkMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.kronecker A.outLaplacian (1 : Matrix (Fin n) (Fin n) ℝ) + pinDiagMatrix A

/-- Definitional unfolding of `networkMatrix`. -/
theorem networkMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    networkMatrix A =
      Matrix.kronecker A.outLaplacian (1 : Matrix (Fin n) (Fin n) ℝ) + pinDiagMatrix A := by
  rfl

@[simp, grind =]
theorem networkMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n × Fin n) :
    networkMatrix A p q =
      ((if p.1 = q.1 then ∑ r : Fin n, A p.1 r else 0) - A p.1 q.1) *
        (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 +
        if p = q then A p.1 p.2 else 0 := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  rw [networkMatrix_def, Matrix.add_apply, Matrix.kronecker, Matrix.kronecker_apply,
    Matrix.outLaplacian_apply, Matrix.outWeight_def, pinDiagMatrix_apply]

/-- `networkMatrix A` is Hermitian (symmetric) whenever `A` is symmetric. -/
theorem isHermitian_networkMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    (networkMatrix A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hL : A.outLaplacian q₁ p₁ = A.outLaplacian p₁ q₁ :=
    ((Matrix.isSymm_outLaplacian_iff A).mpr hA).apply p₁ q₁
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) q₂ p₂ =
      (1 : Matrix (Fin n) (Fin n) ℝ) p₂ q₂ := by
    simp [Matrix.one_apply, eq_comm]
  simp only [Matrix.transpose_apply, networkMatrix_def, Matrix.add_apply, Matrix.kronecker,
    Matrix.kronecker_apply, pinDiagMatrix_apply, hL, h1, eq_comm (a := (q₁, q₂)) (b := (p₁, p₂))]
  split_ifs with hpq
  · cases hpq; rfl
  · rfl

/-- Coordinatewise action of `networkMatrix A` on a vector `v : Fin n × Fin n → ℝ`. -/
theorem networkMatrix_mulVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n × Fin n → ℝ) (i j : Fin n) :
    (networkMatrix A *ᵥ v) (i, j) =
      (∑ s : Fin n, A i s * (v (i, j) - v (s, j))) + A i j * v (i, j) := by
  rw [networkMatrix_def, Matrix.add_mulVec, Pi.add_apply]
  have hkron :
      (Matrix.kronecker A.outLaplacian (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) (i, j) =
        ∑ s : Fin n, A i s * (v (i, j) - v (s, j)) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker,
      Matrix.kronecker_apply]
    have hinner : ∀ s : Fin n,
        (∑ k : Fin n, A.outLaplacian i s * (1 : Matrix (Fin n) (Fin n) ℝ) j k * v (s, k)) =
          A.outLaplacian i s * v (s, j) := fun s ↦ by
      rw [Finset.sum_eq_single j _ fun h ↦ absurd (Finset.mem_univ j) h]
      · simp
      · intro k _ hk; simp [hk.symm]
    simp_rw [hinner]
    exact Matrix.outLaplacian_mulVec_apply A (fun s ↦ v (s, j)) i
  have hdiag : (pinDiagMatrix A *ᵥ v) (i, j) = A i j * v (i, j) := by
    rw [pinDiagMatrix_def, Matrix.mulVec_diagonal]
  rw [hkron, hdiag]

/-- Quadratic-form decomposition of $H = \mathcal{L} \otimes I_n + \Delta$ for symmetric `A`:
$$v^\top H v = \frac{1}{2} \sum_{i, s} A_{i,s} \sum_j (v_{i,j} - v_{s,j})^2
  + \sum_{i, j} A_{i,j} v_{i,j}^2.$$ -/
theorem dotProduct_networkMatrix_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    (v : Fin n × Fin n → ℝ) :
    dotProduct v (networkMatrix A *ᵥ v) =
      (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ s : Fin n, A i s * (∑ j : Fin n, (v (i, j) - v (s, j)) ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, A i j * v (i, j) ^ 2 := by
  have hbal : A.IsWeightBalanced := Matrix.IsSymm.isWeightBalanced hA
  have hfirst :
      (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n, v (i, j) * (A i s * (v (i, j) - v (s, j)))) =
        (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ s : Fin n,
          A i s * (∑ j : Fin n, (v (i, j) - v (s, j)) ^ 2) := by
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n, v (i, j) * (A i s * (v (i, j) - v (s, j))))
        = ∑ j : Fin n, (fun i ↦ v (i, j)) ⬝ᵥ A.outLaplacian *ᵥ (fun i ↦ v (i, j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.outLaplacian_mulVec_apply, Finset.mul_sum]
      _ = ∑ j : Fin n,
            (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ s : Fin n, A i s * (v (i, j) - v (s, j)) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦
            Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbal (fun i ↦ v (i, j))
      _ = (2 : ℝ)⁻¹ * ∑ j : Fin n, ∑ i : Fin n, ∑ s : Fin n,
            A i s * (v (i, j) - v (s, j)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ s : Fin n,
            A i s * (∑ j : Fin n, (v (i, j) - v (s, j)) ^ 2) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
  have hsecond : (∑ i : Fin n, ∑ j : Fin n, v (i, j) * (A i j * v (i, j))) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * v (i, j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc dotProduct v (networkMatrix A *ᵥ v)
      = ∑ i : Fin n, ∑ j : Fin n,
          v (i, j) * ((∑ s : Fin n, A i s * (v (i, j) - v (s, j))) + A i j * v (i, j)) := by
          simp only [dotProduct, Fintype.sum_prod_type, networkMatrix_mulVec_apply]
    _ = (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n, v (i, j) * (A i s * (v (i, j) - v (s, j)))) +
          ∑ i : Fin n, ∑ j : Fin n, v (i, j) * (A i j * v (i, j)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ s : Fin n,
          A i s * (∑ j : Fin n, (v (i, j) - v (s, j)) ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n, A i j * v (i, j) ^ 2 := by
          rw [hfirst, hsecond]

/-- Adjacency characterization of `A.supportDigraph.toSimpleGraphInclusive` for symmetric `A`. -/
theorem supportDigraph_toSimpleGraphInclusive_adj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) (i j : Fin n) :
    A.supportDigraph.toSimpleGraphInclusive.Adj i j ↔ i ≠ j ∧ 0 < A i j := by
  have hji : A j i = A i j := Matrix.IsSymm.apply hA i j
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hji]

/-- Positive definiteness of $H = \mathcal{L} \otimes I_n + \Delta$ when `A` is symmetric
nonnegative, `A.supportDigraph.toSimpleGraphInclusive` is connected, and every `j` has some `s`
with `0 < A j s`. -/
theorem posDef_networkMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    (hnonneg : ∀ i j, 0 ≤ A i j) (hpin : ∀ j, ∃ s, 0 < A j s)
    (hconn : A.supportDigraph.toSimpleGraphInclusive.Connected) :
    (networkMatrix A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_networkMatrix hA, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  set S₁ := ∑ i : Fin n, ∑ s : Fin n, A i s * (∑ j : Fin n, (v (i, j) - v (s, j)) ^ 2)
  set S₂ := ∑ i : Fin n, ∑ j : Fin n, A i j * v (i, j) ^ 2
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hnonneg i s) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hnonneg i j) (sq_nonneg _)
  rw [dotProduct_networkMatrix_mulVec hA v]
  by_contra hnp
  push Not at hnp
  have hS₁_z : S₁ = 0 := by linarith
  have hS₂_z : S₂ = 0 := by linarith
  have hadj_eq : ∀ {i s : Fin n},
      A.supportDigraph.toSimpleGraphInclusive.Adj i s → ∀ j, v (i, j) = v (s, j) := by
    intro i s hadj j
    have his_pos : 0 < A i s := ((supportDigraph_toSimpleGraphInclusive_adj hA i s).mp hadj).2
    have hi : (∑ s' : Fin n, A i s' * (∑ j', (v (i, j') - v (s', j')) ^ 2)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun s' _ ↦
        mul_nonneg (hnonneg i' s') (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
        hS₁_z i (Finset.mem_univ i)
    have hs : A i s * (∑ j', (v (i, j') - v (s, j')) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
        mul_nonneg (hnonneg i s') (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
        hi s (Finset.mem_univ s)
    have hj : (∑ j', (v (i, j') - v (s, j')) ^ 2) = 0 :=
      (mul_eq_zero.mp hs).resolve_left his_pos.ne'
    have hsq : (v (i, j) - v (s, j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hj j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hconst : ∀ i s j : Fin n, v (i, j) = v (s, j) := fun i s j ↦ by
    obtain ⟨w⟩ := hconn i s
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq hadj j).trans ih
  refine hv (funext fun ⟨i, j⟩ ↦ ?_)
  obtain ⟨s, hs⟩ := hpin j
  have hsj_pos : 0 < A s j := by
    have hsymm : A s j = A j s := congrFun (congrFun hA j) s
    linarith
  have hs_term : (∑ j', A s j' * v (s, j') ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hnonneg s' j') (sq_nonneg _)).mp
      hS₂_z s (Finset.mem_univ s)
  have hsj_z : A s j * v (s, j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (hnonneg s j') (sq_nonneg _)).mp hs_term j (Finset.mem_univ j)
  exact (hconst i s j).trans
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsj_z).resolve_left hsj_pos.ne'))

/-- Positive definiteness of $H = \mathcal{L} \otimes I_n + \Delta$ for `2 ≤ n` when `A` is
symmetric and nonnegative and `A.supportDigraph.toSimpleGraphInclusive` is connected. Every
vertex has a distinct neighbor in `A.supportDigraph.toSimpleGraphInclusive`, giving an incident
positive edge weight and hence automatic pinning. -/
theorem posDef_networkMatrix_of_connected_edges {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (hnonneg : ∀ i j, 0 ≤ A i j)
    (hconn : A.supportDigraph.toSimpleGraphInclusive.Connected) :
    (networkMatrix A).PosDef := by
  have hpin : ∀ j, ∃ s, 0 < A j s := fun j ↦ by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨k, hkj⟩ := exists_ne j
    obtain ⟨w⟩ := hconn j k
    cases w with
    | nil => exact absurd rfl hkj.symm
    | cons hadj _ => exact ⟨_, ((supportDigraph_toSimpleGraphInclusive_adj hA j _).mp hadj).2⟩
  exact posDef_networkMatrix hA hnonneg hpin hconn

end NetworkMatrix

/-! ### Spectral Bounds and Contraction of $I - w H$ -/

section SpectralBounds

private lemma inner_single_toEuclideanLin {n : ℕ}
    (H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (p : Fin n × Fin n) :
    ⟪EuclideanSpace.single p (1 : ℝ),
      H.toEuclideanLin (EuclideanSpace.single p (1 : ℝ))⟫_ℝ = H p p := by
  rw [show ⟪EuclideanSpace.single p (1 : ℝ),
        H.toEuclideanLin (EuclideanSpace.single p (1 : ℝ))⟫_ℝ =
      (EuclideanSpace.single p (1 : ℝ)).ofLp ⬝ᵥ
        H *ᵥ (EuclideanSpace.single p (1 : ℝ)).ofLp from Matrix.inner_toEuclideanCLM H _ _]
  simp [dotProduct, Matrix.mulVec, PiLp.single_apply]

/-- Every diagonal entry of `networkMatrix A` is bounded above by its maximum eigenvalue. -/
theorem networkMatrix_diag_le_maxEigenvalue {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_symm : Aᵀ = A) (p : Fin n × Fin n) :
    networkMatrix A p p ≤ (isHermitian_networkMatrix hA_symm).maxEigenvalue := by
  let hH := isHermitian_networkMatrix hA_symm
  let e : EuclideanSpace ℝ (Fin n × Fin n) := EuclideanSpace.single p (1 : ℝ)
  have hnorm : ‖e‖ ^ 2 = 1 := by simp [e, PiLp.norm_single]
  have hbound := hH.re_inner_le_maxEigenvalue_mul_norm_sq e
  rw [RCLike.re_to_real, inner_single_toEuclideanLin, hnorm, mul_one] at hbound
  exact hbound

/-- If `A` is symmetric and has some row summing to `1`, then the `(i₀, i₀)` diagonal entry of
`networkMatrix A` equals `1`, hence `hH.minEigenvalue ≤ 1 ≤ hH.maxEigenvalue`. -/
theorem minEigenvalue_le_one_le_maxEigenvalue_of_rowSum_one {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_symm : Aᵀ = A)
    (hrow : ∃ i₀ : Fin n, ∑ r : Fin n, A i₀ r = 1) :
    let hH := isHermitian_networkMatrix hA_symm
    hH.minEigenvalue ≤ 1 ∧ 1 ≤ hH.maxEigenvalue := by
  intro hH
  obtain ⟨i₀, hi₀⟩ := hrow
  let e : EuclideanSpace ℝ (Fin n × Fin n) := EuclideanSpace.single (i₀, i₀) (1 : ℝ)
  have hnorm : ‖e‖ ^ 2 = 1 := by simp [e, PiLp.norm_single]
  have hdiag : networkMatrix A (i₀, i₀) (i₀, i₀) = 1 := by
    simp [networkMatrix_apply, hi₀]
  have hlow := hH.minEigenvalue_mul_norm_sq_le_re_inner e
  have hhigh := hH.re_inner_le_maxEigenvalue_mul_norm_sq e
  rw [RCLike.re_to_real, inner_single_toEuclideanLin, hdiag, hnorm, mul_one] at hlow hhigh
  exact ⟨hlow, hhigh⟩

private lemma inner_eigenvectorBasis_toLp_mulVec {n : ℕ}
    {H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hH : H.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n × Fin n)) (k : Fin n × Fin n) :
    inner ℝ (hH.eigenvectorBasis k) (WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)) =
      hH.eigenvalues k * inner ℝ (hH.eigenvectorBasis k) v := by
  have hsymm : Hᵀ = H := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  calc inner ℝ (hH.eigenvectorBasis k) (WithLp.toLp 2 (H *ᵥ WithLp.ofLp v))
      = dotProduct (H *ᵥ WithLp.ofLp v) (WithLp.ofLp (hH.eigenvectorBasis k)) := by
          simp [EuclideanSpace.inner_eq_star_dotProduct]
    _ = dotProduct (WithLp.ofLp v) (H *ᵥ WithLp.ofLp (hH.eigenvectorBasis k)) := by
          have hmul : Hᵀ *ᵥ WithLp.ofLp (hH.eigenvectorBasis k) =
              H *ᵥ WithLp.ofLp (hH.eigenvectorBasis k) :=
            congrArg (fun M : Matrix _ _ ℝ ↦ M *ᵥ WithLp.ofLp (hH.eigenvectorBasis k)) hsymm
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hmul,
            dotProduct_comm]
    _ = hH.eigenvalues k * inner ℝ (hH.eigenvectorBasis k) v := by
          rw [hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
            EuclideanSpace.inner_eq_star_dotProduct]
          simp

private lemma norm_sub_smul_mat_sq_le_of_sq_le {n : ℕ} [NeZero n]
    {H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hH : H.IsHermitian)
    (hmin_pos : 0 < hH.minEigenvalue) {w C : ℝ} (hw_nonneg : 0 ≤ w)
    (hw_upper : w ≤ hH.maxEigenvalue⁻¹) (hC : hH.minEigenvalue ^ 2 ≤ C)
    (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)‖ ^ 2 ≤
      (1 - (2 * w * hH.minEigenvalue - w ^ 2 * C)) * ‖v‖ ^ 2 := by
  have hmax_pos : 0 < hH.maxEigenvalue :=
    lt_of_lt_of_le hmin_pos hH.minEigenvalue_le_maxEigenvalue
  have hw_max : w * hH.maxEigenvalue ≤ 1 :=
    (mul_le_mul_of_nonneg_right hw_upper hmax_pos.le).trans_eq (inv_mul_cancel₀ hmax_pos.ne')
  rw [← hH.eigenvectorBasis.sum_sq_inner_right (v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)),
    ← hH.eigenvectorBasis.sum_sq_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcoord : inner ℝ (hH.eigenvectorBasis k) (v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)) =
      (1 - w * hH.eigenvalues k) * inner ℝ (hH.eigenvectorBasis k) v := by
    rw [inner_sub_right, inner_smul_right, inner_eigenvectorBasis_toLp_mulVec hH v k]; ring
  rw [hcoord, mul_pow]
  have hk_nn : 0 ≤ 1 - w * hH.eigenvalues k := by
    linarith [mul_le_mul_of_nonneg_left (hH.eigenvalues_le_maxEigenvalue k) hw_nonneg]
  have hk_le : 1 - w * hH.eigenvalues k ≤ 1 - w * hH.minEigenvalue := by
    linarith [mul_le_mul_of_nonneg_left (hH.minEigenvalue_le_eigenvalues k) hw_nonneg]
  have hsq_le : (1 - w * hH.eigenvalues k) ^ 2 ≤ (1 - w * hH.minEigenvalue) ^ 2 :=
    pow_le_pow_left₀ hk_nn hk_le 2
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg w]) (sq_nonneg _)

/-- Quadratic operator contraction bound for $I - w H$: for `0 ≤ w ≤ hH.maxEigenvalue⁻¹`
with `0 < hH.minEigenvalue`,
$$\|(I - w H) v\|^2 \le
  \bigl(1 - (2 w \lambda_{\min}(H) - w^2 \lambda_{\max}(H)^2)\bigr) \|v\|^2.$$ -/
theorem norm_sub_smul_mat_sq_le {n : ℕ} [NeZero n]
    {H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hH : H.IsHermitian)
    (hmin_pos : 0 < hH.minEigenvalue) {w : ℝ} (hw_nonneg : 0 ≤ w)
    (hw_upper : w ≤ hH.maxEigenvalue⁻¹) (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)‖ ^ 2 ≤
      (1 - (2 * w * hH.minEigenvalue - w ^ 2 * hH.maxEigenvalue ^ 2)) * ‖v‖ ^ 2 :=
  norm_sub_smul_mat_sq_le_of_sq_le hH hmin_pos hw_nonneg hw_upper
    (pow_le_pow_left₀ hmin_pos.le hH.minEigenvalue_le_maxEigenvalue 2) v

/-- Linear-$\lambda_{\max}$ operator contraction bound for $I - w H$ when `H = networkMatrix A`
has symmetric `A` with a row summing to `1`: since `0 < λ_min ≤ 1 ≤ λ_max`, we have
`λ_min^2 ≤ λ_max`, so for `0 ≤ w ≤ λ_max⁻¹`,
$$\|(I - w H) v\|^2 \le
  \bigl(1 - (2 w \lambda_{\min}(H) - w^2 \lambda_{\max}(H))\bigr) \|v\|^2.$$ -/
theorem norm_sub_smul_mat_sq_le_of_rowSum_one {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_symm : Aᵀ = A)
    (hrow : ∃ i₀ : Fin n, ∑ r : Fin n, A i₀ r = 1)
    (hmin_pos : 0 < (isHermitian_networkMatrix hA_symm).minEigenvalue)
    {w : ℝ} (hw_nonneg : 0 ≤ w)
    (hw_upper : w ≤ (isHermitian_networkMatrix hA_symm).maxEigenvalue⁻¹)
    (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    let hH := isHermitian_networkMatrix hA_symm
    ‖v - w • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ^ 2 ≤
      (1 - (2 * w * hH.minEigenvalue - w ^ 2 * hH.maxEigenvalue)) * ‖v‖ ^ 2 := by
  obtain ⟨hlmin_le, hlmax_ge⟩ := minEigenvalue_le_one_le_maxEigenvalue_of_rowSum_one hA_symm hrow
  have hlmin_sq : (isHermitian_networkMatrix hA_symm).minEigenvalue ^ 2 ≤
      (isHermitian_networkMatrix hA_symm).maxEigenvalue := by
    nlinarith [hmin_pos]
  exact norm_sub_smul_mat_sq_le_of_sq_le (isHermitian_networkMatrix hA_symm) hmin_pos
    hw_nonneg hw_upper hlmin_sq v

/-- Operator contraction bound for $I - w H$ in terms of the extreme eigenvalues: for
any Hermitian matrix `H` and `0 ≤ w`,
$$\|(I - w H) v\| \le \max\bigl(|1 - w \lambda_{\min}(H)|,\, |1 - w \lambda_{\max}(H)|\bigr)
  \|v\|.$$ -/
theorem norm_sub_smul_mat_le_of_eig {n : ℕ} [NeZero n]
    {H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hH : H.IsHermitian)
    {w : ℝ} (hw_nonneg : 0 ≤ w) (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)‖ ≤
      max |1 - w * hH.minEigenvalue| |1 - w * hH.maxEigenvalue| * ‖v‖ := by
  set q := max |1 - w * hH.minEigenvalue| |1 - w * hH.maxEigenvalue|
  have hq_nn : 0 ≤ q := le_max_of_le_left (abs_nonneg _)
  have hsq : ‖v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)‖ ^ 2 ≤ (q * ‖v‖) ^ 2 := by
    rw [mul_pow,
      ← hH.eigenvectorBasis.sum_sq_inner_right (v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)),
      ← hH.eigenvectorBasis.sum_sq_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcoord : inner ℝ (hH.eigenvectorBasis k) (v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)) =
        (1 - w * hH.eigenvalues k) * inner ℝ (hH.eigenvectorBasis k) v := by
      rw [inner_sub_right, inner_smul_right, inner_eigenvectorBasis_toLp_mulVec hH v k]; ring
    rw [hcoord, mul_pow]
    have hlow : 1 - w * hH.maxEigenvalue ≤ 1 - w * hH.eigenvalues k := by
      linarith [mul_le_mul_of_nonneg_left (hH.eigenvalues_le_maxEigenvalue k) hw_nonneg]
    have hhigh : 1 - w * hH.eigenvalues k ≤ 1 - w * hH.minEigenvalue := by
      linarith [mul_le_mul_of_nonneg_left (hH.minEigenvalue_le_eigenvalues k) hw_nonneg]
    have hq_min : 1 - w * hH.minEigenvalue ≤ q := (abs_le.mp (le_max_left _ _)).2
    have hq_max : -q ≤ 1 - w * hH.maxEigenvalue := (abs_le.mp (le_max_right _ _)).1
    have habs : |1 - w * hH.eigenvalues k| ≤ q :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq_le : (1 - w * hH.eigenvalues k) ^ 2 ≤ q ^ 2 := by
      rw [← sq_abs (1 - w * hH.eigenvalues k)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hq_nn (norm_nonneg v)) hsq

/-- For `0 < lmin ≤ lmax` and `0 < w < 2 / lmax`, the contraction factor
`max |1 - w * lmin| |1 - w * lmax|` lies in `[0, 1)`. -/
theorem contraction_factor_lt_one_of_pos_lt {lmin lmax w : ℝ}
    (hmin_pos : 0 < lmin) (hminmax : lmin ≤ lmax) (hw_pos : 0 < w)
    (hw_upper : w < 2 / lmax) :
    0 ≤ max |1 - w * lmin| |1 - w * lmax| ∧
      max |1 - w * lmin| |1 - w * lmax| < 1 := by
  have hmax_pos : 0 < lmax := lt_of_lt_of_le hmin_pos hminmax
  have hw_lmax : w * lmax < 2 := (lt_div_iff₀ hmax_pos).mp hw_upper
  have hw_lmin_pos : 0 < w * lmin := mul_pos hw_pos hmin_pos
  have hw_lmin_lt : w * lmin < 2 :=
    (mul_le_mul_of_nonneg_left hminmax hw_pos.le).trans_lt hw_lmax
  have hw_lmax_pos : 0 < w * lmax := mul_pos hw_pos hmax_pos
  refine ⟨le_max_of_le_left (abs_nonneg _), max_lt ?_ ?_⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Uniform spectral contraction of `I - w H` over any compact stepsize interval
`[w_lo, w_hi] ⊂ (0, 2 / hH.maxEigenvalue)` when `0 < hH.minEigenvalue`. -/
theorem uniform_contraction_of_Icc {n : ℕ} [NeZero n]
    {H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hH : H.IsHermitian)
    (hmin_pos : 0 < hH.minEigenvalue) {w_lo w_hi : ℝ} (hw_lo : 0 < w_lo)
    (hw_le : w_lo ≤ w_hi) (hw_hi : w_hi < 2 / hH.maxEigenvalue) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ w ∈ Set.Icc w_lo w_hi,
      ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
        ‖v - w • WithLp.toLp 2 (H *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖ := by
  refine ⟨max |1 - w_lo * hH.minEigenvalue| |1 - w_hi * hH.maxEigenvalue|,
    le_max_of_le_left (abs_nonneg _), ?_, fun w hw v ↦ ?_⟩
  · have h_lo := contraction_factor_lt_one_of_pos_lt hmin_pos hH.minEigenvalue_le_maxEigenvalue
      hw_lo (lt_of_le_of_lt hw_le hw_hi)
    have h_hi := contraction_factor_lt_one_of_pos_lt hmin_pos hH.minEigenvalue_le_maxEigenvalue
      (lt_of_lt_of_le hw_lo hw_le) hw_hi
    exact max_lt (lt_of_le_of_lt (le_max_left _ _) h_lo.2)
      (lt_of_le_of_lt (le_max_right _ _) h_hi.2)
  · have hw_nn : 0 ≤ w := le_trans hw_lo.le hw.1
    have hle := norm_sub_smul_mat_le_of_eig hH hw_nn v
    have hmax_pos : 0 < hH.maxEigenvalue :=
      lt_of_lt_of_le hmin_pos hH.minEigenvalue_le_maxEigenvalue
    have h1 : w_lo * hH.minEigenvalue ≤ w * hH.minEigenvalue :=
      mul_le_mul_of_nonneg_right hw.1 hmin_pos.le
    have h2 : w * hH.minEigenvalue ≤ w * hH.maxEigenvalue :=
      mul_le_mul_of_nonneg_left hH.minEigenvalue_le_maxEigenvalue hw_nn
    have h3 : w * hH.maxEigenvalue ≤ w_hi * hH.maxEigenvalue :=
      mul_le_mul_of_nonneg_right hw.2 hmax_pos.le
    have hq_lo : 1 - w_lo * hH.minEigenvalue ≤
        max |1 - w_lo * hH.minEigenvalue| |1 - w_hi * hH.maxEigenvalue| :=
      (abs_le.mp (le_max_left _ _)).2
    have hq_hi : -(max |1 - w_lo * hH.minEigenvalue| |1 - w_hi * hH.maxEigenvalue|) ≤
        1 - w_hi * hH.maxEigenvalue :=
      (abs_le.mp (le_max_right _ _)).1
    have hfac : max |1 - w * hH.minEigenvalue| |1 - w * hH.maxEigenvalue| ≤
        max |1 - w_lo * hH.minEigenvalue| |1 - w_hi * hH.maxEigenvalue| := by
      refine max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact hle.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg v))

end SpectralBounds

end Papers.arxiv_2604_02858
