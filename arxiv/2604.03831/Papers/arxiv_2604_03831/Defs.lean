module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base Definitions, Algorithm 1, Deterministic Decomposition, and Lemma 2.2

Core definitions and deterministic linear-algebraic results for
*SVD Provably Denoises Nearest Neighbor Data* (`arXiv:2604.03831`):

* Half-splitting matrices `firstHalfData`, `secondHalfData`, `firstHalf`, `secondHalf` and
  difference vectors `diffVec`, `fullDiffVec` for the semi-random model with `n = 2 * m` data
  points and a query point.
* 1-based singular values `kthSingVal` (with the paper's convention `s_k(X) = 0` when
  `rank X < k`), top-`k` singular subspace pairs `IsTopSingularSubspacePair`, and canonical
  selections `topLeftSingularSubspace`, `topRightSingularSubspace`, `topLeftProj`.
* Algorithm 1 (`alg:main`, `svdNNS`): the two-SVD approximate nearest neighbor algorithm.
* Deterministic norm decomposition (`norm_sq_proj_add_decomp`, Eq. (121)) and the exact quadratic
  projection identity (`inner_proj_sub_proj_eq_neg_norm_sq`).
* Lemma 2.2 (`lemma:perturb-spectral-bound`, citing O'Rourke--Vu--Wang 2018 Theorem 19 / Wedin
  1972): principal angle equality `subspaceSinAngle_eq_spectralOpNorm_proj_sub` and spectral
  subspace perturbation bound `lemma_perturb_spectral_bound`.
* Deterministic reduction from squared-distance approximation to `(1 + ε)`-approximate nearest
  neighbor recovery (`approx_nn_of_sq_dist_bounds`) and `K`-NN order preservation
  (`knn_approx_of_sq_dist_bounds`).
-/

public section

namespace Papers.arxiv_2604_03831

open Matrix.OrderedSVD
open scoped RealInnerProductSpace Matrix

/-! ### Section 1: Data Splitting and Difference Vectors -/

section DataSplitting

/-- The `d × m` matrix formed by the first `m = n / 2` data columns of a `d × (2m + 1)` matrix
`M` (denoted `M^{(1)}[1, n/2]` in Section 1.1). -/
def firstHalfData {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦ M i ⟨j.1, by omega⟩

/-- The `d × m` matrix formed by the second `m = n / 2` data columns of a `d × (2m + 1)` matrix
`M` (denoted `M^{(2)}[1, n/2]` in Section 1.1). -/
def secondHalfData {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦ M i ⟨j.1 + m, by omega⟩

/-- The `d × (m + 1)` matrix `M^{(1)}` consisting of the first `m = n / 2` data columns of `M`
followed by the query column (last column `2m`). -/
def firstHalf {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    Matrix (Fin d) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if h : j.1 < m then M i ⟨j.1, by omega⟩ else M i ⟨2 * m, by omega⟩

/-- The `d × (m + 1)` matrix `M^{(2)}` consisting of the last `m = n / 2` data columns of `M`
followed by the query column (last column `2m`). -/
def secondHalf {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    Matrix (Fin d) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if h : j.1 < m then M i ⟨j.1 + m, by omega⟩ else M i ⟨2 * m, by omega⟩

/-- The query column (last column `2m`) of a `d × (2m + 1)` matrix as a vector in `ℝ^d`. -/
noncomputable def queryCol {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ M i ⟨2 * m, by omega⟩

/-- The `j`-th data column of a `d × (n + 1)` matrix as a vector in `ℝ^d`. -/
noncomputable def dataCol {d n : ℕ} (M : Matrix (Fin d) (Fin (n + 1)) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ M i ⟨j.1, by omega⟩

/-- The difference selector vector `x_j = e_j - e_{m+1}` in `ℝ^{m+1}` for `j : Fin m`. -/
noncomputable def diffVec (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single ⟨j.1, by omega⟩ (1 : ℝ) - EuclideanSpace.single ⟨m, by omega⟩ (1 : ℝ)

/-- The difference selector vector `x'_j = e_j - e_{n+1}` in `ℝ^{n+1}` for `j : Fin n`. -/
noncomputable def fullDiffVec (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single ⟨j.1, by omega⟩ (1 : ℝ) - EuclideanSpace.single ⟨n, by omega⟩ (1 : ℝ)

theorem firstHalfData_apply {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (i : Fin d) (j : Fin m) :
    firstHalfData M i j = M i ⟨j.1, by omega⟩ := by
  unfold firstHalfData; rfl

theorem secondHalfData_apply {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (i : Fin d) (j : Fin m) :
    secondHalfData M i j = M i ⟨j.1 + m, by omega⟩ := by
  unfold secondHalfData; rfl

theorem firstHalf_apply {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (i : Fin d) (j : Fin (m + 1)) :
    firstHalf M i j = if h : j.1 < m then M i ⟨j.1, by omega⟩ else M i ⟨2 * m, by omega⟩ := by
  unfold firstHalf; rfl

theorem secondHalf_apply {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (i : Fin d) (j : Fin (m + 1)) :
    secondHalf M i j = if h : j.1 < m then M i ⟨j.1 + m, by omega⟩ else M i ⟨2 * m, by omega⟩ := by
  unfold secondHalf; rfl

theorem firstHalfData_add {d m : ℕ} (A B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    firstHalfData (A + B) = firstHalfData A + firstHalfData B := by
  ext i j; rfl

theorem secondHalfData_add {d m : ℕ} (A B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    secondHalfData (A + B) = secondHalfData A + secondHalfData B := by
  ext i j; rfl

theorem firstHalf_add {d m : ℕ} (A B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    firstHalf (A + B) = firstHalf A + firstHalf B := by
  ext i j
  simp only [firstHalf, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> rfl

theorem secondHalf_add {d m : ℕ} (A B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    secondHalf (A + B) = secondHalf A + secondHalf B := by
  ext i j
  simp only [secondHalf, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> rfl

private theorem toEuclideanLin_single_apply {d q : ℕ} (M : Matrix (Fin d) (Fin q) ℝ)
    (k : Fin q) (i : Fin d) :
    (Matrix.toEuclideanLin M (EuclideanSpace.single k (1 : ℝ))).ofLp i = M i k := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

theorem toEuclideanLin_fullDiffVec {d n : ℕ} (M : Matrix (Fin d) (Fin (n + 1)) ℝ)
    (j : Fin n) (i : Fin d) :
    (Matrix.toEuclideanLin M (fullDiffVec n j)).ofLp i =
      M i ⟨j.1, by omega⟩ - M i ⟨n, by omega⟩ := by
  simp only [fullDiffVec, map_sub, PiLp.sub_apply, toEuclideanLin_single_apply]

theorem toEuclideanLin_diffVec {d m : ℕ} (M : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (j : Fin m) (i : Fin d) :
    (Matrix.toEuclideanLin M (diffVec m j)).ofLp i =
      M i ⟨j.1, by omega⟩ - M i ⟨m, by omega⟩ := by
  simp only [diffVec, map_sub, PiLp.sub_apply, toEuclideanLin_single_apply]

theorem toEuclideanLin_firstHalf_diffVec {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (j : Fin m) :
    Matrix.toEuclideanLin (firstHalf M) (diffVec m j) =
      Matrix.toEuclideanLin M (fullDiffVec (2 * m) ⟨j.1, by omega⟩) := by
  ext i
  simp only [diffVec, fullDiffVec, map_sub, PiLp.sub_apply, toEuclideanLin_single_apply,
    firstHalf, Matrix.of_apply]
  have hj : (⟨j.1, by omega⟩ : Fin (m + 1)).1 < m := j.2
  simp [hj]

theorem toEuclideanLin_secondHalf_diffVec {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (j : Fin m) :
    Matrix.toEuclideanLin (secondHalf M) (diffVec m j) =
      Matrix.toEuclideanLin M (fullDiffVec (2 * m) ⟨j.1 + m, by omega⟩) := by
  ext i
  simp only [diffVec, fullDiffVec, map_sub, PiLp.sub_apply, toEuclideanLin_single_apply,
    secondHalf, Matrix.of_apply]
  have hj : (⟨j.1, by omega⟩ : Fin (m + 1)).1 < m := j.2
  simp [hj]

theorem toEuclideanLin_firstHalf_diffVec_apply {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (j : Fin m) (i : Fin d) :
    (Matrix.toEuclideanLin (firstHalf M) (diffVec m j)).ofLp i =
      M i ⟨j.1, by omega⟩ - M i ⟨2 * m, by omega⟩ := by
  rw [toEuclideanLin_firstHalf_diffVec, toEuclideanLin_fullDiffVec]

theorem toEuclideanLin_secondHalf_diffVec_apply {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (j : Fin m) (i : Fin d) :
    (Matrix.toEuclideanLin (secondHalf M) (diffVec m j)).ofLp i =
      M i ⟨j.1 + m, by omega⟩ - M i ⟨2 * m, by omega⟩ := by
  rw [toEuclideanLin_secondHalf_diffVec, toEuclideanLin_fullDiffVec]

theorem mem_of_cols_mem {d q : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {M : Matrix (Fin d) (Fin q) ℝ}
    (hV : ∀ j : Fin q, WithLp.toLp 2 (fun i ↦ M i j) ∈ V)
    (x : EuclideanSpace ℝ (Fin q)) :
    Matrix.toEuclideanLin M x ∈ V := by
  have hrepr : x = ∑ j : Fin q, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext l
    simp [Pi.single_apply]
  rw [hrepr, map_sum]
  refine Submodule.sum_mem V fun j _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem V _ ?_
  have hcol : Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)) =
      WithLp.toLp 2 (fun i ↦ M i j) := by
    ext i
    exact toEuclideanLin_single_apply M j i
  rw [hcol]
  exact hV j

theorem cols_mem_firstHalf {d m : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (j : Fin (m + 1)) :
    WithLp.toLp 2 (fun i ↦ firstHalf B i j) ∈ V := by
  by_cases hj : j.1 < m
  · convert hV ⟨j.1, by omega⟩ using 1
    ext i
    simp [firstHalf, hj]
  · convert hV ⟨2 * m, by omega⟩ using 1
    ext i
    simp [firstHalf, hj]

theorem cols_mem_secondHalf {d m : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (j : Fin (m + 1)) :
    WithLp.toLp 2 (fun i ↦ secondHalf B i j) ∈ V := by
  by_cases hj : j.1 < m
  · convert hV ⟨j.1 + m, by omega⟩ using 1
    ext i
    simp [secondHalf, hj]
  · convert hV ⟨2 * m, by omega⟩ using 1
    ext i
    simp [secondHalf, hj]

theorem cols_mem_firstHalfData {d m : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (j : Fin m) :
    WithLp.toLp 2 (fun i ↦ firstHalfData B i j) ∈ V :=
  hV ⟨j.1, by omega⟩

theorem cols_mem_secondHalfData {d m : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (j : Fin m) :
    WithLp.toLp 2 (fun i ↦ secondHalfData B i j) ∈ V :=
  hV ⟨j.1 + m, by omega⟩

end DataSplitting

/-! ### Section 2: 1-Based Singular Values and Top-`k` Singular Subspaces -/

section TopSingularSubspaces

/-- The 1-based `k`-th singular value `s_k(X)` of a real `d × m` matrix `X`, following Section 1.1:
if `k = 0` or `k > min d m` (in particular whenever `rank X < k`), `s_k(X) = 0`. -/
noncomputable def kthSingVal {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ min d m then singVal X ⟨k - 1, by omega⟩ else 0

theorem kthSingVal_nonneg {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) (k : ℕ) :
    0 ≤ kthSingVal X k := by
  unfold kthSingVal
  split_ifs with h
  · exact singVal_nonneg X _
  · exact le_rfl

theorem kthSingVal_eq_singVal {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k ≤ min d m) :
    kthSingVal X k = singVal X ⟨k - 1, by omega⟩ := by
  unfold kthSingVal
  simp [hk0, hkm]

theorem kthSingVal_eq_zero_of_rank_lt {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) {k : ℕ}
    (h : X.rank < k) :
    kthSingVal X k = 0 := by
  unfold kthSingVal
  split_ifs with hk
  · exact (singVal_eq_zero_iff_rank_le X ⟨k - 1, by omega⟩).mpr (by dsimp only; omega)
  · rfl

theorem kthSingVal_pos_iff {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) {k : ℕ} (hk : 0 < k) :
    0 < kthSingVal X k ↔ k ≤ X.rank := by
  unfold kthSingVal
  by_cases hkm : k ≤ min d m
  · simp only [hk, hkm, and_self, ↓reduceDIte, singVal_pos_iff_lt_rank]
    omega
  · simp only [hk, hkm, and_false, ↓reduceDIte, lt_self_iff_false, false_iff]
    have hrank : X.rank ≤ min d m := by
      have h1 : X.rank ≤ d := by
        simpa [Fintype.card_fin] using X.rank_le_card_height
      have h2 : X.rank ≤ m := by
        simpa [Fintype.card_fin] using X.rank_le_card_width
      exact le_min h1 h2
    omega

theorem kthSingVal_antitone {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) {i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) :
    kthSingVal X j ≤ kthSingVal X i := by
  unfold kthSingVal
  by_cases hj : j ≤ min d m
  · have hi' : i ≤ min d m := le_trans hij hj
    have hj0 : 0 < j := lt_of_lt_of_le hi hij
    simp only [hi, hi', hj0, hj, and_self, ↓reduceDIte]
    exact singVal_antitone X (show (⟨i - 1, by omega⟩ : Fin (min d m)) ≤ ⟨j - 1, by omega⟩ by
      change i - 1 ≤ j - 1; omega)
  · simp only [hj, and_false, ↓reduceDIte]
    split_ifs
    · exact singVal_nonneg X _
    · exact le_rfl

theorem kthSingVal_add_le_add_spectralOpNorm {d m : ℕ} (A E : Matrix (Fin d) (Fin m) ℝ) (k : ℕ) :
    kthSingVal (A + E) k ≤ kthSingVal A k + spectralOpNorm E := by
  unfold kthSingVal
  split_ifs with hk
  · exact singVal_add_le_add_spectralOpNorm A E ⟨k - 1, by omega⟩
  · linarith [spectralOpNorm_nonneg E]

theorem kthSingVal_eq_zero_of_gt {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) {k : ℕ}
    (hk : min d m < k) :
    kthSingVal X k = 0 := by
  unfold kthSingVal
  split_ifs with h
  · omega
  · rfl

theorem kthSingVal_transpose {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (k : ℕ) :
    kthSingVal Aᵀ k = kthSingVal A k := by
  unfold kthSingVal
  split_ifs with h1 h2
  · exact (singVal_transpose A ⟨k - 1, by omega⟩).trans (by congr 1)
  · omega
  · omega
  · rfl

/-- `(U, V)` is a top-`k` singular subspace pair of a real `d × m` matrix `A`:
it is a singular subspace pair with `finrank U = finrank V = k`, lower singular bound `s_k(A)` on
`(U, V)`, and upper singular bound `s_{k+1}(A)` on `(Uᗮ, Vᗮ)`. -/
@[expose]
def IsTopSingularSubspacePair {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (k : ℕ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsSingularSubspacePair A U V ∧
    Module.finrank ℝ U = k ∧
    Module.finrank ℝ V = k ∧
    (∀ v ∈ V, kthSingVal A k * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖) ∧
    (∀ u ∈ U, kthSingVal A k * ‖u‖ ≤ ‖Matrix.toEuclideanLin Aᴴ u‖) ∧
    (∀ v ∈ Vᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ kthSingVal A (k + 1) * ‖v‖) ∧
    (∀ u ∈ Uᗮ, ‖Matrix.toEuclideanLin Aᴴ u‖ ≤ kthSingVal A (k + 1) * ‖u‖)

private theorem toEuclideanLin_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext x i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one {p : ℕ} :
    Matrix.toEuclideanLin (1 : Matrix (Fin p) (Fin p) ℝ) = LinearMap.id := by
  ext x i
  simp [Matrix.toEuclideanLin]

private theorem ofLp_sum_apply {α : Type*} {p : ℕ} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin p)) (l : Fin p) :
    (∑ i ∈ s, f i).ofLp l = ∑ i ∈ s, (f i).ofLp l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem toEuclideanLin_unitary_norm {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x‖ = ‖x‖ := by
  have hmul : (U : Matrix (Fin p) (Fin p) ℝ)ᴴ * (U : Matrix (Fin p) (Fin p) ℝ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hsq : ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul, hmul,
      toEuclideanLin_one, LinearMap.id_apply]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x), norm_nonneg x]

private theorem toEuclideanLin_unitary_conjTranspose_norm {p : ℕ}
    (U : Matrix.unitaryGroup (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ)ᴴ x‖ = ‖x‖ :=
  toEuclideanLin_unitary_norm (star U) x

private theorem norm_sq_rectDiag_apply {d m : ℕ} (σ : Fin (min d m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin (rectDiag d m σ) x‖ ^ 2 =
      ∑ i : Fin (min d m), (σ i * x.ofLp ⟨i.1, by omega⟩) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hentry : ∀ a : Fin d,
      (Matrix.toEuclideanLin (rectDiag d m σ) x).ofLp a =
        if ha : a.1 < min d m then σ ⟨a.1, ha⟩ * x.ofLp ⟨a.1, by omega⟩ else 0 := by
    intro a
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct]
    by_cases ha : a.1 < min d m
    · simp only [ha, ↓reduceDIte]
      have hterm : ∀ b : Fin m,
          rectDiag d m σ a b * x.ofLp b =
            if b = ⟨a.1, by omega⟩ then σ ⟨a.1, ha⟩ * x.ofLp ⟨a.1, by omega⟩ else 0 := by
        intro b
        by_cases hba : b = ⟨a.1, by omega⟩
        · subst hba
          rw [rectDiag_apply_of_eq d m σ rfl]
          simp
        · have hne : a.1 ≠ b.1 := fun h ↦ hba (Fin.ext h.symm)
          rw [rectDiag_apply_of_ne d m σ hne, zero_mul]
          simp [hba]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [ha, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ ha (Nat.lt_min.mpr ⟨a.2, h ▸ b.2⟩)
      rw [rectDiag_apply_of_ne d m σ hne, zero_mul]
  simp_rw [hentry, Real.norm_eq_abs, sq_abs]
  have hite : ∀ a : Fin d,
      (if ha : a.1 < min d m then σ ⟨a.1, ha⟩ * x.ofLp ⟨a.1, by omega⟩ else 0) ^ 2 =
        if ha : a.1 < min d m then (σ ⟨a.1, ha⟩ * x.ofLp ⟨a.1, by omega⟩) ^ 2 else 0 := by
    intro a; split_ifs <;> simp
  simp_rw [hite]
  refine Finset.sum_bij_ne_zero (fun a _ ha ↦ ⟨a.1, by
      by_contra h; exact ha (by simp [h])⟩) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro a₁ _ _ a₂ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro i _ hi
    refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
    · simp only [i.2, ↓reduceDIte]; exact hi
    · exact Fin.ext rfl
  · intro a _ hne
    have ha : a.1 < min d m := by by_contra h; simp [h] at hne
    simp [ha]

private noncomputable def firstKCoordSubspace (p k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  Submodule.span ℝ (Set.range fun i : Fin (min k p) ↦
    EuclideanSpace.single ⟨i.1, by omega⟩ (1 : ℝ))

private theorem mem_firstKCoordSubspace_iff {p k : ℕ} (hk : k ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    x ∈ firstKCoordSubspace p k ↔ ∀ i : Fin p, k ≤ i.1 → x.ofLp i = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩ i hi
      have hjk : j.1 < k := lt_of_lt_of_le j.2 (Nat.min_le_left k p)
      have hne : i ≠ ⟨j.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      simp [hne]
    · intro i _; simp
    · intro u v _ _ hu hv i hi; simp [hu i hi, hv i hi]
    · intro c u _ hu i hi; simp [hu i hi]
  · intro hx
    have hrepr : x = ∑ i : Fin (min k p),
        x.ofLp ⟨i.1, by omega⟩ • EuclideanSpace.single ⟨i.1, by omega⟩ (1 : ℝ) := by
      ext l
      rw [ofLp_sum_apply]
      by_cases hl : l.1 < k
      · rw [Finset.sum_eq_single (⟨l.1, by omega⟩ : Fin (min k p))]
        · simp
        · intro i _ hi
          have hne : l ≠ ⟨i.1, by omega⟩ := fun heq ↦ hi (Fin.ext (congrArg Fin.val heq).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hx l (by omega)]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hik : i.1 < k := lt_of_lt_of_le i.2 (Nat.min_le_left k p)
        have hne : l ≠ ⟨i.1, by omega⟩ := fun heq ↦ by
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        simp [hne]
    rw [hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩

private theorem mem_firstKCoordSubspace_orthogonal_iff {p k : ℕ} (hk : k ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    x ∈ (firstKCoordSubspace p k)ᗮ ↔ ∀ i : Fin p, i.1 < k → x.ofLp i = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx i hi
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ firstKCoordSubspace p k := by
      rw [mem_firstKCoordSubspace_iff hk]
      intro j hj
      have hne : j ≠ i := fun h ↦ by omega
      simp [hne]
    have h0 := hx _ hmem
    rw [EuclideanSpace.inner_single_left] at h0
    simpa using h0
  · intro hx u hu
    rw [mem_firstKCoordSubspace_iff hk] at hu
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.1 < k
    · simp [hx i hi]
    · simp [hu i (by omega)]

private theorem finrank_firstKCoordSubspace {p k : ℕ} (hk : k ≤ p) :
    Module.finrank ℝ (firstKCoordSubspace p k) = k := by
  have hli : LinearIndependent ℝ (fun i : Fin (min k p) ↦
      EuclideanSpace.single (⟨i.1, by omega⟩ : Fin p) (1 : ℝ)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp ⟨i.1, by omega⟩) hg
    rw [ofLp_sum_apply, PiLp.zero_apply] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro j _ hj
      have hne : (⟨i.1, by omega⟩ : Fin p) ≠ ⟨j.1, by omega⟩ := fun heq ↦
        hj (Fin.ext (congrArg Fin.val heq).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [firstKCoordSubspace, finrank_span_eq_card hli, Fintype.card_fin]
  omega

/-- Every real `d × m` matrix `A` admits a top-`k` singular subspace pair `(U, V)` for any
`k ≤ min d m`. -/
theorem exists_isTopSingularSubspacePair {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    {k : ℕ} (hk : k ≤ min d m) :
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      IsTopSingularSubspacePair A k U V := by
  obtain ⟨Umat, Vmat, hA⟩ := exists_svd_factorization A
  set D : Matrix (Fin d) (Fin m) ℝ := rectDiag d m (singVal A)
  have hA' : A = (Umat : Matrix (Fin d) (Fin d) ℝ) * D * (Vmat : Matrix (Fin m) (Fin m) ℝ)ᴴ := hA
  have hkd : k ≤ d := le_trans hk (Nat.min_le_left d m)
  have hkm : k ≤ m := le_trans hk (Nat.min_le_right d m)
  have hU1 : (Umat : Matrix (Fin d) (Fin d) ℝ) * (Umat : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Umat.2
  have hU2 : (Umat : Matrix (Fin d) (Fin d) ℝ)ᴴ * (Umat : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Umat.2
  have hV1 : (Vmat : Matrix (Fin m) (Fin m) ℝ) * (Vmat : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Vmat.2
  have hV2 : (Vmat : Matrix (Fin m) (Fin m) ℝ)ᴴ * (Vmat : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Vmat.2
  let eU : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofLinearMap (Matrix.toEuclideanLin (Umat : Matrix (Fin d) (Fin d) ℝ))
      (Matrix.toEuclideanLin (Umat : Matrix (Fin d) (Fin d) ℝ)ᴴ)
      (by rw [← toEuclideanLin_mul, hU1, toEuclideanLin_one])
      (by rw [← toEuclideanLin_mul, hU2, toEuclideanLin_one])
  let eV : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearEquiv.ofLinearMap (Matrix.toEuclideanLin (Vmat : Matrix (Fin m) (Fin m) ℝ))
      (Matrix.toEuclideanLin (Vmat : Matrix (Fin m) (Fin m) ℝ)ᴴ)
      (by rw [← toEuclideanLin_mul, hV1, toEuclideanLin_one])
      (by rw [← toEuclideanLin_mul, hV2, toEuclideanLin_one])
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (firstKCoordSubspace d k).map eU.toLinearMap
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (firstKCoordSubspace m k).map eV.toLinearMap
  have heU_apply : ∀ x, eU x = Matrix.toEuclideanLin (Umat : Matrix (Fin d) (Fin d) ℝ) x :=
    fun _ ↦ rfl
  have heU_symm : ∀ x, eU.symm x = Matrix.toEuclideanLin (Umat : Matrix (Fin d) (Fin d) ℝ)ᴴ x :=
    fun _ ↦ rfl
  have heV_apply : ∀ x, eV x = Matrix.toEuclideanLin (Vmat : Matrix (Fin m) (Fin m) ℝ) x :=
    fun _ ↦ rfl
  have heV_symm : ∀ x, eV.symm x = Matrix.toEuclideanLin (Vmat : Matrix (Fin m) (Fin m) ℝ)ᴴ x :=
    fun _ ↦ rfl
  have hA_apply : ∀ x, Matrix.toEuclideanLin A x = eU (Matrix.toEuclideanLin D (eV.symm x)) := by
    intro x
    rw [hA', toEuclideanLin_mul, toEuclideanLin_mul]
    rfl
  have hAh_apply : ∀ y, Matrix.toEuclideanLin Aᴴ y = eV (Matrix.toEuclideanLin Dᴴ (eU.symm y)) := by
    intro y
    have hAh : Aᴴ = (Vmat : Matrix (Fin m) (Fin m) ℝ) * Dᴴ *
        (Umat : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
      rw [hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hAh, toEuclideanLin_mul, toEuclideanLin_mul]
    rfl
  have hDh : Dᴴ = rectDiag m d (fun i ↦ singVal A (Fin.cast (Nat.min_comm m d) i)) := by
    simpa [D] using rectDiag_conjTranspose d m (singVal A)
  have hmemU : ∀ y, y ∈ U ↔ eU.symm y ∈ firstKCoordSubspace d k := fun y ↦ by
    simp only [U, Submodule.mem_map]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by rw [← hy, LinearEquiv.coe_coe, eU.symm_apply_apply]; exact hz,
      fun h ↦ ⟨eU.symm y, h, by simp⟩⟩
  have hmemV : ∀ x, x ∈ V ↔ eV.symm x ∈ firstKCoordSubspace m k := fun x ↦ by
    simp only [V, Submodule.mem_map]
    exact ⟨fun ⟨z, hz, hx⟩ ↦ by rw [← hx, LinearEquiv.coe_coe, eV.symm_apply_apply]; exact hz,
      fun h ↦ ⟨eV.symm x, h, by simp⟩⟩
  have hmemU_orth : ∀ y, y ∈ Uᗮ ↔ eU.symm y ∈ (firstKCoordSubspace d k)ᗮ := fun y ↦ by
    simp only [Submodule.mem_orthogonal, hmemU]
    constructor
    · intro hy u hu
      have h1 := hy (eU u) (by simpa using hu)
      rwa [heU_apply, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h1
    · intro hy u hu
      have h1 := hy (eU.symm u) hu
      rwa [heU_symm, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_left, ← heU_apply, eU.apply_symm_apply] at h1
  have hmemV_orth : ∀ x, x ∈ Vᗮ ↔ eV.symm x ∈ (firstKCoordSubspace m k)ᗮ := fun x ↦ by
    simp only [Submodule.mem_orthogonal, hmemV]
    constructor
    · intro hx v hv
      have h1 := hx (eV v) (by simpa using hv)
      rwa [heV_apply, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h1
    · intro hx v hv
      have h1 := hx (eV.symm v) hv
      rwa [heV_symm, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_left, ← heV_apply, eV.apply_symm_apply] at h1
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSingularSubspacePair_iff]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hA_apply, hmemU, eU.symm_apply_apply, mem_firstKCoordSubspace_iff hkd]
      rw [hmemV, mem_firstKCoordSubspace_iff hkm] at hx
      intro i hi
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i.1 = j.1
      · rw [hx j (by omega), mul_zero]
      · dsimp only [D]
        rw [rectDiag_apply_of_ne d m _ hij, zero_mul]
    · rw [hAh_apply, hmemV, eV.symm_apply_apply, mem_firstKCoordSubspace_iff hkm, hDh]
      rw [hmemU, mem_firstKCoordSubspace_iff hkd] at hy
      intro j hj
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hji : j.1 = i.1
      · rw [hy i (by omega), mul_zero]
      · rw [rectDiag_apply_of_ne m d _ hji, zero_mul]
  · rw [LinearEquiv.finrank_map_eq, finrank_firstKCoordSubspace hkd]
  · rw [LinearEquiv.finrank_map_eq, finrank_firstKCoordSubspace hkm]
  · intro v hv
    rw [hA_apply, heU_apply, toEuclideanLin_unitary_norm]
    set z := eV.symm v
    have hz_norm : ‖z‖ = ‖v‖ := toEuclideanLin_unitary_conjTranspose_norm Vmat v
    rw [← hz_norm]
    by_cases hk0 : k = 0
    · subst hk0; simp [kthSingVal]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [kthSingVal_eq_singVal A hkpos hk]
      have hz_mem : ∀ j : Fin m, k ≤ j.1 → z.ofLp j = 0 :=
        (mem_firstKCoordSubspace_iff hkm z).mp ((hmemV v).mp hv)
      have hsq : (singVal A ⟨k - 1, by omega⟩ * ‖z‖) ^ 2 ≤
          ‖Matrix.toEuclideanLin D z‖ ^ 2 := by
        rw [mul_pow, norm_sq_rectDiag_apply, EuclideanSpace.norm_sq_eq]
        have hsum_z : ∑ j : Fin m, ‖z.ofLp j‖ ^ 2 =
            ∑ i : Fin (min d m), (if i.1 < k then (z.ofLp ⟨i.1, by omega⟩) ^ 2 else 0) := by
          refine Finset.sum_bij_ne_zero (fun j _ hj ↦ ⟨j.1, ?_⟩) ?_ ?_ ?_ ?_
          · have : j.1 < k := by
              by_contra hge
              have h0 := hz_mem j (by omega)
              simp [h0] at hj
            omega
          · intro _ _ _; exact Finset.mem_univ _
          · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro i _ hi
            have hik : i.1 < k := by by_contra h; simp [h] at hi
            refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
            simp only [hik, ↓reduceIte] at hi
            simpa [Real.norm_eq_abs, sq_abs] using hi
          · intro j _ hj
            have hjk : j.1 < k := by
              by_contra hge; simp [hz_mem j (by omega)] at hj
            simp [hjk, Real.norm_eq_abs, sq_abs]
        rw [hsum_z, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hik : i.1 < k
        · simp only [hik, ↓reduceIte, mul_pow]
          have hle : singVal A ⟨k - 1, by omega⟩ ≤ singVal A i :=
            singVal_antitone A (show i ≤ ⟨k - 1, by omega⟩ by change i.1 ≤ k - 1; omega)
          have hsqle : singVal A ⟨k - 1, by omega⟩ ^ 2 ≤ singVal A i ^ 2 := by
            nlinarith [singVal_nonneg A ⟨k - 1, by omega⟩, singVal_nonneg A i]
          exact mul_le_mul_of_nonneg_right hsqle (sq_nonneg _)
        · simp only [hik, ↓reduceIte, mul_zero]
          exact sq_nonneg _
      nlinarith [singVal_nonneg A ⟨k - 1, by omega⟩, norm_nonneg z,
        norm_nonneg (Matrix.toEuclideanLin D z)]
  · intro u hu
    rw [hAh_apply, heV_apply, toEuclideanLin_unitary_norm, hDh]
    set z := eU.symm u
    have hz_norm : ‖z‖ = ‖u‖ := toEuclideanLin_unitary_conjTranspose_norm Umat u
    rw [← hz_norm]
    by_cases hk0 : k = 0
    · subst hk0; simp [kthSingVal]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [kthSingVal_eq_singVal A hkpos hk]
      have hz_mem : ∀ i : Fin d, k ≤ i.1 → z.ofLp i = 0 :=
        (mem_firstKCoordSubspace_iff hkd z).mp ((hmemU u).mp hu)
      have hsq : (singVal A ⟨k - 1, by omega⟩ * ‖z‖) ^ 2 ≤
          ‖Matrix.toEuclideanLin
            (rectDiag m d fun i ↦ singVal A (Fin.cast (Nat.min_comm m d) i)) z‖ ^ 2 := by
        rw [mul_pow, norm_sq_rectDiag_apply, EuclideanSpace.norm_sq_eq]
        have hsum_z : ∑ j : Fin d, ‖z.ofLp j‖ ^ 2 =
            ∑ i : Fin (min m d), (if i.1 < k then (z.ofLp ⟨i.1, by omega⟩) ^ 2 else 0) := by
          refine Finset.sum_bij_ne_zero (fun j _ hj ↦ ⟨j.1, ?_⟩) ?_ ?_ ?_ ?_
          · have : j.1 < k := by
              by_contra hge
              simp [hz_mem j (by omega)] at hj
            omega
          · intro _ _ _; exact Finset.mem_univ _
          · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro i _ hi
            have hik : i.1 < k := by by_contra h; simp [h] at hi
            refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
            simp only [hik, ↓reduceIte] at hi
            simpa [Real.norm_eq_abs, sq_abs] using hi
          · intro j _ hj
            have hjk : j.1 < k := by
              by_contra hge; simp [hz_mem j (by omega)] at hj
            simp [hjk, Real.norm_eq_abs, sq_abs]
        rw [hsum_z, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hik : i.1 < k
        · simp only [hik, ↓reduceIte, mul_pow]
          have hle : singVal A ⟨k - 1, by omega⟩ ≤ singVal A (Fin.cast (Nat.min_comm m d) i) :=
            singVal_antitone A (show Fin.cast (Nat.min_comm m d) i ≤ ⟨k - 1, by omega⟩ by
              change i.1 ≤ k - 1; omega)
          have hsqle : singVal A ⟨k - 1, by omega⟩ ^ 2 ≤
              singVal A (Fin.cast (Nat.min_comm m d) i) ^ 2 := by
            nlinarith [singVal_nonneg A ⟨k - 1, by omega⟩,
              singVal_nonneg A (Fin.cast (Nat.min_comm m d) i)]
          exact mul_le_mul_of_nonneg_right hsqle (sq_nonneg _)
        · simp only [hik, ↓reduceIte, mul_zero]
          exact sq_nonneg _
      nlinarith [singVal_nonneg A ⟨k - 1, by omega⟩, norm_nonneg z,
        norm_nonneg (Matrix.toEuclideanLin
          (rectDiag m d fun i ↦ singVal A (Fin.cast (Nat.min_comm m d) i)) z)]
  · intro v hv
    rw [hA_apply, heU_apply, toEuclideanLin_unitary_norm]
    set z := eV.symm v
    have hz_norm : ‖z‖ = ‖v‖ := toEuclideanLin_unitary_conjTranspose_norm Vmat v
    rw [← hz_norm]
    have hz_orth : ∀ j : Fin m, j.1 < k → z.ofLp j = 0 :=
      (mem_firstKCoordSubspace_orthogonal_iff hkm z).mp ((hmemV_orth v).mp hv)
    have hsq : ‖Matrix.toEuclideanLin D z‖ ^ 2 ≤ (kthSingVal A (k + 1) * ‖z‖) ^ 2 := by
      rw [norm_sq_rectDiag_apply, mul_pow, EuclideanSpace.norm_sq_eq]
      by_cases hlt : k + 1 ≤ min d m
      · rw [kthSingVal_eq_singVal A (Nat.succ_pos k) hlt]
        have hstep : ∑ i : Fin (min d m), (singVal A i * z.ofLp ⟨i.1, by omega⟩) ^ 2 ≤
            ∑ i : Fin (min d m),
              singVal A ⟨k, by omega⟩ ^ 2 * (z.ofLp ⟨i.1, by omega⟩) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hik : i.1 < k
          · rw [hz_orth ⟨i.1, by omega⟩ hik]; simp
          · rw [mul_pow]
            have hle : singVal A i ≤ singVal A ⟨k, by omega⟩ :=
              singVal_antitone A (show (⟨k, by omega⟩ : Fin (min d m)) ≤ i by
                change k ≤ i.1; omega)
            have hsqle : singVal A i ^ 2 ≤ singVal A ⟨k, by omega⟩ ^ 2 := by
              nlinarith [singVal_nonneg A i, singVal_nonneg A ⟨k, by omega⟩]
            exact mul_le_mul_of_nonneg_right hsqle (sq_nonneg _)
        refine hstep.trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hinj : Function.Injective (fun i : Fin (min d m) ↦ (⟨i.1, by omega⟩ : Fin m)) :=
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
        calc ∑ i : Fin (min d m), (z.ofLp ⟨i.1, by omega⟩) ^ 2
            = ∑ i : Fin (min d m), ‖z.ofLp ⟨i.1, by omega⟩‖ ^ 2 := by
                simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ j : Fin m, ‖z.ofLp j‖ ^ 2 :=
                (Finset.sum_map Finset.univ ⟨fun i : Fin (min d m) ↦ (⟨i.1, by omega⟩ : Fin m),
                  hinj⟩ (fun j ↦ ‖z.ofLp j‖ ^ 2)).symm.le.trans
                  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
      · have hzero : ∑ i : Fin (min d m), (singVal A i * z.ofLp ⟨i.1, by omega⟩) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hik : i.1 < k := by omega
          rw [hz_orth ⟨i.1, by omega⟩ hik]; simp
        rw [hzero]
        positivity
    nlinarith [mul_nonneg (kthSingVal_nonneg A (k + 1)) (norm_nonneg z),
      norm_nonneg (Matrix.toEuclideanLin D z)]
  · intro u hu
    rw [hAh_apply, heV_apply, toEuclideanLin_unitary_norm, hDh]
    set z := eU.symm u
    have hz_norm : ‖z‖ = ‖u‖ := toEuclideanLin_unitary_conjTranspose_norm Umat u
    rw [← hz_norm]
    have hz_orth : ∀ i : Fin d, i.1 < k → z.ofLp i = 0 :=
      (mem_firstKCoordSubspace_orthogonal_iff hkd z).mp ((hmemU_orth u).mp hu)
    have hsq : ‖Matrix.toEuclideanLin
        (rectDiag m d fun i ↦ singVal A (Fin.cast (Nat.min_comm m d) i)) z‖ ^ 2 ≤
        (kthSingVal A (k + 1) * ‖z‖) ^ 2 := by
      rw [norm_sq_rectDiag_apply, mul_pow, EuclideanSpace.norm_sq_eq]
      by_cases hlt : k + 1 ≤ min d m
      · rw [kthSingVal_eq_singVal A (Nat.succ_pos k) hlt]
        have hstep : ∑ i : Fin (min m d),
            (singVal A (Fin.cast (Nat.min_comm m d) i) * z.ofLp ⟨i.1, by omega⟩) ^ 2 ≤
            ∑ i : Fin (min m d),
              singVal A ⟨k, by omega⟩ ^ 2 * (z.ofLp ⟨i.1, by omega⟩) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hik : i.1 < k
          · rw [hz_orth ⟨i.1, by omega⟩ hik]; simp
          · rw [mul_pow]
            have hle : singVal A (Fin.cast (Nat.min_comm m d) i) ≤ singVal A ⟨k, by omega⟩ :=
              singVal_antitone A (show (⟨k, by omega⟩ : Fin (min d m)) ≤
                Fin.cast (Nat.min_comm m d) i by change k ≤ i.1; omega)
            have hsqle : singVal A (Fin.cast (Nat.min_comm m d) i) ^ 2 ≤
                singVal A ⟨k, by omega⟩ ^ 2 := by
              nlinarith [singVal_nonneg A (Fin.cast (Nat.min_comm m d) i),
                singVal_nonneg A ⟨k, by omega⟩]
            exact mul_le_mul_of_nonneg_right hsqle (sq_nonneg _)
        refine hstep.trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hinj : Function.Injective (fun i : Fin (min m d) ↦ (⟨i.1, by omega⟩ : Fin d)) :=
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
        calc ∑ i : Fin (min m d), (z.ofLp ⟨i.1, by omega⟩) ^ 2
            = ∑ i : Fin (min m d), ‖z.ofLp ⟨i.1, by omega⟩‖ ^ 2 := by
                simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ j : Fin d, ‖z.ofLp j‖ ^ 2 :=
                (Finset.sum_map Finset.univ ⟨fun i : Fin (min m d) ↦ (⟨i.1, by omega⟩ : Fin d),
                  hinj⟩ (fun j ↦ ‖z.ofLp j‖ ^ 2)).symm.le.trans
                  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
      · have hzero : ∑ i : Fin (min m d),
            (singVal A (Fin.cast (Nat.min_comm m d) i) * z.ofLp ⟨i.1, by omega⟩) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hik : i.1 < k := by omega
          rw [hz_orth ⟨i.1, by omega⟩ hik]; simp
        rw [hzero]
        positivity
    nlinarith [mul_nonneg (kthSingVal_nonneg A (k + 1)) (norm_nonneg z),
      norm_nonneg (Matrix.toEuclideanLin
        (rectDiag m d fun i ↦ singVal A (Fin.cast (Nat.min_comm m d) i)) z)]

/-- Canonical top-`k` left singular subspace of a real `d × m` matrix `A` (with `k ≤ min d m`). -/
noncomputable def topLeftSingularSubspace {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (k : ℕ) (hk : k ≤ min d m) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (exists_isTopSingularSubspacePair A hk).choose

/-- Canonical top-`k` right singular subspace of a real `d × m` matrix `A` (with `k ≤ min d m`). -/
noncomputable def topRightSingularSubspace {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (k : ℕ) (hk : k ≤ min d m) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (exists_isTopSingularSubspacePair A hk).choose_spec.choose

/-- Specification of the canonical top-`k` singular subspace pair. -/
theorem topSingularSubspacePair_spec {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    {k : ℕ} (hk : k ≤ min d m) :
    IsTopSingularSubspacePair A k
      (topLeftSingularSubspace A k hk) (topRightSingularSubspace A k hk) :=
  (exists_isTopSingularSubspacePair A hk).choose_spec.choose_spec

/-- The orthogonal projection matrix `P_U` onto the top-`k` left singular subspace of `A`. -/
noncomputable def topLeftProj {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (k : ℕ) (hk : k ≤ min d m) : Matrix (Fin d) (Fin d) ℝ :=
  orthProjMatrix (topLeftSingularSubspace A k hk)

theorem topLeftProj_eq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (hk : k ≤ min d m) :
    topLeftProj A k hk = orthProjMatrix (topLeftSingularSubspace A k hk) := by
  unfold topLeftProj; rfl

/-- Uniqueness of the top-`k` singular subspace pair whenever there is a strict singular value
gap `s_{k+1}(A) < s_k(A)`. -/
theorem isTopSingularSubspacePair_unique_of_gap {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {k : ℕ} {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (h1 : IsTopSingularSubspacePair A k U₁ V₁)
    (h2 : IsTopSingularSubspacePair A k U₂ V₂)
    (hgap : kthSingVal A (k + 1) < kthSingVal A k) :
    U₁ = U₂ ∧ V₁ = V₂ := by
  have hδ : 0 < kthSingVal A k - kthSingVal A (k + 1) := sub_pos.mpr hgap
  have hδα : kthSingVal A k - kthSingVal A (k + 1) ≤ kthSingVal A k := by
    linarith [kthSingVal_nonneg A (k + 1)]
  have hwed := wedin_sinTheta h2.1 h1.1 hδ hδα h1.2.2.2.1 h1.2.2.2.2.1 (by
    intro v hv
    simpa only [sub_sub_cancel] using h2.2.2.2.2.2.1 v hv)
  simp only [sub_self, Matrix.zero_mul, spectralOpNorm_zero, max_self, zero_div] at hwed
  have hU_le : U₁ ≤ U₂ := (sinThetaOpDist_eq_zero_iff U₁ U₂).mp
    (le_antisymm ((le_max_left _ _).trans hwed) (sinThetaOpDist_nonneg U₁ U₂))
  have hV_le : V₁ ≤ V₂ := (sinThetaOpDist_eq_zero_iff V₁ V₂).mp
    (le_antisymm ((le_max_right _ _).trans hwed) (sinThetaOpDist_nonneg V₁ V₂))
  exact ⟨Submodule.eq_of_le_of_finrank_eq hU_le (h1.2.1.trans h2.2.1.symm),
    Submodule.eq_of_le_of_finrank_eq hV_le (h1.2.2.1.trans h2.2.2.1.symm)⟩

/-- If `B` has rank `k` and all its columns lie in a `k`-dimensional subspace `V`, then `V` is
the left subspace of every top-`k` singular subspace pair of `B`. -/
theorem leftSubspace_eq_of_rank_eq {d m : ℕ} {B : Matrix (Fin d) (Fin m) ℝ}
    {k : ℕ} {V U_B : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {W_B : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdimV : Module.finrank ℝ V = k)
    (hcols : ∀ j : Fin m, WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : B.rank = k)
    (hpair : IsTopSingularSubspacePair B k U_B W_B) :
    U_B = V := by
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : U_B = ⊥ := Submodule.finrank_eq_zero.mp hpair.2.1
    have h2 : V = ⊥ := Submodule.finrank_eq_zero.mp hdimV
    exact h1.trans h2.symm
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hsk_pos : 0 < kthSingVal B k := (kthSingVal_pos_iff B hkpos).mpr hrank.ge
    have hU_le_range : U_B ≤ LinearMap.range (Matrix.toEuclideanLin B) := by
      -- Since `Bᴴ` is injective on `U_B`, `U_B ∩ (range B)ᗮ = {0}`.
      -- Better: `B` maps `W_B` injectively into `U_B`, and `finrank W_B = finrank U_B = k`,
      -- so `B` maps `W_B` surjectively onto `U_B`!
      have hpair_sub := hpair.1
      rw [isSingularSubspacePair_iff] at hpair_sub
      let f : W_B →ₗ[ℝ] U_B :=
        LinearMap.codRestrict U_B ((Matrix.toEuclideanLin B).domRestrict W_B)
          (fun w ↦ hpair_sub.1 w.1 w.2)
      have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun w hw ↦ by
        have hw' : Matrix.toEuclideanLin B w.1 = 0 := congrArg Subtype.val hw
        have hlb := hpair.2.2.2.1 w.1 w.2
        rw [hw', norm_zero] at hlb
        exact Subtype.ext (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
      have hsurj : Function.Surjective f :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (hpair.2.2.1.trans hpair.2.1.symm)).mp hinj
      intro u hu
      obtain ⟨w, hw⟩ := hsurj ⟨u, hu⟩
      exact ⟨w.1, congrArg Subtype.val hw⟩
    have hrange_le : LinearMap.range (Matrix.toEuclideanLin B) ≤ V := by
      rintro _ ⟨x, rfl⟩
      exact mem_of_cols_mem hcols x
    exact Submodule.eq_of_le_of_finrank_eq (hU_le_range.trans hrange_le)
      (hpair.2.1.trans hdimV.symm)

end TopSingularSubspaces

/-! ### Section 3: Lemma 2.2 (Principal Angle and Wedin Perturbation Bound) -/

section Lemma22

/-- The sine of the unoriented angle between two vectors in `ℝ^d`. -/
noncomputable def vecSinAngle {d : ℕ} (v v' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sin (InnerProductGeometry.angle v v')

/-- The principal angle sine `sin ∠(U, U') := sup_{v ∈ U \ {0}} inf_{v' ∈ U' \ {0}} sin ∠(v, v')`
between two subspaces `U, U' ⊆ ℝ^d` (Lemma 2.2, `main.tex:225`). -/
noncomputable def subspaceSinAngle {d : ℕ} (U U' : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ v : {x : U // (x : EuclideanSpace ℝ (Fin d)) ≠ 0},
    ⨅ v' : {y : U' // (y : EuclideanSpace ℝ (Fin d)) ≠ 0}, vecSinAngle v.1.1 v'.1.1

private theorem vecSinAngle_nonneg {d : ℕ} (v v' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ vecSinAngle v v' :=
  Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg v v')
    (InnerProductGeometry.angle_le_pi v v')

private theorem vecSinAngle_sq {d : ℕ} {v v' : EuclideanSpace ℝ (Fin d)}
    (_hv : v ≠ 0) (_hv' : v' ≠ 0) :
    vecSinAngle v v' ^ 2 = 1 - (⟪v, v'⟫ / (‖v‖ * ‖v'‖)) ^ 2 := by
  unfold vecSinAngle
  rw [Real.sin_sq, InnerProductGeometry.cos_angle]

private theorem norm_sub_starProjection_div_le_vecSinAngle {d : ℕ}
    (U' : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {v v' : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) (hv' : v' ≠ 0) (hv'_mem : v' ∈ U') :
    ‖v - U'.starProjection v‖ / ‖v‖ ≤ vecSinAngle v v' := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnv' : 0 < ‖v'‖ := norm_pos_iff.mpr hv'
  have hnn_lhs : 0 ≤ ‖v - U'.starProjection v‖ / ‖v‖ := by positivity
  have hnn_rhs : 0 ≤ vecSinAngle v v' := vecSinAngle_nonneg v v'
  suffices hsq : (‖v - U'.starProjection v‖ / ‖v‖) ^ 2 ≤ vecSinAngle v v' ^ 2 by
    nlinarith
  rw [vecSinAngle_sq hv hv', div_pow]
  -- `⟪v, v'⟫ = ⟪P_{U'} v, v'⟫` since `v - P_{U'} v ∈ U'ᗮ` and `v' ∈ U'`.
  have hinner : ⟪v, v'⟫ = ⟪U'.starProjection v, v'⟫ := by
    have h0 : ⟪v - U'.starProjection v, v'⟫ = 0 :=
      (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v) v' hv'_mem
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0
  have hcs : ⟪U'.starProjection v, v'⟫ ^ 2 ≤ ‖U'.starProjection v‖ ^ 2 * ‖v'‖ ^ 2 := by
    have h := abs_real_inner_le_norm (U'.starProjection v) v'
    have h2 : |⟪U'.starProjection v, v'⟫| ^ 2 ≤ (‖U'.starProjection v‖ * ‖v'‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs, mul_pow] using h2
  have hpyth : ‖v - U'.starProjection v‖ ^ 2 + ‖U'.starProjection v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h0 : ⟪v - U'.starProjection v, U'.starProjection v⟫ = 0 :=
      (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v) _
        (U'.starProjection_apply_mem v)
    have hsum : (v - U'.starProjection v) + U'.starProjection v = v := sub_add_cancel _ _
    have h := norm_add_sq_real (v - U'.starProjection v) (U'.starProjection v)
    rw [hsum, h0] at h
    linarith
  have hratio : (⟪v, v'⟫ / (‖v‖ * ‖v'‖)) ^ 2 ≤ ‖U'.starProjection v‖ ^ 2 / ‖v‖ ^ 2 := by
    rw [hinner, div_pow, mul_pow]
    have hden : 0 < ‖v‖ ^ 2 * ‖v'‖ ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [hcs, sq_nonneg ‖v‖]
  have h1 : ‖v - U'.starProjection v‖ ^ 2 / ‖v‖ ^ 2 =
      1 - ‖U'.starProjection v‖ ^ 2 / ‖v‖ ^ 2 := by
    have hnv2 : ‖v‖ ^ 2 ≠ 0 := by positivity
    field_simp [hnv2]
    linarith
  linarith

private theorem iInf_vecSinAngle_eq_norm_sub_proj_div {d : ℕ}
    {U' : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hU'_pos : 0 < Module.finrank ℝ U')
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    (⨅ v' : {y : U' // (y : EuclideanSpace ℝ (Fin d)) ≠ 0}, vecSinAngle v v'.1.1) =
      ‖v - U'.starProjection v‖ / ‖v‖ := by
  have : Nonempty {y : U' // (y : EuclideanSpace ℝ (Fin d)) ≠ 0} := by
    have : Nontrivial U' := Module.nontrivial_of_finrank_pos hU'_pos
    obtain ⟨y, hy⟩ := exists_ne (0 : U')
    exact ⟨⟨y, fun h ↦ hy (Subtype.ext h)⟩⟩
  refine le_antisymm ?_ ?_
  · by_cases hp : U'.starProjection v = 0
    · obtain ⟨v'⟩ := ‹Nonempty {y : U' // (y : EuclideanSpace ℝ (Fin d)) ≠ 0}›
      refine ciInf_le_of_le ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ vecSinAngle_nonneg v w.1.1⟩ v' ?_
      have hinner : ⟪v, v'.1.1⟫ = 0 := by
        have h0 : ⟪v - U'.starProjection v, v'.1.1⟫ = 0 :=
          (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v)
            v'.1.1 v'.1.2
        simpa [hp] using h0
      have hsq : vecSinAngle v v'.1.1 ^ 2 = 1 := by
        rw [vecSinAngle_sq hv v'.2, hinner]; simp
      have hsin1 : vecSinAngle v v'.1.1 = 1 := by
        nlinarith [vecSinAngle_nonneg v v'.1.1]
      rw [hsin1, hp, sub_zero, div_self (norm_ne_zero_iff.mpr hv)]
    · let w : {y : U' // (y : EuclideanSpace ℝ (Fin d)) ≠ 0} :=
        ⟨⟨U'.starProjection v, U'.starProjection_apply_mem v⟩, hp⟩
      refine ciInf_le_of_le ⟨0, fun _ ⟨u, hu⟩ ↦ hu ▸ vecSinAngle_nonneg v u.1.1⟩ w ?_
      have hinner : ⟪v, U'.starProjection v⟫ = ‖U'.starProjection v‖ ^ 2 := by
        have h0 : ⟪v - U'.starProjection v, U'.starProjection v⟫ = 0 :=
          (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v) _
            (U'.starProjection_apply_mem v)
        rw [inner_sub_left, sub_eq_zero] at h0
        rw [h0, real_inner_self_eq_norm_sq]
      have hpyth : ‖v - U'.starProjection v‖ ^ 2 + ‖U'.starProjection v‖ ^ 2 = ‖v‖ ^ 2 := by
        have h0 : ⟪v - U'.starProjection v, U'.starProjection v⟫ = 0 :=
          (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v) _
            (U'.starProjection_apply_mem v)
        have h := norm_add_sq_real (v - U'.starProjection v) (U'.starProjection v)
        rw [sub_add_cancel, h0] at h
        linarith
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hnp : ‖U'.starProjection v‖ ≠ 0 := norm_ne_zero_iff.mpr hp
      have hsq : vecSinAngle v w.1.1 ^ 2 = (‖v - U'.starProjection v‖ / ‖v‖) ^ 2 := by
        change vecSinAngle v (U'.starProjection v) ^ 2 = _
        rw [vecSinAngle_sq hv hp, hinner, div_pow]
        field_simp [hnv, hnp]
        linarith
      have hnn1 : 0 ≤ vecSinAngle v w.1.1 := vecSinAngle_nonneg v w.1.1
      have hnn2 : 0 ≤ ‖v - U'.starProjection v‖ / ‖v‖ := by positivity
      nlinarith
  · exact le_ciInf fun v' ↦ norm_sub_starProjection_div_le_vecSinAngle U' hv v'.2 v'.1.2

/-- For equal-dimensional positive-dimensional subspaces `U, U' ⊆ ℝ^d`, the principal-angle sine
equals `‖P_U - P_{U'}‖_op` (Lemma 2.2 equality, `main.tex:225`). -/
theorem subspaceSinAngle_eq_spectralOpNorm_proj_sub {d : ℕ}
    {U U' : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < Module.finrank ℝ U) (hdim : Module.finrank ℝ U = Module.finrank ℝ U') :
    subspaceSinAngle U U' = spectralOpNorm (orthProjMatrix U - orthProjMatrix U') := by
  have hpos' : 0 < Module.finrank ℝ U' := hdim ▸ hpos
  rw [← sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq hdim,
    sinThetaOpDist_eq_norm_sinThetaMap]
  unfold subspaceSinAngle
  have hrew : (fun v : {x : U // (x : EuclideanSpace ℝ (Fin d)) ≠ 0} ↦
      ⨅ v' : {y : U' // (y : EuclideanSpace ℝ (Fin d)) ≠ 0}, vecSinAngle v.1.1 v'.1.1) =
      fun v ↦ ‖v.1.1 - U'.starProjection v.1.1‖ / ‖v.1.1‖ := by
    funext v; exact iInf_vecSinAngle_eq_norm_sub_proj_div hpos' v.2
  rw [hrew]
  have : Nonempty {x : U // (x : EuclideanSpace ℝ (Fin d)) ≠ 0} := by
    have : Nontrivial U := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    exact ⟨⟨x, fun h ↦ hx (Subtype.ext h)⟩⟩
  have hsub_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      v ∈ U → v - U'.starProjection v = U.sinThetaMap U' v := by
    intro v hv
    rw [Submodule.sinThetaMap_def]
    simp [Submodule.starProjection_orthogonal, Submodule.starProjection_eq_self_iff.mpr hv]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun v ↦ ?_
    rw [hsub_eq v.1.1 v.1.2, div_le_iff₀ (norm_pos_iff.mpr v.2)]
    exact ContinuousLinearMap.le_opNorm (U.sinThetaMap U') v.1.1
  · refine ContinuousLinearMap.opNorm_le_bound (U.sinThetaMap U')
      (le_ciSup_of_le ⟨1, by
        rintro _ ⟨v, rfl⟩
        rw [div_le_one (norm_pos_iff.mpr v.2)]
        have h0 : ⟪v.1.1 - U'.starProjection v.1.1, U'.starProjection v.1.1⟫ = 0 :=
          (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v.1.1) _
            (U'.starProjection_apply_mem v.1.1)
        have h := norm_add_sq_real (v.1.1 - U'.starProjection v.1.1) (U'.starProjection v.1.1)
        rw [sub_add_cancel, h0] at h
        nlinarith [norm_nonneg (v.1.1 - U'.starProjection v.1.1), norm_nonneg v.1.1,
          sq_nonneg ‖U'.starProjection v.1.1‖]⟩
        (Classical.arbitrary _) (by positivity)) fun x ↦ ?_
    set u := U.starProjection x
    have hu_eq : U.sinThetaMap U' x = u - U'.starProjection u := by
      rw [Submodule.sinThetaMap_def]
      simp [Submodule.starProjection_orthogonal, u]
    rw [hu_eq]
    by_cases hu0 : u = 0
    · simp only [hu0, map_zero, sub_zero, norm_zero]
      exact mul_nonneg (le_ciSup_of_le ⟨1, by
        rintro _ ⟨v, rfl⟩
        rw [div_le_one (norm_pos_iff.mpr v.2)]
        have h0 : ⟪v.1.1 - U'.starProjection v.1.1, U'.starProjection v.1.1⟫ = 0 :=
          (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v.1.1) _
            (U'.starProjection_apply_mem v.1.1)
        have h := norm_add_sq_real (v.1.1 - U'.starProjection v.1.1) (U'.starProjection v.1.1)
        rw [sub_add_cancel, h0] at h
        nlinarith [norm_nonneg (v.1.1 - U'.starProjection v.1.1), norm_nonneg v.1.1,
          sq_nonneg ‖U'.starProjection v.1.1‖]⟩
        (Classical.arbitrary _) (by positivity)) (norm_nonneg x)
    · have hbdd : BddAbove (Set.range fun v : {x : U // (x : EuclideanSpace ℝ (Fin d)) ≠ 0} ↦
          ‖v.1.1 - U'.starProjection v.1.1‖ / ‖v.1.1‖) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨v, rfl⟩
        rw [div_le_one (norm_pos_iff.mpr v.2)]
        have h0 : ⟪v.1.1 - U'.starProjection v.1.1, U'.starProjection v.1.1⟫ = 0 :=
          (Submodule.mem_orthogonal' U' _).mp (U'.sub_starProjection_mem_orthogonal v.1.1) _
            (U'.starProjection_apply_mem v.1.1)
        have h := norm_add_sq_real (v.1.1 - U'.starProjection v.1.1) (U'.starProjection v.1.1)
        rw [sub_add_cancel, h0] at h
        nlinarith [norm_nonneg (v.1.1 - U'.starProjection v.1.1), norm_nonneg v.1.1,
          sq_nonneg ‖U'.starProjection v.1.1‖]
      let v : {y : U // (y : EuclideanSpace ℝ (Fin d)) ≠ 0} :=
        ⟨⟨u, U.starProjection_apply_mem x⟩, hu0⟩
      have hle : ‖u - U'.starProjection u‖ / ‖u‖ ≤
          ⨆ w : {y : U // (y : EuclideanSpace ℝ (Fin d)) ≠ 0},
            ‖w.1.1 - U'.starProjection w.1.1‖ / ‖w.1.1‖ :=
        le_ciSup hbdd v
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have h1 : ‖u - U'.starProjection u‖ ≤
          (⨆ w : {y : U // (y : EuclideanSpace ℝ (Fin d)) ≠ 0},
            ‖w.1.1 - U'.starProjection w.1.1‖ / ‖w.1.1‖) * ‖u‖ :=
        (div_le_iff₀ hnu).mp hle
      have hux : ‖u‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le U x
      have hsup_nn : 0 ≤ ⨆ w : {y : U // (y : EuclideanSpace ℝ (Fin d)) ≠ 0},
          ‖w.1.1 - U'.starProjection w.1.1‖ / ‖w.1.1‖ :=
        le_trans (by positivity) hle
      exact h1.trans (mul_le_mul_of_nonneg_left hux hsup_nn)

/-- **Lemma 2.2** (`lemma:perturb-spectral-bound`, `main.tex:223-228`, citing O'Rourke--Vu--Wang
2018 Theorem 19 / Wedin 1972): for a real `d × n` matrix `B` of rank `r`, perturbation `E`, and
`1 ≤ j ≤ r` with `s_{j+1}(B) < s_j(B)` (where `s_{r+1}(B) = 0`), any top-`j` singular subspace
pairs `(U_B, V_B)` of `B` and `(U_A, V_A)` of `B + E` satisfy
`sin ∠(U_B, U_A) = ‖P_{U_B} - P_{U_A}‖_op ≤ 2 ‖E‖_op / (s_j(B) - s_{j+1}(B))`
and identically for the right singular subspaces `(V_B, V_A)`. -/
theorem lemma_perturb_spectral_bound {d n j : ℕ}
    (B E : Matrix (Fin d) (Fin n) ℝ)
    (hj1 : 1 ≤ j) (_hjr : j ≤ B.rank)
    (hgap : kthSingVal B (j + 1) < kthSingVal B j)
    {U_B U_A : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {V_B V_A : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hB : IsTopSingularSubspacePair B j U_B V_B)
    (hA : IsTopSingularSubspacePair (B + E) j U_A V_A) :
    (subspaceSinAngle U_B U_A = spectralOpNorm (orthProjMatrix U_B - orthProjMatrix U_A) ∧
      spectralOpNorm (orthProjMatrix U_B - orthProjMatrix U_A) ≤
        2 * spectralOpNorm E / (kthSingVal B j - kthSingVal B (j + 1))) ∧
    (subspaceSinAngle V_B V_A = spectralOpNorm (orthProjMatrix V_B - orthProjMatrix V_A) ∧
      spectralOpNorm (orthProjMatrix V_B - orthProjMatrix V_A) ≤
        2 * spectralOpNorm E / (kthSingVal B j - kthSingVal B (j + 1))) := by
  have hdimU : Module.finrank ℝ U_B = Module.finrank ℝ U_A := hB.2.1.trans hA.2.1.symm
  have hdimV : Module.finrank ℝ V_B = Module.finrank ℝ V_A := hB.2.2.1.trans hA.2.2.1.symm
  have hposU : 0 < Module.finrank ℝ U_B := hB.2.1.symm ▸ hj1
  have hposV : 0 < Module.finrank ℝ V_B := hB.2.2.1.symm ▸ hj1
  have hgap_pos : 0 < kthSingVal B j - kthSingVal B (j + 1) := sub_pos.mpr hgap
  have hbound : max (sinThetaOpDist U_B U_A) (sinThetaOpDist V_B V_A) ≤
      2 * spectralOpNorm E / (kthSingVal B j - kthSingVal B (j + 1)) := by
    by_cases hE : (kthSingVal B j - kthSingVal B (j + 1)) / 2 ≤ spectralOpNorm E
    · have hone : 1 ≤ 2 * spectralOpNorm E / (kthSingVal B j - kthSingVal B (j + 1)) := by
        rw [one_le_div hgap_pos]
        linarith
      exact (max_le (sinThetaOpDist_le_one U_B U_A) (sinThetaOpDist_le_one V_B V_A)).trans hone
    · push Not at hE
      have hweyl : kthSingVal (B + E) (j + 1) ≤ kthSingVal B (j + 1) + spectralOpNorm E :=
        kthSingVal_add_le_add_spectralOpNorm B E (j + 1)
      set δ := kthSingVal B j - kthSingVal (B + E) (j + 1)
      have hδ_gt : (kthSingVal B j - kthSingVal B (j + 1)) / 2 < δ := by
        dsimp only [δ]; linarith
      have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_gt
      have hδα : δ ≤ kthSingVal B j := by
        dsimp only [δ]; linarith [kthSingVal_nonneg (B + E) (j + 1)]
      have hwed : max (sinThetaOpDist U_B U_A) (sinThetaOpDist V_B V_A) ≤
          spectralOpNorm E / δ := by
        have h := wedin_sinTheta hA.1 hB.1 hδ_pos hδα hB.2.2.2.1 hB.2.2.2.2.1 (by
          intro v hv
          simpa only [δ, sub_sub_cancel] using hA.2.2.2.2.2.1 v hv)
        have hmul : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
            (W : Submodule ℝ (EuclideanSpace ℝ (Fin q))),
            spectralOpNorm (M * orthProjMatrix W) ≤ spectralOpNorm M := fun M W ↦
          (spectralOpNorm_mul_le _ _).trans <| by
            have hP : spectralOpNorm (orthProjMatrix W) ≤ 1 := by
              rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
              change ‖Matrix.toEuclideanLin (orthProjMatrix W) x‖ ≤ 1 * ‖x‖
              rw [toEuclideanLin_orthProjMatrix, one_mul]
              exact Submodule.norm_starProjection_apply_le W x
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (spectralOpNorm_nonneg M)
        refine h.trans (div_le_div_of_nonneg_right (max_le ?_ ?_) hδ_pos.le)
        · rw [Matrix.conjTranspose_add, add_sub_cancel_left]
          exact (hmul Eᴴ U_B).trans_eq (spectralOpNorm_conjTranspose E)
        · rw [add_sub_cancel_left]
          exact hmul E V_B
      refine hwed.trans ?_
      rw [div_le_div_iff₀ hδ_pos hgap_pos]
      have hEnn : 0 ≤ spectralOpNorm E := spectralOpNorm_nonneg E
      nlinarith
  refine ⟨⟨subspaceSinAngle_eq_spectralOpNorm_proj_sub hposU hdimU, ?_⟩,
    ⟨subspaceSinAngle_eq_spectralOpNorm_proj_sub hposV hdimV, ?_⟩⟩
  · rw [← sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq hdimU]
    exact (le_max_left _ _).trans hbound
  · rw [← sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq hdimV]
    exact (le_max_right _ _).trans hbound

end Lemma22

/-! ### Section 4: Algorithm 1 (`alg:main`) and Deterministic Norm Identities -/

section AlgorithmAndIdentities

/-- **Algorithm 1** (`alg:main`, `main.tex:128-146`): given a `d × (2m + 1)` perturbed matrix `A`
and intrinsic dimension `k ≤ min d m` with `0 < m`, compute the top-`k` left singular subspaces
`U^{(1)}` of `A^{(1)}[1, m]` and `U^{(2)}` of `A^{(2)}[1, m]`, minimize `‖P_{U^{(2)}} A^{(1)} x_j‖`
over `j ∈ {1, ..., m}` to obtain `j₁` and `‖P_{U^{(1)}} A^{(2)} x_j‖` to obtain `j₂`, and return
`j₁` if the first minimum is strictly smaller than the second, else `j₂ + m`. -/
noncomputable def svdNNS {d m : ℕ} (A : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (k : ℕ) (hk : k ≤ min d m) (hm : 0 < m) : Fin (2 * m) :=
  let U₁ := topLeftSingularSubspace (firstHalfData A) k hk
  let U₂ := topLeftSingularSubspace (secondHalfData A) k hk
  let score₁ : Fin m → ℝ := fun j ↦
    ‖U₂.starProjection (Matrix.toEuclideanLin (firstHalf A) (diffVec m j))‖
  let score₂ : Fin m → ℝ := fun j ↦
    ‖U₁.starProjection (Matrix.toEuclideanLin (secondHalf A) (diffVec m j))‖
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let j₁ : Fin m := (Finset.exists_min_image Finset.univ score₁ hne).choose
  let j₂ : Fin m := (Finset.exists_min_image Finset.univ score₂ hne).choose
  if score₁ j₁ < score₂ j₂ then ⟨j₁.1, by omega⟩ else ⟨j₂.1 + m, by omega⟩

/-- The projected noisy squared distance computed by Algorithm 1 for index `j : Fin (2 * m)`. -/
noncomputable def svdProjectedNormSq {d m : ℕ} (A : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (k : ℕ) (hk : k ≤ min d m) (j : Fin (2 * m)) : ℝ :=
  if h : j.1 < m then
    ‖(topLeftSingularSubspace (secondHalfData A) k hk).starProjection
      (Matrix.toEuclideanLin (firstHalf A) (diffVec m ⟨j.1, h⟩))‖ ^ 2
  else
    ‖(topLeftSingularSubspace (firstHalfData A) k hk).starProjection
      (Matrix.toEuclideanLin (secondHalf A) (diffVec m ⟨j.1 - m, by omega⟩))‖ ^ 2

theorem svdProjectedNormSq_of_lt {d m : ℕ} (A : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (k : ℕ) (hk : k ≤ min d m) {j : Fin (2 * m)} (hj : j.1 < m) :
    svdProjectedNormSq A k hk j =
      ‖(topLeftSingularSubspace (secondHalfData A) k hk).starProjection
        (Matrix.toEuclideanLin (firstHalf A) (diffVec m ⟨j.1, hj⟩))‖ ^ 2 := by
  unfold svdProjectedNormSq; simp [hj]

theorem svdProjectedNormSq_of_ge {d m : ℕ} (A : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (k : ℕ) (hk : k ≤ min d m) {j : Fin (2 * m)} (hj : ¬ j.1 < m) :
    svdProjectedNormSq A k hk j =
      ‖(topLeftSingularSubspace (firstHalfData A) k hk).starProjection
        (Matrix.toEuclideanLin (secondHalf A) (diffVec m ⟨j.1 - m, by omega⟩))‖ ^ 2 := by
  unfold svdProjectedNormSq; simp [hj]

/-- Algorithm 1 minimizes `svdProjectedNormSq` over all `2m` data indices. -/
theorem svdProjectedNormSq_svdNNS_le {d m : ℕ} (A : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    (k : ℕ) (hk : k ≤ min d m) (hm : 0 < m) (i : Fin (2 * m)) :
    svdProjectedNormSq A k hk (svdNNS A k hk hm) ≤ svdProjectedNormSq A k hk i := by
  let U₁ := topLeftSingularSubspace (firstHalfData A) k hk
  let U₂ := topLeftSingularSubspace (secondHalfData A) k hk
  let score₁ : Fin m → ℝ := fun j ↦
    ‖U₂.starProjection (Matrix.toEuclideanLin (firstHalf A) (diffVec m j))‖
  let score₂ : Fin m → ℝ := fun j ↦
    ‖U₁.starProjection (Matrix.toEuclideanLin (secondHalf A) (diffVec m j))‖
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let j₁ : Fin m := (Finset.exists_min_image Finset.univ score₁ hne).choose
  let j₂ : Fin m := (Finset.exists_min_image Finset.univ score₂ hne).choose
  have hj₁ : ∀ j : Fin m, score₁ j₁ ≤ score₁ j := fun j ↦
    (Finset.exists_min_image Finset.univ score₁ hne).choose_spec.2 j (Finset.mem_univ j)
  have hj₂ : ∀ j : Fin m, score₂ j₂ ≤ score₂ j := fun j ↦
    (Finset.exists_min_image Finset.univ score₂ hne).choose_spec.2 j (Finset.mem_univ j)
  have hnn₁ : ∀ j, 0 ≤ score₁ j := fun j ↦ norm_nonneg _
  have hnn₂ : ∀ j, 0 ≤ score₂ j := fun j ↦ norm_nonneg _
  have hdef : svdNNS A k hk hm =
      if score₁ j₁ < score₂ j₂ then ⟨j₁.1, by omega⟩ else ⟨j₂.1 + m, by omega⟩ := rfl
  have hval_lt : ∀ (r : Fin (2 * m)) (hr : r.1 < m),
      svdProjectedNormSq A k hk r = score₁ ⟨r.1, hr⟩ ^ 2 := fun r hr ↦ by
    unfold svdProjectedNormSq; simp [hr, score₁, U₂]
  have hval_ge : ∀ (r : Fin (2 * m)) (hr : ¬ r.1 < m),
      svdProjectedNormSq A k hk r = score₂ ⟨r.1 - m, by omega⟩ ^ 2 := fun r hr ↦ by
    unfold svdProjectedNormSq; simp [hr, score₂, U₁]
  rw [hdef]
  by_cases hlt : score₁ j₁ < score₂ j₂
  · simp only [hlt, ↓reduceIte]
    rw [hval_lt ⟨j₁.1, by omega⟩ j₁.2]
    have hfin : (⟨j₁.1, j₁.2⟩ : Fin m) = j₁ := rfl
    rw [hfin]
    by_cases hi : i.1 < m
    · rw [hval_lt i hi]
      have hle := hj₁ ⟨i.1, hi⟩
      nlinarith [hnn₁ j₁, hnn₁ ⟨i.1, hi⟩]
    · rw [hval_ge i hi]
      have hle : score₁ j₁ ≤ score₂ ⟨i.1 - m, by omega⟩ :=
        le_trans hlt.le (hj₂ ⟨i.1 - m, by omega⟩)
      nlinarith [hnn₁ j₁, hnn₂ ⟨i.1 - m, by omega⟩]
  · simp only [hlt, ↓reduceIte]
    rw [hval_ge ⟨j₂.1 + m, by omega⟩ (by dsimp only; omega)]
    have hsub : (⟨j₂.1 + m - m, by omega⟩ : Fin m) = j₂ := Fin.ext (by simp)
    rw [hsub]
    by_cases hi : i.1 < m
    · rw [hval_lt i hi]
      have hle : score₂ j₂ ≤ score₁ ⟨i.1, hi⟩ := le_trans (not_lt.mp hlt) (hj₁ ⟨i.1, hi⟩)
      nlinarith [hnn₂ j₂, hnn₁ ⟨i.1, hi⟩]
    · rw [hval_ge i hi]
      have hle := hj₂ ⟨i.1 - m, by omega⟩
      nlinarith [hnn₂ j₂, hnn₂ ⟨i.1 - m, by omega⟩]

/-- Exact quadratic projection identity: for any `w ∈ V`,
`⟪w, (P_U - P_V) w⟫ = -‖(P_U - P_V) w‖^2`. -/
theorem inner_proj_sub_proj_eq_neg_norm_sq {d : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ V) :
    ⟪w, U.starProjection w - V.starProjection w⟫ =
      -‖U.starProjection w - V.starProjection w‖ ^ 2 := by
  have hPw : V.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hw
  rw [hPw]
  have horth : ⟪w - U.starProjection w, U.starProjection w⟫ = 0 :=
    (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal w) _
      (U.starProjection_apply_mem w)
  have hinner_eq : ⟪w, U.starProjection w⟫ = ‖U.starProjection w‖ ^ 2 := by
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [horth, real_inner_self_eq_norm_sq]
  rw [inner_sub_right, hinner_eq, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm, hinner_eq]
  ring

/-- **Equation (121)** (`main.tex:209-217`): for `w ∈ V` and any noise vector `z`,
`‖P_U (w + z)‖^2 = ‖w‖^2 + ‖(P_U - P_V) w‖^2 + ‖P_U z‖^2 + 2 ⟪w, (P_U - P_V) w⟫ + 2 ⟪w, P_U z⟫`
and equivalently (using `inner_proj_sub_proj_eq_neg_norm_sq`),
`‖P_U (w + z)‖^2 = ‖w‖^2 - ‖(P_U - P_V) w‖^2 + ‖P_U z‖^2 + 2 ⟪w, P_U z⟫`. -/
theorem norm_sq_proj_add_decomp {d : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ V) (z : EuclideanSpace ℝ (Fin d)) :
    ‖U.starProjection (w + z)‖ ^ 2 =
      ‖w‖ ^ 2 + ‖U.starProjection w - V.starProjection w‖ ^ 2 + ‖U.starProjection z‖ ^ 2 +
        2 * ⟪w, U.starProjection w - V.starProjection w⟫ + 2 * ⟪w, U.starProjection z⟫ ∧
    ‖U.starProjection (w + z)‖ ^ 2 =
      ‖w‖ ^ 2 - ‖U.starProjection w - V.starProjection w‖ ^ 2 + ‖U.starProjection z‖ ^ 2 +
        2 * ⟪w, U.starProjection z⟫ := by
  have hPw : V.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hw
  have hcross : ⟪U.starProjection w, U.starProjection z⟫ = ⟪w, U.starProjection z⟫ := by
    have h0 : ⟪w - U.starProjection w, U.starProjection z⟫ = 0 :=
      (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal w) _
        (U.starProjection_apply_mem z)
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  have hquad := inner_proj_sub_proj_eq_neg_norm_sq U V hw
  have hnorm_U : ‖U.starProjection w‖ ^ 2 =
      ‖w‖ ^ 2 - ‖U.starProjection w - V.starProjection w‖ ^ 2 := by
    have h1 := norm_sub_sq_real (U.starProjection w) w
    have horth : ⟪w - U.starProjection w, U.starProjection w⟫ = 0 :=
      (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal w) _
        (U.starProjection_apply_mem w)
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [real_inner_comm, horth, real_inner_self_eq_norm_sq] at h1
    rw [hPw]
    linarith
  have hexp : ‖U.starProjection (w + z)‖ ^ 2 =
      ‖U.starProjection w‖ ^ 2 + 2 * ⟪w, U.starProjection z⟫ + ‖U.starProjection z‖ ^ 2 := by
    rw [map_add, norm_add_sq_real, hcross]
  refine ⟨by linarith, by linarith⟩

/-- Deterministic step from Corollary 2.8 to Theorem 1.1 (`main.tex:280-286`):
whenever all squared distances `d_j^2` are estimated within `[1 - ε/3, 1 + ε/3]` up to the
common shift `2 k σ^2`, and `0 < ε` satisfies `ε^2 - ε ≤ 4` (i.e. `ε ≤ (1 + √17) / 2`, which
includes the entire regime `0 < ε ≤ 2`), the index minimizing the projected noisy distance is a
`(1 + ε)`-approximate nearest neighbor. -/
theorem approx_nn_of_sq_dist_bounds {n : ℕ} {d_true d_est : Fin n → ℝ} {shift ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ^ 2 - ε ≤ 4)
    (hd_nn : ∀ i, 0 ≤ d_true i)
    (hest : ∀ i, |d_est i - shift - d_true i ^ 2| ≤ (ε / 3) * d_true i ^ 2)
    {j_star : Fin n} (hmin : ∀ i, d_est j_star ≤ d_est i) (i : Fin n) :
    d_true j_star ≤ (1 + ε) * d_true i := by
  have h1m : 0 < 1 - ε / 3 := by
    have : ε < 3 := by nlinarith
    linarith
  have hlb : (1 - ε / 3) * d_true j_star ^ 2 ≤ d_est j_star - shift := by
    have h := (abs_le.mp (hest j_star)).1
    linarith
  have hub : d_est i - shift ≤ (1 + ε / 3) * d_true i ^ 2 := by
    have h := (abs_le.mp (hest i)).2
    linarith
  have hcomp : (1 - ε / 3) * d_true j_star ^ 2 ≤ (1 + ε / 3) * d_true i ^ 2 := by
    linarith [hmin i]
  have hfactor : 1 + ε / 3 ≤ (1 + ε) ^ 2 * (1 - ε / 3) := by
    nlinarith
  have hsq : d_true j_star ^ 2 ≤ ((1 + ε) * d_true i) ^ 2 := by
    have hmul : (1 - ε / 3) * d_true j_star ^ 2 ≤
        (1 - ε / 3) * ((1 + ε) * d_true i) ^ 2 := by
      calc (1 - ε / 3) * d_true j_star ^ 2
          ≤ (1 + ε / 3) * d_true i ^ 2 := hcomp
        _ ≤ ((1 + ε) ^ 2 * (1 - ε / 3)) * d_true i ^ 2 :=
              mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
        _ = (1 - ε / 3) * ((1 + ε) * d_true i) ^ 2 := by ring
    exact le_of_mul_le_mul_left hmul h1m
  have hrhs_nn : 0 ≤ (1 + ε) * d_true i := mul_nonneg (by linarith) (hd_nn i)
  nlinarith [hd_nn j_star]

/-- **Section 2.3 Remark (`About K-nearest neighbors`, `main.tex:319-332`)**:
under the simultaneous `(1 ± ε/3)` squared-distance guarantee of Corollary 2.8 (with
`0 < ε`, `ε^2 - ε ≤ 4`), any pair of indices with `d_est i ≤ d_est j` satisfies
`d_true i ≤ (1 + ε) * d_true j`, so selecting the `K` smallest projected noisy distances preserves
the `K`-nearest-neighbor set and order up to multiplicative distortion `1 + ε`. -/
theorem knn_order_approx_of_sq_dist_bounds {n : ℕ} {d_true d_est : Fin n → ℝ} {shift ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ^ 2 - ε ≤ 4)
    (hd_nn : ∀ i, 0 ≤ d_true i)
    (hest : ∀ i, |d_est i - shift - d_true i ^ 2| ≤ (ε / 3) * d_true i ^ 2)
    {i j : Fin n} (hij : d_est i ≤ d_est j) :
    d_true i ≤ (1 + ε) * d_true j := by
  have h1m : 0 < 1 - ε / 3 := by
    have : ε < 3 := by nlinarith
    linarith
  have hlb : (1 - ε / 3) * d_true i ^ 2 ≤ d_est i - shift := by
    linarith [(abs_le.mp (hest i)).1]
  have hub : d_est j - shift ≤ (1 + ε / 3) * d_true j ^ 2 := by
    linarith [(abs_le.mp (hest j)).2]
  have hcomp : (1 - ε / 3) * d_true i ^ 2 ≤ (1 + ε / 3) * d_true j ^ 2 := by linarith
  have hfactor : 1 + ε / 3 ≤ (1 + ε) ^ 2 * (1 - ε / 3) := by nlinarith
  have hsq : d_true i ^ 2 ≤ ((1 + ε) * d_true j) ^ 2 := by
    have hmul : (1 - ε / 3) * d_true i ^ 2 ≤ (1 - ε / 3) * ((1 + ε) * d_true j) ^ 2 := by
      calc (1 - ε / 3) * d_true i ^ 2
          ≤ (1 + ε / 3) * d_true j ^ 2 := hcomp
        _ ≤ ((1 + ε) ^ 2 * (1 - ε / 3)) * d_true j ^ 2 :=
              mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
        _ = (1 - ε / 3) * ((1 + ε) * d_true j) ^ 2 := by ring
    exact le_of_mul_le_mul_left hmul h1m
  have hrhs_nn : 0 ≤ (1 + ε) * d_true j := mul_nonneg (by linarith) (hd_nn j)
  nlinarith [hd_nn i]

end AlgorithmAndIdentities

end Papers.arxiv_2604_03831
