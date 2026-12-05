module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Distributed Optimization with Streaming Data: A Temporal Weighting
   Perspective", arXiv:2608.09565 (v1), https://arxiv.org/abs/2608.09565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Definitions and Setup for Streaming Distributed Optimization

Core vector and Kronecker carriers, mixing-matrix spectral conditions, temporal weighting
families, decentralized gradient descent (DGD) and adapt-then-combine (ATC) diffusion operators,
tracking metrics, and standing assumptions for `arXiv:2608.09565v1` under standard Lean axioms.

## Source correspondence

- `LocalVec`, `StackedVec`, `blockProj`, `blockStack`, `blockEquiv`, `consensusVec`,
  `liftedMatrix`: stacked vectors, consensus embedding, and Kronecker lifting
  (`\label{sec:SystemModel}`, `\label{sec:alg_perf}`).
- `minEigenvalue`, `secondEigenvalue`, `IsMixingMatrix`: mixing matrix and spectral ordering
  (`\label{sec:SystemModel}`, `\label{eq:mixing_matrix_assump}`).
- `IsSimplexWeight`, `centralizedLoss`, `weightedGlobalLoss`, `stackedInstantLoss`,
  `stackedWeightedLoss`, `kernelSum`, `kernelWeights`, `uniformWeights`, `discountedWeights`,
  `windowedUniformWeights`, `windowedDiscountedWeights`, `shrinkageWeights`: streaming objectives
  and temporal weights (`\label{eq:centralized_loss}`, `\label{eq:weight_simplex_constraint}`,
  `\label{eq:main_tv_prob}`, `\label{eq:fbar-def}`, `\label{eq:kernel_weights_main}`,
  `\label{eq:uniform_weights}`, `\label{eq:exp_disc_weights}`,
  `\label{eq:window_uniform_weights}`, `\label{eq:window_discounted_weights}`,
  `\label{eq:beta_weights_closed_form}`).
- `dgdAgentStep`, `diffusionAdaptStep`, `diffusionCombineStep`, `updateOp`, `macroUpdateOp`,
  `iterateSeq`, `IsSmoothStronglyConvexLoss`, `condNumber`, `HasBoundedSampleMinimizers`,
  `IsContractiveStepsize`, `contractionFactor`, `globalMinimizer`, `stackedGlobalMinimizer`,
  `fixedPoint`, `trackingError`, `asymptoticTrackingError`, `fixedPointTrackingError`,
  `fixedPointBoundConst`, `gradBoundConst`, `topologyFactor`: decentralized updates, assumptions,
  fixed points, and metrics (`\label{eq:dgd_agent_update}`, `\label{eq:diffusion_adapt}`,
  `\label{eq:diffusion_combine}`, `\label{eq:unified_inner}`, `\label{eq:macro_update}`,
  `\label{eq:phi-def-unified}`, `\label{eq:Phi-def-unified}`, `\label{ass:smooth_sc}`,
  `\label{lem:contraction-unified}`, `\label{ass:bounded_minimizers}`, `\label{eq:TE_define}`,
  `\label{eq:ATE_define}`, `\label{eq:fixed-point-def-unified}`,
  `\label{eq:fixedpoint-bnd-compact}`, `\label{eq:grad-bnd-G}`,
  `\label{eq:topology_factor_bias}`).
-/

public section

namespace Papers.arxiv_2608_09565

open scoped Matrix Kronecker InnerProductSpace

variable {N d : ℕ}

/-! ### Canonical vector and Kronecker carriers -/

/-- Local parameter space $\mathbb{R}^d$ equipped with the Euclidean norm. -/
abbrev LocalVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Network-stacked parameter space $\mathbb{R}^{Nd}$ indexed by `Fin N × Fin d`. -/
abbrev StackedVec (N d : ℕ) := EuclideanSpace ℝ (Fin N × Fin d)

/-- Continuous linear projection extracting the `n`-th agent block from a stacked vector. -/
noncomputable def blockProj (n : Fin N) : StackedVec N d →L[ℝ] LocalVec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (fun j ↦ w.ofLp (n, j))
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c u ↦ by ext j; simp }
theorem blockProj_def (n : Fin N) (w : StackedVec N d) :
    blockProj n w = WithLp.toLp 2 (fun j ↦ w.ofLp (n, j)) := by rfl
@[simp] theorem ofLp_blockProj_apply (n : Fin N) (w : StackedVec N d) (j : Fin d) :
    (blockProj n w).ofLp j = w.ofLp (n, j) := by rfl
theorem norm_sq_eq_sum_norm_blockProj_sq (w : StackedVec N d) :
    ‖w‖ ^ 2 = ∑ n : Fin N, ‖blockProj n w‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ofLp_blockProj_apply]
theorem norm_blockProj_le (n : Fin N) (w : StackedVec N d) : ‖blockProj n w‖ ≤ ‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (blockProj n w)), ← Real.sqrt_sq (norm_nonneg w)]
  exact Real.sqrt_le_sqrt (norm_sq_eq_sum_norm_blockProj_sq w ▸
    Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖blockProj m w‖) (Finset.mem_univ n))

/-- Stacks an `N`-tuple of local vectors in $\mathbb{R}^d$ into a network vector. -/
noncomputable def blockStack (v : Fin N → LocalVec d) : StackedVec N d :=
  WithLp.toLp 2 (fun p ↦ (v p.1).ofLp p.2)
theorem blockStack_def (v : Fin N → LocalVec d) :
    blockStack v = WithLp.toLp 2 (fun p ↦ (v p.1).ofLp p.2) := by rfl
@[simp] theorem ofLp_blockStack_apply (v : Fin N → LocalVec d) (p : Fin N × Fin d) :
    (blockStack v).ofLp p = (v p.1).ofLp p.2 := by rfl
@[simp] theorem blockProj_blockStack (v : Fin N → LocalVec d) (n : Fin N) :
    blockProj n (blockStack v) = v n := by ext j; simp
@[simp] theorem blockStack_blockProj (w : StackedVec N d) :
    blockStack (fun n ↦ blockProj n w) = w := by ext ⟨n, j⟩; simp
theorem ext_blockProj {u v : StackedVec N d} (h : ∀ n : Fin N, blockProj n u = blockProj n v) :
    u = v := by rw [← blockStack_blockProj u, ← blockStack_blockProj v]; simp_rw [h]
theorem norm_blockStack_sq (v : Fin N → LocalVec d) :
    ‖blockStack v‖ ^ 2 = ∑ n : Fin N, ‖v n‖ ^ 2 := by
  rw [norm_sq_eq_sum_norm_blockProj_sq]; simp
@[simp] theorem blockStack_zero : blockStack (0 : Fin N → LocalVec d) = 0 := by ext ⟨n, j⟩; simp
theorem blockStack_add (u v : Fin N → LocalVec d) :
    blockStack (u + v) = blockStack u + blockStack v := by ext ⟨n, j⟩; simp
theorem blockStack_sub (u v : Fin N → LocalVec d) :
    blockStack (u - v) = blockStack u - blockStack v := by ext ⟨n, j⟩; simp
theorem blockStack_neg (u : Fin N → LocalVec d) :
    blockStack (-u) = -blockStack u := by ext ⟨n, j⟩; simp
theorem blockStack_smul (c : ℝ) (u : Fin N → LocalVec d) :
    blockStack (c • u) = c • blockStack u := by ext ⟨n, j⟩; simp
theorem blockStack_sum {ι : Type*} (s : Finset ι) (f : ι → Fin N → LocalVec d) :
    blockStack (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, blockStack (f i) := by ext ⟨n, j⟩; simp
theorem inner_eq_sum_inner_blockProj (u v : StackedVec N d) :
    ⟪u, v⟫_ℝ = ∑ n : Fin N, ⟪blockProj n u, blockProj n v⟫_ℝ := by
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type, ofLp_blockProj_apply]
theorem inner_blockStack (u v : Fin N → LocalVec d) :
    ⟪blockStack u, blockStack v⟫_ℝ = ∑ n : Fin N, ⟪u n, v n⟫_ℝ := by
  rw [inner_eq_sum_inner_blockProj]; simp

/-- Linear isometric equivalence between `StackedVec N d` and `PiLp 2 (fun _ ↦ LocalVec d)`. -/
noncomputable def blockEquiv (N d : ℕ) :
    StackedVec N d ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin N ↦ LocalVec d) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun w ↦ WithLp.toLp 2 (fun n ↦ blockProj n w)
      map_add' := fun u v ↦ by ext n j; simp
      map_smul' := fun c u ↦ by ext n j; simp
      invFun := fun v ↦ blockStack v.ofLp
      left_inv := fun w ↦ by simp
      right_inv := fun v ↦ by ext n j; simp }
    (fun w ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_le_sqrt (by simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]))
    (fun v ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt (by simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]))
@[simp] theorem blockEquiv_apply (w : StackedVec N d) (n : Fin N) :
    blockEquiv N d w n = blockProj n w := by rfl
@[simp] theorem blockEquiv_symm_apply (v : PiLp 2 (fun _ : Fin N ↦ LocalVec d)) :
    (blockEquiv N d).symm v = blockStack v.ofLp := by rfl

/-- Consensus embedding $\bm{1}_N \otimes \mathbf{w}$ replicating a local vector across agents. -/
noncomputable def consensusVec (N : ℕ) {d : ℕ} (w : LocalVec d) : StackedVec N d :=
  blockStack (fun _ ↦ w)
theorem consensusVec_def (N : ℕ) {d : ℕ} (w : LocalVec d) :
    consensusVec N w = blockStack (fun _ ↦ w) := by rfl
@[simp] theorem blockProj_consensusVec (N : ℕ) {d : ℕ} (w : LocalVec d) (n : Fin N) :
    blockProj n (consensusVec N w) = w := by simp [consensusVec_def]
@[simp] theorem consensusVec_zero (N d : ℕ) : consensusVec N (0 : LocalVec d) = 0 := by
  ext ⟨n, j⟩; simp [consensusVec_def]
theorem consensusVec_add (N : ℕ) {d : ℕ} (u v : LocalVec d) :
    consensusVec N (u + v) = consensusVec N u + consensusVec N v := by
  ext ⟨n, j⟩; simp [consensusVec_def]
theorem consensusVec_sub (N : ℕ) {d : ℕ} (u v : LocalVec d) :
    consensusVec N (u - v) = consensusVec N u - consensusVec N v := by
  ext ⟨n, j⟩; simp [consensusVec_def]
theorem consensusVec_smul (N : ℕ) {d : ℕ} (c : ℝ) (w : LocalVec d) :
    consensusVec N (c • w) = c • consensusVec N w := by ext ⟨n, j⟩; simp [consensusVec_def]
theorem norm_consensusVec (N : ℕ) {d : ℕ} (w : LocalVec d) :
    ‖consensusVec N w‖ = Real.sqrt N * ‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), consensusVec_def, norm_blockStack_sq]
  simp [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg w)]
theorem inner_consensusVec_left (N : ℕ) {d : ℕ} (w : LocalVec d) (u : StackedVec N d) :
    ⟪consensusVec N w, u⟫_ℝ = ⟪w, ∑ n : Fin N, blockProj n u⟫_ℝ := by
  rw [inner_eq_sum_inner_blockProj, inner_sum]; simp

/-- Kronecker lift $\mathbf{A} \otimes \mathbf{I}_d$ of a network matrix to stacked space. -/
def liftedMatrix {N : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ := A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
theorem liftedMatrix_def {N : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    liftedMatrix d A = A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
@[simp] theorem liftedMatrix_one (N d : ℕ) :
    liftedMatrix d (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by exact Matrix.one_kronecker_one
@[simp] theorem liftedMatrix_zero (N d : ℕ) :
    liftedMatrix d (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by exact Matrix.zero_kronecker _
theorem liftedMatrix_add {N : ℕ} (d : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    liftedMatrix d (A + B) = liftedMatrix d A + liftedMatrix d B := by
  exact Matrix.add_kronecker A B 1
theorem liftedMatrix_sub {N : ℕ} (d : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    liftedMatrix d (A - B) = liftedMatrix d A - liftedMatrix d B := by
  ext p q; simp [liftedMatrix_def, sub_mul]
theorem liftedMatrix_smul {N : ℕ} (d : ℕ) (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    liftedMatrix d (c • A) = c • liftedMatrix d A := by exact Matrix.smul_kronecker c A 1
theorem liftedMatrix_mul {N : ℕ} (d : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    liftedMatrix d (A * B) = liftedMatrix d A * liftedMatrix d B := by
  simp [liftedMatrix_def, ← Matrix.mul_kronecker_mul]
theorem liftedMatrix_transpose {N : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (liftedMatrix d A)ᵀ = liftedMatrix d Aᵀ := by
  simp [liftedMatrix_def, ← Matrix.kroneckerMap_transpose]
theorem isSymm_liftedMatrix {N : ℕ} (d : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (liftedMatrix d A).IsSymm := by rw [Matrix.IsSymm, liftedMatrix_transpose, hA.eq]
@[simp] theorem blockProj_toEuclideanLin_liftedMatrix (A : Matrix (Fin N) (Fin N) ℝ)
    (w : StackedVec N d) (n : Fin N) :
    blockProj n ((liftedMatrix d A).toEuclideanLin w) = ∑ m : Fin N, A n m • blockProj m w := by
  ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    liftedMatrix_def, Matrix.kroneckerMap_apply, Matrix.one_apply]
theorem toEuclideanLin_liftedMatrix_consensusVec {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A *ᵥ 1 = 1) (w : LocalVec d) :
    (liftedMatrix d A).toEuclideanLin (consensusVec N w) = consensusVec N w := by
  apply ext_blockProj; intro n
  have hn : ∑ m : Fin N, A n m = 1 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hA n
  rw [blockProj_toEuclideanLin_liftedMatrix]; simp [← Finset.sum_smul, hn]

/-! ### Mixing matrix assumptions and spectral consequences -/

/-- Smallest eigenvalue $\lambda_N(\mathbf{M})$ of a symmetric matrix in nonincreasing order. -/
noncomputable def minEigenvalue [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
theorem minEigenvalue_def [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsHermitian) :
    minEigenvalue M hM = hM.eigenvalues₀
      ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by rfl

/-- Second-largest eigenvalue $\lambda_2(\mathbf{M})$ of a symmetric matrix when $N \ge 2$. -/
noncomputable def secondEigenvalue (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.IsHermitian) (hN : 2 ≤ N) : ℝ :=
  hM.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hN⟩
theorem secondEigenvalue_def (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsHermitian) (hN : 2 ≤ N) :
    secondEigenvalue M hM hN = hM.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hN⟩ := by rfl

/-- Symmetric doubly-stochastic mixing matrix with consensus nullspace of $\mathbf{I} - \mathbf{M}$
and spectrum in $(-1, 1]$. -/
structure IsMixingMatrix [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) : Prop where
  isSymm : M.IsSymm
  mulVec_one : M *ᵥ 1 = 1
  eq_const_of_mulVec_eq : ∀ v : Fin N → ℝ, M *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c
  neg_one_lt_eigenvalues :
    ∀ i : Fin (Fintype.card (Fin N)),
      -1 < (Matrix.isHermitian_iff_isSymm.mpr isSymm).eigenvalues₀ i
  eigenvalues_le_one :
    ∀ i : Fin (Fintype.card (Fin N)),
      (Matrix.isHermitian_iff_isSymm.mpr isSymm).eigenvalues₀ i ≤ 1

theorem IsMixingMatrix.isHermitian [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : M.IsHermitian := by exact Matrix.isHermitian_iff_isSymm.mpr hM.isSymm
theorem IsMixingMatrix.one_vecMul [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : (1 : Fin N → ℝ) ᵥ* M = 1 := by
  rw [← Matrix.mulVec_transpose, hM.isSymm.eq, hM.mulVec_one]
theorem IsMixingMatrix.neg_one_lt_minEigenvalue [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : -1 < minEigenvalue M hM.isHermitian := by
  exact hM.neg_one_lt_eigenvalues _
theorem IsMixingMatrix.minEigenvalue_le_one [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : minEigenvalue M hM.isHermitian ≤ 1 := by
  exact hM.eigenvalues_le_one _
theorem IsMixingMatrix.neg_one_lt_eigenvalue [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (i : Fin N) : -1 < hM.isHermitian.eigenvalues i := by
  exact hM.neg_one_lt_eigenvalues _
theorem IsMixingMatrix.eigenvalue_le_one [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (i : Fin N) : hM.isHermitian.eigenvalues i ≤ 1 := by
  exact hM.eigenvalues_le_one _
theorem IsMixingMatrix.of_eigenvalues [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : M.IsSymm) (hOne : M *ᵥ 1 = 1)
    (hConst : ∀ v : Fin N → ℝ, M *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c)
    (hGt : ∀ i : Fin N, -1 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i)
    (hLe : ∀ i : Fin N, (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i ≤ 1) :
    IsMixingMatrix M := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  exact ⟨hSymm, hOne, hConst, fun k ↦ by simpa [Matrix.IsHermitian.eigenvalues, e] using hGt (e k),
    fun k ↦ by simpa [Matrix.IsHermitian.eigenvalues, e] using hLe (e k)⟩
theorem IsMixingMatrix.minEigenvalue_le_eigenvalue [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (i : Fin N) :
    minEigenvalue M hM.isHermitian ≤ hM.isHermitian.eigenvalues i := by
  rw [minEigenvalue_def, Matrix.IsHermitian.eigenvalues]
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm i
  exact hM.isHermitian.eigenvalues₀_antitone
    (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (by simpa using j.isLt)))

theorem IsMixingMatrix.largest_eigenvalue_eq_one [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) :
    hM.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos N⟩ = 1 := by
  let hA := hM.isHermitian
  let u₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 1
  have hu₁ : u₁ ≠ 0 := fun h0 ↦ by
    simpa [u₁] using congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp ⟨0, NeZero.pos N⟩) h0
  have hrepr : hA.eigenvectorBasis.repr u₁ ≠ 0 :=
    (map_ne_zero_iff _ hA.eigenvectorBasis.repr.injective).mpr hu₁
  obtain ⟨j, hj⟩ : ∃ j : Fin N, ⟪hA.eigenvectorBasis j, u₁⟫_ℝ ≠ 0 := by
    by_contra! hall; apply hrepr; ext i; simpa [OrthonormalBasis.repr_apply_apply] using hall i
  have hdot_ne : (1 : Fin N → ℝ) ⬝ᵥ (hA.eigenvectorBasis j).ofLp ≠ 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, u₁] using hj
  have h1 : (1 : Fin N → ℝ) ⬝ᵥ (M *ᵥ (hA.eigenvectorBasis j).ofLp) =
      (1 : Fin N → ℝ) ⬝ᵥ (hA.eigenvectorBasis j).ofLp := by
    rw [Matrix.dotProduct_mulVec, hM.one_vecMul]
  rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul] at h1
  have heig : hA.eigenvalues j = 1 := mul_right_cancel₀ hdot_ne (h1.trans (one_mul _).symm)
  let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos N⟩
  have hk : hA.eigenvalues₀ k₀ ≥ hA.eigenvalues j := hA.eigenvalues₀_antitone (Fin.zero_le _)
  linarith [hM.eigenvalues_le_one k₀]

theorem IsMixingMatrix.secondEigenvalue_lt_one [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (hN : 2 ≤ N) : secondEigenvalue M hM.isHermitian hN < 1 := by
  let hA := hM.isHermitian
  apply lt_of_le_of_ne (hM.eigenvalues_le_one _); intro heq
  let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos N⟩
  let k₁ : Fin (Fintype.card (Fin N)) := ⟨1, by rw [Fintype.card_fin]; exact hN⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hj_ne : e k₀ ≠ e k₁ := e.injective.ne (by simp [k₀, k₁])
  have hv₀ : M *ᵥ (hA.eigenvectorBasis (e k₀)).ofLp = (hA.eigenvectorBasis (e k₀)).ofLp := by
    have h0 : hA.eigenvalues (e k₀) = 1 := by
      simpa [Matrix.IsHermitian.eigenvalues, e, k₀] using hM.largest_eigenvalue_eq_one
    simp [hA.mulVec_eigenvectorBasis, h0]
  have hv₁ : M *ᵥ (hA.eigenvectorBasis (e k₁)).ofLp = (hA.eigenvectorBasis (e k₁)).ofLp := by
    have h1 : hA.eigenvalues (e k₁) = 1 := by
      simpa [Matrix.IsHermitian.eigenvalues, secondEigenvalue_def, e, k₁] using heq
    simp [hA.mulVec_eigenvectorBasis, h1]
  obtain ⟨c₀, hc₀⟩ := hM.eq_const_of_mulVec_eq _ hv₀
  obtain ⟨c₁, hc₁⟩ := hM.eq_const_of_mulVec_eq _ hv₁
  have horth : ⟪hA.eigenvectorBasis (e k₀), hA.eigenvectorBasis (e k₁)⟫_ℝ = 0 :=
    hA.eigenvectorBasis.orthonormal.2 hj_ne
  have horth : (N : ℝ) * (c₁ * c₀) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc₀, hc₁] at horth
    simpa [dotProduct] using horth
  rcases mul_eq_zero.mp horth with h0 | hc
  · exact NeZero.ne N (Nat.cast_eq_zero.mp h0)
  · rcases mul_eq_zero.mp hc with rfl | rfl
    · have hnorm := hA.eigenvectorBasis.orthonormal.1 (e k₁)
      simp [show hA.eigenvectorBasis (e k₁) = 0 by ext i; simp [hc₁]] at hnorm
    · have hnorm := hA.eigenvectorBasis.orthonormal.1 (e k₀)
      simp [show hA.eigenvectorBasis (e k₀) = 0 by ext i; simp [hc₀]] at hnorm

theorem IsMixingMatrix.ne_one_of_two_le [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (hN : 2 ≤ N) : M ≠ 1 := by
  rintro rfl
  obtain ⟨c, hc⟩ := hM.eq_const_of_mulVec_eq (fun i : Fin N ↦ (i.val : ℝ)) (Matrix.one_mulVec _)
  have h0 := congr_fun hc ⟨0, by omega⟩; have h1 := congr_fun hc ⟨1, hN⟩
  simp at h0 h1; linarith

/-! ### Streaming objectives and temporal weight families -/

/-- Probability-simplex condition on temporal weights $\{a_i(t)\}_{i=1}^t$ for all $t \ge 1$. -/
def IsSimplexWeight (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → (∀ i ∈ Finset.Icc 1 t, 0 ≤ a t i ∧ a t i ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 t, a t i = 1
theorem isSimplexWeight_def (a : ℕ → ℕ → ℝ) : IsSimplexWeight a = (∀ t, 1 ≤ t →
    (∀ i ∈ Finset.Icc 1 t, 0 ≤ a t i ∧ a t i ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 t, a t i = 1) := by rfl
theorem isSimplexWeight_iff {a : ℕ → ℕ → ℝ} : IsSimplexWeight a ↔ ∀ t, 1 ≤ t →
    (∀ i ∈ Finset.Icc 1 t, 0 ≤ a t i ∧ a t i ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 t, a t i = 1 := by rfl
theorem IsSimplexWeight.nonneg {a : ℕ → ℕ → ℝ} (ha : IsSimplexWeight a) {t i : ℕ}
    (hi : i ∈ Finset.Icc 1 t) : 0 ≤ a t i := by
  exact ((ha t ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2)).1 i hi).1
theorem IsSimplexWeight.le_one {a : ℕ → ℕ → ℝ} (ha : IsSimplexWeight a) {t i : ℕ}
    (hi : i ∈ Finset.Icc 1 t) : a t i ≤ 1 := by
  exact ((ha t ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2)).1 i hi).2
theorem IsSimplexWeight.sum_eq_one {a : ℕ → ℕ → ℝ} (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, a t i = 1 := by exact (ha t ht).2
theorem IsSimplexWeight.of_nonneg_and_sum_eq_one {a : ℕ → ℕ → ℝ}
    (h0 : ∀ t, 1 ≤ t → ∀ i ∈ Finset.Icc 1 t, 0 ≤ a t i)
    (h1 : ∀ t, 1 ≤ t → ∑ i ∈ Finset.Icc 1 t, a t i = 1) : IsSimplexWeight a := by
  intro t ht; refine ⟨fun i hi ↦ ⟨h0 t ht i hi, ?_⟩, h1 t ht⟩
  rw [← h1 t ht]; exact Finset.single_le_sum (fun j hj ↦ h0 t ht j hj) hi

section
variable (ℓ : Fin N → ℕ → LocalVec d → ℝ) (a : ℕ → ℕ → ℝ)

/-- Network-wide instantaneous average loss $F_t(\mathbf{w})$. -/
noncomputable def centralizedLoss (t : ℕ) (w : LocalVec d) : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, ℓ n t w
theorem centralizedLoss_def (t : ℕ) :
    centralizedLoss ℓ t = fun w ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, ℓ n t w := by rfl
theorem centralizedLoss_apply (t : ℕ) (w : LocalVec d) :
    centralizedLoss ℓ t w = (N : ℝ)⁻¹ * ∑ n : Fin N, ℓ n t w := by rfl

/-- Temporally weighted global objective $\overline{F}_t(\mathbf{w})$. -/
noncomputable def weightedGlobalLoss (t : ℕ) (w : LocalVec d) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, a t i * centralizedLoss ℓ i w
theorem weightedGlobalLoss_def (t : ℕ) :
    weightedGlobalLoss ℓ a t = fun w ↦ ∑ i ∈ Finset.Icc 1 t, a t i * centralizedLoss ℓ i w := by
  rfl
theorem weightedGlobalLoss_apply (t : ℕ) (w : LocalVec d) :
    weightedGlobalLoss ℓ a t w = ∑ i ∈ Finset.Icc 1 t, a t i * centralizedLoss ℓ i w := by rfl

/-- Block-separable instantaneous network objective $f_t(\bm{\mathsf{w}})$. -/
noncomputable def stackedInstantLoss (t : ℕ) (w : StackedVec N d) : ℝ :=
  ∑ n : Fin N, ℓ n t (blockProj n w)
theorem stackedInstantLoss_def (t : ℕ) :
    stackedInstantLoss ℓ t = fun w ↦ ∑ n : Fin N, ℓ n t (blockProj n w) := by rfl
theorem stackedInstantLoss_apply (t : ℕ) (w : StackedVec N d) :
    stackedInstantLoss ℓ t w = ∑ n : Fin N, ℓ n t (blockProj n w) := by rfl

/-- Temporally weighted stacked objective $\overline{f}_t(\bm{\mathsf{w}})$. -/
noncomputable def stackedWeightedLoss (t : ℕ) (w : StackedVec N d) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, a t i * stackedInstantLoss ℓ i w
theorem stackedWeightedLoss_def (t : ℕ) : stackedWeightedLoss ℓ a t =
    fun w ↦ ∑ i ∈ Finset.Icc 1 t, a t i * stackedInstantLoss ℓ i w := by rfl
theorem stackedWeightedLoss_apply (t : ℕ) (w : StackedVec N d) :
    stackedWeightedLoss ℓ a t w = ∑ i ∈ Finset.Icc 1 t, a t i * stackedInstantLoss ℓ i w := by rfl

end

@[simp] theorem stackedInstantLoss_consensusVec [NeZero N] (ℓ : Fin N → ℕ → LocalVec d → ℝ)
    (t : ℕ) (w : LocalVec d) :
    stackedInstantLoss ℓ t (consensusVec N w) = (N : ℝ) * centralizedLoss ℓ t w := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [stackedInstantLoss_apply, centralizedLoss_apply, blockProj_consensusVec]; field_simp

@[simp] theorem stackedWeightedLoss_consensusVec [NeZero N] (ℓ : Fin N → ℕ → LocalVec d → ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ) (w : LocalVec d) :
    stackedWeightedLoss ℓ a t (consensusVec N w) = (N : ℝ) * weightedGlobalLoss ℓ a t w := by
  rw [stackedWeightedLoss_apply, weightedGlobalLoss_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [stackedInstantLoss_consensusVec]; ring

/-- Partial kernel normalizing sum $S_t = \sum_{k=0}^{t-1} g_k$. -/
noncomputable def kernelSum (g : ℕ → ℝ) (t : ℕ) : ℝ := ∑ k ∈ Finset.range t, g k
theorem kernelSum_def (g : ℕ → ℝ) (t : ℕ) : kernelSum g t = ∑ k ∈ Finset.range t, g k := by rfl
theorem kernelSum_pos {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hg0 : 0 < g 0) {t : ℕ} (ht : 1 ≤ t) :
    0 < kernelSum g t := by
  rw [kernelSum_def]
  exact lt_of_lt_of_le hg0
    (Finset.single_le_sum (fun k _ ↦ hg k) (Finset.mem_range.mpr (by omega)))

/-- Stationary kernel-induced temporal weights $a_i(t) = g_{t-i} / S_t$ for $1 \le i \le t$. -/
noncomputable def kernelWeights (g : ℕ → ℝ) (t i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ t then g (t - i) / kernelSum g t else 0
theorem kernelWeights_def (g : ℕ → ℝ) :
    kernelWeights g = fun t i ↦ if 1 ≤ i ∧ i ≤ t then g (t - i) / kernelSum g t else 0 := by rfl
theorem kernelWeights_apply (g : ℕ → ℝ) (t i : ℕ) :
    kernelWeights g t i = if 1 ≤ i ∧ i ≤ t then g (t - i) / kernelSum g t else 0 := by rfl
theorem kernelWeights_of_le (g : ℕ → ℝ) {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    kernelWeights g t i = g (t - i) / kernelSum g t := by simp [kernelWeights_apply, hi, hit]
theorem isSimplexWeight_kernelWeights {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hg0 : 0 < g 0) :
    IsSimplexWeight (kernelWeights g) := by
  apply IsSimplexWeight.of_nonneg_and_sum_eq_one
  · intro t ht i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
    rw [kernelWeights_of_le g hi1 hit]; exact div_nonneg (hg _) (kernelSum_pos hg hg0 ht).le
  · intro t ht
    have hsum : ∑ i ∈ Finset.Icc 1 t, kernelWeights g t i =
        (∑ i ∈ Finset.Icc 1 t, g (t - i)) / kernelSum g t := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i hi ↦
        kernelWeights_of_le g (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    have hbij : ∑ i ∈ Finset.Icc 1 t, g (t - i) = kernelSum g t := by
      rw [kernelSum_def]
      refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨t - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hsum, hbij, div_self (kernelSum_pos hg hg0 ht).ne']

/-- Uniform temporal weights $a_i(t) = 1/t$ induced by the unit kernel $g_k = 1$. -/
noncomputable def uniformWeights (t i : ℕ) : ℝ := kernelWeights (fun _ ↦ 1) t i
theorem uniformWeights_def : uniformWeights = kernelWeights (fun _ ↦ 1) := by rfl
theorem uniformWeights_apply_of_mem {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    uniformWeights t i = 1 / (t : ℝ) := by
  simp [uniformWeights_def, kernelWeights_of_le _ hi hit, kernelSum_def]
theorem isSimplexWeight_uniformWeights : IsSimplexWeight uniformWeights := by
  exact isSimplexWeight_kernelWeights (fun _ ↦ zero_le_one) zero_lt_one

/-- Exponentially discounted temporal weights induced by $g_k = \gamma^k$. -/
noncomputable def discountedWeights (γ : ℝ) (t i : ℕ) : ℝ := kernelWeights (fun k ↦ γ ^ k) t i
theorem discountedWeights_def (γ : ℝ) : discountedWeights γ = kernelWeights (fun k ↦ γ ^ k) := by
  rfl
theorem isSimplexWeight_discountedWeights {γ : ℝ} (hγ : 0 ≤ γ) :
    IsSimplexWeight (discountedWeights γ) := by
  exact isSimplexWeight_kernelWeights (fun k ↦ pow_nonneg hγ k) (by simp)

/-- Windowed-uniform temporal weights over the most recent `m` samples. -/
noncomputable def windowedUniformWeights (m t i : ℕ) : ℝ :=
  kernelWeights (fun k ↦ if k < m then 1 else 0) t i
theorem windowedUniformWeights_def (m : ℕ) :
    windowedUniformWeights m = kernelWeights (fun k ↦ if k < m then 1 else 0) := by rfl
theorem isSimplexWeight_windowedUniformWeights {m : ℕ} (hm : 1 ≤ m) :
    IsSimplexWeight (windowedUniformWeights m) := by
  exact isSimplexWeight_kernelWeights (fun _ ↦ by positivity) (by simp [show 0 < m by omega])

/-- Windowed-discounted temporal weights over the most recent `m` samples. -/
noncomputable def windowedDiscountedWeights (γ : ℝ) (m t i : ℕ) : ℝ :=
  kernelWeights (fun k ↦ if k < m then γ ^ k else 0) t i
theorem windowedDiscountedWeights_def (γ : ℝ) (m : ℕ) :
    windowedDiscountedWeights γ m = kernelWeights (fun k ↦ if k < m then γ ^ k else 0) := by rfl
theorem isSimplexWeight_windowedDiscountedWeights {γ : ℝ} {m : ℕ} (hγ : 0 ≤ γ) (hm : 1 ≤ m) :
    IsSimplexWeight (windowedDiscountedWeights γ m) := by
  exact isSimplexWeight_kernelWeights (fun k ↦ by split_ifs <;> positivity)
    (by simp [show 0 < m by omega])

/-- Uniform-shrinkage temporal weights $a_i(t) = \beta_i \prod_{k=i+1}^t (1 - \beta_k)$. -/
noncomputable def shrinkageWeights (β : ℕ → ℝ) (t i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ t then β i * ∏ k ∈ Finset.Ioc i t, (1 - β k) else 0
theorem shrinkageWeights_def (β : ℕ → ℝ) : shrinkageWeights β =
    fun t i ↦ if 1 ≤ i ∧ i ≤ t then β i * ∏ k ∈ Finset.Ioc i t, (1 - β k) else 0 := by rfl
theorem shrinkageWeights_apply (β : ℕ → ℝ) (t i : ℕ) : shrinkageWeights β t i =
    if 1 ≤ i ∧ i ≤ t then β i * ∏ k ∈ Finset.Ioc i t, (1 - β k) else 0 := by rfl
theorem shrinkageWeights_of_le (β : ℕ → ℝ) {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    shrinkageWeights β t i = β i * ∏ k ∈ Finset.Ioc i t, (1 - β k) := by
  simp [shrinkageWeights_apply, hi, hit]
@[simp] theorem shrinkageWeights_self (β : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    shrinkageWeights β t t = β t := by simp [shrinkageWeights_of_le β ht le_rfl]
theorem shrinkageWeights_succ_of_le (β : ℕ → ℝ) {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    shrinkageWeights β (t + 1) i = (1 - β (t + 1)) * shrinkageWeights β t i := by
  rw [shrinkageWeights_of_le β hi (by omega), shrinkageWeights_of_le β hi hit]
  have hIoc : Finset.Ioc i (t + 1) = insert (t + 1) (Finset.Ioc i t) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hIoc, Finset.prod_insert (by simp)]; ring
theorem isSimplexWeight_shrinkageWeights {β : ℕ → ℝ} (hβ1 : β 1 = 1)
    (hβ : ∀ t, 2 ≤ t → 0 ≤ β t ∧ β t ≤ 1) : IsSimplexWeight (shrinkageWeights β) := by
  apply IsSimplexWeight.of_nonneg_and_sum_eq_one
  · intro t _ i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
    rw [shrinkageWeights_of_le β hi1 hit]
    have hbi : 0 ≤ β i := by
      rcases eq_or_lt_of_le hi1 with rfl | hi2
      · simp [hβ1]
      · exact (hβ i hi2).1
    exact mul_nonneg hbi (Finset.prod_nonneg fun k hk ↦ by
      have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      linarith [(hβ k hk2).2])
  · intro t ht; induction t, ht using Nat.le_induction with
    | base => simp [hβ1]
    | succ t ht ih =>
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), shrinkageWeights_self β (by omega)]
      have hsum : ∑ i ∈ Finset.Icc 1 t, shrinkageWeights β (t + 1) i =
          (1 - β (t + 1)) * ∑ i ∈ Finset.Icc 1 t, shrinkageWeights β t i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦
          shrinkageWeights_succ_of_le β (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      rw [hsum, ih]; ring

/-! ### Decentralized update operators, standing assumptions, and performance metrics -/

section
variable (M Z : Matrix (Fin N) (Fin N) ℝ) (ℓ : Fin N → ℕ → LocalVec d → ℝ) (a : ℕ → ℕ → ℝ)

/-- Agent-level decentralized gradient descent (DGD) inner iteration at time index `t`. -/
noncomputable def dgdAgentStep (η : ℝ) (t : ℕ) (w : Fin N → LocalVec d) (n : Fin N) : LocalVec d :=
  (∑ m : Fin N, M n m • w m) - η • ∑ i ∈ Finset.Icc 1 t, a t i • gradient (ℓ n i) (w n)
theorem dgdAgentStep_def (η : ℝ) (t : ℕ) : dgdAgentStep M ℓ a η t = fun w n ↦
    (∑ m : Fin N, M n m • w m) - η • ∑ i ∈ Finset.Icc 1 t, a t i • gradient (ℓ n i) (w n) := by rfl
@[simp] theorem dgdAgentStep_apply (η : ℝ) (t : ℕ) (w : Fin N → LocalVec d) (n : Fin N) :
    dgdAgentStep M ℓ a η t w n = (∑ m : Fin N, M n m • w m) -
      η • ∑ i ∈ Finset.Icc 1 t, a t i • gradient (ℓ n i) (w n) := by rfl

/-- Local adaptation step of adapt-then-combine (ATC) diffusion at time index `t`. -/
noncomputable def diffusionAdaptStep (η : ℝ) (t : ℕ) (w : Fin N → LocalVec d) (n : Fin N) :
    LocalVec d := w n - η • ∑ i ∈ Finset.Icc 1 t, a t i • gradient (ℓ n i) (w n)
theorem diffusionAdaptStep_def (η : ℝ) (t : ℕ) : diffusionAdaptStep ℓ a η t = fun w n ↦
    w n - η • ∑ i ∈ Finset.Icc 1 t, a t i • gradient (ℓ n i) (w n) := by rfl
@[simp] theorem diffusionAdaptStep_apply (η : ℝ) (t : ℕ) (w : Fin N → LocalVec d) (n : Fin N) :
    diffusionAdaptStep ℓ a η t w n =
      w n - η • ∑ i ∈ Finset.Icc 1 t, a t i • gradient (ℓ n i) (w n) := by rfl

/-- Neighbor combination step of adapt-then-combine (ATC) diffusion. -/
noncomputable def diffusionCombineStep (wTilde : Fin N → LocalVec d) (n : Fin N) : LocalVec d :=
  ∑ m : Fin N, M n m • wTilde m
theorem diffusionCombineStep_def : diffusionCombineStep M = fun (wTilde : Fin N → LocalVec d) n ↦
    ∑ m : Fin N, M n m • wTilde m := by rfl
@[simp] theorem diffusionCombineStep_apply (wTilde : Fin N → LocalVec d) (n : Fin N) :
    diffusionCombineStep M wTilde n = ∑ m : Fin N, M n m • wTilde m := by rfl

/-- Unified single-iteration stacked decentralized update operator $\phi_t$. -/
noncomputable def updateOp (η : ℝ) (t : ℕ) (w : StackedVec N d) : StackedVec N d :=
  (liftedMatrix d M).toEuclideanLin w -
    η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a t) w)
theorem updateOp_def (η : ℝ) (t : ℕ) : updateOp M Z ℓ a η t = fun w ↦
    (liftedMatrix d M).toEuclideanLin w -
      η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a t) w) := by rfl
@[simp] theorem updateOp_apply (η : ℝ) (t : ℕ) (w : StackedVec N d) : updateOp M Z ℓ a η t w =
    (liftedMatrix d M).toEuclideanLin w -
      η • (liftedMatrix d Z).toEuclideanLin (gradient (stackedWeightedLoss ℓ a t) w) := by rfl

/-- Macro-update operator $\Phi_t = \phi_t^{[E]}$ applying `E` inner decentralized steps. -/
noncomputable def macroUpdateOp (η : ℝ) (E t : ℕ) : StackedVec N d → StackedVec N d :=
  (updateOp M Z ℓ a η t)^[E]
theorem macroUpdateOp_def (η : ℝ) (E t : ℕ) :
    macroUpdateOp M Z ℓ a η E t = (updateOp M Z ℓ a η t)^[E] := by rfl
@[simp] theorem macroUpdateOp_zero (η : ℝ) (t : ℕ) (w : StackedVec N d) :
    macroUpdateOp M Z ℓ a η 0 t w = w := by rfl

/-- Decentralized stacked iterate trajectory generated by `macroUpdateOp`. -/
noncomputable def iterateSeq (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) : ℕ → StackedVec N d
  | 0 => w₀
  | t + 1 => macroUpdateOp M Z ℓ a η E (t + 1) (iterateSeq η E w₀ t)
@[simp] theorem iterateSeq_zero (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) :
    iterateSeq M Z ℓ a η E w₀ 0 = w₀ := by rfl
@[simp] theorem iterateSeq_succ (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) (t : ℕ) :
    iterateSeq M Z ℓ a η E w₀ (t + 1) =
      macroUpdateOp M Z ℓ a η E (t + 1) (iterateSeq M Z ℓ a η E w₀ t) := by rfl

/-- Uniform $L$-smoothness and $\mu$-strong convexity of all agent sample losses for $t \ge 1$. -/
structure IsSmoothStronglyConvexLoss (μ L : ℝ) : Prop where
  mu_pos : 0 < μ
  mu_le_L : μ ≤ L
  differentiable : ∀ n t, 1 ≤ t → Differentiable ℝ (ℓ n t)
  strongConvexOn : ∀ n t, 1 ≤ t → StrongConvexOn Set.univ μ (ℓ n t)
  lipschitz_grad :
    ∀ n t, 1 ≤ t → ∀ x y, ‖gradient (ℓ n t) x - gradient (ℓ n t) y‖ ≤ L * ‖x - y‖

/-- Uniform norm bound $C > 0$ on the minimizers of all agent sample losses $\ell_{n,t}$. -/
def HasBoundedSampleMinimizers (C : ℝ) : Prop :=
  0 < C ∧ ∀ n t, 1 ≤ t → ∃ wStar : LocalVec d, IsMinOn (ℓ n t) Set.univ wStar ∧ ‖wStar‖ ≤ C
theorem hasBoundedSampleMinimizers_def (C : ℝ) : HasBoundedSampleMinimizers ℓ C = (0 < C ∧
    ∀ n t, 1 ≤ t → ∃ wStar : LocalVec d, IsMinOn (ℓ n t) Set.univ wStar ∧ ‖wStar‖ ≤ C) := by rfl

/-- Time-`t` global minimizer $\overline{\mathbf{w}}_t^*$ of `weightedGlobalLoss`. -/
noncomputable def globalMinimizer (t : ℕ) : LocalVec d :=
  Classical.epsilon (fun w ↦ IsMinOn (weightedGlobalLoss ℓ a t) Set.univ w)
theorem globalMinimizer_def (t : ℕ) : globalMinimizer ℓ a t =
    Classical.epsilon (fun w ↦ IsMinOn (weightedGlobalLoss ℓ a t) Set.univ w) := by rfl

/-- Consensus-stacked global minimizer $\bm{1}_N \otimes \overline{\mathbf{w}}_t^*$. -/
noncomputable def stackedGlobalMinimizer (t : ℕ) : StackedVec N d :=
  consensusVec N (globalMinimizer ℓ a t)
theorem stackedGlobalMinimizer_def (t : ℕ) :
    stackedGlobalMinimizer ℓ a t = consensusVec N (globalMinimizer ℓ a t) := by rfl
@[simp] theorem blockProj_stackedGlobalMinimizer (t : ℕ) (n : Fin N) :
    blockProj n (stackedGlobalMinimizer ℓ a t) = globalMinimizer ℓ a t := by
  simp [stackedGlobalMinimizer_def]

/-- Fixed point $\widetilde{\bm{\mathsf{w}}}_t$ of the single-step update operator `updateOp`. -/
noncomputable def fixedPoint (η : ℝ) (t : ℕ) : StackedVec N d :=
  Classical.epsilon (fun w ↦ updateOp M Z ℓ a η t w = w)
theorem fixedPoint_def (η : ℝ) (t : ℕ) :
    fixedPoint M Z ℓ a η t = Classical.epsilon (fun w ↦ updateOp M Z ℓ a η t w = w) := by rfl

/-- Instantaneous tracking error $\mathrm{TE}(t)$ relative to `stackedGlobalMinimizer`. -/
noncomputable def trackingError (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) (t : ℕ) : ℝ :=
  ‖iterateSeq M Z ℓ a η E w₀ t - stackedGlobalMinimizer ℓ a t‖
theorem trackingError_def (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) : trackingError M Z ℓ a η E w₀ =
    fun t ↦ ‖iterateSeq M Z ℓ a η E w₀ t - stackedGlobalMinimizer ℓ a t‖ := by rfl
@[simp] theorem trackingError_apply (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) (t : ℕ) :
    trackingError M Z ℓ a η E w₀ t =
      ‖iterateSeq M Z ℓ a η E w₀ t - stackedGlobalMinimizer ℓ a t‖ := by rfl

/-- Asymptotic tracking error $\mathrm{ATE} = \limsup_{t \to \infty} \mathrm{TE}(t)$. -/
noncomputable def asymptoticTrackingError (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) : ℝ :=
  Filter.limsup (trackingError M Z ℓ a η E w₀) Filter.atTop
theorem asymptoticTrackingError_def (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) :
    asymptoticTrackingError M Z ℓ a η E w₀ =
      Filter.limsup (trackingError M Z ℓ a η E w₀) Filter.atTop := by rfl

/-- Fixed-point tracking error $\mathrm{FPTE}(t)$ relative to `fixedPoint`. -/
noncomputable def fixedPointTrackingError (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) (t : ℕ) : ℝ :=
  ‖iterateSeq M Z ℓ a η E w₀ t - fixedPoint M Z ℓ a η t‖
theorem fixedPointTrackingError_def (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) :
    fixedPointTrackingError M Z ℓ a η E w₀ =
      fun t ↦ ‖iterateSeq M Z ℓ a η E w₀ t - fixedPoint M Z ℓ a η t‖ := by rfl
@[simp] theorem fixedPointTrackingError_apply (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) (t : ℕ) :
    fixedPointTrackingError M Z ℓ a η E w₀ t =
      ‖iterateSeq M Z ℓ a η E w₀ t - fixedPoint M Z ℓ a η t‖ := by rfl

end

/-- Optimization condition number $\kappa = L / \mu$. -/
noncomputable def condNumber (μ L : ℝ) : ℝ := L / μ
theorem condNumber_def (μ L : ℝ) : condNumber μ L = L / μ := by rfl
theorem one_le_condNumber {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) : 1 ≤ condNumber μ L := by
  exact (one_le_div hμ).mpr hμL
theorem condNumber_pos {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) : 0 < condNumber μ L :=
  lt_of_lt_of_le zero_lt_one (one_le_condNumber hμ hμL)

theorem hasBoundedSampleMinimizers_iff {ℓ : Fin N → ℕ → LocalVec d → ℝ} {C : ℝ} :
    HasBoundedSampleMinimizers ℓ C ↔ 0 < C ∧
      ∀ n t, 1 ≤ t → ∃ wStar : LocalVec d, IsMinOn (ℓ n t) Set.univ wStar ∧ ‖wStar‖ ≤ C := by rfl

/-- Contractive step-size condition for DGD and ATC diffusion. -/
def IsContractiveStepsize [NeZero N] (M Z : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.IsHermitian) (μ L η : ℝ) : Prop :=
  0 < η ∧ ((Z = 1 ∧ η ≤ (1 + minEigenvalue M hM) / (L + μ)) ∨ (Z = M ∧ η ≤ 2 / (L + μ)))
theorem isContractiveStepsize_def [NeZero N] (M Z : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.IsHermitian) (μ L η : ℝ) : IsContractiveStepsize M Z hM μ L η = (0 < η ∧
      ((Z = 1 ∧ η ≤ (1 + minEigenvalue M hM) / (L + μ)) ∨ (Z = M ∧ η ≤ 2 / (L + μ)))) := by rfl
theorem isContractiveStepsize_iff [NeZero N] {M Z : Matrix (Fin N) (Fin N) ℝ}
    {hM : M.IsHermitian} {μ L η : ℝ} : IsContractiveStepsize M Z hM μ L η ↔ 0 < η ∧
      ((Z = 1 ∧ η ≤ (1 + minEigenvalue M hM) / (L + μ)) ∨ (Z = M ∧ η ≤ 2 / (L + μ))) := by rfl

/-- Per-time-step macro contraction factor $\alpha = (1 - \eta \mu)^E$. -/
noncomputable def contractionFactor (η μ : ℝ) (E : ℕ) : ℝ := (1 - η * μ) ^ E
theorem contractionFactor_def (η μ : ℝ) (E : ℕ) :
    contractionFactor η μ E = (1 - η * μ) ^ E := by rfl
@[simp] theorem contractionFactor_zero (η μ : ℝ) : contractionFactor η μ 0 = 1 := by
  simp [contractionFactor_def]

theorem globalMinimizer_spec {ℓ : Fin N → ℕ → LocalVec d → ℝ} {a : ℕ → ℕ → ℝ} {t : ℕ}
    (h : ∃ w : LocalVec d, IsMinOn (weightedGlobalLoss ℓ a t) Set.univ w) :
    IsMinOn (weightedGlobalLoss ℓ a t) Set.univ (globalMinimizer ℓ a t) := by
  exact Classical.epsilon_spec h

theorem fixedPoint_eq_of_exists {M Z : Matrix (Fin N) (Fin N) ℝ}
    {ℓ : Fin N → ℕ → LocalVec d → ℝ} {a : ℕ → ℕ → ℝ} {η : ℝ} {t : ℕ}
    (h : ∃ w : StackedVec N d, updateOp M Z ℓ a η t w = w) :
    updateOp M Z ℓ a η t (fixedPoint M Z ℓ a η t) = fixedPoint M Z ℓ a η t := by
  exact Classical.epsilon_spec h

/-- Algorithm-dependent fixed-point norm bound constant $C_Z$. -/
noncomputable def fixedPointBoundConst (M Z : Matrix (Fin N) (Fin N) ℝ) (C μ L : ℝ) : ℝ :=
  @ite ℝ (Z = 1 ∨ M.PosSemidef) (Classical.propDecidable _)
    (C * Real.sqrt (condNumber μ L)) (C * condNumber μ L)
theorem fixedPointBoundConst_def (M Z : Matrix (Fin N) (Fin N) ℝ) (C μ L : ℝ) :
    fixedPointBoundConst M Z C μ L =
      @ite ℝ (Z = 1 ∨ M.PosSemidef) (Classical.propDecidable _)
        (C * Real.sqrt (condNumber μ L)) (C * condNumber μ L) := by rfl
@[simp] theorem fixedPointBoundConst_one (M : Matrix (Fin N) (Fin N) ℝ) (C μ L : ℝ) :
    fixedPointBoundConst M 1 C μ L = C * Real.sqrt (condNumber μ L) := by
  simp [fixedPointBoundConst_def]
theorem fixedPointBoundConst_of_posSemidef {M : Matrix (Fin N) (Fin N) ℝ}
    (Z : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosSemidef) (C μ L : ℝ) :
    fixedPointBoundConst M Z C μ L = C * Real.sqrt (condNumber μ L) := by
  simp [fixedPointBoundConst_def, hM]
theorem fixedPointBoundConst_of_not {M Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z ≠ 1)
    (hM : ¬ M.PosSemidef) (C μ L : ℝ) : fixedPointBoundConst M Z C μ L = C * condNumber μ L := by
  simp [fixedPointBoundConst_def, hZ, hM]

/-- Uniform gradient norm bound constant $G_Z = 2 L \sqrt{N} C_Z$. -/
noncomputable def gradBoundConst (M Z : Matrix (Fin N) (Fin N) ℝ) (C μ L : ℝ) : ℝ :=
  2 * L * Real.sqrt N * fixedPointBoundConst M Z C μ L
theorem gradBoundConst_def (M Z : Matrix (Fin N) (Fin N) ℝ) (C μ L : ℝ) :
    gradBoundConst M Z C μ L = 2 * L * Real.sqrt N * fixedPointBoundConst M Z C μ L := by rfl

section
open scoped Matrix.Norms.L2Operator

/-- Network topology factor $\Lambda_Z$ governing the fixed-point bias bound. -/
noncomputable def topologyFactor (M Z : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  @ite ℝ (Z = 1) (Classical.propDecidable _) ‖(1 - M).pinv‖ (2 * ‖(1 - M).pinv * M‖)
theorem topologyFactor_def (M Z : Matrix (Fin N) (Fin N) ℝ) :
    topologyFactor M Z =
      @ite ℝ (Z = 1) (Classical.propDecidable _) ‖(1 - M).pinv‖ (2 * ‖(1 - M).pinv * M‖) := by
  rfl
@[simp] theorem topologyFactor_one (M : Matrix (Fin N) (Fin N) ℝ) :
    topologyFactor M 1 = ‖(1 - M).pinv‖ := by simp [topologyFactor_def]
theorem topologyFactor_of_ne_one {M Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z ≠ 1) :
    topologyFactor M Z = 2 * ‖(1 - M).pinv * M‖ := by simp [topologyFactor_def, hZ]

end

end Papers.arxiv_2608_09565

end
