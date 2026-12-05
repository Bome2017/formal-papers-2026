module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus M. Noack, Maher B. Alghalayini, Mark
   D. Risser, "A General Kernel Framework for Non-CND Distance Measures Using |D|-Dimensional
   Sparse Landmark Embeddings", arXiv:2609.19083 (v2), https://arxiv.org/abs/2609.19083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19083.Defs
import all Papers.arxiv_2609_19083.Defs
public import Papers.arxiv_2609_19083.KernelPSD
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Prestability
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# Gram-Matrix Conditioning, Sharp Stability Bounds, and Counterexample Witnesses

Formalization of the conditioning and stability analysis (Appendix A.5, Theorem 4, Remark 2,
and Appendix G) together with compiling counterexamples and sharp repairs for Theorems 4 and 7 of
`arXiv:2609.19083v2`, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Disjoint-support factorization and condition-number foundations**:
   * `norm_sub_sq_eq_add_of_disjoint`, `rbfKernel_disjoint_support_factorization`, and
     `sleRbfKernel_disjoint_support_factorization`: exact factorization
     `σ ^ 2 * k₀(x) * k₀(x')` on disjoint active supports, restoring the missing `σ ^ 2` factor in
     `sle_paper_revised.tex:794`.
   * `conditionNumber_posDef_eq_div` and `conditionNumber_posDef_le_of_bounds`: spectral condition
     number `λ_max / λ_min` for positive-definite real matrices.
2. **Sharp repairs of Theorem 4 (`thm:stability`) and Appendix G conditioning bounds**:
   * `conditionNumber_blockDiagonal_le`: `q`- and `m`-independent conditioning for block-diagonal
     Gram matrices with uniform spectral bounds `0 < μ_min ≤ λ_min` and `λ_max ≤ μ_max`.
   * `conditionNumber_perturbed_blockDiagonal_le`: Weyl perturbation conditioning under
     `‖K - K₀‖ < μ_min`.
   * `conditionNumber_sle_clustered_le`, `conditionNumber_sle_clustered_le_of_card`: explicit
     `m`-independent SLE Gram conditioning for `k` clusters of size `s` with disjoint landmark
     supports, embedding norm floor `η`, and `(k * s) * ε < μ_min`.
   * `conditionNumber_sle_nugget_le`, `conditionNumber_sle_nugget_of_bounded_overlap_le`:
     nugget-regularized conditioning bound `κ₂(K + σ_n^2 I) ≤ (s_ov * σ^2 + C_tail + σ_n^2) / σ_n^2`
     matching Appendix G (`fig:cond1d`).
3. **Compiling counterexamples for `README.md#formalization-notes`**:
   * `counterexample_thm_stability_singular_outside_support`: distinct points outside all landmark
     supports give overlap `0` yet singular all-ones Gram matrix (`det K = 0`, `¬ IsUnit K`).
   * `counterexample_thm_stability_unbounded_cond_disjoint_support`: disjoint supports strictly
     inside distinct landmark balls with `PosDef` Gram matrix yet `B < κ₂(K)` for any `B : ℝ`.
   * `counterexample_thm_stability_proof_sigma_factor`: missing `σ ^ 2` factor for `σ = 2`.
   * `tendsto_sleBump_atTop_const`, `counterexample_thm_reduce_fixed_beta_limit`,
     `tendsto_sleRbfKernel_atTop_const`: fixed `(a, β)` with `r → ∞` collapses to constant `a`.
   * `counterexample_thm_reduce_l1_cnd_vs_sq`: `ℓ₁` metric on `ℝ × ℝ` is CND, yet `d₁²` is not
     CND and `exp(-d₁² / 5)` is not PSD.
4. **Concrete non-vacuity witnesses**:
   * `witness_sle_joint_nonvacuity`, `witness_sle_unit_params_nonvacuity`, and
     `witness_sle_clustered_nonvacuity`.

## Source correspondence

`sle_paper_revised.tex` (`arXiv:2609.19083v2`):
* Appendix A.5, Theorem 4 (`thm:stability`, lines 772–800) & Remark 2 (lines 802–810).
* Appendix A.8, Theorem 7 (`thm:reduce`, lines 883–911).
* Appendix G (`app:conditioning`, lines 1311–1362, `fig:cond1d`).

## Formalization notes

Explicit counterexamples illustrating the additional hypotheses needed for the literal conclusions
of Theorems 4 and 7 are established in `counterexample_thm_stability_*` and
`counterexample_thm_reduce_*`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_19083

open Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma overlapSupport_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    overlapSupport u v = activeSupport u ∩ activeSupport v :=
  rfl

/-! ### Disjoint-Support Factorization and Spectral Condition Number Foundations -/

section Foundations

/-- When two vectors `u, v : EuclideanSpace ℝ (Fin m)` have disjoint active coordinate supports,
`‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2`. -/
theorem norm_sub_sq_eq_add_of_disjoint {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hdisj : Disjoint (activeSupport u) (activeSupport v)) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : u i = 0 ∨ v i = 0 := by
    by_contra hnot
    push Not at hnot
    have hu : i ∈ activeSupport u := (mem_activeSupport u i).mpr hnot.1
    have hv : i ∈ activeSupport v := (mem_activeSupport v i).mpr hnot.2
    exact (Finset.disjoint_left.mp hdisj hu) hv
  change (u i - v i) ^ 2 = u i ^ 2 + v i ^ 2
  rcases hzero with hu | hv
  · simp [hu]
  · simp [hv]

/-- On disjoint active supports, `rbfKernel σ ℓ (φ x) (φ x')` factors exactly as
`σ ^ 2 * k₀ x * k₀ x'` with `k₀ z := Real.exp (-(‖φ z‖ ^ 2 / (2 * ℓ ^ 2)))`. -/
theorem rbfKernel_disjoint_support_factorization {X : Type*} {m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin m)) (σ ℓ : ℝ) {x x' : X}
    (hdisj : Disjoint (activeSupport (φ x)) (activeSupport (φ x'))) :
    let k₀ : X → ℝ := fun z ↦ Real.exp (-(‖φ z‖ ^ 2 / (2 * ℓ ^ 2)))
    rbfKernel σ ℓ (φ x) (φ x') = σ ^ 2 * k₀ x * k₀ x' := by
  dsimp only
  rw [rbfKernel_def, norm_sub_sq_eq_add_of_disjoint hdisj, add_div, neg_add, Real.exp_add]
  ring

/-- Disjoint-support factorization specialized to `sleRbfKernel` with explicit `σ ^ 2` factor. -/
theorem sleRbfKernel_disjoint_support_factorization {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ) {x x' : X}
    (hdisj : Disjoint (activeSupport (sleEmbedding d landmarks a r β x))
      (activeSupport (sleEmbedding d landmarks a r β x'))) :
    let k₀ : X → ℝ := fun z ↦
      Real.exp (-(‖sleEmbedding d landmarks a r β z‖ ^ 2 / (2 * ℓ ^ 2)))
    sleRbfKernel d landmarks a r β σ ℓ x x' = σ ^ 2 * k₀ x * k₀ x' := by
  rw [sleRbfKernel_def]
  exact rbfKernel_disjoint_support_factorization (sleEmbedding d landmarks a r β) σ ℓ hdisj

/-- For an invertible real square matrix `A`, `Ring.inverse A` agrees with `A⁻¹`. -/
theorem ringInverse_eq_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    Ring.inverse A = A⁻¹ :=
  (Matrix.inv_eq_left_inv (Ring.inverse_mul_cancel A hA)).symm

/-- For a positive-definite real matrix `A` on a nonempty finite index type,
`TauCeti.conditionNumber A = λ_max(A) / λ_min(A)`. -/
theorem conditionNumber_posDef_eq_div {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    TauCeti.conditionNumber A = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [TauCeti.conditionNumber_def, ringInverse_eq_inv_of_isUnit hA.isUnit,
    hA.l2_opNorm_mul_l2_opNorm_inv]

/-- Upper bound on `TauCeti.conditionNumber A` from positive spectral bounds `0 < μ_min ≤ λ_min(A)`
and `λ_max(A) ≤ μ_max`. -/
theorem conditionNumber_posDef_le_of_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {μ_min μ_max : ℝ} (hμ_min_pos : 0 < μ_min)
    (hμ_min : μ_min ≤ hA.isHermitian.minEigenvalue)
    (hμ_max : hA.isHermitian.maxEigenvalue ≤ μ_max) :
    TauCeti.conditionNumber A ≤ μ_max / μ_min := by
  rw [conditionNumber_posDef_eq_div hA]
  have hmax_nonneg : 0 ≤ hA.isHermitian.maxEigenvalue :=
    (hA.minEigenvalue_pos.le).trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
  exact div_le_div₀ (hmax_nonneg.trans hμ_max) hμ_max hμ_min_pos hμ_min

end Foundations

/-! ### Block-Diagonal, Perturbed, Clustered SLE, and Nugget Conditioning Bounds -/

section ConditioningBounds

private lemma maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h
  rfl

private lemma inner_toEuclideanLin_real {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M v v

private lemma inner_eigenvectorBasis_eq_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    ⟪hA.eigenvectorBasis i, A.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℝ = hA.eigenvalues i := by
  let v : EuclideanSpace ℝ n := hA.eigenvectorBasis i
  have hv_act : A.toEuclideanLin v = hA.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ (hA.eigenvectorBasis i).ofLp = hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp
    simpa only using hA.mulVec_eigenvectorBasis i
  have hnorm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  rw [hv_act, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]

/-- Uniform lower bound on `minEigenvalue` of a Hermitian block-diagonal matrix. -/
theorem le_minEigenvalue_blockDiagonal {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype q] [DecidableEq q] [Nonempty q] {B : q → Matrix n n ℝ}
    (hB : ∀ j, (B j).IsHermitian) {μ_min : ℝ} (hμ : ∀ j, μ_min ≤ (hB j).minEigenvalue) :
    μ_min ≤ (Matrix.isHermitian_blockDiagonal_iff.mpr hB).minEigenvalue := by
  let hK := Matrix.isHermitian_blockDiagonal_iff.mpr hB
  obtain ⟨i, hi⟩ := hK.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ (n × q) := hK.eigenvectorBasis i
  have hnorm : ‖v‖ = 1 := hK.eigenvectorBasis.norm_eq_one i
  have hval : ⟪v, (Matrix.blockDiagonal B).toEuclideanLin v⟫_ℝ = hK.minEigenvalue := by
    rw [inner_eigenvectorBasis_eq_eigenvalue hK i, hi]
  rw [← hval, Matrix.inner_blockDiagonal_toEuclideanLin]
  calc μ_min = μ_min * ‖v‖ ^ 2 := by rw [hnorm, one_pow, mul_one]
    _ = ∑ j : q, μ_min * ‖Matrix.blockSlice v j‖ ^ 2 := by
        rw [Matrix.norm_sq_eq_sum_norm_sq_blockSlice, Finset.mul_sum]
    _ ≤ ∑ j : q, (hB j).minEigenvalue * ‖Matrix.blockSlice v j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hμ j) (sq_nonneg _)
    _ ≤ ∑ j : q, ⟪Matrix.blockSlice v j, (B j).toEuclideanLin (Matrix.blockSlice v j)⟫_ℝ :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [RCLike.re_to_real] using
            (hB j).minEigenvalue_mul_norm_sq_le_re_inner (Matrix.blockSlice v j)

/-- Uniform upper bound on `maxEigenvalue` of a Hermitian block-diagonal matrix. -/
theorem maxEigenvalue_blockDiagonal_le {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype q] [DecidableEq q] [Nonempty q] {B : q → Matrix n n ℝ}
    (hB : ∀ j, (B j).IsHermitian) {μ_max : ℝ} (hμ : ∀ j, (hB j).maxEigenvalue ≤ μ_max) :
    (Matrix.isHermitian_blockDiagonal_iff.mpr hB).maxEigenvalue ≤ μ_max := by
  let hK := Matrix.isHermitian_blockDiagonal_iff.mpr hB
  obtain ⟨i, hi⟩ := hK.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : EuclideanSpace ℝ (n × q) := hK.eigenvectorBasis i
  have hnorm : ‖v‖ = 1 := hK.eigenvectorBasis.norm_eq_one i
  have hval : ⟪v, (Matrix.blockDiagonal B).toEuclideanLin v⟫_ℝ = hK.maxEigenvalue := by
    rw [inner_eigenvectorBasis_eq_eigenvalue hK i, hi]
  rw [← hval, Matrix.inner_blockDiagonal_toEuclideanLin]
  calc ∑ j : q, ⟪Matrix.blockSlice v j, (B j).toEuclideanLin (Matrix.blockSlice v j)⟫_ℝ
      ≤ ∑ j : q, (hB j).maxEigenvalue * ‖Matrix.blockSlice v j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [RCLike.re_to_real] using
            (hB j).re_inner_le_maxEigenvalue_mul_norm_sq (Matrix.blockSlice v j)
    _ ≤ ∑ j : q, μ_max * ‖Matrix.blockSlice v j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hμ j) (sq_nonneg _)
    _ = μ_max * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, ← Matrix.norm_sq_eq_sum_norm_sq_blockSlice]
    _ = μ_max := by rw [hnorm, one_pow, mul_one]

/-- Conditioning of a positive-definite block-diagonal matrix with uniform block spectral bounds
`0 < μ_min ≤ λ_min(B j)` and `λ_max(B j) ≤ μ_max`: the condition number is at most
`μ_max / μ_min`, independent of the number of blocks `q` and ambient dimension. -/
theorem conditionNumber_blockDiagonal_le {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype q] [DecidableEq q] [Nonempty q] (B : q → Matrix n n ℝ)
    (hB : ∀ j, (B j).PosDef) {μ_min μ_max : ℝ} (hμ_min_pos : 0 < μ_min)
    (hμ_min : ∀ j, μ_min ≤ (hB j).isHermitian.minEigenvalue)
    (hμ_max : ∀ j, (hB j).isHermitian.maxEigenvalue ≤ μ_max) :
    (Matrix.blockDiagonal B).PosDef ∧
      μ_min ≤ (Matrix.PosDef.blockDiagonal hB).isHermitian.minEigenvalue ∧
      (Matrix.PosDef.blockDiagonal hB).isHermitian.maxEigenvalue ≤ μ_max ∧
      TauCeti.conditionNumber (Matrix.blockDiagonal B) ≤ μ_max / μ_min := by
  have hpd := Matrix.PosDef.blockDiagonal hB
  have hmin : μ_min ≤ hpd.isHermitian.minEigenvalue := by
    simpa only using le_minEigenvalue_blockDiagonal (fun j ↦ (hB j).isHermitian) hμ_min
  have hmax : hpd.isHermitian.maxEigenvalue ≤ μ_max := by
    simpa only using maxEigenvalue_blockDiagonal_le (fun j ↦ (hB j).isHermitian) hμ_max
  exact ⟨hpd, hmin, hmax, conditionNumber_posDef_le_of_bounds hpd hμ_min_pos hmin hmax⟩

/-- Perturbation stability of block-diagonal conditioning via Weyl's eigenvalue inequalities:
if `K` is symmetric and `‖K - K₀‖ < μ_min`, then `K.PosDef` and
`TauCeti.conditionNumber K ≤ (μ_max + ‖K - K₀‖) / (μ_min - ‖K - K₀‖)`. -/
theorem conditionNumber_perturbed_blockDiagonal_le {n q : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype q] [DecidableEq q] [Nonempty q] (B : q → Matrix n n ℝ)
    (hB : ∀ j, (B j).PosDef) {μ_min μ_max : ℝ} (hμ_min_pos : 0 < μ_min)
    (hμ_min : ∀ j, μ_min ≤ (hB j).isHermitian.minEigenvalue)
    (hμ_max : ∀ j, (hB j).isHermitian.maxEigenvalue ≤ μ_max)
    (K : Matrix (n × q) (n × q) ℝ) (hK : K.IsSymm)
    (hpert : ‖K - Matrix.blockDiagonal B‖ < μ_min) :
    K.PosDef ∧
      TauCeti.conditionNumber K ≤
        (μ_max + ‖K - Matrix.blockDiagonal B‖) / (μ_min - ‖K - Matrix.blockDiagonal B‖) := by
  let K₀ := Matrix.blockDiagonal B
  obtain ⟨hK₀_pd, hmin₀, hmax₀, _⟩ :=
    conditionNumber_blockDiagonal_le B hB hμ_min_pos hμ_min hμ_max
  have hK_herm : K.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hK
  have hmin_gap : |hK_herm.minEigenvalue - hK₀_pd.isHermitian.minEigenvalue| ≤ ‖K - K₀‖ :=
    hK_herm.abs_minEigenvalue_sub_le_l2_opNorm hK₀_pd.isHermitian
  have hmax_gap : |hK_herm.maxEigenvalue - hK₀_pd.isHermitian.maxEigenvalue| ≤ ‖K - K₀‖ :=
    hK_herm.abs_maxEigenvalue_sub_le_l2_opNorm hK₀_pd.isHermitian
  have hmin_le : μ_min - ‖K - K₀‖ ≤ hK_herm.minEigenvalue := by
    linarith [(abs_le.mp hmin_gap).1]
  have hmax_le : hK_herm.maxEigenvalue ≤ μ_max + ‖K - K₀‖ := by
    linarith [(abs_le.mp hmax_gap).2]
  have hK_pd : K.PosDef :=
    hK_herm.posDef_iff_minEigenvalue_pos.mpr (lt_of_lt_of_le (sub_pos.mpr hpert) hmin_le)
  exact ⟨hK_pd, conditionNumber_posDef_le_of_bounds hK_pd (sub_pos.mpr hpert) hmin_le hmax_le⟩

/-- **Sharp quantitative clustered SLE conditioning bound**:
for an SLE Gram matrix `K` on `k` clusters of size `s` with pairwise disjoint inter-cluster
landmark active supports and embedding squared-norm floor `η ≤ ‖φ(Z p)‖ ^ 2`, off-block entries
are bounded by `ε := σ ^ 2 * Real.exp (-(η / ℓ ^ 2))`. When `(k * s : ℝ) * ε < μ_min`, `K` is
positive definite and its condition number is bounded independently of the landmark count `m`. -/
theorem conditionNumber_sle_clustered_le {X : Type*} {m s k : ℕ} [NeZero s] [NeZero k]
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    {σ ℓ η μ_min μ_max : ℝ} (hℓ : ℓ ≠ 0) (Z : Fin s × Fin k → X)
    (hdisj : ∀ (c c' : Fin k) (i j : Fin s), c ≠ c' →
      Disjoint (activeSupport (sleEmbedding d landmarks a r β (Z (i, c))))
        (activeSupport (sleEmbedding d landmarks a r β (Z (j, c')))))
    (hnorm : ∀ p, η ≤ ‖sleEmbedding d landmarks a r β (Z p)‖ ^ 2)
    (hB_pd : ∀ c : Fin k,
      (Matrix.of (fun i j : Fin s ↦
        sleRbfKernel d landmarks a r β σ ℓ (Z (i, c)) (Z (j, c)))).PosDef)
    (hμ_min_pos : 0 < μ_min)
    (hμ_min : ∀ c : Fin k, μ_min ≤ (hB_pd c).isHermitian.minEigenvalue)
    (hμ_max : ∀ c : Fin k, (hB_pd c).isHermitian.maxEigenvalue ≤ μ_max)
    (hgap : (k : ℝ) * (s : ℝ) * (σ ^ 2 * Real.exp (-(η / ℓ ^ 2))) < μ_min) :
    let K : Matrix (Fin s × Fin k) (Fin s × Fin k) ℝ :=
      Matrix.of fun p q ↦ sleRbfKernel d landmarks a r β σ ℓ (Z p) (Z q)
    let ε : ℝ := σ ^ 2 * Real.exp (-(η / ℓ ^ 2))
    K.PosDef ∧
      TauCeti.conditionNumber K ≤
        (μ_max + (k : ℝ) * (s : ℝ) * ε) / (μ_min - (k : ℝ) * (s : ℝ) * ε) := by
  dsimp only
  let φ := sleEmbedding d landmarks a r β
  let B : Fin k → Matrix (Fin s) (Fin s) ℝ :=
    fun c ↦ Matrix.of fun i j ↦ sleRbfKernel d landmarks a r β σ ℓ (Z (i, c)) (Z (j, c))
  let K : Matrix (Fin s × Fin k) (Fin s × Fin k) ℝ :=
    Matrix.of fun p q ↦ sleRbfKernel d landmarks a r β σ ℓ (Z p) (Z q)
  let K₀ : Matrix (Fin s × Fin k) (Fin s × Fin k) ℝ := Matrix.blockDiagonal B
  let ε : ℝ := σ ^ 2 * Real.exp (-(η / ℓ ^ 2))
  have hε_nonneg : 0 ≤ ε := mul_nonneg (sq_nonneg σ) (Real.exp_pos _).le
  have hK_symm : K.IsSymm := by
    ext ⟨i, c⟩ ⟨j, c'⟩
    simp [K, sleRbfKernel_def, rbfKernel_symm]
  have hentry : ∀ p q : Fin s × Fin k, ‖(K - K₀) p q‖ ≤ ε := by
    rintro ⟨i, c⟩ ⟨j, c'⟩
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    by_cases hc : c = c'
    · subst hc
      have heq : K (i, c) (j, c) = K₀ (i, c) (j, c) := by
        simp [K, K₀, B, Matrix.blockDiagonal_apply]
      rw [heq, sub_self, abs_zero]
      exact hε_nonneg
    · have hK₀_zero : K₀ (i, c) (j, c') = 0 := by
        simp [K₀, Matrix.blockDiagonal_apply, hc]
      rw [hK₀_zero, sub_zero]
      have hfac := sleRbfKernel_disjoint_support_factorization d landmarks a r β σ ℓ
        (hdisj c c' i j hc)
      dsimp only at hfac
      change |sleRbfKernel d landmarks a r β σ ℓ (Z (i, c)) (Z (j, c'))| ≤ ε
      rw [hfac]
      have hnonneg : 0 ≤ σ ^ 2 *
          Real.exp (-(‖φ (Z (i, c))‖ ^ 2 / (2 * ℓ ^ 2))) *
          Real.exp (-(‖φ (Z (j, c'))‖ ^ 2 / (2 * ℓ ^ 2))) := by
        have hp1 : 0 < Real.exp (-(‖φ (Z (i, c))‖ ^ 2 / (2 * ℓ ^ 2))) := Real.exp_pos _
        have hp2 : 0 < Real.exp (-(‖φ (Z (j, c'))‖ ^ 2 / (2 * ℓ ^ 2))) := Real.exp_pos _
        positivity
      rw [abs_of_nonneg hnonneg, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg σ)
      have hsum : 2 * η ≤ ‖φ (Z (i, c))‖ ^ 2 + ‖φ (Z (j, c'))‖ ^ 2 := by
        linarith [hnorm (i, c), hnorm (j, c')]
      have hden : 0 < 2 * ℓ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hℓ)
      have hdiv : η / ℓ ^ 2 ≤ (‖φ (Z (i, c))‖ ^ 2 + ‖φ (Z (j, c'))‖ ^ 2) / (2 * ℓ ^ 2) := by
        calc η / ℓ ^ 2 = (2 * η) / (2 * ℓ ^ 2) := by field_simp
          _ ≤ (‖φ (Z (i, c))‖ ^ 2 + ‖φ (Z (j, c'))‖ ^ 2) / (2 * ℓ ^ 2) :=
              div_le_div_of_nonneg_right hsum hden.le
      have hrew : -(‖φ (Z (i, c))‖ ^ 2 / (2 * ℓ ^ 2)) + -(‖φ (Z (j, c'))‖ ^ 2 / (2 * ℓ ^ 2)) =
          -((‖φ (Z (i, c))‖ ^ 2 + ‖φ (Z (j, c'))‖ ^ 2) / (2 * ℓ ^ 2)) := by ring
      rw [hrew]
      linarith
  have hnorm_diff : ‖K - K₀‖ ≤ (k : ℝ) * (s : ℝ) * ε := by
    have hcard := Matrix.l2_opNorm_le_card_mul_of_entry_le hε_nonneg hentry
    have hc : (Fintype.card (Fin s × Fin k) : ℝ) = (k : ℝ) * (s : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm]
    rwa [hc] at hcard
  have hpert : ‖K - K₀‖ < μ_min := hnorm_diff.trans_lt hgap
  obtain ⟨hK_pd, hcond⟩ :=
    conditionNumber_perturbed_blockDiagonal_le B hB_pd hμ_min_pos hμ_min hμ_max K hK_symm hpert
  refine ⟨hK_pd, hcond.trans ?_⟩
  have hden_pos : 0 < μ_min - (k : ℝ) * (s : ℝ) * ε := sub_pos.mpr hgap
  have hnum_nonneg : 0 ≤ μ_max + ‖K - K₀‖ := by
    have hc := hμ_max ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
    have h0 : 0 ≤ (hB_pd ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).isHermitian.maxEigenvalue :=
      ((hB_pd _).minEigenvalue_pos.le).trans (hB_pd _).isHermitian.minEigenvalue_le_maxEigenvalue
    linarith [norm_nonneg (K - K₀)]
  exact div_le_div₀ (by linarith) (by linarith) hden_pos (by linarith)

/-- Real symmetric row-sum (Schur / Gershgorin) upper bound on `maxEigenvalue`:
if `M : Matrix n n ℝ` is symmetric and every row `i` satisfies `∑ j, |M i j| ≤ R`, then
`λ_max(M) ≤ R`. -/
theorem maxEigenvalue_le_of_row_sum_abs_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {R : ℝ} (hrow : ∀ i : n, ∑ j : n, |M i j| ≤ R) :
    (Matrix.isHermitian_iff_isSymm.mpr hM).maxEigenvalue ≤ R := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  obtain ⟨k, hk⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : EuclideanSpace ℝ n := hH.eigenvectorBasis k
  have hnorm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one k
  have hval : ⟪v, M.toEuclideanLin v⟫_ℝ = hH.maxEigenvalue := by
    rw [inner_eigenvectorBasis_eq_eigenvalue hH k, hk]
  have hquad : ⟪v, M.toEuclideanLin v⟫_ℝ = ∑ i : n, ∑ j : n, M i j * (v i * v j) := by
    rw [inner_toEuclideanLin_real]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v.ofLp i * (M i j * v.ofLp j) = M i j * (v i * v j)
    ring
  have hbound :
      ⟪v, M.toEuclideanLin v⟫_ℝ ≤ ∑ i : n, ∑ j : n, |M i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
    rw [hquad]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have habs : M i j * (v i * v j) ≤ |M i j| * |v i * v j| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hamgm : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    exact habs.trans (mul_le_mul_of_nonneg_left hamgm (abs_nonneg _))
  have hsplit : ∑ i : n, ∑ j : n, |M i j| * ((v i ^ 2 + v j ^ 2) / 2) =
      (1 / 2) * (∑ i : n, (∑ j : n, |M i j|) * v i ^ 2) +
        (1 / 2) * (∑ j : n, (∑ i : n, |M j i|) * v j ^ 2) := by
    have hsplit1 : ∀ i j : n, |M i j| * ((v i ^ 2 + v j ^ 2) / 2) =
        (1 / 2) * (|M i j| * v i ^ 2) + (1 / 2) * (|M j i| * v j ^ 2) := fun i j ↦ by
      have hij : M j i = M i j := congrFun (congrFun hM i) j
      rw [hij]
      ring
    simp_rw [hsplit1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    · rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  have hsum_sq : ∑ i : n, v i ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [hnorm, one_pow] at h
    exact h.symm
  have hr1 : ∑ i : n, (∑ j : n, |M i j|) * v i ^ 2 ≤ R := by
    calc ∑ i : n, (∑ j : n, |M i j|) * v i ^ 2
        ≤ ∑ i : n, R * v i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
      _ = R * ∑ i : n, v i ^ 2 := by rw [← Finset.mul_sum]
      _ = R := by rw [hsum_sq, mul_one]
  have hr2 : ∑ j : n, (∑ i : n, |M j i|) * v j ^ 2 ≤ R := by
    calc ∑ j : n, (∑ i : n, |M j i|) * v j ^ 2
        ≤ ∑ j : n, R * v j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)
      _ = R * ∑ j : n, v j ^ 2 := by rw [← Finset.mul_sum]
      _ = R := by rw [hsum_sq, mul_one]
  rw [← hval]
  calc ⟪v, M.toEuclideanLin v⟫_ℝ
      ≤ ∑ i : n, ∑ j : n, |M i j| * ((v i ^ 2 + v j ^ 2) / 2) := hbound
    _ = (1 / 2) * (∑ i : n, (∑ j : n, |M i j|) * v i ^ 2) +
          (1 / 2) * (∑ j : n, (∑ i : n, |M j i|) * v j ^ 2) := hsplit
    _ ≤ (1 / 2) * R + (1 / 2) * R := by linarith
    _ = R := by ring

/-- Upper bound `maxEigenvalue ≤ (s : ℝ) * σ ^ 2` for an `s × s` RBF Gram matrix. -/
theorem maxEigenvalue_sleGram_le_card_mul_sq {X : Type*} {m s : ℕ} [NeZero s]
    (φ : X → EuclideanSpace ℝ (Fin m)) (σ ℓ : ℝ) (Z : Fin s → X) :
    let K : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j ↦ rbfKernel σ ℓ (φ (Z i)) (φ (Z j))
    have hK : K.IsSymm := by ext i j; simp [K, rbfKernel_symm]
    (Matrix.isHermitian_iff_isSymm.mpr hK).maxEigenvalue ≤ (s : ℝ) * σ ^ 2 := by
  dsimp only
  have hK : (Matrix.of fun i j : Fin s ↦ rbfKernel σ ℓ (φ (Z i)) (φ (Z j))).IsSymm := by
    ext i j
    simp [rbfKernel_symm]
  refine maxEigenvalue_le_of_row_sum_abs_le hK fun i ↦ ?_
  calc ∑ j : Fin s, |rbfKernel σ ℓ (φ (Z i)) (φ (Z j))|
      = ∑ j : Fin s, rbfKernel σ ℓ (φ (Z i)) (φ (Z j)) :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (rbfKernel_nonneg _ _ _ _)
    _ ≤ ∑ _j : Fin s, σ ^ 2 := Finset.sum_le_sum fun j _ ↦ rbfKernel_le_sq _ _ _ _
    _ = (s : ℝ) * σ ^ 2 := by simp

/-- Specialization of `conditionNumber_sle_clustered_le` using the automatic intra-cluster
spectral upper bound `μ_max = (s : ℝ) * σ ^ 2`. -/
theorem conditionNumber_sle_clustered_le_of_card {X : Type*} {m s k : ℕ} [NeZero s] [NeZero k]
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    {σ ℓ η μ_min : ℝ} (hℓ : ℓ ≠ 0) (Z : Fin s × Fin k → X)
    (hdisj : ∀ (c c' : Fin k) (i j : Fin s), c ≠ c' →
      Disjoint (activeSupport (sleEmbedding d landmarks a r β (Z (i, c))))
        (activeSupport (sleEmbedding d landmarks a r β (Z (j, c')))))
    (hnorm : ∀ p, η ≤ ‖sleEmbedding d landmarks a r β (Z p)‖ ^ 2)
    (hB_pd : ∀ c : Fin k,
      (Matrix.of (fun i j : Fin s ↦
        sleRbfKernel d landmarks a r β σ ℓ (Z (i, c)) (Z (j, c)))).PosDef)
    (hμ_min_pos : 0 < μ_min)
    (hμ_min : ∀ c : Fin k, μ_min ≤ (hB_pd c).isHermitian.minEigenvalue)
    (hgap : (k : ℝ) * (s : ℝ) * (σ ^ 2 * Real.exp (-(η / ℓ ^ 2))) < μ_min) :
    let K : Matrix (Fin s × Fin k) (Fin s × Fin k) ℝ :=
      Matrix.of fun p q ↦ sleRbfKernel d landmarks a r β σ ℓ (Z p) (Z q)
    let ε : ℝ := σ ^ 2 * Real.exp (-(η / ℓ ^ 2))
    K.PosDef ∧
      TauCeti.conditionNumber K ≤
        ((s : ℝ) * σ ^ 2 + (k : ℝ) * (s : ℝ) * ε) / (μ_min - (k : ℝ) * (s : ℝ) * ε) := by
  refine conditionNumber_sle_clustered_le d landmarks a r β hℓ Z hdisj hnorm hB_pd hμ_min_pos
    hμ_min (fun c ↦ ?_) hgap
  have hmax := maxEigenvalue_sleGram_le_card_mul_sq (sleEmbedding d landmarks a r β) σ ℓ
    (fun i ↦ Z (i, c))
  dsimp only at hmax
  refine le_trans (le_of_eq (maxEigenvalue_congr ?_ (hB_pd c).isHermitian _)) hmax
  ext i j
  simp [sleRbfKernel_def]

/-- A real scalar multiple of the identity matrix is Hermitian. -/
theorem isHermitian_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    (c • (1 : Matrix n n ℝ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- Shifting a real symmetric matrix by `c • 1` adds `c` to `minEigenvalue`. -/
theorem minEigenvalue_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (c : ℝ) :
    hM.minEigenvalue + c ≤ (hM.add (isHermitian_smul_one c)).minEigenvalue := by
  let hMc := hM.add (isHermitian_smul_one c)
  obtain ⟨i, hi⟩ := hMc.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ n := hMc.eigenvectorBasis i
  have hnorm : ‖v‖ = 1 := hMc.eigenvectorBasis.norm_eq_one i
  have hval : ⟪v, (M + c • (1 : Matrix n n ℝ)).toEuclideanLin v⟫_ℝ = hMc.minEigenvalue := by
    rw [inner_eigenvectorBasis_eq_eigenvalue hMc i, hi]
  have hinner_add : ⟪v, (M + c • (1 : Matrix n n ℝ)).toEuclideanLin v⟫_ℝ =
      ⟪v, M.toEuclideanLin v⟫_ℝ + c * ‖v‖ ^ 2 := by
    rw [inner_toEuclideanLin_real, inner_toEuclideanLin_real]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul]
    have hdot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [hdot, smul_eq_mul]
  have hlow : hM.minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
    simpa only [RCLike.re_to_real] using hM.minEigenvalue_mul_norm_sq_le_re_inner v
  rw [← hval, hinner_add]
  rw [hnorm, one_pow, mul_one] at hlow ⊢
  linarith

/-- Shifting a real symmetric matrix by `c • 1` adds `c` to `maxEigenvalue`. -/
theorem maxEigenvalue_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (hM.add (isHermitian_smul_one c)).maxEigenvalue ≤ hM.maxEigenvalue + c := by
  let hMc := hM.add (isHermitian_smul_one c)
  obtain ⟨i, hi⟩ := hMc.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : EuclideanSpace ℝ n := hMc.eigenvectorBasis i
  have hnorm : ‖v‖ = 1 := hMc.eigenvectorBasis.norm_eq_one i
  have hval : ⟪v, (M + c • (1 : Matrix n n ℝ)).toEuclideanLin v⟫_ℝ = hMc.maxEigenvalue := by
    rw [inner_eigenvectorBasis_eq_eigenvalue hMc i, hi]
  have hinner_add : ⟪v, (M + c • (1 : Matrix n n ℝ)).toEuclideanLin v⟫_ℝ =
      ⟪v, M.toEuclideanLin v⟫_ℝ + c * ‖v‖ ^ 2 := by
    rw [inner_toEuclideanLin_real, inner_toEuclideanLin_real]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul]
    have hdot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [hdot, smul_eq_mul]
  have hup : ⟪v, M.toEuclideanLin v⟫_ℝ ≤ hM.maxEigenvalue * ‖v‖ ^ 2 := by
    simpa only [RCLike.re_to_real] using hM.re_inner_le_maxEigenvalue_mul_norm_sq v
  rw [← hval, hinner_add]
  rw [hnorm, one_pow, mul_one] at hup ⊢
  linarith

/-- **Nugget-regularized conditioning bound**:
for any embedding `φ : X → EuclideanSpace ℝ (Fin m)`, dataset `Z : Fin (N + 1) → X`, and nonzero
noise `σ_n ≠ 0`, the regularized Gram matrix `K_reg := K + (σ_n ^ 2) • 1` is positive definite with
`σ_n ^ 2 ≤ λ_min(K_reg)`. Under a row-sum bound `∑ b, |K a b| ≤ s_ov * σ ^ 2 + C_tail`,
`TauCeti.conditionNumber K_reg ≤ (s_ov * σ ^ 2 + C_tail + σ_n ^ 2) / σ_n ^ 2`, completely
independent of the embedding dimension `m`. -/
theorem conditionNumber_sle_nugget_le {X : Type*} {N m : ℕ} (Z : Fin (N + 1) → X)
    (φ : X → EuclideanSpace ℝ (Fin m)) {σ ℓ σ_n s_ov C_tail : ℝ} (hσn : σ_n ≠ 0)
    (hrow : ∀ a : Fin (N + 1),
      ∑ b : Fin (N + 1), |rbfKernel σ ℓ (φ (Z a)) (φ (Z b))| ≤ s_ov * σ ^ 2 + C_tail) :
    let K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.of fun a b ↦ rbfKernel σ ℓ (φ (Z a)) (φ (Z b))
    let K_reg : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := K + (σ_n ^ 2) • (1 : Matrix _ _ ℝ)
    ∃ hK_reg : K_reg.PosDef,
      σ_n ^ 2 ≤ hK_reg.isHermitian.minEigenvalue ∧
      hK_reg.isHermitian.maxEigenvalue ≤ s_ov * σ ^ 2 + C_tail + σ_n ^ 2 ∧
      TauCeti.conditionNumber K_reg ≤ (s_ov * σ ^ 2 + C_tail + σ_n ^ 2) / σ_n ^ 2 := by
  dsimp only
  let K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun a b ↦ rbfKernel σ ℓ (φ (Z a)) (φ (Z b))
  let K_reg : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := K + (σ_n ^ 2) • (1 : Matrix _ _ ℝ)
  have hK_eq : Matrix.submatrix (composedKernel (rbfKernel σ ℓ) φ) Z Z = K := by
    ext a b
    change composedKernel (rbfKernel σ ℓ) φ (Z a) (Z b) = rbfKernel σ ℓ (φ (Z a)) (φ (Z b))
    rw [composedKernel_def]
  have hK_psd : K.PosSemidef := hK_eq ▸ (posSemidef_rbfKernel_embedding φ σ ℓ).submatrix Z
  have hK_symm : K.IsSymm := hK_psd.isHermitian.isSymm
  have hK_min_nonneg : 0 ≤ hK_psd.isHermitian.minEigenvalue :=
    hK_psd.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hK_psd
  have hK_max_le : hK_psd.isHermitian.maxEigenvalue ≤ s_ov * σ ^ 2 + C_tail := by
    simpa only using maxEigenvalue_le_of_row_sum_abs_le hK_symm hrow
  have hmin_reg : σ_n ^ 2 ≤
      (hK_psd.isHermitian.add (isHermitian_smul_one (σ_n ^ 2))).minEigenvalue := by
    have h := minEigenvalue_add_smul_one hK_psd.isHermitian (σ_n ^ 2)
    linarith
  have hmax_reg :
      (hK_psd.isHermitian.add (isHermitian_smul_one (σ_n ^ 2))).maxEigenvalue ≤
        s_ov * σ ^ 2 + C_tail + σ_n ^ 2 := by
    have h := maxEigenvalue_add_smul_one hK_psd.isHermitian (σ_n ^ 2)
    linarith
  have hσn_sq_pos : 0 < σ_n ^ 2 := sq_pos_of_ne_zero hσn
  have hK_reg_pd : K_reg.PosDef :=
    (hK_psd.isHermitian.add (isHermitian_smul_one (σ_n ^ 2)))
      |>.posDef_iff_minEigenvalue_pos.mpr (lt_of_lt_of_le hσn_sq_pos hmin_reg)
  refine ⟨hK_reg_pd, ?_, ?_, ?_⟩
  · simpa only using hmin_reg
  · simpa only using hmax_reg
  · exact conditionNumber_posDef_le_of_bounds hK_reg_pd hσn_sq_pos
      (by simpa only using hmin_reg) (by simpa only using hmax_reg)

/-- Nugget-regularized conditioning bound derived directly from bounded overlap count `s_ov` and
embedding norm floor `η ≤ ‖φ (Z a)‖ ^ 2`. -/
theorem conditionNumber_sle_nugget_of_bounded_overlap_le {X : Type*} {N m s_ov : ℕ}
    (Z : Fin (N + 1) → X) (φ : X → EuclideanSpace ℝ (Fin m)) {σ ℓ σ_n η : ℝ}
    (hℓ : ℓ ≠ 0) (hσn : σ_n ≠ 0)
    (hov : ∀ a : Fin (N + 1),
      (@Finset.filter (Fin (N + 1)) (fun b ↦ (overlapSupport (φ (Z a)) (φ (Z b))).Nonempty)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤ s_ov)
    (hnorm : ∀ a : Fin (N + 1), η ≤ ‖φ (Z a)‖ ^ 2) :
    let K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.of fun a b ↦ rbfKernel σ ℓ (φ (Z a)) (φ (Z b))
    let K_reg : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := K + (σ_n ^ 2) • (1 : Matrix _ _ ℝ)
    let C_tail : ℝ := (N + 1 : ℝ) * (σ ^ 2 * Real.exp (-(η / ℓ ^ 2)))
    ∃ hK_reg : K_reg.PosDef,
      σ_n ^ 2 ≤ hK_reg.isHermitian.minEigenvalue ∧
      hK_reg.isHermitian.maxEigenvalue ≤ (s_ov : ℝ) * σ ^ 2 + C_tail + σ_n ^ 2 ∧
      TauCeti.conditionNumber K_reg ≤ ((s_ov : ℝ) * σ ^ 2 + C_tail + σ_n ^ 2) / σ_n ^ 2 := by
  classical
  refine conditionNumber_sle_nugget_le Z φ hσn fun a ↦ ?_
  let S : Finset (Fin (N + 1)) :=
    Finset.univ.filter fun b ↦ (overlapSupport (φ (Z a)) (φ (Z b))).Nonempty
  have hsum_split : ∑ b : Fin (N + 1), |rbfKernel σ ℓ (φ (Z a)) (φ (Z b))| =
      (∑ b ∈ S, rbfKernel σ ℓ (φ (Z a)) (φ (Z b))) +
        (∑ b ∈ Finset.univ \ S, rbfKernel σ ℓ (φ (Z a)) (φ (Z b))) := by
    have habs : ∀ b, |rbfKernel σ ℓ (φ (Z a)) (φ (Z b))| = rbfKernel σ ℓ (φ (Z a)) (φ (Z b)) :=
      fun b ↦ abs_of_nonneg (rbfKernel_nonneg _ _ _ _)
    simp_rw [habs]
    exact (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hS_le : ∑ b ∈ S, rbfKernel σ ℓ (φ (Z a)) (φ (Z b)) ≤ (s_ov : ℝ) * σ ^ 2 := by
    have hcard_S : S.card ≤ s_ov := by
      convert hov a
    calc ∑ b ∈ S, rbfKernel σ ℓ (φ (Z a)) (φ (Z b))
        ≤ ∑ _b ∈ S, σ ^ 2 := Finset.sum_le_sum fun b _ ↦ rbfKernel_le_sq _ _ _ _
      _ = (S.card : ℝ) * σ ^ 2 := by simp
      _ ≤ (s_ov : ℝ) * σ ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_S) (sq_nonneg σ)
  have htail_entry : ∀ b ∈ Finset.univ \ S,
      rbfKernel σ ℓ (φ (Z a)) (φ (Z b)) ≤ σ ^ 2 * Real.exp (-(η / ℓ ^ 2)) := by
    intro b hb
    have hnot : ¬ (overlapSupport (φ (Z a)) (φ (Z b))).Nonempty := by
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter] using hb
    have hdisj : Disjoint (activeSupport (φ (Z a))) (activeSupport (φ (Z b))) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← overlapSupport_def]
      exact Finset.not_nonempty_iff_eq_empty.mp hnot
    rw [rbfKernel_disjoint_support_factorization φ σ ℓ hdisj, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg σ)
    have hsum : 2 * η ≤ ‖φ (Z a)‖ ^ 2 + ‖φ (Z b)‖ ^ 2 := by linarith [hnorm a, hnorm b]
    have hden : 0 < 2 * ℓ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hℓ)
    have hdiv : η / ℓ ^ 2 ≤ (‖φ (Z a)‖ ^ 2 + ‖φ (Z b)‖ ^ 2) / (2 * ℓ ^ 2) := by
      calc η / ℓ ^ 2 = (2 * η) / (2 * ℓ ^ 2) := by field_simp
        _ ≤ (‖φ (Z a)‖ ^ 2 + ‖φ (Z b)‖ ^ 2) / (2 * ℓ ^ 2) :=
            div_le_div_of_nonneg_right hsum hden.le
    have hrew : -(‖φ (Z a)‖ ^ 2 / (2 * ℓ ^ 2)) + -(‖φ (Z b)‖ ^ 2 / (2 * ℓ ^ 2)) =
        -((‖φ (Z a)‖ ^ 2 + ‖φ (Z b)‖ ^ 2) / (2 * ℓ ^ 2)) := by ring
    rw [hrew]
    linarith
  have htail_le : ∑ b ∈ Finset.univ \ S, rbfKernel σ ℓ (φ (Z a)) (φ (Z b)) ≤
      (N + 1 : ℝ) * (σ ^ 2 * Real.exp (-(η / ℓ ^ 2))) := by
    calc ∑ b ∈ Finset.univ \ S, rbfKernel σ ℓ (φ (Z a)) (φ (Z b))
        ≤ ∑ _b ∈ Finset.univ \ S, (σ ^ 2 * Real.exp (-(η / ℓ ^ 2))) :=
          Finset.sum_le_sum htail_entry
      _ = ((Finset.univ \ S).card : ℝ) * (σ ^ 2 * Real.exp (-(η / ℓ ^ 2))) := by simp
      _ ≤ (N + 1 : ℝ) * (σ ^ 2 * Real.exp (-(η / ℓ ^ 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg σ) (Real.exp_pos _).le)
          have hcard : (Finset.univ \ S).card ≤ N + 1 :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin (N + 1))
          exact_mod_cast hcard
  rw [hsum_split]
  exact add_le_add hS_le htail_le

end ConditioningBounds

/-! ### Counterexamples for Theorems 4 and 7 -/

section Counterexamples

private lemma finTwo_unit_symm_spectral {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, c], ![c, 1]]
    ∃ hM : M.PosDef,
      hM.isHermitian.minEigenvalue = 1 - c ∧
      hM.isHermitian.maxEigenvalue = 1 + c ∧
      TauCeti.conditionNumber M = (1 + c) / (1 - c) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, c], ![c, 1]]
  have hsymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have htr : M.trace = 2 := by
    simp [M, Matrix.trace_fin_two]
    ring
  have hdet : M.det = 1 - c ^ 2 := by
    simp [M, Matrix.det_fin_two]
    ring
  have hM : M.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hsymm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by linarith, by rw [hdet]; nlinarith⟩
  have hdisc : M.trace ^ 2 - 4 * M.det = (2 * c) ^ 2 := by
    rw [htr, hdet]
    ring
  have hmin : hM.isHermitian.minEigenvalue = 1 - c := by
    have h1 := Matrix.minEigenvalue_fin_two_of_isSymm hsymm
    rw [hdisc, Real.sqrt_sq (by linarith), htr] at h1
    change (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue = 1 - c
    rw [h1]
    ring
  have hmax : hM.isHermitian.maxEigenvalue = 1 + c := by
    have h1 := Matrix.maxEigenvalue_fin_two_of_isSymm hsymm
    rw [hdisc, Real.sqrt_sq (by linarith), htr] at h1
    change (Matrix.isHermitian_iff_isSymm.mpr hsymm).maxEigenvalue = 1 + c
    rw [h1]
    ring
  have hcond : TauCeti.conditionNumber M = (1 + c) / (1 - c) := by
    rw [conditionNumber_posDef_eq_div hM, hmax, hmin]
  exact ⟨hM, hmin, hmax, hcond⟩

/-- **Counterexample — singular Gram matrix outside all landmark supports**:
on `(ℝ, |· - ·|)` with `m = 1`, `landmarks = ![0]`, `a = r = β = ![1]`, `σ = ℓ = 1`, and distinct
data points `Z = ![2, 3]` outside the landmark ball, every active support is empty (overlap `0`),
yet the Gram matrix `K` is all-ones (`K.det = 0`, `¬ IsUnit K`, `¬ K.PosDef`). -/
theorem counterexample_thm_stability_singular_outside_support :
    let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
    let landmarks : Fin 1 → ℝ := ![0]
    let a : Fin 1 → ℝ := ![1]
    let r : Fin 1 → ℝ := ![1]
    let β : Fin 1 → ℝ := ![1]
    let Z : Fin 2 → ℝ := ![2, 3]
    let φ := sleEmbedding d landmarks a r β
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ sleRbfKernel d landmarks a r β 1 1 (Z i) (Z j)
    Z 0 ≠ Z 1 ∧
      activeSupport (φ (Z 0)) = ∅ ∧
      activeSupport (φ (Z 1)) = ∅ ∧
      overlapL0Norm (φ (Z 0)) (φ (Z 1)) = 0 ∧
      K = Matrix.of (fun _ _ ↦ 1) ∧
      K.det = 0 ∧
      ¬ IsUnit K ∧
      ¬ K.PosDef := by
  dsimp only
  let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
  let landmarks : Fin 1 → ℝ := ![0]
  let a : Fin 1 → ℝ := ![1]
  let r : Fin 1 → ℝ := ![1]
  let β : Fin 1 → ℝ := ![1]
  let Z : Fin 2 → ℝ := ![2, 3]
  let φ := sleEmbedding d landmarks a r β
  let K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ sleRbfKernel d landmarks a r β 1 1 (Z i) (Z j)
  have hZ0 : φ (Z 0) = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    simp [φ, Z, d, landmarks, a, r, β, sleBump_of_le_abs]
  have hZ1 : φ (Z 1) = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    simp [φ, Z, d, landmarks, a, r, β, sleBump_of_le_abs]
  have hsupp0 : activeSupport (φ (Z 0)) = ∅ := by
    ext i
    rw [mem_activeSupport, hZ0]
    simp
  have hsupp1 : activeSupport (φ (Z 1)) = ∅ := by
    ext i
    rw [mem_activeSupport, hZ1]
    simp
  have hoverlap : overlapL0Norm (φ (Z 0)) (φ (Z 1)) = 0 := by
    rw [overlapL0Norm_def, overlapSupport_def, hsupp0, Finset.empty_inter, Finset.card_empty]
  have hK : K = Matrix.of (fun _ _ ↦ 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, sleRbfKernel_def, show sleEmbedding d landmarks a r β (Z 0) = 0 from hZ0,
        show sleEmbedding d landmarks a r β (Z 1) = 0 from hZ1]
  have hdet : K.det = 0 := by
    rw [hK, Matrix.det_fin_two]
    norm_num
  have hnotUnit : ¬ IsUnit K := fun hu ↦
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det K).mp hu)) hdet
  refine ⟨by norm_num [Z], hsupp0, hsupp1, hoverlap, hK, hdet, hnotUnit,
    fun hpd ↦ hnotUnit hpd.isUnit⟩

/-- **Counterexample — unbounded condition number on pairwise disjoint supports**:
even when every data point lies strictly inside a distinct landmark ball and active supports are
pairwise disjoint (overlap `0`) so the `2 × 2` SLE Gram matrix `K` is positive definite, the
condition number `TauCeti.conditionNumber K` is unbounded as points approach the boundary of their
landmark supports: for every `B : ℝ`, there exist `z₁ ≠ z₂` inside distinct supports with
`Disjoint (activeSupport (φ z₁)) (activeSupport (φ z₂))`, `K.PosDef`, and
`B < TauCeti.conditionNumber K`. -/
theorem counterexample_thm_stability_unbounded_cond_disjoint_support (B : ℝ) :
    let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
    let landmarks : Fin 2 → ℝ := ![0, 10]
    let a : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → ℝ := ![1, 1]
    let β : Fin 2 → ℝ := ![1, 1]
    let φ := sleEmbedding d landmarks a r β
    ∃ z₁ z₂ : ℝ,
      z₁ ≠ z₂ ∧
      d z₁ (landmarks 0) < r 0 ∧
      d z₂ (landmarks 1) < r 1 ∧
      Disjoint (activeSupport (φ z₁)) (activeSupport (φ z₂)) ∧
      overlapL0Norm (φ z₁) (φ z₂) = 0 ∧
      let Z : Fin 2 → ℝ := ![z₁, z₂]
      let K : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ sleRbfKernel d landmarks a r β 1 1 (Z i) (Z j)
      K.PosDef ∧ B < TauCeti.conditionNumber K := by
  dsimp only
  let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
  let landmarks : Fin 2 → ℝ := ![0, 10]
  let a : Fin 2 → ℝ := ![1, 1]
  let r : Fin 2 → ℝ := ![1, 1]
  let β : Fin 2 → ℝ := ![1, 1]
  let φ := sleEmbedding d landmarks a r β
  let M : ℝ := max B 1 + 1
  have hM2 : 2 ≤ M := by
    have : 1 ≤ max B 1 := le_max_right B 1
    linarith
  have hM1 : 1 < M := by linarith
  have hBM : B < M := by
    have : B ≤ max B 1 := le_max_left B 1
    linarith
  let t : ℝ := 1 - 1 / (2 * M)
  have ht0 : 0 < t := by
    have hinv : 1 / (2 * M) ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ 2 * M := by linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    linarith
  have ht1 : t < 1 := by
    have : 0 < 1 / (2 * M) := by positivity
    linarith
  let z₁ : ℝ := t
  let z₂ : ℝ := 10 + t
  have hne : z₁ ≠ z₂ := by dsimp only [z₁, z₂]; linarith
  have hd10 : d z₁ (landmarks 0) < r 0 := by
    simpa only [d, z₁, landmarks, r, Matrix.cons_val_zero, sub_zero, abs_of_pos ht0] using ht1
  have hd11 : 1 ≤ d z₁ (landmarks 1) := by
    have hrew : z₁ - 10 = -(10 - t) := by ring
    have hpos : 0 < 10 - t := by linarith
    simp only [d, z₁, landmarks, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hrew, abs_neg, abs_of_pos hpos]
    linarith
  have hd20 : 1 ≤ d z₂ (landmarks 0) := by
    have hpos : 0 < 10 + t := by linarith
    simp only [d, z₂, landmarks, Matrix.cons_val_zero, sub_zero, abs_of_pos hpos]
    linarith
  have hd21 : d z₂ (landmarks 1) < r 1 := by
    have hrew : z₂ - 10 = t := by dsimp only [z₂]; ring
    simp only [d, landmarks, r, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hrew, abs_of_pos ht0]
    exact ht1
  let δ : ℝ := sleBump 1 1 1 t
  have hδ_pos : 0 < δ := sleBump_pos_of_lt_of_nonneg t zero_lt_one ht0.le ht1
  have hφ10 : φ z₁ 0 = δ := by
    simp [φ, sleEmbedding_apply, a, r, β, d, z₁, landmarks, abs_of_pos ht0, δ]
  have hφ11 : φ z₁ 1 = 0 := by
    simp only [φ, sleEmbedding_apply, a, r, β, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact sleBump_of_le _ hd11
  have hφ20 : φ z₂ 0 = 0 := by
    simp only [φ, sleEmbedding_apply, a, r, β, Matrix.cons_val_zero]
    exact sleBump_of_le _ hd20
  have hφ21 : φ z₂ 1 = δ := by
    have hrew : z₂ - 10 = t := by dsimp only [z₂]; ring
    simp [φ, sleEmbedding_apply, a, r, β, d, landmarks, hrew, abs_of_pos ht0, δ]
  have hsupp1 : activeSupport (φ z₁) = {0} := by
    ext i
    fin_cases i <;> simp [mem_activeSupport, hφ10, hφ11, hδ_pos.ne']
  have hsupp2 : activeSupport (φ z₂) = {1} := by
    ext i
    fin_cases i <;> simp [mem_activeSupport, hφ20, hφ21, hδ_pos.ne']
  have hdisj : Disjoint (activeSupport (φ z₁)) (activeSupport (φ z₂)) := by
    rw [hsupp1, hsupp2]
    simp
  have hoverlap : overlapL0Norm (φ z₁) (φ z₂) = 0 := by
    rw [overlapL0Norm_def, overlapSupport_def, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
      Finset.card_empty]
  let Z : Fin 2 → ℝ := ![z₁, z₂]
  let K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ sleRbfKernel d landmarks a r β 1 1 (Z i) (Z j)
  let c : ℝ := Real.exp (-(δ ^ 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt_one : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hδ_pos))
  have hnorm_diff : ‖φ z₁ - φ z₂‖ ^ 2 = 2 * δ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (φ z₁ 0 - φ z₂ 0) ^ 2 + (φ z₁ 1 - φ z₂ 1) ^ 2 = 2 * δ ^ 2
    rw [hφ10, hφ20, hφ11, hφ21]
    ring
  have hK01 : K 0 1 = c := by
    simp only [K, Matrix.of_apply, Z, Matrix.cons_val_zero, Matrix.cons_val_one,
      sleRbfKernel_def, rbfKernel_def]
    change 1 ^ 2 * Real.exp (-(‖φ z₁ - φ z₂‖ ^ 2 / (2 * 1 ^ 2))) = c
    rw [hnorm_diff]
    norm_num [c]
  have hK10 : K 1 0 = c := by
    have hsym : K 1 0 = K 0 1 := by simp [K, sleRbfKernel_def, rbfKernel_symm]
    exact hsym.trans hK01
  have hKmat : K = Matrix.of ![![1, c], ![c, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · simp [K, sleRbfKernel_def]
    · exact hK01
    · exact hK10
    · simp [K, sleRbfKernel_def]
  obtain ⟨hK_pd, _, _, hcond⟩ := finTwo_unit_symm_spectral hc_pos.le hc_lt_one
  rw [← hKmat] at hK_pd hcond
  have h1t2 : 1 - t ^ 2 < 1 / M := by
    have h1t : 1 - t = 1 / (2 * M) := by dsimp only [t]; ring
    have hprod : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hprod, h1t]
    have hlt2 : 1 + t < 2 := by linarith
    have hmul : 1 / (2 * M) * (1 + t) < 1 / (2 * M) * 2 :=
      mul_lt_mul_of_pos_left hlt2 (by positivity)
    exact hmul.trans_eq (by field_simp)
  have hδ_le : δ ≤ 1 - t ^ 2 := by
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hexp_eq : δ = (Real.exp (t ^ 2 / (1 - t ^ 2)))⁻¹ := by
      dsimp only [δ]
      rw [sleBump_of_abs_lt t ht_abs, one_mul, div_one, ← Real.exp_neg]
      congr 1
      field_simp
      ring
    have hexp_ge : (1 - t ^ 2)⁻¹ ≤ Real.exp (t ^ 2 / (1 - t ^ 2)) := by
      have hadd := Real.add_one_le_exp (t ^ 2 / (1 - t ^ 2))
      have hid : t ^ 2 / (1 - t ^ 2) + 1 = (1 - t ^ 2)⁻¹ := by
        field_simp
        ring
      rwa [← hid]
    rw [hexp_eq]
    exact (inv_anti₀ (inv_pos.mpr hden_pos) hexp_ge).trans_eq (inv_inv _)
  have hδ_lt : δ < 1 / M := hδ_le.trans_lt h1t2
  have hδ2_lt : δ ^ 2 < 1 / M := by
    have hsq : δ ^ 2 < (1 / M) ^ 2 := sq_lt_sq' (by linarith) hδ_lt
    have hle : (1 / M) ^ 2 ≤ 1 / M := by
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    exact lt_of_lt_of_le hsq hle
  have h1c_lt : 1 - c < 1 / M := by
    have hadd := Real.add_one_le_exp (-(δ ^ 2))
    have hc_ge : 1 - δ ^ 2 ≤ c := by dsimp only [c]; linarith
    linarith
  have hcond_gt : M < TauCeti.conditionNumber K := by
    rw [hcond]
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt_one
    have hdiv1 : M < 1 / (1 - c) := by
      rw [lt_div_iff₀ h1c_pos]
      have hmul := mul_lt_mul_of_pos_left h1c_lt (by linarith : 0 < M)
      rwa [mul_one_div_cancel (by linarith : M ≠ 0)] at hmul
    have hdiv2 : 1 / (1 - c) < (1 + c) / (1 - c) :=
      div_lt_div_of_pos_right (by linarith) h1c_pos
    exact hdiv1.trans hdiv2
  exact ⟨z₁, z₂, hne, hd10, hd21, hdisj, hoverlap, hK_pd, hBM.trans hcond_gt⟩

/-- **Counterexample — `σ ^ 2` prefactor in disjoint-support factorization**:
for `σ = 2, ℓ = 1` and disjoint supports at `x = 0, x' = 10` (`m = 2`, `landmarks = ![0, 10]`,
`a = r = β = ![1, 1]`), `sleRbfKernel ... 2 1 0 10 = 4 * Real.exp (-1)` while
`k₀ 0 * k₀ 10 = Real.exp (-1)`. -/
theorem counterexample_thm_stability_proof_sigma_factor :
    let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
    let landmarks : Fin 2 → ℝ := ![0, 10]
    let a : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → ℝ := ![1, 1]
    let β : Fin 2 → ℝ := ![1, 1]
    let φ := sleEmbedding d landmarks a r β
    let k₀ : ℝ → ℝ := fun z ↦ Real.exp (-(‖φ z‖ ^ 2 / 2))
    Disjoint (activeSupport (φ 0)) (activeSupport (φ 10)) ∧
      sleRbfKernel d landmarks a r β 2 1 0 10 = 4 * Real.exp (-1) ∧
      k₀ 0 * k₀ 10 = Real.exp (-1) ∧
      sleRbfKernel d landmarks a r β 2 1 0 10 ≠ k₀ 0 * k₀ 10 := by
  dsimp only
  let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
  let landmarks : Fin 2 → ℝ := ![0, 10]
  let a : Fin 2 → ℝ := ![1, 1]
  let r : Fin 2 → ℝ := ![1, 1]
  let β : Fin 2 → ℝ := ![1, 1]
  let φ := sleEmbedding d landmarks a r β
  let k₀ : ℝ → ℝ := fun z ↦ Real.exp (-(‖φ z‖ ^ 2 / 2))
  have hφ00 : φ 0 0 = 1 := by
    simp [φ, sleEmbedding_apply, d, landmarks, a, r, β]
  have hφ01 : φ 0 1 = 0 := by
    simp only [φ, sleEmbedding_apply, a, r, β, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact sleBump_of_le_abs _ (by simp [d, landmarks])
  have hφ100 : φ 10 0 = 0 := by
    simp only [φ, sleEmbedding_apply, a, r, β, Matrix.cons_val_zero]
    exact sleBump_of_le_abs _ (by simp [d, landmarks])
  have hφ101 : φ 10 1 = 1 := by
    simp [φ, sleEmbedding_apply, d, landmarks, a, r, β]
  have hsupp0 : activeSupport (φ 0) = {0} := by
    ext i
    fin_cases i <;> simp [mem_activeSupport, hφ00, hφ01]
  have hsupp10 : activeSupport (φ 10) = {1} := by
    ext i
    fin_cases i <;> simp [mem_activeSupport, hφ100, hφ101]
  have hdisj : Disjoint (activeSupport (φ 0)) (activeSupport (φ 10)) := by
    rw [hsupp0, hsupp10]
    simp
  have hnorm0 : ‖φ 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change φ 0 0 ^ 2 + φ 0 1 ^ 2 = 1
    rw [hφ00, hφ01]
    norm_num
  have hnorm10 : ‖φ 10‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change φ 10 0 ^ 2 + φ 10 1 ^ 2 = 1
    rw [hφ100, hφ101]
    norm_num
  have hk0 : k₀ 0 * k₀ 10 = Real.exp (-1) := by
    dsimp only [k₀]
    rw [hnorm0, hnorm10, ← Real.exp_add]
    norm_num
  have hker : sleRbfKernel d landmarks a r β 2 1 0 10 = 4 * Real.exp (-1) := by
    have hfac := sleRbfKernel_disjoint_support_factorization d landmarks a r β 2 1 hdisj
    dsimp only at hfac
    rw [hfac, show 2 * (1 : ℝ) ^ 2 = 2 by norm_num, mul_assoc]
    change (2 : ℝ) ^ 2 * (k₀ 0 * k₀ 10) = 4 * Real.exp (-1)
    rw [hk0]
    norm_num
  refine ⟨hdisj, hker, hk0, ?_⟩
  rw [hker, hk0]
  have hexp : 0 < Real.exp (-1) := Real.exp_pos _
  linarith

/-- For any fixed amplitude `a`, shape `β`, and distance `d`, `sleBump a r β d → a` as `r → ∞`. -/
theorem tendsto_sleBump_atTop_const (a β d : ℝ) :
    Tendsto (fun r : ℝ ↦ sleBump a r β d) atTop (nhds a) := by
  have hdiv : Tendsto (fun r : ℝ ↦ d / r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun r : ℝ ↦ 1 - (d / r) ^ 2) atTop (nhds 1) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv.pow 2)
  have harg : Tendsto (fun r : ℝ ↦ -β / (1 - (d / r) ^ 2) + β) atTop (nhds 0) := by
    have hq : Tendsto (fun r : ℝ ↦ -β / (1 - (d / r) ^ 2)) atTop (nhds (-β / 1)) :=
      (tendsto_const_nhds (x := -β)).div hden one_ne_zero
    simpa only [div_one, neg_add_cancel] using hq.add (tendsto_const_nhds (x := β))
  have hexp_arg : Tendsto (fun r : ℝ ↦ Real.exp (-β / (1 - (d / r) ^ 2) + β)) atTop (nhds 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp harg
  have hexp : Tendsto (fun r : ℝ ↦ a * Real.exp (-β / (1 - (d / r) ^ 2) + β)) atTop (nhds a) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := a)).mul hexp_arg
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop |d|] with r hr
  exact (sleBump_of_abs_lt d hr).symm

/-- **Counterexample — constant limit as `r → ∞` with fixed `(a, β)`**:
for fixed `a = 1, β = 1` and `d = 1`, `sleBump 1 r 1 1 → 1` as `r → ∞` (the constant function `1`,
independent of `d`), rather than a non-trivial function of `d` separating points. -/
theorem counterexample_thm_reduce_fixed_beta_limit :
    Tendsto (fun r : ℝ ↦ sleBump 1 r 1 1) atTop (nhds 1) :=
  tendsto_sleBump_atTop_const 1 1 1

/-- Consequently, when `r → ∞` with fixed `a` and `β`, `sleStationaryRbfKernel` converges
pointwise to the constant kernel `σ ^ 2` for every pair `(x, x')` (failing to recover a
non-trivial stationary RBF kernel of `d(x, x')`). -/
theorem tendsto_sleRbfKernel_atTop_const {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a β σ ℓ : ℝ) (x x' : X) :
    Tendsto (fun r : ℝ ↦ sleStationaryRbfKernel d landmarks a r β σ ℓ x x') atTop
      (nhds (σ ^ 2)) := by
  have hcoord : ∀ i : Fin m,
      Tendsto (fun r : ℝ ↦
        (sleStationaryEmbedding d landmarks a r β x i -
          sleStationaryEmbedding d landmarks a r β x' i) ^ 2) atTop (nhds 0) := fun i ↦ by
    simp only [sleStationaryEmbedding_apply]
    have h1 := tendsto_sleBump_atTop_const a β (d x (landmarks i))
    have h2 := tendsto_sleBump_atTop_const a β (d x' (landmarks i))
    simpa only [sub_self, zero_pow two_ne_zero] using (h1.sub h2).pow 2
  have hnorm : Tendsto (fun r : ℝ ↦
      ‖sleStationaryEmbedding d landmarks a r β x -
        sleStationaryEmbedding d landmarks a r β x'‖ ^ 2) atTop (nhds 0) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    change Tendsto (fun r : ℝ ↦ ∑ i : Fin m,
        (sleStationaryEmbedding d landmarks a r β x i -
          sleStationaryEmbedding d landmarks a r β x' i) ^ 2) atTop (nhds 0)
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
  have harg : Tendsto (fun r : ℝ ↦
      -(‖sleStationaryEmbedding d landmarks a r β x -
        sleStationaryEmbedding d landmarks a r β x'‖ ^ 2 / (2 * ℓ ^ 2))) atTop (nhds 0) := by
    simpa only [zero_div, neg_zero] using (hnorm.div_const (2 * ℓ ^ 2)).neg
  have hexp_arg : Tendsto (fun r : ℝ ↦
      Real.exp (-(‖sleStationaryEmbedding d landmarks a r β x -
        sleStationaryEmbedding d landmarks a r β x'‖ ^ 2 / (2 * ℓ ^ 2)))) atTop (nhds 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp harg
  simpa only [sleStationaryRbfKernel_def, rbfKernel_def, mul_one] using
    (tendsto_const_nhds (x := σ ^ 2)).mul hexp_arg

/-- **Counterexample — conditionally negative definite `d` vs. `d^2`**:
on `ℝ × ℝ` with the `ℓ₁` metric `d₁ x y = |x.1 - y.1| + |x.2 - y.2|`:
(i) `d₁` is conditionally negative definite (`TauCeti.IsConditionallyNegDef d₁`),
(ii) its square `d₁²` is **not** conditionally negative definite (quadratic form `= 8 > 0` on
    `![(0, 0), (1, 1), (1, 0), (0, 1)]` with `c = ![1, 1, -1, -1]`), and
(iii) the stationary RBF kernel `exp (-d₁(x, y)² / (2 * √(5 / 2)²)) = exp (-d₁(x, y)² / 5)` is
    **not** positive semi-definite (`4 + 4 * exp (-4 / 5) - 8 * exp (-1 / 5) < 0`). -/
theorem counterexample_thm_reduce_l1_cnd_vs_sq :
    let d₁ : ℝ × ℝ → ℝ × ℝ → ℝ := fun x y ↦ |x.1 - y.1| + |x.2 - y.2|
    TauCeti.IsConditionallyNegDef d₁ ∧
      ¬ TauCeti.IsConditionallyNegDef (fun x y ↦ d₁ x y ^ 2) ∧
      ¬ Matrix.PosSemidef (fun x y ↦ Real.exp (-(d₁ x y ^ 2 / (2 * (Real.sqrt (5 / 2)) ^ 2)))) := by
  dsimp only
  let d₁ : ℝ × ℝ → ℝ × ℝ → ℝ := fun x y ↦ |x.1 - y.1| + |x.2 - y.2|
  have hcnd1d : TauCeti.IsConditionallyNegDef (fun u v : ℝ ↦ |u - v|) := by
    have h := TauCeti.isConditionallyNegDef_norm_sub_rpow (V := ℝ) (β := 1) zero_lt_one one_le_two
    exact h.congr fun u v ↦ by simp [Real.norm_eq_abs]
  have hcnd : TauCeti.IsConditionallyNegDef d₁ :=
    (hcnd1d.comp Prod.fst).add (hcnd1d.comp Prod.snd)
  let pts : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 1), (1, 0), (0, 1)]
  let c : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hcsum : ∑ i : Fin 4, c i = 0 := by
    simp only [Fin.sum_univ_four, c]
    norm_num
  have hnot_cnd_sq : ¬ TauCeti.IsConditionallyNegDef (fun x y ↦ d₁ x y ^ 2) := by
    intro hcnd_sq
    have hnonpos := hcnd_sq.fin_sum_nonpos pts hcsum
    have hval : ∑ i : Fin 4, ∑ j : Fin 4, c i * c j * d₁ (pts i) (pts j) ^ 2 = 8 := by
      simp only [Fin.sum_univ_four, pts, c, d₁]
      norm_num
    linarith
  have hnot_psd :
      ¬ Matrix.PosSemidef (fun x y ↦ Real.exp (-(d₁ x y ^ 2 / (2 * (Real.sqrt (5 / 2)) ^ 2)))) := by
    intro hpsd
    have hquad := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 pts c
    have hsqrt_sq : 2 * (Real.sqrt (5 / 2)) ^ 2 = 5 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    let u : ℝ := Real.exp (-(1 / 5))
    have hquad_eq :
        ∑ i : Fin 4, ∑ j : Fin 4,
          star (c i) * Real.exp (-(d₁ (pts i) (pts j) ^ 2 / (2 * (Real.sqrt (5 / 2)) ^ 2))) *
            c j =
          4 + 4 * u ^ 4 - 8 * u := by
      have hu4 : u ^ 4 = Real.exp (-(4 / 5)) := by
        dsimp only [u]
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      have hu1 : Real.exp (-(1 / 5 : ℝ)) = u := rfl
      simp only [Fin.sum_univ_four, star_trivial, pts, c, d₁, hsqrt_sq]
      norm_num
      rw [← hu4, hu1]
      ring
    have hu_lt_one : u < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hu_ge : (4 / 5 : ℝ) ≤ u := by
      have h := Real.add_one_le_exp (-(1 / 5 : ℝ))
      dsimp only [u]
      linarith
    have hpoly_pos : 0 < u ^ 3 + u ^ 2 + u - 1 := by
      have h3 : (4 / 5 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ge 3
      have h2 : (4 / 5 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu_ge 2
      linarith
    have hfac : 4 + 4 * u ^ 4 - 8 * u = 4 * (u - 1) * (u ^ 3 + u ^ 2 + u - 1) := by ring
    have hneg : 4 + 4 * u ^ 4 - 8 * u < 0 := by
      rw [hfac]
      nlinarith
    linarith
  exact ⟨hcnd, hnot_cnd_sq, hnot_psd⟩

end Counterexamples

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma two_point_sle_spectral {α : ℝ} (hα : α ≠ 0) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let L : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    let φ := sleEmbedding dist L ![α, α] ![1, 1] ![1, 1]
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ sleRbfKernel dist L ![α, α] ![1, 1] ![1, 1] 1 1 (L i) (L j)
    x₀ ≠ x₁ ∧ L 0 ≠ L 1 ∧
      l0Norm (φ (L 0)) = 1 ∧ l0Norm (φ (L 1)) = 1 ∧
      Disjoint (activeSupport (φ (L 0))) (activeSupport (φ (L 1))) ∧
      K.PosDef ∧
      TauCeti.conditionNumber K =
        (1 + Real.exp (-(α ^ 2))) / (1 - Real.exp (-(α ^ 2))) := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  set L : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  set φ := sleEmbedding dist L ![α, α] ![1, 1] ![1, 1]
  set K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ sleRbfKernel dist L ![α, α] ![1, 1] ![1, 1] 1 1 (L i) (L j)
  have hx_ne : x₀ ≠ x₁ := by
    intro h
    have h0 : x₀ 0 = x₁ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x₀, x₁] at h0
  have hdist01 : dist x₀ x₁ = 3 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    change Real.sqrt ((x₀ 0 - x₁ 0) ^ 2 + (x₀ 1 - x₁ 1) ^ 2) = 3
    norm_num [x₀, x₁]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist10 : dist x₁ x₀ = 3 := by rw [dist_comm, hdist01]
  have hφ00 : φ x₀ 0 = α := by simp [φ, sleEmbedding_apply, L]
  have hφ01 : φ x₀ 1 = 0 := by
    simp only [φ, sleEmbedding_apply, L, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact sleBump_of_le _ (by linarith [hdist01])
  have hφ10 : φ x₁ 0 = 0 := by
    simp only [φ, sleEmbedding_apply, L, Matrix.cons_val_zero]
    exact sleBump_of_le _ (by linarith [hdist10])
  have hφ11 : φ x₁ 1 = α := by simp [φ, sleEmbedding_apply, L]
  have hsupp0 : activeSupport (φ (L 0)) = {0} := by
    ext i
    fin_cases i <;> simp [L, mem_activeSupport, hφ00, hφ01, hα]
  have hsupp1 : activeSupport (φ (L 1)) = {1} := by
    ext i
    fin_cases i <;> simp [L, mem_activeSupport, hφ10, hφ11, hα]
  have hdisj : Disjoint (activeSupport (φ (L 0))) (activeSupport (φ (L 1))) := by
    rw [hsupp0, hsupp1]
    simp
  let c : ℝ := Real.exp (-(α ^ 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt_one : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_ne_zero hα))
  have hnorm_diff : ‖φ x₀ - φ x₁‖ ^ 2 = 2 * α ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (φ x₀ 0 - φ x₁ 0) ^ 2 + (φ x₀ 1 - φ x₁ 1) ^ 2 = 2 * α ^ 2
    rw [hφ00, hφ10, hφ01, hφ11]
    ring
  have hK01 : K 0 1 = c := by
    simp only [K, Matrix.of_apply, L, Matrix.cons_val_zero, Matrix.cons_val_one,
      sleRbfKernel_def, rbfKernel_def]
    change 1 ^ 2 * Real.exp (-(‖φ x₀ - φ x₁‖ ^ 2 / (2 * 1 ^ 2))) = c
    rw [hnorm_diff]
    simp [c]
  have hK10 : K 1 0 = c := by
    have hsym : K 1 0 = K 0 1 := by simp [K, sleRbfKernel_def, rbfKernel_symm]
    exact hsym.trans hK01
  have hKmat : K = Matrix.of ![![1, c], ![c, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · simp [K, sleRbfKernel_def]
    · exact hK01
    · exact hK10
    · simp [K, sleRbfKernel_def]
  obtain ⟨hK_pd, _, _, hcond⟩ := finTwo_unit_symm_spectral hc_pos.le hc_lt_one
  rw [← hKmat] at hK_pd hcond
  refine ⟨hx_ne, ?_, by rw [l0Norm_def, hsupp0, Finset.card_singleton],
    by rw [l0Norm_def, hsupp1, Finset.card_singleton], hdisj, hK_pd, hcond⟩
  simpa only [L, Matrix.cons_val_zero, Matrix.cons_val_one] using hx_ne

/-- **Concrete joint non-vacuity witness**: in `EuclideanSpace ℝ (Fin 2)` with landmarks
`x₀ = (0, 0)`, `x₁ = (3, 0)`, parameters `a = ![2, 2]`, `r = ![1, 1]`, `β = ![1, 1]`, `σ = 1`,
`ℓ = 1`, and data `z₀ = x₀`, `z₁ = x₁`, all standing assumptions hold simultaneously (`0 < a i`,
`0 < r i`, `0 < β i`, `x₀ ≠ x₁`, `z₀ ≠ z₁`, `l0Norm (φ z₀) = 1`, `l0Norm (φ z₁) = 1`, disjoint
active supports, `K.PosDef`, and `TauCeti.conditionNumber K ≤ 2`). -/
theorem witness_sle_joint_nonvacuity :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let landmarks : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    let a : Fin 2 → ℝ := ![2, 2]
    let r : Fin 2 → ℝ := ![1, 1]
    let β : Fin 2 → ℝ := ![1, 1]
    let φ := sleEmbedding dist landmarks a r β
    let Z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ sleRbfKernel dist landmarks a r β 1 1 (Z i) (Z j)
    (∀ i, 0 < a i) ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 < β i) ∧
      x₀ ≠ x₁ ∧ Z 0 ≠ Z 1 ∧
      l0Norm (φ (Z 0)) = 1 ∧ l0Norm (φ (Z 1)) = 1 ∧
      Disjoint (activeSupport (φ (Z 0))) (activeSupport (φ (Z 1))) ∧
      K.PosDef ∧ TauCeti.conditionNumber K ≤ 2 := by
  obtain ⟨hx_ne, hz_ne, hl00, hl01, hdisj, hK_pd, hcond⟩ :=
    two_point_sle_spectral (α := 2) (by norm_num)
  let c : ℝ := Real.exp (-4)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : c ≤ 1 / 5 := by
    have hadd := Real.add_one_le_exp (4 : ℝ)
    have hexp4 : (5 : ℝ) ≤ Real.exp 4 := by linarith
    dsimp only [c]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp4).trans_eq (by norm_num)
  have hcond_eq : (1 + Real.exp (-((2 : ℝ) ^ 2))) / (1 - Real.exp (-((2 : ℝ) ^ 2))) =
      (1 + c) / (1 - c) := by
    norm_num [c]
  have hcond_le : (1 + c) / (1 - c) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, hx_ne, hz_ne, hl00, hl01, hdisj, hK_pd,
    (hcond.trans hcond_eq).trans_le hcond_le⟩

/-- Unit-parameter specialization (`a = r = β = ![1, 1]`, `σ = ℓ = 1`) on the same two
`EuclideanSpace ℝ (Fin 2)` landmarks `x₀ = (0, 0)`, `x₁ = (3, 0)`, where
`κ₂(K) = (1 + exp (-1)) / (1 - exp (-1)) ≤ 3`. -/
theorem witness_sle_unit_params_nonvacuity :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let landmarks : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    let u : Fin 2 → ℝ := ![1, 1]
    let φ := sleEmbedding dist landmarks u u u
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ sleRbfKernel dist landmarks u u u 1 1 (landmarks i) (landmarks j)
    l0Norm (φ (landmarks 0)) = 1 ∧ l0Norm (φ (landmarks 1)) = 1 ∧
      Disjoint (activeSupport (φ (landmarks 0))) (activeSupport (φ (landmarks 1))) ∧
      K.PosDef ∧ TauCeti.conditionNumber K ≤ 3 := by
  obtain ⟨_, _, hl00, hl01, hdisj, hK_pd, hcond⟩ :=
    two_point_sle_spectral (α := 1) one_ne_zero
  let c : ℝ := Real.exp (-1)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : c ≤ 1 / 2 := by
    have hadd := Real.add_one_le_exp (1 : ℝ)
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith
    dsimp only [c]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp1).trans_eq (by norm_num)
  have hcond_eq : (1 + Real.exp (-((1 : ℝ) ^ 2))) / (1 - Real.exp (-((1 : ℝ) ^ 2))) =
      (1 + c) / (1 - c) := by
    norm_num [c]
  have hcond_le : (1 + c) / (1 - c) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨hl00, hl01, hdisj, hK_pd, (hcond.trans hcond_eq).trans_le hcond_le⟩

/-- **Joint non-vacuity witness for `conditionNumber_sle_clustered_le`**:
two clusters of size `2` on `(ℝ, |· - ·|)` with `4` landmarks `![0, 2, 10, 12]`,
`r = ![1, 1, 1, 1]`, `a = ![3, 3, 3, 3]`, `β = ![1, 1, 1, 1]`, `σ = 1`, `ℓ = 1`, and dataset
`Z (i, c)` given by `![0, 2]` (cluster `0`) and `![10, 12]` (cluster `1`) satisfy all hypotheses
of `conditionNumber_sle_clustered_le_of_card` with `η = 9`, `μ_min = 9 / 10`, and
`(2 * 2 : ℝ) * Real.exp (-9) < 9 / 10`, yielding `K.PosDef` and `TauCeti.conditionNumber K ≤ 6`. -/
theorem witness_sle_clustered_nonvacuity :
    let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
    let landmarks : Fin 4 → ℝ := ![0, 2, 10, 12]
    let a : Fin 4 → ℝ := ![3, 3, 3, 3]
    let r : Fin 4 → ℝ := ![1, 1, 1, 1]
    let β : Fin 4 → ℝ := ![1, 1, 1, 1]
    let Z : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then ![0, 2] p.1 else ![10, 12] p.1
    let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun p q ↦ sleRbfKernel d landmarks a r β 1 1 (Z p) (Z q)
    K.PosDef ∧ TauCeti.conditionNumber K ≤ 6 := by
  dsimp only
  let d : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
  let landmarks : Fin 4 → ℝ := ![0, 2, 10, 12]
  let a : Fin 4 → ℝ := ![3, 3, 3, 3]
  let r : Fin 4 → ℝ := ![1, 1, 1, 1]
  let β : Fin 4 → ℝ := ![1, 1, 1, 1]
  let φ := sleEmbedding d landmarks a r β
  let Z : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then ![0, 2] p.1 else ![10, 12] p.1
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun c ↦ Matrix.of fun i j ↦ sleRbfKernel d landmarks a r β 1 1 (Z (i, c)) (Z (j, c))
  have hval00 : φ (Z (0, 0)) = WithLp.toLp 2 ![3, 0, 0, 0] := by
    apply WithLp.ofLp_injective 2
    ext l
    fin_cases l
    · simp [φ, Z, d, landmarks, a, r, β]
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
  have hval10 : φ (Z (1, 0)) = WithLp.toLp 2 ![0, 3, 0, 0] := by
    apply WithLp.ofLp_injective 2
    ext l
    fin_cases l
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp [φ, Z, d, landmarks, a, r, β]
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
  have hval01 : φ (Z (0, 1)) = WithLp.toLp 2 ![0, 0, 3, 0] := by
    apply WithLp.ofLp_injective 2
    ext l
    fin_cases l
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp [φ, Z, d, landmarks, a, r, β]
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
  have hval11 : φ (Z (1, 1)) = WithLp.toLp 2 ![0, 0, 0, 3] := by
    apply WithLp.ofLp_injective 2
    ext l
    fin_cases l
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp only [φ, Z, d, landmarks, a, r, β, sleEmbedding_apply]
      exact sleBump_of_le_abs _ (by norm_num)
    · simp [φ, Z, d, landmarks, a, r, β]
  have hsupp_c0 : ∀ i : Fin 2, activeSupport (φ (Z (i, 0))) ⊆ {0, 1} := by
    intro i l hl
    fin_cases i <;> fin_cases l <;> simp_all [mem_activeSupport]
  have hsupp_c1 : ∀ j : Fin 2, activeSupport (φ (Z (j, 1))) ⊆ {2, 3} := by
    intro j l hl
    fin_cases j <;> fin_cases l <;> simp_all [mem_activeSupport]
  have hdisj : ∀ (c c' : Fin 2) (i j : Fin 2), c ≠ c' →
      Disjoint (activeSupport (φ (Z (i, c)))) (activeSupport (φ (Z (j, c')))) := by
    intro c c' i j hne
    fin_cases c <;> fin_cases c'
    · exact (hne rfl).elim
    · exact Finset.disjoint_of_subset_left (hsupp_c0 i)
        (Finset.disjoint_of_subset_right (hsupp_c1 j) (by decide))
    · exact Finset.disjoint_of_subset_left (hsupp_c1 i)
        (Finset.disjoint_of_subset_right (hsupp_c0 j) (by decide))
    · exact (hne rfl).elim
  have hnorm : ∀ p : Fin 2 × Fin 2, (9 : ℝ) ≤ ‖φ (Z p)‖ ^ 2 := by
    rintro ⟨i, c⟩
    fin_cases i <;> fin_cases c <;> dsimp <;>
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    · rw [hval00]; norm_num
    · rw [hval01]; norm_num
    · rw [hval10]; norm_num
    · rw [hval11]; norm_num
  let e9 : ℝ := Real.exp (-9)
  have he9_pos : 0 < e9 := Real.exp_pos _
  have he9_le : e9 ≤ 1 / 10 := by
    have hadd := Real.add_one_le_exp (9 : ℝ)
    have hexp9 : (10 : ℝ) ≤ Real.exp 9 := by linarith
    dsimp only [e9]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp9).trans_eq (by norm_num)
  have hdiff : ∀ (c p q : Fin 2), p ≠ q → ‖φ (Z (p, c)) - φ (Z (q, c))‖ ^ 2 = 18 := by
    intro c p q hpq
    fin_cases c <;> fin_cases p <;> fin_cases q <;> (try exact (hpq rfl).elim) <;>
      dsimp <;> rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    · rw [hval00, hval10]; norm_num
    · rw [hval10, hval00]; norm_num
    · rw [hval01, hval11]; norm_num
    · rw [hval11, hval01]; norm_num
  have hBmat : ∀ c : Fin 2, B c = Matrix.of ![![1, e9], ![e9, 1]] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · simp [B, sleRbfKernel_def]
    · simp only [B, Matrix.of_apply, sleRbfKernel_def, rbfKernel_def]
      change 1 ^ 2 * Real.exp (-(‖φ (Z (0, c)) - φ (Z (1, c))‖ ^ 2 / (2 * 1 ^ 2))) = e9
      rw [hdiff c 0 1 (by decide)]
      norm_num [e9]
    · simp only [B, Matrix.of_apply, sleRbfKernel_def, rbfKernel_def]
      change 1 ^ 2 * Real.exp (-(‖φ (Z (1, c)) - φ (Z (0, c))‖ ^ 2 / (2 * 1 ^ 2))) = e9
      rw [hdiff c 1 0 (by decide)]
      norm_num [e9]
    · simp [B, sleRbfKernel_def]
  obtain ⟨hM_pd, hM_min, _, _⟩ := finTwo_unit_symm_spectral he9_pos.le (by linarith)
  have hB_pd : ∀ c : Fin 2, (B c).PosDef := fun c ↦ (hBmat c).symm ▸ hM_pd
  have hμ_min : ∀ c : Fin 2, (9 / 10 : ℝ) ≤ (hB_pd c).isHermitian.minEigenvalue := by
    intro c
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr (hBmat c) (hB_pd c).isHermitian
      hM_pd.isHermitian
    rw [hcongr, hM_min]
    linarith
  have hgap : (2 : ℝ) * (2 : ℝ) * ((1 : ℝ) ^ 2 * Real.exp (-((9 : ℝ) / (1 : ℝ) ^ 2))) < 9 / 10 := by
    have hrew :
        (2 : ℝ) * (2 : ℝ) * ((1 : ℝ) ^ 2 * Real.exp (-((9 : ℝ) / (1 : ℝ) ^ 2))) = 4 * e9 := by
      norm_num [e9]
    rw [hrew]
    linarith
  obtain ⟨hK_pd, hcond⟩ := conditionNumber_sle_clustered_le_of_card d landmarks a r β one_ne_zero
    Z hdisj hnorm hB_pd (by norm_num) hμ_min hgap
  refine ⟨hK_pd, hcond.trans ?_⟩
  have hε_le : (1 : ℝ) ^ 2 * Real.exp (-((9 : ℝ) / (1 : ℝ) ^ 2)) ≤ 1 / 10 := by
    simpa only [one_pow, one_mul, div_one] using he9_le
  have hε_pos : 0 < (1 : ℝ) ^ 2 * Real.exp (-((9 : ℝ) / (1 : ℝ) ^ 2)) := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Witnesses

end Papers.arxiv_2609_19083
