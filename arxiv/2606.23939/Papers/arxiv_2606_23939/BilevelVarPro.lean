module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zangrando, Sara Venturini,
   Francesco Rinaldi, Francesco Tudisco, "Constrained Variable Projection for Structured
   Problems", arXiv:2606.23939, https://arxiv.org/abs/2606.23939. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23939.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bilevel Variable Projection, Hypergradients, and Algebraic Examples (`arXiv:2606.23939`)

This module formalizes the foundational bilevel variable-projection theory and algebraic
examples of Zangrando, Venturini, Rinaldi, and Tudisco, *Constrained Variable Projection for
Structured Problems* (`arXiv:2606.23939`):

- **Section 3.2 (General bilevel problem formulation)**: equivalence of Tikhonov-regularized
  and row-stacked augmented objectives (`augObj_eq_jointObj`), positive definiteness and
  eigenvalue lower bounds of the augmented normal matrix (`normalMatrix_augMatrix_posDef`,
  `eigenvalues_normalMatrix_augMatrix_ge`), full-column-rank characterization
  (`normalMatrix_posDef_iff_injective`, `fullColumnRank_of_normalMatrix_posDef`), Moore–Penrose
  pseudoinverse identification (`fullColRankPinv_isMoorePenrose`), uniqueness of the lower-level
  minimizer (`lowerSol_isUniqueMin`), orthogonal range projector properties
  (`rangeProj_properties`), and bilevel-to-single-level reduction (`bilevel_varpro_equiv`).
- **Section 3.3 (Reduced gradient and hypergradient formulas)**: orthogonal residual
  decomposition (`reducedUpper_residual_decomp`), chain rule (`hasGradientAt_reduced_chainRule`),
  implicit differentiation of the lower-level solution (`implicit_deriv_lowerSol`), hypergradient
  formula (`hasGradientAt_reducedUpperObj_hypergradient`), vanishing coupling term in the
  symmetric VarPro case (`coupling_residual_eq_zero_of_eq`,
  `hasGradientAt_reducedUpperObj_symmetric`), and vector–Jacobian product representation
  (`hessian_vjp_eq_gradient_inner`).
- **Section 6 (Examples 2 and 3)**: closed-form lower-level solution for regularized dictionary
  learning (`dictLearning_lowerSol_isUniqueMin`) and scaling invariance of noiseless blind
  deconvolution (`blindDeconv_scale_invariance`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2606_23939

open scoped InnerProductSpace Matrix MatrixOrder

public section

/-! ### Auxiliary linear-algebraic identities -/

private lemma toEuclideanLin_ofLp {ι N : Type*}
    [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) :
    (M.toEuclideanLin w).ofLp = M *ᵥ w.ofLp := by
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_apply_coord {ι N : Type*}
    [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) (i : ι) :
    (M.toEuclideanLin w).ofLp i = ∑ j : N, M i j * w.ofLp j := by
  rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply {l m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (w : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := by
  ext i
  simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {N : Type*} [Fintype N] [DecidableEq N]
    (w : EuclideanSpace ℝ N) :
    (1 : Matrix N N ℝ).toEuclideanLin w = w := by
  ext i
  simp

private lemma inner_toEuclideanLin_eq_transpose {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin w, v⟫_ℝ = ⟪w, Mᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin_ofLp]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inner_normalMatrix_toEuclideanLin {ι N : Type*}
    [Fintype ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) :
    ⟪w, (normalMatrix M).toEuclideanLin w⟫_ℝ = ‖M.toEuclideanLin w‖ ^ 2 := by
  classical
  rw [normalMatrix_def, toEuclideanLin_mul_apply, ← inner_toEuclideanLin_eq_transpose,
    real_inner_self_eq_norm_sq]

private lemma toEuclideanLin_eq_zero_iff_norm_sq {ι N : Type*}
    [Fintype ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) :
    M.toEuclideanLin w = 0 ↔ ‖M.toEuclideanLin w‖ ^ 2 = 0 := by
  simp

/-! ### Section 3.2: General bilevel problem formulation -/

/-- The row-stacked augmented least-squares objective coincides with the joint
Tikhonov-regularized objective whenever $\lambda \ge 0$. -/
theorem augObj_eq_jointObj {p d N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin d) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin N) (Fin N) ℝ) (R : EuclideanSpace ℝ (Fin p) → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    augObj M y Ω R lam mu w θ = jointObj M y Ω R lam mu w θ := by
  rw [augObj_def, jointObj_def]
  have hnorm :
      ‖(augMatrix (M θ) Ω lam).toEuclideanLin w - augTarget (N := N) (y θ)‖ ^ 2 =
        ‖(M θ).toEuclideanLin w - y θ‖ ^ 2 + lam * ‖Ω.toEuclideanLin w‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [toEuclideanLin_apply_coord, augMatrix_inl, augTarget_inl]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmul :
          ((augMatrix (M θ) Ω lam).toEuclideanLin w).ofLp (Sum.inr r) -
            (augTarget (N := N) (y θ)).ofLp (Sum.inr r) =
          Real.sqrt lam * ((Ω.toEuclideanLin w).ofLp r) := by
        simp [toEuclideanLin_apply_coord, augMatrix_inr, augTarget_inr, Finset.mul_sum, mul_assoc]
      rw [hmul, mul_pow, Real.sq_sqrt hlam]
  rw [hnorm]
  ring

/-- The normal matrix of the row-stacked augmented matrix $M_\lambda$ equals
$M^\top M + \lambda \Omega^\top \Omega$ for every $\lambda \ge 0$. -/
theorem normalMatrix_augMatrix_eq {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    normalMatrix (augMatrix M Ω lam) = Mᵀ * M + lam • (Ωᵀ * Ω) := by
  ext i j
  simp only [normalMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, augMatrix_inl, augMatrix_inr,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc
    Real.sqrt lam * Ω r i * (Real.sqrt lam * Ω r j)
        = (Real.sqrt lam * Real.sqrt lam) * (Ω r i * Ω r j) := by ring
    _ = lam * (Ω r i * Ω r j) := by rw [Real.mul_self_sqrt hlam]

/-- The normal matrix of `augMatrix M Ω lam` equals `qMatrix M Ω lam` for $\lambda \ge 0$. -/
theorem normalMatrix_augMatrix_eq_qMatrix {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    normalMatrix (augMatrix M Ω lam) = qMatrix M Ω lam := by
  rw [normalMatrix_augMatrix_eq M Ω hlam, qMatrix_def]

/-- The normal matrix $M^\top M$ is positive definite if and only if the Euclidean linear map
induced by $M$ is injective. -/
theorem normalMatrix_posDef_iff_injective {ι N : Type*}
    [Fintype ι] [Fintype N] [DecidableEq N] (M : Matrix ι N ℝ) :
    (normalMatrix M).PosDef ↔ Function.Injective M.toEuclideanLin := by
  have hHerm : (normalMatrix M).IsHermitian := by
    rw [normalMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hPD⟩
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hne
    have hof_ne : w.ofLp ≠ 0 := by
      intro h
      exact hne (WithLp.ofLp_injective 2 h)
    have hpos : 0 < ⟪w, (normalMatrix M).toEuclideanLin w⟫_ℝ := by
      have h1 := hPD hof_ne
      rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct_comm]
      simpa using h1
    rw [inner_normalMatrix_toEuclideanLin, hw, norm_zero, zero_pow two_ne_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hinj
    refine ⟨hHerm, fun {x} hx ↦ ?_⟩
    set w : EuclideanSpace ℝ N := WithLp.toLp 2 x
    have hw_ne : w ≠ 0 := by
      intro h
      exact hx (by simpa [w] using congrArg WithLp.ofLp h)
    have hMw_ne : M.toEuclideanLin w ≠ 0 := fun h ↦ hw_ne (hinj (h.trans (map_zero _).symm))
    have hpos : 0 < ‖M.toEuclideanLin w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hMw_ne)
    rw [← inner_normalMatrix_toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct,
      toEuclideanLin_ofLp, dotProduct_comm] at hpos
    simpa [w] using hpos

/-- A matrix whose normal matrix $M^\top M$ is positive definite has full column rank. -/
theorem fullColumnRank_of_normalMatrix_posDef {ι N : Type*}
    [Fintype ι] [Fintype N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) :
    M.rank = Fintype.card N := by
  classical
  have hinj : Function.Injective M.toEuclideanLin :=
    (normalMatrix_posDef_iff_injective M).mp hpos
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace]

/-- The regularized normal matrix $Q(M) = M^\top M + \lambda \Omega^\top \Omega$ is positive
definite whenever $\lambda > 0$ and $\Omega \in \mathrm{GL}(\mathbb{R}^N)$. -/
theorem qMatrix_posDef {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 < lam) (hΩ : IsUnit Ω.det) :
    (qMatrix M Ω lam).PosDef := by
  have hM_psd : (Mᵀ * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hΩ_inj : Function.Injective Ω.toEuclideanLin := by
    intro x y hxy
    have hvec : Ω *ᵥ x.ofLp = Ω *ᵥ y.ofLp := by
      simpa [toEuclideanLin_ofLp] using congrArg WithLp.ofLp hxy
    have hmul := congrArg (Ω⁻¹ *ᵥ ·) hvec
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΩ, Matrix.one_mulVec] at hmul
    exact WithLp.ofLp_injective 2 hmul
  have hΩ_pd : (Ωᵀ * Ω).PosDef := by
    rw [← normalMatrix_def]
    exact (normalMatrix_posDef_iff_injective Ω).mpr hΩ_inj
  rw [qMatrix_def]
  exact (hΩ_pd.smul hlam).posSemidef_add hM_psd

/-- The augmented normal matrix $M_\lambda^\top M_\lambda$ is positive definite whenever
$\lambda > 0$ and $\Omega \in \mathrm{GL}(\mathbb{R}^N)$. -/
theorem normalMatrix_augMatrix_posDef {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 < lam) (hΩ : IsUnit Ω.det) :
    (normalMatrix (augMatrix M Ω lam)).PosDef := by
  rw [normalMatrix_augMatrix_eq_qMatrix M Ω hlam.le]
  exact qMatrix_posDef M Ω hlam hΩ

/-- Quadratic-form lower bound $w^\top M_\lambda^\top M_\lambda w \ge \lambda \|\Omega w\|^2$
for $\lambda \ge 0$. -/
theorem quadForm_normalMatrix_augMatrix_ge {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ (Fin N)) :
    lam * ‖Ω.toEuclideanLin w‖ ^ 2 ≤
      ⟪w, (normalMatrix (augMatrix M Ω lam)).toEuclideanLin w⟫_ℝ := by
  rw [normalMatrix_augMatrix_eq M Ω hlam, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right,
    ← normalMatrix_def M, ← normalMatrix_def Ω,
    inner_normalMatrix_toEuclideanLin, inner_normalMatrix_toEuclideanLin]
  linarith [sq_nonneg ‖M.toEuclideanLin w‖]

/-- Every eigenvalue of $M_\lambda^\top M_\lambda$ is bounded below by $\lambda$ times the
smallest eigenvalue of $\Omega^\top \Omega$. -/
theorem eigenvalues_normalMatrix_augMatrix_ge {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hQ : (normalMatrix (augMatrix M Ω lam)).IsHermitian)
    (hΩ : (Ωᵀ * Ω).IsHermitian) (i : Fin N) :
    lam * (⨅ j, hΩ.eigenvalues j) ≤ hQ.eigenvalues i := by
  have : Nonempty (Fin N) := ⟨i⟩
  let v : EuclideanSpace ℝ (Fin N) := hQ.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 i
  have hQ_eig : hQ.eigenvalues i = ⟪v, (normalMatrix (augMatrix M Ω lam)).toEuclideanLin v⟫_ℝ := by
    rw [hQ.eigenvalues_eq i, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp,
      dotProduct_comm]
    simp [v]
  have hquad : lam * ⟪v, (Ωᵀ * Ω).toEuclideanLin v⟫_ℝ ≤ hQ.eigenvalues i := by
    rw [hQ_eig, ← normalMatrix_def Ω, inner_normalMatrix_toEuclideanLin]
    exact quadForm_normalMatrix_augMatrix_ge M Ω hlam v
  have hray : ⨅ j, hΩ.eigenvalues j ≤ ⟪v, (Ωᵀ * Ω).toEuclideanLin v⟫_ℝ := by
    have hv_sum : v = ∑ j, ⟪hΩ.eigenvectorBasis j, v⟫_ℝ • hΩ.eigenvectorBasis j :=
      (hΩ.eigenvectorBasis.sum_repr' v).symm
    have hAv : (Ωᵀ * Ω).toEuclideanLin v =
        ∑ j, (hΩ.eigenvalues j * ⟪hΩ.eigenvectorBasis j, v⟫_ℝ) • hΩ.eigenvectorBasis j := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heig_j : (Ωᵀ * Ω).toEuclideanLin (hΩ.eigenvectorBasis j) =
          hΩ.eigenvalues j • hΩ.eigenvectorBasis j := by
        ext k
        have hmv := congrFun (hΩ.mulVec_eigenvectorBasis j) k
        simpa [toEuclideanLin_ofLp] using hmv
      rw [map_smul, heig_j, mul_comm, mul_smul]
    have hinner :
        ⟪v, (Ωᵀ * Ω).toEuclideanLin v⟫_ℝ =
          ∑ j, hΩ.eigenvalues j * ⟪hΩ.eigenvectorBasis j, v⟫_ℝ ^ 2 := by
      rw [hAv, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, real_inner_comm v (hΩ.eigenvectorBasis j)]
      ring
    have hsum_sq : ∑ j, ⟪hΩ.eigenvectorBasis j, v⟫_ℝ ^ 2 = 1 := by
      have hparseval := hΩ.eigenvectorBasis.sum_sq_norm_inner_right v
      simpa [hv_norm, Real.norm_eq_abs, sq_abs] using hparseval
    rw [hinner]
    calc
      ⨅ j, hΩ.eigenvalues j = (⨅ j, hΩ.eigenvalues j) * ∑ j, ⟪hΩ.eigenvectorBasis j, v⟫_ℝ ^ 2 := by
        rw [hsum_sq, mul_one]
      _ = ∑ j, (⨅ k, hΩ.eigenvalues k) * ⟪hΩ.eigenvectorBasis j, v⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ j, hΩ.eigenvalues j * ⟪hΩ.eigenvectorBasis j, v⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (ciInf_le (Set.finite_range _).bddBelow j) (sq_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left hray hlam) hquad

/-- Positivity of the lower bound $\lambda \lambda_{\min}(\Omega^\top \Omega)$ when $\lambda > 0$,
$\Omega \in \mathrm{GL}(\mathbb{R}^N)$, and $N > 0$. -/
theorem mul_inf_eigenvalues_pos {N : ℕ} [Nonempty (Fin N)] (Ω : Matrix (Fin N) (Fin N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (hΩ : IsUnit Ω.det) (hHerm : (Ωᵀ * Ω).IsHermitian) :
    0 < lam * (⨅ j, hHerm.eigenvalues j) := by
  have hΩ_pd : (Ωᵀ * Ω).PosDef := by
    have h := qMatrix_posDef (0 : Matrix (Fin 0) (Fin N) ℝ) Ω one_pos hΩ
    simpa [qMatrix_def] using h
  refine mul_pos hlam ?_
  obtain ⟨j₀, hj₀⟩ :=
    Finset.exists_min_image Finset.univ hHerm.eigenvalues Finset.univ_nonempty
  have hle : hHerm.eigenvalues j₀ ≤ ⨅ j, hHerm.eigenvalues j :=
    le_ciInf fun j ↦ hj₀.2 j (Finset.mem_univ j)
  exact lt_of_lt_of_le (hΩ_pd.eigenvalues_pos j₀) hle

/-- If $M^\top M$ is positive definite, then its determinant is a unit. -/
theorem normalMatrix_isUnit_det {ι N : Type*}
    [Fintype ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) :
    IsUnit (normalMatrix M).det :=
  isUnit_iff_ne_zero.mpr hpos.det_pos.ne'

/-- Left-inverse identity $M^+ M = I$ for full-column-rank matrices. -/
theorem fullColRankPinv_mul_self {ι N : Type*}
    [Fintype ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) :
    fullColRankPinv M * M = 1 := by
  rw [fullColRankPinv_def, Matrix.mul_assoc, ← normalMatrix_def]
  exact Matrix.nonsing_inv_mul (normalMatrix M) (normalMatrix_isUnit_det hpos)

/-- First-order normal equations $M^\top (M \widehat w - y) = 0$ for $\widehat w = M^+ y$. -/
theorem normal_eq_lowerSol {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) (y : EuclideanSpace ℝ ι) :
    Mᵀ.toEuclideanLin (M.toEuclideanLin (lowerSol M y) - y) = 0 := by
  rw [lowerSol_def, map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    fullColRankPinv_def, ← Matrix.mul_assoc, ← normalMatrix_def,
    Matrix.mul_nonsing_inv (normalMatrix M) (normalMatrix_isUnit_det hpos),
    Matrix.one_mul, sub_self]

/-- For full-column-rank $M$, the closed-form pseudoinverse $(M^\top M)^{-1} M^\top$ is the
Moore–Penrose pseudoinverse of `M.toEuclideanLin`. -/
theorem fullColRankPinv_isMoorePenrose {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) :
    LinearMap.IsMoorePenroseInverse M.toEuclideanLin (fullColRankPinv M).toEuclideanLin := by
  have hleft : fullColRankPinv M * M = 1 := fullColRankPinv_mul_self hpos
  have hQ_trans : (normalMatrix M)ᵀ = normalMatrix M := by
    simp [normalMatrix_def, Matrix.transpose_mul]
  have hQinv_trans : ((normalMatrix M)⁻¹)ᵀ = (normalMatrix M)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hQ_trans]
  refine Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose ?_ ?_ ?_ ?_
  · rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  · rw [hleft, Matrix.one_mul]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, fullColRankPinv_def,
      ← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← normalMatrix_def, hQinv_trans, Matrix.mul_assoc]
  · rw [hleft]
    exact Matrix.isHermitian_one

/-- For full-column-rank $M$, `(fullColRankPinv M).toEuclideanLin` coincides with
`M.toEuclideanLin.moorePenroseInverse`. -/
theorem fullColRankPinv_toEuclideanLin_eq_moorePenroseInverse {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) :
    (fullColRankPinv M).toEuclideanLin = M.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse M.toEuclideanLin).mp
    (fullColRankPinv_isMoorePenrose hpos)

/-- For full-column-rank $M$, the closed-form lower-level solution equals the Moore–Penrose
pseudoinverse applied to $y$. -/
theorem lowerSol_eq_moorePenroseInverse {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) (y : EuclideanSpace ℝ ι) :
    lowerSol M y = M.toEuclideanLin.moorePenroseInverse y := by
  rw [lowerSol_def, fullColRankPinv_toEuclideanLin_eq_moorePenroseInverse hpos]

/-- Exact Pythagorean decomposition of the least-squares residual around $\widehat w = M^+ y$:
$\|M w - y\|^2 = \|M(w - \widehat w)\|^2 + \|M \widehat w - y\|^2$. -/
theorem residual_norm_sq_pythagoras {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) (y : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ N) :
    ‖M.toEuclideanLin w - y‖ ^ 2 =
      ‖M.toEuclideanLin (w - lowerSol M y)‖ ^ 2 + ‖M.toEuclideanLin (lowerSol M y) - y‖ ^ 2 := by
  have hsplit : M.toEuclideanLin w - y =
      M.toEuclideanLin (w - lowerSol M y) + (M.toEuclideanLin (lowerSol M y) - y) := by
    rw [map_sub]
    abel
  have horth :
      ⟪M.toEuclideanLin (w - lowerSol M y), M.toEuclideanLin (lowerSol M y) - y⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_eq_transpose, normal_eq_lowerSol hpos y, inner_zero_right]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Characterization of global minimizers of the full-column-rank least-squares objective. -/
theorem isMinOn_leastSquares_iff {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) (y : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ N) :
    IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖M.toEuclideanLin z - y‖ ^ 2) Set.univ w ↔
      w = lowerSol M y := by
  constructor
  · intro hmin
    have hle : (1 / 2 : ℝ) * ‖M.toEuclideanLin w - y‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖M.toEuclideanLin (lowerSol M y) - y‖ ^ 2 :=
      hmin (Set.mem_univ (lowerSol M y))
    have hpyth := residual_norm_sq_pythagoras hpos y w
    have hnorm0 : ‖M.toEuclideanLin (w - lowerSol M y)‖ ^ 2 ≤ 0 := by linarith
    have hzero : M.toEuclideanLin (w - lowerSol M y) = 0 := by
      have hsq0 : ‖M.toEuclideanLin (w - lowerSol M y)‖ ^ 2 = 0 :=
        le_antisymm hnorm0 (sq_nonneg _)
      exact (toEuclideanLin_eq_zero_iff_norm_sq M _).mpr hsq0
    have hinj := (normalMatrix_posDef_iff_injective M).mp hpos
    exact sub_eq_zero.mp (hinj (hzero.trans (map_zero _).symm))
  · rintro rfl z _
    change (1 / 2 : ℝ) * ‖M.toEuclideanLin (lowerSol M y) - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖M.toEuclideanLin z - y‖ ^ 2
    rw [residual_norm_sq_pythagoras hpos y z]
    linarith [sq_nonneg ‖M.toEuclideanLin (z - lowerSol M y)‖]

/-- For full-column-rank $M$, `lowerSol M y` is the unique global minimizer of
$w \mapsto \frac12 \|M w - y\|^2$. -/
theorem lowerSol_isUniqueMin {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) (y : EuclideanSpace ℝ ι) :
    IsMinOn (fun w ↦ (1 / 2 : ℝ) * ‖M.toEuclideanLin w - y‖ ^ 2) Set.univ (lowerSol M y) ∧
      ∀ w, IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖M.toEuclideanLin z - y‖ ^ 2) Set.univ w →
        w = lowerSol M y :=
  ⟨(isMinOn_leastSquares_iff hpos y (lowerSol M y)).mpr rfl,
    fun w hw ↦ (isMinOn_leastSquares_iff hpos y w).mp hw⟩

/-- Symmetry, idempotence, range-fixing, and orthogonal-projection identification of
`rangeProj M` for full-column-rank $M$. -/
theorem rangeProj_properties {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] {M : Matrix ι N ℝ}
    (hpos : (normalMatrix M).PosDef) :
    (rangeProj M)ᵀ = rangeProj M ∧
      rangeProj M * rangeProj M = rangeProj M ∧
      rangeProj M * M = M ∧
      ∀ y : EuclideanSpace ℝ ι,
        (rangeProj M).toEuclideanLin y = (LinearMap.range M.toEuclideanLin).starProjection y := by
  have hQ_trans : (normalMatrix M)ᵀ = normalMatrix M := by
    simp [normalMatrix_def, Matrix.transpose_mul]
  have hQinv_trans : ((normalMatrix M)⁻¹)ᵀ = (normalMatrix M)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hQ_trans]
  have hsymm : (rangeProj M)ᵀ = rangeProj M := by
    rw [rangeProj_def, fullColRankPinv_def, ← Matrix.mul_assoc, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, ← normalMatrix_def, hQinv_trans,
      Matrix.mul_assoc]
  have hleft : fullColRankPinv M * M = 1 := fullColRankPinv_mul_self hpos
  have hmul : rangeProj M * M = M := by
    rw [rangeProj_def, Matrix.mul_assoc, hleft, Matrix.mul_one]
  have hidem : rangeProj M * rangeProj M = rangeProj M := by
    calc
      rangeProj M * rangeProj M = rangeProj M * (M * fullColRankPinv M) := by
        rw [rangeProj_def]
      _ = (rangeProj M * M) * fullColRankPinv M := (Matrix.mul_assoc _ _ _).symm
      _ = M * fullColRankPinv M := by rw [hmul]
      _ = rangeProj M := (rangeProj_def M).symm
  refine ⟨hsymm, hidem, hmul, fun y ↦ ?_⟩
  set K := LinearMap.range M.toEuclideanLin
  set p := (rangeProj M).toEuclideanLin y
  have hpy : p = M.toEuclideanLin (lowerSol M y) := by
    change (rangeProj M).toEuclideanLin y = M.toEuclideanLin (lowerSol M y)
    rw [rangeProj_def, toEuclideanLin_mul_apply, lowerSol_def]
  have hmem : p ∈ K := ⟨lowerSol M y, hpy.symm⟩
  have horth : y - p ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro u ⟨w, rfl⟩
    rw [hpy, inner_toEuclideanLin_eq_transpose]
    have hneg : y - M.toEuclideanLin (lowerSol M y) = -(M.toEuclideanLin (lowerSol M y) - y) := by
      abel
    rw [hneg, map_neg, normal_eq_lowerSol hpos y, neg_zero, inner_zero_right]
  have hdiff_mem : p - K.starProjection y ∈ K :=
    K.sub_mem hmem (Submodule.starProjection_apply_mem K y)
  have hdiff_orth : p - K.starProjection y ∈ Kᗮ := by
    have hsub : p - K.starProjection y = (y - K.starProjection y) - (y - p) := by abel
    rw [hsub]
    exact Kᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal y) horth
  have hinner0 : ⟪p - K.starProjection y, p - K.starProjection y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal K _).mp hdiff_orth _ hdiff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)

/-- Expressing the collapsed lower-level objective in terms of the orthogonal range projector. -/
theorem lowerObj_lowerSol_eq_rangeProj {p m N : ℕ}
    (M_fn : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y_fn : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin p)) :
    lowerObj M_fn y_fn (lowerSol (M_fn θ) (y_fn θ)) θ =
      (1 / 2 : ℝ) * ‖(rangeProj (M_fn θ) - 1).toEuclideanLin (y_fn θ)‖ ^ 2 := by
  rw [lowerObj_def, lowerSol_def]
  have hres :
      (M_fn θ).toEuclideanLin ((fullColRankPinv (M_fn θ)).toEuclideanLin (y_fn θ)) - y_fn θ =
        (rangeProj (M_fn θ) - 1).toEuclideanLin (y_fn θ) := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, rangeProj_def,
      toEuclideanLin_mul_apply]
  rw [hres]

/-- Expressing the collapsed symmetric reduced objective in terms of `rangeProj`. -/
theorem reducedUpperObj_eq_rangeProj {p m N : ℕ}
    (M_fn : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y_fn : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (mu : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    reducedUpperObj M_fn M_fn y_fn y_fn R mu θ =
      (1 / 2 : ℝ) * ‖(rangeProj (M_fn θ) - 1).toEuclideanLin (y_fn θ)‖ ^ 2 + (mu / 2) * R θ := by
  rw [reducedUpperObj_def, upperObj_def]
  have h := lowerObj_lowerSol_eq_rangeProj M_fn y_fn θ
  rw [lowerObj_def] at h
  rw [h]

/-- Equivalence between joint minimization of the upper-level objective over
$\mathbb{R}^N \times \mathcal{C}$ and single-level minimization of the collapsed variable
projection objective over $\mathcal{C}$. -/
theorem bilevel_varpro_equiv {p m N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (mu : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p)))
    (hM : ∀ θ ∈ C, (normalMatrix (M θ)).PosDef)
    (wStar : EuclideanSpace ℝ (Fin N)) {θStar : EuclideanSpace ℝ (Fin p)}
    (hθ : θStar ∈ C) :
    IsMinOn (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦
        upperObj M y R mu q.1 q.2) (Set.univ ×ˢ C) (wStar, θStar) ↔
      wStar = lowerSol (M θStar) (y θStar) ∧
        IsMinOn (reducedUpperObj M M y y R mu) C θStar := by
  constructor
  · intro hmin
    have hwmin : IsMinOn (fun w ↦ (1 / 2 : ℝ) * ‖(M θStar).toEuclideanLin w - y θStar‖ ^ 2)
        Set.univ wStar := by
      intro w _
      change (1 / 2 : ℝ) * ‖(M θStar).toEuclideanLin wStar - y θStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖(M θStar).toEuclideanLin w - y θStar‖ ^ 2
      have h : upperObj M y R mu wStar θStar ≤ upperObj M y R mu w θStar :=
        hmin (Set.mk_mem_prod (Set.mem_univ w) hθ)
      simp only [upperObj_def] at h
      linarith
    have hw_eq : wStar = lowerSol (M θStar) (y θStar) :=
      (isMinOn_leastSquares_iff (hM θStar hθ) (y θStar) wStar).mp hwmin
    refine ⟨hw_eq, fun θ hθC ↦ ?_⟩
    change reducedUpperObj M M y y R mu θStar ≤ reducedUpperObj M M y y R mu θ
    have h : upperObj M y R mu wStar θStar ≤ upperObj M y R mu (lowerSol (M θ) (y θ)) θ :=
      hmin (Set.mk_mem_prod (Set.mem_univ (lowerSol (M θ) (y θ))) hθC)
    simpa [reducedUpperObj_def, hw_eq] using h
  · rintro ⟨rfl, hθmin⟩ ⟨w, θ⟩ ⟨_, hθC⟩
    change upperObj M y R mu (lowerSol (M θStar) (y θStar)) θStar ≤ upperObj M y R mu w θ
    have h1 : reducedUpperObj M M y y R mu θStar ≤ reducedUpperObj M M y y R mu θ := hθmin hθC
    have h2 :
        (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin (lowerSol (M θ) (y θ)) - y θ‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin w - y θ‖ ^ 2 :=
      (lowerSol_isUniqueMin (hM θ hθC) (y θ)).1 (Set.mem_univ w)
    simp only [reducedUpperObj_def, upperObj_def] at h1 ⊢
    linarith

/-! ### Section 3.3: Reduced gradient and hypergradient formulas -/

/-- Orthogonal decomposition of the generalized upper-level residual squared norm using
the range projector $\mathcal{P}(M_U)$. -/
theorem reducedUpper_residual_decomp {m N : ℕ}
    (M_U M_L : Matrix (Fin m) (Fin N) ℝ)
    (y_U y_L : EuclideanSpace ℝ (Fin m))
    (hMU : (normalMatrix M_U).PosDef) :
    ‖M_U.toEuclideanLin (lowerSol M_L y_L) - y_U‖ ^ 2 =
      ‖(M_U * fullColRankPinv M_L - rangeProj M_U).toEuclideanLin y_L‖ ^ 2 +
      ‖(rangeProj M_U).toEuclideanLin (y_L - y_U)‖ ^ 2 +
      ‖(rangeProj M_U - 1).toEuclideanLin y_U‖ ^ 2 +
      2 * ⟪(M_U * fullColRankPinv M_L - rangeProj M_U).toEuclideanLin y_L,
            (rangeProj M_U).toEuclideanLin (y_L - y_U)⟫_ℝ := by
  set a := (M_U * fullColRankPinv M_L - rangeProj M_U).toEuclideanLin y_L
  set b := (rangeProj M_U).toEuclideanLin (y_L - y_U)
  set c := (rangeProj M_U - 1).toEuclideanLin y_U
  have hsum : M_U.toEuclideanLin (lowerSol M_L y_L) - y_U = (a + b) + c := by
    simp only [a, b, c, lowerSol_def, map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_one_apply]
    abel
  obtain ⟨hsymm, _, hmul, _⟩ := rangeProj_properties hMU
  have horth_range : ∀ u : EuclideanSpace ℝ (Fin N), ⟪M_U.toEuclideanLin u, c⟫_ℝ = 0 := by
    intro u
    rw [inner_toEuclideanLin_eq_transpose]
    have hMc : M_Uᵀ * (rangeProj M_U - 1) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      have htrans : (M_Uᵀ * rangeProj M_U)ᵀ = M_Uᵀᵀ := by
        rw [Matrix.transpose_mul, hsymm, Matrix.transpose_transpose, hmul]
      have heq : M_Uᵀ * rangeProj M_U = M_Uᵀ := by
        simpa [Matrix.transpose_transpose] using congrArg Matrix.transpose htrans
      rw [heq, sub_self]
    have hc0 : M_Uᵀ.toEuclideanLin c = 0 := by
      rw [← toEuclideanLin_mul_apply, hMc, map_zero, LinearMap.zero_apply]
    rw [hc0, inner_zero_right]
  have hab_in_range : ∃ u : EuclideanSpace ℝ (Fin N), M_U.toEuclideanLin u = a + b := by
    refine ⟨(fullColRankPinv M_L - fullColRankPinv M_U).toEuclideanLin y_L +
      (fullColRankPinv M_U).toEuclideanLin (y_L - y_U), ?_⟩
    simp only [a, b, map_add, map_sub, LinearMap.sub_apply, rangeProj_def,
      ← Matrix.mul_sub, toEuclideanLin_mul_apply]
  obtain ⟨u, hu⟩ := hab_in_range
  have horth : ⟪a + b, c⟫_ℝ = 0 := by
    rw [← hu]
    exact horth_range u
  rw [hsum, norm_add_sq_real, horth, mul_zero, add_zero, norm_add_sq_real]
  ring

/-- Chain rule for the reduced gradient of $\theta \mapsto f(\widehat w(\theta), \theta)$:
$\nabla \widehat f(\theta) = \nabla_\theta f|_{(\widehat w(\theta), \theta)} +
(\partial_\theta \widehat w(\theta))^* \nabla_w f|_{(\widehat w(\theta), \theta)}$. -/
theorem hasGradientAt_reduced_chainRule {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {f : E₁ → E₂ → ℝ} {wHat : E₂ → E₁} {θ : E₂}
    {Dw : E₂ →L[ℝ] E₁} {g_w : E₁} {g_θ : E₂}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (wHat θ, θ))
    (hgw : HasGradientAt (fun w' ↦ f w' θ) g_w (wHat θ))
    (hgθ : HasGradientAt (fun θ' ↦ f (wHat θ) θ') g_θ θ)
    (hw : HasFDerivAt wHat Dw θ) :
    HasGradientAt (fun θ' ↦ f (wHat θ') θ') (g_θ + Dw.adjoint g_w) θ := by
  have hF : HasFDerivAt (Function.uncurry f)
      (fderiv ℝ (Function.uncurry f) (wHat θ, θ)) (wHat θ, θ) := hf.hasFDerivAt
  have hcomp_w : HasFDerivAt (fun w' ↦ f w' θ)
      ((fderiv ℝ (Function.uncurry f) (wHat θ, θ)).comp
        ((ContinuousLinearMap.id ℝ E₁).prod 0)) (wHat θ) := by
    simpa [Function.comp_def] using
      hF.comp (wHat θ) ((hasFDerivAt_id (𝕜 := ℝ) (wHat θ)).prodMk (hasFDerivAt_const θ (wHat θ)))
  have hcomp_θ : HasFDerivAt (fun θ' ↦ f (wHat θ) θ')
      ((fderiv ℝ (Function.uncurry f) (wHat θ, θ)).comp
        ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂))) θ := by
    simpa [Function.comp_def] using
      hF.comp θ ((hasFDerivAt_const (wHat θ) θ).prodMk (hasFDerivAt_id (𝕜 := ℝ) θ))
  have hLw : (fderiv ℝ (Function.uncurry f) (wHat θ, θ)).comp
      ((ContinuousLinearMap.id ℝ E₁).prod 0) = InnerProductSpace.toDual ℝ E₁ g_w :=
    hcomp_w.unique hgw.hasFDerivAt
  have hLθ : (fderiv ℝ (Function.uncurry f) (wHat θ, θ)).comp
      ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂)) =
      InnerProductSpace.toDual ℝ E₂ g_θ :=
    hcomp_θ.unique hgθ.hasFDerivAt
  have hpair : HasFDerivAt (fun θ' ↦ (wHat θ', θ'))
      (Dw.prod (ContinuousLinearMap.id ℝ E₂)) θ :=
    hw.prodMk (hasFDerivAt_id (𝕜 := ℝ) θ)
  have hcomp : HasFDerivAt (fun θ' ↦ f (wHat θ') θ')
      ((fderiv ℝ (Function.uncurry f) (wHat θ, θ)).comp
        (Dw.prod (ContinuousLinearMap.id ℝ E₂))) θ := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp (g := Function.uncurry f) (f := fun θ' ↦ (wHat θ', θ')) θ hF hpair
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext h
  have hdecomp : (Dw h, h) = (Dw h, (0 : E₂)) + ((0 : E₁), h) := by ext <;> simp
  have h1 : (fderiv ℝ (Function.uncurry f) (wHat θ, θ)) (Dw h, 0) = ⟪g_w, Dw h⟫_ℝ := by
    have := DFunLike.congr_fun hLw (Dw h)
    simpa [InnerProductSpace.toDual_apply_apply] using this
  have h2 : (fderiv ℝ (Function.uncurry f) (wHat θ, θ)) (0, h) = ⟪g_θ, h⟫_ℝ := by
    have := DFunLike.congr_fun hLθ h
    simpa [InnerProductSpace.toDual_apply_apply] using this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, inner_add_left]
  rw [hdecomp, map_add, h1, h2, ← ContinuousLinearMap.adjoint_inner_left, add_comm]

private lemma differentiableAt_euclideanSpace_iff {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EuclideanSpace ℝ (Fin n)) (x : E) :
    DifferentiableAt ℝ f x ↔ ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ f y i) x := by
  constructor
  · intro hf i
    exact ((EuclideanSpace.proj i).differentiableAt).comp x hf
  · intro h
    have hpi : DifferentiableAt ℝ (fun y ↦ (f y).ofLp) x :=
      differentiableAt_pi.mpr h
    have heq : f = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ (fun y ↦ (f y).ofLp) := by
      ext y i
      rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x hpi

private lemma differentiableAt_finset_prod {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    have hfn : (fun y ↦ ∏ i ∈ insert a t, f i y) = fun y ↦ f a y * ∏ i ∈ t, f i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det {E : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℝ} {x : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ (fun y ↦ (A y).det) x := by
  have hdet : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, A y (σ i) i := by
    ext y
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  refine (differentiableAt_const _).mul ?_
  exact differentiableAt_finset_prod fun i _ ↦ hA (σ i) i

private lemma differentiableAt_matrix_adjugate {E : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℝ} {x : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) (k l : Fin N) :
    DifferentiableAt ℝ (fun y ↦ (A y).adjugate k l) x := by
  have hadj : (fun y ↦ (A y).adjugate k l) =
      fun y ↦ ((A y).updateRow l (Pi.single k 1)).det := by
    ext y
    exact Matrix.adjugate_apply (A y) k l
  rw [hadj]
  refine differentiableAt_matrix_det fun i j ↦ ?_
  by_cases hi : i = l
  · subst hi
    simp [Matrix.updateRow_self]
  · simpa [Matrix.updateRow_ne hi] using hA i j

private lemma differentiableAt_matrix_inv {E : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℝ} {x : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hdet : (A x).det ≠ 0) (k l : Fin N) :
    DifferentiableAt ℝ (fun y ↦ (A y)⁻¹ k l) x := by
  have hinv : (fun y ↦ (A y)⁻¹ k l) = fun y ↦ (A y).det⁻¹ * (A y).adjugate k l := by
    ext y
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv]
  exact ((differentiableAt_matrix_det hA).inv hdet).mul (differentiableAt_matrix_adjugate hA k l)

private lemma differentiableAt_toEuclideanCLM {E : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℝ} {x : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) x := by
  let e : Fin N → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin N → ℝ)
  let Eij : Fin N → Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun i j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (e i)
  have hrep : (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) =
      fun y ↦ ∑ i : Fin N, ∑ j : Fin N, (A y i j) • Eij i j := by
    ext y v k
    rw [Matrix.toEuclideanCLM_apply_apply]
    have hsum_ofLp :
        ((∑ i : Fin N, ∑ j : Fin N, (A y i j) • Eij i j) v).ofLp k =
          ∑ i : Fin N, ∑ j : Fin N,
            A y i j * (v.ofLp j * (Pi.single i (1 : ℝ) : Fin N → ℝ) k) := by
      simp only [FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, Eij, ContinuousLinearMap.smulRight_apply,
        WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, e]
      rfl
    rw [hsum_ofLp]
    symm
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.single_eq_same]
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Pi.single_eq_of_ne hik.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hrep]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (hA i j).smul_const (Eij i j)

/-- Differentiability of the closed-form lower-level solution
$\widehat w(\theta) = (M_L(\theta)^\top M_L(\theta))^{-1} M_L(\theta)^\top y_L(\theta)$
at any point $\theta$ where $M_L, y_L$ are differentiable and $M_L(\theta)^\top M_L(\theta)$ is
positive definite. -/
theorem differentiableAt_lowerSol {p m N : ℕ}
    {M_L : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ}
    {y_L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin p)}
    (hML : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ M_L θ' i j) θ)
    (hyL : DifferentiableAt ℝ y_L θ)
    (hpos : (normalMatrix (M_L θ)).PosDef) :
    DifferentiableAt ℝ (fun θ' ↦ lowerSol (M_L θ') (y_L θ')) θ := by
  have hQ : ∀ a b, DifferentiableAt ℝ (fun θ' ↦ normalMatrix (M_L θ') a b) θ := by
    intro a b
    have heq : (fun θ' ↦ normalMatrix (M_L θ') a b) =
        fun θ' ↦ ∑ i : Fin m, M_L θ' i a * M_L θ' i b := by
      ext θ'
      simp [normalMatrix_def, Matrix.mul_apply]
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hML i a).mul (hML i b)
  have hQinv : ∀ k l, DifferentiableAt ℝ (fun θ' ↦ (normalMatrix (M_L θ'))⁻¹ k l) θ :=
    differentiableAt_matrix_inv hQ hpos.det_pos.ne'
  have hy_coord : ∀ i : Fin m, DifferentiableAt ℝ (fun θ' ↦ y_L θ' i) θ :=
    (differentiableAt_euclideanSpace_iff y_L θ).mp hyL
  rw [differentiableAt_euclideanSpace_iff]
  intro k
  have heq : (fun θ' ↦ lowerSol (M_L θ') (y_L θ') k) =
      fun θ' ↦ ∑ l : Fin N,
        (normalMatrix (M_L θ'))⁻¹ k l * ∑ i : Fin m, M_L θ' i l * y_L θ' i := by
    ext θ'
    rw [lowerSol_def, fullColRankPinv_def, ← normalMatrix_def, toEuclideanLin_mul_apply]
    simp [toEuclideanLin_apply_coord]
  rw [heq]
  refine DifferentiableAt.fun_sum fun l _ ↦ ?_
  exact (hQinv k l).mul (DifferentiableAt.fun_sum fun i _ ↦ (hML i l).mul (hy_coord i))

/-- Implicit differentiation of the lower-level stationarity condition
$M_L(\theta)^\top (M_L(\theta)\widehat w(\theta) - y_L(\theta)) = 0$, giving
$(M_L(\theta)^\top M_L(\theta)) \partial_\theta \widehat w(\theta) = -H_{w\theta}$ and
$\partial_\theta \widehat w(\theta) = -(M_L(\theta)^\top M_L(\theta))^{-1} H_{w\theta}$. -/
theorem implicit_deriv_lowerSol {p m N : ℕ}
    {M_L : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ}
    {y_L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin p)}
    {Dw H_wθ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hML : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ M_L θ' i j) θ)
    (hpos : (normalMatrix (M_L θ)).PosDef)
    (hDw : HasFDerivAt (fun θ' ↦ lowerSol (M_L θ') (y_L θ')) Dw θ)
    (hH : HasFDerivAt
      (fun θ' ↦ (M_L θ')ᵀ.toEuclideanLin
        ((M_L θ').toEuclideanLin (lowerSol (M_L θ) (y_L θ)) - y_L θ')) H_wθ θ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))).comp Dw = -H_wθ ∧
      Dw = -((Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))⁻¹).comp H_wθ) := by
  set w0 := lowerSol (M_L θ) (y_L θ)
  have hQ_diff : ∀ a b, DifferentiableAt ℝ (fun θ' ↦ normalMatrix (M_L θ') a b) θ := by
    intro a b
    have heq : (fun θ' ↦ normalMatrix (M_L θ') a b) =
        fun θ' ↦ ∑ i : Fin m, M_L θ' i a * M_L θ' i b := by
      ext θ'
      simp [normalMatrix_def, Matrix.mul_apply]
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hML i a).mul (hML i b)
  have hdet_cont : ContinuousAt (fun θ' ↦ (normalMatrix (M_L θ')).det) θ :=
    (differentiableAt_matrix_det hQ_diff).continuousAt
  have hev_ne : ∀ᶠ θ' in nhds θ, (normalMatrix (M_L θ')).det ≠ 0 :=
    hdet_cont.eventually_ne hpos.det_pos.ne'
  have hev_zero : ∀ᶠ θ' in nhds θ,
      (M_L θ')ᵀ.toEuclideanLin
        ((M_L θ').toEuclideanLin (lowerSol (M_L θ') (y_L θ')) - y_L θ') = 0 := by
    filter_upwards [hev_ne] with θ' hne
    have hunit : IsUnit (normalMatrix (M_L θ')).det := isUnit_iff_ne_zero.mpr hne
    rw [lowerSol_def, map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      fullColRankPinv_def, ← Matrix.mul_assoc, ← normalMatrix_def,
      Matrix.mul_nonsing_inv (normalMatrix (M_L θ')) hunit, Matrix.one_mul, sub_self]
  have hzero_deriv : HasFDerivAt
      (fun θ' ↦ (M_L θ')ᵀ.toEuclideanLin
        ((M_L θ').toEuclideanLin (lowerSol (M_L θ') (y_L θ')) - y_L θ')) 0 θ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin N)) θ).congr_of_eventuallyEq hev_zero
  have hCLM_diff : DifferentiableAt ℝ
      (fun θ' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ'))) θ :=
    differentiableAt_toEuclideanCLM hQ_diff
  have hdiff_w : HasFDerivAt (fun θ' ↦ lowerSol (M_L θ') (y_L θ') - w0) Dw θ :=
    hDw.sub_const w0
  have hprod : HasFDerivAt
      (fun θ' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ'))
        (lowerSol (M_L θ') (y_L θ') - w0))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))).comp Dw) θ := by
    have hclm := hCLM_diff.hasFDerivAt.clm_apply hdiff_w
    simpa [w0] using hclm
  have hsplit : (fun θ' ↦ (M_L θ')ᵀ.toEuclideanLin
      ((M_L θ').toEuclideanLin (lowerSol (M_L θ') (y_L θ')) - y_L θ')) =
      fun θ' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ'))
        (lowerSol (M_L θ') (y_L θ') - w0) +
        (M_L θ')ᵀ.toEuclideanLin ((M_L θ').toEuclideanLin w0 - y_L θ') := by
    funext θ'
    simp only [Matrix.toEuclideanCLM_apply, normalMatrix_def, toEuclideanLin_mul_apply, map_sub]
    abel
  have hsum_deriv : HasFDerivAt
      (fun θ' ↦ (M_L θ')ᵀ.toEuclideanLin
        ((M_L θ').toEuclideanLin (lowerSol (M_L θ') (y_L θ')) - y_L θ'))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))).comp Dw + H_wθ) θ := by
    rw [hsplit]
    exact hprod.add hH
  have heq0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))).comp Dw + H_wθ = 0 :=
    hsum_deriv.unique hzero_deriv
  have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))).comp Dw = -H_wθ :=
    eq_neg_of_add_eq_zero_left heq0
  refine ⟨h1, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun h1 v
  have hinv := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))⁻¹) hv
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg,
    Matrix.toEuclideanCLM_apply] at hinv ⊢
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul (normalMatrix (M_L θ)) (normalMatrix_isUnit_det hpos),
    toEuclideanLin_one_apply] at hinv
  exact hinv

/-- Partial gradient of `upperObj M_U y_U R mu` with respect to the linear variable $w$:
$\nabla_w f_U(w, \theta) = M_U(\theta)^\top (M_U(\theta) w - y_U(\theta))$. -/
theorem hasGradientAt_upperObj_w {p m N : ℕ}
    (M_U : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y_U : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (mu : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun w' ↦ upperObj M_U y_U R mu w' θ)
      ((M_U θ)ᵀ.toEuclideanLin ((M_U θ).toEuclideanLin w - y_U θ)) w := by
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (M_U θ).toEuclideanLin.toContinuousLinearMap
  have hres : HasFDerivAt (fun w' ↦ (M_U θ).toEuclideanLin w' - y_U θ) A w :=
    A.hasFDerivAt.sub_const (y_U θ)
  have hinner : HasFDerivAt
      (fun w' ↦ ⟪(M_U θ).toEuclideanLin w' - y_U θ, (M_U θ).toEuclideanLin w' - y_U θ⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          ((M_U θ).toEuclideanLin w - y_U θ)).comp A +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          ((M_U θ).toEuclideanLin w - y_U θ)).comp A) w := by
    have h := hres.inner ℝ hres
    convert h using 1
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    rw [real_inner_comm (A v)]
  have hnorm : HasFDerivAt (fun w' ↦ ‖(M_U θ).toEuclideanLin w' - y_U θ‖ ^ 2)
      ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          ((M_U θ).toEuclideanLin w - y_U θ)).comp A)) w := by
    have heq : (fun w' ↦ ‖(M_U θ).toEuclideanLin w' - y_U θ‖ ^ 2) =
        fun w' ↦ ⟪(M_U θ).toEuclideanLin w' - y_U θ, (M_U θ).toEuclideanLin w' - y_U θ⟫_ℝ := by
      ext w'
      exact (real_inner_self_eq_norm_sq _).symm
    rw [heq, two_smul]
    exact hinner
  have hobj : HasFDerivAt (fun w' ↦ upperObj M_U y_U R mu w' θ)
      ((1 / 2 : ℝ) • ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          ((M_U θ).toEuclideanLin w - y_U θ)).comp A))) w := by
    have heq : (fun w' ↦ upperObj M_U y_U R mu w' θ) =
        fun w' ↦ (1 / 2 : ℝ) * ‖(M_U θ).toEuclideanLin w' - y_U θ‖ ^ 2 + (mu / 2) * R θ := by
      ext w'
      exact upperObj_def M_U y_U R mu w' θ
    rw [heq]
    exact (hnorm.const_mul (1 / 2 : ℝ)).add_const ((mu / 2) * R θ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hobj using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, A, LinearMap.coe_toContinuousLinearMap']
  rw [real_inner_comm, ← inner_toEuclideanLin_eq_transpose, real_inner_comm]
  ring

private lemma differentiableAt_uncurry_upperObj {p m N : ℕ}
    {M_U : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ}
    {y_U : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {R : EuclideanSpace ℝ (Fin p) → ℝ} (mu : ℝ)
    {w : EuclideanSpace ℝ (Fin N)} {θ : EuclideanSpace ℝ (Fin p)}
    (hMU : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ M_U θ' i j) θ)
    (hyU : DifferentiableAt ℝ y_U θ)
    (hR : DifferentiableAt ℝ R θ) :
    DifferentiableAt ℝ (Function.uncurry (upperObj M_U y_U R mu)) (w, θ) := by
  have hy_coord : ∀ i : Fin m, DifferentiableAt ℝ (fun θ' ↦ y_U θ' i) θ :=
    (differentiableAt_euclideanSpace_iff y_U θ).mp hyU
  have heq : Function.uncurry (upperObj M_U y_U R mu) =
      fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦
        (1 / 2 : ℝ) * (∑ i : Fin m,
          ((∑ j : Fin N, M_U q.2 i j * q.1 j) - y_U q.2 i) ^ 2) + (mu / 2) * R q.2 := by
    ext ⟨w', θ'⟩
    simp [Function.uncurry, upperObj_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      toEuclideanLin_apply_coord]
  rw [heq]
  have hsum : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦
        ∑ i : Fin m, ((∑ j : Fin N, M_U q.2 i j * q.1 j) - y_U q.2 i) ^ 2) (w, θ) := by
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hlin : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦
          ∑ j : Fin N, M_U q.2 i j * q.1 j) (w, θ) := by
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have h1 : DifferentiableAt ℝ
          (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦ M_U q.2 i j) (w, θ) :=
        DifferentiableAt.comp (f := Prod.snd) (g := fun θ' ↦ M_U θ' i j) (w, θ)
          (hMU i j) differentiableAt_snd
      have h2 : DifferentiableAt ℝ
          (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦ q.1 j) (w, θ) :=
        DifferentiableAt.comp (f := Prod.fst) (g := EuclideanSpace.proj (𝕜 := ℝ) j) (w, θ)
          (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt differentiableAt_fst
      exact h1.mul h2
    have hy' : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦ y_U q.2 i) (w, θ) :=
      DifferentiableAt.comp (f := Prod.snd) (g := fun θ' ↦ y_U θ' i) (w, θ)
        (hy_coord i) differentiableAt_snd
    exact (hlin.sub hy').pow 2
  have hR' : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin p) ↦ R q.2) (w, θ) :=
    DifferentiableAt.comp (f := Prod.snd) (g := R) (w, θ) hR differentiableAt_snd
  exact ((differentiableAt_const _).mul hsum).add ((differentiableAt_const _).mul hR')

/-- Hypergradient formula for the generalized bilevel reduced objective
$\widehat f_U(\theta) = f_U(\widehat w(\theta), \theta)$ with coupling matrix
$\Gamma(\theta) = M_U(\theta)(M_L(\theta)^\top M_L(\theta))^{-1}$:
$\nabla \widehat f_U(\theta) = \nabla_\theta f_U|_{(\widehat w(\theta), \theta)} -
H_{w\theta}^* \Gamma(\theta)^\top (M_U(\theta)\widehat w(\theta) - y_U(\theta))$. -/
theorem hasGradientAt_reducedUpperObj_hypergradient {p m N : ℕ}
    {M_U M_L : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ}
    {y_U y_L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {mu : ℝ}
    {θ g_θ : EuclideanSpace ℝ (Fin p)}
    {H_wθ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hMU : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ M_U θ' i j) θ)
    (hyU : DifferentiableAt ℝ y_U θ)
    (hR : DifferentiableAt ℝ R θ)
    (hML : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ M_L θ' i j) θ)
    (hyL : DifferentiableAt ℝ y_L θ)
    (hpos : (normalMatrix (M_L θ)).PosDef)
    (hgθ : HasGradientAt (fun θ' ↦ upperObj M_U y_U R mu (lowerSol (M_L θ) (y_L θ)) θ') g_θ θ)
    (hH : HasFDerivAt
      (fun θ' ↦ (M_L θ')ᵀ.toEuclideanLin
        ((M_L θ').toEuclideanLin (lowerSol (M_L θ) (y_L θ)) - y_L θ')) H_wθ θ) :
    HasGradientAt (reducedUpperObj M_U M_L y_U y_L R mu)
      (g_θ - H_wθ.adjoint ((couplingMatrix (M_U θ) (M_L θ))ᵀ.toEuclideanLin
        ((M_U θ).toEuclideanLin (lowerSol (M_L θ) (y_L θ)) - y_U θ))) θ := by
  have hw_diff : DifferentiableAt ℝ (fun θ' ↦ lowerSol (M_L θ') (y_L θ')) θ :=
    differentiableAt_lowerSol hML hyL hpos
  set Dw := fderiv ℝ (fun θ' ↦ lowerSol (M_L θ') (y_L θ')) θ
  have hDw : HasFDerivAt (fun θ' ↦ lowerSol (M_L θ') (y_L θ')) Dw θ := hw_diff.hasFDerivAt
  have hDw_eq : Dw = -((Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))⁻¹).comp H_wθ) :=
    (implicit_deriv_lowerSol hML hpos hDw hH).2
  have hchain := hasGradientAt_reduced_chainRule
    (differentiableAt_uncurry_upperObj mu hMU hyU hR)
    (hasGradientAt_upperObj_w M_U y_U R mu (lowerSol (M_L θ) (y_L θ)) θ)
    hgθ hDw
  have hQinv_trans : ((normalMatrix (M_L θ))⁻¹)ᵀ = (normalMatrix (M_L θ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [normalMatrix_def, Matrix.transpose_mul]
  have hQinv_symm : ((normalMatrix (M_L θ))⁻¹)ᴴ = (normalMatrix (M_L θ))⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQinv_trans]
  have hQinv_adj :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))⁻¹).adjoint =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (normalMatrix (M_L θ))⁻¹ := by
    rw [Matrix.adjoint_toEuclideanCLM, hQinv_symm]
  have hgrad_eq :
      g_θ + Dw.adjoint ((M_U θ)ᵀ.toEuclideanLin
        ((M_U θ).toEuclideanLin (lowerSol (M_L θ) (y_L θ)) - y_U θ)) =
      g_θ - H_wθ.adjoint ((couplingMatrix (M_U θ) (M_L θ))ᵀ.toEuclideanLin
        ((M_U θ).toEuclideanLin (lowerSol (M_L θ) (y_L θ)) - y_U θ)) := by
    have hGamma : (normalMatrix (M_L θ))⁻¹ * (M_U θ)ᵀ = (couplingMatrix (M_U θ) (M_L θ))ᵀ := by
      rw [couplingMatrix_def, Matrix.transpose_mul, ← normalMatrix_def, hQinv_trans]
    rw [hDw_eq, map_neg, ContinuousLinearMap.adjoint_comp, hQinv_adj,
      neg_apply, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
      ← toEuclideanLin_mul_apply, hGamma]
    abel
  have hfn_eq : reducedUpperObj M_U M_L y_U y_L R mu =
      fun θ' ↦ upperObj M_U y_U R mu (lowerSol (M_L θ') (y_L θ')) θ' :=
    funext (reducedUpperObj_def M_U M_L y_U y_L R mu)
  rw [hfn_eq, ← hgrad_eq]
  exact hchain

/-- In the symmetric setting $M_L = M_U$ and $y_L = y_U$, the coupling term
$\Gamma^\top (M \widehat w - y)$ vanishes identically. -/
theorem coupling_residual_eq_zero_of_eq {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (hpos : (normalMatrix M).PosDef) :
    (couplingMatrix M M)ᵀ.toEuclideanLin (M.toEuclideanLin (lowerSol M y) - y) = 0 := by
  have hQinv_trans : ((normalMatrix M)⁻¹)ᵀ = (normalMatrix M)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [normalMatrix_def, Matrix.transpose_mul]
  have hGamma : (couplingMatrix M M)ᵀ = (normalMatrix M)⁻¹ * Mᵀ := by
    rw [couplingMatrix_def, Matrix.transpose_mul, ← normalMatrix_def, hQinv_trans]
  rw [hGamma, toEuclideanLin_mul_apply, normal_eq_lowerSol hpos y, map_zero]

/-- In the symmetric VarPro case $M_L = M_U = M$ and $y_L = y_U = y$, the coupling term in the
hypergradient vanishes and $\nabla \widehat f_U(\theta) = \nabla_\theta f_U|_{(\widehat w(\theta),
\theta)}$. -/
theorem hasGradientAt_reducedUpperObj_symmetric {p m N : ℕ}
    {M : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {mu : ℝ}
    {θ g_θ : EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ M θ' i j) θ)
    (hy : DifferentiableAt ℝ y θ)
    (hR : DifferentiableAt ℝ R θ)
    (hpos : (normalMatrix (M θ)).PosDef)
    (hgθ : HasGradientAt (fun θ' ↦ upperObj M y R mu (lowerSol (M θ) (y θ)) θ') g_θ θ) :
    HasGradientAt (reducedUpperObj M M y y R mu) g_θ θ := by
  have hH_diff : DifferentiableAt ℝ
      (fun θ' ↦ (M θ')ᵀ.toEuclideanLin
        ((M θ').toEuclideanLin (lowerSol (M θ) (y θ)) - y θ')) θ := by
    rw [differentiableAt_euclideanSpace_iff]
    intro k
    have hy_coord : ∀ i : Fin m, DifferentiableAt ℝ (fun θ' ↦ y θ' i) θ :=
      (differentiableAt_euclideanSpace_iff y θ).mp hy
    have heq : (fun θ' ↦ ((M θ')ᵀ.toEuclideanLin
          ((M θ').toEuclideanLin (lowerSol (M θ) (y θ)) - y θ')) k) =
        fun θ' ↦ ∑ i : Fin m,
          M θ' i k * ((∑ j : Fin N, M θ' i j * lowerSol (M θ) (y θ) j) - y θ' i) := by
      ext θ'
      simp only [toEuclideanLin_apply_coord, PiLp.sub_apply, Matrix.transpose_apply]
    rw [heq]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    refine (hM i k).mul ?_
    refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).sub (hy_coord i)
    exact (hM i j).mul (differentiableAt_const _)
  have hhyp := hasGradientAt_reducedUpperObj_hypergradient hM hy hR hM hy hpos hgθ
    hH_diff.hasFDerivAt
  rw [coupling_residual_eq_zero_of_eq (M θ) (y θ) hpos, map_zero, sub_zero] at hhyp
  exact hhyp

/-- Vector–Jacobian product representation of the cross-Hessian action:
for any fixed $w$ and $v$, $H_{w\theta}^* v$ is the gradient at $\theta$ of
$\theta' \mapsto \langle M_L(\theta')^\top (M_L(\theta') w - y_L(\theta')), v \rangle$. -/
theorem hessian_vjp_eq_gradient_inner {p m N : ℕ}
    {M_L : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ}
    {y_L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin p)}
    {H_wθ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (w v : EuclideanSpace ℝ (Fin N))
    (hH : HasFDerivAt
      (fun θ' ↦ (M_L θ')ᵀ.toEuclideanLin ((M_L θ').toEuclideanLin w - y_L θ')) H_wθ θ) :
    HasGradientAt
      (fun θ' ↦ ⟪(M_L θ')ᵀ.toEuclideanLin ((M_L θ').toEuclideanLin w - y_L θ'), v⟫_ℝ)
      (H_wθ.adjoint v) θ := by
  have hcomp : HasFDerivAt
      (fun θ' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v)
        ((M_L θ')ᵀ.toEuclideanLin ((M_L θ').toEuclideanLin w - y_L θ')))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v).comp H_wθ) θ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v).hasFDerivAt.comp θ hH
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq_fn :
      (fun θ' ↦ ⟪(M_L θ')ᵀ.toEuclideanLin ((M_L θ').toEuclideanLin w - y_L θ'), v⟫_ℝ) =
      fun θ' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v)
        ((M_L θ')ᵀ.toEuclideanLin ((M_L θ').toEuclideanLin w - y_L θ')) := by
    ext θ'
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [heq_fn]
  convert hcomp using 1
  ext h
  simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-! ### Section 6: Algebraic examples (dictionary learning and blind deconvolution) -/

/-- Regularized dictionary-learning objective
$R \mapsto \sum_{j=1}^N (\|D R_{\cdot, j} - X_{\cdot, j}\|^2 + \lambda \|\Omega R_{\cdot, j}\|^2)
= \|D R - X\|_F^2 + \lambda \|\Omega R\|_F^2$. -/
noncomputable def dictLearningObj {D_dim d N : ℕ}
    (D : Matrix (Fin D_dim) (Fin d) ℝ) (X : Matrix (Fin D_dim) (Fin N) ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (R : Matrix (Fin d) (Fin N) ℝ) : ℝ :=
  ∑ j : Fin N,
    (‖D.toEuclideanLin (WithLp.toLp 2 (R.col j)) - WithLp.toLp 2 (X.col j)‖ ^ 2 +
      lam * ‖Ω.toEuclideanLin (WithLp.toLp 2 (R.col j))‖ ^ 2)

lemma dictLearningObj_def {D_dim d N : ℕ}
    (D : Matrix (Fin D_dim) (Fin d) ℝ) (X : Matrix (Fin D_dim) (Fin N) ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (R : Matrix (Fin d) (Fin N) ℝ) :
    dictLearningObj D X Ω lam R =
      ∑ j : Fin N,
        (‖D.toEuclideanLin (WithLp.toLp 2 (R.col j)) - WithLp.toLp 2 (X.col j)‖ ^ 2 +
          lam * ‖Ω.toEuclideanLin (WithLp.toLp 2 (R.col j))‖ ^ 2) := by
  rfl

/-- Closed-form lower-level representation matrix
$\widehat R = (D^\top D + \lambda \Omega^\top \Omega)^{-1} D^\top X$ for regularized dictionary
learning. -/
noncomputable def dictLearningSol {D_dim d N : ℕ}
    (D : Matrix (Fin D_dim) (Fin d) ℝ) (X : Matrix (Fin D_dim) (Fin N) ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : Matrix (Fin d) (Fin N) ℝ :=
  (qMatrix D Ω lam)⁻¹ * (Dᵀ * X)

lemma dictLearningSol_def {D_dim d N : ℕ}
    (D : Matrix (Fin D_dim) (Fin d) ℝ) (X : Matrix (Fin D_dim) (Fin N) ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    dictLearningSol D X Ω lam = (qMatrix D Ω lam)⁻¹ * (Dᵀ * X) := by
  rfl

/-- Entrywise Frobenius-norm-squared expression for `dictLearningObj`. -/
theorem dictLearningObj_eq_sum_sq {D_dim d N : ℕ}
    (D : Matrix (Fin D_dim) (Fin d) ℝ) (X : Matrix (Fin D_dim) (Fin N) ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (R : Matrix (Fin d) (Fin N) ℝ) :
    dictLearningObj D X Ω lam R =
      (∑ i : Fin D_dim, ∑ j : Fin N, ((D * R - X) i j) ^ 2) +
        lam * (∑ i : Fin d, ∑ j : Fin N, ((Ω * R) i j) ^ 2) := by
  rw [dictLearningObj_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.col_apply]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.col_apply]

/-- For $\lambda > 0$ and $\Omega \in \mathrm{GL}(\mathbb{R}^d)$, the closed-form matrix
$\widehat R = (D^\top D + \lambda \Omega^\top \Omega)^{-1} D^\top X$ is the unique global
minimizer of the regularized dictionary-learning objective, and substituting $\widehat R$
yields the reduced objective. -/
theorem dictLearning_lowerSol_isUniqueMin {D_dim d N : ℕ}
    (D : Matrix (Fin D_dim) (Fin d) ℝ) (X : Matrix (Fin D_dim) (Fin N) ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) {lam : ℝ} (hlam : 0 < lam) (hΩ : IsUnit Ω.det) :
    IsMinOn (dictLearningObj D X Ω lam) Set.univ (dictLearningSol D X Ω lam) ∧
      (∀ R, IsMinOn (dictLearningObj D X Ω lam) Set.univ R → R = dictLearningSol D X Ω lam) ∧
      dictLearningObj D X Ω lam (dictLearningSol D X Ω lam) =
        (∑ i : Fin D_dim, ∑ j : Fin N,
            ((D * ((Dᵀ * D + lam • (Ωᵀ * Ω))⁻¹ * (Dᵀ * X)) - X) i j) ^ 2) +
          lam * (∑ i : Fin d, ∑ j : Fin N,
            ((Ω * ((Dᵀ * D + lam • (Ωᵀ * Ω))⁻¹ * (Dᵀ * X))) i j) ^ 2) := by
  have hpos : (normalMatrix (augMatrix D Ω lam)).PosDef :=
    normalMatrix_augMatrix_posDef D Ω hlam hΩ
  have hcol_sol : ∀ j : Fin N,
      WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j) =
        lowerSol (augMatrix D Ω lam) (augTarget (N := d) (WithLp.toLp 2 (X.col j))) := by
    intro j
    ext k
    have hq : normalMatrix (augMatrix D Ω lam) = qMatrix D Ω lam :=
      normalMatrix_augMatrix_eq_qMatrix D Ω hlam.le
    have haug_mul :
        (augMatrix D Ω lam)ᵀ.toEuclideanLin (augTarget (N := d) (WithLp.toLp 2 (X.col j))) =
          Dᵀ.toEuclideanLin (WithLp.toLp 2 (X.col j)) := by
      ext l
      simp [toEuclideanLin_apply_coord, Fintype.sum_sum_type, augMatrix_inl, augTarget_inl,
        augTarget_inr, Matrix.mulVec, dotProduct, Matrix.col_apply]
    rw [lowerSol_def, fullColRankPinv_def, ← normalMatrix_def, toEuclideanLin_mul_apply,
      haug_mul, hq, dictLearningSol_def]
    rw [toEuclideanLin_apply_coord]
    simp only [toEuclideanLin_apply_coord, Matrix.col_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
  have hcol_norm : ∀ (R : Matrix (Fin d) (Fin N) ℝ) (j : Fin N),
      ‖D.toEuclideanLin (WithLp.toLp 2 (R.col j)) - WithLp.toLp 2 (X.col j)‖ ^ 2 +
          lam * ‖Ω.toEuclideanLin (WithLp.toLp 2 (R.col j))‖ ^ 2 =
        ‖(augMatrix D Ω lam).toEuclideanLin (WithLp.toLp 2 (R.col j)) -
          augTarget (N := d) (WithLp.toLp 2 (X.col j))‖ ^ 2 := by
    intro R j
    have h := augObj_eq_jointObj (p := 0) (fun _ ↦ D) (fun _ ↦ WithLp.toLp 2 (X.col j))
      Ω (fun _ ↦ 0) hlam.le 0 (WithLp.toLp 2 (R.col j)) 0
    simp only [augObj_def, jointObj_def, mul_zero, add_zero] at h
    linarith
  have hmin : IsMinOn (dictLearningObj D X Ω lam) Set.univ (dictLearningSol D X Ω lam) := by
    intro R _
    change dictLearningObj D X Ω lam (dictLearningSol D X Ω lam) ≤ dictLearningObj D X Ω lam R
    rw [dictLearningObj_def, dictLearningObj_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcol_norm, hcol_norm, hcol_sol j,
      residual_norm_sq_pythagoras hpos _ (WithLp.toLp 2 (R.col j))]
    linarith [sq_nonneg ‖(augMatrix D Ω lam).toEuclideanLin
      (WithLp.toLp 2 (R.col j) -
        lowerSol (augMatrix D Ω lam) (augTarget (N := d) (WithLp.toLp 2 (X.col j))))‖]
  have huniq : ∀ R, IsMinOn (dictLearningObj D X Ω lam) Set.univ R →
      R = dictLearningSol D X Ω lam := by
    intro R hR
    have hle :
        dictLearningObj D X Ω lam R ≤
          dictLearningObj D X Ω lam (dictLearningSol D X Ω lam) :=
      hR (Set.mem_univ (dictLearningSol D X Ω lam))
    rw [dictLearningObj_def, dictLearningObj_def] at hle
    have hdiff : ∑ j : Fin N,
        ‖(augMatrix D Ω lam).toEuclideanLin
          (WithLp.toLp 2 (R.col j) -
            WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j))‖ ^ 2 ≤ 0 := by
      have hsum_eq :
          ∑ j : Fin N,
            (‖D.toEuclideanLin (WithLp.toLp 2 (R.col j)) - WithLp.toLp 2 (X.col j)‖ ^ 2 +
              lam * ‖Ω.toEuclideanLin (WithLp.toLp 2 (R.col j))‖ ^ 2) =
          ∑ j : Fin N,
            ‖(augMatrix D Ω lam).toEuclideanLin
              (WithLp.toLp 2 (R.col j) -
                WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j))‖ ^ 2 +
          ∑ j : Fin N,
            (‖D.toEuclideanLin (WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j)) -
                WithLp.toLp 2 (X.col j)‖ ^ 2 +
              lam * ‖Ω.toEuclideanLin
                (WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j))‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcol_norm R j, hcol_norm (dictLearningSol D X Ω lam) j, hcol_sol j,
          residual_norm_sq_pythagoras hpos]
      linarith
    have hzero_each : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        ‖(augMatrix D Ω lam).toEuclideanLin
          (WithLp.toLp 2 (R.col j) -
            WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j))‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
        (le_antisymm hdiff (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    have hinj := (normalMatrix_posDef_iff_injective (augMatrix D Ω lam)).mp hpos
    ext i j
    have hj0 := hzero_each j (Finset.mem_univ j)
    have hvec0 : (augMatrix D Ω lam).toEuclideanLin
        (WithLp.toLp 2 (R.col j) - WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j)) = 0 :=
      (toEuclideanLin_eq_zero_iff_norm_sq _ _).mpr hj0
    have hcol_eq : WithLp.toLp 2 (R.col j) = WithLp.toLp 2 ((dictLearningSol D X Ω lam).col j) :=
      sub_eq_zero.mp (hinj (hvec0.trans (map_zero _).symm))
    simpa [Matrix.col_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hcol_eq
  refine ⟨hmin, huniq, ?_⟩
  simpa [dictLearningSol_def, qMatrix_def] using
    dictLearningObj_eq_sum_sq D X Ω lam (dictLearningSol D X Ω lam)

/-- Discrete circular convolution $(w * x)_k = \sum_{j} w_j x_{k - j}$ on $\mathbb{R}^D$. -/
def circConv {D : ℕ} (w x : Fin D → ℝ) : Fin D → ℝ :=
  fun k ↦ ∑ j : Fin D, w j * x (k - j)

lemma circConv_def {D : ℕ} (w x : Fin D → ℝ) :
    circConv w x = fun k ↦ ∑ j : Fin D, w j * x (k - j) := by
  rfl

@[simp]
lemma circConv_apply {D : ℕ} (w x : Fin D → ℝ) (k : Fin D) :
    circConv w x k = ∑ j : Fin D, w j * x (k - j) := by
  rfl

/-- Scalar scaling invariance of noiseless blind deconvolution: for any $\alpha \ne 0$,
$(\alpha^{-1} w) * (\alpha x) = w * x$. -/
theorem blindDeconv_scale_invariance {D : ℕ} {α : ℝ} (hα : α ≠ 0) (w x : Fin D → ℝ) :
    circConv (α⁻¹ • w) (α • x) = circConv w x := by
  ext k
  simp only [circConv_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    α⁻¹ * w j * (α * x (k - j)) = (α⁻¹ * α) * (w j * x (k - j)) := by ring
    _ = w j * x (k - j) := by rw [inv_mul_cancel₀ hα, one_mul]

/-- Batch scaling invariance of noiseless blind deconvolution: if $(w, X)$ solves
$w * x_i = y_i$ for all $i$, then $(\alpha^{-1} w, \alpha X)$ solves the same system for
every $\alpha \ne 0$. -/
theorem blindDeconv_batch_scale_invariance {D N : ℕ} {α : ℝ} (hα : α ≠ 0)
    {w : Fin D → ℝ} {X Y : Fin N → (Fin D → ℝ)}
    (hsol : ∀ i, circConv w (X i) = Y i) :
    ∀ i, circConv (α⁻¹ • w) (α • X i) = Y i := fun i ↦ by
  rw [blindDeconv_scale_invariance hα, hsol i]

end

end Papers.arxiv_2606_23939
