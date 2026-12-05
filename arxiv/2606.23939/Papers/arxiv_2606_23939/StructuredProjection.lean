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
public import Papers.arxiv_2606_23939.BilevelVarPro
public import PaperLib.Analysis.InnerProductSpace.ChebyshevAffine
import PaperLib.Geometry.Euclidean.MedialAxis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Structured Lower-Level Constraints and Proposition 3.1 (`arXiv:2606.23939`)

This module formalizes Section 3.4 and Proposition 3.1 (`prop:differentiability_optimalconstrained`,
`arxiv_preprint.tex:342–510`) of Zangrando, Venturini, Rinaldi, and Tudisco,
*Constrained Variable Projection for Structured Problems* (`arXiv:2606.23939`):

- **Quadratic completion & $Q$-norm representation**: equivalence between the regularized
  structured lower-level problem
  $\min_{w \in \mathscr{W}} (\|M w - y\|_2^2 + \lambda\|\Omega w\|_2^2)$
  and the $Q$-metric projection $\min_{w \in \mathscr{W}} \|w - \widehat w\|_Q^2$
  (`qNormSq_eq_norm_sqrt_sq`, `structured_obj_quadratic_completion`,
  `isMinOn_structured_iff_mem_qProjSet`);
- **Reduction to the Euclidean Chebyshev projection**: conjugation of $\mathcal{P}_{\mathscr{W}}^Q$
  to the ordinary Euclidean Chebyshev projection via $T = Q^{1/2}$
  (`isChebyshev_image_sqrt`, `qProj_conjugate_chebyshevProj`);
- **Smoothness for affine constraints via Gram-matrix normal equations**: positive definiteness
  of the $Q$-Gram matrix (`gramMatrix_posDef`), closed-form Gram projection formula
  (`qProj_affineSubspace_eq_gram`), and global $C^\infty$-smoothness of $\Pi(M, y)$ when
  $\mathscr{W}$ is an affine subspace (`contDiff_structuredSolMap_of_affineSubspace`);
- **Proposition 3.1 (`proposition_differentiability_optimalconstrained`)**: for a Chebyshev subset
  $\mathscr{W} \subseteq \mathbb{R}^N$, $\lambda > 0$, $N \le m$, and full-rank $\Omega$, the
  map $\Pi : \mathbb{R}^{m \times N} \times \mathbb{R}^m \to \mathbb{R}^N$ is globally
  differentiable if and only if $\mathscr{W}$ is an affine subspace;
- **Positive and negative witnesses**: global smoothness for a coordinate line in $\mathbb{R}^2$
  (`structuredSolMap_euclideanFstAxis_contDiff`) and failure of global differentiability for the
  closed unit interval in $\mathbb{R}^1$ (`structuredSolMap_unitInterval_not_differentiable`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2606_23939

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

public section

/-! ### Private matrix, inner-product, and smoothness helpers -/

private lemma toEuclideanLin_ofLp' {ι N : Type*}
    [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) :
    (M.toEuclideanLin w).ofLp = M *ᵥ w.ofLp := by
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_apply_coord' {ι N : Type*}
    [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) (i : ι) :
    (M.toEuclideanLin w).ofLp i = ∑ j : N, M i j * w.ofLp j := by
  rw [toEuclideanLin_ofLp', Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply' {l m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (w : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := by
  ext i
  simp [Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_eq_transpose' {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (w : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin w, v⟫_ℝ = ⟪w, Mᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin_ofLp']
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sqrt_transpose_eq_self {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
  have hH : (CFC.sqrt Q).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH

/-- The symmetric square root `CFC.sqrt Q` of a real positive-definite matrix `Q` has nonzero
determinant. -/
theorem det_sqrt_ne_zero {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    (CFC.sqrt Q).det ≠ 0 := by
  have hmul : CFC.sqrt Q * (CFC.sqrt Q)ᵀ = Q := hQ.posSemidef.sqrt_mul_transpose_sqrt
  have hdet : (CFC.sqrt Q).det * (CFC.sqrt Q).det = Q.det := by
    have h := congrArg Matrix.det hmul
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  intro h0
  rw [h0, zero_mul] at hdet
  exact hQ.det_pos.ne' hdet.symm

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E ↦ (1 : ℝ)))
  | @insert a t ha ih =>
    have hfn : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det {E : Type*} {N : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ A x i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x).det) := by
  have hdet : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, A x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ ?_
  exact contDiff_const.mul (contDiff_finset_prod fun i _ ↦ hA (σ i) i)

private lemma contDiff_matrix_adjugate {E : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ A x i j)) (k l : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x).adjugate k l) := by
  have hadj : (fun x ↦ (A x).adjugate k l) =
      fun x ↦ ((A x).updateRow l (Pi.single k 1)).det := by
    ext x
    exact Matrix.adjugate_apply (A x) k l
  rw [hadj]
  refine contDiff_matrix_det fun i j ↦ ?_
  by_cases hi : i = l
  · subst hi
    simpa [Matrix.updateRow_self] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E ↦ (Pi.single k (1 : ℝ) : Fin N → ℝ) j))
  · simpa [Matrix.updateRow_ne hi] using hA i j

private lemma contDiff_matrix_inv {E : Type*} {N : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ A x i j))
    (hdet : ∀ x, (A x).det ≠ 0) (k l : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x)⁻¹ k l) := by
  have hinv : (fun x ↦ (A x)⁻¹ k l) = fun x ↦ (A x).det⁻¹ * (A x).adjugate k l := by
    ext x
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv]
  exact ((contDiff_matrix_det hA).inv hdet).mul (contDiff_matrix_adjugate hA k l)

private lemma contDiff_matrix_entry {m N : ℕ} (i : Fin m) (j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin m) (Fin N) ℝ ↦ M i j) := by
  let φ : Matrix (Fin m) (Fin N) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact φ.toContinuousLinearMap.contDiff

private lemma isChebyshev_of_nonempty_closed_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E}
    (hne : s.Nonempty) (hcl : IsClosed s) (hconv : Convex ℝ s) :
    NormedSpace.IsChebyshev s := by
  have hunp : Metric.unpSet s = Set.univ :=
    Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hconv
  rw [NormedSpace.isChebyshev_def]
  intro x
  have hx : x ∈ Metric.unpSet s := by rw [hunp]; trivial
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff] at hx
  have hset : NormedSpace.metricProjSet s x = Metric.metricProjSet s x := by
    ext y
    rw [NormedSpace.mem_metricProjSet_iff, Metric.mem_metricProjSet_iff_dist_eq_infDist]
  simpa [hset] using hx

/-! ### Quadratic completion and $Q$-norm representation -/

/-- For any positive-semidefinite real matrix $Q$, $\|x\|_Q^2 = \|Q^{1/2} x\|_2^2$. -/
theorem qNormSq_eq_norm_sqrt_sq {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℝ (Fin N)) :
    qNormSq Q x = ‖(CFC.sqrt Q).toEuclideanLin x‖ ^ 2 := by
  rw [qNormSq_def, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose',
    sqrt_transpose_eq_self, ← toEuclideanLin_mul_apply']
  have hfac : CFC.sqrt Q * CFC.sqrt Q = Q := by
    simpa [sqrt_transpose_eq_self] using hQ.sqrt_mul_transpose_sqrt
  rw [hfac]

/-- Quadratic completion for the regularized structured lower-level problem
(`arxiv_preprint.tex:345–353`):
$\|M w - y\|_2^2 + \lambda \|\Omega w\|_2^2 = \|w - \widehat w\|_Q^2 +
(\|y\|_2^2 - \|\widehat w\|_Q^2)$,
where $Q = M^\top M + \lambda \Omega^\top \Omega$ and $\widehat w = Q^{-1} M^\top y$. -/
theorem structured_obj_quadratic_completion {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hΩ : IsUnit Ω.det) (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin N)) :
    ‖M.toEuclideanLin w - y‖ ^ 2 + lam * ‖Ω.toEuclideanLin w‖ ^ 2 =
      qNormSq (qMatrix M Ω lam) (w - tikhonovSol Ω lam M y) +
        (‖y‖ ^ 2 - qNormSq (qMatrix M Ω lam) (tikhonovSol Ω lam M y)) := by
  set Q := qMatrix M Ω lam
  set wHat := tikhonovSol Ω lam M y
  have hQ_pd : Q.PosDef := qMatrix_posDef M Ω hlam hΩ
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ_pd.isHermitian
  have hQwHat : Q.toEuclideanLin wHat = Mᵀ.toEuclideanLin y := by
    dsimp only [wHat]
    rw [tikhonovSol_def, ← toEuclideanLin_mul_apply', ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q hQ_unit, Matrix.one_mul]
  have hquad_w : ‖M.toEuclideanLin w‖ ^ 2 + lam * ‖Ω.toEuclideanLin w‖ ^ 2 = qNormSq Q w := by
    rw [qNormSq_def]
    dsimp only [Q]
    rw [qMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, toEuclideanLin_mul_apply', toEuclideanLin_mul_apply',
      ← inner_toEuclideanLin_eq_transpose', ← inner_toEuclideanLin_eq_transpose',
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hinner_wy : ⟪M.toEuclideanLin w, y⟫_ℝ = ⟪w, Q.toEuclideanLin wHat⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_transpose', hQwHat]
  have hinner_symm : ⟪wHat, Q.toEuclideanLin w⟫_ℝ = ⟪w, Q.toEuclideanLin wHat⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_transpose', hQ_symm]
  have hdiff_q : qNormSq Q (w - wHat) =
      qNormSq Q w - 2 * ⟪w, Q.toEuclideanLin wHat⟫_ℝ + qNormSq Q wHat := by
    rw [qNormSq_def, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hinner_symm]
    simp only [qNormSq_def]
    ring
  rw [norm_sub_sq_real, hdiff_q, hinner_wy]
  linarith

/-- Equivalence of structured regularized least-squares minimization and $Q$-metric projection
(`arxiv_preprint.tex:345–353`). -/
theorem isMinOn_structured_iff_mem_qProjSet {m N : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin N))) (M : Matrix (Fin m) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 < lam) (hΩ : IsUnit Ω.det)
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (fun z ↦ ‖M.toEuclideanLin z - y‖ ^ 2 + lam * ‖Ω.toEuclideanLin z‖ ^ 2) W w ∧
      w ∈ W ↔ w ∈ qProjSet W (qMatrix M Ω lam) (tikhonovSol Ω lam M y) := by
  rw [mem_qProjSet_iff]
  constructor
  · rintro ⟨hmin, hwW⟩
    refine ⟨hwW, fun z hz ↦ ?_⟩
    have hle := hmin hz
    change ‖M.toEuclideanLin w - y‖ ^ 2 + lam * ‖Ω.toEuclideanLin w‖ ^ 2 ≤
      ‖M.toEuclideanLin z - y‖ ^ 2 + lam * ‖Ω.toEuclideanLin z‖ ^ 2 at hle
    rw [structured_obj_quadratic_completion M Ω hlam hΩ y w,
      structured_obj_quadratic_completion M Ω hlam hΩ y z] at hle
    linarith
  · rintro ⟨hwW, hle⟩
    refine ⟨fun z hz ↦ ?_, hwW⟩
    change ‖M.toEuclideanLin w - y‖ ^ 2 + lam * ‖Ω.toEuclideanLin w‖ ^ 2 ≤
      ‖M.toEuclideanLin z - y‖ ^ 2 + lam * ‖Ω.toEuclideanLin z‖ ^ 2
    rw [structured_obj_quadratic_completion M Ω hlam hΩ y w,
      structured_obj_quadratic_completion M Ω hlam hΩ y z]
    linarith [hle z hz]

/-! ### Reduction of $Q$-metric projection to Euclidean Chebyshev projection -/

/-- For positive-definite $Q$ and Chebyshev $\mathscr{W} \subseteq \mathbb{R}^N$, the image
$C = Q^{1/2}(\mathscr{W})$ is Chebyshev. -/
theorem isChebyshev_image_sqrt {N : ℕ} {W : Set (EuclideanSpace ℝ (Fin N))}
    (hW : NormedSpace.IsChebyshev W) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    NormedSpace.IsChebyshev ((CFC.sqrt Q).toEuclideanCLE (det_sqrt_ne_zero hQ) '' W) := by
  let T := (CFC.sqrt Q).toEuclideanCLE (det_sqrt_ne_zero hQ)
  have hne : (T '' W).Nonempty := hW.isProximinal.nonempty.image T
  have hcl : IsClosed (T '' W) := T.toHomeomorph.isClosedMap W hW.isClosed
  have hconv : Convex ℝ (T '' W) := hW.convex.linear_image T.toLinearMap
  exact isChebyshev_of_nonempty_closed_convex hne hcl hconv

/-- Conjugation identity between the $Q$-metric projection $\mathcal{P}_{\mathscr{W}}^Q$ and the
ordinary Euclidean Chebyshev projection onto $C = Q^{1/2}(\mathscr{W})$
(`arxiv_preprint.tex:434–453`). -/
theorem qProj_conjugate_chebyshevProj {N : ℕ} {W : Set (EuclideanSpace ℝ (Fin N))}
    (hW : NormedSpace.IsChebyshev W) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    (wHat : EuclideanSpace ℝ (Fin N)) :
    let T := (CFC.sqrt Q).toEuclideanCLE (det_sqrt_ne_zero hQ)
    let hC := isChebyshev_image_sqrt hW hQ
    qProjSet W Q wHat = {T.symm (NormedSpace.chebyshevProj hC (T wHat))} ∧
    qProj W Q wHat = T.symm (NormedSpace.chebyshevProj hC (T wHat)) ∧
    T (qProj W Q wHat) = NormedSpace.chebyshevProj hC (T wHat) := by
  intro T hC
  have hT_norm : ∀ x : EuclideanSpace ℝ (Fin N), qNormSq Q x = ‖T x‖ ^ 2 := fun x ↦ by
    rw [qNormSq_eq_norm_sqrt_sq hQ.posSemidef, Matrix.toEuclideanCLE_apply]
  have hset : qProjSet W Q wHat = {T.symm (NormedSpace.chebyshevProj hC (T wHat))} := by
    ext w
    rw [mem_qProjSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwW, hmin⟩
      have hTw_eq : T w = NormedSpace.chebyshevProj hC (T wHat) := by
        rw [NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le hC]
        refine ⟨⟨w, hwW, rfl⟩, ?_⟩
        rintro _ ⟨z, hzW, rfl⟩
        have hsq : ‖T w - T wHat‖ ^ 2 ≤ ‖T z - T wHat‖ ^ 2 := by
          rw [← map_sub, ← map_sub, ← hT_norm, ← hT_norm]
          exact hmin z hzW
        have hle : ‖T w - T wHat‖ ≤ ‖T z - T wHat‖ := by
          nlinarith [norm_nonneg (T w - T wHat), norm_nonneg (T z - T wHat)]
        rw [norm_sub_rev (T wHat) (T w), norm_sub_rev (T wHat) (T z)]
        exact hle
      simpa using congrArg T.symm hTw_eq
    · rintro rfl
      have hmemC : NormedSpace.chebyshevProj hC (T wHat) ∈ T '' W :=
        NormedSpace.chebyshevProj_mem hC (T wHat)
      rcases hmemC with ⟨w0, hw0W, hw0_eq⟩
      have hw_eq : T.symm (NormedSpace.chebyshevProj hC (T wHat)) = w0 := by
        rw [← hw0_eq, T.symm_apply_apply]
      refine ⟨hw_eq.symm ▸ hw0W, fun z hzW ↦ ?_⟩
      rw [hT_norm, hT_norm, map_sub, map_sub, T.apply_symm_apply]
      have hle : ‖T wHat - NormedSpace.chebyshevProj hC (T wHat)‖ ≤ ‖T wHat - T z‖ :=
        NormedSpace.norm_sub_chebyshevProj_le hC (T wHat) ⟨z, hzW, rfl⟩
      rw [norm_sub_rev (T wHat), norm_sub_rev (T wHat)] at hle
      nlinarith [norm_nonneg (NormedSpace.chebyshevProj hC (T wHat) - T wHat),
        norm_nonneg (T z - T wHat)]
  have hne : (qProjSet W Q wHat).Nonempty := by
    rw [hset]
    exact Set.singleton_nonempty _
  have hproj : qProj W Q wHat = T.symm (NormedSpace.chebyshevProj hC (T wHat)) := by
    rw [qProj_def]
    simp only [hne, ↓reduceDIte]
    have hmem : hne.choose ∈ ({T.symm (NormedSpace.chebyshevProj hC (T wHat))} : Set _) :=
      hset ▸ hne.choose_spec
    exact Set.mem_singleton_iff.mp hmem
  refine ⟨hset, hproj, ?_⟩
  rw [hproj, T.apply_symm_apply]

/-! ### Smoothness for affine subspaces via Gram-matrix normal equations -/

/-- $Q$-weighted Gram matrix $G(Q)_{i j} = \langle v_i, Q v_j \rangle$ for a basis
$v_1, \dots, v_r$ of a linear subspace $\mathscr{L} \subseteq \mathbb{R}^N$
(`arxiv_preprint.tex:398–405`). -/
noncomputable def gramMatrix {N r : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin r → EuclideanSpace ℝ (Fin N)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ ⟪v i, Q.toEuclideanLin (v j)⟫_ℝ

lemma gramMatrix_apply {N r : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin r → EuclideanSpace ℝ (Fin N)) (i j : Fin r) :
    gramMatrix Q v i j = ⟪v i, Q.toEuclideanLin (v j)⟫_ℝ := by
  rfl

/-- For positive-definite $Q$ and linearly independent vectors $v_1, \dots, v_r$, the $Q$-Gram
matrix $G(Q)$ is positive definite (`arxiv_preprint.tex:404–405`). -/
theorem gramMatrix_posDef {N r : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {v : Fin r → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v) :
    (gramMatrix Q v).PosDef := by
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hHerm : (gramMatrix Q v).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, gramMatrix_apply]
    rw [real_inner_comm, inner_toEuclideanLin_eq_transpose', hQ_symm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun {α} hα ↦ ?_⟩
  set u : EuclideanSpace ℝ (Fin N) := ∑ j : Fin r, α j • v j
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hcoeff := (Fintype.linearIndependent_iff.mp hv α hu0)
    exact hα (funext hcoeff)
  have hquad : star α ⬝ᵥ (gramMatrix Q v *ᵥ α) = qNormSq Q u := by
    rw [qNormSq_def]
    simp only [star_trivial, dotProduct, Matrix.mulVec, gramMatrix_apply, u, map_sum, map_smul,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : ⟪v j, Q.toEuclideanLin (v i)⟫_ℝ = ⟪v i, Q.toEuclideanLin (v j)⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_eq_transpose', hQ_symm]
    rw [hsym]
    ring
  rw [hquad, qNormSq_eq_norm_sqrt_sq hQ.posSemidef]
  have hT_ne : (CFC.sqrt Q).toEuclideanLin u ≠ 0 := by
    intro h0
    let T := (CFC.sqrt Q).toEuclideanCLE (det_sqrt_ne_zero hQ)
    have hT0 : T u = 0 := by
      simpa [T, Matrix.toEuclideanCLE_apply] using h0
    exact hu_ne (T.injective (hT0.trans (map_zero T).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr hT_ne)

/-- Normal-equation Gram formula for the $Q$-metric projection onto a nonempty affine subspace
$\mathscr{W} = w_* + \mathscr{L}$ (`arxiv_preprint.tex:382–409`). -/
theorem qProj_affineSubspace_eq_gram {N : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N)))
    {wStar : EuclideanSpace ℝ (Fin N)} (hwStar : wStar ∈ A)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ A.direction)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    (wHat : EuclideanSpace ℝ (Fin N)) :
    let v : Fin r → EuclideanSpace ℝ (Fin N) := fun i ↦ (b i : EuclideanSpace ℝ (Fin N))
    let rhs : Fin r → ℝ := fun i ↦ ⟪wHat - wStar, Q.toEuclideanLin (v i)⟫_ℝ
    let α : Fin r → ℝ := (gramMatrix Q v)⁻¹ *ᵥ rhs
    qProj (A : Set (EuclideanSpace ℝ (Fin N))) Q wHat = wStar + ∑ i : Fin r, α i • v i := by
  intro v rhs α
  have hv_li : LinearIndependent ℝ v := by
    have hsub : Function.Injective (A.direction.subtype) := Subtype.val_injective
    exact b.linearIndependent.map' A.direction.subtype (LinearMap.ker_eq_bot.mpr hsub)
  have hG_pd : (gramMatrix Q v).PosDef := gramMatrix_posDef hQ hv_li
  have hG_unit : IsUnit (gramMatrix Q v).det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hGα : gramMatrix Q v *ᵥ α = rhs := by
    change gramMatrix Q v *ᵥ ((gramMatrix Q v)⁻¹ *ᵥ rhs) = rhs
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG_unit, Matrix.one_mulVec]
  set p : EuclideanSpace ℝ (Fin N) := wStar + ∑ i : Fin r, α i • v i
  have hsum_dir : ∑ i : Fin r, α i • v i ∈ A.direction :=
    Submodule.sum_mem A.direction fun i _ ↦ A.direction.smul_mem (α i) (b i).2
  have hp_mem : p ∈ (A : Set (EuclideanSpace ℝ (Fin N))) := by
    have := AffineSubspace.vadd_mem_of_mem_direction hsum_dir hwStar
    simpa [p, vadd_eq_add, add_comm] using this
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have horth_basis : ∀ i : Fin r, ⟪p - wHat, Q.toEuclideanLin (v i)⟫_ℝ = 0 := by
    intro i
    have hrow : ∑ j : Fin r, ⟪v i, Q.toEuclideanLin (v j)⟫_ℝ * α j =
        ⟪wHat - wStar, Q.toEuclideanLin (v i)⟫_ℝ := by
      have hi := congrFun hGα i
      simpa [Matrix.mulVec, dotProduct, gramMatrix_apply, rhs] using hi
    have h1 : ⟪∑ j : Fin r, α j • v j, Q.toEuclideanLin (v i)⟫_ℝ =
        ∑ j : Fin r, ⟪v i, Q.toEuclideanLin (v j)⟫_ℝ * α j := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : ⟪v j, Q.toEuclideanLin (v i)⟫_ℝ = ⟪v i, Q.toEuclideanLin (v j)⟫_ℝ := by
        rw [real_inner_comm, inner_toEuclideanLin_eq_transpose', hQ_symm]
      rw [real_inner_smul_left, hsym]
      ring
    have hsub : p - wHat = (∑ j : Fin r, α j • v j) - (wHat - wStar) := by
      simp only [p]
      abel
    rw [hsub, inner_sub_left, h1, hrow, sub_self]
  have horth_dir : ∀ u ∈ A.direction, ⟪p - wHat, Q.toEuclideanLin u⟫_ℝ = 0 := by
    intro u hu
    have hrepr : (⟨u, hu⟩ : A.direction) = ∑ i : Fin r, b.repr ⟨u, hu⟩ i • b i :=
      (b.sum_repr ⟨u, hu⟩).symm
    have hu_eq : u = ∑ i : Fin r, b.repr ⟨u, hu⟩ i • v i := by
      have hval :
          (⟨u, hu⟩ : A.direction).1 = (∑ i : Fin r, b.repr ⟨u, hu⟩ i • b i : A.direction).1 :=
        congrArg Subtype.val hrepr
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, v] using hval
    rw [hu_eq, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, inner_smul_right, horth_basis i, mul_zero]
  have hA_cheb : NormedSpace.IsChebyshev (A : Set (EuclideanSpace ℝ (Fin N))) := by
    have hcl : IsClosed (A : Set (EuclideanSpace ℝ (Fin N))) := by
      have heq : (A : Set (EuclideanSpace ℝ (Fin N))) =
          (fun x : EuclideanSpace ℝ (Fin N) ↦ x - wStar) ⁻¹' (A.direction : Set _) := by
        ext x
        constructor
        · intro hx
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hwStar
        · intro hx
          have := AffineSubspace.vadd_mem_of_mem_direction hx hwStar
          simpa [vadd_eq_add, sub_add_cancel] using this
      rw [heq]
      exact (Submodule.isClosed_of_finiteDimensional A.direction).preimage
        (continuous_id.sub continuous_const)
    exact isChebyshev_of_nonempty_closed_convex ⟨wStar, hwStar⟩ hcl A.convex
  have hp_in_set : p ∈ qProjSet (A : Set (EuclideanSpace ℝ (Fin N))) Q wHat := by
    rw [mem_qProjSet_iff]
    refine ⟨hp_mem, fun z hz ↦ ?_⟩
    have hzp_dir : z - p ∈ A.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz hp_mem
    have hsplit : z - wHat = (z - p) + (p - wHat) := by abel
    have hcross : ⟪z - p, Q.toEuclideanLin (p - wHat)⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_toEuclideanLin_eq_transpose', hQ_symm]
      exact horth_dir (z - p) hzp_dir
    have hcross' : ⟪p - wHat, Q.toEuclideanLin (z - p)⟫_ℝ = 0 :=
      horth_dir (z - p) hzp_dir
    have hexp : qNormSq Q (z - wHat) = qNormSq Q (z - p) + qNormSq Q (p - wHat) := by
      rw [hsplit, qNormSq_def, map_add, inner_add_left, inner_add_right, inner_add_right,
        hcross, hcross']
      simp only [qNormSq_def]
      ring
    rw [hexp, qNormSq_eq_norm_sqrt_sq hQ.posSemidef (z - p)]
    linarith [sq_nonneg ‖(CFC.sqrt Q).toEuclideanLin (z - p)‖]
  have hconj := qProj_conjugate_chebyshevProj hA_cheb hQ wHat
  have hsing := hconj.1
  have hproj_eq := hconj.2.1
  rw [hsing, Set.mem_singleton_iff] at hp_in_set
  rw [hproj_eq, hp_in_set]

/-- Easy direction of Proposition 3.1 (`arxiv_preprint.tex:382–414`): if $\mathscr{W}$ is a
nonempty affine subspace, $\lambda > 0$, and $\Omega \in \mathrm{GL}(\mathbb{R}^N)$, then
$\Pi(M, y)$ is globally $C^\infty$-smooth. -/
theorem contDiff_structuredSolMap_of_affineSubspace {m N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 < lam) (hΩ : IsUnit Ω.det) :
    ContDiff ℝ (⊤ : ℕ∞) (structuredSolMap (m := m) (A : Set _) Ω lam) := by
  obtain ⟨wStar, hwStar⟩ := ‹Nonempty A›
  let r := Module.finrank ℝ A.direction
  let b : Module.Basis (Fin r) ℝ A.direction := Module.finBasis ℝ A.direction
  let v : Fin r → EuclideanSpace ℝ (Fin N) := fun i ↦ (b i : EuclideanSpace ℝ (Fin N))
  have hv_li : LinearIndependent ℝ v :=
    b.linearIndependent.map' A.direction.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hQ_smooth : ∀ a c : Fin N,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          qMatrix p.1 Ω lam a c) := by
    intro a c
    have heq : (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          qMatrix p.1 Ω lam a c) =
        fun p ↦ (∑ i : Fin m, p.1 i a * p.1 i c) + lam * (Ωᵀ * Ω) a c := by
      ext p
      simp [qMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    refine (ContDiff.sum fun i _ ↦ ?_).add contDiff_const
    exact ((contDiff_matrix_entry i a).comp contDiff_fst).mul
      ((contDiff_matrix_entry i c).comp contDiff_fst)
  have hQ_det_ne : ∀ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
      (qMatrix p.1 Ω lam).det ≠ 0 := fun p ↦ (qMatrix_posDef p.1 Ω hlam hΩ).det_pos.ne'
  have hQinv_smooth : ∀ a c : Fin N,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          (qMatrix p.1 Ω lam)⁻¹ a c) :=
    contDiff_matrix_inv hQ_smooth hQ_det_ne
  have hwHat_coord_smooth : ∀ k : Fin N,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          (tikhonovSol Ω lam p.1 p.2).ofLp k) := by
    intro k
    have heq : (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          (tikhonovSol Ω lam p.1 p.2).ofLp k) =
        fun p ↦ ∑ l : Fin N,
          (qMatrix p.1 Ω lam)⁻¹ k l * ∑ i : Fin m, p.1 i l * p.2.ofLp i := by
      ext p
      rw [tikhonovSol_def, toEuclideanLin_mul_apply', toEuclideanLin_apply_coord']
      simp only [toEuclideanLin_apply_coord', Matrix.transpose_apply]
    rw [heq]
    refine ContDiff.sum fun l _ ↦ (hQinv_smooth k l).mul (ContDiff.sum fun i _ ↦ ?_)
    exact ((contDiff_matrix_entry i l).comp contDiff_fst).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd)
  have hG_smooth : ∀ i j : Fin r,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          gramMatrix (qMatrix p.1 Ω lam) v i j) := by
    intro i j
    have heq : (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          gramMatrix (qMatrix p.1 Ω lam) v i j) =
        fun p ↦ ∑ a : Fin N, ∑ c : Fin N,
          (v i).ofLp a * qMatrix p.1 Ω lam a c * (v j).ofLp c := by
      ext p
      rw [gramMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, toEuclideanLin_apply_coord', Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [heq]
    refine ContDiff.sum fun a _ ↦ ContDiff.sum fun c _ ↦ ?_
    exact (contDiff_const.mul (hQ_smooth a c)).mul contDiff_const
  have hG_det_ne : ∀ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
      (gramMatrix (qMatrix p.1 Ω lam) v).det ≠ 0 := fun p ↦
    (gramMatrix_posDef (qMatrix_posDef p.1 Ω hlam hΩ) hv_li).det_pos.ne'
  have hGinv_smooth : ∀ i j : Fin r,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          (gramMatrix (qMatrix p.1 Ω lam) v)⁻¹ i j) :=
    contDiff_matrix_inv hG_smooth hG_det_ne
  have hrhs_smooth : ∀ j : Fin r,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          ⟪tikhonovSol Ω lam p.1 p.2 - wStar, (qMatrix p.1 Ω lam).toEuclideanLin (v j)⟫_ℝ) := by
    intro j
    have heq : (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          ⟪tikhonovSol Ω lam p.1 p.2 - wStar, (qMatrix p.1 Ω lam).toEuclideanLin (v j)⟫_ℝ) =
        fun p ↦ ∑ a : Fin N, ∑ c : Fin N,
          ((tikhonovSol Ω lam p.1 p.2).ofLp a - wStar.ofLp a) *
            qMatrix p.1 Ω lam a c * (v j).ofLp c := by
      ext p
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, toEuclideanLin_apply_coord', PiLp.sub_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [heq]
    refine ContDiff.sum fun a _ ↦ ContDiff.sum fun c _ ↦ ?_
    exact (((hwHat_coord_smooth a).sub contDiff_const).mul (hQ_smooth a c)).mul contDiff_const
  have hα_smooth : ∀ i : Fin r,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          ((gramMatrix (qMatrix p.1 Ω lam) v)⁻¹ *ᵥ
            fun j ↦ ⟪tikhonovSol Ω lam p.1 p.2 - wStar,
              (qMatrix p.1 Ω lam).toEuclideanLin (v j)⟫_ℝ) i) := by
    intro i
    have heq : (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) ↦
          ((gramMatrix (qMatrix p.1 Ω lam) v)⁻¹ *ᵥ
            fun j ↦ ⟪tikhonovSol Ω lam p.1 p.2 - wStar,
              (qMatrix p.1 Ω lam).toEuclideanLin (v j)⟫_ℝ) i) =
        fun p ↦ ∑ j : Fin r,
          (gramMatrix (qMatrix p.1 Ω lam) v)⁻¹ i j *
            ⟪tikhonovSol Ω lam p.1 p.2 - wStar, (qMatrix p.1 Ω lam).toEuclideanLin (v j)⟫_ℝ := by
      ext p
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiff.sum fun j _ ↦ (hGinv_smooth i j).mul (hrhs_smooth j)
  have hmap_eq : structuredSolMap (m := m) (A : Set _) Ω lam =
      fun p ↦ wStar + ∑ i : Fin r,
        (((gramMatrix (qMatrix p.1 Ω lam) v)⁻¹ *ᵥ
          fun j ↦ ⟪tikhonovSol Ω lam p.1 p.2 - wStar,
            (qMatrix p.1 Ω lam).toEuclideanLin (v j)⟫_ℝ) i) • v i := by
    ext ⟨M, y⟩ k
    have hform := qProj_affineSubspace_eq_gram A hwStar b (qMatrix_posDef M Ω hlam hΩ)
      (tikhonovSol Ω lam M y)
    rw [structuredSolMap_def, hform]
  rw [hmap_eq]
  refine contDiff_const.add ?_
  exact ContDiff.sum fun i _ ↦ (hα_smooth i).smul contDiff_const

/-! ### Proposition 3.1: Differentiability characterization for constrained problems -/

private def canonicalTallMatrix (m N : ℕ) : Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then (1 : ℝ) else 0

private lemma transpose_mul_canonicalTallMatrix {m N : ℕ} (hNm : N ≤ m) :
    (canonicalTallMatrix m N)ᵀ * canonicalTallMatrix m N = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, canonicalTallMatrix, Matrix.of_apply,
    Matrix.one_apply]
  let i₀ : Fin m := Fin.castLE hNm j
  rw [Finset.sum_eq_single i₀]
  · by_cases hjk : j = k
    · subst hjk
      simp [i₀]
    · have hval : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
      simp [i₀, hjk, hval]
  · intro i _ hi
    have hne : i.val ≠ j.val := fun h ↦ hi (Fin.ext h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- **Proposition 3.1** (`prop:differentiability_optimalconstrained`,
`arxiv_preprint.tex:356–366`):
Let $\mathscr{W} \subseteq \mathbb{R}^N$ be a Chebyshev subset, let $\lambda > 0$, $N \le m$,
and $\Omega \in \mathrm{GL}(\mathbb{R}^N)$. Then the constrained lower-level solution map
$\Pi : \mathbb{R}^{m \times N} \times \mathbb{R}^m \to \mathbb{R}^N$,
$\Pi(M, y) = \mathcal{P}_{\mathscr{W}}^{Q(M)}(\widehat w(M, y))$, is differentiable everywhere if
and only if $\mathscr{W}$ is an affine subspace of $\mathbb{R}^N$. -/
theorem proposition_differentiability_optimalconstrained {m N : ℕ} (hNm : N ≤ m)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hW : NormedSpace.IsChebyshev W)
    (Ω : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 < lam) (hΩ : IsUnit Ω.det) :
    Differentiable ℝ (structuredSolMap (m := m) W Ω lam) ↔
      ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N)), (A : Set _) = W := by
  constructor
  · intro hdiff
    set M₀ : Matrix (Fin m) (Fin N) ℝ := canonicalTallMatrix m N
    set Q₀ : Matrix (Fin N) (Fin N) ℝ := qMatrix M₀ Ω lam
    have hQ₀_pd : Q₀.PosDef := qMatrix_posDef M₀ Ω hlam hΩ
    have hQ₀_unit : IsUnit Q₀.det := isUnit_iff_ne_zero.mpr hQ₀_pd.det_pos.ne'
    let R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (M₀ * Q₀).toEuclideanLin.toContinuousLinearMap
    have hLR : ∀ z : EuclideanSpace ℝ (Fin N), tikhonovSol Ω lam M₀ (R z) = z := by
      intro z
      rw [tikhonovSol_def]
      change (Q₀⁻¹ * M₀ᵀ).toEuclideanLin ((M₀ * Q₀).toEuclideanLin z) = z
      rw [← toEuclideanLin_mul_apply']
      have hprod : (Q₀⁻¹ * M₀ᵀ) * (M₀ * Q₀) = 1 := by
        calc
          (Q₀⁻¹ * M₀ᵀ) * (M₀ * Q₀)
              = Q₀⁻¹ * ((M₀ᵀ * M₀) * Q₀) := by simp [Matrix.mul_assoc]
          _ = Q₀⁻¹ * (1 * Q₀) := by rw [transpose_mul_canonicalTallMatrix hNm]
          _ = Q₀⁻¹ * Q₀ := by rw [Matrix.one_mul]
          _ = 1 := Matrix.nonsing_inv_mul Q₀ hQ₀_unit
      rw [hprod]
      ext i
      simp
    have hqProj_eq : qProj W Q₀ = fun z ↦ structuredSolMap W Ω lam (M₀, R z) := by
      ext z i
      rw [structuredSolMap_def, hLR z]
    have hqProj_diff : Differentiable ℝ (qProj W Q₀) := by
      rw [hqProj_eq]
      have harg : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ (M₀, R z)) :=
        (differentiable_const M₀).prodMk R.differentiable
      exact hdiff.comp harg
    let T := (CFC.sqrt Q₀).toEuclideanCLE (det_sqrt_ne_zero hQ₀_pd)
    have hC : NormedSpace.IsChebyshev (T '' W) := isChebyshev_image_sqrt hW hQ₀_pd
    have hPC_eq : NormedSpace.chebyshevProj hC = fun x ↦ T (qProj W Q₀ (T.symm x)) := by
      funext x
      have hconj := (qProj_conjugate_chebyshevProj hW hQ₀_pd (T.symm x)).2.2
      change T (qProj W Q₀ (T.symm x)) = NormedSpace.chebyshevProj hC (T (T.symm x)) at hconj
      rw [T.apply_symm_apply] at hconj
      exact hconj.symm
    have hPC_diff : Differentiable ℝ (NormedSpace.chebyshevProj hC) := by
      rw [hPC_eq]
      exact T.differentiable.comp (hqProj_diff.comp T.symm.differentiable)
    obtain ⟨A_C, hA_C⟩ := (NormedSpace.differentiable_chebyshevProj_iff_isAffine hC).mp hPC_diff
    refine ⟨A_C.map T.symm.toLinearEquiv.toAffineMap, ?_⟩
    ext w
    change w ∈ T.symm '' (A_C : Set _) ↔ w ∈ W
    rw [hA_C]
    constructor
    · rintro ⟨_, ⟨u, huW, rfl⟩, rfl⟩
      simpa using huW
    · intro hwW
      exact ⟨T w, ⟨w, hwW, rfl⟩, T.symm_apply_apply w⟩
  · rintro ⟨A, rfl⟩
    have : Nonempty A := by
      obtain ⟨c, hc⟩ := hW.isProximinal.nonempty
      exact ⟨⟨c, hc⟩⟩
    exact (contDiff_structuredSolMap_of_affineSubspace (m := m) A Ω hlam hΩ).differentiable
      (by simp)

/-! ### Positive and negative witnesses for Proposition 3.1 -/

/-- Positive witness: when $\mathscr{W}$ is the first coordinate line in $\mathbb{R}^2$,
$\Pi(M, y)$ is globally $C^\infty$-smooth and differentiable. -/
theorem structuredSolMap_euclideanFstAxis_contDiff :
    ContDiff ℝ (⊤ : ℕ∞)
      (structuredSolMap (m := 2) (NormedSpace.euclideanFstAxisSubmodule : Set _)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) := by
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    NormedSpace.euclideanFstAxisSubmodule.toAffineSubspace
  have : Nonempty A := ⟨⟨0, NormedSpace.euclideanFstAxisSubmodule.zero_mem⟩⟩
  have h1 : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  exact contDiff_structuredSolMap_of_affineSubspace (m := 2) A 1 one_pos h1

/-- Positive differentiability witness for Proposition 3.1. -/
theorem structuredSolMap_euclideanFstAxis_differentiable :
    Differentiable ℝ
      (structuredSolMap (m := 2) (NormedSpace.euclideanFstAxisSubmodule : Set _)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) :=
  structuredSolMap_euclideanFstAxis_contDiff.differentiable (by simp)

/-- Negative witness: for the closed unit interval $\{w \in \mathbb{R}^1 : w_0 \in [0, 1]\}$,
the set is Chebyshev but $\Pi(M, y)$ is not globally differentiable. -/
theorem structuredSolMap_unitInterval_not_differentiable :
    let W : Set (EuclideanSpace ℝ (Fin 1)) := {w | w.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    NormedSpace.IsChebyshev W ∧
    ¬ Differentiable ℝ (structuredSolMap (m := 1) W (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) := by
  intro W
  have hW_ne : W.Nonempty := ⟨0, by simp [W]⟩
  have hW_cl : IsClosed W :=
    isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hW_conv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hW_cheb : NormedSpace.IsChebyshev W :=
    isChebyshev_of_nonempty_closed_convex hW_ne hW_cl hW_conv
  refine ⟨hW_cheb, ?_⟩
  have h1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ).det := by simp
  rw [proposition_differentiability_optimalconstrained (le_refl 1) hW_cheb 1 one_pos h1]
  rintro ⟨A, hA⟩
  let e0 : EuclideanSpace ℝ (Fin 1) := 0
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have h0 : e0 ∈ A := by rw [← SetLike.mem_coe, hA]; simp [W, e0]
  have h1_mem : e1 ∈ A := by rw [← SetLike.mem_coe, hA]; simp [W, e1]
  have hdir : e1 ∈ A.direction := by
    simpa [e0, vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1_mem h0
  have h2_mem : (2 : ℝ) • e1 ∈ A := by
    have := AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem (2 : ℝ) hdir) h0
    simpa [e0, vadd_eq_add] using this
  have h2_W : (2 : ℝ) • e1 ∈ W := by rwa [← hA]
  have h2_le : (2 : ℝ) ≤ 1 := by simpa [W, e1] using h2_W.2
  norm_num at h2_le

end

end Papers.arxiv_2606_23939
