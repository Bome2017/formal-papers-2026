module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanie Schreiber, Tyrus Berry, Zeeshan
   Ahmed, "Orthogonal Dendritic Intrinsic Networks: An Architecture for Significance-Ordered,
   Orthogonal Latent Spaces", arXiv:2607.05653 (v1), https://arxiv.org/abs/2607.05653. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05653.StandardPCA
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Matrix.Order

/-!
# Orthogonal Projector Lemma and Variance–Reconstruction Equivalence

Formalizes Appendix A.2 (`\label{lem:orth_projector}` / `\label{lem:projection}`, lines 582–659,
and Theorem at lines 662–678) and the Section 3.1 Proposition (lines 196–198) of
`arXiv:2607.05653v1`:
1. Exact trace and positive-semidefinite splitting of the reconstruction objective
   `mseLoss X W = ((1 - P) * (Xᵀ * X)).trace + ((P - W * Wᵀ) * (P - W * Wᵀ) * (Xᵀ * X)).trace`
   and `((P - W * Wᵀ) * (P - W * Wᵀ) * (Xᵀ * X)).trace ≥ 0` via
   `Matrix.PosSemidef.trace_mul_nonneg`.
2. Universal MSE lower bound `‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 ≤ mseLoss X W` and
   exact attainment at `W = V_{[k]} * Q` (`IsLeast`).
3. Repaired orthogonal-projector and column-orthonormality lemma under `k ≤ X.rank`, together
   with the unconditional algebraic step (`W * Wᵀ = P` and `W.rank = k` imply
   `W.IsOrthonormalCols`).
4. Solution-set equivalence and complementary optimal-value relationship between minimum-MSE
   reconstruction and maximum-variance PCA.

## Main declarations

* `mseLoss_eq_trace_one_sub_proj_add`, `mseLoss_ge_trace_one_sub_proj`: Appendix A.2 trace and
  PSD splitting of `mseLoss`.
* `mseLoss_ge_tail_sum_sq_singularValues`, `mseLoss_prefixCols_mul_orthogonal`,
  `isLeast_mseLoss`: global minimum value of `mseLoss`.
* `isOrthonormalCols_of_projector_of_rank_eq`,
  `mseLoss_minimizer_isProjector_and_isOrthonormalCols`: Lemma `\label{lem:orth_projector}`.
* `mseLoss_minimizer_iff_pcaVariance_maximizer`, `mseLoss_eq_min_iff_exists_orthogonal`:
  equivalence between PCA variance maximization and MSE reconstruction minimization.

## Source correspondence

* `ODIN_JMLR.tex` (`arXiv:2607.05653v1`), lines 195–201 and
  Appendix A.2 lines 578–678 (`\label{lem:orth_projector}`, `\label{lem:projection}`).

## Formalization notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for the rank condition
`k ≤ X.rank` in Lemma 7 and the complementary value identity
`min mseLoss = ‖X‖ ^ 2 - max pcaVariance` in Proposition 2 and Theorem 8.
-/

public section

namespace Papers.arxiv_2607_05653

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section ProjectorAndEquivalence

private lemma starProjection_congr {n : ℕ}
    {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : S₁ = S₂) :
    (S₁.starProjection : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      S₂.starProjection := by
  subst h
  rfl

/-- Builds an orthonormal-column matrix `Q : Matrix (Fin n) (Fin r) ℝ` spanning a submodule
`S : Submodule ℝ (EuclideanSpace ℝ (Fin n))` with `r = Module.finrank ℝ S`. -/
theorem exists_orthonormalBasisMatrix_submodule {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ Q : Matrix (Fin n) (Fin (Module.finrank ℝ S)) ℝ,
      Q.IsOrthonormalCols ∧ LinearMap.range Q.toEuclideanLin = S := by
  let b := stdOrthonormalBasis ℝ S
  let Q : Matrix (Fin n) (Fin (Module.finrank ℝ S)) ℝ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hQcol :
      ∀ j, Q.toEuclideanLin (EuclideanSpace.single j 1) =
        (b j : EuclideanSpace ℝ (Fin n)) := by
    intro j
    ext i
    simp [Q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have hQorth : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b'
    have hinner : (Qᵀ * Q) a b' = ⟪b a, b b'⟫_ℝ := by
      rw [Submodule.coe_inner]
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  have hrange : LinearMap.range Q.toEuclideanLin = S := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩
      have hy : y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul, hQcol j]
        exact Submodule.smul_mem _ _ (b j).2
    · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hQorth.rank_eq]
  exact ⟨Q, hQorth, hrange⟩

private lemma exists_orthonormalBasisMatrix_with_first {n k : ℕ} (hk : 1 ≤ k)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hdim : Module.finrank ℝ S = k)
    {u : EuclideanSpace ℝ (Fin n)} (huS : u ∈ S) (hunorm : ‖u‖ = 1) :
    ∃ (Q' : Matrix (Fin n) (Fin (k - 1)) ℝ) (Q'' : Matrix (Fin n) (Fin k) ℝ),
      Q'.IsOrthonormalCols ∧ Q''.IsOrthonormalCols ∧
        LinearMap.range Q''.toEuclideanLin = S ∧
        (∀ i : Fin n, Q'' i ⟨0, hk⟩ = u.ofLp i) ∧
        (∀ j : Fin (k - 1), ∀ i : Fin n, Q'' i ⟨j.1 + 1, by omega⟩ = Q' i j) := by
  let Lu : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {u}
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := S ⊓ Luᗮ
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hunorm
  have hLu_dim : Module.finrank ℝ Lu = 1 := finrank_span_singleton hu0
  have hLu_le : Lu ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huS)
  have hS'_dim : Module.finrank ℝ S' = k - 1 := by
    have hinf : Lu ⊓ S' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx1 : x ∈ Lu := hx.1
      have hx2 : x ∈ Luᗮ := hx.2.2
      exact (Submodule.mem_bot ℝ).mpr
        (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' Lu x).mp hx2 x hx1))
    have hsup : Lu ⊔ S' = S := by
      refine le_antisymm (sup_le hLu_le inf_le_left) ?_
      intro x hx
      have hproj : Lu.starProjection x ∈ Lu := Lu.starProjection_apply_mem x
      have horth : x - Lu.starProjection x ∈ Luᗮ := Lu.sub_starProjection_mem_orthogonal x
      have hinS : x - Lu.starProjection x ∈ S := S.sub_mem hx (hLu_le hproj)
      have hsum : Lu.starProjection x + (x - Lu.starProjection x) = x := add_sub_cancel _ _
      rw [← hsum]
      exact Submodule.add_mem_sup hproj ⟨hinS, horth⟩
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Lu S'
    rw [hsup, hinf, finrank_bot, add_zero, hdim, hLu_dim] at hadd
    omega
  obtain ⟨Q'₀, hQ'₀_orth, hQ'₀_range⟩ := exists_orthonormalBasisMatrix_submodule S'
  let Q' : Matrix (Fin n) (Fin (k - 1)) ℝ := Q'₀.submatrix id (finCongr hS'_dim.symm)
  have hQ'_orth : Q'.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ'₀_orth)
      (finCongr hS'_dim.symm a)) (finCongr hS'_dim.symm b)
    simpa only [Q', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Equiv.apply_eq_iff_eq] using hab
  have hQ'_range : LinearMap.range Q'.toEuclideanLin = S' := by
    rw [← hQ'₀_range]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩
      let y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ S')) :=
        WithLp.toLp 2 (fun j ↦ y.ofLp (finCongr hS'_dim j))
      refine ⟨y₀, ?_⟩
      ext i
      simp only [Q', y₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp (finCongr hS'_dim.symm)
        (fun a ↦ Q'₀ i a * y.ofLp (finCongr hS'_dim a))).symm.trans
        (Finset.sum_congr rfl fun a _ ↦ by simp)
    · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hQ'_orth.rank_eq, hQ'₀_orth.rank_eq,
        hS'_dim]
  let Q'' : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
    if hj : j.1 = 0 then u.ofLp i else Q' i ⟨j.1 - 1, by omega⟩
  have hQ''_col0 : ∀ i, Q'' i ⟨0, hk⟩ = u.ofLp i := fun i ↦ by simp [Q'']
  have hQ''_colSucc : ∀ (j : Fin (k - 1)) (i : Fin n), Q'' i ⟨j.1 + 1, by omega⟩ = Q' i j := by
    intro j i
    simp [Q'']
  have hQ'col_mem : ∀ j : Fin (k - 1),
      (WithLp.toLp 2 (fun i ↦ Q' i j) : EuclideanSpace ℝ (Fin n)) ∈ S' := fun j ↦ by
    rw [← hQ'_range]
    refine ⟨EuclideanSpace.single j 1, ?_⟩
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have hQ''_orth : Q''.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · have hab : a = b := Fin.ext (ha.trans hb.symm)
      subst hab
      simp only [↓reduceIte, ↓reduceDIte, Matrix.transpose_apply, Matrix.of_apply, Q'', ha]
      simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← sq] using
        (by rw [hunorm, one_pow] : ‖u‖ ^ 2 = 1)
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      let jb : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
      have hmem : (WithLp.toLp 2 (fun i ↦ Q' i jb) : EuclideanSpace ℝ (Fin n)) ∈ Luᗮ :=
        (hQ'col_mem jb).2
      have h0 : ⟪WithLp.toLp 2 (fun i ↦ Q' i jb), u⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton u)) hmem
      simpa [Q'', ha, hb, jb, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h0
    · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      let ja : Fin (k - 1) := ⟨a.1 - 1, by omega⟩
      have hmem : (WithLp.toLp 2 (fun i ↦ Q' i ja) : EuclideanSpace ℝ (Fin n)) ∈ Luᗮ :=
        (hQ'col_mem ja).2
      have h0 : ⟪u, WithLp.toLp 2 (fun i ↦ Q' i ja)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton u)) hmem
      simpa [Q'', ha, hb, ja, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h0
    · let ja : Fin (k - 1) := ⟨a.1 - 1, by omega⟩
      let jb : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
      have heq : (a = b) ↔ (ja = jb) := by
        simp only [Fin.ext_iff, ja, jb]
        omega
      have hab' := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ'_orth) ja) jb
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ← heq] at hab'
      simpa [Q'', ha, hb, ja, jb] using hab'
  have hQ''_range : LinearMap.range Q''.toEuclideanLin = S := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩
      have hy : y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
        subst hj0
        have heq : Q''.toEuclideanLin (EuclideanSpace.single ⟨0, hk⟩ 1) = u := by
          ext i
          simp [Q'', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
        exact heq ▸ huS
      · let j' : Fin (k - 1) := ⟨j.1 - 1, by omega⟩
        have heq : Q''.toEuclideanLin (EuclideanSpace.single j 1) =
            WithLp.toLp 2 (fun i ↦ Q' i j') := by
          ext i
          simp [Q'', j', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single,
            Function.swap, hj]
        exact heq ▸ (hQ'col_mem j').1
    · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hQ''_orth.rank_eq, hdim]
  exact ⟨Q', Q'', hQ'_orth, hQ''_orth, hQ''_range, hQ''_col0, hQ''_colSucc⟩

/-- Algebraic projection splitting (Appendix A.2, lines 591–649): for any
`X : Matrix (Fin N) (Fin n) ℝ`, `W : Matrix (Fin n) (Fin k) ℝ`, and orthogonal projector
`P = Q * Qᵀ` onto `LinearMap.range W.toEuclideanLin`,
`mseLoss X W = ((1 - P) * (Xᵀ * X)).trace + ‖X * (P - W * Wᵀ)‖ ^ 2`. -/
theorem mseLoss_eq_trace_one_sub_proj_add {N n k r : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range W.toEuclideanLin) :
    let P : Matrix (Fin n) (Fin n) ℝ := Q * Qᵀ
    mseLoss X W = ((1 - P) * (Xᵀ * X)).trace + ‖X * (P - W * Wᵀ)‖ ^ 2 := by
  intro P
  have hP_proj : LinearMap.toContinuousLinearMap P.toEuclideanLin =
      (LinearMap.range W.toEuclideanLin).starProjection :=
    hQ.toEuclideanLin_mul_transpose_eq_starProjection.trans (starProjection_congr hrange)
  have hPW : P * W = W := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hmem : W.toEuclideanLin x ∈ LinearMap.range W.toEuclideanLin := ⟨x, rfl⟩
    have hfix := Submodule.starProjection_eq_self_iff.mpr hmem
    have hcomp : (P * W).toEuclideanLin x = P.toEuclideanLin (W.toEuclideanLin x) := by
      ext i
      exact (congrFun (Matrix.mulVec_mulVec x.ofLp P W) i).symm
    rw [hcomp]
    exact (ContinuousLinearMap.ext_iff.mp hP_proj (W.toEuclideanLin x)).trans hfix
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hWWt_symm : (W * Wᵀ)ᵀ = W * Wᵀ := by simp [Matrix.transpose_mul]
  have hP_idem : P * P = P := by
    calc
      P * P = Q * (Qᵀ * Q) * Qᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
  have h1PA : (1 - P) * (W * Wᵀ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hPW, sub_self]
  have hA1P : (W * Wᵀ) * (1 - P) = 0 := by
    have ht := congrArg Matrix.transpose h1PA
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP_symm, hWWt_symm,
      Matrix.transpose_zero] at ht
    exact ht
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP_idem]
    abel
  have hPA1P : (1 - P) * (P - W * Wᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hP_idem, sub_self, h1PA, sub_zero]
  have hA1PP : (P - W * Wᵀ) * (1 - P) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, hA1P, sub_zero]
  have hsq : (1 - W * Wᵀ) * (1 - W * Wᵀ) = (1 - P) + (P - W * Wᵀ) * (P - W * Wᵀ) := by
    have hsplit : 1 - W * Wᵀ = (1 - P) + (P - W * Wᵀ) := by abel
    rw [hsplit, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1P_idem, hPA1P, hA1PP,
      add_zero, zero_add]
  have htr : mseLoss X W = ((1 - W * Wᵀ) * (1 - W * Wᵀ) * (Xᵀ * X)).trace := by
    rw [mseLoss_eq_trace]
    have hM : Xᵀ - W * Wᵀ * Xᵀ = (1 - W * Wᵀ) * Xᵀ := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [hM, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hWWt_symm,
      Matrix.transpose_transpose]
    calc
      ((X * (1 - W * Wᵀ)) * ((1 - W * Wᵀ) * Xᵀ)).trace
          = (((1 - W * Wᵀ) * Xᵀ * X) * (1 - W * Wᵀ)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ((1 - W * Wᵀ) * (1 - W * Wᵀ) * (Xᵀ * X)).trace := by
            rw [Matrix.trace_mul_comm _ (1 - W * Wᵀ)]
            simp only [Matrix.mul_assoc]
  have hdiff_symm : (P - W * Wᵀ)ᵀ = P - W * Wᵀ := by
    rw [Matrix.transpose_sub, hP_symm, hWWt_symm]
  have hnorm_diff : ‖X * (P - W * Wᵀ)‖ ^ 2 = ((P - W * Wᵀ) * (P - W * Wᵀ) * (Xᵀ * X)).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hdiff_symm]
    calc
      ((P - W * Wᵀ) * Xᵀ * (X * (P - W * Wᵀ))).trace
          = (((P - W * Wᵀ) * Xᵀ * X) * (P - W * Wᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P - W * Wᵀ) * ((P - W * Wᵀ) * Xᵀ * X)).trace := by
            rw [Matrix.trace_mul_comm _ (P - W * Wᵀ)]
      _ = ((P - W * Wᵀ) * (P - W * Wᵀ) * (Xᵀ * X)).trace := by simp only [Matrix.mul_assoc]
  rw [htr, hsq, Matrix.add_mul, Matrix.trace_add, hnorm_diff]

/-- Positive-semidefinite trace form of the Appendix A.2 lower bound (lines 644–652):
`((P - W * Wᵀ) * (P - W * Wᵀ)).PosSemidef`, `(Xᵀ * X).PosSemidef`, and
`((1 - P) * (Xᵀ * X)).trace ≤ mseLoss X W`, with equality iff `X * (P - W * Wᵀ) = 0`. -/
theorem mseLoss_ge_trace_one_sub_proj {N n k r : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range W.toEuclideanLin) :
    let P : Matrix (Fin n) (Fin n) ℝ := Q * Qᵀ
    ((P - W * Wᵀ) * (P - W * Wᵀ)).PosSemidef ∧ (Xᵀ * X).PosSemidef ∧
      ((1 - P) * (Xᵀ * X)).trace ≤ mseLoss X W ∧
      (mseLoss X W = ((1 - P) * (Xᵀ * X)).trace ↔ X * (P - W * Wᵀ) = 0) := by
  intro P
  have hsym : (P - W * Wᵀ)ᴴ = P - W * Wᵀ := by
    simp [P, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_mul]
  have hpsd1 : ((P - W * Wᵀ) * (P - W * Wᵀ)).PosSemidef := by
    simpa only [hsym] using Matrix.posSemidef_conjTranspose_mul_self (P - W * Wᵀ)
  have hpsd2 : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hsplit := mseLoss_eq_trace_one_sub_proj_add X W hQ hrange
  dsimp only at hsplit
  have hnonneg : 0 ≤ ((P - W * Wᵀ) * (P - W * Wᵀ) * (Xᵀ * X)).trace :=
    hpsd1.trace_mul_nonneg hpsd2
  refine ⟨hpsd1, hpsd2, by linarith [hsplit, sq_nonneg ‖X * (P - W * Wᵀ)‖], ?_⟩
  constructor
  · intro heq
    have h0 : ‖X * (P - W * Wᵀ)‖ ^ 2 = 0 := by linarith [hsplit, heq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro h0
    rw [hsplit, h0, norm_zero, zero_pow two_ne_zero, add_zero]

private lemma trace_mul_transpose_mul_eq_pcaVariance {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    (W * Wᵀ * (Xᵀ * X)).trace = pcaVariance X W := by
  rw [pcaVariance_def]
  calc
    (W * Wᵀ * (Xᵀ * X)).trace = (W * (Wᵀ * (Xᵀ * X))).trace := by simp only [Matrix.mul_assoc]
    _ = (Wᵀ * (Xᵀ * X) * W).trace := by rw [Matrix.trace_mul_comm W]

private lemma trace_one_sub_mul_transpose_eq {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    ((1 - W * Wᵀ) * (Xᵀ * X)).trace = ‖X‖ ^ 2 - pcaVariance X W := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_mul_transpose_mul_eq_pcaVariance]
  congr 1
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma mseLoss_eq_norm_sq_sub_pcaVariance_of_isOrthonormalCols {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) {W : Matrix (Fin n) (Fin k) ℝ} (hW : W.IsOrthonormalCols) :
    mseLoss X W = ‖X‖ ^ 2 - pcaVariance X W := by
  have hW_idem : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ := by
    calc
      W * Wᵀ * (W * Wᵀ) = W * (Wᵀ * W) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hW, Matrix.mul_one]
  have hM : Xᵀ - W * Wᵀ * Xᵀ = (1 - W * Wᵀ) * Xᵀ := by rw [Matrix.sub_mul, Matrix.one_mul]
  have hWsym : (W * Wᵀ)ᵀ = W * Wᵀ := by simp [Matrix.transpose_mul]
  have hid : (1 - W * Wᵀ) * (1 - W * Wᵀ) = 1 - W * Wᵀ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hW_idem]
    abel
  rw [mseLoss_eq_trace, hM, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    hWsym, Matrix.transpose_transpose]
  have hcyc : ((X * (1 - W * Wᵀ)) * ((1 - W * Wᵀ) * Xᵀ)).trace =
      ((1 - W * Wᵀ) * (Xᵀ * X)).trace := by
    calc
      ((X * (1 - W * Wᵀ)) * ((1 - W * Wᵀ) * Xᵀ)).trace
          = (((1 - W * Wᵀ) * Xᵀ * X) * (1 - W * Wᵀ)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ((1 - W * Wᵀ) * (1 - W * Wᵀ) * (Xᵀ * X)).trace := by
            rw [Matrix.trace_mul_comm _ (1 - W * Wᵀ)]
            simp only [Matrix.mul_assoc]
      _ = ((1 - W * Wᵀ) * (Xᵀ * X)).trace := by rw [hid]
  rw [hcyc, trace_one_sub_mul_transpose_eq]

/-- Universal MSE lower bound: for every `X : Matrix (Fin N) (Fin n) ℝ` and every
`W : Matrix (Fin n) (Fin k) ℝ`, `‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 ≤ mseLoss X W`. -/
theorem mseLoss_ge_tail_sum_sq_singularValues {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 ≤ mseLoss X W := by
  let S := LinearMap.range W.toEuclideanLin
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormalBasisMatrix_submodule S
  have hsplit := mseLoss_eq_trace_one_sub_proj_add X W hQ hrange
  dsimp only at hsplit
  have hrank : Module.finrank ℝ S ≤ k := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    simpa only [Fintype.card_fin] using W.rank_le_card_width
  have htr_sub := trace_one_sub_mul_transpose_eq X Q
  have hQ_bound : pcaVariance X Q ≤ ∑ i : Fin k, X.singularValue i ^ 2 := by
    refine (pcaVariance_le_sum_sq_singularValues X hQ).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2),
      Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hrank)
      fun _ _ _ ↦ sq_nonneg _
  linarith [hsplit, htr_sub, hQ_bound, sq_nonneg ‖X * (Q * Qᵀ - W * Wᵀ)‖]

/-- Evaluating `mseLoss` at `W = V_{[k]} * Q` (`Q ∈ O(k)`) attains the exact minimum
`‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2`. -/
theorem mseLoss_prefixCols_mul_orthogonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    mseLoss X (prefixCols D.V hk * Q) = ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 := by
  obtain ⟨hW, hvar⟩ := pcaVariance_prefixCols_mul_orthogonal hk hD hQ
  rw [mseLoss_eq_norm_sq_sub_pcaVariance_of_isOrthonormalCols X hW, hvar]

/-- Global minimum of `mseLoss X` over `Matrix (Fin n) (Fin k) ℝ` (for `k ≤ n`). -/
theorem isLeast_mseLoss {N n k : ℕ} (hk : k ≤ n) (X : Matrix (Fin N) (Fin n) ℝ) :
    IsLeast (Set.range (mseLoss X : Matrix (Fin n) (Fin k) ℝ → ℝ))
      (‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  refine ⟨⟨prefixCols D.V hk * 1, mseLoss_prefixCols_mul_orthogonal hk hD
    (OneMemClass.one_mem (Matrix.orthogonalGroup (Fin k) ℝ))⟩, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact mseLoss_ge_tail_sum_sq_singularValues X W

/-- Unconditional algebraic step of Lemma `\label{lem:orth_projector}` (lines 655–658): if
`W * Wᵀ` acts as the orthogonal projector onto `LinearMap.range W.toEuclideanLin` and `W` has
full column rank `W.rank = k`, then `W` has orthonormal columns (`W.IsOrthonormalCols`). -/
theorem isOrthonormalCols_of_projector_of_rank_eq {n k : ℕ} {W : Matrix (Fin n) (Fin k) ℝ}
    (hproj : LinearMap.toContinuousLinearMap (W * Wᵀ).toEuclideanLin =
      (LinearMap.range W.toEuclideanLin).starProjection)
    (hrank : W.rank = k) :
    W.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hPW : W * Wᵀ * W = W := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hmem : W.toEuclideanLin x ∈ LinearMap.range W.toEuclideanLin := ⟨x, rfl⟩
    have hcomp : (W * Wᵀ * W).toEuclideanLin x =
        (W * Wᵀ).toEuclideanLin (W.toEuclideanLin x) := by
      ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp (W * Wᵀ) W) i).symm
    rw [hcomp]
    exact (ContinuousLinearMap.ext_iff.mp hproj (W.toEuclideanLin x)).trans
      (Submodule.starProjection_eq_self_iff.mpr hmem)
  have hW_mul : W * (Wᵀ * W - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPW, sub_self]
  have hinj : Function.Injective W.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hdim := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    change W.rank + Module.finrank ℝ (LinearMap.ker W.mulVecLin) =
      Module.finrank ℝ (Fin k → ℝ) at hdim
    rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega
  rw [← sub_eq_zero]
  ext a b
  let Dmat : Matrix (Fin k) (Fin k) ℝ := Wᵀ * W - 1
  have hcol : W.mulVecLin (fun r ↦ Dmat r b) = 0 := by
    ext r
    have hrb := congrFun (congrFun hW_mul r) b
    simpa [Dmat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hrb
  exact congrFun (hinj (hcol.trans (map_zero W.mulVecLin).symm)) a

/-- Repaired Lemma `\label{lem:orth_projector}` (`ODIN_JMLR.tex:582–589`): under the rank
condition `k ≤ X.rank`, every global minimizer `W : Matrix (Fin n) (Fin k) ℝ` of `mseLoss X`
has full column rank `k`, satisfies `W * Wᵀ = P` (the orthogonal projector onto
`LinearMap.range W.toEuclideanLin`), and has orthonormal columns `W.IsOrthonormalCols`. -/
theorem mseLoss_minimizer_isProjector_and_isOrthonormalCols {N n k : ℕ}
    {X : Matrix (Fin N) (Fin n) ℝ} (hrank : k ≤ X.rank)
    {W : Matrix (Fin n) (Fin k) ℝ}
    (hmin : ∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W') :
    LinearMap.toContinuousLinearMap (W * Wᵀ).toEuclideanLin =
        (LinearMap.range W.toEuclideanLin).starProjection ∧
      W.rank = k ∧ W.IsOrthonormalCols := by
  have hk_n : k ≤ n := hrank.trans (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  have hV_val := mseLoss_prefixCols_mul_orthogonal hk_n hD
    (OneMemClass.one_mem (Matrix.orthogonalGroup (Fin k) ℝ))
  have hW_val : mseLoss X W = ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 :=
    le_antisymm (hV_val ▸ hmin _) (mseLoss_ge_tail_sum_sq_singularValues X W)
  let S := LinearMap.range W.toEuclideanLin
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormalBasisMatrix_submodule S
  have hsplit := mseLoss_eq_trace_one_sub_proj_add X W hQ hrange
  dsimp only at hsplit
  have htr_sub := trace_one_sub_mul_transpose_eq X Q
  have hr_le : Module.finrank ℝ S ≤ k := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    simpa only [Fintype.card_fin] using W.rank_le_card_width
  have hQ_bound : pcaVariance X Q ≤ ∑ i : Fin (Module.finrank ℝ S), X.singularValue i ^ 2 :=
    pcaVariance_le_sum_sq_singularValues X hQ
  have hsum_le :
      ∑ i : Fin (Module.finrank ℝ S), X.singularValue i ^ 2 ≤
        ∑ i : Fin k, X.singularValue i ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2),
      Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hr_le)
      fun _ _ _ ↦ sq_nonneg _
  have hr_eq_k : Module.finrank ℝ S = k := by
    by_contra hne
    have hr_lt : Module.finrank ℝ S < k := lt_of_le_of_ne hr_le hne
    have hpos : 0 < X.singularValue (Module.finrank ℝ S) ^ 2 :=
      sq_pos_of_pos (Matrix.singularValue_pos_of_lt_rank (lt_of_lt_of_le hr_lt hrank))
    have hstrict :
        ∑ i : Fin (Module.finrank ℝ S), X.singularValue i ^ 2 <
          ∑ i : Fin k, X.singularValue i ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2),
        Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2)]
      refine Finset.sum_lt_sum_of_subset (Finset.range_subset_range.mpr hr_le)
        (Finset.mem_range.mpr hr_lt) Finset.notMem_range_self hpos
        fun _ _ _ ↦ sq_nonneg _
    linarith [hsplit, htr_sub, hW_val, hQ_bound, hstrict, sq_nonneg ‖X * (Q * Qᵀ - W * Wᵀ)‖]
  have hrankW : W.rank = k := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hr_eq_k
  have hdiff0 : X * (Q * Qᵀ - W * Wᵀ) = 0 := by
    have hnorm0 : ‖X * (Q * Qᵀ - W * Wᵀ)‖ ^ 2 = 0 := by
      have hge := sq_nonneg ‖X * (Q * Qᵀ - W * Wᵀ)‖
      linarith [hsplit, htr_sub, hW_val, hQ_bound, hsum_le]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hQvar : pcaVariance X Q = ∑ i : Fin k, X.singularValue i ^ 2 := by
    have hle_var : ∑ i : Fin k, X.singularValue i ^ 2 ≤ pcaVariance X Q := by
      linarith [hsplit, htr_sub, hW_val, sq_nonneg ‖X * (Q * Qᵀ - W * Wᵀ)‖]
    exact le_antisymm (hQ_bound.trans hsum_le) hle_var
  have hker_S : ∀ u ∈ S, X.toEuclideanLin u = 0 → u = 0 := by
    intro u huS hXu
    by_contra hu0
    have hkpos : 1 ≤ k := by
      by_cases hk0 : k = 0
      · have hS0 : S = ⊥ := Submodule.finrank_eq_zero.mp (hr_eq_k.trans hk0)
        rw [hS0] at huS
        exact absurd ((Submodule.mem_bot ℝ).mp huS) hu0
      · omega
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₀ : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
    have hu₀_S : u₀ ∈ S := S.smul_mem _ huS
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
    have hXu₀ : X.toEuclideanLin u₀ = 0 := by
      rw [map_smul, hXu, smul_zero]
    obtain ⟨Q', Q'', hQ'_orth, hQ''_orth, hQ''_range, hcol0, hcolSucc⟩ :=
      exists_orthonormalBasisMatrix_with_first hkpos hr_eq_k hu₀_S hu₀_norm
    have hQ_proj : LinearMap.toContinuousLinearMap (Q * Qᵀ).toEuclideanLin = S.starProjection :=
      hQ.toEuclideanLin_mul_transpose_eq_starProjection.trans (starProjection_congr hrange)
    have hQ''_proj :
        LinearMap.toContinuousLinearMap (Q'' * Q''ᵀ).toEuclideanLin = S.starProjection :=
      hQ''_orth.toEuclideanLin_mul_transpose_eq_starProjection.trans
        (starProjection_congr hQ''_range)
    have hQQ'' : Q * Qᵀ = Q'' * Q''ᵀ := by
      apply Matrix.toEuclideanLin.injective
      apply LinearMap.ext
      intro x
      exact ContinuousLinearMap.ext_iff.mp (hQ_proj.trans hQ''_proj.symm) x
    have hvar_eq : pcaVariance X Q = pcaVariance X Q'' := by
      rw [← trace_mul_transpose_mul_eq_pcaVariance, ← trace_mul_transpose_mul_eq_pcaVariance,
        hQQ'']
    have hvar_split : pcaVariance X Q'' = pcaVariance X Q' := by
      rw [pcaVariance_eq_frobenius_norm_sq, pcaVariance_eq_frobenius_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      have hcol_zero : ∑ i : Fin N, (X * Q'') i ⟨0, hkpos⟩ * (X * Q'') i ⟨0, hkpos⟩ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hxi : (X * Q'') i ⟨0, hkpos⟩ = 0 := by
          have h1 : (X * Q'') i ⟨0, hkpos⟩ = (X.toEuclideanLin u₀).ofLp i := by
            simp only [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
              dotProduct]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hcol0 t]
          rw [h1, hXu₀]
          rfl
        simp [hxi]
      have hsplit_sum :
          ∑ j : Fin k, ∑ i : Fin N, (X * Q'') i j * (X * Q'') i j =
            (∑ i : Fin N, (X * Q'') i ⟨0, hkpos⟩ * (X * Q'') i ⟨0, hkpos⟩) +
              ∑ j : Fin (k - 1),
                ∑ i : Fin N, (X * Q'') i ⟨j.1 + 1, by omega⟩ *
                  (X * Q'') i ⟨j.1 + 1, by omega⟩ := by
        let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
        rw [← Equiv.sum_comp e (fun j ↦ ∑ i : Fin N, (X * Q'') i j * (X * Q'') i j),
          Fin.sum_univ_succ]
        rfl
      rw [hsplit_sum, hcol_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (X * Q'') i ⟨j.1 + 1, by omega⟩ = (X * Q') i j := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [hcolSucc j t]
      rw [h1]
    have hQ'_bound := pcaVariance_le_sum_sq_singularValues X hQ'_orth
    have hpos_k : 0 < X.singularValue (k - 1) ^ 2 :=
      sq_pos_of_pos (Matrix.singularValue_pos_of_lt_rank (by omega))
    have hstrict :
        ∑ i : Fin (k - 1), X.singularValue i ^ 2 < ∑ i : Fin k, X.singularValue i ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2),
        Fin.sum_univ_eq_sum_range (fun m ↦ X.singularValue m ^ 2)]
      refine Finset.sum_lt_sum_of_subset (Finset.range_subset_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega : k - 1 < k)) Finset.notMem_range_self hpos_k
        fun _ _ _ ↦ sq_nonneg _
    linarith [hQvar, hvar_eq, hvar_split, hQ'_bound, hstrict]
  have hWWt_eq_P : W * Wᵀ = Q * Qᵀ := by
    symm
    rw [← sub_eq_zero]
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    rw [map_zero, LinearMap.zero_apply]
    have hv_mem : (Q * Qᵀ - W * Wᵀ).toEuclideanLin v ∈ S := by
      rw [map_sub, LinearMap.sub_apply]
      refine S.sub_mem ?_ ?_
      · have hmul : (Q * Qᵀ).toEuclideanLin v = Q.toEuclideanLin (Qᵀ.toEuclideanLin v) := by
          ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp Q Qᵀ) i).symm
        rw [hmul]
        have hmemQ : Q.toEuclideanLin (Qᵀ.toEuclideanLin v) ∈ LinearMap.range Q.toEuclideanLin :=
          ⟨Qᵀ.toEuclideanLin v, rfl⟩
        rwa [hrange] at hmemQ
      · have hmul : (W * Wᵀ).toEuclideanLin v = W.toEuclideanLin (Wᵀ.toEuclideanLin v) := by
          ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp W Wᵀ) i).symm
        rw [hmul]
        exact ⟨Wᵀ.toEuclideanLin v, rfl⟩
    have hv_ker : X.toEuclideanLin ((Q * Qᵀ - W * Wᵀ).toEuclideanLin v) = 0 := by
      have hmul : (X * (Q * Qᵀ - W * Wᵀ)).toEuclideanLin v =
          X.toEuclideanLin ((Q * Qᵀ - W * Wᵀ).toEuclideanLin v) := by
        ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp X (Q * Qᵀ - W * Wᵀ)) i).symm
      rw [← hmul, hdiff0, map_zero, LinearMap.zero_apply]
    exact hker_S _ hv_mem hv_ker
  have hW_proj : LinearMap.toContinuousLinearMap (W * Wᵀ).toEuclideanLin = S.starProjection := by
    rw [hWWt_eq_P]
    exact hQ.toEuclideanLin_mul_transpose_eq_starProjection.trans (starProjection_congr hrange)
  exact ⟨hW_proj, hrankW, isOrthonormalCols_of_projector_of_rank_eq hW_proj hrankW⟩

/-- Repaired Proposition (lines 196–198) and Appendix A.2 Theorem (lines 662–678): under
`k ≤ X.rank`, global minimization of `mseLoss X` and constrained maximization of
`pcaVariance X` over `W.IsOrthonormalCols` have the exact same solution set, and their optimal
values satisfy `min mseLoss = ‖X‖ ^ 2 - max pcaVariance`. -/
theorem mseLoss_minimizer_iff_pcaVariance_maximizer {N n k : ℕ}
    {X : Matrix (Fin N) (Fin n) ℝ} (hrank : k ≤ X.rank) (W : Matrix (Fin n) (Fin k) ℝ) :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W') ↔
      (W.IsOrthonormalCols ∧ ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        W'.IsOrthonormalCols → pcaVariance X W' ≤ pcaVariance X W) := by
  have hk_n : k ≤ n := hrank.trans (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
  have hmax := isGreatest_pcaVariance_of_isOrthonormalCols hk_n X
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  have hV_min := mseLoss_prefixCols_mul_orthogonal hk_n hD
    (OneMemClass.one_mem (Matrix.orthogonalGroup (Fin k) ℝ))
  have hmin_iff : (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W') ↔
      mseLoss X W = ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 := by
    refine ⟨fun h ↦ le_antisymm (hV_min ▸ h _) (mseLoss_ge_tail_sum_sq_singularValues X W),
      fun h W' ↦ h.symm ▸ mseLoss_ge_tail_sum_sq_singularValues X W'⟩
  have hmax_iff : (W.IsOrthonormalCols ∧ ∀ W' : Matrix (Fin n) (Fin k) ℝ,
      W'.IsOrthonormalCols → pcaVariance X W' ≤ pcaVariance X W) ↔
      (W.IsOrthonormalCols ∧ pcaVariance X W = ∑ i : Fin k, X.singularValue i ^ 2) := by
    refine ⟨fun ⟨hW, h⟩ ↦ ⟨hW, le_antisymm (pcaVariance_le_sum_sq_singularValues X hW) ?_⟩,
      fun ⟨hW, h⟩ ↦ ⟨hW, fun W' hW' ↦ h ▸ pcaVariance_le_sum_sq_singularValues X hW'⟩⟩
    obtain ⟨W₀, hW₀, hW₀_val⟩ := hmax.1
    exact hW₀_val ▸ h W₀ hW₀
  rw [hmin_iff, hmax_iff]
  constructor
  · intro h
    have hminW : ∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W' :=
      hmin_iff.mpr h
    obtain ⟨_, _, hW⟩ := mseLoss_minimizer_isProjector_and_isOrthonormalCols hrank hminW
    have htr := mseLoss_eq_norm_sq_sub_pcaVariance_of_isOrthonormalCols X hW
    refine ⟨hW, by linarith⟩
  · rintro ⟨hW, hvar⟩
    rw [mseLoss_eq_norm_sq_sub_pcaVariance_of_isOrthonormalCols X hW, hvar]

/-- Characterization of global minimizers of `mseLoss X` under `1 ≤ k` and the strict
singular-value gap `X.singularValue k < X.singularValue (k - 1)` (which implies `k ≤ X.rank`):
`W` minimizes `mseLoss X` iff `W = V_{[k]} * Q` for some `Q ∈ O(k)`. -/
theorem mseLoss_eq_min_iff_exists_orthogonal {N n k : ℕ} (hk : k ≤ n) (hk1 : 1 ≤ k)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hgap : X.singularValue k < X.singularValue (k - 1))
    {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W') ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin k) ℝ, W = prefixCols D.V hk * Q := by
  have hpos : 0 < X.singularValue (k - 1) :=
    lt_of_le_of_lt (Matrix.singularValue_nonneg X k) hgap
  have hrank : k ≤ X.rank := by
    have hlt := (Matrix.singularValue_pos_iff X (k - 1)).mp hpos
    omega
  rw [mseLoss_minimizer_iff_pcaVariance_maximizer hrank W]
  have hmax := isGreatest_pcaVariance_of_isOrthonormalCols hk X
  have hmax_iff : (W.IsOrthonormalCols ∧ ∀ W' : Matrix (Fin n) (Fin k) ℝ,
      W'.IsOrthonormalCols → pcaVariance X W' ≤ pcaVariance X W) ↔
      (W.IsOrthonormalCols ∧ pcaVariance X W = ∑ i : Fin k, X.singularValue i ^ 2) := by
    refine ⟨fun ⟨hW, h⟩ ↦ ⟨hW, le_antisymm (pcaVariance_le_sum_sq_singularValues X hW) ?_⟩,
      fun ⟨hW, h⟩ ↦ ⟨hW, fun W' hW' ↦ h ▸ pcaVariance_le_sum_sq_singularValues X hW'⟩⟩
    obtain ⟨W₀, hW₀, hW₀_val⟩ := hmax.1
    exact hW₀_val ▸ h W₀ hW₀
  rw [hmax_iff]
  exact pcaVariance_eq_max_iff_exists_orthogonal hk hD (Or.inr (Or.inr ⟨hk1, hgap⟩))

end ProjectorAndEquivalence

end Papers.arxiv_2607_05653
