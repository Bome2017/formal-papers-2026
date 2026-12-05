module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613
   (v2), https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.Defs
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

/-!
# Spectral Perturbation Tools and DMF Diagonal Dynamics (`arXiv:2605.28613v2`)

Establishes the spectral decomposition properties of `eigMatrix`, nuclear-to-spectral effective
rank formulas for spectral truncations and positive parts, Weyl's eigenvalue perturbation bound,
the one-dimensional Davis–Kahan eigenvector perturbation inequality via the concave chord bound
`1 - x ≤ √(1 - x)`, and the simultaneous diagonalization of deep matrix factorization (DMF)
gradient descent trajectories (`lemma:dp-dynammics`) from Wang and Chou (2026), *Stability of
Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization* (`arXiv:2605.28613v2`,
`main_ACHA.tex`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2605_28613

/-! ### 1. Eigenmatrix Orthogonality, Spectral Decomposition, and Sorted Eigenvalues -/

/-- The canonical sorted eigenvalues `sortedEig hA` are nonincreasing. -/
theorem sortedEig_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Antitone (sortedEig hA) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_antitone finrank_euclideanSpace_fin

private theorem sortedEig_eq_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    sortedEig hA i = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_cast
    finrank_euclideanSpace_fin finrank_euclideanSpace (Fintype.card_fin n).symm i

/-- Entry `(r, i)` of `eigMatrix hA` equals the `r`-th coordinate of `sortedEigBasis hA i`. -/
@[simp] theorem eigMatrix_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (r i : Fin n) :
    eigMatrix hA r i = (sortedEigBasis hA i) r := by
  simp [eigMatrix_def, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]

private theorem eigMatrix_mem_unitary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    eigMatrix hA ∈ Matrix.unitaryGroup (Fin n) ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary (sortedEigBasis hA)

/-- The columns of `eigMatrix hA` are orthonormal: `(eigMatrix hA)ᵀ * eigMatrix hA = 1`. -/
theorem eigMatrix_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (eigMatrix hA)ᵀ * eigMatrix hA = 1 := by
  have hu := (Unitary.mem_iff.mp (eigMatrix_mem_unitary hA)).1
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu

/-- The rows of `eigMatrix hA` are orthonormal: `eigMatrix hA * (eigMatrix hA)ᵀ = 1`. -/
theorem eigMatrix_mul_transpose_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    eigMatrix hA * (eigMatrix hA)ᵀ = 1 := by
  have hu := (Unitary.mem_iff.mp (eigMatrix_mem_unitary hA)).2
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu

/-- `eigMatrix hA` has orthonormal columns in the sense of `Matrix.IsOrthonormalCols`. -/
theorem eigMatrix_isOrthonormalCols {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (eigMatrix hA).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (eigMatrix_transpose_mul_self hA)

/-- Eigenvector action of `A` on `sortedEigBasis hA`. -/
theorem toEuclideanLin_sortedEigBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    A.toEuclideanLin (sortedEigBasis hA i) = sortedEig hA i • sortedEigBasis hA i := by
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace_fin i

/-- Spectral decomposition `A = eigMatrix hA * diagonal (sortedEig hA) * (eigMatrix hA)ᵀ`. -/
theorem spectral_decomp_eigMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = eigMatrix hA * Matrix.diagonal (sortedEig hA) * (eigMatrix hA)ᵀ := by
  have hmul : A * eigMatrix hA = eigMatrix hA * Matrix.diagonal (sortedEig hA) := by
    ext r j
    have heig := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x r)
      (toEuclideanLin_sortedEigBasis hA j)
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_eq_sum,
      PiLp.smul_apply] at heig
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [eigMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using heig
  calc
    A = (A * eigMatrix hA) * (eigMatrix hA)ᵀ := by
          rw [Matrix.mul_assoc, eigMatrix_mul_transpose_self hA, Matrix.mul_one]
    _ = eigMatrix hA * Matrix.diagonal (sortedEig hA) * (eigMatrix hA)ᵀ := by
          rw [hmul]

/-- Each sorted eigenvalue `sortedEig hA i` is bounded in magnitude by `Matrix.spectralNorm A`. -/
theorem spectralNorm_sortedEig_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    |sortedEig hA i| ≤ Matrix.spectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  rw [sortedEig_eq_eigenvalues₀ hA i,
    ← hA.eigenvalues_apply_equivOfCardEq (Fin.cast (Fintype.card_fin n).symm i),
    Matrix.spectralNorm_eq_l2OpNorm, hA.l2_opNorm_eq_norm_eigenvalues, ← Real.norm_eq_abs]
  exact norm_le_pi_norm hA.eigenvalues _

/-- Conjugation of a real diagonal matrix by any matrix `V` is Hermitian. -/
theorem conj_diagonal_isHermitian {m n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix m n ℝ) (d : n → ℝ) :
    (V * Matrix.diagonal d * Vᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Product of two diagonal matrices conjugated by an isometric matrix `V` (`Vᵀ * V = 1`). -/
theorem conj_diagonal_mul_conj_diagonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {V : Matrix m n ℝ} (hV : Vᵀ * V = 1) (d₁ d₂ : n → ℝ) :
    (V * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Vᵀ := by
  calc (V * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Vᵀ)
      = V * (Matrix.diagonal d₁ * (Vᵀ * V) * Matrix.diagonal d₂) * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Vᵀ := by
        rw [hV, Matrix.mul_one]
    _ = V * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Vᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

/-- Natural-number power of a diagonal matrix conjugated by an orthogonal matrix `V`. -/
theorem conj_diagonal_pow {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hVl : Vᵀ * V = 1) (hVr : V * Vᵀ = 1) (d : n → ℝ) (k : ℕ) :
    (V * Matrix.diagonal d * Vᵀ) ^ k = V * Matrix.diagonal (fun i ↦ d i ^ k) * Vᵀ := by
  induction k with
  | zero =>
    simp [pow_zero, Matrix.diagonal_one, hVr]
  | succ k ih =>
    rw [pow_succ', ih, conj_diagonal_mul_conj_diagonal hVl]
    congr 3; funext i; rw [pow_succ']

/-- `posPart hW` is symmetric (`IsHermitian`). -/
theorem posPart_isHermitian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    (posPart hW).IsHermitian := by
  rw [posPart_def]
  exact conj_diagonal_isHermitian _ _

/-- `posPart hW` is positive semidefinite (`PosSemidef`). -/
theorem posPart_posSemidef {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    (posPart hW).PosSemidef := by
  open scoped ComplexOrder in
  have hdiag : (Matrix.diagonal (fun i : Fin n ↦ max (sortedEig hW i) 0)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ le_max_right _ 0
  rw [posPart_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (eigMatrix hW)

/-- The sorted eigenvalues of `posPart hW` equal `i ↦ max (sortedEig hW i) 0`. -/
theorem posPart_sortedEig {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (i : Fin n) :
    sortedEig (posPart_isHermitian hW) i = max (sortedEig hW i) 0 := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (posPart_isHermitian hW)
  have hbasis : hS.eigenvalues finrank_euclideanSpace_fin =
      fun j : Fin n ↦ max (sortedEig hW j) 0 := by
    refine hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin (sortedEigBasis hW) ?_ ?_
    · intro a b hab
      exact max_le_max_right 0 (sortedEig_antitone hW hab)
    · intro j
      have hV : ∀ k : Fin n, (eigMatrix hW).toEuclideanLin (EuclideanSpace.single k 1) =
          sortedEigBasis hW k := fun k ↦ by
        ext r
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_eq_sum]
      have hVT : (eigMatrix hW)ᵀ.toEuclideanLin (sortedEigBasis hW j) =
          EuclideanSpace.single j 1 := by
        rw [← hV j]
        ext r
        have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
          (M.toEuclideanLin (EuclideanSpace.single j 1)).ofLp r) (eigMatrix_transpose_mul_self hW)
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.one_mulVec] using hmul
      have hstep : (posPart hW).toEuclideanLin (sortedEigBasis hW j) =
          (eigMatrix hW).toEuclideanLin
            ((Matrix.diagonal fun k ↦ max (sortedEig hW k) 0).toEuclideanLin
              ((eigMatrix hW)ᵀ.toEuclideanLin (sortedEigBasis hW j))) := by
        rw [posPart_def]
        ext r
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hstep, hVT]
      have hdiag : (Matrix.diagonal fun k ↦ max (sortedEig hW k) 0).toEuclideanLin
          (EuclideanSpace.single j 1) = max (sortedEig hW j) 0 • EuclideanSpace.single j 1 := by
        ext r
        by_cases hri : r = j <;>
          simp [hri, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hdiag, map_smul, hV j]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact congrFun hbasis i

/-- Every sorted eigenvalue of `posPart hW` is nonnegative. -/
theorem posPart_sortedEig_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (i : Fin n) : 0 ≤ sortedEig (posPart_isHermitian hW) i := by
  rw [posPart_sortedEig hW i]; exact le_max_right _ _

/-- `rankLTrunc hW L` is symmetric (`IsHermitian`). -/
theorem rankLTrunc_isHermitian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (L : ℕ) : (rankLTrunc hW L).IsHermitian := by
  rw [rankLTrunc_def]
  exact conj_diagonal_isHermitian _ _

/-! ### 2. Nuclear Norm, Spectral Norm, and Effective Rank Formulas -/

private lemma tauCetiNuclear_mul_left_of_isOrthonormalCols {m n r : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
      (U * A).toEuclideanLin =
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ r)
      A.toEuclideanLin := by
  have hUorth : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hU
  have hsv : (U * A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
      have hmul : (U * A).toEuclideanLin x = U.toEuclideanLin (A.toEuclideanLin x) := by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hmul]
      exact hUorth.norm_toEuclideanLin (A.toEuclideanLin x)
  simp only [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, hsv]

private lemma tauCetiNuclear_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ m) (EuclideanSpace ℝ n)
      Xᵀ.toEuclideanLin =
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
      X.toEuclideanLin := by
  rw [← TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    ← TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_adjoint]

private lemma tauCetiNuclear_diagonal {r : Type*} [Fintype r] [DecidableEq r] (σ : r → ℝ) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ r) (EuclideanSpace ℝ r)
      (Matrix.diagonal σ).toEuclideanLin = ∑ i : r, |σ i| := by
  let e : Fin (Fintype.card r) ≃ r := (Fintype.equivFin r).symm
  let f : Fin (Fintype.card r) → ℝ := fun k ↦ |σ (e k)|
  let π : Fin (Fintype.card r) ≃ r := (Fin.revPerm.trans (Tuple.sort f)).trans e
  have hπ : Antitone fun k : Fin (Fintype.card r) ↦ ‖σ (π k)‖ := fun _ _ hab ↦ by
    simp only [π, Equiv.trans_apply, Fin.revPerm_apply, Real.norm_eq_abs]
    exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)
  have hdiag (k : Fin (Fintype.card r)) :
      (Matrix.diagonal σ).toEuclideanLin.singularValues k = |σ (π k)| := by
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Real.norm_eq_abs] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun r ℝ) σ π hπ k
  have hsum : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ r)),
      (Matrix.diagonal σ).toEuclideanLin.singularValues i =
      (Matrix.diagonal σ).toEuclideanLin.singularValues.sum fun _ s ↦ s :=
    (Matrix.diagonal σ).toEuclideanLin.sum_fin_singularValues id rfl
  rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← hsum]
  have hfin : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ r)),
      (Matrix.diagonal σ).toEuclideanLin.singularValues i =
      ∑ k : Fin (Fintype.card r), (Matrix.diagonal σ).toEuclideanLin.singularValues k :=
    (Finset.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := r)).symm)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)).symm
  rw [hfin]
  simp_rw [hdiag]
  exact Fintype.sum_equiv π (fun k ↦ |σ (π k)|) (fun i ↦ |σ i|) fun _ ↦ rfl

/-- Nuclear norm of `V * diagonal d * Vᵀ` for isometric `V` (`Vᵀ * V = 1`) and `d ≥ 0`. -/
theorem nuclearNorm_conj_diagonal {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {V : Matrix m n ℝ} (hV : Vᵀ * V = 1)
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ m) (EuclideanSpace ℝ m)
      (V * Matrix.diagonal d * Vᵀ).toEuclideanLin = ∑ i, d i := by
  have htr :
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ m) (EuclideanSpace ℝ m)
        ((V * Matrix.diagonal d) * Vᵀ).toEuclideanLin =
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
        (V * Matrix.diagonal d).toEuclideanLin := by
    rw [← tauCetiNuclear_transpose ((V * Matrix.diagonal d) * Vᵀ),
      Matrix.transpose_mul, Matrix.transpose_transpose,
      tauCetiNuclear_mul_left_of_isOrthonormalCols hV (V * Matrix.diagonal d)ᵀ,
      tauCetiNuclear_transpose]
  rw [htr, tauCetiNuclear_mul_left_of_isOrthonormalCols hV (Matrix.diagonal d),
    tauCetiNuclear_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hd i)

/-- Spectral norm of `V * diagonal d * Vᵀ` for isometric `V` and antitone `d ≥ 0`. -/
theorem spectralNorm_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ} (hn : 0 < n)
    {V : Matrix m (Fin n) ℝ} (hV : Vᵀ * V = 1)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) :
    Matrix.spectralNorm (V * Matrix.diagonal d * Vᵀ) = d ⟨0, hn⟩ := by
  have hVorth : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV
  rw [hVorth.spectralNorm_mul_transpose_right, hVorth.spectralNorm_mul_left,
    ← Matrix.singularValue_zero_eq_spectralNorm, Matrix.singularValue_def]
  have hanti' : Antitone fun k : Fin n ↦ ‖d (Equiv.refl (Fin n) k)‖ := fun i j hij ↦ by
    simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti hij
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply, Real.norm_eq_abs,
    abs_of_nonneg (hd _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) d
      (Equiv.refl (Fin n)) hanti' ⟨0, hn⟩

/-- Spectral norm of `rankLTrunc hW L` for positive semidefinite `W` (`1 ≤ L ≤ n`). -/
theorem spectralNorm_rankLTrunc {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hW i) :
    Matrix.spectralNorm (rankLTrunc hW L) = sortedEig hW ⟨0, by omega⟩ := by
  have hn : 0 < n := by omega
  let d : Fin n → ℝ := fun i ↦ if (i : ℕ) < L then sortedEig hW i else 0
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d]; split_ifs with h
    · exact hnonneg i
    · exact le_rfl
  have hd_anti : Antitone d := fun i j hij ↦ by
    dsimp only [d]
    by_cases hi : (i : ℕ) < L <;> by_cases hj : (j : ℕ) < L
    · simp only [hi, hj, ↓reduceIte]; exact sortedEig_antitone hW hij
    · simp only [hi, hj, ↓reduceIte]; exact hnonneg i
    · exfalso; exact hi (lt_of_le_of_lt hij hj)
    · simp only [hi, hj, ↓reduceIte]; exact le_rfl
  have hd0 : d ⟨0, hn⟩ = sortedEig hW ⟨0, hn⟩ := by
    dsimp only [d]; simp [show 0 < L by omega]
  rw [rankLTrunc_def,
    spectralNorm_conj_diagonal hn (eigMatrix_transpose_mul_self hW) hd_nonneg hd_anti, hd0]

/-- Effective rank of the best rank-`L` truncation `rankLTrunc hW L` for positive semidefinite
`W` (`1 ≤ L ≤ n`). Non-degenerate callers supply `0 < λ_0`; at `λ_0 = 0`, both sides equal `0`. -/
theorem nuclearEffectiveRank_rankLTrunc {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hW i) :
    nuclearEffectiveRank (rankLTrunc hW L) =
      (∑ i : Fin L, sortedEig hW (Fin.castLE hLn i)) / sortedEig hW ⟨0, by omega⟩ := by
  have hn : 0 < n := by omega
  let d : Fin n → ℝ := fun i ↦ if (i : ℕ) < L then sortedEig hW i else 0
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d]; split_ifs with h
    · exact hnonneg i
    · exact le_rfl
  have hd_anti : Antitone d := fun i j hij ↦ by
    dsimp only [d]
    by_cases hi : (i : ℕ) < L <;> by_cases hj : (j : ℕ) < L
    · simp only [hi, hj, ↓reduceIte]; exact sortedEig_antitone hW hij
    · simp only [hi, hj, ↓reduceIte]; exact hnonneg i
    · exfalso; exact hi (lt_of_le_of_lt hij hj)
    · simp only [hi, hj, ↓reduceIte]; exact le_rfl
  have hd0 : d ⟨0, hn⟩ = sortedEig hW ⟨0, hn⟩ := by
    dsimp only [d]; simp [show 0 < L by omega]
  have hsum : ∑ i : Fin n, d i = ∑ i : Fin L, sortedEig hW (Fin.castLE hLn i) := by
    dsimp only [d]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine (Finset.sum_bij (fun (i : Fin L) _ ↦ Fin.castLE hLn i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hLn h)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [nuclearEffectiveRank_def, rankLTrunc_def,
    nuclearNorm_conj_diagonal (eigMatrix_transpose_mul_self hW) hd_nonneg,
    spectralNorm_conj_diagonal hn (eigMatrix_transpose_mul_self hW) hd_nonneg hd_anti,
    hd0, hsum]

/-- Effective rank of the truncated positive part `rankLTrunc (posPart_isHermitian hW) L`
(`1 ≤ L ≤ n`). -/
theorem nuclearEffectiveRank_posPart_rankLTrunc {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hW) L) =
      (∑ i : Fin L, max (sortedEig hW (Fin.castLE hLn i)) 0) /
        max (sortedEig hW ⟨0, by omega⟩) 0 := by
  rw [nuclearEffectiveRank_rankLTrunc hL1 hLn (posPart_isHermitian hW)
    (posPart_sortedEig_nonneg hW)]
  simp_rw [posPart_sortedEig hW]

/-! ### 3. Weyl's Eigenvalue Perturbation Inequality (`eq:lambda-bound`) -/

/-- **Weyl's eigenvalue inequality** (`main_ACHA.tex`, `eq:lambda-bound`): for symmetric `What`,
`E`, and `What + E`, each sorted eigenvalue shifts by at most `Matrix.spectralNorm E`. -/
theorem weyl_eigenvalue_bound {n : ℕ} {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (i : Fin n) :
    |sortedEig hWtilde i - sortedEig hWhat i| ≤ Matrix.spectralNorm E := by
  have hn : 0 < n := Fin.pos i
  let ic : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; exact hn⟩
  let idxLast : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩
  have hE_eig_le : ∀ m : Fin (Fintype.card (Fin n)),
      |hE.eigenvalues₀ m| ≤ Matrix.spectralNorm E := fun m ↦ by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, hE.l2_opNorm_eq_norm_eigenvalues,
      ← hE.eigenvalues_apply_equivOfCardEq m, ← Real.norm_eq_abs]
    exact norm_le_pi_norm hE.eigenvalues _
  have hup : (hWhat.add hE).eigenvalues₀ ic ≤ hWhat.eigenvalues₀ ic + hE.eigenvalues₀ idx0 :=
    hWhat.eigenvalues₀_add_le hE (by simp [ic, idx0])
  have hlow : hWhat.eigenvalues₀ ic + hE.eigenvalues₀ idxLast ≤
      (hWhat.add hE).eigenvalues₀ ic :=
    hWhat.le_eigenvalues₀_add hE (by simp [ic, idxLast]; omega)
  have hb0 := abs_le.mp (hE_eig_le idx0)
  have hbn := abs_le.mp (hE_eig_le idxLast)
  rw [sortedEig_eq_eigenvalues₀ hWtilde i, sortedEig_eq_eigenvalues₀ hWhat i,
    show hWtilde.eigenvalues₀ ic = (hWhat.add hE).eigenvalues₀ ic from rfl]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Positive-part Weyl eigenvalue bound: `|max λ̃_i 0 - max λ_i 0| ≤ Matrix.spectralNorm E`. -/
theorem weyl_posPart_eigenvalue_bound {n : ℕ} {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (i : Fin n) :
    |max (sortedEig hWtilde i) 0 - max (sortedEig hWhat i) 0| ≤ Matrix.spectralNorm E := by
  have hw := abs_le.mp (weyl_eigenvalue_bound hWhat hE hWtilde i)
  have hE_nn := Matrix.spectralNorm_nonneg E
  by_cases ha : sortedEig hWtilde i ≤ 0 <;> by_cases hb : sortedEig hWhat i ≤ 0
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact hE_nn
  · have hb' : 0 ≤ sortedEig hWhat i := le_of_not_ge hb
    rw [max_eq_right ha, max_eq_left hb', zero_sub, abs_neg, abs_of_nonneg hb']
    linarith
  · have ha' : 0 ≤ sortedEig hWtilde i := le_of_not_ge ha
    rw [max_eq_left ha', max_eq_right hb, sub_zero, abs_of_nonneg ha']
    linarith
  · have ha' : 0 ≤ sortedEig hWtilde i := le_of_not_ge ha
    have hb' : 0 ≤ sortedEig hWhat i := le_of_not_ge hb
    rw [max_eq_left ha', max_eq_left hb']
    exact abs_le.mpr hw

/-! ### 4. One-Dimensional Davis–Kahan Eigenvector Bound (`eq:dk-bound`) -/

/-- Concave chord inequality (`main_ACHA.tex`, `eq:chord`): `1 - x ≤ √(1 - x)` for `x ∈ [0, 1]`. -/
theorem one_sub_le_sqrt_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ≤ Real.sqrt (1 - x) := by
  have hnonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  refine (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt hnonneg]
  nlinarith

private lemma spectralGap_le_abs_sub {n : ℕ} {lams : Fin n → ℝ}
    {i j : Fin n} (hij : i ≠ j) :
    spectralGap lams ≤ |lams i - lams j| := by
  refine csInf_le ⟨0, ?_⟩ ⟨i, j, hij, rfl⟩
  rintro _ ⟨a, b, _, rfl⟩
  exact abs_nonneg _

private theorem davis_kahan_eigvec_bound_aux {n : ℕ} {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hgap : 0 < spectralGap (sortedEig hWhat))
    (hE_le : Matrix.spectralNorm E ≤ spectralGap (sortedEig hWhat) / 2)
    (i : Fin n) (s : ℝ) (hs : s ^ 2 = 1)
    (halign : 0 ≤
      ∑ k : Fin n, (sortedEigBasis hWhat i) k * (s * (sortedEigBasis hWtilde i) k)) :
    ‖WithLp.toLp 2 (⇑(sortedEigBasis hWhat i)) -
        s • WithLp.toLp 2 (⇑(sortedEigBasis hWtilde i))‖ ≤
      2 * Real.sqrt 2 * Matrix.spectralNorm E / spectralGap (sortedEig hWhat) := by
  set δ := spectralGap (sortedEig hWhat)
  let b := sortedEigBasis hWhat
  let u : EuclideanSpace ℝ (Fin n) := b i
  let utilde : EuclideanSpace ℝ (Fin n) := s • sortedEigBasis hWtilde i
  have hu_eq : WithLp.toLp 2 (⇑(sortedEigBasis hWhat i)) = u := rfl
  have hutilde_eq : s • WithLp.toLp 2 (⇑(sortedEigBasis hWtilde i)) = utilde := rfl
  rw [hu_eq, hutilde_eq]
  have hu_norm : ‖u‖ = 1 := b.norm_eq_one i
  have hutilde_norm : ‖utilde‖ = 1 := by
    have hs_abs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
    simp [utilde, norm_smul, (sortedEigBasis hWtilde).norm_eq_one i, hs_abs]
  let c : Fin n → ℝ := fun j ↦ ⟪b j, utilde⟫_ℝ
  have hci_nonneg : 0 ≤ c i := by
    have hinner : ⟪u, utilde⟫_ℝ =
        ∑ k : Fin n, (sortedEigBasis hWhat i) k * (s * (sortedEigBasis hWtilde i) k) := by
      simp only [u, utilde, PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    dsimp only [c, u]
    rwa [hinner]
  have hparseval : ∑ j : Fin n, c j ^ 2 = 1 := by
    have hs' := b.sum_sq_norm_inner_right utilde
    simpa only [c, Real.norm_eq_abs, sq_abs, hutilde_norm, one_pow] using hs'
  have hci_le_one : c i ≤ 1 := by
    have hsq_le : c i ^ 2 ≤ 1 := by
      rw [← hparseval]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i)
    nlinarith
  have htail_sum : ∑ j ∈ Finset.univ.erase i, c j ^ 2 = 1 - c i ^ 2 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ c j ^ 2) (Finset.mem_univ i)
    linarith
  have hWhat_eig : ∀ j : Fin n, What.toEuclideanLin (b j) = sortedEig hWhat j • b j :=
    fun j ↦ toEuclideanLin_sortedEigBasis hWhat j
  have hWtilde_eig : (What + E).toEuclideanLin utilde = sortedEig hWtilde i • utilde := by
    dsimp only [utilde]
    rw [map_smul, smul_comm, toEuclideanLin_sortedEigBasis hWtilde i]
  have hinner_E : ∀ j : Fin n,
      ⟪b j, E.toEuclideanLin utilde⟫_ℝ = (sortedEig hWtilde i - sortedEig hWhat j) * c j := by
    intro j
    have hE_eq : E.toEuclideanLin utilde =
        (What + E).toEuclideanLin utilde - What.toEuclideanLin utilde := by
      rw [map_add, LinearMap.add_apply, add_sub_cancel_left]
    have hsymm : ⟪b j, What.toEuclideanLin utilde⟫_ℝ = ⟪What.toEuclideanLin (b j), utilde⟫_ℝ := by
      have hadj := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hWhat) (b j) utilde
      simpa using hadj.symm
    rw [hE_eq, inner_sub_right, hWtilde_eig, inner_smul_right, hsymm, hWhat_eig j,
      inner_smul_left, conj_trivial]
    dsimp only [c]
    ring
  have hweyl_i := abs_le.mp (weyl_eigenvalue_bound hWhat hE hWtilde i)
  have hgap_bound : ∀ j ∈ Finset.univ.erase i,
      δ / 2 ≤ |sortedEig hWtilde i - sortedEig hWhat j| := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hsep := spectralGap_le_abs_sub (lams := sortedEig hWhat) hij
    rcases le_total (sortedEig hWhat i) (sortedEig hWhat j) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep
      exact le_abs.mpr (Or.inr (by linarith))
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
      exact le_abs.mpr (Or.inl (by linarith))
  have hsin_sq : (δ / 2) ^ 2 * (1 - c i ^ 2) ≤ Matrix.spectralNorm E ^ 2 := by
    calc (δ / 2) ^ 2 * (1 - c i ^ 2)
        = ∑ j ∈ Finset.univ.erase i, (δ / 2) ^ 2 * c j ^ 2 := by
          rw [← htail_sum, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.univ.erase i,
            ((sortedEig hWtilde i - sortedEig hWhat j) * c j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [mul_pow, ← sq_abs (sortedEig hWtilde i - sortedEig hWhat j)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (hgap_bound j hj) 2) (sq_nonneg _)
      _ = ∑ j ∈ Finset.univ.erase i, ⟪b j, E.toEuclideanLin utilde⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hinner_E j]
      _ ≤ ∑ j : Fin n, ⟪b j, E.toEuclideanLin utilde⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ ↦ sq_nonneg _)
      _ = ‖E.toEuclideanLin utilde‖ ^ 2 := by
          have hs' := b.sum_sq_norm_inner_right (E.toEuclideanLin utilde)
          simpa only [Real.norm_eq_abs, sq_abs] using hs'
      _ ≤ (Matrix.spectralNorm E * ‖utilde‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (Matrix.norm_toEuclideanLin_le_spectralNorm E utilde) 2
      _ = Matrix.spectralNorm E ^ 2 := by rw [hutilde_norm, mul_one]
  set x : ℝ := 1 - c i ^ 2
  have hx0 : 0 ≤ x := by dsimp only [x]; nlinarith
  have hx1 : x ≤ 1 := by dsimp only [x]; nlinarith [sq_nonneg (c i)]
  have hchord := one_sub_le_sqrt_one_sub hx0 hx1
  have hsqrt_x : Real.sqrt (1 - x) = c i := by
    have h1x : 1 - x = c i ^ 2 := by dsimp only [x]; ring
    rw [h1x, Real.sqrt_sq hci_nonneg]
  have hdiff_sq : ‖u - utilde‖ ^ 2 = 2 * (1 - c i) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm u utilde, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, hutilde_norm]
    dsimp only [c, u]
    ring
  have hx_bound : x ≤ (2 * Matrix.spectralNorm E / δ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hgap)]
    have hmul : x * (δ / 2) ^ 2 ≤ Matrix.spectralNorm E ^ 2 := by linarith
    linarith [show x * δ ^ 2 = x * (δ / 2) ^ 2 * 4 by ring,
      show (2 * Matrix.spectralNorm E) ^ 2 = Matrix.spectralNorm E ^ 2 * 4 by ring]
  have hnorm_sq : ‖u - utilde‖ ^ 2 ≤ (2 * Real.sqrt 2 * Matrix.spectralNorm E / δ) ^ 2 := by
    calc ‖u - utilde‖ ^ 2
        = 2 * (1 - Real.sqrt (1 - x)) := by rw [hdiff_sq, hsqrt_x]
      _ ≤ 2 * x := by linarith
      _ ≤ 2 * (2 * Matrix.spectralNorm E / δ) ^ 2 := by linarith
      _ = (2 * Real.sqrt 2 * Matrix.spectralNorm E / δ) ^ 2 := by
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          calc 2 * (2 * Matrix.spectralNorm E / δ) ^ 2
              = Real.sqrt 2 ^ 2 * (2 * Matrix.spectralNorm E / δ) ^ 2 := by rw [hsq2]
            _ = (2 * Real.sqrt 2 * Matrix.spectralNorm E / δ) ^ 2 := by ring
  have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * Matrix.spectralNorm E / δ :=
    div_nonneg (mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg E)) hgap.le
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hnorm_sq

/-- **One-dimensional Davis–Kahan eigenvector perturbation bound** (`main_ACHA.tex`, `eq:dk-bound`):
if `0 < δ_s` is the spectral gap of `What`, `Matrix.spectralNorm E ≤ δ_s / 2`, and the unit
eigenvectors `v_i`, `vtilde_i` are sign-aligned (`0 ≤ ⟪v_i, vtilde_i⟫`), then
`‖v_i - vtilde_i‖ ≤ 2 * √2 * Matrix.spectralNorm E / δ_s`. -/
theorem davis_kahan_eigvec_bound {n : ℕ} {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hgap : 0 < spectralGap (sortedEig hWhat))
    (hE_le : Matrix.spectralNorm E ≤ spectralGap (sortedEig hWhat) / 2)
    (i : Fin n)
    (halign : 0 ≤ ∑ k : Fin n, (sortedEigBasis hWhat i) k * (sortedEigBasis hWtilde i) k) :
    ‖WithLp.toLp 2 (⇑(sortedEigBasis hWhat i)) -
        WithLp.toLp 2 (⇑(sortedEigBasis hWtilde i))‖ ≤
      2 * Real.sqrt 2 * Matrix.spectralNorm E / spectralGap (sortedEig hWhat) := by
  simpa using davis_kahan_eigvec_bound_aux hWhat hE hWtilde hgap hE_le i 1 (one_pow 2)
    (by simpa using halign)

/-- Sign-invariant one-dimensional Davis–Kahan eigenvector perturbation bound: without any prior
sign alignment hypothesis, there exists `s ∈ {1, -1}` such that
`‖v_i - s • vtilde_i‖ ≤ 2 * √2 * Matrix.spectralNorm E / δ_s`. -/
theorem davis_kahan_eigvec_sign_bound {n : ℕ} {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hgap : 0 < spectralGap (sortedEig hWhat))
    (hE_le : Matrix.spectralNorm E ≤ spectralGap (sortedEig hWhat) / 2)
    (i : Fin n) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖WithLp.toLp 2 (⇑(sortedEigBasis hWhat i)) -
          s • WithLp.toLp 2 (⇑(sortedEigBasis hWtilde i))‖ ≤
        2 * Real.sqrt 2 * Matrix.spectralNorm E / spectralGap (sortedEig hWhat) := by
  rcases le_or_gt 0
      (∑ k : Fin n, (sortedEigBasis hWhat i) k * (sortedEigBasis hWtilde i) k) with
      hpos | hneg
  · exact ⟨1, Or.inl rfl, by
      simpa using davis_kahan_eigvec_bound hWhat hE hWtilde hgap hE_le i hpos⟩
  · refine ⟨-1, Or.inr rfl, davis_kahan_eigvec_bound_aux hWhat hE hWtilde hgap hE_le i (-1)
      (by norm_num) ?_⟩
    have hrew : (∑ k : Fin n,
          (sortedEigBasis hWhat i) k * ((-1 : ℝ) * (sortedEigBasis hWtilde i) k)) =
        -(∑ k : Fin n, (sortedEigBasis hWhat i) k * (sortedEigBasis hWtilde i) k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-! ### 5. Matrix Gradient Descent Diagonalization (`lemma:dp-dynammics`) -/

private lemma prefixProd_castSucc {N n : ℕ} (W : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (hk : k ≤ N) :
    prefixProd W k = prefixProd (fun i : Fin N ↦ W i.castSucc) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hkN1 : k < N + 1 := Nat.lt_succ_of_lt hkN
    simp only [prefixProd_succ, hkN1, hkN, ↓reduceDIte, ih hkN.le]
    rfl

private lemma prefixProd_eq_matrixProd {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    prefixProd W N = matrixProd W := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [prefixProd_succ, Nat.lt_succ_self N, ↓reduceDIte, matrixProd_succ]
    rw [prefixProd_castSucc W N le_rfl, ih]

private lemma suffixProdGo_eq_one_of_le {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (j k : ℕ) (hk : k ≤ j) : suffixProdGo W j k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot : ¬ (j < k ∧ k < N) := fun h ↦ by omega
    simp only [suffixProdGo_succ, hnot, ↓reduceDIte]
    exact ih (Nat.le_of_succ_le hk)

private lemma suffixProdGo_mul_mul_prefixProd {N n : ℕ}
    (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) (k : ℕ)
    (hjk : j.1 < k) (hk : k ≤ N) :
    suffixProdGo W j.1 k * W j * prefixProd W j.1 = prefixProd W k := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
    by_cases hjeq : j.1 = k
    · subst hjeq
      rw [suffixProdGo_succ]
      split_ifs with h1
      · exfalso; exact Nat.lt_irrefl _ h1.1
      · rw [suffixProdGo_eq_one_of_le W j.1 j.1 le_rfl, Matrix.one_mul, prefixProd_succ]
        split_ifs with h2
        · rfl
        · exfalso; exact h2 j.2
    · have hjk' : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) hjeq
      have hkN : k < N := Nat.lt_of_succ_le hk
      rw [suffixProdGo_succ]
      split_ifs with h1
      · rw [prefixProd_succ]
        split_ifs
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (suffixProdGo W j.1 k),
          ih hjk' hkN.le]
      · exfalso; exact h1 ⟨hjk', hkN⟩

/-- Product decomposition `matrixProd W = suffixProd W j * W j * prefixProd W j` for any factor
index `j : Fin N`. -/
theorem matrixProd_eq_suffix_mul_mul_prefix {N n : ℕ}
    (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    matrixProd W = suffixProd W j.1 * W j * prefixProd W j.1 := by
  rw [← prefixProd_eq_matrixProd, suffixProd_def]
  exact (suffixProdGo_mul_mul_prefixProd W j N j.2 le_rfl).symm

private lemma matrixProd_const {N n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixProd (fun _ : Fin N ↦ A) = A ^ N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [matrixProd_succ, ih, pow_succ']

private lemma prefixProd_const {N n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ N) :
    prefixProd (fun _ : Fin N ↦ A) k = A ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    simp only [prefixProd_succ, hkN, ↓reduceDIte, ih hkN.le, pow_succ']

private lemma suffixProdGo_const {N n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j k : ℕ)
    (hjk : j < k) (hk : k ≤ N) :
    suffixProdGo (fun _ : Fin N ↦ A) j k = A ^ (k - 1 - j) := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
    by_cases hjeq : j = k
    · subst hjeq
      rw [suffixProdGo_succ]
      split_ifs with h
      · exfalso; exact Nat.lt_irrefl _ h.1
      · simp [suffixProdGo_eq_one_of_le]
    · have hjk' : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) hjeq
      have hkN : k < N := Nat.lt_of_succ_le hk
      rw [suffixProdGo_succ]
      split_ifs with h
      · rw [ih hjk' hkN.le, show k + 1 - 1 - j = k - 1 - j + 1 by omega, pow_succ']
      · exfalso; exact h ⟨hjk', hkN⟩

private lemma dmfGrad_conj_diagonal {N n : ℕ} {Wtilde : Matrix (Fin n) (Fin n) ℝ}
    (hWtilde : Wtilde.IsHermitian) (d : Fin n → ℝ) (j : Fin N) :
    dmfGrad Wtilde
        (fun _ : Fin N ↦ eigMatrix hWtilde * Matrix.diagonal d * (eigMatrix hWtilde)ᵀ) j =
      eigMatrix hWtilde *
        Matrix.diagonal (fun i ↦ d i ^ (N - 1) * (d i ^ N - sortedEig hWtilde i)) *
        (eigMatrix hWtilde)ᵀ := by
  let V := eigMatrix hWtilde
  have hVl := eigMatrix_transpose_mul_self hWtilde
  have hVr := eigMatrix_mul_transpose_self hWtilde
  set A : Matrix (Fin n) (Fin n) ℝ := V * Matrix.diagonal d * Vᵀ
  have hA_symm : Aᵀ = A := by
    simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
  have hWtilde_sub : A ^ N - Wtilde =
      V * Matrix.diagonal (fun i ↦ d i ^ N - sortedEig hWtilde i) * Vᵀ := by
    calc A ^ N - Wtilde
        = V * Matrix.diagonal (fun i ↦ d i ^ N) * Vᵀ -
            V * Matrix.diagonal (sortedEig hWtilde) * Vᵀ := by
            rw [conj_diagonal_pow hVl hVr d N]
            exact congrArg (V * Matrix.diagonal (fun i ↦ d i ^ N) * Vᵀ - ·)
              (spectral_decomp_eigMatrix hWtilde)
      _ = V * Matrix.diagonal (fun i ↦ d i ^ N - sortedEig hWtilde i) * Vᵀ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  rw [dmfGrad_def, suffixProd_def, suffixProdGo_const A j.1 N j.2 le_rfl,
    prefixProd_const A j.1 j.2.le, matrixProd_const A, Matrix.transpose_pow,
    Matrix.transpose_pow, hA_symm, hWtilde_sub, conj_diagonal_pow hVl hVr d (N - 1 - j.1),
    conj_diagonal_pow hVl hVr d j.1, conj_diagonal_mul_conj_diagonal hVl,
    conj_diagonal_mul_conj_diagonal hVl]
  congr 3
  funext i
  have hexp : N - 1 - j.1 + j.1 = N - 1 := by have := j.2; omega
  calc d i ^ (N - 1 - j.1) * (d i ^ N - sortedEig hWtilde i) * d i ^ j.1
      = (d i ^ (N - 1 - j.1) * d i ^ j.1) * (d i ^ N - sortedEig hWtilde i) := by ring
    _ = d i ^ (N - 1 - j.1 + j.1) * (d i ^ N - sortedEig hWtilde i) := by rw [← pow_add]
    _ = d i ^ (N - 1) * (d i ^ N - sortedEig hWtilde i) := by rw [hexp]

/-- **Simultaneous diagonalization of DMF gradient descent dynamics** (`main_ACHA.tex`,
`lemma:dp-dynammics`): under identical initialization `W_j(0) = α I_n` and symmetric target
`Wtilde = V diag(λ̃) Vᵀ`, every factor `W_j(k)` and the product `W(k)` are diagonalized by
`V = eigMatrix hWtilde` with entries evolving by the decoupled scalar recurrence `scalarRec`. -/
theorem lemma_dp_dynamics (N n : ℕ) (α η : ℝ) {Wtilde : Matrix (Fin n) (Fin n) ℝ}
    (hWtilde : Wtilde.IsHermitian) :
    (∀ (k : ℕ) (j : Fin N),
      dmfTraj N n α η Wtilde k j =
        eigMatrix hWtilde *
          Matrix.diagonal (fun i ↦ scalarRec N α η (sortedEig hWtilde i) k) *
          (eigMatrix hWtilde)ᵀ) ∧
    (∀ k : ℕ,
      dmfProdTraj N n α η Wtilde k =
        eigMatrix hWtilde *
          Matrix.diagonal (fun i ↦ (scalarRec N α η (sortedEig hWtilde i) k) ^ N) *
          (eigMatrix hWtilde)ᵀ) := by
  let V := eigMatrix hWtilde
  have hVl := eigMatrix_transpose_mul_self hWtilde
  have hVr := eigMatrix_mul_transpose_self hWtilde
  have htraj : ∀ (k : ℕ) (j : Fin N),
      dmfTraj N n α η Wtilde k j =
        V * Matrix.diagonal (fun i ↦ scalarRec N α η (sortedEig hWtilde i) k) * Vᵀ := by
    intro k
    induction k with
    | zero =>
      intro j
      have hdiag0 : Matrix.diagonal (fun _ : Fin n ↦ α) = α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      simp only [dmfTraj_zero, scalarRec_zero]
      rw [hdiag0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVr]
    | succ k ih =>
      intro j
      have hfun : dmfTraj N n α η Wtilde k = fun _ : Fin N ↦
          V * Matrix.diagonal (fun i ↦ scalarRec N α η (sortedEig hWtilde i) k) * Vᵀ :=
        funext ih
      rw [dmfTraj_succ, hfun, dmfGrad_conj_diagonal hWtilde _ j]
      dsimp only [V]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; by_cases hab : a = b <;> simp [hab, scalarRec_succ, mul_assoc]
  refine ⟨htraj, fun k ↦ ?_⟩
  have hfun : dmfTraj N n α η Wtilde k = fun _ : Fin N ↦
      V * Matrix.diagonal (fun i ↦ scalarRec N α η (sortedEig hWtilde i) k) * Vᵀ :=
    funext (htraj k)
  rw [dmfProdTraj_def, hfun, matrixProd_const, conj_diagonal_pow hVl hVr _ N]

/-- Factor-wise specialization of `lemma_dp_dynamics`. -/
theorem lemma_dp_dynamics_factor (N n : ℕ) (α η : ℝ) {Wtilde : Matrix (Fin n) (Fin n) ℝ}
    (hWtilde : Wtilde.IsHermitian) (k : ℕ) (j : Fin N) :
    dmfTraj N n α η Wtilde k j =
      eigMatrix hWtilde *
        Matrix.diagonal (fun i ↦ scalarRec N α η (sortedEig hWtilde i) k) *
        (eigMatrix hWtilde)ᵀ :=
  (lemma_dp_dynamics N n α η hWtilde).1 k j

/-- End-to-end product specialization of `lemma_dp_dynamics`. -/
theorem lemma_dp_dynamics_prod (N n : ℕ) (α η : ℝ) {Wtilde : Matrix (Fin n) (Fin n) ℝ}
    (hWtilde : Wtilde.IsHermitian) (k : ℕ) :
    dmfProdTraj N n α η Wtilde k =
      eigMatrix hWtilde *
        Matrix.diagonal (fun i ↦ (scalarRec N α η (sortedEig hWtilde i) k) ^ N) *
        (eigMatrix hWtilde)ᵀ :=
  (lemma_dp_dynamics N n α η hWtilde).2 k

/-! ### 6. Top-`L` Submatrix Restriction and Frobenius Norm Bounds -/

/-- Restriction of an `n × n` matrix `V` to its first `L` columns (`L ≤ n`). -/
def topCols {n L : ℕ} (hLn : L ≤ n) (V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin L) ℝ :=
  fun r j ↦ V r (Fin.castLE hLn j)

@[simp] theorem topCols_apply {n L : ℕ} (hLn : L ≤ n) (V : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n) (j : Fin L) :
    topCols hLn V r j = V r (Fin.castLE hLn j) := rfl

/-- Restricting an orthogonal matrix `V` (`Vᵀ * V = 1`) to its first `L` columns yields an
isometric matrix (`(topCols hLn V)ᵀ * topCols hLn V = 1`). -/
theorem topCols_transpose_mul_self {n L : ℕ} (hLn : L ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) :
    (topCols hLn V)ᵀ * topCols hLn V = 1 := by
  ext i j
  have h := congrFun (congrFun hV (Fin.castLE hLn i)) (Fin.castLE hLn j)
  by_cases hij : i = j
  · subst hij; simpa [topCols, Matrix.mul_apply, Matrix.one_apply] using h
  · have hne : Fin.castLE hLn i ≠ Fin.castLE hLn j := fun h' ↦ hij (Fin.castLE_injective hLn h')
    simpa [topCols, Matrix.mul_apply, Matrix.one_apply, hij, hne] using h

/-- `topCols hLn V` has orthonormal columns (`IsOrthonormalCols`) when `Vᵀ * V = 1`. -/
theorem topCols_isOrthonormalCols {n L : ℕ} (hLn : L ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) :
    (topCols hLn V).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (topCols_transpose_mul_self hLn hV)

/-- Truncated diagonal conjugation `V * diagonal (if i < L then d i else 0) * Vᵀ` equals
`topCols hLn V * diagonal (d ∘ Fin.castLE hLn) * (topCols hLn V)ᵀ`. -/
theorem conj_diagonal_ite_lt_eq_topCols {n L : ℕ} (hLn : L ≤ n)
    (V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    V * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < L then d i else 0) * Vᵀ =
      topCols hLn V * Matrix.diagonal (fun j : Fin L ↦ d (Fin.castLE hLn j)) *
        (topCols hLn V)ᵀ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, topCols,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
  refine (Finset.sum_of_injOn (fun j : Fin L ↦ Fin.castLE hLn j)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hLn h)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k _ hk ↦ ?_)
    (fun j _ ↦ by simp [j.2])).symm
  have hkL : ¬ (k : ℕ) < L := fun hlt ↦ hk ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [hkL]

/-- `rankLTrunc hW L` equals `V_L * diagonal (λ_0, ..., λ_{L-1}) * V_Lᵀ` for `L ≤ n`. -/
theorem rankLTrunc_eq_topCols {n L : ℕ} (hLn : L ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    rankLTrunc hW L =
      topCols hLn (eigMatrix hW) *
        Matrix.diagonal (fun j : Fin L ↦ sortedEig hW (Fin.castLE hLn j)) *
        (topCols hLn (eigMatrix hW))ᵀ := by
  rw [rankLTrunc_def]
  exact conj_diagonal_ite_lt_eq_topCols hLn (eigMatrix hW) (sortedEig hW)

/-- Sorted eigenvalues of a real diagonal matrix `Matrix.diagonal d` with nonincreasing entries
`Antitone d` recover `d` verbatim. -/
theorem sortedEig_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hanti : Antitone d)
    (hD : (Matrix.diagonal d).IsHermitian) (i : Fin n) :
    sortedEig hD i = d i := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  have hbasis : hS.eigenvalues finrank_euclideanSpace_fin = d := by
    refine hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
      (EuclideanSpace.basisFun (Fin n) ℝ) hanti ?_
    intro j
    ext r
    by_cases hr : r = j <;>
      simp [hr, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  exact congrFun hbasis i

section
open scoped Matrix.Norms.Frobenius

/-- Frobenius norm bound on `topCols hLn Vtilde - topCols hLn V` from per-column `ℓ^2` bounds. -/
theorem frobenius_norm_topCols_sub_le {n L : ℕ} (hLn : L ≤ n)
    {Vtilde V : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ j : Fin L,
      ‖WithLp.toLp 2 (fun r : Fin n ↦ Vtilde r (Fin.castLE hLn j)) -
          WithLp.toLp 2 (fun r : Fin n ↦ V r (Fin.castLE hLn j))‖ ≤ C) :
    ‖topCols hLn Vtilde - topCols hLn V‖ ≤ Real.sqrt L * C := by
  have hsq : ‖topCols hLn Vtilde - topCols hLn V‖ ^ 2 ≤ (Real.sqrt L * C) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg L), Finset.sum_comm]
    simp_rw [Real.rpow_two]
    calc
      ∑ j : Fin L, ∑ r : Fin n, ‖(topCols hLn Vtilde - topCols hLn V) r j‖ ^ 2
          = ∑ j : Fin L,
              ‖WithLp.toLp 2 (fun r : Fin n ↦ Vtilde r (Fin.castLE hLn j)) -
                WithLp.toLp 2 (fun r : Fin n ↦ V r (Fin.castLE hLn j))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [topCols, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _j : Fin L, C ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
      _ = (L : ℝ) * C ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Frobenius norm of a diagonal matrix is bounded by `√L` times the max entry. -/
theorem frobenius_norm_diagonal_le {L : ℕ} {d : Fin L → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ j : Fin L, |d j| ≤ C) :
    ‖Matrix.diagonal d‖ ≤ Real.sqrt L * C := by
  have hsq : ‖Matrix.diagonal d‖ ^ 2 ≤ (Real.sqrt L * C) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg L)]
    simp_rw [Real.rpow_two]
    calc
      ∑ i : Fin L, ∑ j : Fin L, ‖Matrix.diagonal d i j‖ ^ 2
          = ∑ i : Fin L, |d i| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp [Real.norm_eq_abs, sq_abs]
            · intro j _ hji; simp [hji.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ ≤ ∑ _i : Fin L, C ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
      _ = (L : ℝ) * C ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### 7. Exact Fréchet Gradient Verification for `dmfLoss` -/

private lemma prefixProd_update_eq {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (j : Fin N) (X : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k ≤ j.1) :
    prefixProd (Function.update W j X) k = prefixProd W k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkj : k < j.1 := Nat.lt_of_succ_le hk
    have hkN : k < N := lt_trans hkj j.2
    have hne : (⟨k, hkN⟩ : Fin N) ≠ j := by
      intro h; exact hkj.ne (congrArg Fin.val h)
    simp only [prefixProd_succ, hkN, ↓reduceDIte, ih hkj.le, Function.update_of_ne hne]

private lemma suffixProdGo_update_eq {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (j : Fin N) (X : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    suffixProdGo (Function.update W j X) j.1 m = suffixProdGo W j.1 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [suffixProdGo_succ]
    split_ifs with h
    · have hne : (⟨m, h.2⟩ : Fin N) ≠ j := by
        intro heq; exact h.1.ne' (congrArg Fin.val heq)
      rw [ih, Function.update_of_ne hne]
    · exact ih

private lemma frobenius_norm_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ r : Fin n, ∑ c : Fin n, (A r c) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Cauchy–Schwarz inequality for the Frobenius inner product on square matrices. -/
theorem abs_sum_mul_le_frobenius_norm {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ) :
    |∑ r : Fin n, ∑ c : Fin n, G r c * H r c| ≤ ‖G‖ * ‖H‖ := by
  have h1 : |∑ r : Fin n, ∑ c : Fin n, G r c * H r c| ≤
      ∑ p : Fin n × Fin n, |G p.1 p.2| * |H p.1 p.2| := by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ ↦ ?_)
    simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun c : Fin n ↦ G r c * H r c) Finset.univ
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n × Fin n))
    (fun p ↦ |G p.1 p.2|) (fun p ↦ |H p.1 p.2|)
  have hG : Real.sqrt (∑ p : Fin n × Fin n, |G p.1 p.2| ^ 2) = ‖G‖ := by
    rw [Fintype.sum_prod_type]; simp_rw [sq_abs]
    rw [← frobenius_norm_sq_eq G, Real.sqrt_sq (norm_nonneg G)]
  have hH : Real.sqrt (∑ p : Fin n × Fin n, |H p.1 p.2| ^ 2) = ‖H‖ := by
    rw [Fintype.sum_prod_type]; simp_rw [sq_abs]
    rw [← frobenius_norm_sq_eq H, Real.sqrt_sq (norm_nonneg H)]
  rw [hG, hH] at hcs
  exact le_trans h1 hcs

/-- The DMF gradient `dmfGrad Target W j` is the exact Fréchet derivative (with respect to the
Frobenius inner product) of `X ↦ dmfLoss (Function.update W j X) Target` at `W j` (`main_ACHA.tex`,
`eq:MF`, `eq:dp-est`). -/
theorem dmfLoss_hasFDerivAt {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Target : Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    let G := dmfGrad Target W j
    let f' : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun H ↦ ∑ r : Fin n, ∑ c : Fin n, G r c * H r c
          map_add' := fun A B ↦ by
            simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c A ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring }
        ‖G‖ (abs_sum_mul_le_frobenius_norm G)
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ dmfLoss (Function.update W j X) Target)
      f' (W j) := by
  intro G f'
  let S := suffixProd W j.1
  let P := prefixProd W j.1
  let R := matrixProd W - Target
  have hprod : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      matrixProd (Function.update W j X) = S * X * P := fun X ↦ by
    rw [matrixProd_eq_suffix_mul_mul_prefix _ j, Function.update_self,
      prefixProd_update_eq W j X le_rfl]
    dsimp only [S]
    rw [suffixProd_def, suffixProd_def, suffixProdGo_update_eq W j X N]
  have hR_eq : matrixProd W = S * W j * P := matrixProd_eq_suffix_mul_mul_prefix W j
  have htrace : ∀ H : Matrix (Fin n) (Fin n) ℝ,
      ∑ r : Fin n, ∑ c : Fin n, R r c * (S * H * P) r c =
        ∑ i : Fin n, ∑ k : Fin n, G i k * H i k := fun H ↦ by
    have hG_eq : G = Sᵀ * R * Pᵀ := rfl
    let f : Fin n → Fin n → Fin n → Fin n → ℝ :=
      fun r c k i ↦ R r c * S r i * P k c * H i k
    calc
      ∑ r : Fin n, ∑ c : Fin n, R r c * (S * H * P) r c
          = ∑ r : Fin n, ∑ c : Fin n, R r c *
              ∑ k : Fin n, (∑ i : Fin n, S r i * H i k) * P k c := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            simp [Matrix.mul_apply]
      _ = ∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin n, ∑ i : Fin n, f r c k i := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; ring
      _ = ∑ r : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ k : Fin n, f r c k i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin n, ∑ i : Fin n, ∑ c : Fin n, ∑ k : Fin n, f r c k i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin n, f r c k i :=
            Finset.sum_comm
      _ = ∑ i : Fin n, ∑ r : Fin n, ∑ k : Fin n, ∑ c : Fin n, f r c k i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, ∑ c : Fin n, f r c k i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ c : Fin n, ∑ r : Fin n, f r c k i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin n, G i k * H i k := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hG_eq]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [f]; ring
  have hrem_eq : ∀ H : Matrix (Fin n) (Fin n) ℝ,
      dmfLoss (Function.update W j (W j + H)) Target -
        dmfLoss (Function.update W j (W j)) Target -
        ∑ r : Fin n, ∑ c : Fin n, G r c * H r c =
        (1 / 2 : ℝ) * ‖S * H * P‖ ^ 2 := fun H ↦ by
    rw [Function.update_eq_self, dmfLoss_def, dmfLoss_def, hprod (W j + H)]
    have hdiff : S * (W j + H) * P - Target = R + S * H * P := by
      rw [Matrix.mul_add, Matrix.add_mul, ← hR_eq]; dsimp only [R]; abel
    rw [hdiff, frobenius_norm_sq_eq (R + S * H * P), frobenius_norm_sq_eq R,
      frobenius_norm_sq_eq (S * H * P), ← htrace H]
    simp only [Matrix.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let K : ℝ := (‖S‖ * ‖P‖ + 1) ^ 2
  have hK_pos : 0 < K := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / K, div_pos hc hK_pos, fun {H} hH ↦ ?_⟩
  rw [dist_zero_right] at hH
  change ‖dmfLoss (Function.update W j (W j + H)) Target -
      dmfLoss (Function.update W j (W j)) Target -
      ∑ r : Fin n, ∑ c : Fin n, G r c * H r c‖ ≤ c * ‖H‖
  rw [hrem_eq H, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmul : ‖S * H * P‖ ≤ (‖S‖ * ‖P‖) * ‖H‖ := by
    calc
      ‖S * H * P‖ ≤ ‖S * H‖ * ‖P‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖S‖ * ‖H‖) * ‖P‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _)
          (norm_nonneg _)
      _ = (‖S‖ * ‖P‖) * ‖H‖ := by ring
  have hsq : ‖S * H * P‖ ^ 2 ≤ K * ‖H‖ ^ 2 := by
    calc
      ‖S * H * P‖ ^ 2 ≤ ((‖S‖ * ‖P‖) * ‖H‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmul 2
      _ = (‖S‖ * ‖P‖) ^ 2 * ‖H‖ ^ 2 := by ring
      _ ≤ K * ‖H‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hc_bound : K * ‖H‖ ≤ c := by
    have h1 := (mul_le_mul_of_nonneg_left hH.le hK_pos.le)
    rwa [mul_div_cancel₀ _ hK_pos.ne'] at h1
  calc
    (1 / 2 : ℝ) * ‖S * H * P‖ ^ 2 ≤ 1 * (K * ‖H‖ ^ 2) := by nlinarith [sq_nonneg ‖S * H * P‖]
    _ = (K * ‖H‖) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hc_bound (norm_nonneg H)

end

end Papers.arxiv_2605_28613
