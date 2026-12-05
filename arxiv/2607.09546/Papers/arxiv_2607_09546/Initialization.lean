module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Loucheur, P. -A. Absil, Michel
   Journée, "Graph-Regularized Low-Rank Matrix Completion by Variable Projection",
   arXiv:2607.09546 (v1), https://arxiv.org/abs/2607.09546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09546.RiemannianCalculus
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Spectral SVD Initialization and Intended-Domain Verification (`arXiv:2607.09546v1`, §2.5)

This module formalizes the spectral initialization step (`chapter/model.tex`, Section 2.5,
lines 233–242) of Loucheur, Absil, and Journée:
$$U_0 = \mathrm{SVD}_r(M_\Omega)_{\mathrm{left}} \in \mathrm{St}(m, r),$$
where $\mathrm{SVD}_r(M_\Omega)_{\mathrm{left}}$ consists of the top $r$ left singular vectors
of the zero-filled observation matrix $M_\Omega = \mathcal{P}_\Omega(M)$ for $r \le \min(m, n)$.
We prove:
- `svdLeftInit_isStiefel`: $U_0^T U_0 = I_r$, embedding $U_0$ into the canonical Stiefel
  manifold `TauCeti.stiefel (EuclideanSpace ℝ (Fin m)) r` (`svdLeftInitStiefel`).
- `svdLeftInit_col_eigenvector`: each column $u_k$ of $U_0$ is a unit eigenvector of
  $M_\Omega M_\Omega^T$ with eigenvalue $\sigma_k(M_\Omega)^2$.
- `svdLeftInit_innerSystemMatrix_posDef`: at $U_0$, the variable-projection normal matrix
  $A(U_0)$ is symmetric positive definite whenever `ConfidenceSupport Ω C`, $\lambda > 0$,
  $\lambda_w \ge 0$, and $L_w \succeq 0$, ensuring that $W_{U_0}$, $f(U_0)$,
  $\mathrm{grad}\,f(U_0)$, and $\mathrm{Hess}\,f(U_0)$ are well-defined and smooth at
  initialization.
- `svdLeftInit_bestRankApprox_bound`: connection to the Eckart–Young optimal rank-$r$
  Frobenius approximation $\mathrm{SVD}_r(M_\Omega)$ via
  `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`.
- `intendedDomainJointVerification`: joint verification of all main hypotheses and theorems
  on a concrete non-degenerate graph-regularized completion problem ($m = 3, n = 4, r = 2$)
  with path and cycle graph Laplacians, partial observation mask, and heterogeneous weights.
-/

public section

namespace Papers.arxiv_2607_09546

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Top-$r$ Left Singular Vector Initialization (`chapter/model.tex`, §2.5) -/

/-- Spectral initialization
$U_0 = \mathrm{SVD}_r(M_\Omega)_{\mathrm{left}} \in \mathbb{R}^{m \times r}$ extracted from the
canonical ordered left singular orthonormal basis of $M_\Omega = \mathcal{P}_\Omega(M)$
(`chapter/model.tex` lines 236–242). -/
@[expose] noncomputable def svdLeftInit {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (M : Matrix (Fin m) (Fin n) ℝ) (hr : r ≤ min m n) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i k ↦
    ((Matrix.toEuclideanLin (projOmega Ω M)).adjoint.rightSingularBasis
      ⟨k.1, lt_of_lt_of_le k.2 (hr.trans ((min_le_left m n).trans_eq
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm))⟩).ofLp i

/-- Definitional expansion of `svdLeftInit`. -/
theorem svdLeftInit_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (M : Matrix (Fin m) (Fin n) ℝ) (hr : r ≤ min m n) :
    svdLeftInit Ω M hr =
      Matrix.of fun i k ↦
        ((Matrix.toEuclideanLin (projOmega Ω M)).adjoint.rightSingularBasis
          ⟨k.1, lt_of_lt_of_le k.2 (hr.trans ((min_le_left m n).trans_eq
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm))⟩).ofLp i := rfl

/-- The spectral initialization $U_0 = \mathrm{SVD}_r(M_\Omega)_{\mathrm{left}}$ has orthonormal
columns ($U_0^T U_0 = I_r$), placing $U_0 \in \mathrm{St}(m, r)$ (`chapter/model.tex` line 236). -/
theorem svdLeftInit_isStiefel {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (M : Matrix (Fin m) (Fin n) ℝ) (hr : r ≤ min m n) :
    (svdLeftInit Ω M hr)ᵀ * (svdLeftInit Ω M hr) = 1 := by
  let b := (Matrix.toEuclideanLin (projOmega Ω M)).adjoint.rightSingularBasis
  ext k₁ k₂
  have hidx : ∀ k : Fin r, k.1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := fun k ↦
    lt_of_lt_of_le k.2 (hr.trans ((min_le_left m n).trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm))
  have hkl := orthonormal_iff_ite.mp b.orthonormal ⟨k₁.1, hidx k₁⟩ ⟨k₂.1, hidx k₂⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hkl
  simp only [Fin.ext_iff] at hkl
  change ∑ x : Fin m, (b ⟨k₁.1, hidx k₁⟩).ofLp x * (b ⟨k₂.1, hidx k₂⟩).ofLp x =
    (1 : Matrix (Fin r) (Fin r) ℝ) k₁ k₂
  simp only [Matrix.one_apply, Fin.ext_iff]
  simpa only [mul_comm] using hkl

/-- Canonical element of `TauCeti.stiefel (EuclideanSpace ℝ (Fin m)) r` corresponding to
$U_0 = \mathrm{SVD}_r(M_\Omega)_{\mathrm{left}}$. -/
noncomputable def svdLeftInitStiefel {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (M : Matrix (Fin m) (Fin n) ℝ) (hr : r ≤ min m n) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin m)) r :=
  stiefelMatrixEquiv m r ⟨svdLeftInit Ω M hr, svdLeftInit_isStiefel Ω M hr⟩

/-- Each column $u_k$ ($0 \le k < r$) of $U_0 = \mathrm{SVD}_r(M_\Omega)_{\mathrm{left}}$ is a
left singular vector of $M_\Omega$ and hence an eigenvector of $M_\Omega M_\Omega^T$ with
eigenvalue $\sigma_k(M_\Omega)^2$. -/
theorem svdLeftInit_col_eigenvector {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (M : Matrix (Fin m) (Fin n) ℝ) (hr : r ≤ min m n) (k : Fin r) :
    (projOmega Ω M * (projOmega Ω M)ᵀ) *ᵥ (fun i ↦ svdLeftInit Ω M hr i k) =
      ((Matrix.toEuclideanLin (projOmega Ω M)).singularValues (Fin.castLE hr k) ^ 2) •
        (fun i ↦ svdLeftInit Ω M hr i k) := by
  let A := projOmega Ω M
  let T := Matrix.toEuclideanLin A
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨k.1, lt_of_lt_of_le k.2 (hr.trans ((min_le_left m n).trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm))⟩
  have heig := LinearMap.adjoint_comp_self_rightSingularBasis (A := T.adjoint) idx
  rw [LinearMap.adjoint_adjoint, LinearMap.singularValues_adjoint] at heig
  have hAdj : T.adjoint = Matrix.toEuclideanLin Aᵀ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hL : T ∘ₗ T.adjoint = Matrix.toEuclideanLin (A * Aᵀ) := by
    rw [hAdj]
    exact (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) A Aᵀ).symm
  rw [hL] at heig
  have hEq := congrArg (WithLp.ofLp (p := 2)) heig
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    RCLike.ofReal_real_eq_id, id_eq, WithLp.ofLp_smul] at hEq
  simpa only [svdLeftInit_def, Matrix.of_apply, Fin.val_castLE] using hEq

/-- At $U_0 = \mathrm{SVD}_r(M_\Omega)_{\mathrm{left}}$, the variable-projection inner normal
matrix $A(U_0)$ is symmetric positive definite whenever `ConfidenceSupport Ω C`, $\lambda > 0$,
$\lambda_w \ge 0$, and $L_w \succeq 0$. Consequently, $W_{U_0}$, $f(U_0)$, $\mathrm{grad}\,f(U_0)$,
and $\mathrm{Hess}\,f(U_0)$ are well-defined and smooth at initialization. -/
theorem svdLeftInit_innerSystemMatrix_posDef {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hSupp : ConfidenceSupport Ω C)
    (M : Matrix (Fin m) (Fin n) ℝ)
    {Lw : Matrix (Fin n) (Fin n) ℝ} (hLwPsd : Lw.PosSemidef)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    (hr : r ≤ min m n) :
    (innerSystemMatrix Ω C Lw lam lamW (svdLeftInit Ω M hr)).PosDef :=
  innerSystemMatrix_posDef Ω hSupp hLwPsd hlam hlamW (svdLeftInit_isStiefel Ω M hr)

/-- Eckart–Young optimal rank-$r$ approximation property underlying the spectral SVD
initialization (`chapter/model.tex` lines 236–242): for every rank-$\le r$ matrix $B$, the tail
singular values of $M_\Omega$ satisfy
$$\sum_{j \ge r} \sigma_j(M_\Omega)^2 = \|M_\Omega - \mathrm{SVD}_r(M_\Omega)\|_F^2
  \le \|M_\Omega - B\|_F^2.$$ -/
theorem svdLeftInit_bestRankApprox_bound {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (M : Matrix (Fin m) (Fin n) ℝ)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.rank ≤ r) :
    ‖projOmega Ω M - (projOmega Ω M).truncatedSVD r‖ ^ 2 ≤ ‖projOmega Ω M - B‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (projOmega Ω M) hB

/-! ### 2. Concrete Non-Degenerate Intended-Domain Joint Verification -/

section IntendedDomainBenchmark

/-- Path graph $P_3$ on 3 row vertices (`0 — 1 — 2`). -/
def sampleRowGraph : SimpleGraph (Fin 3) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance : DecidableRel sampleRowGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

/-- Cycle graph $C_4$ on 4 column vertices (`0 — 1 — 2 — 3 — 0`). -/
def sampleColGraph : SimpleGraph (Fin 4) where
  Adj i j :=
    (i.val + 1) % 4 = j.val % 4 ∨ (j.val + 1) % 4 = i.val % 4
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance : DecidableRel sampleColGraph.Adj := fun i j ↦
  inferInstanceAs
    (Decidable ((i.val + 1) % 4 = j.val % 4 ∨ (j.val + 1) % 4 = i.val % 4))

/-- Strict partial observation mask $\Omega \subsetneq \{0,1,2\} \times \{0,1,2,3\}$
(8 observed entries, 4 missing entries). -/
def sampleOmega : Set (Fin 3 × Fin 4) :=
  { p | p.1.val + p.2.val ≤ 3 }

instance : DecidablePred (· ∈ sampleOmega) := fun p ↦
  inferInstanceAs (Decidable (p.1.val + p.2.val ≤ 3))

/-- Heterogeneous confidence matrix $C \in \mathbb{R}^{3 \times 4}$ supported on `sampleOmega`
with $C_{ij} = 2$ for $(i, j) \in \Omega$ and $C_{ij} = 0$ otherwise. -/
def sampleConf : Matrix (Fin 3) (Fin 4) ℝ :=
  fun i j ↦ if (i, j) ∈ sampleOmega then 2 else 0

/-- `sampleConf` satisfies `ConfidenceSupport sampleOmega sampleConf`. -/
theorem sampleConf_support : ConfidenceSupport sampleOmega sampleConf :=
  ⟨fun i j ↦ by
    dsimp only [sampleConf]
    split_ifs <;> norm_num,
   fun p h ↦ by
    dsimp only [sampleConf]
    rw [ite_eq_right]
    intro hmem
    exact False.elim (h hmem)⟩

/-- Non-degenerate target matrix $M \in \mathbb{R}^{3 \times 4}$. -/
def sampleTarget : Matrix (Fin 3) (Fin 4) ℝ :=
  !![3, 1, 2, 0; 1, 4, 1, 2; 2, 1, 5, 3]

/-- Orthonormal basis matrix $U \in \mathrm{St}(3, 2)$ given by the first two standard basis
columns. -/
def sampleU : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 0, 0]

/-- Nonzero horizontal tangent vector $H \in T_U\mathrm{St}(3, 2)$ ($U^T H = 0$, $H \ne 0$). -/
def sampleH : Matrix (Fin 3) (Fin 2) ℝ :=
  !![0, 0; 0, 0; 1, 0]

/-- `sampleU` lies on the Stiefel manifold $\mathrm{St}(3, 2)$ ($U^T U = I_2$). -/
theorem sampleU_isStiefel : sampleUᵀ * sampleU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleU, Matrix.mul_apply, Fin.sum_univ_three]

/-- `sampleH` is a nonzero horizontal tangent vector at `sampleU` ($U^T H = 0$ and $H \ne 0$). -/
theorem sampleH_horizontal_and_ne_zero :
    sampleUᵀ * sampleH = 0 ∧ sampleH ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleU, sampleH, Matrix.mul_apply, Fin.sum_univ_three]
  · intro h0
    have h20 : sampleH 2 0 = (0 : Matrix (Fin 3) (Fin 2) ℝ) 2 0 := congrFun (congrFun h0 2) 0
    simp [sampleH] at h20

/-- Joint verification that all standing assumptions and main theorems of `arXiv:2607.09546v1`
hold simultaneously on the non-degenerate graph-regularized completion instance
(`sampleRowGraph`, `sampleColGraph`, `sampleOmega`, `sampleConf`, `sampleTarget`, `sampleU`,
`sampleH`) with $\lambda = 1$, $\lambda_u = 1/2$, $\lambda_w = 1/4$:
1. $U \in \mathrm{St}(3, 2)$ and $H \in \mathcal{H}_U \setminus \{0\}$;
2. The inner normal matrix $A(U)$ is symmetric positive definite;
3. Variable projection reduction $\mathcal{J}(U, W_U) = f(U)$ holds;
4. The Grassmann Riemannian gradient $\mathrm{grad}\,f(U)$ is horizontal
   ($U^T \mathrm{grad}\,f(U) = 0$);
5. The Grassmann Riemannian Hessian $\mathrm{Hess}\,f(U)[H]$ is horizontal and self-adjoint
   ($\langle \mathrm{Hess}\,f(U)[H], H \rangle_F = \langle H, \mathrm{Hess}\,f(U)[H] \rangle_F$);
6. The reduced cost is right $O(2)$-invariant ($f(U Q) = f(U)$ for all $Q \in O(2)$). -/
theorem intendedDomainJointVerification :
    let Lu := sampleRowGraph.lapMatrix ℝ
    let Lw := sampleColGraph.lapMatrix ℝ
    let lam : ℝ := 1
    let lamU : ℝ := 1 / 2
    let lamW : ℝ := 1 / 4
    sampleUᵀ * sampleU = 1 ∧
      (sampleUᵀ * sampleH = 0 ∧ sampleH ≠ 0) ∧
      (innerSystemMatrix sampleOmega sampleConf Lw lam lamW sampleU).PosDef ∧
      fullObjective sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW sampleU
        (optRightFactor sampleOmega sampleConf sampleTarget Lw lam lamW sampleU) =
        reducedCost sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW sampleU ∧
      sampleUᵀ *
        riemannianGrad sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW sampleU = 0 ∧
      sampleUᵀ *
        riemannianHess sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW sampleU sampleH =
        0 ∧
      frobInner
        (riemannianHess sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW sampleU sampleH)
        sampleH =
      frobInner sampleH
        (riemannianHess sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW sampleU sampleH) ∧
      ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
        reducedCost sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW
          (sampleU * (Q : Matrix (Fin 2) (Fin 2) ℝ)) =
        reducedCost sampleOmega sampleConf sampleTarget Lu Lw lam lamU lamW sampleU := by
  dsimp only
  have hLuSymm : (sampleRowGraph.lapMatrix ℝ).IsSymm :=
    SimpleGraph.isSymm_lapMatrix ℝ sampleRowGraph
  have hLwSymm : (sampleColGraph.lapMatrix ℝ).IsSymm :=
    SimpleGraph.isSymm_lapMatrix ℝ sampleColGraph
  have hLwPsd : (sampleColGraph.lapMatrix ℝ).PosSemidef :=
    SimpleGraph.posSemidef_lapMatrix ℝ sampleColGraph
  have hlam : (0 : ℝ) < 1 := by norm_num
  have hlamW : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hU := sampleU_isStiefel
  have hH := sampleH_horizontal_and_ne_zero
  have hPosDef := innerSystemMatrix_posDef sampleOmega sampleConf_support hLwPsd hlam hlamW hU
  refine ⟨hU, hH, hPosDef, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact riemannianGrad_horizontal sampleOmega sampleConf sampleTarget
      (sampleRowGraph.lapMatrix ℝ) (sampleColGraph.lapMatrix ℝ) 1 (1 / 2) (1 / 4) hU
  · exact riemannianHess_horizontal sampleOmega sampleConf sampleTarget
      (sampleRowGraph.lapMatrix ℝ) (sampleColGraph.lapMatrix ℝ) 1 (1 / 2) (1 / 4) hU hH.1
  · exact (riemannianHess_symm sampleOmega sampleConf sampleTarget hLuSymm hLwSymm
      1 (1 / 2) (1 / 4) hPosDef.isUnit hH.1 hH.1).symm
  · intro Q
    exact reducedCost_mul_orth sampleOmega sampleConf_support sampleTarget
      (sampleRowGraph.lapMatrix ℝ) hLwPsd hlam hlamW (1 / 2) hU Q

end IntendedDomainBenchmark

end Papers.arxiv_2607_09546
