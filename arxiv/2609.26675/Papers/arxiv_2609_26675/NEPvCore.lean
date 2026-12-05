module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Lei-Hong Zhang,
   Zhaojun Bai, "NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm
   Regularization", arXiv:2609.26675, https://arxiv.org/abs/2609.26675. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2609_26675.SparsityEffect
public import Papers.arxiv_2609_26675.StiefelNorms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.ClusterPt

/-!
# Core NEPv Framework: KKT Eligibility, Ansatz, Convex Composition, and `(2,1)`-Regularization

Core theoretical framework for nonlinear eigenvalue problems with eigenvector dependency (NEPv) on
the real Stiefel manifold under standard Lean axioms (`arXiv:2609.26675v1`, Sections 2 and 3):

1. First-order Stiefel KKT optimality `IsStiefelKKT`, eigenvector-dependent nonlinear eigenvalue
   problems `IsNEPvSolution`, and the KKT-to-NEPv eligibility equivalence
   `isStiefelKKT_iff_isNEPvSolution_and_isSymm`.
2. The NEPv Ansatz `NEPvAnsatz`, self-consistent-field (SCF) sequences `IsSCFSequence` with
   objective monotonicity and accumulation-point NEPv convergence, and global-maximizer NEPv and
   top-eigenvalue optimality `isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq`.
3. Atomic functions `IsAtomicNEPv` and `IsEqAtomicNEPv`, consistent atomic families
   `IsAtomicNEPvFamily`, composite NEPv matrices `compositeNEPvMatrix`, and convex-composition
   Ansatz and maximizer optimality (`nepvAnsatz_comp_convex`,
   `isMaxOn_comp_convex_imp_isNEPvSolution_and_eigenvalues₀_eq`).
4. Exact and $\varepsilon_0$-smoothed $(2,1)$-regularized objectives `regObj` and `smoothedRegObj`,
   smoothed NEPv matrices `smoothedNEPvMatrix`, Euclidean gradients `smoothedRegGrad`, and the main
   regularized NEPv Ansatz and maximizer theorem (`smoothedRegObj_exists_orthogonal_step`,
   `smoothedRegObj_nepvAnsatz`,
   `isMaxOn_smoothedRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq`).

## Main declarations

* `IsStiefelKKT`, `IsNEPvSolution`, `isNEPvSolution_iff_mul_eq_compression`,
  `isStiefelKKT_iff_isNEPvSolution_and_isSymm`.
* `NEPvAnsatz`, `IsSCFSequence`, `exists_isSCFSequence`, `IsSCFSequence.monotone_obj`,
  `IsSCFSequence.mapClusterPt_isNEPvSolution_and_eigenvalues₀_eq`,
  `isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `IsAtomicNEPv`, `IsEqAtomicNEPv`, `IsEqAtomicNEPv.isAtomicNEPv`, `IsAtomicNEPv.nepvAnsatz`,
  `IsAtomicNEPvFamily`, `partialDeriv`, `compositeNEPvMatrix`, `isSymm_compositeNEPvMatrix`,
  `nepvAnsatz_comp_convex`, `isMaxOn_comp_convex_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `regObj`, `smoothedRegObj`, `smoothedNEPvMatrix`, `isSymm_smoothedNEPvMatrix`,
  `smoothedRegGrad`, `smoothedRegObj_exists_orthogonal_step`, `smoothedRegObj_nepvAnsatz`,
  `isMaxOn_smoothedRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq`.

## Source correspondence

`arXiv:2609.26675v1` (`NEPvL21rep.tex`):
* `\eqref{eq:OptSTM:NEPv}`, `\eqref{eq:KKT}`, `\label{thm:H(P)-eligibility}`,
  `\eqref{eq:cond:KKT=NEPv}`: `IsNEPvSolution`, `IsStiefelKKT`,
  `isStiefelKKT_iff_isNEPvSolution_and_isSymm`.
* Section 2.1 NEPv Ansatz and `\eqref{eq:SCF-form:NEPv:intro}`: `NEPvAnsatz`, `IsSCFSequence`,
  `exists_isSCFSequence`, `IsSCFSequence.monotone_obj`,
  `IsSCFSequence.mapClusterPt_isNEPvSolution_and_eigenvalues₀_eq`,
  `isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `\eqref{eq:cond4AF-NEPv}`, `\eqref{eq:g-cvx-comp}`, `\eqref{eq:cond4AF-NEPv:cvx}`,
  `\eqref{eq:psi-i}`, `\eqref{eq:H(P)-comp-form}`, `\label{thm:main-NEPv-cvx}`:
  `IsAtomicNEPv`, `IsEqAtomicNEPv`, `IsAtomicNEPvFamily`, `partialDeriv`, `compositeNEPvMatrix`,
  `nepvAnsatz_comp_convex`, `isMaxOn_comp_convex_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `\eqref{eq:OptSTM+L21}`, `\eqref{eq:OptSTM+L21:eps}`, `\eqref{eq:OptSTM+L21:H(P)-eps}`,
  `\eqref{eq:OptSTM+L21:NEPv-eps}`, `\eqref{eq:partD+L21:work-eps}`,
  `\label{thm:main-NEPv-cvx+L21:eps}`: `regObj`, `smoothedRegObj`, `smoothedNEPvMatrix`,
  `smoothedRegGrad`, `smoothedRegObj_exists_orthogonal_step`, `smoothedRegObj_nepvAnsatz`,
  `isMaxOn_smoothedRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq`.

## Formalization notes

In `\label{thm:main-NEPv-cvx}` (`NEPvL21rep.tex`, lines 683--696), the nonnegativity condition
$\psi_i(x) \ge 0$ for inequality-type atomic indices $i$ is stated inside item (a) rather than in
the theorem preamble (unlike `\label{thm:main-NEPv-cvx+L21:eps}`, lines 868--890, where it is
placed in the preamble). Item (b) requires that sign hypothesis (or the resulting NEPv Ansatz);
`isMaxOn_comp_convex_imp_isNEPvSolution_and_eigenvalues₀_eq` includes it explicitly, and a
counterexample without it is formalized in `Papers.«arxiv-2609.26675».AtomicTraces` and recorded
in `README.md#formalization-notes`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_26675

/-! ### 1. First-order Stiefel KKT condition, NEPv equation, and eligibility equivalence -/

section KKTEligibility

/-- First-order Stiefel KKT optimality condition $\frac{\partial g(P)}{\partial P} = P \Lambda$
with $P \in \mathbb{O}^{n \times k}$ and symmetric $\Lambda \in \mathbb{R}^{k \times k}$. -/
def IsStiefelKKT {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (P : Matrix n k ℝ) : Prop :=
  P ∈ Matrix.stiefelMatrixSet n k ∧
    ∃ Λ : Matrix k k ℝ, Λ.IsSymm ∧ euclideanGrad g P = P * Λ

theorem isStiefelKKT_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (P : Matrix n k ℝ) :
    IsStiefelKKT g P =
      (P ∈ Matrix.stiefelMatrixSet n k ∧
        ∃ Λ : Matrix k k ℝ, Λ.IsSymm ∧ euclideanGrad g P = P * Λ) := by rfl

@[simp, grind =]
theorem isStiefelKKT_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {g : Matrix n k ℝ → ℝ} {P : Matrix n k ℝ} :
    IsStiefelKKT g P ↔
      P ∈ Matrix.stiefelMatrixSet n k ∧
        ∃ Λ : Matrix k k ℝ, Λ.IsSymm ∧ euclideanGrad g P = P * Λ := by rfl

/-- Any differentiable local maximizer of $g$ on `Matrix.stiefelMatrixSet n k` satisfies
`IsStiefelKKT g P`. -/
theorem isLocalMaxOn_imp_isStiefelKKT {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] {g : Matrix n k ℝ → ℝ} {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) (hg : DifferentiableAt ℝ g P)
    (hmax : IsLocalMaxOn g (Matrix.stiefelMatrixSet n k) P) :
    IsStiefelKKT g P :=
  isStiefelKKT_iff.mpr ⟨hP, isLocalMaxOn_stiefelMatrixSet_imp_exists_isSymm_mul hP hg hmax⟩

/-- Nonlinear eigenvalue problem with eigenvector dependency (NEPv): $P \in \mathbb{O}^{n \times k}$
satisfies $H(P) P = P \Omega$ for some symmetric $\Omega \in \mathbb{R}^{k \times k}$. -/
def IsNEPvSolution {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (H : Matrix n k ℝ → Matrix n n ℝ) (P : Matrix n k ℝ) : Prop :=
  P ∈ Matrix.stiefelMatrixSet n k ∧
    ∃ Ω : Matrix k k ℝ, Ω.IsSymm ∧ H P * P = P * Ω

theorem isNEPvSolution_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (H : Matrix n k ℝ → Matrix n n ℝ) (P : Matrix n k ℝ) :
    IsNEPvSolution H P =
      (P ∈ Matrix.stiefelMatrixSet n k ∧
        ∃ Ω : Matrix k k ℝ, Ω.IsSymm ∧ H P * P = P * Ω) := by rfl

@[simp, grind =]
theorem isNEPvSolution_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {H : Matrix n k ℝ → Matrix n n ℝ} {P : Matrix n k ℝ} :
    IsNEPvSolution H P ↔
      P ∈ Matrix.stiefelMatrixSet n k ∧
        ∃ Ω : Matrix k k ℝ, Ω.IsSymm ∧ H P * P = P * Ω := by rfl

private lemma isSymm_compression_of_isSymm {n k : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) (P : Matrix n k ℝ) :
    (Pᵀ * H * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hH.eq, Matrix.mul_assoc]

/-- When $H(P)$ is symmetric, $P \in \mathbb{O}^{n \times k}$ solves NEPv if and only if
$H(P) P = P (P^\top H(P) P)$. -/
theorem isNEPvSolution_iff_mul_eq_compression {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {H : Matrix n k ℝ → Matrix n n ℝ} {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) (hH : (H P).IsSymm) :
    IsNEPvSolution H P ↔ H P * P = P * (Pᵀ * H P * P) := by
  have horth : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  rw [isNEPvSolution_iff]
  refine ⟨fun ⟨_, Ω, _, hHP⟩ ↦ ?_, fun hHP ↦ ⟨hP, Pᵀ * H P * P,
    isSymm_compression_of_isSymm hH P, hHP⟩⟩
  have hΩ : Pᵀ * H P * P = Ω := by
    calc Pᵀ * H P * P = Pᵀ * (H P * P) := Matrix.mul_assoc _ _ _
      _ = Pᵀ * (P * Ω) := by rw [hHP]
      _ = (Pᵀ * P) * Ω := (Matrix.mul_assoc _ _ _).symm
      _ = Ω := by rw [horth, Matrix.one_mul]
  rw [hΩ, hHP]

/-- Equivalence between the Stiefel KKT condition and NEPv: if $H(P)$ is symmetric and
$H(P) P - \nabla g(P) = P \mathscr{M}(P)$ for $P \in \mathbb{O}^{n \times k}$, then $P$ satisfies
`IsStiefelKKT g P` if and only if $P$ satisfies `IsNEPvSolution H P` and $\mathscr{M}(P)$ is
symmetric. -/
theorem isStiefelKKT_iff_isNEPvSolution_and_isSymm {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {g : Matrix n k ℝ → ℝ}
    {H : Matrix n k ℝ → Matrix n n ℝ} {ℳ : Matrix n k ℝ → Matrix k k ℝ} {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) (hH : (H P).IsSymm)
    (hrel : H P * P - euclideanGrad g P = P * ℳ P) :
    IsStiefelKKT g P ↔ IsNEPvSolution H P ∧ (ℳ P).IsSymm := by
  have horth : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  rw [isStiefelKKT_iff, isNEPvSolution_iff]
  refine ⟨fun ⟨_, Λ, hΛ, hG⟩ ↦ ?_, fun ⟨⟨_, Ω, hΩ, hHP⟩, hℳ⟩ ↦ ?_⟩
  · have hHP_sum : H P * P = P * (Λ + ℳ P) := by
      have hsub := sub_eq_iff_eq_add'.mp hrel
      rw [hsub, hG, ← Matrix.mul_add]
    set Ω : Matrix k k ℝ := Pᵀ * H P * P
    have hΩ_symm : Ω.IsSymm := isSymm_compression_of_isSymm hH P
    have hΩ_eq : Ω = Λ + ℳ P := by
      calc Ω = Pᵀ * (H P * P) := Matrix.mul_assoc _ _ _
        _ = Pᵀ * (P * (Λ + ℳ P)) := by rw [hHP_sum]
        _ = (Pᵀ * P) * (Λ + ℳ P) := (Matrix.mul_assoc _ _ _).symm
        _ = Λ + ℳ P := by rw [horth, Matrix.one_mul]
    have hℳ_eq : ℳ P = Ω - Λ := eq_sub_of_add_eq' hΩ_eq.symm
    refine ⟨⟨hP, Ω, hΩ_symm, hΩ_eq ▸ hHP_sum⟩, ?_⟩
    rw [hℳ_eq, Matrix.IsSymm, Matrix.transpose_sub, hΩ_symm.eq, hΛ.eq]
  · refine ⟨hP, Ω - ℳ P, ?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_sub, hΩ.eq, hℳ.eq]
    · have hG_eq : euclideanGrad g P = H P * P - P * ℳ P :=
        (sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp hrel)).symm
      rw [hG_eq, hHP, ← Matrix.mul_sub]

end KKTEligibility

/-! ### 2. The NEPv Ansatz, SCF monotonicity/convergence, and maximizer optimality -/

section AnsatzAndSCF

/-- The NEPv Ansatz for an objective $g : \mathbb{R}^{n \times k} \to \mathbb{R}$ on a subset
$\mathbb{P} \subseteq \mathbb{O}^{n \times k}$ with symmetric matrix-valued map $H$ and positive
constant $\omega > 0$: whenever $\widehat{P} \in \mathbb{O}^{n \times k}$, $P \in \mathbb{P}$, and
$\mathrm{tr}(\widehat{P}^\top H(P) \widehat{P}) \ge \mathrm{tr}(P^\top H(P) P) + \eta$, there
exists an orthogonal $Q \in \mathbb{O}^{k \times k}$ with $\widehat{P} Q \in \mathbb{P}$ and
$g(\widehat{P} Q) \ge g(P) + \omega \eta$. -/
def NEPvAnsatz {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (ω : ℝ) : Prop :=
  ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < ω ∧ (∀ P ∈ ℙ_set, (H P).IsSymm) ∧
    ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
      ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set → ∀ η : ℝ,
        (Pᵀ * H P * P).trace + η ≤ (P_hatᵀ * H P * P_hat).trace →
          ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧ g P + ω * η ≤ g (P_hat * Q)

theorem nepvAnsatz_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (ω : ℝ) :
    NEPvAnsatz g H ℙ_set ω =
      (ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < ω ∧ (∀ P ∈ ℙ_set, (H P).IsSymm) ∧
        ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
          ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set → ∀ η : ℝ,
            (Pᵀ * H P * P).trace + η ≤ (P_hatᵀ * H P * P_hat).trace →
              ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
                g P + ω * η ≤ g (P_hat * Q)) := by rfl

@[simp, grind =]
theorem nepvAnsatz_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {ω : ℝ} :
    NEPvAnsatz g H ℙ_set ω ↔
      ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < ω ∧ (∀ P ∈ ℙ_set, (H P).IsSymm) ∧
        ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
          ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set → ∀ η : ℝ,
            (Pᵀ * H P * P).trace + η ≤ (P_hatᵀ * H P * P_hat).trace →
              ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
                g P + ω * η ≤ g (P_hat * Q) := by rfl

private lemma isHermitian_of_isSymm_real {n : Type*} {M : Matrix n n ℝ} (h : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h.eq

/-- Global maximizer optimality under `NEPvAnsatz`: if $P_* \in \mathbb{P}$ maximizes $g$ over
$\mathbb{P}$ (in particular if $P_* \in \mathbb{P}$ maximizes $g$ over $\mathbb{O}^{n \times k}$),
then $P_*$ solves NEPv and the eigenvalues of $\Omega_* := P_*^\top H(P_*) P_*$ equal the $|k|$
largest eigenvalues of $H(P_*)$. -/
theorem isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {ω : ℝ} (hans : NEPvAnsatz g H ℙ_set ω)
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ ℙ_set) (hmax : IsMaxOn g ℙ_set P_star) :
    IsNEPvSolution H P_star ∧
      ∀ (hH : (H P_star).IsHermitian) (hΩ : (P_starᵀ * H P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  obtain ⟨hsub, hω, hH_symm, hstep⟩ := nepvAnsatz_iff.mp hans
  have hP_st : P_star ∈ Matrix.stiefelMatrixSet n k := hsub hP_mem
  have hk0 : Fintype.card k ≤ Fintype.card n :=
    (Matrix.mem_stiefelMatrixSet_iff.mp hP_st).card_le
  have hH₀ : (H P_star).IsHermitian := isHermitian_of_isSymm_real (hH_symm P_star hP_mem)
  obtain ⟨P_hat, _, hP_hat, _, _, htr_hat⟩ := exists_stiefel_eigenbasis_kyFanTopSum hH₀ hk0
  set η : ℝ := kyFanTopSum hH₀ (Fintype.card k) hk0 - (P_starᵀ * H P_star * P_star).trace
  have hη_nn : 0 ≤ η :=
    sub_nonneg.mpr (trace_transpose_mul_mul_le_kyFanTopSum hH₀ hP_st hk0)
  have htr_ge : (P_starᵀ * H P_star * P_star).trace + η ≤ (P_hatᵀ * H P_star * P_hat).trace := by
    rw [htr_hat]; dsimp [η]; linarith
  obtain ⟨Q, _, hPQ_mem, hg_le⟩ := hstep hP_hat hP_mem η htr_ge
  have hg_max : g (P_hat * Q) ≤ g P_star := isMaxOn_iff.mp hmax (P_hat * Q) hPQ_mem
  have hη_zero : η = 0 := by nlinarith
  have htr_eq : (P_starᵀ * H P_star * P_star).trace = kyFanTopSum hH₀ (Fintype.card k) hk0 :=
    (sub_eq_zero.mp hη_zero).symm
  obtain ⟨hHP, heig⟩ :=
    eq_mul_compression_and_eigenvalues₀_eq_of_trace_eq_kyFanTopSum hH₀ hP_st hk0 htr_eq
  refine ⟨(isNEPvSolution_iff_mul_eq_compression hP_st (hH_symm P_star hP_mem)).mpr hHP, ?_⟩
  intro _ hΩ _ j
  exact heig hΩ j

/-- Self-consistent-field (SCF) iterate sequence $\{P^{(j)}\}_{j \in \mathbb{N}}$ generated under
`NEPvAnsatz`: every $P^{(j)} \in \mathbb{P}$, and at each step $j$ there is a partial eigenbasis
$\widehat{P}^{(j)} \in \mathbb{O}^{n \times k}$ of the $|k|$ largest eigenvalues of $H(P^{(j)})$
and an orthogonal factor $Q_j \in \mathbb{O}^{k \times k}$ with
$P^{(j+1)} = \widehat{P}^{(j)} Q_j \in \mathbb{P}$ achieving the Ansatz ascent bound. -/
def IsSCFSequence {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (ω : ℝ) (P_seq : ℕ → Matrix n k ℝ) : Prop :=
  (∀ j, P_seq j ∈ ℙ_set) ∧
    ∀ j, ∃ (P_hat : Matrix n k ℝ) (Ω : Matrix k k ℝ) (Q : Matrix k k ℝ)
      (hH : (H (P_seq j)).IsHermitian) (hk : Fintype.card k ≤ Fintype.card n),
      P_hat ∈ Matrix.stiefelMatrixSet n k ∧ Ω.IsSymm ∧ H (P_seq j) * P_hat = P_hat * Ω ∧
        (P_hatᵀ * H (P_seq j) * P_hat).trace = kyFanTopSum hH (Fintype.card k) hk ∧
        Qᵀ * Q = 1 ∧ P_seq (j + 1) = P_hat * Q ∧
        g (P_seq j) + ω * (kyFanTopSum hH (Fintype.card k) hk -
          ((P_seq j)ᵀ * H (P_seq j) * P_seq j).trace) ≤ g (P_seq (j + 1))

theorem isSCFSequence_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (ω : ℝ) (P_seq : ℕ → Matrix n k ℝ) :
    IsSCFSequence g H ℙ_set ω P_seq =
      ((∀ j, P_seq j ∈ ℙ_set) ∧
        ∀ j, ∃ (P_hat : Matrix n k ℝ) (Ω : Matrix k k ℝ) (Q : Matrix k k ℝ)
          (hH : (H (P_seq j)).IsHermitian) (hk : Fintype.card k ≤ Fintype.card n),
          P_hat ∈ Matrix.stiefelMatrixSet n k ∧ Ω.IsSymm ∧ H (P_seq j) * P_hat = P_hat * Ω ∧
            (P_hatᵀ * H (P_seq j) * P_hat).trace = kyFanTopSum hH (Fintype.card k) hk ∧
            Qᵀ * Q = 1 ∧ P_seq (j + 1) = P_hat * Q ∧
            g (P_seq j) + ω * (kyFanTopSum hH (Fintype.card k) hk -
              ((P_seq j)ᵀ * H (P_seq j) * P_seq j).trace) ≤ g (P_seq (j + 1))) := by rfl

/-- Under `NEPvAnsatz`, every initial point $P_0 \in \mathbb{P}$ generates an SCF sequence
`IsSCFSequence g H ℙ_set ω P_seq` with `P_seq 0 = P₀`. -/
theorem exists_isSCFSequence {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {ω : ℝ} (hans : NEPvAnsatz g H ℙ_set ω)
    {P₀ : Matrix n k ℝ} (hP₀ : P₀ ∈ ℙ_set) :
    ∃ P_seq : ℕ → Matrix n k ℝ, P_seq 0 = P₀ ∧ IsSCFSequence g H ℙ_set ω P_seq := by
  obtain ⟨hsub, _, hH_symm, hstep⟩ := nepvAnsatz_iff.mp hans
  have hk : Fintype.card k ≤ Fintype.card n :=
    (Matrix.mem_stiefelMatrixSet_iff.mp (hsub hP₀)).card_le
  have hex_next : ∀ P : ℙ_set, ∃ P_next : ℙ_set,
      ∃ (P_hat : Matrix n k ℝ) (Ω : Matrix k k ℝ) (Q : Matrix k k ℝ)
        (hH : (H P.1).IsHermitian),
        P_hat ∈ Matrix.stiefelMatrixSet n k ∧ Ω.IsSymm ∧ H P.1 * P_hat = P_hat * Ω ∧
          (P_hatᵀ * H P.1 * P_hat).trace = kyFanTopSum hH (Fintype.card k) hk ∧
          Qᵀ * Q = 1 ∧ P_next.1 = P_hat * Q ∧
          g P.1 + ω * (kyFanTopSum hH (Fintype.card k) hk - (P.1ᵀ * H P.1 * P.1).trace) ≤
            g P_next.1 := by
    rintro ⟨P, hP⟩
    have hH : (H P).IsHermitian := isHermitian_of_isSymm_real (hH_symm P hP)
    obtain ⟨P_hat, Ω, hP_hat, hΩ, hHP, htr⟩ := exists_stiefel_eigenbasis_kyFanTopSum hH hk
    set η : ℝ := kyFanTopSum hH (Fintype.card k) hk - (Pᵀ * H P * P).trace
    have hge : (Pᵀ * H P * P).trace + η ≤ (P_hatᵀ * H P * P_hat).trace := by
      rw [htr]; dsimp [η]; linarith
    obtain ⟨Q, hQ, hPQ_mem, hg_le⟩ := hstep hP_hat hP η hge
    exact ⟨⟨P_hat * Q, hPQ_mem⟩, P_hat, Ω, Q, hH, hP_hat, hΩ, hHP, htr, hQ, rfl, hg_le⟩
  choose next hnext using hex_next
  let seqSub : ℕ → ℙ_set := fun j ↦ Nat.rec ⟨P₀, hP₀⟩ (fun _ cur ↦ next cur) j
  refine ⟨fun j ↦ (seqSub j).1, rfl, (isSCFSequence_def g H ℙ_set ω _).mpr ⟨fun j ↦ (seqSub j).2,
    fun j ↦ ?_⟩⟩
  obtain ⟨P_hat, Ω, Q, hH, hP_hat, hΩ, hHP, htr, hQ, heq, hg_le⟩ := hnext (seqSub j)
  exact ⟨P_hat, Ω, Q, hH, hk, hP_hat, hΩ, hHP, htr, hQ, heq, hg_le⟩

/-- Along any SCF sequence with $\mathbb{P} \subseteq \mathbb{O}^{n \times k}$ and $\omega \ge 0$,
the objective sequence $j \mapsto g(P^{(j)})$ is monotonically nondecreasing. -/
theorem IsSCFSequence.monotone_obj {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] {g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {ω : ℝ} {P_seq : ℕ → Matrix n k ℝ}
    (hsub : ℙ_set ⊆ Matrix.stiefelMatrixSet n k) (hω : 0 ≤ ω)
    (hscf : IsSCFSequence g H ℙ_set ω P_seq) :
    Monotone (fun j ↦ g (P_seq j)) := by
  obtain ⟨hmem, hstep⟩ := (isSCFSequence_def g H ℙ_set ω P_seq).mp hscf
  refine monotone_nat_of_le_succ fun j ↦ ?_
  obtain ⟨_, _, _, hH, hk, _, _, _, _, _, _, hg_le⟩ := hstep j
  have hgap : 0 ≤ kyFanTopSum hH (Fintype.card k) hk -
      ((P_seq j)ᵀ * H (P_seq j) * P_seq j).trace :=
    sub_nonneg.mpr (trace_transpose_mul_mul_le_kyFanTopSum hH (hsub (hmem j)) hk)
  linarith [mul_nonneg hω hgap]

/-- Any accumulation point $P_*$ of an SCF sequence under `NEPvAnsatz` (with $g$ bounded above on
$\mathbb{P}$ and $H$ continuous and symmetric-valued on $\mathbb{O}^{n \times k}$) belongs to
$\mathbb{O}^{n \times k}$, solves NEPv, and has compression eigenvalues equal to the $|k|$ largest
eigenvalues of $H(P_*)$. -/
theorem IsSCFSequence.mapClusterPt_isNEPvSolution_and_eigenvalues₀_eq
    {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {ω : ℝ} {P_seq : ℕ → Matrix n k ℝ}
    (hsub : ℙ_set ⊆ Matrix.stiefelMatrixSet n k) (hω : 0 < ω)
    (hscf : IsSCFSequence g H ℙ_set ω P_seq)
    (hbdd : ∃ M : ℝ, ∀ P ∈ ℙ_set, g P ≤ M)
    (hH_cont : ContinuousOn H (Matrix.stiefelMatrixSet n k))
    (hH_symm : ∀ P ∈ Matrix.stiefelMatrixSet n k, (H P).IsSymm)
    {P_star : Matrix n k ℝ} (hClust : MapClusterPt P_star Filter.atTop P_seq) :
    P_star ∈ Matrix.stiefelMatrixSet n k ∧ IsNEPvSolution H P_star ∧
      ∀ (hH : (H P_star).IsHermitian) (hΩ : (P_starᵀ * H P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  obtain ⟨hmem, hstep⟩ := (isSCFSequence_def g H ℙ_set ω P_seq).mp hscf
  have hP_star : P_star ∈ Matrix.stiefelMatrixSet n k :=
    (Matrix.isClosed_stiefelMatrixSet n k).mem_of_mapClusterPt hClust
      (Filter.Eventually.of_forall fun j ↦ hsub (hmem j))
  have hk0 : Fintype.card k ≤ Fintype.card n :=
    (Matrix.mem_stiefelMatrixSet_iff.mp hP_star).card_le
  have hHerm : ∀ {P}, P ∈ Matrix.stiefelMatrixSet n k → (H P).IsHermitian :=
    fun hP ↦ isHermitian_of_isSymm_real (hH_symm _ hP)
  let trComp : Matrix n k ℝ → ℝ := fun P ↦ (Pᵀ * H P * P).trace
  let gap_seq : ℕ → ℝ := fun j ↦
    kyFanTopSum (hHerm (hsub (hmem j))) (Fintype.card k) hk0 - trComp (P_seq j)
  let gap_star : ℝ := kyFanTopSum (hHerm hP_star) (Fintype.card k) hk0 - trComp P_star
  have htr_cwa : ContinuousWithinAt trComp (Matrix.stiefelMatrixSet n k) P_star := by
    let Φ : Matrix n k ℝ × Matrix n n ℝ → ℝ := fun q ↦ (q.1ᵀ * q.2 * q.1).trace
    have hPt : Continuous (fun q : Matrix n k ℝ × Matrix n n ℝ ↦ q.1ᵀ) := by fun_prop
    have hmul : Continuous (fun q : Matrix n k ℝ × Matrix n n ℝ ↦ q.1ᵀ * q.2 * q.1) :=
      (hPt.matrix_mul continuous_snd).matrix_mul continuous_fst
    have hsum : Continuous (fun M : Matrix k k ℝ ↦ M.trace) := by
      simpa only [Matrix.trace, Matrix.diag_apply] using
        (by fun_prop : Continuous fun M : Matrix k k ℝ ↦ ∑ a : k, M a a)
    change ContinuousWithinAt (Φ ∘ fun P ↦ (P, H P)) (Matrix.stiefelMatrixSet n k) P_star
    exact (hsum.comp hmul).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk (hH_cont P_star hP_star))
  have hgap_step : ∀ j, ω * gap_seq j ≤ g (P_seq (j + 1)) - g (P_seq j) := fun j ↦ by
    obtain ⟨_, _, _, hH_j, hk_j, _, _, _, _, _, _, hg_le⟩ := hstep j
    have heq : kyFanTopSum hH_j (Fintype.card k) hk_j =
        kyFanTopSum (hHerm (hsub (hmem j))) (Fintype.card k) hk0 := rfl
    rw [heq] at hg_le
    dsimp only [gap_seq, trComp]
    linarith
  have hgap_nn : ∀ j, 0 ≤ gap_seq j := fun j ↦
    sub_nonneg.mpr (trace_transpose_mul_mul_le_kyFanTopSum (hHerm (hsub (hmem j)))
      (hsub (hmem j)) hk0)
  have hgap_star_le : gap_star ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨M, hM⟩ := hbdd
    set C_kf : ℝ := (Fintype.card k : ℝ) * (Fintype.card n : ℝ) + 1
    have hC_pos : 0 < C_kf := by positivity
    obtain ⟨δ₁, hδ₁, hH_near⟩ := Metric.continuousWithinAt_iff.mp (hH_cont P_star hP_star)
      ((gap_star / 4) / C_kf) (div_pos (by linarith) hC_pos)
    obtain ⟨δ₂, hδ₂, htr_near⟩ := Metric.continuousWithinAt_iff.mp htr_cwa
      (gap_star / 4) (by linarith)
    have hball : ∀ᶠ Q in 𝓝 P_star, Q ∈ Metric.ball P_star (min δ₁ δ₂) :=
      Metric.ball_mem_nhds P_star (lt_min hδ₁ hδ₂)
    have hfreq : ∃ᶠ j in Filter.atTop, gap_star / 2 < gap_seq j := by
      refine (hClust.frequently hball).mono fun j hj ↦ ?_
      have hQj : P_seq j ∈ Matrix.stiefelMatrixSet n k := hsub (hmem j)
      obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp (Metric.mem_ball.mp hj)
      have hkf_lt : |kyFanTopSum (hHerm hQj) (Fintype.card k) hk0 -
          kyFanTopSum (hHerm hP_star) (Fintype.card k) hk0| < gap_star / 4 := by
        calc |kyFanTopSum (hHerm hQj) (Fintype.card k) hk0 -
              kyFanTopSum (hHerm hP_star) (Fintype.card k) hk0|
            ≤ (Fintype.card k : ℝ) * (Fintype.card n : ℝ) * ‖H (P_seq j) - H P_star‖ :=
              abs_kyFanTopSum_sub_le (hHerm hQj) (hHerm hP_star) (Fintype.card k) hk0
          _ ≤ C_kf * dist (H (P_seq j)) (H P_star) := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_right (by dsimp [C_kf]; linarith) (norm_nonneg _)
          _ < C_kf * ((gap_star / 4) / C_kf) :=
              mul_lt_mul_of_pos_left (hH_near hQj hd₁) hC_pos
          _ = gap_star / 4 := mul_div_cancel₀ _ hC_pos.ne'
      have htr_lt : |trComp (P_seq j) - trComp P_star| < gap_star / 4 := by
        simpa only [Real.dist_eq] using htr_near hQj hd₂
      dsimp only [gap_seq, gap_star]
      linarith [(abs_lt.mp hkf_lt).1, (abs_lt.mp htr_lt).2]
    -- Telescope over finitely many indices where gap_seq j > gap_star / 2.
    set B : ℝ := max (M - g (P_seq 0)) 0 + 1
    let K : ℕ := Nat.ceil (B / (ω * (gap_star / 2))) + 1
    have hbuild :
        ∀ m : ℕ, ∃ J : Finset ℕ, J.card = m ∧ ∀ j ∈ J, gap_star / 2 < gap_seq j := by
      intro m
      induction m with
      | zero => exact ⟨∅, rfl, fun _ hj ↦ absurd hj (Finset.notMem_empty _)⟩
      | succ m ih =>
        obtain ⟨J, hcard, hJ⟩ := ih
        let ub : ℕ := J.sup id + 1
        obtain ⟨j, hj_gap, hj_ge⟩ :=
          (hfreq.and_eventually (Filter.eventually_ge_atTop ub)).exists
        have hj_notMem : j ∉ J := fun hjJ ↦ by
          have hle : j ≤ J.sup id := Finset.le_sup (f := id) hjJ
          omega
        refine ⟨insert j J, Finset.card_insert_of_notMem hj_notMem ▸ congrArg (· + 1) hcard, ?_⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrJ
        · exact hj_gap
        · exact hJ r hrJ
    obtain ⟨J, hJ_card, hJ_gt⟩ := hbuild K
    let N_top : ℕ := J.sup id + 1
    have hJ_sub : J ⊆ Finset.range N_top := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    have htel : ∑ j ∈ Finset.range N_top, (g (P_seq (j + 1)) - g (P_seq j)) =
        g (P_seq N_top) - g (P_seq 0) := Finset.sum_range_sub (fun j ↦ g (P_seq j)) N_top
    have hsum_ge : (K : ℝ) * (ω * (gap_star / 2)) ≤ g (P_seq N_top) - g (P_seq 0) := by
      calc (K : ℝ) * (ω * (gap_star / 2))
          = ∑ _j ∈ J, ω * (gap_star / 2) := by simp [hJ_card]
        _ ≤ ∑ j ∈ J, ω * gap_seq j :=
            Finset.sum_le_sum fun j hj ↦ (mul_lt_mul_of_pos_left (hJ_gt j hj) hω).le
        _ ≤ ∑ j ∈ Finset.range N_top, ω * gap_seq j :=
            Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun j _ _ ↦ mul_nonneg hω.le (hgap_nn j)
        _ ≤ ∑ j ∈ Finset.range N_top, (g (P_seq (j + 1)) - g (P_seq j)) :=
            Finset.sum_le_sum fun j _ ↦ hgap_step j
        _ = g (P_seq N_top) - g (P_seq 0) := htel
    have hstep_pos : 0 < ω * (gap_star / 2) := mul_pos hω (half_pos hpos)
    have hK_gt : B < (K : ℝ) * (ω * (gap_star / 2)) := by
      have hceil : B / (ω * (gap_star / 2)) ≤ (Nat.ceil (B / (ω * (gap_star / 2))) : ℝ) :=
        Nat.le_ceil _
      have h1 : B ≤ (Nat.ceil (B / (ω * (gap_star / 2))) : ℝ) * (ω * (gap_star / 2)) :=
        (div_le_iff₀ hstep_pos).mp hceil
      have hK_cast : (K : ℝ) = (Nat.ceil (B / (ω * (gap_star / 2))) : ℝ) + 1 := by
        simp [K]
      rw [hK_cast, add_mul, one_mul]
      linarith
    have hg_top_le : g (P_seq N_top) - g (P_seq 0) ≤ M - g (P_seq 0) :=
      sub_le_sub_right (hM (P_seq N_top) (hmem N_top)) _
    have hB_gt : M - g (P_seq 0) < B :=
      lt_of_le_of_lt (le_max_left _ _) (by dsimp [B]; linarith)
    linarith
  have hgap_star_nn : 0 ≤ gap_star :=
    sub_nonneg.mpr (trace_transpose_mul_mul_le_kyFanTopSum (hHerm hP_star) hP_star hk0)
  have htr_eq : (P_starᵀ * H P_star * P_star).trace =
      kyFanTopSum (hHerm hP_star) (Fintype.card k) hk0 :=
    (sub_eq_zero.mp (le_antisymm hgap_star_le hgap_star_nn)).symm
  obtain ⟨hHP, heig⟩ := eq_mul_compression_and_eigenvalues₀_eq_of_trace_eq_kyFanTopSum
    (hHerm hP_star) hP_star hk0 htr_eq
  refine ⟨hP_star,
    (isNEPvSolution_iff_mul_eq_compression hP_star (hH_symm P_star hP_star)).mpr hHP, ?_⟩
  intro _ hΩ _ j
  exact heig hΩ j

end AnsatzAndSCF

/-! ### 3. Atomic functions, consistent families, and convex compositions -/

section ConvexComposition

/-- An atomic function $g$ for NEPv on $\mathbb{P} \subseteq \mathbb{O}^{n \times k}$ with
symmetric $H(P)$ and parameters $\underline{\alpha} > 0$, $\underline{\beta} \ge 0$:
$\mathrm{tr}(P^\top H(P) P) = (\underline{\alpha} + \underline{\beta}) g(P)$ on $\mathbb{P}$, and
for every $\widehat{P} \in \mathbb{O}^{n \times k}$ and $P \in \mathbb{P}$ there exists orthogonal
$Q \in \mathbb{O}^{k \times k}$ with $\widetilde{P} = \widehat{P} Q \in \mathbb{P}$ and
$\mathrm{tr}(\widehat{P}^\top H(P) \widehat{P}) \le \underline{\alpha} g(\widetilde{P}) +
\underline{\beta} g(P)$. -/
def IsAtomicNEPv {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (α_low β_low : ℝ) : Prop :=
  ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < α_low ∧ 0 ≤ β_low ∧
    (∀ P ∈ ℙ_set, (H P).IsSymm) ∧
    (∀ P ∈ ℙ_set, (Pᵀ * H P * P).trace = (α_low + β_low) * g P) ∧
    ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
      ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set →
        ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
          (P_hatᵀ * H P * P_hat).trace ≤ α_low * g (P_hat * Q) + β_low * g P

theorem isAtomicNEPv_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (α_low β_low : ℝ) :
    IsAtomicNEPv g H ℙ_set α_low β_low =
      (ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < α_low ∧ 0 ≤ β_low ∧
        (∀ P ∈ ℙ_set, (H P).IsSymm) ∧
        (∀ P ∈ ℙ_set, (Pᵀ * H P * P).trace = (α_low + β_low) * g P) ∧
        ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
          ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set →
            ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
              (P_hatᵀ * H P * P_hat).trace ≤ α_low * g (P_hat * Q) + β_low * g P) := by rfl

/-- Equality-type atomic function for NEPv, where the cross-trace bound holds with equality
$\mathrm{tr}(\widehat{P}^\top H(P) \widehat{P}) = \underline{\alpha} g(\widetilde{P}) +
\underline{\beta} g(P)$. -/
def IsEqAtomicNEPv {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (α_low β_low : ℝ) : Prop :=
  ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < α_low ∧ 0 ≤ β_low ∧
    (∀ P ∈ ℙ_set, (H P).IsSymm) ∧
    (∀ P ∈ ℙ_set, (Pᵀ * H P * P).trace = (α_low + β_low) * g P) ∧
    ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
      ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set →
        ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
          (P_hatᵀ * H P * P_hat).trace = α_low * g (P_hat * Q) + β_low * g P

theorem isEqAtomicNEPv_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (H : Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (α_low β_low : ℝ) :
    IsEqAtomicNEPv g H ℙ_set α_low β_low =
      (ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < α_low ∧ 0 ≤ β_low ∧
        (∀ P ∈ ℙ_set, (H P).IsSymm) ∧
        (∀ P ∈ ℙ_set, (Pᵀ * H P * P).trace = (α_low + β_low) * g P) ∧
        ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
          ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set →
            ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
              (P_hatᵀ * H P * P_hat).trace = α_low * g (P_hat * Q) + β_low * g P) := by rfl

/-- Every equality-type atomic function is an atomic function for NEPv. -/
theorem IsEqAtomicNEPv.isAtomicNEPv {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {α_low β_low : ℝ}
    (h : IsEqAtomicNEPv g H ℙ_set α_low β_low) :
    IsAtomicNEPv g H ℙ_set α_low β_low := by
  rw [isEqAtomicNEPv_def] at h
  rw [isAtomicNEPv_def]
  obtain ⟨hsub, hα, hβ, hsymm, hdiag, hcross⟩ := h
  refine ⟨hsub, hα, hβ, hsymm, hdiag, fun P_hat hPh P hP ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ, heq⟩ := hcross hPh hP
  exact ⟨Q, hQ, hPQ, heq.le⟩

/-- Every atomic function for NEPv satisfies `NEPvAnsatz` with constant
$\omega = 1 / \underline{\alpha}$. -/
theorem IsAtomicNEPv.nepvAnsatz {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {α_low β_low : ℝ}
    (hatom : IsAtomicNEPv g H ℙ_set α_low β_low) :
    NEPvAnsatz g H ℙ_set (1 / α_low) := by
  rw [isAtomicNEPv_def] at hatom
  obtain ⟨hsub, hα, _, hsymm, hdiag, hcross⟩ := hatom
  refine nepvAnsatz_iff.mpr ⟨hsub, one_div_pos.mpr hα, hsymm, fun P_hat hPh P hP η htr ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ, hle⟩ := hcross hPh hP
  refine ⟨Q, hQ, hPQ, ?_⟩
  have h1 : η ≤ α_low * (g (P_hat * Q) - g P) := by
    have hd := hdiag P hP
    linarith
  have h2 : (1 / α_low) * η ≤ (1 / α_low) * (α_low * (g (P_hat * Q) - g P)) :=
    mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hα.le)
  have h3 : (1 / α_low) * (α_low * (g (P_hat * Q) - g P)) = g (P_hat * Q) - g P := by
    field_simp [hα.ne']
  linarith

/-- Consistent family of atomic functions $\{g_i\}_{i \in \iota}$ sharing the domain subset
$\mathbb{P} \subseteq \mathbb{O}^{n \times k}$, the postprocessing orthogonal factor $Q$ for each
pair $(P, \widehat{P})$, and the leading constant $\underline{\alpha} > 0$, with equality-type
indices marked by `isEq : ι → Prop`. -/
def IsAtomicNEPvFamily {ι n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (T₀ : Matrix n k ℝ → ι → ℝ) (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (α_low : ℝ) (β_fam : ι → ℝ) (isEq : ι → Prop) : Prop :=
  ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < α_low ∧ (∀ i, 0 ≤ β_fam i) ∧
    (∀ i, ∀ P ∈ ℙ_set, (H_fam i P).IsSymm) ∧
    (∀ i, ∀ P ∈ ℙ_set, (Pᵀ * H_fam i P * P).trace = (α_low + β_fam i) * T₀ P i) ∧
    ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
      ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set →
        ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
          (∀ i, (P_hatᵀ * H_fam i P * P_hat).trace ≤
            α_low * T₀ (P_hat * Q) i + β_fam i * T₀ P i) ∧
          (∀ i, isEq i → (P_hatᵀ * H_fam i P * P_hat).trace =
            α_low * T₀ (P_hat * Q) i + β_fam i * T₀ P i)

theorem isAtomicNEPvFamily_def {ι n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (T₀ : Matrix n k ℝ → ι → ℝ) (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ)
    (ℙ_set : Set (Matrix n k ℝ)) (α_low : ℝ) (β_fam : ι → ℝ) (isEq : ι → Prop) :
    IsAtomicNEPvFamily T₀ H_fam ℙ_set α_low β_fam isEq =
      (ℙ_set ⊆ Matrix.stiefelMatrixSet n k ∧ 0 < α_low ∧ (∀ i, 0 ≤ β_fam i) ∧
        (∀ i, ∀ P ∈ ℙ_set, (H_fam i P).IsSymm) ∧
        (∀ i, ∀ P ∈ ℙ_set, (Pᵀ * H_fam i P * P).trace = (α_low + β_fam i) * T₀ P i) ∧
        ∀ ⦃P_hat : Matrix n k ℝ⦄, P_hat ∈ Matrix.stiefelMatrixSet n k →
          ∀ ⦃P : Matrix n k ℝ⦄, P ∈ ℙ_set →
            ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
              (∀ i, (P_hatᵀ * H_fam i P * P_hat).trace ≤
                α_low * T₀ (P_hat * Q) i + β_fam i * T₀ P i) ∧
              (∀ i, isEq i → (P_hatᵀ * H_fam i P * P_hat).trace =
                α_low * T₀ (P_hat * Q) i + β_fam i * T₀ P i)) := by rfl

/-- Coordinate partial derivative $\psi_i(x) = \frac{\partial \psi(x)}{\partial x_i}$ of
$\psi : \mathbb{R}^\iota \to \mathbb{R}$ at $x$. -/
noncomputable def partialDeriv {ι : Type*} [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  fderiv ℝ ψ x (Pi.single i 1)

theorem partialDeriv_def {ι : Type*} [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) :
    partialDeriv ψ i x = fderiv ℝ ψ x (Pi.single i 1) := by rfl

@[simp, grind =]
theorem partialDeriv_apply {ι : Type*} [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) :
    partialDeriv ψ i x = fderiv ℝ ψ x (Pi.single i 1) := by rfl

/-- Composite symmetric matrix-valued map $H(P) = \sum_i \psi_i(T_0(P)) H_i(P)$ associated with a
convex composition $g = \psi \circ T_0$. -/
noncomputable def compositeNEPvMatrix {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (P : Matrix n k ℝ) : Matrix n n ℝ :=
  ∑ i : ι, partialDeriv ψ i (T₀ P) • H_fam i P

theorem compositeNEPvMatrix_def {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (P : Matrix n k ℝ) :
    compositeNEPvMatrix ψ T₀ H_fam P = ∑ i : ι, partialDeriv ψ i (T₀ P) • H_fam i P := by rfl

/-- Whenever each $H_i(P)$ is symmetric, `compositeNEPvMatrix ψ T₀ H_fam P` is symmetric. -/
theorem isSymm_compositeNEPvMatrix {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {P : Matrix n k ℝ}
    (hH : ∀ i, (H_fam i P).IsSymm) :
    (compositeNEPvMatrix ψ T₀ H_fam P).IsSymm := by
  rw [compositeNEPvMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, (hH i).eq]

/-- First-order supporting hyperplane inequality for a convex function $\psi$ on $\mathfrak{D}$
that is differentiable at $x \in \mathfrak{D}$: for every $y \in \mathfrak{D}$,
$\sum_i \psi_i(x) (y_i - x_i) \le \psi(y) - \psi(x)$. -/
theorem sum_partialDeriv_mul_sub_le_of_convexOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} (hψ_cvx : ConvexOn ℝ D ψ)
    {x y : ι → ℝ} (hx : x ∈ D) (hy : y ∈ D) (hψ_diff : DifferentiableAt ℝ ψ x) :
    ∑ i : ι, partialDeriv ψ i x * (y i - x i) ≤ ψ y - ψ x := by
  let Lline : ℝ →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (y i - x i)
  have hline : HasFDerivAt (fun t : ℝ ↦ x + t • (y - x)) Lline 0 := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have h1 := ((1 : ℝ →L[ℝ] ℝ).smulRight (y i - x i)).hasFDerivAt (x := (0 : ℝ))
    have h2 := h1.const_add (x i)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t : ℝ ↦ ?_)
    simp [ContinuousLinearMap.smulRight_apply]
  have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ x) ((fun t : ℝ ↦ x + t • (y - x)) 0) := by
    simpa only [zero_smul, add_zero] using hψ_diff.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ ψ (x + t • (y - x))) (fderiv ℝ ψ x (y - x)) 0 := by
    refine (hψ_at.comp (0 : ℝ) hline).hasDerivAt.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply]
    congr 1
    ext i
    simp [Lline, ContinuousLinearMap.smulRight_apply]
  have hsub_compl : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
  have hslope_tendsto :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 0 hsub_compl)
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr zero_lt_one,
      fun t ⟨ht1, ht0⟩ ↦ ⟨ht0, ht1⟩⟩
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ ↦ ψ (x + s • (y - x))) 0 t ≤ ψ y - ψ x := by
    filter_upwards [hIoo_mem] with t ⟨ht0, ht1⟩
    rw [slope_def_field, zero_smul, add_zero, sub_zero]
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hcvx := hψ_cvx.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [← hcomb] at hcvx
    simp only [smul_eq_mul] at hcvx
    rw [div_le_iff₀ ht0]
    linarith
  have hfderiv_le : fderiv ℝ ψ x (y - x) ≤ ψ y - ψ x :=
    le_of_tendsto hslope_tendsto hslope_le
  have hexp : y - x = ∑ i : ι, (y i - x i) • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hsum_eq : fderiv ℝ ψ x (y - x) = ∑ i : ι, partialDeriv ψ i x * (y i - x i) := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm, partialDeriv_apply]
  linarith

/-- Convex composition of atomic functions: if $\psi$ is convex on $\mathfrak{D}$ and
differentiable at $T_0(P)$ for $P \in \mathbb{P}$ with $T_0(\mathbb{P}) \subseteq \mathfrak{D}$,
and $\psi_i(T_0(P)) \ge 0$ for every non-equality atomic index $i$, then $g = \psi \circ T_0$
satisfies `NEPvAnsatz` with $H = \mathrm{compositeNEPvMatrix}\;\psi\;T_0\;H_{\mathrm{fam}}$ and
$\omega = 1 / \underline{\alpha}$. -/
theorem nepvAnsatz_comp_convex {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}
    {T₀ : Matrix n k ℝ → ι → ℝ} {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {α_low : ℝ} {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set α_low β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ i, ¬ isEq i → 0 ≤ partialDeriv ψ i (T₀ P)) :
    NEPvAnsatz (ψ ∘ T₀) (compositeNEPvMatrix ψ T₀ H_fam) ℙ_set (1 / α_low) := by
  rw [isAtomicNEPvFamily_def] at hfam
  obtain ⟨hsub, hα, _, hsymm, hdiag, hcross⟩ := hfam
  refine nepvAnsatz_iff.mpr ⟨hsub, one_div_pos.mpr hα,
    fun P hP ↦ isSymm_compositeNEPvMatrix ψ T₀ (fun i ↦ hsymm i P hP),
    fun P_hat hPh P hP η htr ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ, hle_all, heq_eq⟩ := hcross hPh hP
  refine ⟨Q, hQ, hPQ, ?_⟩
  have htr_diff : (P_hatᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P_hat).trace -
      (Pᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P).trace =
      ∑ i : ι, partialDeriv ψ i (T₀ P) *
        ((P_hatᵀ * H_fam i P * P_hat).trace - (Pᵀ * H_fam i P * P).trace) := by
    rw [compositeNEPvMatrix_def]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  have hterm_le : ∀ i : ι,
      partialDeriv ψ i (T₀ P) *
        ((P_hatᵀ * H_fam i P * P_hat).trace - (Pᵀ * H_fam i P * P).trace) ≤
      α_low * (partialDeriv ψ i (T₀ P) * (T₀ (P_hat * Q) i - T₀ P i)) := fun i ↦ by
    by_cases hi : isEq i
    · have heqi := heq_eq i hi
      have hdi := hdiag i P hP
      have hgap : (P_hatᵀ * H_fam i P * P_hat).trace - (Pᵀ * H_fam i P * P).trace =
          α_low * (T₀ (P_hat * Q) i - T₀ P i) := by linarith
      rw [hgap]; ring_nf; exact le_rfl
    · have hnn := hψ_nonneg P hP i hi
      have hlei := hle_all i
      have hdi := hdiag i P hP
      have hgap : (P_hatᵀ * H_fam i P * P_hat).trace - (Pᵀ * H_fam i P * P).trace ≤
          α_low * (T₀ (P_hat * Q) i - T₀ P i) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hgap hnn
      linarith
  have hsum_le : η ≤ α_low * ∑ i : ι, partialDeriv ψ i (T₀ P) * (T₀ (P_hat * Q) i - T₀ P i) := by
    calc η ≤ (P_hatᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P_hat).trace -
            (Pᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P).trace := by linarith
      _ = ∑ i : ι, partialDeriv ψ i (T₀ P) *
            ((P_hatᵀ * H_fam i P * P_hat).trace - (Pᵀ * H_fam i P * P).trace) := htr_diff
      _ ≤ ∑ i : ι, α_low * (partialDeriv ψ i (T₀ P) * (T₀ (P_hat * Q) i - T₀ P i)) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = α_low * ∑ i : ι, partialDeriv ψ i (T₀ P) * (T₀ (P_hat * Q) i - T₀ P i) :=
            (Finset.mul_sum _ _ _).symm
  have hcvx_step := sum_partialDeriv_mul_sub_le_of_convexOn hψ_cvx
    (hT₀_mem P hP) (hT₀_mem (P_hat * Q) hPQ) (hψ_diff P hP)
  have hη_bound : η ≤ α_low * (ψ (T₀ (P_hat * Q)) - ψ (T₀ P)) :=
    hsum_le.trans (mul_le_mul_of_nonneg_left hcvx_step hα.le)
  have hdiv : (1 / α_low) * η ≤ (1 / α_low) * (α_low * (ψ (T₀ (P_hat * Q)) - ψ (T₀ P))) :=
    mul_le_mul_of_nonneg_left hη_bound (one_div_nonneg.mpr hα.le)
  have hsimp : (1 / α_low) * (α_low * (ψ (T₀ (P_hat * Q)) - ψ (T₀ P))) =
      ψ (T₀ (P_hat * Q)) - ψ (T₀ P) := by field_simp [hα.ne']
  change ψ (T₀ P) + (1 / α_low) * η ≤ ψ (T₀ (P_hat * Q))
  linarith

/-- Maximizer NEPv and top-eigenvalue optimality for a convex composition of atomic functions under
nonnegativity of partial derivatives on non-equality indices. -/
theorem isMaxOn_comp_convex_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}
    {T₀ : Matrix n k ℝ → ι → ℝ} {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {α_low : ℝ} {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set α_low β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ i, ¬ isEq i → 0 ≤ partialDeriv ψ i (T₀ P))
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ ℙ_set)
    (hmax : IsMaxOn (ψ ∘ T₀) (Matrix.stiefelMatrixSet n k) P_star) :
    IsNEPvSolution (compositeNEPvMatrix ψ T₀ H_fam) P_star ∧
      ∀ (hH : (compositeNEPvMatrix ψ T₀ H_fam P_star).IsHermitian)
        (hΩ : (P_starᵀ * compositeNEPvMatrix ψ T₀ H_fam P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hans := nepvAnsatz_comp_convex hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg
  have hsub : ℙ_set ⊆ Matrix.stiefelMatrixSet n k := (nepvAnsatz_iff.mp hans).1
  exact isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hP_mem
    (isMaxOn_iff.mpr fun Q hQ ↦ isMaxOn_iff.mp hmax Q (hsub hQ))

end ConvexComposition

/-! ### 4. `(2,1)`-regularized objectives, smoothed NEPv matrix, and main regularized theorem -/

section SmoothedRegularizedNEPv

/-- Exact $(2,1)$-norm regularized objective $f(P) = g(P) - \alpha \|P\|_{2,1}$. -/
noncomputable def regObj {n k : Type*} [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α : ℝ) (P : Matrix n k ℝ) : ℝ :=
  g P - α * P.rowL2L1Norm

theorem regObj_def {n k : Type*} [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α : ℝ) (P : Matrix n k ℝ) :
    regObj g α P = g P - α * P.rowL2L1Norm := by rfl

@[simp, grind =]
theorem regObj_apply {n k : Type*} [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α : ℝ) (P : Matrix n k ℝ) :
    regObj g α P = g P - α * P.rowL2L1Norm := by rfl

/-- Perturbed $\varepsilon_0$-smoothed $(2,1)$-regularized objective
$f_{\varepsilon_0}(P) = g(P) - \alpha \sum_i \sqrt{\|P_{(i,:)}\|_2^2 + \varepsilon_0^2}$. -/
noncomputable def smoothedRegObj {n k : Type*} [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) : ℝ :=
  g P - α * smoothedRowL2L1 ε₀ P

theorem smoothedRegObj_def {n k : Type*} [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRegObj g α ε₀ P = g P - α * smoothedRowL2L1 ε₀ P := by rfl

@[simp, grind =]
theorem smoothedRegObj_apply {n k : Type*} [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRegObj g α ε₀ P = g P - α * smoothedRowL2L1 ε₀ P := by rfl

/-- Symmetric matrix-valued function $H_{\varepsilon_0}(P)$ for $\mathrm{OptSM}_{2,1}^\varepsilon$:
$\sum_{r} \psi_r(T_0(P)) H_r(P) - \alpha \sum_i (\mathrm{tr}(P^\top e_i e_i^\top P) +
\varepsilon_0^2)^{-1/2} e_i e_i^\top$. -/
noncomputable def smoothedNEPvMatrix {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) : Matrix n n ℝ :=
  compositeNEPvMatrix ψ T₀ H_fam P -
    α • ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i

theorem smoothedNEPvMatrix_def {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P =
      compositeNEPvMatrix ψ T₀ H_fam P -
        α • ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i := by
  rfl

/-- Whenever each $H_r(P)$ is symmetric, `smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P` is symmetric. -/
theorem isSymm_smoothedNEPvMatrix {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} (α ε₀ : ℝ) {P : Matrix n k ℝ}
    (hH : ∀ r, (H_fam r P).IsSymm) :
    (smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P).IsSymm := by
  rw [smoothedNEPvMatrix_def]
  refine (isSymm_compositeNEPvMatrix ψ T₀ hH).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, (isSymm_rowRankOne i).eq]

/-- Euclidean gradient matrix $\mathscr{H}_{\varepsilon_0}(P) =
\sum_r \psi_r(T_0(P)) \nabla g_r(P) - \alpha \sum_i (\mathrm{tr}(P^\top e_i e_i^\top P) +
\varepsilon_0^2)^{-1/2} e_i e_i^\top P$ of $f_{\varepsilon_0}$ at $P$. -/
noncomputable def smoothedRegGrad {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    Matrix n k ℝ :=
  (∑ r : ι, partialDeriv ψ r (T₀ P) • euclideanGrad (fun Q ↦ T₀ Q r) P) -
    α • smoothedRowL2L1Grad ε₀ P

theorem smoothedRegGrad_def {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedRegGrad ψ T₀ α ε₀ P =
      (∑ r : ι, partialDeriv ψ r (T₀ P) • euclideanGrad (fun Q ↦ T₀ Q r) P) -
        α • smoothedRowL2L1Grad ε₀ P := by rfl

private lemma sqrt_sub_le_div_two_sqrt {s_tilde s ε₀ : ℝ} (h_tilde : 0 ≤ s_tilde)
    (hs : 0 ≤ s) (hε₀ : ε₀ ≠ 0) :
    Real.sqrt (s_tilde + ε₀ ^ 2) - Real.sqrt (s + ε₀ ^ 2) ≤
      (s_tilde - s) / (2 * Real.sqrt (s + ε₀ ^ 2)) := by
  set u : ℝ := Real.sqrt (s_tilde + ε₀ ^ 2)
  set v : ℝ := Real.sqrt (s + ε₀ ^ 2)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hs (sq_pos_of_ne_zero hε₀))
  have hu_sq : u ^ 2 = s_tilde + ε₀ ^ 2 := Real.sq_sqrt (add_nonneg h_tilde (sq_nonneg ε₀))
  have hv_sq : v ^ 2 = s + ε₀ ^ 2 := Real.sq_sqrt (add_nonneg hs (sq_nonneg ε₀))
  rw [le_div_iff₀ (mul_pos zero_lt_two hv_pos)]
  have hsq_nn : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  nlinarith

/-- Smoothed $(2,1)$-regularized NEPv ascent step: under $\underline{\alpha} = 2$, $\alpha \ge 0$,
and $\varepsilon_0 \ne 0$, if $\mathrm{tr}(\widehat{P}^\top H_{\varepsilon_0}(P) \widehat{P}) \ge
\mathrm{tr}(P^\top H_{\varepsilon_0}(P) P) + \eta$, then there exists
$Q \in \mathbb{O}^{k \times k}$ such that $\widetilde{P} = \widehat{P} Q \in \mathbb{P}$ and
$f_{\varepsilon_0}(\widetilde{P}) \ge f_{\varepsilon_0}(P) + \eta / 2$. -/
theorem smoothedRegObj_exists_orthogonal_step {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {P_hat P : Matrix n k ℝ} (hP_hat : P_hat ∈ Matrix.stiefelMatrixSet n k) (hP : P ∈ ℙ_set)
    {η : ℝ} (htr : (Pᵀ * smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P * P).trace + η ≤
      (P_hatᵀ * smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P * P_hat).trace) :
    ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P_hat * Q ∈ ℙ_set ∧
      smoothedRegObj (ψ ∘ T₀) α ε₀ P + η / 2 ≤ smoothedRegObj (ψ ∘ T₀) α ε₀ (P_hat * Q) := by
  have hans_g := nepvAnsatz_comp_convex hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg
  let R : Matrix n n ℝ :=
    ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i
  have htr_R : ∀ M : Matrix n k ℝ,
      (Mᵀ * (α • R) * M).trace =
        α * ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ *
          (Mᵀ * rowRankOne i * M).trace := fun M ↦ by
    simp only [R, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  set η_R : ℝ := (P_hatᵀ * (α • R) * P_hat).trace - (Pᵀ * (α • R) * P).trace
  set η_g : ℝ := η + η_R
  have htr_g : (Pᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P).trace + η_g ≤
      (P_hatᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P_hat).trace := by
    have hexp : ∀ M : Matrix n k ℝ,
        (Mᵀ * smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P * M).trace =
          (Mᵀ * compositeNEPvMatrix ψ T₀ H_fam P * M).trace - (Mᵀ * (α • R) * M).trace := fun M ↦ by
      rw [smoothedNEPvMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    have h1 := hexp P
    have h2 := hexp P_hat
    dsimp [η_g, η_R]
    linarith
  obtain ⟨Q, hQ, hPQ, hg_step⟩ := (nepvAnsatz_iff.mp hans_g).2.2.2 hP_hat hP η_g htr_g
  refine ⟨Q, hQ, hPQ, ?_⟩
  have hreg_bound : smoothedRowL2L1 ε₀ P_hat - smoothedRowL2L1 ε₀ P ≤
      (1 / 2 : ℝ) * ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ *
        ((P_hatᵀ * rowRankOne i * P_hat).trace - (Pᵀ * rowRankOne i * P).trace) := by
    rw [smoothedRowL2L1_eq_sum_sqrt_trace ε₀ P_hat, smoothedRowL2L1_eq_sum_sqrt_trace ε₀ P,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs_hat : 0 ≤ (P_hatᵀ * rowRankOne i * P_hat).trace := by
      rw [← rowL2Norm_sq_eq_trace_rowRankOne]; exact sq_nonneg _
    have hs_P : 0 ≤ (Pᵀ * rowRankOne i * P).trace := by
      rw [← rowL2Norm_sq_eq_trace_rowRankOne]; exact sq_nonneg _
    have hpt := sqrt_sub_le_div_two_sqrt hs_hat hs_P hε₀
    calc Real.sqrt ((P_hatᵀ * rowRankOne i * P_hat).trace + ε₀ ^ 2) -
          Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2)
        ≤ ((P_hatᵀ * rowRankOne i * P_hat).trace - (Pᵀ * rowRankOne i * P).trace) /
            (2 * Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2)) := hpt
      _ = (1 / 2 : ℝ) * ((Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ *
            ((P_hatᵀ * rowRankOne i * P_hat).trace - (Pᵀ * rowRankOne i * P).trace)) := by ring
  have hη_R_eq : η_R = α * ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ *
      ((P_hatᵀ * rowRankOne i * P_hat).trace - (Pᵀ * rowRankOne i * P).trace) := by
    dsimp [η_R]
    rw [htr_R P_hat, htr_R P, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
  have hα_reg :
      α * (smoothedRowL2L1 ε₀ (P_hat * Q) - smoothedRowL2L1 ε₀ P) ≤ (1 / 2 : ℝ) * η_R := by
    rw [smoothedRowL2L1_mul_orthogonal ε₀ P_hat hQ, hη_R_eq]
    have hmul := mul_le_mul_of_nonneg_left hreg_bound hα
    linarith
  rw [smoothedRegObj_apply, smoothedRegObj_apply]
  dsimp only [Function.comp_apply, η_g] at hg_step ⊢
  linarith

/-- The perturbed objective `smoothedRegObj (ψ ∘ T₀) α ε₀` satisfies `NEPvAnsatz` with
`smoothedNEPvMatrix ψ T₀ H_fam α ε₀` and constant $\omega = 1 / 2$. -/
theorem smoothedRegObj_nepvAnsatz {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (ψ ∘ T₀) α ε₀) (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) ℙ_set
      (1 / 2) := by
  have hfam' := hfam
  rw [isAtomicNEPvFamily_def] at hfam'
  obtain ⟨hsub, _, _, hsymm, _, _⟩ := hfam'
  refine nepvAnsatz_iff.mpr ⟨hsub, by norm_num,
    fun P hP ↦ isSymm_smoothedNEPvMatrix ψ T₀ α ε₀ (fun r ↦ hsymm r P hP),
    fun P_hat hP_hat P hP η htr ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ, hstep⟩ := smoothedRegObj_exists_orthogonal_step hfam hT₀_mem hψ_cvx
    hψ_diff hψ_nonneg hα hε₀ hP_hat hP htr
  exact ⟨Q, hQ, hPQ, by linarith⟩

/-- Any global maximizer $P_* \in \mathbb{P}$ of `smoothedRegObj (ψ ∘ T₀) α ε₀` over
`Matrix.stiefelMatrixSet n k` solves NEPv with `smoothedNEPvMatrix ψ T₀ H_fam α ε₀`, and the
eigenvalues of $\Omega_* := P_*^\top H_{\varepsilon_0}(P_*) P_*$ equal the $|k|$ largest
eigenvalues of $H_{\varepsilon_0}(P_*)$. -/
theorem isMaxOn_smoothedRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}
    {T₀ : Matrix n k ℝ → ι → ℝ} {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ ℙ_set)
    (hmax : IsMaxOn (smoothedRegObj (ψ ∘ T₀) α ε₀) (Matrix.stiefelMatrixSet n k) P_star) :
    IsNEPvSolution (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) P_star ∧
      ∀ (hH : (smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hans := smoothedRegObj_nepvAnsatz hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg hα hε₀
  have hsub : ℙ_set ⊆ Matrix.stiefelMatrixSet n k := (nepvAnsatz_iff.mp hans).1
  exact isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hP_mem
    (isMaxOn_iff.mpr fun Q hQ ↦ isMaxOn_iff.mp hmax Q (hsub hQ))

end SmoothedRegularizedNEPv

end Papers.arxiv_2609_26675
