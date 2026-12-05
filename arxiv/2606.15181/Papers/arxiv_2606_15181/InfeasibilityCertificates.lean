module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmad F. Taha, Mohamad H. Kazma, and
Abdallah A. Albustami, "Revisiting The PBH Test: Fast Uncontrollability Certificates via Krylov
Methods", arXiv:2606.15181 (v1), https://arxiv.org/abs/2606.15181v1. Original paper copyright (c)
2026 Ahmad F. Taha, Mohamad H. Kazma, and Abdallah A. Albustami, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Steering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Finite-Horizon Reachability, Minimum-Energy Control, and Dual Infeasibility Certificates

This module formalizes the finite-horizon reachability formulation, minimum-energy control problem
(MECP), Fredholm alternative infeasibility certificates, Popov–Belevitch–Hautus (PBH)
uncontrollable modes, and three-state diagonal examples from Sections I and II (together with the
Hermitian complex certificate variant and the Gramian power-doubling recursion) of Taha, Kazma, and
Albustami, *Revisiting The PBH Test: Fast Uncontrollability Certificates via Krylov Methods*
(`arXiv:2606.15181v1`).

## Main declarations

- **Finite-horizon controllability matrix, input stacking, and Gramian identities**:
  `Matrix.horizonControllabilityMatrix`, `Matrix.stackControlInputs`, `Matrix.unstackControlInputs`,
  `Matrix.forcedResponseLinearMap_eq_horizonControllabilityMatrix_mulVec`,
  `Matrix.controlTrajectory_sub_pow_eq_horizonControllabilityMatrix_mulVec`,
  `Matrix.horizonControllabilityMatrix_mulVec_eq_forcedResponseLinearMap_unstack`,
  `Matrix.range_horizonControllabilityMatrix_eq_reachableSubmoduleUpTo`,
  `Matrix.ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmoduleUpTo`,
  `Matrix.range_horizonControllabilityMatrix_eq_of_card_le`,
  `Matrix.ker_transpose_horizonControllabilityMatrix_eq_of_card_le`,
  `Matrix.map_transpose_mulVecLin_ker_transpose_horizonControllabilityMatrix_le`,
  `Matrix.horizonControllabilityMatrix_mul_transpose_eq_controllabilityGramian`,
  `Matrix.controllabilityGramian_add`, `Matrix.controllabilityGramian_two_mul`.
- **Minimum Energy Control Problem (MECP)**:
  `Matrix.mecpObjective`, `Matrix.mecpObjective_toLp_stackControlInputs_eq`,
  `Matrix.IsMECPFeasible`, `Matrix.IsMECPOptimal`, `Matrix.forall_isMECPFeasible_iff_rank_eq_card`,
  `Matrix.forall_isMECPFeasible_iff_isControllable`,
  `Matrix.existsUnique_isMECPOptimal_iff_isMECPFeasible`.
- **Fredholm alternative, dual infeasibility certificates, and PBH uncontrollable modes**:
  `Matrix.IsInfeasibilityCertificate`,
  `Matrix.not_isMECPFeasible_iff_exists_isInfeasibilityCertificate`,
  `Matrix.IsHermitianInfeasibilityCertificate`,
  `Matrix.isHermitianInfeasibilityCertificate_iff_star`,
  `Matrix.not_isMECPFeasible_complex_iff_exists_isHermitianInfeasibilityCertificate`,
  `Matrix.IsPBHUncontrollableVec`, `Matrix.IsPBHUncontrollableMode`,
  `Matrix.IsPBHUncontrollableMode.hasEigenvalue_transpose`,
  `Matrix.IsPBHUncontrollableMode.isRoot_charpoly`,
  `Matrix.isPBHUncontrollableMode_iff_rank_fromCols_lt`,
  `Matrix.not_isControllable_iff_exists_isPBHUncontrollableMode`,
  `Matrix.not_isControllable_real_iff_exists_isPBHUncontrollableMode_complex`,
  `Matrix.exists_isPBHUncontrollableMode_iff_exists_isInfeasibilityCertificate`,
  `Matrix.exists_isPBHUncontrollableMode_complex_iff_exists_isInfeasibilityCertificate_real`.
- **Three-state diagonal examples (coinciding and mixed certificates)**:
  `Matrix.coincidingExampleA`, `Matrix.coincidingExampleB`, `Matrix.coincidingExampleDeltaX`,
  `Matrix.coincidingExampleCert`, `Matrix.coincidingExample_properties`, `Matrix.mixedExampleA`,
  `Matrix.mixedExampleB`, `Matrix.mixedExampleDeltaX`, `Matrix.mixedExampleCert`,
  `Matrix.mixedExample_properties`.

## Source correspondence

- `\label{sec:intro}`: `Matrix.IsPBHUncontrollableVec`, `Matrix.IsPBHUncontrollableMode`,
  `Matrix.isPBHUncontrollableMode_iff_rank_fromCols_lt`,
  `Matrix.not_isControllable_iff_exists_isPBHUncontrollableMode`,
  `Matrix.not_isControllable_real_iff_exists_isPBHUncontrollableMode_complex`.
- `\label{sec:prob}`, `\label{equ:sys}`: `Matrix.horizonControllabilityMatrix`,
  `Matrix.stackControlInputs`, `Matrix.unstackControlInputs`,
  `Matrix.controlTrajectory_sub_pow_eq_horizonControllabilityMatrix_mulVec`,
  `Matrix.range_horizonControllabilityMatrix_eq_of_card_le`,
  `Matrix.ker_transpose_horizonControllabilityMatrix_eq_of_card_le`,
  `Matrix.map_transpose_mulVecLin_ker_transpose_horizonControllabilityMatrix_le`.
- `\label{equ:mecp_alt}`: `Matrix.mecpObjective`, `Matrix.IsMECPFeasible`, `Matrix.IsMECPOptimal`,
  `Matrix.forall_isMECPFeasible_iff_rank_eq_card`,
  `Matrix.existsUnique_isMECPOptimal_iff_isMECPFeasible`.
- `\label{equ:certificate_alt}`, `\label{pbm:pbm1}`: `Matrix.IsInfeasibilityCertificate`,
  `Matrix.not_isMECPFeasible_iff_exists_isInfeasibilityCertificate`,
  `Matrix.exists_isPBHUncontrollableMode_iff_exists_isInfeasibilityCertificate`,
  `Matrix.exists_isPBHUncontrollableMode_complex_iff_exists_isInfeasibilityCertificate_real`,
  `Matrix.coincidingExample_properties`, `Matrix.mixedExample_properties`.
- `\label{rem:complex}`: `Matrix.IsHermitianInfeasibilityCertificate`,
  `Matrix.isHermitianInfeasibilityCertificate_iff_star`,
  `Matrix.not_isMECPFeasible_complex_iff_exists_isHermitianInfeasibilityCertificate`.
- `\label{sec:case}`: `Matrix.horizonControllabilityMatrix_mul_transpose_eq_controllabilityGramian`,
  `Matrix.controllabilityGramian_add`, `Matrix.controllabilityGramian_two_mul`.

-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_15181

/-! ### 1. Finite-horizon controllability matrix, stacked inputs, and Gramian identities -/

section InputStacking

/-- Reverse-time stacking of the first $N$ control inputs $u(0), \dots, u(N - 1)$ into a block
vector $[u(N - 1)^\top, \dots, u(0)^\top]^\top$ indexed by `Fin N × m`. -/
def stackControlInputs {R m : Type*} (N : ℕ) (u : ℕ → m → R) : Fin N × m → R :=
  fun p ↦ u (N - 1 - p.1) p.2

/-- Underlying function formula for `Matrix.stackControlInputs`. -/
theorem stackControlInputs_def {R m : Type*} (N : ℕ) (u : ℕ → m → R) :
    stackControlInputs N u = fun p : Fin N × m ↦ u (N - 1 - p.1) p.2 := rfl

/-- Coordinatewise evaluation of `Matrix.stackControlInputs`. -/
@[simp, grind =] lemma stackControlInputs_apply {R m : Type*} (N : ℕ) (u : ℕ → m → R)
    (p : Fin N × m) : stackControlInputs N u p = u (N - 1 - p.1) p.2 := rfl

/-- Zero-extended unstacking of $w : \mathrm{Fin}\,N \times m \to R$ into a control sequence
$u : \mathbb{N} \to m \to R$ with $u(k)_j = w_{(N - 1 - k, j)}$ for $k < N$ and $0$ for $k \ge N$.
-/
def unstackControlInputs {R m : Type*} [Zero R] (N : ℕ) (w : Fin N × m → R) (k : ℕ) : m → R :=
  if hk : k < N then fun j ↦ w (⟨N - 1 - k, by omega⟩, j) else 0

/-- Underlying piecewise formula for `Matrix.unstackControlInputs`. -/
theorem unstackControlInputs_def {R m : Type*} [Zero R] (N : ℕ) (w : Fin N × m → R) (k : ℕ) :
    unstackControlInputs N w k =
      if hk : k < N then fun j ↦ w (⟨N - 1 - k, by omega⟩, j) else 0 := rfl

/-- For $k < N$, `Matrix.unstackControlInputs N w k` reads block $N - 1 - k$ of $w$. -/
@[simp, grind =] lemma unstackControlInputs_of_lt {R m : Type*} [Zero R] (N : ℕ)
    (w : Fin N × m → R) {k : ℕ} (hk : k < N) :
    unstackControlInputs N w k = fun j ↦ w (⟨N - 1 - k, by omega⟩, j) := by
  simp [unstackControlInputs, hk]

/-- For $k \ge N$, `Matrix.unstackControlInputs N w k` vanishes. -/
@[simp, grind =] lemma unstackControlInputs_of_le {R m : Type*} [Zero R] (N : ℕ)
    (w : Fin N × m → R) {k : ℕ} (hk : N ≤ k) : unstackControlInputs N w k = 0 := by
  simp [unstackControlInputs, not_lt_of_ge hk]

/-- Stacking a zero-extended unstacked vector recovers the original block vector on `Fin N × m`. -/
@[simp, grind =] theorem stackControlInputs_unstackControlInputs {R m : Type*} [Zero R] (N : ℕ)
    (w : Fin N × m → R) : stackControlInputs N (unstackControlInputs N w) = w := by
  ext ⟨⟨t, ht⟩, j⟩
  have hlt : N - 1 - t < N := by omega
  simp [stackControlInputs_apply, unstackControlInputs_of_lt N w hlt,
    show N - 1 - (N - 1 - t) = t by omega]

/-- Unstacking a stacked control sequence recovers $u(k)$ at every step $k < N$. -/
@[grind =] theorem unstackControlInputs_stackControlInputs_of_lt {R m : Type*} [Zero R]
    (N : ℕ) (u : ℕ → m → R) {k : ℕ} (hk : k < N) :
    unstackControlInputs N (stackControlInputs N u) k = u k := by
  ext j
  simp [unstackControlInputs_of_lt N _ hk, stackControlInputs_apply,
    show N - 1 - (N - 1 - k) = k by omega]

end InputStacking

section HorizonControllabilityMatrixDef
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The $N$-step finite-horizon controllability matrix
$\boldsymbol{\mathcal{C}}_N(A, B) = [B, A B, \dots, A^{N - 1} B]$ over a commutative ring $R$, with
columns indexed by `Fin N × m`. -/
def horizonControllabilityMatrix (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    Matrix n (Fin N × m) R :=
  Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B) i p.2

/-- Definitional entry formula for `Matrix.horizonControllabilityMatrix`. -/
theorem horizonControllabilityMatrix_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    horizonControllabilityMatrix A B N =
      Matrix.of fun i (p : Fin N × m) ↦ (A ^ (p.1 : ℕ) * B) i p.2 := rfl

/-- Entrywise evaluation of `Matrix.horizonControllabilityMatrix`. -/
@[simp, grind =] lemma horizonControllabilityMatrix_apply (A : Matrix n n R) (B : Matrix n m R)
    (N : ℕ) (i : n) (p : Fin N × m) :
    horizonControllabilityMatrix A B N i p = (A ^ (p.1 : ℕ) * B) i p.2 := rfl

/-- Mapping matrix entries along a ring homomorphism commutes with
`Matrix.horizonControllabilityMatrix`. -/
theorem horizonControllabilityMatrix_map {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    horizonControllabilityMatrix (A.map f) (B.map f) N =
      (horizonControllabilityMatrix A B N).map f := by
  ext i p
  have hpow : (A.map f) ^ (p.1 : ℕ) = (A ^ (p.1 : ℕ)).map f := by
    simpa only [f.mapMatrix_apply] using (map_pow f.mapMatrix A (p.1 : ℕ)).symm
  simp only [horizonControllabilityMatrix_apply, map_apply, hpow, Matrix.mul_apply, map_sum,
    map_mul]

/-- At horizon `Fintype.card n`, `Matrix.horizonControllabilityMatrix` coincides with
`Matrix.controllabilityMatrix`. -/
theorem horizonControllabilityMatrix_card_eq_controllabilityMatrix (A : Matrix n n R)
    (B : Matrix n m R) :
    horizonControllabilityMatrix A B (Fintype.card n) = controllabilityMatrix A B := rfl

/-- Right vector-matrix multiplication `y ᵥ* horizonControllabilityMatrix A B N` vanishes if and
only if `(horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0`. -/
theorem vecMul_horizonControllabilityMatrix_eq_zero_iff {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} {y : n → R} :
    y ᵥ* horizonControllabilityMatrix A B N = 0 ↔
      (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0 := by
  rw [mulVec_transpose]

/-- A vector $y \in R^n$ lies in $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ if and only if
$(B^\top (A^\top)^k) y = 0$ for every $k < N$. -/
theorem transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff {A : Matrix n n R}
    {B : Matrix n m R} {N : ℕ} {y : n → R} :
    (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0 ↔ ∀ k < N, (Bᵀ * Aᵀ ^ k) *ᵥ y = 0 := by
  have hentry : ∀ (t : Fin N) (j : m),
      ((horizonControllabilityMatrix A B N)ᵀ *ᵥ y) (t, j) =
        ((Bᵀ * Aᵀ ^ (t : ℕ)) *ᵥ y) j := fun t j ↦ by
    rw [← Matrix.transpose_pow, ← Matrix.transpose_mul]; simp [Matrix.mulVec, dotProduct]
  refine ⟨fun hy k hk ↦ funext fun j ↦ ?_, fun hy ↦ funext fun ⟨t, j⟩ ↦ ?_⟩
  · simpa only [hentry ⟨k, hk⟩ j, Pi.zero_apply] using congrFun hy (⟨k, hk⟩, j)
  · simpa only [hentry t j, Pi.zero_apply] using congrFun (hy t t.isLt) j

/-- Over any commutative ring, $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ equals the $N$-step
unobservable submodule $\mathscr{U}_N(A^\top, B^\top)$. -/
theorem ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmoduleUpTo
    (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin =
      unobservableSubmoduleUpTo Aᵀ Bᵀ N := by
  ext y
  rw [LinearMap.mem_ker, mulVecLin_apply,
    transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff, mem_unobservableSubmoduleUpTo_iff]

/-- For every horizon $N \ge |n|$, $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ equals the Kalman
unobservable submodule $\mathscr{U}(A^\top, B^\top)$. -/
theorem ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmodule
    {A : Matrix n n R} {B : Matrix n m R} {N : ℕ} (hN : Fintype.card n ≤ N) :
    LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin =
      unobservableSubmodule Aᵀ Bᵀ := by
  rw [ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmoduleUpTo,
    unobservableSubmoduleUpTo_eq_of_card_le hN]

/-- Cayley–Hamilton stabilization of the transpose nullspace: for $N \ge |n|$,
$\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top) = \ker(\boldsymbol{\mathcal{C}}_{|n|}(A, B)^\top)$. -/
theorem ker_transpose_horizonControllabilityMatrix_eq_of_card_le
    {A : Matrix n n R} {B : Matrix n m R} {N : ℕ} (hN : Fintype.card n ≤ N) :
    LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin =
      LinearMap.ker (horizonControllabilityMatrix A B (Fintype.card n))ᵀ.mulVecLin := by
  rw [ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmodule hN,
    ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmodule le_rfl]

/-- For every horizon $N \ge |n|$, $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ is
$A^\top$-invariant. -/
theorem map_transpose_mulVecLin_ker_transpose_horizonControllabilityMatrix_le
    {A : Matrix n n R} {B : Matrix n m R} {N : ℕ} (hN : Fintype.card n ≤ N) :
    Submodule.map Aᵀ.mulVecLin
      (LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin) ≤
      LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin := by
  rw [ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmodule hN]
  exact map_mulVecLin_unobservableSubmodule_le Aᵀ Bᵀ

end HorizonControllabilityMatrixDef

section HorizonReachabilityAndGramian
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]

private lemma horizonControllabilityMatrix_mulVec_eq_sum (A : Matrix n n R) (B : Matrix n m R)
    (N : ℕ) (w : Fin N × m → R) :
    horizonControllabilityMatrix A B N *ᵥ w =
      ∑ t : Fin N, (A ^ (t : ℕ) * B) *ᵥ fun j ↦ w (t, j) := by
  ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-- The $N$-step zero-state forced response equals $\boldsymbol{\mathcal{C}}_N(A, B)$ applied to
`Matrix.stackControlInputs N u`. -/
theorem forcedResponseLinearMap_eq_horizonControllabilityMatrix_mulVec (A : Matrix n n R)
    (B : Matrix n m R) (N : ℕ) (u : ℕ → m → R) :
    forcedResponseLinearMap A B N u =
      horizonControllabilityMatrix A B N *ᵥ stackControlInputs N u := by
  rw [forcedResponseLinearMap_eq_sum, horizonControllabilityMatrix_mulVec_eq_sum]
  simp only [stackControlInputs_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ k * B) *ᵥ u (N - 1 - k)) N,
    ← Finset.sum_range_reflect (fun k ↦ (A ^ (N - 1 - k) * B) *ᵥ u k) N]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [show N - 1 - (N - 1 - k) = k by omega]

/-- Finite-horizon reachability identity:
$x(N; A, B, x_0, u) - A^N x_0 = \boldsymbol{\mathcal{C}}_N(A, B)\,[u(N - 1)^\top, \dots,
u(0)^\top]^\top$. -/
theorem controlTrajectory_sub_pow_eq_horizonControllabilityMatrix_mulVec (A : Matrix n n R)
    (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (N : ℕ) :
    controlTrajectory A B x₀ u N - (A ^ N) *ᵥ x₀ =
      horizonControllabilityMatrix A B N *ᵥ stackControlInputs N u := by
  rw [controlTrajectory_eq_zero_control_add_zero_init, controlTrajectory_zero_control,
    add_sub_cancel_left, ← forcedResponseLinearMap_apply,
    forcedResponseLinearMap_eq_horizonControllabilityMatrix_mulVec]

/-- Applying $\boldsymbol{\mathcal{C}}_N(A, B)$ to $w$ equals the $N$-step forced response of
`Matrix.unstackControlInputs N w`. -/
theorem horizonControllabilityMatrix_mulVec_eq_forcedResponseLinearMap_unstack
    (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) (w : Fin N × m → R) :
    horizonControllabilityMatrix A B N *ᵥ w =
      forcedResponseLinearMap A B N (unstackControlInputs N w) := by
  rw [forcedResponseLinearMap_eq_horizonControllabilityMatrix_mulVec,
    stackControlInputs_unstackControlInputs]

/-- Over any commutative ring, the column space of $\boldsymbol{\mathcal{C}}_N(A, B)$ equals the
$N$-step reachable submodule $\mathscr{R}_N(A, B)$. -/
theorem range_horizonControllabilityMatrix_eq_reachableSubmoduleUpTo (A : Matrix n n R)
    (B : Matrix n m R) (N : ℕ) :
    LinearMap.range (horizonControllabilityMatrix A B N).mulVecLin =
      reachableSubmoduleUpTo A B N := by
  rw [← range_forcedResponseLinearMap]; ext x; simp only [LinearMap.mem_range, mulVecLin_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨unstackControlInputs N w, by
      rwa [← horizonControllabilityMatrix_mulVec_eq_forcedResponseLinearMap_unstack]⟩,
    fun ⟨u, hu⟩ ↦ ⟨stackControlInputs N u, by
      rwa [← forcedResponseLinearMap_eq_horizonControllabilityMatrix_mulVec]⟩⟩

/-- For every horizon $N \ge |n|$, $\mathrm{im}(\boldsymbol{\mathcal{C}}_N(A, B))$ equals the full
Kalman reachable submodule $\mathscr{R}(A, B)$. -/
theorem range_horizonControllabilityMatrix_eq_reachableSubmodule
    {A : Matrix n n R} {B : Matrix n m R} {N : ℕ} (hN : Fintype.card n ≤ N) :
    LinearMap.range (horizonControllabilityMatrix A B N).mulVecLin =
      reachableSubmodule A B := by
  rw [range_horizonControllabilityMatrix_eq_reachableSubmoduleUpTo,
    reachableSubmoduleUpTo_eq_of_card_le hN]

/-- Cayley–Hamilton stabilization of the column space: for $N \ge |n|$,
$\mathrm{im}(\boldsymbol{\mathcal{C}}_N(A, B)) =
\mathrm{im}(\boldsymbol{\mathcal{C}}_{|n|}(A, B))$. -/
theorem range_horizonControllabilityMatrix_eq_of_card_le
    {A : Matrix n n R} {B : Matrix n m R} {N : ℕ} (hN : Fintype.card n ≤ N) :
    LinearMap.range (horizonControllabilityMatrix A B N).mulVecLin =
      LinearMap.range (horizonControllabilityMatrix A B (Fintype.card n)).mulVecLin := by
  rw [range_horizonControllabilityMatrix_eq_reachableSubmodule hN,
    range_horizonControllabilityMatrix_eq_reachableSubmodule le_rfl]

/-- Factorization of the $N$-step controllability Gramian as
$\boldsymbol{\mathcal{C}}_N(A, B) \boldsymbol{\mathcal{C}}_N(A, B)^\top = W_c(A, B, N)$. -/
theorem horizonControllabilityMatrix_mul_transpose_eq_controllabilityGramian
    (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    horizonControllabilityMatrix A B N * (horizonControllabilityMatrix A B N)ᵀ =
      controllabilityGramian A B N := by
  ext i j
  rw [controllabilityGramian_def, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ((A ^ k * B) * (A ^ k * B)ᵀ) i j) N]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [horizonControllabilityMatrix_apply, Matrix.transpose_apply, Matrix.mul_apply]

/-- Additive horizon-splitting identity for the controllability Gramian:
$W_c(A, B, N_1 + N_2) = W_c(A, B, N_1) + A^{N_1} W_c(A, B, N_2) (A^\top)^{N_1}$. -/
theorem controllabilityGramian_add (A : Matrix n n R) (B : Matrix n m R) (N₁ N₂ : ℕ) :
    controllabilityGramian A B (N₁ + N₂) =
      controllabilityGramian A B N₁ +
        A ^ N₁ * controllabilityGramian A B N₂ * Aᵀ ^ N₁ := by
  rw [controllabilityGramian_def, Finset.sum_range_add, ← controllabilityGramian_def A B N₁,
    controllabilityGramian_def A B N₂, Finset.mul_sum, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add, Matrix.mul_assoc (A ^ N₁) (A ^ k) B, Matrix.transpose_mul (A ^ N₁),
    Matrix.transpose_pow]
  simp only [Matrix.mul_assoc]

/-- Smith power-doubling recursion for the finite-horizon controllability Gramian:
$W_c(A, B, 2 N) = W_c(A, B, N) + A^N W_c(A, B, N) (A^\top)^N$. -/
theorem controllabilityGramian_two_mul (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    controllabilityGramian A B (2 * N) =
      controllabilityGramian A B N +
        A ^ N * controllabilityGramian A B N * Aᵀ ^ N := by
  rw [two_mul, controllabilityGramian_add]

end HorizonReachabilityAndGramian

/-! ### 2. Minimum Energy Control Problem (MECP) -/

section MECPObjective
variable {m : Type*} [Fintype m]

/-- The quadratic objective $J(w) = \frac{1}{2} \|w\|_2^2$ of the Minimum Energy Control Problem on
`EuclideanSpace ℝ (Fin N × m)`. -/
noncomputable def mecpObjective {N : ℕ} (w : EuclideanSpace ℝ (Fin N × m)) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2

/-- Function-level unfolding of `Matrix.mecpObjective`. -/
theorem mecpObjective_def {N : ℕ} :
    (mecpObjective : EuclideanSpace ℝ (Fin N × m) → ℝ) = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := rfl

/-- Pointwise evaluation of `Matrix.mecpObjective`. -/
@[simp, grind =] lemma mecpObjective_apply {N : ℕ} (w : EuclideanSpace ℝ (Fin N × m)) :
    mecpObjective w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := rfl

/-- Nonnegativity of `Matrix.mecpObjective`. -/
theorem mecpObjective_nonneg {N : ℕ} (w : EuclideanSpace ℝ (Fin N × m)) :
    0 ≤ mecpObjective w := by rw [mecpObjective_apply]; positivity

/-- Evaluating `Matrix.mecpObjective` on the stacked input vector of $u$ yields half the $N$-step
control energy $\frac{1}{2} \mathcal{E}_N(u)$. -/
theorem mecpObjective_toLp_stackControlInputs_eq (N : ℕ) (u : ℕ → m → ℝ) :
    mecpObjective (WithLp.toLp 2 (stackControlInputs N u)) =
      (1 / 2 : ℝ) * controlEnergy N u := by
  rw [mecpObjective_apply, EuclideanSpace.real_norm_sq_eq, controlEnergy_def]
  congr 1; rw [Fintype.sum_prod_type]; simp only [stackControlInputs_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ y : m, u (N - 1 - k) y ^ 2) N,
    ← Finset.sum_range_reflect (fun k ↦ u k ⬝ᵥ u k) N]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [dotProduct, sq]

private lemma mecpObjective_eq_half_controlEnergy_unstack {N : ℕ}
    (w : EuclideanSpace ℝ (Fin N × m)) :
    mecpObjective w = (1 / 2 : ℝ) * controlEnergy N (unstackControlInputs N w.ofLp) := by
  have hw : w = WithLp.toLp 2 (stackControlInputs N (unstackControlInputs N w.ofLp)) := by
    rw [stackControlInputs_unstackControlInputs]
  conv_lhs => rw [hw]
  exact mecpObjective_toLp_stackControlInputs_eq N (unstackControlInputs N w.ofLp)

end MECPObjective

section MECPFeasibilityCommRing
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]

/-- Feasibility of the $N$-step Minimum Energy Control Problem for target displacement $\Delta x$:
there exists a stacked input $w$ satisfying $\boldsymbol{\mathcal{C}}_N(A, B) w = \Delta x$. -/
def IsMECPFeasible (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) (Δx : n → R) : Prop :=
  ∃ w : Fin N × m → R, horizonControllabilityMatrix A B N *ᵥ w = Δx

/-- Definitional proposition for `Matrix.IsMECPFeasible`. -/
theorem isMECPFeasible_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) (Δx : n → R) :
    IsMECPFeasible A B N Δx =
      (∃ w : Fin N × m → R, horizonControllabilityMatrix A B N *ᵥ w = Δx) := rfl

/-- Existential characterization of `Matrix.IsMECPFeasible`. -/
@[simp, grind =] lemma isMECPFeasible_iff {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {Δx : n → R} :
    IsMECPFeasible A B N Δx ↔
      ∃ w : Fin N × m → R, horizonControllabilityMatrix A B N *ᵥ w = Δx := Iff.rfl

/-- Target displacement $\Delta x$ is MECP-feasible at horizon $N$ if and only if
$\Delta x \in \mathscr{R}_N(A, B)$. -/
theorem isMECPFeasible_iff_mem_reachableSubmoduleUpTo {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} {Δx : n → R} :
    IsMECPFeasible A B N Δx ↔ Δx ∈ reachableSubmoduleUpTo A B N := by
  rw [← range_horizonControllabilityMatrix_eq_reachableSubmoduleUpTo, LinearMap.mem_range]; rfl

/-- Steering equivalence: $x_f - A^N x_0$ is MECP-feasible at horizon $N$ if and only if some
control sequence $u$ steers $x_0$ to $x_f$ in $N$ steps. -/
theorem isMECPFeasible_sub_pow_iff_exists_controlTrajectory {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} {x₀ x_f : n → R} :
    IsMECPFeasible A B N (x_f - (A ^ N) *ᵥ x₀) ↔
      ∃ u : ℕ → m → R, controlTrajectory A B x₀ u N = x_f := by
  rw [isMECPFeasible_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨unstackControlInputs N w, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨stackControlInputs N u,
    hu ▸ (controlTrajectory_sub_pow_eq_horizonControllabilityMatrix_mulVec A B x₀ u N).symm⟩⟩
  have h := controlTrajectory_sub_pow_eq_horizonControllabilityMatrix_mulVec A B x₀
    (unstackControlInputs N w) N
  rw [stackControlInputs_unstackControlInputs, hw] at h
  calc controlTrajectory A B x₀ (unstackControlInputs N w) N
      = (controlTrajectory A B x₀ (unstackControlInputs N w) N - (A ^ N) *ᵥ x₀) +
          (A ^ N) *ᵥ x₀ := (sub_add_cancel _ _).symm
    _ = x_f := by rw [h, sub_add_cancel]

/-- For $N \ge |n|$, MECP feasibility at horizon $N$ is equivalent to membership in the Kalman
reachable submodule $\mathscr{R}(A, B)$. -/
theorem isMECPFeasible_iff_mem_reachableSubmodule {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {Δx : n → R} (hN : Fintype.card n ≤ N) :
    IsMECPFeasible A B N Δx ↔ Δx ∈ reachableSubmodule A B := by
  rw [isMECPFeasible_iff_mem_reachableSubmoduleUpTo, reachableSubmoduleUpTo_eq_of_card_le hN]

/-- Cayley–Hamilton horizon reduction for MECP feasibility: when $N \ge |n|$, $\Delta x$ is
MECP-feasible at horizon $N$ if and only if it is MECP-feasible at horizon $|n|$. -/
theorem isMECPFeasible_of_card_le_iff {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {Δx : n → R} (hN : Fintype.card n ≤ N) :
    IsMECPFeasible A B N Δx ↔ IsMECPFeasible A B (Fintype.card n) Δx := by
  rw [isMECPFeasible_iff_mem_reachableSubmodule hN,
    isMECPFeasible_iff_mem_reachableSubmodule le_rfl]

/-- For $N \ge |n|$ over any commutative ring, MECP is feasible for every target displacement
$\Delta x \in R^n$ if and only if $(A, B)$ is controllable. -/
theorem forall_isMECPFeasible_iff_isControllable {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    (hN : Fintype.card n ≤ N) :
    (∀ Δx : n → R, IsMECPFeasible A B N Δx) ↔ IsControllable A B := by
  simp_rw [isMECPFeasible_iff_mem_reachableSubmodule hN, ← Submodule.eq_top_iff',
    isControllable_iff]

end MECPFeasibilityCommRing

section MECPFeasibilityField
variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]

/-- Over a field, MECP is feasible at horizon $N$ for every target displacement $\Delta x \in K^n$
if and only if $\boldsymbol{\mathcal{C}}_N(A, B)$ has full row rank $|n|$. -/
theorem forall_isMECPFeasible_iff_rank_eq_card {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} :
    (∀ Δx : n → K, IsMECPFeasible A B N Δx) ↔
      (horizonControllabilityMatrix A B N).rank = Fintype.card n := by
  change (∀ Δx : n → K, Δx ∈ LinearMap.range (horizonControllabilityMatrix A B N).mulVecLin) ↔ _
  rw [← Submodule.eq_top_iff', Matrix.rank, ← Module.finrank_fintype_fun_eq_card K]
  exact ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- Over a field with $N \ge |n|$, $\boldsymbol{\mathcal{C}}_N(A, B)$ has full row rank $|n|$ if
and only if $(A, B)$ is controllable. -/
theorem rank_horizonControllabilityMatrix_eq_card_iff_isControllable {A : Matrix n n K}
    {B : Matrix n m K} {N : ℕ} (hN : Fintype.card n ≤ N) :
    (horizonControllabilityMatrix A B N).rank = Fintype.card n ↔ IsControllable A B := by
  rw [← forall_isMECPFeasible_iff_rank_eq_card, forall_isMECPFeasible_iff_isControllable hN]

end MECPFeasibilityField

section MECPOptimality
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Global optimality of $w^\star \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,N \times
m)$ for the $N$-step Minimum Energy Control Problem with target displacement $\Delta x$:
$\boldsymbol{\mathcal{C}}_N(A, B) w^\star = \Delta x$ and $J(w^\star) \le J(w)$ for every feasible
$w$. -/
def IsMECPOptimal (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (Δx : n → ℝ)
    (wStar : EuclideanSpace ℝ (Fin N × m)) : Prop :=
  horizonControllabilityMatrix A B N *ᵥ wStar.ofLp = Δx ∧
    ∀ w : EuclideanSpace ℝ (Fin N × m),
      horizonControllabilityMatrix A B N *ᵥ w.ofLp = Δx → mecpObjective wStar ≤ mecpObjective w

/-- Definitional conjunction for `Matrix.IsMECPOptimal`. -/
theorem isMECPOptimal_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (Δx : n → ℝ)
    (wStar : EuclideanSpace ℝ (Fin N × m)) :
    IsMECPOptimal A B N Δx wStar =
      (horizonControllabilityMatrix A B N *ᵥ wStar.ofLp = Δx ∧
        ∀ w : EuclideanSpace ℝ (Fin N × m),
          horizonControllabilityMatrix A B N *ᵥ w.ofLp = Δx →
            mecpObjective wStar ≤ mecpObjective w) := rfl

/-- Characterization of `Matrix.IsMECPOptimal`. -/
@[simp, grind =] lemma isMECPOptimal_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ}
    {Δx : n → ℝ} {wStar : EuclideanSpace ℝ (Fin N × m)} :
    IsMECPOptimal A B N Δx wStar ↔
      horizonControllabilityMatrix A B N *ᵥ wStar.ofLp = Δx ∧
        ∀ w : EuclideanSpace ℝ (Fin N × m),
          horizonControllabilityMatrix A B N *ᵥ w.ofLp = Δx →
            mecpObjective wStar ≤ mecpObjective w := Iff.rfl

/-- The Minimum Energy Control Problem admits a unique optimal stacked input $w^\star$ if and only
if it is feasible. -/
theorem existsUnique_isMECPOptimal_iff_isMECPFeasible {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : ℕ} {Δx : n → ℝ} :
    (∃! wStar : EuclideanSpace ℝ (Fin N × m), IsMECPOptimal A B N Δx wStar) ↔
      IsMECPFeasible A B N Δx := by
  refine ⟨fun ⟨wStar, hwStar, _⟩ ↦ ⟨wStar.ofLp, hwStar.1⟩, fun hfeas ↦ ?_⟩
  have hmem : Δx - (A ^ N) *ᵥ 0 ∈ reachableSubmoduleUpTo A B N := by
    simpa [mulVec_zero] using isMECPFeasible_iff_mem_reachableSubmoduleUpTo.mp hfeas
  obtain ⟨η, hη⟩ := exists_gramian_multiplier_of_mem_reachableSubmoduleUpTo hmem
  let uStar : ℕ → m → ℝ := gramianSteeringControl A B N η
  let wStar : EuclideanSpace ℝ (Fin N × m) := WithLp.toLp 2 (stackControlInputs N uStar)
  have huStar : controlTrajectory A B 0 uStar N = Δx := controlTrajectory_gramianSteeringControl hη
  have hwStar_feas : horizonControllabilityMatrix A B N *ᵥ wStar.ofLp = Δx := by
    have hsub := controlTrajectory_sub_pow_eq_horizonControllabilityMatrix_mulVec A B 0 uStar N
    simpa [wStar, huStar, mulVec_zero] using hsub.symm
  have hw_traj : ∀ w : EuclideanSpace ℝ (Fin N × m),
      horizonControllabilityMatrix A B N *ᵥ w.ofLp = Δx →
        controlTrajectory A B 0 (unstackControlInputs N w.ofLp) N = Δx := fun w hw ↦ by
    rw [← forcedResponseLinearMap_apply,
      ← horizonControllabilityMatrix_mulVec_eq_forcedResponseLinearMap_unstack, hw]
  have hwStar_opt : IsMECPOptimal A B N Δx wStar := ⟨hwStar_feas, fun w hw ↦ by
    rw [show mecpObjective wStar = (1 / 2 : ℝ) * controlEnergy N uStar from
      mecpObjective_toLp_stackControlInputs_eq N uStar,
      mecpObjective_eq_half_controlEnergy_unstack w]
    exact mul_le_mul_of_nonneg_left (controlEnergy_gramianSteeringControl_le hη (hw_traj w hw))
      (by positivity)⟩
  refine ⟨wStar, hwStar_opt, fun w hw ↦ ?_⟩
  have hobj_eq : mecpObjective w = mecpObjective wStar :=
    le_antisymm (hw.2 wStar hwStar_feas) (hwStar_opt.2 w hw.1)
  rw [mecpObjective_eq_half_controlEnergy_unstack w,
    show mecpObjective wStar = (1 / 2 : ℝ) * controlEnergy N uStar from
      mecpObjective_toLp_stackControlInputs_eq N uStar] at hobj_eq
  have henergy : controlEnergy N (unstackControlInputs N w.ofLp) = controlEnergy N uStar := by
    linarith
  have hu_eq := (controlEnergy_eq_gramianSteeringControl_iff hη (hw_traj w hw.1)).mp henergy
  ext ⟨t, j⟩
  have hstack := congrFun (stackControlInputs_unstackControlInputs N w.ofLp) (t, j)
  rw [stackControlInputs_apply, hu_eq _ (by omega)] at hstack
  exact hstack.symm

end MECPOptimality

/-! ### 3. Fredholm alternative, dual infeasibility certificates, and PBH modes -/

section InfeasibilityCertificates
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Dual certificate of infeasibility for $\boldsymbol{\mathcal{C}}_N(A, B) u = \Delta x$: a vector
$y \in R^n$ satisfying $\boldsymbol{\mathcal{C}}_N(A, B)^\top y = 0$ and $y \cdot \Delta x \neq 0$.
-/
def IsInfeasibilityCertificate (A : Matrix n n R) (B : Matrix n m R) (N : ℕ)
    (Δx y : n → R) : Prop :=
  (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0 ∧ y ⬝ᵥ Δx ≠ 0

/-- Definitional conjunction for `Matrix.IsInfeasibilityCertificate`. -/
theorem isInfeasibilityCertificate_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ)
    (Δx y : n → R) :
    IsInfeasibilityCertificate A B N Δx y =
      ((horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0 ∧ y ⬝ᵥ Δx ≠ 0) := rfl

/-- Characterization of `Matrix.IsInfeasibilityCertificate`. -/
@[simp, grind =] lemma isInfeasibilityCertificate_iff {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} {Δx y : n → R} :
    IsInfeasibilityCertificate A B N Δx y ↔
      (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0 ∧ y ⬝ᵥ Δx ≠ 0 := Iff.rfl

/-- Every infeasibility certificate $y$ is nonzero. -/
theorem IsInfeasibilityCertificate.ne_zero {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {Δx y : n → R} (hy : IsInfeasibilityCertificate A B N Δx y) : y ≠ 0 := by
  rintro rfl; exact hy.2 (zero_dotProduct Δx)

/-- Every infeasibility certificate lies in $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$. -/
theorem IsInfeasibilityCertificate.mem_ker_transpose {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} {Δx y : n → R} (hy : IsInfeasibilityCertificate A B N Δx y) :
    y ∈ LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin := hy.1

/-- Matrix-free characterization of `Matrix.IsInfeasibilityCertificate`:
$(B^\top (A^\top)^k) y = 0$ for all $k < N$ and $y \cdot \Delta x \neq 0$. -/
theorem isInfeasibilityCertificate_iff_forall_pow {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {Δx y : n → R} :
    IsInfeasibilityCertificate A B N Δx y ↔
      (∀ k < N, (Bᵀ * Aᵀ ^ k) *ᵥ y = 0) ∧ y ⬝ᵥ Δx ≠ 0 := by
  rw [isInfeasibilityCertificate_iff, transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff]

/-- Cayley–Hamilton horizon stabilization for infeasibility certificates: when $N \ge |n|$, $y$
certifies infeasibility at horizon $N$ if and only if it certifies infeasibility at horizon $|n|$.
-/
theorem isInfeasibilityCertificate_of_card_le_iff {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {Δx y : n → R} (hN : Fintype.card n ≤ N) :
    IsInfeasibilityCertificate A B N Δx y ↔
      IsInfeasibilityCertificate A B (Fintype.card n) Δx y := by
  simp only [isInfeasibilityCertificate_iff]
  rw [← mulVecLin_apply, ← LinearMap.mem_ker,
    ker_transpose_horizonControllabilityMatrix_eq_of_card_le hN, LinearMap.mem_ker, mulVecLin_apply]

/-- Soundness of infeasibility certificates over any commutative ring: if an infeasibility
certificate exists for $\Delta x$, then the $N$-step MECP is infeasible. -/
theorem IsInfeasibilityCertificate.not_isMECPFeasible [Fintype m] {A : Matrix n n R}
    {B : Matrix n m R} {N : ℕ} {Δx y : n → R} (hy : IsInfeasibilityCertificate A B N Δx y) :
    ¬ IsMECPFeasible A B N Δx := by
  rintro ⟨w, rfl⟩; refine hy.2 ?_; rw [dotProduct_mulVec, ← mulVec_transpose, hy.1, zero_dotProduct]

end InfeasibilityCertificates

section FredholmAlternative
variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Fredholm alternative for finite-horizon reachability**: over any field $K$, the $N$-step MECP
for target displacement $\Delta x$ is infeasible if and only if there exists a dual infeasibility
certificate $y \in K^n$. -/
theorem not_isMECPFeasible_iff_exists_isInfeasibilityCertificate
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {Δx : n → K} :
    ¬ IsMECPFeasible A B N Δx ↔ ∃ y : n → K, IsInfeasibilityCertificate A B N Δx y := by
  refine ⟨fun hnot ↦ ?_, fun ⟨y, hy⟩ ↦ hy.not_isMECPFeasible⟩
  classical
  let M := horizonControllabilityMatrix A B N
  let W : Submodule K (n → K) := LinearMap.range M.mulVecLin
  obtain ⟨φ, hφW, hφx⟩ : ∃ φ ∈ W.dualAnnihilator, φ Δx ≠ 0 := by
    by_contra! hall
    exact hnot ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W Δx).mp hall)
  let y : n → K := (dotProductEquiv K n).symm φ
  have hφ_apply : ∀ v : n → K, φ v = y ⬝ᵥ v := fun v ↦
    DFunLike.congr_fun ((dotProductEquiv K n).apply_symm_apply φ).symm v
  refine ⟨y, funext fun p ↦ ?_, by rwa [← hφ_apply]⟩
  have hz : φ (M *ᵥ Pi.single p 1) = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφW _ ⟨Pi.single p 1, rfl⟩
  rwa [hφ_apply, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one] at hz

end FredholmAlternative

section HermitianInfeasibilityCertificates
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Hermitian complex infeasibility certificate for $\boldsymbol{\mathcal{C}}_N(A, B) u =
\Delta x$ over $\mathbb{C}$: $\boldsymbol{\mathcal{C}}_N(A, B)^H y = 0$ and
$y^H \Delta x \neq 0$. -/
def IsHermitianInfeasibilityCertificate (A : Matrix n n ℂ) (B : Matrix n m ℂ) (N : ℕ)
    (Δx y : n → ℂ) : Prop :=
  (horizonControllabilityMatrix A B N)ᴴ *ᵥ y = 0 ∧ star y ⬝ᵥ Δx ≠ 0

/-- Definitional conjunction for `Matrix.IsHermitianInfeasibilityCertificate`. -/
theorem isHermitianInfeasibilityCertificate_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (N : ℕ)
    (Δx y : n → ℂ) :
    IsHermitianInfeasibilityCertificate A B N Δx y =
      ((horizonControllabilityMatrix A B N)ᴴ *ᵥ y = 0 ∧ star y ⬝ᵥ Δx ≠ 0) := rfl

/-- Characterization of `Matrix.IsHermitianInfeasibilityCertificate`. -/
@[simp, grind =] lemma isHermitianInfeasibilityCertificate_iff {A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {N : ℕ} {Δx y : n → ℂ} :
    IsHermitianInfeasibilityCertificate A B N Δx y ↔
      (horizonControllabilityMatrix A B N)ᴴ *ᵥ y = 0 ∧ star y ⬝ᵥ Δx ≠ 0 := Iff.rfl

/-- Complex conjugation bridges Hermitian and transpose infeasibility certificates:
$y$ is a Hermitian infeasibility certificate if and only if $\bar{y}$ (`star y`) is a transpose
infeasibility certificate. -/
theorem isHermitianInfeasibilityCertificate_iff_star {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {N : ℕ} {Δx y : n → ℂ} :
    IsHermitianInfeasibilityCertificate A B N Δx y ↔
      IsInfeasibilityCertificate A B N Δx (star y) := by
  simp only [isHermitianInfeasibilityCertificate_iff, isInfeasibilityCertificate_iff]
  refine and_congr_left' ?_
  have hstar : (horizonControllabilityMatrix A B N)ᵀ *ᵥ star y =
      star ((horizonControllabilityMatrix A B N)ᴴ *ᵥ y) := by
    ext p; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hstar, star_eq_zero]

/-- Complex Fredholm alternative in Hermitian form: over $\mathbb{C}$, the $N$-step MECP for
$\Delta x$ is infeasible if and only if a Hermitian infeasibility certificate exists. -/
theorem not_isMECPFeasible_complex_iff_exists_isHermitianInfeasibilityCertificate [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {N : ℕ} {Δx : n → ℂ} :
    ¬ IsMECPFeasible A B N Δx ↔
      ∃ y : n → ℂ, IsHermitianInfeasibilityCertificate A B N Δx y := by
  rw [not_isMECPFeasible_iff_exists_isInfeasibilityCertificate]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨star y, isHermitianInfeasibilityCertificate_iff_star.mpr
      (by simpa only [star_star] using hy)⟩,
    fun ⟨y, hy⟩ ↦ ⟨star y, isHermitianInfeasibilityCertificate_iff_star.mp hy⟩⟩

end HermitianInfeasibilityCertificates

section PBHUncontrollableDefs
variable {R n m : Type*} [CommRing R] [Fintype n]

/-- A vector $w \in R^n$ is a Popov–Belevitch–Hautus (PBH) uncontrollable left eigenvector of
$(A, B)$ at mode $\lambda \in R$ if $w \neq 0$, $A^\top w = \lambda w$, and $B^\top w = 0$. -/
def IsPBHUncontrollableVec (A : Matrix n n R) (B : Matrix n m R) (lam : R) (w : n → R) : Prop :=
  w ≠ 0 ∧ Aᵀ *ᵥ w = lam • w ∧ Bᵀ *ᵥ w = 0

/-- Definitional conjunction for `Matrix.IsPBHUncontrollableVec`. -/
theorem isPBHUncontrollableVec_def (A : Matrix n n R) (B : Matrix n m R) (lam : R) (w : n → R) :
    IsPBHUncontrollableVec A B lam w = (w ≠ 0 ∧ Aᵀ *ᵥ w = lam • w ∧ Bᵀ *ᵥ w = 0) := rfl

/-- Characterization of `Matrix.IsPBHUncontrollableVec`. -/
@[simp, grind =] lemma isPBHUncontrollableVec_iff {A : Matrix n n R} {B : Matrix n m R} {lam : R}
    {w : n → R} :
    IsPBHUncontrollableVec A B lam w ↔ w ≠ 0 ∧ Aᵀ *ᵥ w = lam • w ∧ Bᵀ *ᵥ w = 0 := Iff.rfl

/-- Row-vector formulation of `Matrix.IsPBHUncontrollableVec`:
$w \neq 0$, $w^\top A = \lambda w^\top$, and $w^\top B = 0$. -/
theorem isPBHUncontrollableVec_iff_vecMul {A : Matrix n n R} {B : Matrix n m R} {lam : R}
    {w : n → R} :
    IsPBHUncontrollableVec A B lam w ↔ w ≠ 0 ∧ w ᵥ* A = lam • w ∧ w ᵥ* B = 0 := by
  simp only [isPBHUncontrollableVec_iff, mulVec_transpose]

/-- Scalar $\lambda \in R$ is a PBH uncontrollable mode of $(A, B)$ if $(A, B)$ admits a PBH
uncontrollable left eigenvector at $\lambda$. -/
def IsPBHUncontrollableMode (A : Matrix n n R) (B : Matrix n m R) (lam : R) : Prop :=
  ∃ w : n → R, IsPBHUncontrollableVec A B lam w

/-- Definitional existential for `Matrix.IsPBHUncontrollableMode`. -/
theorem isPBHUncontrollableMode_def (A : Matrix n n R) (B : Matrix n m R) (lam : R) :
    IsPBHUncontrollableMode A B lam = ∃ w : n → R, IsPBHUncontrollableVec A B lam w := rfl

/-- Characterization of `Matrix.IsPBHUncontrollableMode`. -/
@[simp, grind =] lemma isPBHUncontrollableMode_iff {A : Matrix n n R} {B : Matrix n m R}
    {lam : R} :
    IsPBHUncontrollableMode A B lam ↔ ∃ w : n → R, IsPBHUncontrollableVec A B lam w := Iff.rfl

/-- Every PBH uncontrollable mode $\lambda$ is an eigenvalue of $A^\top$. -/
theorem IsPBHUncontrollableMode.hasEigenvalue_transpose {A : Matrix n n R} {B : Matrix n m R}
    {lam : R} (h : IsPBHUncontrollableMode A B lam) :
    Module.End.HasEigenvalue Aᵀ.mulVecLin lam := by
  rcases h with ⟨w, hw_ne, hAw, _⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAw, hw_ne⟩

end PBHUncontrollableDefs

section PBHUncontrollableField
variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Over a field, every PBH uncontrollable mode $\lambda$ of $(A, B)$ is a root of the
characteristic polynomial of $A$. -/
theorem IsPBHUncontrollableMode.isRoot_charpoly {A : Matrix n n K} {B : Matrix n m K} {lam : K}
    (h : IsPBHUncontrollableMode A B lam) : A.charpoly.IsRoot lam := by
  rw [← A.charpoly_transpose, ← Aᵀ.charpoly_mulVecLin,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact h.hasEigenvalue_transpose

/-- **PBH rank-deficiency characterization**: over a field, $\lambda \in K$ is a PBH uncontrollable
mode of $(A, B)$ if and only if the Hautus pencil $[\lambda I - A \;\; B]$ has rank strictly less
than $|n|$. -/
theorem isPBHUncontrollableMode_iff_rank_fromCols_lt [Fintype m] {A : Matrix n n K}
    {B : Matrix n m K} {lam : K} :
    IsPBHUncontrollableMode A B lam ↔
      (Matrix.fromCols (lam • (1 : Matrix n n K) - A) B).rank < Fintype.card n := by
  let M : Matrix n (n ⊕ m) K := Matrix.fromCols (lam • (1 : Matrix n n K) - A) B
  have hlt : M.rank < Fintype.card n ↔ ¬ Function.Injective M.vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective]; have hle := M.rank_le_card_height; omega
  have hinj : Function.Injective M.vecMul ↔ LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Iff.of_eq (congrArg Function.Injective (funext fun w ↦ (mulVec_transpose M w).symm))
  rw [hlt, hinj, ← ne_eq, Submodule.ne_bot_iff]
  simp_rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose, M, vecMul_fromCols,
    isPBHUncontrollableMode_iff, isPBHUncontrollableVec_iff_vecMul]
  refine ⟨fun ⟨w, hw_ne, hAw, hBw⟩ ↦ ⟨w, ?_, hw_ne⟩, fun ⟨w, hwM, hw_ne⟩ ↦ ⟨w, hw_ne, ?_⟩⟩
  · ext (i | j)
    · simpa [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] using congrFun hAw.symm i
    · exact congrFun hBw j
  · refine ⟨?_, funext fun j ↦ congrFun hwM (Sum.inr j)⟩
    ext i
    simpa [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm] using
      congrFun hwM (Sum.inl i)

end PBHUncontrollableField

section PBHAndCertificates
variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma exists_isInfeasibilityCertificate_iff_unobservableSubmodule_ne_bot
    {R : Type*} [CommRing R] {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    (hN : Fintype.card n ≤ N) :
    (∃ Δx y : n → R, IsInfeasibilityCertificate A B N Δx y) ↔
      unobservableSubmodule Aᵀ Bᵀ ≠ ⊥ := by
  rw [← ker_transpose_horizonControllabilityMatrix_eq_unobservableSubmodule hN,
    Submodule.ne_bot_iff]
  refine ⟨fun ⟨_, y, hy⟩ ↦ ⟨y, hy.mem_ker_transpose, hy.ne_zero⟩, fun ⟨y, hy_ker, hy_ne⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : n, y i ≠ 0 := Function.ne_iff.mp hy_ne
  exact ⟨Pi.single i 1, y, hy_ker, by simpa [dotProduct_single] using hi⟩

/-- Over an algebraically closed field, $(A, B)$ is uncontrollable if and only if it admits at
least one PBH uncontrollable mode $\lambda$. -/
theorem not_isControllable_iff_exists_isPBHUncontrollableMode {K : Type*} [Field K]
    [IsAlgClosed K] [Fintype m] {A : Matrix n n K} {B : Matrix n m K} :
    ¬ IsControllable A B ↔ ∃ lam : K, IsPBHUncontrollableMode A B lam := by
  rw [isControllable_iff_pbh]; push Not; rfl

/-- Over $\mathbb{R}$, $(A, B)$ is uncontrollable if and only if its complexification admits at
least one complex PBH uncontrollable mode $\lambda \in \mathbb{C}$. -/
theorem not_isControllable_real_iff_exists_isPBHUncontrollableMode_complex [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    ¬ IsControllable A B ↔
      ∃ lam : ℂ, IsPBHUncontrollableMode (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) lam := by
  rw [← isControllable_map_iff (algebraMap ℝ ℂ) A B,
    not_isControllable_iff_exists_isPBHUncontrollableMode]

/-- Over an algebraically closed field at horizon $N \ge |n|$, $(A, B)$ admits a PBH uncontrollable
mode if and only if there exist a target displacement $\Delta x$ and an infeasibility certificate
$y$. -/
theorem exists_isPBHUncontrollableMode_iff_exists_isInfeasibilityCertificate {K : Type*}
    [Field K] [IsAlgClosed K] {A : Matrix n n K} {B : Matrix n m K} {N : ℕ}
    (hN : Fintype.card n ≤ N) :
    (∃ lam : K, IsPBHUncontrollableMode A B lam) ↔
      ∃ Δx y : n → K, IsInfeasibilityCertificate A B N Δx y := by
  rw [exists_isInfeasibilityCertificate_iff_unobservableSubmodule_ne_bot hN, ne_eq,
    ← isObservable_iff, isObservable_iff_pbh]; push Not; exact Iff.rfl

/-- For a real system $(A, B)$ at horizon $N \ge |n|$, the complexified pair admits a complex PBH
uncontrollable mode $\lambda \in \mathbb{C}$ if and only if $(A, B)$ admits a real target
displacement $\Delta x \in \mathbb{R}^n$ and a real infeasibility certificate $y \in \mathbb{R}^n$.
-/
theorem exists_isPBHUncontrollableMode_complex_iff_exists_isInfeasibilityCertificate_real
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} (hN : Fintype.card n ≤ N) :
    (∃ lam : ℂ, IsPBHUncontrollableMode (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) lam) ↔
      ∃ Δx y : n → ℝ, IsInfeasibilityCertificate A B N Δx y := by
  rw [exists_isPBHUncontrollableMode_iff_exists_isInfeasibilityCertificate hN,
    exists_isInfeasibilityCertificate_iff_unobservableSubmodule_ne_bot hN,
    exists_isInfeasibilityCertificate_iff_unobservableSubmodule_ne_bot hN]
  have hB : (B.map (algebraMap ℝ ℂ))ᵀ = Bᵀ.map (algebraMap ℝ ℂ) := transpose_map.symm
  have hpow : ∀ k : ℕ, (A.map (algebraMap ℝ ℂ))ᵀ ^ k = (Aᵀ ^ k).map (algebraMap ℝ ℂ) := fun k ↦ by
    rw [← transpose_map]
    simpa only [RingHom.mapMatrix_apply] using (map_pow (algebraMap ℝ ℂ).mapMatrix Aᵀ k).symm
  simp only [Submodule.ne_bot_iff, mem_unobservableSubmodule_iff, hB, hpow]
  constructor
  · rintro ⟨w, hw, hw_ne⟩
    obtain ⟨i, hi⟩ : ∃ i : n, w i ≠ 0 := Function.ne_iff.mp hw_ne
    have hre_im : (w i).re ≠ 0 ∨ (w i).im ≠ 0 := by
      by_contra! h0; exact hi (Complex.ext h0.1 h0.2)
    rcases hre_im with hre | him
    · refine ⟨fun l ↦ (w l).re, fun k ↦ funext fun j ↦ ?_, fun h0 ↦ hre (congrFun h0 i)⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
        congrArg Complex.re (congrFun (hw k) j)
    · refine ⟨fun l ↦ (w l).im, fun k ↦ funext fun j ↦ ?_, fun h0 ↦ him (congrFun h0 i)⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
        congrArg Complex.im (congrFun (hw k) j)
  · rintro ⟨y, hy, hy_ne⟩
    obtain ⟨i, hi⟩ : ∃ i : n, y i ≠ 0 := Function.ne_iff.mp hy_ne
    refine ⟨fun l ↦ algebraMap ℝ ℂ (y l), fun k ↦ funext fun j ↦ ?_, fun h0 ↦
      hi ((algebraMap ℝ ℂ).injective (congrFun h0 i))⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (algebraMap ℝ ℂ) (congrFun (hy k) j)

end PBHAndCertificates

/-! ### 4. Three-state diagonal examples: coinciding and mixed certificates -/

section Examples

/-- Three-state diagonal transition matrix $\mathrm{diag}(1, 2, 3)$ for the coinciding-certificate
example. -/
def coincidingExampleA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
/-- Definitional formula for `Matrix.coincidingExampleA`. -/
theorem coincidingExampleA_def :
    coincidingExampleA = Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) := rfl
/-- Entrywise evaluation of `Matrix.coincidingExampleA`. -/
@[simp, grind =] lemma coincidingExampleA_apply (i j : Fin 3) :
    coincidingExampleA i j = Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) i j := rfl

/-- Single-input actuation matrix $[1, 1, 0]^\top$ leaving the third mode unactuated in the
coinciding-certificate example. -/
def coincidingExampleB : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, 0] i
/-- Definitional formula for `Matrix.coincidingExampleB`. -/
theorem coincidingExampleB_def :
    coincidingExampleB = Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ (![1, 1, 0] : Fin 3 → ℝ) i := rfl
/-- Entrywise evaluation of `Matrix.coincidingExampleB`. -/
@[simp, grind =] lemma coincidingExampleB_apply (i : Fin 3) (j : Fin 1) :
    coincidingExampleB i j = (![1, 1, 0] : Fin 3 → ℝ) i := rfl

/-- Target displacement $\Delta x = [1, 1, 1]^\top$ for the coinciding-certificate example. -/
def coincidingExampleDeltaX : Fin 3 → ℝ := ![1, 1, 1]
/-- Definitional formula for `Matrix.coincidingExampleDeltaX`. -/
theorem coincidingExampleDeltaX_def : coincidingExampleDeltaX = (![1, 1, 1] : Fin 3 → ℝ) := rfl
/-- Coordinate evaluation of `Matrix.coincidingExampleDeltaX`. -/
@[simp, grind =] lemma coincidingExampleDeltaX_apply (i : Fin 3) :
    coincidingExampleDeltaX i = (![1, 1, 1] : Fin 3 → ℝ) i := rfl

/-- Unique unit infeasibility certificate and PBH eigenvector $y = [0, 0, 1]^\top$ for the
coinciding-certificate example. -/
def coincidingExampleCert : Fin 3 → ℝ := ![0, 0, 1]
/-- Definitional formula for `Matrix.coincidingExampleCert`. -/
theorem coincidingExampleCert_def : coincidingExampleCert = (![0, 0, 1] : Fin 3 → ℝ) := rfl
/-- Coordinate evaluation of `Matrix.coincidingExampleCert`. -/
@[simp, grind =] lemma coincidingExampleCert_apply (i : Fin 3) :
    coincidingExampleCert i = (![0, 0, 1] : Fin 3 → ℝ) i := rfl

private lemma coincidingExampleA_pow_mul_B (k : ℕ) (i : Fin 3) (j : Fin 1) :
    (coincidingExampleA ^ k * coincidingExampleB) i j =
      ((![1, 2, 3] : Fin 3 → ℝ) i) ^ k * (![1, 1, 0] : Fin 3 → ℝ) i := by
  rw [coincidingExampleA_def, Matrix.diagonal_pow, coincidingExampleB_def]
  simp [Matrix.diagonal_mul]

private lemma coincidingExampleA_transpose_mulVec (w : Fin 3 → ℝ) (i : Fin 3) :
    (coincidingExampleAᵀ *ᵥ w) i = (![1, 2, 3] : Fin 3 → ℝ) i * w i := by
  fin_cases i <;> simp [coincidingExampleA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Complete verification of the three-state coinciding-certificate example: the third row of
$\boldsymbol{\mathcal{C}}_3$ vanishes, $w_3 = [0, 0, 1]^\top$ is a PBH uncontrollable eigenvector
at the unique uncontrollable mode $\lambda = 3$, $\ker(\boldsymbol{\mathcal{C}}_3^\top)$ is spanned
by $[0, 0, 1]^\top$, and $[0, 0, 1]^\top$ is an infeasibility certificate for
$\Delta x = [1, 1, 1]^\top$ with pairing $1$. -/
theorem coincidingExample_properties :
    (∀ p : Fin 3 × Fin 1,
      horizonControllabilityMatrix coincidingExampleA coincidingExampleB 3 2 p = 0) ∧
    IsPBHUncontrollableVec coincidingExampleA coincidingExampleB 3 coincidingExampleCert ∧
    (∀ lam : ℝ, IsPBHUncontrollableMode coincidingExampleA coincidingExampleB lam ↔ lam = 3) ∧
    LinearMap.ker
      (horizonControllabilityMatrix coincidingExampleA coincidingExampleB 3)ᵀ.mulVecLin =
      (ℝ ∙ coincidingExampleCert) ∧
    (IsInfeasibilityCertificate coincidingExampleA coincidingExampleB 3 coincidingExampleDeltaX
      coincidingExampleCert ∧ coincidingExampleCert ⬝ᵥ coincidingExampleDeltaX = 1) := by
  have hrow : ∀ p : Fin 3 × Fin 1,
      horizonControllabilityMatrix coincidingExampleA coincidingExampleB 3 2 p = 0 := fun p ↦ by
    rw [horizonControllabilityMatrix_apply, coincidingExampleA_pow_mul_B]; simp
  have hvec :
      IsPBHUncontrollableVec coincidingExampleA coincidingExampleB 3 coincidingExampleCert := by
    refine ⟨fun h ↦ by simpa using congrFun h 2, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [coincidingExampleA_transpose_mulVec]
    · ext j; fin_cases j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmode : ∀ lam : ℝ,
      IsPBHUncontrollableMode coincidingExampleA coincidingExampleB lam ↔ lam = 3 := fun lam ↦ by
    refine ⟨fun ⟨w, hw_ne, hAw, hBw⟩ ↦ ?_, fun h ↦ h ▸ ⟨coincidingExampleCert, hvec⟩⟩
    have h0 : w 0 = lam * w 0 := by simpa [coincidingExampleA_transpose_mulVec] using congrFun hAw 0
    have h1 : 2 * w 1 = lam * w 1 := by
      simpa [coincidingExampleA_transpose_mulVec] using congrFun hAw 1
    have h2 : 3 * w 2 = lam * w 2 := by
      simpa [coincidingExampleA_transpose_mulVec] using congrFun hAw 2
    have hb : w 0 + w 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBw 0
    by_contra hlam
    have hw2 : w 2 = 0 :=
      (mul_eq_zero.mp (show (3 - lam) * w 2 = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hlam))
    have hw01 : w 0 = 0 ∧ w 1 = 0 := by
      by_cases hlam1 : lam = 1
      · subst hlam1; exact ⟨by linarith, by linarith⟩
      · have hw0 : w 0 = 0 :=
          (mul_eq_zero.mp (show (1 - lam) * w 0 = 0 by linarith)).resolve_left
            (sub_ne_zero.mpr (Ne.symm hlam1))
        exact ⟨hw0, by linarith⟩
    exact hw_ne (funext fun i ↦ by fin_cases i; exacts [hw01.1, hw01.2, hw2])
  have hcert_ker :
      (horizonControllabilityMatrix coincidingExampleA coincidingExampleB 3)ᵀ *ᵥ
        coincidingExampleCert = 0 := by
    ext p; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow p
  have hker : LinearMap.ker
      (horizonControllabilityMatrix coincidingExampleA coincidingExampleB 3)ᵀ.mulVecLin =
      (ℝ ∙ coincidingExampleCert) := by
    ext y; rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun hy ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by rw [mulVec_smul, hcert_ker, smul_zero]⟩
    have hk0 : y 0 + y 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coincidingExampleA_pow_mul_B] using
        congrFun hy (0, 0)
    have hk1 : y 0 + 2 * y 1 = 0 := by
      have h1 := coincidingExampleA_pow_mul_B 1; simp only [pow_one] at h1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1] using congrFun hy (1, 0)
    exact ⟨y 2, funext fun i ↦ by fin_cases i <;> simp <;> linarith⟩
  have hdot : coincidingExampleCert ⬝ᵥ coincidingExampleDeltaX = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  exact ⟨hrow, hvec, hmode, hker, ⟨⟨hcert_ker, by linarith⟩, hdot⟩⟩

/-- Three-state diagonal transition matrix $\mathrm{diag}(1, 2, 3)$ for the mixed-certificate
example. -/
def mixedExampleA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
/-- Definitional formula for `Matrix.mixedExampleA`. -/
theorem mixedExampleA_def : mixedExampleA = Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) := rfl
/-- Entrywise evaluation of `Matrix.mixedExampleA`. -/
@[simp, grind =] lemma mixedExampleA_apply (i j : Fin 3) :
    mixedExampleA i j = Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) i j := rfl

/-- Single-input actuation matrix $[1, 0, 0]^\top$ actuating only the first mode in the
mixed-certificate example. -/
def mixedExampleB : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0, 0] i
/-- Definitional formula for `Matrix.mixedExampleB`. -/
theorem mixedExampleB_def :
    mixedExampleB = Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ (![1, 0, 0] : Fin 3 → ℝ) i := rfl
/-- Entrywise evaluation of `Matrix.mixedExampleB`. -/
@[simp, grind =] lemma mixedExampleB_apply (i : Fin 3) (j : Fin 1) :
    mixedExampleB i j = (![1, 0, 0] : Fin 3 → ℝ) i := rfl

/-- Target displacement $\Delta x = [0, 1, 1]^\top$ exciting both uncontrollable modes in the
mixed-certificate example. -/
def mixedExampleDeltaX : Fin 3 → ℝ := ![0, 1, 1]
/-- Definitional formula for `Matrix.mixedExampleDeltaX`. -/
theorem mixedExampleDeltaX_def : mixedExampleDeltaX = (![0, 1, 1] : Fin 3 → ℝ) := rfl
/-- Coordinate evaluation of `Matrix.mixedExampleDeltaX`. -/
@[simp, grind =] lemma mixedExampleDeltaX_apply (i : Fin 3) :
    mixedExampleDeltaX i = (![0, 1, 1] : Fin 3 → ℝ) i := rfl

/-- Mixed infeasibility certificate $y = [0, 1, 1]^\top = e_2 + e_3$ combining two distinct
uncontrollable modes. -/
def mixedExampleCert : Fin 3 → ℝ := ![0, 1, 1]
/-- Definitional formula for `Matrix.mixedExampleCert`. -/
theorem mixedExampleCert_def : mixedExampleCert = (![0, 1, 1] : Fin 3 → ℝ) := rfl
/-- Coordinate evaluation of `Matrix.mixedExampleCert`. -/
@[simp, grind =] lemma mixedExampleCert_apply (i : Fin 3) :
    mixedExampleCert i = (![0, 1, 1] : Fin 3 → ℝ) i := rfl

private lemma mixedExampleA_pow_mul_B (k : ℕ) (i : Fin 3) (j : Fin 1) :
    (mixedExampleA ^ k * mixedExampleB) i j =
      ((![1, 2, 3] : Fin 3 → ℝ) i) ^ k * (![1, 0, 0] : Fin 3 → ℝ) i := by
  rw [mixedExampleA_def, Matrix.diagonal_pow, mixedExampleB_def]; simp [Matrix.diagonal_mul]

private lemma mixedExampleA_transpose_mulVec (w : Fin 3 → ℝ) (i : Fin 3) :
    (mixedExampleAᵀ *ᵥ w) i = (![1, 2, 3] : Fin 3 → ℝ) i * w i := by
  fin_cases i <;> simp [mixedExampleA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mixedExample_transpose_mulVec_eq_zero_iff (y : Fin 3 → ℝ) :
    (horizonControllabilityMatrix mixedExampleA mixedExampleB 3)ᵀ *ᵥ y = 0 ↔ y 0 = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mixedExampleA_pow_mul_B] using
      congrFun hy (0, 0)
  · ext p; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mixedExampleA_pow_mul_B, hy0]

private lemma mixedExample_isPBHUncontrollableVec_single {i : Fin 3} (hi : i ≠ 0) :
    IsPBHUncontrollableVec mixedExampleA mixedExampleB ((![1, 2, 3] : Fin 3 → ℝ) i)
      (Pi.single i 1) := by
  refine ⟨fun h ↦ by simpa using congrFun h i, ?_, ?_⟩
  · ext k; rw [mixedExampleA_transpose_mulVec]; fin_cases i <;> fin_cases k <;> simp_all
  · ext j; fin_cases j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hi.symm]

/-- Complete verification of the three-state mixed-certificate example: the PBH uncontrollable
modes are $\lambda \in \{2, 3\}$, $\ker(\boldsymbol{\mathcal{C}}_3^\top) =
\mathrm{span}\{e_2, e_3\}$, $y = [0, 1, 1]^\top = e_2 + e_3$ is a valid infeasibility certificate
that is not an eigenvector of $A^\top$, and $e_2, e_3$ are also valid certificates (demonstrating
non-uniqueness). -/
theorem mixedExample_properties :
    (∀ lam : ℝ,
      IsPBHUncontrollableMode mixedExampleA mixedExampleB lam ↔ lam = 2 ∨ lam = 3) ∧
    LinearMap.ker (horizonControllabilityMatrix mixedExampleA mixedExampleB 3)ᵀ.mulVecLin =
      Submodule.span ℝ {Pi.single 1 1, Pi.single 2 1} ∧
    IsInfeasibilityCertificate mixedExampleA mixedExampleB 3 mixedExampleDeltaX mixedExampleCert ∧
    mixedExampleCert = Pi.single 1 1 + Pi.single 2 1 ∧
    (∀ lam : ℝ, mixedExampleAᵀ *ᵥ mixedExampleCert ≠ lam • mixedExampleCert) ∧
    (IsInfeasibilityCertificate mixedExampleA mixedExampleB 3 mixedExampleDeltaX (Pi.single 1 1) ∧
      IsInfeasibilityCertificate mixedExampleA mixedExampleB 3 mixedExampleDeltaX
        (Pi.single 2 1)) := by
  have hmode : ∀ lam : ℝ,
      IsPBHUncontrollableMode mixedExampleA mixedExampleB lam ↔ lam = 2 ∨ lam = 3 := fun lam ↦ by
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨w, hw_ne, hAw, hBw⟩
      have hw0 : w 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBw 0
      have h1 : 2 * w 1 = lam * w 1 := by
        simpa [mixedExampleA_transpose_mulVec] using congrFun hAw 1
      have h2 : 3 * w 2 = lam * w 2 := by
        simpa [mixedExampleA_transpose_mulVec] using congrFun hAw 2
      by_contra! hlam
      have hw1 : w 1 = 0 :=
        (mul_eq_zero.mp (show (2 - lam) * w 1 = 0 by linarith)).resolve_left
          (sub_ne_zero.mpr (Ne.symm hlam.1))
      have hw2 : w 2 = 0 :=
        (mul_eq_zero.mp (show (3 - lam) * w 2 = 0 by linarith)).resolve_left
          (sub_ne_zero.mpr (Ne.symm hlam.2))
      exact hw_ne (funext fun i ↦ by fin_cases i; exacts [hw0, hw1, hw2])
    · rcases h with rfl | rfl
      · exact ⟨Pi.single 1 1, mixedExample_isPBHUncontrollableVec_single (by decide)⟩
      · exact ⟨Pi.single 2 1, mixedExample_isPBHUncontrollableVec_single (by decide)⟩
  have hker : LinearMap.ker
      (horizonControllabilityMatrix mixedExampleA mixedExampleB 3)ᵀ.mulVecLin =
      Submodule.span ℝ {Pi.single 1 1, Pi.single 2 1} := by
    ext y; rw [LinearMap.mem_ker, mulVecLin_apply, mixedExample_transpose_mulVec_eq_zero_iff]
    refine ⟨fun hy0 ↦ ?_, fun hy ↦ Submodule.span_induction (p := fun (v : Fin 3 → ℝ) _ ↦ v 0 = 0)
      (fun v hv ↦ by rcases hv with rfl | rfl <;> simp) rfl
      (fun _ _ _ _ h1 h2 ↦ by rw [Pi.add_apply, h1, h2, add_zero])
      (fun c _ _ hv ↦ by rw [Pi.smul_apply, hv, smul_zero]) hy⟩
    rw [show y = y 1 • Pi.single 1 (1 : ℝ) + y 2 • Pi.single 2 (1 : ℝ) from
      funext fun i ↦ by fin_cases i <;> simp [hy0]]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hcert_iff : ∀ y : Fin 3 → ℝ,
      IsInfeasibilityCertificate mixedExampleA mixedExampleB 3 mixedExampleDeltaX y ↔
        y 0 = 0 ∧ y 1 + y 2 ≠ 0 := fun y ↦ by
    rw [isInfeasibilityCertificate_iff, mixedExample_transpose_mulVec_eq_zero_iff]
    simp [dotProduct, Fin.sum_univ_three]
  have hnot_eig : ∀ lam : ℝ, mixedExampleAᵀ *ᵥ mixedExampleCert ≠ lam • mixedExampleCert := by
    intro lam h
    have h1 : (2 : ℝ) = lam := by simpa [mixedExampleA_transpose_mulVec] using congrFun h 1
    have h2 : (3 : ℝ) = lam := by simpa [mixedExampleA_transpose_mulVec] using congrFun h 2
    linarith
  exact ⟨hmode, hker, (hcert_iff _).mpr (by norm_num),
    funext fun i ↦ by fin_cases i <;> simp, hnot_eig,
    (hcert_iff _).mpr (by simp), (hcert_iff _).mpr (by simp)⟩

end Examples

end Papers.arxiv_2606_15181
