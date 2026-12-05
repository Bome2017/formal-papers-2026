module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Borie, Fabian Bastin, Stéphane
   Dellacherie, "An augmented Lagrangian algorithm for constrained nonlinear least-squares",
   arXiv:2607.11239, https://arxiv.org/abs/2607.11239. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11239.Defs
public import Papers.arxiv_2607_11239.Framework

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tangent-Space Multipliers, Assumptions 8–9, and Local Lipschitz Regularity

Formalization of Assumptions 8–9 and the least-squares Lagrange multiplier map (Eq. 45) for
Section 3.2 of Pierre Borie, Fabian Bastin, and Stéphane Dellacherie, "An augmented Lagrangian
algorithm for constrained nonlinear least-squares" (`arXiv:2607.11239`). All proofs use only
standard Lean axioms.

## Main declarations

- `IteratesDomainBounded`: Assumption 8 and convergent-subsequence extraction.
- `Papers.arxiv_2607_11239.tangentOrthonormalMatrix`: orthonormal basis matrix `N_*` of `T(x_*)`.
- `CQNullSpaceJacobian`: Assumption 9 and equivalence with `IsFullRowRank (C(x_*) N_*)`.
- `Papers.arxiv_2607_11239.rightPseudoinv`, `Papers.arxiv_2607_11239.leastSquaresMult`:
  right pseudoinverse and least-squares multiplier map (Eq. 45).
- `Papers.arxiv_2607_11239.contDiffAt_leastSquaresMult`,
  `Papers.arxiv_2607_11239.exists_lipschitz_leastSquaresMult`: Conn–Gould–Toint (1996b)
  Lemma 2.1 smoothness and local Lipschitz regularity of `λ(x)`.

## Source correspondence

- `main.tex`: `\label{assumption:iterates_domain_bounded}`, `\label{eq:least-squares_mult}`.
-/

public section

open Filter Matrix Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2607_11239

/-! ### 1. Assumptions 8–9 and Orthonormal Tangent-Space Basis `N_*` -/

section AssumptionsAndBasis

/-- **Assumption 8**: the sequence of iterates
lies within a closed bounded subset of `ℝ^n`. -/
def IteratesDomainBounded {n : ℕ} (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ D : Set (EuclideanSpace ℝ (Fin n)), IsClosed D ∧ Bornology.IsBounded D ∧ ∀ K, xSeq K ∈ D

lemma iteratesDomainBounded_def {n : ℕ} (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IteratesDomainBounded xSeq =
      (∃ D : Set (EuclideanSpace ℝ (Fin n)), IsClosed D ∧ Bornology.IsBounded D ∧
        ∀ K, xSeq K ∈ D) := by
  unfold IteratesDomainBounded; rfl

@[simp]
lemma iteratesDomainBounded_iff {n : ℕ} (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IteratesDomainBounded xSeq ↔
      ∃ D : Set (EuclideanSpace ℝ (Fin n)), IsClosed D ∧ Bornology.IsBounded D ∧
        ∀ K, xSeq K ∈ D := by
  rw [iteratesDomainBounded_def]

/-- Under Assumption 8, `xSeq` admits a convergent subsequence indexed by an infinite set
`KSet ⊆ ℕ` whose limit lies in the enclosing closed bounded domain. -/
theorem IteratesDomainBounded.exists_convergent_subseq {n : ℕ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hbdd : IteratesDomainBounded xSeq) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), ∃ KSet : Set ℕ,
      KSet.Infinite ∧ Tendsto xSeq (atTop ⊓ 𝓟 KSet) (𝓝 xStar) := by
  obtain ⟨D, hclosed, hD_bdd, hmem⟩ := (iteratesDomainBounded_iff xSeq).mp hbdd
  have hcomp : IsCompact D := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hD_bdd⟩
  obtain ⟨xStar, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  refine ⟨xStar, Set.range φ, Set.infinite_range_of_injective hφ.injective, ?_⟩
  have hfilter : atTop ⊓ 𝓟 (Set.range φ) = Filter.map φ atTop := by
    apply le_antisymm
    · intro U hU
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hU
      obtain ⟨N, hN⟩ := hU
      rw [Filter.mem_inf_principal]
      refine Filter.mem_of_superset (Filter.mem_atTop (φ N)) fun k hk hkr ↦ ?_
      obtain ⟨m, rfl⟩ := hkr
      exact hN m (hφ.le_iff_le.mp hk)
    · refine le_inf hφ.tendsto_atTop ?_
      rw [Filter.le_principal_iff, Filter.mem_map]
      exact Filter.Eventually.of_forall fun m ↦ ⟨m, rfl⟩
  rw [hfilter]
  exact hlim

/-- Orthonormal matrix `N_*` whose columns form an orthonormal basis of `T(x_*)`. -/
noncomputable def tangentOrthonormalMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (xStar : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin (Module.finrank ℝ (tangentSubspace A l u xStar))) ℝ :=
  Matrix.of fun i j ↦
    ((stdOrthonormalBasis ℝ (tangentSubspace A l u xStar) j :
      tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n)) i

lemma tangentOrthonormalMatrix_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (xStar : EuclideanSpace ℝ (Fin n)) :
    tangentOrthonormalMatrix A l u xStar = Matrix.of (fun i j ↦
      ((stdOrthonormalBasis ℝ (tangentSubspace A l u xStar) j :
        tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n)) i) := by
  unfold tangentOrthonormalMatrix; rfl

@[simp]
lemma tangentOrthonormalMatrix_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (xStar : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin (Module.finrank ℝ (tangentSubspace A l u xStar))) :
    tangentOrthonormalMatrix A l u xStar i j =
      ((stdOrthonormalBasis ℝ (tangentSubspace A l u xStar) j :
        tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n)) i := by
  rw [tangentOrthonormalMatrix_def]; rfl

/-- The columns of `N_*` are orthonormal: `N_*ᵀ * N_* = 1`. -/
theorem transpose_mul_tangentOrthonormalMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (xStar : EuclideanSpace ℝ (Fin n)) :
    (tangentOrthonormalMatrix A l u xStar)ᵀ * tangentOrthonormalMatrix A l u xStar = 1 := by
  let b := stdOrthonormalBasis ℝ (tangentSubspace A l u xStar)
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ i : Fin n,
      (tangentOrthonormalMatrix A l u xStar)ᵀ j₁ i *
        tangentOrthonormalMatrix A l u xStar i j₂ = ⟪b j₁, b j₂⟫_ℝ := by
    change ∑ i : Fin n, ((b j₁ : tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n)) i *
        ((b j₂ : tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n)) i =
      ⟪((b j₁ : tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n)),
        ((b j₂ : tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n))⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal j₁ j₂]

/-- Helper: `N_*ᵀ *ᵥ v` records the inner products of `v` with the orthonormal basis of `T(x_*)`. -/
private lemma transpose_tangentOrthonormalMatrix_mulVec_apply {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal) (xStar v : EuclideanSpace ℝ (Fin n))
    (j : Fin (Module.finrank ℝ (tangentSubspace A l u xStar))) :
    ((tangentOrthonormalMatrix A l u xStar)ᵀ *ᵥ v.ofLp) j =
      ⟪((stdOrthonormalBasis ℝ (tangentSubspace A l u xStar) j :
        tangentSubspace A l u xStar) : EuclideanSpace ℝ (Fin n)), v⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, tangentOrthonormalMatrix_apply, mul_comm]

/-- `N_* * N_*ᵀ` represents the orthogonal projection onto `T(x_*)`. -/
theorem tangentOrthonormalMatrix_mul_transpose_toEuclideanLin {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal) (xStar : EuclideanSpace ℝ (Fin n)) :
    (tangentOrthonormalMatrix A l u xStar *
        (tangentOrthonormalMatrix A l u xStar)ᵀ).toEuclideanLin =
      (tangentSubspace A l u xStar).starProjection.toLinearMap := by
  let T := tangentSubspace A l u xStar
  let b := stdOrthonormalBasis ℝ T
  refine LinearMap.ext fun v ↦ ?_
  have hsum : (tangentOrthonormalMatrix A l u xStar *
        (tangentOrthonormalMatrix A l u xStar)ᵀ).toEuclideanLin v =
      ∑ j, ⟪((b j : T) : EuclideanSpace ℝ (Fin n)), v⟫_ℝ •
        ((b j : T) : EuclideanSpace ℝ (Fin n)) := by
    apply WithLp.ofLp_injective 2
    ext i
    change ((tangentOrthonormalMatrix A l u xStar *
        (tangentOrthonormalMatrix A l u xStar)ᵀ) *ᵥ v.ofLp) i = _
    rw [← mulVec_mulVec, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      transpose_tangentOrthonormalMatrix_mulVec_apply, tangentOrthonormalMatrix_apply, mul_comm]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [hsum]
    exact Submodule.sum_mem T fun j _ ↦ Submodule.smul_mem T _ (b j).2
  · have hw_rep : w = ∑ k, ⟪b k, (⟨w, hw⟩ : T)⟫_ℝ • ((b k : T) : EuclideanSpace ℝ (Fin n)) := by
      have h := (b.sum_repr' (⟨w, hw⟩ : T)).symm
      simpa using congrArg Subtype.val h
    rw [hw_rep, inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right, hsum, inner_sub_left, sum_inner]
    have hprojk : ∑ j, ⟪⟪((b j : T) : EuclideanSpace ℝ (Fin n)), v⟫_ℝ •
        ((b j : T) : EuclideanSpace ℝ (Fin n)), ((b k : T) : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        ⟪v, ((b k : T) : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      rw [Finset.sum_eq_single k]
      · rw [real_inner_smul_left]
        have hkk : ⟪((b k : T) : EuclideanSpace ℝ (Fin n)),
            ((b k : T) : EuclideanSpace ℝ (Fin n))⟫_ℝ = 1 := by
          change ⟪b k, b k⟫_ℝ = 1
          rw [orthonormal_iff_ite.mp b.orthonormal k k]
          simp
        rw [hkk, mul_one, real_inner_comm]
      · intro j _ hjk
        rw [real_inner_smul_left]
        have hjk0 : ⟪((b j : T) : EuclideanSpace ℝ (Fin n)),
            ((b k : T) : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
          change ⟪b j, b k⟫_ℝ = 0
          rw [orthonormal_iff_ite.mp b.orthonormal j k]
          simp [hjk]
        rw [hjk0, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hprojk, sub_self, mul_zero]

/-- Isometry identity `‖N_*ᵀ *ᵥ v‖ = ‖P_{T(x_*)} v‖`. -/
theorem norm_transpose_tangentOrthonormalMatrix_mulVec {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal) (xStar v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 ((tangentOrthonormalMatrix A l u xStar)ᵀ *ᵥ v.ofLp)‖ =
      ‖(tangentSubspace A l u xStar).starProjection v‖ := by
  let N := tangentOrthonormalMatrix A l u xStar
  have hsq : ‖WithLp.toLp 2 (Nᵀ *ᵥ v.ofLp)‖ ^ 2 =
      ‖(tangentSubspace A l u xStar).starProjection v‖ ^ 2 := by
    have hp : (tangentSubspace A l u xStar).starProjection v = (N * Nᵀ).toEuclideanLin v :=
      (LinearMap.congr_fun
        (tangentOrthonormalMatrix_mul_transpose_toEuclideanLin A l u xStar) v).symm
    rw [hp, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change (Nᵀ *ᵥ v.ofLp) ⬝ᵥ (Nᵀ *ᵥ v.ofLp) =
      ((N * Nᵀ) *ᵥ v.ofLp) ⬝ᵥ ((N * Nᵀ) *ᵥ v.ofLp)
    have hNtN : Nᵀ * N = 1 := transpose_mul_tangentOrthonormalMatrix A l u xStar
    calc (Nᵀ *ᵥ v.ofLp) ⬝ᵥ (Nᵀ *ᵥ v.ofLp)
        = (Nᵀ *ᵥ v.ofLp) ⬝ᵥ ((Nᵀ * N) *ᵥ (Nᵀ *ᵥ v.ofLp)) := by rw [hNtN, one_mulVec]
      _ = (Nᵀ *ᵥ v.ofLp) ⬝ᵥ (Nᵀ *ᵥ ((N * Nᵀ) *ᵥ v.ofLp)) := by
          rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = (N *ᵥ (Nᵀ *ᵥ v.ofLp)) ⬝ᵥ ((N * Nᵀ) *ᵥ v.ofLp) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = ((N * Nᵀ) *ᵥ v.ofLp) ⬝ᵥ ((N * Nᵀ) *ᵥ v.ofLp) := by rw [mulVec_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Assumption 9**: the reduced constraint Jacobian
`C(x_*) N_*` has rank at least `n_c`. -/
def CQNullSpaceJacobian {n nC m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  nC ≤ (jacobianMatrix c xStar * tangentOrthonormalMatrix A l u xStar).rank

lemma cqNullSpaceJacobian_def {n nC m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    CQNullSpaceJacobian c A l u xStar =
      (nC ≤ (jacobianMatrix c xStar * tangentOrthonormalMatrix A l u xStar).rank) := by
  unfold CQNullSpaceJacobian; rfl

@[simp]
lemma cqNullSpaceJacobian_iff {n nC m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    CQNullSpaceJacobian c A l u xStar ↔
      nC ≤ (jacobianMatrix c xStar * tangentOrthonormalMatrix A l u xStar).rank := by
  rw [cqNullSpaceJacobian_def]

/-- Rank criterion for full row rank of a real matrix `M ∈ ℝ^{nC × p}`. -/
private lemma le_rank_iff_isFullRowRank {nC p : ℕ} (M : Matrix (Fin nC) (Fin p) ℝ) :
    nC ≤ M.rank ↔ IsFullRowRank M := by
  have hsum : Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = nC := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have hrank : M.rank = Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) := by
    rw [← Matrix.rank_transpose]; rfl
  rw [hrank, isFullRowRank_iff]
  constructor
  · intro hle
    have hker0 : Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
    have hker_bot : LinearMap.ker Mᵀ.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp hker_bot
  · intro hinj
    have hker_bot : LinearMap.ker Mᵀ.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hker0 : Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = 0 := by
      rw [hker_bot, finrank_bot]
    omega

/-- Assumption 9 is equivalent to `IsFullRowRank (C(x_*) N_*)`. -/
theorem cqNullSpaceJacobian_iff_isFullRowRank {n nC m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    CQNullSpaceJacobian c A l u xStar ↔
      IsFullRowRank (jacobianMatrix c xStar * tangentOrthonormalMatrix A l u xStar) := by
  rw [cqNullSpaceJacobian_iff, le_rank_iff_isFullRowRank]

end AssumptionsAndBasis

/-! ### 2. Least-Squares Multipliers (Eq. 45) and Local Lipschitz Regularity -/

section LeastSquaresMultipliers

/-- Right pseudoinverse `M† = Mᵀ (M Mᵀ)⁻¹` for a matrix `M ∈ ℝ^{nC × p}`. -/
noncomputable def rightPseudoinv {nC p : ℕ} (M : Matrix (Fin nC) (Fin p) ℝ) :
    Matrix (Fin p) (Fin nC) ℝ :=
  Mᵀ * (M * Mᵀ)⁻¹

lemma rightPseudoinv_def {nC p : ℕ} (M : Matrix (Fin nC) (Fin p) ℝ) :
    rightPseudoinv M = Mᵀ * (M * Mᵀ)⁻¹ := by
  unfold rightPseudoinv; rfl

/-- When `M * Mᵀ` is a unit, `(M†)ᵀ * Mᵀ = 1`. -/
theorem rightPseudoinv_transpose_mul_transpose_of_isUnit {nC p : ℕ}
    {M : Matrix (Fin nC) (Fin p) ℝ} (hu : IsUnit (M * Mᵀ)) :
    (rightPseudoinv M)ᵀ * Mᵀ = 1 := by
  rw [rightPseudoinv_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (M * Mᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- When `IsFullRowRank M`, `(M†)ᵀ * Mᵀ = 1`. -/
theorem rightPseudoinv_transpose_mul_transpose {nC p : ℕ} {M : Matrix (Fin nC) (Fin p) ℝ}
    (hM : IsFullRowRank M) :
    (rightPseudoinv M)ᵀ * Mᵀ = 1 :=
  rightPseudoinv_transpose_mul_transpose_of_isUnit
    (Optimization.isUnit_mul_transpose_of_injective hM)

/-- Least-squares Lagrange multipliers `λ(x) = -((C(x) N_*)†)ᵀ N_*ᵀ ∇f(x)`. -/
noncomputable def leastSquaresMult {n nR nC p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (NStar : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin nC) :=
  -WithLp.toLp 2 ((rightPseudoinv (jacobianMatrix c x * NStar))ᵀ *ᵥ
    (NStarᵀ *ᵥ (gradient (lsObj r) x).ofLp))

lemma leastSquaresMult_def {n nR nC p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (NStar : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresMult r c NStar x =
      -WithLp.toLp 2 ((rightPseudoinv (jacobianMatrix c x * NStar))ᵀ *ᵥ
        (NStarᵀ *ᵥ (gradient (lsObj r) x).ofLp)) := by
  unfold leastSquaresMult; rfl

/-- Each entry of `jacobianMatrix f` is `C¹` at `x` when `f` is `C²`. -/
lemma contDiffAt_jacobianMatrix_entry {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) (j : Fin n) :
    ContDiffAt ℝ 1 (fun z ↦ jacobianMatrix f z i j) x := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := 1) le_rfl)
  let evalCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace.single j (1 : ℝ)))
  have heq : (fun z ↦ jacobianMatrix f z i j) = fun z ↦ evalCLM (fderiv ℝ f z) := by
    ext z; simp [evalCLM]
  rw [heq]
  exact evalCLM.contDiff.contDiffAt.comp x hfd

/-- Helper: the determinant of a matrix-valued map with `C¹` entries is `C¹`. -/
private lemma contDiffAt_det_of_entries {n k : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin k) (Fin k) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun z ↦ G z i j) x) :
    ContDiffAt ℝ 1 (fun z ↦ (G z).det) x := by
  have heq : (fun z ↦ (G z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, G z (σ i) i := by
    ext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ ↦ hG (σ i) i

/-- Helper: each entry of the adjugate of a matrix-valued map with `C¹` entries is `C¹`. -/
private lemma contDiffAt_adjugate_of_entries {n k : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin k) (Fin k) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun z ↦ G z i j) x) (i j : Fin k) :
    ContDiffAt ℝ 1 (fun z ↦ (G z).adjugate i j) x := by
  classical
  have heq : (fun z ↦ (G z).adjugate i j) =
      fun z ↦ ((G z).updateRow j ((Pi.single i 1 : Fin k → ℝ))).det := by
    ext z; rw [Matrix.adjugate_apply]
  rw [heq]
  refine contDiffAt_det_of_entries fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    simpa [Matrix.updateRow_self] using
      (contDiffAt_const (c := ((Pi.single i (1 : ℝ) : Fin k → ℝ) b)))
  · simpa [Matrix.updateRow_ne ha] using hG a b

/-- Helper: each entry of `(G z)⁻¹` is `C¹` at `x` whenever `G z` has `C¹` entries and
`IsUnit (G x)`. -/
private lemma contDiffAt_inv_of_entries {n k : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin k) (Fin k) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun z ↦ G z i j) x) (hu : IsUnit (G x)) (i j : Fin k) :
    ContDiffAt ℝ 1 (fun z ↦ (G z)⁻¹ i j) x := by
  have hdet_ne : (G x).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have heq : (fun z ↦ (G z)⁻¹ i j) = fun z ↦ ((G z).det)⁻¹ * (G z).adjugate i j := by
    ext z; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiffAt_det_of_entries hG).inv hdet_ne).mul (contDiffAt_adjugate_of_entries hG i j)

/-- Each entry of `(rightPseudoinv (jacobianMatrix c z * NStar))ᵀ` is `C¹` at `xStar` when `c` is
`C²` and `C(x_*) N_*` has full row rank. -/
lemma contDiffAt_rightPseudoinv_transpose_entry {n nC p : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)}
    (hc : ContDiff ℝ 2 c) (NStar : Matrix (Fin n) (Fin p) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hfull : IsFullRowRank (jacobianMatrix c xStar * NStar)) (i : Fin nC) (j : Fin p) :
    ContDiffAt ℝ 1
      (fun z ↦ (rightPseudoinv (jacobianMatrix c z * NStar))ᵀ i j) xStar := by
  let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin nC) (Fin p) ℝ :=
    fun z ↦ jacobianMatrix c z * NStar
  have hM : ∀ a b, ContDiffAt ℝ 1 (fun z ↦ M z a b) xStar := fun a b ↦ by
    have heq : (fun z ↦ M z a b) = fun z ↦ ∑ k : Fin n, jacobianMatrix c z a k * NStar k b := by
      ext z; simp [M, Matrix.mul_apply]
    rw [heq]
    exact ContDiffAt.sum fun k _ ↦
      (contDiffAt_jacobianMatrix_entry hc xStar a k).mul contDiffAt_const
  have hG : ∀ a b, ContDiffAt ℝ 1 (fun z ↦ (M z * (M z)ᵀ) a b) xStar := fun a b ↦ by
    have heq : (fun z ↦ (M z * (M z)ᵀ) a b) = fun z ↦ ∑ k : Fin p, M z a k * M z b k := by
      ext z; simp [Matrix.mul_apply]
    rw [heq]
    exact ContDiffAt.sum fun k _ ↦ (hM a k).mul (hM b k)
  have hu : IsUnit (M xStar * (M xStar)ᵀ) := Optimization.isUnit_mul_transpose_of_injective hfull
  have heq : (fun z ↦ (rightPseudoinv (jacobianMatrix c z * NStar))ᵀ i j) =
      fun z ↦ ∑ k : Fin nC, (M z * (M z)ᵀ)⁻¹ k i * M z k j := by
    ext z
    simp [rightPseudoinv_def, M, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  rw [heq]
  exact ContDiffAt.sum fun k _ ↦ (contDiffAt_inv_of_entries hG hu k i).mul (hM k j)

/-- Each coordinate of `gradient (lsObj r)` is `C¹` at `x` when `r` is `C²`. -/
lemma contDiffAt_gradient_lsObj_coord {n nR : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR)}
    (hr : ContDiff ℝ 2 r) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ContDiffAt ℝ 1 (fun z ↦ gradient (lsObj r) z j) x := by
  have heq : (fun z ↦ gradient (lsObj r) z j) =
      fun z ↦ ∑ i : Fin nR, jacobianMatrix r z i j * r z i := by
    ext z
    rw [gradient_lsObj (hr.differentiable two_ne_zero z)]
    change ((jacobianMatrix r z)ᵀ *ᵥ (r z).ofLp) j = _
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  refine ContDiffAt.sum fun i _ ↦ (contDiffAt_jacobianMatrix_entry hr x i j).mul ?_
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin nR ↦ ℝ) i).contDiff.comp hr).contDiffAt.of_le
    (by norm_num)

/-- **CGT (1996b) Lemma 2.1**: under `ContDiff ℝ 2 r`, `ContDiff ℝ 2 c`, and full row rank of
`C(x_*) N_*`, the Gram matrix `(C(x) N_*)(C(x) N_*)ᵀ` is invertible in a neighborhood of `x_*` and
the least-squares multiplier map `λ(x)` is `C¹` at `x_*`. -/
theorem contDiffAt_leastSquaresMult {n nR nC p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR)}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)}
    (hr : ContDiff ℝ 2 r) (hc : ContDiff ℝ 2 c) (NStar : Matrix (Fin n) (Fin p) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hfull : IsFullRowRank (jacobianMatrix c xStar * NStar)) :
    (∀ᶠ x in 𝓝 xStar,
      IsUnit ((jacobianMatrix c x * NStar) * (jacobianMatrix c x * NStar)ᵀ)) ∧
      ContDiffAt ℝ 1 (leastSquaresMult r c NStar) xStar := by
  let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin nC) (Fin p) ℝ :=
    fun z ↦ jacobianMatrix c z * NStar
  have hM : ∀ a b, ContDiffAt ℝ 1 (fun z ↦ M z a b) xStar := fun a b ↦ by
    have heq : (fun z ↦ M z a b) = fun z ↦ ∑ k : Fin n, jacobianMatrix c z a k * NStar k b := by
      ext z; simp [M, Matrix.mul_apply]
    rw [heq]
    exact ContDiffAt.sum fun k _ ↦
      (contDiffAt_jacobianMatrix_entry hc xStar a k).mul contDiffAt_const
  have hG : ∀ a b, ContDiffAt ℝ 1 (fun z ↦ (M z * (M z)ᵀ) a b) xStar := fun a b ↦ by
    have heq : (fun z ↦ (M z * (M z)ᵀ) a b) = fun z ↦ ∑ k : Fin p, M z a k * M z b k := by
      ext z; simp [Matrix.mul_apply]
    rw [heq]
    exact ContDiffAt.sum fun k _ ↦ (hM a k).mul (hM b k)
  have huStar : IsUnit (M xStar * (M xStar)ᵀ) :=
    Optimization.isUnit_mul_transpose_of_injective hfull
  have hdet_ne : (M xStar * (M xStar)ᵀ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp huStar)
  have hdet_cont : ContinuousAt (fun z ↦ (M z * (M z)ᵀ).det) xStar :=
    (contDiffAt_det_of_entries hG).continuousAt
  have hev_unit : ∀ᶠ x in 𝓝 xStar, IsUnit (M x * (M x)ᵀ) := by
    filter_upwards [hdet_cont.eventually (isOpen_ne.mem_nhds hdet_ne)] with x hx
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
  refine ⟨hev_unit, ?_⟩
  let e : (Fin nC → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin nC) :=
    (WithLp.linearEquiv 2 ℝ (Fin nC → ℝ)).symm.toContinuousLinearEquiv
  have hcoord : ContDiffAt ℝ 1 (fun z i ↦ (leastSquaresMult r c NStar z) i) xStar := by
    rw [contDiffAt_pi]
    intro i
    have heq : (fun z ↦ leastSquaresMult r c NStar z i) =
        fun z ↦ -(∑ j : Fin p,
          (rightPseudoinv (jacobianMatrix c z * NStar))ᵀ i j *
            ∑ k : Fin n, NStar k j * gradient (lsObj r) z k) := by
      ext z
      rw [leastSquaresMult_def]
      change -(((rightPseudoinv (jacobianMatrix c z * NStar))ᵀ *ᵥ
        (NStarᵀ *ᵥ (gradient (lsObj r) z).ofLp)) i) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [heq]
    refine ContDiffAt.neg (ContDiffAt.sum fun j _ ↦ ?_)
    refine (contDiffAt_rightPseudoinv_transpose_entry hc NStar hfull i j).mul ?_
    exact ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (contDiffAt_gradient_lsObj_coord hr xStar k)
  have hcomp : leastSquaresMult r c NStar = fun z ↦ e (fun i ↦ leastSquaresMult r c NStar z i) := by
    ext z i; rfl
  rw [hcomp]
  exact e.contDiff.contDiffAt.comp xStar hcoord

/-- Local Lipschitz bound for `leastSquaresMult` on a closed ball around `x_*`. -/
theorem exists_lipschitz_leastSquaresMult {n nR nC p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR)}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)}
    (hr : ContDiff ℝ 2 r) (hc : ContDiff ℝ 2 c) (NStar : Matrix (Fin n) (Fin p) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hfull : IsFullRowRank (jacobianMatrix c xStar * NStar)) :
    ∃ δ > 0, ∃ L > 0, ∀ x ∈ Metric.closedBall xStar δ,
      ‖leastSquaresMult r c NStar x - leastSquaresMult r c NStar xStar‖ ≤ L * ‖x - xStar‖ := by
  let g := leastSquaresMult r c NStar
  have hg : ContDiffAt ℝ 1 g xStar := (contDiffAt_leastSquaresMult hr hc NStar hfull).2
  have hdiff_ev : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
  have hfd_cont : ContinuousAt (fderiv ℝ g) xStar :=
    (hg.fderiv_right (m := 0) le_rfl).continuousAt
  let L : ℝ := ‖fderiv ℝ g xStar‖ + 1
  have hL_pos : 0 < L := by positivity
  have hbd_ev : ∀ᶠ z in 𝓝 xStar, ‖fderiv ℝ g z‖ ≤ L := by
    have hlt : ‖fderiv ℝ g xStar‖ < L := lt_add_one _
    exact (hfd_cont.norm.eventually (gt_mem_nhds hlt)).mono fun _ hz ↦ hz.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff_ev.and hbd_ev)
  refine ⟨ε / 2, half_pos hε, L, hL_pos, fun x hx ↦ ?_⟩
  have hsub : Metric.closedBall xStar (ε / 2) ⊆ Metric.ball xStar ε :=
    Metric.closedBall_subset_ball (half_lt_self hε)
  have hbound : ∀ z ∈ Metric.closedBall xStar (ε / 2), ‖fderiv ℝ g z‖ ≤ L := fun z hz ↦
    (hball (hsub hz)).2
  exact (convex_closedBall xStar (ε / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hball (hsub hz)).1) hbound (Metric.mem_closedBall_self (half_pos hε).le) hx

end LeastSquaresMultipliers

end Papers.arxiv_2607_11239
