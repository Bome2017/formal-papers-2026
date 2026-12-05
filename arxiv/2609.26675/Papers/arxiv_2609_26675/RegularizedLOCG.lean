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

public import PaperLib.Analysis.Matrix.StiefelTangent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_26675.NEPvCore

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Regularized Convex Composition, LOCG Subspace Acceleration, and Multi-Power Extensions

Formalization under standard Lean axioms of the augmented convex-composition reformulation,
Euclidean and Riemannian gradients, KKT residual and SCF convergence (Section 3), locally optimal
conjugate gradient (LOCG) subspace acceleration (Section 4), and multi-trace $p$-power
regularization (Section 8) from `arXiv:2609.26675v1`.

## Main declarations

* **Augmented convex composition, gradients, KKT residual, and SCF convergence**:
  `augmentedTraceMap`, `augmentedNEPvMatrixFam`, `isEqAtomicNEPv_rowRankOne`,
  `isAtomicNEPvFamily_augmentedTraceMap`, `unperturbedOuterFn`, `smoothedOuterFn`,
  `unperturbedOuterFn_comp_augmentedTraceMap`, `smoothedOuterFn_comp_augmentedTraceMap`,
  `convexOn_smoothedOuterFn`, `convexOn_unperturbedOuterFn`, `differentiableAt_smoothedOuterFn`,
  `compositeNEPvMatrix_smoothedOuterFn`, `differentiableAt_unperturbedOuterFn`,
  `compositeNEPvMatrix_unperturbedOuterFn`, `differentiableAt_and_euclideanGrad_smoothedRegObj`,
  `isLocalMaxOn_smoothedRegObj_imp_isStiefelKKT`, `symmMultiplier`, `kktResidualNorm`,
  `kktResidualNorm_euclideanGrad_eq_zero_iff_isStiefelKKT`, `exists_smoothedSCFSequence`,
  `monotone_smoothedRegObj_of_isSCFSequence`,
  `mapClusterPt_smoothedSCFSequence_isNEPvSolution_and_eigenvalues₀_eq`.
* **LOCG subspace acceleration**:
  `stiefelRiemannianGrad`, `stiefelRiemannianGrad_eq_stiefelTangentProj`,
  `stiefelRiemannianGrad_mem_stiefelTangentSubspace`,
  `stiefelRiemannianGrad_euclideanGrad_eq_zero_iff_isStiefelKKT`,
  `mul_mem_stiefel_and_range_le`, `transpose_mul_mem_stiefel_and_eq_of_range_le`,
  `locgReducedObj`, `isMaxOn_subspaceStiefel_iff_isMaxOn_locgReduced`,
  `locgReducedObj_smoothedRegObj`, `locgReducedNEPvMatrix`, `locgReducedSet`,
  `locgReducedNEPvMatrix_smoothedNEPvMatrix`, `nepvAnsatz_locgReduced`,
  `locgReduced_smoothedRegObj_nepvAnsatz`,
  `isMaxOn_locgReduced_smoothedRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq`,
  `locgInitBasis`, `locgInitBasis_mem_stiefelMatrixSet`, `mul_locgInitBasis_eq`,
  `locgStep_mem_stiefel_and_obj_le`.
* **Multi-trace $p$-power regularization ($0 < p \le 1$)**:
  `multiPowerRegObj`, `smoothedMultiPowerRegObj`, `smoothedMultiPowerNEPvMatrix`,
  `isSymm_smoothedMultiPowerNEPvMatrix`, `smoothedMultiPowerRegObj_nepvAnsatz`,
  `isMaxOn_smoothedMultiPowerRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq`,
  `multiPowerRegObj_one_half_rowRankOne`, `smoothedMultiPowerRegObj_one_half_rowRankOne`,
  `smoothedMultiPowerNEPvMatrix_one_half_rowRankOne`.

## Source correspondence

`arXiv:2609.26675v1` (`NEPvL21rep.tex`):
* `\eqref{eq:OptSTM+L21:-obj}`, `\eqref{eq:H(P)-comp-form+L21}`, `\eqref{eq:feps->form}`,
  `\eqref{eq:KKT+L21:work-eps}`, `\eqref{eq:partD+L21:work-eps}`, `\label{alg:NEPvSCF4+L21}`,
  `\eqref{eq:stop-1}`: Section 1 below.
* `\label{sec:LOCG}`, `\eqref{eq:LOCG}`, `\eqref{eq:R(P)}`, `\eqref{eq:LOCGsub}`,
  `\eqref{eq:LOCGsub-2}`, `\eqref{eq:NEPv-LOCG-2}`, `\eqref{eq:NEPv-LOCG}`,
  `\label{alg:NEPvLOCG}`, `\label{rk:SCF4npd+LOCG}`: Section 2 below.
* `\eqref{eq:OptSTM+L21-p}` (Section 8): Section 3 below.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_26675

/-! ### 1. Augmented convex composition, gradients, KKT residual, and SCF convergence -/

section AugmentedComposition

/-- Augmented trace vector concatenating `T₀ P` with `i ↦ (Pᵀ * rowRankOne i * P).trace`. -/
def augmentedTraceMap {ι n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (T₀ : Matrix n k ℝ → ι → ℝ) (P : Matrix n k ℝ) : ι ⊕ n → ℝ :=
  Sum.elim (T₀ P) (fun i ↦ (Pᵀ * rowRankOne i * P).trace)

theorem augmentedTraceMap_def {ι n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (T₀ : Matrix n k ℝ → ι → ℝ) (P : Matrix n k ℝ) :
    augmentedTraceMap T₀ P = Sum.elim (T₀ P) (fun i ↦ (Pᵀ * rowRankOne i * P).trace) := by rfl

@[simp, grind =]
theorem augmentedTraceMap_inl {ι n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (T₀ : Matrix n k ℝ → ι → ℝ) (P : Matrix n k ℝ) (r : ι) :
    augmentedTraceMap T₀ P (Sum.inl r) = T₀ P r := by rfl

@[simp, grind =]
theorem augmentedTraceMap_inr {ι n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (T₀ : Matrix n k ℝ → ι → ℝ) (P : Matrix n k ℝ) (i : n) :
    augmentedTraceMap T₀ P (Sum.inr i) = (Pᵀ * rowRankOne i * P).trace := by rfl

/-- Augmented family of symmetric NEPv component matrices appending `2 • rowRankOne i`. -/
noncomputable def augmentedNEPvMatrixFam {ι n k : Type*} [DecidableEq n]
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) : ι ⊕ n → Matrix n k ℝ → Matrix n n ℝ :=
  Sum.elim H_fam (fun i _ ↦ (2 : ℝ) • rowRankOne i)

theorem augmentedNEPvMatrixFam_def {ι n k : Type*} [DecidableEq n]
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) :
    augmentedNEPvMatrixFam H_fam = Sum.elim H_fam (fun i _ ↦ (2 : ℝ) • rowRankOne i) := by rfl

@[simp, grind =]
theorem augmentedNEPvMatrixFam_inl {ι n k : Type*} [DecidableEq n]
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (r : ι) (P : Matrix n k ℝ) :
    augmentedNEPvMatrixFam H_fam (Sum.inl r) P = H_fam r P := by rfl

@[simp, grind =]
theorem augmentedNEPvMatrixFam_inr {ι n k : Type*} [DecidableEq n]
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (i : n) (P : Matrix n k ℝ) :
    augmentedNEPvMatrixFam H_fam (Sum.inr i) P = (2 : ℝ) • rowRankOne i := by rfl

private lemma trace_transpose_mul_mul_orthogonal {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix n n ℝ) (P : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    ((P * Q)ᵀ * A * (P * Q)).trace = (Pᵀ * A * P).trace := by
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  calc ((P * Q)ᵀ * A * (P * Q)).trace
      = (Qᵀ * (Pᵀ * A * P * Q)).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((Pᵀ * A * P * Q) * Qᵀ).trace := Matrix.trace_mul_comm Qᵀ _
    _ = (Pᵀ * A * P).trace := by rw [Matrix.mul_assoc, hQr, Matrix.mul_one]

/-- Each coordinate row-norm trace `P ↦ (Pᵀ * rowRankOne i * P).trace` is an equality-type atomic
NEPv function on `Matrix.stiefelMatrixSet n k` with matrix `2 • rowRankOne i` and `(2, 0)`. -/
theorem isEqAtomicNEPv_rowRankOne {n : Type*} (k : Type*) [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (i : n) :
    IsEqAtomicNEPv (fun P : Matrix n k ℝ ↦ (Pᵀ * rowRankOne i * P).trace)
      (fun _ ↦ (2 : ℝ) • rowRankOne i) (Matrix.stiefelMatrixSet n k) 2 0 := by
  rw [isEqAtomicNEPv_def]
  refine ⟨Set.Subset.rfl, zero_lt_two, le_rfl, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun P_hat hPh _ _ ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_smul, (isSymm_rowRankOne i).eq]
  · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  · exact ⟨1, by simp, by simpa using hPh,
      by simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]⟩

/-- Augmenting a consistent atomic family `(T₀, H_fam)` of leading parameter `2` by the row-norm
traces yields a consistent atomic family on `ℙ_set` sharing the same orthogonal factor `Q`. -/
theorem isAtomicNEPvFamily_augmentedTraceMap {ι n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {β_fam : ι → ℝ} {isEq : ι → Prop} (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq) :
    IsAtomicNEPvFamily (augmentedTraceMap T₀) (augmentedNEPvMatrixFam H_fam) ℙ_set 2
      (Sum.elim β_fam (fun _ ↦ 0)) (Sum.elim isEq (fun _ ↦ True)) := by
  rw [isAtomicNEPvFamily_def] at hfam ⊢
  obtain ⟨hsub, hα, hβ, hsymm, hdiag, hcross⟩ := hfam
  refine ⟨hsub, hα, ?_, ?_, ?_, fun P_hat hPh P hP ↦ ?_⟩
  · rintro (r | _); exacts [hβ r, le_rfl]
  · rintro (r | i) P hP
    · exact hsymm r P hP
    · rw [augmentedNEPvMatrixFam_inr, Matrix.IsSymm, Matrix.transpose_smul,
        (isSymm_rowRankOne i).eq]
  · rintro (r | i) P hP
    · exact hdiag r P hP
    · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  · obtain ⟨Q, hQ, hPQ, hle, heq⟩ := hcross hPh hP
    refine ⟨Q, hQ, hPQ, ?_, ?_⟩
    · rintro (r | i)
      · exact hle r
      · rw [augmentedTraceMap_inr, trace_transpose_mul_mul_orthogonal (rowRankOne i) P_hat hQ]
        simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    · rintro (r | i) hs
      · exact heq r hs
      · rw [augmentedTraceMap_inr, trace_transpose_mul_mul_orthogonal (rowRankOne i) P_hat hQ]
        simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- Unperturbed outer composition `ϕ(x) = ψ(x ∘ Sum.inl) - α * ∑ i, √(x (Sum.inr i))`. -/
noncomputable def unperturbedOuterFn {ι n : Type*} [Fintype n]
    (ψ : (ι → ℝ) → ℝ) (α : ℝ) (x : ι ⊕ n → ℝ) : ℝ :=
  ψ (x ∘ Sum.inl) - α * ∑ i : n, Real.sqrt (x (Sum.inr i))

theorem unperturbedOuterFn_def {ι n : Type*} [Fintype n]
    (ψ : (ι → ℝ) → ℝ) (α : ℝ) (x : ι ⊕ n → ℝ) :
    unperturbedOuterFn ψ α x = ψ (x ∘ Sum.inl) - α * ∑ i : n, Real.sqrt (x (Sum.inr i)) := by rfl

@[simp, grind =]
theorem unperturbedOuterFn_apply {ι n : Type*} [Fintype n]
    (ψ : (ι → ℝ) → ℝ) (α : ℝ) (x : ι ⊕ n → ℝ) :
    unperturbedOuterFn ψ α x = ψ (x ∘ Sum.inl) - α * ∑ i : n, Real.sqrt (x (Sum.inr i)) := by rfl

/-- Smoothed outer composition `ϕ_ε₀(x) = ψ(x ∘ Sum.inl) - α * ∑ i, √(x (Sum.inr i) + ε₀ ^ 2)`. -/
noncomputable def smoothedOuterFn {ι n : Type*} [Fintype n]
    (ψ : (ι → ℝ) → ℝ) (α ε₀ : ℝ) (x : ι ⊕ n → ℝ) : ℝ :=
  ψ (x ∘ Sum.inl) - α * ∑ i : n, Real.sqrt (x (Sum.inr i) + ε₀ ^ 2)

theorem smoothedOuterFn_def {ι n : Type*} [Fintype n]
    (ψ : (ι → ℝ) → ℝ) (α ε₀ : ℝ) (x : ι ⊕ n → ℝ) :
    smoothedOuterFn ψ α ε₀ x =
      ψ (x ∘ Sum.inl) - α * ∑ i : n, Real.sqrt (x (Sum.inr i) + ε₀ ^ 2) := by rfl

@[simp, grind =]
theorem smoothedOuterFn_apply {ι n : Type*} [Fintype n]
    (ψ : (ι → ℝ) → ℝ) (α ε₀ : ℝ) (x : ι ⊕ n → ℝ) :
    smoothedOuterFn ψ α ε₀ x =
      ψ (x ∘ Sum.inl) - α * ∑ i : n, Real.sqrt (x (Sum.inr i) + ε₀ ^ 2) := by rfl

/-- At `ε₀ = 0`, `smoothedOuterFn` reduces to `unperturbedOuterFn`. -/
theorem smoothedOuterFn_zero {ι n : Type*} [Fintype n]
    (ψ : (ι → ℝ) → ℝ) (α : ℝ) (x : ι ⊕ n → ℝ) :
    smoothedOuterFn ψ α 0 x = unperturbedOuterFn ψ α x := by
  simp [smoothedOuterFn_apply, unperturbedOuterFn_apply]

/-- Composing `unperturbedOuterFn ψ α` with `augmentedTraceMap T₀` yields `regObj (ψ ∘ T₀) α`. -/
theorem unperturbedOuterFn_comp_augmentedTraceMap {ι n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ) (α : ℝ) (P : Matrix n k ℝ) :
    (unperturbedOuterFn ψ α ∘ augmentedTraceMap T₀) P = regObj (ψ ∘ T₀) α P := by
  have hinl : augmentedTraceMap T₀ P ∘ Sum.inl = T₀ P := funext fun _ ↦ rfl
  simp only [Function.comp_apply, unperturbedOuterFn_apply, hinl, augmentedTraceMap_inr,
    regObj_apply, rowL2L1Norm_eq_sum_sqrt_trace_rowRankOne]

/-- Composing `smoothedOuterFn ψ α ε₀` with `augmentedTraceMap T₀` yields
`smoothedRegObj (ψ ∘ T₀) α ε₀`. -/
theorem smoothedOuterFn_comp_augmentedTraceMap {ι n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    (smoothedOuterFn ψ α ε₀ ∘ augmentedTraceMap T₀) P = smoothedRegObj (ψ ∘ T₀) α ε₀ P := by
  have hinl : augmentedTraceMap T₀ P ∘ Sum.inl = T₀ P := funext fun _ ↦ rfl
  simp only [Function.comp_apply, smoothedOuterFn_apply, hinl, augmentedTraceMap_inr,
    smoothedRegObj_apply, smoothedRowL2L1_eq_sum_sqrt_trace]

private lemma sqrt_concave_comb {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt u + b * Real.sqrt v ≤ Real.sqrt (a * u + b * v) := by
  rw [← Real.sqrt_sq (add_nonneg (mul_nonneg ha (Real.sqrt_nonneg u))
    (mul_nonneg hb (Real.sqrt_nonneg v)))]
  refine Real.sqrt_le_sqrt ?_
  have hdiff : (a * u + b * v) - (a * Real.sqrt u + b * Real.sqrt v) ^ 2 =
      a * b * (Real.sqrt u - Real.sqrt v) ^ 2 := by
    calc (a * u + b * v) - (a * Real.sqrt u + b * Real.sqrt v) ^ 2
        = (a + b) * (a * (Real.sqrt u) ^ 2 + b * (Real.sqrt v) ^ 2) -
            (a * Real.sqrt u + b * Real.sqrt v) ^ 2 := by
          rw [hab, one_mul, Real.sq_sqrt hu, Real.sq_sqrt hv]
      _ = a * b * (Real.sqrt u - Real.sqrt v) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt u - Real.sqrt v))]

/-- Convexity of `smoothedOuterFn ψ α ε₀` on `D × ℝ₊^n` when `ConvexOn ℝ D ψ` and `0 ≤ α`. -/
theorem convexOn_smoothedOuterFn {ι n : Type*} [Fintype n] {ψ : (ι → ℝ) → ℝ}
    {D : Set (ι → ℝ)} (hψ : ConvexOn ℝ D ψ) {α : ℝ} (hα : 0 ≤ α) (ε₀ : ℝ) :
    ConvexOn ℝ {x : ι ⊕ n → ℝ | (x ∘ Sum.inl) ∈ D ∧ ∀ i, 0 ≤ x (Sum.inr i)}
      (smoothedOuterFn ψ α ε₀) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ⟨?_, fun i ↦ add_nonneg (mul_nonneg ha (hx.2 i))
      (mul_nonneg hb (hy.2 i))⟩, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · have hinl : (a • x + b • y) ∘ Sum.inl = a • (x ∘ Sum.inl) + b • (y ∘ Sum.inl) := rfl
    rw [hinl]
    exact hψ.1 hx.1 hy.1 ha hb hab
  · have hinl : (a • x + b • y) ∘ Sum.inl = a • (x ∘ Sum.inl) + b • (y ∘ Sum.inl) := rfl
    have hψ_le : ψ ((a • x + b • y) ∘ Sum.inl) ≤ a * ψ (x ∘ Sum.inl) + b * ψ (y ∘ Sum.inl) := by
      rw [hinl]
      simpa only [smul_eq_mul] using hψ.2 hx.1 hy.1 ha hb hab
    have hsum_ge : a * (∑ i : n, Real.sqrt (x (Sum.inr i) + ε₀ ^ 2)) +
          b * (∑ i : n, Real.sqrt (y (Sum.inr i) + ε₀ ^ 2)) ≤
        ∑ i : n, Real.sqrt ((a • x + b • y) (Sum.inr i) + ε₀ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcomb : a * (x (Sum.inr i) + ε₀ ^ 2) + b * (y (Sum.inr i) + ε₀ ^ 2) =
          (a • x + b • y) (Sum.inr i) + ε₀ ^ 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * (x (Sum.inr i) + ε₀ ^ 2) + b * (y (Sum.inr i) + ε₀ ^ 2)
            = a * x (Sum.inr i) + b * y (Sum.inr i) + (a + b) * ε₀ ^ 2 := by ring
          _ = a * x (Sum.inr i) + b * y (Sum.inr i) + ε₀ ^ 2 := by rw [hab, one_mul]
      rw [← hcomb]
      exact sqrt_concave_comb (add_nonneg (hx.2 i) (sq_nonneg ε₀))
        (add_nonneg (hy.2 i) (sq_nonneg ε₀)) ha hb hab
    simp only [smoothedOuterFn_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hsum_ge hα]

/-- Convexity of `unperturbedOuterFn ψ α` on `D × ℝ₊^n` when `ConvexOn ℝ D ψ` and `0 ≤ α`. -/
theorem convexOn_unperturbedOuterFn {ι n : Type*} [Fintype n] {ψ : (ι → ℝ) → ℝ}
    {D : Set (ι → ℝ)} (hψ : ConvexOn ℝ D ψ) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ {x : ι ⊕ n → ℝ | (x ∘ Sum.inl) ∈ D ∧ ∀ i, 0 ≤ x (Sum.inr i)}
      (unperturbedOuterFn ψ α) := by
  have heq : unperturbedOuterFn ψ α = smoothedOuterFn ψ α 0 :=
    funext fun x : ι ⊕ n → ℝ ↦ (smoothedOuterFn_zero ψ α x).symm
  exact heq ▸ convexOn_smoothedOuterFn hψ hα 0

private lemma differentiableAt_and_partialDeriv_smoothedOuterFn_of_pos
    {ι n : Type*} [Finite ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {ψ : (ι → ℝ) → ℝ} (α ε₀ : ℝ) {x : ι ⊕ n → ℝ}
    (hψ : DifferentiableAt ℝ ψ (x ∘ Sum.inl)) (hpos : ∀ i : n, 0 < x (Sum.inr i) + ε₀ ^ 2) :
    DifferentiableAt ℝ (smoothedOuterFn ψ α ε₀) x ∧
      (∀ r : ι, partialDeriv (smoothedOuterFn ψ α ε₀) (Sum.inl r) x =
        partialDeriv ψ r (x ∘ Sum.inl)) ∧
      (∀ i : n, partialDeriv (smoothedOuterFn ψ α ε₀) (Sum.inr i) x =
        -(α / (2 * Real.sqrt (x (Sum.inr i) + ε₀ ^ 2)))) := by
  have : Fintype ι := Fintype.ofFinite ι
  let projInl : (ι ⊕ n → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun r : ι ↦ ContinuousLinearMap.proj (Sum.inl r)
  let projInr : n → (ι ⊕ n → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (Sum.inr i)
  have h1 : HasFDerivAt (fun y : ι ⊕ n → ℝ ↦ ψ (y ∘ Sum.inl))
      ((fderiv ℝ ψ (x ∘ Sum.inl)).comp projInl) x :=
    hψ.hasFDerivAt.comp x projInl.hasFDerivAt
  have hterm : ∀ i : n, HasFDerivAt (fun y : ι ⊕ n → ℝ ↦ Real.sqrt (y (Sum.inr i) + ε₀ ^ 2))
      ((1 / (2 * Real.sqrt (x (Sum.inr i) + ε₀ ^ 2))) • projInr i) x := fun i ↦
    ((Real.hasDerivAt_sqrt (hpos i).ne').comp_hasFDerivAt x
      ((projInr i).hasFDerivAt.add_const (ε₀ ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsum : HasFDerivAt (fun y : ι ⊕ n → ℝ ↦ ∑ i : n, Real.sqrt (y (Sum.inr i) + ε₀ ^ 2))
      (∑ i : n, (1 / (2 * Real.sqrt (x (Sum.inr i) + ε₀ ^ 2))) • projInr i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfd : HasFDerivAt (smoothedOuterFn ψ α ε₀)
      ((fderiv ℝ ψ (x ∘ Sum.inl)).comp projInl -
        α • ∑ i : n, (1 / (2 * Real.sqrt (x (Sum.inr i) + ε₀ ^ 2))) • projInr i) x :=
    (h1.fun_sub (hsum.const_mul α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hfd.differentiableAt, fun r ↦ ?_, fun i ↦ ?_⟩
  · rw [partialDeriv_apply, hfd.fderiv]
    have hinl : projInl (Pi.single (Sum.inl r) (1 : ℝ) : ι ⊕ n → ℝ) =
        (Pi.single r (1 : ℝ) : ι → ℝ) := by ext s; simp [projInl, Pi.single_apply]
    simp [projInr, hinl]
  · rw [partialDeriv_apply, hfd.fderiv]
    have hinl0 : projInl (Pi.single (Sum.inr i) (1 : ℝ) : ι ⊕ n → ℝ) = 0 := by
      ext s; simp [projInl]
    simp only [projInr, sub_apply, ContinuousLinearMap.comp_apply, hinl0, map_zero, smul_apply,
      sum_apply, ContinuousLinearMap.proj_apply, zero_sub, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [div_eq_mul_inv, mul_comm]
    · intro j _ hji; simp [Ne.symm hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Differentiability and partial derivatives of `smoothedOuterFn ψ α ε₀` when `ε₀ ≠ 0`. -/
theorem differentiableAt_smoothedOuterFn {ι n : Type*} [Finite ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] {ψ : (ι → ℝ) → ℝ} (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0)
    {x : ι ⊕ n → ℝ} (hψ : DifferentiableAt ℝ ψ (x ∘ Sum.inl))
    (hx : ∀ i : n, 0 ≤ x (Sum.inr i)) :
    DifferentiableAt ℝ (smoothedOuterFn ψ α ε₀) x ∧
      (∀ r : ι, partialDeriv (smoothedOuterFn ψ α ε₀) (Sum.inl r) x =
        partialDeriv ψ r (x ∘ Sum.inl)) ∧
      (∀ i : n, partialDeriv (smoothedOuterFn ψ α ε₀) (Sum.inr i) x =
        -(α / (2 * Real.sqrt (x (Sum.inr i) + ε₀ ^ 2)))) :=
  differentiableAt_and_partialDeriv_smoothedOuterFn_of_pos α ε₀ hψ fun i ↦
    add_pos_of_nonneg_of_pos (hx i) (sq_pos_of_ne_zero hε₀)

private lemma compositeNEPvMatrix_smoothedOuterFn_of_pos {ι n k : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype k] {ψ : (ι → ℝ) → ℝ}
    (T₀ : Matrix n k ℝ → ι → ℝ) (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ)
    (α ε₀ : ℝ) {P : Matrix n k ℝ} (hψ : DifferentiableAt ℝ ψ (T₀ P))
    (hpos : ∀ i : n, 0 < (Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2) :
    compositeNEPvMatrix (smoothedOuterFn ψ α ε₀) (augmentedTraceMap T₀)
        (augmentedNEPvMatrixFam H_fam) P =
      smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P := by
  have hinl : augmentedTraceMap T₀ P ∘ Sum.inl = T₀ P := funext fun _ ↦ rfl
  obtain ⟨_, hp_inl, hp_inr⟩ := differentiableAt_and_partialDeriv_smoothedOuterFn_of_pos α ε₀
    (hinl ▸ hψ) (fun i ↦ by simpa only [augmentedTraceMap_inr] using hpos i)
  rw [compositeNEPvMatrix_def, Fintype.sum_sum_type, smoothedNEPvMatrix_def,
    compositeNEPvMatrix_def, sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ by rw [hp_inl r, hinl, augmentedNEPvMatrixFam_inl]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_inr i, augmentedTraceMap_inr, augmentedNEPvMatrixFam_inr, smul_smul, smul_smul,
      ← neg_smul]
    congr 1; ring

/-- When `ε₀ ≠ 0` and `ψ` is differentiable at `T₀ P`, `compositeNEPvMatrix` of
`smoothedOuterFn ψ α ε₀` along `augmentedTraceMap T₀` equals `smoothedNEPvMatrix`. -/
theorem compositeNEPvMatrix_smoothedOuterFn {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k] {ψ : (ι → ℝ) → ℝ}
    (T₀ : Matrix n k ℝ → ι → ℝ) (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ)
    (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) {P : Matrix n k ℝ} (hψ : DifferentiableAt ℝ ψ (T₀ P)) :
    compositeNEPvMatrix (smoothedOuterFn ψ α ε₀) (augmentedTraceMap T₀)
        (augmentedNEPvMatrixFam H_fam) P =
      smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P :=
  compositeNEPvMatrix_smoothedOuterFn_of_pos T₀ H_fam α ε₀ hψ fun i ↦
    add_pos_of_nonneg_of_pos (by rw [← rowL2Norm_sq_eq_trace_rowRankOne]; exact sq_nonneg _)
      (sq_pos_of_ne_zero hε₀)

/-- Differentiability of `unperturbedOuterFn ψ α` at `augmentedTraceMap T₀ P` when every row of
`P` is nonzero. -/
theorem differentiableAt_unperturbedOuterFn {ι n k : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] [Fintype k] {ψ : (ι → ℝ) → ℝ}
    (T₀ : Matrix n k ℝ → ι → ℝ) (α : ℝ) {P : Matrix n k ℝ}
    (hψ : DifferentiableAt ℝ ψ (T₀ P)) (hrow : ∀ i : n, P.rowL2Norm i ≠ 0) :
    DifferentiableAt ℝ (unperturbedOuterFn ψ α) (augmentedTraceMap T₀ P) := by
  classical
  have heq : unperturbedOuterFn ψ α = smoothedOuterFn ψ α 0 :=
    funext fun x : ι ⊕ n → ℝ ↦ (smoothedOuterFn_zero ψ α x).symm
  have hinl : augmentedTraceMap T₀ P ∘ Sum.inl = T₀ P := funext fun _ ↦ rfl
  rw [heq]
  refine (differentiableAt_and_partialDeriv_smoothedOuterFn_of_pos α 0 (hinl ▸ hψ) fun i ↦ ?_).1
  rw [augmentedTraceMap_inr, zero_pow two_ne_zero, add_zero, ← rowL2Norm_sq_eq_trace_rowRankOne]
  exact sq_pos_of_ne_zero (hrow i)

/-- Unperturbed `compositeNEPvMatrix` identity (`ε₀ = 0`) when every row of `P` is nonzero. -/
theorem compositeNEPvMatrix_unperturbedOuterFn {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k] {ψ : (ι → ℝ) → ℝ}
    (T₀ : Matrix n k ℝ → ι → ℝ) (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (α : ℝ)
    {P : Matrix n k ℝ} (hψ : DifferentiableAt ℝ ψ (T₀ P)) (hrow : ∀ i : n, P.rowL2Norm i ≠ 0) :
    compositeNEPvMatrix (unperturbedOuterFn ψ α) (augmentedTraceMap T₀)
        (augmentedNEPvMatrixFam H_fam) P =
      smoothedNEPvMatrix ψ T₀ H_fam α 0 P := by
  have heq : unperturbedOuterFn ψ α = smoothedOuterFn ψ α 0 :=
    funext fun x : ι ⊕ n → ℝ ↦ (smoothedOuterFn_zero ψ α x).symm
  rw [heq]
  refine compositeNEPvMatrix_smoothedOuterFn_of_pos T₀ H_fam α 0 hψ fun i ↦ ?_
  rw [zero_pow two_ne_zero, add_zero, ← rowL2Norm_sq_eq_trace_rowRankOne]
  exact sq_pos_of_ne_zero (hrow i)

end AugmentedComposition

section GradientsAndKKT

/-- Differentiability and Euclidean gradient of `smoothedRegObj (ψ ∘ T₀) α ε₀` when `ε₀ ≠ 0`. -/
theorem differentiableAt_and_euclideanGrad_smoothedRegObj
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {T₀ : Matrix n k ℝ → ι → ℝ}
    {P : Matrix n k ℝ} (hT₀ : ∀ r, DifferentiableAt ℝ (fun Q ↦ T₀ Q r) P)
    (hψ : DifferentiableAt ℝ ψ (T₀ P)) (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) :
    DifferentiableAt ℝ (smoothedRegObj (ψ ∘ T₀) α ε₀) P ∧
      euclideanGrad (smoothedRegObj (ψ ∘ T₀) α ε₀) P = smoothedRegGrad ψ T₀ α ε₀ P := by
  obtain ⟨hg_diff, hg_grad⟩ := euclideanGrad_comp_pi hT₀ hψ
  obtain ⟨hreg_diff, hreg_grad⟩ := euclideanGrad_eq_of_hasFDerivAt
    (hasFDerivAt_smoothedRowL2L1 hε₀ P) (fun E ↦ by
      rw [smoothedRowL2L1FDeriv_apply, ← smoothedRowL2L1Grad_def])
  have hobj_eq : smoothedRegObj (ψ ∘ T₀) α ε₀ =
      fun Q ↦ (ψ ∘ T₀) Q - α * smoothedRowL2L1 ε₀ Q :=
    funext fun Q ↦ smoothedRegObj_apply (ψ ∘ T₀) α ε₀ Q
  rw [hobj_eq]
  refine ⟨hg_diff.sub (hreg_diff.const_mul α), ?_⟩
  rw [euclideanGrad_sub hg_diff (hreg_diff.const_mul α), euclideanGrad_smul, hg_grad, hreg_grad,
    smoothedRegGrad_def]
  simp_rw [← partialDeriv_apply]

/-- First-order Stiefel KKT necessity for local maximizers of `smoothedRegObj (ψ ∘ T₀) α ε₀`. -/
theorem isLocalMaxOn_smoothedRegObj_imp_isStiefelKKT
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {T₀ : Matrix n k ℝ → ι → ℝ}
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    (hT₀ : ∀ r, DifferentiableAt ℝ (fun Q ↦ T₀ Q r) P)
    (hψ : DifferentiableAt ℝ ψ (T₀ P)) {α ε₀ : ℝ} (hε₀ : ε₀ ≠ 0)
    (hmax : IsLocalMaxOn (smoothedRegObj (ψ ∘ T₀) α ε₀) (Matrix.stiefelMatrixSet n k) P) :
    IsStiefelKKT (smoothedRegObj (ψ ∘ T₀) α ε₀) P ∧
      ∃ Λ : Matrix k k ℝ, Λ.IsSymm ∧ smoothedRegGrad ψ T₀ α ε₀ P = P * Λ := by
  obtain ⟨hdiff, hgrad⟩ := differentiableAt_and_euclideanGrad_smoothedRegObj hT₀ hψ α hε₀
  have hkkt := isLocalMaxOn_imp_isStiefelKKT hP hdiff hmax
  obtain ⟨_, Λ, hΛ, hG⟩ := isStiefelKKT_iff.mp hkkt
  exact ⟨hkkt, Λ, hΛ, hgrad ▸ hG⟩

/-- Symmetric Lagrange multiplier candidate `(1 / 2) • (Pᵀ * ℋ + ℋᵀ * P)` at `P`. -/
noncomputable def symmMultiplier {n k : Type*} [Fintype n]
    (ℋ P : Matrix n k ℝ) : Matrix k k ℝ :=
  (1 / 2 : ℝ) • (Pᵀ * ℋ + ℋᵀ * P)

theorem symmMultiplier_def {n k : Type*} [Fintype n] (ℋ P : Matrix n k ℝ) :
    symmMultiplier ℋ P = (1 / 2 : ℝ) • (Pᵀ * ℋ + ℋᵀ * P) := by rfl

/-- `symmMultiplier ℋ P` is symmetric. -/
theorem isSymm_symmMultiplier {n k : Type*} [Fintype n] (ℋ P : Matrix n k ℝ) :
    (symmMultiplier ℋ P).IsSymm := by
  rw [symmMultiplier_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, add_comm]

/-- Normalized Frobenius KKT residual `‖ℋ - P * symmMultiplier ℋ P‖ / ξ`. -/
noncomputable def kktResidualNorm {n k : Type*} [Fintype n] [Fintype k]
    (ℋ P : Matrix n k ℝ) (ξ : ℝ) : ℝ :=
  ‖ℋ - P * symmMultiplier ℋ P‖ / ξ

theorem kktResidualNorm_def {n k : Type*} [Fintype n] [Fintype k]
    (ℋ P : Matrix n k ℝ) (ξ : ℝ) :
    kktResidualNorm ℋ P ξ = ‖ℋ - P * symmMultiplier ℋ P‖ / ξ := by rfl

@[simp, grind =]
theorem kktResidualNorm_apply {n k : Type*} [Fintype n] [Fintype k]
    (ℋ P : Matrix n k ℝ) (ξ : ℝ) :
    kktResidualNorm ℋ P ξ = ‖ℋ - P * symmMultiplier ℋ P‖ / ξ := by rfl

/-- For `P ∈ Matrix.stiefelMatrixSet n k` and `0 < ξ`, `kktResidualNorm (euclideanGrad f P) P ξ`
equals zero if and only if `IsStiefelKKT f P` holds. -/
theorem kktResidualNorm_euclideanGrad_eq_zero_iff_isStiefelKKT
    {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {f : Matrix n k ℝ → ℝ} {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    {ξ : ℝ} (hξ : 0 < ξ) :
    kktResidualNorm (euclideanGrad f P) P ξ = 0 ↔ IsStiefelKKT f P := by
  rw [kktResidualNorm_apply, div_eq_zero_iff, or_iff_left hξ.ne', norm_eq_zero,
    symmMultiplier_def, ← Matrix.stiefelTangentProj_eq_sub_symm P (euclideanGrad f P),
    Matrix.stiefelTangentProj_eq_zero_iff_exists_isSymm hP, isStiefelKKT_iff]
  exact ⟨fun h ↦ ⟨hP, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Existence of a smoothed `(2,1)`-regularized SCF iterate sequence from any `P₀ ∈ ℙ_set`. -/
theorem exists_smoothedSCFSequence
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}
    {T₀ : Matrix n k ℝ → ι → ℝ} {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) {P₀ : Matrix n k ℝ} (hP₀ : P₀ ∈ ℙ_set) :
    ∃ P_seq : ℕ → Matrix n k ℝ, P_seq 0 = P₀ ∧
      IsSCFSequence (smoothedRegObj (ψ ∘ T₀) α ε₀) (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) ℙ_set
        (1 / 2) P_seq :=
  exists_isSCFSequence
    (smoothedRegObj_nepvAnsatz hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg hα hε₀) hP₀

/-- Objective monotonicity along any smoothed `(2,1)`-regularized SCF sequence. -/
theorem monotone_smoothedRegObj_of_isSCFSequence
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {α ε₀ : ℝ} {P_seq : ℕ → Matrix n k ℝ} (hsub : ℙ_set ⊆ Matrix.stiefelMatrixSet n k)
    (hscf : IsSCFSequence (smoothedRegObj (ψ ∘ T₀) α ε₀)
      (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) ℙ_set (1 / 2) P_seq) :
    Monotone (fun j ↦ smoothedRegObj (ψ ∘ T₀) α ε₀ (P_seq j)) :=
  hscf.monotone_obj hsub (by norm_num)

/-- Accumulation-point NEPv and top-eigenvalue convergence for a smoothed `(2,1)`-regularized SCF
sequence when `ψ ∘ T₀` and `smoothedNEPvMatrix` are continuous on `Matrix.stiefelMatrixSet n k`
with symmetric component matrices. -/
theorem mapClusterPt_smoothedSCFSequence_isNEPvSolution_and_eigenvalues₀_eq
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {α ε₀ : ℝ} {P_seq : ℕ → Matrix n k ℝ} (hsub : ℙ_set ⊆ Matrix.stiefelMatrixSet n k)
    (hscf : IsSCFSequence (smoothedRegObj (ψ ∘ T₀) α ε₀)
      (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) ℙ_set (1 / 2) P_seq)
    (hg_cont : ContinuousOn (ψ ∘ T₀) (Matrix.stiefelMatrixSet n k))
    (hH_cont : ContinuousOn (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) (Matrix.stiefelMatrixSet n k))
    (hH_symm : ∀ r, ∀ P ∈ Matrix.stiefelMatrixSet n k, (H_fam r P).IsSymm)
    {P_star : Matrix n k ℝ} (hClust : MapClusterPt P_star Filter.atTop P_seq) :
    P_star ∈ Matrix.stiefelMatrixSet n k ∧
      IsNEPvSolution (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) P_star ∧
      ∀ (hH : (smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hf_cont : ContinuousOn (smoothedRegObj (ψ ∘ T₀) α ε₀) (Matrix.stiefelMatrixSet n k) := by
    have heq : smoothedRegObj (ψ ∘ T₀) α ε₀ =
        fun P ↦ (ψ ∘ T₀) P - α * smoothedRowL2L1 ε₀ P :=
      funext fun P ↦ smoothedRegObj_apply (ψ ∘ T₀) α ε₀ P
    rw [heq]
    exact hg_cont.sub (continuous_const.mul (continuous_smoothedRowL2L1 ε₀)).continuousOn
  obtain ⟨M, hM⟩ := (Matrix.isCompact_stiefelMatrixSet n k).bddAbove_image hf_cont
  exact hscf.mapClusterPt_isNEPvSolution_and_eigenvalues₀_eq hsub (by norm_num)
    ⟨M, fun P hP ↦ hM ⟨P, hsub hP, rfl⟩⟩ hH_cont
    (fun P hP ↦ isSymm_smoothedNEPvMatrix ψ T₀ α ε₀ (fun r ↦ hH_symm r P hP)) hClust

end GradientsAndKKT

/-! ### 2. Subspace acceleration via Locally Optimal Conjugate Gradient (LOCG) -/

section LOCGAcceleration

/-- Stiefel Riemannian gradient `ℋ - P * symmMultiplier ℋ P` at `P`. -/
noncomputable def stiefelRiemannianGrad {n k : Type*} [Fintype n] [Fintype k]
    (ℋ P : Matrix n k ℝ) : Matrix n k ℝ :=
  ℋ - P * symmMultiplier ℋ P

theorem stiefelRiemannianGrad_def {n k : Type*} [Fintype n] [Fintype k]
    (ℋ P : Matrix n k ℝ) :
    stiefelRiemannianGrad ℋ P = ℋ - P * symmMultiplier ℋ P := by rfl

/-- `stiefelRiemannianGrad ℋ P` agrees with `Matrix.stiefelTangentProj P ℋ`. -/
theorem stiefelRiemannianGrad_eq_stiefelTangentProj {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (ℋ P : Matrix n k ℝ) :
    stiefelRiemannianGrad ℋ P = Matrix.stiefelTangentProj P ℋ := by
  rw [stiefelRiemannianGrad_def, symmMultiplier_def, Matrix.stiefelTangentProj_eq_sub_symm]

/-- For `P ∈ Matrix.stiefelMatrixSet n k`, `stiefelRiemannianGrad ℋ P` lies in the Stiefel
tangent subspace at `P`. -/
theorem stiefelRiemannianGrad_mem_stiefelTangentSubspace {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    (ℋ : Matrix n k ℝ) :
    stiefelRiemannianGrad ℋ P ∈ Matrix.stiefelTangentSubspace P := by
  classical
  rw [stiefelRiemannianGrad_eq_stiefelTangentProj]
  exact Matrix.stiefelTangentProj_mem_stiefelTangentSubspace hP ℋ

/-- For `P ∈ Matrix.stiefelMatrixSet n k`, the Stiefel Riemannian gradient of `euclideanGrad f P`
is zero if and only if `IsStiefelKKT f P` holds. -/
theorem stiefelRiemannianGrad_euclideanGrad_eq_zero_iff_isStiefelKKT
    {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {f : Matrix n k ℝ → ℝ} {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    stiefelRiemannianGrad (euclideanGrad f P) P = 0 ↔ IsStiefelKKT f P := by
  rw [stiefelRiemannianGrad_eq_stiefelTangentProj,
    Matrix.stiefelTangentProj_eq_zero_iff_exists_isSymm hP, isStiefelKKT_iff]
  exact ⟨fun h ↦ ⟨hP, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- If `W ∈ Matrix.stiefelMatrixSet n m` and `Z ∈ Matrix.stiefelMatrixSet m k`, then `W * Z` lies
in `Matrix.stiefelMatrixSet n k` with column space contained in `LinearMap.range W.mulVecLin`. -/
theorem mul_mem_stiefel_and_range_le {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {W : Matrix n m ℝ} (hW : W ∈ Matrix.stiefelMatrixSet n m)
    {Z : Matrix m k ℝ} (hZ : Z ∈ Matrix.stiefelMatrixSet m k) :
    W * Z ∈ Matrix.stiefelMatrixSet n k ∧
      LinearMap.range (W * Z).mulVecLin ≤ LinearMap.range W.mulVecLin := by
  have hWtW : Wᵀ * W = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hW)
  have hZtZ : Zᵀ * Z = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hZ)
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWtW, Matrix.one_mul, hZtZ]
  · rintro _ ⟨x, rfl⟩
    exact ⟨Z *ᵥ x, by simpa only [Matrix.mulVecLin_apply] using Matrix.mulVec_mulVec x W Z⟩

/-- If `W ∈ Matrix.stiefelMatrixSet n m`, `Y ∈ Matrix.stiefelMatrixSet n k`, and the column space
of `Y` is contained in that of `W`, then `Wᵀ * Y ∈ Matrix.stiefelMatrixSet m k` and
`W * (Wᵀ * Y) = Y`. -/
theorem transpose_mul_mem_stiefel_and_eq_of_range_le {n m k : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] {W : Matrix n m ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet n m) {Y : Matrix n k ℝ}
    (hY : Y ∈ Matrix.stiefelMatrixSet n k)
    (hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range W.mulVecLin) :
    Wᵀ * Y ∈ Matrix.stiefelMatrixSet m k ∧ W * (Wᵀ * Y) = Y := by
  have hWtW : Wᵀ * W = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hW)
  have hYtY : Yᵀ * Y = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hY)
  have hWWTY : W * (Wᵀ * Y) = Y := by
    ext i j
    obtain ⟨u, hu⟩ : Y.mulVecLin (Pi.single j 1) ∈ LinearMap.range W.mulVecLin :=
      hrange ⟨Pi.single j 1, rfl⟩
    have hcol : ∀ M : Matrix n k ℝ, (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := fun M ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcol (W * (Wᵀ * Y)), ← hcol Y, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (W *ᵥ (Wᵀ *ᵥ (Y.mulVecLin (Pi.single j 1)))) i = (Y.mulVecLin (Pi.single j 1)) i
    rw [← hu]
    change (W *ᵥ (Wᵀ *ᵥ (W *ᵥ u))) i = (W *ᵥ u) i
    rw [Matrix.mulVec_mulVec u Wᵀ W, hWtW, Matrix.one_mulVec]
  refine ⟨?_, hWWTY⟩
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, hWWTY, hYtY]

/-- LOCG subspace-reduced objective `Z ↦ f (W * Z)` on `Matrix m k ℝ`. -/
def locgReducedObj {n m k : Type*} [Fintype m]
    (f : Matrix n k ℝ → ℝ) (W : Matrix n m ℝ) (Z : Matrix m k ℝ) : ℝ :=
  f (W * Z)

theorem locgReducedObj_def {n m k : Type*} [Fintype m]
    (f : Matrix n k ℝ → ℝ) (W : Matrix n m ℝ) (Z : Matrix m k ℝ) :
    locgReducedObj f W Z = f (W * Z) := by rfl

@[simp, grind =]
theorem locgReducedObj_apply {n m k : Type*} [Fintype m]
    (f : Matrix n k ℝ → ℝ) (W : Matrix n m ℝ) (Z : Matrix m k ℝ) :
    locgReducedObj f W Z = f (W * Z) := by rfl

/-- Equivalence between maximizing `f` over `{Y ∈ O^{n × k} | range Y ≤ range W}` at `W * Z` and
maximizing `locgReducedObj f W` over `Matrix.stiefelMatrixSet m k` at `Z`. -/
theorem isMaxOn_subspaceStiefel_iff_isMaxOn_locgReduced
    {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (f : Matrix n k ℝ → ℝ) {W : Matrix n m ℝ} (hW : W ∈ Matrix.stiefelMatrixSet n m)
    (Z : Matrix m k ℝ) :
    IsMaxOn f {Y ∈ Matrix.stiefelMatrixSet n k |
        LinearMap.range Y.mulVecLin ≤ LinearMap.range W.mulVecLin} (W * Z) ↔
      IsMaxOn (locgReducedObj f W) (Matrix.stiefelMatrixSet m k) Z := by
  rw [isMaxOn_iff, isMaxOn_iff]
  refine ⟨fun hmax Z' hZ' ↦ hmax (W * Z') (mul_mem_stiefel_and_range_le hW hZ'),
    fun hmax Y ⟨hY, hrange⟩ ↦ ?_⟩
  obtain ⟨hWTY, heq⟩ := transpose_mul_mem_stiefel_and_eq_of_range_le hW hY hrange
  simpa only [locgReducedObj_apply, heq] using hmax (Wᵀ * Y) hWTY

/-- Closed-form expression of the reduced smoothed `(2,1)`-regularized objective. -/
theorem locgReducedObj_smoothedRegObj {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (g : Matrix n k ℝ → ℝ) (α ε₀ : ℝ)
    (W : Matrix n m ℝ) (Z : Matrix m k ℝ) :
    locgReducedObj (smoothedRegObj g α ε₀) W Z =
      g (W * Z) -
        α * ∑ i : n, Real.sqrt ((Zᵀ * (Wᵀ * rowRankOne i * W) * Z).trace + ε₀ ^ 2) := by
  rw [locgReducedObj_apply, smoothedRegObj_apply, smoothedRowL2L1_eq_sum_sqrt_trace]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- LOCG subspace-reduced symmetric matrix-valued map `Z ↦ Wᵀ * H (W * Z) * W`. -/
def locgReducedNEPvMatrix {n m k : Type*} [Fintype n] [Fintype m]
    (H : Matrix n k ℝ → Matrix n n ℝ) (W : Matrix n m ℝ) (Z : Matrix m k ℝ) : Matrix m m ℝ :=
  Wᵀ * H (W * Z) * W

theorem locgReducedNEPvMatrix_def {n m k : Type*} [Fintype n] [Fintype m]
    (H : Matrix n k ℝ → Matrix n n ℝ) (W : Matrix n m ℝ) (Z : Matrix m k ℝ) :
    locgReducedNEPvMatrix H W Z = Wᵀ * H (W * Z) * W := by rfl

@[simp, grind =]
theorem locgReducedNEPvMatrix_apply {n m k : Type*} [Fintype n] [Fintype m]
    (H : Matrix n k ℝ → Matrix n n ℝ) (W : Matrix n m ℝ) (Z : Matrix m k ℝ) :
    locgReducedNEPvMatrix H W Z = Wᵀ * H (W * Z) * W := by rfl

/-- Symmetry of `locgReducedNEPvMatrix H W Z` when `H (W * Z)` is symmetric. -/
theorem isSymm_locgReducedNEPvMatrix {n m k : Type*} [Fintype n] [Fintype m]
    {H : Matrix n k ℝ → Matrix n n ℝ} (W : Matrix n m ℝ) {Z : Matrix m k ℝ}
    (hH : (H (W * Z)).IsSymm) :
    (locgReducedNEPvMatrix H W Z).IsSymm := by
  rw [locgReducedNEPvMatrix_apply, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- Reduced domain `{Z ∈ Matrix.stiefelMatrixSet m k | W * Z ∈ ℙ_set}`. -/
def locgReducedSet {n m k : Type*} [Fintype m] [DecidableEq k]
    (W : Matrix n m ℝ) (ℙ_set : Set (Matrix n k ℝ)) : Set (Matrix m k ℝ) :=
  {Z ∈ Matrix.stiefelMatrixSet m k | W * Z ∈ ℙ_set}

theorem locgReducedSet_def {n m k : Type*} [Fintype m] [DecidableEq k]
    (W : Matrix n m ℝ) (ℙ_set : Set (Matrix n k ℝ)) :
    locgReducedSet W ℙ_set = {Z ∈ Matrix.stiefelMatrixSet m k | W * Z ∈ ℙ_set} := by rfl

@[simp, grind =]
theorem mem_locgReducedSet_iff {n m k : Type*} [Fintype m] [DecidableEq k]
    {W : Matrix n m ℝ} {ℙ_set : Set (Matrix n k ℝ)} {Z : Matrix m k ℝ} :
    Z ∈ locgReducedSet W ℙ_set ↔ Z ∈ Matrix.stiefelMatrixSet m k ∧ W * Z ∈ ℙ_set := by rfl

/-- Closed-form expansion of `locgReducedNEPvMatrix (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) W Z`. -/
theorem locgReducedNEPvMatrix_smoothedNEPvMatrix {ι n m k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (α ε₀ : ℝ)
    (W : Matrix n m ℝ) (Z : Matrix m k ℝ) :
    locgReducedNEPvMatrix (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) W Z =
      (∑ r : ι, partialDeriv ψ r (T₀ (W * Z)) • (Wᵀ * H_fam r (W * Z) * W)) -
        α • ∑ i : n,
          (Real.sqrt ((Zᵀ * (Wᵀ * rowRankOne i * W) * Z).trace + ε₀ ^ 2))⁻¹ •
            (Wᵀ * rowRankOne i * W) := by
  rw [locgReducedNEPvMatrix_apply, smoothedNEPvMatrix_def, compositeNEPvMatrix_def,
    Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  · simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Subspace inheritance of `NEPvAnsatz` under `W ∈ Matrix.stiefelMatrixSet n m`. -/
theorem nepvAnsatz_locgReduced {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {f : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {ω : ℝ} (hans : NEPvAnsatz f H ℙ_set ω)
    {W : Matrix n m ℝ} (hW : W ∈ Matrix.stiefelMatrixSet n m) :
    NEPvAnsatz (locgReducedObj f W) (locgReducedNEPvMatrix H W) (locgReducedSet W ℙ_set) ω := by
  obtain ⟨_, hω, hH_symm, hstep⟩ := nepvAnsatz_iff.mp hans
  refine nepvAnsatz_iff.mpr ⟨fun _ h ↦ h.1, hω,
    fun Z hZ ↦ isSymm_locgReducedNEPvMatrix W (hH_symm (W * Z) hZ.2),
    fun Z_hat hZ_hat Z hZ η htr ↦ ?_⟩
  have hWZ_hat : W * Z_hat ∈ Matrix.stiefelMatrixSet n k :=
    (mul_mem_stiefel_and_range_le hW hZ_hat).1
  have htr_lift : ((W * Z)ᵀ * H (W * Z) * (W * Z)).trace + η ≤
      ((W * Z_hat)ᵀ * H (W * Z) * (W * Z_hat)).trace := by
    simpa only [locgReducedNEPvMatrix_apply, Matrix.transpose_mul, Matrix.mul_assoc] using htr
  obtain ⟨Q, hQ, hPQ, hf_le⟩ := hstep hWZ_hat hZ.2 η htr_lift
  have hZQ_st : Z_hat * Q ∈ Matrix.stiefelMatrixSet m k := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Z_hatᵀ,
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hZ_hat),
      Matrix.one_mul, hQ]
  exact ⟨Q, hQ, ⟨hZQ_st, by simpa only [Matrix.mul_assoc] using hPQ⟩,
    by simpa only [locgReducedObj_apply, Matrix.mul_assoc] using hf_le⟩

/-- Reduced `NEPvAnsatz` with `ω = 1 / 2` for the LOCG smoothed `(2,1)`-regularized subproblem. -/
theorem locgReduced_smoothedRegObj_nepvAnsatz
    {ι n m k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {W : Matrix n m ℝ} (hW : W ∈ Matrix.stiefelMatrixSet n m) :
    NEPvAnsatz (locgReducedObj (smoothedRegObj (ψ ∘ T₀) α ε₀) W)
      (locgReducedNEPvMatrix (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) W)
      (locgReducedSet W ℙ_set) (1 / 2) :=
  nepvAnsatz_locgReduced
    (smoothedRegObj_nepvAnsatz hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg hα hε₀) hW

/-- Maximizer NEPv and top-eigenvalue optimality for the LOCG reduced smoothed subproblem. -/
theorem isMaxOn_locgReduced_smoothedRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι n m k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {W : Matrix n m ℝ} (hW : W ∈ Matrix.stiefelMatrixSet n m)
    {Z_opt : Matrix m k ℝ} (hZ_mem : Z_opt ∈ locgReducedSet W ℙ_set)
    (hmax : IsMaxOn (locgReducedObj (smoothedRegObj (ψ ∘ T₀) α ε₀) W)
      (Matrix.stiefelMatrixSet m k) Z_opt) :
    IsNEPvSolution (locgReducedNEPvMatrix (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) W) Z_opt ∧
      ∀ (hH : (locgReducedNEPvMatrix (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) W Z_opt).IsHermitian)
        (hΩ : (Z_optᵀ * locgReducedNEPvMatrix (smoothedNEPvMatrix ψ T₀ H_fam α ε₀) W Z_opt *
          Z_opt).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card m) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hans := locgReduced_smoothedRegObj_nepvAnsatz hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg
    hα hε₀ hW
  exact isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hZ_mem
    (isMaxOn_iff.mpr fun Z hZ ↦ isMaxOn_iff.mp hmax Z hZ.1)

/-- Coordinate initial guess selecting the `e`-indexed columns of the `m × m` identity matrix. -/
def locgInitBasis {m k : Type*} [DecidableEq m] (e : k ↪ m) : Matrix m k ℝ :=
  Matrix.of fun r j ↦ if r = e j then 1 else 0

theorem locgInitBasis_def {m k : Type*} [DecidableEq m] (e : k ↪ m) :
    locgInitBasis e = Matrix.of fun r j ↦ if r = e j then 1 else 0 := by rfl

@[simp, grind =]
theorem locgInitBasis_apply {m k : Type*} [DecidableEq m] (e : k ↪ m) (r : m) (j : k) :
    locgInitBasis e r j = if r = e j then 1 else 0 := by rfl

/-- `locgInitBasis e` belongs to `Matrix.stiefelMatrixSet m k`. -/
theorem locgInitBasis_mem_stiefelMatrixSet {m k : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq k] (e : k ↪ m) :
    locgInitBasis e ∈ Matrix.stiefelMatrixSet m k := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j₁)]
  · simp [Matrix.one_apply, e.injective.eq_iff]
  · intro r _ hr; simp [hr]
  · exact fun h ↦ absurd (Finset.mem_univ (e j₁)) h

/-- When the `e`-indexed columns of `W` equal `P_cur`, `W * locgInitBasis e = P_cur`. -/
theorem mul_locgInitBasis_eq {n m k : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix n m ℝ} {P_cur : Matrix n k ℝ} {e : k ↪ m}
    (hWP : ∀ i j, W i (e j) = P_cur i j) :
    W * locgInitBasis e = P_cur := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [hWP i j]
  · intro r _ hr; simp [hr]
  · exact fun h ↦ absurd (Finset.mem_univ (e j)) h

/-- Any `Z_opt ∈ Matrix.stiefelMatrixSet m k` improving `locgReducedObj f W` over
`locgInitBasis e` produces `W * Z_opt ∈ Matrix.stiefelMatrixSet n k` with
`f P_cur ≤ f (W * Z_opt)`. -/
theorem locgStep_mem_stiefel_and_obj_le {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [DecidableEq k] (f : Matrix n k ℝ → ℝ) {W : Matrix n m ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet n m) {P_cur : Matrix n k ℝ} {e : k ↪ m}
    (hWP : ∀ i j, W i (e j) = P_cur i j) {Z_opt : Matrix m k ℝ}
    (hZ_opt : Z_opt ∈ Matrix.stiefelMatrixSet m k)
    (hstep : locgReducedObj f W (locgInitBasis e) ≤ locgReducedObj f W Z_opt) :
    W * Z_opt ∈ Matrix.stiefelMatrixSet n k ∧ f P_cur ≤ f (W * Z_opt) := by
  refine ⟨?_, by simpa only [locgReducedObj_apply, mul_locgInitBasis_eq hWP] using hstep⟩
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ,
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hW), Matrix.one_mul,
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hZ_opt)]

end LOCGAcceleration

/-! ### 3. Multi-trace `p`-power regularization (`0 < p ≤ 1`) -/

section MultiPowerRegularization

/-- Exact multi-trace `p`-power regularized objective
`g P - ∑ i, α_vec i * (tr(Pᵀ A_i P)) ^ p`. -/
noncomputable def multiPowerRegObj {μ n k : Type*} [Fintype μ] [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p : ℝ)
    (P : Matrix n k ℝ) : ℝ :=
  g P - ∑ i : μ, α_vec i * ((Pᵀ * A_fam i * P).trace) ^ p

theorem multiPowerRegObj_def {μ n k : Type*} [Fintype μ] [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p : ℝ)
    (P : Matrix n k ℝ) :
    multiPowerRegObj g α_vec A_fam p P =
      g P - ∑ i : μ, α_vec i * ((Pᵀ * A_fam i * P).trace) ^ p := by rfl

@[simp, grind =]
theorem multiPowerRegObj_apply {μ n k : Type*} [Fintype μ] [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p : ℝ)
    (P : Matrix n k ℝ) :
    multiPowerRegObj g α_vec A_fam p P =
      g P - ∑ i : μ, α_vec i * ((Pᵀ * A_fam i * P).trace) ^ p := by rfl

/-- Smoothed multi-trace `p`-power regularized objective with shift `ε₀ ^ 2`. -/
noncomputable def smoothedMultiPowerRegObj {μ n k : Type*} [Fintype μ] [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p ε₀ : ℝ)
    (P : Matrix n k ℝ) : ℝ :=
  g P - ∑ i : μ, α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ p

theorem smoothedMultiPowerRegObj_def {μ n k : Type*} [Fintype μ] [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p ε₀ : ℝ)
    (P : Matrix n k ℝ) :
    smoothedMultiPowerRegObj g α_vec A_fam p ε₀ P =
      g P - ∑ i : μ, α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ p := by rfl

@[simp, grind =]
theorem smoothedMultiPowerRegObj_apply {μ n k : Type*} [Fintype μ] [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p ε₀ : ℝ)
    (P : Matrix n k ℝ) :
    smoothedMultiPowerRegObj g α_vec A_fam p ε₀ P =
      g P - ∑ i : μ, α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ p := by rfl

/-- At `ε₀ = 0`, `smoothedMultiPowerRegObj` reduces to `multiPowerRegObj`. -/
theorem smoothedMultiPowerRegObj_zero {μ n k : Type*} [Fintype μ] [Fintype n] [Fintype k]
    (g : Matrix n k ℝ → ℝ) (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p : ℝ)
    (P : Matrix n k ℝ) :
    smoothedMultiPowerRegObj g α_vec A_fam p 0 P = multiPowerRegObj g α_vec A_fam p P := by
  simp [smoothedMultiPowerRegObj_apply, multiPowerRegObj_apply]

/-- Symmetric NEPv matrix map for smoothed multi-trace `p`-power regularization. -/
noncomputable def smoothedMultiPowerNEPvMatrix {ι μ n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype n] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ)
    (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p ε₀ : ℝ) (P : Matrix n k ℝ) : Matrix n n ℝ :=
  compositeNEPvMatrix ψ T₀ H_fam P -
    ∑ i : μ, (2 * p * α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ (p - 1)) • A_fam i

theorem smoothedMultiPowerNEPvMatrix_def {ι μ n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype n] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ)
    (α_vec : μ → ℝ) (A_fam : μ → Matrix n n ℝ) (p ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedMultiPowerNEPvMatrix ψ T₀ H_fam α_vec A_fam p ε₀ P =
      compositeNEPvMatrix ψ T₀ H_fam P -
        ∑ i : μ, (2 * p * α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ (p - 1)) • A_fam i := by
  rfl

/-- Symmetry of `smoothedMultiPowerNEPvMatrix` when `H_fam` and `A_fam` take symmetric values. -/
theorem isSymm_smoothedMultiPowerNEPvMatrix {ι μ n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype n] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ}
    (α_vec : μ → ℝ) {A_fam : μ → Matrix n n ℝ} (p ε₀ : ℝ) {P : Matrix n k ℝ}
    (hH : ∀ r, (H_fam r P).IsSymm) (hA : ∀ i, (A_fam i).IsSymm) :
    (smoothedMultiPowerNEPvMatrix ψ T₀ H_fam α_vec A_fam p ε₀ P).IsSymm := by
  rw [smoothedMultiPowerNEPvMatrix_def]
  refine (isSymm_compositeNEPvMatrix ψ T₀ hH).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hA i).eq]

private lemma rpow_sub_le_mul_rpow_sub_one_mul {u v p : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    u ^ p - v ^ p ≤ p * v ^ (p - 1) * (u - v) := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1)
    (div_pos hu hv).le zero_le_one (add_sub_cancel p 1)
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_pos_of_pos hv p).le
  have hlhs : (u / v) ^ p * v ^ p = u ^ p := by
    rw [← Real.mul_rpow (div_pos hu hv).le hv.le, div_mul_cancel₀ u hv.ne']
  have hrhs : (p * (u / v) + (1 - p)) * v ^ p = v ^ p + p * v ^ (p - 1) * (u - v) := by
    rw [Real.rpow_sub_one hv.ne' p]; field_simp [hv.ne']; ring
  linarith

private lemma trace_transpose_mul_mul_nonneg_of_posSemidef {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (M : Matrix n k ℝ) :
    0 ≤ (Mᵀ * A * M).trace := by
  have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp hA
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  let c : n → ℝ := fun r ↦ M r j
  have hdiag : (Mᵀ * A * M) j j = star c ⬝ᵥ (A *ᵥ c) := by
    simp only [c, star_trivial, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [Matrix.diag_apply, hdiag]
  exact hpsd.2 c

/-- `smoothedMultiPowerRegObj` satisfies `NEPvAnsatz` with `smoothedMultiPowerNEPvMatrix` and
`ω = 1 / 2` when `0 < p ≤ 1`, `0 ≤ α_vec i`, `(A_fam i).PosSemidef`, and `ε₀ ≠ 0`. -/
theorem smoothedMultiPowerRegObj_nepvAnsatz
    {ι μ n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [Fintype n] [Fintype k]
    [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {T₀ : Matrix n k ℝ → ι → ℝ}
    {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ} {ℙ_set : Set (Matrix n k ℝ)}
    {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α_vec : μ → ℝ} (hα : ∀ i, 0 ≤ α_vec i)
    {A_fam : μ → Matrix n n ℝ} (hA : ∀ i, (A_fam i).PosSemidef)
    {p ε₀ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedMultiPowerRegObj (ψ ∘ T₀) α_vec A_fam p ε₀)
      (smoothedMultiPowerNEPvMatrix ψ T₀ H_fam α_vec A_fam p ε₀) ℙ_set (1 / 2) := by
  have hans_g := nepvAnsatz_comp_convex hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg
  obtain ⟨hsub, _, _, hsymm_fam, _, _⟩ := (isAtomicNEPvFamily_def _ _ _ _ _ _).mp hfam
  have hA_symm : ∀ i, (A_fam i).IsSymm := fun i ↦ by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hA i).isHermitian.eq
  refine nepvAnsatz_iff.mpr ⟨hsub, by norm_num,
    fun P hP ↦ isSymm_smoothedMultiPowerNEPvMatrix ψ T₀ α_vec p ε₀
      (fun r ↦ hsymm_fam r P hP) hA_symm,
    fun P_hat hP_hat P hP η htr ↦ ?_⟩
  let R : Matrix n n ℝ :=
    ∑ i : μ, (2 * p * α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ (p - 1)) • A_fam i
  have htr_R : ∀ M : Matrix n k ℝ, (Mᵀ * R * M).trace =
      ∑ i : μ, 2 * p * α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ (p - 1) *
        (Mᵀ * A_fam i * M).trace := fun M ↦ by
    simp only [R, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  set η_R : ℝ := (P_hatᵀ * R * P_hat).trace - (Pᵀ * R * P).trace
  have htr_g : (Pᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P).trace + (η + η_R) ≤
      (P_hatᵀ * compositeNEPvMatrix ψ T₀ H_fam P * P_hat).trace := by
    have hexp : ∀ M : Matrix n k ℝ,
        (Mᵀ * smoothedMultiPowerNEPvMatrix ψ T₀ H_fam α_vec A_fam p ε₀ P * M).trace =
          (Mᵀ * compositeNEPvMatrix ψ T₀ H_fam P * M).trace - (Mᵀ * R * M).trace := fun M ↦ by
      rw [smoothedMultiPowerNEPvMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    linarith [hexp P, hexp P_hat]
  obtain ⟨Q, hQ, hPQ, hg_step⟩ := (nepvAnsatz_iff.mp hans_g).2.2.2 hP_hat hP (η + η_R) htr_g
  refine ⟨Q, hQ, hPQ, ?_⟩
  have hreg_le :
      (∑ i : μ, α_vec i * (((P_hat * Q)ᵀ * A_fam i * (P_hat * Q)).trace + ε₀ ^ 2) ^ p) -
        (∑ i : μ, α_vec i * ((Pᵀ * A_fam i * P).trace + ε₀ ^ 2) ^ p) ≤ (1 / 2 : ℝ) * η_R := by
    dsimp only [η_R]
    rw [htr_R P_hat, htr_R P, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [trace_transpose_mul_mul_orthogonal (A_fam i) P_hat hQ, ← mul_sub]
    have hu : 0 < (P_hatᵀ * A_fam i * P_hat).trace + ε₀ ^ 2 :=
      add_pos_of_nonneg_of_pos (trace_transpose_mul_mul_nonneg_of_posSemidef (hA i) P_hat)
        (sq_pos_of_ne_zero hε₀)
    have hv : 0 < (Pᵀ * A_fam i * P).trace + ε₀ ^ 2 :=
      add_pos_of_nonneg_of_pos (trace_transpose_mul_mul_nonneg_of_posSemidef (hA i) P)
        (sq_pos_of_ne_zero hε₀)
    linarith [mul_le_mul_of_nonneg_left (rpow_sub_le_mul_rpow_sub_one_mul hu hv hp0 hp1) (hα i)]
  rw [smoothedMultiPowerRegObj_apply, smoothedMultiPowerRegObj_apply]
  dsimp only [Function.comp_apply] at hg_step ⊢
  linarith

/-- Maximizer NEPv and top-eigenvalue optimality for `smoothedMultiPowerRegObj`. -/
theorem isMaxOn_smoothedMultiPowerRegObj_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι μ n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {ψ : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}
    {T₀ : Matrix n k ℝ → ι → ℝ} {H_fam : ι → Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {β_fam : ι → ℝ} {isEq : ι → Prop}
    (hfam : IsAtomicNEPvFamily T₀ H_fam ℙ_set 2 β_fam isEq)
    (hT₀_mem : ∀ P ∈ ℙ_set, T₀ P ∈ D) (hψ_cvx : ConvexOn ℝ D ψ)
    (hψ_diff : ∀ P ∈ ℙ_set, DifferentiableAt ℝ ψ (T₀ P))
    (hψ_nonneg : ∀ P ∈ ℙ_set, ∀ r, ¬ isEq r → 0 ≤ partialDeriv ψ r (T₀ P))
    {α_vec : μ → ℝ} (hα : ∀ i, 0 ≤ α_vec i)
    {A_fam : μ → Matrix n n ℝ} (hA : ∀ i, (A_fam i).PosSemidef)
    {p ε₀ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε₀ : ε₀ ≠ 0)
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ ℙ_set)
    (hmax : IsMaxOn (smoothedMultiPowerRegObj (ψ ∘ T₀) α_vec A_fam p ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    IsNEPvSolution (smoothedMultiPowerNEPvMatrix ψ T₀ H_fam α_vec A_fam p ε₀) P_star ∧
      ∀ (hH : (smoothedMultiPowerNEPvMatrix ψ T₀ H_fam α_vec A_fam p ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * smoothedMultiPowerNEPvMatrix ψ T₀ H_fam α_vec A_fam p ε₀ P_star *
          P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hans := smoothedMultiPowerRegObj_nepvAnsatz hfam hT₀_mem hψ_cvx hψ_diff hψ_nonneg
    hα hA hp0 hp1 hε₀
  have hsub : ℙ_set ⊆ Matrix.stiefelMatrixSet n k := (nepvAnsatz_iff.mp hans).1
  exact isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hP_mem
    (isMaxOn_iff.mpr fun Q hQ ↦ isMaxOn_iff.mp hmax Q (hsub hQ))

/-- Specializing `multiPowerRegObj` at `μ = n`, `p = 1 / 2`, `α_vec = fun _ ↦ α`, and
`A_fam = rowRankOne` recovers `regObj g α`. -/
theorem multiPowerRegObj_one_half_rowRankOne {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (g : Matrix n k ℝ → ℝ) (α : ℝ) (P : Matrix n k ℝ) :
    multiPowerRegObj g (fun _ : n ↦ α) rowRankOne (1 / 2) P = regObj g α P := by
  rw [multiPowerRegObj_apply, regObj_apply, ← Finset.mul_sum,
    rowL2L1Norm_eq_sum_sqrt_trace_rowRankOne]
  simp_rw [Real.sqrt_eq_rpow]

/-- Specializing `smoothedMultiPowerRegObj` at `μ = n`, `p = 1 / 2`, `α_vec = fun _ ↦ α`, and
`A_fam = rowRankOne` recovers `smoothedRegObj g α ε₀`. -/
theorem smoothedMultiPowerRegObj_one_half_rowRankOne {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (g : Matrix n k ℝ → ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedMultiPowerRegObj g (fun _ : n ↦ α) rowRankOne (1 / 2) ε₀ P =
      smoothedRegObj g α ε₀ P := by
  rw [smoothedMultiPowerRegObj_apply, smoothedRegObj_apply, ← Finset.mul_sum,
    smoothedRowL2L1_eq_sum_sqrt_trace]
  simp_rw [Real.sqrt_eq_rpow]

/-- Specializing `smoothedMultiPowerNEPvMatrix` at `μ = n`, `p = 1 / 2`, `α_vec = fun _ ↦ α`, and
`A_fam = rowRankOne` recovers `smoothedNEPvMatrix ψ T₀ H_fam α ε₀`. -/
theorem smoothedMultiPowerNEPvMatrix_one_half_rowRankOne {ι n k : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype k]
    (ψ : (ι → ℝ) → ℝ) (T₀ : Matrix n k ℝ → ι → ℝ)
    (H_fam : ι → Matrix n k ℝ → Matrix n n ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    smoothedMultiPowerNEPvMatrix ψ T₀ H_fam (fun _ : n ↦ α) rowRankOne (1 / 2) ε₀ P =
      smoothedNEPvMatrix ψ T₀ H_fam α ε₀ P := by
  rw [smoothedMultiPowerNEPvMatrix_def, smoothedNEPvMatrix_def, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hexp : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
  rw [hexp, ← Real.inv_sqrt_eq_rpow]
  ring

end MultiPowerRegularization

end Papers.arxiv_2609_26675
