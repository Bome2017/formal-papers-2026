module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2604_16041.Minimality
public import Papers.arxiv_2604_16041.NormSubdifferentials

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Birkhoff–James Orthogonality, $\mathcal{B}$-Minimality via Subdifferentials, and Examples

Birkhoff–James characterization of $\mathcal{B}$-minimality, sum form of the right-sided
directional derivative of $\lambda_{\max}(A(x))$, unconditional Fermat optimality rule for the
spectral-norm minimization problem, five-way equivalence between $\mathcal{B}$-minimality,
subdifferentials, superdifferentials, moments, and compressed joint numerical ranges in the
balanced spectral regime, and a concrete non-commutative $M_2(\mathbb{C}) \oplus \mathbb{C}$
verification.

## Main declarations

- **Birkhoff–James orthogonality**: `isMinimal_iff_birkhoffJames`.
- **Directional derivative sum form**: `compressSubspaceMatrix_sum_ofReal_smul`,
  `tendsto_maxEigenvalue_affineMatrix_slope_eq_sum`.
- **Unconditional Fermat optimality**:
  `zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal`.
- **Balanced $\mathcal{B}$-minimality and subdifferential equivalences**:
  `isMinimal_subdifferential_tfae`, `isMinimal_subdifferential_superdiff_tfae`,
  `isMinimal_iff_zero_mem_add_subdifferential_neg_minEigenvalue`,
  `isMinimal_iff_subdifferential_max_inter_superdifferential_min_nonempty`.
- **Non-commutative $M_2(\mathbb{C}) \oplus \mathbb{C}$ non-vacuity check**:
  `blockM2CAlgebra`, `blockM2CBasis`, `blockM2CMatrix`, `one_mem_blockM2CAlgebra`,
  `blockM2CAlgebra_noncommutative`, `blockM2CBasis_isOrthonormalHermitianBasis`,
  `blockM2CMatrix_isMinimal`, `blockM2CMatrix_nonvacuity`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`:
- Section 1 (Birkhoff–James orthogonality remark): `isMinimal_iff_birkhoffJames`.
- Section 3 (`\label{partial der}`): `compressSubspaceMatrix_sum_ofReal_smul`,
  `tendsto_maxEigenvalue_affineMatrix_slope_eq_sum`.
- Section 3 (`\label{teo equiv subdif, momentos, etc para matrices}`):
  `zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal`,
  `isMinimal_subdifferential_tfae`, `isMinimal_subdifferential_superdiff_tfae`,
  `isMinimal_iff_zero_mem_add_subdifferential_neg_minEigenvalue`,
  `isMinimal_iff_subdifferential_max_inter_superdifferential_min_nonempty`.

## Formalization notes

The five-way subdifferential equivalence in Section 3 assumes `(1 : Matrix ι ι ℂ) ∈ ℬ`
(explicitly included here via `h1`) and holds including the zero-matrix case `affineMatrix A₀ B x
= 0`, with the superdifferential / `-λ_min` formulation documented in
`README.md#formalization-notes`. The Fermat equivalence
`zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal` holds unconditionally without
`[Nonempty ι]`, `1 ∈ ℬ`, or balanced extreme eigenvalues.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2604_16041

open scoped Matrix.Norms.L2Operator Pointwise Topology

/-! ### 1. Birkhoff–James Orthogonality and Directional Derivative Sum Form -/

section BirkhoffJamesAndDirectional

/-- A matrix `A` is `ℬ`-minimal if and only if `A` is Birkhoff–James orthogonal to every
`B ∈ ℬ` in the spectral (`L2Operator`) norm: `‖A‖ ≤ ‖A + c • B‖` for all `B ∈ ℬ` and `c : ℂ`. -/
theorem isMinimal_iff_birkhoffJames {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ} :
    IsMinimal ℬ A ↔ ∀ B ∈ ℬ, ∀ c : ℂ, ‖A‖ ≤ ‖A + c • B‖ := by
  rw [IsMinimal_def]
  refine ⟨fun h B hB c ↦ h (c • B) (SMulMemClass.smul_mem c hB), fun h B hB ↦ ?_⟩
  simpa using h B hB 1

/-- Compression of a real linear combination `∑ k, (w k : ℂ) • B k` along an orthonormal basis `b`
commutes with the sum and real scalar multiplication. -/
theorem compressSubspaceMatrix_sum_ofReal_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (w : Fin t → ℝ) (B : Fin t → Matrix ι ι ℂ) :
    compressSubspaceMatrix b (∑ k, (w k : ℂ) • B k) =
      ∑ k, (w k : ℂ) • compressSubspaceMatrix b (B k) :=
  compressSubspaceMatrix_sum_smul b w B

/-- Right-sided directional derivative of `x ↦ maxEigenvalue (affineMatrix A₀ B x)` in direction
`w` expressed as `maxEigenvalue (∑ k, (w k : ℂ) • compressSubspaceMatrix b (B k))`. -/
theorem tendsto_maxEigenvalue_affineMatrix_slope_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x w : Fin t → ℝ) {s : ℕ}
    (b : OrthonormalBasis (Fin s) ℂ (maxEigenspace (affineMatrix A₀ B x))) :
    Filter.Tendsto (fun r : ℝ ↦
        (maxEigenvalue (affineMatrix A₀ B (x + r • w)) -
          maxEigenvalue (affineMatrix A₀ B x)) / r) (𝓝[>] 0)
      (𝓝 (maxEigenvalue (∑ k, (w k : ℂ) • compressSubspaceMatrix b (B k)))) := by
  rw [← compressSubspaceMatrix_sum_ofReal_smul b w B]
  exact tendsto_maxEigenvalue_affineMatrix_slope hA₀ hB x w b

end BirkhoffJamesAndDirectional

/-! ### 2. Unconditional Fermat Optimality and Balanced Subdifferential Equivalences -/

section SubdifferentialMinimality

/-- Unconditional Fermat optimality rule for the spectral-norm approximation problem: `0` belongs
to the subdifferential of `y ↦ ‖affineMatrix A₀ B y‖` at `x` if and only if
`affineMatrix A₀ B x` is `ℬ`-minimal, without requiring `[Nonempty ι]`, `1 ∈ ℬ`, or balanced
extreme eigenvalues. -/
theorem zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    (x : Fin t → ℝ) :
    (0 : Fin t → ℝ) ∈ TauCeti.subdifferential (realDotPairing t)
        (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x ↔
      IsMinimal ℬ (affineMatrix A₀ B x) := by
  rw [TauCeti.mem_subdifferential_coe_iff_isMinOn_sub]
  simp only [map_zero, sub_zero, isMinOn_iff, Set.mem_univ, forall_const]
  rw [isMinimal_iff_forall_isHermitian (isHermitian_affineMatrix hA₀ hB.isHermitian x)]
  constructor
  · intro hmin C hC hCherm
    let c : Fin t → ℝ := fun k ↦ ((C * B k).trace).re
    have hC_eq : C = ∑ k, (c k : ℂ) • B k :=
      eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis hB hC hCherm
    have haff : affineMatrix A₀ B (x + c) = affineMatrix A₀ B x + C := by
      simpa [one_smul, hC_eq] using affineMatrix_add_smul A₀ B x c 1
    exact haff ▸ hmin (x + c)
  · intro hmin y
    let C : Matrix ι ι ℂ := ∑ k, (((y - x) k : ℝ) : ℂ) • B k
    have hC_mem : C ∈ ℬ := sum_mem fun k _ ↦ SMulMemClass.smul_mem _ (hB.mem k)
    have hC_herm : C.IsHermitian := isHermitian_sum_ofReal_smul (y - x) hB.isHermitian
    have haff : affineMatrix A₀ B y = affineMatrix A₀ B x + C := by
      have h := affineMatrix_add_smul A₀ B x (y - x) 1
      rw [one_smul, add_sub_cancel, one_smul] at h
      exact h
    exact haff ▸ hmin C hC_mem hC_herm

private lemma maxEigenvalue_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    maxEigenvalue (0 : Matrix ι ι ℂ) = 0 := by
  have hnorm := l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue
    (isHermitian_zero (n := ι) (α := ℂ))
  have hle := minEigenvalue_le_maxEigenvalue (0 : Matrix ι ι ℂ)
  rw [norm_zero] at hnorm
  have hmax_le : maxEigenvalue (0 : Matrix ι ι ℂ) ≤ 0 := hnorm ▸ le_max_left _ _
  have hneg_min_le : -minEigenvalue (0 : Matrix ι ι ℂ) ≤ 0 := hnorm ▸ le_max_right _ _
  linarith

private lemma minEigenvalue_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    minEigenvalue (0 : Matrix ι ι ℂ) = 0 := by
  rw [minEigenvalue_eq_neg_maxEigenvalue_neg, neg_zero, maxEigenvalue_zero, neg_zero]

private lemma maxEigenspace_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    maxEigenspace (0 : Matrix ι ι ℂ) = ⊤ := by
  ext v
  simp [maxEigenvalue_zero]

private lemma minEigenspace_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    minEigenspace (0 : Matrix ι ι ℂ) = ⊤ := by
  ext v
  simp [minEigenvalue_zero]

private lemma subspaceMoment_top_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℕ} (B : Fin t → Matrix ι ι ℂ) :
    (subspaceMoment (⊤ : Submodule ℂ (EuclideanSpace ℂ ι)) B).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let q : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ (1 : ℂ)
  have hq1 : ‖q‖ = 1 := by simp [q]
  rw [subspaceMoment_eq_image_subspaceDensityMatrices]
  exact ⟨coordProjMap B (rankOneDensity q), rankOneDensity q,
    rankOneDensity_mem_subspaceDensityMatrices Submodule.mem_top hq1, rfl⟩

/-- Five-way equivalence for `ℬ`-minimality of a balanced affine Hermitian pencil `A(x)`
(`maxEigenvalue (A x) = -minEigenvalue (A x)` when `1 ∈ ℬ`) in terms of the spectral-norm
subdifferential, sum of `maxEigenvalue` and `-minEigenvalue` subdifferentials, extreme eigenspace
moments, compressed joint numerical ranges, and `ℬ`-minimality. -/
theorem isMinimal_subdifferential_tfae {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian) (x : Fin t → ℝ)
    (hbal : maxEigenvalue (affineMatrix A₀ B x) = -minEigenvalue (affineMatrix A₀ B x)) :
    List.TFAE
      [(0 : Fin t → ℝ) ∈ TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x,
       (0 : Fin t → ℝ) ∈ TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x +
        TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ ((-minEigenvalue (affineMatrix A₀ B y) : ℝ) : EReal)) x,
       (subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B ∩
          subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B).Nonempty,
       jointNumericalRangeDensity (fun k ↦
          projMatrix (maxEigenspace (affineMatrix A₀ B x)) * B k *
            projMatrix (maxEigenspace (affineMatrix A₀ B x))) ∩
        jointNumericalRangeDensity (fun k ↦
          projMatrix (minEigenspace (affineMatrix A₀ B x)) * B k *
            projMatrix (minEigenspace (affineMatrix A₀ B x))) ≠ {(0 : Fin t → ℝ)},
       IsMinimal ℬ (affineMatrix A₀ B x)] := by
  have hAx := isHermitian_affineMatrix hA₀ hB.isHermitian x
  tfae_have 1 ↔ 5 := zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal hB hA₀ x
  tfae_have 2 ↔ 3 := by
    rw [subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB.isHermitian x,
      subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment hA₀ hB.isHermitian x,
      Set.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rw [Set.mem_neg] at hb
      exact ⟨a, ha, (eq_neg_of_add_eq_zero_left hab) ▸ hb⟩
    · rintro ⟨w, hw_max, hw_min⟩
      exact ⟨w, hw_max, -w, Set.mem_neg.mpr (by simpa using hw_min), add_neg_cancel w⟩
  by_cases h0 : affineMatrix A₀ B x = 0
  · have h3 : (subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B ∩
        subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B).Nonempty := by
      rw [h0, maxEigenspace_zero, minEigenspace_zero, Set.inter_self]
      exact subspaceMoment_top_nonempty B
    have h4 : jointNumericalRangeDensity (fun k ↦
          projMatrix (maxEigenspace (affineMatrix A₀ B x)) * B k *
            projMatrix (maxEigenspace (affineMatrix A₀ B x))) ∩
        jointNumericalRangeDensity (fun k ↦
          projMatrix (minEigenspace (affineMatrix A₀ B x)) * B k *
            projMatrix (minEigenspace (affineMatrix A₀ B x))) ≠ {(0 : Fin t → ℝ)} := by
      rw [h0, maxEigenspace_zero, minEigenspace_zero, projMatrix_top, Set.inter_self]
      simp only [Matrix.one_mul, Matrix.mul_one]
      obtain ⟨w, hw⟩ := subspaceMoment_top_nonempty B
      have hw_jnr : w ∈ jointNumericalRangeDensity B :=
        subspaceMoment_subset_jointNumericalRangeDensity ⊤ B hw
      have hw_ne : w ≠ 0 := fun hw0 ↦
        zero_not_mem_subspaceMoment_of_one_mem h1 hB ⊤ (hw0 ▸ hw)
      intro heq
      exact hw_ne (Set.mem_singleton_iff.mp (heq ▸ hw_jnr))
    have h5 : IsMinimal ℬ (affineMatrix A₀ B x) := by
      rw [h0, IsMinimal_def]
      intro C _
      simp
    tfae_have 3 ↔ 4 := iff_of_true h3 h4
    tfae_have 3 ↔ 5 := iff_of_true h3 h5
    tfae_finish
  · have hnorm : ‖affineMatrix A₀ B x‖ = maxEigenvalue (affineMatrix A₀ B x) := by
      rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hAx, ← hbal, max_self]
    have hmax : maxEigenvalue (affineMatrix A₀ B x) = ‖affineMatrix A₀ B x‖ := hnorm.symm
    have hmin : minEigenvalue (affineMatrix A₀ B x) = -‖affineMatrix A₀ B x‖ := by linarith
    obtain ⟨hpos, hneg⟩ := (mem_spectrum_pos_and_neg_norm_iff_max_min hAx h0).mpr ⟨hmax, hmin⟩
    have htfae := isMinimal_tfae ℬ hAx h0 hpos hneg h1 hB
    tfae_have 3 ↔ 4 := htfae.out 3 1
    tfae_have 3 ↔ 5 := htfae.out 3 6
    tfae_finish

/-- Five-way equivalence for `ℬ`-minimality of a balanced affine Hermitian pencil `A(x)`
(`maxEigenvalue (A x) = -minEigenvalue (A x)` when `1 ∈ ℬ`), using the convex subdifferential of
`maxEigenvalue` and the concave superdifferential of `minEigenvalue`. -/
theorem isMinimal_subdifferential_superdiff_tfae
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian) (x : Fin t → ℝ)
    (hbal : maxEigenvalue (affineMatrix A₀ B x) = -minEigenvalue (affineMatrix A₀ B x)) :
    List.TFAE
      [(0 : Fin t → ℝ) ∈ TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x,
       (0 : Fin t → ℝ) ∈ TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x -
        superdifferential (realDotPairing t)
          (fun y ↦ minEigenvalue (affineMatrix A₀ B y)) x,
       (subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B ∩
          subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B).Nonempty,
       jointNumericalRangeDensity (fun k ↦
          projMatrix (maxEigenspace (affineMatrix A₀ B x)) * B k *
            projMatrix (maxEigenspace (affineMatrix A₀ B x))) ∩
        jointNumericalRangeDensity (fun k ↦
          projMatrix (minEigenspace (affineMatrix A₀ B x)) * B k *
            projMatrix (minEigenspace (affineMatrix A₀ B x))) ≠ {(0 : Fin t → ℝ)},
       IsMinimal ℬ (affineMatrix A₀ B x)] := by
  have htfae := isMinimal_subdifferential_tfae ℬ hB h1 hA₀ x hbal
  tfae_have 1 ↔ 3 := htfae.out 1 3
  tfae_have 3 ↔ 4 := htfae.out 3 4
  tfae_have 4 ↔ 5 := htfae.out 4 5
  tfae_have 2 ↔ 3 := by
    rw [subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB.isHermitian x,
      superdifferential_minEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB.isHermitian x,
      Set.mem_sub]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨a, ha, (sub_eq_zero.mp hab) ▸ hb⟩
    · rintro ⟨w, hw_max, hw_min⟩
      exact ⟨w, hw_max, w, hw_min, sub_self w⟩
  tfae_finish

/-- For a balanced affine Hermitian pencil `A(x)` and a unital subalgebra `ℬ`, `A(x)` is
`ℬ`-minimal if and only if `0 ∈ ∂(λ_max ∘ A)(x) + ∂((-λ_min) ∘ A)(x)`. -/
theorem isMinimal_iff_zero_mem_add_subdifferential_neg_minEigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian) (x : Fin t → ℝ)
    (hbal : maxEigenvalue (affineMatrix A₀ B x) = -minEigenvalue (affineMatrix A₀ B x)) :
    IsMinimal ℬ (affineMatrix A₀ B x) ↔
      (0 : Fin t → ℝ) ∈ TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x +
        TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ ((-minEigenvalue (affineMatrix A₀ B y) : ℝ) : EReal)) x :=
  (isMinimal_subdifferential_tfae ℬ hB h1 hA₀ x hbal).out 5 2

/-- For a balanced affine Hermitian pencil `A(x)` and a unital subalgebra `ℬ`, `A(x)` is
`ℬ`-minimal if and only if the subdifferential of `λ_max ∘ A` at `x` intersects the
superdifferential of `λ_min ∘ A` at `x`. -/
theorem isMinimal_iff_subdifferential_max_inter_superdifferential_min_nonempty
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian) (x : Fin t → ℝ)
    (hbal : maxEigenvalue (affineMatrix A₀ B x) = -minEigenvalue (affineMatrix A₀ B x)) :
    IsMinimal ℬ (affineMatrix A₀ B x) ↔
      (TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x ∩
        superdifferential (realDotPairing t)
          (fun y ↦ minEigenvalue (affineMatrix A₀ B y)) x).Nonempty := by
  refine ((isMinimal_subdifferential_superdiff_tfae ℬ hB h1 hA₀ x hbal).out 5 2).trans ?_
  rw [Set.mem_sub]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, (sub_eq_zero.mp hab) ▸ hb⟩,
    fun ⟨w, hw1, hw2⟩ ↦ ⟨w, hw1, w, hw2, sub_self w⟩⟩

end SubdifferentialMinimality

/-! ### 3. Concrete Non-Commutative Unital $M_2(\mathbb{C}) \oplus \mathbb{C}$ Non-Vacuity -/

section NonCommutativeExample

/-- The unital non-commutative `C^*`-subalgebra `M₂(ℂ) ⊕ ℂ` inside `Matrix (Fin 3) (Fin 3) ℂ`,
consisting of block-diagonal matrices vanishing in entries `(0, 2)`, `(1, 2)`, `(2, 0)`, and
`(2, 1)`. -/
def blockM2CAlgebra : NonUnitalStarSubalgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {M | M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
    by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' {X Y} hX hY := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2,
        hY.1, hY.2.1, hY.2.2.1, hY.2.2.2, mul_zero, zero_mul, add_zero]
  smul_mem' c {X} hX := ⟨by simp [hX.1], by simp [hX.2.1], by simp [hX.2.2.1], by simp [hX.2.2.2]⟩
  star_mem' {X} hX := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.star_apply, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, star_zero]

/-- Definitional unfolding of `blockM2CAlgebra`. -/
theorem blockM2CAlgebra_def :
    (blockM2CAlgebra : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      {M | M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0} := by rfl

@[simp, grind =]
theorem mem_blockM2CAlgebra_iff {M : Matrix (Fin 3) (Fin 3) ℂ} :
    M ∈ blockM2CAlgebra ↔ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by rfl

/-- The identity matrix belongs to `blockM2CAlgebra`. -/
theorem one_mem_blockM2CAlgebra : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ blockM2CAlgebra := by
  rw [mem_blockM2CAlgebra_iff]
  simp

/-- `blockM2CAlgebra` is non-commutative. -/
theorem blockM2CAlgebra_noncommutative :
    ∃ X ∈ blockM2CAlgebra, ∃ Y ∈ blockM2CAlgebra, X * Y ≠ Y * X := by
  refine ⟨!![1, 0, 0; 0, 0, 0; 0, 0, 0], ?_, !![0, 1, 0; 0, 0, 0; 0, 0, 0], ?_, ?_⟩
  · simp
  · simp
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Explicit five-element orthonormal Hermitian basis of `blockM2CAlgebra`. -/
def blockM2CBasis : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  | 1 => !![0, 0, 0; 0, 1, 0; 0, 0, 0]
  | 2 => !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  | 3 => ((Real.sqrt 2)⁻¹ : ℂ) • !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | 4 => ((Real.sqrt 2)⁻¹ : ℂ) • !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]

/-- Definitional unfolding of `blockM2CBasis`. -/
theorem blockM2CBasis_def (k : Fin 5) :
    blockM2CBasis k = match k with
      | 0 => !![1, 0, 0; 0, 0, 0; 0, 0, 0]
      | 1 => !![0, 0, 0; 0, 1, 0; 0, 0, 0]
      | 2 => !![0, 0, 0; 0, 0, 0; 0, 0, 1]
      | 3 => ((Real.sqrt 2)⁻¹ : ℂ) • !![0, 1, 0; 1, 0, 0; 0, 0, 0]
      | 4 => ((Real.sqrt 2)⁻¹ : ℂ) • !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := by rfl

@[simp, grind =]
theorem blockM2CBasis_zero : blockM2CBasis 0 = !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by rfl

@[simp, grind =]
theorem blockM2CBasis_one : blockM2CBasis 1 = !![0, 0, 0; 0, 1, 0; 0, 0, 0] := by rfl

@[simp, grind =]
theorem blockM2CBasis_two : blockM2CBasis 2 = !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by rfl

@[simp, grind =]
theorem blockM2CBasis_three :
    blockM2CBasis 3 = ((Real.sqrt 2)⁻¹ : ℂ) • !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by rfl

@[simp, grind =]
theorem blockM2CBasis_four :
    blockM2CBasis 4 = ((Real.sqrt 2)⁻¹ : ℂ) • !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := by
  rfl

/-- `blockM2CBasis` is an orthonormal Hermitian basis of `blockM2CAlgebra`. -/
theorem blockM2CBasis_isOrthonormalHermitianBasis :
    IsOrthonormalHermitianBasis blockM2CAlgebra blockM2CBasis := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h33 : (blockM2CBasis 3 * blockM2CBasis 3).trace = 1 := by
    rw [blockM2CBasis_three, smul_mul_smul_comm, trace_smul, hs2, smul_eq_mul]
    simp only [trace, diag_apply, Fin.sum_univ_three, Fin.isValue, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, mul_zero, add_zero, mul_one, zero_add, Matrix.cons_val]
    norm_num
  have h44 : (blockM2CBasis 4 * blockM2CBasis 4).trace = 1 := by
    rw [blockM2CBasis_four, smul_mul_smul_comm, trace_smul, hs2, smul_eq_mul]
    simp only [trace, diag_apply, Fin.sum_univ_three, Fin.isValue, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_neg, neg_mul,
      Matrix.cons_val]
    norm_num [Complex.I_sq]
  have h34 : (blockM2CBasis 3 * blockM2CBasis 4).trace = 0 := by
    rw [blockM2CBasis_three, blockM2CBasis_four, smul_mul_smul_comm, trace_smul, hs2, smul_eq_mul]
    simp only [trace, diag_apply, Fin.sum_univ_three, Fin.isValue, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h43 : (blockM2CBasis 4 * blockM2CBasis 3).trace = 0 := by
    rw [blockM2CBasis_four, blockM2CBasis_three, smul_mul_smul_comm, trace_smul, hs2, smul_eq_mul]
    simp only [trace, diag_apply, Fin.sum_univ_three, Fin.isValue, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [IsOrthonormalHermitianBasis_def]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun X hX ↦ ?_⟩
  · fin_cases k <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
  · fin_cases j <;> fin_cases k <;>
    first
    | exact h33
    | exact h44
    | exact h34
    | exact h43
    | (simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; simp)
  · fin_cases k <;> simp
  · rw [mem_blockM2CAlgebra_iff] at hX
    let c : Fin 5 → ℂ
      | 0 => X 0 0
      | 1 => X 1 1
      | 2 => X 2 2
      | 3 => (Real.sqrt 2 : ℂ) * ((X 0 1 + X 1 0) / 2)
      | 4 => Complex.I * (Real.sqrt 2 : ℂ) * ((X 0 1 - X 1 0) / 2)
    have hc0 : c 0 = X 0 0 := rfl
    have hc1 : c 1 = X 1 1 := rfl
    have hc2 : c 2 = X 2 2 := rfl
    have hrt2_inv : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrt2
    have h01 : X 0 1 = c 3 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        -(c 4 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I)) := by
      symm
      calc c 3 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + -(c 4 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I))
          = ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((X 0 1 + X 1 0) / 2) -
              (Complex.I * Complex.I) * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                ((X 0 1 - X 1 0) / 2) := by dsimp [c]; ring
        _ = 1 * ((X 0 1 + X 1 0) / 2) - (-1) * 1 * ((X 0 1 - X 1 0) / 2) := by
            rw [hrt2_inv, Complex.I_mul_I]
        _ = X 0 1 := by ring
    have h10 : X 1 0 = c 3 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        c 4 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) := by
      symm
      calc c 3 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + c 4 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I)
          = ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((X 0 1 + X 1 0) / 2) +
              (Complex.I * Complex.I) * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                ((X 0 1 - X 1 0) / 2) := by dsimp [c]; ring
        _ = 1 * ((X 0 1 + X 1 0) / 2) + (-1) * 1 * ((X 0 1 - X 1 0) / 2) := by
            rw [hrt2_inv, Complex.I_mul_I]
        _ = X 1 0 := by ring
    have hsum : X = ∑ k : Fin 5, c k • blockM2CBasis k := by
      ext i j
      rw [Matrix.sum_apply, Fin.sum_univ_five]
      simp only [Matrix.smul_apply, smul_eq_mul, blockM2CBasis_zero, blockM2CBasis_one,
        blockM2CBasis_two, blockM2CBasis_three, blockM2CBasis_four]
      fin_cases i <;> fin_cases j
      · simpa using hc0.symm
      · simpa using h01
      · simpa using hX.1
      · simpa using h10
      · simpa using hc1.symm
      · simpa using hX.2.1
      · simpa using hX.2.2.1
      · simpa using hX.2.2.2
      · simpa using hc2.symm
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A concrete non-diagonal, nonzero, balanced Hermitian matrix `!![0, 0, 1; 0, 1/2, 0; 1, 0, 0]`
that is `blockM2CAlgebra`-minimal. -/
def blockM2CMatrix : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, (1 / 2 : ℂ), 0; 1, 0, 0]

/-- Definitional unfolding of `blockM2CMatrix`. -/
theorem blockM2CMatrix_def :
    blockM2CMatrix = !![0, 0, 1; 0, (1 / 2 : ℂ), 0; 1, 0, 0] := by rfl

@[simp, grind =]
theorem blockM2CMatrix_apply (i j : Fin 3) :
    blockM2CMatrix i j = !![0, 0, 1; 0, (1 / 2 : ℂ), 0; 1, 0, 0] i j := by rfl

/-- `blockM2CMatrix` is Hermitian. -/
theorem blockM2CMatrix_isHermitian : blockM2CMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `blockM2CMatrix` is nonzero and non-diagonal. -/
theorem blockM2CMatrix_ne_zero_and_nonDiagonal :
    blockM2CMatrix ≠ 0 ∧ ∃ i j : Fin 3, i ≠ j ∧ blockM2CMatrix i j ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, 0, 2, by decide, by simp⟩
  have h02 := congrFun (congrFun h0 0) 2
  simp at h02

/-- The Euclidean operator norm of `blockM2CMatrix` equals `1`. -/
theorem blockM2CMatrix_l2_opNorm : ‖blockM2CMatrix‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have hcoord (i : Fin 3) :
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix) v).ofLp i =
          blockM2CMatrix i 0 * v.ofLp 0 + blockM2CMatrix i 1 * v.ofLp 1 +
            blockM2CMatrix i 2 * v.ofLp 2 := by
      simpa [Fin.sum_univ_three] using
        Matrix.toEuclideanCLM_apply_apply (𝕜 := ℂ) blockM2CMatrix v i
    have h0 : ((Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix) v).ofLp 0 = v.ofLp 2 := by
      rw [hcoord 0]; simp
    have h1 : ((Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix) v).ofLp 1 =
        (1 / 2 : ℂ) * v.ofLp 1 := by
      rw [hcoord 1]; simp
    have h2 : ((Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix) v).ofLp 2 = v.ofLp 0 := by
      rw [hcoord 2]; simp
    change ‖((Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix) v).ofLp 0‖ ^ 2 +
        ‖((Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix) v).ofLp 1‖ ^ 2 +
        ‖((Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix) v).ofLp 2‖ ^ 2 ≤
      ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 + ‖v.ofLp 2‖ ^ 2
    rw [h0, h1, h2, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    nlinarith [sq_nonneg ‖v.ofLp 1‖]
  · simpa using Matrix.norm_apply_le_l2_opNorm blockM2CMatrix 0 2

private lemma blockM2CMatrix_re_inner_abs_le_one {v : EuclideanSpace ℂ (Fin 3)} (hv : ‖v‖ = 1) :
    |(⟪v, blockM2CMatrix.toEuclideanLin v⟫_ℂ).re| ≤ 1 := by
  calc |(⟪v, blockM2CMatrix.toEuclideanLin v⟫_ℂ).re|
      ≤ ‖⟪v, blockM2CMatrix.toEuclideanLin v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖blockM2CMatrix.toEuclideanLin v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖blockM2CMatrix‖ * ‖v‖) := by
        gcongr
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) blockM2CMatrix).le_opNorm v
    _ = 1 := by rw [hv, blockM2CMatrix_l2_opNorm, mul_one, mul_one]

/-- Extreme eigenvalues of `blockM2CMatrix` are `1` and `-1`, so `blockM2CMatrix` is balanced. -/
theorem blockM2CMatrix_balanced :
    maxEigenvalue (affineMatrix blockM2CMatrix blockM2CBasis 0) =
      -minEigenvalue (affineMatrix blockM2CMatrix blockM2CBasis 0) := by
  rw [affineMatrix_zero]
  let vpos : EuclideanSpace ℂ (Fin 3) := ((Real.sqrt 2)⁻¹ : ℂ) • !₂[1, 0, 1]
  let vneg : EuclideanSpace ℂ (Fin 3) := ((Real.sqrt 2)⁻¹ : ℂ) • !₂[1, 0, -1]
  have hvpos_norm : ‖vpos‖ = 1 := by
    have hsq : ‖vpos‖ ^ 2 = 1 := by
      dsimp only [vpos]
      rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, inv_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg vpos]
  have hvneg_norm : ‖vneg‖ = 1 := by
    have hsq : ‖vneg‖ ^ 2 = 1 := by
      dsimp only [vneg]
      rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, inv_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg vneg]
  have hvpos_eig : blockM2CMatrix.toEuclideanLin vpos = vpos := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [vpos]
  have hvneg_eig : blockM2CMatrix.toEuclideanLin vneg = -vneg := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [vneg]
  have : Nonempty {v : EuclideanSpace ℂ (Fin 3) // ‖v‖ = 1} := ⟨⟨vpos, hvpos_norm⟩⟩
  have hmax : maxEigenvalue blockM2CMatrix = 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxEigenvalue_def]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      exact (abs_le.mp (blockM2CMatrix_re_inner_abs_le_one hv)).2
    · have hre : (⟪vpos, blockM2CMatrix.toEuclideanLin vpos⟫_ℂ).re = 1 := by
        rw [hvpos_eig, inner_self_eq_norm_sq_to_K, hvpos_norm]
        simp
      exact hre ▸ le_maxEigenvalue_of_norm_eq_one blockM2CMatrix hvpos_norm
  have hmin : minEigenvalue blockM2CMatrix = -1 := by
    refine le_antisymm ?_ ?_
    · have hre : (⟪vneg, blockM2CMatrix.toEuclideanLin vneg⟫_ℂ).re = -1 := by
        rw [hvneg_eig, inner_neg_right, inner_self_eq_norm_sq_to_K, hvneg_norm]
        simp
      exact hre ▸ minEigenvalue_le_of_norm_eq_one blockM2CMatrix hvneg_norm
    · rw [minEigenvalue_def]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      exact (abs_le.mp (blockM2CMatrix_re_inner_abs_le_one hv)).1
  rw [hmax, hmin, neg_neg]

/-- `blockM2CMatrix` is `blockM2CAlgebra`-minimal. -/
theorem blockM2CMatrix_isMinimal : IsMinimal blockM2CAlgebra blockM2CMatrix := by
  rw [IsMinimal_def]
  intro C hC
  rw [mem_blockM2CAlgebra_iff] at hC
  calc ‖blockM2CMatrix‖
      = 1 := blockM2CMatrix_l2_opNorm
    _ = ‖(blockM2CMatrix + C) 0 2‖ := by simp [hC.1]
    _ ≤ ‖blockM2CMatrix + C‖ := Matrix.norm_apply_le_l2_opNorm (blockM2CMatrix + C) 0 2

/-- Joint intended-domain non-vacuity check: on the non-commutative unital star-subalgebra
`blockM2CAlgebra ⊂ M₃(ℂ)`, the orthonormal Hermitian basis `blockM2CBasis`, and the nonzero
non-diagonal balanced `blockM2CAlgebra`-minimal matrix `blockM2CMatrix` at `x = 0`, all five
equivalent conditions of `isMinimal_subdifferential_tfae` hold jointly. -/
theorem blockM2CMatrix_nonvacuity :
    (0 : Fin 5 → ℝ) ∈ TauCeti.subdifferential (realDotPairing 5)
        (fun y ↦ (‖affineMatrix blockM2CMatrix blockM2CBasis y‖ : EReal)) 0 ∧
      (0 : Fin 5 → ℝ) ∈ TauCeti.subdifferential (realDotPairing 5)
          (fun y ↦ (maxEigenvalue (affineMatrix blockM2CMatrix blockM2CBasis y) : EReal)) 0 +
        TauCeti.subdifferential (realDotPairing 5)
          (fun y ↦ ((-minEigenvalue (affineMatrix blockM2CMatrix blockM2CBasis y) : ℝ) : EReal))
          0 ∧
      (subspaceMoment (maxEigenspace (affineMatrix blockM2CMatrix blockM2CBasis 0))
          blockM2CBasis ∩
        subspaceMoment (minEigenspace (affineMatrix blockM2CMatrix blockM2CBasis 0))
          blockM2CBasis).Nonempty ∧
      jointNumericalRangeDensity (fun k ↦
          projMatrix (maxEigenspace (affineMatrix blockM2CMatrix blockM2CBasis 0)) *
            blockM2CBasis k *
            projMatrix (maxEigenspace (affineMatrix blockM2CMatrix blockM2CBasis 0))) ∩
        jointNumericalRangeDensity (fun k ↦
          projMatrix (minEigenspace (affineMatrix blockM2CMatrix blockM2CBasis 0)) *
            blockM2CBasis k *
            projMatrix (minEigenspace (affineMatrix blockM2CMatrix blockM2CBasis 0))) ≠
          {(0 : Fin 5 → ℝ)} ∧
      IsMinimal blockM2CAlgebra (affineMatrix blockM2CMatrix blockM2CBasis 0) := by
  have htfae := isMinimal_subdifferential_tfae blockM2CAlgebra
    blockM2CBasis_isOrthonormalHermitianBasis one_mem_blockM2CAlgebra
    blockM2CMatrix_isHermitian 0 blockM2CMatrix_balanced
  have h5 : IsMinimal blockM2CAlgebra (affineMatrix blockM2CMatrix blockM2CBasis 0) := by
    simpa [affineMatrix_zero] using blockM2CMatrix_isMinimal
  exact ⟨(htfae.out 5 1).mp h5, (htfae.out 5 2).mp h5, (htfae.out 5 3).mp h5,
    (htfae.out 5 4).mp h5, h5⟩

end NonCommutativeExample

end Papers.arxiv_2604_16041

end
