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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2604_16041.Minimality

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Best Approximants, Diagonal Basis Changes, and Concrete Examples

Existence of best approximants in finite-dimensional $C^*$-subalgebras of $M_n(\mathbb{C})$, the
diagonal subalgebra basis-change formulas, and the three concrete examples from Section 4 of
*Best approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials*
(`arXiv:2604.16041`) by Tamara Bottazzi and Alejandro Varela.

## Main declarations

- **Best approximants**: `exists_bestApproximant_isMinimal`,
  `exists_hermitian_bestApproximant_isMinimal`.
- **Diagonal setup and basis change**: `diagSubalgebra`, `one_mem_diagSubalgebra`,
  `mem_diagSubalgebra_iff`, `stdDiagBasisFin`, `isOrthonormalHermitianBasis_stdDiagBasisFin`,
  `coordProjMap_stdDiagBasisFin_apply`, `basisChangeMatrix_stdDiagBasisFin_apply`,
  `basisChangeMatrix_stdDiagBasisFin_transpose`, `subspaceMoment_diag_basisChange`,
  `jointNumericalRangeDensity_diag_proj_basisChange`.
- **Three-dimensional diagonal example**: `ex1VecS0`, `ex1VecS1`, `ex1SubspaceS`, `ex1P`, `ex1Q`,
  `ex1P_eq`, `ex1Q_eq`, `subspaceMoment_ex1SubspaceS_std`, `ex1RotBasis`,
  `isOrthonormalHermitianBasis_ex1RotBasis`, `basisChangeMatrix_ex1RotBasis_eq`,
  `subspaceMoment_ex1SubspaceS_rot`, `ex1VecV`, `ex1SubspaceV`,
  `ex1SubspaceS_orthogonal_ex1SubspaceV`, `subspaceMoment_ex1SubspaceV_std`,
  `ex1MinimalMatrix`, `ex1MinimalMatrix_eq`, `isMinimal_ex1MinimalMatrix`,
  `isUnit_ex1MinimalMatrix`, `l2_opNorm_ex1MinimalMatrix`.
- **Two-qubit diagonal Pauli strings**: `ex2PauliBasis`,
  `isOrthonormalHermitianBasis_ex2PauliBasis`, `finProdFinTwoEquiv`, `pauliZ`,
  `two_smul_ex2PauliBasis_zero`, `two_smul_ex2PauliBasis_one`, `two_smul_ex2PauliBasis_two`,
  `two_smul_ex2PauliBasis_three`, `exists_bestDiagonalApproximant_fin4`,
  `basisChangeMatrix_ex2PauliBasis_eq`, `ex2SubspaceS`, `subspaceMoment_ex2SubspaceS_std`,
  `subspaceMoment_ex2SubspaceS_pauli`.
- **Block subalgebra $\mathcal{D}_2(\mathbb{C}) \oplus M_2(\mathbb{C})$**: `blockSubalgebra`,
  `one_mem_blockSubalgebra`, `mem_blockSubalgebra_iff`, `blockBasis`,
  `isOrthonormalHermitianBasis_blockBasis`, `coordProjMap_blockBasis_rankOneDensity`,
  `ex3VecS`, `ex3VecV`, `ex3SubspaceS`, `ex3SubspaceV`, `ex3SubspaceS_orthogonal_ex3SubspaceV`,
  `subspaceMoment_ex3SubspaceS_block`, `subspaceMoment_ex3SubspaceV_block`, `ex3P`, `ex3Q`,
  `ex3P_eq`, `ex3Q_eq`, `ex3MinimalMatrix`, `isMinimal_ex3MinimalMatrix`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`, Section 4
(`\label{sec examples}`):
- Diagonal subalgebra basis-change equations `\label{momento ej cambio de base}` and
  `\label{jnr ej cambio de base}`.
- Example 1 (3-by-3 diagonal matrices, 45-degree rotated diagonal basis, and invertible minimal
  matrix $M_\lambda$).
- Example 2 (`\label{quantum ex}`, 4-by-4 diagonal Pauli strings via Kronecker products and
  best diagonal approximation of a Hermitian Hamiltonian).
- Example 3 ($\mathcal{D}_2(\mathbb{C}) \oplus M_2(\mathbb{C}) \subset M_4(\mathbb{C})$, explicit
  minimal family $M_{\lambda,\mu}$).

## Formalization notes

Clarifications relative to Section 4 of `arXiv:2604.16041v1` (documented in
`README.md#formalization-notes`):
- In the first Section 4 example, the orthogonal subspace $V$ is spanned by
  $\frac{1}{\sqrt{2}}(1, -1, 0)$ (rather than $\frac{1}{\sqrt{2}}(1, 1, 0)$, which lies in $S$).
- In the block-subalgebra example, $\mathrm{tr}(v v^* W^{4,3})$ equals
  $+\frac{2}{\sqrt{2}} \mathrm{Im}(\overline{v_3} v_4)$ (rather than minus), so for
  $v = \frac{1}{2}(1, 1, 1, 1)$ the sixth moment coordinate is $0$ (rather than
  $-\frac{1}{2\sqrt{2}}$), and the second summand of $M_{\lambda,\mu}$ is $\mu (I - P - Q)$
  with off-diagonal entries $-\frac{1}{2}$.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2604_16041

/-! ### 0. Shared Private Helpers -/

section PrivateHelpers

open scoped Matrix.Norms.L2Operator

private lemma hermitianPart_neg' {ι : Type*} (B : Matrix ι ι ℂ) :
    hermitianPart (-B) = -hermitianPart B := by
  ext i j
  simp only [hermitianPart_apply, Matrix.neg_apply, star_neg]
  ring

private lemma inv_sqrt2_sq_C : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by
    norm_cast; exact Real.sq_sqrt (by norm_num), one_div]

private lemma inv_sqrt2_mul_C :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← sq, inv_sqrt2_sq_C]

private lemma projMatrix_span_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    projMatrix (Submodule.span ℂ {u}) = rankOneDensity u := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_projMatrix]
  refine LinearMap.ext fun x ↦ ?_
  change ((Submodule.span ℂ {u}).starProjection x : EuclideanSpace ℂ ι) =
    (rankOneDensity u).toEuclideanLin x
  rw [toEuclideanLin_rankOneDensity]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))) fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  rw [inner_smul_right, inner_sub_left, inner_smul_left, huu, mul_one, inner_conj_symm,
    sub_self, mul_zero]

private lemma projMatrix_span_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u₀ u₁ : EuclideanSpace ℂ ι} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (h01 : ⟪u₀, u₁⟫_ℂ = 0) :
    projMatrix (Submodule.span ℂ {u₀, u₁}) = rankOneDensity u₀ + rankOneDensity u₁ := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_projMatrix, map_add]
  refine LinearMap.ext fun x ↦ ?_
  change ((Submodule.span ℂ {u₀, u₁}).starProjection x : EuclideanSpace ℂ ι) =
    (rankOneDensity u₀).toEuclideanLin x + (rankOneDensity u₁).toEuclideanLin x
  rw [toEuclideanLin_rankOneDensity, toEuclideanLin_rankOneDensity]
  have hu00 : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
  have hu11 : ⟪u₁, u₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₁]; simp
  have h10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hmem : ⟪u₀, x⟫_ℂ • u₀ + ⟪u₁, x⟫_ℂ • u₁ ∈ Submodule.span ℂ {u₀, u₁} :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u₀ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u₀ rfl)))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
  rcases hz with rfl | rfl
  · rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hu00, h10, mul_one,
      mul_zero, add_zero, inner_conj_symm, sub_self]
  · rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, h01, hu11, mul_zero,
      mul_one, zero_add, inner_conj_symm, sub_self]

private lemma subspaceMoment_span_singleton {ι : Type*} [Fintype ι] {t : ℕ}
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment (Submodule.span ℂ {u}) B = {coordProjMap B (rankOneDensity u)} := by
  classical
  rw [subspaceMoment_eq_convexHull_rankOneDensity]
  have himg : (coordProjMap B ∘ rankOneDensity) ''
      {v : EuclideanSpace ℂ ι | v ∈ Submodule.span ℂ {u} ∧ ‖v‖ = 1} =
      {coordProjMap B (rankOneDensity u)} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, ⟨hvS, hv1⟩, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvS
      have hc : ‖c‖ = 1 := by simpa [norm_smul, hu] using hv1
      have hcc : c * star c = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
      have hr : rankOneDensity (c • u) = rankOneDensity u := by
        ext i j
        simp only [rankOneDensity_apply, PiLp.smul_apply, smul_eq_mul, star_mul]
        calc (c * u.ofLp i) * (star u.ofLp j * star c)
            = (c * star c) * (u.ofLp i * star u.ofLp j) := by ring
          _ = u.ofLp i * star u.ofLp j := by rw [hcc, one_mul]
      rw [hr]
    · rintro rfl
      exact ⟨u, ⟨Submodule.subset_span (Set.mem_singleton u), hu⟩, rfl⟩
  rw [himg, convexHull_singleton]

private lemma isMinimal_of_inter_subspaceMoment_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {V W : Submodule ℂ (EuclideanSpace ℂ ι)}
    (hV : V ≠ ⊥) (hW : W ≠ ⊥) (hVW : V ⟂ W) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) {t : ℕ}
    {B : Fin t → Matrix ι ι ℂ} (hB : IsOrthonormalHermitianBasis ℬ B)
    (hmom : (subspaceMoment V B ∩ subspaceMoment W B).Nonempty)
    {lam : ℝ} {R : Matrix ι ι ℂ} (hlam : 0 < lam) (hRh : R.IsHermitian) (hRnorm : ‖R‖ ≤ lam)
    (hRmul : R * (projMatrix V + projMatrix W) = 0) :
    IsMinimal ℬ ((lam : ℂ) • (projMatrix V - projMatrix W) + R) := by
  have hall : ∀ (lam : ℝ) (R : Matrix ι ι ℂ), 0 < lam → R.IsHermitian → ‖R‖ ≤ lam →
      R * (projMatrix V + projMatrix W) = 0 →
      IsMinimal ℬ ((lam : ℂ) • (projMatrix V - projMatrix W) + R) :=
    ((support_tfae ℬ hV hW hVW h1 hB).out 1 2).mp hmom
  exact hall lam R hlam hRh hRnorm hRmul

private lemma opNorm_le_one_of_isHermitian_idempotent' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hEh : E.IsHermitian) (hEidem : E * E = E) : ‖E‖ ≤ 1 := by
  have hsq : ‖E‖ * ‖E‖ = ‖E‖ := by rw [← l2_opNorm_conjTranspose_mul_self, hEh.eq, hEidem]
  by_cases h0 : ‖E‖ = 0
  · rw [h0]; exact zero_le_one
  · exact le_of_eq (mul_left_cancel₀ h0 (by rw [hsq, mul_one]))

private lemma convex_image_Icc {t : ℕ} (f : ℝ → Fin t → ℝ)
    (hf : ∀ a b x y : ℝ, a + b = 1 → f (a * x + b * y) = a • f x + b • f y) :
    Convex ℝ {f α | α ∈ Set.Icc (0 : ℝ) 1} := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a * x + b * y, convex_Icc (0 : ℝ) 1 hx hy ha hb hab, hf a b x y hab⟩

end PrivateHelpers

/-! ### 1. Existence of Best Approximants in $C^*$-Subalgebras -/

section BestApproximation

open scoped Matrix.Norms.L2Operator

/-- Every matrix `A₀` has a best spectral-norm approximant `B₀ ∈ ℬ`, so `A₀ - B₀` is
`ℬ`-minimal. -/
theorem exists_bestApproximant_isMinimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) (A₀ : Matrix ι ι ℂ) :
    ∃ B₀ ∈ ℬ, IsMinimal ℬ (A₀ - B₀) ∧
      ‖A₀ - B₀‖ = Metric.infDist A₀ (ℬ : Set (Matrix ι ι ℂ)) := by
  have hclosed : IsClosed (ℬ : Set (Matrix ι ι ℂ)) :=
    ℬ.toNonUnitalSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  have hne : (ℬ : Set (Matrix ι ι ℂ)).Nonempty := ⟨0, zero_mem ℬ⟩
  have : ProperSpace (Matrix ι ι ℂ) := FiniteDimensional.proper ℂ (Matrix ι ι ℂ)
  obtain ⟨B₀, hB₀, hdist⟩ := hclosed.exists_infDist_eq_dist hne A₀
  have hnorm : ‖A₀ - B₀‖ = Metric.infDist A₀ (ℬ : Set (Matrix ι ι ℂ)) := by
    rw [← dist_eq_norm, hdist]
  refine ⟨B₀, hB₀, ?_, hnorm⟩
  rw [IsMinimal_def]
  intro B hB
  have hle := Metric.infDist_le_dist_of_mem (x := A₀) (sub_mem hB₀ hB)
  rw [← hnorm, dist_eq_norm, show A₀ - (B₀ - B) = (A₀ - B₀) + B by abel] at hle
  exact hle

/-- Every Hermitian matrix `A₀` has a Hermitian best spectral-norm approximant `B₀ ∈ ℬ`. -/
theorem exists_hermitian_bestApproximant_isMinimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian) :
    ∃ B₀ ∈ ℬ, B₀.IsHermitian ∧ IsMinimal ℬ (A₀ - B₀) ∧
      ‖A₀ - B₀‖ = Metric.infDist A₀ (ℬ : Set (Matrix ι ι ℂ)) := by
  obtain ⟨B₁, hB₁, _, hdist₁⟩ := exists_bestApproximant_isMinimal ℬ A₀
  let B₀ := hermitianPart B₁
  have hB₀_mem : B₀ ∈ ℬ := hermitianPart_mem hB₁
  have hB₀_herm : B₀.IsHermitian := isHermitian_hermitianPart B₁
  have hle : ‖A₀ - B₀‖ ≤ ‖A₀ - B₁‖ := by
    have heq : A₀ - B₀ = A₀ + hermitianPart (-B₁) := by
      rw [hermitianPart_neg', sub_eq_add_neg]
    rw [heq, sub_eq_add_neg]
    exact l2_opNorm_add_hermitianPart_le hA₀ (-B₁)
  have hge : Metric.infDist A₀ (ℬ : Set (Matrix ι ι ℂ)) ≤ ‖A₀ - B₀‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hB₀_mem
  have hnorm : ‖A₀ - B₀‖ = Metric.infDist A₀ (ℬ : Set (Matrix ι ι ℂ)) :=
    le_antisymm (hle.trans_eq hdist₁) hge
  refine ⟨B₀, hB₀_mem, hB₀_herm, ?_, hnorm⟩
  rw [IsMinimal_def]
  intro B hB
  have hle' := Metric.infDist_le_dist_of_mem (x := A₀) (sub_mem hB₀_mem hB)
  rw [← hnorm, dist_eq_norm, show A₀ - (B₀ - B) = (A₀ - B₀) + B by abel] at hle'
  exact hle'

end BestApproximation

/-! ### 2. Diagonal Subalgebra and Basis-Change Formulas -/

section DiagonalSubalgebra

/-- The $C^*$-subalgebra of diagonal complex matrices indexed by `ι`. -/
def diagSubalgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ) where
  carrier := {B | ∀ i j, i ≠ j → B i j = 0}
  mul_mem' {A B} hA hB i j hij := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hB i j hij, mul_zero]
    · rw [hA i k hik, zero_mul]
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {A} hA i j hij := by simp [hA i j hij]
  star_mem' {A} hA i j hij := by
    change (Aᴴ) i j = 0
    simp [conjTranspose_apply, hA j i hij.symm]

/-- Definitional unfolding of `diagSubalgebra`. -/
theorem diagSubalgebra_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (diagSubalgebra ι : Set (Matrix ι ι ℂ)) = {B | ∀ i j, i ≠ j → B i j = 0} := by rfl

@[simp, grind =]
theorem mem_diagSubalgebra_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} :
    B ∈ diagSubalgebra ι ↔ ∀ i j, i ≠ j → B i j = 0 := by rfl

/-- The identity matrix belongs to `diagSubalgebra ι`. -/
theorem one_mem_diagSubalgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℂ) ∈ diagSubalgebra ι :=
  fun _ _ hij ↦ Matrix.one_apply_ne hij

/-- The standard diagonal matrix unit basis `k ↦ Matrix.single k k 1` of `M_n(ℂ)`. -/
def stdDiagBasisFin (n : ℕ) : Fin n → Matrix (Fin n) (Fin n) ℂ :=
  fun k ↦ Matrix.single k k 1

/-- Definitional unfolding of `stdDiagBasisFin`. -/
theorem stdDiagBasisFin_def (n : ℕ) :
    stdDiagBasisFin n = fun k ↦ Matrix.single k k (1 : ℂ) := by rfl

@[simp, grind =]
theorem stdDiagBasisFin_apply (n : ℕ) (k i j : Fin n) :
    stdDiagBasisFin n k i j = if k = i ∧ k = j then 1 else 0 := by
  rfl

/-- `stdDiagBasisFin n` is an orthonormal Hermitian basis of `diagSubalgebra (Fin n)`. -/
theorem isOrthonormalHermitianBasis_stdDiagBasisFin (n : ℕ) :
    IsOrthonormalHermitianBasis (diagSubalgebra (Fin n)) (stdDiagBasisFin n) := by
  rw [IsOrthonormalHermitianBasis_def]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k i l hil ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply, stdDiagBasisFin_apply]
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2]
  · simp only [trace, diag_apply, Matrix.mul_apply, stdDiagBasisFin_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        exact Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hij]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    · simp only [hjk, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hij : j = i
      · by_cases hki : k = i
        · exact False.elim (hjk (hij.trans hki.symm))
        · simp [hki]
      · simp [hij]
  · simp only [stdDiagBasisFin_apply]
    split_ifs with h
    · exact False.elim (hil (h.1.symm.trans h.2))
    · rfl
  · have hXeq : X = ∑ k, X k k • stdDiagBasisFin n k := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, stdDiagBasisFin_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp [Finset.sum_ite_eq']
      · rw [mem_diagSubalgebra_iff.mp hX i j hij, Finset.sum_eq_zero]
        intro k _
        split_ifs with hk
        · exact False.elim (hij (hk.1.symm.trans hk.2))
        · rfl
    rw [hXeq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Coordinate projection along `stdDiagBasisFin n` extracts the real diagonal of `Y`. -/
theorem coordProjMap_stdDiagBasisFin_apply (n : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    coordProjMap (stdDiagBasisFin n) Y k = (Y k k).re := by
  rw [coordProjMap_apply]
  have htr : (Y * stdDiagBasisFin n k).trace = Y k k := by
    simp only [trace, diag_apply, Matrix.mul_apply, stdDiagBasisFin_apply]
    have hrow : ∀ i, (∑ m, Y i m * (if k = m ∧ k = i then (1 : ℂ) else 0)) =
        if i = k then Y k k else 0 := fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    simp_rw [hrow]
    simp
  rw [htr]

/-- The `(k, i)` entry of `basisChangeMatrix (stdDiagBasisFin n) B` is `(B k i i).re`. -/
theorem basisChangeMatrix_stdDiagBasisFin_apply (n : ℕ)
    (B : Fin n → Matrix (Fin n) (Fin n) ℂ) (k i : Fin n) :
    basisChangeMatrix (stdDiagBasisFin n) B k i = (B k i i).re := by
  rw [basisChangeMatrix_apply, ← coordProjMap_apply, coordProjMap_stdDiagBasisFin_apply]

/-- Explicit matrix form of `basisChangeMatrix (stdDiagBasisFin n) B`. -/
theorem basisChangeMatrix_stdDiagBasisFin_eq (n : ℕ)
    (B : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    basisChangeMatrix (stdDiagBasisFin n) B = Matrix.of fun k i ↦ (B k i i).re := by
  ext k i
  exact basisChangeMatrix_stdDiagBasisFin_apply n B k i

/-- Transposing `basisChangeMatrix (stdDiagBasisFin n) B` yields `basisChangeMatrix B
(stdDiagBasisFin n)`. -/
theorem basisChangeMatrix_stdDiagBasisFin_transpose (n : ℕ)
    (B : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    (basisChangeMatrix (stdDiagBasisFin n) B)ᵀ = basisChangeMatrix B (stdDiagBasisFin n) := by
  ext i k
  rw [Matrix.transpose_apply, basisChangeMatrix_apply, basisChangeMatrix_apply, trace_mul_comm]

/-- Subspace moment of `S` in another orthonormal Hermitian diagonal basis `B` via the
diagonal-row matrix `Matrix.of fun k i ↦ (B k i i).re`. -/
theorem subspaceMoment_diag_basisChange {n : ℕ} {B : Fin n → Matrix (Fin n) (Fin n) ℂ}
    (hB : IsOrthonormalHermitianBasis (diagSubalgebra (Fin n)) B)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceMoment S B =
      (fun x ↦ (Matrix.of fun k i ↦ (B k i i).re) *ᵥ x) ''
        subspaceMoment S (stdDiagBasisFin n) := by
  rw [subspaceMoment_basisChange (isOrthonormalHermitianBasis_stdDiagBasisFin n) hB S,
    basisChangeMatrix_stdDiagBasisFin_eq]

/-- Density-matrix image form of the diagonal basis-change formula for `subspaceMoment S B`. -/
theorem subspaceMoment_diag_basisChange_density {n : ℕ} {B : Fin n → Matrix (Fin n) (Fin n) ℂ}
    (hB : IsOrthonormalHermitianBasis (diagSubalgebra (Fin n)) B)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceMoment S B =
      (fun x ↦ (Matrix.of fun k i ↦ (B k i i).re) *ᵥ x) ''
        ((fun Y i ↦ (Y i i).re) '' subspaceDensityMatrices S) := by
  rw [subspaceMoment_diag_basisChange hB S, subspaceMoment_eq_image_subspaceDensityMatrices]
  congr 2
  ext Y i
  exact coordProjMap_stdDiagBasisFin_apply n Y i

/-- Compressed joint numerical range of `S` in another orthonormal Hermitian diagonal basis `B`
via the diagonal-row matrix `Matrix.of fun k i ↦ (B k i i).re`. -/
theorem jointNumericalRangeDensity_diag_proj_basisChange {n : ℕ}
    {B : Fin n → Matrix (Fin n) (Fin n) ℂ}
    (hB : IsOrthonormalHermitianBasis (diagSubalgebra (Fin n)) B)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S) =
      (fun x ↦ (Matrix.of fun k i ↦ (B k i i).re) *ᵥ x) ''
        jointNumericalRangeDensity
          (fun k ↦ projMatrix S * stdDiagBasisFin n k * projMatrix S) := by
  rw [jointNumericalRangeDensity_proj_basisChange
      (isOrthonormalHermitianBasis_stdDiagBasisFin n) hB S,
    basisChangeMatrix_stdDiagBasisFin_eq]

end DiagonalSubalgebra

/-! ### 3. Three-Dimensional Diagonal Subalgebra Example -/

section ExampleOne

private lemma re_inner_stdDiagBasisFin {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    (⟪v, (stdDiagBasisFin n k).toEuclideanLin v⟫_ℂ).re = ‖v.ofLp k‖ ^ 2 := by
  rw [← re_trace_rankOneDensity_mul, ← coordProjMap_apply, coordProjMap_stdDiagBasisFin_apply,
    rankOneDensity_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- First spanning unit vector `(1 / √2, 1 / √2, 0)` in `ℂ³`. -/
def ex1VecS0 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ), 0]

/-- Definitional unfolding of `ex1VecS0`. -/
theorem ex1VecS0_def :
    ex1VecS0 = WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ), 0] := by rfl

@[simp, grind =]
theorem ex1VecS0_apply (i : Fin 3) :
    ex1VecS0.ofLp i = ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ), 0] i := by rfl

/-- Second spanning unit vector `(0, 0, 1)` in `ℂ³`. -/
def ex1VecS1 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, (1 : ℂ)]

/-- Definitional unfolding of `ex1VecS1`. -/
theorem ex1VecS1_def : ex1VecS1 = WithLp.toLp 2 ![0, 0, (1 : ℂ)] := by rfl

@[simp, grind =]
theorem ex1VecS1_apply (i : Fin 3) : ex1VecS1.ofLp i = ![0, 0, (1 : ℂ)] i := by rfl

/-- Two-dimensional subspace `span {ex1VecS0, ex1VecS1}` of `ℂ³`. -/
def ex1SubspaceS : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℂ {ex1VecS0, ex1VecS1}

/-- Definitional unfolding of `ex1SubspaceS`. -/
theorem ex1SubspaceS_def : ex1SubspaceS = Submodule.span ℂ {ex1VecS0, ex1VecS1} := by rfl

private lemma norm_ex1VecS0 : ‖ex1VecS0‖ = 1 := by
  have hsq : ‖ex1VecS0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [ex1VecS0_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ex1VecS0]

private lemma norm_ex1VecS1 : ‖ex1VecS1‖ = 1 := by
  have hsq : ‖ex1VecS1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [ex1VecS1_apply]
  nlinarith [norm_nonneg ex1VecS1]

private lemma inner_ex1VecS0_ex1VecS1 : ⟪ex1VecS0, ex1VecS1⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [ex1VecS0_apply, ex1VecS1_apply]

/-- Rank-one orthogonal projection onto `span {ex1VecS0}`. -/
def ex1P : Matrix (Fin 3) (Fin 3) ℂ := projMatrix (Submodule.span ℂ {ex1VecS0})

/-- Definitional unfolding of `ex1P`. -/
theorem ex1P_def : ex1P = projMatrix (Submodule.span ℂ {ex1VecS0}) := by rfl

/-- Rank-one orthogonal projection onto `span {ex1VecS1}`. -/
def ex1Q : Matrix (Fin 3) (Fin 3) ℂ := projMatrix (Submodule.span ℂ {ex1VecS1})

/-- Definitional unfolding of `ex1Q`. -/
theorem ex1Q_def : ex1Q = projMatrix (Submodule.span ℂ {ex1VecS1}) := by rfl

/-- Explicit matrix formula for `ex1P`. -/
theorem ex1P_eq :
    ex1P = Matrix.of fun i j : Fin 3 ↦ if i.val < 2 ∧ j.val < 2 then (1 / 2 : ℂ) else 0 := by
  rw [ex1P_def, projMatrix_span_singleton norm_ex1VecS0]
  ext i j
  rw [rankOneDensity_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [ex1VecS0_apply, inv_sqrt2_mul_C]

@[simp, grind =]
theorem ex1P_apply (i j : Fin 3) :
    ex1P i j = if i.val < 2 ∧ j.val < 2 then (1 / 2 : ℂ) else 0 := by
  rw [ex1P_eq, Matrix.of_apply]

/-- Explicit diagonal matrix formula for `ex1Q`. -/
theorem ex1Q_eq : ex1Q = Matrix.diagonal ![0, 0, (1 : ℂ)] := by
  rw [ex1Q_def, projMatrix_span_singleton norm_ex1VecS1]
  ext i j
  rw [rankOneDensity_apply]
  fin_cases i <;> fin_cases j <;> simp [ex1VecS1_apply]

@[simp, grind =]
theorem ex1Q_apply (i j : Fin 3) :
    ex1Q i j = if i = 2 ∧ j = 2 then 1 else 0 := by
  rw [ex1Q_eq, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma projMatrix_ex1SubspaceS_eq : projMatrix ex1SubspaceS = ex1P + ex1Q := by
  rw [ex1SubspaceS_def, projMatrix_span_pair norm_ex1VecS0 norm_ex1VecS1 inner_ex1VecS0_ex1VecS1,
    ex1P_def, ex1Q_def, projMatrix_span_singleton norm_ex1VecS0,
    projMatrix_span_singleton norm_ex1VecS1]

/-- Moment of `ex1SubspaceS` in the standard diagonal basis `stdDiagBasisFin 3`. -/
theorem subspaceMoment_ex1SubspaceS_std :
    subspaceMoment ex1SubspaceS (stdDiagBasisFin 3) =
      { ![α / 2, α / 2, 1 - α] | α ∈ Set.Icc (0 : ℝ) 1 } := by
  let T : Set (Fin 3 → ℝ) := { ![α / 2, α / 2, 1 - α] | α ∈ Set.Icc (0 : ℝ) 1 }
  have hT_conv : Convex ℝ T :=
    convex_image_Icc (fun α ↦ ![α / 2, α / 2, 1 - α]) fun a b x y hab ↦ by
      ext k
      fin_cases k <;> simp <;> linarith
  rw [subspaceMoment_eq_convexHull_inner]
  have hset : { w : Fin 3 → ℝ | ∃ v ∈ ex1SubspaceS, ‖v‖ = 1 ∧
      ∀ k, w k = (⟪v, (stdDiagBasisFin 3 k).toEuclideanLin v⟫_ℂ).re } = T := by
    ext w
    simp only [Set.mem_ofPred_eq, T]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    constructor
    · rintro ⟨v, hvS, hv1, hw⟩
      rw [ex1SubspaceS_def, Submodule.mem_span_pair] at hvS
      obtain ⟨c₀, c₁, rfl⟩ := hvS
      have hsq : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = 1 := by
        have h1 : (‖c₀‖ * (Real.sqrt 2)⁻¹) ^ 2 + (‖c₀‖ * (Real.sqrt 2)⁻¹) ^ 2 + ‖c₁‖ ^ 2 = 1 := by
          have hnorm := congrArg (· ^ 2) hv1
          rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
          simpa [ex1VecS0_apply, ex1VecS1_apply, abs_of_nonneg (Real.sqrt_nonneg _)] using hnorm
        rw [mul_pow, inv_pow, h2] at h1
        linarith
      refine ⟨‖c₀‖ ^ 2, ⟨sq_nonneg _, by linarith [sq_nonneg ‖c₁‖]⟩, ?_⟩
      ext k
      rw [hw k, re_inner_stdDiagBasisFin]
      fin_cases k <;> simp [ex1VecS0_apply, ex1VecS1_apply, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, h2, show ‖c₁‖ ^ 2 = 1 - ‖c₀‖ ^ 2 by linarith] <;> ring
    · rintro ⟨α, hα, rfl⟩
      let v : EuclideanSpace ℂ (Fin 3) :=
        (Real.sqrt α : ℂ) • ex1VecS0 + (Real.sqrt (1 - α) : ℂ) • ex1VecS1
      have hvS : v ∈ ex1SubspaceS := by
        rw [ex1SubspaceS_def]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert ex1VecS0 _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem ex1VecS0 rfl)))
      have hαsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.1
      have h1αsq : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (sub_nonneg.mpr hα.2)
      have hv1 : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [v, ex1VecS0_apply, ex1VecS1_apply, abs_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, h2, hαsq, h1αsq]
          ring
        nlinarith [norm_nonneg v]
      refine ⟨v, hvS, hv1, fun k ↦ ?_⟩
      rw [re_inner_stdDiagBasisFin]
      fin_cases k <;> simp [v, ex1VecS0_apply, ex1VecS1_apply, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, h2, hαsq, h1αsq] <;> ring
  rw [hset, hT_conv.convexHull_eq]

/-- Rotated orthonormal Hermitian basis `diag(1,0,0), diag(0, 1/√2, -1/√2), diag(0, 1/√2, 1/√2)`
of `diagSubalgebra (Fin 3)`. -/
def ex1RotBasis : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => Matrix.diagonal ![1, 0, 0]
  | 1 => Matrix.diagonal ![0, (1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2 : ℂ)]
  | 2 => Matrix.diagonal ![0, (1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)]

/-- Definitional unfolding of `ex1RotBasis`. -/
theorem ex1RotBasis_def :
    ex1RotBasis = fun k : Fin 3 ↦ match k with
      | 0 => Matrix.diagonal ![1, 0, 0]
      | 1 => Matrix.diagonal ![0, (1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2 : ℂ)]
      | 2 => Matrix.diagonal ![0, (1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)] := by rfl

@[simp, grind =]
theorem ex1RotBasis_apply (k i j : Fin 3) :
    ex1RotBasis k i j =
      if i = j then
        match k, i with
        | 0, 0 => 1
        | 1, 1 => (1 / Real.sqrt 2 : ℂ)
        | 1, 2 => -(1 / Real.sqrt 2 : ℂ)
        | 2, 1 => (1 / Real.sqrt 2 : ℂ)
        | 2, 2 => (1 / Real.sqrt 2 : ℂ)
        | _, _ => 0
      else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [ex1RotBasis]

/-- `ex1RotBasis` is an orthonormal Hermitian basis of `diagSubalgebra (Fin 3)`. -/
theorem isOrthonormalHermitianBasis_ex1RotBasis :
    IsOrthonormalHermitianBasis (diagSubalgebra (Fin 3)) ex1RotBasis := by
  rw [IsOrthonormalHermitianBasis_def]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k i l hil ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  · fin_cases j <;> fin_cases k <;>
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, inv_sqrt2_mul_C] <;> norm_num
  · simp [hil]
  · have hXeq : X = X 0 0 • ex1RotBasis 0 +
        ((1 / Real.sqrt 2 : ℂ) * (X 1 1 - X 2 2)) • ex1RotBasis 1 +
        ((1 / Real.sqrt 2 : ℂ) * (X 1 1 + X 2 2)) • ex1RotBasis 2 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · simp
        · suffices X 1 1 = (Real.sqrt 2 : ℂ)⁻¹ * (X 1 1 - X 2 2) * (Real.sqrt 2 : ℂ)⁻¹ +
              (Real.sqrt 2 : ℂ)⁻¹ * (X 1 1 + X 2 2) * (Real.sqrt 2 : ℂ)⁻¹ by
            simpa [ex1RotBasis, div_eq_mul_inv] using this
          ring_nf
          rw [inv_sqrt2_sq_C]
          ring
        · suffices X 2 2 = -((Real.sqrt 2 : ℂ)⁻¹ * (X 1 1 - X 2 2) * (Real.sqrt 2 : ℂ)⁻¹) +
              (Real.sqrt 2 : ℂ)⁻¹ * (X 1 1 + X 2 2) * (Real.sqrt 2 : ℂ)⁻¹ by
            simpa [ex1RotBasis, div_eq_mul_inv] using this
          ring_nf
          rw [inv_sqrt2_sq_C]
          ring
      · rw [mem_diagSubalgebra_iff.mp hX i j hij]
        simp [hij]
    rw [hXeq]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- The change-of-basis matrix from `stdDiagBasisFin 3` to `ex1RotBasis` is the 45-degree
rotation matrix about the first coordinate axis. -/
theorem basisChangeMatrix_ex1RotBasis_eq :
    basisChangeMatrix (stdDiagBasisFin 3) ex1RotBasis =
      Matrix.of fun k i : Fin 3 ↦
        match k, i with
        | 0, 0 => 1
        | 1, 1 => 1 / Real.sqrt 2
        | 1, 2 => -(1 / Real.sqrt 2)
        | 2, 1 => 1 / Real.sqrt 2
        | 2, 2 => 1 / Real.sqrt 2
        | _, _ => 0 := by
  have hdiv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  ext k i
  rw [basisChangeMatrix_stdDiagBasisFin_apply, Matrix.of_apply]
  fin_cases k <;> fin_cases i <;> simp [ex1RotBasis, hdiv]

/-- Moment of `ex1SubspaceS` in the rotated diagonal basis `ex1RotBasis`. -/
theorem subspaceMoment_ex1SubspaceS_rot :
    subspaceMoment ex1SubspaceS ex1RotBasis =
      { ![α / 2, (Real.sqrt 2 / 2) * ((3 / 2 : ℝ) * α - 1),
          (Real.sqrt 2 / 2) * (1 - α / 2)] | α ∈ Set.Icc (0 : ℝ) 1 } := by
  rw [subspaceMoment_basisChange (isOrthonormalHermitianBasis_stdDiagBasisFin 3)
      isOrthonormalHermitianBasis_ex1RotBasis ex1SubspaceS,
    basisChangeMatrix_ex1RotBasis_eq, subspaceMoment_ex1SubspaceS_std]
  have hdiv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiv] <;> ring
  · rintro ⟨α, hα, rfl⟩
    refine ⟨![α / 2, α / 2, 1 - α], ⟨α, hα, rfl⟩, ?_⟩
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiv] <;> ring

/-- Unit vector `(1 / √2, -1 / √2, 0)` orthogonal to `ex1SubspaceS`. -/
def ex1VecV : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2 : ℂ), 0]

/-- Definitional unfolding of `ex1VecV`. -/
theorem ex1VecV_def :
    ex1VecV = WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2 : ℂ), 0] := by rfl

@[simp, grind =]
theorem ex1VecV_apply (i : Fin 3) :
    ex1VecV.ofLp i = ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2 : ℂ), 0] i := by rfl

/-- One-dimensional subspace `span {ex1VecV}` orthogonal to `ex1SubspaceS`. -/
def ex1SubspaceV : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℂ {ex1VecV}

/-- Definitional unfolding of `ex1SubspaceV`. -/
theorem ex1SubspaceV_def : ex1SubspaceV = Submodule.span ℂ {ex1VecV} := by rfl

private lemma norm_ex1VecV : ‖ex1VecV‖ = 1 := by
  have hsq : ‖ex1VecV‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [ex1VecV_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ex1VecV]

/-- `ex1SubspaceS` and `ex1SubspaceV` are orthogonal. -/
theorem ex1SubspaceS_orthogonal_ex1SubspaceV : ex1SubspaceS ⟂ ex1SubspaceV := by
  rw [ex1SubspaceS_def, ex1SubspaceV_def]
  intro u hu v hv
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [inner_smul_left]
  have hzw : ⟪ex1VecV, z⟫_ℂ = 0 := by
    rcases hz with rfl | rfl
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      have habs : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg _)
      have h2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      simp [ex1VecS0_apply, ex1VecV_apply, habs, h2c, inv_sqrt2_mul_C]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ex1VecS1_apply, ex1VecV_apply]
  rw [hzw, mul_zero]

/-- Moment of `ex1SubspaceV` in `stdDiagBasisFin 3`. -/
theorem subspaceMoment_ex1SubspaceV_std :
    subspaceMoment ex1SubspaceV (stdDiagBasisFin 3) = { ![1 / 2, 1 / 2, 0] } := by
  rw [ex1SubspaceV_def, subspaceMoment_span_singleton norm_ex1VecV]
  congr 1
  ext k
  rw [coordProjMap_stdDiagBasisFin_apply, rankOneDensity_apply]
  fin_cases k <;> simp [ex1VecV_apply, inv_sqrt2_mul_C]

/-- The intersection of the standard diagonal moments of `ex1SubspaceS` and `ex1SubspaceV` is
nonempty. -/
theorem inter_subspaceMoment_ex1_nonempty :
    (subspaceMoment ex1SubspaceS (stdDiagBasisFin 3) ∩
      subspaceMoment ex1SubspaceV (stdDiagBasisFin 3)).Nonempty := by
  rw [subspaceMoment_ex1SubspaceS_std, subspaceMoment_ex1SubspaceV_std]
  refine ⟨![1 / 2, 1 / 2, 0], ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, rfl⟩
  ext k
  fin_cases k <;> norm_num

/-- Scaled minimal matrix `lam • (ex1P + ex1Q) - lam • (1 - ex1P - ex1Q)` for `diagSubalgebra
(Fin 3)`. -/
def ex1MinimalMatrix (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (lam : ℂ) • (ex1P + ex1Q) - (lam : ℂ) • (1 - ex1P - ex1Q)

/-- Definitional unfolding of `ex1MinimalMatrix`. -/
theorem ex1MinimalMatrix_def (lam : ℝ) :
    ex1MinimalMatrix lam = (lam : ℂ) • (ex1P + ex1Q) - (lam : ℂ) • (1 - ex1P - ex1Q) := by rfl

@[simp, grind =]
theorem ex1MinimalMatrix_apply (lam : ℝ) (i j : Fin 3) :
    ex1MinimalMatrix lam i j =
      (lam : ℂ) * (match i, j with
        | 0, 1 => (1 : ℂ)
        | 1, 0 => 1
        | 2, 2 => 1
        | _, _ => 0) := by
  rw [ex1MinimalMatrix_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit matrix formula for `ex1MinimalMatrix lam`. -/
theorem ex1MinimalMatrix_eq (lam : ℝ) :
    ex1MinimalMatrix lam =
      (lam : ℂ) • Matrix.of fun i j : Fin 3 ↦
        (match i, j with
        | 0, 1 => (1 : ℂ)
        | 1, 0 => 1
        | 2, 2 => 1
        | _, _ => 0) := by
  ext i j
  rw [ex1MinimalMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]

section Ex1Norm
open scoped Matrix.Norms.L2Operator

/-- For `0 < lam`, `ex1MinimalMatrix lam` is `diagSubalgebra (Fin 3)`-minimal. -/
theorem isMinimal_ex1MinimalMatrix {lam : ℝ} (hlam : 0 < lam) :
    IsMinimal (diagSubalgebra (Fin 3)) (ex1MinimalMatrix lam) := by
  have hS : ex1SubspaceS ≠ ⊥ := by
    rw [ex1SubspaceS_def, Submodule.ne_bot_iff]
    refine ⟨ex1VecS0, Submodule.subset_span (Set.mem_insert _ _), fun h0 ↦ ?_⟩
    have hn := norm_ex1VecS0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hV : ex1SubspaceV ≠ ⊥ := by
    rw [ex1SubspaceV_def, Submodule.ne_bot_iff]
    refine ⟨ex1VecV, Submodule.subset_span (Set.mem_singleton _), fun h0 ↦ ?_⟩
    have hn := norm_ex1VecV; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hP_V : projMatrix ex1SubspaceV = 1 - ex1P - ex1Q := by
    rw [ex1SubspaceV_def, projMatrix_span_singleton norm_ex1VecV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1VecV_apply, inv_sqrt2_mul_C] <;> norm_num
  have hmin := isMinimal_of_inter_subspaceMoment_nonempty (diagSubalgebra (Fin 3)) hS hV
    ex1SubspaceS_orthogonal_ex1SubspaceV (one_mem_diagSubalgebra (Fin 3))
    (isOrthonormalHermitianBasis_stdDiagBasisFin 3) inter_subspaceMoment_ex1_nonempty hlam
    isHermitian_zero (by simp [hlam.le]) (by simp)
  simpa only [ex1MinimalMatrix_def, projMatrix_ex1SubspaceS_eq, hP_V, add_zero, smul_sub] using hmin

/-- For `0 < lam`, `ex1MinimalMatrix lam` is invertible (`IsUnit`). -/
theorem isUnit_ex1MinimalMatrix {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (ex1MinimalMatrix lam) := by
  let invM : Matrix (Fin 3) (Fin 3) ℂ := ((lam⁻¹ : ℝ) : ℂ) • Matrix.of fun i j : Fin 3 ↦
    (match i, j with
    | 0, 1 => (1 : ℂ)
    | 1, 0 => 1
    | 2, 2 => 1
    | _, _ => 0)
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  refine isUnit_iff_exists.mpr ⟨invM, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [invM, Matrix.mul_apply, Fin.sum_univ_three, hlamC])

/-- For `0 < lam`, the spectral (`L2Operator`) norm of `ex1MinimalMatrix lam` is `lam`. -/
theorem l2_opNorm_ex1MinimalMatrix {lam : ℝ} (hlam : 0 < lam) :
    ‖ex1MinimalMatrix lam‖ = lam := by
  have hgram : (ex1MinimalMatrix lam)ᴴ * ex1MinimalMatrix lam =
      ((lam ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, sq]
  have hsq : ‖ex1MinimalMatrix lam‖ * ‖ex1MinimalMatrix lam‖ = lam * lam := by
    rw [← l2_opNorm_conjTranspose_mul_self, hgram, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg lam), norm_one, mul_one, sq]
  nlinarith [norm_nonneg (ex1MinimalMatrix lam)]

end Ex1Norm

end ExampleOne

/-! ### 4. Two-Qubit Diagonal Pauli Strings Example -/

section ExampleTwo

/-- Orthonormal Hermitian Pauli-string basis of `diagSubalgebra (Fin 4)`. -/
def ex2PauliBasis : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => (1 / 2 : ℂ) • Matrix.diagonal ![1, 1, 1, 1]
  | 1 => (1 / 2 : ℂ) • Matrix.diagonal ![1, 1, -1, -1]
  | 2 => (1 / 2 : ℂ) • Matrix.diagonal ![1, -1, 1, -1]
  | 3 => (1 / 2 : ℂ) • Matrix.diagonal ![1, -1, -1, 1]

/-- Definitional unfolding of `ex2PauliBasis`. -/
theorem ex2PauliBasis_def :
    ex2PauliBasis = fun k : Fin 4 ↦ match k with
      | 0 => (1 / 2 : ℂ) • Matrix.diagonal ![1, 1, 1, 1]
      | 1 => (1 / 2 : ℂ) • Matrix.diagonal ![1, 1, -1, -1]
      | 2 => (1 / 2 : ℂ) • Matrix.diagonal ![1, -1, 1, -1]
      | 3 => (1 / 2 : ℂ) • Matrix.diagonal ![1, -1, -1, 1] := by rfl

@[simp, grind =]
theorem ex2PauliBasis_apply (k i j : Fin 4) :
    ex2PauliBasis k i j =
      if i = j then
        (1 / 2 : ℂ) * (if k = 0 ∨ i = 0 ∨ k = i then 1 else -1)
      else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [ex2PauliBasis]

/-- `ex2PauliBasis` is an orthonormal Hermitian basis of `diagSubalgebra (Fin 4)`. -/
theorem isOrthonormalHermitianBasis_ex2PauliBasis :
    IsOrthonormalHermitianBasis (diagSubalgebra (Fin 4)) ex2PauliBasis := by
  rw [IsOrthonormalHermitianBasis_def]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k i l hil ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  · fin_cases j <;> fin_cases k <;>
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · simp [hil]
  · have hXeq : X =
        ((1 / 2 : ℂ) * (X 0 0 + X 1 1 + X 2 2 + X 3 3)) • ex2PauliBasis 0 +
        ((1 / 2 : ℂ) * (X 0 0 + X 1 1 - X 2 2 - X 3 3)) • ex2PauliBasis 1 +
        ((1 / 2 : ℂ) * (X 0 0 - X 1 1 + X 2 2 - X 3 3)) • ex2PauliBasis 2 +
        ((1 / 2 : ℂ) * (X 0 0 - X 1 1 - X 2 2 + X 3 3)) • ex2PauliBasis 3 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i <;> simp <;> ring
      · rw [mem_diagSubalgebra_iff.mp hX i j hij]
        simp [hij]
    rw [hXeq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Canonical lexicographic equivalence `Fin 2 × Fin 2 ≃ Fin 4`. -/
def finProdFinTwoEquiv : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Definitional unfolding of `finProdFinTwoEquiv`. -/
theorem finProdFinTwoEquiv_def : finProdFinTwoEquiv = finProdFinEquiv := by rfl

@[simp, grind =]
theorem finProdFinTwoEquiv_apply (p : Fin 2 × Fin 2) :
    finProdFinTwoEquiv p = ⟨p.2.val + 2 * p.1.val, by omega⟩ := by rfl

private lemma finProdFinTwoEquiv_symm_vals :
    finProdFinTwoEquiv.symm 0 = (0, 0) ∧
    finProdFinTwoEquiv.symm 1 = (0, 1) ∧
    finProdFinTwoEquiv.symm 2 = (1, 0) ∧
    finProdFinTwoEquiv.symm 3 = (1, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact finProdFinTwoEquiv.symm_apply_eq.mpr (by decide)

/-- The diagonal Pauli-$Z$ matrix `diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Definitional unfolding of `pauliZ`. -/
theorem pauliZ_def : pauliZ = Matrix.diagonal ![1, -1] := by rfl

@[simp, grind =]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

section PauliKronecker
open scoped Kronecker

/-- `(2 : ℂ) • ex2PauliBasis 0` is the Kronecker product `1 ⊗ₖ 1` reindexed to `Fin 4`. -/
theorem two_smul_ex2PauliBasis_zero :
    (2 : ℂ) • ex2PauliBasis 0 = reindex finProdFinTwoEquiv finProdFinTwoEquiv (1 ⊗ₖ 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindex_apply]

/-- `(2 : ℂ) • ex2PauliBasis 1` is the Kronecker product `pauliZ ⊗ₖ 1` reindexed to `Fin 4`. -/
theorem two_smul_ex2PauliBasis_one :
    (2 : ℂ) • ex2PauliBasis 1 =
      reindex finProdFinTwoEquiv finProdFinTwoEquiv (pauliZ ⊗ₖ 1) := by
  have hs := finProdFinTwoEquiv_symm_vals
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindex_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

/-- `(2 : ℂ) • ex2PauliBasis 2` is the Kronecker product `1 ⊗ₖ pauliZ` reindexed to `Fin 4`. -/
theorem two_smul_ex2PauliBasis_two :
    (2 : ℂ) • ex2PauliBasis 2 =
      reindex finProdFinTwoEquiv finProdFinTwoEquiv (1 ⊗ₖ pauliZ) := by
  have hs := finProdFinTwoEquiv_symm_vals
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindex_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

/-- `(2 : ℂ) • ex2PauliBasis 3` is the Kronecker product `pauliZ ⊗ₖ pauliZ` reindexed to `Fin 4`.
-/
theorem two_smul_ex2PauliBasis_three :
    (2 : ℂ) • ex2PauliBasis 3 =
      reindex finProdFinTwoEquiv finProdFinTwoEquiv (pauliZ ⊗ₖ pauliZ) := by
  have hs := finProdFinTwoEquiv_symm_vals
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindex_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

end PauliKronecker

section BestDiagFin4
open scoped Matrix.Norms.L2Operator

/-- Every 2-qubit Hermitian Hamiltonian `H₀` admits a Hermitian best diagonal approximant `B₀`
in `diagSubalgebra (Fin 4)` achieving the spectral-norm distance. -/
theorem exists_bestDiagonalApproximant_fin4 {H₀ : Matrix (Fin 4) (Fin 4) ℂ}
    (hH₀ : H₀.IsHermitian) :
    ∃ B₀ ∈ diagSubalgebra (Fin 4), B₀.IsHermitian ∧
      IsMinimal (diagSubalgebra (Fin 4)) (H₀ - B₀) ∧
      ‖H₀ - B₀‖ = Metric.infDist H₀ (diagSubalgebra (Fin 4) : Set (Matrix (Fin 4) (Fin 4) ℂ)) :=
  exists_hermitian_bestApproximant_isMinimal (diagSubalgebra (Fin 4)) hH₀

end BestDiagFin4

/-- The change-of-basis matrix from `stdDiagBasisFin 4` to `ex2PauliBasis` is the symmetric
`4 × 4` Hadamard matrix scaled by `1 / 2`. -/
theorem basisChangeMatrix_ex2PauliBasis_eq :
    basisChangeMatrix (stdDiagBasisFin 4) ex2PauliBasis =
      (1 / 2 : ℝ) • Matrix.of fun k i : Fin 4 ↦
        if k = 0 ∨ i = 0 ∨ k = i then (1 : ℝ) else -1 := by
  ext k i
  rw [basisChangeMatrix_stdDiagBasisFin_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases k <;> fin_cases i <;> simp

/-- Two-dimensional subspace `span {e₀, e₁}` of `ℂ⁴`. -/
def ex2SubspaceS : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {EuclideanSpace.single (0 : Fin 4) (1 : ℂ), EuclideanSpace.single 1 1}

/-- Definitional unfolding of `ex2SubspaceS`. -/
theorem ex2SubspaceS_def :
    ex2SubspaceS =
      Submodule.span ℂ {EuclideanSpace.single (0 : Fin 4) (1 : ℂ), EuclideanSpace.single 1 1} := by
  rfl

/-- Moment of `ex2SubspaceS` in the standard diagonal basis `stdDiagBasisFin 4`. -/
theorem subspaceMoment_ex2SubspaceS_std :
    subspaceMoment ex2SubspaceS (stdDiagBasisFin 4) =
      { ![α, 1 - α, 0, 0] | α ∈ Set.Icc (0 : ℝ) 1 } := by
  let T : Set (Fin 4 → ℝ) := { ![α, 1 - α, 0, 0] | α ∈ Set.Icc (0 : ℝ) 1 }
  have hT_conv : Convex ℝ T := convex_image_Icc (fun α ↦ ![α, 1 - α, 0, 0]) fun a b x y hab ↦ by
    ext k
    fin_cases k <;> simp; linarith
  rw [subspaceMoment_eq_convexHull_inner]
  have hset : { w : Fin 4 → ℝ | ∃ v ∈ ex2SubspaceS, ‖v‖ = 1 ∧
      ∀ k, w k = (⟪v, (stdDiagBasisFin 4 k).toEuclideanLin v⟫_ℂ).re } = T := by
    ext w
    simp only [Set.mem_ofPred_eq, T]
    constructor
    · rintro ⟨v, hvS, hv1, hw⟩
      rw [ex2SubspaceS_def, Submodule.mem_span_pair] at hvS
      obtain ⟨c₀, c₁, rfl⟩ := hvS
      have hsq : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = 1 := by
        have h1 : ‖c₀ • EuclideanSpace.single (0 : Fin 4) (1 : ℂ) +
            c₁ • EuclideanSpace.single (1 : Fin 4) (1 : ℂ)‖ ^ 2 = 1 := by rw [hv1, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
        simpa using h1
      refine ⟨‖c₀‖ ^ 2, ⟨sq_nonneg _, by linarith [sq_nonneg ‖c₁‖]⟩, ?_⟩
      ext k
      rw [hw k, re_inner_stdDiagBasisFin]
      fin_cases k <;> simp [show ‖c₁‖ ^ 2 = 1 - ‖c₀‖ ^ 2 by linarith]
    · rintro ⟨α, hα, rfl⟩
      let v : EuclideanSpace ℂ (Fin 4) :=
        (Real.sqrt α : ℂ) • EuclideanSpace.single (0 : Fin 4) (1 : ℂ) +
          (Real.sqrt (1 - α) : ℂ) • EuclideanSpace.single (1 : Fin 4) (1 : ℂ)
      have hvS : v ∈ ex2SubspaceS := by
        rw [ex2SubspaceS_def]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hαsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.1
      have h1αsq : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (sub_nonneg.mpr hα.2)
      have hv1 : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [v, hαsq, h1αsq]
        nlinarith [norm_nonneg v]
      refine ⟨v, hvS, hv1, fun k ↦ ?_⟩
      rw [re_inner_stdDiagBasisFin]
      fin_cases k <;> simp [v, hαsq, h1αsq]
  rw [hset, hT_conv.convexHull_eq]

/-- Moment of `ex2SubspaceS` in the Pauli-string basis `ex2PauliBasis`. -/
theorem subspaceMoment_ex2SubspaceS_pauli :
    subspaceMoment ex2SubspaceS ex2PauliBasis =
      { (1 / 2 : ℝ) • ![1, 1, 2 * α - 1, 2 * α - 1] | α ∈ Set.Icc (0 : ℝ) 1 } := by
  rw [subspaceMoment_basisChange (isOrthonormalHermitianBasis_stdDiagBasisFin 4)
      isOrthonormalHermitianBasis_ex2PauliBasis ex2SubspaceS,
    basisChangeMatrix_ex2PauliBasis_eq, subspaceMoment_ex2SubspaceS_std]
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · rintro ⟨α, hα, rfl⟩
    refine ⟨![α, 1 - α, 0, 0], ⟨α, hα, rfl⟩, ?_⟩
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

end ExampleTwo

/-! ### 5. Block Subalgebra $\mathcal{D}_2(\mathbb{C}) \oplus M_2(\mathbb{C})$ Example -/

section ExampleThree

/-- The block $C^*$-subalgebra $\mathcal{D}_2(\mathbb{C}) \oplus M_2(\mathbb{C}) \subset
M_4(\mathbb{C})$. -/
def blockSubalgebra : NonUnitalStarSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {B | ∀ i j : Fin 4, i ≠ j → (i.val < 2 ∨ j.val < 2) → B i j = 0}
  mul_mem' {A B} hA hB i j hij hor := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases hor with hi | hj
    · by_cases hik : i = k
      · subst hik; rw [hB i j hij (Or.inl hi), mul_zero]
      · rw [hA i k hik (Or.inl hi), zero_mul]
    · by_cases hkj : k = j
      · subst hkj; rw [hA i k hij (Or.inr hj), zero_mul]
      · rw [hB k j hkj (Or.inr hj), mul_zero]
  add_mem' {A B} hA hB i j hij hor := by simp [hA i j hij hor, hB i j hij hor]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c {A} hA i j hij hor := by simp [hA i j hij hor]
  star_mem' {A} hA i j hij hor := by
    change (Aᴴ) i j = 0
    simp [conjTranspose_apply, hA j i hij.symm hor.symm]

/-- Definitional unfolding of `blockSubalgebra`. -/
theorem blockSubalgebra_def :
    (blockSubalgebra : Set (Matrix (Fin 4) (Fin 4) ℂ)) =
      {B | ∀ i j : Fin 4, i ≠ j → (i.val < 2 ∨ j.val < 2) → B i j = 0} := by rfl

@[simp, grind =]
theorem mem_blockSubalgebra_iff {B : Matrix (Fin 4) (Fin 4) ℂ} :
    B ∈ blockSubalgebra ↔ ∀ i j : Fin 4, i ≠ j → (i.val < 2 ∨ j.val < 2) → B i j = 0 := by rfl

/-- The identity matrix belongs to `blockSubalgebra`. -/
theorem one_mem_blockSubalgebra : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ blockSubalgebra :=
  fun _ _ hij _ ↦ Matrix.one_apply_ne hij

/-- Orthonormal Hermitian basis `{E₀, E₁, E₂, E₃, W^{3,4}, W^{4,3}}` of `blockSubalgebra`. -/
def blockBasis : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 1 1 1
  | 2 => Matrix.single 2 2 1
  | 3 => Matrix.single 3 3 1
  | 4 => Matrix.of fun i j : Fin 4 ↦
      if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then (1 / Real.sqrt 2 : ℂ) else 0
  | 5 => Matrix.of fun i j : Fin 4 ↦
      if i = 2 ∧ j = 3 then -(Complex.I / Real.sqrt 2)
      else if i = 3 ∧ j = 2 then Complex.I / Real.sqrt 2
      else 0

/-- Definitional unfolding of `blockBasis`. -/
theorem blockBasis_def :
    blockBasis = fun k : Fin 6 ↦ match k with
      | 0 => Matrix.single 0 0 1
      | 1 => Matrix.single 1 1 1
      | 2 => Matrix.single 2 2 1
      | 3 => Matrix.single 3 3 1
      | 4 => Matrix.of fun i j : Fin 4 ↦
          if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then (1 / Real.sqrt 2 : ℂ) else 0
      | 5 => Matrix.of fun i j : Fin 4 ↦
          if i = 2 ∧ j = 3 then -(Complex.I / Real.sqrt 2)
          else if i = 3 ∧ j = 2 then Complex.I / Real.sqrt 2
          else 0 := by rfl

@[simp, grind =]
theorem blockBasis_apply (k : Fin 6) (i j : Fin 4) :
    blockBasis k i j = match k with
      | 0 => if i = 0 ∧ j = 0 then 1 else 0
      | 1 => if i = 1 ∧ j = 1 then 1 else 0
      | 2 => if i = 2 ∧ j = 2 then 1 else 0
      | 3 => if i = 3 ∧ j = 3 then 1 else 0
      | 4 => if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then (1 / Real.sqrt 2 : ℂ) else 0
      | 5 => if i = 2 ∧ j = 3 then -(Complex.I / Real.sqrt 2)
          else if i = 3 ∧ j = 2 then Complex.I / Real.sqrt 2
          else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [blockBasis]

/-- `blockBasis` is an orthonormal Hermitian basis of `blockSubalgebra`. -/
theorem isOrthonormalHermitianBasis_blockBasis :
    IsOrthonormalHermitianBasis blockSubalgebra blockBasis := by
  rw [IsOrthonormalHermitianBasis_def]
  have h55a : -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) = 2⁻¹ := by
    ring_nf; rw [Complex.I_sq, inv_sqrt2_sq_C]; norm_num
  have h55b : -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) = 2⁻¹ := by
    ring_nf; rw [Complex.I_sq, inv_sqrt2_sq_C]; norm_num
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k i l hil hor ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply] <;> ring
  · fin_cases j <;> fin_cases k <;>
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, div_eq_mul_inv, inv_sqrt2_mul_C,
        h55a, h55b, hhalf]
  · fin_cases k <;> fin_cases i <;> fin_cases l <;> simp at hil hor ⊢
  · have hXeq : X =
        X 0 0 • blockBasis 0 + X 1 1 • blockBasis 1 +
        X 2 2 • blockBasis 2 + X 3 3 • blockBasis 3 +
        ((1 / Real.sqrt 2 : ℂ) * (X 2 3 + X 3 2)) • blockBasis 4 +
        ((Complex.I / Real.sqrt 2 : ℂ) * (X 2 3 - X 3 2)) • blockBasis 5 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i <;> simp
      · by_cases hor : i.val < 2 ∨ j.val < 2
        · rw [mem_blockSubalgebra_iff.mp hX i j hij hor]
          have hs : ∀ a : Fin 4, Matrix.single a a (X a a) i j = 0 := fun a ↦ by
            simp only [Matrix.single_apply]
            split_ifs with h
            · exact False.elim (hij (h.1.symm.trans h.2))
            · rfl
          rcases hor with hi | hj
          · have hi2 : i ≠ 2 := fun h ↦ by subst h; omega
            have hi3 : i ≠ 3 := fun h ↦ by subst h; omega
            simp [blockBasis, hs, hi2, hi3]
          · have hj2 : j ≠ 2 := fun h ↦ by subst h; omega
            have hj3 : j ≠ 3 := fun h ↦ by subst h; omega
            simp [blockBasis, hs, hj2, hj3]
        · have hij23 : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by omega
          rcases hij23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · suffices X 2 3 =
                (1 / Real.sqrt 2 : ℂ) * (X 2 3 + X 3 2) * (1 / Real.sqrt 2 : ℂ) +
                (Complex.I / Real.sqrt 2 : ℂ) * (X 2 3 - X 3 2) *
                  (-(Complex.I / Real.sqrt 2)) by
              simpa [blockBasis] using this
            ring_nf
            rw [Complex.I_sq, inv_sqrt2_sq_C]
            ring
          · suffices X 3 2 =
                (1 / Real.sqrt 2 : ℂ) * (X 2 3 + X 3 2) * (1 / Real.sqrt 2 : ℂ) +
                (Complex.I / Real.sqrt 2 : ℂ) * (X 2 3 - X 3 2) *
                  (Complex.I / Real.sqrt 2) by
              simpa [blockBasis] using this
            ring_nf
            rw [Complex.I_sq, inv_sqrt2_sq_C]
            ring
    rw [hXeq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Exact formula for `coordProjMap blockBasis (rankOneDensity v)` including the positive sign on
the imaginary-part coordinate. -/
theorem coordProjMap_blockBasis_rankOneDensity (v : EuclideanSpace ℂ (Fin 4)) :
    coordProjMap blockBasis (rankOneDensity v) =
      ![‖v.ofLp 0‖ ^ 2, ‖v.ofLp 1‖ ^ 2, ‖v.ofLp 2‖ ^ 2, ‖v.ofLp 3‖ ^ 2,
        (2 / Real.sqrt 2) * (star (v.ofLp 2) * v.ofLp 3).re,
        (2 / Real.sqrt 2) * (star (v.ofLp 2) * v.ofLp 3).im] := by
  have hdiag : ∀ m : Fin 4, (rankOneDensity v * stdDiagBasisFin 4 m).trace.re = ‖v.ofLp m‖ ^ 2 :=
    fun m ↦ by
      rw [← coordProjMap_apply, coordProjMap_stdDiagBasisFin_apply, rankOneDensity_apply,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hdiv : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have h2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  ext k
  rw [coordProjMap_apply]
  fin_cases k
  · simpa [blockBasis, stdDiagBasisFin] using hdiag 0
  · simpa [blockBasis, stdDiagBasisFin] using hdiag 1
  · simpa [blockBasis, stdDiagBasisFin] using hdiag 2
  · simpa [blockBasis, stdDiagBasisFin] using hdiag 3
  · suffices (v.ofLp 2 * star (v.ofLp 3) * (1 / Real.sqrt 2 : ℂ) +
        v.ofLp 3 * star (v.ofLp 2) * (1 / Real.sqrt 2 : ℂ)).re =
        Real.sqrt 2 * (star (v.ofLp 2) * v.ofLp 3).re by
      simpa [blockBasis, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, hdiv] using this
    have hr : (1 / Real.sqrt 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      push_cast; field_simp; rw [h2c]
    rw [hr, ← add_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · suffices (v.ofLp 2 * star (v.ofLp 3) * (Complex.I / Real.sqrt 2) +
        v.ofLp 3 * star (v.ofLp 2) * -(Complex.I / Real.sqrt 2)).re =
        Real.sqrt 2 * (star (v.ofLp 2) * v.ofLp 3).im by
      simpa [blockBasis, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, hdiv] using this
    have hi : Complex.I / (Real.sqrt 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp; rw [h2c]
    rw [hi, mul_neg, ← sub_eq_add_neg, ← sub_mul, Complex.mul_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp only [Complex.star_def, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      mul_zero, mul_one, sub_zero, add_zero]
    ring

/-- Unit vector `(1 / 2, 1 / 2, 1 / 2, 1 / 2)` in `ℂ⁴`. -/
def ex3VecS : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2]

/-- Definitional unfolding of `ex3VecS`. -/
theorem ex3VecS_def : ex3VecS = WithLp.toLp 2 ![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2] := by rfl

@[simp, grind =]
theorem ex3VecS_apply (i : Fin 4) :
    ex3VecS.ofLp i = ![(1 / 2 : ℂ), 1 / 2, 1 / 2, 1 / 2] i := by rfl

/-- Unit vector `(-1 / 2, -1 / 2, 1 / 2, 1 / 2)` in `ℂ⁴`. -/
def ex3VecV : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![-(1 / 2 : ℂ), -(1 / 2 : ℂ), 1 / 2, 1 / 2]

/-- Definitional unfolding of `ex3VecV`. -/
theorem ex3VecV_def :
    ex3VecV = WithLp.toLp 2 ![-(1 / 2 : ℂ), -(1 / 2 : ℂ), 1 / 2, 1 / 2] := by rfl

@[simp, grind =]
theorem ex3VecV_apply (i : Fin 4) :
    ex3VecV.ofLp i = ![-(1 / 2 : ℂ), -(1 / 2 : ℂ), 1 / 2, 1 / 2] i := by rfl

/-- One-dimensional subspace `span {ex3VecS}` of `ℂ⁴`. -/
def ex3SubspaceS : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := Submodule.span ℂ {ex3VecS}

/-- Definitional unfolding of `ex3SubspaceS`. -/
theorem ex3SubspaceS_def : ex3SubspaceS = Submodule.span ℂ {ex3VecS} := by rfl

/-- One-dimensional subspace `span {ex3VecV}` of `ℂ⁴`. -/
def ex3SubspaceV : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := Submodule.span ℂ {ex3VecV}

/-- Definitional unfolding of `ex3SubspaceV`. -/
theorem ex3SubspaceV_def : ex3SubspaceV = Submodule.span ℂ {ex3VecV} := by rfl

private lemma norm_ex3VecS : ‖ex3VecS‖ = 1 := by
  have hsq : ‖ex3VecS‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [ex3VecS_apply]; norm_num
  nlinarith [norm_nonneg ex3VecS]

private lemma norm_ex3VecV : ‖ex3VecV‖ = 1 := by
  have hsq : ‖ex3VecV‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [ex3VecV_apply]; norm_num
  nlinarith [norm_nonneg ex3VecV]

/-- `ex3SubspaceS` and `ex3SubspaceV` are orthogonal. -/
theorem ex3SubspaceS_orthogonal_ex3SubspaceV : ex3SubspaceS ⟂ ex3SubspaceV := by
  rw [ex3SubspaceS_def, ex3SubspaceV_def]
  intro u hu v hv
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [inner_smul_left, inner_smul_right]
  have h0 : ⟪ex3VecV, ex3VecS⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [ex3VecS_apply, ex3VecV_apply, Complex.conj_ofNat]
    norm_num
  rw [h0, mul_zero, mul_zero]

/-- Moment of `ex3SubspaceS` in `blockBasis`. -/
theorem subspaceMoment_ex3SubspaceS_block :
    subspaceMoment ex3SubspaceS blockBasis =
      { ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / (2 * Real.sqrt 2), 0] } := by
  rw [ex3SubspaceS_def, subspaceMoment_span_singleton norm_ex3VecS,
    coordProjMap_blockBasis_rankOneDensity]
  have h4 : (2 / Real.sqrt 2) * (star (ex3VecS.ofLp 2) * ex3VecS.ofLp 3).re =
      1 / (2 * Real.sqrt 2) := by
    simp only [ex3VecS_apply, Complex.star_def]
    norm_num
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  congr 1
  ext k
  fin_cases k
  · norm_num [ex3VecS_apply]
  · norm_num [ex3VecS_apply]
  · norm_num [ex3VecS_apply]
  · norm_num [ex3VecS_apply]
  · simpa using h4
  · simp [ex3VecS_apply]

/-- Moment of `ex3SubspaceV` in `blockBasis`. -/
theorem subspaceMoment_ex3SubspaceV_block :
    subspaceMoment ex3SubspaceV blockBasis =
      { ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / (2 * Real.sqrt 2), 0] } := by
  rw [ex3SubspaceV_def, subspaceMoment_span_singleton norm_ex3VecV,
    coordProjMap_blockBasis_rankOneDensity]
  have h4 : (2 / Real.sqrt 2) * (star (ex3VecV.ofLp 2) * ex3VecV.ofLp 3).re =
      1 / (2 * Real.sqrt 2) := by
    simp only [ex3VecV_apply, Complex.star_def]
    norm_num
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  congr 1
  ext k
  fin_cases k
  · norm_num [ex3VecV_apply]
  · norm_num [ex3VecV_apply]
  · norm_num [ex3VecV_apply]
  · norm_num [ex3VecV_apply]
  · simpa using h4
  · simp [ex3VecV_apply]

/-- Rank-one orthogonal projection onto `ex3SubspaceS`. -/
def ex3P : Matrix (Fin 4) (Fin 4) ℂ := projMatrix ex3SubspaceS

/-- Definitional unfolding of `ex3P`. -/
theorem ex3P_def : ex3P = projMatrix ex3SubspaceS := by rfl

/-- Rank-one orthogonal projection onto `ex3SubspaceV`. -/
def ex3Q : Matrix (Fin 4) (Fin 4) ℂ := projMatrix ex3SubspaceV

/-- Definitional unfolding of `ex3Q`. -/
theorem ex3Q_def : ex3Q = projMatrix ex3SubspaceV := by rfl

/-- Explicit matrix formula for `ex3P`. -/
theorem ex3P_eq : ex3P = (1 / 4 : ℂ) • Matrix.of fun (_ _ : Fin 4) ↦ (1 : ℂ) := by
  rw [ex3P_def, ex3SubspaceS_def, projMatrix_span_singleton norm_ex3VecS]
  ext i j
  rw [rankOneDensity_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [ex3VecS_apply] <;> norm_num

@[simp, grind =]
theorem ex3P_apply (i j : Fin 4) : ex3P i j = 1 / 4 := by
  rw [ex3P_eq, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one]

/-- Explicit matrix formula for `ex3Q`. -/
theorem ex3Q_eq :
    ex3Q = (1 / 4 : ℂ) • Matrix.of fun i j : Fin 4 ↦
      if (i.val < 2 ↔ j.val < 2) then (1 : ℂ) else -1 := by
  rw [ex3Q_def, ex3SubspaceV_def, projMatrix_span_singleton norm_ex3VecV]
  ext i j
  rw [rankOneDensity_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [ex3VecV_apply] <;> norm_num

@[simp, grind =]
theorem ex3Q_apply (i j : Fin 4) :
    ex3Q i j = (1 / 4 : ℂ) * if (i.val < 2 ↔ j.val < 2) then 1 else -1 := by
  rw [ex3Q_eq, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]

/-- The family `lam • (ex3P - ex3Q) + mu • (1 - ex3P - ex3Q)` of matrices minimal with respect
to `blockSubalgebra`. -/
def ex3MinimalMatrix (lam mu : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (lam : ℂ) • (ex3P - ex3Q) + (mu : ℂ) • (1 - ex3P - ex3Q)

/-- Definitional unfolding of `ex3MinimalMatrix`. -/
theorem ex3MinimalMatrix_def (lam mu : ℝ) :
    ex3MinimalMatrix lam mu = (lam : ℂ) • (ex3P - ex3Q) + (mu : ℂ) • (1 - ex3P - ex3Q) := by rfl

@[simp, grind =]
theorem ex3MinimalMatrix_apply (lam mu : ℝ) (i j : Fin 4) :
    ex3MinimalMatrix lam mu i j =
      (lam : ℂ) * (if (i.val < 2 ↔ j.val < 2) then 0 else (1 / 2 : ℂ)) +
      (mu : ℂ) * (if i = j then (1 / 2 : ℂ)
        else if (i.val < 2 ↔ j.val < 2) then -(1 / 2 : ℂ) else 0) := by
  rw [ex3MinimalMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_mul,
    ex3P_apply, ex3Q_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, iff_self]
    ring
  · by_cases hlt : i.val < 2 ↔ j.val < 2 <;> simp only [hij, hlt, ↓reduceIte] <;> ring

section Ex3Minimal
open scoped Matrix.Norms.L2Operator

/-- For `0 < mu` and `mu < lam`, `ex3MinimalMatrix lam mu` is `blockSubalgebra`-minimal. -/
theorem isMinimal_ex3MinimalMatrix {lam mu : ℝ} (hmu : 0 < mu) (hml : mu < lam) :
    IsMinimal blockSubalgebra (ex3MinimalMatrix lam mu) := by
  have hS : ex3SubspaceS ≠ ⊥ := by
    rw [ex3SubspaceS_def, Submodule.ne_bot_iff]
    refine ⟨ex3VecS, Submodule.subset_span (Set.mem_singleton _), fun h0 ↦ ?_⟩
    have hn := norm_ex3VecS; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hV : ex3SubspaceV ≠ ⊥ := by
    rw [ex3SubspaceV_def, Submodule.ne_bot_iff]
    refine ⟨ex3VecV, Submodule.subset_span (Set.mem_singleton _), fun h0 ↦ ?_⟩
    have hn := norm_ex3VecV; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hmom : (subspaceMoment ex3SubspaceS blockBasis ∩
      subspaceMoment ex3SubspaceV blockBasis).Nonempty := by
    rw [subspaceMoment_ex3SubspaceS_block, subspaceMoment_ex3SubspaceV_block]
    exact ⟨![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / (2 * Real.sqrt 2), 0], rfl, rfl⟩
  let E : Matrix (Fin 4) (Fin 4) ℂ := 1 - ex3P - ex3Q
  have hEh : E.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, conjTranspose_apply]
  have hEidem : E * E = E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
  let R : Matrix (Fin 4) (Fin 4) ℂ := (mu : ℂ) • E
  have hRh : R.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hEh.eq]
  have hRnorm : ‖R‖ ≤ lam := by
    rw [show R = (mu : ℂ) • E from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hmu.le]
    exact (mul_le_of_le_one_right hmu.le
      (opNorm_le_one_of_isHermitian_idempotent' hEh hEidem)).trans hml.le
  have hRmul : R * (projMatrix ex3SubspaceS + projMatrix ex3SubspaceV) = 0 := by
    rw [← ex3P_def, ← ex3Q_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, E, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
  have hmin := isMinimal_of_inter_subspaceMoment_nonempty blockSubalgebra hS hV
    ex3SubspaceS_orthogonal_ex3SubspaceV one_mem_blockSubalgebra
    isOrthonormalHermitianBasis_blockBasis hmom (by linarith) hRh hRnorm hRmul
  simpa only [ex3MinimalMatrix_def, ex3P_def, ex3Q_def, R, E] using hmin

end Ex3Minimal

end ExampleThree

end Papers.arxiv_2604_16041

end
