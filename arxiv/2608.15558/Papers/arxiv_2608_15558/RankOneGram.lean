module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2608_15558.Defs
public import Papers.arxiv_2608_15558.RankOneOuter

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Papers.arxiv_2608_15558.RankOneScalar
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gram Matrix Factorization, Schatten Reduction, and Spectral Equality for arXiv:2608.15558

This module formalizes the Gram matrix reduction of Section 3 (for both `2 ≤ p < ∞` and the
`p = ∞` endpoint) of `arXiv:2608.15558` under standard Lean axioms: column-weighted matrices `U, V`,
Gram matrices `L = Uᴴ * U` and `G = Vᴴ * V`, Schatten `p`-quasinorm identities via
`K = √L * G * √L`, trace-power and Hermitian trace-Rayleigh `maxEigenvalue` bounds with equality
characterization, and the spectral rank-one and `β I + (λ - β) w w*` reconstructions.

## Main declarations

- **Column-weighted matrices and Gram factorization**:
  `Papers.arxiv_2608_15558.colWeightedMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2608_15558.sum_smul_rankOneOuter_eq_mul_conjTranspose`,
  `Papers.arxiv_2608_15558.sum_abs_smul_rankOneOuter_eq_mul_conjTranspose`,
  `Papers.arxiv_2608_15558.conjTranspose_colWeightedMatrix_mul_self_apply`,
  `Papers.arxiv_2608_15558.conjTranspose_colWeightedMatrix_mul_self_diag`,
  `Papers.arxiv_2608_15558.posSemidef_conjTranspose_colWeightedMatrix_mul_self`,
  `Papers.arxiv_2608_15558.trace_conjTranspose_colWeightedMatrix_mul_self`.
- **Schatten and operator norm identities via Gram matrices**:
  `Papers.arxiv_2608_15558.schattenNorm_conjTranspose_mul_self`,
  `Papers.arxiv_2608_15558.schattenNorm_mul_conjTranspose_self_eq`,
  `Papers.arxiv_2608_15558.l2_opNorm_mul_conjTranspose_self_eq`,
  `Papers.arxiv_2608_15558.schattenNorm_rpow_of_posSemidef`,
  `Papers.arxiv_2608_15558.schattenNorm_rpow_eq_sum_eigenvalues₀_of_posSemidef`,
  `Papers.arxiv_2608_15558.schattenNorm_rankOneSum_rpow`,
  `Papers.arxiv_2608_15558.schattenNorm_absRankOneSum_rpow`.
- **Trace-power, trace-Rayleigh, and spectral equality classification**:
  `Papers.arxiv_2608_15558.re_trace_rpow_le_rpow_re_trace`,
  `Papers.arxiv_2608_15558.re_trace_sqrt_mul_mul_sqrt_eq_re_trace_mul`,
  `Papers.arxiv_2608_15558.re_trace_mul_le_maxEigenvalue_mul_re_trace`,
  `Papers.arxiv_2608_15558.re_trace_mul_eq_maxEigenvalue_mul_re_trace_iff`,
  `Papers.arxiv_2608_15558.posSemidef_l2_opNorm_le_re_trace`,
  `Papers.arxiv_2608_15558.posSemidef_eq_re_trace_smul_rankOneOuter_of_l2_opNorm_eq`,
  `Papers.arxiv_2608_15558.re_trace_le_card_mul_maxEigenvalue`,
  `Papers.arxiv_2608_15558.eq_maxEigenvalue_smul_one_of_re_trace_eq`,
  `Papers.arxiv_2608_15558.exists_unit_maxEigenvector`,
  `Papers.arxiv_2608_15558.eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul_of_finrank_eq_one`,
  `Papers.arxiv_2608_15558.eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul`,
  `Papers.arxiv_2608_15558.eq_smul_one_add_rankOneOuter_of_eigenvalues₀`,
  `Papers.arxiv_2608_15558.posDef_smul_one_add_rankOneOuter`,
  `Papers.arxiv_2608_15558.card_le_of_posDef_conjTranspose_mul_self`.

## Source correspondence

Corresponds to Section 3 (matrix-level Gram factorization, Schatten reduction, trace bounds,
and spectral equality classification) of `paper.tex`
(`arXiv:2608.15558`):
- `\label{eq:rank-one-factorization}` and `\label{eq:common-diagonal}`:
  `colWeightedMatrix`, `sum_smul_rankOneOuter_eq_mul_conjTranspose`,
  `sum_abs_smul_rankOneOuter_eq_mul_conjTranspose`,
  `conjTranspose_colWeightedMatrix_mul_self_apply`,
  `conjTranspose_colWeightedMatrix_mul_self_diag`, `trace_conjTranspose_colWeightedMatrix_mul_self`.
- `\label{eq:rank-one-traces}`: `schattenNorm_rankOneSum_rpow`, `schattenNorm_absRankOneSum_rpow`.
- `\label{eq:trace-power}` and `\label{eq:trace-LG}`: `re_trace_rpow_le_rpow_re_trace`,
  `re_trace_mul_le_maxEigenvalue_mul_re_trace`, `re_trace_mul_eq_maxEigenvalue_mul_re_trace_iff`.
- `\label{eq:equality-gram}` and `n ≥ m` necessity:
  `eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul`,
  `eq_smul_one_add_rankOneOuter_of_eigenvalues₀`,
  `posDef_smul_one_add_rankOneOuter`, `card_le_of_posDef_conjTranspose_mul_self`.
- `p = ∞` endpoint: `l2_opNorm_mul_conjTranspose_self_eq`,
  `posSemidef_l2_opNorm_le_re_trace`,
  `posSemidef_eq_re_trace_smul_rankOneOuter_of_l2_opNorm_eq`,
  `re_trace_le_card_mul_maxEigenvalue`, `eq_maxEigenvalue_smul_one_of_re_trace_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### Column-Weighted Matrices and Gram Factorization -/

section GramFactorization

/-- Column-weighted matrix `colWeightedMatrix r u` whose `k`-th column is `√(r k) • u k`. -/
def colWeightedMatrix {𝕜 ι α : Type*} [RCLike 𝕜] (r : α → ℝ)
    (u : α → EuclideanSpace 𝕜 ι) : Matrix ι α 𝕜 :=
  Matrix.of fun i k ↦ (√(r k) : 𝕜) * (u k).ofLp i

/-- Definitional expansion of `colWeightedMatrix`. -/
theorem colWeightedMatrix_def {𝕜 ι α : Type*} [RCLike 𝕜] (r : α → ℝ)
    (u : α → EuclideanSpace 𝕜 ι) :
    colWeightedMatrix r u = Matrix.of fun i k ↦ (√(r k) : 𝕜) * (u k).ofLp i := by
  delta colWeightedMatrix; rfl

/-- Entrywise formula `(colWeightedMatrix r u) i k = √(r k) * (u k).ofLp i`. -/
@[simp, grind =]
theorem colWeightedMatrix_apply {𝕜 ι α : Type*} [RCLike 𝕜] (r : α → ℝ)
    (u : α → EuclideanSpace 𝕜 ι) (i : ι) (k : α) :
    colWeightedMatrix r u i k = (√(r k) : 𝕜) * (u k).ofLp i := by
  rw [colWeightedMatrix_def, Matrix.of_apply]

/-- Factorization of a rank-at-most-one sum: for `r k ≥ 0`,
`∑ k, (r k : 𝕜) • rankOneOuter (u k) (v k) = colWeightedMatrix r u * (colWeightedMatrix r v)ᴴ`. -/
theorem sum_smul_rankOneOuter_eq_mul_conjTranspose {𝕜 ι α : Type*} [RCLike 𝕜] [Fintype α]
    {r : α → ℝ} (hr : ∀ k, 0 ≤ r k) (u v : α → EuclideanSpace 𝕜 ι) :
    ∑ k : α, (r k : 𝕜) • rankOneOuter (u k) (v k) =
      colWeightedMatrix r u * (colWeightedMatrix r v)ᴴ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, colWeightedMatrix_apply,
    star_mul, RCLike.star_def, RCLike.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsqrt : (√(r k) : 𝕜) * (√(r k) : 𝕜) = (r k : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hr k)]
  calc (r k : 𝕜) * ((u k).ofLp i * star ((v k).ofLp j))
      = ((√(r k) : 𝕜) * (√(r k) : 𝕜)) * ((u k).ofLp i * star ((v k).ofLp j)) := by
        rw [hsqrt]
    _ = (√(r k) : 𝕜) * (u k).ofLp i * (star ((v k).ofLp j) * (√(r k) : 𝕜)) := by ring

section AbsFactorization

attribute [local instance] Classical.decEq

/-- Factorization of the sum of moduli of a rank-at-most-one family: when `0 ≤ r k` and
`0 < r k → ‖u k‖ = 1 ∧ ‖v k‖ = 1`,
`∑ k, CFC.abs ((r k : 𝕜) • rankOneOuter (u k) (v k)) = V * Vᴴ` where
`V = colWeightedMatrix r v`. -/
theorem sum_abs_smul_rankOneOuter_eq_mul_conjTranspose {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype α] {r : α → ℝ} (hr : ∀ k, 0 ≤ r k)
    {u v : α → EuclideanSpace 𝕜 ι} (huv : ∀ k, 0 < r k → ‖u k‖ = 1 ∧ ‖v k‖ = 1) :
    ∑ k : α, CFC.abs ((r k : 𝕜) • rankOneOuter (u k) (v k)) =
      colWeightedMatrix r v * (colWeightedMatrix r v)ᴴ := by
  have hterm (k : α) :
      CFC.abs ((r k : 𝕜) • rankOneOuter (u k) (v k)) =
        (r k : 𝕜) • rankOneOuter (v k) (v k) := by
    rcases (hr k).eq_or_lt with h0 | hpos
    · rw [← h0, RCLike.ofReal_zero, zero_smul, CFC.abs_zero, zero_smul]
    · obtain ⟨hu, hv⟩ := huv k hpos
      exact abs_smul_rankOneOuter (hr k) hu hv
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  exact sum_smul_rankOneOuter_eq_mul_conjTranspose hr v v

end AbsFactorization

/-- Off-diagonal and general entry formula for the Gram matrix `Uᴴ * U` of
`U = colWeightedMatrix r u`: `(Uᴴ * U) j k = √(r j * r k) * ⟪u j, u k⟫_𝕜`. -/
theorem conjTranspose_colWeightedMatrix_mul_self_apply {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] {r : α → ℝ} (hr : ∀ k, 0 ≤ r k)
    (u : α → EuclideanSpace 𝕜 ι) (j k : α) :
    ((colWeightedMatrix r u)ᴴ * colWeightedMatrix r u) j k =
      (√(r j * r k) : 𝕜) * ⟪u j, u k⟫_𝕜 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colWeightedMatrix_apply,
    star_mul, RCLike.star_def, RCLike.conj_ofReal,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.sqrt_mul (hr j), RCLike.ofReal_mul]
  ring

/-- Diagonal entry formula for the Gram matrix `Uᴴ * U` of `U = colWeightedMatrix r u`: when
`0 ≤ r k` and `0 < r k → ‖u k‖ = 1`, `(Uᴴ * U) k k = (r k : 𝕜)`. -/
theorem conjTranspose_colWeightedMatrix_mul_self_diag {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] {r : α → ℝ} (hr : ∀ k, 0 ≤ r k) {u : α → EuclideanSpace 𝕜 ι}
    (hu : ∀ k, 0 < r k → ‖u k‖ = 1) (k : α) :
    ((colWeightedMatrix r u)ᴴ * colWeightedMatrix r u) k k = (r k : 𝕜) := by
  rw [conjTranspose_colWeightedMatrix_mul_self_apply hr u k k,
    Real.sqrt_mul_self (hr k)]
  rcases (hr k).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp [inner_self_eq_norm_sq_to_K, hu k hpos]

/-- The Gram matrix `(colWeightedMatrix r u)ᴴ * colWeightedMatrix r u` is positive
semidefinite. -/
theorem posSemidef_conjTranspose_colWeightedMatrix_mul_self {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] [Finite α] (r : α → ℝ) (u : α → EuclideanSpace 𝕜 ι) :
    ((colWeightedMatrix r u)ᴴ * colWeightedMatrix r u).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- Trace of the Gram matrix `(colWeightedMatrix r u)ᴴ * colWeightedMatrix r u`: when
`0 ≤ r k` and `0 < r k → ‖u k‖ = 1`, `re Tr(Uᴴ * U) = ∑ k, r k`. -/
theorem trace_conjTranspose_colWeightedMatrix_mul_self {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype α] {r : α → ℝ} (hr : ∀ k, 0 ≤ r k)
    {u : α → EuclideanSpace 𝕜 ι} (hu : ∀ k, 0 < r k → ‖u k‖ = 1) :
    RCLike.re ((colWeightedMatrix r u)ᴴ * colWeightedMatrix r u).trace = ∑ k : α, r k := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_colWeightedMatrix_mul_self_diag hr hu k, RCLike.ofReal_re]

end GramFactorization

/-! ### Schatten `p`-Quasinorm and Operator Norm Identities via Gram Matrices -/

section GramSchatten

private lemma singularValues_conjTranspose_mul_self {𝕜 a b : Type*} [RCLike 𝕜]
    [Fintype a] [Fintype b] [DecidableEq b] (X : Matrix a b 𝕜)
    (k : Fin (Fintype.card b)) :
    (Xᴴ * X).toEuclideanLin.singularValues k = X.toEuclideanLin.singularValues k ^ 2 := by
  classical
  let T := X.toEuclideanLin
  let eFin : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 b)) ≃ Fin (Fintype.card b) :=
    finCongr finrank_euclideanSpace
  let e := T.rightSingularBasis.reindex eFin
  have hcomp : (Xᴴ * X).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact toLpLin_mul_same (p := 2) Xᴴ X
  have hS_eig (i : Fin (Fintype.card b)) :
      (Xᴴ * X).toEuclideanLin (e i) =
        ((T.singularValues i ^ 2 : ℝ) : 𝕜) • e i := by
    rw [hcomp]
    simpa [e, eFin] using T.adjoint_comp_self_rightSingularBasis (eFin.symm i)
  have hGram_eig (i : Fin (Fintype.card b)) :
      (LinearMap.adjoint (Xᴴ * X).toEuclideanLin ∘ₗ (Xᴴ * X).toEuclideanLin) (e i) =
        (((T.singularValues i ^ 2) ^ 2 : ℝ) : 𝕜) • e i := by
    rw [LinearMap.comp_apply, hS_eig i, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_conjTranspose_mul_self X).eq, hS_eig i, smul_smul, ← RCLike.ofReal_mul]
    congr 2
    ring
  have hanti : Antitone fun i : Fin (Fintype.card b) ↦ (T.singularValues i ^ 2) ^ 2 := by
    intro i j hij
    exact pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hij) 2) 2
  have hsq :=
    (Xᴴ * X).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e hanti hGram_eig k
  exact (sq_eq_sq₀ ((Xᴴ * X).toEuclideanLin.singularValues_nonneg k) (sq_nonneg _)).mp hsq

/-- For any rectangular matrix `X` and `0 < p`,
`schattenNorm p (Xᴴ * X) = schattenNorm (2 * p) X ^ 2`. -/
theorem schattenNorm_conjTranspose_mul_self {𝕜 a b : Type*} [RCLike 𝕜]
    [Fintype a] [Fintype b] [DecidableEq b] {p : ℝ} (hp : 0 < p) (X : Matrix a b 𝕜) :
    schattenNorm p (Xᴴ * X) = schattenNorm (2 * p) X ^ 2 := by
  have hsum :
      ∑ i : Fin (Fintype.card b), ((Xᴴ * X).toEuclideanLin.singularValues i) ^ p =
        ∑ i : Fin (Fintype.card b), (X.toEuclideanLin.singularValues i) ^ (2 * p) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [singularValues_conjTranspose_mul_self X i,
      ← Real.rpow_natCast (X.toEuclideanLin.singularValues i) 2,
      ← Real.rpow_mul (X.toEuclideanLin.singularValues_nonneg i), Nat.cast_ofNat]
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card b), (X.toEuclideanLin.singularValues i) ^ (2 * p) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (X.toEuclideanLin.singularValues_nonneg i) _
  rw [schattenNorm_def, schattenNorm_def, hsum, ← Real.rpow_natCast,
    ← Real.rpow_mul hsum_nonneg, Nat.cast_ofNat]
  congr 1
  field_simp [hp.ne']

/-- For any rectangular matrix `X` and `0 < p`,
`schattenNorm p (X * Xᴴ) = schattenNorm p (Xᴴ * X)`. -/
theorem schattenNorm_mul_conjTranspose_self_eq {𝕜 a b : Type*} [RCLike 𝕜]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {p : ℝ} (hp : 0 < p)
    (X : Matrix a b 𝕜) :
    schattenNorm p (X * Xᴴ) = schattenNorm p (Xᴴ * X) := by
  have h1 := schattenNorm_conjTranspose_mul_self hp Xᴴ
  rw [conjTranspose_conjTranspose, schattenNorm_conjTranspose (mul_pos two_pos hp)] at h1
  exact h1.trans (schattenNorm_conjTranspose_mul_self hp X).symm

/-- For any rectangular matrix `X`, `‖X * Xᴴ‖ = ‖Xᴴ * X‖` in the Euclidean operator norm. -/
theorem l2_opNorm_mul_conjTranspose_self_eq {𝕜 a b : Type*} [RCLike 𝕜]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (X : Matrix a b 𝕜) :
    ‖X * Xᴴ‖ = ‖Xᴴ * X‖ := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Xᴴ
  rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h1
  exact h1.trans (Matrix.l2_opNorm_conjTranspose_mul_self X).symm

/-- For a positive-semidefinite matrix `M` and `0 < p`,
`schattenNorm p M ^ p = RCLike.re ((M ^ p).trace)`. -/
theorem schattenNorm_rpow_of_posSemidef {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜} (hM : M.PosSemidef)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm p M ^ p = RCLike.re ((M ^ p).trace) := by
  have hMp : (M ^ p).PosSemidef := posSemidef_rpow M p
  have htr_nonneg : 0 ≤ RCLike.re ((M ^ p).trace) := by
    rw [hMp.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [RCLike.ofReal_re]
    exact hMp.eigenvalues_nonneg i
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hM,
    ← Real.rpow_mul htr_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For a positive-semidefinite matrix `M` and `0 < p`,
`schattenNorm p M ^ p = ∑ i, (hM.isHermitian.eigenvalues₀ i) ^ p`. -/
theorem schattenNorm_rpow_eq_sum_eigenvalues₀_of_posSemidef {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜} (hM : M.PosSemidef)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm p M ^ p =
      ∑ i : Fin (Fintype.card ι), (hM.isHermitian.eigenvalues₀ i) ^ p := by
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card ι), (M.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (M.toEuclideanLin.singularValues_nonneg i) p
  rw [schattenNorm_def, ← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singularValues_toEuclideanLin_of_posSemidef hM i]

/-- Reduction of the Schatten `p`-norm of `U * Vᴴ` (`0 < p`) to the Gram sandwich
`K = CFC.sqrt (Uᴴ * U) * (Vᴴ * V) * CFC.sqrt (Uᴴ * U)`:
`schattenNorm p (U * Vᴴ) ^ p = RCLike.re ((K ^ (p / 2)).trace)`. -/
theorem schattenNorm_rankOneSum_rpow {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {p : ℝ} (hp : 0 < p) (U V : Matrix ι α 𝕜) :
    schattenNorm p (U * Vᴴ) ^ p =
      RCLike.re (((CFC.sqrt (Uᴴ * U) * (Vᴴ * V) * CFC.sqrt (Uᴴ * U)) ^ (p / 2)).trace) := by
  let L : Matrix α α 𝕜 := Uᴴ * U
  let G : Matrix α α 𝕜 := Vᴴ * V
  let S : Matrix α α 𝕜 := CFC.sqrt L
  let K : Matrix α α 𝕜 := S * G * S
  let Y : Matrix ι α 𝕜 := V * S
  have hL : L.PosSemidef := posSemidef_conjTranspose_mul_self U
  have hSh : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian.eq
  have hSsq : S * S = L := CFC.sqrt_mul_sqrt_self L hL.nonneg
  have hYYh : Y * Yᴴ = (U * Vᴴ)ᴴ * (U * Vᴴ) := by
    calc Y * Yᴴ = V * S * (Sᴴ * Vᴴ) := by simp only [Y, conjTranspose_mul]
      _ = V * (S * S) * Vᴴ := by rw [hSh]; simp only [Matrix.mul_assoc]
      _ = V * L * Vᴴ := by rw [hSsq]
      _ = (U * Vᴴ)ᴴ * (U * Vᴴ) := by
          simp only [L, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hYhY : Yᴴ * Y = K := by
    calc Yᴴ * Y = (Sᴴ * Vᴴ) * (V * S) := by simp only [Y, conjTranspose_mul]
      _ = S * G * S := by rw [hSh]; simp only [G, Matrix.mul_assoc]
  have hK : K.PosSemidef := hYhY ▸ posSemidef_conjTranspose_mul_self Y
  have hp2 : 0 < p / 2 := half_pos hp
  have hp_fac : 2 * (p / 2) = p := by ring
  calc schattenNorm p (U * Vᴴ) ^ p
      = (schattenNorm (2 * (p / 2)) (U * Vᴴ) ^ 2) ^ (p / 2) := by
        rw [hp_fac, ← Real.rpow_natCast (schattenNorm p (U * Vᴴ)) 2,
          ← Real.rpow_mul (schattenNorm_nonneg p _), Nat.cast_ofNat, hp_fac]
    _ = schattenNorm (p / 2) ((U * Vᴴ)ᴴ * (U * Vᴴ)) ^ (p / 2) := by
        rw [schattenNorm_conjTranspose_mul_self hp2 (U * Vᴴ)]
    _ = schattenNorm (p / 2) (Y * Yᴴ) ^ (p / 2) := by rw [hYYh]
    _ = schattenNorm (p / 2) (Yᴴ * Y) ^ (p / 2) := by
        rw [schattenNorm_mul_conjTranspose_self_eq hp2 Y]
    _ = schattenNorm (p / 2) K ^ (p / 2) := by rw [hYhY]
    _ = RCLike.re ((K ^ (p / 2)).trace) := schattenNorm_rpow_of_posSemidef hK hp2

/-- Reduction of the Schatten `p`-norm of `V * Vᴴ` (`0 < p`) to the sorted eigenvalues of
`G = Vᴴ * V`: `schattenNorm p (V * Vᴴ) ^ p = ∑ i, (hG.eigenvalues₀ i) ^ p`. -/
theorem schattenNorm_absRankOneSum_rpow {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {p : ℝ} (hp : 0 < p) (V : Matrix ι α 𝕜) (hG : (Vᴴ * V).IsHermitian) :
    schattenNorm p (V * Vᴴ) ^ p =
      ∑ i : Fin (Fintype.card α), (hG.eigenvalues₀ i) ^ p := by
  rw [schattenNorm_mul_conjTranspose_self_eq hp V]
  exact schattenNorm_rpow_eq_sum_eigenvalues₀_of_posSemidef
    (posSemidef_conjTranspose_mul_self V) hp

end GramSchatten

/-! ### Trace-Power, Trace-Rayleigh, and Spectral Equality Classification -/

section TraceAndSpectralEquality

private lemma spectral_sum_rankOneOuter_eq {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A = ∑ j : ι, (hA.eigenvalues j : 𝕜) •
      rankOneOuter (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) := by
  apply (toEuclideanLin (n := ι) (m := ι) (𝕜 := 𝕜)).injective
  ext x : 1
  rw [map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, toEuclideanLin_rankOneOuter]
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig : A.toEuclideanLin (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : 𝕜) • hA.eigenvectorBasis j :=
    WithLp.ofLp_injective 2 <| by
      simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
        hA.mulVec_eigenvectorBasis j
  rw [map_smul, heig, smul_comm]

private lemma sum_rankOneOuter_orthonormalBasis_eq_one {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (b : OrthonormalBasis α 𝕜 (EuclideanSpace 𝕜 ι)) :
    ∑ j : α, rankOneOuter (b j) (b j) = 1 := by
  apply (toEuclideanLin (n := ι) (m := ι) (𝕜 := 𝕜)).injective
  ext x : 1
  rw [map_sum, LinearMap.sum_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  conv_rhs => rw [← b.sum_repr' x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toEuclideanLin_rankOneOuter]

/-- Trace-power inequality for a positive-semidefinite matrix `K` and `1 ≤ q`:
`re Tr(K^q) ≤ (re Tr(K))^q` (in particular, `q = p / 2` when `2 ≤ p`). -/
theorem re_trace_rpow_le_rpow_re_trace {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {K : Matrix ι ι 𝕜} (hK : K.PosSemidef)
    {q : ℝ} (hq : 1 ≤ q) :
    RCLike.re ((K ^ q).trace) ≤ (RCLike.re K.trace) ^ q := by
  have hKrpow : RCLike.re ((K ^ q).trace) = ∑ i : ι, (hK.isHermitian.eigenvalues i) ^ q := by
    rw [CFC.rpow_eq_cfc_real hK.nonneg, hK.isHermitian.trace_cfc, map_sum]
    simp
  have hKtr : RCLike.re K.trace = ∑ i : ι, hK.isHermitian.eigenvalues i := by
    rw [hK.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [hKrpow, hKtr]
  exact sum_rpow_le_rpow_sum Finset.univ hq fun i _ ↦ hK.eigenvalues_nonneg i

section CyclicSqrtTrace

attribute [local instance] Classical.decEq

/-- Cyclic square-root trace identity for positive-semidefinite `L`:
`re Tr(√L * G * √L) = re Tr(L * G)`. -/
theorem re_trace_sqrt_mul_mul_sqrt_eq_re_trace_mul {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] {L : Matrix ι ι 𝕜} (hL : L.PosSemidef) (G : Matrix ι ι 𝕜) :
    RCLike.re (CFC.sqrt L * G * CFC.sqrt L).trace = RCLike.re (L * G).trace := by
  rw [hL.trace_sqrt_mul_mul_sqrt G, trace_mul_comm]

end CyclicSqrtTrace

/-- Hermitian trace-Rayleigh upper bound: for positive-semidefinite `L` and Hermitian `G` on a
nonempty index type, `re Tr(L * G) ≤ λ_max(G) * re Tr(L)`. -/
theorem re_trace_mul_le_maxEigenvalue_mul_re_trace {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {L G : Matrix ι ι 𝕜}
    (hL : L.PosSemidef) (hG : G.IsHermitian) :
    RCLike.re (L * G).trace ≤ hG.maxEigenvalue * RCLike.re L.trace := by
  let Z : Matrix ι ι 𝕜 := CFC.sqrt L
  have hZh : Zᴴ = Z := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian.eq
  have hZZ : Zᴴ * Z = L := by rw [hZh]; exact CFC.sqrt_mul_sqrt_self L hL.nonneg
  have hZGY : RCLike.re (Zᴴ * (-G) * Z).trace = -RCLike.re (L * G).trace := by
    rw [hZh, Matrix.mul_neg, Matrix.neg_mul, trace_neg, map_neg,
      re_trace_sqrt_mul_mul_sqrt_eq_re_trace_mul hL G]
  have hray := hG.neg.minEigenvalue_mul_re_trace_le_re_trace_conjTranspose_mul Z
  rw [hG.minEigenvalue_neg, hZZ, hZGY] at hray
  linarith

/-- Equality characterization for the Hermitian trace-Rayleigh upper bound:
`re Tr(L * G) = λ_max(G) * re Tr(L) ↔ G * L = λ_max(G) • L`. -/
theorem re_trace_mul_eq_maxEigenvalue_mul_re_trace_iff {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {L G : Matrix ι ι 𝕜}
    (hL : L.PosSemidef) (hG : G.IsHermitian) :
    RCLike.re (L * G).trace = hG.maxEigenvalue * RCLike.re L.trace ↔
      G * L = (hG.maxEigenvalue : 𝕜) • L := by
  constructor
  · intro heq
    let Z : Matrix ι ι 𝕜 := CFC.sqrt L
    have hZh : Zᴴ = Z := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian.eq
    have hZZ : Zᴴ * Z = L := by rw [hZh]; exact CFC.sqrt_mul_sqrt_self L hL.nonneg
    have hZGY : RCLike.re (Zᴴ * (-G) * Z).trace = -RCLike.re (L * G).trace := by
      rw [hZh, Matrix.mul_neg, Matrix.neg_mul, trace_neg, map_neg,
        re_trace_sqrt_mul_mul_sqrt_eq_re_trace_mul hL G]
    have hneg_eq :
        RCLike.re (Zᴴ * (-G) * Z).trace = hG.neg.minEigenvalue * RCLike.re (Zᴴ * Z).trace := by
      rw [hZGY, hZZ, hG.minEigenvalue_neg, heq]; ring
    have hGZ : (-G) * Z = (hG.neg.minEigenvalue : 𝕜) • Z :=
      (hG.neg.re_trace_conjTranspose_mul_eq_minEigenvalue_mul_iff Z).mp hneg_eq
    have hGZ' : G * Z = (hG.maxEigenvalue : 𝕜) • Z := by
      rw [hG.minEigenvalue_neg, Matrix.neg_mul, RCLike.ofReal_neg, neg_smul] at hGZ
      exact neg_inj.mp hGZ
    calc G * L = G * (Z * Z) := by rw [CFC.sqrt_mul_sqrt_self L hL.nonneg]
      _ = (G * Z) * Z := by rw [Matrix.mul_assoc]
      _ = ((hG.maxEigenvalue : 𝕜) • Z) * Z := by rw [hGZ']
      _ = (hG.maxEigenvalue : 𝕜) • (Z * Z) := by rw [Matrix.smul_mul]
      _ = (hG.maxEigenvalue : 𝕜) • L := by rw [CFC.sqrt_mul_sqrt_self L hL.nonneg]
  · intro hGL
    have htr : (L * G).trace = (hG.maxEigenvalue : 𝕜) * L.trace := by
      rw [trace_mul_comm, hGL, trace_smul, smul_eq_mul]
    rw [htr, RCLike.re_ofReal_mul]

/-- For a positive-semidefinite matrix `L`, `‖L‖ ≤ re Tr(L)`. -/
theorem posSemidef_l2_opNorm_le_re_trace {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {L : Matrix ι ι 𝕜} (hL : L.PosSemidef) :
    ‖L‖ ≤ RCLike.re L.trace := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim L 0, norm_zero, trace_zero, map_zero]
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have htr : RCLike.re L.trace = ∑ i : Fin (Fintype.card ι), hL.isHermitian.eigenvalues₀ i := by
      rw [hL.isHermitian.trace_eq_sum_eigenvalues, map_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.ofReal_re, hL.isHermitian.eigenvalues_apply_equivOfCardEq i]
    rw [hL.l2_opNorm_eq_eigenvalues₀_zero, htr]
    exact Finset.single_le_sum (fun i _ ↦ hL.eigenvalues₀_nonneg i) (Finset.mem_univ _)

/-- If a positive-semidefinite matrix `L` on a nonempty index type satisfies `‖L‖ = re Tr(L)`,
then `L = (re Tr(L) : 𝕜) • rankOneOuter w w` for some unit vector `w`. -/
theorem posSemidef_eq_re_trace_smul_rankOneOuter_of_l2_opNorm_eq {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι 𝕜} (hL : L.PosSemidef)
    (heq : ‖L‖ = RCLike.re L.trace) :
    ∃ w : EuclideanSpace 𝕜 ι, ‖w‖ = 1 ∧ L = (RCLike.re L.trace : 𝕜) • rankOneOuter w w := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let w : EuclideanSpace 𝕜 ι := hL.isHermitian.eigenvectorBasis (e i₀)
  have htr : RCLike.re L.trace = ∑ i : Fin (Fintype.card ι), hL.isHermitian.eigenvalues₀ i := by
    rw [hL.isHermitian.trace_eq_sum_eigenvalues, map_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_re, hL.isHermitian.eigenvalues_apply_equivOfCardEq i]
  have h0_eq : hL.isHermitian.eigenvalues₀ i₀ = RCLike.re L.trace := by
    rwa [← hL.l2_opNorm_eq_eigenvalues₀_zero]
  have hsum_rest :
      ∑ i ∈ Finset.univ.erase i₀, hL.isHermitian.eigenvalues₀ i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ hL.isHermitian.eigenvalues₀
      (Finset.mem_univ i₀)
    linarith [htr, h0_eq]
  have hrest_zero : ∀ i : Fin (Fintype.card ι), i ≠ i₀ → hL.isHermitian.eigenvalues₀ i = 0 :=
    fun i hi ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hL.eigenvalues₀_nonneg j).mp
      hsum_rest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  refine ⟨w, hL.isHermitian.eigenvectorBasis.norm_eq_one _, ?_⟩
  conv_lhs => rw [spectral_sum_rankOneOuter_eq hL.isHermitian]
  rw [← Equiv.sum_comp e]
  have heig (i : Fin (Fintype.card ι)) :
      hL.isHermitian.eigenvalues (e i) = hL.isHermitian.eigenvalues₀ i :=
    hL.isHermitian.eigenvalues_apply_equivOfCardEq i
  simp_rw [heig]
  rw [Finset.sum_eq_single i₀]
  · rw [h0_eq]
  · intro i _ hi
    rw [hrest_zero i hi, RCLike.ofReal_zero, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Trace bound by maximum eigenvalue: for Hermitian `G` on a nonempty index type,
`re Tr(G) ≤ card ι * λ_max(G)`. -/
theorem re_trace_le_card_mul_maxEigenvalue {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {G : Matrix ι ι 𝕜} (hG : G.IsHermitian) :
    RCLike.re G.trace ≤ (Fintype.card ι : ℝ) * hG.maxEigenvalue := by
  rw [hG.trace_eq_sum_eigenvalues, map_sum]
  calc ∑ i : ι, RCLike.re (hG.eigenvalues i : 𝕜)
      = ∑ i : ι, hG.eigenvalues i := Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _
    _ ≤ ∑ _i : ι, hG.maxEigenvalue :=
        Finset.sum_le_sum fun i _ ↦ hG.eigenvalues_le_maxEigenvalue i
    _ = (Fintype.card ι : ℝ) * hG.maxEigenvalue := by simp

/-- If a Hermitian matrix `G` satisfies `re Tr(G) = card ι * λ_max(G)`, then
`G = λ_max(G) • 1`. -/
theorem eq_maxEigenvalue_smul_one_of_re_trace_eq {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {G : Matrix ι ι 𝕜} (hG : G.IsHermitian)
    (heq : RCLike.re G.trace = (Fintype.card ι : ℝ) * hG.maxEigenvalue) :
    G = (hG.maxEigenvalue : 𝕜) • (1 : Matrix ι ι 𝕜) := by
  have hdiff_sum : ∑ i : ι, (hG.maxEigenvalue - hG.eigenvalues i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have htr : RCLike.re G.trace = ∑ i : ι, hG.eigenvalues i := by
      rw [hG.trace_eq_sum_eigenvalues, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _
    linarith
  have heig (i : ι) : hG.eigenvalues i = hG.maxEigenvalue := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (hG.eigenvalues_le_maxEigenvalue j)).mp hdiff_sum i (Finset.mem_univ i)
    linarith
  conv_lhs => rw [spectral_sum_rankOneOuter_eq hG]
  simp_rw [heig, ← Finset.smul_sum, sum_rankOneOuter_orthonormalBasis_eq_one]

/-- Every Hermitian matrix on a nonempty index type admits a unit eigenvector for
`hG.maxEigenvalue`. -/
theorem exists_unit_maxEigenvector {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {G : Matrix ι ι 𝕜} (hG : G.IsHermitian) :
    ∃ w : EuclideanSpace 𝕜 ι, ‖w‖ = 1 ∧ G *ᵥ w.ofLp = (hG.maxEigenvalue : 𝕜) • w.ofLp := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  refine ⟨hG.eigenvectorBasis (e i₀), hG.eigenvectorBasis.norm_eq_one _, ?_⟩
  have heig : hG.eigenvalues (e i₀) = hG.maxEigenvalue :=
    (hG.eigenvalues_apply_equivOfCardEq i₀).trans hG.maxEigenvalue_def.symm
  simpa only [heig, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
    hG.mulVec_eigenvectorBasis (e i₀)

private lemma eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul_of_span {𝕜 ι : Type*}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {L G : Matrix ι ι 𝕜} (hL : L.PosSemidef)
    {lam : ℝ} (hGL : G * L = (lam : 𝕜) • L) {w : EuclideanSpace 𝕜 ι} (hw_norm : ‖w‖ = 1)
    (hspan : ∀ x : EuclideanSpace 𝕜 ι,
      G.toEuclideanLin x = (lam : 𝕜) • x → ∃ c : 𝕜, x = c • w) :
    L = (RCLike.re L.trace : 𝕜) • rankOneOuter w w := by
  have hrange (y : EuclideanSpace 𝕜 ι) : ∃ c : 𝕜, L.toEuclideanLin y = c • w := by
    refine hspan (L.toEuclideanLin y) ?_
    have hcomp : G.toEuclideanLin (L.toEuclideanLin y) = (G * L).toEuclideanLin y := by
      rw [toEuclideanLin, toLpLin_mul_same (p := 2) G L]
      rfl
    rw [hcomp, hGL, map_smul, LinearMap.smul_apply]
  obtain ⟨c₀, hc₀⟩ := hrange w
  have hww : ⟪w, w⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hw_norm]
  have hL_apply (y : EuclideanSpace 𝕜 ι) : L.toEuclideanLin y = (c₀ * ⟪w, y⟫_𝕜) • w := by
    let z : EuclideanSpace 𝕜 ι := y - ⟪w, y⟫_𝕜 • w
    have hzw : ⟪w, z⟫_𝕜 = 0 := by
      simp [z, inner_sub_right, inner_smul_right, hw_norm]
    obtain ⟨cz, hcz⟩ := hrange z
    have hcz0 : cz = 0 := by
      have h1 : ⟪w, L.toEuclideanLin z⟫_𝕜 = cz := by
        rw [hcz, inner_smul_right, hww, mul_one]
      have h2 : ⟪w, L.toEuclideanLin z⟫_𝕜 = 0 := by
        have hsym := isSymmetric_toEuclideanLin_iff.mpr hL.isHermitian w z
        rw [← hsym, hc₀, inner_smul_left, hzw, mul_zero]
      exact h1.symm.trans h2
    have hy : y = ⟪w, y⟫_𝕜 • w + z := by simp [z]
    calc L.toEuclideanLin y
        = L.toEuclideanLin (⟪w, y⟫_𝕜 • w + z) := by rw [← hy]
      _ = ⟪w, y⟫_𝕜 • L.toEuclideanLin w + L.toEuclideanLin z := by rw [map_add, map_smul]
      _ = (c₀ * ⟪w, y⟫_𝕜) • w := by rw [hc₀, hcz, hcz0, zero_smul, add_zero, smul_smul]; ring_nf
  have hLc₀ : L = c₀ • rankOneOuter w w := by
    apply (toEuclideanLin (n := ι) (m := ι) (𝕜 := 𝕜)).injective
    ext y : 1
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneOuter, hL_apply y, smul_smul]
  have hc₀_tr : c₀ = (RCLike.re L.trace : 𝕜) := by
    have htr1 : L.trace = c₀ := by
      rw [hLc₀, trace_smul, smul_eq_mul, trace_rankOneOuter, hww, mul_one]
    have htr2 : (RCLike.re L.trace : 𝕜) = L.trace := by
      rw [hL.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp
    rw [htr2, htr1]
  exact hc₀_tr ▸ hLc₀

/-- Rank-one reconstruction from `G * L = λ • L` when the `λ`-eigenspace of `G` has dimension
one spanned by a unit vector `w`: `L = (re Tr(L) : 𝕜) • rankOneOuter w w`. -/
theorem eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul_of_finrank_eq_one {𝕜 ι : Type*}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {L G : Matrix ι ι 𝕜} (hL : L.PosSemidef)
    {lam : ℝ} (hdim : Module.finrank 𝕜 (Module.End.eigenspace G.toEuclideanLin (lam : 𝕜)) = 1)
    (hGL : G * L = (lam : 𝕜) • L) {w : EuclideanSpace 𝕜 ι} (hw_norm : ‖w‖ = 1)
    (hw_eig : G *ᵥ w.ofLp = (lam : 𝕜) • w.ofLp) :
    L = (RCLike.re L.trace : 𝕜) • rankOneOuter w w := by
  refine eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul_of_span hL hGL hw_norm fun x hx ↦ ?_
  have hw_mem : w ∈ Module.End.eigenspace G.toEuclideanLin (lam : 𝕜) := by
    rw [Module.End.mem_eigenspace_iff]
    exact WithLp.ofLp_injective 2 <| by
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using hw_eig
  have hw_ne : (⟨w, hw_mem⟩ : Module.End.eigenspace G.toEuclideanLin (lam : 𝕜)) ≠ 0 := by
    intro h0
    have hw0 : w = 0 := congrArg Subtype.val h0
    rw [hw0, norm_zero] at hw_norm
    exact zero_ne_one hw_norm
  have hx_mem : x ∈ Module.End.eigenspace G.toEuclideanLin (lam : 𝕜) :=
    Module.End.mem_eigenspace_iff.mpr hx
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' ⟨w, hw_mem⟩ hw_ne).mp hdim ⟨x, hx_mem⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

private lemma eigenspace_span_of_eigenvalues₀_lt {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {G : Matrix ι ι 𝕜} (hG : G.IsHermitian)
    {lam : ℝ} (_h0 : hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = lam)
    (hgap : ∀ i : Fin (Fintype.card ι), i ≠ ⟨0, Fintype.card_pos⟩ →
      hG.eigenvalues₀ i < lam)
    {w : EuclideanSpace 𝕜 ι} (hw_norm : ‖w‖ = 1)
    (hw_eig : G *ᵥ w.ofLp = (lam : 𝕜) • w.ofLp) :
    ∀ x : EuclideanSpace 𝕜 ι, G.toEuclideanLin x = (lam : 𝕜) • x → ∃ c : 𝕜, x = c • w := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let b := hG.eigenvectorBasis.reindex e.symm
  have hb_eig (i : Fin (Fintype.card ι)) :
      G.toEuclideanLin (b i) = (hG.eigenvalues₀ i : 𝕜) • b i :=
    WithLp.ofLp_injective 2 <| by
      have heig : hG.eigenvalues (e i) = hG.eigenvalues₀ i :=
        hG.eigenvalues_apply_equivOfCardEq i
      simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, toLpLin_apply,
        WithLp.ofLp_smul, heig, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
        hG.mulVec_eigenvectorBasis (e i)
  have hspan_b0 :
      ∀ x : EuclideanSpace 𝕜 ι, G.toEuclideanLin x = (lam : 𝕜) • x →
        x = ⟪b i₀, x⟫_𝕜 • b i₀ := by
    intro x hx
    have hx_coord (i : Fin (Fintype.card ι)) :
        (hG.eigenvalues₀ i : 𝕜) * ⟪b i, x⟫_𝕜 = (lam : 𝕜) * ⟪b i, x⟫_𝕜 := by
      have hsym := isSymmetric_toEuclideanLin_iff.mpr hG (b i) x
      have hlhs : ⟪G.toEuclideanLin (b i), x⟫_𝕜 = (hG.eigenvalues₀ i : 𝕜) * ⟪b i, x⟫_𝕜 := by
        rw [hb_eig i, inner_smul_left, RCLike.conj_ofReal]
      have hrhs : ⟪b i, G.toEuclideanLin x⟫_𝕜 = (lam : 𝕜) * ⟪b i, x⟫_𝕜 := by
        rw [hx, inner_smul_right]
      rw [← hlhs, ← hrhs, hsym]
    have hzero (i : Fin (Fintype.card ι)) (hi : i ≠ i₀) : ⟪b i, x⟫_𝕜 = 0 := by
      have hmul : ((lam - hG.eigenvalues₀ i : ℝ) : 𝕜) * ⟪b i, x⟫_𝕜 = 0 := by
        rw [RCLike.ofReal_sub, sub_mul, hx_coord i, sub_self]
      have hne : ((lam - hG.eigenvalues₀ i : ℝ) : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hgap i hi).ne')
      exact (mul_eq_zero.mp hmul).resolve_left hne
    conv_lhs => rw [← b.sum_repr' x]
    exact Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hzero i hi, zero_smul])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
  have hw_eq : w = ⟪b i₀, w⟫_𝕜 • b i₀ :=
    hspan_b0 w (WithLp.ofLp_injective 2 <| by
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using hw_eig)
  have hc_ne : ⟪b i₀, w⟫_𝕜 ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hw_eq
    rw [hw_eq, norm_zero] at hw_norm
    exact zero_ne_one hw_norm
  intro x hx
  refine ⟨⟪b i₀, x⟫_𝕜 * (⟪b i₀, w⟫_𝕜)⁻¹, ?_⟩
  have hrw : (⟪b i₀, x⟫_𝕜 * (⟪b i₀, w⟫_𝕜)⁻¹) • w =
      (⟪b i₀, x⟫_𝕜 * (⟪b i₀, w⟫_𝕜)⁻¹) • (⟪b i₀, w⟫_𝕜 • b i₀) :=
    congrArg _ hw_eq
  rw [hrw, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
  exact hspan_b0 x hx

/-- Rank-one reconstruction from `G * L = λ • L` when `λ = hG.eigenvalues₀ 0` is a simple
top eigenvalue of `G` (`∀ i ≠ 0, hG.eigenvalues₀ i < λ`) and `w` is a unit `λ`-eigenvector:
`L = (re Tr(L) : 𝕜) • rankOneOuter w w`. -/
theorem eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {L G : Matrix ι ι 𝕜}
    (hL : L.PosSemidef) (hG : G.IsHermitian) {lam : ℝ}
    (h0 : hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = lam)
    (hgap : ∀ i : Fin (Fintype.card ι), i ≠ ⟨0, Fintype.card_pos⟩ →
      hG.eigenvalues₀ i < lam)
    (hGL : G * L = (lam : 𝕜) • L) {w : EuclideanSpace 𝕜 ι}
    (hw_norm : ‖w‖ = 1) (hw_eig : G *ᵥ w.ofLp = (lam : 𝕜) • w.ofLp) :
    L = (RCLike.re L.trace : 𝕜) • rankOneOuter w w :=
  eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul_of_span hL hGL hw_norm
    (eigenspace_span_of_eigenvalues₀_lt hG h0 hgap hw_norm hw_eig)

/-- Rank-one-perturbation reconstruction of a Hermitian matrix `G` whose sorted eigenvalues are
`(λ, β, ..., β)`: if `w` is any unit `λ`-eigenvector of `G`, then
`G = β • 1 + (λ - β) • rankOneOuter w w`. -/
theorem eq_smul_one_add_rankOneOuter_of_eigenvalues₀ {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {G : Matrix ι ι 𝕜} (hG : G.IsHermitian)
    {lam β : ℝ} (h0 : hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = lam)
    (hrest : ∀ i : Fin (Fintype.card ι), i ≠ ⟨0, Fintype.card_pos⟩ →
      hG.eigenvalues₀ i = β)
    {w : EuclideanSpace 𝕜 ι} (hw_norm : ‖w‖ = 1)
    (hw_eig : G *ᵥ w.ofLp = (lam : 𝕜) • w.ofLp) :
    G = (β : 𝕜) • (1 : Matrix ι ι 𝕜) + ((lam - β : ℝ) : 𝕜) • rankOneOuter w w := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let b := hG.eigenvectorBasis.reindex e.symm
  have hG_sum :
      G = (β : 𝕜) • (1 : Matrix ι ι 𝕜) + ((lam - β : ℝ) : 𝕜) • rankOneOuter (b i₀) (b i₀) := by
    have hsplit :
        ∑ i : Fin (Fintype.card ι), (hG.eigenvalues₀ i : 𝕜) • rankOneOuter (b i) (b i) =
          ∑ i : Fin (Fintype.card ι), ((β : 𝕜) • rankOneOuter (b i) (b i) +
            if i = i₀ then ((lam - β : ℝ) : 𝕜) • rankOneOuter (b i) (b i) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        have h0' : hG.eigenvalues₀ i₀ = lam := h0
        rw [h0', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), RCLike.ofReal_sub, sub_smul,
          add_sub_cancel]
      · rw [hrest i hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), add_zero]
    conv_lhs => rw [spectral_sum_rankOneOuter_eq hG]
    rw [← Equiv.sum_comp e]
    have hsum_eq :
        ∑ i : Fin (Fintype.card ι), (hG.eigenvalues (e i) : 𝕜) •
            rankOneOuter (hG.eigenvectorBasis (e i)) (hG.eigenvectorBasis (e i)) =
          ∑ i : Fin (Fintype.card ι), (hG.eigenvalues₀ i : 𝕜) • rankOneOuter (b i) (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hG.eigenvalues_apply_equivOfCardEq i]
      simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hsum_eq, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i₀) h), ← Finset.smul_sum,
      sum_rankOneOuter_orthonormalBasis_eq_one b]
  rcases eq_or_ne β lam with hbl | hbl
  · subst hbl
    simpa [sub_self] using hG_sum
  · have hG_lt :
        ∀ i : Fin (Fintype.card ι), i ≠ i₀ → hG.eigenvalues₀ i < lam := by
      intro i hi
      have hle : hG.eigenvalues₀ i ≤ hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
        hG.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [hrest i hi, h0] at hle
      rw [hrest i hi]
      exact lt_of_le_of_ne hle hbl
    have heig0 : hG.eigenvalues (e i₀) = lam :=
      (hG.eigenvalues_apply_equivOfCardEq i₀).trans h0
    obtain ⟨c, hc⟩ := eigenspace_span_of_eigenvalues₀_lt hG h0 hG_lt hw_norm hw_eig (b i₀)
      (WithLp.ofLp_injective 2 <| by
        simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, toLpLin_apply,
          WithLp.ofLp_smul, heig0, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
          hG.mulVec_eigenvectorBasis (e i₀))
    have hc_norm : ‖c‖ = 1 := by
      have hb1 : ‖b i₀‖ = 1 := b.norm_eq_one i₀
      rw [hc, norm_smul, hw_norm, mul_one] at hb1
      exact hb1
    have hc_star : c * star c = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, hc_norm]
      norm_num
    have houter : rankOneOuter (b i₀) (b i₀) = rankOneOuter w w := by
      ext j k
      simp only [hc, rankOneOuter_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        star_mul]
      calc c * w.ofLp j * (star (w.ofLp k) * star c)
          = (c * star c) * (w.ofLp j * star (w.ofLp k)) := by ring
        _ = w.ofLp j * star (w.ofLp k) := by rw [hc_star, one_mul]
    rwa [houter] at hG_sum

/-- Positive definiteness of `β • 1 + (λ - β) • rankOneOuter w w` whenever `0 < β`, `0 < λ`,
and `‖w‖ = 1`. -/
theorem posDef_smul_one_add_rankOneOuter {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) {w : EuclideanSpace 𝕜 ι} (hw : ‖w‖ = 1) :
    ((β : 𝕜) • (1 : Matrix ι ι 𝕜) + ((lam - β : ℝ) : 𝕜) • rankOneOuter w w).PosDef := by
  let G : Matrix ι ι 𝕜 :=
    (β : 𝕜) • (1 : Matrix ι ι 𝕜) + ((lam - β : ℝ) : 𝕜) • rankOneOuter w w
  have hG : G.IsHermitian := by
    have h1 : ((β : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        conjTranspose_one]
    have h2 : (((lam - β : ℝ) : 𝕜) • rankOneOuter w w).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        conjTranspose_rankOneOuter]
    exact h1.add h2
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hG, fun x hx ↦ ?_⟩
  let y : EuclideanSpace 𝕜 ι := WithLp.toLp 2 x
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (congrArg WithLp.ofLp hy0)
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  have hcs : ‖⟪w, y⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa only [hw, one_mul] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) w y) 2
  have hquad :
      star x ⬝ᵥ G *ᵥ x =
        ((β * (‖y‖ ^ 2 - ‖⟪w, y⟫_𝕜‖ ^ 2) + lam * ‖⟪w, y⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    have hinner : ⟪y, G.toEuclideanLin y⟫_𝕜 = star x ⬝ᵥ G *ᵥ x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply]
      simp [y, dotProduct_comm]
    have hrk : G.toEuclideanLin y =
        (β : 𝕜) • y + ((lam - β : ℝ) : 𝕜) • (⟪w, y⟫_𝕜 • w) := by
      have h1 : (1 : Matrix ι ι 𝕜).toEuclideanLin y = y := by
        rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      rw [show G = (β : 𝕜) • (1 : Matrix ι ι 𝕜) + ((lam - β : ℝ) : 𝕜) • rankOneOuter w w from rfl,
        map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, h1, toEuclideanLin_rankOneOuter]
    have hconj_mul : starRingEnd 𝕜 ⟪y, w⟫_𝕜 * ⟪y, w⟫_𝕜 = ((‖⟪w, y⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.conj_mul, ← inner_conj_symm w y, RCLike.norm_conj, RCLike.ofReal_pow]
    conv_lhs =>
      rw [← hinner, hrk, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, ← inner_conj_symm w y, hconj_mul]
    simp only [RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_pow]
    ring
  rw [hquad, RCLike.ofReal_pos]
  rcases eq_or_lt_of_le (sq_nonneg ‖⟪w, y⟫_𝕜‖) with h0 | hpos
  · rw [← h0]; nlinarith
  · have h1 : 0 ≤ β * (‖y‖ ^ 2 - ‖⟪w, y⟫_𝕜‖ ^ 2) := mul_nonneg hβ.le (sub_nonneg.mpr hcs)
    nlinarith

/-- Dimension lower bound from positive definiteness of a Gram matrix `Vᴴ * V`:
if `V : Matrix ι α 𝕜` and `(Vᴴ * V).PosDef`, then `Fintype.card α ≤ Fintype.card ι`. -/
theorem card_le_of_posDef_conjTranspose_mul_self {𝕜 ι α : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype α] {V : Matrix ι α 𝕜}
    (hV : (Vᴴ * V).PosDef) :
    Fintype.card α ≤ Fintype.card ι := by
  classical
  calc Fintype.card α = (Vᴴ * V).rank := (Matrix.rank_of_isUnit _ hV.isUnit).symm
    _ ≤ V.rank := Matrix.rank_mul_le_right Vᴴ V
    _ ≤ Fintype.card ι := Matrix.rank_le_card_height V

end TraceAndSpectralEquality

end Papers.arxiv_2608_15558
