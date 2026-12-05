module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2602_22084.AsymptoticAndEigenvectorBounds
public import Papers.arxiv_2602_22084.SingularValueTangent

import PaperLib.Analysis.Matrix.BlockPerturbation
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Lower-Block Singular Value Bounds and Second-Order Singular Value Asymptotics

This module formalizes the second part of Section 7 (`sec:svd`) of Francesco Hrobat and Yuji
Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices*
(`arXiv:2602.22084`), building on `Papers.arxiv-2602.22084.SingularValueTangent` and
`Papers.arxiv-2602.22084.AsymptoticAndEigenvectorBounds`:

1. **Section 7.5 — Pure lower-block singular value perturbation bound**: zero-padding invariance
   `singularValues_fromRows_zero` and the Gram-matrix Weyl estimate
   `abs_singularValues_sub_of_lowerBlock_le` showing `|σₖ(A + E) - σₖ| ≤ ‖E₂‖ ^ 2 / σₖ` when
   `A = [diagonal σ; 0]` and `E = [0; E₂]`.
2. **Section 7.6 — Skew-Hermitian Jordan–Wielandt commutator partner and second-order expansion**:
   explicit block partner `jwCommutatorPartner` (built from `jwPartnerB1`, `jwPartnerB2`,
   `jwPartnerB3`) satisfying skew-Hermiticity (`jwCommutatorPartner_conjTranspose`) and the exact
   commutator identity `D_JW * B_JW - B_JW * D_JW = Qᴴ * M_E * Q`
   (`jwDiagDilation_mul_jwCommutatorPartner_sub`), together with the repaired second-order singular
   value asymptotic expansion `isBigO_singularValues_secondOrder`, its rectangular zero-padded form
   `isBigO_singularValues_secondOrder_fromRows`, and its symmetric and antisymmetric reductions
   (`singularValues_secondOrder_coeff_symm`, `singularValues_secondOrder_coeff_skew`).

## Main declarations

- `singularValues_fromRows_zero`, `abs_singularValues_sub_of_lowerBlock_le`: zero-padding
  invariance and pure lower-block singular value perturbation bound.
- `jwPartnerB1`, `jwPartnerB1_def`, `jwPartnerB1_apply`, `jwPartnerB2`, `jwPartnerB2_def`,
  `jwPartnerB2_apply`, `jwPartnerB3`, `jwPartnerB3_def`, `jwPartnerB3_apply`,
  `jwCommutatorPartner`, `jwCommutatorPartner_def`, `jwDiagDilation`, `jwDiagDilation_def`,
  `jwCommutatorPartner_conjTranspose`, `jwDiagDilation_mul_jwCommutatorPartner_sub`:
  skew-Hermitian Jordan–Wielandt commutator partner and exact commutator identity.
- `isBigO_singularValues_secondOrder`, `isBigO_singularValues_secondOrder_fromRows`,
  `singularValues_secondOrder_coeff_symm`, `singularValues_secondOrder_coeff_skew`: repaired
  second-order singular value expansion and symmetric/antisymmetric reductions.

## Source correspondence

- Section 7 (`sec:svd`, `main.tex`, lines 1162–1215):
  - Pure lower-block perturbation bound (lines 1162–1171): `singularValues_fromRows_zero`,
    `abs_singularValues_sub_of_lowerBlock_le`.
  - Jordan–Wielandt commutator partner `B` (lines 1173–1182): `jwPartnerB1`, `jwPartnerB2`,
    `jwPartnerB3`, `jwCommutatorPartner`, `jwDiagDilation`,
    `jwCommutatorPartner_conjTranspose`, `jwDiagDilation_mul_jwCommutatorPartner_sub`.
  - Second-order expansion `eq:asympsingular` and symmetric/antisymmetric specializations
    (lines 1183–1215): `isBigO_singularValues_secondOrder`,
    `isBigO_singularValues_secondOrder_fromRows`, `singularValues_secondOrder_coeff_symm`,
    `singularValues_secondOrder_coeff_skew`.

## Formalization Notes

1. **Jordan–Wielandt partner `B` (`main.tex`, lines 1177–1178, 1182)**: The `(2, 1)` block of `B`
   prints `B₂*` instead of `-B₂*` (and the `(3, 1)` and `(3, 2)` blocks print `B₃*` instead of
   `-B₃*`), and `B₃(i, j)` prints `E(n + 1 + i, j) / (√2 σᵢ)` instead of
   `E₂*(i, j) / (√2 σᵢ) = \overline{E(n + 1 + j, i)} / (√2 σᵢ)` (witnessed by
   `jwCommutatorPartner_printed_counterexample` in
   `Papers/arxiv_2602_22084/SVDJordanErrataWitnesses.lean`). Using `-B₂ᴴ`, `-B₃ᴴ`, and `E₂ᴴ`
   restores skew-Hermiticity and the commutator identity
   `D_JW * B_JW - B_JW * D_JW = Qᴴ * M_E * Q`.
2. **Second-order singular value expansion (`eq:asympsingular`, `main.tex`, line 1195)**: The
   numerator prints `(σᵢ E(j, i) + σⱼ E(i, j))^2` with `E(i, j)` and `E(j, i)` swapped; the true
   numerator is `(σᵢ E(i, j) + σⱼ E(j, i))^2` (witnessed by
   `asympSingular_swap_counterexample` in
   `Papers/arxiv_2602_22084/SVDJordanErrataWitnesses.lean`), which leaves the symmetric and
   antisymmetric reductions on lines 1200–1215 unchanged.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_22084

/-! ### Section 7.5: Pure Lower-Block Singular Value Perturbation Bound -/

section LowerBlockBound

/-- Padding a matrix `M : Matrix m n 𝕜` below with a zero block `0 : Matrix p n 𝕜` preserves
all singular values. -/
theorem singularValues_fromRows_zero {m n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (M : Matrix m n 𝕜) :
    (Matrix.fromRows M (0 : Matrix p n 𝕜)).toEuclideanLin.singularValues =
      M.toEuclideanLin.singularValues := by
  apply LinearMap.singularValues_eq_of_norm_apply_eq
  intro x
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have h0 : ∑ k : p, ‖((Matrix.fromRows M (0 : Matrix p n 𝕜)).toEuclideanLin x).ofLp
      (Sum.inr k)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp [Matrix.toLpLin_apply]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues {m 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] {n : ℕ} (X : Matrix m (Fin n) 𝕜)
    (k : Fin (Fintype.card (Fin n))) :
    (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ k =
      X.toEuclideanLin.singularValues k ^ 2 := by
  classical
  have h1 : (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ k =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_conjTranspose_mul_self X)).eigenvalues
        (finrank_euclideanSpace (𝕜 := 𝕜) (ι := Fin n)) k := rfl
  have h2 : X.toEuclideanLin.singularValues k ^ 2 =
      X.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues
        (finrank_euclideanSpace (𝕜 := 𝕜) (ι := Fin n)) k :=
    X.toEuclideanLin.sq_singularValues_fin
      (finrank_euclideanSpace (𝕜 := 𝕜) (ι := Fin n)) k
  have hlin : (Xᴴ * X).toEuclideanLin = X.toEuclideanLin.adjoint ∘ₗ X.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext x i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp Xᴴ X) i).symm
  rw [h1, h2]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hlin _ _
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := Fin n))) k

/-- Pure lower-block singular value perturbation bound: if `A = fromRows (diagonal σ) 0`
with `σ : Fin n → ℝ` antitone and nonnegative, `0 < σ k`, and `E = fromRows 0 E₂`, then
`|(A + E).toEuclideanLin.singularValues k - σ k| ≤ ‖E₂‖ ^ 2 / σ k`. -/
theorem abs_singularValues_sub_of_lowerBlock_le {n : ℕ} {p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype p] {σ : Fin n → ℝ} (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    {k : Fin n} (hk : 0 < σ k) (E₂ : Matrix p (Fin n) 𝕜) :
    let A : Matrix (Fin n ⊕ p) (Fin n) 𝕜 :=
      Matrix.fromRows (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0
    let E : Matrix (Fin n ⊕ p) (Fin n) 𝕜 := Matrix.fromRows 0 E₂
    |(A + E).toEuclideanLin.singularValues k - σ k| ≤ ‖E₂‖ ^ 2 / σ k := by
  classical
  intro A E
  have hA_sv : A.toEuclideanLin.singularValues k = σ k := by
    rw [singularValues_fromRows_zero]
    have hnorm : (fun j : Fin n ↦ ‖(σ j : 𝕜)‖) = σ :=
      funext fun j ↦ RCLike.norm_of_nonneg (hnn j)
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply,
      RCLike.norm_of_nonneg (hnn k)] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) 𝕜)
        (fun j ↦ (σ j : 𝕜)) (Equiv.refl _)
        (by simpa only [Equiv.refl_apply, hnorm] using hanti) k
  have hgram : (A + E)ᴴ * (A + E) - Aᴴ * A = E₂ᴴ * E₂ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      A, E, Matrix.add_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, add_zero, zero_add, star_zero, zero_mul, Finset.sum_const_zero]
    ring
  let k' : Fin (Fintype.card (Fin n)) := k.cast (Fintype.card_fin n).symm
  have hweyl := (Matrix.isHermitian_conjTranspose_mul_self (A + E)).abs_eigenvalues₀_sub_le_norm
    (Matrix.isHermitian_conjTranspose_mul_self A) k'
  rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues,
    eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues] at hweyl
  change |(A + E).toEuclideanLin.singularValues k ^ 2 -
      A.toEuclideanLin.singularValues k ^ 2| ≤ ‖(A + E)ᴴ * (A + E) - Aᴴ * A‖ at hweyl
  rw [hA_sv, hgram] at hweyl
  have hE₂ : ‖E₂ᴴ * E₂‖ ≤ ‖E₂‖ ^ 2 := by
    calc ‖E₂ᴴ * E₂‖ ≤ ‖E₂ᴴ‖ * ‖E₂‖ := Matrix.l2_opNorm_mul E₂ᴴ E₂
      _ = ‖E₂‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
  have hsq : |(A + E).toEuclideanLin.singularValues k ^ 2 - σ k ^ 2| ≤ ‖E₂‖ ^ 2 :=
    hweyl.trans hE₂
  set s := (A + E).toEuclideanLin.singularValues k
  have hs_nn : 0 ≤ s := (A + E).toEuclideanLin.singularValues_nonneg k
  have hsum_pos : 0 < s + σ k := by linarith
  have hprod : |s - σ k| * (s + σ k) ≤ ‖E₂‖ ^ 2 := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    simpa only [show (s - σ k) * (s + σ k) = s ^ 2 - σ k ^ 2 from by ring] using hsq
  have hdiv : |s - σ k| ≤ ‖E₂‖ ^ 2 / (s + σ k) := (le_div_iff₀ hsum_pos).mpr hprod
  exact hdiv.trans (div_le_div_of_nonneg_left (sq_nonneg ‖E₂‖) hk (by linarith))

end LowerBlockBound

/-! ### Section 7.6: Skew-Hermitian Jordan–Wielandt Partner and Second-Order Expansion -/

section SecondOrderSingularValues

/-- Upper-left and middle diagonal skew-Hermitian block `B₁` of the Jordan–Wielandt
commutator partner. -/
def jwPartnerB1 {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ if i = j then 0 else
    (E₁ i j + star (E₁ j i)) / (2 * ((σ i : 𝕜) - (σ j : 𝕜)))

/-- Definitional unfolding of `jwPartnerB1`. -/
theorem jwPartnerB1_def {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) :
    jwPartnerB1 σ E₁ = Matrix.of fun i j ↦ if i = j then 0 else
      (E₁ i j + star (E₁ j i)) / (2 * ((σ i : 𝕜) - (σ j : 𝕜))) := rfl

/-- Entrywise evaluation of `jwPartnerB1`. -/
@[simp, grind =]
theorem jwPartnerB1_apply {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) (i j : n) :
    jwPartnerB1 σ E₁ i j = if i = j then 0 else
      (E₁ i j + star (E₁ j i)) / (2 * ((σ i : 𝕜) - (σ j : 𝕜))) := rfl

/-- Off-diagonal block `B₂` of the Jordan–Wielandt commutator partner. -/
def jwPartnerB2 {n 𝕜 : Type*} [RCLike 𝕜]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦
    (star (E₁ j i) - E₁ i j) / (2 * ((σ i : 𝕜) + (σ j : 𝕜)))

/-- Definitional unfolding of `jwPartnerB2`. -/
theorem jwPartnerB2_def {n 𝕜 : Type*} [RCLike 𝕜]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) :
    jwPartnerB2 σ E₁ = Matrix.of fun i j ↦
      (star (E₁ j i) - E₁ i j) / (2 * ((σ i : 𝕜) + (σ j : 𝕜))) := rfl

/-- Entrywise evaluation of `jwPartnerB2`. -/
@[simp, grind =]
theorem jwPartnerB2_apply {n 𝕜 : Type*} [RCLike 𝕜]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) (i j : n) :
    jwPartnerB2 σ E₁ i j =
      (star (E₁ j i) - E₁ i j) / (2 * ((σ i : 𝕜) + (σ j : 𝕜))) := rfl

/-- Coupling block `B₃` to the zero block of the Jordan–Wielandt commutator partner. -/
def jwPartnerB3 {n p 𝕜 : Type*} [RCLike 𝕜]
    (σ : n → ℝ) (E₂ : Matrix p n 𝕜) : Matrix n p 𝕜 :=
  Matrix.of fun i k ↦
    E₂ᴴ i k / (((Real.sqrt 2 : ℝ) : 𝕜) * (σ i : 𝕜))

/-- Definitional unfolding of `jwPartnerB3`. -/
theorem jwPartnerB3_def {n p 𝕜 : Type*} [RCLike 𝕜]
    (σ : n → ℝ) (E₂ : Matrix p n 𝕜) :
    jwPartnerB3 σ E₂ = Matrix.of fun i k ↦
      E₂ᴴ i k / (((Real.sqrt 2 : ℝ) : 𝕜) * (σ i : 𝕜)) := rfl

/-- Entrywise evaluation of `jwPartnerB3`. -/
@[simp, grind =]
theorem jwPartnerB3_apply {n p 𝕜 : Type*} [RCLike 𝕜]
    (σ : n → ℝ) (E₂ : Matrix p n 𝕜) (i : n) (k : p) :
    jwPartnerB3 σ E₂ i k =
      E₂ᴴ i k / (((Real.sqrt 2 : ℝ) : 𝕜) * (σ i : 𝕜)) := rfl

/-- Skew-Hermitian Jordan–Wielandt commutator partner `B_JW` with `-B₂ᴴ` in `(2, 1)`, `-B₃ᴴ` in
`(3, 1)` and `(3, 2)`, and `E₂ᴴ` in `B₃`. -/
def jwCommutatorPartner {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) (E₂ : Matrix p n 𝕜) :
    Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) 𝕜 :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (jwPartnerB1 σ E₁) (jwPartnerB2 σ E₁)
      (-(jwPartnerB2 σ E₁)ᴴ) (jwPartnerB1 σ E₁))
    (Matrix.fromRows (jwPartnerB3 σ E₂) (jwPartnerB3 σ E₂))
    (Matrix.fromCols (-(jwPartnerB3 σ E₂)ᴴ) (-(jwPartnerB3 σ E₂)ᴴ))
    0

/-- Definitional unfolding of `jwCommutatorPartner`. -/
theorem jwCommutatorPartner_def {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) (E₂ : Matrix p n 𝕜) :
    jwCommutatorPartner σ E₁ E₂ = Matrix.fromBlocks
      (Matrix.fromBlocks (jwPartnerB1 σ E₁) (jwPartnerB2 σ E₁)
        (-(jwPartnerB2 σ E₁)ᴴ) (jwPartnerB1 σ E₁))
      (Matrix.fromRows (jwPartnerB3 σ E₂) (jwPartnerB3 σ E₂))
      (Matrix.fromCols (-(jwPartnerB3 σ E₂)ᴴ) (-(jwPartnerB3 σ E₂)ᴴ))
      0 := rfl

/-- Unperturbed diagonal Jordan–Wielandt matrix `diag(σ, -σ, 0)`. -/
def jwDiagDilation (𝕜 : Type*) [RCLike 𝕜] {n p : Type*} [DecidableEq n]
    (σ : n → ℝ) : Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) 𝕜 :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0 0
      (-Matrix.diagonal (fun i ↦ (σ i : 𝕜))))
    0 0 0

/-- Definitional unfolding of `jwDiagDilation`. -/
theorem jwDiagDilation_def (𝕜 : Type*) [RCLike 𝕜] {n p : Type*} [DecidableEq n]
    (σ : n → ℝ) :
    jwDiagDilation 𝕜 σ = Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (σ i : 𝕜))) 0 0
        (-Matrix.diagonal (fun i ↦ (σ i : 𝕜))))
      0 0 (0 : Matrix p p 𝕜) := rfl

private lemma jwPartnerB1_conjTranspose {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) :
    (jwPartnerB1 σ E₁)ᴴ = -jwPartnerB1 σ E₁ := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, jwPartnerB1_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, map_div₀, map_add, map_mul, map_sub,
      RCLike.star_def, RCLike.conj_ofReal, map_ofNat, starRingEnd_self_apply]
    rw [← neg_sub (σ i : 𝕜) (σ j : 𝕜), mul_neg, div_neg, add_comm]

private lemma jwPartnerB2_conjTranspose {n 𝕜 : Type*} [RCLike 𝕜]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) :
    (jwPartnerB2 σ E₁)ᴴ = -jwPartnerB2 σ E₁ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, jwPartnerB2_apply,
    map_div₀, map_sub, map_mul, map_add, RCLike.star_def, RCLike.conj_ofReal,
    map_ofNat, starRingEnd_self_apply]
  rw [← neg_sub (E₁ i j) ((starRingEnd 𝕜) (E₁ j i)), neg_div, add_comm (σ i : 𝕜) (σ j : 𝕜)]
  simp

/-- `jwCommutatorPartner σ E₁ E₂` is skew-Hermitian over both `ℝ` and `ℂ`. -/
theorem jwCommutatorPartner_conjTranspose {n p 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (σ : n → ℝ) (E₁ : Matrix n n 𝕜) (E₂ : Matrix p n 𝕜) :
    (jwCommutatorPartner σ E₁ E₂)ᴴ = -jwCommutatorPartner σ E₁ E₂ := by
  rw [jwCommutatorPartner_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
    jwPartnerB1_conjTranspose, jwPartnerB2_conjTranspose]
  ext ((i | i) | k) ((j | j) | l) <;> simp

/-- Commutator identity `D_JW * B_JW - B_JW * D_JW = Qᴴ * M_E * Q` when `E₁` has zero diagonal. -/
theorem jwDiagDilation_mul_jwCommutatorPartner_sub {n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {σ : n → ℝ} (hσ0 : ∀ i, σ i ≠ 0) (hσ_ne : Pairwise (fun i j ↦ σ i ≠ σ j))
    (hσ_add : ∀ i j, σ i + σ j ≠ 0)
    {E₁ : Matrix n n 𝕜} (hE₁ : ∀ i, E₁ i i = 0) (E₂ : Matrix p n 𝕜) :
    let Q := jordanWielandtUnitary 𝕜 n p
    let M_E : Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) 𝕜 :=
      (Matrix.blockDilation (Matrix.fromRows E₁ E₂)).submatrix
        (jordanWielandtPermEquiv n p) (jordanWielandtPermEquiv n p)
    jwDiagDilation 𝕜 σ * jwCommutatorPartner σ E₁ E₂ -
        jwCommutatorPartner σ E₁ E₂ * jwDiagDilation 𝕜 σ =
      Qᴴ * M_E * Q := by
  intro Q M_E
  have hQ_rhs : Qᴴ * M_E * Q =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          ((1 / 2 : 𝕜) • (E₁ + E₁ᴴ))
          ((1 / 2 : 𝕜) • (-E₁ + E₁ᴴ))
          ((1 / 2 : 𝕜) • (E₁ - E₁ᴴ))
          (-(1 / 2 : 𝕜) • (E₁ + E₁ᴴ)))
        (Matrix.fromRows
          (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)
          (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ)))
        (Matrix.fromCols
          (((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)
          (-(((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂)))
        0 := by
    have h0 := jordanWielandtUnitary_conj_blockDilation (𝕜 := 𝕜) (fun _ : n ↦ (0 : ℝ)) E₁ E₂
    have hdiag0 : (Matrix.diagonal (fun _ : n ↦ ((0 : ℝ) : 𝕜))) = 0 := by
      ext i j; simp
    have hA0 : Matrix.fromRows (0 : Matrix n n 𝕜) (0 : Matrix p n 𝕜) = 0 := by
      ext (i | k) j <;> simp
    simpa only [Q, M_E, hdiag0, hA0, zero_add, neg_zero, zero_sub, neg_smul] using h0
  rw [hQ_rhs]
  set D : Matrix n n 𝕜 := Matrix.diagonal (fun i ↦ (σ i : 𝕜))
  set B₁ := jwPartnerB1 σ E₁
  set B₂ := jwPartnerB2 σ E₁
  set B₃ := jwPartnerB3 σ E₂
  have h11 : D * B₁ - B₁ * D = (1 / 2 : 𝕜) • (E₁ + E₁ᴴ) := by
    ext i j
    simp only [D, B₁, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      jwPartnerB1_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [hE₁ i]
    · have hne : (σ i : 𝕜) - (σ j : 𝕜) ≠ 0 := by
        rw [← RCLike.ofReal_sub, RCLike.ofReal_ne_zero]; exact sub_ne_zero.mpr (hσ_ne hij)
      simp only [hij, ↓reduceIte]; field_simp [hne]
  have h12 : D * B₂ + B₂ * D = (1 / 2 : 𝕜) • (-E₁ + E₁ᴴ) := by
    ext i j
    simp only [D, B₂, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      jwPartnerB2_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    have hne : (σ i : 𝕜) + (σ j : 𝕜) ≠ 0 := by
      rw [← RCLike.ofReal_add, RCLike.ofReal_ne_zero]; exact hσ_add i j
    field_simp [hne]; ring
  have h21 : D * B₂ᴴ + B₂ᴴ * D = (1 / 2 : 𝕜) • (E₁ - E₁ᴴ) := by
    ext i j
    simp only [D, B₂, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.conjTranspose_apply, jwPartnerB2_apply, Matrix.smul_apply, map_div₀, map_sub,
      map_mul, map_add, RCLike.star_def, RCLike.conj_ofReal, map_ofNat, starRingEnd_self_apply,
      smul_eq_mul]
    have hne : (σ j : 𝕜) + (σ i : 𝕜) ≠ 0 := by
      rw [← RCLike.ofReal_add, RCLike.ofReal_ne_zero]; exact hσ_add j i
    field_simp [hne]; ring
  have h13 : D * B₃ = ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ᴴ := by
    ext i k
    simp only [D, B₃, Matrix.diagonal_mul, jwPartnerB3_apply, Matrix.smul_apply, smul_eq_mul]
    have hsqrt : ((Real.sqrt 2 : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    have hσi : (σ i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hσ0 i)
    field_simp [hsqrt, hσi]
  have h31 : B₃ᴴ * D = ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ • E₂ := by
    ext k j
    simp only [D, B₃, Matrix.mul_diagonal, Matrix.conjTranspose_apply, jwPartnerB3_apply,
      Matrix.smul_apply, map_div₀, map_mul, RCLike.star_def, RCLike.conj_ofReal,
      starRingEnd_self_apply, smul_eq_mul]
    have hsqrt : ((Real.sqrt 2 : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    have hσj : (σ j : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hσ0 j)
    field_simp [hsqrt, hσj]
  rw [show jwDiagDilation 𝕜 σ = Matrix.fromBlocks (Matrix.fromBlocks D 0 0 (-D)) 0 0 0 from rfl,
    show jwCommutatorPartner σ E₁ E₂ =
      Matrix.fromBlocks (Matrix.fromBlocks B₁ B₂ (-B₂ᴴ) B₁)
        (Matrix.fromRows B₃ B₃) (Matrix.fromCols (-B₃ᴴ) (-B₃ᴴ)) 0 from rfl]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [add_zero, zero_add, neg_zero]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, rfl⟩
  · rw [Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, h12, h21, ?_⟩
    · rwa [← sub_eq_add_neg]
    · rw [show -(D * B₁) + B₁ * D = -(D * B₁ - B₁ * D) from by abel, h11, neg_smul]
  · rw [show Matrix.fromBlocks D 0 0 (-D) * Matrix.fromRows B₃ B₃ =
          Matrix.fromRows (D * B₃) (-(D * B₃)) by
        ext (i | i) k <;> simp [Matrix.mul_apply, Fintype.sum_sum_type], h13]
  · rw [show -(Matrix.fromCols (-B₃ᴴ) (-B₃ᴴ) * Matrix.fromBlocks D 0 0 (-D)) =
          Matrix.fromCols (B₃ᴴ * D) (-(B₃ᴴ * D)) by
        ext k (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type], h31]

private lemma exists_eigenvalues₀_eq_of_eigenvector {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {μ : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_ne : x ≠ 0) (hx : A *ᵥ x.ofLp = μ • x.ofLp) :
    ∃ k : Fin (Fintype.card n), μ = (hA.eigenvalues₀ k : 𝕜) := by
  let U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  let y : n → 𝕜 := (star U) *ᵥ x.ofLp
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hx0 : x.ofLp = 0 := by
      calc x.ofLp = (U * star U) *ᵥ x.ofLp := by simp [U]
        _ = U *ᵥ y := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by simp [hy0]
    exact hx_ne (WithLp.ofLp_injective 2 hx0)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy_ne
  have hdiag : (star U) * A * U = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hy_eig : μ * y j = (hA.eigenvalues j : 𝕜) * y j := by
    have h1 : ((star U) *ᵥ (A *ᵥ x.ofLp)) j = μ * y j := by rw [hx, Matrix.mulVec_smul]; simp [y]
    have h2 : ((star U) *ᵥ (A *ᵥ x.ofLp)) j = (hA.eigenvalues j : 𝕜) * y j := by
      rw [Matrix.mulVec_mulVec, show (star U) * A =
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U) from by
          calc (star U) * A = ((star U) * A * U) * star U := by simp [U, Matrix.mul_assoc]
            _ = _ := by rw [hdiag], ← Matrix.mulVec_mulVec]; simp [y, Matrix.mulVec_diagonal]
    exact h1.symm.trans h2
  let eN := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine ⟨eN.symm j, ?_⟩
  have h1 := hA.eigenvalues_apply_equivOfCardEq (eN.symm j)
  simp only [eN, Equiv.apply_symm_apply] at h1; rw [← h1]; exact mul_right_cancel₀ hj hy_eig

private lemma jw_real_twoByTwo_reduction {n : ℕ} (σ : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) :
    let Q₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      (Real.sqrt 2)⁻¹ • Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 (-1)
    let d_JW : Fin n ⊕ Fin n → ℝ := Sum.elim σ (fun j ↦ -σ j)
    let E_tilde : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks ((1 / 2 : ℝ) • (E + Eᵀ)) ((1 / 2 : ℝ) • (-E + Eᵀ))
        ((1 / 2 : ℝ) • (E - Eᵀ)) (-(1 / 2 : ℝ) • (E + Eᵀ))
    Q₀ᴴ * Q₀ = 1 ∧
      Q₀ᴴ * Matrix.blockDilation (Matrix.diagonal σ + t • E) * Q₀ =
        Matrix.diagonal d_JW + t • E_tilde := by
  intro Q₀ d_JW E_tilde
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have hQ₀_symm : Q₀ᴴ = Q₀ := by
    ext (i | i) (j | j) <;> simp [Q₀, Matrix.one_apply, eq_comm]
  refine ⟨?_, ?_⟩
  · rw [hQ₀_symm]
    simp only [Q₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel,
      ← Matrix.fromBlocks_one]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij] <;> norm_num
  · rw [hQ₀_symm]
    set D := Matrix.diagonal σ
    have hbd : Matrix.blockDilation (D + t • E) =
        Matrix.fromBlocks 0 (D + t • E) (D + t • E)ᵀ 0 := by
      rw [Matrix.blockDilation_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hbd]
    simp only [Q₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, add_zero,
      zero_add, Matrix.transpose_add, Matrix.transpose_smul]
    have hDt : Dᵀ = D := by
      ext i j; by_cases hij : i = j
      · subst hij; rfl
      · simp [D, hij, Ne.symm hij]
    have hdiag : Matrix.diagonal d_JW = Matrix.fromBlocks D 0 0 (-D) := by
      ext (i | i) (j | j) <;> simp [d_JW, D, Matrix.diagonal_apply]
    rw [hDt, hdiag]
    dsimp only [E_tilde]
    simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp <;> ring

private lemma jw_secondOrder_coeff_identity {n : ℕ} (σ : Fin n → ℝ)
    (hstrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : ∀ i, E i i = 0) (i : Fin n) :
    let d_JW : Fin n ⊕ Fin n → ℝ := Sum.elim σ (fun j ↦ -σ j)
    let E_tilde : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks ((1 / 2 : ℝ) • (E + Eᵀ)) ((1 / 2 : ℝ) • (-E + Eᵀ))
        ((1 / 2 : ℝ) • (E - Eᵀ)) (-(1 / 2 : ℝ) • (E + Eᵀ))
    ⟪rowVec (canonicalCommutatorPartner d_JW E_tilde) (Sum.inl i),
      colVec E_tilde (Sum.inl i)⟫_ℝ =
      (1 / (2 * σ i)) * (∑ j ≠ i, E j i ^ 2 +
        ∑ j ≠ i, (σ i * E i j + σ j * E j i) ^ 2 / (σ i ^ 2 - σ j ^ 2)) := by
  intro d_JW E_tilde
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, star_trivial, rowVec_apply, colVec_apply,
    canonicalCommutatorPartner_apply, d_JW, E_tilde, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul, neg_add_eq_sub]
  have h1 : (∑ j : Fin n,
      ((1 / 2 * (E j i + E i j)) *
        (if (Sum.inl i : Fin n ⊕ Fin n) = Sum.inl j then 0 else
          (1 / 2 * (E i j + E j i)) / (σ i - σ j)))) =
      ∑ j ∈ Finset.univ.erase i, (E i j + E j i) ^ 2 / (4 * (σ i - σ j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j :=
      fun h ↦ (Finset.ne_of_mem_erase hj).symm (Sum.inl.inj h)
    simp only [hji, ↓reduceIte, div_eq_mul_inv, mul_inv_rev]; ring
  have h2 : (∑ j : Fin n,
      ((1 / 2 * (E j i - E i j)) *
        (if (Sum.inl i : Fin n ⊕ Fin n) = Sum.inr j then 0 else
          (1 / 2 * (E j i - E i j)) / (σ i - -σ j)))) =
      ∑ j ∈ Finset.univ.erase i, (E j i - E i j) ^ 2 / (4 * (σ i + σ j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hE i, sub_self, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [reduceCtorEq, ↓reduceIte, sub_neg_eq_add, div_eq_mul_inv, mul_inv_rev]; ring
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hσi : σ i ≠ 0 := (hpos i).ne'
  have hsub : σ i - σ j ≠ 0 := sub_ne_zero.mpr (hstrict.injective.ne hji.symm)
  have hadd : σ i + σ j ≠ 0 := by linarith [hpos i, hpos j]
  have hsq : σ i ^ 2 - σ j ^ 2 ≠ 0 := by
    rw [show σ i ^ 2 - σ j ^ 2 = (σ i - σ j) * (σ i + σ j) from by ring]
    exact mul_ne_zero hsub hadd
  field_simp [hσi, hsub, hadd, hsq]; ring

/-- **Repaired second-order singular value expansion (`eq:asympsingular`, `main.tex`, line 1195)**:
for `D = Matrix.diagonal σ` with `StrictAnti σ`, `∀ i, 0 < σ i`, and `E : Matrix (Fin n) (Fin n) ℝ`
with zero diagonal,
$$\sigma_i(D + t E) = \sigma_i + \frac{t^2}{2\sigma_i}\left(\sum_{j \neq i} E(j,i)^2 +
\sum_{j \neq i} \frac{(\sigma_i E(i,j) + \sigma_j E(j,i))^2}{\sigma_i^2 - \sigma_j^2}\right)
+ \mathcal{O}(t^3) \quad (t \to 0).$$ -/
theorem isBigO_singularValues_secondOrder {n : ℕ} {σ : Fin n → ℝ}
    (hstrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : ∀ i, E i i = 0) (i : Fin n) :
    (fun t : ℝ ↦ (Matrix.diagonal σ + t • E).toEuclideanLin.singularValues i.1 -
      (σ i + (t ^ 2 / (2 * σ i)) *
        (∑ j ≠ i, E j i ^ 2 +
          ∑ j ≠ i, (σ i * E i j + σ j * E j i) ^ 2 / (σ i ^ 2 - σ j ^ 2)))) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := by
  have : Nonempty (Fin n) := ⟨i⟩
  have : Nontrivial (Fin n ⊕ Fin n) := ⟨⟨Sum.inl i, Sum.inr i, by simp⟩⟩
  let d_JW : Fin n ⊕ Fin n → ℝ := Sum.elim σ (fun j ↦ -σ j)
  let E_tilde : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks ((1 / 2 : ℝ) • (E + Eᵀ)) ((1 / 2 : ℝ) • (-E + Eᵀ))
      ((1 / 2 : ℝ) • (E - Eᵀ)) (-(1 / 2 : ℝ) • (E + Eᵀ))
  have hd_JW : Pairwise (fun a b ↦ d_JW a ≠ d_JW b) := by
    rintro (a | a) (b | b) hab
    · exact hstrict.injective.ne (fun h ↦ hab (congrArg Sum.inl h))
    · simp only [d_JW, Sum.elim_inl, Sum.elim_inr]; linarith [hpos a, hpos b]
    · simp only [d_JW, Sum.elim_inr, Sum.elim_inl]; linarith [hpos a, hpos b]
    · simp only [d_JW, Sum.elim_inr, ne_eq, neg_inj]
      exact hstrict.injective.ne (fun h ↦ hab (congrArg Sum.inr h))
  have hE_tilde : ∀ a, E_tilde a a = 0 := by
    rintro (a | a) <;> simp [E_tilde, hE a]
  have hquartic :=
    isBigO_eigBranchVal_quartic_remainder hd_JW hE_tilde (Sum.inl i)
  set B_JW := canonicalCommutatorPartner d_JW E_tilde
  set c₃ : ℝ :=
    ⟪rowVec B_JW (Sum.inl i), WithLp.toLp 2 (E_tilde *ᵥ (colVec B_JW (Sum.inl i)).ofLp)⟫_ℝ
  have hcubic : (fun t : ℝ ↦ eigBranchVal d_JW E_tilde (Sum.inl i) t -
      (σ i + t ^ 2 * ⟪rowVec B_JW (Sum.inl i), colVec E_tilde (Sum.inl i)⟫_ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := by
    have hq' : (fun t : ℝ ↦ eigBranchVal d_JW E_tilde (Sum.inl i) t -
        (σ i + t ^ 2 * ⟪rowVec B_JW (Sum.inl i), colVec E_tilde (Sum.inl i)⟫_ℝ -
          t ^ 3 * c₃)) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
      have h43 : (fun t : ℝ ↦ (t * ‖E_tilde‖) ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
        have hp : (fun t : ℝ ↦ t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
          refine Asymptotics.isBigO_iff.mpr
            ⟨1, Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩⟩
          intro t ht
          rw [Real.dist_eq, sub_zero] at ht
          rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3) ht.le
        have hmul : (fun t : ℝ ↦ ‖E_tilde‖ ^ 4 * t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 :=
          hp.const_mul_left _
        simpa only [mul_pow, mul_comm] using hmul
      exact hquartic.trans h43
    have hc3_O : (fun t : ℝ ↦ -(t ^ 3 * c₃)) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
      simpa only [neg_mul, mul_comm c₃] using
        ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left (-c₃))
    have hsum := hq'.add hc3_O
    refine hsum.congr' (Filter.Eventually.of_forall fun t ↦ by ring)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have heventually_eq : ∀ᶠ t : ℝ in 𝓝 0,
      eigBranchVal d_JW E_tilde (Sum.inl i) t =
        (Matrix.diagonal σ + t • E).toEuclideanLin.singularValues i.1 := by
    set η : ℝ := eigGap d_JW (Sum.inl i)
    have hη : 0 < η := eigGap_pos hd_JW (Sum.inl i)
    set M : ℝ := 3 * ‖E_tilde‖ + ‖E‖ + 1
    have hM : 0 < M := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨η / (2 * M), by positivity, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    have htM : |t| * (2 * M) < η := (lt_div_iff₀ (by positivity)).mp ht
    have ht1 : 3 * |t| * ‖E_tilde‖ < η := by
      have h1 : 3 * ‖E_tilde‖ ≤ M := by simp only [M]; linarith [norm_nonneg E]
      nlinarith [abs_nonneg t, hM]
    have ht2 : |t| * ‖E_tilde‖ < η / 2 := by
      have h1 : ‖E_tilde‖ < M := by simp only [M]; linarith [norm_nonneg E_tilde, norm_nonneg E]
      nlinarith [abs_nonneg t]
    have ht3 : |t| * ‖E‖ < η / 2 := by
      have h1 : ‖E‖ < M := by simp only [M]; linarith [norm_nonneg E_tilde]
      nlinarith [abs_nonneg t]
    have hx_ne : eigBranchRightVec d_JW E_tilde (Sum.inl i) t ≠ 0 := fun h0 ↦ by
      have hself := eigBranchRightVec_apply_self d_JW E_tilde (Sum.inl i) t
      rw [h0] at hself; simp at hself
    have hx_eig := eigBranchRightVec_mulVec hd_JW hE_tilde (Sum.inl i) ht1
    have hE_tilde_symm : E_tildeᵀ = E_tilde := by
      ext (a | a) (b | b) <;>
        simp [E_tilde, Matrix.transpose_apply] <;> ring
    have hH_symm : (Matrix.diagonal d_JW + t • E_tilde).IsHermitian := by
      simp [Matrix.IsHermitian, hE_tilde_symm]
    obtain ⟨k, hk_eq⟩ := exists_eigenvalues₀_eq_of_eigenvector hH_symm hx_ne hx_eig
    obtain ⟨hQ_unit, hQ_conj⟩ := jw_real_twoByTwo_reduction σ E t
    have heig_jw : hH_symm.eigenvalues₀ k =
        (Matrix.isHermitian_blockDilation (Matrix.diagonal σ + t • E)).eigenvalues₀ k := by
      rw [Matrix.IsHermitian.eigenvalues₀_congr hQ_conj.symm hH_symm
        (Matrix.isHermitian_conjTranspose_mul_mul _
          (Matrix.isHermitian_blockDilation (Matrix.diagonal σ + t • E)))]
      exact (Matrix.isHermitian_blockDilation
        (Matrix.diagonal σ + t • E)).eigenvalues₀_conjTranspose_mul_mul_of_unitary hQ_unit k
    have hlam_dist : |eigBranchVal d_JW E_tilde (Sum.inl i) t - σ i| < η / 2 := by
      have h := norm_eigBranchVal_sub_le hd_JW hE_tilde (Sum.inl i) ht1
      simpa [d_JW] using h.trans_lt ht2
    have hsv_dist : ∀ j : Fin n,
        |(Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1 - σ j| < η / 2 := by
      intro j
      have hD_sv : (Matrix.diagonal σ).toEuclideanLin.singularValues j.1 = σ j := by
        have hnorm : (fun r : Fin n ↦ ‖σ r‖) = σ :=
          funext fun r ↦ Real.norm_of_nonneg (hpos r).le
        simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply,
          Real.norm_of_nonneg (hpos j).le] using
          Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ)
            σ (Equiv.refl _) (by simpa only [Equiv.refl_apply, hnorm] using hstrict.antitone) j
      have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
        (Matrix.diagonal σ + t • E).toEuclideanLin (Matrix.diagonal σ).toEuclideanLin j.1
      have hlin : (Matrix.diagonal σ + t • E).toEuclideanLin -
          (Matrix.diagonal σ).toEuclideanLin = (t • E).toEuclideanLin := by
        ext x r; simp [Matrix.toLpLin_apply]
      rw [hD_sv, hlin, show ‖(t • E).toEuclideanLin.toContinuousLinearMap‖ = ‖t • E‖ from
        (Matrix.l2_opNorm_def (t • E)).symm, norm_smul, Real.norm_eq_abs] at hweyl
      exact hweyl.trans_lt ht3
    have hcard : Fintype.card (Fin n ⊕ Fin n) = n + n := by simp
    by_cases hk_lt : (k : ℕ) < n
    · let j : Fin n := ⟨k.1, hk_lt⟩
      have hj_min : (k : ℕ) < min (Fintype.card (Fin n)) (Fintype.card (Fin n)) := by
        simp [hk_lt]
      have hsk := Matrix.eigenvalues₀_blockDilation_of_lt_min
        (Matrix.diagonal σ + t • E) hj_min
      have hlam_sv : eigBranchVal d_JW E_tilde (Sum.inl i) t =
          (Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1 :=
        hk_eq.trans (heig_jw.trans hsk)
      have hij : j = i := by
        by_contra hne
        have hgap_le : η ≤ |σ i - σ j| := by
          simpa only [d_JW, Sum.elim_inl, Real.norm_eq_abs] using
            eigGap_le_norm_sub d_JW (i := Sum.inl i) (j := Sum.inl j)
              (fun h ↦ hne (Sum.inl.inj h))
        have h1 := hlam_dist
        have h2 := hsv_dist j
        rw [hlam_sv] at h1
        linarith [abs_sub_le (σ i)
            ((Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1) (σ j),
          abs_sub_comm (σ i)
            ((Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1)]
      subst hij; exact hlam_sv
    · have hk_ge : n ≤ (k : ℕ) := Nat.not_lt.mp hk_lt
      have hk_lt2 : (k : ℕ) < Fintype.card (Fin n ⊕ Fin n) := k.isLt
      let j : Fin n := ⟨Fintype.card (Fin n ⊕ Fin n) - 1 - k.1, by omega⟩
      let kj : Fin (Fintype.card (Fin n ⊕ Fin n)) := ⟨j.1, by omega⟩
      have hrev : Fin.rev kj = k := by
        ext; rw [Fin.val_rev]; dsimp [kj, j]; omega
      have hj_min : (kj : ℕ) < min (Fintype.card (Fin n)) (Fintype.card (Fin n)) := by
        simp [kj]
      have hsk := Matrix.eigenvalues₀_blockDilation_of_lt_min
        (Matrix.diagonal σ + t • E) hj_min
      have hrev_eq := Matrix.eigenvalues₀_blockDilation_rev
        (Matrix.diagonal σ + t • E) kj
      rw [hrev, hsk] at hrev_eq
      have hlam_sv : eigBranchVal d_JW E_tilde (Sum.inl i) t =
          -(Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1 :=
        hk_eq.trans (heig_jw.trans hrev_eq)
      have hgap_le : η ≤ |σ i - (-σ j)| := by
        simpa only [d_JW, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs] using
          eigGap_le_norm_sub d_JW (i := Sum.inl i) (j := Sum.inr j) (by simp)
      have h1 := hlam_dist
      have h2 := hsv_dist j
      rw [hlam_sv] at h1
      exfalso
      have htri : |σ i - (-σ j)| ≤
          |-(Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1 - σ i| +
            |(Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1 - σ j| := by
        rw [show σ i - (-σ j) =
          -(-(Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1 - σ i) -
          ((Matrix.diagonal σ + t • E).toEuclideanLin.singularValues j.1 - σ j) from by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_neg])
      linarith
  refine hcubic.congr' (heventually_eq.mono fun t ht ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [ht, jw_secondOrder_coeff_identity σ hstrict hpos hE i]
  ring_nf

/-- Rectangular zero-padded version of `isBigO_singularValues_secondOrder` for
`A = Matrix.fromRows (Matrix.diagonal σ) 0` and `Ẽ = Matrix.fromRows E 0`. -/
theorem isBigO_singularValues_secondOrder_fromRows {n : ℕ} {p : Type*} [Fintype p]
    {σ : Fin n → ℝ} (hstrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : ∀ i, E i i = 0) (i : Fin n) :
    (fun t : ℝ ↦
      (Matrix.fromRows (Matrix.diagonal σ) (0 : Matrix p (Fin n) ℝ) +
        t • Matrix.fromRows E (0 : Matrix p (Fin n) ℝ)).toEuclideanLin.singularValues i.1 -
      (σ i + (t ^ 2 / (2 * σ i)) *
        (∑ j ≠ i, E j i ^ 2 +
          ∑ j ≠ i, (σ i * E i j + σ j * E j i) ^ 2 / (σ i ^ 2 - σ j ^ 2)))) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := by
  have heq : ∀ t : ℝ,
      (Matrix.fromRows (Matrix.diagonal σ) (0 : Matrix p (Fin n) ℝ) +
        t • Matrix.fromRows E (0 : Matrix p (Fin n) ℝ)).toEuclideanLin.singularValues =
      (Matrix.diagonal σ + t • E).toEuclideanLin.singularValues := fun t ↦ by
    have hmat : Matrix.fromRows (Matrix.diagonal σ) (0 : Matrix p (Fin n) ℝ) +
        t • Matrix.fromRows E (0 : Matrix p (Fin n) ℝ) =
        Matrix.fromRows (Matrix.diagonal σ + t • E) (0 : Matrix p (Fin n) ℝ) := by
      ext (a | b) c <;> simp
    rw [hmat, singularValues_fromRows_zero]
  simpa only [heq] using isBigO_singularValues_secondOrder hstrict hpos hE i

/-- Algebraic simplification of the second-order singular value coefficient when `Eᵀ = E`. -/
theorem singularValues_secondOrder_coeff_symm {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ0 : ∀ j, σ j ≠ 0) (hσ_pair : Pairwise (fun a b ↦ σ a ^ 2 ≠ σ b ^ 2))
    {E : Matrix n n ℝ} (hEsymm : Eᵀ = E) (i : n) :
    (1 / (2 * σ i)) * (∑ j ≠ i, E j i ^ 2 +
      ∑ j ≠ i, (σ i * E i j + σ j * E j i) ^ 2 / (σ i ^ 2 - σ j ^ 2)) =
      ∑ j ≠ i, E i j ^ 2 / (σ i - σ j) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hEji : E j i = E i j := congrFun (congrFun hEsymm i) j
  have hσi : σ i ≠ 0 := hσ0 i
  have hsq : σ i ^ 2 - σ j ^ 2 ≠ 0 := sub_ne_zero.mpr (hσ_pair hji.symm)
  have hsub : σ i - σ j ≠ 0 := fun h ↦ hsq (by rw [sub_eq_zero.mp h, sub_self])
  rw [hEji]
  field_simp [hσi, hsub, hsq]; ring

/-- Algebraic simplification of the second-order singular value coefficient when `Eᵀ = -E`. -/
theorem singularValues_secondOrder_coeff_skew {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ0 : ∀ j, σ j ≠ 0) (hσ_pair : Pairwise (fun a b ↦ σ a ^ 2 ≠ σ b ^ 2))
    {E : Matrix n n ℝ} (hEskew : Eᵀ = -E) (i : n) :
    (1 / (2 * σ i)) * (∑ j ≠ i, E j i ^ 2 +
      ∑ j ≠ i, (σ i * E i j + σ j * E j i) ^ 2 / (σ i ^ 2 - σ j ^ 2)) =
      ∑ j ≠ i, E i j ^ 2 / (σ i + σ j) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hEji : E j i = -E i j := congrFun (congrFun hEskew i) j
  have hσi : σ i ≠ 0 := hσ0 i
  have hsq : σ i ^ 2 - σ j ^ 2 ≠ 0 := sub_ne_zero.mpr (hσ_pair hji.symm)
  have hadd : σ i + σ j ≠ 0 := fun h ↦ hsq (by
    rw [show σ i ^ 2 - σ j ^ 2 = (σ i - σ j) * (σ i + σ j) from by ring, h, mul_zero])
  rw [hEji]
  field_simp [hσi, hadd, hsq]; ring

end SecondOrderSingularValues

end Papers.arxiv_2602_22084
