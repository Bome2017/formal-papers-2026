module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Ferrante, "On the Lyapunov equation
   with the state matrix in companion form", arXiv:2606.16492 (v1),
   https://arxiv.org/abs/2606.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16492.Setup
public import Papers.arxiv_2606_16492.VandermondeEigen

import Mathlib.Algebra.Polynomial.Basic

/-!
# Proof of the Main Theorem: Cauchy-Like Quadratic Form and Entrywise Nonnegativity

This module formalizes Section 4 (*Proof of the main result*) of Augusto Ferrante, *"On the
Lyapunov equation with the state matrix in companion form"* (`arXiv:2606.16492v1`,
`Companion-Lyapunov.tex`).

1. **Gramian and eigenbasis expansion of rank-1 companion Lyapunov solutions**:
   `colVec` representing $q \in \mathbb{R}^n$ as an $n \times 1$ column matrix with
   $\mathrm{colVec}(q)\,\mathrm{colVec}(q)^\top = q q^\top$ (`colVec_mul_transpose`), the
   controllability Gramian identity `lyapunovSolution_rankOne_eq_gramian`, and the bilinear
   eigenbasis expansion `lyapunovSolution_rankOne_eq_sum_eigenvectors` for the solution of
   $X A + A^\top X = -q q^\top$ when $q = \sum_i \alpha_i v_i$.
2. **Cauchy-like matrix factorization and positive semidefiniteness**:
   `cauchyLikeNumMat` ($M$), `cauchyLikeMat` ($C$), and `ratioElem` ($r_i(k, l)$), the entrywise
   quadratic-form identity
   $X_{kl} = \frac{1}{2} \alpha^\top M \alpha$ (`lyapunovSolution_rankOne_entry_eq_quadForm`), the
   diagonal congruence $M = \Delta C \Delta$ with positive diagonal $\Delta$
   (`cauchyLikeNumMat_eq_diagonal_mul_cauchyLikeMat_mul_diagonal`), positive semidefiniteness
   (`posSemidef_cauchyLikeMat`, `posSemidef_cauchyLikeNumMat`), and entrywise nonnegativity for
   distinct positive real roots and rank-1 right-hand sides
   (`entrywiseNonneg_distinct_pos_roots_rankOne`).
3. **Main result**:
   `theorem_one` (together with `theorem_one_lyapunovSolution`, `theorem_one_of_real_roots`, and
   the concrete `Fin 2` witness `theorem_one_finTwo_witness`), proving that when $a(s)$ is monic
   Hurwitz of degree $n$, $Q \succeq 0$, and the companion matrix $A$ has only real eigenvalues,
   the unique solution $X$ of $X A + A^\top X = -Q$ is entrywise nonnegative.

## Main declarations

- `Papers.arxiv_2606_16492.colVec`, `Papers.arxiv_2606_16492.colVec_def`,
  `Papers.arxiv_2606_16492.colVec_apply`, `Papers.arxiv_2606_16492.colVec_mul_transpose`,
  `Papers.arxiv_2606_16492.lyapunovSolution_rankOne_eq_gramian`,
  `Papers.arxiv_2606_16492.lyapunovSolution_rankOne_eq_sum_eigenvectors`.
- `Papers.arxiv_2606_16492.cauchyLikeNumMat`, `Papers.arxiv_2606_16492.cauchyLikeNumMat_def`,
  `Papers.arxiv_2606_16492.cauchyLikeNumMat_apply`, `Papers.arxiv_2606_16492.cauchyLikeMat`,
  `Papers.arxiv_2606_16492.cauchyLikeMat_def`, `Papers.arxiv_2606_16492.ratioElem`,
  `Papers.arxiv_2606_16492.ratioElem_def`, `Papers.arxiv_2606_16492.cauchyLikeMat_apply`,
  `Papers.arxiv_2606_16492.lyapunovSolution_rankOne_entry_eq_quadForm`,
  `Papers.arxiv_2606_16492.cauchyLikeNumMat_eq_diagonal_mul_cauchyLikeMat_mul_diagonal`,
  `Papers.arxiv_2606_16492.posSemidef_cauchyLikeMat`,
  `Papers.arxiv_2606_16492.posSemidef_cauchyLikeNumMat`,
  `Papers.arxiv_2606_16492.entrywiseNonneg_distinct_pos_roots_rankOne`.
- `Papers.arxiv_2606_16492.theorem_one`,
  `Papers.arxiv_2606_16492.theorem_one_lyapunovSolution`,
  `Papers.arxiv_2606_16492.theorem_one_of_real_roots`,
  `Papers.arxiv_2606_16492.theorem_one_finTwo_witness`.

## Source correspondence

Corresponds to `Companion-Lyapunov.tex` (`arXiv:2606.16492v1`),
Section 1 (Theorem 1) and Section 4 (*Proof of the main result*):
- Equation (4.7): `colVec`, `lyapunovSolution_rankOne_eq_gramian`,
  `lyapunovSolution_rankOne_eq_sum_eigenvectors`.
- Quadratic-form reduction and Equation (4.10): `cauchyLikeNumMat`,
  `cauchyLikeMat`, `ratioElem`, `cauchyLikeMat_apply`,
  `lyapunovSolution_rankOne_entry_eq_quadForm`,
  `cauchyLikeNumMat_eq_diagonal_mul_cauchyLikeMat_mul_diagonal`, `posSemidef_cauchyLikeMat`,
  `posSemidef_cauchyLikeNumMat`, `entrywiseNonneg_distinct_pos_roots_rankOne`.
- Theorem 1: `theorem_one`, `theorem_one_lyapunovSolution`,
  `theorem_one_of_real_roots`.
-/

@[expose] public section

noncomputable section

open PaperLib Polynomial
open scoped Matrix BigOperators

namespace Papers.arxiv_2606_16492

/-! ### 1. Gramian and Eigenbasis Expansion of Rank-1 Companion Lyapunov Solutions -/

section RankOneEigenExpansion

/-- Column-vector $n \times 1$ matrix associated with a vector $q \in \mathbb{R}^n$, satisfying
$\mathrm{colVec}(q)\,\mathrm{colVec}(q)^\top = q q^\top$. -/
def colVec {n : ℕ} (q : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ q i

/-- Definitional expansion of `colVec`. -/
theorem colVec_def {n : ℕ} (q : Fin n → ℝ) :
    colVec q = Matrix.of fun i _ ↦ q i := rfl

/-- Entrywise evaluation of `colVec`. -/
@[simp, grind =]
theorem colVec_apply {n : ℕ} (q : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    colVec q i j = q i := rfl

/-- Outer-product identity `colVec q * (colVec q)ᵀ = Matrix.vecMulVec q q`. -/
theorem colVec_mul_transpose {n : ℕ} (q : Fin n → ℝ) :
    colVec q * (colVec q)ᵀ = Matrix.vecMulVec q q := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_one, colVec_apply, Matrix.transpose_apply,
    colVec_apply, Matrix.vecMulVec_apply]

/-- For a Hurwitz-stable matrix $A \in \mathbb{R}^{n \times n}$ and $q \in \mathbb{R}^n$, the unique
solution of $X A + A^\top X = -q q^\top$ equals the infinite-horizon controllability Gramian
$\int_0^\infty \exp(A^\top t) q q^\top \exp(A t)\,dt$. -/
theorem lyapunovSolution_rankOne_eq_gramian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (q : Fin n → ℝ) :
    lyapunovSolution A (Matrix.vecMulVec q q) =
      Matrix.infiniteControllabilityGramian Aᵀ (colVec q) := by
  rw [lyapunovSolution_def, ← colVec_mul_transpose]
  exact hA.lyapunovTransposeSolve_neg_mul_transpose_eq_gramian (colVec q)

private lemma isHurwitzStable_companionTop_prod_X_add_C {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) :
    (companionTop n (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))).IsHurwitzStable := by
  have ha_monic : (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ
      (fun i ↦ Polynomial.X + Polynomial.C (lam i))
      (fun i _ ↦ Polynomial.monic_X_add_C (lam i))
  have ha_deg : (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _
      (fun i _ ↦ Polynomial.monic_X_add_C (lam i))]
    simp
  have ha_hurw : IsHurwitzPoly (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))) := by
    rw [isHurwitzPoly_iff]
    intro z hz
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hi
    have hzr : z = -((lam i : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hi
    rw [hzr, Complex.neg_re, Complex.ofReal_re]
    exact neg_lt_zero.mpr (hlam_pos i)
  exact (isHurwitzStable_companionTop_iff ha_monic ha_deg).mpr ha_hurw

private lemma vecMulVec_mul_right {n : ℕ} (u w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vecMulVec u w * A = Matrix.vecMulVec u (Aᵀ *ᵥ w) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.vecMulVec_apply, Matrix.transpose_apply]
  ring

private lemma mul_left_vecMulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) :
    B * Matrix.vecMulVec u w = Matrix.vecMulVec (B *ᵥ u) w := by
  ext r c
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.vecMulVec_apply]
  ring

private lemma vecMulVec_smul_left {n : ℕ} (c : ℝ) (u w : Fin n → ℝ) :
    Matrix.vecMulVec (c • u) w = c • Matrix.vecMulVec u w := by
  ext r c'
  simp [Matrix.vecMulVec_apply, mul_assoc]

private lemma vecMulVec_smul_right {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (w : Fin n → ℝ) :
    Matrix.vecMulVec u (c • w) = c • Matrix.vecMulVec u w := by
  ext r c'
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

private lemma vecMulVec_sum {n : ℕ} (α : Fin n → ℝ) (v : Fin n → Fin n → ℝ) :
    Matrix.vecMulVec (∑ i : Fin n, α i • v i) (∑ j : Fin n, α j • v j) =
      ∑ i : Fin n, ∑ j : Fin n, (α i * α j) • Matrix.vecMulVec (v i) (v j) := by
  ext r c
  rw [Matrix.vecMulVec_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Eigenbasis expansion of the rank-1 companion Lyapunov solution: for
$a(s) = \prod_i (s + \lambda_i)$ with $\lambda_i > 0$, $A = \mathrm{companionTop}(n, a)$, and
$q = \sum_i \alpha_i v_i$ in terms of the eigenvectors
$v_i = \mathrm{companionEigenvector}(\lambda, i)$ of $A^\top$, the unique solution of
$X A + A^\top X = -q q^\top$ is
$X = \sum_{i,j} \frac{\alpha_i \alpha_j}{\lambda_i + \lambda_j} v_i v_j^\top$.
This identity holds for any strictly positive tuple $\lambda$ without requiring distinctness. -/
theorem lyapunovSolution_rankOne_eq_sum_eigenvectors {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (α : Fin n → ℝ) :
    let a : ℝ[X] := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
    let A : Matrix (Fin n) (Fin n) ℝ := companionTop n a
    let q : Fin n → ℝ := ∑ i : Fin n, α i • companionEigenvector lam i
    lyapunovSolution A (Matrix.vecMulVec q q) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((α i * α j) / (lam i + lam j)) •
          Matrix.vecMulVec (companionEigenvector lam i) (companionEigenvector lam j) := by
  intro a A q
  have hA : A.IsHurwitzStable := isHurwitzStable_companionTop_prod_X_add_C hlam_pos
  have hAT : Aᵀ = Matrix.companion n a := by
    rw [show A = companionTop n a from rfl, companionTop_def, Matrix.transpose_transpose]
  have heig : ∀ i : Fin n, Aᵀ *ᵥ companionEigenvector lam i =
      (-lam i) • companionEigenvector lam i := fun i ↦ by
    rw [hAT]
    exact companion_mulVec_companionEigenvector lam i rfl
  refine lyapunovSolution_eq_of_eq hA ?_
  have hterm : ∀ i j : Fin n,
      (((α i * α j) / (lam i + lam j)) •
          Matrix.vecMulVec (companionEigenvector lam i) (companionEigenvector lam j)) * A +
        Aᵀ * (((α i * α j) / (lam i + lam j)) •
          Matrix.vecMulVec (companionEigenvector lam i) (companionEigenvector lam j)) =
      -((α i * α j) •
        Matrix.vecMulVec (companionEigenvector lam i) (companionEigenvector lam j)) := by
    intro i j
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, vecMulVec_mul_right, mul_left_vecMulVec,
      heig j, heig i, vecMulVec_smul_right, vecMulVec_smul_left, ← add_smul, smul_smul]
    have hsum_ne : lam i + lam j ≠ 0 := (add_pos (hlam_pos i) (hlam_pos j)).ne'
    have hcoeff : ((α i * α j) / (lam i + lam j)) * (-lam j + -lam i) = -(α i * α j) := by
      have hneg : -lam j + -lam i = -(lam i + lam j) := by ring
      rw [hneg, mul_neg, div_mul_cancel₀ _ hsum_ne]
    rw [hcoeff, neg_smul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have houter : ∀ i : Fin n,
      (∑ j : Fin n,
          ((α i * α j) / (lam i + lam j)) •
            Matrix.vecMulVec (companionEigenvector lam i) (companionEigenvector lam j)) * A +
        Aᵀ * (∑ j : Fin n,
          ((α i * α j) / (lam i + lam j)) •
            Matrix.vecMulVec (companionEigenvector lam i) (companionEigenvector lam j)) =
      -(∑ j : Fin n,
        (α i * α j) •
          Matrix.vecMulVec (companionEigenvector lam i) (companionEigenvector lam j)) := by
    intro i
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [Finset.sum_congr rfl fun i _ ↦ houter i, vecMulVec_sum]
  simp only [Finset.sum_neg_distrib]

end RankOneEigenExpansion

/-! ### 2. Cauchy-Like Matrix Factorization and Positivity -/

section CauchyLikeFactorization

/-- Numerator-form Cauchy-like matrix $M(k, l)$ associated with $\lambda \in \mathbb{R}^n$ and
indices $k, l \in \mathrm{Fin}\, n$, having $(i, j)$-entry
$(\sigma_{n-1-k}^{(i)} \sigma_{n-1-l}^{(j)} + \sigma_{n-1-k}^{(j)} \sigma_{n-1-l}^{(i)}) /
(\lambda_i + \lambda_j)$. -/
def cauchyLikeNumMat {n : ℕ} (lam : Fin n → ℝ) (k l : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.esymmCauchyLikeNum lam (n - 1 - k.1) (n - 1 - l.1)

/-- Definitional expansion of `cauchyLikeNumMat`. -/
theorem cauchyLikeNumMat_def {n : ℕ} (lam : Fin n → ℝ) (k l : Fin n) :
    cauchyLikeNumMat lam k l =
      Matrix.esymmCauchyLikeNum lam (n - 1 - k.1) (n - 1 - l.1) := rfl

/-- Entrywise evaluation of `cauchyLikeNumMat`. -/
@[simp, grind =]
theorem cauchyLikeNumMat_apply {n : ℕ} (lam : Fin n → ℝ) (k l i j : Fin n) :
    cauchyLikeNumMat lam k l i j =
      (elemSymmOmit lam i (n - 1 - k.1) * elemSymmOmit lam j (n - 1 - l.1) +
        elemSymmOmit lam j (n - 1 - k.1) * elemSymmOmit lam i (n - 1 - l.1)) /
        (lam i + lam j) := rfl

/-- Ratio-form Cauchy-like matrix $C(k, l)$ associated with $\lambda \in \mathbb{R}^n$ and
indices $k, l \in \mathrm{Fin}\, n$. -/
def cauchyLikeMat {n : ℕ} (lam : Fin n → ℝ) (k l : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.esymmCauchyLike lam (n - 1 - k.1) (n - 1 - l.1)

/-- Definitional expansion of `cauchyLikeMat`. -/
theorem cauchyLikeMat_def {n : ℕ} (lam : Fin n → ℝ) (k l : Fin n) :
    cauchyLikeMat lam k l =
      Matrix.esymmCauchyLike lam (n - 1 - k.1) (n - 1 - l.1) := rfl

/-- Elementary symmetric ratio $r_i(k, l) := \sigma_{n-1-k}^{(i)} / \sigma_{n-1-l}^{(i)}$
appearing in the Cauchy-like matrix $C(k, l)$. -/
def ratioElem {n : ℕ} (lam : Fin n → ℝ) (k l : Fin n) (i : Fin n) : ℝ :=
  elemSymmOmit lam i (n - 1 - k.1) / elemSymmOmit lam i (n - 1 - l.1)

/-- Definitional expansion of `ratioElem`. -/
theorem ratioElem_def {n : ℕ} (lam : Fin n → ℝ) (k l : Fin n) (i : Fin n) :
    ratioElem lam k l i =
      elemSymmOmit lam i (n - 1 - k.1) / elemSymmOmit lam i (n - 1 - l.1) := rfl

/-- Entrywise evaluation of `cauchyLikeMat` in terms of `ratioElem`:
$C_{ij} = (r_i(k, l) + r_j(k, l)) / (\lambda_i + \lambda_j)$. -/
@[simp, grind =]
theorem cauchyLikeMat_apply {n : ℕ} (lam : Fin n → ℝ) (k l i j : Fin n) :
    cauchyLikeMat lam k l i j =
      (ratioElem lam k l i + ratioElem lam k l j) / (lam i + lam j) := rfl

/-- Entrywise quadratic-form representation of the rank-1 companion Lyapunov solution: for
$a(s) = \prod_i (s + \lambda_i)$ with $\lambda_i > 0$, $A = \mathrm{companionTop}(n, a)$, and
$q = \sum_i \alpha_i v_i$, the $(k, l)$-entry of the solution $X$ of $X A + A^\top X = -q q^\top$
satisfies $X_{kl} = \frac{1}{2} \alpha^\top M(k, l) \alpha$. -/
theorem lyapunovSolution_rankOne_entry_eq_quadForm {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (α : Fin n → ℝ) (k l : Fin n) :
    let a : ℝ[X] := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
    let A : Matrix (Fin n) (Fin n) ℝ := companionTop n a
    let q : Fin n → ℝ := ∑ i : Fin n, α i • companionEigenvector lam i
    lyapunovSolution A (Matrix.vecMulVec q q) k l =
      (1 / 2) * (α ⬝ᵥ cauchyLikeNumMat lam k l *ᵥ α) := by
  intro a A q
  have hexp := congrFun (congrFun (lyapunovSolution_rankOne_eq_sum_eigenvectors hlam_pos α) k) l
  dsimp only [a, A, q] at hexp ⊢
  rw [hexp]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  let f : Fin n → Fin n → ℝ := fun i j ↦
    ((α i * α j) / (lam i + lam j)) *
      (companionEigenvector lam i k * companionEigenvector lam j l)
  have hcomm : (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ i : Fin n, ∑ j : Fin n, f j i :=
    Finset.sum_comm
  have hquad : α ⬝ᵥ cauchyLikeNumMat lam k l *ᵥ α =
      ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := by
    simp only [dotProduct, Matrix.mulVec, cauchyLikeNumMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [companionEigenvector_apply, companionEigenvector_apply,
      companionEigenvector_apply, companionEigenvector_apply, add_comm (lam j)]
    ring
  have hdouble : 2 * (∑ i : Fin n, ∑ j : Fin n, f i j) = α ⬝ᵥ cauchyLikeNumMat lam k l *ᵥ α := by
    rw [hquad]
    calc
      2 * (∑ i : Fin n, ∑ j : Fin n, f i j)
          = (∑ i : Fin n, ∑ j : Fin n, f i j) + (∑ i : Fin n, ∑ j : Fin n, f i j) := two_mul _
      _ = (∑ i : Fin n, ∑ j : Fin n, f i j) + (∑ i : Fin n, ∑ j : Fin n, f j i) := by
          nth_rw 2 [hcomm]
      _ = ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  change (∑ i : Fin n, ∑ j : Fin n, f i j) = (1 / 2) * (α ⬝ᵥ cauchyLikeNumMat lam k l *ᵥ α)
  linarith

/-- Diagonal congruence factorization $M(k, l) = \Delta C(k, l) \Delta$ for
$\Delta = \mathrm{diag}(\sigma_{n-1-l}^{(0)}, \dots, \sigma_{n-1-l}^{(n-1)})$, together with
strict positivity $\Delta_{ii} > 0$ when $\lambda_i > 0$ for all $i$. -/
theorem cauchyLikeNumMat_eq_diagonal_mul_cauchyLikeMat_mul_diagonal {n : ℕ}
    {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i) (k l : Fin n) :
    let Δ : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun i : Fin n ↦ elemSymmOmit lam i (n - 1 - l.1))
    cauchyLikeNumMat lam k l = Δ * cauchyLikeMat lam k l * Δ ∧ ∀ i : Fin n, 0 < Δ i i := by
  intro Δ
  have hdiag_pos : ∀ i : Fin n, 0 < Δ i i := fun i ↦ by
    dsimp only [Δ]
    rw [Matrix.diagonal_apply_eq]
    exact elemSymmOmit_pos_of_pos hlam_pos i (by omega) (by omega)
  refine ⟨?_, hdiag_pos⟩
  ext i j
  dsimp only [Δ]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, cauchyLikeNumMat_apply, cauchyLikeMat_apply,
    ratioElem_def, ratioElem_def]
  have hdi : elemSymmOmit lam i (n - 1 - l.1) ≠ 0 := by
    simpa [Δ] using (hdiag_pos i).ne'
  have hdj : elemSymmOmit lam j (n - 1 - l.1) ≠ 0 := by
    simpa [Δ] using (hdiag_pos j).ne'
  have hlij : lam i + lam j ≠ 0 := (add_pos (hlam_pos i) (hlam_pos j)).ne'
  field_simp [hdi, hdj, hlij]

/-- Positive semidefiniteness of `cauchyLikeMat lam k l` for any strictly positive injective
tuple `lam : Fin n → ℝ`. -/
theorem posSemidef_cauchyLikeMat {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (k l : Fin n) :
    (cauchyLikeMat lam k l).PosSemidef := by
  rw [cauchyLikeMat_def]
  exact Matrix.posSemidef_esymmCauchyLike hlam_pos hinj (by omega) (by omega)

/-- Positive semidefiniteness of `cauchyLikeNumMat lam k l` for any strictly positive injective
tuple `lam : Fin n → ℝ`. -/
theorem posSemidef_cauchyLikeNumMat {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (k l : Fin n) :
    (cauchyLikeNumMat lam k l).PosSemidef := by
  rw [cauchyLikeNumMat_def]
  exact Matrix.posSemidef_esymmCauchyLikeNum hlam_pos hinj (n - 1 - k.1) (n - 1 - l.1)

/-- Entrywise nonnegativity of the rank-1 companion Lyapunov solution when the polynomial has
strictly increasing positive real roots $0 < \lambda_0 < \dots < \lambda_{n-1}$. -/
theorem entrywiseNonneg_distinct_pos_roots_rankOne {n : ℕ} (lam : Fin n → ℝ)
    (hlam_pos : ∀ i, 0 < lam i) (hmono : StrictMono lam) (q : Fin n → ℝ) :
    let a : ℝ[X] := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
    IsEntrywiseNonneg (lyapunovSolution (companionTop n a) (Matrix.vecMulVec q q)) := by
  intro a
  rw [isEntrywiseNonneg_iff]
  intro k l
  let α : Fin n → ℝ := fun j ↦ (negNodeVandermonde lam *ᵥ q) j / nodeDiffProd lam j
  have hq : q = ∑ j : Fin n, α j • companionEigenvector lam j :=
    eq_sum_smul_companionEigenvector hmono.injective q
  have hentry := lyapunovSolution_rankOne_entry_eq_quadForm hlam_pos α k l
  dsimp only at hentry
  rw [← hq] at hentry
  rw [hentry]
  have hpsd := (posSemidef_cauchyLikeNumMat hlam_pos hmono.injective k l).dotProduct_mulVec_nonneg α
  rw [star_trivial] at hpsd
  positivity

end CauchyLikeFactorization

/-! ### 3. Main Theorem and Concrete Non-Vacuity Witness -/

section MainResult

/-- **Main Theorem**: if $a \in \mathbb{R}[X]$ is a monic Hurwitz polynomial of degree $n$,
$Q \in \mathbb{R}^{n \times n}$ is positive semidefinite, and the companion matrix
$A = \mathrm{companionTop}(n, a)$ has only real eigenvalues, then the unique solution $X$ of the
continuous-time Lyapunov equation $X A + A^\top X = -Q$ is entrywise nonnegative. -/
theorem theorem_one {n : ℕ} {a : ℝ[X]} (ha_monic : a.Monic) (ha_deg : a.natDegree = n)
    (ha_hurwitz : IsHurwitzPoly a) {Q X : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hreal : HasOnlyRealEigenvalues (companionTop n a))
    (hX : X * companionTop n a + (companionTop n a)ᵀ * X = -Q) :
    IsEntrywiseNonneg X := by
  have ha_real : HasOnlyRealRoots a :=
    (hasOnlyRealEigenvalues_companionTop_iff ha_monic ha_deg).mp hreal
  exact entrywiseNonneg_of_distinct_pos_roots_rankOne
    entrywiseNonneg_distinct_pos_roots_rankOne ha_monic ha_deg ha_hurwitz ha_real hQ hX

/-- Operator-form corollary of `theorem_one`: for a monic Hurwitz polynomial $a$ of degree $n$
whose companion matrix has only real eigenvalues and any positive semidefinite $Q$,
`lyapunovSolution (companionTop n a) Q` is entrywise nonnegative. -/
theorem theorem_one_lyapunovSolution {n : ℕ} {a : ℝ[X]} (ha_monic : a.Monic)
    (ha_deg : a.natDegree = n) (ha_hurwitz : IsHurwitzPoly a)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hreal : HasOnlyRealEigenvalues (companionTop n a)) :
    IsEntrywiseNonneg (lyapunovSolution (companionTop n a) Q) := by
  have hA : (companionTop n a).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha_monic ha_deg).mpr ha_hurwitz
  exact theorem_one ha_monic ha_deg ha_hurwitz hQ hreal
    (mul_lyapunovSolution_add hA Q)

/-- Polynomial-root formulation of `theorem_one`: if $a \in \mathbb{R}[X]$ is a monic Hurwitz
polynomial of degree $n$ having only real roots and $Q \succeq 0$, then the solution $X$ of
$X\,\mathrm{companionTop}(n, a) + \mathrm{companionTop}(n, a)^\top X = -Q$ is entrywise
nonnegative. -/
theorem theorem_one_of_real_roots {n : ℕ} {a : ℝ[X]} (ha_monic : a.Monic)
    (ha_deg : a.natDegree = n) (ha_hurwitz : IsHurwitzPoly a)
    (hreal : HasOnlyRealRoots a) {Q X : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef)
    (hX : X * companionTop n a + (companionTop n a)ᵀ * X = -Q) :
    IsEntrywiseNonneg X :=
  theorem_one ha_monic ha_deg ha_hurwitz hQ
    ((hasOnlyRealEigenvalues_companionTop_iff ha_monic ha_deg).mpr hreal) hX

private lemma posSemidef_vecMulVec_self {n : ℕ} (q : Fin n → ℝ) :
    (Matrix.vecMulVec q q).PosSemidef := by
  have hherm : (Matrix.vecMulVec q q).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  rw [star_trivial]
  have hquad : v ⬝ᵥ (Matrix.vecMulVec q q *ᵥ v) = (∑ i : Fin n, q i * v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact sq_nonneg _

/-- Concrete `Fin 2` non-vacuity witness for `theorem_one`: for $a(X) = (X + 1)(X + 2)$ and
$Q = e_0 e_0^\top$ ($e_0 = (1, 0)^\top$), $a$ is monic Hurwitz of degree $2$ with real roots
$-1, -2$, $Q \succeq 0$, and the unique solution
$X = \begin{pmatrix} 11/12 & 1/4 \\ 1/4 & 1/12 \end{pmatrix}$ of $X A + A^\top X = -Q$ has
strictly positive entries. -/
theorem theorem_one_finTwo_witness :
    let a : ℝ[X] := (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2)
    let q : Fin 2 → ℝ := ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec q q
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 11 / 12 | 0, 1 => 1 / 4 | 1, 0 => 1 / 4 | 1, 1 => 1 / 12
    Nontrivial (Fin 2) ∧ a.Monic ∧ a.natDegree = 2 ∧ IsHurwitzPoly a ∧
      HasOnlyRealEigenvalues (companionTop 2 a) ∧ Q.PosSemidef ∧
      X₀ * companionTop 2 a + (companionTop 2 a)ᵀ * X₀ = -Q ∧
      lyapunovSolution (companionTop 2 a) Q = X₀ ∧
      IsEntrywiseNonneg X₀ ∧ ∀ i j : Fin 2, 0 < X₀ i j := by
  intro a q Q X₀
  have ha_monic : a.Monic :=
    (Polynomial.monic_X_add_C 1).mul (Polynomial.monic_X_add_C 2)
  have ha_deg : a.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C 1).ne_zero
      (Polynomial.monic_X_add_C 2).ne_zero,
      Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]
  have ha_roots : ∀ z : ℂ, Polynomial.aeval z a = 0 → z = -1 ∨ z = -2 := by
    intro z hz
    simp only [a, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · left
      have h1' : z + 1 = 0 := by simpa using h1
      exact eq_neg_of_add_eq_zero_left h1'
    · right
      have h2' : z + 2 = 0 := by simpa using h2
      exact eq_neg_of_add_eq_zero_left h2'
  have ha_hurw : IsHurwitzPoly a := by
    rw [isHurwitzPoly_iff]
    intro z hz
    rcases ha_roots z hz with rfl | rfl <;> norm_num
  have ha_real_roots : HasOnlyRealRoots a := by
    rw [hasOnlyRealRoots_iff]
    intro z hz
    rcases ha_roots z hz with rfl | rfl <;> simp
  have ha_real : HasOnlyRealEigenvalues (companionTop 2 a) :=
    (hasOnlyRealEigenvalues_companionTop_iff ha_monic ha_deg).mpr ha_real_roots
  have hQ : Q.PosSemidef := posSemidef_vecMulVec_self q
  have ha_expand : a = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2 := by
    dsimp only [a]
    have h1 : Polynomial.C (1 : ℝ) = 1 := map_one _
    have h3 : Polynomial.C (3 : ℝ) = 1 + Polynomial.C 2 := by
      rw [← map_one Polynomial.C, ← map_add]; norm_num
    rw [h1, h3]
    ring
  have ha0 : a.coeff 0 = 2 := by simp [ha_expand]
  have ha1 : a.coeff 1 = 3 := by simp [ha_expand]
  have hX_eq : X₀ * companionTop 2 a + (companionTop 2 a)ᵀ * X₀ = -Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, Q, q, companionTop_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, ha0, ha1] <;>
      norm_num
  have hA : (companionTop 2 a).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha_monic ha_deg).mpr ha_hurw
  have hsol : lyapunovSolution (companionTop 2 a) Q = X₀ :=
    lyapunovSolution_eq_of_eq hA hX_eq
  have hnonneg : IsEntrywiseNonneg X₀ :=
    theorem_one ha_monic ha_deg ha_hurw hQ ha_real hX_eq
  have hpos : ∀ i j : Fin 2, 0 < X₀ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X₀]
  exact ⟨inferInstance, ha_monic, ha_deg, ha_hurw, ha_real, hQ, hX_eq, hsol, hnonneg, hpos⟩

end MainResult

end Papers.arxiv_2606_16492
