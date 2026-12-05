module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Mendes Araújo, Faustino Maciala, Pedro
   Patrício, "Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs",
   arXiv:2603.15543v1, https://arxiv.org/abs/2603.15543v1, DOI:
   https://doi.org/10.1515/ms-2025-1060. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.PolynomialIndex
public import Papers.arxiv_2603_15543.AdjacencyMatrix

/-!
# Drazin Index and Explicit Drazin Inverse of Oriented Dutch Windmill Digraphs

This module establishes the Drazin index, non-group-invertibility, closed-form Drazin inverse,
exact support and walk characterization, similarity / isomorphism transport, sharpness and
concrete witnesses, and formal refutation of the Section 1 typographical Drazin equation
$X A X = A$ for the real adjacency matrix $M$ of the oriented Dutch windmill digraph
`Papers.arxiv_2603_15543.orientedDutchWindmill m n`, formalizing Section 1 (`line 297`),
Section 2 (`lines 361--363`), Section 3.1 (`lines 599--619`), and Section 3.2 (`lines 620--695`)
of C. Mendes Araújo, Faustino Maciala, and Pedro Patrício, *Drazin inverses and walk structure of
oriented Dutch windmill graphs*, `arXiv:2603.15543v1`
(`Oriented_Duch_Windmill.tex`).

## Main declarations

- **Annihilating polynomials, minimal polynomial & Drazin index (Sec. 3.1)**:
  `Papers.arxiv_2603_15543.aeval_annihilatingPoly_adjMatrix`,
  `Papers.arxiv_2603_15543.aeval_pow_sub_one_ne_zero`,
  `Papers.arxiv_2603_15543.aeval_sub_two_mul_ne_zero`,
  `Papers.arxiv_2603_15543.aeval_pow_sub_C_ne_zero`,
  `Papers.arxiv_2603_15543.rootMultiplicity_zero_minpoly_adjMatrix`,
  `Papers.arxiv_2603_15543.exists_minpoly_adjMatrix_eq_X_pow_mul`,
  `Papers.arxiv_2603_15543.drazinIndex_adjMatrix`,
  `Papers.arxiv_2603_15543.not_isGroupInvertible_adjMatrix`.
- **Explicit Drazin inverse & walk / support characterization (Sec. 3.2)**:
  `Papers.arxiv_2603_15543.adjMatrix_pow_sub_one_eq_pow_mul_smul`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_of_exists_arrowWalk`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_eq_ite`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_eq_inv_of_ne_zero`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_ne_zero_iff_exists_arrowWalk`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_ne_zero_iff_existsUnique_arrowWalk`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_ne_zero_iff`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_apply_ne_zero_iff_four_cases`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_spec`.
- **Isomorphic realization & matrix similarity transport (Sec. 2)**:
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.minpoly_adjMatrix`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.rootMultiplicity_zero_minpoly_adjMatrix`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.drazinIndex_adjMatrix`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.not_isGroupInvertible_adjMatrix`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.drazinInverse_adjMatrix`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.drazinInverse_apply_ne_zero_iff_arrowWalk`,
  `Papers.arxiv_2603_15543.minpoly_conj_adjMatrix`,
  `Papers.arxiv_2603_15543.drazinIndex_conj_adjMatrix`,
  `Papers.arxiv_2603_15543.not_isGroupInvertible_conj_adjMatrix`,
  `Papers.arxiv_2603_15543.drazinInverse_conj_adjMatrix`.
- **Sharpness, concrete witnesses & Section 1 typographical-equation disproofs (`line 297`)**:
  `Papers.arxiv_2603_15543.drazinIndex_adjMatrix_one`,
  `Papers.arxiv_2603_15543.isGroupInvertible_adjMatrix_one`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_one`,
  `Papers.arxiv_2603_15543.drazinIndex_adjMatrix_zero`,
  `Papers.arxiv_2603_15543.drazinInverse_adjMatrix_zero`,
  `Papers.arxiv_2603_15543.drazinIndex_adjMatrix_two_two`,
  `Papers.arxiv_2603_15543.isGroupInvertible_adjMatrix_two_two`,
  `Papers.arxiv_2603_15543.windmillTwoThree_drazin_witness`,
  `Papers.arxiv_2603_15543.windmillFourThree_drazin_witness`,
  `Papers.arxiv_2603_15543.not_exists_drazin_typo_eq_self`,
  `Papers.arxiv_2603_15543.drazinInverse_not_satisfies_typo_eq_self`,
  `Papers.arxiv_2603_15543.not_unique_drazin_typo_eq_self_two_by_two`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 1 (`line 297`): typographical-equation disproofs (`not_exists_drazin_typo_eq_self`,
    `drazinInverse_not_satisfies_typo_eq_self`, `not_unique_drazin_typo_eq_self_two_by_two`).
  - Section 2 (`lines 361--363`): similarity and isomorphism invariance
    (`IsOrientedDutchWindmill.{minpoly_adjMatrix,rootMultiplicity_zero_minpoly_adjMatrix,`
    `drazinIndex_adjMatrix,not_isGroupInvertible_adjMatrix,drazinInverse_adjMatrix,`
    `drazinInverse_apply_ne_zero_iff_arrowWalk}`, `minpoly_conj_adjMatrix`,
    `drazinIndex_conj_adjMatrix`, `not_isGroupInvertible_conj_adjMatrix`,
    `drazinInverse_conj_adjMatrix`).
  - Section 3.1 (`lines 599--619`): minimal polynomial and Drazin index
    (`aeval_annihilatingPoly_adjMatrix`, `aeval_pow_sub_one_ne_zero`,
    `aeval_sub_two_mul_ne_zero`, `aeval_pow_sub_C_ne_zero`,
    `rootMultiplicity_zero_minpoly_adjMatrix`, `exists_minpoly_adjMatrix_eq_X_pow_mul`,
    `drazinIndex_adjMatrix`, `not_isGroupInvertible_adjMatrix`).
  - Section 3.2 (`lines 620--695`): explicit Drazin inverse $M^D = \frac{1}{m} M^{n-1}$ and
    support characterization (`adjMatrix_pow_sub_one_eq_pow_mul_smul`,
    `drazinInverse_adjMatrix`, `drazinInverse_adjMatrix_apply_of_exists_arrowWalk`,
    `drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk`, `drazinInverse_adjMatrix_apply_eq_ite`,
    `drazinInverse_adjMatrix_apply_eq_inv_of_ne_zero`,
    `drazinInverse_adjMatrix_apply_ne_zero_iff_exists_arrowWalk`,
    `drazinInverse_adjMatrix_apply_ne_zero_iff_existsUnique_arrowWalk`,
    `drazinInverse_adjMatrix_apply_ne_zero_iff`,
    `drazinInverse_adjMatrix_apply_ne_zero_iff_four_cases`, `drazinInverse_adjMatrix_spec`).

## Formalization notes

- **Section 1 (`Oriented_Duch_Windmill.tex`, `line 297`,
  `arXiv:2603.15543v1`) — Repairable typographical equation in the Drazin inverse definition**:
  The source text defines the Drazin inverse $A^D$ of an $n \times n$ real matrix $A$ as "the
  unique solution to the equations $A^{k+1}X = A^k$, $XAX = A$, and $AX = XA$, for some
  non-negative integer $k$." The second equation $XAX = A$ is a typographical error for the
  standard Drazin equation $XAX = X$ (`IsDrazinInverseOf`). Under the literal equation $XAX = A$:
  1. Uniqueness fails even for $2 \times 2$ nilpotent matrices: for
     $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$, both $X = I_2$ and
     $X = -I_2$ satisfy $A^3 X = A^2$, $XAX = A$, and $AX = XA$, whereas $A^D = 0$ satisfies
     $A^D A A^D = 0 \neq A$ (`Papers.arxiv_2603_15543.not_unique_drazin_typo_eq_self_two_by_two`).
  2. For every oriented Dutch windmill graph $D_n^m$ with $m \ge 2$ and $n \ge 3$, no matrix $X$
     satisfies $M^{k+1}X = M^k$, $XMX = M$, and $MX = XM$ for any $k \ge 0$
     (`Papers.arxiv_2603_15543.not_exists_drazin_typo_eq_self`), and the true Drazin inverse
     $M^D = \frac{1}{m} M^{n-1}$ satisfies `IsDrazinInverseOf M M^D (n - 1)` while failing
     $M^D M M^D = M$ (`Papers.arxiv_2603_15543.drazinInverse_not_satisfies_typo_eq_self`).
  Replacing $XAX = A$ by $XAX = X$ restores uniqueness and all theorems of Sections 3.1--3.2.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function Polynomial
open scoped Matrix

/-! ### Section 3.1: Annihilating Polynomials, Minimal Polynomial, and Drazin Index -/

section DrazinIndex

private lemma divX_X_pow_sub_C {m n : ℕ} (hn : 3 ≤ n) :
    (Polynomial.X ^ n - Polynomial.C (m : ℝ)).divX = Polynomial.X ^ (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  change Polynomial.divX_hom (Polynomial.X ^ n - Polynomial.C (m : ℝ)) = Polynomial.X ^ (n - 1)
  rw [map_sub, Polynomial.divX_hom_toFun, Polynomial.divX_hom_toFun,
    Polynomial.divX_X_pow, Polynomial.divX_C]
  simp only [hn0, ↓reduceIte, sub_zero]

private lemma coeff_zero_X_pow_sub_C {m n : ℕ} (hn : 3 ≤ n) :
    (Polynomial.X ^ n - Polynomial.C (m : ℝ)).coeff 0 = -(m : ℝ) := by
  have hn0 : (0 : ℕ) ≠ n := by omega
  simp [Polynomial.coeff_X_pow, hn0]

private lemma isUnit_coeff_zero_X_pow_sub_C {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    IsUnit ((Polynomial.X ^ n - Polynomial.C (m : ℝ)).coeff 0) := by
  rw [coeff_zero_X_pow_sub_C hn]
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).isUnit

private lemma neg_inv_unit_coeff_zero {m n : ℕ} (hn : 3 ≤ n)
    (hg0 : IsUnit ((Polynomial.X ^ n - Polynomial.C (m : ℝ)).coeff 0)) :
    -(↑hg0.unit⁻¹ : ℝ) = (m : ℝ)⁻¹ := by
  have hspec : (hg0.unit : ℝ) = -(m : ℝ) := hg0.unit_spec.trans (coeff_zero_X_pow_sub_C hn)
  have hinv : (↑hg0.unit⁻¹ : ℝ) = -(m : ℝ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, hspec, inv_neg]
  rw [hinv, neg_neg]

/-- For `3 ≤ n`, the polynomial $X^{n - 1}(X^n - m)$ annihilates the real adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
theorem aeval_annihilatingPoly_adjMatrix (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    Polynomial.aeval ((orientedDutchWindmill m n).adjMatrix ℝ)
        (Polynomial.X ^ (n - 1) * (Polynomial.X ^ n - Polynomial.C (m : ℝ))) = 0 := by
  set M := (orientedDutchWindmill m n).adjMatrix ℝ
  have hsum : (n - 1) + n = 2 * n - 1 := by omega
  simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]
  rw [mul_sub, ← pow_add, hsum, mul_smul_comm, mul_one, adjMatrix_pow_two_mul_sub_one m hn,
    sub_self]

/-- For `1 ≤ m` and `3 ≤ n`, the polynomial $X^{n - 1}$ does not annihilate the real adjacency
matrix of `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
theorem aeval_pow_sub_one_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    Polynomial.aeval ((orientedDutchWindmill m n).adjMatrix ℝ)
        (Polynomial.X ^ (n - 1) : ℝ[X]) ≠ 0 := by
  simpa only [map_pow, Polynomial.aeval_X] using adjMatrix_pow_sub_one_ne_zero hm hn

/-- For `2 ≤ m` and `3 ≤ n`, the shifted polynomial $X^{n - 2}(X^n - m)$ does not annihilate the
real adjacency matrix of `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
theorem aeval_sub_two_mul_ne_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    Polynomial.aeval ((orientedDutchWindmill m n).adjMatrix ℝ)
        (Polynomial.X ^ (n - 2) * (Polynomial.X ^ n - Polynomial.C (m : ℝ))) ≠ 0 := by
  have hsum : (n - 2) + n = 2 * n - 2 := by omega
  simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]
  rw [mul_sub, ← pow_add, hsum, mul_smul_comm, mul_one, sub_ne_zero]
  exact adjMatrix_pow_two_mul_sub_two_ne_smul hm hn

/-- For `2 ≤ m` and `3 ≤ n`, the polynomial $X^n - m$ does not annihilate the real adjacency
matrix of `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
theorem aeval_pow_sub_C_ne_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    Polynomial.aeval ((orientedDutchWindmill m n).adjMatrix ℝ)
        (Polynomial.X ^ n - Polynomial.C (m : ℝ)) ≠ 0 := by
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, sub_ne_zero]
  exact adjMatrix_pow_ne_smul_one hm hn

/-- For `2 ≤ m` and `3 ≤ n`, the multiplicity of $0$ as a root of the minimal polynomial of the
real adjacency matrix of `Papers.arxiv_2603_15543.orientedDutchWindmill m n` is `n - 1`. -/
theorem rootMultiplicity_zero_minpoly_adjMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (minpoly ℝ ((orientedDutchWindmill m n).adjMatrix ℝ)).rootMultiplicity 0 = n - 1 := by
  refine (Matrix.isIntegral _).rootMultiplicity_minpoly_eq_of_aeval_X_pow_mul
    (k := n - 1) (f := Polynomial.X ^ n - Polynomial.C (m : ℝ)) ?_
    (aeval_annihilatingPoly_adjMatrix m hn) (Or.inr ?_)
  · rw [coeff_zero_X_pow_sub_C hn]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  · rw [show (n - 1) - 1 = n - 2 by omega]
    exact aeval_sub_two_mul_ne_zero hm hn

/-- For `2 ≤ m` and `3 ≤ n`, the minimal polynomial of `(orientedDutchWindmill m n).adjMatrix ℝ`
factors as $X^{n - 1} h$ with $h(0) \neq 0$ and `IsCoprime X h`. -/
theorem exists_minpoly_adjMatrix_eq_X_pow_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ∃ h : ℝ[X],
      minpoly ℝ ((orientedDutchWindmill m n).adjMatrix ℝ) = Polynomial.X ^ (n - 1) * h ∧
        h.coeff 0 ≠ 0 ∧ IsCoprime Polynomial.X h := by
  set M := (orientedDutchWindmill m n).adjMatrix ℝ
  set h := minpoly ℝ M /ₘ (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (n - 1)
  have hr : (minpoly ℝ M).rootMultiplicity 0 = n - 1 :=
    rootMultiplicity_zero_minpoly_adjMatrix hm hn
  have hfac : minpoly ℝ M = Polynomial.X ^ (n - 1) * h := by
    have hpow := Polynomial.pow_mul_divByMonic_rootMultiplicity_eq (minpoly ℝ M) 0
    rw [hr] at hpow
    have hX : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (n - 1) = Polynomial.X ^ (n - 1) := by
      rw [Polynomial.C_0, sub_zero]
    conv_rhs => rw [← hX]
    exact hpow.symm
  have hh0 : h.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hne := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero (0 : ℝ)
      (minpoly.ne_zero (Matrix.isIntegral M))
    rwa [hr] at hne
  have hcop : IsCoprime (Polynomial.X : ℝ[X]) h := by
    refine ⟨-(Polynomial.C (h.coeff 0)⁻¹ * h.divX), Polynomial.C (h.coeff 0)⁻¹, ?_⟩
    have hsub : h - Polynomial.X * h.divX = Polynomial.C (h.coeff 0) :=
      sub_eq_of_eq_add' (Polynomial.X_mul_divX_add h).symm
    calc -(Polynomial.C (h.coeff 0)⁻¹ * h.divX) * Polynomial.X + Polynomial.C (h.coeff 0)⁻¹ * h
        = Polynomial.C (h.coeff 0)⁻¹ * (h - Polynomial.X * h.divX) := by ring
      _ = Polynomial.C (h.coeff 0)⁻¹ * Polynomial.C (h.coeff 0) := by rw [hsub]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hh0, map_one]
  exact ⟨h, hfac, hh0, hcop⟩

/-- For `2 ≤ m` and `3 ≤ n`, the Drazin index of `(orientedDutchWindmill m n).adjMatrix ℝ` is
`n - 1`. -/
theorem drazinIndex_adjMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    drazinIndex ((orientedDutchWindmill m n).adjMatrix ℝ) = n - 1 :=
  (Matrix.drazinIndex_eq_rootMultiplicity_minpoly _).trans
    (rootMultiplicity_zero_minpoly_adjMatrix hm hn)

/-- For `2 ≤ m` and `3 ≤ n`, `(orientedDutchWindmill m n).adjMatrix ℝ` is not group
invertible. -/
theorem not_isGroupInvertible_adjMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ¬ IsGroupInvertible ((orientedDutchWindmill m n).adjMatrix ℝ) := by
  intro hg
  have hle := (Matrix.isDrazinInvertible _).isGroupInvertible_iff_drazinIndex_le_one.mp hg
  rw [drazinIndex_adjMatrix hm hn] at hle
  omega

end DrazinIndex

/-! ### Section 3.2: Explicit Drazin Inverse and Walk / Support Characterization -/

section DrazinInverseFormula

/-- Stabilization equation `M ^ (n - 1) = M ^ n * ((m : ℝ)⁻¹ • M ^ (n - 1))` for `1 ≤ m` and
`3 ≤ n`. -/
theorem adjMatrix_pow_sub_one_eq_pow_mul_smul {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) =
      (orientedDutchWindmill m n).adjMatrix ℝ ^ n *
        ((m : ℝ)⁻¹ • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1)) := by
  have hg0 := isUnit_coeff_zero_X_pow_sub_C hm hn
  have heq := pow_eq_pow_succ_mul_of_aeval_X_pow_mul_eq_zero hg0
    (aeval_annihilatingPoly_adjMatrix m hn)
  rw [show (n - 1) + 1 = n by omega, neg_inv_unit_coeff_zero hn hg0,
    divX_X_pow_sub_C hn, map_pow, Polynomial.aeval_X] at heq
  exact heq

/-- For `2 ≤ m` and `3 ≤ n`, the Drazin inverse of the real adjacency matrix `M` of
`Papers.arxiv_2603_15543.orientedDutchWindmill m n` equals `(m : ℝ)⁻¹ • M ^ (n - 1)`. -/
theorem drazinInverse_adjMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) =
      (m : ℝ)⁻¹ • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) := by
  set M := (orientedDutchWindmill m n).adjMatrix ℝ
  have hm1 : 1 ≤ m := by omega
  have hg0 := isUnit_coeff_zero_X_pow_sub_C hm1 hn
  have hd := drazinInverse_eq_of_aeval_X_pow_mul_eq_zero hg0
    (aeval_annihilatingPoly_adjMatrix m hn)
  rw [show (n - 1) + 1 = n by omega, neg_inv_unit_coeff_zero hn hg0,
    divX_X_pow_sub_C hn, map_pow, Polynomial.aeval_X] at hd
  have hexp : (n - 1) + (n - 1) * n = n ^ 2 - 1 := by
    zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]
    ring
  have hcoef : (m : ℝ)⁻¹ ^ n * (m : ℝ) ^ (n - 1) = (m : ℝ)⁻¹ := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n - 1) + 1 = n := by omega
    conv_lhs => lhs; rw [← hn1, pow_succ]
    rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hmR, one_pow, one_mul]
  calc drazinInverse M = M ^ (n - 1) * ((m : ℝ)⁻¹ • M ^ (n - 1)) ^ n := hd
    _ = ((m : ℝ)⁻¹ ^ n) • (M ^ (n - 1) * (M ^ (n - 1)) ^ n) := by
      rw [smul_pow, mul_smul_comm]
    _ = ((m : ℝ)⁻¹ ^ n) • M ^ (n ^ 2 - 1) := by rw [← pow_mul, ← pow_add, hexp]
    _ = ((m : ℝ)⁻¹ ^ n) • ((m : ℝ) ^ (n - 1) • M ^ (n - 1)) := by
      rw [adjMatrix_pow_sq_sub_one m hn]
    _ = (m : ℝ)⁻¹ • M ^ (n - 1) := by rw [smul_smul, hcoef]

/-- Any pair `(i, j)` joined by a walk of length `n - 1` has entry `(m : ℝ)⁻¹` in
`drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)`. -/
theorem drazinInverse_adjMatrix_apply_of_exists_arrowWalk {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j = (m : ℝ)⁻¹ := by
  have huniq : ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 :=
    existsUnique_arrowWalk_length_sub_one_of_exists hn h
  have hpow : ((orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1)) i j = 1 :=
    ((orientedDutchWindmill m n).adjMatrix_pow_apply_eq_one_iff_existsUnique_arrowWalk
      ℝ (n - 1) i j).mpr huniq
  rw [drazinInverse_adjMatrix hm hn, Matrix.smul_apply, smul_eq_mul, hpow, mul_one]

/-- Any pair `(i, j)` with no walk of length `n - 1` has entry `0` in
`drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)`. -/
theorem drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk {m n : ℕ} (hm : 2 ≤ m)
    (hn : 3 ≤ n) {i j : Fin (m * (n - 1) + 1)}
    (h : ¬ ∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j = 0 := by
  have hpow : ((orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1)) i j = 0 :=
    not_not.mp <| mt ((orientedDutchWindmill m n).adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk
      ℝ (n - 1) i j).mp h
  rw [drazinInverse_adjMatrix hm hn, Matrix.smul_apply, smul_eq_mul, hpow, mul_zero]

/-- Explicit entrywise formula for `drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)`:
entry `(i, j)` equals `(m : ℝ)⁻¹` if there is a directed walk of length `n - 1` from `i` to `j`,
and `0` otherwise. -/
theorem drazinInverse_adjMatrix_apply_eq_ite {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1))
    [Decidable (∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j,
      p.length = n - 1)] :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j =
      if ∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 then
        (m : ℝ)⁻¹
      else 0 := by
  split_ifs with hex
  · exact drazinInverse_adjMatrix_apply_of_exists_arrowWalk hm hn hex
  · exact drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk hm hn hex

/-- Every nonzero entry of `drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)` equals
`(m : ℝ)⁻¹`. -/
theorem drazinInverse_adjMatrix_apply_eq_inv_of_ne_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {i j : Fin (m * (n - 1) + 1)}
    (hne : drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j = (m : ℝ)⁻¹ := by
  by_cases hex : ∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1
  · exact drazinInverse_adjMatrix_apply_of_exists_arrowWalk hm hn hex
  · exact absurd (drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk hm hn hex) hne

/-- Entry `(i, j)` of `drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)` is nonzero iff
there exists a directed walk of length `n - 1` from `i` to `j`. -/
theorem drazinInverse_adjMatrix_apply_ne_zero_iff_exists_arrowWalk {m n : ℕ} (hm : 2 ≤ m)
    (hn : 3 ≤ n) (i j : Fin (m * (n - 1) + 1)) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0 ↔
      ∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 := by
  rw [drazinInverse_adjMatrix hm hn, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff,
    and_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  exact (orientedDutchWindmill m n).adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℝ (n - 1) i j

/-- Entry `(i, j)` of `drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)` is nonzero iff
there exists a unique directed walk of length `n - 1` from `i` to `j`. -/
theorem drazinInverse_adjMatrix_apply_ne_zero_iff_existsUnique_arrowWalk {m n : ℕ} (hm : 2 ≤ m)
    (hn : 3 ≤ n) (i j : Fin (m * (n - 1) + 1)) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0 ↔
      ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 :=
  (drazinInverse_adjMatrix_apply_ne_zero_iff_exists_arrowWalk hm hn i j).trans
    ⟨existsUnique_arrowWalk_length_sub_one_of_exists hn, fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩⟩

/-- Canonical coordinate characterization of the nonzero entries of
`drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)`. -/
theorem drazinInverse_adjMatrix_apply_ne_zero_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0 ↔
      (i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n (by omega) k) ∨
        (j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n (by omega) k) ∨
        (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
          i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
            j₁.1 = j₂.1 + 1) :=
  (drazinInverse_adjMatrix_apply_ne_zero_iff_exists_arrowWalk hm hn i j).trans
    (exists_arrowWalk_length_sub_one_iff hn i j)

/-- Exact four-case 1-based characterization of the nonzero entries of
`drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)`. -/
theorem drazinInverse_adjMatrix_apply_ne_zero_iff_four_cases {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0 ↔
      (i.1 + 1 = 1 ∧ ∃ k : Fin m, j.1 + 1 = k.1 * (n - 1) + n) ∨
        (j.1 + 1 = 1 ∧ ∃ k : Fin m, i.1 + 1 = k.1 * (n - 1) + 2) ∨
        (∃ k : Fin m, ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
          i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = i.1) ∨
        (∃ k r : Fin m, k ≠ r ∧ ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
          i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = r.1 * (n - 1) + (ℓ - 1)) :=
  (drazinInverse_adjMatrix_apply_ne_zero_iff_exists_arrowWalk hm hn i j).trans
    (exists_arrowWalk_length_sub_one_four_cases_iff hn i j)

/-- Complete specification of the Drazin inverse of `M = (orientedDutchWindmill m n).adjMatrix ℝ`
(`2 ≤ m`, `3 ≤ n`): closed-form formula `M^D = (m : ℝ)⁻¹ • M ^ (n - 1)`, exact nonzero entry
value `(m : ℝ)⁻¹`, four-case 1-based support, and unique length-`(n - 1)` walk correspondence. -/
theorem drazinInverse_adjMatrix_spec {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) =
        (m : ℝ)⁻¹ • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) ∧
      (∀ i j, drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0 →
        drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j = (m : ℝ)⁻¹) ∧
      (∀ i j, drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0 ↔
        (i.1 + 1 = 1 ∧ ∃ k : Fin m, j.1 + 1 = k.1 * (n - 1) + n) ∨
          (j.1 + 1 = 1 ∧ ∃ k : Fin m, i.1 + 1 = k.1 * (n - 1) + 2) ∨
          (∃ k : Fin m, ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
            i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = i.1) ∨
          (∃ k r : Fin m, k ≠ r ∧ ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
            i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = r.1 * (n - 1) + (ℓ - 1))) ∧
      (∀ i j, drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j ≠ 0 ↔
        ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) :=
  ⟨drazinInverse_adjMatrix hm hn,
    fun _ _ hne ↦ drazinInverse_adjMatrix_apply_eq_inv_of_ne_zero hm hn hne,
    drazinInverse_adjMatrix_apply_ne_zero_iff_four_cases hm hn,
    drazinInverse_adjMatrix_apply_ne_zero_iff_existsUnique_arrowWalk hm hn⟩

end DrazinInverseFormula

/-! ### Section 2: Isomorphic Realization and Matrix Similarity Transport -/

section SimilarityAndIsomorphism

/-- The real adjacency matrix of any finite isomorphic realization of $D_n^m$ has the same
minimal polynomial as the canonical model. -/
theorem IsOrientedDutchWindmill.minpoly_adjMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n) :
    minpoly ℝ (E.adjMatrix ℝ) = minpoly ℝ ((orientedDutchWindmill m n).adjMatrix ℝ) := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  rw [← φ.reindex_adjMatrix ℝ, Matrix.minpoly_reindex]

/-- Multiplicity of $0$ as a root of the minimal polynomial of `E.adjMatrix ℝ` for any finite
isomorphic realization of $D_n^m$ (`2 ≤ m`, `3 ≤ n`). -/
theorem IsOrientedDutchWindmill.rootMultiplicity_zero_minpoly_adjMatrix
    {W : Type*} [Fintype W] [DecidableEq W] {E : Digraph W} {m n : ℕ}
    (h : IsOrientedDutchWindmill E m n) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (minpoly ℝ (E.adjMatrix ℝ)).rootMultiplicity 0 = n - 1 := by
  rw [h.minpoly_adjMatrix, Papers.arxiv_2603_15543.rootMultiplicity_zero_minpoly_adjMatrix hm hn]

/-- Drazin index `n - 1` for the real adjacency matrix of any finite isomorphic realization of
$D_n^m$ (`2 ≤ m`, `3 ≤ n`). -/
theorem IsOrientedDutchWindmill.drazinIndex_adjMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    drazinIndex (E.adjMatrix ℝ) = n - 1 := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  rw [← φ.reindex_adjMatrix ℝ, Matrix.drazinIndex_reindex,
    Papers.arxiv_2603_15543.drazinIndex_adjMatrix hm hn]

/-- For `2 ≤ m` and `3 ≤ n`, the real adjacency matrix of any finite isomorphic realization of
$D_n^m$ is not group invertible. -/
theorem IsOrientedDutchWindmill.not_isGroupInvertible_adjMatrix
    {W : Type*} [Fintype W] [DecidableEq W] {E : Digraph W} {m n : ℕ}
    (h : IsOrientedDutchWindmill E m n) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ¬ IsGroupInvertible (E.adjMatrix ℝ) := by
  intro hg
  have hle := (Matrix.isDrazinInvertible _).isGroupInvertible_iff_drazinIndex_le_one.mp hg
  rw [h.drazinIndex_adjMatrix hm hn] at hle
  omega

/-- Closed-form Drazin inverse `(m : ℝ)⁻¹ • E.adjMatrix ℝ ^ (n - 1)` for any finite isomorphic
realization of $D_n^m$ (`2 ≤ m`, `3 ≤ n`). -/
theorem IsOrientedDutchWindmill.drazinInverse_adjMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    drazinInverse (E.adjMatrix ℝ) = (m : ℝ)⁻¹ • E.adjMatrix ℝ ^ (n - 1) := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  let e : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ ≃ₐ[ℝ] Matrix W W ℝ :=
    Matrix.reindexAlgEquiv ℝ ℝ φ.toEquiv
  have hre : e ((orientedDutchWindmill m n).adjMatrix ℝ) = E.adjMatrix ℝ :=
    φ.reindex_adjMatrix ℝ
  rw [← hre, ← e.map_drazinInverse, Papers.arxiv_2603_15543.drazinInverse_adjMatrix hm hn,
    map_smul, map_pow]

/-- Support characterization via directed walks of length `n - 1` for the Drazin inverse of any
finite isomorphic realization of $D_n^m$ (`2 ≤ m`, `3 ≤ n`). -/
theorem IsOrientedDutchWindmill.drazinInverse_apply_ne_zero_iff_arrowWalk
    {W : Type*} [Fintype W] [DecidableEq W] {E : Digraph W} {m n : ℕ}
    (h : IsOrientedDutchWindmill E m n) (hm : 2 ≤ m) (hn : 3 ≤ n) (i j : W) :
    drazinInverse (E.adjMatrix ℝ) i j ≠ 0 ↔
      ∃ p : TauCeti.ArrowWalk E.AdjHom i j, p.length = n - 1 := by
  rw [h.drazinInverse_adjMatrix hm hn, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff,
    and_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  exact E.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℝ (n - 1) i j

/-- Similarity by an invertible matrix `U` preserves the minimal polynomial of
`(orientedDutchWindmill m n).adjMatrix ℝ`. -/
theorem minpoly_conj_adjMatrix (m n : ℕ)
    {U : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ} (hU : IsUnit U.det) :
    minpoly ℝ (U * (orientedDutchWindmill m n).adjMatrix ℝ * U⁻¹) =
      minpoly ℝ ((orientedDutchWindmill m n).adjMatrix ℝ) :=
  Matrix.minpoly_conj hU _

/-- Similarity by an invertible matrix `U` preserves the Drazin index `n - 1` of
`(orientedDutchWindmill m n).adjMatrix ℝ` (`2 ≤ m`, `3 ≤ n`). -/
theorem drazinIndex_conj_adjMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {U : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ} (hU : IsUnit U.det) :
    drazinIndex (U * (orientedDutchWindmill m n).adjMatrix ℝ * U⁻¹) = n - 1 :=
  (Matrix.drazinIndex_conj hU _).trans (drazinIndex_adjMatrix hm hn)

/-- Similarity by an invertible matrix `U` preserves non-group-invertibility of
`(orientedDutchWindmill m n).adjMatrix ℝ` (`2 ≤ m`, `3 ≤ n`). -/
theorem not_isGroupInvertible_conj_adjMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {U : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ} (hU : IsUnit U.det) :
    ¬ IsGroupInvertible (U * (orientedDutchWindmill m n).adjMatrix ℝ * U⁻¹) := by
  intro hg
  have hle := (Matrix.isDrazinInvertible _).isGroupInvertible_iff_drazinIndex_le_one.mp hg
  rw [drazinIndex_conj_adjMatrix hm hn hU] at hle
  omega

/-- Similarity by an invertible matrix `U` transforms the Drazin inverse of
`M = (orientedDutchWindmill m n).adjMatrix ℝ` (`2 ≤ m`, `3 ≤ n`) compatibly to
`U * ((m : ℝ)⁻¹ • M ^ (n - 1)) * U⁻¹`. -/
theorem drazinInverse_conj_adjMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {U : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ} (hU : IsUnit U.det) :
    drazinInverse (U * (orientedDutchWindmill m n).adjMatrix ℝ * U⁻¹) =
      U * ((m : ℝ)⁻¹ • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1)) * U⁻¹ := by
  rw [Matrix.drazinInverse_conj hU, drazinInverse_adjMatrix hm hn]

end SimilarityAndIsomorphism

/-! ### Sharpness and Concrete Intended-Domain Witnesses -/

section SharpnessAndWitnesses

/-- Sharpness witness at `m = 1` (`2 ≤ n`): the real adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill 1 n` has Drazin index `0`. -/
theorem drazinIndex_adjMatrix_one {n : ℕ} (hn : 2 ≤ n) :
    drazinIndex ((orientedDutchWindmill 1 n).adjMatrix ℝ) = 0 :=
  ((isUnit_adjMatrix_orientedDutchWindmill_iff 1 hn).mpr rfl).drazinIndex_eq_zero

/-- Sharpness witness at `m = 1` (`2 ≤ n`): the real adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill 1 n` is group invertible. -/
theorem isGroupInvertible_adjMatrix_one {n : ℕ} (hn : 2 ≤ n) :
    IsGroupInvertible ((orientedDutchWindmill 1 n).adjMatrix ℝ) :=
  ((isUnit_adjMatrix_orientedDutchWindmill_iff 1 hn).mpr rfl).isGroupInvertible

/-- Sharpness witness at `m = 1` (`2 ≤ n`): the Drazin inverse of
`(orientedDutchWindmill 1 n).adjMatrix ℝ` equals its transpose. -/
theorem drazinInverse_adjMatrix_one {n : ℕ} (hn : 2 ≤ n) :
    drazinInverse ((orientedDutchWindmill 1 n).adjMatrix ℝ) =
      ((orientedDutchWindmill 1 n).adjMatrix ℝ)ᵀ := by
  let u : (Matrix (Fin (1 * (n - 1) + 1)) (Fin (1 * (n - 1) + 1)) ℝ)ˣ :=
    ⟨(orientedDutchWindmill 1 n).adjMatrix ℝ, ((orientedDutchWindmill 1 n).adjMatrix ℝ)ᵀ,
      adjMatrix_mul_transpose_of_one ℝ hn, transpose_mul_adjMatrix_of_one ℝ hn⟩
  exact drazinInverse_coe_unit u

/-- Sharpness witness at `m = 0`: the `1 × 1` zero adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill 0 n` has Drazin index `1`. -/
theorem drazinIndex_adjMatrix_zero (n : ℕ) :
    drazinIndex ((orientedDutchWindmill 0 n).adjMatrix ℝ) = 1 := by
  rw [orientedDutchWindmill_zero_eq_bot, adjMatrix_bot]
  have hnt : Nontrivial (Matrix (Fin (0 * (n - 1) + 1)) (Fin (0 * (n - 1) + 1)) ℝ) :=
    nontrivial_of_ne 1 0 (fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      simp at h00)
  exact drazinIndex_zero

/-- Sharpness witness at `m = 0`: the Drazin inverse of `(orientedDutchWindmill 0 n).adjMatrix ℝ`
is `0`. -/
theorem drazinInverse_adjMatrix_zero (n : ℕ) :
    drazinInverse ((orientedDutchWindmill 0 n).adjMatrix ℝ) = 0 := by
  rw [orientedDutchWindmill_zero_eq_bot, adjMatrix_bot, drazinInverse_zero]

private lemma adjMatrix_two_two_sq :
    (orientedDutchWindmill 2 2).adjMatrix ℝ ^ 2 =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then (2 : ℝ) else if i ≠ 0 ∧ j ≠ 0 then 1 else 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adjMatrix_apply, orientedDutchWindmill_adj,
      one_add_one_eq_two]

private lemma adjMatrix_two_two_cube :
    (orientedDutchWindmill 2 2).adjMatrix ℝ ^ 3 =
      (2 : ℝ) • (orientedDutchWindmill 2 2).adjMatrix ℝ := by
  rw [pow_succ, adjMatrix_two_two_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adjMatrix_apply, orientedDutchWindmill_adj,
      one_add_one_eq_two]

/-- Sharpness witness for `3 ≤ n`: for `D_2^2`, the real adjacency matrix has Drazin index
`1`. -/
theorem drazinIndex_adjMatrix_two_two :
    drazinIndex ((orientedDutchWindmill 2 2).adjMatrix ℝ) = 1 := by
  refine Matrix.drazinIndex_eq_of_aeval_X_pow_mul _ (k := 1)
    (f := Polynomial.X ^ 2 - Polynomial.C 2) (by simp) ?_ (Or.inr ?_)
  · simp only [pow_one, map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one]
    rw [← pow_succ', adjMatrix_two_two_cube, sub_self]
  · intro h0
    simp only [Nat.sub_self, pow_zero, one_mul, map_sub, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sub_eq_zero] at h0
    have h11 := congrFun (congrFun h0 1) 1
    rw [adjMatrix_two_two_sq] at h11
    simp at h11

/-- Sharpness witness for `3 ≤ n`: for `D_2^2`, the real adjacency matrix is group
invertible. -/
theorem isGroupInvertible_adjMatrix_two_two :
    IsGroupInvertible ((orientedDutchWindmill 2 2).adjMatrix ℝ) := by
  rw [(Matrix.isDrazinInvertible _).isGroupInvertible_iff_drazinIndex_le_one,
    drazinIndex_adjMatrix_two_two]

private lemma drazinInverse_apply_eq_inv_of_coord {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {i j : Fin (m * (n - 1) + 1)}
    (hc : (i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n (by omega) k) ∨
      (j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n (by omega) k) ∨
      (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
        i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
          j₁.1 = j₂.1 + 1)) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) i j = (m : ℝ)⁻¹ :=
  drazinInverse_adjMatrix_apply_of_exists_arrowWalk hm hn
    ((exists_arrowWalk_length_sub_one_iff hn i j).mpr hc)

private lemma drazinInverse_apply_center_self_eq_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)
      (windmillCenter m n) (windmillCenter m n) = 0 := by
  refine drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk hm hn ?_
  rw [exists_arrowWalk_length_sub_one_iff hn]
  rintro (⟨_, k, hk⟩ | ⟨_, k, hk⟩ | ⟨k, _, j₁, _, h0, _⟩)
  · exact center_ne_petalEnd m n (by omega) k hk
  · exact center_ne_petalStart m n (by omega) k hk
  · exact center_ne_windmillPetalVertex m n k j₁ h0

/-- Joint intended-domain witness on $D_3^2$: orientedness, rank `4`, Drazin index `2`,
non-group-invertibility, explicit Drazin inverse `(2 : ℝ)⁻¹ • M ^ 2`, and concrete nonzero
`(0, 2)` and zero `(0, 0)` entries. -/
theorem windmillTwoThree_drazin_witness :
    (orientedDutchWindmill 2 3).IsOriented ∧
      ((orientedDutchWindmill 2 3).adjMatrix ℝ).rank = 4 ∧
      drazinIndex ((orientedDutchWindmill 2 3).adjMatrix ℝ) = 2 ∧
      ¬ IsGroupInvertible ((orientedDutchWindmill 2 3).adjMatrix ℝ) ∧
      drazinInverse ((orientedDutchWindmill 2 3).adjMatrix ℝ) =
        (2 : ℝ)⁻¹ • (orientedDutchWindmill 2 3).adjMatrix ℝ ^ 2 ∧
      drazinInverse ((orientedDutchWindmill 2 3).adjMatrix ℝ) 0 2 = 2⁻¹ ∧
      drazinInverse ((orientedDutchWindmill 2 3).adjMatrix ℝ) 0 0 = 0 := by
  have hm : 2 ≤ 2 := le_rfl
  have hn : 3 ≤ 3 := le_rfl
  refine ⟨isOriented_orientedDutchWindmill 2 hn,
    by simpa using rank_adjMatrix_orientedDutchWindmill (m := 2) (n := 3) (by omega) (by omega),
    drazinIndex_adjMatrix hm hn, not_isGroupInvertible_adjMatrix hm hn,
    by simpa using drazinInverse_adjMatrix hm hn, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using drazinInverse_apply_eq_inv_of_coord hm hn
      (i := 0) (j := 2) (Or.inl ⟨rfl, 0, rfl⟩)
  · exact drazinInverse_apply_center_self_eq_zero hm hn

/-- Joint intended-domain witness on the figure $D_3^4$: orientedness, rank `6`, Drazin index
`2`, non-group-invertibility, explicit Drazin inverse `(4 : ℝ)⁻¹ • M ^ 2`, and concrete nonzero
`(0, 2)`, `(1, 0)`, `(2, 1)`, `(2, 3)` and zero `(0, 0)`, `(1, 2)` entries. -/
theorem windmillFourThree_drazin_witness :
    (orientedDutchWindmill 4 3).IsOriented ∧
      ((orientedDutchWindmill 4 3).adjMatrix ℝ).rank = 6 ∧
      drazinIndex ((orientedDutchWindmill 4 3).adjMatrix ℝ) = 2 ∧
      ¬ IsGroupInvertible ((orientedDutchWindmill 4 3).adjMatrix ℝ) ∧
      drazinInverse ((orientedDutchWindmill 4 3).adjMatrix ℝ) =
        (4 : ℝ)⁻¹ • (orientedDutchWindmill 4 3).adjMatrix ℝ ^ 2 ∧
      drazinInverse ((orientedDutchWindmill 4 3).adjMatrix ℝ) 0 2 = 4⁻¹ ∧
      drazinInverse ((orientedDutchWindmill 4 3).adjMatrix ℝ) 1 0 = 4⁻¹ ∧
      drazinInverse ((orientedDutchWindmill 4 3).adjMatrix ℝ) 2 1 = 4⁻¹ ∧
      drazinInverse ((orientedDutchWindmill 4 3).adjMatrix ℝ) 2 3 = 4⁻¹ ∧
      drazinInverse ((orientedDutchWindmill 4 3).adjMatrix ℝ) 0 0 = 0 ∧
      drazinInverse ((orientedDutchWindmill 4 3).adjMatrix ℝ) 1 2 = 0 := by
  have hm : 2 ≤ 4 := by decide
  have hn : 3 ≤ 3 := le_rfl
  refine ⟨isOriented_orientedDutchWindmill_four_three,
    by simpa using rank_adjMatrix_orientedDutchWindmill (m := 4) (n := 3) (by omega) (by omega),
    drazinIndex_adjMatrix hm hn, not_isGroupInvertible_adjMatrix hm hn,
    by simpa using drazinInverse_adjMatrix hm hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using drazinInverse_apply_eq_inv_of_coord hm hn
      (i := 0) (j := 2) (Or.inl ⟨rfl, 0, rfl⟩)
  · simpa only [Nat.cast_ofNat] using drazinInverse_apply_eq_inv_of_coord hm hn
      (i := 1) (j := 0) (Or.inr (Or.inl ⟨rfl, 0, rfl⟩))
  · simpa only [Nat.cast_ofNat] using drazinInverse_apply_eq_inv_of_coord hm hn
      (i := 2) (j := 1) (Or.inr (Or.inr ⟨0, 0, 1, 0, rfl, rfl, rfl⟩))
  · simpa only [Nat.cast_ofNat] using drazinInverse_apply_eq_inv_of_coord hm hn
      (i := 2) (j := 3) (Or.inr (Or.inr ⟨0, 1, 1, 0, rfl, rfl, rfl⟩))
  · exact drazinInverse_apply_center_self_eq_zero hm hn
  · refine drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk hm hn ?_
    rw [exists_arrowWalk_length_sub_one_iff hn]
    rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨k, r, j₁, j₂, hi, hj, hstep⟩)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · have hi' : windmillPetalVertex 4 3 0 0 = windmillPetalVertex 4 3 k j₁ := hi
      obtain ⟨_, hj₁⟩ := windmillPetalVertex_inj.mp hi'
      have hj1_val : (0 : ℕ) = j₁.1 := congrArg Fin.val hj₁
      omega

end SharpnessAndWitnesses

/-! ### Section 1 Note: Refutation of the Literal Equation $X A X = A$ -/

section SectionOneTypoNote

private lemma pow_add_two_mul_eq_of_typo {R : Type*} [Semiring R] {M X : R} {k : ℕ}
    (hk : M ^ (k + 1) * X = M ^ k) (hxmx : X * M * X = M) :
    ∀ j : ℕ, M ^ (k + 2 * j) = M ^ k
  | 0 => by simp
  | j + 1 => by
    have hstep : M ^ (k + 2) = M ^ k := by
      have h1 : M ^ (k + 2) = (M ^ (k + 1) * X) * M * X := by
        rw [pow_succ]
        conv_lhs => rhs; rw [← hxmx]
        simp only [mul_assoc]
      rw [h1, hk, ← pow_succ, hk]
    rw [show k + 2 * (j + 1) = (k + 2 * j) + 2 by omega, pow_add,
      pow_add_two_mul_eq_of_typo hk hxmx j, ← pow_add, hstep]

private lemma adjMatrix_pow_apply_of_centerSplit {m n : ℕ} (hn : 3 ≤ n)
    (u v : Fin (m * (n - 1) + 1)) {s : ℕ} (hs : 1 ≤ s) :
    ((orientedDutchWindmill m n).adjMatrix ℝ ^
      ((toCenterWalk m n (by omega) u).length + s * n +
        (fromCenterWalk m n (by omega) v).length)) u v = (m : ℝ) ^ s := by
  set ℓ := (toCenterWalk m n (by omega) u).length + s * n +
    (fromCenterWalk m n (by omega) v).length
  rw [(orientedDutchWindmill m n).adjMatrix_pow_apply_eq_card_finsetWalkLength ℝ ℓ u v]
  have hcard : ((orientedDutchWindmill m n).finsetWalkLength ℓ u v).card =
      Fintype.card (Fin s → Fin m) := by
    refine (Finset.card_bij (fun r _ ↦ centerSplitWalk m n (by omega) u v r)
      (fun r _ ↦ mem_finsetWalkLength_iff.mpr (length_centerSplitWalk m n (by omega) u v r))
      (fun r₁ _ r₂ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp
        (centerSplitWalk_injective m n (by omega) u v (a₁ := ⟨s, r₁⟩) (a₂ := ⟨s, r₂⟩) h)).2)
      ?_).symm
    intro p hp
    have hplen : p.length = ℓ := mem_finsetWalkLength_iff.mp hp
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n (by omega)
    have hmem : windmillCenter m n ∈ p.vertices := by
      by_contra hnot; have := length_le_sub_two_of_center_notMem p hnot; omega
    obtain ⟨s', r', hp_eq⟩ := exists_centerSplitWalk_of_center_mem (by omega) p hmem
    rw [hp_eq, length_centerSplitWalk] at hplen
    have hmul : s' * n = s * n := by dsimp [ℓ] at hplen; omega
    have hs_eq : s' = s := Nat.eq_of_mul_eq_mul_right (by omega) hmul
    subst hs_eq; exact ⟨r', Finset.mem_univ r', hp_eq.symm⟩
  rw [hcard]; simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

private lemma adjMatrix_pow_apply_eq_zero_of_no_centerSplit {m n : ℕ} (hn : 3 ≤ n)
    (u v : Fin (m * (n - 1) + 1)) {ℓ : ℕ} (hℓ : n - 1 ≤ ℓ)
    (hno : ∀ s : ℕ, (toCenterWalk m n (by omega) u).length + s * n +
      (fromCenterWalk m n (by omega) v).length ≠ ℓ) :
    ((orientedDutchWindmill m n).adjMatrix ℝ ^ ℓ) u v = 0 := by
  rw [(orientedDutchWindmill m n).adjMatrix_pow_apply_eq_card_finsetWalkLength ℝ ℓ u v]
  have hemp : (orientedDutchWindmill m n).finsetWalkLength ℓ u v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hplen : p.length = ℓ := mem_finsetWalkLength_iff.mp hp
    have hmem : windmillCenter m n ∈ p.vertices := by
      by_contra hnot; have := length_le_sub_two_of_center_notMem p hnot; omega
    obtain ⟨s, r, hp_eq⟩ := exists_centerSplitWalk_of_center_mem (by omega) p hmem
    rw [hp_eq, length_centerSplitWalk] at hplen; exact hno s hplen
  rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma not_mul_eq_mul_add_two {n : ℕ} (hn : 3 ≤ n) (s a : ℕ) : s * n ≠ a * n + 2 := by
  intro h
  rcases le_or_gt s a with hsa | has
  · have := Nat.mul_le_mul_right n hsa; omega
  · have := Nat.mul_le_mul_right n (show a + 1 ≤ s by omega); rw [Nat.add_one_mul] at this; omega

/-- Section 1 typographical-equation disproof (`Oriented_Duch_Windmill.tex`, line 297): for `2 ≤ m`
and `3 ≤ n`, no real matrix `X` satisfies the literal equations `M ^ (k + 1) * X = M ^ k`,
`X * M * X = M`, and `M * X = X * M` for any `k : ℕ`. -/
theorem not_exists_drazin_typo_eq_self {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ¬ ∃ (k : ℕ)
      (X : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ),
      (orientedDutchWindmill m n).adjMatrix ℝ ^ (k + 1) * X =
        (orientedDutchWindmill m n).adjMatrix ℝ ^ k ∧
      X * (orientedDutchWindmill m n).adjMatrix ℝ * X =
        (orientedDutchWindmill m n).adjMatrix ℝ ∧
      (orientedDutchWindmill m n).adjMatrix ℝ * X =
        X * (orientedDutchWindmill m n).adjMatrix ℝ := by
  rintro ⟨k, X, hk, hxmx, _⟩
  set M := (orientedDutchWindmill m n).adjMatrix ℝ
  have hper := pow_add_two_mul_eq_of_typo hk hxmx
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hpar : n % 2 = 1 ∨ k % 2 = 0
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (k + 2) * n = k + 2 * j := by
      have h1 : (k + 2) * n = k + (k * (n - 1) + 2 * n) := by
        zify [show 1 ≤ n by omega]; ring
      rcases hpar with hn_odd | hk_even
      · refine ⟨k * ((n - 1) / 2) + n, ?_⟩
        calc (k + 2) * n = k + (k * (2 * ((n - 1) / 2)) + 2 * n) := by
              conv_lhs => rw [h1, show n - 1 = 2 * ((n - 1) / 2) by omega]
          _ = k + 2 * (k * ((n - 1) / 2) + n) := by ring
      · refine ⟨(k / 2) * (n - 1) + n, ?_⟩
        calc (k + 2) * n = k + ((2 * (k / 2)) * (n - 1) + 2 * n) := by
              conv_lhs => rw [h1]; rhs; lhs; lhs; rw [show k = 2 * (k / 2) by omega]
          _ = k + 2 * ((k / 2) * (n - 1) + n) := by ring
    have heq : M ^ ((k + 2) * n + 2) = M ^ ((k + 2) * n) := by
      rw [hj, show k + 2 * j + 2 = k + 2 * (j + 1) by omega, hper (j + 1), hper j]
    have hpos := adjMatrix_pow_apply_of_centerSplit (m := m) hn
      (windmillCenter m n) (windmillCenter m n) (s := k + 2) (by omega)
    rw [length_toCenterWalk_center, length_fromCenterWalk_center, zero_add, add_zero] at hpos
    have hzero := adjMatrix_pow_apply_eq_zero_of_no_centerSplit (m := m) hn
      (windmillCenter m n) (windmillCenter m n) (ℓ := (k + 2) * n + 2)
      (by have := Nat.le_mul_of_pos_left n (show 0 < k + 2 by omega); omega)
      (fun s ↦ by
        rw [length_toCenterWalk_center, length_fromCenterWalk_center, zero_add, add_zero]
        exact not_mul_eq_mul_add_two hn s (k + 2))
    have h00 := congrFun (congrFun heq (windmillCenter m n)) (windmillCenter m n)
    rw [hzero, hpos] at h00; exact pow_ne_zero (k + 2) hm_ne h00.symm
  · set a := k / 2
    set b := n / 2
    have hk2 : k = 2 * a + 1 := by omega
    have hn_even : n = 2 * b := by omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k + 1) * n + (n - 1) = k + 2 * j := by
      refine ⟨k * (b - 1) + a + n, ?_⟩
      zify [show 1 ≤ n by omega, show 1 ≤ b by omega]
      rw [hk2, hn_even]
      push_cast
      ring
    have heq : M ^ ((k + 1) * n + (n - 1) + 2) = M ^ ((k + 1) * n + (n - 1)) := by
      rw [hj, show k + 2 * j + 2 = k + 2 * (j + 1) by omega, hper (j + 1), hper j]
    let v := petalEnd m n (by omega) ⟨0, by omega⟩
    have hvlen : (fromCenterWalk m n (by omega) v).length = n - 1 := by
      dsimp [v]; rw [petalEnd_def, length_fromCenterWalk_petalVertex]; dsimp only; omega
    have hpos := adjMatrix_pow_apply_of_centerSplit (m := m) hn
      (windmillCenter m n) v (s := k + 1) (by omega)
    rw [length_toCenterWalk_center, hvlen, zero_add] at hpos
    have hzero := adjMatrix_pow_apply_eq_zero_of_no_centerSplit (m := m) hn
      (windmillCenter m n) v (ℓ := (k + 1) * n + (n - 1) + 2) (by omega)
      (fun s ↦ by
        rw [length_toCenterWalk_center, hvlen, zero_add]
        intro h; exact not_mul_eq_mul_add_two hn s (k + 1) (by omega))
    have h0v := congrFun (congrFun heq (windmillCenter m n)) v
    rw [hzero, hpos] at h0v; exact pow_ne_zero (k + 1) hm_ne h0v.symm

/-- Section 1 typographical-equation disproof (`Oriented_Duch_Windmill.tex`, line 297): for `2 ≤ m`
and `3 ≤ n`, the true Drazin inverse `M^D` of `M = (orientedDutchWindmill m n).adjMatrix ℝ`
satisfies `IsDrazinInverseOf M M^D (n - 1)` (where `M^D * M * M^D = M^D`) and violates
`M^D * M * M^D = M`. -/
theorem drazinInverse_not_satisfies_typo_eq_self {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    IsDrazinInverseOf ((orientedDutchWindmill m n).adjMatrix ℝ)
      (drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ)) (n - 1) ∧
    drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) *
      (orientedDutchWindmill m n).adjMatrix ℝ *
      drazinInverse ((orientedDutchWindmill m n).adjMatrix ℝ) ≠
      (orientedDutchWindmill m n).adjMatrix ℝ := by
  set M := (orientedDutchWindmill m n).adjMatrix ℝ
  have hD : IsDrazinInverseOf M (drazinInverse M) (n - 1) := by
    convert (Matrix.isDrazinInvertible M).isDrazinInverseOf_drazinInverse
    exact (drazinIndex_adjMatrix hm hn).symm
  refine ⟨hD, fun heq ↦ ?_⟩
  have hMeq : drazinInverse M = M := hD.mul_self.symm.trans heq
  let v := petalStart m n (by omega) ⟨0, by omega⟩
  have hM0v : M (windmillCenter m n) v = 1 := by
    dsimp [M]; rw [adjMatrix_apply]
    split_ifs with hadj
    · rfl
    · exact absurd (orientedDutchWindmill_adj_center_left_iff.mpr ⟨by omega, ⟨0, by omega⟩,
      rfl⟩) hadj
  have hD0v : drazinInverse M (windmillCenter m n) v = 0 := by
    refine drazinInverse_adjMatrix_apply_of_not_exists_arrowWalk hm hn ?_
    rw [exists_arrowWalk_length_sub_one_iff hn]
    rintro (⟨_, k, hk⟩ | ⟨hv, _⟩ | ⟨k, _, j₁, _, h0, _⟩)
    · have := congrArg Fin.val hk; simp [v] at this; omega
    · exact petalStart_ne_center m n (by omega) _ hv
    · exact center_ne_windmillPetalVertex m n k j₁ h0
  have h0v := congrFun (congrFun hMeq (windmillCenter m n)) v
  rw [hD0v, hM0v] at h0v; norm_num at h0v

/-- Section 1 typographical-equation counterexample (`Oriented_Duch_Windmill.tex`, line 297): for
`A = !![0, 1; 0, 0]`, both `1` and `-1` solve `A ^ 3 * X = A ^ 2`, `X * A * X = A`, and
`A * X = X * A`, whereas `drazinInverse A = 0` fails `drazinInverse A * A * drazinInverse A = A`. -/
theorem not_unique_drazin_typo_eq_self_two_by_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    (A ^ 3 * (1 : Matrix (Fin 2) (Fin 2) ℝ) = A ^ 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * A * 1 = A ∧
      A * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 * A) ∧
    (A ^ 3 * (-1 : Matrix (Fin 2) (Fin 2) ℝ) = A ^ 2 ∧
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) * A * (-1) = A ∧
      A * (-1 : Matrix (Fin 2) (Fin 2) ℝ) = (-1) * A) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 ∧
    drazinInverse A * A * drazinInverse A ≠ A := by
  intro A
  have hA2 : A ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hA3 : A ^ 3 = 0 := by rw [pow_succ, hA2, zero_mul]
  have h1ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp at h00; norm_num at h00
  have hd : drazinInverse A = 0 := drazinInverse_of_isNilpotent ⟨2, hA2⟩
  refine ⟨⟨by simp [hA3, hA2], by simp, by simp⟩,
    ⟨by simp [hA3, hA2], by simp, by simp⟩, h1ne, fun hbad ↦ ?_⟩
  rw [hd, zero_mul, zero_mul] at hbad
  have h01 := congrFun (congrFun hbad 0) 1
  simp [A] at h01

end SectionOneTypoNote

end Papers.arxiv_2603_15543
