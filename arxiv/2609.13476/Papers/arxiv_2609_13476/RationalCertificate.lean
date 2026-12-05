module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13476.ChainConstruction

import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit $38$-Vertex Rational Certificate at $p = 4$

This module formalizes in Lean with standard Lean axioms Section 5 of Koyar Afrasyab,
*"Edge-addition monotonicity of positive $p$-energy fails for every $p \ge 1$"*
(`arXiv:2609.13476`). It constructs the explicit $38$-vertex graph pair $J_0 = H_{9,9,4}^{(0)}$
and $J_1 = H_{9,9,4}^{(1)}$, computes both characteristic polynomials exactly, isolates all
negative roots with rational upper bounds, computes
$\mathrm{tr}(A(J_1)^4) - \mathrm{tr}(A(J_0)^4) = 74$, and certifies
$\mathcal{E}_4^+(J_1) - \mathcal{E}_4^+(J_0) < -1281106782111 / 500000000000 < 0$.

## Main declarations

- **Graphs $J_0$ and $J_1$**:
  `Papers.arxiv_2609_13476.pFourCertGraphZero`,
  `Papers.arxiv_2609_13476.pFourCertGraphOne`,
  `Papers.arxiv_2609_13476.card_pFourCertVertex`,
  `Papers.arxiv_2609_13476.connected_pFourCertGraphZero`,
  `Papers.arxiv_2609_13476.not_adj_pFourCertGraphZero_chainU_chainV`.
- **Exact characteristic polynomials**:
  `Papers.arxiv_2609_13476.charpoly_pFourCertGraphZero`,
  `Papers.arxiv_2609_13476.charpoly_pFourCertGraphOne`.
- **Negative spectra, isolated roots, and rational bounds**:
  `Papers.arxiv_2609_13476.pFourRootA`, `Papers.arxiv_2609_13476.pFourRootB`,
  `Papers.arxiv_2609_13476.pFourRootC`,
  `Papers.arxiv_2609_13476.pFourRootA_spec`, `Papers.arxiv_2609_13476.pFourRootB_spec`,
  `Papers.arxiv_2609_13476.pFourRootC_spec`,
  `Papers.arxiv_2609_13476.negEnergy_pFourCertGraphZero_four`,
  `Papers.arxiv_2609_13476.negEnergy_pFourCertGraphOne_four`.
- **Fourth spectral moment difference and rational $p = 4$ certificate**:
  `Papers.arxiv_2609_13476.trace_adjMatrix_pFourCert_pow_four_sub`,
  `Papers.arxiv_2609_13476.posEnergy_pFourCert_sub_eq`,
  `Papers.arxiv_2609_13476.posEnergy_pFourCert_sub_lt`,
  `Papers.arxiv_2609_13476.posEnergy_pFourCertGraphOne_lt`.

## Source correspondence

Corresponds to `arXiv:2609.13476` (`main.tex`, Section 5, lines 372–426):
- Construction of $J_0$ and $J_1$ (lines 373–374): `pFourCertGraphZero`, `pFourCertGraphOne`.
- Characteristic polynomials (`eq:J0-char`, `eq:J1-char`, lines 375–384):
  `charpoly_pFourCertGraphZero`, `charpoly_pFourCertGraphOne`.
- Negative spectra and rational bounds (`eq:abc-bounds`, lines 385–403): `pFourRootA`,
  `pFourRootB`, `pFourRootC`, `negEnergy_pFourCertGraphZero_four`,
  `negEnergy_pFourCertGraphOne_four`.
- Fourth-moment difference and exact $p = 4$ inequality (`eq:p4-cert`, lines 404–425):
  `trace_adjMatrix_pFourCert_pow_four_sub`, `posEnergy_pFourCert_sub_eq`,
  `posEnergy_pFourCert_sub_lt`, `posEnergy_pFourCertGraphOne_lt`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2609_13476

/-! ### 1. The $38$-Vertex Graphs $J_0$ and $J_1$ -/

/-- The $38$-vertex graph $J_0 = H_{9, 9, 4}^{(0)}$ with four $K_9$ cliques and endpoints
`chainU`, `chainV`. -/
abbrev pFourCertGraphZero : SimpleGraph (ChainVertex 4 9) := chainGraphZero 9 9 4

/-- The $38$-vertex graph $J_1 = J_0 + uv = H_{9, 9, 4}^{(1)}$. -/
abbrev pFourCertGraphOne : SimpleGraph (ChainVertex 4 9) := chainGraphOne 9 9 4

/-- The vertex set `ChainVertex 4 9` of $J_0$ and $J_1$ has cardinality `38`. -/
theorem card_pFourCertVertex : Fintype.card (ChainVertex 4 9) = 38 := by
  rw [card_chainVertex]

/-- The graph $J_0$ is connected. -/
theorem connected_pFourCertGraphZero : pFourCertGraphZero.Connected :=
  connected_chainGraphZero (by omega) (by omega) (by omega)

/-- The endpoints `chainU` and `chainV` are not adjacent in $J_0$. -/
theorem not_adj_pFourCertGraphZero_chainU_chainV :
    ¬ pFourCertGraphZero.Adj chainU chainV :=
  not_adj_chainGraphZero_chainU_chainV 9 9 4

/-! ### 2. Exact Characteristic Polynomials via Folded Equitable Blocks -/

private noncomputable def foldQuotientBasis : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    if i.val = 0 ∧ (j.val = 0 ∨ j.val = 3) then 1
    else if i.val = 1 ∧ (j.val = 1 ∨ j.val = 4) then 1
    else if i.val = 2 ∧ (j.val = 2 ∨ j.val = 5) then 1
    else if i.val = 3 ∧ j.val = 2 then 1 else if i.val = 3 ∧ j.val = 5 then -1
    else if i.val = 4 ∧ j.val = 1 then 1 else if i.val = 4 ∧ j.val = 4 then -1
    else if i.val = 5 ∧ j.val = 0 then 1 else if i.val = 5 ∧ j.val = 3 then -1
    else 0

private noncomputable def foldQuotientBasisInv : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    if i.val = 0 ∧ (j.val = 0 ∨ j.val = 5) then 1 / 2
    else if i.val = 1 ∧ (j.val = 1 ∨ j.val = 4) then 1 / 2
    else if i.val = 2 ∧ (j.val = 2 ∨ j.val = 3) then 1 / 2
    else if i.val = 3 ∧ j.val = 0 then 1 / 2 else if i.val = 3 ∧ j.val = 5 then -(1 / 2)
    else if i.val = 4 ∧ j.val = 1 then 1 / 2 else if i.val = 4 ∧ j.val = 4 then -(1 / 2)
    else if i.val = 5 ∧ j.val = 2 then 1 / 2 else if i.val = 5 ∧ j.val = 3 then -(1 / 2)
    else 0

private noncomputable def symmFoldBlock (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i.val = 0 ∧ j.val = 0 then t
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 3
    else if i.val = 1 ∧ j.val = 1 then 8
    else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 9
    else if i.val = 2 ∧ j.val = 2 then 17
    else 0

private noncomputable def antisymmFoldBlock (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i.val = 0 ∧ j.val = 0 then -t
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 3
    else if i.val = 1 ∧ j.val = 1 then 8
    else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 9
    else if i.val = 2 ∧ j.val = 2 then -1
    else 0

private noncomputable def chainQuotientFourNine (t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun p q : Fin 6 ↦
    if (p.val = 0 ∧ q.val = 5) ∨ (p.val = 5 ∧ q.val = 0) then t
    else if (p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0) ∨
        (p.val = 4 ∧ q.val = 5) ∨ (p.val = 5 ∧ q.val = 4) then 3
    else if (p.val = 1 ∧ q.val = 1) ∨ (p.val = 2 ∧ q.val = 2) ∨
        (p.val = 3 ∧ q.val = 3) ∨ (p.val = 4 ∧ q.val = 4) then 8
    else if (p.val = 1 ∧ q.val = 2) ∨ (p.val = 2 ∧ q.val = 1) ∨ (p.val = 2 ∧ q.val = 3) ∨
        (p.val = 3 ∧ q.val = 2) ∨ (p.val = 3 ∧ q.val = 4) ∨ (p.val = 4 ∧ q.val = 3) then 9
    else 0

private lemma chainQuotientMatrix_four_nine_eq (t : ℝ) :
    chainQuotientMatrix 4 9 9 t = chainQuotientFourNine t := by
  have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0b : ∀ j : Fin 4, chainQuotientMatrix 4 9 9 t 0 ⟨j.val + 1, by omega⟩ =
      if j.val = 0 then 3 else 0 := fun j ↦ by
    rw [chainQuotientMatrix_zero_block, hsqrt9]
  have hb0 : ∀ i : Fin 4, chainQuotientMatrix 4 9 9 t ⟨i.val + 1, by omega⟩ 0 =
      if i.val = 0 then 3 else 0 := fun i ↦ by
    rw [chainQuotientMatrix_block_zero, hsqrt9]
  have h5b : ∀ j : Fin 4, chainQuotientMatrix 4 9 9 t ⟨5, by omega⟩ ⟨j.val + 1, by omega⟩ =
      if j.val = 3 then 3 else 0 := fun j ↦ by
    have h := chainQuotientMatrix_last_block (k := 4) (n := 9) (d := 9) t j
    rw [hsqrt9] at h; exact h
  have hb5 : ∀ i : Fin 4, chainQuotientMatrix 4 9 9 t ⟨i.val + 1, by omega⟩ ⟨5, by omega⟩ =
      if i.val = 3 then 3 else 0 := fun i ↦ by
    have h := chainQuotientMatrix_block_last (k := 4) (n := 9) (d := 9) t i
    rw [hsqrt9] at h; exact h
  have hbb : ∀ i j : Fin 4,
      chainQuotientMatrix 4 9 9 t ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
        if i = j then 8 else if (SimpleGraph.pathGraph 4).Adj i j then 9 else 0 := fun i j ↦ by
    rw [chainQuotientMatrix_block_block]; norm_num
  ext p q
  rw [chainQuotientFourNine, Matrix.of_apply]
  fin_cases p <;> fin_cases q
  · simp [chainQuotientMatrix_zero_zero]
  · simpa using h0b 0
  · simpa using h0b 1
  · simpa using h0b 2
  · simpa using h0b 3
  · exact (chainQuotientMatrix_zero_last 4 9 9 t).trans (by simp)
  · simpa using hb0 0
  · simpa [SimpleGraph.pathGraph_adj] using hbb 0 0
  · simpa [SimpleGraph.pathGraph_adj] using hbb 0 1
  · simpa [SimpleGraph.pathGraph_adj] using hbb 0 2
  · simpa [SimpleGraph.pathGraph_adj] using hbb 0 3
  · simpa using hb5 0
  · simpa using hb0 1
  · simpa [SimpleGraph.pathGraph_adj] using hbb 1 0
  · simpa [SimpleGraph.pathGraph_adj] using hbb 1 1
  · simpa [SimpleGraph.pathGraph_adj] using hbb 1 2
  · simpa [SimpleGraph.pathGraph_adj] using hbb 1 3
  · simpa using hb5 1
  · simpa using hb0 2
  · simpa [SimpleGraph.pathGraph_adj] using hbb 2 0
  · simpa [SimpleGraph.pathGraph_adj] using hbb 2 1
  · simpa [SimpleGraph.pathGraph_adj] using hbb 2 2
  · simpa [SimpleGraph.pathGraph_adj] using hbb 2 3
  · simpa using hb5 2
  · simpa using hb0 3
  · simpa [SimpleGraph.pathGraph_adj] using hbb 3 0
  · simpa [SimpleGraph.pathGraph_adj] using hbb 3 1
  · simpa [SimpleGraph.pathGraph_adj] using hbb 3 2
  · simpa [SimpleGraph.pathGraph_adj] using hbb 3 3
  · simpa using hb5 3
  · exact (chainQuotientMatrix_last_zero 4 9 9 t).trans (by simp)
  · simpa using h5b 0
  · simpa using h5b 1
  · simpa using h5b 2
  · simpa using h5b 3
  · exact (chainQuotientMatrix_last_last 4 9 9 t).trans (by simp)

private lemma foldQuotientBasis_mul_inv :
    foldQuotientBasis * foldQuotientBasisInv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
  simp only [foldQuotientBasis, foldQuotientBasisInv, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma foldQuotientBasis_det_ne_zero : foldQuotientBasis.det ≠ 0 := by
  intro hdet
  have h1 : (foldQuotientBasis * foldQuotientBasisInv).det = 1 := by
    rw [foldQuotientBasis_mul_inv, Matrix.det_one]
  rw [Matrix.det_mul, hdet, zero_mul] at h1
  exact zero_ne_one h1

private noncomputable def foldBlockMatrix (t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (symmFoldBlock t) 0 0 (antisymmFoldBlock t))

private lemma foldBlockMatrix_apply (t : ℝ) (i j : Fin 6) :
    foldBlockMatrix t i j =
      if i.val = 0 ∧ j.val = 0 then t
      else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 3
      else if i.val = 1 ∧ j.val = 1 then 8
      else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 9
      else if i.val = 2 ∧ j.val = 2 then 17
      else if i.val = 3 ∧ j.val = 3 then -t
      else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then 3
      else if i.val = 4 ∧ j.val = 4 then 8
      else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 9
      else if i.val = 5 ∧ j.val = 5 then -1
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [foldBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv,
      Fin.addCases, symmFoldBlock, antisymmFoldBlock]

private lemma chainQuotientMatrix_mul_foldQuotientBasis (t : ℝ) :
    chainQuotientMatrix 4 9 9 t * foldQuotientBasis =
      foldQuotientBasis * foldBlockMatrix t := by
  rw [chainQuotientMatrix_four_nine_eq]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [chainQuotientFourNine, foldBlockMatrix_apply, foldQuotientBasis, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma charpoly_symmFoldBlock (t : ℝ) :
    (symmFoldBlock t).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (t + 25) * Polynomial.X ^ 2 +
        Polynomial.C (25 * t + 46) * Polynomial.X + Polynomial.C (153 - 55 * t) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
    Fin.isValue, Fin.reduceEq, not_false_eq_true, symmFoldBlock, Matrix.of_apply]
  norm_num
  simp only [map_ofNat]
  ring

private lemma charpoly_antisymmFoldBlock (t : ℝ) :
    (antisymmFoldBlock t).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (t - 7) * Polynomial.X ^ 2 -
        Polynomial.C (7 * t + 98) * Polynomial.X + Polynomial.C (-9 - 89 * t) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
    Fin.isValue, Fin.reduceEq, not_false_eq_true, antisymmFoldBlock, Matrix.of_apply]
  norm_num
  simp only [map_ofNat]
  ring

private lemma charpoly_chainQuotientMatrix_four_nine (t : ℝ) :
    (chainQuotientMatrix 4 9 9 t).charpoly =
      (symmFoldBlock t).charpoly * (antisymmFoldBlock t).charpoly := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul foldQuotientBasis_det_ne_zero
    (chainQuotientMatrix_mul_foldQuotientBasis t),
    foldBlockMatrix, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Exact characteristic polynomial of $J_0 = H_{9, 9, 4}^{(0)}$ (`main.tex`, eq. (5)):
`((pFourCertGraphZero.adjMatrix ℝ).charpoly) =`
`(X + 1) ^ 32 * (X ^ 3 - 25 * X ^ 2 + 46 * X + 153) * (X ^ 3 - 7 * X ^ 2 - 98 * X - 9)`. -/
theorem charpoly_pFourCertGraphZero [DecidableRel pFourCertGraphZero.Adj] :
    (pFourCertGraphZero.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 32 *
        (Polynomial.X ^ 3 - 25 * Polynomial.X ^ 2 + 46 * Polynomial.X + 153) *
        (Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 - 98 * Polynomial.X - 9) := by
  rw [charpoly_adjMatrix_chainGraphZero_self (k := 4) (n := 9) (by omega) (by omega),
    charpoly_chainQuotientMatrix_four_nine, charpoly_symmFoldBlock, charpoly_antisymmFoldBlock]
  norm_num [Polynomial.C_ofNat]
  ring

/-- Exact characteristic polynomial of $J_1 = H_{9, 9, 4}^{(1)}$ (`main.tex`, eq. (6)):
`((pFourCertGraphOne.adjMatrix ℝ).charpoly) =`
`(X + 1) ^ 34 * (X + 7) * (X - 14) * (X ^ 2 - 27 * X + 98)`. -/
theorem charpoly_pFourCertGraphOne [DecidableRel pFourCertGraphOne.Adj] :
    (pFourCertGraphOne.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 34 * (Polynomial.X + 7) * (Polynomial.X - 14) *
        (Polynomial.X ^ 2 - 27 * Polynomial.X + 98) := by
  rw [charpoly_adjMatrix_chainGraphOne_self (k := 4) (n := 9) (by omega) (by omega),
    charpoly_chainQuotientMatrix_four_nine, charpoly_symmFoldBlock, charpoly_antisymmFoldBlock]
  norm_num [Polynomial.C_ofNat]
  ring

/-! ### 3. Negative Spectra, Root Isolation, and Rational Bounds -/

private noncomputable def certCubicOne : ℝ[X] :=
  Polynomial.X ^ 3 - 25 * Polynomial.X ^ 2 + 46 * Polynomial.X + 153

private noncomputable def certCubicTwo : ℝ[X] :=
  Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 - 98 * Polynomial.X - 9

private noncomputable def certQuadOne : ℝ[X] :=
  Polynomial.X ^ 2 - 27 * Polynomial.X + 98

private lemma certCubicOne_eval (x : ℝ) :
    certCubicOne.eval x = x ^ 3 - 25 * x ^ 2 + 46 * x + 153 := by simp [certCubicOne]

private lemma certCubicTwo_eval (x : ℝ) :
    certCubicTwo.eval x = x ^ 3 - 7 * x ^ 2 - 98 * x - 9 := by simp [certCubicTwo]

private lemma certQuadOne_eval (x : ℝ) :
    certQuadOne.eval x = x ^ 2 - 27 * x + 98 := by simp [certQuadOne]

private lemma poly_ne_zero_of_eval_zero {p : ℝ[X]} (h : p.eval 0 ≠ 0) : p ≠ 0 := by
  intro hp; rw [hp, Polynomial.eval_zero] at h; exact h rfl

private lemma certCubicOne_ne_zero : certCubicOne ≠ 0 :=
  poly_ne_zero_of_eval_zero (by rw [certCubicOne_eval]; norm_num)

private lemma certCubicTwo_ne_zero : certCubicTwo ≠ 0 :=
  poly_ne_zero_of_eval_zero (by rw [certCubicTwo_eval]; norm_num)

private lemma certQuadOne_ne_zero : certQuadOne ≠ 0 :=
  poly_ne_zero_of_eval_zero (by rw [certQuadOne_eval]; norm_num)

private lemma monic_cubic (b c d : ℝ) :
    (Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d).Monic := by
  have hdeg : (Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree ≤ 3 := by
    simpa using Polynomial.natDegree_cubic_le (a := (1 : ℝ)) (b := b) (c := c) (d := d)
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 3 hdeg ?_
  simp [Polynomial.coeff_X_pow]

private lemma monic_quad (b c : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).Monic := by
  have hdeg :
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 2 := by
    simpa using Polynomial.natDegree_quadratic_le (a := (1 : ℝ)) (b := b) (c := c)
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 hdeg ?_
  simp [Polynomial.coeff_X_pow]

private lemma certCubicOne_eq :
    certCubicOne = Polynomial.X ^ 3 + Polynomial.C (-25 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (46 : ℝ) * Polynomial.X + Polynomial.C (153 : ℝ) := by
  simp only [certCubicOne, map_neg, map_ofNat]; ring

private lemma certCubicTwo_eq :
    certCubicTwo = Polynomial.X ^ 3 + Polynomial.C (-7 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (-98 : ℝ) * Polynomial.X + Polynomial.C (-9 : ℝ) := by
  simp only [certCubicTwo, map_neg, map_ofNat]; ring

private lemma certQuadOne_eq :
    certQuadOne = Polynomial.X ^ 2 + Polynomial.C (-27 : ℝ) * Polynomial.X +
      Polynomial.C (98 : ℝ) := by
  simp only [certQuadOne, map_neg, map_ofNat]; ring

private lemma certCubicOne_exists_neg_root :
    ∃ a : ℝ, a ^ 3 + 25 * a ^ 2 + 46 * a - 153 = 0 ∧ 0 < a ∧ a < 421 / 250 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ certCubicOne.eval x) (Set.Icc (-(421 / 250 : ℝ)) 0) :=
    certCubicOne.continuous.continuousOn
  have ha : certCubicOne.eval (-(421 / 250 : ℝ)) < 0 := by rw [certCubicOne_eval]; norm_num
  have hb : 0 < certCubicOne.eval 0 := by rw [certCubicOne_eval]; norm_num
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by norm_num) hcont ⟨ha.le, hb.le⟩
  dsimp only at hr0
  have hr_lt0 : r < 0 := lt_of_le_of_ne hrIcc.2 fun h ↦ by rw [h] at hr0; linarith
  have hr_gt : -(421 / 250 : ℝ) < r :=
    lt_of_le_of_ne hrIcc.1 fun h ↦ by rw [← h] at hr0; linarith
  refine ⟨-r, ?_, neg_pos.mpr hr_lt0, neg_lt.mp hr_gt⟩
  rw [certCubicOne_eval] at hr0
  linarith [show (-r) ^ 3 + 25 * (-r) ^ 2 + 46 * (-r) - 153 =
    -(r ^ 3 - 25 * r ^ 2 + 46 * r + 153) by ring]

private lemma certCubicTwo_exists_neg_roots :
    ∃ b c : ℝ,
      b ^ 3 + 7 * b ^ 2 - 98 * b + 9 = 0 ∧
      c ^ 3 + 7 * c ^ 2 - 98 * c + 9 = 0 ∧
      0 < c ∧ c < 93 / 1000 ∧ 1 < b ∧ b < 6939 / 1000 := by
  have hcont : Continuous (fun x : ℝ ↦ certCubicTwo.eval x) := certCubicTwo.continuous
  have hc0 : certCubicTwo.eval (-(93 / 1000 : ℝ)) > 0 := by rw [certCubicTwo_eval]; norm_num
  have hc1 : certCubicTwo.eval 0 < 0 := by rw [certCubicTwo_eval]; norm_num
  obtain ⟨rc, hrcIcc, hrc0⟩ :=
    intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨hc1.le, hc0.le⟩
  dsimp only at hrc0
  have hrc_lt : rc < 0 := lt_of_le_of_ne hrcIcc.2 fun h ↦ by rw [h] at hrc0; linarith
  have hrc_gt : -(93 / 1000 : ℝ) < rc :=
    lt_of_le_of_ne hrcIcc.1 fun h ↦ by rw [← h] at hrc0; linarith
  have hb0 : certCubicTwo.eval (-(6939 / 1000 : ℝ)) < 0 := by rw [certCubicTwo_eval]; norm_num
  have hb1 : certCubicTwo.eval (-1) > 0 := by rw [certCubicTwo_eval]; norm_num
  obtain ⟨rb, hrbIcc, hrb0⟩ :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨hb0.le, hb1.le⟩
  dsimp only at hrb0
  have hrb_lt : rb < -1 := lt_of_le_of_ne hrbIcc.2 fun h ↦ by rw [h] at hrb0; linarith
  have hrb_gt : -(6939 / 1000 : ℝ) < rb :=
    lt_of_le_of_ne hrbIcc.1 fun h ↦ by rw [← h] at hrb0; linarith
  refine ⟨-rb, -rc, ?_, ?_, neg_pos.mpr hrc_lt, neg_lt.mp hrc_gt, by linarith, neg_lt.mp hrb_gt⟩
  · rw [certCubicTwo_eval] at hrb0
    linarith [show (-rb) ^ 3 + 7 * (-rb) ^ 2 - 98 * (-rb) + 9 =
      -(rb ^ 3 - 7 * rb ^ 2 - 98 * rb - 9) by ring]
  · rw [certCubicTwo_eval] at hrc0
    linarith [show (-rc) ^ 3 + 7 * (-rc) ^ 2 - 98 * (-rc) + 9 =
      -(rc ^ 3 - 7 * rc ^ 2 - 98 * rc - 9) by ring]

/-- The absolute value `a > 0` of the unique negative eigenvalue `-a` from the first cubic factor
`X^3 - 25 X^2 + 46 X + 153` of $J_0$. -/
noncomputable def pFourRootA : ℝ :=
  Classical.choose certCubicOne_exists_neg_root

/-- The absolute value `b > 1` of the larger-magnitude negative eigenvalue `-b` from the second
cubic factor `X^3 - 7 X^2 - 98 X - 9` of $J_0$. -/
noncomputable def pFourRootB : ℝ :=
  Classical.choose certCubicTwo_exists_neg_roots

/-- The absolute value `c ∈ (0, 93 / 1000)` of the smaller-magnitude negative eigenvalue `-c` from
the second cubic factor `X^3 - 7 X^2 - 98 X - 9` of $J_0$. -/
noncomputable def pFourRootC : ℝ :=
  Classical.choose (Classical.choose_spec certCubicTwo_exists_neg_roots)

/-- Specification of `pFourRootA` (`main.tex`, eq. (7)):
`a^3 + 25 a^2 + 46 a - 153 = 0` and `0 < a < 421 / 250`. -/
theorem pFourRootA_spec :
    pFourRootA ^ 3 + 25 * pFourRootA ^ 2 + 46 * pFourRootA - 153 = 0 ∧
      0 < pFourRootA ∧ pFourRootA < 421 / 250 :=
  Classical.choose_spec certCubicOne_exists_neg_root

/-- Specification of `pFourRootB` (`main.tex`, eq. (7)):
`b^3 + 7 b^2 - 98 b + 9 = 0` and `1 < b < 6939 / 1000`. -/
theorem pFourRootB_spec :
    pFourRootB ^ 3 + 7 * pFourRootB ^ 2 - 98 * pFourRootB + 9 = 0 ∧
      1 < pFourRootB ∧ pFourRootB < 6939 / 1000 := by
  have hs := Classical.choose_spec (Classical.choose_spec certCubicTwo_exists_neg_roots)
  exact ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

/-- Specification of `pFourRootC` (`main.tex`, eq. (7)):
`c^3 + 7 c^2 - 98 c + 9 = 0`, `0 < c < 93 / 1000`, and `c < pFourRootB`. -/
theorem pFourRootC_spec :
    pFourRootC ^ 3 + 7 * pFourRootC ^ 2 - 98 * pFourRootC + 9 = 0 ∧
      0 < pFourRootC ∧ pFourRootC < 93 / 1000 ∧ pFourRootC < pFourRootB := by
  have hs := Classical.choose_spec (Classical.choose_spec certCubicTwo_exists_neg_roots)
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, lt_trans hs.2.2.2.1 (by linarith [pFourRootB_spec.2.1])⟩

private lemma certCubicOne_roots :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ certCubicOne.roots = {-pFourRootA, r₁, r₂} := by
  have hcont : Continuous (fun x : ℝ ↦ certCubicOne.eval x) := certCubicOne.continuous
  have h4 : 0 < certCubicOne.eval 4 := by rw [certCubicOne_eval]; norm_num
  have h5 : certCubicOne.eval 5 < 0 := by rw [certCubicOne_eval]; norm_num
  have h23 : 0 < certCubicOne.eval 23 := by rw [certCubicOne_eval]; norm_num
  obtain ⟨r₁, hr₁Icc, hr₁0⟩ :=
    intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨h5.le, h4.le⟩
  obtain ⟨r₂, hr₂Icc, hr₂0⟩ :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨h5.le, h23.le⟩
  dsimp only at hr₁0 hr₂0
  have hr₁_pos : 0 < r₁ := by linarith [hr₁Icc.1]
  have hr₁_lt5 : r₁ < 5 := lt_of_le_of_ne hr₁Icc.2 fun h ↦ by rw [h] at hr₁0; linarith
  have hr₂_gt5 : 5 < r₂ := lt_of_le_of_ne hr₂Icc.1 fun h ↦ by rw [← h] at hr₂0; linarith
  have ha0 : certCubicOne.eval (-pFourRootA) = 0 := by
    rw [certCubicOne_eval]
    have ha := pFourRootA_spec.1
    linarith [show (-pFourRootA) ^ 3 - 25 * (-pFourRootA) ^ 2 + 46 * (-pFourRootA) + 153 =
      -(pFourRootA ^ 3 + 25 * pFourRootA ^ 2 + 46 * pFourRootA - 153) by ring]
  have hnegA : -pFourRootA < 0 := neg_neg_of_pos pFourRootA_spec.2.1
  have hne1 : -pFourRootA ≠ r₁ := ne_of_lt (lt_trans hnegA hr₁_pos)
  have hne2 : -pFourRootA ≠ r₂ := ne_of_lt (lt_trans hnegA (by linarith))
  have hne12 : r₁ ≠ r₂ := ne_of_lt (lt_trans hr₁_lt5 hr₂_gt5)
  let S : Finset ℝ := {-pFourRootA, r₁, r₂}
  have hcardS : S.card = 3 := by simp [S, hne1, hne2, hne12]
  have hdeg : certCubicOne.natDegree ≤ 3 := by
    rw [certCubicOne_eq]
    simpa using Polynomial.natDegree_cubic_le (a := (1 : ℝ)) (b := -25) (c := 46) (d := 153)
  have hroots : certCubicOne.roots = S.val := by
    refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ certCubicOne_ne_zero
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcardS]; exact hdeg
  refine ⟨r₁, r₂, hr₁_pos, by linarith, ?_⟩
  rw [hroots]
  simp [S, hne1, hne2, hne12]

private lemma certCubicTwo_roots :
    ∃ r₁ : ℝ, 0 < r₁ ∧ certCubicTwo.roots = {-pFourRootB, -pFourRootC, r₁} := by
  have hcont : Continuous (fun x : ℝ ↦ certCubicTwo.eval x) := certCubicTwo.continuous
  have h0 : certCubicTwo.eval 0 < 0 := by rw [certCubicTwo_eval]; norm_num
  have h15 : 0 < certCubicTwo.eval 15 := by rw [certCubicTwo_eval]; norm_num
  obtain ⟨r₁, hr₁Icc, hr₁0⟩ :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨h0.le, h15.le⟩
  dsimp only at hr₁0
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁Icc.1 fun h ↦ by rw [← h] at hr₁0; linarith
  have hb0 : certCubicTwo.eval (-pFourRootB) = 0 := by
    rw [certCubicTwo_eval]
    have hb := pFourRootB_spec.1
    linarith [show (-pFourRootB) ^ 3 - 7 * (-pFourRootB) ^ 2 - 98 * (-pFourRootB) - 9 =
      -(pFourRootB ^ 3 + 7 * pFourRootB ^ 2 - 98 * pFourRootB + 9) by ring]
  have hc0 : certCubicTwo.eval (-pFourRootC) = 0 := by
    rw [certCubicTwo_eval]
    have hc := pFourRootC_spec.1
    linarith [show (-pFourRootC) ^ 3 - 7 * (-pFourRootC) ^ 2 - 98 * (-pFourRootC) - 9 =
      -(pFourRootC ^ 3 + 7 * pFourRootC ^ 2 - 98 * pFourRootC + 9) by ring]
  have hcb := pFourRootC_spec.2.2.2
  have hc_pos := pFourRootC_spec.2.1
  have hneBC : -pFourRootB ≠ -pFourRootC := ne_of_lt (neg_lt_neg hcb)
  have hneBr : -pFourRootB ≠ r₁ := ne_of_lt (lt_trans (neg_lt_zero.mpr (by linarith)) hr₁_pos)
  have hneCr : -pFourRootC ≠ r₁ := ne_of_lt (lt_trans (neg_lt_zero.mpr hc_pos) hr₁_pos)
  let S : Finset ℝ := {-pFourRootB, -pFourRootC, r₁}
  have hcardS : S.card = 3 := by simp [S, hneBC, hneBr, hneCr]
  have hdeg : certCubicTwo.natDegree ≤ 3 := by
    rw [certCubicTwo_eq]
    simpa using Polynomial.natDegree_cubic_le (a := (1 : ℝ)) (b := -7) (c := -98) (d := -9)
  have hroots : certCubicTwo.roots = S.val := by
    refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ certCubicTwo_ne_zero
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcardS]; exact hdeg
  refine ⟨r₁, hr₁_pos, ?_⟩
  rw [hroots]
  simp [S, hneBC, hneBr, hneCr]

private lemma certQuadOne_roots :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ certQuadOne.roots = {r₁, r₂} := by
  have hcont : Continuous (fun x : ℝ ↦ certQuadOne.eval x) := certQuadOne.continuous
  have h0 : 0 < certQuadOne.eval 0 := by rw [certQuadOne_eval]; norm_num
  have h5 : certQuadOne.eval 5 < 0 := by rw [certQuadOne_eval]; norm_num
  have h25 : 0 < certQuadOne.eval 25 := by rw [certQuadOne_eval]; norm_num
  obtain ⟨r₁, hr₁Icc, hr₁0⟩ :=
    intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨h5.le, h0.le⟩
  obtain ⟨r₂, hr₂Icc, hr₂0⟩ :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨h5.le, h25.le⟩
  dsimp only at hr₁0 hr₂0
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁Icc.1 fun h ↦ by rw [← h] at hr₁0; linarith
  have hr₁_lt5 : r₁ < 5 := lt_of_le_of_ne hr₁Icc.2 fun h ↦ by rw [h] at hr₁0; linarith
  have hr₂_gt5 : 5 < r₂ := lt_of_le_of_ne hr₂Icc.1 fun h ↦ by rw [← h] at hr₂0; linarith
  have hne : r₁ ≠ r₂ := ne_of_lt (lt_trans hr₁_lt5 hr₂_gt5)
  let S : Finset ℝ := {r₁, r₂}
  have hcardS : S.card = 2 := by simp [S, hne]
  have hdeg : certQuadOne.natDegree ≤ 2 := by
    rw [certQuadOne_eq]
    simpa using Polynomial.natDegree_quadratic_le (a := (1 : ℝ)) (b := -27) (c := 98)
  have hroots : certQuadOne.roots = S.val := by
    refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ certQuadOne_ne_zero
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hcardS]; exact hdeg
  refine ⟨r₁, r₂, hr₁_pos, by linarith, ?_⟩
  rw [hroots]
  simp [S, hne]

private lemma charpoly_pFourCertGraphZero_roots
    [DecidableRel pFourCertGraphZero.Adj] :
    ∃ r₁ r₂ s₁ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ 0 < s₁ ∧
      (pFourCertGraphZero.adjMatrix ℝ).charpoly.roots =
        (32 : ℕ) • ({-1} : Multiset ℝ) +
          {-pFourRootA, r₁, r₂, -pFourRootB, -pFourRootC, s₁} := by
  obtain ⟨r₁, r₂, hr₁_pos, hr₂_pos, hroots1⟩ := certCubicOne_roots
  obtain ⟨s₁, hs₁_pos, hroots2⟩ := certCubicTwo_roots
  refine ⟨r₁, r₂, s₁, hr₁_pos, hr₂_pos, hs₁_pos, ?_⟩
  rw [charpoly_pFourCertGraphZero]
  change ((Polynomial.X + 1) ^ 32 * certCubicOne * certCubicTwo).roots = _
  have hX1 : (Polynomial.X + 1 : ℝ[X]) ^ 32 ≠ 0 :=
    pow_ne_zero 32 (poly_ne_zero_of_eval_zero (by simp))
  have hm1 : (Polynomial.X + 1 : ℝ[X]) ^ 32 * certCubicOne ≠ 0 :=
    mul_ne_zero hX1 certCubicOne_ne_zero
  have hm2 : (Polynomial.X + 1 : ℝ[X]) ^ 32 * certCubicOne * certCubicTwo ≠ 0 :=
    mul_ne_zero hm1 certCubicTwo_ne_zero
  rw [Polynomial.roots_mul hm2, Polynomial.roots_mul hm1, Polynomial.roots_pow,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
    Polynomial.roots_X_add_C, hroots1, hroots2, add_assoc]
  simp only [Multiset.insert_eq_cons]
  rfl

private lemma charpoly_pFourCertGraphOne_roots
    [DecidableRel pFourCertGraphOne.Adj] :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      (pFourCertGraphOne.adjMatrix ℝ).charpoly.roots =
        (34 : ℕ) • ({-1} : Multiset ℝ) + {-7, 14, r₁, r₂} := by
  obtain ⟨r₁, r₂, hr₁_pos, hr₂_pos, hrootsQ⟩ := certQuadOne_roots
  refine ⟨r₁, r₂, hr₁_pos, hr₂_pos, ?_⟩
  rw [charpoly_pFourCertGraphOne]
  change ((Polynomial.X + 1) ^ 34 * (Polynomial.X + 7) * (Polynomial.X - 14) *
    certQuadOne).roots = _
  have hX1 : (Polynomial.X + 1 : ℝ[X]) ^ 34 ≠ 0 :=
    pow_ne_zero 34 (poly_ne_zero_of_eval_zero (by simp))
  have hX7 : (Polynomial.X + 7 : ℝ[X]) ≠ 0 := poly_ne_zero_of_eval_zero (by simp)
  have hX14 : (Polynomial.X - 14 : ℝ[X]) ≠ 0 := poly_ne_zero_of_eval_zero (by simp)
  have hm1 : (Polynomial.X + 1 : ℝ[X]) ^ 34 * (Polynomial.X + 7) ≠ 0 := mul_ne_zero hX1 hX7
  have hm2 : (Polynomial.X + 1 : ℝ[X]) ^ 34 * (Polynomial.X + 7) * (Polynomial.X - 14) ≠ 0 :=
    mul_ne_zero hm1 hX14
  have hm3 : (Polynomial.X + 1 : ℝ[X]) ^ 34 * (Polynomial.X + 7) * (Polynomial.X - 14) *
      certQuadOne ≠ 0 :=
    mul_ne_zero hm2 certQuadOne_ne_zero
  rw [Polynomial.roots_mul hm3, Polynomial.roots_mul hm2, Polynomial.roots_mul hm1,
    Polynomial.roots_pow,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
    show (Polynomial.X + 7 : ℝ[X]) = Polynomial.X + Polynomial.C (7 : ℝ) by
      rw [← Polynomial.C_ofNat 7],
    show (Polynomial.X - 14 : ℝ[X]) = Polynomial.X - Polynomial.C (14 : ℝ) by
      rw [← Polynomial.C_ofNat 14],
    Polynomial.roots_X_add_C, Polynomial.roots_X_add_C, Polynomial.roots_X_sub_C, hrootsQ,
    add_assoc, add_assoc]
  simp only [Multiset.insert_eq_cons]
  rfl

/-- Exact fourth negative energy of $J_0$ (`main.tex`, Section 5):
`negEnergy pFourCertGraphZero 4 = 32 + pFourRootA ^ 4 + pFourRootB ^ 4 + pFourRootC ^ 4`. -/
theorem negEnergy_pFourCertGraphZero_four :
    negEnergy pFourCertGraphZero 4 =
      32 + pFourRootA ^ 4 + pFourRootB ^ 4 + pFourRootC ^ 4 := by
  classical
  obtain ⟨r₁, r₂, s₁, hr₁_pos, hr₂_pos, hs₁_pos, hroots⟩ := charpoly_pFourCertGraphZero_roots
  rw [negEnergy_eq_sum_charpoly_roots, hroots]
  have hna : -pFourRootA < 0 := neg_lt_zero.mpr pFourRootA_spec.2.1
  have hnb : -pFourRootB < 0 := neg_lt_zero.mpr (by linarith [pFourRootB_spec.2.1])
  have hnc : -pFourRootC < 0 := neg_lt_zero.mpr pFourRootC_spec.2.1
  have hn1 : (-1 : ℝ) < 0 := by norm_num
  have hr₁_not : ¬ r₁ < 0 := not_lt_of_gt hr₁_pos
  have hr₂_not : ¬ r₂ < 0 := not_lt_of_gt hr₂_pos
  have hs₁_not : ¬ s₁ < 0 := not_lt_of_gt hs₁_pos
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    nsmul_eq_mul, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, hn1, hna, hnb, hnc, hr₁_not, hr₂_not, hs₁_not,
    ↓reduceIte, neg_neg]
  norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- Exact fourth negative energy of $J_1$ (`main.tex`, Section 5):
`negEnergy pFourCertGraphOne 4 = 34 + 7 ^ 4`. -/
theorem negEnergy_pFourCertGraphOne_four :
    negEnergy pFourCertGraphOne 4 = 34 + 7 ^ 4 := by
  classical
  obtain ⟨r₁, r₂, hr₁_pos, hr₂_pos, hroots⟩ := charpoly_pFourCertGraphOne_roots
  rw [negEnergy_eq_sum_charpoly_roots, hroots]
  have hn1 : (-1 : ℝ) < 0 := by norm_num
  have hn7 : (-7 : ℝ) < 0 := by norm_num
  have h14 : ¬ (14 : ℝ) < 0 := by norm_num
  have hr₁_not : ¬ r₁ < 0 := not_lt_of_gt hr₁_pos
  have hr₂_not : ¬ r₂ < 0 := not_lt_of_gt hr₂_pos
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    nsmul_eq_mul, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, hn1, hn7, h14, hr₁_not, hr₂_not, ↓reduceIte,
    neg_neg]
  norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-! ### 4. Fourth Spectral Moment Difference and Rational $p = 4$ Certificate -/

private lemma trace_pow_four_eq_sum_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 4).trace =
      (((G.adjMatrix ℝ).charpoly.roots).map (fun x : ℝ ↦ x ^ 4)).sum := by
  rw [SimpleGraph.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow G 4,
    G.roots_charpoly_adjMatrix_real, Multiset.map_map, Function.comp_def,
    Finset.sum_eq_multiset_sum]

private lemma cubic_sum_pow_four (b c d x₁ x₂ x₃ : ℝ)
    (hf : (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
      (Polynomial.X - Polynomial.C x₃) =
      Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C c * Polynomial.X + Polynomial.C d) :
    x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 =
      b ^ 4 - 4 * b ^ 2 * c + 2 * c ^ 2 + 4 * b * d := by
  have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hf
  have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hf
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hf
  have hprod :
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
        (Polynomial.X - Polynomial.C x₃) =
      Polynomial.X ^ 3 + Polynomial.C (-(x₁ + x₂ + x₃)) * Polynomial.X ^ 2 +
        Polynomial.C (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * Polynomial.X +
        Polynomial.C (-(x₁ * x₂ * x₃)) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hprod] at hc2 hc1 hc0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X, mul_ite, mul_one, mul_zero] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  rw [← hc2, ← hc1, ← hc0]
  ring

private lemma quad_sum_pow_four (b c x₁ x₂ : ℝ)
    (hf : (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) =
      Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) :
    x₁ ^ 4 + x₂ ^ 4 = b ^ 4 - 4 * b ^ 2 * c + 2 * c ^ 2 := by
  have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hf
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hf
  have hprod :
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) =
      Polynomial.X ^ 2 + Polynomial.C (-(x₁ + x₂)) * Polynomial.X + Polynomial.C (x₁ * x₂) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hprod] at hc1 hc0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X, mul_ite, mul_one, mul_zero] at hc1 hc0
  norm_num at hc1 hc0
  rw [← hc1, ← hc0]
  ring

/-- Fourth-moment difference (`main.tex`, Section 5):
`((pFourCertGraphOne.adjMatrix ℝ) ^ 4).trace -`
`  ((pFourCertGraphZero.adjMatrix ℝ) ^ 4).trace = 74`. -/
theorem trace_adjMatrix_pFourCert_pow_four_sub
    [DecidableRel pFourCertGraphZero.Adj] [DecidableRel pFourCertGraphOne.Adj] :
    ((pFourCertGraphOne.adjMatrix ℝ) ^ 4).trace -
      ((pFourCertGraphZero.adjMatrix ℝ) ^ 4).trace = 74 := by
  obtain ⟨r₁, r₂, _, _, hroots1⟩ := certCubicOne_roots
  obtain ⟨s₁, _, hroots2⟩ := certCubicTwo_roots
  obtain ⟨q₁, q₂, _, _, hrootsQ⟩ := certQuadOne_roots
  have hdeg1 : certCubicOne.natDegree = 3 := by
    have hc := certCubicOne.card_roots'
    rw [hroots1] at hc
    have hle : certCubicOne.natDegree ≤ 3 := by
      rw [certCubicOne_eq]
      simpa using Polynomial.natDegree_cubic_le (a := (1 : ℝ)) (b := -25) (c := 46) (d := 153)
    have hcard : ({-pFourRootA, r₁, r₂} : Multiset ℝ).card = 3 := by simp
    omega
  have hdeg2 : certCubicTwo.natDegree = 3 := by
    have hc := certCubicTwo.card_roots'
    rw [hroots2] at hc
    have hle : certCubicTwo.natDegree ≤ 3 := by
      rw [certCubicTwo_eq]
      simpa using Polynomial.natDegree_cubic_le (a := (1 : ℝ)) (b := -7) (c := -98) (d := -9)
    have hcard : ({-pFourRootB, -pFourRootC, s₁} : Multiset ℝ).card = 3 := by simp
    omega
  have hdegQ : certQuadOne.natDegree = 2 := by
    have hc := certQuadOne.card_roots'
    rw [hrootsQ] at hc
    have hle : certQuadOne.natDegree ≤ 2 := by
      rw [certQuadOne_eq]
      simpa using Polynomial.natDegree_quadratic_le (a := (1 : ℝ)) (b := -27) (c := 98)
    have hcard : ({q₁, q₂} : Multiset ℝ).card = 2 := by simp
    omega
  have hf1 : (Polynomial.X - Polynomial.C (-pFourRootA)) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) =
      Polynomial.X ^ 3 + Polynomial.C (-25 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (46 : ℝ) * Polynomial.X + Polynomial.C (153 : ℝ) := by
    have h : (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) certCubicOne.roots).prod =
        certCubicOne :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (by rw [certCubicOne_eq]; exact monic_cubic _ _ _) (by rw [hroots1, hdeg1]; simp)
    rw [hroots1] at h
    simpa [Multiset.insert_eq_cons, mul_assoc, certCubicOne_eq] using h
  have hf2 : (Polynomial.X - Polynomial.C (-pFourRootB)) *
      (Polynomial.X - Polynomial.C (-pFourRootC)) * (Polynomial.X - Polynomial.C s₁) =
      Polynomial.X ^ 3 + Polynomial.C (-7 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (-98 : ℝ) * Polynomial.X + Polynomial.C (-9 : ℝ) := by
    have h : (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) certCubicTwo.roots).prod =
        certCubicTwo :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (by rw [certCubicTwo_eq]; exact monic_cubic _ _ _) (by rw [hroots2, hdeg2]; simp)
    rw [hroots2] at h
    simpa [Multiset.insert_eq_cons, mul_assoc, certCubicTwo_eq] using h
  have hfQ : (Polynomial.X - Polynomial.C q₁) * (Polynomial.X - Polynomial.C q₂) =
      Polynomial.X ^ 2 + Polynomial.C (-27 : ℝ) * Polynomial.X + Polynomial.C (98 : ℝ) := by
    have h : (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) certQuadOne.roots).prod =
        certQuadOne :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (by rw [certQuadOne_eq]; exact monic_quad _ _) (by rw [hrootsQ, hdegQ]; simp)
    rw [hrootsQ] at h
    simpa [Multiset.insert_eq_cons, mul_assoc, certQuadOne_eq] using h
  have hs1 := cubic_sum_pow_four (-25) 46 153 (-pFourRootA) r₁ r₂ hf1
  have hs2 := cubic_sum_pow_four (-7) (-98) (-9) (-pFourRootB) (-pFourRootC) s₁ hf2
  have hsQ := quad_sum_pow_four (-27) 98 q₁ q₂ hfQ
  have hm1 : (Polynomial.X + 1 : ℝ[X]) ^ 32 * certCubicOne ≠ 0 :=
    mul_ne_zero (pow_ne_zero 32 (poly_ne_zero_of_eval_zero (by simp))) certCubicOne_ne_zero
  have hm2 : (Polynomial.X + 1 : ℝ[X]) ^ 32 * certCubicOne * certCubicTwo ≠ 0 :=
    mul_ne_zero hm1 certCubicTwo_ne_zero
  have hroots0 : (pFourCertGraphZero.adjMatrix ℝ).charpoly.roots =
      (32 : ℕ) • ({-1} : Multiset ℝ) + certCubicOne.roots + certCubicTwo.roots := by
    rw [charpoly_pFourCertGraphZero]
    change ((Polynomial.X + 1) ^ 32 * certCubicOne * certCubicTwo).roots = _
    rw [Polynomial.roots_mul hm2, Polynomial.roots_mul hm1, Polynomial.roots_pow,
      show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.roots_X_add_C]
  have hX1' : (Polynomial.X + 1 : ℝ[X]) ^ 34 ≠ 0 :=
    pow_ne_zero 34 (poly_ne_zero_of_eval_zero (by simp))
  have hm1' : (Polynomial.X + 1 : ℝ[X]) ^ 34 * (Polynomial.X + 7) ≠ 0 :=
    mul_ne_zero hX1' (poly_ne_zero_of_eval_zero (by simp))
  have hm2' : (Polynomial.X + 1 : ℝ[X]) ^ 34 * (Polynomial.X + 7) * (Polynomial.X - 14) ≠ 0 :=
    mul_ne_zero hm1' (poly_ne_zero_of_eval_zero (by simp))
  have hm3' : (Polynomial.X + 1 : ℝ[X]) ^ 34 * (Polynomial.X + 7) * (Polynomial.X - 14) *
      certQuadOne ≠ 0 :=
    mul_ne_zero hm2' certQuadOne_ne_zero
  have hroots1' : (pFourCertGraphOne.adjMatrix ℝ).charpoly.roots =
      (34 : ℕ) • ({-1} : Multiset ℝ) + {-7, 14} + certQuadOne.roots := by
    rw [charpoly_pFourCertGraphOne]
    change ((Polynomial.X + 1) ^ 34 * (Polynomial.X + 7) * (Polynomial.X - 14) *
      certQuadOne).roots = _
    rw [Polynomial.roots_mul hm3', Polynomial.roots_mul hm2', Polynomial.roots_mul hm1',
      Polynomial.roots_pow,
      show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
      show (Polynomial.X + 7 : ℝ[X]) = Polynomial.X + Polynomial.C (7 : ℝ) by
        rw [← Polynomial.C_ofNat 7],
      show (Polynomial.X - 14 : ℝ[X]) = Polynomial.X - Polynomial.C (14 : ℝ) by
        rw [← Polynomial.C_ofNat 14],
      Polynomial.roots_X_add_C, Polynomial.roots_X_add_C, Polynomial.roots_X_sub_C]
    simp [Multiset.insert_eq_cons, add_assoc]
  rw [trace_pow_four_eq_sum_roots pFourCertGraphOne,
    trace_pow_four_eq_sum_roots pFourCertGraphZero,
    hroots1', hroots0, hroots1, hroots2, hrootsQ]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    nsmul_eq_mul, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  rw [show q₁ ^ 4 + q₂ ^ 4 = (-27) ^ 4 - 4 * (-27) ^ 2 * 98 + 2 * 98 ^ 2 from hsQ,
    show (-pFourRootA) ^ 4 + (r₁ ^ 4 + r₂ ^ 4) =
      (-25) ^ 4 - 4 * (-25) ^ 2 * 46 + 2 * 46 ^ 2 + 4 * (-25) * 153 by linarith,
    show (-pFourRootB) ^ 4 + ((-pFourRootC) ^ 4 + s₁ ^ 4) =
      (-7) ^ 4 - 4 * (-7) ^ 2 * (-98) + 2 * (-98) ^ 2 + 4 * (-7) * (-9) by linarith]
  norm_num

/-- Exact difference of positive $4$-energies for $J_1$ and $J_0$ (`main.tex`, Section 5):
`posEnergy pFourCertGraphOne 4 - posEnergy pFourCertGraphZero 4 =`
`pFourRootA ^ 4 + pFourRootB ^ 4 + pFourRootC ^ 4 - 2329`. -/
theorem posEnergy_pFourCert_sub_eq :
    posEnergy pFourCertGraphOne 4 - posEnergy pFourCertGraphZero 4 =
      pFourRootA ^ 4 + pFourRootB ^ 4 + pFourRootC ^ 4 - 2329 := by
  classical
  have h0 := posEnergy_four_add_negEnergy_four_eq_trace_pow_four pFourCertGraphZero
  have h1 := posEnergy_four_add_negEnergy_four_eq_trace_pow_four pFourCertGraphOne
  have htr := trace_adjMatrix_pFourCert_pow_four_sub
  rw [negEnergy_pFourCertGraphZero_four] at h0
  rw [negEnergy_pFourCertGraphOne_four] at h1
  linarith

/-- Explicit rational certificate at $p = 4$ (`main.tex`, eq. (8)):
`posEnergy pFourCertGraphOne 4 - posEnergy pFourCertGraphZero 4 <`
`  -1281106782111 / 500000000000`. -/
theorem posEnergy_pFourCert_sub_lt :
    posEnergy pFourCertGraphOne 4 - posEnergy pFourCertGraphZero 4 <
      -(1281106782111 : ℝ) / 500000000000 := by
  rw [posEnergy_pFourCert_sub_eq]
  have ha0 : 0 ≤ pFourRootA := pFourRootA_spec.2.1.le
  have ha1 : pFourRootA < 421 / 250 := pFourRootA_spec.2.2
  have hb0 : 0 ≤ pFourRootB := by linarith [pFourRootB_spec.2.1]
  have hb1 : pFourRootB < 6939 / 1000 := pFourRootB_spec.2.2
  have hc0 : 0 ≤ pFourRootC := pFourRootC_spec.2.1.le
  have hc1 : pFourRootC < 93 / 1000 := pFourRootC_spec.2.2.1
  have ha4 : pFourRootA ^ 4 < (421 / 250 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ ha1 ha0 (by norm_num)
  have hb4 : pFourRootB ^ 4 < (6939 / 1000 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hb1 hb0 (by norm_num)
  have hc4 : pFourRootC ^ 4 < (93 / 1000 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hc1 hc0 (by norm_num)
  norm_num at ha4 hb4 hc4
  linarith

/-- Strict decrease of positive $4$-energy under adding the edge `s(chainU, chainV)` to the
explicit $38$-vertex graph $J_0$. -/
theorem posEnergy_pFourCertGraphOne_lt :
    posEnergy pFourCertGraphOne 4 < posEnergy pFourCertGraphZero 4 := by
  linarith [posEnergy_pFourCert_sub_lt]

end Papers.arxiv_2609_13476
