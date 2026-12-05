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
public import Papers.arxiv_2609_13476.FailureInterval

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-Exponent Counterexample Pair $H_{4,4,2}^{(0)}$ and $H_{4,4,2}^{(1)}$ on $[1, 2]$

This module formalizes in Lean with standard Lean axioms an explicit $10$-vertex counterexample
pair $(H_{4,4,2}^{(0)}, H_{4,4,2}^{(1)})$ proving failure of edge-addition monotonicity for
positive $p$-energy on the entire low-exponent interval $1 \le p \le 2$. Combined with the main
theorem for $p > 2$, this covers every real exponent $p \ge 1$ unconditionally under standard Lean
axioms (supporting `cor:allp` in Koyar Afrasyab, *"Edge-addition monotonicity of positive
$p$-energy fails for every $p \ge 1$"*, `arXiv:2609.13476`, lines 61–67).

## Main declarations

- **Graphs**:
  - `Papers.arxiv_2609_13476.tenGraphZero`, `Papers.arxiv_2609_13476.tenGraphOne`,
  - `Papers.arxiv_2609_13476.card_tenGraphVertex`,
  - `Papers.arxiv_2609_13476.connected_tenGraphZero`,
  - `Papers.arxiv_2609_13476.not_adj_tenGraphZero_chainU_chainV`.
- **Folded quotient blocks and exact characteristic polynomials**:
  - `Papers.arxiv_2609_13476.tenEvenBlock`, `Papers.arxiv_2609_13476.tenOddBlock`,
  - `Papers.arxiv_2609_13476.charpoly_chainQuotientMatrix_two_four`,
  - `Papers.arxiv_2609_13476.charpoly_adjMatrix_tenGraphZero`,
  - `Papers.arxiv_2609_13476.charpoly_adjMatrix_tenGraphOne`.
- **Positive eigenvalues, exponential polynomial, and failure on $[1, 2]$**:
  - `Papers.arxiv_2609_13476.tenPosEigenvalues_strict_ordering`,
  - `Papers.arxiv_2609_13476.posEnergy_tenGraphOne_sub_tenGraphZero`,
  - `Papers.arxiv_2609_13476.posEnergy_tenGraphOne_lt_of_one_le_le_two`.

## Source correspondence

- Supports `main.tex`, Corollary  (lines 61–67) on $1 \le p \le 2$ via the
  chain construction $H_{4,4,2}^{(0)}, H_{4,4,2}^{(1)}$ and the generalized Descartes rule
  (`lem:descartes`, `card_zeros_rpow_sum_le_signVariations`).

## Formalization Notes

None.
-/

public section

open scoped Polynomial Matrix Topology

namespace Papers.arxiv_2609_13476

/-! ### 1. The $10$-Vertex Pair $H_{4,4,2}^{(0)}$ and $H_{4,4,2}^{(1)}$ -/

section TenGraphs

/-- The $10$-vertex chain graph $H_{4,4,2}^{(0)}$ on `ChainVertex 2 4`. -/
abbrev tenGraphZero : SimpleGraph (ChainVertex 2 4) := chainGraphZero 4 4 2

/-- The $10$-vertex chain graph $H_{4,4,2}^{(1)} = H_{4,4,2}^{(0)} + uv$. -/
abbrev tenGraphOne : SimpleGraph (ChainVertex 2 4) := chainGraphOne 4 4 2

/-- `ChainVertex 2 4` has cardinality `10`. -/
theorem card_tenGraphVertex : Fintype.card (ChainVertex 2 4) = 10 := by
  rw [card_chainVertex]

/-- The $10$-vertex graph $H_{4,4,2}^{(0)}$ is connected. -/
theorem connected_tenGraphZero : tenGraphZero.Connected :=
  connected_chainGraphZero (by omega) (by omega) (by omega)

/-- The endpoints `chainU` and `chainV` are nonadjacent in $H_{4,4,2}^{(0)}$. -/
theorem not_adj_tenGraphZero_chainU_chainV : ¬ tenGraphZero.Adj chainU chainV :=
  not_adj_chainGraphZero_chainU_chainV 4 4 2

/-- The endpoints `chainU` and `chainV` are adjacent in $H_{4,4,2}^{(1)}$. -/
theorem adj_tenGraphOne_chainU_chainV : tenGraphOne.Adj chainU chainV := by
  rw [tenGraphOne, chainGraphOne_eq_generalChainGraphOne]
  exact adj_generalChainGraphOne_chainU_chainV 4 2 _

end TenGraphs

/-! ### 2. Folded $2 \times 2$ Quotient Blocks and Exact Characteristic Polynomials -/

section TenCharpoly

/-- The reflection-even $2 \times 2$ folded quotient block on `(0 + 3, 1 + 2)`. -/
def tenEvenBlock (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![t, 2], ![2, 7]]

/-- Definitional matrix entries for `tenEvenBlock`. -/
theorem tenEvenBlock_def (t : ℝ) : tenEvenBlock t = Matrix.of ![![t, 2], ![2, 7]] := by rfl

/-- The reflection-odd $2 \times 2$ folded quotient block on `(0 - 3, 1 - 2)`. -/
def tenOddBlock (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-t, 2], ![2, -1]]

/-- Definitional matrix entries for `tenOddBlock`. -/
theorem tenOddBlock_def (t : ℝ) : tenOddBlock t = Matrix.of ![![-t, 2], ![2, -1]] := by rfl

private def tenBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1], ![1, 0, -1, 0]]

private noncomputable def tenBasisInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 / 2, 0, 0, 1 / 2], ![0, 1 / 2, 1 / 2, 0],
    ![1 / 2, 0, 0, -(1 / 2)], ![0, 1 / 2, -(1 / 2), 0]]

private lemma tenBasis_det_ne_zero : tenBasis.det ≠ 0 := fun hdet ↦ by
  have hmul : tenBasis * tenBasisInv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [tenBasis, tenBasisInv] <;> norm_num
  have h1 : (tenBasis * tenBasisInv).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hdet, zero_mul] at h1
  exact zero_ne_one h1

private lemma chainQuotientMatrix_two_four_eq (t : ℝ) :
    chainQuotientMatrix 2 4 4 t =
      Matrix.of ![![0, 2, 0, t], ![2, 3, 4, 0], ![0, 4, 3, 2], ![t, 0, 2, 0]] := by
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0b (j : Fin 2) :
      chainQuotientMatrix 2 4 4 t 0 ⟨j.val + 1, by omega⟩ = if j.val = 0 then 2 else 0 := by
    rw [chainQuotientMatrix_zero_block, h4]
  have hb0 (i : Fin 2) :
      chainQuotientMatrix 2 4 4 t ⟨i.val + 1, by omega⟩ 0 = if i.val = 0 then 2 else 0 := by
    rw [chainQuotientMatrix_block_zero, h4]
  have h3b (j : Fin 2) :
      chainQuotientMatrix 2 4 4 t ⟨2 + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
        if j.val = 1 then 2 else 0 := by
    rw [chainQuotientMatrix_last_block, h4]
  have hb3 (i : Fin 2) :
      chainQuotientMatrix 2 4 4 t ⟨i.val + 1, by omega⟩ ⟨2 + 1, by omega⟩ =
        if i.val = 1 then 2 else 0 := by
    rw [chainQuotientMatrix_block_last, h4]
  have hbb (i j : Fin 2) :
      chainQuotientMatrix 2 4 4 t ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
        if i = j then 3 else if (SimpleGraph.pathGraph 2).Adj i j then 4 else 0 := by
    rw [chainQuotientMatrix_block_block]; norm_num
  ext p q
  fin_cases p <;> fin_cases q <;>
    first
    | exact (chainQuotientMatrix_zero_zero 2 4 4 t).trans (by simp)
    | exact (chainQuotientMatrix_zero_last 2 4 4 t).trans (by simp)
    | exact (chainQuotientMatrix_last_zero 2 4 4 t).trans (by simp)
    | exact (chainQuotientMatrix_last_last 2 4 4 t).trans (by simp)
    | simpa using h0b 0 | simpa using h0b 1
    | simpa using hb0 0 | simpa using hb0 1
    | simpa using h3b 0 | simpa using h3b 1
    | simpa using hb3 0 | simpa using hb3 1
    | simpa [SimpleGraph.pathGraph_adj] using hbb 0 0
    | simpa [SimpleGraph.pathGraph_adj] using hbb 0 1
    | simpa [SimpleGraph.pathGraph_adj] using hbb 1 0
    | simpa [SimpleGraph.pathGraph_adj] using hbb 1 1

private def tenBlockModel (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (tenEvenBlock t) 0 0 (tenOddBlock t))

private lemma tenBlockModel_eq (t : ℝ) :
    tenBlockModel t =
      Matrix.of ![![t, 2, 0, 0], ![2, 7, 0, 0], ![0, 0, -t, 2], ![0, 0, 2, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tenBlockModel, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv,
      Fin.addCases, tenEvenBlock, tenOddBlock, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private lemma chainQuotientMatrix_mul_tenBasis (t : ℝ) :
    chainQuotientMatrix 2 4 4 t * tenBasis = tenBasis * tenBlockModel t := by
  rw [chainQuotientMatrix_two_four_eq, tenBlockModel_eq]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [tenBasis] <;> ring

/-- Block factorization of the $4 \times 4$ quotient charpoly for $H_{4,4,2}^{(t)}$:
`(chainQuotientMatrix 2 4 4 t).charpoly = (tenEvenBlock t).charpoly * (tenOddBlock t).charpoly`. -/
theorem charpoly_chainQuotientMatrix_two_four (t : ℝ) :
    (chainQuotientMatrix 2 4 4 t).charpoly =
      (tenEvenBlock t).charpoly * (tenOddBlock t).charpoly := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul tenBasis_det_ne_zero
    (chainQuotientMatrix_mul_tenBasis t),
    tenBlockModel, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Characteristic polynomial of `tenEvenBlock 0` is `X^2 - 7*X - 4`. -/
theorem charpoly_tenEvenBlock_zero :
    (tenEvenBlock 0).charpoly = Polynomial.X ^ 2 - 7 * Polynomial.X - 4 := by
  rw [tenEvenBlock_def, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.of_apply, Polynomial.C_ofNat]; ring

/-- Characteristic polynomial of `tenEvenBlock 1` is `X^2 - 8*X + 3`. -/
theorem charpoly_tenEvenBlock_one :
    (tenEvenBlock 1).charpoly = Polynomial.X ^ 2 - 8 * Polynomial.X + 3 := by
  rw [tenEvenBlock_def, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.of_apply, Polynomial.C_ofNat]

/-- Characteristic polynomial of `tenOddBlock 0` is `X^2 + X - 4`. -/
theorem charpoly_tenOddBlock_zero :
    (tenOddBlock 0).charpoly = Polynomial.X ^ 2 + Polynomial.X - 4 := by
  rw [tenOddBlock_def, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.of_apply, Polynomial.C_ofNat]; ring

/-- Characteristic polynomial of `tenOddBlock 1` is `X^2 + 2*X - 3`. -/
theorem charpoly_tenOddBlock_one :
    (tenOddBlock 1).charpoly = Polynomial.X ^ 2 + 2 * Polynomial.X - 3 := by
  rw [tenOddBlock_def, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.of_apply, Polynomial.C_ofNat]; ring

/-- Exact characteristic polynomial of $H_{4,4,2}^{(0)}$. -/
theorem charpoly_adjMatrix_tenGraphZero [DecidableRel tenGraphZero.Adj] :
    (tenGraphZero.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 6 * (Polynomial.X ^ 2 - 7 * Polynomial.X - 4) *
        (Polynomial.X ^ 2 + Polynomial.X - 4) := by
  rw [charpoly_adjMatrix_chainGraphZero_self (k := 2) (n := 4) (by omega) (by omega),
    charpoly_chainQuotientMatrix_two_four, charpoly_tenEvenBlock_zero,
    charpoly_tenOddBlock_zero]
  norm_num; ring

/-- Exact characteristic polynomial of $H_{4,4,2}^{(1)}$. -/
theorem charpoly_adjMatrix_tenGraphOne [DecidableRel tenGraphOne.Adj] :
    (tenGraphOne.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 6 * (Polynomial.X ^ 2 - 8 * Polynomial.X + 3) *
        (Polynomial.X ^ 2 + 2 * Polynomial.X - 3) := by
  rw [charpoly_adjMatrix_chainGraphOne_self (k := 2) (n := 4) (by omega) (by omega),
    charpoly_chainQuotientMatrix_two_four, charpoly_tenEvenBlock_one,
    charpoly_tenOddBlock_one]
  norm_num; ring

end TenCharpoly

/-! ### 3. Roots, Rational Bounds, Ordering, and Exponential-Polynomial Difference -/

section TenSpectrum

private lemma sqrt_bounds_of_sq {n : ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hlo : a ^ 2 < n) (hhi : n < b ^ 2) :
    a < Real.sqrt n ∧ Real.sqrt n < b :=
  ⟨by rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) hlo,
   by rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt hn hhi⟩

/-- Rational bounds `36 / 10 < √13 < 361 / 100`. -/
theorem sqrt_thirteen_bounds : 36 / 10 < Real.sqrt 13 ∧ Real.sqrt 13 < 361 / 100 :=
  sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Rational bounds `41 / 10 < √17 < 413 / 100`. -/
theorem sqrt_seventeen_bounds : 41 / 10 < Real.sqrt 17 ∧ Real.sqrt 17 < 413 / 100 :=
  sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Rational bounds `806 / 100 < √65 < 807 / 100`. -/
theorem sqrt_sixtyFive_bounds : 806 / 100 < Real.sqrt 65 ∧ Real.sqrt 65 < 807 / 100 :=
  sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma quad_ne_zero_and_roots (b c r₁ r₂ : ℝ)
    (hsum : r₁ + r₂ = -b) (hprod : r₁ * r₂ = c) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : ℝ[X]) ≠ 0 ∧
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).roots = {r₁, r₂} := by
  have hfac : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : ℝ[X]) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have hb : Polynomial.C b = -(Polynomial.C r₁ + Polynomial.C r₂) := by
      rw [← map_add, hsum, map_neg, neg_neg]
    have hc : Polynomial.C c = Polynomial.C r₁ * Polynomial.C r₂ := by
      rw [← map_mul, hprod]
    rw [hb, hc]; ring
  have hne : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : ℝ[X]) ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero
  refine ⟨hne, ?_⟩
  rw [hfac, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.monic_X_sub_C r₁).ne_zero (Polynomial.monic_X_sub_C r₂).ne_zero),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma mul_pow_six_quad_roots (b₁ c₁ r₁ s₁ b₂ c₂ r₂ s₂ : ℝ)
    (hs1 : r₁ + s₁ = -b₁) (hp1 : r₁ * s₁ = c₁)
    (hs2 : r₂ + s₂ = -b₂) (hp2 : r₂ * s₂ = c₂) :
    ((Polynomial.X + 1) ^ 6 *
      (Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C c₁) *
      (Polynomial.X ^ 2 + Polynomial.C b₂ * Polynomial.X + Polynomial.C c₂) : ℝ[X]).roots =
      6 • ({(-1 : ℝ)} : Multiset ℝ) + {r₁, s₁, r₂, s₂} := by
  have hxp : (Polynomial.X + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  obtain ⟨hne1, hr1⟩ := quad_ne_zero_and_roots b₁ c₁ r₁ s₁ hs1 hp1
  obtain ⟨hne2, hr2⟩ := quad_ne_zero_and_roots b₂ c₂ r₂ s₂ hs2 hp2
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hxp) hne1) hne2),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 6 hxp) hne1), Polynomial.roots_pow,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
    Polynomial.roots_X_add_C, hr1, hr2]
  simp only [Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add, add_assoc]

private lemma roots_charpoly_tenGraphZero [DecidableRel tenGraphZero.Adj] :
    (tenGraphZero.adjMatrix ℝ).charpoly.roots =
      6 • ({(-1 : ℝ)} : Multiset ℝ) +
        {(7 - Real.sqrt 65) / 2, (7 + Real.sqrt 65) / 2,
          (-1 - Real.sqrt 17) / 2, (Real.sqrt 17 - 1) / 2} := by
  rw [charpoly_adjMatrix_tenGraphZero,
    show (Polynomial.X ^ 2 - 7 * Polynomial.X - 4 : ℝ[X]) =
      Polynomial.X ^ 2 + Polynomial.C (-7) * Polynomial.X + Polynomial.C (-4) by
      simp [Polynomial.C_ofNat]; ring,
    show (Polynomial.X ^ 2 + Polynomial.X - 4 : ℝ[X]) =
      Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C (-4) by
      simp [Polynomial.C_ofNat]; ring]
  exact mul_pow_six_quad_roots (-7) (-4) _ _ 1 (-4) _ _ (by ring)
    (by linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65)]) (by ring)
    (by linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)])

private lemma roots_charpoly_tenGraphOne [DecidableRel tenGraphOne.Adj] :
    (tenGraphOne.adjMatrix ℝ).charpoly.roots =
      6 • ({(-1 : ℝ)} : Multiset ℝ) +
        {4 - Real.sqrt 13, 4 + Real.sqrt 13, -3, 1} := by
  rw [charpoly_adjMatrix_tenGraphOne,
    show (Polynomial.X ^ 2 - 8 * Polynomial.X + 3 : ℝ[X]) =
      Polynomial.X ^ 2 + Polynomial.C (-8) * Polynomial.X + Polynomial.C 3 by
      simp [Polynomial.C_ofNat]; ring,
    show (Polynomial.X ^ 2 + 2 * Polynomial.X - 3 : ℝ[X]) =
      Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C (-3) by
      simp [Polynomial.C_ofNat]; ring]
  exact mul_pow_six_quad_roots (-8) 3 _ _ 2 (-3) (-3) 1 (by ring)
    (by linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]) (by norm_num) (by norm_num)

/-- Strict ordering of the five positive eigenvalues of $H_{4,4,2}^{(0)}$ and $H_{4,4,2}^{(1)}$:
`0 < 4 - √13 < 1 < (√17 - 1) / 2 < (7 + √65) / 2 < 4 + √13`. -/
theorem tenPosEigenvalues_strict_ordering :
    0 < 4 - Real.sqrt 13 ∧
      4 - Real.sqrt 13 < 1 ∧
      1 < (Real.sqrt 17 - 1) / 2 ∧
      (Real.sqrt 17 - 1) / 2 < (7 + Real.sqrt 65) / 2 ∧
      (7 + Real.sqrt 65) / 2 < 4 + Real.sqrt 13 := by
  obtain ⟨h13_lo, h13_hi⟩ := sqrt_thirteen_bounds
  obtain ⟨h17_lo, h17_hi⟩ := sqrt_seventeen_bounds
  obtain ⟨h65_lo, h65_hi⟩ := sqrt_sixtyFive_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exponential-polynomial formula for `posEnergy tenGraphOne p - posEnergy tenGraphZero p`:
`(4 - √13) ^ p + 1 - ((√17 - 1) / 2) ^ p - ((7 + √65) / 2) ^ p + (4 + √13) ^ p`. -/
theorem posEnergy_tenGraphOne_sub_tenGraphZero (p : ℝ) :
    posEnergy tenGraphOne p - posEnergy tenGraphZero p =
      (4 - Real.sqrt 13) ^ p + 1 - ((Real.sqrt 17 - 1) / 2) ^ p -
        ((7 + Real.sqrt 65) / 2) ^ p + (4 + Real.sqrt 13) ^ p := by
  classical
  have hord := tenPosEigenvalues_strict_ordering
  obtain ⟨_, _⟩ := sqrt_thirteen_bounds
  obtain ⟨h17_lo, _⟩ := sqrt_seventeen_bounds
  obtain ⟨h65_lo, _⟩ := sqrt_sixtyFive_bounds
  have h0_sum : posEnergy tenGraphZero p =
      ((7 + Real.sqrt 65) / 2) ^ p + ((Real.sqrt 17 - 1) / 2) ^ p := by
    rw [posEnergy_eq_sum_charpoly_roots, roots_charpoly_tenGraphZero]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, nsmul_eq_mul, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte,
      show ¬ (0 : ℝ) < (7 - Real.sqrt 65) / 2 by linarith,
      show ¬ (0 : ℝ) < (-1 - Real.sqrt 17) / 2 by linarith,
      show (0 : ℝ) < (7 + Real.sqrt 65) / 2 by linarith,
      show (0 : ℝ) < (Real.sqrt 17 - 1) / 2 by linarith]
    ring
  have h1_sum : posEnergy tenGraphOne p =
      (4 - Real.sqrt 13) ^ p + (4 + Real.sqrt 13) ^ p + 1 := by
    rw [posEnergy_eq_sum_charpoly_roots, roots_charpoly_tenGraphOne]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, nsmul_eq_mul, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte,
      show ¬ (0 : ℝ) < (-3 : ℝ) by norm_num, hord.1,
      show (0 : ℝ) < 4 + Real.sqrt 13 by linarith,
      show (0 : ℝ) < (1 : ℝ) by norm_num, Real.one_rpow]
    ring
  rw [h1_sum, h0_sum]; ring

end TenSpectrum

/-! ### 4. Strict Negativity on $[1, 2]$ via Generalized Descartes Rule -/

section LowExponentFailure

private noncomputable def tenDiff (p : ℝ) : ℝ :=
  posEnergy tenGraphOne p - posEnergy tenGraphZero p

private lemma tenDiff_eq_rpow_sum (p : ℝ) :
    tenDiff p =
      ∑ i : Fin 5,
        (![(1 : ℝ), 1, -1, -1, 1] i) *
          (![4 - Real.sqrt 13, 1, (Real.sqrt 17 - 1) / 2,
              (7 + Real.sqrt 65) / 2, 4 + Real.sqrt 13] i) ^ p := by
  rw [tenDiff, posEnergy_tenGraphOne_sub_tenGraphZero, Fin.sum_univ_five]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow]; ring

private lemma continuous_tenDiff : Continuous tenDiff := by
  have hord := tenPosEigenvalues_strict_ordering
  change Continuous fun p ↦ posEnergy tenGraphOne p - posEnergy tenGraphZero p
  simp_rw [posEnergy_tenGraphOne_sub_tenGraphZero]
  exact ((((Real.continuous_const_rpow hord.1.ne').add continuous_const).sub
    (Real.continuous_const_rpow (by linarith))).sub
    (Real.continuous_const_rpow (by linarith))).add
    (Real.continuous_const_rpow (by linarith))

private lemma tenDiff_atMostTwoZeros :
    ∀ S : Finset ℝ, (∀ s ∈ S, tenDiff s = 0) → S.card ≤ 2 := by
  intro S hS
  have hord := tenPosEigenvalues_strict_ordering
  let c : Fin 5 → ℝ := ![1, 1, -1, -1, 1]
  let a : Fin 5 → ℝ :=
    ![4 - Real.sqrt 13, 1, (Real.sqrt 17 - 1) / 2, (7 + Real.sqrt 65) / 2, 4 + Real.sqrt 13]
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> dsimp [a] <;> linarith
  have ha_mono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [a] <;> linarith
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> dsimp [c] <;> norm_num
  have hbound := card_zeros_rpow_sum_le_signVariations (r := 5) (by omega) ha_pos ha_mono hc_ne
    (S := S) fun s hs ↦ by rw [← tenDiff_eq_rpow_sum]; exact hS s hs
  have hsv : (List.ofFn c).signVariations = 2 := by
    have hlist : List.ofFn c = [(1 : ℝ), 1, -1, -1, 1] := rfl
    rw [hlist,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton,
      sign_pos (by norm_num : (0 : ℝ) < 1), sign_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  omega

private lemma tenDiff_zero_pos : 0 < tenDiff 0 := by
  rw [tenDiff, posEnergy_tenGraphOne_sub_tenGraphZero]
  norm_num [Real.rpow_zero]

private lemma tenDiff_one_neg : tenDiff 1 < 0 := by
  rw [tenDiff, posEnergy_tenGraphOne_sub_tenGraphZero]
  obtain ⟨h17_lo, _⟩ := sqrt_seventeen_bounds
  obtain ⟨h65_lo, _⟩ := sqrt_sixtyFive_bounds
  simp only [Real.rpow_one]
  linarith

private lemma tenDiff_two_neg : tenDiff 2 < 0 := by
  rw [tenDiff, posEnergy_tenGraphOne_sub_tenGraphZero]
  obtain ⟨_, h17_hi⟩ := sqrt_seventeen_bounds
  obtain ⟨h65_lo, _⟩ := sqrt_sixtyFive_bounds
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hpow : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x ↦ by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 2
  simp only [hpow]
  have hlin : (4 - Real.sqrt 13) ^ 2 + 1 - ((Real.sqrt 17 - 1) / 2) ^ 2 -
      ((7 + Real.sqrt 65) / 2) ^ 2 + (4 + Real.sqrt 13) ^ 2 =
      26 - 7 / 2 * Real.sqrt 65 + 1 / 2 * Real.sqrt 17 := by
    linarith [h13, h17, h65]
  linarith

private lemma tenDiff_three_pos : 0 < tenDiff 3 := by
  rw [tenDiff, posEnergy_tenGraphOne_sub_tenGraphZero]
  obtain ⟨_, h17_hi⟩ := sqrt_seventeen_bounds
  obtain ⟨_, h65_hi⟩ := sqrt_sixtyFive_bounds
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hpow : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x ↦ by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 3
  simp only [hpow]
  have hsum : (4 - Real.sqrt 13) ^ 3 + (4 + Real.sqrt 13) ^ 3 + 1 = 441 := by
    calc (4 - Real.sqrt 13) ^ 3 + (4 + Real.sqrt 13) ^ 3 + 1
        = 128 + 24 * Real.sqrt 13 ^ 2 + 1 := by ring
      _ = 441 := by rw [h13]; norm_num
  have h65_bd : ((7 + Real.sqrt 65) / 2) ^ 3 < (1507 / 200 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have h17_bd : ((Real.sqrt 17 - 1) / 2) ^ 3 < (313 / 200 : ℝ) ^ 3 := by
    have h17_nn : 0 ≤ (Real.sqrt 17 - 1) / 2 := by
      linarith [sqrt_seventeen_bounds.1]
    exact pow_lt_pow_left₀ (by linarith) h17_nn (by norm_num)
  norm_num at h65_bd h17_bd
  linarith

private lemma exists_zero_Ioo_tenDiff {a b : ℝ} (hab : a < b)
    (hopp : (tenDiff a < 0 ∧ 0 < tenDiff b) ∨ (tenDiff b < 0 ∧ 0 < tenDiff a)) :
    ∃ z ∈ Set.Ioo a b, tenDiff z = 0 := by
  rcases hopp with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Icc hab.le continuous_tenDiff.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hz.2 fun h ↦ by subst h; linarith⟩, hz0⟩
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Icc' hab.le continuous_tenDiff.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hz.2 fun h ↦ by subst h; linarith⟩, hz0⟩

/-- **Low-exponent counterexample on $[1, 2]$**: for every real exponent $p \in [1, 2]$,
`posEnergy tenGraphOne p < posEnergy tenGraphZero p`. -/
theorem posEnergy_tenGraphOne_lt_of_one_le_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    posEnergy tenGraphOne p < posEnergy tenGraphZero p := by
  rw [← sub_lt_zero]
  change tenDiff p < 0
  obtain ⟨z₁, hz₁_mem, hz₁⟩ :=
    exists_zero_Ioo_tenDiff (by norm_num : (0 : ℝ) < 1)
      (Or.inr ⟨tenDiff_one_neg, tenDiff_zero_pos⟩)
  obtain ⟨z₂, hz₂_mem, hz₂⟩ :=
    exists_zero_Ioo_tenDiff (by norm_num : (2 : ℝ) < 3)
      (Or.inl ⟨tenDiff_two_neg, tenDiff_three_pos⟩)
  have hne : ∀ q ∈ Set.Icc (1 : ℝ) 2, tenDiff q ≠ 0 := fun q hq hq0 ↦ by
    let S : Finset ℝ := {z₁, q, z₂}
    have h12 : z₁ ≠ q := by linarith [hz₁_mem.2, hq.1]
    have h13 : z₁ ≠ z₂ := by linarith [hz₁_mem.2, hz₂_mem.1]
    have h23 : q ≠ z₂ := by linarith [hq.2, hz₂_mem.1]
    have hcard : S.card = 3 := by simp [S, Finset.card_insert_of_notMem, h12, h13, h23]
    have hle := tenDiff_atMostTwoZeros S fun s hs ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    omega
  by_contra hge; push Not at hge
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hp1 continuous_tenDiff.continuousOn
    ⟨tenDiff_one_neg.le, hge⟩
  exact hne z ⟨hz_mem.1, hz_mem.2.trans hp2⟩ hz0

end LowExponentFailure

end Papers.arxiv_2609_13476
