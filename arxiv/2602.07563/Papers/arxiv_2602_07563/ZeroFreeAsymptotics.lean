module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2602_07563.RationalRecursion

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Zero-Free Disks for $k \le 3$ and Large-$(m, n)$ Asymptotics

This module formalizes in Lean with standard axioms Janson's rational comparison function, the
zero-free disk of $F_{k,m,n}(t)$ for $k \le 3$, rescaled triangular polynomial limits as
$m \to \infty$ and $\min(m, n) \to \infty$, root clustering via Rouché's theorem, and the core
finiteness theorem for counterexamples at fixed $k$ from Johan Wästlund, *Moment generating
functions in combinatorial optimization: Bipartite matching* (`arXiv:2602.07563v1`).

## Main declarations

* `Papers.arxiv_2602_07563.jansonRat`, `Papers.arxiv_2602_07563.mgfRat_one_eq_jansonRat`,
  `Papers.arxiv_2602_07563.mgfRat_two_eq_jansonRat`,
  `Papers.arxiv_2602_07563.mgfRat_three_ne_jansonRat_three`: Janson's function $J_{k,m,n}(t)$.
* `Papers.arxiv_2602_07563.numPoly3`, `Papers.arxiv_2602_07563.jansonNumPoly3`,
  `Papers.arxiv_2602_07563.denPoly3`, `Papers.arxiv_2602_07563.mgfRat_three_zeroFree`:
  explicit rational form of $F_{3,m,n}(t)$ and zero-freeness on $|t| \le mn / 3$ via Rouché.
* `Papers.arxiv_2602_07563.rescaledDenPoly`, `Papers.arxiv_2602_07563.rescaledNumPoly`,
  `Papers.arxiv_2602_07563.limitDenPoly`, `Papers.arxiv_2602_07563.limitNumPoly`,
  `Papers.arxiv_2602_07563.jointLimitNumPoly`: rescaled triangular polynomials and limits.
* `Papers.arxiv_2602_07563.rootMultiplicity_jointLimitNumPoly`,
  `Papers.arxiv_2602_07563.root_clustering_joint`,
  `Papers.arxiv_2602_07563.finite_m_with_zero_in_closedDisk`,
  `Papers.arxiv_2602_07563.eventually_unreducedNumPoly_zeroFree_joint`,
  `Papers.arxiv_2602_07563.finite_pairs_with_zero_in_closedDisk_of_symm`.

## Source correspondence

* Section `\ref{S:zf3}` and Proposition `\ref{P:zeroFree3}`: `jansonRat`,
  `mgfRat_one_eq_jansonRat`, `mgfRat_one_zeroFree`, `mgfRat_two_eq_jansonRat`,
  `mgfRat_two_eq`, `mgfRat_two_zeroFree`, `mgfRat_three_ne_jansonRat_three`, `numPoly3`,
  `jansonNumPoly3`, `denPoly3`, `mgfRat_three_eq_div`, `numPoly3_sub_jansonNumPoly3`,
  `norm_numPoly3_sub_lt_jansonNumPoly3`, `mgfRat_three_zeroFree` (with `-2 * X ^ 3` matching
  the factored $P_J(t) = (mn - 2t)((m - 1)n - t)(m(n - 1) - t)$ and $P(t) - P_J(t) = -t^2$).
* Section 4.4 (`\eqref{Qlimit}`--`\eqref{informal}`) and Proposition `\ref{P:finitely}`:
  `rescaledDenPoly`, `rescaledNumPoly`, `limitDenPoly`, `limitNumPoly`,
  `tendsto_rescaledDenPoly_coeff`, `tendsto_rescaledNumPoly_coeff`,
  `tendsto_normalizedRescaledNumPoly_coeff`, `tendsto_mul_pow_eval_zero_ghostTriangularRat`,
  `tendsto_rescaledUnreducedNumPoly_coeff`, `jointLimitNumPoly`,
  `tendsto_rescaledUnreducedNumPoly_coeff_joint`, `rootMultiplicity_jointLimitNumPoly`,
  `eventually_unreducedNumPoly_zeroFree_m`, `finite_m_with_zero_in_closedDisk`,
  `eventually_unreducedNumPoly_zeroFree_joint`, `root_clustering_joint`,
  `finite_pairs_with_zero_in_closedDisk_of_symm`.
-/

public section

open scoped Polynomial Topology
open Filter Metric Set

namespace Papers.arxiv_2602_07563

/-! ### 0. Polynomial Step Equations for `triangularNumPoly` -/

private noncomputable def linFac (k : ℕ) (m n : ℂ) (i' j' : ℕ) : ℂ[X] :=
  1 - Polynomial.C (((i' - j' : ℕ) : ℂ) / ((n - (k : ℂ) + (i' : ℂ)) * (m - (j' : ℂ)))) *
    Polynomial.X
private noncomputable def rowCof (k : ℕ) (m n : ℂ) (i j : ℕ) : ℂ[X] :=
  ∏ j' ∈ Finset.range j, linFac k m n (i + 1) j'
private noncomputable def colCof (k : ℕ) (m n : ℂ) (i j : ℕ) : ℂ[X] :=
  ∏ i' ∈ Finset.Icc (j + 1) i, linFac k m n i' j
private theorem one_sub_C_mul_X_ne_zero (c : ℂ) : (1 : ℂ[X]) - Polynomial.C c * Polynomial.X ≠ 0 :=
  fun h ↦ by simpa using congrArg (Polynomial.eval 0) h
private theorem linFac_ne_zero (k : ℕ) (m n : ℂ) (i' j' : ℕ) : linFac k m n i' j' ≠ 0 :=
  one_sub_C_mul_X_ne_zero _
private theorem rowCof_ne_zero (k : ℕ) (m n : ℂ) (i j : ℕ) : rowCof k m n i j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ linFac_ne_zero _ _ _ _ _
private theorem colCof_ne_zero (k : ℕ) (m n : ℂ) (i j : ℕ) : colCof k m n i j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ linFac_ne_zero _ _ _ _ _

private theorem algebraMap_linFac (k : ℕ) (m n : ℂ) (i' j' : ℕ) :
    algebraMap ℂ[X] (RatFunc ℂ) (linFac k m n i' j') =
      1 - RatFunc.C (((i' - j' : ℕ) : ℂ) /
        ((m - (j' : ℂ)) * (n - (k : ℂ) + (i' : ℂ)))) * RatFunc.X := by
  rw [linFac, map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; congr 3; ring
private theorem triangularDenPoly_succ_right_eq (k : ℕ) (m n : ℂ) (i j' : ℕ) :
    triangularDenPoly k m n i (j' + 1) =
      colCof k m n i (j' + 1) * triangularDenPoly k m n i j' := by
  rw [triangularDenPoly_def, Finset.prod_range_succ, ← triangularDenPoly_def, mul_comm, colCof]; rfl
private theorem triangularDenPoly_succ_left_eq (k : ℕ) (m n : ℂ) {i j : ℕ} (hji : j ≤ i) :
    triangularDenPoly k m n (i + 1) j =
      rowCof k m n i (j + 1) * triangularDenPoly k m n i j := by
  rw [triangularDenPoly_def, triangularDenPoly_def, rowCof, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j' hj' ↦ ?_
  rw [Finset.mem_range] at hj'
  rw [Finset.prod_Icc_succ_top (by omega : j' + 1 ≤ i + 1), mul_comm]; rfl
private theorem eq_of_algebraMap_div_eq {P₁ P₂ Q : ℂ[X]} (hQ : Q ≠ 0)
    (h : algebraMap ℂ[X] (RatFunc ℂ) P₁ / algebraMap ℂ[X] (RatFunc ℂ) Q =
      algebraMap ℂ[X] (RatFunc ℂ) P₂ / algebraMap ℂ[X] (RatFunc ℂ) Q) : P₁ = P₂ :=
  IsFractionRing.injective ℂ[X] (RatFunc ℂ) ((div_left_inj₀ (RatFunc.algebraMap_ne_zero hQ)).mp h)

private theorem triangularNumPoly_zero_zero (k : ℕ) (m n : ℂ) :
    triangularNumPoly k m n 0 0 = 1 := by
  have h := ghostTriangularRat_eq_div_triangularPoly k m n (i := 0) (j := 0) le_rfl
  rw [ghostTriangularRat_zero_zero, show triangularDenPoly k m n 0 0 = 1 by
    simp [triangularDenPoly_def], map_one, div_one] at h
  exact IsFractionRing.injective ℂ[X] (RatFunc ℂ) (by simpa using h.symm)
private theorem triangularNumPoly_succ_zero (k : ℕ) (m n : ℂ) (i : ℕ) :
    triangularNumPoly k m n (i + 1) 0 = Polynomial.C (1 / m) * triangularNumPoly k m n i 0 := by
  refine eq_of_algebraMap_div_eq (triangularDenPoly_ne_zero k m n (i + 1) 0) ?_
  have hd0 : triangularDenPoly k m n (i + 1) 0 =
      linFac k m n (i + 1) 0 * triangularDenPoly k m n i 0 := by
    rw [triangularDenPoly_succ_left_eq k m n (Nat.zero_le i), rowCof, Finset.prod_range_one]
  rw [← ghostTriangularRat_eq_div_triangularPoly k m n (Nat.zero_le (i + 1)),
    ghostTriangularRat_succ_zero, ghostTriangularRat_eq_div_triangularPoly k m n (Nat.zero_le i),
    hd0]
  have hlin : algebraMap ℂ[X] (RatFunc ℂ) (linFac k m n (i + 1) 0) =
      1 - RatFunc.C (((i + 1 : ℕ) : ℂ) / (m * (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) * RatFunc.X := by
    simpa using algebraMap_linFac k m n (i + 1) 0
  have hlin0 := RatFunc.algebraMap_ne_zero (linFac_ne_zero k m n (i + 1) 0)
  have hden0 := RatFunc.algebraMap_ne_zero (triangularDenPoly_ne_zero k m n i 0)
  simp only [← hlin, map_mul, RatFunc.algebraMap_C]; field_simp
private theorem triangularNumPoly_succ_of_le (k : ℕ) (m n : ℂ) {i j : ℕ} (hj1 : 1 ≤ j)
    (hji : j ≤ i) : triangularNumPoly k m n (i + 1) j =
      Polynomial.C (1 / (m - (j : ℂ))) * rowCof k m n i j * triangularNumPoly k m n i j +
        Polynomial.C (((i + 2 - j : ℕ) : ℂ) / (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) * Polynomial.X *
          colCof k m n i j * triangularNumPoly k m n (i + 1) (j - 1) +
        rowCof k m n i j * colCof k m n i j * triangularNumPoly k m n i (j - 1) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  refine eq_of_algebraMap_div_eq (triangularDenPoly_ne_zero k m n (i + 1) (j' + 1)) ?_
  rw [← ghostTriangularRat_eq_div_triangularPoly k m n (by omega : j' + 1 ≤ i + 1),
    ghostTriangularRat_succ_of_le k m n (by omega : 1 ≤ j' + 1) hji, Nat.add_sub_cancel,
    ghostTriangularRat_eq_div_triangularPoly k m n hji,
    ghostTriangularRat_eq_div_triangularPoly k m n (by omega : j' ≤ i),
    ghostTriangularRat_eq_div_triangularPoly k m n (by omega : j' ≤ i + 1)]
  have hd1 : triangularDenPoly k m n (i + 1) (j' + 1) =
      linFac k m n (i + 1) (j' + 1) * rowCof k m n i (j' + 1) *
        triangularDenPoly k m n i (j' + 1) := by
    rw [triangularDenPoly_succ_left_eq k m n hji, rowCof, Finset.prod_range_succ, ← rowCof,
      mul_comm (rowCof k m n i (j' + 1)), mul_assoc]
  have hlin0 := RatFunc.algebraMap_ne_zero (linFac_ne_zero k m n (i + 1) (j' + 1))
  have hrow0 := RatFunc.algebraMap_ne_zero (rowCof_ne_zero k m n i (j' + 1))
  have hcol0 := RatFunc.algebraMap_ne_zero (colCof_ne_zero k m n i (j' + 1))
  have hden0 := RatFunc.algebraMap_ne_zero (triangularDenPoly_ne_zero k m n i j')
  rw [hd1, triangularDenPoly_succ_right_eq k m n i j',
    triangularDenPoly_succ_left_eq k m n (by omega : j' ≤ i),
    ← algebraMap_linFac k m n (i + 1) (j' + 1)]
  simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp
private theorem triangularNumPoly_succ_self (k : ℕ) (m n : ℂ) (i : ℕ) :
    triangularNumPoly k m n (i + 1) (i + 1) =
      Polynomial.C (1 / (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) * Polynomial.X *
          triangularNumPoly k m n (i + 1) i +
        rowCof k m n i (i + 1) * triangularNumPoly k m n i i := by
  refine eq_of_algebraMap_div_eq (triangularDenPoly_ne_zero k m n (i + 1) (i + 1)) ?_
  have hd_self : triangularDenPoly k m n (i + 1) (i + 1) = triangularDenPoly k m n (i + 1) i := by
    rw [triangularDenPoly_succ_right_eq, colCof, Finset.Icc_eq_empty (by omega), Finset.prod_empty,
      one_mul]
  rw [← ghostTriangularRat_eq_div_triangularPoly k m n le_rfl, ghostTriangularRat_succ_self,
    ghostTriangularRat_eq_div_triangularPoly k m n le_rfl,
    ghostTriangularRat_eq_div_triangularPoly k m n (Nat.le_succ i), hd_self,
    triangularDenPoly_succ_left_eq k m n le_rfl]
  have hrow0 := RatFunc.algebraMap_ne_zero (rowCof_ne_zero k m n i (i + 1))
  have hden0 := RatFunc.algebraMap_ne_zero (triangularDenPoly_ne_zero k m n i i)
  simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp
private theorem cast_sub_ne_zero {a b : ℕ} (h : b < a) : (a : ℂ) - (b : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))

/-! ### 1. Janson's Rational Function and the Cases $k = 1, 2$ -/

/-- Janson's rational comparison function $J_{k,m,n}(t)$, defined as the quotient of
`defaultDenPoly (k - 1) m n` by `defaultDenPoly k m n` in `RatFunc ℂ`. -/
noncomputable def jansonRat (k m n : ℕ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (defaultDenPoly (k - 1) m n) /
    algebraMap ℂ[X] (RatFunc ℂ) (defaultDenPoly k m n)

/-- Unfolding lemma for `jansonRat`. -/
theorem jansonRat_def (k m n : ℕ) :
    jansonRat k m n = algebraMap ℂ[X] (RatFunc ℂ) (defaultDenPoly (k - 1) m n) /
      algebraMap ℂ[X] (RatFunc ℂ) (defaultDenPoly k m n) := by rfl

private theorem defaultDenPoly_one (m n : ℕ) :
    defaultDenPoly 1 m n = 1 - Polynomial.C (1 / ((m : ℂ) * (n : ℂ))) * Polynomial.X := by
  rw [defaultDenPoly_def,
    show (Finset.range 1 ×ˢ Finset.range 1).filter (fun p ↦ p.1 + p.2 < 1) = {(0, 0)} by decide]
  simp
private theorem defaultDenPoly_two (m n : ℕ) : defaultDenPoly 2 m n =
      (1 - Polynomial.C (2 / ((m : ℂ) * (n : ℂ))) * Polynomial.X) *
        (1 - Polynomial.C (1 / (((m - 1 : ℕ) : ℂ) * (n : ℂ))) * Polynomial.X) *
        (1 - Polynomial.C (1 / ((m : ℂ) * ((n - 1 : ℕ) : ℂ))) * Polynomial.X) := by
  rw [defaultDenPoly_def,
    show (Finset.range 2 ×ˢ Finset.range 2).filter (fun p ↦ p.1 + p.2 < 2) =
      {(0, 0), (1, 0), (0, 1)} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat]; rw [← mul_assoc]
private theorem triangularNumPoly_one_one (k : ℕ) (m n : ℂ) : triangularNumPoly k m n 1 1 = 1 := by
  apply Polynomial.funext; intro z; rw [triangularNumPoly_succ_self, triangularNumPoly_succ_zero,
    triangularNumPoly_zero_zero, rowCof, Finset.prod_range_one, linFac]
  simp only [Nat.sub_zero, zero_add, Nat.cast_zero, Nat.cast_one, sub_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, one_div, mul_inv_rev]; ring

/-- For $k = 1$ and $1 \le m, n$, `mgfRat 1 m n` agrees with Janson's function `jansonRat 1 m n`. -/
theorem mgfRat_one_eq_jansonRat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mgfRat 1 m n = jansonRat 1 m n := by
  rw [mgfRat_eq_div_defaultDenPoly hm hn, unreducedNumPoly_def, triangularNumPoly_one_one,
    jansonRat_def, Nat.sub_self, show defaultDenPoly 0 m n = 1 by simp [defaultDenPoly_def]]

/-- Explicit rational formula $F_{1,m,n}(t) = 1 / (1 - t / (mn))$ for $1 \le m$ and $1 \le n$. -/
theorem mgfRat_one_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mgfRat 1 m n = 1 / (1 - RatFunc.C (1 / ((m : ℂ) * (n : ℂ))) * RatFunc.X) := by
  rw [mgfRat_one_eq_jansonRat hm hn, jansonRat_def, Nat.sub_self,
    show defaultDenPoly 0 m n = 1 by simp [defaultDenPoly_def], defaultDenPoly_one, map_one,
    map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- For $1 \le m$ and $1 \le n$, the reduced numerator of `mgfRat 1 m n` has no complex zeros. -/
theorem mgfRat_one_zeroFree {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (z : ℂ) :
    (mgfRat 1 m n).num.eval z ≠ 0 := fun hz ↦ by
  have hev := eval_unreducedNumPoly_eq_zero_of_num_eval_eq_zero hm hn hz
  rw [unreducedNumPoly_def, triangularNumPoly_one_one, Polynomial.eval_one] at hev
  exact one_ne_zero hev

private theorem triangularNumPoly_two_two (k : ℕ) (m n : ℂ) (hm0 : m ≠ 0) (hm1 : m - 1 ≠ 0)
    (hN2 : n - (k : ℂ) + 2 ≠ 0) : triangularNumPoly k m n 2 2 =
      1 - Polynomial.C (1 / (m * (n - (k : ℂ) + 2))) * Polynomial.X := by
  apply Polynomial.funext; intro z; rw [triangularNumPoly_succ_self,
    triangularNumPoly_succ_of_le k m n (i := 1) (j := 1) le_rfl le_rfl, Nat.sub_self,
    triangularNumPoly_one_one]
  simp only [triangularNumPoly_succ_zero, triangularNumPoly_zero_zero, rowCof, colCof,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1), Finset.prod_empty, linFac, Nat.sub_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]; field_simp; ring
private theorem unreducedNumPoly_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    unreducedNumPoly 2 m n = defaultDenPoly 1 m n := by
  have hN2 : (n : ℂ) - ((2 : ℕ) : ℂ) + 2 ≠ 0 := by
    rw [show (n : ℂ) - ((2 : ℕ) : ℂ) + 2 = (n : ℂ) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [unreducedNumPoly_def, triangularNumPoly_two_two 2 (m : ℂ) (n : ℂ)
    (Nat.cast_ne_zero.mpr (by omega)) (by simpa using cast_sub_ne_zero (by omega : 1 < m)) hN2,
    defaultDenPoly_one, show (n : ℂ) - ((2 : ℕ) : ℂ) + 2 = (n : ℂ) by push_cast; ring]

/-- For $k = 2$ and $2 \le m, n$, `mgfRat 2 m n` agrees with Janson's function `jansonRat 2 m n`. -/
theorem mgfRat_two_eq_jansonRat {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    mgfRat 2 m n = jansonRat 2 m n := by
  rw [mgfRat_eq_div_defaultDenPoly hm hn, unreducedNumPoly_two hm hn, jansonRat_def]

/-- Explicit rational formula for `mgfRat 2 m n` for $2 \le m$ and $2 \le n$. -/
theorem mgfRat_two_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : mgfRat 2 m n =
    algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C (1 / ((m : ℂ) * (n : ℂ))) * Polynomial.X) /
      algebraMap ℂ[X] (RatFunc ℂ)
        ((1 - Polynomial.C (2 / ((m : ℂ) * (n : ℂ))) * Polynomial.X) *
          (1 - Polynomial.C (1 / (((m - 1 : ℕ) : ℂ) * (n : ℂ))) * Polynomial.X) *
          (1 - Polynomial.C (1 / ((m : ℂ) * ((n - 1 : ℕ) : ℂ))) * Polynomial.X)) := by
  rw [mgfRat_two_eq_jansonRat hm hn, jansonRat_def, show (2 - 1 : ℕ) = 1 from rfl,
    defaultDenPoly_one, defaultDenPoly_two]

/-- For $2 \le m$ and $2 \le n$, the unique complex root of `(mgfRat 2 m n).num` is $z = mn$. -/
theorem mgfRat_two_num_eval_eq_zero_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (z : ℂ) :
    (mgfRat 2 m n).num.eval z = 0 ↔ z = (m : ℂ) * (n : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ0 : defaultDenPoly 2 m n ≠ 0 := defaultDenPoly_ne_zero 2 m n
  have hF : mgfRat 2 m n = algebraMap ℂ[X] (RatFunc ℂ) (defaultDenPoly 1 m n) /
      algebraMap ℂ[X] (RatFunc ℂ) (defaultDenPoly 2 m n) := by
    rw [mgfRat_two_eq_jansonRat hm hn, jansonRat_def]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (hF ▸ RatFunc.num_div_dvd (defaultDenPoly 1 m n) hQ0) hz
    rw [defaultDenPoly_one] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] at hev
    exact mul_left_cancel₀ (one_div_ne_zero (mul_ne_zero hm0 hn0))
      (by rw [← hev, one_div_mul_cancel (mul_ne_zero hm0 hn0)])
  · rintro rfl
    have hev := congrArg (Polynomial.eval ((m : ℂ) * (n : ℂ)))
      ((RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr hF)
    have hp1 : (defaultDenPoly 1 m n).eval ((m : ℂ) * (n : ℂ)) = 0 := by
      rw [defaultDenPoly_one]; simp only [Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; field_simp; ring
    have hp2 : (defaultDenPoly 2 m n).eval ((m : ℂ) * (n : ℂ)) ≠ 0 := by
      rw [defaultDenPoly_two, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X]
      have hm1 : (m : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < m)
      have hn1 : (n : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < n)
      refine mul_ne_zero (mul_ne_zero (by field_simp; norm_num) ?_) ?_ <;>
        (intro h; field_simp at h; ring_nf at h; norm_num at h)
    simp only [Polynomial.eval_mul, hp1, zero_mul] at hev
    exact (mul_eq_zero.mp hev).resolve_right hp2

/-- For $2 \le m$ and $2 \le n$, `mgfRat 2 m n` has no zeros in the disk $|z| \le mn / 2$. -/
theorem mgfRat_two_zeroFree {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ (m : ℝ) * n / 2) : (mgfRat 2 m n).num.eval z ≠ 0 := by
  rw [ne_eq, mgfRat_two_num_eval_eq_zero_iff hm hn]; rintro rfl
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hz; nlinarith

/-! ### 2. Zero-Free Disk for $k = 3$ via Rouché's Theorem -/

/-- Unscaled cubic numerator polynomial
$P(t) = m^2 n^2 (m - 1)(n - 1) - mn(4mn - 3m - 3n + 2) t + (5mn - 2m - 2n - 1) t^2 - 2 t^3$
of $F_{3,m,n}(t)$. -/
noncomputable def numPoly3 (m n : ℕ) : ℂ[X] :=
  Polynomial.C ((m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1)) -
    Polynomial.C ((m : ℂ) * (n : ℂ) * (4 * (m : ℂ) * (n : ℂ) - 3 * (m : ℂ) - 3 * (n : ℂ) + 2)) *
      Polynomial.X +
    Polynomial.C (5 * (m : ℂ) * (n : ℂ) - 2 * (m : ℂ) - 2 * (n : ℂ) - 1) * Polynomial.X ^ 2 -
    2 * Polynomial.X ^ 3

/-- Unfolding lemma for `numPoly3`. -/
theorem numPoly3_def (m n : ℕ) : numPoly3 m n =
    Polynomial.C ((m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1)) -
      Polynomial.C ((m : ℂ) * (n : ℂ) *
          (4 * (m : ℂ) * (n : ℂ) - 3 * (m : ℂ) - 3 * (n : ℂ) + 2)) * Polynomial.X +
      Polynomial.C (5 * (m : ℂ) * (n : ℂ) - 2 * (m : ℂ) - 2 * (n : ℂ) - 1) *
        Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 := by rfl

/-- Factored cubic numerator $P_J(t) = (mn - 2t)((m - 1)n - t)(m(n - 1) - t)$ of $J_{3,m,n}(t)$. -/
noncomputable def jansonNumPoly3 (m n : ℕ) : ℂ[X] :=
  (Polynomial.C ((m : ℂ) * (n : ℂ)) - 2 * Polynomial.X) *
    (Polynomial.C (((m : ℂ) - 1) * (n : ℂ)) - Polynomial.X) *
    (Polynomial.C ((m : ℂ) * ((n : ℂ) - 1)) - Polynomial.X)

/-- Unfolding lemma for `jansonNumPoly3`. -/
theorem jansonNumPoly3_def (m n : ℕ) :
    jansonNumPoly3 m n = (Polynomial.C ((m : ℂ) * (n : ℂ)) - 2 * Polynomial.X) *
      (Polynomial.C (((m : ℂ) - 1) * (n : ℂ)) - Polynomial.X) *
      (Polynomial.C ((m : ℂ) * ((n : ℂ) - 1)) - Polynomial.X) := by rfl

/-- Expanded polynomial form of `jansonNumPoly3`, confirming the cubic term $-2 t^3$. -/
theorem jansonNumPoly3_expanded (m n : ℕ) : jansonNumPoly3 m n =
    Polynomial.C ((m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1)) -
      Polynomial.C ((m : ℂ) * (n : ℂ) *
          (4 * (m : ℂ) * (n : ℂ) - 3 * (m : ℂ) - 3 * (n : ℂ) + 2)) * Polynomial.X +
      Polynomial.C (5 * (m : ℂ) * (n : ℂ) - 2 * (m : ℂ) - 2 * (n : ℂ)) * Polynomial.X ^ 2 -
      2 * Polynomial.X ^ 3 := by
  apply Polynomial.funext; intro z; rw [jansonNumPoly3_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X]; ring

/-- The numerator polynomials `numPoly3 m n` and `jansonNumPoly3 m n` differ by $-X^2$. -/
theorem numPoly3_sub_jansonNumPoly3 (m n : ℕ) :
    numPoly3 m n - jansonNumPoly3 m n = -(Polynomial.X ^ 2) := by
  apply Polynomial.funext; intro z; rw [numPoly3_def, jansonNumPoly3_expanded]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X]; ring

/-- Common degree-$6$ denominator polynomial $Q(t)$ of $F_{3,m,n}(t)$ and $J_{3,m,n}(t)$ matching
the normalization $Q(0) = m^2 n^2 (m - 1)(n - 1)$ of `numPoly3` and `jansonNumPoly3`. -/
noncomputable def denPoly3 (m n : ℕ) : ℂ[X] :=
  Polynomial.C (1 / ((m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) *
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2))) *
    ((Polynomial.C ((m : ℂ) * (n : ℂ)) - 3 * Polynomial.X) *
      (Polynomial.C (((m : ℂ) - 1) * (n : ℂ)) - 2 * Polynomial.X) *
      (Polynomial.C ((m : ℂ) * ((n : ℂ) - 1)) - 2 * Polynomial.X) *
      (Polynomial.C (((m : ℂ) - 2) * (n : ℂ)) - Polynomial.X) *
      (Polynomial.C (((m : ℂ) - 1) * ((n : ℂ) - 1)) - Polynomial.X) *
      (Polynomial.C ((m : ℂ) * ((n : ℂ) - 2)) - Polynomial.X))

/-- Unfolding lemma for `denPoly3`. -/
theorem denPoly3_def (m n : ℕ) : denPoly3 m n =
    Polynomial.C (1 / ((m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) *
        (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2))) *
      ((Polynomial.C ((m : ℂ) * (n : ℂ)) - 3 * Polynomial.X) *
        (Polynomial.C (((m : ℂ) - 1) * (n : ℂ)) - 2 * Polynomial.X) *
        (Polynomial.C ((m : ℂ) * ((n : ℂ) - 1)) - 2 * Polynomial.X) *
        (Polynomial.C (((m : ℂ) - 2) * (n : ℂ)) - Polynomial.X) *
        (Polynomial.C (((m : ℂ) - 1) * ((n : ℂ) - 1)) - Polynomial.X) *
        (Polynomial.C ((m : ℂ) * ((n : ℂ) - 2)) - Polynomial.X)) := by rfl

private theorem defaultDenPoly_three {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    denPoly3 m n = Polynomial.C ((m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1)) *
      defaultDenPoly 3 m n := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < m)
  have hm2 : (m : ℂ) - 2 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 2 < m)
  have hn1 : (n : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < n)
  have hn2 : (n : ℂ) - 2 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 2 < n)
  apply Polynomial.funext; intro z; rw [denPoly3_def, defaultDenPoly_def,
    show (Finset.range 3 ×ˢ Finset.range 3).filter (fun p ↦ p.1 + p.2 < 3) =
      {(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)} by decide]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [Nat.sub_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X, Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ n)]; norm_num; field_simp
private theorem scaleFactor3_ne_zero {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))))
    (by simpa using cast_sub_ne_zero (by omega : 1 < m)))
    (by simpa using cast_sub_ne_zero (by omega : 1 < n))
private theorem jansonRat_three_eq_div {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    jansonRat 3 m n = algebraMap ℂ[X] (RatFunc ℂ) (jansonNumPoly3 m n) /
      algebraMap ℂ[X] (RatFunc ℂ) (denPoly3 m n) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < m)
  have hn1 : (n : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < n)
  set c : ℂ := (m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1)
  have hjnum : jansonNumPoly3 m n = Polynomial.C c * defaultDenPoly 2 m n := by
    apply Polynomial.funext; intro z; rw [jansonNumPoly3_def, defaultDenPoly_two,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp only [c, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X]; field_simp
  have hC0 := RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (scaleFactor3_ne_zero hm hn))
  rw [jansonRat_def, show (3 - 1 : ℕ) = 2 from rfl, hjnum, defaultDenPoly_three hm hn,
    map_mul (algebraMap ℂ[X] (RatFunc ℂ)) (Polynomial.C c),
    map_mul (algebraMap ℂ[X] (RatFunc ℂ)) (Polynomial.C c)]; exact (mul_div_mul_left _ _ hC0).symm
private theorem unreducedNumPoly_three_eq {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    unreducedNumPoly 3 m n =
      Polynomial.C (1 / ((m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1))) *
        numPoly3 m n := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < m)
  have hm2 : (m : ℂ) - 2 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 2 < m)
  have hn1 : (n : ℂ) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (by omega : 1 < n)
  have hN2 : (n : ℂ) - ((3 : ℕ) : ℂ) + 2 ≠ 0 := by
    rw [show (n : ℂ) - ((3 : ℕ) : ℂ) + 2 = (n : ℂ) - 1 by push_cast; ring]; exact hn1
  have hp22 : triangularNumPoly 3 (m : ℂ) (n : ℂ) 2 2 =
      1 - Polynomial.C (1 / ((m : ℂ) * ((n : ℂ) - 1))) * Polynomial.X := by
    rw [triangularNumPoly_two_two 3 (m : ℂ) (n : ℂ) hm0 hm1 hN2,
      show (n : ℂ) - ((3 : ℕ) : ℂ) + 2 = (n : ℂ) - 1 by push_cast; ring]
  apply Polynomial.funext; intro z; rw [unreducedNumPoly_def,
    triangularNumPoly_succ_self 3 (m : ℂ) (n : ℂ) 2,
    triangularNumPoly_succ_of_le 3 (m : ℂ) (n : ℂ) (i := 2) (j := 2) (by omega) le_rfl,
    show (2 - 1 : ℕ) = 1 from rfl,
    triangularNumPoly_succ_of_le 3 (m : ℂ) (n : ℂ) (i := 2) (j := 1) le_rfl (by omega),
    show (1 - 1 : ℕ) = 0 from rfl,
    triangularNumPoly_succ_of_le 3 (m : ℂ) (n : ℂ) (i := 1) (j := 1) le_rfl le_rfl,
    show (1 - 1 : ℕ) = 0 from rfl, numPoly3_def]
  simp only [triangularNumPoly_one_one, hp22, triangularNumPoly_succ_zero,
    triangularNumPoly_zero_zero, rowCof, colCof, Finset.prod_range_succ, Finset.prod_range_zero,
    one_mul, Finset.Icc_self, Finset.prod_singleton, Finset.Icc_eq_empty (by omega : ¬ 3 ≤ 2),
    Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1), Finset.prod_empty, linFac, Nat.sub_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [show (n : ℂ) - 3 + 3 = (n : ℂ) by ring, show (n : ℂ) - 3 + 2 = (n : ℂ) - 1 by ring]
  field_simp; ring

/-- For $3 \le m$ and $3 \le n$, `mgfRat 3 m n` equals `numPoly3 m n / denPoly3 m n`. -/
theorem mgfRat_three_eq_div {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    mgfRat 3 m n = algebraMap ℂ[X] (RatFunc ℂ) (numPoly3 m n) /
      algebraMap ℂ[X] (RatFunc ℂ) (denPoly3 m n) := by
  set c : ℂ := (m : ℂ) ^ 2 * (n : ℂ) ^ 2 * ((m : ℂ) - 1) * ((n : ℂ) - 1)
  have hc0 : c ≠ 0 := scaleFactor3_ne_zero hm hn
  have hnum : numPoly3 m n = Polynomial.C c * unreducedNumPoly 3 m n := by
    rw [unreducedNumPoly_three_eq hm hn, ← mul_assoc, ← map_mul, mul_one_div_cancel hc0,
      map_one, one_mul]
  have hC0 := RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc0)
  rw [mgfRat_eq_div_defaultDenPoly hm hn, hnum, defaultDenPoly_three hm hn,
    map_mul (algebraMap ℂ[X] (RatFunc ℂ)) (Polynomial.C c),
    map_mul (algebraMap ℂ[X] (RatFunc ℂ)) (Polynomial.C c)]; exact (mul_div_mul_left _ _ hC0).symm

/-- At $k = 3$ and $m = n = 3$, `mgfRat 3 3 3` differs from `jansonRat 3 3 3`. -/
theorem mgfRat_three_ne_jansonRat_three : mgfRat 3 3 3 ≠ jansonRat 3 3 3 := fun heq ↦ by
  rw [mgfRat_three_eq_div le_rfl le_rfl, jansonRat_three_eq_div le_rfl le_rfl] at heq
  have hden0 : denPoly3 3 3 ≠ 0 := defaultDenPoly_three le_rfl le_rfl ▸
    mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) (defaultDenPoly_ne_zero 3 3 3)
  have hsub := eq_of_algebraMap_div_eq hden0 heq ▸ numPoly3_sub_jansonNumPoly3 3 3
  simpa using congrArg (Polynomial.eval 1) hsub

private theorem analyticAt_pow_complex : ∀ (d : ℕ) (z : ℂ), AnalyticAt ℂ (fun w : ℂ ↦ w ^ d) z
  | 0, z => by simpa only [pow_zero] using (analyticAt_const (𝕜 := ℂ) (x := z) (v := (1 : ℂ)))
  | d + 1, z => ((analyticAt_id : AnalyticAt ℂ id z).smul (analyticAt_pow_complex d z)).congr
      (Eventually.of_forall fun w ↦ (pow_succ' w d).symm)
private theorem polynomial_analyticAt (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w ↦ P.eval w) z := by
  refine Polynomial.induction_on' P (fun _ _ hp hq ↦ ?_) (fun d _ ↦ ?_)
  · exact (hp.add hq).congr (Eventually.of_forall fun _ ↦ (Polynomial.eval_add).symm)
  · exact (analyticAt_const.smul (analyticAt_pow_complex d z)).congr
      (Eventually.of_forall fun _ ↦ (Polynomial.eval_monomial).symm)
private theorem polynomial_analyticOnNhd (P : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ P.eval w) s := fun z _ ↦ polynomial_analyticAt P z
private theorem le_norm_ofReal_sub {A : ℝ} (hA : 0 ≤ A) (w : ℂ) : A - ‖w‖ ≤ ‖(A : ℂ) - w‖ := by
  have h1 := norm_sub_norm_le (A : ℂ) w; rwa [Complex.norm_real, Real.norm_of_nonneg hA] at h1
private theorem le_norm_jansonNumPoly3_eval {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ (m : ℝ) * n / 3) : ((m : ℝ) * n / 3) * n * m ≤ ‖(jansonNumPoly3 m n).eval z‖ := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [jansonNumPoly3_def]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_X, norm_mul]
  have hf1 : (m : ℝ) * n / 3 ≤ ‖((m : ℂ) * (n : ℂ)) - 2 * z‖ := by
    have hb := le_norm_ofReal_sub (by positivity : (0 : ℝ) ≤ (m : ℝ) * n) (2 * z)
    rw [show (((m : ℝ) * n : ℝ) : ℂ) = (m : ℂ) * (n : ℂ) by push_cast; rfl, norm_mul,
      Complex.norm_ofNat] at hb; linarith
  have hf2 : (n : ℝ) ≤ ‖(((m : ℂ) - 1) * (n : ℂ)) - z‖ := by
    have hb := le_norm_ofReal_sub (by nlinarith : (0 : ℝ) ≤ ((m : ℝ) - 1) * n) z
    rw [show ((((m : ℝ) - 1) * n : ℝ) : ℂ) = ((m : ℂ) - 1) * (n : ℂ) by push_cast; ring] at hb
    nlinarith
  have hf3 : (m : ℝ) ≤ ‖((m : ℂ) * ((n : ℂ) - 1)) - z‖ := by
    have hb := le_norm_ofReal_sub (by nlinarith : (0 : ℝ) ≤ (m : ℝ) * ((n : ℝ) - 1)) z
    rw [show (((m : ℝ) * ((n : ℝ) - 1) : ℝ) : ℂ) = (m : ℂ) * ((n : ℂ) - 1) by push_cast; ring] at hb
    nlinarith
  exact mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (norm_nonneg _)) hf3 (by positivity)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Strict Rouché dominance $|P(z) - P_J(z)| < |P_J(z)|$ on $|z| = mn / 3$ for $3 \le m, n$. -/
theorem norm_numPoly3_sub_lt_jansonNumPoly3 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) ((m : ℝ) * n / 3)) :
    ‖(numPoly3 m n - jansonNumPoly3 m n).eval z‖ < ‖(jansonNumPoly3 m n).eval z‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn : 9 ≤ (m : ℝ) * n := by nlinarith
  have hsq : 0 < ((m : ℝ) * n) ^ 2 := by positivity
  rw [numPoly3_sub_jansonNumPoly3, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
    norm_neg, norm_pow, hz]
  exact (by nlinarith : ((m : ℝ) * n / 3) ^ 2 < ((m : ℝ) * n / 3) * n * m).trans_le
    (le_norm_jansonNumPoly3_eval hm hn hz.le)

private theorem numPoly3_zeroFree {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ (m : ℝ) * n / 3) : (numPoly3 m n).eval z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · intro hz0
    have hrouche := TauCeti.rouche_exists_eq_zero_iff (c := (0 : ℂ)) (R := (m : ℝ) * n / 3)
      (polynomial_analyticOnNhd (jansonNumPoly3 m n) _) (polynomial_analyticOnNhd (numPoly3 m n) _)
      (fun w hw ↦ by
        have h := norm_numPoly3_sub_lt_jansonNumPoly3 hm hn hw
        rwa [Polynomial.eval_sub, norm_sub_rev] at h)
    obtain ⟨w, hw, hw0⟩ := hrouche.mpr ⟨z, by simpa [mem_ball_zero_iff] using hlt, hz0⟩
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hw_le : ‖w‖ ≤ (m : ℝ) * n / 3 := (by simpa [mem_ball_zero_iff] using hw : ‖w‖ < _).le
    exact norm_pos_iff.mp ((by positivity : 0 < ((m : ℝ) * n / 3) * n * m).trans_le
      (le_norm_jansonNumPoly3_eval hm hn hw_le)) hw0
  · intro hz0
    have h := norm_numPoly3_sub_lt_jansonNumPoly3 hm hn (by rwa [mem_sphere_zero_iff_norm])
    rw [Polynomial.eval_sub, hz0, zero_sub, norm_neg] at h; exact lt_irrefl _ h

/-- For $3 \le m$ and $3 \le n$, `unreducedNumPoly 3 m n` has no zeros in $|z| \le mn / 3$. -/
theorem unreducedNumPoly_three_zeroFree {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ (m : ℝ) * n / 3) : (unreducedNumPoly 3 m n).eval z ≠ 0 := by
  rw [unreducedNumPoly_three_eq hm hn, Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_ne_zero (one_div_ne_zero (scaleFactor3_ne_zero hm hn)) (numPoly3_zeroFree hm hn hz)

/-- For $3 \le m$ and $3 \le n$, `mgfRat 3 m n` has no zeros in the closed disk $|z| \le mn / 3$. -/
theorem mgfRat_three_zeroFree {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ (m : ℝ) * n / 3) : (mgfRat 3 m n).num.eval z ≠ 0 := fun hz0 ↦
  unreducedNumPoly_three_zeroFree hm hn hz
    (eval_unreducedNumPoly_eq_zero_of_num_eval_eq_zero hm hn hz0)

/-- Inside $|z| < mn / 3$ (for $3 \le m, n$), `evalRatFunc (mgfRat 3 m n)` never vanishes. -/
theorem evalRatFunc_mgfRat_three_ne_zero {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * n / 3) : evalRatFunc (mgfRat 3 m n) z ≠ 0 := by
  rw [evalRatFunc_def]; refine div_ne_zero (mgfRat_three_zeroFree hm hn hz.le) fun hden ↦ ?_
  have hle := le_norm_of_eval_defaultDenPoly_eq_zero (by omega) hm hn
    (eval_defaultDenPoly_eq_zero_of_denom_eval_eq_zero hm hn hden)
  norm_num at hle; linarith

/-! ### 3. Rescaled Triangular Polynomials, Asymptotic Limits, and Finiteness Core -/

/-- Rescaled triangular denominator polynomial $Q_{i,j}((mn / k) s)$ in $s = (k / (mn)) t$. -/
noncomputable def rescaledDenPoly (k m n i j : ℕ) : ℂ[X] :=
  (triangularDenPoly k (m : ℂ) (n : ℂ) i j).comp
    (Polynomial.C (((m : ℂ) * (n : ℂ)) / (k : ℂ)) * Polynomial.X)
/-- Unfolding lemma for `rescaledDenPoly`. -/
theorem rescaledDenPoly_def (k m n i j : ℕ) :
    rescaledDenPoly k m n i j = (triangularDenPoly k (m : ℂ) (n : ℂ) i j).comp
      (Polynomial.C (((m : ℂ) * (n : ℂ)) / (k : ℂ)) * Polynomial.X) := by rfl

/-- Rescaled triangular numerator $m^{i - j} L_{i,j}(0) P_{i,j}((mn / k) s)$. -/
noncomputable def rescaledNumPoly (k m n i j : ℕ) : ℂ[X] :=
  Polynomial.C ((m : ℂ) ^ (i - j)) * (triangularNumPoly k (m : ℂ) (n : ℂ) i j).comp
    (Polynomial.C (((m : ℂ) * (n : ℂ)) / (k : ℂ)) * Polynomial.X)
/-- Unfolding lemma for `rescaledNumPoly`. -/
theorem rescaledNumPoly_def (k m n i j : ℕ) :
    rescaledNumPoly k m n i j = Polynomial.C ((m : ℂ) ^ (i - j)) *
      (triangularNumPoly k (m : ℂ) (n : ℂ) i j).comp
        (Polynomial.C (((m : ℂ) * (n : ℂ)) / (k : ℂ)) * Polynomial.X) := by rfl

/-- Large-$m$ limiting triangular denominator polynomial. -/
noncomputable def limitDenPoly (k n i j : ℕ) : ℂ[X] :=
  ∏ j' ∈ Finset.range (j + 1), ∏ i' ∈ Finset.Icc (j' + 1) i,
    (1 - Polynomial.C ((((i' - j' : ℕ) : ℂ) * (n : ℂ)) /
      ((k : ℂ) * ((n - k + i' : ℕ) : ℂ))) * Polynomial.X)
/-- Unfolding lemma for `limitDenPoly`. -/
theorem limitDenPoly_def (k n i j : ℕ) :
    limitDenPoly k n i j = ∏ j' ∈ Finset.range (j + 1), ∏ i' ∈ Finset.Icc (j' + 1) i,
      (1 - Polynomial.C ((((i' - j' : ℕ) : ℂ) * (n : ℂ)) /
        ((k : ℂ) * ((n - k + i' : ℕ) : ℂ))) * Polynomial.X) := by rfl

/-- Large-$m$ limiting monic-at-$0$ triangular numerator polynomial. -/
noncomputable def limitNumPoly (k n i j : ℕ) : ℂ[X] :=
  ∏ j' ∈ Finset.Icc 1 j, ∏ i' ∈ Finset.Icc (j' + 1) i,
    (1 - Polynomial.C ((((i' - j' : ℕ) : ℂ) * (n : ℂ)) /
      ((k : ℂ) * ((n - k + i' : ℕ) : ℂ))) * Polynomial.X)
/-- Unfolding lemma for `limitNumPoly`. -/
theorem limitNumPoly_def (k n i j : ℕ) :
    limitNumPoly k n i j = ∏ j' ∈ Finset.Icc 1 j, ∏ i' ∈ Finset.Icc (j' + 1) i,
      (1 - Polynomial.C ((((i' - j' : ℕ) : ℂ) * (n : ℂ)) /
        ((k : ℂ) * ((n - k + i' : ℕ) : ℂ))) * Polynomial.X) := by rfl

/-- Joint $(m, n) \to \infty$ limiting numerator polynomial for $F_{k,m,n}((mn/k) s)$. -/
noncomputable def jointLimitNumPoly (k : ℕ) : ℂ[X] :=
  ∏ j' ∈ Finset.Icc 1 k, ∏ i' ∈ Finset.Icc (j' + 1) k,
    (1 - Polynomial.C (((i' - j' : ℕ) : ℂ) / (k : ℂ)) * Polynomial.X)
/-- Unfolding lemma for `jointLimitNumPoly`. -/
theorem jointLimitNumPoly_def (k : ℕ) :
    jointLimitNumPoly k = ∏ j' ∈ Finset.Icc 1 k, ∏ i' ∈ Finset.Icc (j' + 1) k,
      (1 - Polynomial.C (((i' - j' : ℕ) : ℂ) / (k : ℂ)) * Polynomial.X) := by rfl

private theorem tendsto_finset_sum_aux {α ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ x ∈ s, Tendsto (f x) l (𝓝 (g x))) :
    Tendsto (fun a ↦ ∑ x ∈ s, f x a) l (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons x s _ ih =>
      simpa only [Finset.sum_cons] using
        (hf x (Finset.mem_cons_self x s)).add (ih fun y hy ↦ hf y (Finset.mem_cons_of_mem hy))
private def PolyTendsto {α : Type*} (l : Filter α) (F : α → ℂ[X]) (P : ℂ[X]) : Prop :=
  (∃ D : ℕ, ∀ᶠ a in l, (F a).natDegree ≤ D) ∧
    ∀ d : ℕ, Tendsto (fun a ↦ (F a).coeff d) l (𝓝 (P.coeff d))
private theorem polyTendsto_congr {α : Type*} {l : Filter α} {F G : α → ℂ[X]} {P : ℂ[X]}
    (hFG : ∀ᶠ a in l, F a = G a) (hF : PolyTendsto l F P) : PolyTendsto l G P :=
  ⟨⟨hF.1.choose, by filter_upwards [hF.1.choose_spec, hFG] with _ ha heq; rwa [← heq]⟩,
    fun d ↦ (hF.2 d).congr' (hFG.mono fun _ ha ↦ by rw [ha])⟩
private theorem polyTendsto_const {α : Type*} (l : Filter α) (P : ℂ[X]) :
    PolyTendsto l (fun _ ↦ P) P :=
  ⟨⟨P.natDegree, Eventually.of_forall fun _ ↦ le_rfl⟩, fun _ ↦ tendsto_const_nhds⟩
private theorem polyTendsto_C {α : Type*} {l : Filter α} {c : α → ℂ} {c₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) : PolyTendsto l (fun a ↦ Polynomial.C (c a)) (Polynomial.C c₀) :=
  ⟨⟨0, Eventually.of_forall fun _ ↦ (Polynomial.natDegree_C _).le⟩, fun
    | 0 => by simpa only [Polynomial.coeff_C_zero] using hc
    | _ + 1 => by simp [Polynomial.coeff_C_succ, tendsto_const_nhds]⟩
private theorem polyTendsto_add {α : Type*} {l : Filter α} {F G : α → ℂ[X]} {P Q : ℂ[X]}
    (hF : PolyTendsto l F P) (hG : PolyTendsto l G Q) :
    PolyTendsto l (fun a ↦ F a + G a) (P + Q) :=
  let ⟨⟨DF, hDF⟩, hcF⟩ := hF; let ⟨⟨DG, hDG⟩, hcG⟩ := hG
  ⟨⟨max DF DG, (hDF.and hDG).mono fun _ ⟨haF, haG⟩ ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le_max haF haG)⟩,
    fun d ↦ by simpa only [Polynomial.coeff_add] using (hcF d).add (hcG d)⟩
private theorem polyTendsto_mul {α : Type*} {l : Filter α} {F G : α → ℂ[X]} {P Q : ℂ[X]}
    (hF : PolyTendsto l F P) (hG : PolyTendsto l G Q) :
    PolyTendsto l (fun a ↦ F a * G a) (P * Q) :=
  let ⟨⟨DF, hDF⟩, hcF⟩ := hF; let ⟨⟨DG, hDG⟩, hcG⟩ := hG
  ⟨⟨DF + DG, (hDF.and hDG).mono fun _ ⟨haF, haG⟩ ↦
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add haF haG)⟩,
    fun d ↦ by
      simp only [Polynomial.coeff_mul]
      exact tendsto_finset_sum_aux _ fun p _ ↦ (hcF p.1).mul (hcG p.2)⟩
private theorem polyTendsto_one_sub_C_mul_X {α : Type*} {l : Filter α} {c : α → ℂ} {c₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) : PolyTendsto l (fun a ↦ 1 - Polynomial.C (c a) * Polynomial.X)
      (1 - Polynomial.C c₀ * Polynomial.X) := by
  simpa only [sub_eq_add_neg, ← neg_mul, ← map_neg] using polyTendsto_add (polyTendsto_const l 1)
    (polyTendsto_mul (polyTendsto_C hc.neg) (polyTendsto_const l Polynomial.X))
private theorem polyTendsto_prod {α ι : Type*} (l : Filter α) (s : Finset ι)
    {F : ι → α → ℂ[X]} {P : ι → ℂ[X]} (h : ∀ x ∈ s, PolyTendsto l (F x) (P x)) :
    PolyTendsto l (fun a ↦ ∏ x ∈ s, F x a) (∏ x ∈ s, P x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using polyTendsto_const l 1
  | cons x s _ ih =>
      simpa only [Finset.prod_cons] using polyTendsto_mul (h x (Finset.mem_cons_self x s))
        (ih fun y hy ↦ h y (Finset.mem_cons_of_mem hy))
private theorem polyTendsto_uniform_closedBall {α : Type*} {l : Filter α} {F : α → ℂ[X]}
    {P : ℂ[X]} (hF : PolyTendsto l F P) (c : ℂ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ z ∈ closedBall c R, ‖(F a).eval z - P.eval z‖ < ε := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · simp
  have : l.NeBot := ⟨hl⟩; obtain ⟨⟨D, hD⟩, hc⟩ := hF
  have hPD : P.natDegree ≤ D := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦
    tendsto_nhds_unique ((hc d).congr' (hD.mono fun _ ha ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha hd))) tendsto_const_nhds
  set B : ℝ := ‖c‖ + max R 0
  have hsum_tend : Tendsto
      (fun a ↦ ∑ d ∈ Finset.range (D + 1), ‖(F a).coeff d - P.coeff d‖ * B ^ d) l (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _d ∈ Finset.range (D + 1), (0 : ℝ) by simp]
    exact tendsto_finset_sum_aux _ fun d _ ↦ by
      simpa only [zero_mul] using ((tendsto_iff_norm_sub_tendsto_zero.mp (hc d)).mul_const (B ^ d))
  filter_upwards [hD, hsum_tend.eventually (gt_mem_nhds hε)] with a haD hasum z hz
  have hzB : ‖z‖ ≤ B := by
    rw [mem_closedBall_iff_norm] at hz
    have htri := norm_le_insert' z c; have hR := le_max_left R 0; linarith
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le haD) z,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPD) z, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum fun d _ ↦ ?_) hasum)
  rw [← sub_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzB d) (norm_nonneg _)
private theorem tendsto_natCast_div_sub (c : ℂ) :
    Tendsto (fun m : ℕ ↦ (m : ℂ) / ((m : ℂ) - c)) atTop (𝓝 1) := by
  have hc0 : Tendsto (fun m : ℕ ↦ c / (m : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_div, Complex.norm_natCast] using
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ ↦ (1 - c / (m : ℂ))⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.sub hc0).inv₀ (by simp : (1 : ℂ) - 0 ≠ 0))
  obtain ⟨M, hM⟩ := exists_nat_gt ‖c‖; refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with m hm
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmc : (m : ℂ) - c ≠ 0 := fun h ↦ by
    have hnm : (m : ℝ) = ‖c‖ := by
      simpa [Complex.norm_natCast] using congrArg norm (sub_eq_zero.mp h)
    linarith [show (M : ℝ) < m by exact_mod_cast (by omega : M < m)]
  have h1c : (1 : ℂ) - c / (m : ℂ) ≠ 0 := fun h ↦ hmc (by field_simp at h; linear_combination h)
  field_simp

private noncomputable def scalePoly (k m n : ℕ) : ℂ[X] :=
  Polynomial.C (((m : ℂ) * (n : ℂ)) / (k : ℂ)) * Polynomial.X
private theorem rescaledLinFac_eq {k m n i' j' : ℕ} :
    (linFac k (m : ℂ) (n : ℂ) i' j').comp (scalePoly k m n) =
      1 - Polynomial.C ((((i' - j' : ℕ) : ℂ) * (n : ℂ)) /
          ((k : ℂ) * ((n : ℂ) - (k : ℂ) + (i' : ℂ))) *
        ((m : ℂ) / ((m : ℂ) - (j' : ℂ)))) * Polynomial.X := by
  rw [linFac, scalePoly, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul]
  congr 3; rw [div_mul_div_comm, div_mul_div_comm]
  exact congr_arg₂ HDiv.hDiv (by ring) (by ring)
private noncomputable def paramLin (β : ℕ → ℂ) (i' r : ℕ) : ℂ[X] :=
  1 - Polynomial.C (((i' - r : ℕ) : ℂ) * β i') * Polynomial.X
private noncomputable def paramLimitNumPoly (β : ℕ → ℂ) (i j : ℕ) : ℂ[X] :=
  ∏ j' ∈ Finset.Icc 1 j, ∏ i' ∈ Finset.Icc (j' + 1) i, paramLin β i' j'
private theorem prod_range_paramLin (β : ℕ → ℂ) (n' m' : ℕ) :
    (∏ r ∈ Finset.range (m' + 1), paramLin β n' r) =
      paramLin β n' 0 * ∏ r ∈ Finset.Icc 1 m', paramLin β n' r := by
  rw [show Finset.range (m' + 1) = insert 0 (Finset.Icc 1 m') by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.prod_insert (by simp)]
private theorem paramLimitNumPoly_succ_left (β : ℕ → ℂ) {i j' : ℕ} (hj : j' ≤ i) :
    paramLimitNumPoly β (i + 1) j' =
      (∏ r ∈ Finset.Icc 1 j', paramLin β (i + 1) r) * paramLimitNumPoly β i j' := by
  rw [paramLimitNumPoly, paramLimitNumPoly, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr; rw [Finset.prod_Icc_succ_top (by omega : r + 1 ≤ i + 1), mul_comm]
private theorem paramLimitNumPoly_step_interior (β : ℕ → ℂ) {i j' : ℕ} (hji : j' + 1 ≤ i) :
    (∏ r ∈ Finset.range (j' + 1), paramLin β (i + 1) r) *
        (Polynomial.C (i.choose (j' + 1) : ℂ) * paramLimitNumPoly β i (j' + 1)) +
      Polynomial.C (((i + 2 - (j' + 1) : ℕ) : ℂ) * β (i + 1)) * Polynomial.X *
        (∏ i' ∈ Finset.Icc (j' + 2) i, paramLin β i' (j' + 1)) *
        (Polynomial.C ((i + 1).choose j' : ℂ) * paramLimitNumPoly β (i + 1) j') +
      (∏ r ∈ Finset.range (j' + 1), paramLin β (i + 1) r) *
        (∏ i' ∈ Finset.Icc (j' + 2) i, paramLin β i' (j' + 1)) *
        (Polynomial.C (i.choose j' : ℂ) * paramLimitNumPoly β i j') =
      Polynomial.C ((i + 1).choose (j' + 1) : ℂ) * paramLimitNumPoly β (i + 1) (j' + 1) := by
  have hL_col : paramLimitNumPoly β i (j' + 1) =
      (∏ i' ∈ Finset.Icc (j' + 2) i, paramLin β i' (j' + 1)) * paramLimitNumPoly β i j' := by
    rw [paramLimitNumPoly, paramLimitNumPoly, Finset.prod_Icc_succ_top (by omega : 1 ≤ j' + 1),
      mul_comm]
  have hL_next : paramLimitNumPoly β (i + 1) (j' + 1) =
      paramLin β (i + 1) (j' + 1) * (∏ r ∈ Finset.Icc 1 j', paramLin β (i + 1) r) *
        (∏ i' ∈ Finset.Icc (j' + 2) i, paramLin β i' (j' + 1)) * paramLimitNumPoly β i j' := by
    rw [paramLimitNumPoly, Finset.prod_Icc_succ_top (by omega : 1 ≤ j' + 1), ← paramLimitNumPoly,
      paramLimitNumPoly_succ_left β (by omega),
      Finset.prod_Icc_succ_top (by omega : j' + 2 ≤ i + 1)]; ring
  rw [prod_range_paramLin, hL_col, paramLimitNumPoly_succ_left β (by omega), hL_next]
  have hpascal : (i.choose (j' + 1) : ℂ) + (i.choose j' : ℂ) = ((i + 1).choose (j' + 1) : ℂ) := by
    rw [add_comm]; exact_mod_cast Nat.choose_succ_succ i j'
  have habs : ((i + 2 - (j' + 1) : ℕ) : ℂ) * ((i + 1).choose j' : ℂ) =
      ((j' + 1 : ℕ) : ℂ) * ((i + 1).choose (j' + 1) : ℂ) := by
    rw [show i + 2 - (j' + 1) = (i + 1) - j' by omega, mul_comm, mul_comm ((j' + 1 : ℕ) : ℂ)]
    exact_mod_cast (Nat.choose_succ_right_eq (i + 1) j').symm
  have hfactor : Polynomial.C (i.choose (j' + 1) : ℂ) * paramLin β (i + 1) 0 +
      Polynomial.C (((i + 2 - (j' + 1) : ℕ) : ℂ) * β (i + 1)) * Polynomial.X *
        Polynomial.C ((i + 1).choose j' : ℂ) +
      Polynomial.C (i.choose j' : ℂ) * paramLin β (i + 1) 0 =
      Polynomial.C ((i + 1).choose (j' + 1) : ℂ) * paramLin β (i + 1) (j' + 1) := by
    apply Polynomial.funext; intro z; simp only [paramLin, Nat.sub_zero, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, Nat.cast_sub (by omega : j' + 1 ≤ i + 1)]
    linear_combination (1 - ((i + 1 : ℕ) : ℂ) * β (i + 1) * z) * hpascal + β (i + 1) * z * habs
  linear_combination ((∏ r ∈ Finset.Icc 1 j', paramLin β (i + 1) r) *
    (∏ i' ∈ Finset.Icc (j' + 2) i, paramLin β i' (j' + 1)) * paramLimitNumPoly β i j') * hfactor
private theorem paramLimitNumPoly_step_diag (β : ℕ → ℂ) (i : ℕ) :
    Polynomial.C (β (i + 1)) * Polynomial.X *
        (Polynomial.C ((i + 1).choose i : ℂ) * paramLimitNumPoly β (i + 1) i) +
      (∏ j' ∈ Finset.range (i + 1), paramLin β (i + 1) j') *
        (Polynomial.C (i.choose i : ℂ) * paramLimitNumPoly β i i) =
      Polynomial.C ((i + 1).choose (i + 1) : ℂ) * paramLimitNumPoly β (i + 1) (i + 1) := by
  have hL_self : paramLimitNumPoly β (i + 1) (i + 1) = paramLimitNumPoly β (i + 1) i := by
    rw [paramLimitNumPoly, Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1),
      Finset.Icc_eq_empty (by omega : ¬ i + 2 ≤ i + 1), Finset.prod_empty, mul_one,
      ← paramLimitNumPoly]
  rw [prod_range_paramLin, hL_self, Nat.choose_self, Nat.choose_self, Nat.choose_succ_self_right,
    Nat.cast_one, map_one, one_mul, one_mul,
    show paramLin β (i + 1) 0 * (∏ r ∈ Finset.Icc 1 i, paramLin β (i + 1) r) *
      paramLimitNumPoly β i i = paramLin β (i + 1) 0 * paramLimitNumPoly β (i + 1) i by
      rw [paramLimitNumPoly_succ_left β le_rfl, mul_assoc]]
  have hsum : Polynomial.C (β (i + 1)) * Polynomial.X * Polynomial.C ((i + 1 : ℕ) : ℂ) +
      paramLin β (i + 1) 0 = 1 := by
    rw [paramLin, Nat.sub_zero, mul_comm (Polynomial.C (β (i + 1)) * Polynomial.X), ← mul_assoc,
      ← map_mul]; ring
  linear_combination paramLimitNumPoly β (i + 1) i * hsum

private theorem rescaledNumPoly_succ_zero_of_pos (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (n i : ℕ) :
    rescaledNumPoly k m n (i + 1) 0 = rescaledNumPoly k m n i 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rescaledNumPoly_def, rescaledNumPoly_def, Nat.sub_zero, Nat.sub_zero,
    triangularNumPoly_succ_zero, Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← map_mul,
    pow_succ, mul_assoc ((m : ℂ) ^ i), mul_one_div_cancel hm0, mul_one]
private theorem rescaledNumPoly_succ_of_le {k m n i j' : ℕ} (hji : j' + 1 ≤ i) :
    rescaledNumPoly k m n (i + 1) (j' + 1) =
      Polynomial.C ((m : ℂ) / ((m : ℂ) - ((j' + 1 : ℕ) : ℂ))) *
          (rowCof k (m : ℂ) (n : ℂ) i (j' + 1)).comp (scalePoly k m n) *
          rescaledNumPoly k m n i (j' + 1) +
        Polynomial.C ((((i + 2 - (j' + 1) : ℕ) : ℂ) * (n : ℂ)) /
            ((k : ℂ) * ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) *
          Polynomial.X * (colCof k (m : ℂ) (n : ℂ) i (j' + 1)).comp (scalePoly k m n) *
          rescaledNumPoly k m n (i + 1) j' +
        (rowCof k (m : ℂ) (n : ℂ) i (j' + 1)).comp (scalePoly k m n) *
          (colCof k (m : ℂ) (n : ℂ) i (j' + 1)).comp (scalePoly k m n) *
          rescaledNumPoly k m n i j' := by
  apply Polynomial.funext; intro z; simp only [rescaledNumPoly_def, scalePoly,
    triangularNumPoly_succ_of_le k (m : ℂ) (n : ℂ) (by omega : 1 ≤ j' + 1) hji,
    Nat.add_sub_cancel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]
  rw [show i + 1 - (j' + 1) = i - j' by omega, show i - j' = (i - (j' + 1)) + 1 by omega,
    show i + 1 - j' = (i - (j' + 1) + 1) + 1 by omega, pow_succ, pow_succ]
  have hmid : (((i + 2 - (j' + 1) : ℕ) : ℂ) / ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) *
      (((m : ℂ) * (n : ℂ)) / (k : ℂ)) =
      ((((i + 2 - (j' + 1) : ℕ) : ℂ) * (n : ℂ)) /
        ((k : ℂ) * ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) * (m : ℂ) := by
    rw [div_mul_div_comm, ← mul_div_right_comm]; exact congr_arg₂ HDiv.hDiv (by ring) (by ring)
  have h1 : (m : ℂ) ^ (i - (j' + 1)) * (m : ℂ) * (1 / ((m : ℂ) - ((j' + 1 : ℕ) : ℂ))) =
      ((m : ℂ) / ((m : ℂ) - ((j' + 1 : ℕ) : ℂ))) * (m : ℂ) ^ (i - (j' + 1)) := by ring
  linear_combination
    ((rowCof k (m : ℂ) (n : ℂ) i (j' + 1)).eval (((m : ℂ) * (n : ℂ) / (k : ℂ)) * z) *
      (triangularNumPoly k (m : ℂ) (n : ℂ) i (j' + 1)).eval (((m : ℂ) * (n : ℂ) / (k : ℂ)) * z)) *
      h1 +
    ((m : ℂ) ^ (i - (j' + 1) + 1) * z *
      (colCof k (m : ℂ) (n : ℂ) i (j' + 1)).eval (((m : ℂ) * (n : ℂ) / (k : ℂ)) * z) *
      (triangularNumPoly k (m : ℂ) (n : ℂ) (i + 1) j').eval (((m : ℂ) * (n : ℂ) / (k : ℂ)) * z)) *
      hmid
private theorem rescaledNumPoly_succ_self_eq (k m n i : ℕ) :
    rescaledNumPoly k m n (i + 1) (i + 1) =
      Polynomial.C ((n : ℂ) / ((k : ℂ) * ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) *
          Polynomial.X * rescaledNumPoly k m n (i + 1) i +
        (rowCof k (m : ℂ) (n : ℂ) i (i + 1)).comp (scalePoly k m n) *
          rescaledNumPoly k m n i i := by
  apply Polynomial.funext; intro z; simp only [rescaledNumPoly_def, scalePoly, Nat.sub_self,
    Nat.add_sub_cancel_left, pow_zero, pow_one, triangularNumPoly_succ_self, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
  have h1 : (1 / ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) * (((m : ℂ) * (n : ℂ)) / (k : ℂ)) =
      ((n : ℂ) / ((k : ℂ) * ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) * (m : ℂ) := by
    rw [div_mul_div_comm, ← mul_div_right_comm]; exact congr_arg₂ HDiv.hDiv (by ring) (by ring)
  linear_combination (z * (triangularNumPoly k (m : ℂ) (n : ℂ) (i + 1) i).eval
    (((m : ℂ) * (n : ℂ) / (k : ℂ)) * z)) * h1

private theorem polyTendsto_rescaledNumPoly_master {α : Type*} (l : Filter α) (k : ℕ)
    (mf nf : α → ℕ) (β : ℕ → ℂ) (hm1 : ∀ᶠ a in l, 1 ≤ mf a)
    (hm_lim : ∀ j' : ℕ, Tendsto (fun a ↦ (mf a : ℂ) / ((mf a : ℂ) - (j' : ℂ))) l (𝓝 1))
    (hβ : ∀ i' : ℕ, 1 ≤ i' → i' ≤ k →
      Tendsto (fun a ↦ (nf a : ℂ) / ((k : ℂ) * ((nf a : ℂ) - (k : ℂ) + (i' : ℂ)))) l
        (𝓝 (β i'))) :
    ∀ {i j : ℕ}, j ≤ i → i ≤ k →
      PolyTendsto l (fun a ↦ rescaledNumPoly k (mf a) (nf a) i j)
        (Polynomial.C (i.choose j : ℂ) * paramLimitNumPoly β i j) := by
  have hlin : ∀ {i' j' : ℕ}, 1 ≤ i' → i' ≤ k → PolyTendsto l
      (fun a ↦ (linFac k (mf a : ℂ) (nf a : ℂ) i' j').comp (scalePoly k (mf a) (nf a)))
      (paramLin β i' j') := fun {i' j'} hi1 hik ↦ by
    simp only [rescaledLinFac_eq, paramLin]; refine polyTendsto_one_sub_C_mul_X ?_
    simpa only [mul_div_assoc, mul_one] using
      ((tendsto_const_nhds (x := ((i' - j' : ℕ) : ℂ))).mul (hβ i' hi1 hik)).mul (hm_lim j')
  intro i; induction i with
  | zero =>
      intro j hji _; obtain rfl : j = 0 := by omega
      have h0 : (fun a ↦ rescaledNumPoly k (mf a) (nf a) 0 0) = fun _ ↦ 1 := by
        ext a; simp [rescaledNumPoly_def, triangularNumPoly_zero_zero]
      rw [h0, show Polynomial.C (Nat.choose 0 0 : ℂ) * paramLimitNumPoly β 0 0 = 1 by
        simp [paramLimitNumPoly]]; exact polyTendsto_const l 1
  | succ i ih =>
      intro j hji hik; induction j with
      | zero =>
          rw [show Polynomial.C ((i + 1).choose 0 : ℂ) * paramLimitNumPoly β (i + 1) 0 =
            Polynomial.C (i.choose 0 : ℂ) * paramLimitNumPoly β i 0 by simp [paramLimitNumPoly]]
          exact polyTendsto_congr
            (hm1.mono fun a ha ↦ (rescaledNumPoly_succ_zero_of_pos k ha (nf a) i).symm)
            (ih (Nat.zero_le i) (by omega))
      | succ j' ihj =>
          have hrow : PolyTendsto l
              (fun a ↦ (rowCof k (mf a : ℂ) (nf a : ℂ) i (j' + 1)).comp (scalePoly k (mf a) (nf a)))
              (∏ r ∈ Finset.range (j' + 1), paramLin β (i + 1) r) := by
            simp only [rowCof, Polynomial.prod_comp]
            exact polyTendsto_prod l _ fun _ _ ↦ hlin (by omega) hik
          rcases lt_or_eq_of_le (by omega : j' ≤ i) with hlt | rfl
          · have hji' : j' + 1 ≤ i := by omega
            have hcol : PolyTendsto l
                (fun a ↦ (colCof k (mf a : ℂ) (nf a : ℂ) i (j' + 1)).comp
                  (scalePoly k (mf a) (nf a)))
                (∏ i' ∈ Finset.Icc (j' + 2) i, paramLin β i' (j' + 1)) := by
              simp only [colCof, Polynomial.prod_comp]; exact polyTendsto_prod l _ fun i' hi' ↦ by
                rw [Finset.mem_Icc] at hi'; exact hlin (by omega) (by omega)
            have hsc : Tendsto (fun a ↦ ((((i + 2 - (j' + 1) : ℕ) : ℂ) * (nf a : ℂ)) /
                ((k : ℂ) * ((nf a : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ))))) l
                (𝓝 (((i + 2 - (j' + 1) : ℕ) : ℂ) * β (i + 1))) := by
              simpa only [mul_div_assoc] using tendsto_const_nhds.mul (hβ (i + 1) (by omega) hik)
            have ht1 := polyTendsto_mul
              (polyTendsto_mul (polyTendsto_C (hm_lim (j' + 1))) hrow) (ih hji' (by omega))
            have ht2 := polyTendsto_mul (polyTendsto_mul (polyTendsto_mul (polyTendsto_C hsc)
              (polyTendsto_const l Polynomial.X)) hcol) (ihj (by omega))
            have ht3 := polyTendsto_mul (polyTendsto_mul hrow hcol)
              (ih (by omega : j' ≤ i) (by omega))
            have hsum := polyTendsto_add (polyTendsto_add ht1 ht2) ht3
            have hident := paramLimitNumPoly_step_interior β hji'
            simp only [map_one, one_mul] at hident hsum; rw [← hident]
            exact polyTendsto_congr
              (Eventually.of_forall fun _ ↦ (rescaledNumPoly_succ_of_le hji').symm) hsum
          · have hc1 := polyTendsto_mul (polyTendsto_C (hβ (j' + 1) (by omega) hik))
              (polyTendsto_const l Polynomial.X)
            have hsum := polyTendsto_add (polyTendsto_mul hc1 (ihj (Nat.le_succ j')))
              (polyTendsto_mul hrow (ih le_rfl (by omega)))
            rw [← paramLimitNumPoly_step_diag β j']
            exact polyTendsto_congr
              (Eventually.of_forall fun a ↦ (rescaledNumPoly_succ_self_eq k (mf a) (nf a) j').symm)
              hsum
private theorem paramLimitNumPoly_fixed_eq (k n i j : ℕ) :
    paramLimitNumPoly (fun i' ↦ (n : ℂ) / ((k : ℂ) * ((n - k + i' : ℕ) : ℂ))) i j =
      limitNumPoly k n i j := by
  rw [paramLimitNumPoly, limitNumPoly_def]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
    rw [paramLin, mul_div_assoc]
private theorem polyTendsto_rescaledNumPoly_atTop {k n i j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hji : j ≤ i) (hik : i ≤ k) : PolyTendsto atTop (fun m : ℕ ↦ rescaledNumPoly k m n i j)
      (Polynomial.C (i.choose j : ℂ) * limitNumPoly k n i j) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← paramLimitNumPoly_fixed_eq k n i j]
  refine polyTendsto_rescaledNumPoly_master atTop k id (fun _ ↦ n)
    (fun i' ↦ (n : ℂ) / ((k : ℂ) * ((n - k + i' : ℕ) : ℂ)))
    (Filter.eventually_ge_atTop 1) (fun j' ↦ tendsto_natCast_div_sub (j' : ℂ)) ?_ hji hik
  intro i' hi1 _
  have hN0 : ((n - k + i' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht : Tendsto (fun _ : ℕ ↦ (1 / (k : ℂ)) * ((n : ℂ) / ((n - k + i' : ℕ) : ℂ))) atTop
      (𝓝 ((n : ℂ) / ((k : ℂ) * ((n - k + i' : ℕ) : ℂ)))) := by
    rw [show (1 / (k : ℂ)) * ((n : ℂ) / ((n - k + i' : ℕ) : ℂ)) =
      (n : ℂ) / ((k : ℂ) * ((n - k + i' : ℕ) : ℂ)) by field_simp]; exact tendsto_const_nhds
  refine ht.congr fun _ ↦ ?_
  rw [show (n : ℂ) - (k : ℂ) + (i' : ℂ) = ((n - k + i' : ℕ) : ℂ) by
    rw [Nat.cast_add, Nat.cast_sub hkn]]; field_simp

/-- Coefficientwise convergence as $m \to \infty$ of `rescaledDenPoly k m n i j` to
`limitDenPoly k n i j` for $1 \le k \le n$ and $j \le i \le k$. -/
theorem tendsto_rescaledDenPoly_coeff {k n i j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hji : j ≤ i) (hik : i ≤ k) (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (rescaledDenPoly k m n i j).coeff d) atTop
      (𝓝 ((limitDenPoly k n i j).coeff d)) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : PolyTendsto atTop (fun m : ℕ ↦ rescaledDenPoly k m n i j) (limitDenPoly k n i j) := by
    have heq : (fun m : ℕ ↦ rescaledDenPoly k m n i j) =
        fun m : ℕ ↦ ∏ j' ∈ Finset.range (j + 1), ∏ i' ∈ Finset.Icc (j' + 1) i,
          (linFac k (m : ℂ) (n : ℂ) i' j').comp (scalePoly k m n) := by
      ext m s; simp [rescaledDenPoly_def, triangularDenPoly_def, linFac, scalePoly,
        Polynomial.prod_comp]
    rw [heq, limitDenPoly_def]
    refine polyTendsto_prod atTop _ fun j' hj' ↦ polyTendsto_prod atTop _ fun i' hi' ↦ ?_
    rw [Finset.mem_range] at hj'; rw [Finset.mem_Icc] at hi'
    have hN0 : ((n - k + i' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine polyTendsto_congr (Filter.eventually_ge_atTop (k + 1) |>.mono fun m hm ↦ ?_)
      (polyTendsto_one_sub_C_mul_X
        (by simpa only [mul_one] using
          (tendsto_const_nhds (x := (((i' - j' : ℕ) : ℂ) * (n : ℂ)) /
            ((k : ℂ) * ((n - k + i' : ℕ) : ℂ)))).mul (tendsto_natCast_div_sub (j' : ℂ))))
    have hmj : (m : ℂ) - (j' : ℂ) ≠ 0 := cast_sub_ne_zero (by omega : j' < m)
    rw [linFac, scalePoly, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul,
      show (n : ℂ) - (k : ℂ) + (i' : ℂ) = ((n - k + i' : ℕ) : ℂ) by
        rw [Nat.cast_add, Nat.cast_sub hkn]]; congr 3; field_simp
  exact hpt.2 d

/-- Coefficientwise convergence as $m \to \infty$ of `rescaledNumPoly k m n i j` to
$\binom{i}{j} \cdot \mathrm{limitNumPoly}\;k\;n\;i\;j$ for $1 \le k \le n$ and $j \le i \le k$. -/
theorem tendsto_rescaledNumPoly_coeff {k n i j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hji : j ≤ i) (hik : i ≤ k) (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (rescaledNumPoly k m n i j).coeff d) atTop
      (𝓝 ((Polynomial.C (i.choose j : ℂ) * limitNumPoly k n i j).coeff d)) :=
  (polyTendsto_rescaledNumPoly_atTop hk hkn hji hik).2 d

private theorem coeff_zero_C_mul_limitNumPoly (k n i j : ℕ) :
    (Polynomial.C (i.choose j : ℂ) * limitNumPoly k n i j).coeff 0 = (i.choose j : ℂ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
    limitNumPoly_def, Polynomial.eval_prod]; simp [Polynomial.eval_prod]

/-- Coefficientwise convergence as $m \to \infty$ of the constant-term-$1$ normalized numerator
polynomial $P_{i,j}((mn / k) s)$ to `limitNumPoly k n i j`. -/
theorem tendsto_normalizedRescaledNumPoly_coeff {k n i j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hji : j ≤ i) (hik : i ≤ k) (d : ℕ) :
    Tendsto (fun m : ℕ ↦
        (Polynomial.C ((rescaledNumPoly k m n i j).eval 0)⁻¹ * rescaledNumPoly k m n i j).coeff d)
      atTop (𝓝 ((limitNumPoly k n i j).coeff d)) := by
  have hc0 := coeff_zero_C_mul_limitNumPoly k n i j ▸
    tendsto_rescaledNumPoly_coeff hk hkn hji hik 0
  have hchoose0 : (i.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hji).ne'
  have hinv : Tendsto (fun m : ℕ ↦ ((rescaledNumPoly k m n i j).eval 0)⁻¹) atTop
      (𝓝 (i.choose j : ℂ)⁻¹) := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using hc0.inv₀ hchoose0
  have hmul := (polyTendsto_mul (polyTendsto_C hinv)
    (polyTendsto_rescaledNumPoly_atTop hk hkn hji hik)).2 d
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hchoose0, map_one, one_mul] at hmul

/-- Constant-term asymptotic $\lim_{m \to \infty} m^{i - j} L_{i,j}(0) = \binom{i}{j}$ for
$1 \le k \le n$ and $j \le i \le k$. -/
theorem tendsto_mul_pow_eval_zero_ghostTriangularRat {k n i j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hji : j ≤ i) (hik : i ≤ k) :
    Tendsto
      (fun m : ℕ ↦ (m : ℂ) ^ (i - j) * evalRatFunc (ghostTriangularRat k (m : ℂ) (n : ℂ) i j) 0)
      atTop (𝓝 (i.choose j : ℂ)) := by
  refine (coeff_zero_C_mul_limitNumPoly k n i j ▸
    tendsto_rescaledNumPoly_coeff hk hkn hji hik 0).congr fun m ↦ ?_
  rw [Polynomial.coeff_zero_eq_eval_zero, rescaledNumPoly_def, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, mul_zero,
    ghostTriangularRat_eq_div_triangularPoly k (m : ℂ) (n : ℂ) hji,
    evalRatFunc_algebraMap_div (by simp), eval_zero_triangularDenPoly, div_one]

/-- At $i = j = k$, `rescaledNumPoly k m n k k` converges coefficientwise as $m \to \infty$ to
`limitNumPoly k n k k`. -/
theorem tendsto_rescaledUnreducedNumPoly_coeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (rescaledNumPoly k m n k k).coeff d) atTop
      (𝓝 ((limitNumPoly k n k k).coeff d)) := by
  simpa only [Nat.choose_self, Nat.cast_one, map_one, one_mul] using
    tendsto_rescaledNumPoly_coeff hk hkn le_rfl le_rfl d

private theorem polyTendsto_rescaledNumPoly_joint {k : ℕ} (hk : 1 ≤ k) :
    PolyTendsto (atTop ×ˢ atTop) (fun p : ℕ × ℕ ↦ rescaledNumPoly k p.1 p.2 k k)
      (jointLimitNumPoly k) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hparam : Polynomial.C (k.choose k : ℂ) *
      paramLimitNumPoly (fun _ ↦ 1 / (k : ℂ)) k k = jointLimitNumPoly k := by
    rw [Nat.choose_self, Nat.cast_one, map_one, one_mul, paramLimitNumPoly, jointLimitNumPoly_def]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      rw [paramLin, mul_one_div]
  rw [← hparam]
  refine polyTendsto_rescaledNumPoly_master (atTop ×ˢ atTop) k Prod.fst Prod.snd
    (fun _ ↦ 1 / (k : ℂ)) (tendsto_fst.eventually (Filter.eventually_ge_atTop 1))
    (fun j' ↦ (tendsto_natCast_div_sub (j' : ℂ)).comp tendsto_fst) ?_ le_rfl le_rfl
  intro i' _ _
  have ht : Tendsto (fun p : ℕ × ℕ ↦ (1 / (k : ℂ)) *
      ((p.2 : ℂ) / ((p.2 : ℂ) - ((k : ℂ) - (i' : ℂ))))) (atTop ×ˢ atTop)
      (𝓝 ((1 / (k : ℂ)) * 1)) :=
    tendsto_const_nhds.mul ((tendsto_natCast_div_sub ((k : ℂ) - (i' : ℂ))).comp tendsto_snd)
  rw [mul_one] at ht
  refine ht.congr'
    ((tendsto_snd.eventually (Filter.eventually_ge_atTop (k + 1))).mono fun p hp ↦ ?_)
  have hp0 : (p.2 : ℂ) - (k : ℂ) + (i' : ℂ) ≠ 0 := by
    rw [show (p.2 : ℂ) - (k : ℂ) + (i' : ℂ) = ((p.2 - k + i' : ℕ) : ℂ) by
      rw [Nat.cast_add, Nat.cast_sub (by omega : k ≤ p.2)]]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p.2 : ℂ) - ((k : ℂ) - (i' : ℂ)) ≠ 0 := by
    rwa [show (p.2 : ℂ) - ((k : ℂ) - (i' : ℂ)) = (p.2 : ℂ) - (k : ℂ) + (i' : ℂ) by ring]
  field_simp; ring

/-- Joint coefficientwise convergence of `rescaledNumPoly k m n k k` to `jointLimitNumPoly k` as
$\min(m, n) \to \infty$ (along `atTop ×ˢ atTop`). -/
theorem tendsto_rescaledUnreducedNumPoly_coeff_joint {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ (rescaledNumPoly k p.1 p.2 k k).coeff d) (atTop ×ˢ atTop)
      (𝓝 ((jointLimitNumPoly k).coeff d)) :=
  (polyTendsto_rescaledNumPoly_joint hk).2 d

private theorem rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (a : ℂ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).rootMultiplicity a = ∑ x ∈ s, (f x).rootMultiplicity a := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih =>
      have hx0 : f x ≠ 0 := hf x (Finset.mem_cons_self x s)
      have hs0 : (∏ y ∈ s, f y) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun y hy ↦ hf y (Finset.mem_cons_of_mem hy)
      rw [Finset.prod_cons, Finset.sum_cons, Polynomial.rootMultiplicity_mul (mul_ne_zero hx0 hs0),
        ih fun y hy ↦ hf y (Finset.mem_cons_of_mem hy)]
private theorem rootMultiplicity_one_sub_C_mul_X {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    (1 - Polynomial.C c * Polynomial.X).rootMultiplicity a = if a = 1 / c then 1 else 0 := by
  split_ifs with ha
  · subst ha
    have hfac : (1 : ℂ[X]) - Polynomial.C c * Polynomial.X =
        Polynomial.C (-c) * (Polynomial.X - Polynomial.C (1 / c)) := by
      apply Polynomial.funext; intro z; simp only [Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; field_simp; ring
    have hne : Polynomial.C (-c) * (Polynomial.X - Polynomial.C (1 / c)) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hc)) (Polynomial.X_sub_C_ne_zero _)
    rw [hfac, Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_C,
      Polynomial.rootMultiplicity_X_sub_C]; simp
  · refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ha ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hroot
    exact mul_left_cancel₀ hc (by rw [← hroot, mul_one_div_cancel hc])

/-- For $1 \le r < k$, the root multiplicity of `jointLimitNumPoly k` at $k / r$ equals $k - r$. -/
theorem rootMultiplicity_jointLimitNumPoly {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) :
    (jointLimitNumPoly k).rootMultiplicity ((k : ℂ) / (r : ℂ)) = k - r := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [jointLimitNumPoly_def, rootMultiplicity_finset_prod]
  · trans ∑ j' ∈ Finset.Icc 1 k, ∑ i' ∈ Finset.Icc (j' + 1) k, (if i' - j' = r then 1 else 0)
    · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      rw [rootMultiplicity_finset_prod _ _ _ fun _ _ ↦ one_sub_C_mul_X_ne_zero _]
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      rw [Finset.mem_Icc] at hj' hi'
      have hij0 : ((i' - j' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [rootMultiplicity_one_sub_C_mul_X (div_ne_zero hij0 hk0), one_div_div]
      have hiff : ((k : ℂ) / (r : ℂ) = (k : ℂ) / ((i' - j' : ℕ) : ℂ)) ↔ i' - j' = r := by
        rw [div_eq_div_iff hr0 hij0, mul_right_inj' hk0, Nat.cast_inj (R := ℂ), eq_comm]
      simp only [hiff]
    · trans ∑ j' ∈ Finset.Icc 1 k, (if j' ≤ k - r then 1 else 0)
      · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
        rw [Finset.mem_Icc] at hj'
        by_cases hjr : j' ≤ k - r
        · simp only [hjr, ↓reduceIte]; rw [Finset.sum_eq_single (j' + r)]
          · simp
          · intro i' hi' _; rw [Finset.mem_Icc] at hi'; simp [show i' - j' ≠ r by omega]
          · intro hmem; exfalso; apply hmem; rw [Finset.mem_Icc]; omega
        · simp only [hjr, ↓reduceIte]; refine Finset.sum_eq_zero fun i' hi' ↦ ?_
          rw [Finset.mem_Icc] at hi'; simp [show i' - j' ≠ r by omega]
      · rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
        have hflt : (Finset.Icc 1 k).filter (fun j' ↦ j' ≤ k - r) = Finset.Icc 1 (k - r) := by
          ext j'; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hflt, Nat.card_Icc]; omega
  · intro _ _; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ one_sub_C_mul_X_ne_zero _

private theorem paramLimitNumPoly_eval_ne_zero_on_closedBall {k : ℕ} {β : ℕ → ℝ}
    (hβ : ∀ j' ∈ Finset.Icc 1 k, ∀ i' ∈ Finset.Icc (j' + 1) k,
      0 ≤ ((i' - j' : ℕ) : ℝ) * β i' ∧ ((i' - j' : ℕ) : ℝ) * β i' < 1)
    {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) 1) :
    (paramLimitNumPoly (fun i' ↦ (β i' : ℂ)) k k).eval s ≠ 0 := by
  rw [mem_closedBall_zero_iff] at hs; rw [paramLimitNumPoly, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j' hj' ↦ ?_
  rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun i' hi' ↦ ?_
  obtain ⟨hc0, hc1⟩ := hβ j' hj' i' hi'
  simp only [paramLin, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  intro h0; have hnm := congrArg norm (sub_eq_zero.mp h0).symm
  rw [show ((i' - j' : ℕ) : ℂ) * (β i' : ℂ) = ((((i' - j' : ℕ) : ℝ) * β i' : ℝ) : ℂ) by
    push_cast; rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, norm_one] at hnm
  nlinarith
private theorem eventually_eval_ne_zero_of_polyTendsto {α : Type*} {l : Filter α} {F : α → ℂ[X]}
    {P : ℂ[X]} (hF : PolyTendsto l F P) {K : Set ℂ} (hK_comp : IsCompact K)
    {c : ℂ} {R : ℝ} (hK_sub : K ⊆ closedBall c R) (hP : ∀ s ∈ K, P.eval s ≠ 0) :
    ∀ᶠ a in l, ∀ s ∈ K, (F a).eval s ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨s₀, hs₀, hmin⟩ := hK_comp.exists_isMinOn hne (P.continuous.norm).continuousOn
  filter_upwards [polyTendsto_uniform_closedBall hF c R (norm_pos_iff.mpr (hP s₀ hs₀))]
    with a ha s hs h0
  have hlt := ha s (hK_sub hs); rw [h0, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ (lt_of_le_of_lt (hmin hs) hlt)
private theorem unreducedNumPoly_ne_zero_of_rescaled {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hres : ∀ s ∈ closedBall (0 : ℂ) 1, (rescaledNumPoly k m n k k).eval s ≠ 0)
    {z : ℂ} (hz : ‖z‖ ≤ (m * n : ℝ) / k) : (unreducedNumPoly k m n).eval z ≠ 0 := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set s : ℂ := z * (k : ℂ) / ((m : ℂ) * (n : ℂ))
  have hs_mem : s ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; dsimp [s]; rw [norm_div, norm_mul, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
      div_le_one (by positivity : (0 : ℝ) < (m : ℝ) * n)]
    exact (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mp hz
  have heval : (rescaledNumPoly k m n k k).eval s = (unreducedNumPoly k m n).eval z := by
    rw [rescaledNumPoly_def, Nat.sub_self, pow_zero, map_one, one_mul, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, unreducedNumPoly_def]
    congr 1; dsimp [s]; field_simp
  exact heval ▸ hres s hs_mem

/-- For fixed $1 \le k \le n$, eventually in $m$, `unreducedNumPoly k m n` has no zeros in
$|z| \le mn / k$. -/
theorem eventually_unreducedNumPoly_zeroFree_m {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ᶠ m : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ (m * n : ℝ) / k → (unreducedNumPoly k m n).eval z ≠ 0 := by
  have hpt : PolyTendsto atTop (fun m : ℕ ↦ rescaledNumPoly k m n k k) (limitNumPoly k n k k) := by
    simpa only [Nat.choose_self, Nat.cast_one, map_one, one_mul] using
      polyTendsto_rescaledNumPoly_atTop hk hkn le_rfl le_rfl
  have hparam_eq : limitNumPoly k n k k = paramLimitNumPoly
      (fun i' ↦ (((n : ℝ) / ((k : ℝ) * ((n - k + i' : ℕ) : ℝ)) : ℝ) : ℂ)) k k := by
    rw [← paramLimitNumPoly_fixed_eq]; congr 1; ext i'; push_cast; rfl
  have hev := eventually_eval_ne_zero_of_polyTendsto hpt (isCompact_closedBall (0 : ℂ) 1)
    Subset.rfl fun s hs ↦ hparam_eq ▸
      paramLimitNumPoly_eval_ne_zero_on_closedBall (fun j' hj' i' hi' ↦ by
        rw [Finset.mem_Icc] at hj' hi'; refine ⟨by positivity, ?_⟩
        rw [mul_div_assoc', div_lt_one (mul_pos (by exact_mod_cast hk)
            (by exact_mod_cast (by omega : 0 < n - k + i'))),
          Nat.cast_sub (by omega : j' ≤ i'), Nat.cast_add, Nat.cast_sub hkn]
        have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have hikR : (i' : ℝ) ≤ k := by exact_mod_cast hi'.2
        have hj1R : (1 : ℝ) ≤ j' := by exact_mod_cast hj'.1
        have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith) hs
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with m hm hres z hz
  exact unreducedNumPoly_ne_zero_of_rescaled hk hm (by omega) hres hz

/-- For fixed $1 \le k \le n$, only finitely many $m \ge k$ give a zero of `(mgfRat k m n).num`
in $|z| \le mn / k$. -/
theorem finite_m_with_zero_in_closedDisk {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    {m : ℕ | k ≤ m ∧ ∃ z : ℂ, ‖z‖ ≤ (m * n : ℝ) / k ∧ (mgfRat k m n).num.eval z = 0}.Finite := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (eventually_unreducedNumPoly_zeroFree_m hk hkn)
  refine (Set.finite_Iio M₀).subset fun m ⟨hkm, z, hz, hnum⟩ ↦ ?_
  rw [Set.mem_Iio]; by_contra hge
  exact hM₀ m (not_lt.mp hge) z hz (eval_unreducedNumPoly_eq_zero_of_num_eval_eq_zero hkm hkn hnum)

/-- For fixed $k \ge 1$, there exists $N_0$ such that for all $m, n \ge N_0$,
`unreducedNumPoly k m n` has no zeros in $|z| \le mn / k$. -/
theorem eventually_unreducedNumPoly_zeroFree_joint {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ m n : ℕ, N₀ ≤ m → N₀ ≤ n → ∀ z : ℂ,
      ‖z‖ ≤ (m * n : ℝ) / k → (unreducedNumPoly k m n).eval z ≠ 0 := by
  have hjl_eq : jointLimitNumPoly k =
      paramLimitNumPoly (fun _ ↦ ((1 / (k : ℝ) : ℝ) : ℂ)) k k := by
    rw [jointLimitNumPoly_def, paramLimitNumPoly]; exact Finset.prod_congr rfl fun _ _ ↦
      Finset.prod_congr rfl fun _ _ ↦ by simp [paramLin, div_eq_mul_inv]
  have hev := eventually_eval_ne_zero_of_polyTendsto (polyTendsto_rescaledNumPoly_joint hk)
    (isCompact_closedBall (0 : ℂ) 1) Subset.rfl fun s hs ↦ hjl_eq ▸
      paramLimitNumPoly_eval_ne_zero_on_closedBall (fun j' hj' i' hi' ↦ by
        rw [Finset.mem_Icc] at hj' hi'; exact ⟨by positivity, by
          rw [mul_one_div, div_lt_one (by exact_mod_cast hk)]
          exact_mod_cast (by omega : i' - j' < k)⟩) hs
  rw [Filter.Eventually, Filter.mem_prod_same_iff] at hev
  obtain ⟨u, hu, hprod⟩ := hev; obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.mp hu
  exact ⟨max N₁ 1, fun m n hm hn _ hz ↦
    unreducedNumPoly_ne_zero_of_rescaled hk (le_trans (le_max_right N₁ 1) hm)
      (le_trans (le_max_right N₁ 1) hn) (hprod (Set.mk_mem_prod
        (hN₁ m (le_trans (le_max_left N₁ 1) hm)) (hN₁ n (le_trans (le_max_left N₁ 1) hn)))) hz⟩

private theorem analyticOrderNatAt_polynomial_eval_eq_rootMultiplicity {P : ℂ[X]} (hP : P ≠ 0)
    (z₀ : ℂ) : analyticOrderNatAt (fun z ↦ P.eval z) z₀ = P.rootMultiplicity z₀ := by
  obtain ⟨Q, hPQ, hndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z₀
  have hord : analyticOrderAt (fun z ↦ P.eval z) z₀ = (P.rootMultiplicity z₀ : ℕ∞) := by
    refine (polynomial_analyticAt P z₀).analyticOrderAt_eq_natCast.mpr ⟨fun z ↦ Q.eval z,
      polynomial_analyticAt Q z₀, Polynomial.dvd_iff_isRoot.not.mp hndvd,
      Eventually.of_forall fun z ↦ ?_⟩
    nth_rw 1 [hPQ]; simp [smul_eq_mul]
  simp [analyticOrderNatAt, hord]
private theorem jointLimitNumPoly_eval_ne_zero_of_dist_le {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k)
    {z : ℂ} (hz_ne : z ≠ (k : ℂ) / (r : ℂ))
    (hz_dist : ‖z - (k : ℂ) / (r : ℂ)‖ ≤ 1 / (k : ℝ)) : (jointLimitNumPoly k).eval z ≠ 0 := by
  rw [jointLimitNumPoly_def, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j' hj' ↦ ?_
  rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun i' hi' ↦ ?_
  rw [Finset.mem_Icc] at hj' hi'; simp only [Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  intro h0; set u : ℕ := i' - j'
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu0 : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_eq : z = (k : ℂ) / (u : ℂ) :=
    mul_left_cancel₀ (div_ne_zero hu0 hk0) (by rw [(sub_eq_zero.mp h0).symm]; field_simp)
  by_cases hrir : u = r
  · exact hz_ne (hrir ▸ hz_eq)
  · rw [hz_eq] at hz_dist
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hprod_pos : (0 : ℝ) < (u : ℝ) * r :=
      mul_pos (by exact_mod_cast (by omega : 0 < u)) (by exact_mod_cast hr1)
    have hsub : (k : ℂ) / (u : ℂ) - (k : ℂ) / (r : ℂ) =
        (((k : ℝ) * ((r : ℝ) - u) / ((u : ℝ) * r) : ℝ) : ℂ) := by
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk_pos,
      abs_of_pos hprod_pos, div_le_div_iff₀ hprod_pos hk_pos] at hz_dist
    have habs_ge : (1 : ℝ) ≤ |(r : ℝ) - (u : ℝ)| := by
      rcases lt_or_gt_of_ne hrir with hlt | hgt
      · have hle : (u : ℝ) + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hle : (r : ℝ) + 1 ≤ u := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        rw [abs_of_nonpos (by linarith)]; linarith
    have hden_lt : (u : ℝ) * r < (k : ℝ) * k := mul_lt_mul''
      (by exact_mod_cast (by omega : u < k)) (by exact_mod_cast hrk) (by positivity) (by positivity)
    nlinarith

/-- Root clustering via Rouché's theorem: for $1 \le r < k$ and $0 < \varepsilon \le 1 / k$,
for sufficiently large $m, n$, `rescaledNumPoly k m n k k` has $k - r$ zeros in
`ball ((k : ℂ) / r) ε`. -/
theorem root_clustering_joint {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (k : ℝ)) :
    ∃ N₀ : ℕ, ∀ m n : ℕ, N₀ ≤ m → N₀ ≤ n →
      (∑ᶠ z ∈ ball ((k : ℂ) / (r : ℂ)) ε,
        analyticOrderNatAt (fun w ↦ (rescaledNumPoly k m n k k).eval w) z) = k - r := by
  set c : ℂ := (k : ℂ) / (r : ℂ)
  have hsphere_ne : ∀ z ∈ sphere c ε, (jointLimitNumPoly k).eval z ≠ 0 := fun z hz ↦ by
    rw [mem_sphere_iff_norm] at hz
    refine jointLimitNumPoly_eval_ne_zero_of_dist_le hr1 hrk (fun heq ↦ ?_) (hz.le.trans hε_le)
    rw [heq, sub_self, norm_zero] at hz; linarith
  have hsphere_nonempty : (sphere c ε).Nonempty := ⟨c + (ε : ℂ), by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]⟩
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere c ε).exists_isMinOn hsphere_nonempty
    ((jointLimitNumPoly k).continuous.norm).continuousOn
  have hunif := polyTendsto_uniform_closedBall
    (polyTendsto_rescaledNumPoly_joint (by omega : 1 ≤ k)) c ε
    (norm_pos_iff.mpr (hsphere_ne z₀ hz₀))
  rw [Filter.Eventually, Filter.mem_prod_same_iff] at hunif
  obtain ⟨u, hu, hprod⟩ := hunif; obtain ⟨N₀, hN₀⟩ := Filter.mem_atTop_sets.mp hu
  refine ⟨N₀, fun m n hm hn ↦ ?_⟩
  have hbound : ∀ z ∈ sphere c ε,
      ‖(jointLimitNumPoly k).eval z - (rescaledNumPoly k m n k k).eval z‖ <
        ‖(jointLimitNumPoly k).eval z‖ := fun z hz ↦ by
    rw [norm_sub_rev]; exact (hprod (Set.mk_mem_prod (hN₀ m hm) (hN₀ n hn)) z
      (sphere_subset_closedBall hz)).trans_le (hmin hz)
  rw [← TauCeti.rouche (c := c) (R := ε) (polynomial_analyticOnNhd (jointLimitNumPoly k) _)
    (polynomial_analyticOnNhd (rescaledNumPoly k m n k k) _) hbound]
  have hjl_ne : jointLimitNumPoly k ≠ 0 := jointLimitNumPoly_def k ▸
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      one_sub_C_mul_X_ne_zero _
  have hsingle : (∑ᶠ z ∈ ball c ε, analyticOrderNatAt (fun w ↦ (jointLimitNumPoly k).eval w) z) =
      analyticOrderNatAt (fun w ↦ (jointLimitNumPoly k).eval w) c := by
    have hsub : (({c} : Finset ℂ) : Set ℂ) ⊆ ball c ε := by simp [mem_ball_self hε_pos]
    rw [finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) hsub, Finset.sum_singleton]
    obtain ⟨hzb, hzs⟩ := hz
    rw [Finset.mem_coe, Finset.mem_singleton]; by_contra hzc; rw [mem_ball_iff_norm] at hzb
    exact jointLimitNumPoly_eval_ne_zero_of_dist_le hr1 hrk hzc (hzb.le.trans hε_le)
      (apply_eq_zero_of_analyticOrderNatAt_ne_zero (𝕜 := ℂ)
        (f := fun w ↦ (jointLimitNumPoly k).eval w) (Function.mem_support.mp hzs))
  rw [hsingle, analyticOrderNatAt_polynomial_eval_eq_rootMultiplicity hjl_ne c,
    rootMultiplicity_jointLimitNumPoly hr1 hrk]

/-- Conditional finiteness of counterexamples for fixed $k$: given symmetry of `mgfRat`, only
finitely many pairs $m, n \ge k$ give a zero of `(mgfRat k m n).num` in $|z| \le mn / k$. -/
theorem finite_pairs_with_zero_in_closedDisk_of_symm {k : ℕ}
    (hsym : ∀ m n : ℕ, k ≤ m → k ≤ n → mgfRat k m n = mgfRat k n m) :
    {p : ℕ × ℕ | k ≤ p.1 ∧ k ≤ p.2 ∧
      ∃ z : ℂ, ‖z‖ ≤ (p.1 * p.2 : ℝ) / k ∧ (mgfRat k p.1 p.2).num.eval z = 0}.Finite := by
  rcases eq_or_ne k 0 with rfl | hk0
  · suffices {p : ℕ × ℕ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        ∃ z : ℂ, ‖z‖ ≤ (p.1 * p.2 : ℝ) / (0 : ℕ) ∧ (mgfRat 0 p.1 p.2).num.eval z = 0} = ∅ by
      rw [this]; exact Set.finite_empty
    ext ⟨m, n⟩; simp [mgfRat_def]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  obtain ⟨N₀, hN₀⟩ := eventually_unreducedNumPoly_zeroFree_joint hk
  set S : ℕ → Set ℕ := fun n ↦
    {m : ℕ | k ≤ m ∧ ∃ z : ℂ, ‖z‖ ≤ (m * n : ℝ) / k ∧ (mgfRat k m n).num.eval z = 0}
  have hfin1 : (⋃ n ∈ Finset.Ico k N₀, (fun m ↦ (m, n)) '' S n).Finite :=
    (Finset.Ico k N₀).finite_toSet.biUnion fun n hn ↦
      (finite_m_with_zero_in_closedDisk hk (Finset.mem_Ico.mp hn).1).image _
  have hfin2 : (⋃ m ∈ Finset.Ico k N₀, (fun n ↦ (m, n)) '' S m).Finite :=
    (Finset.Ico k N₀).finite_toSet.biUnion fun m hm ↦
      (finite_m_with_zero_in_closedDisk hk (Finset.mem_Ico.mp hm).1).image _
  refine (hfin1.union hfin2).subset fun ⟨m, n⟩ ⟨hkm, hkn, z, hz, hnum⟩ ↦ ?_
  by_cases hn_lt : n < N₀
  · exact Or.inl (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hkn, hn_lt⟩) ⟨m, ⟨hkm, z, hz, hnum⟩, rfl⟩)
  · by_cases hm_lt : m < N₀
    · exact Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hkm, hm_lt⟩)
        ⟨n, ⟨hkn, z, by rwa [mul_comm (n : ℝ)], by rwa [← hsym m n hkm hkn]⟩, rfl⟩)
    · exact False.elim (hN₀ m n (not_lt.mp hm_lt) (not_lt.mp hn_lt) z hz
        (eval_unreducedNumPoly_eq_zero_of_num_eval_eq_zero hkm hkn hnum))

end Papers.arxiv_2602_07563
