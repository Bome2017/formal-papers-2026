/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxuan Chen, Chance Crigler, Shengtao
   Ding, Dana Paquin, Julian Schennach, "On the magic positivity of the Ehrhart polynomials of
   dilated base polytope of minimal matroid", arXiv:2610.32050,
   https://arxiv.org/abs/2610.32050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32050.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The $(n - k - 1)$-th Dilate of $D_{k,n}$ and Subcritical $m$-Index Lower Bound

This module formalizes Section 2 and the subcritical $m$-index lower bound of
`Magic_Positivity.tex` (`arXiv:2610.32050v1`, `arXiv:2610.32050`)
under standard Lean axioms. Expanding $Q_{k,n}((n - k - 1)x)$ and $S_{k,n}(\sigma x)$ in the
magic-positive basis, we evaluate the leading coordinate $\alpha_{k-1}$ for integers $1 \le n \le k$
via Chu--Vandermonde, establish reflection symmetry of $\alpha_{k-1}$ about $n = k + 1$, locate all
$2(k - 1)$ real roots of $\alpha_{k-1}(k, n)$ inside $(1, 2k + 1)$ via the Intermediate Value
Theorem, deduce $\alpha_{k-1}(k, n) > 0$ for $n \ge 2k + 1$, and conclude that
$D_{k,n}((n - k - 1)x)$ has a strictly negative $x^{n-2}(x + 1)$ magic-basis coefficient whenever
$1 \le k < \lfloor n / 2 \rfloor$, yielding $m\text{-index}(B(T_{k,n})) \ge n - k$.

## Main declarations

- `Papers.«arxiv-2610.32050».Qpoly_subcritical_magicCoeff_top`,
  `Papers.«arxiv-2610.32050».Qpoly_subcritical_magicCoeff_sub_one_neg`,
  `Papers.«arxiv-2610.32050».Qpoly_subcritical_boundary_one_two`: vanishing of the $x^{n-k}$
  magic-basis coordinate and strict negativity of the $x^{n-k-1}(x + 1)$ coordinate of
  $Q_{k,n}((n - k - 1)x)$ for $k + 2 \le n$, together with boundary sharpness at $(k, n) = (1, 2)$.
- `Papers.«arxiv-2610.32050».alphaCoeff_eq_alphaFormula`,
  `Papers.«arxiv-2610.32050».alphaCoeff_eq_alphaFormulaFull`,
  `Papers.«arxiv-2610.32050».Spoly_comp_eq_sum_alphaCoeff`: Stirling-number formulas and
  magic-basis expansion of $S_{k,n}(\sigma x)$.
- `Papers.«arxiv-2610.32050».alphaCoeff_top_eq`,
  `Papers.«arxiv-2610.32050».alphaCoeff_top_nat_le`,
  `Papers.«arxiv-2610.32050».alphaCoeff_top_source_formula_counterexample`: closed binomial form of
  $\alpha_{k-1}$, repaired alternating formula $(-1)^{n+1}(k - n + 1)$ for $1 \le n \le k$, and
  machine-checked counterexamples to the literal source expression $(-1)^{n+1}(k - n - 1)$ at
  $(k, n) = (3, 2)$ and $(k, n) = (1, 1)$.
- `Papers.«arxiv-2610.32050».alphaCoeff_top_centered_eq`,
  `Papers.«arxiv-2610.32050».alphaCoeff_top_symm`,
  `Papers.«arxiv-2610.32050».alphaCoeff_top_symm_sub`: symmetry of $\alpha_{k-1}(k, n)$ in $n$
  about $k + 1$.
- `Papers.«arxiv-2610.32050».alphaCoeff_top_pos_of_two_mul_add_one_le_real`,
  `Papers.«arxiv-2610.32050».alphaCoeff_top_pos_of_subcritical`,
  `Papers.«arxiv-2610.32050».Dpoly_subcritical_magicCoeff_neg`,
  `Papers.«arxiv-2610.32050».Dpoly_subcritical_not_isMagicPositive`,
  `Papers.«arxiv-2610.32050».minimalMatroid_subcritical_not_isDilateMagicPositive`,
  `Papers.«arxiv-2610.32050».minimalMatroid_subcritical_le_mIndex`: positivity of $\alpha_{k-1}$,
  failure of magic positivity at dilate $n - k - 1$, and $m\text{-index}(B(T_{k,n})) \ge n - k$ for
  $1 \le k < \lfloor n / 2 \rfloor$.

## Source correspondence

In `Magic_Positivity.tex` (`arXiv:2610.32050v1`):
- Section 2 Lemma 1 (`Magic_Positivity.tex:349–372`): `Qpoly_subcritical_magicCoeff_top`,
  `Qpoly_subcritical_magicCoeff_sub_one_neg`, `Qpoly_subcritical_boundary_one_two`.
- `\label{lemdilS}`, `\label{eqdilS}` (`Magic_Positivity.tex:378–405`):
  `alphaCoeff_eq_alphaFormulaFull`, `alphaCoeff_eq_alphaFormula`,
  `SpolyReal_comp_eq_sum_alphaCoeff`, `Spoly_comp_eq_sum_alphaCoeff`,
  `Spoly_comp_natCast_eq_sum_alphaCoeff`.
- `\label{lemalphakm1}` (`Magic_Positivity.tex:415–471`): `alphaCoeff_top_eq`,
  `alphaCoeff_top_nat_le`, `alphaCoeff_top_source_formula_counterexample`.
- `\label{lemalphasym}` (`Magic_Positivity.tex:479–495`): `alphaCoeff_top_centered_eq`,
  `alphaCoeff_top_symm`, `alphaCoeff_top_symm_sub`.
- `\label{thm:n-k-1}` (`Magic_Positivity.tex:241–245, 499–521`):
  `alphaCoeff_top_pos_of_two_mul_add_one_le_real`, `alphaCoeff_top_pos_of_subcritical`,
  `minimalMatroid_le_mIndex_of_two_mul_add_one_le`, `Dpoly_subcritical_magicCoeff_neg`,
  `Dpoly_subcritical_not_isMagicPositive`,
  `minimalMatroid_subcritical_not_isDilateMagicPositive`,
  `minimalMatroid_subcritical_le_mIndex`.

## Formalization notes

See `README.md#formalization-notes`: in Lemma 3 (`\label{lemalphakm1}`,
`Magic_Positivity.tex:415, 469`), the final simplification prints $(-1)^{n+1}(k - n - 1)$ instead
of $(-1)^{n+1}(k - n + 1)$; repaired in `alphaCoeff_top_nat_le` and refuted at $(k, n) = (3, 2)$
and $(k, n) = (1, 1)$ in `alphaCoeff_top_source_formula_counterexample`.
-/

public section

namespace Papers.arxiv_2610_32050

open Polynomial Matroid

/-! ### 1. Subcritical Magic-Basis Coefficients of $Q_{k,n}((n - k - 1)x)$ -/

private noncomputable def magicLinearFactor (a b : ℕ → ℝ) (i : ℕ) : ℝ[X] :=
  C (a i) * Polynomial.magicBasis ℝ 1 0 + C (b i) * Polynomial.magicBasis ℝ 1 1

private lemma natDegree_magicLinearFactor_le (a b : ℕ → ℝ) (i : ℕ) :
    (magicLinearFactor a b i).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_magicBasis_le (by omega))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_magicBasis_le (by omega))

private lemma magicCoeff_magicLinearFactor_zero (a b : ℕ → ℝ) (i : ℕ) :
    (magicLinearFactor a b i).magicCoeff 1 0 = a i := by
  change (C (a i) * Polynomial.magicBasis ℝ 1 0 +
      C (b i) * Polynomial.magicBasis ℝ 1 1).magicCoeff 1 0 = a i
  rw [magicCoeff_add, magicCoeff_C_mul, magicCoeff_C_mul, magicCoeff_magicBasis (by omega),
    magicCoeff_magicBasis (by omega)]
  simp

private lemma magicCoeff_magicLinearFactor_one (a b : ℕ → ℝ) (i : ℕ) :
    (magicLinearFactor a b i).magicCoeff 1 1 = b i := by
  change (C (a i) * Polynomial.magicBasis ℝ 1 0 +
      C (b i) * Polynomial.magicBasis ℝ 1 1).magicCoeff 1 1 = b i
  rw [magicCoeff_add, magicCoeff_C_mul, magicCoeff_C_mul, magicCoeff_magicBasis (by omega),
    magicCoeff_magicBasis (by omega)]
  simp

private lemma prod_magicLinearFactor_natDegree_le (a b : ℕ → ℝ) (m : ℕ) :
    (∏ i ∈ Finset.range m, magicLinearFactor a b i).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (natDegree_magicLinearFactor_le a b m))

private lemma prod_magicLinearFactor_magicCoeff_top (a b : ℕ → ℝ) (m : ℕ) :
    (∏ i ∈ Finset.range m, magicLinearFactor a b i).magicCoeff m m =
      ∏ i ∈ Finset.range m, b i := by
  induction m with
  | zero =>
    simpa [magicBasis_zero] using
      (magicCoeff_magicBasis (R := ℝ) (d := 0) (i := 0) (k := 0) le_rfl)
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      magicCoeff_mul (prod_magicLinearFactor_natDegree_le a b m)
        (natDegree_magicLinearFactor_le a b m) le_rfl]
    rw [Finset.sum_eq_single (m, 1)]
    · rw [ih, magicCoeff_magicLinearFactor_one]
    · intro uv huv hne
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : m < uv.1
      · rw [magicCoeff_of_gt hu, zero_mul]
      · have hv : 1 < uv.2 := by
          rcases uv with ⟨u, v⟩
          dsimp only at huv hu ⊢
          by_contra hle
          exact hne (Prod.ext (by omega) (by omega))
        rw [magicCoeff_of_gt hv, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma prod_magicLinearFactor_magicCoeff_sub_one (a b : ℕ → ℝ) :
    ∀ {m : ℕ}, 1 ≤ m →
      (∏ i ∈ Finset.range m, magicLinearFactor a b i).magicCoeff m (m - 1) =
        ∑ j ∈ Finset.range m, a j * ∏ i ∈ (Finset.range m).erase j, b i
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    simp [magicCoeff_magicLinearFactor_zero]
  | m + 2, _ => by
    set r := m + 1
    have hr : 1 ≤ r := by omega
    rw [show m + 2 - 1 = r by omega]
    rw [Finset.prod_range_succ _ r,
      magicCoeff_mul (prod_magicLinearFactor_natDegree_le a b r)
        (natDegree_magicLinearFactor_le a b r) (by omega : r ≤ r + 1)]
    have hanti :
        ∑ uv ∈ Finset.antidiagonal r,
          (∏ i ∈ Finset.range r, magicLinearFactor a b i).magicCoeff r uv.1 *
            (magicLinearFactor a b r).magicCoeff 1 uv.2 =
          (∏ i ∈ Finset.range r, magicLinearFactor a b i).magicCoeff r r *
            (magicLinearFactor a b r).magicCoeff 1 0 +
          (∏ i ∈ Finset.range r, magicLinearFactor a b i).magicCoeff r (r - 1) *
            (magicLinearFactor a b r).magicCoeff 1 1 := by
      have hpair : ({(r, 0), (r - 1, 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal r := by
        intro uv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at huv
        rcases huv with rfl | rfl <;> rw [Finset.mem_antidiagonal] <;> omega
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair (by intro h; have := congrArg Prod.snd h; simp at this)]
      · intro uv huv hnot
        rw [Finset.mem_antidiagonal] at huv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hv : 1 < uv.2 := by
          rcases uv with ⟨u, v⟩
          simp only [Prod.mk.injEq] at hnot
          dsimp only at huv ⊢
          omega
        rw [magicCoeff_of_gt hv, mul_zero]
    rw [hanti, prod_magicLinearFactor_magicCoeff_top, magicCoeff_magicLinearFactor_zero,
      prod_magicLinearFactor_magicCoeff_sub_one a b hr, magicCoeff_magicLinearFactor_one]
    rw [show m + 2 = r + 1 from rfl, Finset.sum_range_succ _ r, add_comm]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have herase : (Finset.range (r + 1)).erase j = insert r ((Finset.range r).erase j) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]
        omega
      have hrnot : r ∉ (Finset.range r).erase j := by simp
      rw [herase, Finset.prod_insert hrnot]
      ring
    · have herase : (Finset.range (r + 1)).erase r = Finset.range r := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [herase, mul_comm]

private lemma Qpoly_subcritical_eq_prod_magicLinearFactor (k n : ℕ) :
    (Qpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X) =
      C (((n - k).factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range (n - k),
          magicLinearFactor (fun j ↦ ((n - k - j : ℕ) : ℝ)) (fun j ↦ (j : ℝ) - 1) i := by
  rw [Qpoly_comp_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < n - k := Finset.mem_range.mp hi
  change C ((n - k - 1 : ℕ) : ℝ) * X + C ((n - k - i : ℕ) : ℝ) =
    C ((n - k - i : ℕ) : ℝ) * Polynomial.magicBasis ℝ 1 0 +
      C ((i : ℝ) - 1) * Polynomial.magicBasis ℝ 1 1
  rw [magicBasis_def, magicBasis_def]
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_one, Nat.sub_self]
  have hcast1 : (((n - k - 1 : ℕ) : ℝ)) = ((n - k : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one]
  have hcast2 : (((n - k - i : ℕ) : ℝ)) = ((n - k : ℕ) : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub him.le]
  rw [hcast1, hcast2, ← C_1]
  simp only [map_sub, map_one]
  ring

/-- For $k + 2 \le n$, the leading magic-basis coordinate (the coefficient of $x^{n - k}$) of the
$(n - k - 1)$-th dilate $Q_{k,n}((n - k - 1)x)$ vanishes. -/
theorem Qpoly_subcritical_magicCoeff_top {k n : ℕ} (hkn : k + 2 ≤ n) :
    ((Qpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X)).magicCoeff (n - k) (n - k) = 0 := by
  rw [Qpoly_subcritical_eq_prod_magicLinearFactor, magicCoeff_C_mul,
    prod_magicLinearFactor_magicCoeff_top]
  have hzero : ∏ i ∈ Finset.range (n - k), ((i : ℝ) - 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < n - k)) (by norm_num)
  rw [hzero, mul_zero]

/-- For $k + 2 \le n$, the subleading magic-basis coordinate (the coefficient of
$x^{n - k - 1}(x + 1)$) of $Q_{k,n}((n - k - 1)x)$ is strictly negative. -/
theorem Qpoly_subcritical_magicCoeff_sub_one_neg {k n : ℕ} (hkn : k + 2 ≤ n) :
    ((Qpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X)).magicCoeff (n - k) (n - k - 1) < 0 := by
  set m := n - k
  have hm : 2 ≤ m := by omega
  rw [Qpoly_subcritical_eq_prod_magicLinearFactor, magicCoeff_C_mul,
    prod_magicLinearFactor_magicCoeff_sub_one _ _ (by omega : 1 ≤ m)]
  have hsingle :
      (∑ j ∈ Finset.range m,
          ((m - j : ℕ) : ℝ) * ∏ i ∈ (Finset.range m).erase j, ((i : ℝ) - 1)) =
        ((m - 1 : ℕ) : ℝ) * ∏ i ∈ (Finset.range m).erase 1, ((i : ℝ) - 1) := by
    refine Finset.sum_eq_single 1 (fun j _ hj1 ↦ ?_)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))
    have hmem1 : 1 ∈ (Finset.range m).erase j :=
      Finset.mem_erase.mpr ⟨hj1.symm, Finset.mem_range.mpr hm⟩
    rw [Finset.prod_eq_zero hmem1 (by norm_num), mul_zero]
  rw [hsingle]
  have hmem0 : 0 ∈ (Finset.range m).erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.mul_prod_erase ((Finset.range m).erase 1) (fun i : ℕ ↦ (i : ℝ) - 1) hmem0]
  have hrest_pos : 0 < ∏ i ∈ ((Finset.range m).erase 1).erase 0, ((i : ℝ) - 1) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hi
    have hi2 : 2 ≤ i := by omega
    have hiR : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
    linarith
  have hprod_neg :
      (((0 : ℕ) : ℝ) - 1) * ∏ i ∈ ((Finset.range m).erase 1).erase 0, ((i : ℝ) - 1) < 0 := by
    simp only [Nat.cast_zero, zero_sub, neg_one_mul]
    linarith
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hfac_pos : (0 : ℝ) < ((m.factorial : ℝ)⁻¹) := by positivity
  exact mul_neg_of_pos_of_neg hfac_pos (mul_neg_of_pos_of_neg hm1_pos hprod_neg)

/-- Boundary sharpness at $(k, n) = (1, 2)$ where $n - k = 1$: the $(n - k - 1)$-th dilate is the
constant polynomial $Q_{1,2}(0 \cdot x) = 1 = (x + 1) - x$, whose degree-$1$ magic-basis
coordinates are $-1$ at $x$ and $+1 > 0$ at $x + 1$. -/
theorem Qpoly_subcritical_boundary_one_two :
    ((Qpoly 1 2).comp (C ((2 - 1 - 1 : ℕ) : ℝ) * X)).magicCoeff (2 - 1) (2 - 1) = -1 ∧
    ((Qpoly 1 2).comp (C ((2 - 1 - 1 : ℕ) : ℝ) * X)).magicCoeff (2 - 1) (2 - 1 - 1) = 1 := by
  have hcomp : (Qpoly 1 2).comp (C ((2 - 1 - 1 : ℕ) : ℝ) * X) =
      Polynomial.magicBasis ℝ 1 0 - Polynomial.magicBasis ℝ 1 1 := by
    rw [Qpoly_comp_eq_prod, magicBasis_def, magicBasis_def]
    simp
  rw [show 2 - 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, hcomp]
  rw [magicCoeff_sub, magicCoeff_sub, magicCoeff_magicBasis (by omega),
    magicCoeff_magicBasis (by omega), magicCoeff_magicBasis (by omega),
    magicCoeff_magicBasis (by omega)]
  norm_num

/-! ### 2. Magic-Basis Expansion of $S_{k,n}(\sigma x)$ and Stirling Formulas -/

private lemma prod_X_add_succ_eq_descPochhammer_comp (j : ℕ) :
    ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℝ)) =
      (descPochhammer ℝ j).comp (X + C (j : ℝ)) := by
  have hdesc : descPochhammer ℝ j = ∏ i ∈ Finset.range j, (X - C (i : ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih => rw [descPochhammer_succ_right, ih, Finset.prod_range_succ, C_eq_natCast]
  rw [hdesc, prod_comp, ← Finset.prod_range_reflect (fun i ↦ X + C ((i + 1 : ℕ) : ℝ)) j]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hij : i < j := Finset.mem_range.mp hi
  rw [sub_comp, X_comp, C_comp, show j - 1 - i + 1 = j - i by omega, Nat.cast_sub hij.le, map_sub]
  ring

private lemma SpolyReal_comp_eq_sum_alphaFormulaFull {k : ℕ} (n σ : ℝ) :
    (SpolyReal k n).comp (C σ * X) =
      ∑ r ∈ Finset.range k, C (alphaFormulaFull k n σ r) * Polynomial.magicBasis ℝ (k - 1) r := by
  rw [SpolyReal_def, sum_comp]
  have hterm : ∀ j ∈ Finset.range k,
      (C (Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹) *
          ∏ m ∈ Finset.range j, (X + C ((m + 1 : ℕ) : ℝ))).comp (C σ * X) =
        ∑ r ∈ Finset.range k,
          C (Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹ *
            ∑ i ∈ Finset.range (j + 1), (Nat.signedStirlingFirst j i : ℝ) *
              ∑ t ∈ Finset.range (i + 1),
                if t ≤ r then
                  (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                    ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
                else 0) *
            Polynomial.magicBasis ℝ (k - 1) r := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    rw [mul_comp, C_comp, prod_X_add_succ_eq_descPochhammer_comp, comp_assoc, add_comp, X_comp,
      C_comp, descPochhammer_eq_sum_C_signedStirlingFirst ℝ j, sum_comp]
    have hinner_i : ∀ i ∈ Finset.range (j + 1),
        (C (Nat.signedStirlingFirst j i : ℝ) * (X : ℝ[X]) ^ i).comp (C σ * X + C (j : ℝ)) =
          ∑ r ∈ Finset.range k,
            C ((Nat.signedStirlingFirst j i : ℝ) *
              ∑ t ∈ Finset.range (i + 1),
                if t ≤ r then
                  (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                    ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
                else 0) *
              Polynomial.magicBasis ℝ (k - 1) r := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_comp, C_comp, pow_comp, X_comp, add_pow]
      have hinner_t : ∀ t ∈ Finset.range (i + 1),
          (C σ * X) ^ t * C (j : ℝ) ^ (i - t) * (i.choose t : ℝ[X]) =
            ∑ r ∈ Finset.range k,
              C (if t ≤ r then
                  (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                    ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
                else 0) *
                Polynomial.magicBasis ℝ (k - 1) r := by
        intro t ht
        have hti : t ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have htk : t ≤ k - 1 := by omega
        have hmon : (C σ * X) ^ t * C (j : ℝ) ^ (i - t) * (i.choose t : ℝ[X]) =
            C ((i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t)) * (X : ℝ[X]) ^ t := by
          rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, map_mul, map_mul]
          ring
        have hxp : (X : ℝ[X]) ^ t =
            ∑ r ∈ Finset.range k,
              C (if t ≤ r then
                  (-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ)
                else 0) *
                Polynomial.magicBasis ℝ (k - 1) r := by
          rw [X_pow_eq_sum_magicBasis htk]
          calc
            ∑ r ∈ Finset.Icc t (k - 1),
                C ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ)) *
                  Polynomial.magicBasis ℝ (k - 1) r
                = ∑ r ∈ Finset.Icc t (k - 1),
                    C (if t ≤ r then
                        (-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ)
                      else 0) *
                      Polynomial.magicBasis ℝ (k - 1) r := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [Finset.mem_Icc] at hr
              simp only [hr.1, ↓reduceIte]
            _ = ∑ r ∈ Finset.range k,
                  C (if t ≤ r then
                      (-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ)
                    else 0) *
                    Polynomial.magicBasis ℝ (k - 1) r := by
              refine Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)
              · rw [Finset.mem_Icc] at hr
                exact Finset.mem_range.mpr (by omega)
              · rw [Finset.mem_range] at hr
                rw [Finset.mem_Icc, not_and] at hnot
                have hlt : ¬ t ≤ r := fun hle ↦ hnot hle (by omega)
                simp only [hlt, ↓reduceIte, map_zero, zero_mul]
        rw [hmon, hxp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs
        · rw [← mul_assoc, ← C_mul]
        · simp
      rw [Finset.sum_congr rfl hinner_t, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_congr rfl hinner_i, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [alphaFormulaFull_def, map_sum, Finset.sum_mul]

private lemma alphaFormula_eq_alphaFormulaFull (k : ℕ) (n σ : ℝ) (r : ℕ) :
    alphaFormula k n σ r = alphaFormulaFull k n σ r := by
  rw [alphaFormula_def, alphaFormulaFull_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  calc
    ∑ t ∈ Finset.range (min i r + 1),
        (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
          ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
        = ∑ t ∈ Finset.range (min i r + 1),
            if t ≤ r then
              (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
            else 0 := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htr : t ≤ r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)).trans (min_le_right i r)
          simp only [htr, ↓reduceIte]
    _ = ∑ t ∈ Finset.range (i + 1),
          if t ≤ r then
            (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
              ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
          else 0 := by
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i r)))
            fun t ht hnot ↦ ?_
          rw [Finset.mem_range] at ht hnot
          have htr : ¬ t ≤ r := by omega
          simp only [htr, ↓reduceIte]

/-- Full-range Stirling formula for $\alpha_r(k, n, \sigma)$ whenever $1 \le k$ and
$r \le k - 1$. -/
theorem alphaCoeff_eq_alphaFormulaFull {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k - 1) (n σ : ℝ) :
    alphaCoeff k n σ r = alphaFormulaFull k n σ r := by
  rw [alphaCoeff_def]
  have hexp :
      (SpolyReal k n).comp (C σ * X) =
        ∑ r ∈ Finset.range (k - 1 + 1),
          C (alphaFormulaFull k n σ r) * Polynomial.magicBasis ℝ (k - 1) r := by
    rw [show k - 1 + 1 = k by omega]
    exact SpolyReal_comp_eq_sum_alphaFormulaFull n σ
  exact magicCoeff_eq_of_eq_sum (alphaFormulaFull k n σ) hexp hr

/-- Truncated (`min i r`) Stirling formula for $\alpha_r(k, n, \sigma)$ whenever $1 \le k$ and
$r \le k - 1$. -/
theorem alphaCoeff_eq_alphaFormula {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k - 1) (n σ : ℝ) :
    alphaCoeff k n σ r = alphaFormula k n σ r := by
  rw [alphaCoeff_eq_alphaFormulaFull hk hr, alphaFormula_eq_alphaFormulaFull]

/-- Magic-basis expansion of `SpolyReal k n` at any real dilation factor $\sigma$ for $1 \le k$. -/
theorem SpolyReal_comp_eq_sum_alphaCoeff {k : ℕ} (hk : 1 ≤ k) (n σ : ℝ) :
    (SpolyReal k n).comp (C σ * X) =
      ∑ r ∈ Finset.range k, C (alphaCoeff k n σ r) * Polynomial.magicBasis ℝ (k - 1) r := by
  rw [SpolyReal_comp_eq_sum_alphaFormulaFull]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k - 1 := by
    have := Finset.mem_range.mp hr
    omega
  rw [alphaCoeff_eq_alphaFormulaFull hk hrk]

/-- Magic-basis expansion $S_{k,n}(\sigma x) = \sum_{r=0}^{k-1} \alpha_r x^r (x + 1)^{k - 1 - r}$
for $1 \le k < n$ and any real dilation $\sigma$. -/
theorem Spoly_comp_eq_sum_alphaCoeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (σ : ℝ) :
    (Spoly k n).comp (C σ * X) =
      ∑ r ∈ Finset.range k, C (alphaCoeff k (n : ℝ) σ r) * Polynomial.magicBasis ℝ (k - 1) r := by
  rw [Spoly_eq_SpolyReal hkn, SpolyReal_comp_eq_sum_alphaCoeff hk]

/-- Magic-basis expansion $S_{k,n}(\sigma x) = \sum_{r=0}^{k-1} \alpha_r x^r (x + 1)^{k - 1 - r}$
for $1 \le k < n$ and any natural dilation $\sigma \in \mathbb{N}$. -/
theorem Spoly_comp_natCast_eq_sum_alphaCoeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (σ : ℕ) :
    (Spoly k n).comp (C (σ : ℝ) * X) =
      ∑ r ∈ Finset.range k,
        C (alphaCoeff k (n : ℝ) (σ : ℝ) r) * Polynomial.magicBasis ℝ (k - 1) r :=
  Spoly_comp_eq_sum_alphaCoeff hk hkn (σ : ℝ)

/-! ### 3. Closed Binomial Form and Integer Evaluation of $\alpha_{k-1}$ -/

private lemma descPochhammer_eval_eq_factorial_mul_ringChoose (a : ℝ) (j : ℕ) :
    (descPochhammer ℝ j).eval a = (j.factorial : ℝ) * Ring.choose a j := by
  have hsmeval : (descPochhammer ℤ j).smeval a = (descPochhammer ℝ j).eval a := by
    rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval,
      ← descPochhammer_eval_eq_ascPochhammer]
  have hch := Ring.descPochhammer_eq_factorial_smul_choose a j
  rw [hsmeval, nsmul_eq_mul] at hch
  exact hch

private lemma negOnePow_nat_smul_real (j : ℕ) (x : ℝ) :
    Int.negOnePow (j : ℤ) • x = (-1 : ℝ) ^ j * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.neg_smul, ih, pow_succ]
    ring

private lemma ring_choose_neg_real (r : ℝ) (j : ℕ) :
    Ring.choose (-r) j = (-1 : ℝ) ^ j * Ring.choose (r + (j : ℝ) - 1) j := by
  rw [Ring.choose_neg, negOnePow_nat_smul_real]

/-- Closed generalized-binomial formula for the top magic-basis coordinate $\alpha_{k-1}$ across
all $1 \le k$ and $n, \sigma \in \mathbb{R}$. -/
theorem alphaCoeff_top_eq {k : ℕ} (hk : 1 ≤ k) (n σ : ℝ) :
    alphaCoeff k n σ (k - 1) =
      (-1 : ℝ) ^ (k - 1) *
        ∑ j ∈ Finset.range k,
          Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * Ring.choose ((j : ℝ) - σ) j := by
  rw [alphaCoeff_eq_alphaFormulaFull hk le_rfl, alphaFormulaFull_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k - 1 := by
    have := Finset.mem_range.mp hj
    omega
  have hsum_i :
      ∑ i ∈ Finset.range (j + 1), (Nat.signedStirlingFirst j i : ℝ) *
          ∑ t ∈ Finset.range (i + 1),
            (if t ≤ k - 1 then
              (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                ((-1 : ℝ) ^ (k - 1 - t) * ((k - 1 - t).choose (k - 1 - t) : ℝ))
            else 0) =
        (-1 : ℝ) ^ (k - 1) * (descPochhammer ℝ j).eval ((j : ℝ) - σ) := by
    have hinner : ∀ i ∈ Finset.range (j + 1),
        (Nat.signedStirlingFirst j i : ℝ) *
            ∑ t ∈ Finset.range (i + 1),
              (if t ≤ k - 1 then
                (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                  ((-1 : ℝ) ^ (k - 1 - t) * ((k - 1 - t).choose (k - 1 - t) : ℝ))
              else 0) =
          (-1 : ℝ) ^ (k - 1) * ((Nat.signedStirlingFirst j i : ℝ) * ((j : ℝ) - σ) ^ i) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsum_t :
          ∑ t ∈ Finset.range (i + 1),
              (if t ≤ k - 1 then
                (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                  ((-1 : ℝ) ^ (k - 1 - t) * ((k - 1 - t).choose (k - 1 - t) : ℝ))
              else 0) =
            (-1 : ℝ) ^ (k - 1) * ((j : ℝ) - σ) ^ i := by
        have hcongr :
            ∑ t ∈ Finset.range (i + 1),
                (if t ≤ k - 1 then
                  (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                    ((-1 : ℝ) ^ (k - 1 - t) * ((k - 1 - t).choose (k - 1 - t) : ℝ))
                else 0) =
              (-1 : ℝ) ^ (k - 1) *
                ∑ t ∈ Finset.range (i + 1), (-σ) ^ t * (j : ℝ) ^ (i - t) * (i.choose t : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hti : t ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have htk : t ≤ k - 1 := by omega
          simp only [htk, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
          have hpow : (-1 : ℝ) ^ (k - 1) * (-σ) ^ t = (-1 : ℝ) ^ (k - 1 - t) * σ ^ t := by
            have hsplit : (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (k - 1 - t) * (-1 : ℝ) ^ t := by
              rw [← pow_add, show k - 1 - t + t = k - 1 by omega]
            rw [hsplit, show -σ = (-1 : ℝ) * σ by ring, mul_pow]
            calc
              ((-1 : ℝ) ^ (k - 1 - t) * (-1 : ℝ) ^ t) * ((-1 : ℝ) ^ t * σ ^ t)
                  = (-1 : ℝ) ^ (k - 1 - t) * ((-1 : ℝ) ^ t * (-1 : ℝ) ^ t) * σ ^ t := by ring
              _ = (-1 : ℝ) ^ (k - 1 - t) * σ ^ t := by
                rw [← mul_pow]
                norm_num
          calc
            (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) * (-1 : ℝ) ^ (k - 1 - t)
                = ((-1 : ℝ) ^ (k - 1 - t) * σ ^ t) * (j : ℝ) ^ (i - t) * (i.choose t : ℝ) := by
                  ring
            _ = ((-1 : ℝ) ^ (k - 1) * (-σ) ^ t) * (j : ℝ) ^ (i - t) * (i.choose t : ℝ) := by
              rw [← hpow]
            _ = (-1 : ℝ) ^ (k - 1) * ((-σ) ^ t * (j : ℝ) ^ (i - t) * (i.choose t : ℝ)) := by ring
        rw [hcongr, ← add_pow (-σ) (j : ℝ) i, show -σ + (j : ℝ) = (j : ℝ) - σ by ring]
      rw [hsum_t]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    have heval := congrArg (Polynomial.eval ((j : ℝ) - σ))
      (descPochhammer_eq_sum_C_signedStirlingFirst ℝ j)
    rw [eval_finsetSum] at heval
    simpa [eval_mul, eval_C, eval_pow, eval_X] using heval.symm
  rw [hsum_i, descPochhammer_eval_eq_factorial_mul_ringChoose]
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hjf]

/-- Repaired evaluation of $\alpha_{k-1}$ at $\sigma = n - k - 1$ for integers $1 \le n \le k$:
$\alpha_{k-1}(k, n) = (-1)^{n + 1}(k - n + 1)$. -/
theorem alphaCoeff_top_nat_le {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    alphaCoeff k (n : ℝ) ((n : ℝ) - (k : ℝ) - 1) (k - 1) =
      (-1 : ℝ) ^ (n + 1) * (((k - n + 1 : ℕ) : ℝ)) := by
  have hk : 1 ≤ k := hn.trans hnk
  rw [alphaCoeff_top_eq hk]
  set d := k - n
  have hd_cast : (n : ℝ) - (k : ℝ) = -(d : ℝ) := by
    have : (k : ℝ) - (n : ℝ) = (d : ℝ) := (Nat.cast_sub hnk).symm
    linarith
  have htrunc :
      ∑ j ∈ Finset.range k,
          Ring.choose ((n : ℝ) - (k : ℝ) - 1 + (j : ℝ)) j *
            Ring.choose ((j : ℝ) - ((n : ℝ) - (k : ℝ) - 1)) j =
        ∑ j ∈ Finset.range (d + 1),
          Ring.choose ((n : ℝ) - (k : ℝ) - 1 + (j : ℝ)) j *
            Ring.choose ((j : ℝ) - ((n : ℝ) - (k : ℝ) - 1)) j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ k)) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj hnot
    have hdj : d + 1 ≤ j := by omega
    have harg : (n : ℝ) - (k : ℝ) - 1 + (j : ℝ) = (((j - (d + 1) : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hdj, Nat.cast_add, Nat.cast_one]
      linarith
    rw [harg, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : j - (d + 1) < j),
      Nat.cast_zero, zero_mul]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      Ring.choose ((n : ℝ) - (k : ℝ) - 1 + (j : ℝ)) j *
          Ring.choose ((j : ℝ) - ((n : ℝ) - (k : ℝ) - 1)) j =
        Ring.choose (-(d : ℝ) - 2) j * Ring.choose (d : ℝ) (d - j) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hf1 : Ring.choose ((n : ℝ) - (k : ℝ) - 1 + (j : ℝ)) j =
        (-1 : ℝ) ^ j * Ring.choose (d : ℝ) (d - j) := by
      have harg1 : (n : ℝ) - (k : ℝ) - 1 + (j : ℝ) = -((d : ℝ) + 1 - (j : ℝ)) := by linarith
      rw [harg1, ring_choose_neg_real,
        show (d : ℝ) + 1 - (j : ℝ) + (j : ℝ) - 1 = (d : ℝ) by ring,
        Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm hjd]
    have hf2 : (-1 : ℝ) ^ j * Ring.choose ((j : ℝ) - ((n : ℝ) - (k : ℝ) - 1)) j =
        Ring.choose (-(d : ℝ) - 2) j := by
      have hneg2 := ring_choose_neg_real ((d : ℝ) + 2) j
      rw [show -((d : ℝ) + 2) = -(d : ℝ) - 2 by ring,
        show (d : ℝ) + 2 + (j : ℝ) - 1 = (j : ℝ) - ((n : ℝ) - (k : ℝ) - 1) by linarith] at hneg2
      exact hneg2.symm
    calc
      Ring.choose ((n : ℝ) - (k : ℝ) - 1 + (j : ℝ)) j *
          Ring.choose ((j : ℝ) - ((n : ℝ) - (k : ℝ) - 1)) j
          = Ring.choose (d : ℝ) (d - j) *
              ((-1 : ℝ) ^ j * Ring.choose ((j : ℝ) - ((n : ℝ) - (k : ℝ) - 1)) j) := by
            rw [hf1]
            ring
      _ = Ring.choose (-(d : ℝ) - 2) j * Ring.choose (d : ℝ) (d - j) := by
        rw [hf2, mul_comm]
  have hvand :
      ∑ j ∈ Finset.range (d + 1),
          Ring.choose (-(d : ℝ) - 2) j * Ring.choose (d : ℝ) (d - j) =
        Ring.choose (-2 : ℝ) d := by
    have hchu := Ring.add_choose_eq d (Commute.all (-(d : ℝ) - 2) (d : ℝ))
    rw [show -(d : ℝ) - 2 + (d : ℝ) = (-2 : ℝ) by ring] at hchu
    rw [hchu]
    refine Finset.sum_nbij'
      (fun j : ℕ ↦ (j, d - j))
      (fun ij : ℕ × ℕ ↦ ij.1)
      (fun j hj ↦ ?_) (fun ij hij ↦ ?_)
      (fun _ _ ↦ rfl) (fun ij hij ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hj
      rw [Finset.mem_antidiagonal]
      omega
    · rw [Finset.mem_antidiagonal] at hij
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_antidiagonal] at hij
      exact Prod.ext rfl (by dsimp only at hij ⊢; omega)
  have hch_neg2 : Ring.choose (-2 : ℝ) d = (-1 : ℝ) ^ d * (((d + 1 : ℕ) : ℝ)) := by
    have h := ring_choose_neg_real (2 : ℝ) d
    have harg : (2 : ℝ) + (d : ℝ) - 1 = (((d + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [h, harg, Ring.choose_natCast, Nat.choose_succ_self_right]
  have hsign : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ d = (-1 : ℝ) ^ (n + 1) := by
    have hexp : k - 1 + d + (n + 1) = 2 * k := by omega
    have hsq : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ d
          = (-1 : ℝ) ^ (k - 1 + d) * ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) := by
            rw [pow_add, hsq, mul_one]
      _ = (-1 : ℝ) ^ (k - 1 + d + (n + 1)) * (-1 : ℝ) ^ (n + 1) := by
        rw [pow_add]
        ring
      _ = (-1 : ℝ) ^ (2 * k) * (-1 : ℝ) ^ (n + 1) := by rw [hexp]
      _ = (-1 : ℝ) ^ (n + 1) := by
        rw [pow_mul]
        norm_num
  rw [htrunc, Finset.sum_congr rfl hterm, hvand, hch_neg2, ← mul_assoc, hsign]

/-- Counterexamples at $(k, n) = (3, 2)$ and $(k, n) = (1, 1)$ refuting the literal source formula
$(-1)^{n + 1}(k - n - 1)$ on canonical carriers: for $(k, n) = (3, 2)$ ($1 \le 2 \le 3$),
$\alpha_2 = -2$ whereas $(-1)^3(3 - 2 - 1) = 0 \ne -2$, and for $(k, n) = (1, 1)$, $\alpha_0 = 1$
whereas $(-1)^2(1 - 1 - 1) = -1 \ne 1$. -/
theorem alphaCoeff_top_source_formula_counterexample :
    1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3 ∧
    alphaCoeff 3 (2 : ℝ) ((2 : ℝ) - (3 : ℝ) - 1) (3 - 1) = -2 ∧
    (-1 : ℝ) ^ (2 + 1) * ((3 : ℝ) - (2 : ℝ) - 1) = 0 ∧
    alphaCoeff 3 (2 : ℝ) ((2 : ℝ) - (3 : ℝ) - 1) (3 - 1) ≠
      (-1 : ℝ) ^ (2 + 1) * ((3 : ℝ) - (2 : ℝ) - 1) ∧
    alphaCoeff 1 (1 : ℝ) ((1 : ℝ) - (1 : ℝ) - 1) (1 - 1) = 1 ∧
    alphaCoeff 1 (1 : ℝ) ((1 : ℝ) - (1 : ℝ) - 1) (1 - 1) ≠
      (-1 : ℝ) ^ (1 + 1) * ((1 : ℝ) - (1 : ℝ) - 1) := by
  have h32 : alphaCoeff 3 (2 : ℝ) ((2 : ℝ) - (3 : ℝ) - 1) (3 - 1) = -2 := by
    have h := alphaCoeff_top_nat_le (k := 3) (n := 2) (by omega) (by omega)
    norm_num at h ⊢
    exact h
  have h11 : alphaCoeff 1 (1 : ℝ) ((1 : ℝ) - (1 : ℝ) - 1) (1 - 1) = 1 := by
    simpa using alphaCoeff_top_nat_le (k := 1) (n := 1) le_rfl le_rfl
  refine ⟨by omega, by omega, h32, by norm_num, ?_, h11, ?_⟩
  · rw [h32]; norm_num
  · rw [h11]; norm_num

/-! ### 4. Symmetry of $\alpha_{k-1}$ About $n = k + 1$ -/

/-- Perturbation formula for $\alpha_{k-1}$ at $n = k + 1 + t$ and $\sigma = t = n - k - 1$. -/
theorem alphaCoeff_top_centered_eq {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    alphaCoeff k ((k : ℝ) + 1 + t) t (k - 1) =
      (-1 : ℝ) ^ (k - 1) *
        ∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ j * Ring.choose (t + (j : ℝ)) j * Ring.choose (t - 1) j := by
  rw [alphaCoeff_top_eq hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (k : ℝ) + 1 + t - (k : ℝ) - 1 + (j : ℝ) = t + (j : ℝ) := by ring
  have h2 : Ring.choose ((j : ℝ) - t) j = (-1 : ℝ) ^ j * Ring.choose (t - 1) j := by
    rw [show (j : ℝ) - t = -(t - (j : ℝ)) by ring, ring_choose_neg_real,
      show t - (j : ℝ) + (j : ℝ) - 1 = t - 1 by ring]
  rw [h1, h2]
  ring

/-- Reflection symmetry of $\alpha_{k-1}(k, k + 1 + t)$ under $t \mapsto -t$ for all $1 \le k$ and
$t \in \mathbb{R}$. -/
theorem alphaCoeff_top_symm {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    alphaCoeff k ((k : ℝ) + 1 + t) t (k - 1) =
      alphaCoeff k ((k : ℝ) + 1 - t) (-t) (k - 1) := by
  rw [alphaCoeff_top_eq hk, alphaCoeff_top_eq hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hl1 : (k : ℝ) + 1 + t - (k : ℝ) - 1 + (j : ℝ) = (j : ℝ) + t := by ring
  have hr1 : (k : ℝ) + 1 - t - (k : ℝ) - 1 + (j : ℝ) = (j : ℝ) - t := by ring
  have hr2 : (j : ℝ) - (-t) = (j : ℝ) + t := by ring
  rw [hl1, hr1, hr2, mul_comm]

/-- Symmetry of $\alpha_{k-1}(k, n)$ in $n$ about $k + 1$: replacing $n$ by $2(k + 1) - n$ leaves
$\alpha_{k-1}$ at $\sigma = n - k - 1$ unchanged. -/
theorem alphaCoeff_top_symm_sub {k : ℕ} (hk : 1 ≤ k) (n : ℝ) :
    alphaCoeff k n (n - (k : ℝ) - 1) (k - 1) =
      alphaCoeff k (2 * ((k : ℝ) + 1) - n) (((k : ℝ) + 1) - n) (k - 1) := by
  have h := alphaCoeff_top_symm hk (n - (k : ℝ) - 1)
  have hl : (k : ℝ) + 1 + (n - (k : ℝ) - 1) = n := by ring
  have hr1 : (k : ℝ) + 1 - (n - (k : ℝ) - 1) = 2 * ((k : ℝ) + 1) - n := by ring
  have hr2 : -(n - (k : ℝ) - 1) = ((k : ℝ) + 1) - n := by ring
  rwa [hl, hr1, hr2] at h

/-! ### 5. Root Counting for $\alpha_{k-1}$ and Failure of Magic Positivity at $n - k - 1$ -/

private noncomputable def alphaTopPoly (k : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ (k - 1)) *
    ∑ j ∈ Finset.range k,
      C ((-1 : ℝ) ^ j * ((j.factorial : ℝ)⁻¹) ^ 2) *
        ((descPochhammer ℝ j).comp (X + C (j : ℝ)) *
          (descPochhammer ℝ j).comp (X - 1))

private lemma alphaTopPoly_eval {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (alphaTopPoly k).eval t = alphaCoeff k ((k : ℝ) + 1 + t) t (k - 1) := by
  rw [alphaCoeff_top_centered_eq hk]
  dsimp only [alphaTopPoly]
  rw [eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_sub, eval_X, eval_one,
    descPochhammer_eval_eq_factorial_mul_ringChoose]
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hjf]

private lemma monic_and_natDegree_alphaTopTerm (j : ℕ) :
    (((descPochhammer ℝ j).comp (X + C (j : ℝ)) *
        (descPochhammer ℝ j).comp (X - 1)).Monic) ∧
      ((descPochhammer ℝ j).comp (X + C (j : ℝ)) *
        (descPochhammer ℝ j).comp (X - 1)).natDegree = 2 * j := by
  have hm_add : (X + C (j : ℝ)).Monic := monic_X_add_C (j : ℝ)
  have hd_add : (X + C (j : ℝ)).natDegree = 1 := natDegree_X_add_C (j : ℝ)
  have hm_sub : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hd_sub : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  have hm1 : ((descPochhammer ℝ j).comp (X + C (j : ℝ))).Monic :=
    (monic_descPochhammer ℝ j).comp hm_add (by omega)
  have hd1 : ((descPochhammer ℝ j).comp (X + C (j : ℝ))).natDegree = j := by
    rw [natDegree_comp, descPochhammer_natDegree, hd_add, mul_one]
  have hm2 : ((descPochhammer ℝ j).comp (X - 1)).Monic :=
    (monic_descPochhammer ℝ j).comp hm_sub (by omega)
  have hd2 : ((descPochhammer ℝ j).comp (X - 1)).natDegree = j := by
    rw [natDegree_comp, descPochhammer_natDegree, hd_sub, mul_one]
  refine ⟨hm1.mul hm2, ?_⟩
  rw [hm1.natDegree_mul' hm2.ne_zero, hd1, hd2]
  omega

private lemma natDegree_alphaTopPoly_and_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (alphaTopPoly k).natDegree = 2 * (k - 1) ∧ alphaTopPoly k ≠ 0 := by
  have hle : (alphaTopPoly k).natDegree ≤ 2 * (k - 1) := by
    dsimp only [alphaTopPoly]
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    exact (natDegree_C_mul_le _ _).trans
      ((monic_and_natDegree_alphaTopTerm j).2.le.trans (by omega))
  have hcoeff_pos : 0 < (alphaTopPoly k).coeff (2 * (k - 1)) := by
    dsimp only [alphaTopPoly]
    rw [coeff_C_mul, finsetSum_coeff]
    have hlow : ∀ j ∈ Finset.range k, j ≠ k - 1 →
        (C ((-1 : ℝ) ^ j * ((j.factorial : ℝ)⁻¹) ^ 2) *
          ((descPochhammer ℝ j).comp (X + C (j : ℝ)) *
            (descPochhammer ℝ j).comp (X - 1))).coeff (2 * (k - 1)) = 0 := by
      intro j hj hne
      have hjk : j < k := Finset.mem_range.mp hj
      refine coeff_eq_zero_of_natDegree_lt ?_
      have hd := (monic_and_natDegree_alphaTopTerm j).2
      exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    rw [Finset.sum_eq_single (k - 1) hlow
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    rw [coeff_C_mul]
    obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_alphaTopTerm (k - 1)
    rw [← hdeg, coeff_natDegree, hmon.leadingCoeff, mul_one]
    have hsign : (-1 : ℝ) ^ (k - 1) * ((-1 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ)⁻¹) ^ 2) =
        (((k - 1).factorial : ℝ)⁻¹) ^ 2 := by
      calc
        (-1 : ℝ) ^ (k - 1) * ((-1 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ)⁻¹) ^ 2)
            = ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) * (((k - 1).factorial : ℝ)⁻¹) ^ 2 := by
              ring
        _ = (((k - 1).factorial : ℝ)⁻¹) ^ 2 := by
          rw [← mul_pow]
          norm_num
    rw [hsign]
    positivity
  have hge : 2 * (k - 1) ≤ (alphaTopPoly k).natDegree := le_natDegree_of_ne_zero hcoeff_pos.ne'
  refine ⟨le_antisymm hle hge, fun h0 ↦ ?_⟩
  rw [h0, coeff_zero] at hcoeff_pos
  exact lt_irrefl 0 hcoeff_pos

private lemma exists_root_in_Ioo_of_subcritical_step {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    ∃ z ∈ Set.Ioo ((m : ℝ) - (k : ℝ) - 1) ((m : ℝ) - (k : ℝ)),
      (alphaTopPoly k).eval z = 0 := by
  have hk : 1 ≤ k := by omega
  set a : ℝ := (m : ℝ) - (k : ℝ) - 1
  set b : ℝ := ((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1
  have hb_eq : b = (m : ℝ) - (k : ℝ) := by dsimp [b]; push_cast; ring
  have hab : a ≤ b := by rw [hb_eq]; linarith
  have ha_val : (alphaTopPoly k).eval a = (-1 : ℝ) ^ (m + 1) * (((k - m + 1 : ℕ) : ℝ)) := by
    rw [alphaTopPoly_eval hk, show (k : ℝ) + 1 + a = (m : ℝ) by dsimp [a]; ring]
    exact alphaCoeff_top_nat_le hm1 hmk.le
  have hb_val :
      (alphaTopPoly k).eval b = -((-1 : ℝ) ^ (m + 1) * (((k - m : ℕ) : ℝ))) := by
    rw [alphaTopPoly_eval hk, show (k : ℝ) + 1 + b = ((m + 1 : ℕ) : ℝ) by dsimp [b]; ring]
    rw [alphaCoeff_top_nat_le (by omega) hmk, show k - (m + 1) + 1 = k - m by omega,
      show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ]
    ring
  have hc1 : (0 : ℝ) < (((k - m + 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 0 < k - m + 1)
  have hc2 : (0 : ℝ) < (((k - m : ℕ) : ℝ)) := by exact_mod_cast (by omega : 0 < k - m)
  have hcont : ContinuousOn (fun x ↦ (alphaTopPoly k).eval x) (Set.Icc a b) :=
    (alphaTopPoly k).continuousOn
  have hpow : (-1 : ℝ) ^ (m + 1) = 1 ∨ (-1 : ℝ) ^ (m + 1) = -1 := neg_one_pow_eq_or ℝ (m + 1)
  rcases hpow with hp1 | hpn1
  · have hfa : 0 < (alphaTopPoly k).eval a := by rw [ha_val, hp1, one_mul]; exact hc1
    have hfb : (alphaTopPoly k).eval b < 0 := by rw [hb_val, hp1, one_mul]; linarith
    obtain ⟨z, hz, hzeval⟩ :=
      intermediate_value_Ioo' hab hcont (Set.mem_Ioo.mpr ⟨hfb, hfa⟩)
    exact ⟨z, hb_eq ▸ hz, hzeval⟩
  · have hfa : (alphaTopPoly k).eval a < 0 := by rw [ha_val, hpn1]; linarith
    have hfb : 0 < (alphaTopPoly k).eval b := by rw [hb_val, hpn1]; linarith
    obtain ⟨z, hz, hzeval⟩ :=
      intermediate_value_Ioo hab hcont (Set.mem_Ioo.mpr ⟨hfa, hfb⟩)
    exact ⟨z, hb_eq ▸ hz, hzeval⟩

private lemma alphaTopPoly_eval_pos_of_ge {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : (k : ℝ) ≤ t) :
    0 < (alphaTopPoly k).eval t := by
  have heval_k : (alphaTopPoly k).eval (k : ℝ) = (k : ℝ) := by
    rw [alphaTopPoly_eval hk, alphaCoeff_top_symm hk,
      show (k : ℝ) + 1 - (k : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      show -(k : ℝ) = ((1 : ℕ) : ℝ) - (k : ℝ) - 1 by push_cast; ring,
      alphaCoeff_top_nat_le le_rfl hk]
    simp [show k - 1 + 1 = k by omega]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_contra hnot
  have hle0 : (alphaTopPoly k).eval t ≤ 0 := not_lt.mp hnot
  obtain ⟨r₀, hr₀_gt, hr₀_root⟩ : ∃ r₀ : ℝ, (k : ℝ) < r₀ ∧ (alphaTopPoly k).eval r₀ = 0 := by
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
      intermediate_value_Icc' ht (alphaTopPoly k).continuousOn
        (Set.mem_Icc.mpr ⟨hle0, by linarith⟩)
    dsimp only at hr₀_eq
    have hr₀_ne : r₀ ≠ (k : ℝ) := fun h ↦ by
      rw [h, heval_k] at hr₀_eq
      exact hk_pos.ne' hr₀_eq
    exact ⟨r₀, lt_of_le_of_ne hr₀_mem.1 hr₀_ne.symm, hr₀_eq⟩
  classical
  let z : ℕ → ℝ := fun m ↦
    if hm : 1 ≤ m ∧ m < k then
      Classical.choose (exists_root_in_Ioo_of_subcritical_step hm.1 hm.2)
    else 0
  have hz_spec : ∀ m ∈ Finset.Ico 1 k,
      z m ∈ Set.Ioo ((m : ℝ) - (k : ℝ) - 1) ((m : ℝ) - (k : ℝ)) ∧
        (alphaTopPoly k).eval (z m) = 0 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    dsimp only [z]
    simp only [hm, and_self, ↓reduceDIte]
    exact Classical.choose_spec (exists_root_in_Ioo_of_subcritical_step hm.1 hm.2)
  have hz_inj : Set.InjOn z (Finset.Ico 1 k : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have h1 := (hz_spec m₁ (Finset.mem_Ico.mpr hm₁)).1.2
      have h2 := (hz_spec m₂ (Finset.mem_Ico.mpr hm₂)).1.1
      have hm12 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · rfl
    · have h1 := (hz_spec m₂ (Finset.mem_Ico.mpr hm₂)).1.2
      have h2 := (hz_spec m₁ (Finset.mem_Ico.mpr hm₁)).1.1
      have hm21 : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
      linarith
  have hnz_inj : Set.InjOn (fun m ↦ -z m) (Finset.Ico 1 k : Set ℕ) :=
    fun m₁ hm₁ m₂ hm₂ h ↦ hz_inj hm₁ hm₂ (neg_inj.mp h)
  let Sneg : Finset ℝ := (Finset.Ico 1 k).image z
  let Spos : Finset ℝ := (Finset.Ico 1 k).image (fun m ↦ -z m)
  have hcard_neg : Sneg.card = k - 1 := by
    rw [Finset.card_image_of_injOn hz_inj, Nat.card_Ico]
  have hcard_pos : Spos.card = k - 1 := by
    rw [Finset.card_image_of_injOn hnz_inj, Nat.card_Ico]
  have hdisj : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]
    intro x hxneg hxpos
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hxneg
    obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp hxpos
    have hm₁_lt : (m₁ : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm₁).2
    have hm₂_lt : (m₂ : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm₂).2
    have hz1 := (hz_spec m₁ hm₁).1.2
    have hz2 := (hz_spec m₂ hm₂).1.2
    linarith
  have hr₀_not_mem : r₀ ∉ Sneg ∪ Spos := by
    rw [Finset.mem_union, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      have hm_lt : (m : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).2
      have hz_ub := (hz_spec m hm).1.2
      linarith
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      have hz_lb := (hz_spec m hm).1.1
      linarith
  let S : Finset ℝ := insert r₀ (Sneg ∪ Spos)
  have hS_card : S.card = 2 * (k - 1) + 1 := by
    rw [Finset.card_insert_of_notMem hr₀_not_mem, Finset.card_union_of_disjoint hdisj,
      hcard_neg, hcard_pos]
    omega
  obtain ⟨hdeg, hne⟩ := natDegree_alphaTopPoly_and_ne_zero hk
  have hS_sub : S ⊆ (alphaTopPoly k).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    simp only [S, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxneg | hxpos
    · exact hr₀_root
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hxneg
      exact (hz_spec m hm).2
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hxpos
      rw [alphaTopPoly_eval hk, show (k : ℝ) + 1 + -z m = (k : ℝ) + 1 - z m by ring,
        ← alphaCoeff_top_symm hk (z m), ← alphaTopPoly_eval hk]
      exact (hz_spec m hm).2
  have hbound : S.card ≤ 2 * (k - 1) :=
    (Finset.card_le_card hS_sub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq hdeg))
  omega

/-- Strict positivity of $\alpha_{k-1}(k, n)$ at $\sigma = n - k - 1$ for all $1 \le k$ and all
real $n \ge 2k + 1$. -/
theorem alphaCoeff_top_pos_of_two_mul_add_one_le_real {k : ℕ} (hk : 1 ≤ k) {n : ℝ}
    (hn : 2 * (k : ℝ) + 1 ≤ n) :
    0 < alphaCoeff k n (n - (k : ℝ) - 1) (k - 1) := by
  have h := alphaTopPoly_eval_pos_of_ge hk (t := n - (k : ℝ) - 1) (by linarith)
  rwa [alphaTopPoly_eval hk, show (k : ℝ) + 1 + (n - (k : ℝ) - 1) = n by ring] at h

/-- Strict positivity of $\alpha_{k-1}(k, n)$ at dilate $n - k - 1$ in the subcritical integer
regime $1 \le k < \lfloor n / 2 \rfloor$. -/
theorem alphaCoeff_top_pos_of_subcritical {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n / 2) :
    0 < alphaCoeff k (n : ℝ) (((n - k - 1 : ℕ) : ℝ)) (k - 1) := by
  have hn2 : 2 * k + 1 ≤ n := by omega
  have hcast : (((n - k - 1 : ℕ) : ℝ)) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  rw [hcast]
  exact alphaCoeff_top_pos_of_two_mul_add_one_le_real hk (by exact_mod_cast hn2)

private lemma Dpoly_magicCoeff_neg_of_two_mul_add_one_le {k n : ℕ} (hk : 1 ≤ k)
    (hkn : 2 * k + 1 ≤ n) :
    ((Dpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X)).magicCoeff (n - 1) (n - 2) < 0 := by
  set σ : ℝ := ((n - k - 1 : ℕ) : ℝ)
  rw [Dpoly_comp_magicCoeff_eq_antidiagonal hk (by omega) σ (by omega)]
  have hsingle :
      ∑ ab ∈ Finset.antidiagonal (n - 2),
          ((Qpoly k n).comp (C σ * X)).magicCoeff (n - k) ab.1 *
            ((Spoly k n).comp (C σ * X)).magicCoeff (k - 1) ab.2 =
        ((Qpoly k n).comp (C σ * X)).magicCoeff (n - k) (n - k - 1) *
          ((Spoly k n).comp (C σ * X)).magicCoeff (k - 1) (k - 1) := by
    refine Finset.sum_eq_single (n - k - 1, k - 1) (fun ab hab hne ↦ ?_)
      (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega))))
    rw [Finset.mem_antidiagonal] at hab
    rcases lt_trichotomy (n - k) ab.1 with hgt | heq | hlt
    · rw [magicCoeff_of_gt hgt, zero_mul]
    · rw [← heq, Qpoly_subcritical_magicCoeff_top (by omega), zero_mul]
    · have hab2 : k - 1 < ab.2 := by
        rcases ab with ⟨a, b⟩
        dsimp only at hab hlt ⊢
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [magicCoeff_of_gt hab2, mul_zero]
  rw [hsingle]
  have hQ_neg : ((Qpoly k n).comp (C σ * X)).magicCoeff (n - k) (n - k - 1) < 0 :=
    Qpoly_subcritical_magicCoeff_sub_one_neg (by omega)
  have hS_pos : 0 < ((Spoly k n).comp (C σ * X)).magicCoeff (k - 1) (k - 1) := by
    rw [← alphaCoeff_nat (by omega)]
    have hcast : σ = (n : ℝ) - (k : ℝ) - 1 := by
      dsimp only [σ]
      rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
    rw [hcast]
    exact alphaCoeff_top_pos_of_two_mul_add_one_le_real hk (by exact_mod_cast hkn)
  have hc_pos : (0 : ℝ) < (((n - 1).choose (k - 1) : ℝ)⁻¹) := by
    have := Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    positivity
  exact mul_neg_of_pos_of_neg hc_pos (mul_neg_of_neg_of_pos hQ_neg hS_pos)

private lemma Dpoly_not_isMagicPositive_of_two_mul_add_one_le {k n : ℕ} (hk : 1 ≤ k)
    (hkn : 2 * k + 1 ≤ n) :
    ¬ ((Dpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X)).IsMagicPositive := by
  have hσ : (((n - k - 1 : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (by omega : n - k - 1 ≠ 0)
  have hdeg : ((Dpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X)).natDegree = n - 1 := by
    rw [natDegree_comp, natDegree_Dpoly hk (by omega), natDegree_C_mul hσ, natDegree_X, mul_one]
  exact not_isMagicPositive_of_magicCoeff_neg hdeg (by omega : n - 2 ≤ n - 1)
    (Dpoly_magicCoeff_neg_of_two_mul_add_one_le hk hkn)

/-- Lower bound $m\text{-index}(B(T_{k,n})) \ge n - k$ for all $1 \le k$ and $2k + 1 \le n$. -/
theorem minimalMatroid_le_mIndex_of_two_mul_add_one_le {k n : ℕ} (hk : 1 ≤ k)
    (hkn : 2 * k + 1 ≤ n) :
    n - k ≤ (minimalMatroid k n).mIndex := by
  have hnot : ¬ (minimalMatroid k n).IsDilateMagicPositive (n - k - 1) := by
    rw [minimalMatroid_isDilateMagicPositive_iff_Dpoly hk (by omega)]
    exact Dpoly_not_isMagicPositive_of_two_mul_add_one_le hk hkn
  have hle :=
    Matroid.le_mIndex_of_not_isDilateMagicPositive
      (Matroid.isEhrhartPositive_minimalMatroid hk (by omega)) hnot
  omega

/-- For $1 \le k < \lfloor n / 2 \rfloor$, the magic-basis coordinate of $x^{n - 2}(x + 1)$ in
$D_{k,n}((n - k - 1)x)$ is strictly negative. -/
theorem Dpoly_subcritical_magicCoeff_neg {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n / 2) :
    ((Dpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X)).magicCoeff (n - 1) (n - 2) < 0 :=
  Dpoly_magicCoeff_neg_of_two_mul_add_one_le hk (by omega)

/-- For $1 \le k < \lfloor n / 2 \rfloor$, the $(n - k - 1)$-th dilate $D_{k,n}((n - k - 1)x)$ is
not magic positive. -/
theorem Dpoly_subcritical_not_isMagicPositive {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n / 2) :
    ¬ ((Dpoly k n).comp (C ((n - k - 1 : ℕ) : ℝ) * X)).IsMagicPositive :=
  Dpoly_not_isMagicPositive_of_two_mul_add_one_le hk (by omega)

/-- For $1 \le k < \lfloor n / 2 \rfloor$, the $(n - k - 1)$-th dilate of the minimal matroid base
polytope $B(T_{k,n})$ is not magic positive. -/
theorem minimalMatroid_subcritical_not_isDilateMagicPositive {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k < n / 2) :
    ¬ (minimalMatroid k n).IsDilateMagicPositive (n - k - 1) := by
  rw [minimalMatroid_isDilateMagicPositive_iff_Dpoly hk (by omega)]
  exact Dpoly_subcritical_not_isMagicPositive hk hkn

/-- For $1 \le k < \lfloor n / 2 \rfloor$, the $m$-index of the minimal matroid $T_{k,n}$ is at
least $n - k$. -/
theorem minimalMatroid_subcritical_le_mIndex {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n / 2) :
    n - k ≤ (minimalMatroid k n).mIndex :=
  minimalMatroid_le_mIndex_of_two_mul_add_one_le hk (by omega)

end Papers.arxiv_2610_32050
