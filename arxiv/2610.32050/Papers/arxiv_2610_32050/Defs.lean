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

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.LatticePolytope.MagicPositivity
public import PaperLib.Combinatorics.Matroid.MinimalMatroid
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Polynomial Definitions and Factorization API for arXiv:2610.32050

This module defines the polynomials $Q_{k,n}(x)$, $S_{k,n}(x)$ (together with its real-parameter
extension `SpolyReal`), $D_{k,n}(x)$, the magic-basis coordinates $\alpha_r$ and $\gamma_s$, and
the generating polynomials $A(x)$ and $B(x)$ from
`Magic_Positivity.tex` (`arXiv:2610.32050v1`, `arXiv:2610.32050`),
establishing degree identities under standard Lean axioms on top of
`PaperLib.Combinatorics.Matroid.MinimalMatroid` and
`PaperLib.Combinatorics.LatticePolytope.MagicPositivity`.

## Main declarations

- `Papers.«arxiv-2610.32050».Qpoly`, `Papers.«arxiv-2610.32050».Spoly`,
  `Papers.«arxiv-2610.32050».SpolyReal`, `Papers.«arxiv-2610.32050».Dpoly`: the factor polynomials
  $Q_{k,n}(x)$ and $S_{k,n}(x)$ and Ferroni's Ehrhart polynomial $D_{k,n}(x)$ of $B(T_{k,n})$.
- `Papers.«arxiv-2610.32050».alphaCoeff`, `Papers.«arxiv-2610.32050».alphaFormula`,
  `Papers.«arxiv-2610.32050».alphaFormulaFull`: magic-basis coordinates of $S_{k,n}(\sigma x)$
  and their Stirling-number formulas.
- `Papers.«arxiv-2610.32050».Apoly`, `Papers.«arxiv-2610.32050».gammaCoeff`,
  `Papers.«arxiv-2610.32050».Bpoly`: the polynomials $A(x)$ and $B(x)$ encoding the $(n-k)$-th
  dilate in the magic basis.

## Source correspondence

In `Magic_Positivity.tex` (`arXiv:2610.32050v1`):
- `\label{defQkn}`: `Qpoly`, `Qpoly_def`, `Qpoly_eq_prod_sub`.
- `\label{defSkn}`: `Spoly`, `Spoly_def`, `SpolyReal`, `Spoly_eq_SpolyReal`.
- Introduction $D_{k,n}$ formula and Section 2–3 factorizations: `Dpoly`, `Dpoly_eq_mul`,
  `Dpoly_isEhrhartPoly`, `Dpoly_comp_magicCoeff_eq_antidiagonal`, `alphaCoeff`, `Apoly`,
  `gammaCoeff`, `Bpoly`.
-/

public section

namespace Papers.arxiv_2610_32050

open Polynomial Matroid

/-! ### 1. Factor Polynomials $Q_{k,n}$, $S_{k,n}$, and $D_{k,n}$ -/

/-- The polynomial $Q_{k,n}(x) = \binom{x + n - k}{n - k}$. -/
noncomputable def Qpoly (k n : ℕ) : ℝ[X] :=
  C (((n - k).factorial : ℝ)⁻¹) *
    ∏ i ∈ Finset.range (n - k), (X + C ((i + 1 : ℕ) : ℝ))

/-- Unfolded definition of `Qpoly`. -/
lemma Qpoly_def (k n : ℕ) :
    Qpoly k n =
      C (((n - k).factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range (n - k), (X + C ((i + 1 : ℕ) : ℝ)) := by rfl

/-- Product form of `Qpoly k n` indexed by `n - k - i` for `i < n - k`. -/
lemma Qpoly_eq_prod_sub (k n : ℕ) :
    Qpoly k n =
      C (((n - k).factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range (n - k), (X + C (((n - k - i : ℕ) : ℝ))) := by
  rw [Qpoly_def]
  congr 1
  rw [← Finset.prod_range_reflect (fun i ↦ X + C ((i + 1 : ℕ) : ℝ)) (n - k)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hin : i < n - k := Finset.mem_range.mp hi
  rw [show n - k - 1 - i + 1 = n - k - i by omega]

private lemma monic_prod_X_add_nat (m : ℕ) :
    (∏ i ∈ Finset.range m, (X + C ((i + 1 : ℕ) : ℝ))).Monic := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    exact ih.mul (monic_X_add_C _)

private lemma natDegree_prod_X_add_nat (m : ℕ) :
    (∏ i ∈ Finset.range m, (X + C ((i + 1 : ℕ) : ℝ))).natDegree = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, (monic_prod_X_add_nat m).natDegree_mul' (monic_X_add_C _).ne_zero,
      ih, natDegree_X_add_C]

/-- Exact degree of `Qpoly k n`: `n - k`. -/
theorem natDegree_Qpoly (k n : ℕ) : (Qpoly k n).natDegree = n - k := by
  have hf : (((n - k).factorial : ℝ)⁻¹) ≠ 0 := by positivity
  rw [Qpoly_def, natDegree_C_mul hf, natDegree_prod_X_add_nat]

/-- Exact degree of the dilated polynomial `(Qpoly k n).comp (C σ * X)` when `σ ≠ 0`. -/
theorem Qpoly_comp_natDegree {k n : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    ((Qpoly k n).comp (C σ * X)).natDegree = n - k := by
  have hdeg : (C σ * X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_C_mul hσ, natDegree_X]
  rw [natDegree_comp, hdeg, mul_one, natDegree_Qpoly]

/-- Explicit dilated product formula for `(Qpoly k n).comp (C σ * X)`. -/
lemma Qpoly_comp_eq_prod (k n : ℕ) (σ : ℝ) :
    (Qpoly k n).comp (C σ * X) =
      C (((n - k).factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range (n - k), (C σ * X + C (((n - k - i : ℕ) : ℝ))) := by
  rw [Qpoly_eq_prod_sub, mul_comp, C_comp, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_comp, X_comp, C_comp]

/-- Real-parameter extension of $S_{k,n}(x)$ using generalized binomial coefficients
$\binom{n - k - 1 + j}{j}$ for $n \in \mathbb{R}$. -/
noncomputable def SpolyReal (k : ℕ) (n : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range k,
    C (Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹) *
      ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℝ))

/-- Unfolded definition of `SpolyReal`. -/
lemma SpolyReal_def (k : ℕ) (n : ℝ) :
    SpolyReal k n =
      ∑ j ∈ Finset.range k,
        C (Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹) *
          ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℝ)) := by rfl

/-- The polynomial $S_{k,n}(x) = \sum_{j=0}^{k-1} \binom{n - k - 1 + j}{j} \binom{x + j}{j}$. -/
noncomputable def Spoly (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range k,
    C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
      ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℝ))

/-- Unfolded definition of `Spoly`. -/
lemma Spoly_def (k n : ℕ) :
    Spoly k n =
      ∑ j ∈ Finset.range k,
        C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
          ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℝ)) := by rfl

/-- For `k < n`, `Spoly k n` agrees with `SpolyReal k (n : ℝ)`. -/
lemma Spoly_eq_SpolyReal {k n : ℕ} (hkn : k < n) :
    Spoly k n = SpolyReal k (n : ℝ) := by
  rw [Spoly_def, SpolyReal_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : ((n : ℝ) - (k : ℝ) - 1 + (j : ℝ)) = (((n - k - 1 + j : ℕ) : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub hkn.le, Nat.cast_one]
  rw [harg, Ring.choose_natCast]

/-- Degree bound `(SpolyReal k n).natDegree ≤ k - 1`. -/
lemma natDegree_SpolyReal_le (k : ℕ) (n : ℝ) : (SpolyReal k n).natDegree ≤ k - 1 := by
  rw [SpolyReal_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_X_add_nat j).le.trans (by omega))

/-- Degree bound `(Spoly k n).natDegree ≤ k - 1`. -/
lemma natDegree_Spoly_le (k n : ℕ) : (Spoly k n).natDegree ≤ k - 1 := by
  rw [Spoly_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_X_add_nat j).le.trans (by omega))

/-- Exact degree of `(Spoly k n).comp (C σ * X)` for `1 ≤ k` and `σ ≠ 0`: `k - 1`. -/
theorem Spoly_comp_natDegree {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    ((Spoly k n).comp (C σ * X)).natDegree = k - 1 := by
  have hSdeg : (Spoly k n).natDegree = k - 1 := by
    refine le_antisymm (natDegree_Spoly_le k n) (le_natDegree_of_ne_zero ?_)
    rw [Spoly_def, finsetSum_coeff]
    set P : ℝ[X] := ∏ i ∈ Finset.range (k - 1), (X + C ((i + 1 : ℕ) : ℝ))
    have hPcoeff : P.coeff (k - 1) = 1 := by
      have hPdeg : P.natDegree = k - 1 := natDegree_prod_X_add_nat (k - 1)
      rw [← hPdeg, coeff_natDegree, (monic_prod_X_add_nat (k - 1)).leadingCoeff]
    have htop : ((C (((n - k - 1 + (k - 1)).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹) *
        P)).coeff (k - 1) =
        ((n - k - 1 + (k - 1)).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹ := by
      rw [coeff_C_mul, hPcoeff, mul_one]
    have hlow : ∀ j ∈ Finset.range k, j ≠ k - 1 →
        (C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
          ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℝ))).coeff (k - 1) = 0 := by
      intro j hj hne
      have hjlt : j < k := Finset.mem_range.mp hj
      have hdegj := natDegree_prod_X_add_nat j
      refine coeff_eq_zero_of_natDegree_lt ?_
      exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    rw [Finset.sum_eq_single (k - 1) hlow
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      htop]
    have hc1 : ((n - k - 1 + (k - 1)).choose (k - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2 : (((k - 1).factorial : ℝ)⁻¹) ≠ 0 := by positivity
    exact mul_ne_zero hc1 hc2
  have hdeg : (C σ * X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_C_mul hσ, natDegree_X]
  rw [natDegree_comp, hdeg, mul_one, hSdeg]

/-- Ferroni's Ehrhart polynomial $D_{k,n}(x)$ of $B(T_{k,n})$. -/
noncomputable def Dpoly (k n : ℕ) : ℝ[X] :=
  ferroniMinimalPoly k n

/-- Unfolded definition of `Dpoly`. -/
lemma Dpoly_def (k n : ℕ) : Dpoly k n = ferroniMinimalPoly k n := by rfl

/-- Factorization $D_{k,n}(x) = \frac{1}{\binom{n-1}{k-1}} Q_{k,n}(x) S_{k,n}(x)$. -/
theorem Dpoly_eq_mul (k n : ℕ) :
    Dpoly k n = C (((n - 1).choose (k - 1) : ℝ)⁻¹) * (Qpoly k n * Spoly k n) := by
  rw [Dpoly_def, ferroniMinimalPoly_def, Qpoly_def, Spoly_def]

/-- `Dpoly k n` is the Ehrhart polynomial of `minimalMatroid k n` for `1 ≤ k < n`. -/
theorem Dpoly_isEhrhartPoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).IsEhrhartPoly (Dpoly k n) :=
  isEhrhartPoly_ferroniMinimalPoly hk hkn

/-- Exact degree of `Dpoly k n`: `n - 1` for `1 ≤ k < n`. -/
theorem natDegree_Dpoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (Dpoly k n).natDegree = n - 1 :=
  natDegree_ferroniMinimalPoly hk hkn

/-- Equivalence between magic positivity of `Dpoly k n` at any real dilation `σ` and magic
positivity of the product `Qpoly k n * Spoly k n` at dilation `σ`. -/
theorem Dpoly_comp_isMagicPositive_iff_prod {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (σ : ℝ) :
    ((Dpoly k n).comp (C σ * X)).IsMagicPositive ↔
      ((Qpoly k n).comp (C σ * X) * (Spoly k n).comp (C σ * X)).IsMagicPositive := by
  have hc : 0 < (((n - 1).choose (k - 1) : ℝ)⁻¹) := by
    have := Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    positivity
  rw [Dpoly_eq_mul, mul_comp, C_comp, mul_comp]
  exact isMagicPositive_C_mul_iff hc

/-- Connection to `Matroid.IsDilateMagicPositive`: for `1 ≤ k < n` and any `σ : ℕ`, the `σ`-th
dilate of `minimalMatroid k n` is magic positive iff `Dpoly k n` at `σ x` is magic positive. -/
theorem minimalMatroid_isDilateMagicPositive_iff_Dpoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (σ : ℕ) :
    (minimalMatroid k n).IsDilateMagicPositive σ ↔
      ((Dpoly k n).comp (C (σ : ℝ) * X)).IsMagicPositive :=
  isDilateMagicPositive_iff (Dpoly_isEhrhartPoly hk hkn) σ

/-- Convolution identity for the degree-`n - 1` magic-basis coordinates of `Dpoly k n` at any
real dilation `σ`. -/
theorem Dpoly_comp_magicCoeff_eq_antidiagonal {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (σ : ℝ)
    {u : ℕ} (hu : u ≤ n - 1) :
    ((Dpoly k n).comp (C σ * X)).magicCoeff (n - 1) u =
      (((n - 1).choose (k - 1) : ℝ)⁻¹) *
        ∑ ab ∈ Finset.antidiagonal u,
          ((Qpoly k n).comp (C σ * X)).magicCoeff (n - k) ab.1 *
            ((Spoly k n).comp (C σ * X)).magicCoeff (k - 1) ab.2 := by
  have hQdeg : ((Qpoly k n).comp (C σ * X)).natDegree ≤ n - k := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_Qpoly]
    simpa [Nat.mul_one] using
      Nat.mul_le_mul_left (n - k) ((natDegree_C_mul_le σ X).trans natDegree_X_le)
  have hSdeg : ((Spoly k n).comp (C σ * X)).natDegree ≤ k - 1 := by
    refine natDegree_comp_le.trans ?_
    simpa [Nat.mul_one] using Nat.mul_le_mul (natDegree_Spoly_le k n)
      ((natDegree_C_mul_le σ X).trans natDegree_X_le)
  rw [Dpoly_eq_mul, mul_comp, C_comp, mul_comp, magicCoeff_C_mul,
    show n - 1 = (n - k) + (k - 1) by omega]
  rw [magicCoeff_mul hQdeg hSdeg (by omega)]

/-! ### 2. Magic-Basis Coordinates $\alpha_r$, $\gamma_s$, and Polynomials $A(x)$, $B(x)$ -/

/-- The `r`-th coefficient $\alpha_r(k, n, \sigma)$ of $S_{k,n}(\sigma x)$ in the degree-`(k - 1)`
magic-positive basis $\{x^r (x + 1)^{k - 1 - r}\}_{r=0}^{k-1}$, extended smoothly to real `n`. -/
noncomputable def alphaCoeff (k : ℕ) (n σ : ℝ) (r : ℕ) : ℝ :=
  ((SpolyReal k n).comp (C σ * X)).magicCoeff (k - 1) r

/-- Unfolded definition of `alphaCoeff`. -/
lemma alphaCoeff_def (k : ℕ) (n σ : ℝ) (r : ℕ) :
    alphaCoeff k n σ r = ((SpolyReal k n).comp (C σ * X)).magicCoeff (k - 1) r := by rfl

/-- Compatibility of `alphaCoeff` with `Spoly k n` for natural numbers `k < n`. -/
lemma alphaCoeff_nat {k n : ℕ} (hkn : k < n) (σ : ℝ) (r : ℕ) :
    alphaCoeff k (n : ℝ) σ r = ((Spoly k n).comp (C σ * X)).magicCoeff (k - 1) r := by
  rw [alphaCoeff_def, Spoly_eq_SpolyReal hkn]

/-- Explicit Stirling-number formula for $\alpha_r$ with upper summation limit $\min(i, r)$. -/
noncomputable def alphaFormula (k : ℕ) (n σ : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (j + 1), (Nat.signedStirlingFirst j i : ℝ) *
        ∑ t ∈ Finset.range (min i r + 1),
          (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
            ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))

/-- Unfolded definition of `alphaFormula`. -/
lemma alphaFormula_def (k : ℕ) (n σ : ℝ) (r : ℕ) :
    alphaFormula k n σ r =
      ∑ j ∈ Finset.range k,
        Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (j + 1), (Nat.signedStirlingFirst j i : ℝ) *
            ∑ t ∈ Finset.range (min i r + 1),
              (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ)) := by rfl

/-- Explicit Stirling-number formula for $\alpha_r$ with upper summation limit $i$ (under the
convention $\binom{a}{b} = 0$ for $b < 0$, i.e., `Nat.choose` vanishing when `t > r` is handled by
`if t ≤ r`). -/
noncomputable def alphaFormulaFull (k : ℕ) (n σ : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (j + 1), (Nat.signedStirlingFirst j i : ℝ) *
        ∑ t ∈ Finset.range (i + 1),
          if t ≤ r then
            (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
              ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
          else 0

/-- Unfolded definition of `alphaFormulaFull`. -/
lemma alphaFormulaFull_def (k : ℕ) (n σ : ℝ) (r : ℕ) :
    alphaFormulaFull k n σ r =
      ∑ j ∈ Finset.range k,
        Ring.choose (n - (k : ℝ) - 1 + (j : ℝ)) j * (j.factorial : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (j + 1), (Nat.signedStirlingFirst j i : ℝ) *
            ∑ t ∈ Finset.range (i + 1),
              if t ≤ r then
                (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
                  ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
              else 0 := by rfl

/-- The generating polynomial $A(x) = \prod_{p=1}^{n-k} (1 + (\frac{n-k}{p} - 1)x)$. -/
noncomputable def Apoly (k n : ℕ) : ℝ[X] :=
  ∏ p ∈ Finset.Icc 1 (n - k), (1 + C (((n - k : ℝ) / (p : ℝ)) - 1) * X)

/-- Unfolded definition of `Apoly`. -/
lemma Apoly_def (k n : ℕ) :
    Apoly k n = ∏ p ∈ Finset.Icc 1 (n - k), (1 + C (((n - k : ℝ) / (p : ℝ)) - 1) * X) := by rfl

/-- The coefficient $\gamma_s$ of $x^s$ in `Apoly k n`. -/
noncomputable def gammaCoeff (k n s : ℕ) : ℝ :=
  (Apoly k n).coeff s

/-- Unfolded definition of `gammaCoeff`. -/
lemma gammaCoeff_def (k n s : ℕ) : gammaCoeff k n s = (Apoly k n).coeff s := by rfl

/-- The generating polynomial
$B(x) = \sum_{j=0}^{k-1} \binom{n-k-1+j}{j}\frac{1}{j!} (1-x)^{k-1-j}
\prod_{i=0}^{j-1} (j - i + (i - j + n - k)x)$. -/
noncomputable def Bpoly (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range k,
    C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) * (1 - X) ^ (k - 1 - j) *
      ∏ i ∈ Finset.range j,
        (C ((j - i : ℕ) : ℝ) + C (((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ))) * X)

/-- Unfolded definition of `Bpoly`. -/
lemma Bpoly_def (k n : ℕ) :
    Bpoly k n =
      ∑ j ∈ Finset.range k,
        C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) * (1 - X) ^ (k - 1 - j) *
          ∏ i ∈ Finset.range j,
            (C ((j - i : ℕ) : ℝ) + C (((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ))) * X) := by rfl

end Papers.arxiv_2610_32050
