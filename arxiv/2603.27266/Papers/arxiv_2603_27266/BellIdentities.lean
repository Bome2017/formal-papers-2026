module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPartition
public import Papers.arxiv_2603_27266.BellPolynomials
public import Papers.arxiv_2603_27266.NewtonRecurrences

import Papers.arxiv_2603_27266.BellProperties

/-!
# Complete Bell Polynomial Representations and Functional Relations

This module formalizes the diagonal continuations, complete Bell representations, partition
expansions, functional relations, and low-depth formulas from Sections 1–3 of Pawan Singh Mehta,
*A note on the multiple zeta functions and their variants at identical arguments*
(`arXiv:2603.27266`):
* the four univariate continuations $\zeta_r(s)$, $\zeta_r^\star(s)$, $t_r(s)$, and $t_r^\star(s)$
  (`mzfDiag`, `mzsfDiag`, `mtfDiag`, `mtsfDiag`) defined on all of $\mathbb{C}$ via exponential
  complete Bell polynomials (`expCompleteBellPoly`);
* the integer-partition multinomial expansions over `Combinatorics.weightPartitions r` on all of
  $\mathbb{C}$;
* agreement with the Section 1 convergent series on the half-plane $\Re(s) > 1$ (Theorems
  `\label{main-thm}` and `\label{main-thm-2}`, and Equations `\label{eq-zeta}`);
* the functional relations expressing $t_r(s)$ and $t_r^\star(s)$ in terms of $\zeta_j(s)$ and
  $\zeta_{r-j}^\star(s)$;
* the explicit depth-$2$ and depth-$3$ formulas in terms of $\zeta(s)$, $\zeta(2s)$, and
  $\zeta(3s)$ (`\label{zeta_2-zeta_3}`, `\label{zeta^{star}_2-zeta^{star}_3}`).

## Main declarations

- `Papers.arxiv_2603_27266.mzfDiag`, `Papers.arxiv_2603_27266.mzsfDiag`,
  `Papers.arxiv_2603_27266.mtfDiag`, `Papers.arxiv_2603_27266.mtsfDiag` (with `_def`, `*_zero`,
  `*_one`): univariate continuations on $\mathbb{C}$.
- `Papers.arxiv_2603_27266.mzfDiag_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.mtfDiag_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.mzsfDiag_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.mtsfDiag_eq_sum_weightPartitions`: partition-sum expansions on
  $\mathbb{C}$.
- `Papers.arxiv_2603_27266.mzfSeries_const_eq_mzfDiag`,
  `Papers.arxiv_2603_27266.mtfSeries_const_eq_mtfDiag`,
  `Papers.arxiv_2603_27266.mzsfSeries_const_eq_mzsfDiag`,
  `Papers.arxiv_2603_27266.mtsfSeries_const_eq_mtsfDiag`,
  `Papers.arxiv_2603_27266.mzfSeries_const_eq_expCompleteBellPoly`,
  `Papers.arxiv_2603_27266.mtfSeries_const_eq_expCompleteBellPoly`,
  `Papers.arxiv_2603_27266.mzsfSeries_const_eq_expCompleteBellPoly`,
  `Papers.arxiv_2603_27266.mtsfSeries_const_eq_expCompleteBellPoly`,
  `Papers.arxiv_2603_27266.mzfSeries_const_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.mtfSeries_const_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.mzsfSeries_const_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.mtsfSeries_const_eq_sum_weightPartitions`: agreement and Bell/partition
  formulas on $1 < \Re(s)$.
- `Papers.arxiv_2603_27266.mtfDiag_eq_sum`, `Papers.arxiv_2603_27266.mtsfDiag_eq_sum`,
  `Papers.arxiv_2603_27266.mtfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries`,
  `Papers.arxiv_2603_27266.mtsfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries`: functional relations
  between MZF, MZSF, M$t$F, and M$t$SF.
- `Papers.arxiv_2603_27266.mzfDiag_two`, `Papers.arxiv_2603_27266.mzfDiag_three`,
  `Papers.arxiv_2603_27266.mzsfDiag_two`, `Papers.arxiv_2603_27266.mzsfDiag_three`,
  `Papers.arxiv_2603_27266.mzfSeries_const_two`,
  `Papers.arxiv_2603_27266.mzfSeries_const_three`,
  `Papers.arxiv_2603_27266.mzsfSeries_const_two`,
  `Papers.arxiv_2603_27266.mzsfSeries_const_three`: explicit depth-$2$ and depth-$3$ formulas.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`:
- Equations `\label{zeta_2-zeta_3}` (line 168), `\label{zeta^{star}_2-zeta^{star}_3}` (line 172),
  and Remark `\label{rmk-zeta-r}` (lines 389–391): `mzfDiag_two`, `mzfDiag_three`, `mzsfDiag_two`,
  `mzsfDiag_three`, `mzfSeries_const_two`, `mzfSeries_const_three`, `mzsfSeries_const_two`,
  `mzsfSeries_const_three`.
- Theorem `\label{main-thm}` (`\label{r-fold-zeta}`, lines 181–190; proof
  `\label{eq-zeta}`, lines 338–386) and Theorem `\label{main-thm-2}`
  (`\label{r-fold-zeta-star}`, lines 202–211; proof
  `\label{eq-zeta-star}`, lines 395–416):
  `*_eq_sum_weightPartitions`, `*_const_eq_*`.
- Theorem `\label{cor-int-rel}` (lines 215–221; proof lines 418–440):
  `mtfDiag_eq_sum`, `mtsfDiag_eq_sum`, `mtfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries`,
  `mtsfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries`.

## Formalization Notes

Two typographical discrepancies in
`Overleaf_MZF_identical_agrgument.tex`
are repaired in this module:
1. In `\label{zeta_2-zeta_3}` (line 168), the source writes
   $\zeta_3(s) = \frac{1}{6}\{\zeta(s)^3 - \zeta(s)\zeta(2s) + 2\zeta(3s)\}$, omitting the
   factor $3$ on $\zeta(s)\zeta(2s)$. The repaired coefficient $-3$ is formalized in `mzfDiag_three`
   and `mzfSeries_const_three`.
2. In `\label{cor-int-rel}` (line 219), the source writes $\zeta^{\star}_r(s)$ inside the sum for
   $t^{\star}_r(s)$ instead of $\zeta^{\star}_j(s)$. The repaired index `mzsfDiag j s` /
   `mzsfSeries (fun _ : Fin j ↦ s)` is formalized in `mtsfDiag_eq_sum` and
   `mtsfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries` (note also line 431's `\zeta(js)` typo).
-/

@[expose] public section

open Filter Finset PaperLib

namespace Papers.arxiv_2603_27266

/-! ### Univariate Meromorphic Continuations via Complete Bell Polynomials -/

section MeromorphicDefinitions

/-- Univariate meromorphic continuation $\zeta_r(s)$ on $\mathbb{C}$, defined by
$\frac{(-1)^r}{r!} Y_r(-0!\,\zeta(s), -1!\,\zeta(2s), \dots, -(r-1)!\,\zeta(rs))$. -/
noncomputable def mzfDiag (r : ℕ) (s : ℂ) : ℂ :=
  ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
    expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s)))

/-- Definitional formula for `mzfDiag`. -/
theorem mzfDiag_def (r : ℕ) (s : ℂ) :
    mzfDiag r s =
      ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s))) :=
  rfl

/-- At depth $0$, `mzfDiag` evaluates to $\zeta_0(s) = 1$. -/
@[simp, grind =]
theorem mzfDiag_zero (s : ℂ) : mzfDiag 0 s = 1 := by
  simp [mzfDiag_def]

/-- At depth $1$, `mzfDiag` agrees with `riemannZeta`. -/
@[simp, grind =]
theorem mzfDiag_one (s : ℂ) : mzfDiag 1 s = riemannZeta s := by
  simp [mzfDiag_def]

/-- Univariate meromorphic continuation $\zeta_r^\star(s)$ on $\mathbb{C}$, defined by
$\frac{1}{r!} Y_r(0!\,\zeta(s), 1!\,\zeta(2s), \dots, (r-1)!\,\zeta(rs))$. -/
noncomputable def mzsfDiag (r : ℕ) (s : ℂ) : ℂ :=
  ((1 : ℂ) / (r.factorial : ℂ)) *
    expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s))

/-- Definitional formula for `mzsfDiag`. -/
theorem mzsfDiag_def (r : ℕ) (s : ℂ) :
    mzsfDiag r s =
      ((1 : ℂ) / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s)) :=
  rfl

/-- At depth $0$, `mzsfDiag` evaluates to $\zeta_0^\star(s) = 1$. -/
@[simp, grind =]
theorem mzsfDiag_zero (s : ℂ) : mzsfDiag 0 s = 1 := by
  simp [mzsfDiag_def]

/-- At depth $1$, `mzsfDiag` agrees with `riemannZeta`. -/
@[simp, grind =]
theorem mzsfDiag_one (s : ℂ) : mzsfDiag 1 s = riemannZeta s := by
  simp [mzsfDiag_def]

/-- Univariate meromorphic continuation $t_r(s)$ on $\mathbb{C}$, defined by
$\frac{(-1)^r}{r!} Y_r(-0!\,t(s), -1!\,t(2s), \dots, -(r-1)!\,t(rs))$. -/
noncomputable def mtfDiag (r : ℕ) (s : ℂ) : ℂ :=
  ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
    expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s)))

/-- Definitional formula for `mtfDiag`. -/
theorem mtfDiag_def (r : ℕ) (s : ℂ) :
    mtfDiag r s =
      ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s))) :=
  rfl

/-- At depth $0$, `mtfDiag` evaluates to $t_0(s) = 1$. -/
@[simp, grind =]
theorem mtfDiag_zero (s : ℂ) : mtfDiag 0 s = 1 := by
  simp [mtfDiag_def]

/-- At depth $1$, `mtfDiag` agrees with `mtfFun`. -/
@[simp, grind =]
theorem mtfDiag_one (s : ℂ) : mtfDiag 1 s = mtfFun s := by
  simp [mtfDiag_def]

/-- Univariate meromorphic continuation $t_r^\star(s)$ on $\mathbb{C}$, defined by
$\frac{1}{r!} Y_r(0!\,t(s), 1!\,t(2s), \dots, (r-1)!\,t(rs))$. -/
noncomputable def mtsfDiag (r : ℕ) (s : ℂ) : ℂ :=
  ((1 : ℂ) / (r.factorial : ℂ)) *
    expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s))

/-- Definitional formula for `mtsfDiag`. -/
theorem mtsfDiag_def (r : ℕ) (s : ℂ) :
    mtsfDiag r s =
      ((1 : ℂ) / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s)) :=
  rfl

/-- At depth $0$, `mtsfDiag` evaluates to $t_0^\star(s) = 1$. -/
@[simp, grind =]
theorem mtsfDiag_zero (s : ℂ) : mtsfDiag 0 s = 1 := by
  simp [mtsfDiag_def]

/-- At depth $1$, `mtsfDiag` agrees with `mtfFun`. -/
@[simp, grind =]
theorem mtsfDiag_one (s : ℂ) : mtsfDiag 1 s = mtfFun s := by
  simp [mtsfDiag_def]

end MeromorphicDefinitions

/-! ### Partition-Sum Expansions on All of $\mathbb{C}$ -/

section PartitionExpansions

private lemma signed_diag_eq_sum_weightPartitions (r : ℕ) (b : ℕ → ℂ) :
    ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * b m)) =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, b (i.1 + 1) ^ c i := by
  have hbell := signed_inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul r b
  have hlhs :
      ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
          expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * b m)) =
        (-1 : ℂ) ^ r * (algebraMap ℚ ℂ (1 / (r.factorial : ℚ)) *
          expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * b m))) := by
    simp only [map_div₀, map_one, map_natCast]
    ring
  rw [hlhs, hbell]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [map_div₀, map_one, map_prod, map_mul, map_pow, map_natCast, map_add]
  push_cast
  ring

private lemma unsigned_diag_eq_sum_weightPartitions (r : ℕ) (b : ℕ → ℂ) :
    ((1 : ℂ) / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * b m) =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((1 : ℂ) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, b (i.1 + 1) ^ c i := by
  have hbell := inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul r b
  have hlhs :
      ((1 : ℂ) / (r.factorial : ℂ)) *
          expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * b m) =
        algebraMap ℚ ℂ (1 / (r.factorial : ℚ)) *
          expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * b m) := by
    simp only [map_div₀, map_one, map_natCast]
  rw [hlhs, hbell]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [map_div₀, map_one, map_prod, map_mul, map_pow, map_natCast, map_add]
  push_cast
  rfl

/-- Partition-multinomial expansion of `mzfDiag` on all of $\mathbb{C}$. -/
theorem mzfDiag_eq_sum_weightPartitions (r : ℕ) (s : ℂ) :
    mzfDiag r s =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i := by
  rw [mzfDiag_def]
  exact signed_diag_eq_sum_weightPartitions r (fun m ↦ riemannZeta ((m : ℂ) * s))

/-- Partition-multinomial expansion of `mtfDiag` on all of $\mathbb{C}$. -/
theorem mtfDiag_eq_sum_weightPartitions (r : ℕ) (s : ℂ) :
    mtfDiag r s =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, mtfFun (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i := by
  rw [mtfDiag_def]
  exact signed_diag_eq_sum_weightPartitions r (fun m ↦ mtfFun ((m : ℂ) * s))

/-- Partition-multinomial expansion of `mzsfDiag` on all of $\mathbb{C}$. -/
theorem mzsfDiag_eq_sum_weightPartitions (r : ℕ) (s : ℂ) :
    mzsfDiag r s =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((1 : ℂ) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i := by
  rw [mzsfDiag_def]
  exact unsigned_diag_eq_sum_weightPartitions r (fun m ↦ riemannZeta ((m : ℂ) * s))

/-- Partition-multinomial expansion of `mtsfDiag` on all of $\mathbb{C}$. -/
theorem mtsfDiag_eq_sum_weightPartitions (r : ℕ) (s : ℂ) :
    mtsfDiag r s =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((1 : ℂ) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, mtfFun (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i := by
  rw [mtsfDiag_def]
  exact unsigned_diag_eq_sum_weightPartitions r (fun m ↦ mtfFun ((m : ℂ) * s))

end PartitionExpansions

/-! ### Agreement with Section 1 Series for $1 < \Re(s)$ -/

section SeriesAgreement

/-- For $1 < \Re(s)$ and all $r \in \mathbb{N}$, `mzfSeries` at constant argument $(s, \dots, s)$
agrees with `mzfDiag r s`. -/
theorem mzfSeries_const_eq_mzfDiag (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mzfSeries (fun _ : Fin r ↦ s) = mzfDiag r s := by
  have h := eq_signed_inv_factorial_mul_expCompleteBellPoly_of_rec
    (f := fun k : ℕ ↦ mzfSeries (fun _ : Fin k ↦ s))
    (b := fun j : ℕ ↦ riemannZeta ((j : ℂ) * s))
    (mzfSeries_zero _) (fun k _ ↦ natCast_mul_mzfSeries_const_eq_sum k hs) r
  rw [h, mzfDiag_def]
  simp only [map_div₀, map_one, map_natCast]
  ring

/-- For $1 < \Re(s)$ and all $r \in \mathbb{N}$, `mtfSeries` at constant argument $(s, \dots, s)$
agrees with `mtfDiag r s`. -/
theorem mtfSeries_const_eq_mtfDiag (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtfSeries (fun _ : Fin r ↦ s) = mtfDiag r s := by
  have h := eq_signed_inv_factorial_mul_expCompleteBellPoly_of_rec
    (f := fun k : ℕ ↦ mtfSeries (fun _ : Fin k ↦ s))
    (b := fun j : ℕ ↦ mtfFun ((j : ℂ) * s))
    (mtfSeries_zero _) (fun k _ ↦ natCast_mul_mtfSeries_const_eq_sum k hs) r
  rw [h, mtfDiag_def]
  simp only [map_div₀, map_one, map_natCast]
  ring

/-- For $1 < \Re(s)$ and all $r \in \mathbb{N}$, `mzsfSeries` at constant argument $(s, \dots, s)$
agrees with `mzsfDiag r s`. -/
theorem mzsfSeries_const_eq_mzsfDiag (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mzsfSeries (fun _ : Fin r ↦ s) = mzsfDiag r s := by
  have h := eq_inv_factorial_mul_expCompleteBellPoly_of_rec
    (a := fun k : ℕ ↦ mzsfSeries (fun _ : Fin k ↦ s))
    (b := fun j : ℕ ↦ riemannZeta ((j : ℂ) * s))
    (mzsfSeries_zero _) (fun k _ ↦ natCast_mul_mzsfSeries_const_eq_sum k hs) r
  rw [h, mzsfDiag_def]
  simp only [map_div₀, map_one, map_natCast]

/-- For $1 < \Re(s)$ and all $r \in \mathbb{N}$, `mtsfSeries` at constant argument $(s, \dots, s)$
agrees with `mtsfDiag r s`. -/
theorem mtsfSeries_const_eq_mtsfDiag (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtsfSeries (fun _ : Fin r ↦ s) = mtsfDiag r s := by
  have h := eq_inv_factorial_mul_expCompleteBellPoly_of_rec
    (a := fun k : ℕ ↦ mtsfSeries (fun _ : Fin k ↦ s))
    (b := fun j : ℕ ↦ mtfFun ((j : ℂ) * s))
    (mtsfSeries_zero _) (fun k _ ↦ natCast_mul_mtsfSeries_const_eq_sum k hs) r
  rw [h, mtsfDiag_def]
  simp only [map_div₀, map_one, map_natCast]

/-- Complete Bell polynomial formula for $\zeta_r(s)$: for $1 < \Re(s)$,
$\zeta_r(s) = \frac{(-1)^r}{r!} Y_r(-0!\,\zeta(s), \dots, -(r-1)!\,\zeta(rs))$. -/
theorem mzfSeries_const_eq_expCompleteBellPoly (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mzfSeries (fun _ : Fin r ↦ s) =
      ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s))) :=
  (mzfSeries_const_eq_mzfDiag r hs).trans (mzfDiag_def r s)

/-- Complete Bell polynomial formula for $t_r(s)$: for $1 < \Re(s)$,
$t_r(s) = \frac{(-1)^r}{r!} Y_r(-0!\,t(s), \dots, -(r-1)!\,t(rs))$. -/
theorem mtfSeries_const_eq_expCompleteBellPoly (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtfSeries (fun _ : Fin r ↦ s) =
      ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s))) :=
  (mtfSeries_const_eq_mtfDiag r hs).trans (mtfDiag_def r s)

/-- Complete Bell polynomial formula for $\zeta_r^\star(s)$: for
$1 < \Re(s)$, $\zeta_r^\star(s) = \frac{1}{r!} Y_r(0!\,\zeta(s), \dots, (r-1)!\,\zeta(rs))$. -/
theorem mzsfSeries_const_eq_expCompleteBellPoly (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mzsfSeries (fun _ : Fin r ↦ s) =
      ((1 : ℂ) / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s)) :=
  (mzsfSeries_const_eq_mzsfDiag r hs).trans (mzsfDiag_def r s)

/-- Complete Bell polynomial formula for $t_r^\star(s)$: for $1 < \Re(s)$,
$t_r^\star(s) = \frac{1}{r!} Y_r(0!\,t(s), \dots, (r-1)!\,t(rs))$. -/
theorem mtsfSeries_const_eq_expCompleteBellPoly (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtsfSeries (fun _ : Fin r ↦ s) =
      ((1 : ℂ) / (r.factorial : ℂ)) *
        expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s)) :=
  (mtsfSeries_const_eq_mtsfDiag r hs).trans (mtsfDiag_def r s)

/-- Partition-sum formula for $\zeta_r(s)$: for
$1 < \Re(s)$ and all $r \in \mathbb{N}$,
$\zeta_r(s) = \sum_{\sum (i + 1) c_i = r}
\frac{(-1)^{r + \sum c_i}}{\prod (i + 1)^{c_i} c_i!} \prod \zeta((i + 1)s)^{c_i}$. -/
theorem mzfSeries_const_eq_sum_weightPartitions (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mzfSeries (fun _ : Fin r ↦ s) =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i :=
  (mzfSeries_const_eq_mzfDiag r hs).trans (mzfDiag_eq_sum_weightPartitions r s)

/-- Partition-sum formula for $t_r(s)$: for
$1 < \Re(s)$ and all $r \in \mathbb{N}$,
$t_r(s) = \sum_{\sum (i + 1) c_i = r}
\frac{(-1)^{r + \sum c_i}}{\prod (i + 1)^{c_i} c_i!} \prod t((i + 1)s)^{c_i}$. -/
theorem mtfSeries_const_eq_sum_weightPartitions (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtfSeries (fun _ : Fin r ↦ s) =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, mtfFun (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i :=
  (mtfSeries_const_eq_mtfDiag r hs).trans (mtfDiag_eq_sum_weightPartitions r s)

/-- Partition-sum formula for $\zeta_r^\star(s)$: for $1 < \Re(s)$ and all $r \in \mathbb{N}$,
$\zeta_r^\star(s) = \sum_{\sum (i + 1) c_i = r}
\frac{1}{\prod (i + 1)^{c_i} c_i!} \prod \zeta((i + 1)s)^{c_i}$. -/
theorem mzsfSeries_const_eq_sum_weightPartitions (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mzsfSeries (fun _ : Fin r ↦ s) =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((1 : ℂ) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i :=
  (mzsfSeries_const_eq_mzsfDiag r hs).trans (mzsfDiag_eq_sum_weightPartitions r s)

/-- Partition-sum formula for $t_r^\star(s)$: for
$1 < \Re(s)$ and all $r \in \mathbb{N}$,
$t_r^\star(s) = \sum_{\sum (i + 1) c_i = r}
\frac{1}{\prod (i + 1)^{c_i} c_i!} \prod t((i + 1)s)^{c_i}$. -/
theorem mtsfSeries_const_eq_sum_weightPartitions (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtsfSeries (fun _ : Fin r ↦ s) =
      ∑ c ∈ Combinatorics.weightPartitions r,
        ((1 : ℂ) /
          ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
          ∏ i : Fin r, mtfFun (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i :=
  (mtsfSeries_const_eq_mtsfDiag r hs).trans (mtsfDiag_eq_sum_weightPartitions r s)

end SeriesAgreement

/-! ### Functional Relations Between MZF, MZSF, M$t$F, and M$t$SF -/

section FunctionalRelations

private lemma two_cpow_neg_natCast_mul (m : ℕ) (s : ℂ) :
    ((2 : ℂ) ^ (-s)) ^ m = (2 : ℂ) ^ (-((m : ℂ) * s)) := by
  rw [← Complex.cpow_nat_mul, mul_neg]

private lemma choose_div_factorial_complex {r j : ℕ} (hj : j ≤ r) :
    (r.choose j : ℂ) / (r.factorial : ℂ) =
      ((1 : ℂ) / (j.factorial : ℂ)) * ((1 : ℂ) / ((r - j).factorial : ℂ)) := by
  have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj_ne : ((r - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  have hr_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hch :
      (r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ) = (r.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  field_simp [hj_ne, hnj_ne, hr_ne]
  exact hch

/-- Functional relation for $t_r(s)$: for all $r \in \mathbb{N}$ and
$s \in \mathbb{C}$,
$t_r(s) = \sum_{j=0}^{r} (-1)^{r-j} 2^{-(r-j)s} \zeta_j(s)\,\zeta_{r-j}^\star(s)$. -/
theorem mtfDiag_eq_sum (r : ℕ) (s : ℂ) :
    mtfDiag r s =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * s)) * mzfDiag j s * mzsfDiag (r - j) s := by
  let x : ℕ → ℂ := fun m ↦ -(((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s))
  let y : ℕ → ℂ := fun m ↦ ((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s)
  have hmtf : (fun m : ℕ ↦ -(((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s))) =
      fun m : ℕ ↦ x m + ((2 : ℂ) ^ (-s)) ^ m * y m := by
    funext m
    dsimp only [x, y]
    rw [mtfFun_def, two_cpow_neg_natCast_mul]
    ring
  rw [mtfDiag_def, hmtf, expCompleteBellPoly_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [expCompleteBellPoly_pow_mul, two_cpow_neg_natCast_mul]
  have hcast : ((r - j : ℕ) : ℂ) = (r : ℂ) - (j : ℂ) := Nat.cast_sub hj_le
  have hpow_neg : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - j) * (-1 : ℂ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj_le]
  have hch := choose_div_factorial_complex hj_le
  rw [mzfDiag_def, mzsfDiag_def]
  dsimp only [x, y]
  rw [hcast]
  calc
    ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
        ((r.choose j : ℂ) * expCompleteBellPoly j x *
          ((2 : ℂ) ^ (-(((r : ℂ) - (j : ℂ)) * s)) * expCompleteBellPoly (r - j) y))
        = (-1 : ℂ) ^ r * ((r.choose j : ℂ) / (r.factorial : ℂ)) *
            (2 : ℂ) ^ (-(((r : ℂ) - (j : ℂ)) * s)) *
            expCompleteBellPoly j x * expCompleteBellPoly (r - j) y := by
          ring
    _ = (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-(((r : ℂ) - (j : ℂ)) * s)) *
          (((-1 : ℂ) ^ j / (j.factorial : ℂ)) * expCompleteBellPoly j x) *
          (((1 : ℂ) / ((r - j).factorial : ℂ)) * expCompleteBellPoly (r - j) y) := by
          rw [hpow_neg, hch]
          ring

/-- Functional relation for $t_r^\star(s)$ (repaired `\label{cor-int-rel}`): for all
$r \in \mathbb{N}$ and $s \in \mathbb{C}$,
$t_r^\star(s) = \sum_{j=0}^{r} (-1)^{r-j} 2^{-(r-j)s} \zeta_{r-j}(s)\,\zeta_j^\star(s)$. -/
theorem mtsfDiag_eq_sum (r : ℕ) (s : ℂ) :
    mtsfDiag r s =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * s)) *
          mzfDiag (r - j) s * mzsfDiag j s := by
  let x : ℕ → ℂ := fun m ↦ ((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s)
  let y : ℕ → ℂ := fun m ↦ -(((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s))
  have hmtsf : (fun m : ℕ ↦ ((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s)) =
      fun m : ℕ ↦ x m + ((2 : ℂ) ^ (-s)) ^ m * y m := by
    funext m
    dsimp only [x, y]
    rw [mtfFun_def, two_cpow_neg_natCast_mul]
    ring
  rw [mtsfDiag_def, hmtsf, expCompleteBellPoly_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [expCompleteBellPoly_pow_mul, two_cpow_neg_natCast_mul]
  have hcast : ((r - j : ℕ) : ℂ) = (r : ℂ) - (j : ℂ) := Nat.cast_sub hj_le
  have hsq : (-1 : ℂ) ^ (r - j) * (-1 : ℂ) ^ (r - j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hch := choose_div_factorial_complex hj_le
  rw [mzfDiag_def, mzsfDiag_def]
  dsimp only [x, y]
  rw [hcast]
  have hmul_sq :
      ((1 : ℂ) / (r.factorial : ℂ)) *
          ((r.choose j : ℂ) * expCompleteBellPoly j x *
            ((2 : ℂ) ^ (-(((r : ℂ) - (j : ℂ)) * s)) * expCompleteBellPoly (r - j) y)) =
        (1 : ℂ) * ((r.choose j : ℂ) / (r.factorial : ℂ)) *
          (2 : ℂ) ^ (-(((r : ℂ) - (j : ℂ)) * s)) *
          expCompleteBellPoly (r - j) y * expCompleteBellPoly j x := by
    ring
  rw [hmul_sq]
  nth_rw 1 [← hsq]
  rw [hch]
  ring

/-- Series form of the functional relation for $t_r(s)$: for $1 < \Re(s)$,
$t_r(s) = \sum_{j=0}^{r} (-1)^{r-j} 2^{-(r-j)s} \zeta_j(s)\,\zeta_{r-j}^\star(s)$. -/
theorem mtfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtfSeries (fun _ : Fin r ↦ s) =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * s)) *
          mzfSeries (fun _ : Fin j ↦ s) * mzsfSeries (fun _ : Fin (r - j) ↦ s) := by
  rw [mtfSeries_const_eq_mtfDiag r hs, mtfDiag_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mzfSeries_const_eq_mzfDiag j hs, mzsfSeries_const_eq_mzsfDiag (r - j) hs]

/-- Series form of the functional relation for $t_r^\star(s)$ (repaired `\label{cor-int-rel}`): for
$1 < \Re(s)$,
$t_r^\star(s) = \sum_{j=0}^{r} (-1)^{r-j} 2^{-(r-j)s} \zeta_{r-j}(s)\,\zeta_j^\star(s)$. -/
theorem mtsfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mtsfSeries (fun _ : Fin r ↦ s) =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * s)) *
          mzfSeries (fun _ : Fin (r - j) ↦ s) * mzsfSeries (fun _ : Fin j ↦ s) := by
  rw [mtsfSeries_const_eq_mtsfDiag r hs, mtsfDiag_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mzfSeries_const_eq_mzfDiag (r - j) hs, mzsfSeries_const_eq_mzsfDiag j hs]

end FunctionalRelations

/-! ### Low-Depth Explicit Formulas -/

section LowDepthFormulas

/-- Depth-$2$ explicit formula for `mzfDiag`:
$\zeta_2(s) = \frac{1}{2}\{\zeta(s)^2 - \zeta(2s)\}$. -/
theorem mzfDiag_two (s : ℂ) :
    mzfDiag 2 s = (1 / 2 : ℂ) * (riemannZeta s ^ 2 - riemannZeta (2 * s)) := by
  rw [mzfDiag_def, expCompleteBellPoly_two]
  norm_num
  ring

/-- Depth-$3$ explicit formula for `mzfDiag` (repaired `\label{zeta_2-zeta_3}`):
$\zeta_3(s) = \frac{1}{6}\{\zeta(s)^3 - 3\,\zeta(s)\zeta(2s) + 2\,\zeta(3s)\}$. -/
theorem mzfDiag_three (s : ℂ) :
    mzfDiag 3 s =
      (1 / 6 : ℂ) *
        (riemannZeta s ^ 3 - 3 * riemannZeta s * riemannZeta (2 * s) +
          2 * riemannZeta (3 * s)) := by
  rw [mzfDiag_def, expCompleteBellPoly_three]
  norm_num
  ring

/-- Depth-$2$ explicit formula for `mzsfDiag` (`\label{zeta^{star}_2-zeta^{star}_3}`):
$\zeta_2^\star(s) = \frac{1}{2}\{\zeta(s)^2 + \zeta(2s)\}$. -/
theorem mzsfDiag_two (s : ℂ) :
    mzsfDiag 2 s = (1 / 2 : ℂ) * (riemannZeta s ^ 2 + riemannZeta (2 * s)) := by
  rw [mzsfDiag_def, expCompleteBellPoly_two]
  norm_num

/-- Depth-$3$ explicit formula for `mzsfDiag` (`\label{zeta^{star}_2-zeta^{star}_3}`):
$\zeta_3^\star(s) = \frac{1}{6}\{\zeta(s)^3 + 3\,\zeta(s)\zeta(2s) + 2\,\zeta(3s)\}$. -/
theorem mzsfDiag_three (s : ℂ) :
    mzsfDiag 3 s =
      (1 / 6 : ℂ) *
        (riemannZeta s ^ 3 + 3 * riemannZeta s * riemannZeta (2 * s) +
          2 * riemannZeta (3 * s)) := by
  rw [mzsfDiag_def, expCompleteBellPoly_three]
  norm_num

/-- Depth-$2$ explicit formula for `mzfSeries` at constant argument $1 < \Re(s)$. -/
theorem mzfSeries_const_two {s : ℂ} (hs : 1 < s.re) :
    mzfSeries (fun _ : Fin 2 ↦ s) =
      (1 / 2 : ℂ) * (riemannZeta s ^ 2 - riemannZeta (2 * s)) :=
  (mzfSeries_const_eq_mzfDiag 2 hs).trans (mzfDiag_two s)

/-- Depth-$3$ explicit formula for `mzfSeries` at constant argument $1 < \Re(s)$
(repaired `\label{zeta_2-zeta_3}`). -/
theorem mzfSeries_const_three {s : ℂ} (hs : 1 < s.re) :
    mzfSeries (fun _ : Fin 3 ↦ s) =
      (1 / 6 : ℂ) *
        (riemannZeta s ^ 3 - 3 * riemannZeta s * riemannZeta (2 * s) + 2 * riemannZeta (3 * s)) :=
  (mzfSeries_const_eq_mzfDiag 3 hs).trans (mzfDiag_three s)

/-- Depth-$2$ explicit formula for `mzsfSeries` at constant argument $1 < \Re(s)$
(`\label{zeta^{star}_2-zeta^{star}_3}`). -/
theorem mzsfSeries_const_two {s : ℂ} (hs : 1 < s.re) :
    mzsfSeries (fun _ : Fin 2 ↦ s) =
      (1 / 2 : ℂ) * (riemannZeta s ^ 2 + riemannZeta (2 * s)) :=
  (mzsfSeries_const_eq_mzsfDiag 2 hs).trans (mzsfDiag_two s)

/-- Depth-$3$ explicit formula for `mzsfSeries` at constant argument $1 < \Re(s)$
(`\label{zeta^{star}_2-zeta^{star}_3}`). -/
theorem mzsfSeries_const_three {s : ℂ} (hs : 1 < s.re) :
    mzsfSeries (fun _ : Fin 3 ↦ s) =
      (1 / 6 : ℂ) *
        (riemannZeta s ^ 3 + 3 * riemannZeta s * riemannZeta (2 * s) + 2 * riemannZeta (3 * s)) :=
  (mzsfSeries_const_eq_mzsfDiag 3 hs).trans (mzsfDiag_three s)

end LowDepthFormulas

end Papers.arxiv_2603_27266
