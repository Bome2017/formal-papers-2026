module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Papers.arxiv_2608_10922.Krawtchouk

/-!
# Auxiliary LP Polynomial and Bound Comparisons for Pure Disjoint $(r, \delta)$-qLRCs

This module formalizes the Section VI auxiliary linear programming polynomial $f(\mathbf{x})$
from the proof of Theorem 6 and the Section V and Section VI bound
comparison inequalities from `arXiv:2608.10922v1`. All results are proved under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2608_10922.lpFactor1D`: the 1D falling-root factor
  $q^{2(N + 1 - a)} \prod_{m=a}^N (1 - x / m)$.
* `Papers.arxiv_2608_10922.lpCoordThreshold`: the per-coordinate root threshold $a_j$ for the
  auxiliary LP polynomial.
* `Papers.arxiv_2608_10922.lpSingletonPoly`: the multivariate LP polynomial $f(\mathbf{x})$ on
  $\mathcal{I}_N^s$.
* `Papers.arxiv_2608_10922.lpSingletonExponent`,
  `Papers.arxiv_2608_10922.relaxedPureSingletonRHS`,
  `Papers.arxiv_2608_10922.relaxedPureStabilizerRHS`,
  `Papers.arxiv_2608_10922.relaxedDisjointSingletonRHS`: the LP Singleton-like exponent and the
  three relaxed comparison bounds from Section VI.

## Main theorems

* `Papers.arxiv_2608_10922.krawtchoukCoeff_lpSingletonPoly`,
  `Papers.arxiv_2608_10922.krawtchoukCoeff_lpSingletonPoly_nonneg`,
  `Papers.arxiv_2608_10922.krawtchoukCoeff_lpSingletonPoly_zero`: closed-form formula,
  nonnegativity, and normalization $f_{\mathbf{0}} = 1$ for the Krawtchouk coefficients of
  `lpSingletonPoly`.
* `Papers.arxiv_2608_10922.lpSingletonPoly_eq_zero_of_mem_uncorrectablePatterns`: vanishing of
  $f(\boldsymbol{i})$ on all uncorrectable blockwise erasure patterns
  $\boldsymbol{i} \in \mathcal{T}_{d,\delta}^{\mathrm{c}}$.
* `Papers.arxiv_2608_10922.lpSingletonPoly_zero_eval`: exact evaluation of $f(\mathbf{0})$.
* `Papers.arxiv_2608_10922.pure_singleton_exponent_le_disjoint_singleton_exponent`,
  `Papers.arxiv_2608_10922.pure_singleton_eq_pure_stabilizer_of_delta_two`,
  `Papers.arxiv_2608_10922.dual_containing_classical_lrc_bound_iff`: Section V bound
  comparisons.
* `Papers.arxiv_2608_10922.lpSingletonExponent_le_relaxed_of_le`,
  `Papers.arxiv_2608_10922.lpSingletonExponent_lt_relaxed_of_lt`,
  `Papers.arxiv_2608_10922.lp_singleton_exponent_le_pure_disjoint_singleton_exponent`:
  Section VI comparisons against the relaxed and unrelaxed bounds.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_10922

open Finset

/-! ### 1. Section VI auxiliary LP polynomial $f(\mathbf{x})$ and Krawtchouk positivity -/

private theorem krawtchouk1D_eq_cast (q n i k : ℕ) :
    krawtchouk1D q n i k = (TauCeti.krawtchouk (q ^ 2) n i k : ℝ) := by
  rw [krawtchouk1D_def, TauCeti.krawtchouk_def]
  push_cast
  rfl

/-- The 1D falling-root factor
$g_{q, N, a}(x) = q^{2(N + 1 - a)} \prod_{m=a}^N \left(1 - \frac{x}{m}\right)$ appearing in the
auxiliary polynomial of Theorem 6. -/
def lpFactor1D (q N a : ℕ) (k : Fin (N + 1)) : ℝ :=
  (q : ℝ) ^ (2 * (N + 1 - a)) *
    ∏ m ∈ Icc a N, (1 - (k.val : ℝ) / (m : ℝ))

/-- Definitional expansion of `lpFactor1D`. -/
theorem lpFactor1D_def (q N a : ℕ) (k : Fin (N + 1)) :
    lpFactor1D q N a k =
      (q : ℝ) ^ (2 * (N + 1 - a)) *
        ∏ m ∈ Icc a N, (1 - (k.val : ℝ) / (m : ℝ)) := by rfl

/-- At `k = 0`, `lpFactor1D q N a 0 = q ^ (2 * (N + 1 - a))`. -/
@[simp]
theorem lpFactor1D_zero (q N a : ℕ) :
    lpFactor1D q N a 0 = (q : ℝ) ^ (2 * (N + 1 - a)) := by
  simp [lpFactor1D]

/-- At `a = N + 1`, `lpFactor1D q N (N + 1) k = 1`. -/
@[simp]
theorem lpFactor1D_succ_self (q N : ℕ) (k : Fin (N + 1)) :
    lpFactor1D q N (N + 1) k = 1 := by
  simp [lpFactor1D]

/-- If `a ≤ k.val`, then `lpFactor1D q N a k = 0` because the factor `m = k.val` in
`Icc a N` vanishes. -/
theorem lpFactor1D_eq_zero_of_le {q N a : ℕ} (ha : 1 ≤ a) {k : Fin (N + 1)}
    (hak : a ≤ k.val) :
    lpFactor1D q N a k = 0 := by
  rw [lpFactor1D_def]
  have hk_mem : k.val ∈ Icc a N := mem_Icc.mpr ⟨hak, Fin.is_le k⟩
  have hk_ne : (k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prod_eq_zero hk_mem (by rw [div_self hk_ne, sub_self]), mul_zero]

/-- Exact binomial-quotient evaluation of the product $\prod_{m=a}^N (1 - k / m)$ for
$1 \le a$ and $k \le N$:
$$\prod_{m=a}^N \left(1 - \frac{k}{m}\right) =
\frac{\binom{N - k}{N + 1 - a}}{\binom{N}{N + 1 - a}}.$$ -/
theorem prod_one_sub_div_Icc_eq_choose_div (N a k : ℕ) (ha : 1 ≤ a) (hk : k ≤ N) :
    (∏ m ∈ Icc a N, (1 - (k : ℝ) / (m : ℝ))) =
      ((N - k).choose (N + 1 - a) : ℝ) / (N.choose (N + 1 - a) : ℝ) := by
  induction N with
  | zero =>
    have : Icc a 0 = ∅ := Icc_eq_empty (by omega)
    simp [this, show 1 - a = 0 by omega]
  | succ N ih =>
    by_cases haN : a ≤ N
    · have hIcc : Icc a (N + 1) = insert (N + 1) (Icc a N) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnotmem : N + 1 ∉ Icc a N := by simp
      rw [hIcc, prod_insert hnotmem]
      by_cases hkN : k ≤ N
      · rw [ih hkN]
        set b := N + 1 - a
        have hb : N + 1 + 1 - a = b + 1 := by omega
        rw [hb]
        have h1 : (N + 1) * N.choose b = (N + 1).choose (b + 1) * (b + 1) :=
          Nat.add_one_mul_choose_eq N b
        have h2 : (N - k + 1) * (N - k).choose b = (N - k + 1).choose (b + 1) * (b + 1) :=
          Nat.add_one_mul_choose_eq (N - k) b
        have hsub : N + 1 - k = N - k + 1 := by omega
        rw [hsub]
        have hb1 : (b + 1 : ℝ) ≠ 0 := by positivity
        have hchN : (N.choose b : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hchN1 : ((N + 1).choose (b + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have h1R : ((N + 1 : ℕ) : ℝ) * (N.choose b : ℝ) =
            ((N + 1).choose (b + 1) : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast h1
        have h2R : ((N + 1 - k : ℕ) : ℝ) * ((N - k).choose b : ℝ) =
            ((N - k + 1).choose (b + 1) : ℝ) * ((b : ℝ) + 1) := by
          rw [hsub]; exact_mod_cast h2
        have hfac : 1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ) =
            ((N + 1 - k : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hk]
          have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hfac, div_mul_div_comm, eq_div_iff hchN1]
        apply mul_right_cancel₀ hb1
        calc ((N + 1 - k : ℕ) : ℝ) * ((N - k).choose b : ℝ) /
              (((N + 1 : ℕ) : ℝ) * (N.choose b : ℝ)) *
              ((N + 1).choose (b + 1) : ℝ) * ((b : ℝ) + 1)
            = ((N + 1 - k : ℕ) : ℝ) * ((N - k).choose b : ℝ) /
              (((N + 1 : ℕ) : ℝ) * (N.choose b : ℝ)) *
              (((N + 1).choose (b + 1) : ℝ) * ((b : ℝ) + 1)) := by ring
          _ = ((N + 1 - k : ℕ) : ℝ) * ((N - k).choose b : ℝ) := by
              rw [← h1R, div_mul_cancel₀ _ (mul_ne_zero (by positivity) hchN)]
          _ = ((N - k + 1).choose (b + 1) : ℝ) * ((b : ℝ) + 1) := h2R
      · have hk_eq : k = N + 1 := by omega
        subst hk_eq
        have hself : ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 := div_self (by positivity)
        have hch0 : (N + 1 - (N + 1)).choose (N + 1 + 1 - a) = 0 := by
          rw [Nat.sub_self, show N + 1 + 1 - a = (N + 1 - a) + 1 by omega,
            Nat.choose_zero_succ]
        rw [hch0]
        push_cast at hself ⊢
        rw [hself, sub_self, zero_mul, zero_div]
    · by_cases haN1 : a = N + 1
      · subst haN1
        have h1 : N + 1 + 1 - (N + 1) = 1 := by omega
        rw [Icc_self, prod_singleton, h1, Nat.choose_one_right, Nat.choose_one_right,
          Nat.cast_sub hk]
        have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
      · have hIcc : Icc a (N + 1) = ∅ := Icc_eq_empty (by omega)
        simp [hIcc, show N + 1 + 1 - a = 0 by omega]

/-- The 1D Krawtchouk transform of `lpFactor1D q N a` at index `i ∈ Fin (N + 1)` equals
$\frac{\binom{N - i}{a - 1}}{\binom{N}{a - 1}}$ for $1 \le a \le N + 1$. -/
theorem sum_lpFactor1D_mul_krawtchouk1D {q : ℕ} [NeZero q] (N a : ℕ)
    (ha1 : 1 ≤ a) (haN : a ≤ N + 1) (i : Fin (N + 1)) :
    ((q : ℝ) ^ (2 * N))⁻¹ *
        (∑ k : Fin (N + 1), lpFactor1D q N a k * krawtchouk1D q N k.val i.val) =
      ((N - i.val).choose (a - 1) : ℝ) / (N.choose (a - 1) : ℝ) := by
  set b := N + 1 - a
  have hbN : b ≤ N := by omega
  have hNb : N - b = a - 1 := by omega
  have hterm (k : Fin (N + 1)) :
      lpFactor1D q N a k * krawtchouk1D q N k.val i.val =
        (q : ℝ) ^ (2 * b) / (N.choose b : ℝ) *
          (((N - k.val).choose b : ℝ) * krawtchouk1D q N k.val i.val) := by
    rw [lpFactor1D_def, prod_one_sub_div_Icc_eq_choose_div N a k.val ha1 (Fin.is_le k)]
    change (q : ℝ) ^ (2 * b) * (((N - k.val).choose b : ℝ) / (N.choose b : ℝ)) *
      krawtchouk1D q N k.val i.val = _
    ring
  simp_rw [hterm, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((N - k).choose b : ℝ) * krawtchouk1D q N k i.val)]
  have hbin := congrArg (Int.cast (R := ℝ))
    (sum_choose_sub_mul_krawtchouk (q ^ 2) N i.val b (Fin.is_le i) hbN)
  push_cast at hbin
  rw [← pow_mul] at hbin
  have hbin' :
      (∑ k ∈ range (N + 1), ((N - k).choose b : ℝ) * krawtchouk1D q N k i.val) =
        (q : ℝ) ^ (2 * (N - b)) * ((N - i.val).choose (N - b) : ℝ) := by
    simpa only [krawtchouk1D_eq_cast] using hbin
  rw [hbin', ← mul_assoc]
  have hq : (q : ℝ) ^ (2 * N) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hpow : (q : ℝ) ^ (2 * b) * (q : ℝ) ^ (2 * (N - b)) = (q : ℝ) ^ (2 * N) := by
    rw [← pow_add, show 2 * b + 2 * (N - b) = 2 * N by omega]
  have hch_symm : N.choose b = N.choose (a - 1) := by
    rw [← hNb, Nat.choose_symm hbN]
  rw [hNb, hch_symm]
  calc ((q : ℝ) ^ (2 * N))⁻¹ * ((q : ℝ) ^ (2 * b) / (N.choose (a - 1) : ℝ)) *
        ((q : ℝ) ^ (2 * (a - 1)) * ((N - i.val).choose (a - 1) : ℝ))
      = ((q : ℝ) ^ (2 * N))⁻¹ * ((q : ℝ) ^ (2 * b) * (q : ℝ) ^ (2 * (N - b))) *
          (((N - i.val).choose (a - 1) : ℝ) / (N.choose (a - 1) : ℝ)) := by
        rw [hNb]; ring
    _ = ((N - i.val).choose (a - 1) : ℝ) / (N.choose (a - 1) : ℝ) := by
        rw [hpow, inv_mul_cancel₀ hq, one_mul]

/-- Per-coordinate root threshold $a_j \in \{1, \dots, N + 1\}$ for the auxiliary LP polynomial
$f(\mathbf{x})$ in the proof of Theorem 6, where `rem` denotes the
remainder $\partial \in \{1, \dots, N\}$ in $d = t N + \partial$:
* for $j < s - t - 1$ (0-indexed), $a_j = \delta$;
* for $j = s - t - 1$ (when $t < s$), $a_j = \partial$ if $\delta \le \partial$ and
  $a_j = \delta$ if $\partial < \delta$;
* for $j \ge s - t$, $a_j = N + 1$ (corresponding to the trivial factor $1$). -/
def lpCoordThreshold (N δ s t rem : ℕ) (j : Fin s) : ℕ :=
  if j.val < s - t - 1 then
    δ
  else if j.val = s - t - 1 ∧ t < s then
    if δ ≤ rem then rem else δ
  else
    N + 1

/-- Definitional expansion of `lpCoordThreshold`. -/
theorem lpCoordThreshold_def (N δ s t rem : ℕ) (j : Fin s) :
    lpCoordThreshold N δ s t rem j =
      if j.val < s - t - 1 then
        δ
      else if j.val = s - t - 1 ∧ t < s then
        if δ ≤ rem then rem else δ
      else
        N + 1 := by rfl

/-- Under $1 \le \delta \le N + 1$ and $1 \le \partial \le N + 1$, every coordinate threshold
`lpCoordThreshold N δ s t rem j` lies in $[1, N + 1]$. -/
theorem lpCoordThreshold_bounds {N δ s t rem : ℕ} (hδ1 : 1 ≤ δ) (hδN : δ ≤ N + 1)
    (hrem1 : 1 ≤ rem) (hremN : rem ≤ N + 1) (j : Fin s) :
    1 ≤ lpCoordThreshold N δ s t rem j ∧ lpCoordThreshold N δ s t rem j ≤ N + 1 := by
  rw [lpCoordThreshold_def]
  split_ifs <;> omega

/-- The Section VI auxiliary polynomial $f(\mathbf{x})$ on $\mathcal{I}_N^s$ from the proof of
Theorem 6, with `rem` denoting $\partial$:
$$f(\mathbf{x}) = \begin{cases}
\left(\prod_{j=1}^{s-t-1} q^{2r} \prod_{i=\delta}^N \left(1 - \frac{x_j}{i}\right)\right)
q^{2(r + \delta - \partial)} \prod_{i=\partial}^N \left(1 - \frac{x_{s-t}}{i}\right),
& \text{if } \partial \ge \delta,\\[4pt]
\prod_{j=1}^{s-t} q^{2r} \prod_{i=\delta}^N \left(1 - \frac{x_j}{i}\right),
& \text{if } \partial < \delta.
\end{cases}$$ -/
def lpSingletonPoly (q N δ s t rem : ℕ) (k : Fin s → Fin (N + 1)) : ℝ :=
  ∏ j : Fin s, lpFactor1D q N (lpCoordThreshold N δ s t rem j) (k j)

/-- Definitional expansion of `lpSingletonPoly`. -/
theorem lpSingletonPoly_def (q N δ s t rem : ℕ) (k : Fin s → Fin (N + 1)) :
    lpSingletonPoly q N δ s t rem k =
      ∏ j : Fin s, lpFactor1D q N (lpCoordThreshold N δ s t rem j) (k j) := by rfl

/-- Explicit closed-form formula for the multivariate Krawtchouk coefficients $f_{\boldsymbol{i}}$
of `lpSingletonPoly`:
$$f_{\boldsymbol{i}} = \prod_{j=1}^s
\frac{\binom{N - i_j}{a_j - 1}}{\binom{N}{a_j - 1}}.$$ -/
theorem krawtchoukCoeff_lpSingletonPoly {q N δ s t rem : ℕ} [NeZero q]
    (hδ1 : 1 ≤ δ) (hδN : δ ≤ N + 1) (hrem1 : 1 ≤ rem) (hremN : rem ≤ N + 1)
    (i : Fin s → Fin (N + 1)) :
    krawtchoukCoeff q (lpSingletonPoly q N δ s t rem) i =
      ∏ j : Fin s,
        (((N - (i j).val).choose (lpCoordThreshold N δ s t rem j - 1) : ℝ) /
          (N.choose (lpCoordThreshold N δ s t rem j - 1) : ℝ)) := by
  change krawtchoukCoeff q
    (fun k ↦ ∏ j : Fin s, lpFactor1D q N (lpCoordThreshold N δ s t rem j) (k j)) i = _
  rw [krawtchoukCoeff_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  obtain ⟨ha1, haN⟩ := lpCoordThreshold_bounds (s := s) (t := t) hδ1 hδN hrem1 hremN j
  exact sum_lpFactor1D_mul_krawtchouk1D N (lpCoordThreshold N δ s t rem j) ha1 haN (i j)

/-- **Krawtchouk nonnegativity** of `lpSingletonPoly` (Theorem 6 proof):
$f_{\boldsymbol{i}} \ge 0$ for all $\boldsymbol{i} \in \mathcal{I}_N^s$. -/
theorem krawtchoukCoeff_lpSingletonPoly_nonneg {q N δ s t rem : ℕ} [NeZero q]
    (hδ1 : 1 ≤ δ) (hδN : δ ≤ N + 1) (hrem1 : 1 ≤ rem) (hremN : rem ≤ N + 1)
    (i : Fin s → Fin (N + 1)) :
    0 ≤ krawtchoukCoeff q (lpSingletonPoly q N δ s t rem) i := by
  rw [krawtchoukCoeff_lpSingletonPoly hδ1 hδN hrem1 hremN]
  exact prod_nonneg fun j _ ↦ by positivity

/-- **Krawtchouk normalization** at $\mathbf{0}$ of `lpSingletonPoly`:
$f_{\mathbf{0}} = 1$ (and in particular $f_{\mathbf{0}} > 0$). -/
theorem krawtchoukCoeff_lpSingletonPoly_zero {q N δ s t rem : ℕ} [NeZero q]
    (hδ1 : 1 ≤ δ) (hδN : δ ≤ N + 1) (hrem1 : 1 ≤ rem) (hremN : rem ≤ N + 1) :
    krawtchoukCoeff q (lpSingletonPoly q N δ s t rem) 0 = 1 := by
  rw [krawtchoukCoeff_lpSingletonPoly hδ1 hδN hrem1 hremN]
  refine prod_eq_one fun j _ ↦ ?_
  obtain ⟨ha1, haN⟩ := lpCoordThreshold_bounds (s := s) (t := t) hδ1 hδN hrem1 hremN j
  have hch : (N.choose (lpCoordThreshold N δ s t rem j - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  change ((N - 0).choose (lpCoordThreshold N δ s t rem j - 1) : ℝ) /
    (N.choose (lpCoordThreshold N δ s t rem j - 1) : ℝ) = 1
  rw [Nat.sub_zero, div_self hch]

/-- **Vanishing on uncorrectable patterns** (Theorem 6 proof):
for $d = t N + \partial$ with $1 \le \partial \le N$ and $1 \le \delta$,
$f(\boldsymbol{i}) = 0$ for every $\boldsymbol{i} \in \mathcal{T}_{d,\delta}^{\mathrm{c}}$. -/
theorem lpSingletonPoly_eq_zero_of_mem_uncorrectablePatterns {q N δ s t rem : ℕ}
    (hδ1 : 1 ≤ δ) (hrem1 : 1 ≤ rem)
    {i : Fin s → Fin (N + 1)} (hi : i ∈ uncorrectablePatterns s N (t * N + rem) δ) :
    lpSingletonPoly q N δ s t rem i = 0 := by
  have hd1 : 1 ≤ t * N + rem := by omega
  rw [mem_uncorrectablePatterns_iff hd1 hδ1] at hi
  by_contra hne0
  rw [lpSingletonPoly_def] at hne0
  have hne := prod_ne_zero_iff.mp hne0
  have hsmall (j : Fin s) (hj : j.val < s - t - 1) : (i j).val < δ := by
    by_contra hge
    have h0 : lpFactor1D q N (lpCoordThreshold N δ s t rem j) (i j) = 0 := by
      rw [lpCoordThreshold_def]
      simp only [hj, ↓reduceIte]
      exact lpFactor1D_eq_zero_of_le hδ1 (not_lt.mp hge)
    exact hne j (mem_univ j) h0
  by_cases hts : t < s
  · have hmid :
        (i ⟨s - t - 1, by omega⟩).val < (if δ ≤ rem then rem else δ) := by
      by_contra hge
      let j₀ : Fin s := ⟨s - t - 1, by omega⟩
      have hthresh : lpCoordThreshold N δ s t rem j₀ = if δ ≤ rem then rem else δ := by
        rw [lpCoordThreshold_def]
        simp [j₀, hts]
      have h0 : lpFactor1D q N (lpCoordThreshold N δ s t rem j₀) (i j₀) = 0 := by
        rw [hthresh]
        split_ifs at hge ⊢
        · exact lpFactor1D_eq_zero_of_le hrem1 (not_lt.mp hge)
        · exact lpFactor1D_eq_zero_of_le hδ1 (not_lt.mp hge)
      exact hne j₀ (mem_univ j₀) h0
    let W : Finset (Fin s) := univ.filter (fun j : Fin s ↦ s - t - 1 ≤ j.val)
    have hsub : univ.filter (fun j : Fin s ↦ δ ≤ (i j).val) ⊆ W := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [W, mem_filter, mem_univ, true_and]
      by_contra hlt
      exact absurd (hsmall j (not_le.mp hlt)) (not_lt.mpr hj)
    have hsum_le :
        (∑ j ∈ univ.filter (fun j : Fin s ↦ δ ≤ (i j).val), (i j).val) ≤
          ∑ j ∈ W, (if δ ≤ (i j).val then (i j).val else 0) := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact ⟨hsub (mem_filter.mpr ⟨mem_univ j, hj⟩), hj⟩
    let j₀ : Fin s := ⟨s - t - 1, by omega⟩
    have hj₀W : j₀ ∈ W := mem_filter.mpr ⟨mem_univ j₀, le_rfl⟩
    rw [← add_sum_erase W _ hj₀W] at hsum_le
    have htail_card : (W.erase j₀).card = t := by
      have hWeq : W.erase j₀ = univ.filter (fun j : Fin s ↦ s - t ≤ j.val) := by
        ext j
        simp only [W, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
        change (j.val ≠ s - t - 1 ∧ s - t - 1 ≤ j.val) ↔ s - t ≤ j.val
        omega
      rw [hWeq]
      have hbij : (univ.filter (fun j : Fin s ↦ s - t ≤ j.val)).card =
          (Ico (s - t) s).card := by
        refine card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        · simp only [mem_filter, mem_univ, true_and] at hj
          exact mem_Ico.mpr ⟨hj, j.isLt⟩
        · simp only [mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, mem_filter.mpr ⟨mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
      omega
    have htail_bound :
        (∑ j ∈ W.erase j₀, (if δ ≤ (i j).val then (i j).val else 0)) ≤ t * N := by
      calc (∑ j ∈ W.erase j₀, (if δ ≤ (i j).val then (i j).val else 0))
          ≤ ∑ _j ∈ W.erase j₀, N := sum_le_sum fun j _ ↦ by
            split_ifs
            · exact Fin.is_le (i j)
            · exact Nat.zero_le N
        _ = (W.erase j₀).card * N := by rw [sum_const, smul_eq_mul]
        _ = t * N := by rw [htail_card]
    have hj₀_bound : (if δ ≤ (i j₀).val then (i j₀).val else 0) < rem := by
      by_cases hδrem : δ ≤ rem
      · simp only [hδrem, ↓reduceIte] at hmid
        split_ifs
        · exact hmid
        · omega
      · simp only [hδrem, ↓reduceIte] at hmid
        have hnot : ¬ (δ ≤ (i j₀).val) := not_le.mpr hmid
        simp only [hnot, ↓reduceIte]
        omega
    omega
  · have hW : univ.filter (fun j : Fin s ↦ δ ≤ (i j).val) ⊆ univ := subset_univ _
    have hsum_le :
        (∑ j ∈ univ.filter (fun j : Fin s ↦ δ ≤ (i j).val), (i j).val) ≤ s * N := by
      calc (∑ j ∈ univ.filter (fun j : Fin s ↦ δ ≤ (i j).val), (i j).val)
          ≤ ∑ j : Fin s, (i j).val := sum_le_sum_of_subset hW
        _ ≤ ∑ _j : Fin s, N := sum_le_sum fun j _ ↦ Fin.is_le (i j)
        _ = s * N := by simp
    have hst : s ≤ t := not_lt.mp hts
    have hmul : s * N ≤ t * N := Nat.mul_le_mul_right N hst
    omega

/-- Evaluation of `lpSingletonPoly` at $\mathbf{0}$ when $t < s$ and $N = r + \delta - 1$:
* if $\delta \le \partial$ (with $\partial \le N$),
  $f(\mathbf{0}) = q^{2r(s - t) - 2(\partial - \delta)}$;
* if $\partial < \delta$ (with $\delta \le N$),
  $f(\mathbf{0}) = q^{2r(s - t)}$. -/
theorem lpSingletonPoly_zero_eval (q r δ s t rem : ℕ) (hr : 1 ≤ r) (hδ : 1 ≤ δ)
    (hremN : rem ≤ r + δ - 1) (hts : t < s) :
    lpSingletonPoly q (r + δ - 1) δ s t rem 0 =
      if δ ≤ rem then
        (q : ℝ) ^ (2 * (r * (s - t) - (rem - δ)))
      else
        (q : ℝ) ^ (2 * (r * (s - t))) := by
  set N := r + δ - 1
  rw [lpSingletonPoly_def]
  simp only [Pi.zero_apply, lpFactor1D_zero, prod_pow_eq_pow_sum, ← mul_sum]
  have hsum :
      (∑ j : Fin s, (N + 1 - lpCoordThreshold N δ s t rem j)) =
        if δ ≤ rem then r * (s - t) - (rem - δ) else r * (s - t) := by
    have hterm (j : Fin s) :
        N + 1 - lpCoordThreshold N δ s t rem j =
          if j.val < s - t - 1 then r
          else if j.val = s - t - 1 then (if δ ≤ rem then r + δ - rem else r)
          else 0 := by
      rw [lpCoordThreshold_def]
      by_cases h1 : j.val < s - t - 1
      · simp [h1]; omega
      · by_cases h2 : j.val = s - t - 1
        · simp only [h2, hts, and_self, ↓reduceIte]
          split_ifs <;> omega
        · simp [h1, h2]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      if j < s - t - 1 then r
      else if j = s - t - 1 then (if δ ≤ rem then r + δ - rem else r)
      else 0)]
    have hsplit1 : range s = Ico 0 (s - t - 1) ∪ Ico (s - t - 1) s := by
      rw [Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega), Nat.Ico_zero_eq_range]
    rw [hsplit1, sum_union (Ico_disjoint_Ico_consecutive 0 (s - t - 1) s)]
    have h1 : (∑ x ∈ Ico 0 (s - t - 1),
        (if x < s - t - 1 then r
         else if x = s - t - 1 then (if δ ≤ rem then r + δ - rem else r)
         else 0)) = (s - t - 1) * r := by
      have hcongr :
          (∑ x ∈ Ico 0 (s - t - 1),
            (if x < s - t - 1 then r
             else if x = s - t - 1 then (if δ ≤ rem then r + δ - rem else r)
             else 0)) = ∑ _x ∈ Ico 0 (s - t - 1), r :=
        sum_congr rfl fun x hx ↦ by
          have hx' := (mem_Ico.mp hx).2
          simp [hx']
      rw [hcongr, sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
    have h2 : (∑ x ∈ Ico (s - t - 1) s,
        (if x < s - t - 1 then r
         else if x = s - t - 1 then (if δ ≤ rem then r + δ - rem else r)
         else 0)) = if δ ≤ rem then r + δ - rem else r := by
      have hIco : Ico (s - t - 1) s = insert (s - t - 1) (Ico (s - t - 1 + 1) s) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      have hnotmem : s - t - 1 ∉ Ico (s - t - 1 + 1) s := by simp
      rw [hIco, sum_insert hnotmem]
      have hzero : (∑ x ∈ Ico (s - t - 1 + 1) s,
          (if x < s - t - 1 then r
           else if x = s - t - 1 then (if δ ≤ rem then r + δ - rem else r)
           else 0)) = 0 := by
        refine sum_eq_zero fun x hx ↦ ?_
        have hx' := (mem_Ico.mp hx).1
        have hlt : ¬ (x < s - t - 1) := by omega
        have hne : x ≠ s - t - 1 := by omega
        simp [hlt, hne]
      rw [hzero, add_zero]
      simp
    rw [h1, h2]
    have hmul : (s - t - 1) * r + r = r * (s - t) := by
      calc (s - t - 1) * r + r = (s - t - 1 + 1) * r := by ring
        _ = (s - t) * r := by rw [Nat.sub_add_cancel (by omega)]
        _ = r * (s - t) := mul_comm _ _
    split_ifs with hδrem
    · calc (s - t - 1) * r + (r + δ - rem)
          = (s - t - 1) * r + r - (rem - δ) := by omega
        _ = r * (s - t) - (rem - δ) := by rw [hmul]
    · exact hmul
  rw [hsum]
  split_ifs <;> rfl

/-! ### 2. Section V and Section VI bound comparison inequalities -/

/-- The LP Singleton-like exponent from Theorem 6:
$$\begin{cases}
r(s - 2t) - s(\delta - 1) + 2(\delta - \partial), & \text{if } \partial \ge \delta,\\
r(s - 2t) - s(\delta - 1), & \text{if } \partial < \delta.
\end{cases}$$ -/
def lpSingletonExponent (r δ s t rem : ℝ) : ℝ :=
  if δ ≤ rem then
    r * (s - 2 * t) - s * (δ - 1) + 2 * (δ - rem)
  else
    r * (s - 2 * t) - s * (δ - 1)

/-- Definitional expansion of `lpSingletonExponent`. -/
theorem lpSingletonExponent_def (r δ s t rem : ℝ) :
    lpSingletonExponent r δ s t rem =
      if δ ≤ rem then
        r * (s - 2 * t) - s * (δ - 1) + 2 * (δ - rem)
      else
        r * (s - 2 * t) - s * (δ - 1) := by rfl

/-- The relaxed pure disjoint Singleton-like bound right-hand side from Section VI:
$$r(s - 2t) - s(\delta - 1) + 2(\delta - \partial) +
\frac{2(\partial - 1)(\delta - 1)}{N}.$$ -/
def relaxedPureSingletonRHS (r δ s t rem : ℝ) : ℝ :=
  r * (s - 2 * t) - s * (δ - 1) + 2 * (δ - rem) +
    2 * (rem - 1) * (δ - 1) / (r + δ - 1)

/-- Definitional expansion of `relaxedPureSingletonRHS`. -/
theorem relaxedPureSingletonRHS_def (r δ s t rem : ℝ) :
    relaxedPureSingletonRHS r δ s t rem =
      r * (s - 2 * t) - s * (δ - 1) + 2 * (δ - rem) +
        2 * (rem - 1) * (δ - 1) / (r + δ - 1) := by rfl

/-- The relaxed pure stabilizer Singleton-like bound right-hand side from Section VI:
$$r(s - 2t) - s(\delta - 1) + \frac{2r(\delta - \partial)}{N}.$$ -/
def relaxedPureStabilizerRHS (r δ s t rem : ℝ) : ℝ :=
  r * (s - 2 * t) - s * (δ - 1) + 2 * r * (δ - rem) / (r + δ - 1)

/-- Definitional expansion of `relaxedPureStabilizerRHS`. -/
theorem relaxedPureStabilizerRHS_def (r δ s t rem : ℝ) :
    relaxedPureStabilizerRHS r δ s t rem =
      r * (s - 2 * t) - s * (δ - 1) + 2 * r * (δ - rem) / (r + δ - 1) := by rfl

/-- The relaxed general disjoint Singleton-like bound right-hand side from Section VI:
$$r(s - 2t) - s(\delta - 1) + 2(\delta - \partial) +
2\left(\frac{t(\delta - 1) + (\partial - 1)}{r}\right)(\delta - 1).$$ -/
def relaxedDisjointSingletonRHS (r δ s t rem : ℝ) : ℝ :=
  r * (s - 2 * t) - s * (δ - 1) + 2 * (δ - rem) +
    2 * ((t * (δ - 1) + (rem - 1)) / r) * (δ - 1)

/-- Definitional expansion of `relaxedDisjointSingletonRHS`. -/
theorem relaxedDisjointSingletonRHS_def (r δ s t rem : ℝ) :
    relaxedDisjointSingletonRHS r δ s t rem =
      r * (s - 2 * t) - s * (δ - 1) + 2 * (δ - rem) +
        2 * ((t * (δ - 1) + (rem - 1)) / r) * (δ - 1) := by rfl

/-- Section V comparison: for $n = s N$ with $N = r + \delta - 1$, $r \ge 1$, and $\delta \ge 1$,
the pure disjoint Singleton-like bound exponent
$n - 2(d - 1) - 2\lfloor \frac{n - (d - 1)}{N} \rfloor (\delta - 1)$ of Theorem 4 is at most the
general disjoint qLRC bound exponent
$n - 2(d - 1) - 2(\frac{n}{N} - \lceil \frac{d - 1}{r} \rceil)(\delta - 1)$. -/
theorem pure_singleton_exponent_le_disjoint_singleton_exponent
    (r δ s d : ℕ) (hr : 1 ≤ r) (hδ : 1 ≤ δ) :
    let N := r + δ - 1
    let n := s * N
    (n : ℤ) - 2 * ((d : ℤ) - 1) - 2 * (((n - (d - 1)) / N : ℕ) : ℤ) * ((δ : ℤ) - 1) ≤
      (n : ℤ) - 2 * ((d : ℤ) - 1) -
        2 * ((s : ℤ) - (((d - 1 + r - 1) / r : ℕ) : ℤ)) * ((δ : ℤ) - 1) := by
  intro N n
  have hNpos : 0 < N := by omega
  have hrN : r ≤ N := by omega
  have hceil_mul (M : ℕ) (hM : 0 < M) : d - 1 ≤ ((d - 1 + M - 1) / M) * M := by
    have hmod := Nat.div_add_mod (d - 1 + M - 1) M
    have hlt : (d - 1 + M - 1) % M < M := Nat.mod_lt _ hM
    rw [mul_comm]
    omega
  have hceil_le : (d - 1 + N - 1) / N ≤ (d - 1 + r - 1) / r := by
    set q := (d - 1 + r - 1) / r
    have h1 : d - 1 ≤ q * r := hceil_mul r hr
    have h2 : q * r ≤ q * N := Nat.mul_le_mul_left q hrN
    have hlt : d - 1 + N - 1 < (q + 1) * N := by
      calc d - 1 + N - 1 ≤ q * N + N - 1 := by omega
        _ < q * N + N := by omega
        _ = (q + 1) * N := by ring
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hNpos).mpr hlt)
  have hfloor : s - (d - 1 + N - 1) / N ≤ (n - (d - 1)) / N := by
    by_cases hle : s ≤ (d - 1 + N - 1) / N
    · simp [Nat.sub_eq_zero_of_le hle]
    · push Not at hle
      rw [Nat.le_div_iff_mul_le hNpos]
      have h1 : d - 1 ≤ ((d - 1 + N - 1) / N) * N := hceil_mul N hNpos
      calc (s - (d - 1 + N - 1) / N) * N
          = s * N - ((d - 1 + N - 1) / N) * N := Nat.sub_mul s _ N
        _ ≤ n - (d - 1) := Nat.sub_le_sub_left h1 n
  have hZ : (s : ℤ) - (((d - 1 + r - 1) / r : ℕ) : ℤ) ≤ (((n - (d - 1)) / N : ℕ) : ℤ) := by
    have h1 : (s : ℤ) - (((d - 1 + N - 1) / N : ℕ) : ℤ) ≤
        (((s - (d - 1 + N - 1) / N : ℕ) : ℤ)) := by omega
    have h2 : (((s - (d - 1 + N - 1) / N : ℕ) : ℤ)) ≤ (((n - (d - 1)) / N : ℕ) : ℤ) := by
      exact_mod_cast hfloor
    have h3 : (((d - 1 + N - 1) / N : ℕ) : ℤ) ≤ (((d - 1 + r - 1) / r : ℕ) : ℤ) := by
      exact_mod_cast hceil_le
    linarith
  have hδZ : (0 : ℤ) ≤ (δ : ℤ) - 1 := by omega
  nlinarith

/-- Section V comparison for $\delta = 2$ ($N = r + 1$): for all integers $n, k, d$ and any
$r \ge 1$, the Singleton-like bound of Theorem 4
$$k \le n - 2(d - 1) - 2\left\lfloor \frac{n - (d - 1)}{r + 1} \right\rfloor$$
is equivalent to the pure stabilizer $(r, 2)$-qLRC bound
$$2d \le n - k - 2\left(\left\lceil \frac{n + k}{2r} \right\rceil - 1\right) + 2.$$ -/
theorem pure_singleton_eq_pure_stabilizer_of_delta_two
    (n k d : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    k ≤ n - 2 * (d - 1) - 2 * ⌊((n - (d - 1) : ℤ) : ℝ) / ((r : ℝ) + 1)⌋ ↔
      2 * d ≤ n - k - 2 * (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ - 1) + 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  set m : ℤ := ⌈((n + k : ℤ) : ℝ) / 2⌉
  set x : ℤ := n - (d - 1)
  have hceil_eq : ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ = ⌈(m : ℝ) / (r : ℝ)⌉ := by
    apply le_antisymm
    · rw [Int.ceil_le, div_le_iff₀ (by positivity)]
      have hm : ((n + k : ℤ) : ℝ) / 2 ≤ (m : ℝ) := Int.le_ceil _
      have hmr : (m : ℝ) / (r : ℝ) ≤ (⌈(m : ℝ) / (r : ℝ)⌉ : ℝ) := Int.le_ceil _
      have hmr' : (m : ℝ) ≤ (⌈(m : ℝ) / (r : ℝ)⌉ : ℝ) * (r : ℝ) :=
        (div_le_iff₀ hrpos).mp hmr
      nlinarith
    · rw [Int.ceil_le, div_le_iff₀ hrpos]
      have hle : ((n + k : ℤ) : ℝ) / (2 * (r : ℝ)) ≤
          (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ : ℝ) := Int.le_ceil _
      have hle' : ((n + k : ℤ) : ℝ) / 2 ≤
          ((⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ * (r : ℤ) : ℤ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)] at hle
        push_cast at hle ⊢
        linarith
      have hmle : m ≤ ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ * (r : ℤ) :=
        Int.ceil_le.mpr hle'
      exact_mod_cast hmle
  have htwo_le (A : ℤ) : 2 * A ≤ n - k ↔ A ≤ n - m := by
    have hm1 : ((n + k : ℤ) : ℝ) / 2 ≤ (m : ℝ) := Int.le_ceil _
    have hm2 : (m : ℝ) < ((n + k : ℤ) : ℝ) / 2 + 1 := Int.ceil_lt_add_one _
    have h1 : n + k ≤ 2 * m := by
      have : ((n + k : ℤ) : ℝ) ≤ ((2 * m : ℤ) : ℝ) := by push_cast at hm1 ⊢; linarith
      exact_mod_cast this
    have h2 : 2 * m < n + k + 2 := by
      have : ((2 * m : ℤ) : ℝ) < ((n + k + 2 : ℤ) : ℝ) := by push_cast at hm2 ⊢; linarith
      exact_mod_cast this
    omega
  have hL :
      (k ≤ n - 2 * (d - 1) - 2 * ⌊(x : ℝ) / ((r : ℝ) + 1)⌋) ↔
        m ≤ x - ⌊(x : ℝ) / ((r : ℝ) + 1)⌋ := by
    have hrew :
        (k ≤ n - 2 * (d - 1) - 2 * ⌊(x : ℝ) / ((r : ℝ) + 1)⌋) ↔
          2 * ((d - 1) + ⌊(x : ℝ) / ((r : ℝ) + 1)⌋) ≤ n - k := by omega
    rw [hrew, htwo_le]
    omega
  have hR :
      (2 * d ≤ n - k - 2 * (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ - 1) + 2) ↔
        m + ⌈(m : ℝ) / (r : ℝ)⌉ - 1 ≤ x := by
    rw [hceil_eq]
    have hrew :
        (2 * d ≤ n - k - 2 * (⌈(m : ℝ) / (r : ℝ)⌉ - 1) + 2) ↔
          2 * ((d - 1) + ⌈(m : ℝ) / (r : ℝ)⌉ - 1) ≤ n - k := by omega
    rw [hrew, htwo_le]
    omega
  rw [hL, hR]
  set q : ℤ := ⌊(x : ℝ) / ((r : ℝ) + 1)⌋
  set a : ℤ := x - q * ((r : ℤ) + 1)
  have hq1 : (q : ℝ) ≤ (x : ℝ) / ((r : ℝ) + 1) := Int.floor_le _
  have hq2 : (x : ℝ) / ((r : ℝ) + 1) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have ha0 : 0 ≤ a := by
    have : ((q * ((r : ℤ) + 1) : ℤ) : ℝ) ≤ (x : ℝ) := by
      rw [le_div_iff₀ hr1pos] at hq1
      push_cast
      linarith
    have hx : q * ((r : ℤ) + 1) ≤ x := by exact_mod_cast this
    omega
  have har : a ≤ (r : ℤ) := by
    have : (x : ℝ) < (((q + 1) * ((r : ℤ) + 1) : ℤ) : ℝ) := by
      rw [div_lt_iff₀ hr1pos] at hq2
      push_cast
      linarith
    have hx : x < (q + 1) * ((r : ℤ) + 1) := by exact_mod_cast this
    nlinarith
  have hx_eq : x = q * (r : ℤ) + q + a := by
    dsimp [a]
    ring
  constructor
  · intro hmle
    have hmle' : m ≤ q * (r : ℤ) + a := by omega
    by_cases ha_zero : a = 0
    · have hceil_le : ⌈(m : ℝ) / (r : ℝ)⌉ ≤ q := by
        rw [Int.ceil_le, div_le_iff₀ hrpos]
        have : m ≤ q * (r : ℤ) := by omega
        exact_mod_cast this
      omega
    · have hceil_le : ⌈(m : ℝ) / (r : ℝ)⌉ ≤ q + 1 := by
        rw [Int.ceil_le, div_le_iff₀ hrpos]
        have : m ≤ (q + 1) * (r : ℤ) := by nlinarith
        exact_mod_cast this
      omega
  · intro hle
    by_contra hgt
    have hm_ge : q * (r : ℤ) + a + 1 ≤ m := by omega
    have hq_lt : q < ⌈(m : ℝ) / (r : ℝ)⌉ := by
      rw [Int.lt_ceil, lt_div_iff₀ hrpos]
      have : q * (r : ℤ) < m := by omega
      exact_mod_cast this
    omega

/-- Section V classical dual-containing $(r, \delta)$-LRC dimension correspondence:
for $m = (d - 1) + f(\delta - 1)$ and $k' = (n + k) / 2$, the classical dimension bound
$k' \le n - m$ is equivalent to the quantum dimension bound
$k \le n - 2(d - 1) - 2 f(\delta - 1)$. -/
theorem dual_containing_classical_lrc_bound_iff (n k d δ f : ℝ) :
    (n + k) / 2 ≤ n - ((d - 1) + f * (δ - 1)) ↔
      k ≤ n - 2 * (d - 1) - 2 * f * (δ - 1) := by
  constructor <;> intro h <;> linarith

/-- Section VI comparison: in the regime $\partial \ge \delta$ (with
$r \ge 1, \delta \ge 1, t \ge 0$), the LP bound of Theorem 6 improves on
all three relaxed bounds (`\label{eq:first}`, and `\label{eq:second}`). -/
theorem lpSingletonExponent_le_relaxed_of_le {r δ s t rem : ℝ}
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (ht : 0 ≤ t) (hδrem : δ ≤ rem) :
    lpSingletonExponent r δ s t rem ≤ relaxedPureSingletonRHS r δ s t rem ∧
      lpSingletonExponent r δ s t rem ≤ relaxedPureStabilizerRHS r δ s t rem ∧
      lpSingletonExponent r δ s t rem ≤ relaxedDisjointSingletonRHS r δ s t rem := by
  rw [lpSingletonExponent_def, relaxedPureSingletonRHS_def, relaxedPureStabilizerRHS_def,
    relaxedDisjointSingletonRHS_def]
  simp only [hδrem, ↓reduceIte]
  have hN : 0 < r + δ - 1 := by linarith
  have hrem1 : 0 ≤ rem - 1 := by linarith
  have hδ1 : 0 ≤ δ - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ 2 * (rem - 1) * (δ - 1) / (r + δ - 1) := by positivity
    linarith
  · have hdiff :
        r * (s - 2 * t) - s * (δ - 1) + 2 * r * (δ - rem) / (r + δ - 1) -
          (r * (s - 2 * t) - s * (δ - 1) + 2 * (δ - rem)) =
        2 * (rem - δ) * (δ - 1) / (r + δ - 1) := by
      field_simp
      ring
    have hnonneg : 0 ≤ 2 * (rem - δ) * (δ - 1) / (r + δ - 1) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hδ1) hN.le
    linarith
  · have : 0 ≤ 2 * ((t * (δ - 1) + (rem - 1)) / r) * (δ - 1) := by positivity
    linarith

/-- Section VI comparison: in the regime $\partial < \delta$ (with
$r \ge 1, \partial \ge 1, t \ge 0$), the LP bound of Theorem 6
is strictly stronger than all three relaxed bounds (`\label{eq:first}`, and
`\label{eq:second}`). -/
theorem lpSingletonExponent_lt_relaxed_of_lt {r δ s t rem : ℝ}
    (hr : 1 ≤ r) (hrem1 : 1 ≤ rem) (ht : 0 ≤ t) (hremδ : rem < δ) :
    lpSingletonExponent r δ s t rem < relaxedPureSingletonRHS r δ s t rem ∧
      lpSingletonExponent r δ s t rem < relaxedPureStabilizerRHS r δ s t rem ∧
      lpSingletonExponent r δ s t rem < relaxedDisjointSingletonRHS r δ s t rem := by
  rw [lpSingletonExponent_def, relaxedPureSingletonRHS_def, relaxedPureStabilizerRHS_def,
    relaxedDisjointSingletonRHS_def]
  simp only [not_le.mpr hremδ, ↓reduceIte]
  have hN : 0 < r + δ - 1 := by linarith
  have hrem0 : 0 ≤ rem - 1 := by linarith
  have hδ1 : 0 < δ - 1 := by linarith
  have hδrem : 0 < δ - rem := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 0 ≤ 2 * (rem - 1) * (δ - 1) / (r + δ - 1) := by positivity
    linarith
  · have h2 : 0 < 2 * r * (δ - rem) / (r + δ - 1) := by positivity
    linarith
  · have h3 : 0 ≤ 2 * ((t * (δ - 1) + (rem - 1)) / r) * (δ - 1) := by positivity
    linarith

/-- Section VI Remark comparison: for $n = s N$ with $N = r + \delta - 1$ and $d = t N + \partial$
with $1 \le \partial \le N$ and $t < s$, the integer LP Singleton-like exponent of Theorem 6 is
always at most the integer pure disjoint Singleton-like exponent of
Theorem 4. -/
theorem lp_singleton_exponent_le_pure_disjoint_singleton_exponent
    (s r δ t rem : ℕ) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem)
    (hremN : rem ≤ r + δ - 1) (hts : t < s) :
    (if δ ≤ rem then
      (r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1) + 2 * ((δ : ℤ) - (rem : ℤ))
     else
      (r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1)) ≤
      ((s * (r + δ - 1) : ℕ) : ℤ) - 2 * (((t * (r + δ - 1) + rem : ℕ) : ℤ) - 1) -
        2 * (((s * (r + δ - 1) - (t * (r + δ - 1) + rem - 1)) / (r + δ - 1) : ℕ) : ℤ) *
          ((δ : ℤ) - 1) := by
  set N := r + δ - 1
  have hNpos : 0 < N := by omega
  have hNZ : (N : ℤ) = (r : ℤ) + (δ : ℤ) - 1 := by omega
  by_cases hrem_eq : rem = 1
  · subst hrem_eq
    have hdiv : (s * N - (t * N + 1 - 1)) / N = s - t := by
      have hsub : s * N - (t * N + 1 - 1) = (s - t) * N := by
        rw [Nat.add_sub_cancel, Nat.sub_mul]
      rw [hsub, Nat.mul_div_cancel _ hNpos]
    rw [hdiv]
    have hstZ : ((s - t : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) := by omega
    have hrhs :
        ((s * N : ℕ) : ℤ) - 2 * (((t * N + 1 : ℕ) : ℤ) - 1) -
          2 * ((s - t : ℕ) : ℤ) * ((δ : ℤ) - 1) =
          (r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1) := by
      push_cast
      rw [hstZ, hNZ]
      ring
    rw [hrhs]
    split_ifs with hδ1
    · have : (δ : ℤ) = 1 := by omega
      push_cast
      linarith
    · exact le_rfl
  · have hrem2 : 2 ≤ rem := by omega
    have hdiv : (s * N - (t * N + rem - 1)) / N = s - t - 1 := by
      have hsub : s * N - (t * N + rem - 1) = N * (s - t - 1) + (N + 1 - rem) := by
        have hmul_eq : (t + 1) * N = t * N + N := by ring
        have h2 : N * (s - t - 1) + (t + 1) * N = s * N := by
          rw [mul_comm N (s - t - 1), ← Nat.add_mul, show s - t - 1 + (t + 1) = s by omega]
        omega
      rw [hsub, Nat.mul_add_div hNpos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv]
    have hstZ : ((s - t - 1 : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) - 1 := by omega
    have hrhs :
        ((s * N : ℕ) : ℤ) - 2 * (((t * N + rem : ℕ) : ℤ) - 1) -
          2 * ((s - t - 1 : ℕ) : ℤ) * ((δ : ℤ) - 1) =
          (r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1) +
            2 * ((δ : ℤ) - (rem : ℤ)) := by
      push_cast
      rw [hstZ, hNZ]
      ring
    rw [hrhs]
    split_ifs with hδrem
    · exact le_rfl
    · omega

/-- Section VI Remark comparison: for $n = s N$ ($N = r + \delta - 1$, $r \ge 1$, $\delta \ge 1$)
and $d = t N + \partial$ ($1 \le \partial \le N$), an integer $k \in \mathbb{Z}$ satisfies the LP
Singleton-like bound of Theorem 6 iff it satisfies the pure stabilizer
$(r, \delta)$-qLRC bound:
$$2d \le n - k - 2\left(\left\lceil \frac{n + k}{2r} \right\rceil - 1\right)(\delta - 1) + 2.$$ -/
theorem lp_singleton_exponent_iff_pure_stabilizer
    (s r δ t rem : ℕ) (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem)
    (hremN : rem ≤ r + δ - 1) (k : ℤ) :
    let N := r + δ - 1
    let n : ℤ := (s * N : ℕ)
    let d : ℤ := (t * N + rem : ℕ)
    (k : ℝ) ≤ lpSingletonExponent (r : ℝ) (δ : ℝ) (s : ℝ) (t : ℝ) (rem : ℝ) ↔
      2 * d ≤ n - k - 2 * (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ - 1) * ((δ : ℤ) - 1) + 2 := by
  intro N n d
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h2rpos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hδ1 : (0 : ℤ) ≤ (δ : ℤ) - 1 := by omega
  have hN_cast : (N : ℤ) = (r : ℤ) + (δ : ℤ) - 1 := by omega
  have hn_cast : n = (s : ℤ) * ((r : ℤ) + (δ : ℤ) - 1) := by
    dsimp [n]; rw [hN_cast]
  have hd_cast : d = (t : ℤ) * ((r : ℤ) + (δ : ℤ) - 1) + (rem : ℤ) := by
    dsimp [d]; rw [hN_cast]
  rw [lpSingletonExponent_def]
  have hiff : ((δ : ℝ) ≤ (rem : ℝ)) ↔ δ ≤ rem := Nat.cast_le
  by_cases hδrem : δ ≤ rem
  · simp only [hiff.mpr hδrem, ↓reduceIte]
    set k₀ : ℤ := (r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) -
      (s : ℤ) * ((δ : ℤ) - 1) + 2 * ((δ : ℤ) - (rem : ℤ))
    have hcast :
        (r : ℝ) * ((s : ℝ) - 2 * (t : ℝ)) -
            (s : ℝ) * ((δ : ℝ) - 1) + 2 * ((δ : ℝ) - (rem : ℝ)) = (k₀ : ℝ) := by
      dsimp [k₀]; push_cast; ring
    rw [hcast, Int.cast_le]
    have hnk₀ : n + k₀ = 2 * (r : ℤ) * ((s : ℤ) - (t : ℤ)) - 2 * ((rem : ℤ) - (δ : ℤ)) := by
      rw [hn_cast]; dsimp [k₀]; ring
    have hid : n - k₀ - 2 * ((s : ℤ) - (t : ℤ) - 1) * ((δ : ℤ) - 1) + 2 = 2 * d := by
      rw [hn_cast, hd_cast]; dsimp [k₀]; ring
    constructor
    · intro hk
      have hceil : ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ ≤ (s : ℤ) - (t : ℤ) := by
        rw [Int.ceil_le, div_le_iff₀ h2rpos]
        have hnk : n + k ≤ ((s : ℤ) - (t : ℤ)) * (2 * (r : ℤ)) := by nlinarith
        exact_mod_cast hnk
      have hmul : (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ - 1) * ((δ : ℤ) - 1) ≤
          ((s : ℤ) - (t : ℤ) - 1) * ((δ : ℤ) - 1) :=
        mul_le_mul_of_nonneg_right (by omega) hδ1
      linarith
    · intro hstab
      by_contra hgt
      have hk1 : k₀ + 1 ≤ k := by omega
      have hceil : (s : ℤ) - (t : ℤ) ≤ ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ := by
        have hlt_ceil : (s : ℤ) - (t : ℤ) - 1 < ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ := by
          rw [Int.lt_ceil, lt_div_iff₀ h2rpos]
          have hrem_le : (rem : ℤ) - (δ : ℤ) ≤ (r : ℤ) - 1 := by omega
          have hnk : (((s : ℤ) - (t : ℤ) - 1) * (2 * (r : ℤ))) < n + k := by nlinarith
          exact_mod_cast hnk
        omega
      have hmul : ((s : ℤ) - (t : ℤ) - 1) * ((δ : ℤ) - 1) ≤
          (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ - 1) * ((δ : ℤ) - 1) :=
        mul_le_mul_of_nonneg_right (by omega) hδ1
      linarith
  · simp only [mt hiff.mp hδrem, ↓reduceIte]
    set k₀ : ℤ := (r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1)
    have hcast :
        (r : ℝ) * ((s : ℝ) - 2 * (t : ℝ)) - (s : ℝ) * ((δ : ℝ) - 1) = (k₀ : ℝ) := by
      dsimp [k₀]; push_cast; ring
    rw [hcast, Int.cast_le]
    have hnk₀ : n + k₀ = 2 * (r : ℤ) * ((s : ℤ) - (t : ℤ)) := by
      rw [hn_cast]; dsimp [k₀]; ring
    have hid : n - k₀ - 2 * ((s : ℤ) - (t : ℤ) - 1) * ((δ : ℤ) - 1) + 2 =
        2 * d + 2 * ((δ : ℤ) - (rem : ℤ)) := by
      rw [hn_cast, hd_cast]; dsimp [k₀]; ring
    constructor
    · intro hk
      have hceil : ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ ≤ (s : ℤ) - (t : ℤ) := by
        rw [Int.ceil_le, div_le_iff₀ h2rpos]
        have hnk : n + k ≤ ((s : ℤ) - (t : ℤ)) * (2 * (r : ℤ)) := by nlinarith
        exact_mod_cast hnk
      have hmul : (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ - 1) * ((δ : ℤ) - 1) ≤
          ((s : ℤ) - (t : ℤ) - 1) * ((δ : ℤ) - 1) :=
        mul_le_mul_of_nonneg_right (by omega) hδ1
      have hδrem_pos : (0 : ℤ) ≤ (δ : ℤ) - (rem : ℤ) := by omega
      linarith
    · intro hstab
      by_contra hgt
      have hk1 : k₀ + 1 ≤ k := by omega
      have hceil : (s : ℤ) - (t : ℤ) + 1 ≤ ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ := by
        have hlt_ceil : (s : ℤ) - (t : ℤ) < ⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ := by
          rw [Int.lt_ceil, lt_div_iff₀ h2rpos]
          have hnk : ((s : ℤ) - (t : ℤ)) * (2 * (r : ℤ)) < n + k := by nlinarith
          exact_mod_cast hnk
        omega
      have hmul : ((s : ℤ) - (t : ℤ)) * ((δ : ℤ) - 1) ≤
          (⌈((n + k : ℤ) : ℝ) / (2 * (r : ℝ))⌉ - 1) * ((δ : ℤ) - 1) :=
        mul_le_mul_of_nonneg_right (by omega) hδ1
      have hid2 : n - (k₀ + 1) - 2 * ((s : ℤ) - (t : ℤ)) * ((δ : ℤ) - 1) + 2 =
          2 * d - 2 * ((rem : ℤ) - 1) - 1 := by
        rw [hn_cast, hd_cast]; dsimp [k₀]; ring
      have hrem_ge : (0 : ℤ) ≤ (rem : ℤ) - 1 := by omega
      linarith

/-- Section VI relaxation of the pure disjoint Singleton-like bound to
`\label{eq:first}`: for $n = s N$ with $N = r + \delta - 1$ ($r, \delta \ge 1$) and
$d = t N + \partial$ with $1 \le \partial \le N$ and $t < s$,
$$n - 2(d - 1) - 2\left\lfloor \frac{n - (d - 1)}{N} \right\rfloor (\delta - 1) \le
r(s - 2t) - s(\delta - 1) + 2(\delta - \partial) +
\frac{2(\partial - 1)(\delta - 1)}{N}.$$ -/
theorem pure_singleton_rhs_le_relaxedPureSingletonRHS
    (s r δ t rem : ℕ) (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem)
    (hremN : rem ≤ r + δ - 1) (hts : t < s) :
    let N := r + δ - 1
    let n := s * N
    let d := t * N + rem
    ((n : ℝ) - 2 * ((d : ℝ) - 1) -
        2 * (((n - (d - 1)) / N : ℕ) : ℝ) * ((δ : ℝ) - 1)) ≤
      relaxedPureSingletonRHS (r : ℝ) (δ : ℝ) (s : ℝ) (t : ℝ) (rem : ℝ) := by
  intro N n d
  have hNpos : 0 < N := by omega
  have hN : (N : ℝ) = (r : ℝ) + (δ : ℝ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    simp
  have hNposR : (0 : ℝ) < (r : ℝ) + (δ : ℝ) - 1 := by
    exact_mod_cast (show 0 < (r : ℤ) + (δ : ℤ) - 1 by omega)
  have hn : (n : ℝ) = (s : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) := by
    dsimp [n]
    push_cast
    rw [hN]
  have hd : (d : ℝ) = (t : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) + (rem : ℝ) := by
    dsimp [d]
    push_cast
    rw [hN]
  have hfloor_nat : s - t - 1 ≤ (n - (d - 1)) / N := by
    rw [Nat.le_div_iff_mul_le hNpos]
    have hmul : (s - t - 1) * N + t * N = (s - 1) * N := by
      rw [← Nat.add_mul, show s - t - 1 + t = s - 1 by omega]
    have hmul2 : (s - 1) * N + N = s * N := by
      rw [← Nat.add_one_mul, show s - 1 + 1 = s by omega]
    have hle : (s - t - 1) * N + (d - 1) ≤ n := by
      dsimp [n, d]
      omega
    exact Nat.le_sub_of_add_le hle
  have hfloorR : (s : ℝ) - (t : ℝ) - 1 ≤ (((n - (d - 1)) / N : ℕ) : ℝ) := by
    have h1 : ((s - t - 1 : ℕ) : ℝ) ≤ (((n - (d - 1)) / N : ℕ) : ℝ) := by
      exact_mod_cast hfloor_nat
    have h2 : ((s - t - 1 : ℕ) : ℝ) = (s : ℝ) - (t : ℝ) - 1 := by
      have hst : (s - t - 1) + (t + 1) = s := by omega
      have hstR : (((s - t - 1) + (t + 1) : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast hst
      push_cast at hstR
      linarith
    linarith
  have hδ1 : (0 : ℝ) ≤ (δ : ℝ) - 1 := by
    exact_mod_cast (show 0 ≤ (δ : ℤ) - 1 by omega)
  have hrem0 : (0 : ℝ) ≤ (rem : ℝ) - 1 := by
    exact_mod_cast (show 0 ≤ (rem : ℤ) - 1 by omega)
  have hstep1 :
      (n : ℝ) - 2 * ((d : ℝ) - 1) - 2 * (((n - (d - 1)) / N : ℕ) : ℝ) * ((δ : ℝ) - 1) ≤
        (n : ℝ) - 2 * ((d : ℝ) - 1) - 2 * ((s : ℝ) - (t : ℝ) - 1) * ((δ : ℝ) - 1) := by
    nlinarith
  have hid :
      (n : ℝ) - 2 * ((d : ℝ) - 1) - 2 * ((s : ℝ) - (t : ℝ) - 1) * ((δ : ℝ) - 1) =
        (r : ℝ) * ((s : ℝ) - 2 * (t : ℝ)) - (s : ℝ) * ((δ : ℝ) - 1) +
          2 * ((δ : ℝ) - (rem : ℝ)) := by
    rw [hn, hd]
    ring
  rw [relaxedPureSingletonRHS_def]
  have hextra : 0 ≤ 2 * ((rem : ℝ) - 1) * ((δ : ℝ) - 1) / ((r : ℝ) + (δ : ℝ) - 1) := by
    positivity
  linarith

/-- Section VI relaxation of the pure stabilizer $(r, \delta)$-qLRC bound to `\label{eq:third}`:
for $n = s N$ with $N = r + \delta - 1$
($r, \delta \ge 1$) and $d = t N + \partial$,
$$2d \le n - k - 2\left(\left\lceil \frac{n + k}{2r} \right\rceil - 1\right)(\delta - 1) + 2
\implies k \le r(s - 2t) - s(\delta - 1) + \frac{2r(\delta - \partial)}{N}.$$ -/
theorem relaxedPureStabilizerRHS_of_pure_stabilizer
    (s r δ t rem : ℕ) (k : ℝ) (hr : 1 ≤ r) (hδ : 1 ≤ δ) :
    let N := r + δ - 1
    let n : ℝ := s * N
    let d : ℝ := t * N + rem
    2 * d ≤ n - k - 2 * ((⌈(n + k) / (2 * (r : ℝ))⌉ : ℝ) - 1) * ((δ : ℝ) - 1) + 2 →
      k ≤ relaxedPureStabilizerRHS (r : ℝ) (δ : ℝ) (s : ℝ) (t : ℝ) (rem : ℝ) := by
  intro N n d h
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hN : (N : ℝ) = (r : ℝ) + (δ : ℝ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    simp
  have hNpos : (0 : ℝ) < (r : ℝ) + (δ : ℝ) - 1 := by
    exact_mod_cast (show 0 < (r : ℤ) + (δ : ℤ) - 1 by omega)
  have hn : n = (s : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) := by
    dsimp [n]
    rw [hN]
  have hd : d = (t : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) + (rem : ℝ) := by
    dsimp [d]
    rw [hN]
  have hceil : (n + k) / (2 * (r : ℝ)) ≤ (⌈(n + k) / (2 * (r : ℝ))⌉ : ℝ) := Int.le_ceil _
  have hδ1 : (0 : ℝ) ≤ (δ : ℝ) - 1 := by
    exact_mod_cast (show 0 ≤ (δ : ℤ) - 1 by omega)
  have h1 : 2 * d ≤ n - k - 2 * ((n + k) / (2 * (r : ℝ)) - 1) * ((δ : ℝ) - 1) + 2 := by
    nlinarith
  have h2 :
      2 * d * (r : ℝ) ≤
        (n - k - 2 * ((n + k) / (2 * (r : ℝ)) - 1) * ((δ : ℝ) - 1) + 2) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right h1 hrpos.le
  have hdiv : ((n + k) / (2 * (r : ℝ))) * (r : ℝ) = (n + k) / 2 := by
    field_simp
  have h3 :
      2 * d * (r : ℝ) ≤
        (n - k) * (r : ℝ) - ((n + k) - 2 * (r : ℝ)) * ((δ : ℝ) - 1) + 2 * (r : ℝ) := by
    calc 2 * d * (r : ℝ)
        ≤ (n - k - 2 * ((n + k) / (2 * (r : ℝ)) - 1) * ((δ : ℝ) - 1) + 2) * (r : ℝ) := h2
      _ = (n - k) * (r : ℝ) -
            2 * (((n + k) / (2 * (r : ℝ))) * (r : ℝ) - (r : ℝ)) * ((δ : ℝ) - 1) +
            2 * (r : ℝ) := by ring
      _ = (n - k) * (r : ℝ) - ((n + k) - 2 * (r : ℝ)) * ((δ : ℝ) - 1) + 2 * (r : ℝ) := by
          rw [hdiv]
          ring
  rw [relaxedPureStabilizerRHS_def, ← sub_le_iff_le_add', le_div_iff₀ hNpos]
  have hid :
      (k - ((r : ℝ) * ((s : ℝ) - 2 * (t : ℝ)) - (s : ℝ) * ((δ : ℝ) - 1))) *
          ((r : ℝ) + (δ : ℝ) - 1) -
        2 * (r : ℝ) * ((δ : ℝ) - (rem : ℝ)) =
      2 * d * (r : ℝ) -
        ((n - k) * (r : ℝ) - ((n + k) - 2 * (r : ℝ)) * ((δ : ℝ) - 1) + 2 * (r : ℝ)) := by
    rw [hn, hd]
    ring
  linarith

/-- Section VI relaxation of the general disjoint $(r, \delta)$-qLRC bound to
`\label{eq:second}`: for $n = s N$ with $N = r + \delta - 1$ ($r, \delta \ge 1$) and
$d = t N + \partial$ with $\partial \ge 1$,
$$n - 2(d - 1) - 2\left(s - \left\lceil \frac{d - 1}{r} \right\rceil\right)(\delta - 1) \le
r(s - 2t) - s(\delta - 1) + 2(\delta - \partial) +
2\left(\frac{t(\delta - 1) + (\partial - 1)}{r}\right)(\delta - 1).$$ -/
theorem disjoint_singleton_rhs_le_relaxedDisjointSingletonRHS
    (s r δ t rem : ℕ) (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem) :
    let N := r + δ - 1
    let n := s * N
    let d := t * N + rem
    ((n : ℝ) - 2 * ((d : ℝ) - 1) -
        2 * ((s : ℝ) - (((d - 1 + r - 1) / r : ℕ) : ℝ)) * ((δ : ℝ) - 1)) ≤
      relaxedDisjointSingletonRHS (r : ℝ) (δ : ℝ) (s : ℝ) (t : ℝ) (rem : ℝ) := by
  intro N n d
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hN : (N : ℝ) = (r : ℝ) + (δ : ℝ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    simp
  have hn : (n : ℝ) = (s : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) := by
    dsimp [n]
    push_cast
    rw [hN]
  have hd : (d : ℝ) = (t : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) + (rem : ℝ) := by
    dsimp [d]
    push_cast
    rw [hN]
  set q : ℝ := (((d - 1 + r - 1) / r : ℕ) : ℝ)
  set X : ℝ := ((t : ℝ) * ((δ : ℝ) - 1) + ((rem : ℝ) - 1)) / (r : ℝ)
  have hceil : q ≤ (t : ℝ) + 1 + X := by
    have hdiv_nat : ((d - 1 + r - 1) / r) * r ≤ d - 1 + r - 1 :=
      Nat.div_mul_le_self (d - 1 + r - 1) r
    have hdiv_real : q * (r : ℝ) ≤ ((d - 1 + r - 1 : ℕ) : ℝ) := by
      dsimp [q]
      exact_mod_cast hdiv_nat
    have hcast_num : ((d - 1 + r - 1 : ℕ) : ℝ) = (d : ℝ) - 1 + (r : ℝ) - 1 := by
      have h1 : (d - 1 + r - 1) + 2 = d + r := by
        dsimp [d]
        omega
      have h2 : (((d - 1 + r - 1) + 2 : ℕ) : ℝ) = ((d + r : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hdiv_real' : q * (r : ℝ) ≤ (d : ℝ) - 1 + (r : ℝ) := by linarith
    have hmul : (q - ((t : ℝ) + 1)) * (r : ℝ) ≤ (t : ℝ) * ((δ : ℝ) - 1) + ((rem : ℝ) - 1) := by
      have hid1 :
          (d : ℝ) - 1 + (r : ℝ) =
            ((t : ℝ) + 1) * (r : ℝ) + ((t : ℝ) * ((δ : ℝ) - 1) + ((rem : ℝ) - 1)) := by
        rw [hd]
        ring
      linarith
    rw [← sub_le_iff_le_add']
    exact (le_div_iff₀ hrpos).mpr hmul
  have hδ1 : (0 : ℝ) ≤ (δ : ℝ) - 1 := by
    exact_mod_cast (show 0 ≤ (δ : ℤ) - 1 by omega)
  have hdiff_nonneg : 0 ≤ 2 * ((t : ℝ) + 1 + X - q) * ((δ : ℝ) - 1) := by
    have h1 : 0 ≤ (t : ℝ) + 1 + X - q := by linarith
    positivity
  have hid :
      relaxedDisjointSingletonRHS (r : ℝ) (δ : ℝ) (s : ℝ) (t : ℝ) (rem : ℝ) -
        ((n : ℝ) - 2 * ((d : ℝ) - 1) - 2 * ((s : ℝ) - q) * ((δ : ℝ) - 1)) =
      2 * ((t : ℝ) + 1 + X - q) * ((δ : ℝ) - 1) := by
    rw [relaxedDisjointSingletonRHS_def, hn, hd]
    change (r : ℝ) * ((s : ℝ) - 2 * (t : ℝ)) - (s : ℝ) * ((δ : ℝ) - 1) +
        2 * ((δ : ℝ) - (rem : ℝ)) + 2 * X * ((δ : ℝ) - 1) -
        ((s : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) -
          2 * ((t : ℝ) * ((r : ℝ) + (δ : ℝ) - 1) + (rem : ℝ) - 1) -
          2 * ((s : ℝ) - q) * ((δ : ℝ) - 1)) =
      2 * ((t : ℝ) + 1 + X - q) * ((δ : ℝ) - 1)
    ring
  linarith

end Papers.arxiv_2608_10922
