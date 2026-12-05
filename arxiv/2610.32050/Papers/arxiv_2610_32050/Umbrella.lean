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
public import Papers.arxiv_2610_32050.DilateSubcritical
public import Papers.arxiv_2610_32050.DilateCriticalAsymptotic
public import Papers.arxiv_2610_32050.SmallCases

/-!
# On the Magic Positivity of the Ehrhart Polynomials of Dilated Base Polytopes of Minimal Matroids

Complete Lean 4 formalization of Jiaxuan Chen, Chance Crigler, Shengtao Ding, Dana Paquin, and
Julian Schennach, *On the magic positivity of the Ehrhart polynomials of dilated base polytope of
minimal matroid*, `arXiv:2610.32050v1` (`arXiv:2610.32050`), verified unconditionally under
standard Lean axioms.

## Module Overview

- `Papers.«arxiv-2610.32050».Defs`: Ferroni's Ehrhart polynomial $D_{k,n}(x)$ of the minimal
  matroid base polytope $B(T_{k,n})$ (`Matroid.minimalMatroid`), its factorization via $Q_{k,n}(x)$
  and $S_{k,n}(x)$, the magic-basis coordinates $\alpha_r$ and $\gamma_s$, and the generating
  polynomials $A(x)$ and $B(x)$ on `PaperLib.Combinatorics.Matroid.MinimalMatroid` and
  `PaperLib.Combinatorics.LatticePolytope.MagicPositivity`.
- `Papers.«arxiv-2610.32050».DilateSubcritical`: Section 2 and Theorem 1 (`\label{thm:n-k-1}`) —
  magic-basis expansions of $Q_{k,n}((n - k - 1)x)$ and $S_{k,n}(\sigma x)$, Stirling-number and
  Chu–Vandermonde formulas for $\alpha_{k-1}$ (with repaired Lemma 3 `\label{lemalphakm1}` and
  counterexample), symmetry about $n = k + 1$, location of all $2(k - 1)$ real roots of
  $\alpha_{k-1}(k, n)$ via the Intermediate Value Theorem, failure of magic positivity of the
  $(n - k - 1)$-th dilate for $1 \le k < \lfloor n / 2 \rfloor$, and the lower bound
  $m\text{-index}(B(T_{k,n})) \ge n - k$.
- `Papers.«arxiv-2610.32050».DilateCriticalAsymptotic`: Section 3 and Theorem 2
  (`\label{thm: asymptotic}`) — magic-basis expansions of $Q_{k,n}((n - k)x)$ and
  $S_{k,n}((n - k)x)$ via $A(x)$ and $B(x)$, positivity and boundary vanishing of $\gamma_s$
  (with repaired Lemma 7 `\label{lem:gamma:asymp}` and counterexample), unsigned-Stirling
  asymptotic limit of $\alpha_r$, eventual magic positivity of the $(n - k)$-th dilate for fixed
  $k \ge 1$ as $n \to \infty$, and eventual equality $m\text{-index}(B(T_{k,n})) = n - k$.
- `Papers.«arxiv-2610.32050».SmallCases`: Section 4, Theorem 3 (`\label{thm: sharp}`), and
  Example 1 — exact kernel-checked symbolic verification over $3 \le n \le 20$ that
  $D_{k,n}((n - k)x)$ is magic positive at $k = \lfloor n / 2 \rfloor$ and fails magic positivity
  at $k = \lfloor n / 2 \rfloor + 1$, together with explicit $n = 3$ magic-basis expansions and
  sharpness of the rank bound $k \le \lfloor n / 2 \rfloor$ in
  `Matroid.MinimalMatroidMIndexConjecture`.

## Formalization notes

See `README.md#formalization-notes` for two minor statement discrepancies in Lemma 3 and
Lemma 7 recorded with machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2610_32050

open Matroid

/-- Concrete intended-domain witness at $(k, n) = (2, 5)$ combining the subcritical lower bound
(`2 * 2 + 1 ≤ 5`, `1 ≤ 2 < 5 / 2`) with the middle-rank upper bound (`k = 5 / 2 = 2`) to determine
`mIndex` exactly: `(minimalMatroid 2 5).mIndex = 3 = 5 - 2`. -/
theorem minimalMatroid_two_five_mIndex_eq :
    (minimalMatroid 2 5).mIndex = 3 := by
  have hle : (minimalMatroid 2 5).mIndex ≤ 5 - 5 / 2 :=
    (minimalMatroid_mIndex_sharp_three_to_twenty (n := 5) (by omega) (by omega)).1
  have hge : 5 - 2 ≤ (minimalMatroid 2 5).mIndex :=
    minimalMatroid_le_mIndex_of_two_mul_add_one_le (k := 2) (n := 5) (by omega) (by omega)
  omega

/-- Concrete non-degenerate intended-domain specialization at $n = 6$ witnessing the strict
subcritical failure of magic positivity (`k = 2 < 6 / 2`), the exact middle-rank threshold
positivity (`k = 6 / 2 = 3`), and immediate supercritical failure (`k = 6 / 2 + 1 = 4`). -/
theorem minimalMatroid_six_regime_witnesses :
    ¬ (minimalMatroid 2 6).IsDilateMagicPositive 3 ∧
      4 ≤ (minimalMatroid 2 6).mIndex ∧
      (minimalMatroid 3 6).IsDilateMagicPositive 3 ∧
      (minimalMatroid 3 6).mIndex ≤ 3 ∧
      ¬ (minimalMatroid 4 6).IsDilateMagicPositive 2 ∧
      2 < (minimalMatroid 4 6).mIndex := by
  have hnot26 := minimalMatroid_subcritical_not_isDilateMagicPositive (k := 2) (n := 6)
    (by omega) (by omega)
  have hm26 := minimalMatroid_subcritical_le_mIndex (k := 2) (n := 6) (by omega) (by omega)
  obtain ⟨hpos36, hnot46⟩ := minimalMatroid_sharp_three_to_twenty (n := 6) (by omega) (by omega)
  obtain ⟨hm36, hm46⟩ := minimalMatroid_mIndex_sharp_three_to_twenty (n := 6) (by omega) (by omega)
  exact ⟨hnot26, hm26, hpos36, hm36, hnot46, hm46⟩

end Papers.arxiv_2610_32050
