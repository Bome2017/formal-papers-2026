module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Neha, "Geronimus transformation and
   Sobolev-type orthogonal polynomials", arXiv:2604.10276v1, https://arxiv.org/abs/2604.10276v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10276.SobolevPolynomials

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sobolev–Double Geronimus Connection Expansions and Counterexample Witnesses

Formalizes the repaired connection expansion of `(x - a) ^ 2 * Q_n^{M,N}(x)` in the double
Geronimus orthogonal basis `{P_k^{gg}}` (Section 3, Theorem 3.1 of `arXiv:2604.10276`), the genuine
five-term expansions of `(x - a) ^ 2 * Q_n^{M,N}(x)` in the original basis `{P_k}` and the Sobolev
basis `{Q_k^{M,N}}`, a constructive monic Gram–Schmidt sequence `gramSchmidtMonicPoly`, and
intended-domain counterexample witnesses for the source discrepancies in Theorem 3.1 under
standard Lean
axioms.

## Main declarations

* `sobolevConnAlpha`, `measurePolyInner_sobolev_doubleGeronimus_eq_alpha`,
  `quad_mul_sobolev_expansion`, `quad_mul_sobolev_expansion_explicit`,
  `quad_mul_sobolev_five_term_std`, `quad_mul_sobolev_five_term_sobolev`.
* `IsMonicOrthogonalSeq.normSq_pos_of_ne_zero`, `IsMonicOrthogonalSeq.eq_of_ortho_pow_lt`,
  `IsSobolevOrthogonalSeq.eq_of_ortho_pow_lt`, `gramSchmidtMonicPoly`,
  `isMonicOrthogonalSeq_gramSchmidtMonicPoly`.
* `erratum_thm31_lower_term_nonzero`, `erratum_thm31_sign_mismatch`,
  `erratum_thm31_concrete_witness`.

## Source correspondence

* Section 3 (`Neha_DG_STP.tex`, lines 339–438): `sobolevConnAlpha`,
  `quad_mul_sobolev_expansion`, `quad_mul_sobolev_expansion_explicit`,
  `quad_mul_sobolev_five_term_std`, `quad_mul_sobolev_five_term_sobolev`.

## Formalization notes

* Section 3, Theorem 3.1 (`Neha_DG_STP.tex`, lines 339–398):
  (1) The five-term truncation claimed for `(x - a) ^ 2 * Q_n^{M,N}(x)` in `{P_k^{gg}}` fails in
  general for `n ≥ 3`: line 375 conflates `⟨(x - a) ^ 2 * Q_n^{M,N}, P_k^{gg}⟩_{gg}`
  (`= ⟨Q_n^{M,N}, P_k^{gg}⟩_0`) with `⟨Q_n^{M,N}, (x - a) ^ 2 * P_k^{gg}⟩_S`. Lower terms
  `k ≤ n - 3` have nonzero coefficients
  `-(M Q_n(a) P_k^{gg}(a) + N Q_n'(a) (P_k^{gg})'(a)) / ‖P_k^{gg}‖_{gg}^2`, witnessed by
  `erratum_thm31_lower_term_nonzero` and `erratum_thm31_concrete_witness` on
  `μ = quadModMeasure (jacobiMeasure 0 0) (-2)` at `a = -2 ∉ [-1, 1]`, `M = N = 1`, `n = 3, k = 0`.
  Genuine five-term truncation holds in `{P_k}` or `{Q_k^{M,N}}`.
  (2) In the stated expressions for `α_{n+1, n-1}` and `α_{n+1, n-2}` (lines 352–357), the last
  terms carry `- C_{n-1}` and `- C_{n-2}` instead of `+ C_{n-1}` and `+ C_{n-2}`, witnessed by
  `erratum_thm31_sign_mismatch` and `erratum_thm31_concrete_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace Papers.arxiv_2604_10276

private lemma degree_C_mul_le_self' (c : ℝ) (p : ℝ[X]) : (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degree_C_mul hc]

private lemma degree_sub_C_mul_lt_of' {Q : ℕ → ℝ[X]} (hmon : ∀ n, (Q n).Monic)
    (hdeg : ∀ n, (Q n).natDegree = n) {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (p - C (p.coeff m) * Q m).degree < (m : WithBot ℕ) := by
  by_cases hr0 : p - C (p.coeff m) * Q m = 0
  · simp [hr0]
  · have hle : (p - C (p.coeff m) * Q m).natDegree ≤ m :=
      (natDegree_sub_le p _).trans (max_le hp ((natDegree_C_mul_le _ (Q m)).trans (hdeg m).le))
    have hQm : (Q m).coeff m = 1 := by
      simpa [leadingCoeff, hdeg m] using (hmon m).leadingCoeff
    have hlt : (p - C (p.coeff m) * Q m).natDegree < m := lt_of_le_of_ne hle fun heq ↦
      leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; simp [hQm])
    rw [degree_eq_natDegree hr0]; exact WithBot.coe_lt_coe.mpr hlt

/-! ### Connection expansions for `(X - C a)^2 Q_n^{M,N}` and repaired coefficients -/

/-- Repaired connection coefficient `α_{n+1, k}` expanding `(X - C a) ^ 2 * Q_n^{M,N}` in the
double Geronimus basis `{P_k^{gg}}`, including corrected `+ C_k` signs for `2 ≤ k < n` and
nonvanishing lower terms `k ≤ n - 3`. -/
def sobolevConnAlpha (μ μ_gg : Measure ℝ) (P P_gg Q : ℕ → ℝ[X])
    (a M N : ℝ) (n k : ℕ) : ℝ :=
  if k = n + 1 ∧ 1 ≤ n then
    (geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n) -
      geronimusC μ P P_gg (n + 1) * (M * (Q n).eval a * (P (n - 1)).eval a +
        N * (Q n).derivative.eval a * (P (n - 1)).derivative.eval a)) /
      (geronimusC μ P P_gg (n + 1) * measurePolyNormSq μ (P (n - 1)))
  else if k = n ∧ 2 ≤ n then
    (measurePolyNormSq μ (P n) - (M * (Q n).eval a * (P (n - 1)).eval a +
        N * (Q n).derivative.eval a * (P (n - 1)).derivative.eval a) * geronimusB μ P P_gg n -
      (M * (Q n).eval a * (P (n - 2)).eval a +
        N * (Q n).derivative.eval a * (P (n - 2)).derivative.eval a) * geronimusC μ P P_gg n) /
      (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2)))
  else if 2 ≤ k ∧ k < n then
    (-M * (Q n).eval a * ((P k).eval a + geronimusB μ P P_gg k * (P (k - 1)).eval a +
          geronimusC μ P P_gg k * (P (k - 2)).eval a) -
      N * (Q n).derivative.eval a * ((P k).derivative.eval a +
        geronimusB μ P P_gg k * (P (k - 1)).derivative.eval a +
        geronimusC μ P P_gg k * (P (k - 2)).derivative.eval a)) /
      (geronimusC μ P P_gg k * measurePolyNormSq μ (P (k - 2)))
  else if k < n then
    (-M * (Q n).eval a * (P_gg k).eval a -
      N * (Q n).derivative.eval a * (P_gg k).derivative.eval a) / measurePolyNormSq μ_gg (P_gg k)
  else measurePolyInner μ (Q n) (P_gg k) / measurePolyNormSq μ_gg (P_gg k)

theorem sobolevConnAlpha_def (μ μ_gg : Measure ℝ) (P P_gg Q : ℕ → ℝ[X])
    (a M N : ℝ) (n k : ℕ) :
    sobolevConnAlpha μ μ_gg P P_gg Q a M N n k =
      if k = n + 1 ∧ 1 ≤ n then
        (geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n) -
          geronimusC μ P P_gg (n + 1) * (M * (Q n).eval a * (P (n - 1)).eval a +
            N * (Q n).derivative.eval a * (P (n - 1)).derivative.eval a)) /
          (geronimusC μ P P_gg (n + 1) * measurePolyNormSq μ (P (n - 1)))
      else if k = n ∧ 2 ≤ n then
        (measurePolyNormSq μ (P n) - (M * (Q n).eval a * (P (n - 1)).eval a +
            N * (Q n).derivative.eval a * (P (n - 1)).derivative.eval a) * geronimusB μ P P_gg n -
          (M * (Q n).eval a * (P (n - 2)).eval a +
            N * (Q n).derivative.eval a * (P (n - 2)).derivative.eval a) * geronimusC μ P P_gg n) /
          (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2)))
      else if 2 ≤ k ∧ k < n then
        (-M * (Q n).eval a * ((P k).eval a + geronimusB μ P P_gg k * (P (k - 1)).eval a +
              geronimusC μ P P_gg k * (P (k - 2)).eval a) -
          N * (Q n).derivative.eval a * ((P k).derivative.eval a +
            geronimusB μ P P_gg k * (P (k - 1)).derivative.eval a +
            geronimusC μ P P_gg k * (P (k - 2)).derivative.eval a)) /
          (geronimusC μ P P_gg k * measurePolyNormSq μ (P (k - 2)))
      else if k < n then
        (-M * (Q n).eval a * (P_gg k).eval a -
          N * (Q n).derivative.eval a * (P_gg k).derivative.eval a) /
          measurePolyNormSq μ_gg (P_gg k)
      else measurePolyInner μ (Q n) (P_gg k) / measurePolyNormSq μ_gg (P_gg k) := (rfl)

theorem sobolevConnAlpha_succ {μ μ_gg : Measure ℝ} {P P_gg Q : ℕ → ℝ[X]}
    {a M N : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    sobolevConnAlpha μ μ_gg P P_gg Q a M N n (n + 1) =
      (geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n) -
        geronimusC μ P P_gg (n + 1) * (M * (Q n).eval a * (P (n - 1)).eval a +
          N * (Q n).derivative.eval a * (P (n - 1)).derivative.eval a)) /
        (geronimusC μ P P_gg (n + 1) * measurePolyNormSq μ (P (n - 1))) := by
  rw [sobolevConnAlpha_def, ite_eq_left ⟨rfl, hn⟩]

theorem sobolevConnAlpha_self {μ μ_gg : Measure ℝ} {P P_gg Q : ℕ → ℝ[X]}
    {a M N : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    sobolevConnAlpha μ μ_gg P P_gg Q a M N n n =
      (measurePolyNormSq μ (P n) - (M * (Q n).eval a * (P (n - 1)).eval a +
          N * (Q n).derivative.eval a * (P (n - 1)).derivative.eval a) * geronimusB μ P P_gg n -
        (M * (Q n).eval a * (P (n - 2)).eval a +
          N * (Q n).derivative.eval a * (P (n - 2)).derivative.eval a) * geronimusC μ P P_gg n) /
        (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) := by
  rw [sobolevConnAlpha_def, ite_eq_right (by omega), ite_eq_left ⟨rfl, hn⟩]

theorem sobolevConnAlpha_of_ge_two_lt {μ μ_gg : Measure ℝ} {P P_gg Q : ℕ → ℝ[X]}
    {a M N : ℝ} {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    sobolevConnAlpha μ μ_gg P P_gg Q a M N n k =
      (-M * (Q n).eval a * ((P k).eval a + geronimusB μ P P_gg k * (P (k - 1)).eval a +
            geronimusC μ P P_gg k * (P (k - 2)).eval a) -
        N * (Q n).derivative.eval a * ((P k).derivative.eval a +
          geronimusB μ P P_gg k * (P (k - 1)).derivative.eval a +
          geronimusC μ P P_gg k * (P (k - 2)).derivative.eval a)) /
        (geronimusC μ P P_gg k * measurePolyNormSq μ (P (k - 2))) := by
  rw [sobolevConnAlpha_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hk2, hkn⟩]

theorem sobolevConnAlpha_sub_one {μ μ_gg : Measure ℝ} {P P_gg Q : ℕ → ℝ[X]}
    {a M N : ℝ} {n : ℕ} (hn : 3 ≤ n) :
    sobolevConnAlpha μ μ_gg P P_gg Q a M N n (n - 1) =
      (-M * (Q n).eval a * ((P (n - 1)).eval a + geronimusB μ P P_gg (n - 1) * (P (n - 2)).eval a +
            geronimusC μ P P_gg (n - 1) * (P (n - 3)).eval a) -
        N * (Q n).derivative.eval a * ((P (n - 1)).derivative.eval a +
          geronimusB μ P P_gg (n - 1) * (P (n - 2)).derivative.eval a +
          geronimusC μ P P_gg (n - 1) * (P (n - 3)).derivative.eval a)) /
        (geronimusC μ P P_gg (n - 1) * measurePolyNormSq μ (P (n - 3))) := by
  rw [sobolevConnAlpha_of_ge_two_lt (by omega : 2 ≤ n - 1) (by omega : n - 1 < n),
    show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega]

theorem sobolevConnAlpha_sub_two {μ μ_gg : Measure ℝ} {P P_gg Q : ℕ → ℝ[X]}
    {a M N : ℝ} {n : ℕ} (hn : 4 ≤ n) :
    sobolevConnAlpha μ μ_gg P P_gg Q a M N n (n - 2) =
      (-M * (Q n).eval a * ((P (n - 2)).eval a + geronimusB μ P P_gg (n - 2) * (P (n - 3)).eval a +
            geronimusC μ P P_gg (n - 2) * (P (n - 4)).eval a) -
        N * (Q n).derivative.eval a * ((P (n - 2)).derivative.eval a +
          geronimusB μ P P_gg (n - 2) * (P (n - 3)).derivative.eval a +
          geronimusC μ P P_gg (n - 2) * (P (n - 4)).derivative.eval a)) /
        (geronimusC μ P P_gg (n - 2) * measurePolyNormSq μ (P (n - 4))) := by
  rw [sobolevConnAlpha_of_ge_two_lt (by omega : 2 ≤ n - 2) (by omega : n - 2 < n),
    show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega]

theorem sobolevConnAlpha_lt_two {μ μ_gg : Measure ℝ} {P P_gg Q : ℕ → ℝ[X]}
    {a M N : ℝ} {n k : ℕ} (hk2 : k < 2) (hkn : k < n) :
    sobolevConnAlpha μ μ_gg P P_gg Q a M N n k =
      (-M * (Q n).eval a * (P_gg k).eval a -
        N * (Q n).derivative.eval a * (P_gg k).derivative.eval a) /
        measurePolyNormSq μ_gg (P_gg k) := by
  rw [sobolevConnAlpha_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hkn]

section SobolevConnectionFormulas

variable {μ μ_gg : Measure ℝ} {P P_gg Q : ℕ → ℝ[X]} {a M N : ℝ}

/-- Exact `μ_{gg}`-projection coefficient of `(X - C a)^2 Q_n^{M,N}` against `P_k^{gg}` equals
`sobolevConnAlpha μ μ_gg P P_gg Q a M N n k` for every `n` and `k`. -/
theorem measurePolyInner_sobolev_doubleGeronimus_eq_alpha
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n k : ℕ) :
    measurePolyInner μ (Q n) (P_gg k) / measurePolyNormSq μ_gg (P_gg k) =
      sobolevConnAlpha μ μ_gg P P_gg Q a M N n k := by
  have hQn_self : measurePolyInner μ (Q n) (P n) = measurePolyNormSq μ (P n) := by
    rw [hP.inner_of_natDegree_le (hQ.natDegree n).le, hQ.coeff_self n, one_mul]
  have hQn_gt : ∀ m : ℕ, n < m → measurePolyInner μ (Q n) (P m) = 0 := fun m hm ↦
    hP.ortho_of_natDegree_lt (by rw [hQ.natDegree n]; exact hm)
  by_cases h1 : k = n + 1 ∧ 1 ≤ n
  · rcases h1 with ⟨hk, hn⟩; subst k
    rw [sobolevConnAlpha_succ (P := P) (P_gg := P_gg) (Q := Q) hn,
      geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n + 1),
      show n + 1 - 2 = n - 1 by omega, geronimus_three_term_expansion hP hPgg hquad (n + 1),
      Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega,
      measurePolyInner_add_right hP.integrable_pow, measurePolyInner_add_right hP.integrable_pow,
      measurePolyInner_C_mul_right, measurePolyInner_C_mul_right,
      hQn_gt (n + 1) (Nat.lt_succ_self n), hQn_self,
      hQ.measurePolyInner_std_of_lt hP (by omega : n - 1 < n)]; ring
  · by_cases h2 : k = n ∧ 2 ≤ n
    · rcases h2 with ⟨hk, hn⟩; subst k
      rw [sobolevConnAlpha_self (P := P) (P_gg := P_gg) (Q := Q) hn,
        geronimus_normSq_eq hP hPgg hquad hn, geronimus_three_term_expansion hP hPgg hquad n,
        measurePolyInner_add_right hP.integrable_pow, measurePolyInner_add_right hP.integrable_pow,
        measurePolyInner_C_mul_right, measurePolyInner_C_mul_right,
        hQn_self, hQ.measurePolyInner_std_of_lt hP (by omega : n - 1 < n),
        hQ.measurePolyInner_std_of_lt hP (by omega : n - 2 < n)]; ring
    · by_cases h3 : 2 ≤ k ∧ k < n
      · rcases h3 with ⟨hk2, hkn⟩
        rw [sobolevConnAlpha_of_ge_two_lt (P := P) (P_gg := P_gg) (Q := Q) hk2 hkn,
          geronimus_normSq_eq hP hPgg hquad hk2, geronimus_three_term_expansion hP hPgg hquad k,
          measurePolyInner_add_right hP.integrable_pow,
          measurePolyInner_add_right hP.integrable_pow, measurePolyInner_C_mul_right,
          measurePolyInner_C_mul_right, hQ.measurePolyInner_std_of_lt hP hkn,
          hQ.measurePolyInner_std_of_lt hP (by omega : k - 1 < n),
          hQ.measurePolyInner_std_of_lt hP (by omega : k - 2 < n)]; ring
      · by_cases h4 : k < n
        · rw [sobolevConnAlpha_lt_two (P := P) (P_gg := P_gg) (Q := Q) (by omega : k < 2) h4]
          exact congrArg (· / measurePolyNormSq μ_gg (P_gg k))
            (hQ.measurePolyInner_std_of_degree_lt
              (by rw [hPgg.degree_eq k]; exact WithBot.coe_lt_coe.mpr h4))
        · rw [sobolevConnAlpha_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
            ite_eq_right h4]

private lemma quad_mul_monic_natDegree (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    ((X - C a) ^ 2 * Q n).Monic ∧ ((X - C a) ^ 2 * Q n).natDegree = n + 2 :=
  ⟨((monic_X_sub_C a).pow 2).mul (hQ.monic n), by
    rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) (hQ.ne_zero n), natDegree_pow,
      natDegree_X_sub_C, mul_one, hQ.natDegree n]; omega⟩

/-- Exact connection expansion of `(X - C a) ^ 2 * Q_n^{M,N}` in `{P_k^{gg}}` for all `n : ℕ`.
Lower terms `k ≤ n - 3` do not vanish in general. -/
theorem quad_mul_sobolev_expansion
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    (X - C a) ^ 2 * Q n = P_gg (n + 2) +
      ∑ k ∈ range (n + 2), C (sobolevConnAlpha μ μ_gg P P_gg Q a M N n k) * P_gg k := by
  obtain ⟨hmon, hdeg⟩ := quad_mul_monic_natDegree hQ n
  rw [hPgg.monic_eq_add_sum hmon hdeg]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hquad (Q n) (P_gg k),
    measurePolyInner_sobolev_doubleGeronimus_eq_alpha hP hPgg hquad hQ n k]

/-- Explicit connection expansion of `(X - C a) ^ 2 * Q_n^{M,N}` in `{P_k^{gg}}` for `4 ≤ n`,
separating the five leading terms (with `+ C_k` signs) from the lower tail `k < n - 2`. -/
theorem quad_mul_sobolev_expansion_explicit
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} (hn : 4 ≤ n) :
    (X - C a) ^ 2 * Q n = P_gg (n + 2) +
      C (sobolevConnAlpha μ μ_gg P P_gg Q a M N n (n + 1)) * P_gg (n + 1) +
      C (sobolevConnAlpha μ μ_gg P P_gg Q a M N n n) * P_gg n +
      C (sobolevConnAlpha μ μ_gg P P_gg Q a M N n (n - 1)) * P_gg (n - 1) +
      C (sobolevConnAlpha μ μ_gg P P_gg Q a M N n (n - 2)) * P_gg (n - 2) +
      ∑ k ∈ range (n - 2), C (sobolevConnAlpha μ μ_gg P P_gg Q a M N n k) * P_gg k := by
  rw [quad_mul_sobolev_expansion hP hPgg hquad hQ n, show n + 2 = (n - 2) + 4 by omega,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    show n - 2 + 3 = n + 1 by omega, show n - 2 + 2 = n by omega,
    show n - 2 + 1 = n - 1 by omega]; ring

private lemma five_term_sum_split (f : ℕ → ℝ[X]) (n : ℕ)
    (hlow : ∀ m : ℕ, n = m + 2 → ∑ k ∈ range m, f k = 0) :
    ∑ k ∈ range (n + 2), f k =
      f (n + 1) + f n + (if 1 ≤ n then f (n - 1) else 0) + (if 2 ≤ n then f (n - 2) else 0) := by
  rcases n with _ | _ | m
  · simp [sum_range_succ]; ring
  · simp [sum_range_succ]; ring
  · rw [show m + 1 + 1 = m + 2 by omega, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, hlow m rfl, zero_add, ite_eq_left (by omega : 1 ≤ m + 2),
      ite_eq_left (by omega : 2 ≤ m + 2), show m + 2 + 1 = m + 3 by omega,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]; ring

/-- Genuine five-term expansion of `(X - C a) ^ 2 * Q_n^{M,N}` in `{P_k}` for all `n : ℕ`:
the lower terms `k ≤ n - 3` vanish identically. -/
theorem quad_mul_sobolev_five_term_std
    (hP : IsMonicOrthogonalSeq μ P) (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    (X - C a) ^ 2 * Q n =
      P (n + 2) +
        C (measurePolyInner μ ((X - C a) ^ 2 * Q n) (P (n + 1)) /
            measurePolyNormSq μ (P (n + 1))) * P (n + 1) +
        C (measurePolyInner μ ((X - C a) ^ 2 * Q n) (P n) /
            measurePolyNormSq μ (P n)) * P n +
        (if 1 ≤ n then C (measurePolyInner μ ((X - C a) ^ 2 * Q n) (P (n - 1)) /
            measurePolyNormSq μ (P (n - 1))) * P (n - 1) else 0) +
        (if 2 ≤ n then C (measurePolyInner μ ((X - C a) ^ 2 * Q n) (P (n - 2)) /
            measurePolyNormSq μ (P (n - 2))) * P (n - 2) else 0) := by
  obtain ⟨hmon, hdeg⟩ := quad_mul_monic_natDegree hQ n
  conv_lhs => rw [hP.monic_eq_add_sum hmon hdeg, five_term_sum_split _ n (fun m hm ↦ by
    subst n; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkdeg : ((X - C a) ^ 2 * P k).natDegree < m + 2 := by
      rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) (hP.ne_zero k), natDegree_pow,
        natDegree_X_sub_C, mul_one, hP.natDegree k]; linarith [mem_range.mp hk]
    rw [measurePolyInner_mul_left, ← sobolevInner_quad_mul_right (M := M) (N := N),
      hQ.ortho_of_natDegree_lt_right hkdeg, zero_div, map_zero, zero_mul])]
  ring

/-- Genuine five-term expansion of `(X - C a) ^ 2 * Q_n^{M,N}` in `{Q_k^{M,N}}` for all `n : ℕ`:
the lower terms `k ≤ n - 3` vanish identically. -/
theorem quad_mul_sobolev_five_term_sobolev
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    (X - C a) ^ 2 * Q n =
      Q (n + 2) +
        C (sobolevInner μ a M N ((X - C a) ^ 2 * Q n) (Q (n + 1)) /
            sobolevNormSq μ a M N (Q (n + 1))) * Q (n + 1) +
        C (sobolevInner μ a M N ((X - C a) ^ 2 * Q n) (Q n) /
            sobolevNormSq μ a M N (Q n)) * Q n +
        (if 1 ≤ n then C (sobolevInner μ a M N ((X - C a) ^ 2 * Q n) (Q (n - 1)) /
            sobolevNormSq μ a M N (Q (n - 1))) * Q (n - 1) else 0) +
        (if 2 ≤ n then C (sobolevInner μ a M N ((X - C a) ^ 2 * Q n) (Q (n - 2)) /
            sobolevNormSq μ a M N (Q (n - 2))) * Q (n - 2) else 0) := by
  obtain ⟨hmon, hdeg⟩ := quad_mul_monic_natDegree hQ n
  conv_lhs => rw [hQ.monic_eq_add_sum hmon hdeg, five_term_sum_split _ n (fun m hm ↦ by
    subst n; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkdeg : ((X - C a) ^ 2 * Q k).natDegree < m + 2 := by
      rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) (hQ.ne_zero k), natDegree_pow,
        natDegree_X_sub_C, mul_one, hQ.natDegree k]; linarith [mem_range.mp hk]
    rw [sobolevInner_quad_mul_left, measurePolyInner_mul_left,
      ← sobolevInner_quad_mul_right (M := M) (N := N),
      hQ.ortho_of_natDegree_lt_right hkdeg, zero_div, map_zero, zero_mul])]
  ring

end SobolevConnectionFormulas

/-! ### Gram–Schmidt construction and Theorem 3.1 counterexample witnesses -/

/-- Strict positivity of `measurePolyNormSq μ p` for `p ≠ 0` when `μ` has a monic OPS. -/
theorem IsMonicOrthogonalSeq.normSq_pos_of_ne_zero {μ : Measure ℝ} {B : ℕ → ℝ[X]}
    (hB : IsMonicOrthogonalSeq μ B) {p : ℝ[X]} (hp : p ≠ 0) : 0 < measurePolyNormSq μ p := by
  let d := p.natDegree
  let c : ℕ → ℝ := fun k ↦ measurePolyInner μ p (B k) / measurePolyNormSq μ (B k)
  have hnorm_sum : measurePolyNormSq μ p =
      ∑ k ∈ range (d + 1), c k ^ 2 * measurePolyNormSq μ (B k) := by
    rw [measurePolyNormSq_eq_inner]
    conv_lhs => rw [hB.poly_eq_sum d (le_refl d)]
    rw [measurePolyInner_sum_left hB.integrable_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [measurePolyInner_C_mul_left, measurePolyInner_sum_right hB.integrable_pow,
      Finset.sum_eq_single k]
    · rw [measurePolyInner_C_mul_right, ← measurePolyNormSq_eq_inner]; ring
    · intro j _ hjk; rw [measurePolyInner_C_mul_right, hB.ortho hjk.symm, mul_zero]
    · intro hnot; exact absurd hk hnot
  have hcd : c d = p.coeff d := by
    simp only [c, hB.inner_of_natDegree_le (le_refl d)]
    exact mul_div_cancel_right₀ _ (hB.normSq_ne_zero d)
  have hterm_pos : 0 < c d ^ 2 * measurePolyNormSq μ (B d) :=
    mul_pos (sq_pos_of_ne_zero (hcd ▸ leadingCoeff_ne_zero.mpr hp)) (hB.normSq_pos d)
  exact lt_of_lt_of_le hterm_pos (hnorm_sum ▸ Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (sq_nonneg _) (measurePolyNormSq_nonneg μ (B k)))
    (mem_range.mpr (Nat.lt_succ_self d)))

/-- Identification lemma: any monic degree-`n` polynomial orthogonal to `1, ..., X^(n-1)`
equals `P n`. -/
theorem IsMonicOrthogonalSeq.eq_of_ortho_pow_lt {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {p : ℝ[X]} (hmon : p.Monic)
    (hdeg : p.natDegree = n) (horth : ∀ j < n, measurePolyInner μ p (X ^ j) = 0) : P n = p := by
  let r : ℝ[X] := p - P n
  have hp_c : p.coeff n = 1 := by simpa [leadingCoeff, hdeg] using hmon.leadingCoeff
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    simpa [r, hp_c] using degree_sub_C_mul_lt_of' hP.monic hP.natDegree hdeg.le
  have hr_ortho : measurePolyInner μ r r = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_nat : r.natDegree < n := by
        rw [degree_eq_natDegree hr0] at hr_deg; exact WithBot.coe_lt_coe.mp hr_deg
      conv_lhs => arg 3; rw [r.as_sum_range_C_mul_X_pow' hr_nat]
      rw [measurePolyInner_sum_right hP.integrable_pow]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjn := mem_range.mp hj
        have hxj : (X ^ j : ℝ[X]).natDegree < n := by rw [natDegree_X_pow]; exact hjn
        rw [measurePolyInner_C_mul_right, measurePolyInner_sub_left hP.integrable_pow,
          horth j hjn, measurePolyInner_comm, hP.ortho_of_natDegree_lt hxj, sub_zero, mul_zero]
  have hr0 : r = 0 := by
    by_contra hne
    exact (hP.normSq_pos_of_ne_zero hne).ne' (measurePolyNormSq_eq_inner μ r ▸ hr_ortho)
  exact (sub_eq_zero.mp hr0).symm

/-- Identification lemma for Sobolev orthogonal polynomials via orthogonality to `X^j` (`j < n`). -/
theorem IsSobolevOrthogonalSeq.eq_of_ortho_pow_lt {μ : Measure ℝ} {a M N : ℝ}
    {Q : ℕ → ℝ[X]} (hQ : IsSobolevOrthogonalSeq μ a M N Q)
    (hpos : ∀ r : ℝ[X], r ≠ 0 → 0 < sobolevNormSq μ a M N r)
    {n : ℕ} {q : ℝ[X]} (hmon : q.Monic) (hdeg : q.natDegree = n)
    (horth : ∀ j < n, sobolevInner μ a M N q (X ^ j) = 0) : Q n = q := by
  let r : ℝ[X] := q - Q n
  have hq_c : q.coeff n = 1 := by simpa [leadingCoeff, hdeg] using hmon.leadingCoeff
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    simpa [r, hq_c] using degree_sub_C_mul_lt_of' hQ.monic hQ.natDegree hdeg.le
  have hr_ortho : sobolevInner μ a M N r r = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_nat : r.natDegree < n := by
        rw [degree_eq_natDegree hr0] at hr_deg; exact WithBot.coe_lt_coe.mp hr_deg
      conv_lhs => arg 6; rw [r.as_sum_range_C_mul_X_pow' hr_nat]
      rw [sobolevInner_sum_right hQ.integrable_pow]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjn := mem_range.mp hj
        have hxj : (X ^ j : ℝ[X]).natDegree < n := by rw [natDegree_X_pow]; exact hjn
        rw [sobolevInner_C_mul_right, sobolevInner_sub_left hQ.integrable_pow,
          horth j hjn, hQ.ortho_of_natDegree_lt_right hxj, sub_zero, mul_zero]
  have hr0 : r = 0 := by
    by_contra hne; exact (hpos r hne).ne' (sobolevNormSq_def μ a M N r ▸ hr_ortho)
  exact (sub_eq_zero.mp hr0).symm

/-- Monic Gram–Schmidt polynomial sequence associated with a measure `μ`. -/
def gramSchmidtMonicPoly (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ k ∈ (range n).attach,
    C (measurePolyInner μ (X ^ n) (gramSchmidtMonicPoly μ k.1) /
        measurePolyNormSq μ (gramSchmidtMonicPoly μ k.1)) *
      gramSchmidtMonicPoly μ k.1
termination_by n
decreasing_by exact mem_range.mp k.2

private lemma gramSchmidtMonicPoly_eq (μ : Measure ℝ) (n : ℕ) :
    gramSchmidtMonicPoly μ n = X ^ n - ∑ k ∈ range n,
      C (measurePolyInner μ (X ^ n) (gramSchmidtMonicPoly μ k) /
          measurePolyNormSq μ (gramSchmidtMonicPoly μ k)) *
        gramSchmidtMonicPoly μ k := by
  conv_lhs => rw [gramSchmidtMonicPoly]
  rw [Finset.sum_attach (range n) fun k ↦ C (measurePolyInner μ (X ^ n)
    (gramSchmidtMonicPoly μ k) / measurePolyNormSq μ (gramSchmidtMonicPoly μ k)) *
    gramSchmidtMonicPoly μ k]

private lemma gramSchmidtMonicPoly_props {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < measurePolyNormSq μ p) :
    ∀ n : ℕ, (gramSchmidtMonicPoly μ n).Monic ∧ (gramSchmidtMonicPoly μ n).natDegree = n ∧
        ∀ m < n, measurePolyInner μ (gramSchmidtMonicPoly μ n) (gramSchmidtMonicPoly μ m) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have htail_deg : (∑ k ∈ range n, C (measurePolyInner μ (X ^ n) (gramSchmidtMonicPoly μ k) /
          measurePolyNormSq μ (gramSchmidtMonicPoly μ k)) *
          gramSchmidtMonicPoly μ k).degree < (n : WithBot ℕ) := by
      refine (degree_sum_le (range n) _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
      have hkn := mem_range.mp hk
      refine (degree_C_mul_le_self' _ _).trans_lt ?_
      rw [degree_eq_natDegree (ih k hkn).1.ne_zero, (ih k hkn).2.1]
      exact WithBot.coe_lt_coe.mpr hkn
    have hlt_x := htail_deg.trans_eq (degree_X_pow (R := ℝ) n).symm
    have hmon : (gramSchmidtMonicPoly μ n).Monic := by
      rw [gramSchmidtMonicPoly_eq]; exact (monic_X_pow n).sub_of_left hlt_x
    have hnat : (gramSchmidtMonicPoly μ n).natDegree = n := natDegree_eq_of_degree_eq_some (by
      rw [gramSchmidtMonicPoly_eq, degree_sub_eq_left_of_degree_lt hlt_x, degree_X_pow])
    have horth : ∀ m < n,
        measurePolyInner μ (gramSchmidtMonicPoly μ n) (gramSchmidtMonicPoly μ m) = 0 := by
      intro m hmn
      rw [gramSchmidtMonicPoly_eq, measurePolyInner_sub_left hpow,
        measurePolyInner_sum_left hpow, Finset.sum_eq_single m]
      · have hm_pos := (hpos _ (ih m hmn).1.ne_zero).ne'
        rw [measurePolyInner_C_mul_left, ← measurePolyNormSq_eq_inner,
          div_mul_cancel₀ _ hm_pos, sub_self]
      · intro k hk hkm; rw [measurePolyInner_C_mul_left]
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · rw [measurePolyInner_comm μ (gramSchmidtMonicPoly μ k) (gramSchmidtMonicPoly μ m),
            (ih m hmn).2.2 k hlt, mul_zero]
        · rw [(ih k (mem_range.mp hk)).2.2 m hgt, mul_zero]
      · intro hnot; exact absurd (mem_range.mpr hmn) hnot
    exact ⟨hmon, hnat, horth⟩

/-- Gram–Schmidt produces a genuine `IsMonicOrthogonalSeq`. -/
theorem isMonicOrthogonalSeq_gramSchmidtMonicPoly {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < measurePolyNormSq μ p) :
    IsMonicOrthogonalSeq μ (gramSchmidtMonicPoly μ) where
  monic n := (gramSchmidtMonicPoly_props hpow hpos n).1
  natDegree n := (gramSchmidtMonicPoly_props hpow hpos n).2.1
  integrable_pow := hpow
  ortho m n hmn := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [measurePolyInner_comm]; exact (gramSchmidtMonicPoly_props hpow hpos n).2.2 m hlt
    · exact (gramSchmidtMonicPoly_props hpow hpos m).2.2 n hgt
  normSq_pos n := hpos _ (gramSchmidtMonicPoly_props hpow hpos n).1.ne_zero

/-- The modified measure `quadModMeasure (jacobiMeasure 0 0) (-2)` vanishes outside `[-1, 1]`. -/
theorem quadModMeasure_jacobiZeroZero_compl_Icc :
    quadModMeasure (jacobiMeasure 0 0) (-2) (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [quadModMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  exact setLIntegral_measure_zero _ _ (jacobiMeasure_compl_Icc 0 0)

/-- Strict positivity of `measurePolyNormSq (quadModMeasure (jacobiMeasure 0 0) (-2)) p`. -/
theorem measurePolyNormSq_quadMod_jacobiZeroZero_pos {p : ℝ[X]} (hp : p ≠ 0) :
    0 < measurePolyNormSq (quadModMeasure (jacobiMeasure 0 0) (-2)) p := by
  have hB := isMonicOrthogonalSeq_jacobiMeasure (α := 0) (β := 0) (by norm_num) (by norm_num)
  have hpos := hB.normSq_pos_of_ne_zero (mul_ne_zero (X_sub_C_ne_zero (-2)) hp)
  have heq : measurePolyNormSq (quadModMeasure (jacobiMeasure 0 0) (-2)) p =
      measurePolyNormSq (jacobiMeasure 0 0) ((X - C (-2 : ℝ)) * p) := by
    rw [measurePolyNormSq_eq_inner, measurePolyInner_quadModMeasure, measurePolyNormSq_eq_inner,
      sq, mul_assoc, measurePolyInner_mul_left]
  rwa [heq]

private lemma jacobiZeroZero_inner_deg8 (p q : ℝ[X]) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ)
    (hp : ∀ x : ℝ, (p * q).eval x = c0 + c1 * x ^ 1 + c2 * x ^ 2 + c3 * x ^ 3 +
      c4 * x ^ 4 + c5 * x ^ 5 + c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8) :
    measurePolyInner (jacobiMeasure 0 0) p q =
      2 * c0 + 2 / 3 * c2 + 2 / 5 * c4 + 2 / 7 * c6 + 2 / 9 * c8 := by
  rw [measurePolyInner_def, integral_jacobiMeasure_eq_intervalIntegral]
  have heq : (fun x : ℝ ↦ jacobiWeight 0 0 x * (p.eval x * q.eval x)) = fun x : ℝ ↦
      c0 + c1 * x ^ 1 + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 +
        c5 * x ^ 5 + c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8 := by
    ext x
    rw [jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, ← eval_mul, hp x]
  rw [heq]
  have hi : ∀ (k : ℕ) (c : ℝ), IntervalIntegrable (fun x : ℝ ↦ c * x ^ k) volume (-1) 1 :=
    fun k c ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable (-1) 1
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have h01 := h0.add (hi 1 c1); have h02 := h01.add (hi 2 c2); have h03 := h02.add (hi 3 c3)
  have h04 := h03.add (hi 4 c4); have h05 := h04.add (hi 5 c5); have h06 := h05.add (hi 6 c6)
  rw [intervalIntegral.integral_add (h06.add (hi 7 c7)) (hi 8 c8),
    intervalIntegral.integral_add h06 (hi 7 c7), intervalIntegral.integral_add h05 (hi 6 c6),
    intervalIntegral.integral_add h04 (hi 5 c5), intervalIntegral.integral_add h03 (hi 4 c4),
    intervalIntegral.integral_add h02 (hi 3 c3), intervalIntegral.integral_add h01 (hi 2 c2),
    intervalIntegral.integral_add h0 (hi 1 c1)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
  norm_num; ring

private lemma quad_monic_natDegree (b c : ℝ) :
    (X ^ 2 + C b * X + C c).Monic ∧ (X ^ 2 + C b * X + C c).natDegree = 2 := by
  have hdeg : (-(C b * X + C c)).degree < (X ^ 2 : ℝ[X]).degree := by
    rw [degree_neg, degree_X_pow]
    exact ((degree_add_le _ _).trans (max_le (degree_C_mul_X_le _)
      (degree_C_le.trans (by norm_num)))).trans_lt (by norm_num)
  have heq : X ^ 2 + C b * X + C c = X ^ 2 - -(C b * X + C c) := by ring
  refine ⟨heq ▸ (monic_X_pow 2).sub_of_left hdeg, natDegree_eq_of_degree_eq_some ?_⟩
  rw [heq, degree_sub_eq_left_of_degree_lt hdeg, degree_X_pow]

private lemma cubic_monic_natDegree (a b c : ℝ) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by
  have hdeg : (-(C a * X ^ 2 + C b * X + C c)).degree < (X ^ 3 : ℝ[X]).degree := by
    rw [degree_neg, degree_X_pow]
    exact ((degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
      (degree_C_mul_X_pow_le 2 _) ((degree_C_mul_X_le _).trans (by norm_num))))
      (degree_C_le.trans (by norm_num)))).trans_lt (by norm_num)
  have heq : X ^ 3 + C a * X ^ 2 + C b * X + C c = X ^ 3 - -(C a * X ^ 2 + C b * X + C c) := by
    ring
  refine ⟨heq ▸ (monic_X_pow 3).sub_of_left hdeg, natDegree_eq_of_degree_eq_some ?_⟩
  rw [heq, degree_sub_eq_left_of_degree_lt hdeg, degree_X_pow]

private noncomputable def exP1 : ℝ[X] := X - C (4 / 13 : ℝ)
private noncomputable def exP2 : ℝ[X] := X ^ 2 + C (-64 / 219 : ℝ) * X + C (-289 / 1095 : ℝ)
private noncomputable def exPgg2 : ℝ[X] := X ^ 2 - C (1 / 3 : ℝ)
private noncomputable def exQ3 : ℝ[X] :=
  X ^ 3 + C (30234684 / 12768169 : ℝ) * X ^ 2 +
    C (-50658954 / 89377183 : ℝ) * X + C (-92050596 / 89377183 : ℝ)

private lemma monicJacobiPoly_zero_zero_two_eq : monicJacobiPoly 0 0 2 = exPgg2 := by
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure (α := 0) (β := 0) (by norm_num) (by norm_num)
  refine hPgg.eq_of_ortho_pow_lt (monic_X_pow_sub_C _ (by norm_num))
    (by rw [exPgg2, natDegree_sub_C, natDegree_X_pow]) fun j hj ↦ ?_
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [jacobiZeroZero_inner_deg8 _ _ (-1 / 3) 0 1 0 0 0 0 0 0 (fun x ↦ by simp [exPgg2]; ring)]
    norm_num
  · rw [jacobiZeroZero_inner_deg8 _ _ 0 (-1 / 3) 0 1 0 0 0 0 0 (fun x ↦ by simp [exPgg2]; ring)]
    norm_num

private lemma exP1_ortho_one :
    measurePolyInner (quadModMeasure (jacobiMeasure 0 0) (-2)) exP1 (X ^ 0) = 0 := by
  rw [measurePolyInner_quadModMeasure, jacobiZeroZero_inner_deg8 _ _
    (-16 / 13) (36 / 13) (48 / 13) 1 0 0 0 0 0 (fun x ↦ by simp [exP1]; ring)]
  norm_num

private lemma exP2_ortho_lt (j : ℕ) (hj : j < 2) :
    measurePolyInner (quadModMeasure (jacobiMeasure 0 0) (-2)) exP2 (X ^ j) = 0 := by
  rw [measurePolyInner_quadModMeasure]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [jacobiZeroZero_inner_deg8 _ _ (-1156 / 1095) (-812 / 365) (937 / 365) (812 / 219) 1
      0 0 0 0 (fun x ↦ by simp [exP2]; ring)]; norm_num
  · rw [jacobiZeroZero_inner_deg8 _ _ 0 (-1156 / 1095) (-812 / 365) (937 / 365) (812 / 219) 1
      0 0 0 (fun x ↦ by simp [exP2]; ring)]; norm_num

private lemma exQ3_quad_eval (x : ℝ) :
    ((X - C (-2 : ℝ)) ^ 2 * exQ3).eval x =
      (-368202384 / 89377183 : ℝ) + (-570838200 / 89377183 : ℝ) * x ^ 1 +
        (551884740 / 89377183 : ℝ) * x ^ 2 + (1153420930 / 89377183 : ℝ) * x ^ 3 +
        (81307360 / 12768169 : ℝ) * x ^ 4 + 1 * x ^ 5 := by simp [exQ3]; ring

private lemma exQ3_sobolev_ortho_lt (j : ℕ) (hj : j < 3) :
    sobolevInner (quadModMeasure (jacobiMeasure 0 0) (-2)) (-2) 1 1 exQ3 (X ^ j) = 0 := by
  rw [sobolevInner_def, measurePolyInner_quadModMeasure]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [jacobiZeroZero_inner_deg8 _ _ (-368202384 / 89377183) (-570838200 / 89377183)
      (551884740 / 89377183) (1153420930 / 89377183) (81307360 / 12768169) 1 0 0 0
      (fun x ↦ by rw [eval_mul, exQ3_quad_eval]; simp)]
    simp [exQ3]; norm_num
  · rw [jacobiZeroZero_inner_deg8 _ _ 0 (-368202384 / 89377183) (-570838200 / 89377183)
      (551884740 / 89377183) (1153420930 / 89377183) (81307360 / 12768169) 1 0 0
      (fun x ↦ by rw [eval_mul, exQ3_quad_eval]; simp; ring)]
    simp [exQ3]; norm_num
  · rw [jacobiZeroZero_inner_deg8 _ _ 0 0 (-368202384 / 89377183) (-570838200 / 89377183)
      (551884740 / 89377183) (1153420930 / 89377183) (81307360 / 12768169) 1 0
      (fun x ↦ by rw [eval_mul, exQ3_quad_eval]; simp; ring)]
    simp [exQ3]; norm_num

private lemma exQ3_eq {Q : ℕ → ℝ[X]}
    (hQ : IsSobolevOrthogonalSeq (quadModMeasure (jacobiMeasure 0 0) (-2)) (-2) 1 1 Q) :
    Q 3 = exQ3 := by
  have hm := cubic_monic_natDegree (30234684 / 12768169 : ℝ) (-50658954 / 89377183 : ℝ)
    (-92050596 / 89377183 : ℝ)
  refine hQ.eq_of_ortho_pow_lt (fun r hr ↦ ?_) hm.1 hm.2 exQ3_sobolev_ortho_lt
  rw [sobolevNormSq_eq]
  nlinarith [measurePolyNormSq_quadMod_jacobiZeroZero_pos hr,
    sq_nonneg (r.eval (-2)), sq_nonneg (r.derivative.eval (-2))]

/-- **Counterexample witness (lower-term nonvanishing)**: on `μ_gg = jacobiMeasure 0 0` and
`μ = quadModMeasure μ_gg (-2)` with `a = -2 ∉ [-1, 1]` and `M = N = 1`, for any monic Sobolev
orthogonal sequence `Q` at degree `n = 3`, the `k = 0 = n - 3` projection coefficient of
`(X - C (-2)) ^ 2 * Q 3` against `P_gg 0 = monicJacobiPoly 0 0 0` is strictly nonzero. -/
theorem erratum_thm31_lower_term_nonzero {Q : ℕ → ℝ[X]}
    (hQ : IsSobolevOrthogonalSeq (quadModMeasure (jacobiMeasure 0 0) (-2)) (-2) 1 1 Q) :
    (-2 : ℝ) ∉ Icc (-1 : ℝ) 1 ∧ quadModMeasure (jacobiMeasure 0 0) (-2) (Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      measurePolyInner (jacobiMeasure 0 0) ((X - C (-2 : ℝ)) ^ 2 * Q 3)
        (monicJacobiPoly 0 0 0) ≠ 0 := by
  refine ⟨by norm_num, quadModMeasure_jacobiZeroZero_compl_Icc, ?_⟩
  rw [exQ3_eq hQ, ← measurePolyInner_quadModMeasure, monicJacobiPoly_zero]
  have hinner : measurePolyInner (quadModMeasure (jacobiMeasure 0 0) (-2)) exQ3 1 =
      -(exQ3.eval (-2)) := by
    have h0 := exQ3_sobolev_ortho_lt 0 (by omega); rw [sobolevInner_def] at h0; simp at h0; linarith
  rw [hinner]; simp [exQ3]; norm_num

/-- **Counterexample witness (sign mismatch)**: on `μ_gg = jacobiMeasure 0 0` and
`μ = quadModMeasure μ_gg (-2)` with `a = -2 ∉ [-1, 1]` and `M = N = 1`, at `n = 3` and
`k = 2 = n - 1`, the source paper's `- C_2` sign in the `α_{n+1, n-1}` numerator differs strictly
from the true `μ_{gg}`-inner product (with `+ C_2`). -/
theorem erratum_thm31_sign_mismatch {P Q : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq (quadModMeasure (jacobiMeasure 0 0) (-2)) P)
    (hQ : IsSobolevOrthogonalSeq (quadModMeasure (jacobiMeasure 0 0) (-2)) (-2) 1 1 Q) :
    let μ := quadModMeasure (jacobiMeasure 0 0) (-2)
    let P_gg := monicJacobiPoly 0 0
    let B2 := geronimusB μ P P_gg 2
    let C2 := geronimusC μ P P_gg 2
    let paperNumerator :=
      -1 * (Q 3).eval (-2) * ((P 2).eval (-2) + B2 * (P 1).eval (-2) - C2 * (P 0).eval (-2)) -
        1 * (Q 3).derivative.eval (-2) *
          ((P 2).derivative.eval (-2) + B2 * (P 1).derivative.eval (-2) -
            C2 * (P 0).derivative.eval (-2))
    measurePolyInner (jacobiMeasure 0 0) ((X - C (-2 : ℝ)) ^ 2 * Q 3) (P_gg 2) ≠
      paperNumerator := by
  have hP0 : P 0 = 1 := hP.zero_eq_one
  have hP1 : P 1 = exP1 := hP.eq_of_ortho_pow_lt (monic_X_sub_C _) (natDegree_X_sub_C _)
    fun j hj ↦ by rw [show j = 0 by omega]; exact exP1_ortho_one
  have hm2 := quad_monic_natDegree (-64 / 219 : ℝ) (-289 / 1095 : ℝ)
  have hP2 : P 2 = exP2 := hP.eq_of_ortho_pow_lt hm2.1 hm2.2 exP2_ortho_lt
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure (α := 0) (β := 0) (by norm_num) (by norm_num)
  have hquad := measurePolyInner_quadModMeasure (jacobiMeasure 0 0) (-2)
  have hexp_gg2 := geronimus_three_term_expansion hP hPgg hquad 2
  have hdecomp : exPgg2 = exP2 + C (64 / 219 : ℝ) * exP1 + C (4 / 195 : ℝ) * 1 := by
    simp only [exPgg2, exP2, exP1, mul_sub, ← map_mul]
    have hc1 : C (-64 / 219 : ℝ) + C (64 / 219 : ℝ) = 0 := by rw [← map_add]; norm_num
    have hc2 : C (-289 / 1095 : ℝ) - C (64 / 219 * (4 / 13 : ℝ)) + C (4 / 195 : ℝ) =
        -C (1 / 3 : ℝ) := by rw [← map_sub, ← map_add, ← map_neg]; congr 1; norm_num
    linear_combination -X * hc1 - hc2
  have hdiff_BC :
      C (geronimusB (quadModMeasure (jacobiMeasure 0 0) (-2)) P (monicJacobiPoly 0 0) 2 -
          64 / 219) * exP1 +
        C (geronimusC (quadModMeasure (jacobiMeasure 0 0) (-2)) P (monicJacobiPoly 0 0) 2 -
          4 / 195) * 1 = 0 := by
    rw [monicJacobiPoly_zero_zero_two_eq, hP2, hP1, hP0] at hexp_gg2
    simp only [map_sub]; linear_combination hexp_gg2.symm + hdecomp
  have hB2 : geronimusB (quadModMeasure (jacobiMeasure 0 0) (-2)) P (monicJacobiPoly 0 0) 2 =
      64 / 219 := by
    have hi := congrArg (fun r ↦ measurePolyInner (quadModMeasure (jacobiMeasure 0 0) (-2)) r exP1)
      hdiff_BC
    rw [measurePolyInner_add_left hP.integrable_pow, measurePolyInner_C_mul_left,
      measurePolyInner_C_mul_left, measurePolyInner_zero_left, ← hP1, ← hP0,
      hP.ortho (by omega : 0 ≠ 1), mul_zero, add_zero, ← measurePolyNormSq_eq_inner] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (hP.normSq_ne_zero 1))
  have hC2 : geronimusC (quadModMeasure (jacobiMeasure 0 0) (-2)) P (monicJacobiPoly 0 0) 2 =
      4 / 195 := by
    have hi := congrArg (fun r ↦ measurePolyInner (quadModMeasure (jacobiMeasure 0 0) (-2)) r 1)
      hdiff_BC
    rw [measurePolyInner_add_left hP.integrable_pow, measurePolyInner_C_mul_left,
      measurePolyInner_C_mul_left, measurePolyInner_zero_left, ← hP1, ← hP0,
      hP.ortho (by omega : 1 ≠ 0), mul_zero, zero_add, ← measurePolyNormSq_eq_inner] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (hP.normSq_ne_zero 0))
  have hlhs : measurePolyInner (quadModMeasure (jacobiMeasure 0 0) (-2)) (Q 3)
      (monicJacobiPoly 0 0 2) = -1 * (Q 3).eval (-2) * (monicJacobiPoly 0 0 2).eval (-2) -
        1 * (Q 3).derivative.eval (-2) * (monicJacobiPoly 0 0 2).derivative.eval (-2) :=
    hQ.measurePolyInner_std_of_degree_lt
      (by rw [hPgg.degree_eq 2]; exact WithBot.coe_lt_coe.mpr (by omega))
  dsimp only
  rw [← hquad, hlhs, hB2, hC2, exQ3_eq hQ, hP2, hP1, hP0, monicJacobiPoly_zero_zero_two_eq]
  simp [exQ3, exP2, exP1, exPgg2]; norm_num

/-- Closed intended-domain witness combining `gramSchmidtMonicPoly` and `sobolevPoly` on
`μ = quadModMeasure (jacobiMeasure 0 0) (-2)` (`a = -2 ∉ [-1, 1]`, `M = N = 1`) to inhabit both
counterexample conclusions without free sequence assumptions. -/
theorem erratum_thm31_concrete_witness :
    ∃ (μ μ_gg : Measure ℝ) (P P_gg Q : ℕ → ℝ[X]),
      IsMonicOrthogonalSeq μ P ∧ IsMonicOrthogonalSeq μ_gg P_gg ∧
      IsSobolevOrthogonalSeq μ (-2) 1 1 Q ∧
      (∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C (-2 : ℝ)) ^ 2 * p) q) ∧
      (-2 : ℝ) ∉ Icc (-1 : ℝ) 1 ∧ μ (Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      measurePolyInner μ_gg ((X - C (-2 : ℝ)) ^ 2 * Q 3) (P_gg 0) ≠ 0 ∧
      measurePolyInner μ_gg ((X - C (-2 : ℝ)) ^ 2 * Q 3) (P_gg 2) ≠
        (-1 * (Q 3).eval (-2) *
          ((P 2).eval (-2) + geronimusB μ P P_gg 2 * (P 1).eval (-2) -
            geronimusC μ P P_gg 2 * (P 0).eval (-2)) -
        1 * (Q 3).derivative.eval (-2) *
          ((P 2).derivative.eval (-2) + geronimusB μ P P_gg 2 * (P 1).derivative.eval (-2) -
            geronimusC μ P P_gg 2 * (P 0).derivative.eval (-2))) := by
  let μ_gg : Measure ℝ := jacobiMeasure 0 0
  let μ : Measure ℝ := quadModMeasure μ_gg (-2)
  have hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ :=
    integrable_pow_quadModMeasure (integrable_pow_jacobiMeasure (by norm_num) (by norm_num)) (-2)
  let P := gramSchmidtMonicPoly μ
  have hP : IsMonicOrthogonalSeq μ P := isMonicOrthogonalSeq_gramSchmidtMonicPoly hpow
    (fun _ hp ↦ measurePolyNormSq_quadMod_jacobiZeroZero_pos hp)
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure (α := 0) (β := 0) (by norm_num) (by norm_num)
  let Q := sobolevPoly μ P (-2) 1 1
  have hQ : IsSobolevOrthogonalSeq μ (-2) 1 1 Q :=
    isSobolevOrthogonalSeq_sobolevPoly hP (-2) zero_le_one zero_le_one
  refine ⟨μ, μ_gg, P, monicJacobiPoly 0 0, Q, hP, hPgg, hQ,
    measurePolyInner_quadModMeasure μ_gg (-2), ?_⟩
  have h1 := erratum_thm31_lower_term_nonzero hQ
  have h2 := erratum_thm31_sign_mismatch hP hQ
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

end Papers.arxiv_2604_10276
