module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn A. Steinke, Luis M. B. Varona,
   "Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph
   powers", arXiv:2601.01962, https://arxiv.org/abs/2601.01962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01962.JohnsonKneserSpectra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 4): Eberlein Recurrence Relations and Dynamic Programming Algorithms

Formalizes the second half of Section 4 (`\label{section:4}`, `main.tex:624-728`) of
Finn A. Steinke and Luis M. B. Varona, *"Efficient spectral bounds on the chromatic number of
Hamming, Johnson, and Kneser graph powers"* (`arXiv:2601.01962v1`):

1. **Eberlein recurrence relations**: coefficient sequences
   `eberleinAlpha n k i` ($\alpha_i = (n - k - i + 1)(k - i + 1)$) and `eberleinBeta n x`
   ($\beta_x = x(n - x + 1)$), base-case identity $\mathcal{E}_1(x; n, k) = \alpha_1 - \beta_x$
   (`main.tex:640`), two-term $x = 0$ recurrence (`eberleinPoly_recurrence_zero`), and three-term
   general recurrence (`eberleinPoly_recurrence`) proved via an explicit Zeilberger telescoping
   certificate under standard Lean axioms.
2. **Dynamic programming for Johnson graph powers**: four-array state
   `JohnsonDPState k` (`eberPrev`, `eberCurr`, `temp`, `lam`), iteration step `johnsonDPStep`,
   execution `johnsonDPRun`, algorithm `johnsonHoffmanDP`, loop-invariant verification, exact
   agreement with Theorem 4.5(i), chromatic soundness on $J(n, k)^p$, and $O(kp)$ time / $O(k)$
   space accounting independent of $n$.
3. **Dynamic programming for Kneser graph powers**: preimage-filtered step
   `kneserDPStep`, execution `kneserDPRun`, algorithm `kneserHoffmanDP`, loop-invariant
   verification, exact agreement with Theorem 4.5(ii), chromatic soundness on $K(n, k)^p$, and
   $O(k^2)$ time / $O(k)$ space accounting independent of $n$ and $p$.

## Main declarations

- `eberleinAlpha`, `eberleinBeta`, `eberleinPoly_one_eq_alpha_sub_beta`,
  `eberleinPoly_recurrence_zero`, `eberleinPoly_recurrence`, `eberleinPoly_recurrence_natCast`
- `JohnsonDPState`, `johnsonDPStep`, `johnsonDPRun`, `johnsonHoffmanDP`,
  `johnsonDPRun_invariant`, `johnsonHoffmanDP_eq_closed_form`,
  `johnsonHoffmanDP_le_chromaticNumber`, `johnsonDPStepUpdates`, `johnsonDPSpaceCells`,
  `johnsonDPStepUpdates_bound`
- `kneserDPStep`, `kneserDPRun`, `kneserHoffmanDP`, `kneserDPRun_invariant`,
  `kneserHoffmanDP_eq_closed_form`, `kneserHoffmanDP_le_chromaticNumber`,
  `kneserDPStepUpdates`, `kneserDPSpaceCells`, `kneserDPStepUpdates_bound`

## Source correspondence

- `main.tex:626-640`: `eberleinAlpha`, `eberleinBeta`,
  `eberleinPoly_one_eq_alpha_sub_beta`, `eberleinPoly_recurrence_zero`, `eberleinPoly_recurrence`,
  `eberleinPoly_recurrence_natCast`.
- `main.tex:644-682`: `JohnsonDPState`, `johnsonDPStep`, `johnsonDPRun`,
  `johnsonHoffmanDP`, `johnsonDPRun_invariant`, `johnsonHoffmanDP_eq_closed_form`,
  `johnsonHoffmanDP_le_chromaticNumber`, `johnsonDPStepUpdates`, `johnsonDPSpaceCells`,
  `johnsonDPStepUpdates_bound`.
- `main.tex:686-726`: `kneserDPStep`, `kneserDPRun`, `kneserHoffmanDP`,
  `kneserDPRun_invariant`, `kneserHoffmanDP_eq_closed_form`,
  `kneserHoffmanDP_le_chromaticNumber`, `kneserDPStepUpdates`, `kneserDPSpaceCells`,
  `kneserDPStepUpdates_bound`.

## Formalization Notes

None in Lemma 4.6, Algorithm 4.7, or Algorithm 4.8.
-/

public section

namespace Papers.arxiv_2601_01962

open SimpleGraph

/-! ### 1. Three-Term Recurrence Relations for Eberlein Polynomials -/

/-- Recurrence coefficient $\alpha_i = (n - k - i + 1)(k - i + 1)$ of Lemma 4.6. -/
def eberleinAlpha (n k i : ℕ) : ℝ :=
  ((n : ℝ) - (k : ℝ) - (i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) + 1)

/-- Recurrence coefficient $\beta_x = x(n - x + 1)$ of Lemma 4.6. -/
def eberleinBeta (n : ℕ) (x : ℝ) : ℝ :=
  x * ((n : ℝ) - x + 1)

/-- Base-case identity $\mathcal{E}_1(x; n, k) = \alpha_1 - \beta_x$ (`main.tex:640`). -/
theorem eberleinPoly_one_eq_alpha_sub_beta (x : ℝ) (n k : ℕ) :
    eberleinPoly 1 x n k = eberleinAlpha n k 1 - eberleinBeta n x := by
  rw [eberleinPoly_one]
  dsimp only [eberleinAlpha, eberleinBeta]
  push_cast
  ring

private lemma ring_choose_mul_succ_real (z : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.choose z (m + 1) = (z - (m : ℝ)) * Ring.choose z m := by
  have h := Ring.choose_smul_choose z (n := m + 1) (k := m) (Nat.le_succ m)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  linarith

private lemma ring_choose_mul_two_succ_real (z : ℝ) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) * Ring.choose z (r + 2) =
      (z - (r : ℝ) - 1) * (z - (r : ℝ)) * Ring.choose z r := by
  have h1 := ring_choose_mul_succ_real z (r + 1)
  have h2 := ring_choose_mul_succ_real z r
  have hr1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  calc ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) * Ring.choose z (r + 2)
      = ((r + 1 : ℕ) : ℝ) * (((r + 1 + 1 : ℕ) : ℝ) * Ring.choose z (r + 1 + 1)) := by ring
    _ = ((r + 1 : ℕ) : ℝ) * ((z - ((r + 1 : ℕ) : ℝ)) * Ring.choose z (r + 1)) := by rw [h1]
    _ = (z - (r : ℝ) - 1) * (((r + 1 : ℕ) : ℝ) * Ring.choose z (r + 1)) := by
        rw [hr1]
        ring
    _ = (z - (r : ℝ) - 1) * (z - (r : ℝ)) * Ring.choose z r := by
        rw [h2]
        ring

/-- **Lemma 4.6(i)**: Recurrence relation at $x = 0$:
$\mathcal{E}_i(0; n, k) = \frac{\alpha_i}{i^2} \cdot \mathcal{E}_{i-1}(0; n, k)$ for all
`1 ≤ i ≤ k` and `k ≤ n`. -/
theorem eberleinPoly_recurrence_zero {n k i : ℕ} (_hk : 1 ≤ k) (hn : k ≤ n) (hi : 1 ≤ i)
    (_hik : i ≤ k) :
    eberleinPoly i 0 n k =
      (eberleinAlpha n k i / ((i : ℝ) ^ 2)) * eberleinPoly (i - 1) 0 n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hm1_ne : (((m + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
  rw [eberleinPoly_at_zero hn, eberleinPoly_at_zero hn,
    ← Ring.choose_natCast, ← Ring.choose_natCast, ← Ring.choose_natCast, ← Ring.choose_natCast]
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hn
  rw [hnk]
  have habs1 := ring_choose_mul_succ_real (k : ℝ) m
  have habs2 := ring_choose_mul_succ_real ((n : ℝ) - (k : ℝ)) m
  rw [div_mul_eq_mul_div, eq_div_iff hm1_ne]
  calc Ring.choose (k : ℝ) (m + 1) * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1) *
        (((m + 1 : ℕ) : ℝ) ^ 2)
      = (((m + 1 : ℕ) : ℝ) * Ring.choose (k : ℝ) (m + 1)) *
          (((m + 1 : ℕ) : ℝ) * Ring.choose ((n : ℝ) - (k : ℝ)) (m + 1)) := by ring
    _ = ((k : ℝ) - (m : ℝ)) * Ring.choose (k : ℝ) m *
          (((n : ℝ) - (k : ℝ) - (m : ℝ)) * Ring.choose ((n : ℝ) - (k : ℝ)) m) := by
        rw [habs1, habs2]
    _ = eberleinAlpha n k (m + 1) *
          (Ring.choose (k : ℝ) m * Ring.choose ((n : ℝ) - (k : ℝ)) m) := by
        dsimp only [eberleinAlpha]
        push_cast
        ring

/-- **Lemma 4.6(ii) (`\label{lemma:4.6}`, Polynomial Form)**: Three-term recurrence relation for
Eberlein polynomials for all `2 ≤ i` and any real argument `x : ℝ`:
$\mathcal{E}_i(x; n, k) = \frac{\alpha_i - \beta_x + (i - 1)^2}{i^2} \mathcal{E}_{i-1}(x; n, k)
- \frac{\alpha_{i-1}}{i^2} \mathcal{E}_{i-2}(x; n, k)$. -/
theorem eberleinPoly_recurrence {n k i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    eberleinPoly i x n k =
      ((eberleinAlpha n k i - eberleinBeta n x + ((i : ℝ) - 1) ^ 2) / ((i : ℝ) ^ 2)) *
          eberleinPoly (i - 1) x n k -
        (eberleinAlpha n k (i - 1) / ((i : ℝ) ^ 2)) * eberleinPoly (i - 2) x n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hi_sub1 : d + 2 - 1 = d + 1 := by omega
  have hi_sub2 : d + 2 - 2 = d := by omega
  rw [hi_sub1, hi_sub2]
  have hd2_ne : (((d + 2 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
  suffices hlin : (((d + 2 : ℕ) : ℝ) ^ 2) * eberleinPoly (d + 2) x n k -
      (eberleinAlpha n k (d + 2) - eberleinBeta n x + (((d + 2 : ℕ) : ℝ) - 1) ^ 2) *
        eberleinPoly (d + 1) x n k +
      eberleinAlpha n k (d + 1) * eberleinPoly d x n k = 0 by
    field_simp [hd2_ne]
    linarith
  let A : ℝ := (k : ℝ) - x
  let B : ℝ := (n : ℝ) - (k : ℝ) - x
  let term (m t : ℕ) : ℝ :=
    if t ≤ m then
      (-1 : ℝ) ^ t * Ring.choose x t * Ring.choose A (m - t) * Ring.choose B (m - t)
    else 0
  have hsum_term : ∀ m ≤ d + 2,
      (∑ t ∈ Finset.range (d + 3), term m t) = eberleinPoly m x n k := by
    intro m hm
    rw [eberleinPoly_def]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) ?_).symm.trans ?_
    · intro t _ hnot
      have htm : ¬ t ≤ m := by
        simp only [Finset.mem_range] at hnot
        omega
      simp [term, htm]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp [term, htm, A, B]
  let cert (t : ℕ) : ℝ :=
    if t ≤ d + 2 then
      -((-1 : ℝ) ^ t * (t : ℝ)) * Ring.choose x t *
        ((2 * ((d + 2 : ℕ) : ℝ) - (t : ℝ)) *
            (Ring.choose A (d + 2 - t) * Ring.choose B (d + 2 - t)) +
          ((A + B + x) - 2 * ((d + 2 : ℕ) : ℝ) + (t : ℝ) + 3) *
            (if t ≤ d + 1 then Ring.choose A (d + 1 - t) * Ring.choose B (d + 1 - t) else 0))
    else 0
  have hstep : ∀ t ∈ Finset.range (d + 3),
      cert (t + 1) - cert t =
        (((d + 2 : ℕ) : ℝ) ^ 2) * term (d + 2) t -
          (eberleinAlpha n k (d + 2) - eberleinBeta n x + (((d + 2 : ℕ) : ℝ) - 1) ^ 2) *
            term (d + 1) t +
          eberleinAlpha n k (d + 1) * term d t := by
    intro t ht
    have htd2 : t ≤ d + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    by_cases htd : t ≤ d
    · set r := d - t
      have hd_eq : d = r + t := by omega
      have ht1_le2 : t + 1 ≤ d + 2 := by omega
      have ht1_le1 : t + 1 ≤ d + 1 := by omega
      have ht_le1 : t ≤ d + 1 := by omega
      have hs1 : d + 2 - (t + 1) = r + 1 := by omega
      have hs2 : d + 1 - (t + 1) = r := by omega
      have hs3 : d + 2 - t = r + 2 := by omega
      have hs4 : d + 1 - t = r + 1 := by omega
      have hs5 : d - t = r := rfl
      have hden_ne : (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hden_ne
      simp only [cert, term, ht1_le2, ht1_le1, htd2, ht_le1, htd, ↓reduceIte, hs1, hs2, hs3, hs4,
        hs5]
      have hx_step := ring_choose_mul_succ_real x t
      have hA1 := ring_choose_mul_succ_real A r
      have hB1 := ring_choose_mul_succ_real B r
      have hA2 := ring_choose_mul_two_succ_real A r
      have hB2 := ring_choose_mul_two_succ_real B r
      have hxt : (-((-1 : ℝ) ^ (t + 1) * ((t + 1 : ℕ) : ℝ)) * Ring.choose x (t + 1)) =
          (-1 : ℝ) ^ t * (x - (t : ℝ)) * Ring.choose x t := by
        calc -((-1 : ℝ) ^ (t + 1) * ((t + 1 : ℕ) : ℝ)) * Ring.choose x (t + 1)
            = (-1 : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) * Ring.choose x (t + 1)) := by
              rw [pow_succ]
              ring
          _ = (-1 : ℝ) ^ t * (x - (t : ℝ)) * Ring.choose x t := by
              rw [hx_step]
              ring
      rw [hxt]
      have hprod1 : (((r + 1 : ℕ) : ℝ) ^ 2) *
          (Ring.choose A (r + 1) * Ring.choose B (r + 1)) =
          (A - (r : ℝ)) * (B - (r : ℝ)) * (Ring.choose A r * Ring.choose B r) := by
        calc (((r + 1 : ℕ) : ℝ) ^ 2) * (Ring.choose A (r + 1) * Ring.choose B (r + 1))
            = (((r + 1 : ℕ) : ℝ) * Ring.choose A (r + 1)) *
                (((r + 1 : ℕ) : ℝ) * Ring.choose B (r + 1)) := by ring
          _ = (A - (r : ℝ)) * (B - (r : ℝ)) * (Ring.choose A r * Ring.choose B r) := by
              rw [hA1, hB1]
              ring
      have hprod2 : (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
          (Ring.choose A (r + 2) * Ring.choose B (r + 2)) =
          (A - (r : ℝ) - 1) * (A - (r : ℝ)) * (B - (r : ℝ) - 1) * (B - (r : ℝ)) *
            (Ring.choose A r * Ring.choose B r) := by
        calc (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
              (Ring.choose A (r + 2) * Ring.choose B (r + 2))
            = (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) * Ring.choose A (r + 2)) *
                (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) * Ring.choose B (r + 2)) := by ring
          _ = (A - (r : ℝ) - 1) * (A - (r : ℝ)) * (B - (r : ℝ) - 1) * (B - (r : ℝ)) *
                (Ring.choose A r * Ring.choose B r) := by
              rw [hA2, hB2]
              ring
      have halpha2 : eberleinAlpha n k (d + 2) =
          (B + x - (r : ℝ) - (t : ℝ) - 1) * (A + x - (r : ℝ) - (t : ℝ) - 1) := by
        dsimp only [eberleinAlpha, A, B]
        rw [hd_eq]
        push_cast
        ring
      have halpha1 : eberleinAlpha n k (d + 1) =
          (B + x - (r : ℝ) - (t : ℝ)) * (A + x - (r : ℝ) - (t : ℝ)) := by
        dsimp only [eberleinAlpha, A, B]
        rw [hd_eq]
        push_cast
        ring
      have hbeta : eberleinBeta n x = x * (A + B + x + 1) := by
        dsimp only [eberleinBeta, A, B]
        ring
      have hd_cast : ((d + 2 : ℕ) : ℝ) = (r : ℝ) + (t : ℝ) + 2 := by
        rw [hd_eq]
        push_cast
        ring
      rw [halpha2, halpha1, hbeta, hd_cast]
      have hlhs_expand :
          (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
            ((-1 : ℝ) ^ t * (x - (t : ℝ)) * Ring.choose x t *
              ((2 * ((r : ℝ) + (t : ℝ) + 2) - ((t + 1 : ℕ) : ℝ)) *
                  (Ring.choose A (r + 1) * Ring.choose B (r + 1)) +
                (A + B + x - 2 * ((r : ℝ) + (t : ℝ) + 2) + ((t + 1 : ℕ) : ℝ) + 3) *
                  (Ring.choose A r * Ring.choose B r)) -
              -((-1 : ℝ) ^ t * (t : ℝ)) * Ring.choose x t *
                ((2 * ((r : ℝ) + (t : ℝ) + 2) - (t : ℝ)) *
                    (Ring.choose A (r + 2) * Ring.choose B (r + 2)) +
                  (A + B + x - 2 * ((r : ℝ) + (t : ℝ) + 2) + (t : ℝ) + 3) *
                    (Ring.choose A (r + 1) * Ring.choose B (r + 1)))) =
          (-1 : ℝ) ^ t * Ring.choose x t * (Ring.choose A r * Ring.choose B r) *
            ((x - (t : ℝ)) * ((r + 2 : ℕ) : ℝ) ^ 2 *
                (2 * ((r : ℝ) + (t : ℝ) + 2) - ((t + 1 : ℕ) : ℝ)) *
                ((A - (r : ℝ)) * (B - (r : ℝ))) +
              (x - (t : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
                (A + B + x - 2 * ((r : ℝ) + (t : ℝ) + 2) + ((t + 1 : ℕ) : ℝ) + 3) +
              (t : ℝ) * (2 * ((r : ℝ) + (t : ℝ) + 2) - (t : ℝ)) *
                ((A - (r : ℝ) - 1) * (A - (r : ℝ)) * (B - (r : ℝ) - 1) * (B - (r : ℝ))) +
              (t : ℝ) * ((r + 2 : ℕ) : ℝ) ^ 2 *
                (A + B + x - 2 * ((r : ℝ) + (t : ℝ) + 2) + (t : ℝ) + 3) *
                ((A - (r : ℝ)) * (B - (r : ℝ)))) := by
        calc _ = (-1 : ℝ) ^ t * Ring.choose x t *
              ((x - (t : ℝ)) * ((r + 2 : ℕ) : ℝ) ^ 2 *
                  (2 * ((r : ℝ) + (t : ℝ) + 2) - ((t + 1 : ℕ) : ℝ)) *
                  ((((r + 1 : ℕ) : ℝ) ^ 2) * (Ring.choose A (r + 1) * Ring.choose B (r + 1))) +
                (x - (t : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
                  (A + B + x - 2 * ((r : ℝ) + (t : ℝ) + 2) + ((t + 1 : ℕ) : ℝ) + 3) *
                  (Ring.choose A r * Ring.choose B r) +
                (t : ℝ) * (2 * ((r : ℝ) + (t : ℝ) + 2) - (t : ℝ)) *
                  ((((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
                    (Ring.choose A (r + 2) * Ring.choose B (r + 2))) +
                (t : ℝ) * ((r + 2 : ℕ) : ℝ) ^ 2 *
                  (A + B + x - 2 * ((r : ℝ) + (t : ℝ) + 2) + (t : ℝ) + 3) *
                  ((((r + 1 : ℕ) : ℝ) ^ 2) * (Ring.choose A (r + 1) * Ring.choose B (r + 1)))) := by
              ring
          _ = _ := by
              rw [hprod1, hprod2]
              ring
      have hrhs_expand :
          (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
            (((r : ℝ) + (t : ℝ) + 2) ^ 2 *
                ((-1 : ℝ) ^ t * Ring.choose x t * Ring.choose A (r + 2) * Ring.choose B (r + 2)) -
              ((B + x - (r : ℝ) - (t : ℝ) - 1) * (A + x - (r : ℝ) - (t : ℝ) - 1) -
                  x * (A + B + x + 1) + ((r : ℝ) + (t : ℝ) + 2 - 1) ^ 2) *
                ((-1 : ℝ) ^ t * Ring.choose x t * Ring.choose A (r + 1) * Ring.choose B (r + 1)) +
              (B + x - (r : ℝ) - (t : ℝ)) * (A + x - (r : ℝ) - (t : ℝ)) *
                ((-1 : ℝ) ^ t * Ring.choose x t * Ring.choose A r * Ring.choose B r)) =
          (-1 : ℝ) ^ t * Ring.choose x t * (Ring.choose A r * Ring.choose B r) *
            (((r : ℝ) + (t : ℝ) + 2) ^ 2 *
                ((A - (r : ℝ) - 1) * (A - (r : ℝ)) * (B - (r : ℝ) - 1) * (B - (r : ℝ))) -
              ((r + 2 : ℕ) : ℝ) ^ 2 *
                ((B + x - (r : ℝ) - (t : ℝ) - 1) * (A + x - (r : ℝ) - (t : ℝ) - 1) -
                  x * (A + B + x + 1) + ((r : ℝ) + (t : ℝ) + 2 - 1) ^ 2) *
                ((A - (r : ℝ)) * (B - (r : ℝ))) +
              (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
                (B + x - (r : ℝ) - (t : ℝ)) * (A + x - (r : ℝ) - (t : ℝ))) := by
        calc _ = (-1 : ℝ) ^ t * Ring.choose x t *
              (((r : ℝ) + (t : ℝ) + 2) ^ 2 *
                  ((((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
                    (Ring.choose A (r + 2) * Ring.choose B (r + 2))) -
                ((r + 2 : ℕ) : ℝ) ^ 2 *
                  ((B + x - (r : ℝ) - (t : ℝ) - 1) * (A + x - (r : ℝ) - (t : ℝ) - 1) -
                    x * (A + B + x + 1) + ((r : ℝ) + (t : ℝ) + 2 - 1) ^ 2) *
                  ((((r + 1 : ℕ) : ℝ) ^ 2) * (Ring.choose A (r + 1) * Ring.choose B (r + 1))) +
                (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 2) *
                  (B + x - (r : ℝ) - (t : ℝ)) * (A + x - (r : ℝ) - (t : ℝ)) *
                  (Ring.choose A r * Ring.choose B r)) := by ring
          _ = _ := by
              rw [hprod1, hprod2]
              ring
      rw [hlhs_expand, hrhs_expand]
      push_cast
      ring
    · by_cases htd1 : t = d + 1
      · subst htd1
        have h1 : d + 1 + 1 = d + 2 := rfl
        have hnot_d : ¬ d + 1 ≤ d := by omega
        have hnot_d2 : ¬ d + 2 ≤ d + 1 := by omega
        have hle_d2 : d + 1 ≤ d + 2 := by omega
        simp only [cert, term, h1, le_rfl, hnot_d2, hle_d2, hnot_d, ↓reduceIte, Nat.sub_self,
          show d + 2 - (d + 1) = 1 by omega, Ring.choose_zero_right, Ring.choose_one_right,
          mul_one]
        have hx_step := ring_choose_mul_succ_real x (d + 1)
        have hxt : -((-1 : ℝ) ^ (d + 2) * ((d + 2 : ℕ) : ℝ)) * Ring.choose x (d + 2) =
            (-1 : ℝ) ^ (d + 1) * (x - ((d + 1 : ℕ) : ℝ)) * Ring.choose x (d + 1) := by
          calc -((-1 : ℝ) ^ (d + 1 + 1) * ((d + 1 + 1 : ℕ) : ℝ)) * Ring.choose x (d + 1 + 1)
              = (-1 : ℝ) ^ (d + 1) * (((d + 1 + 1 : ℕ) : ℝ) * Ring.choose x (d + 1 + 1)) := by
                rw [pow_succ]
                ring
            _ = (-1 : ℝ) ^ (d + 1) * (x - ((d + 1 : ℕ) : ℝ)) * Ring.choose x (d + 1) := by
                rw [hx_step]
                ring
        rw [hxt]
        dsimp only [eberleinAlpha, eberleinBeta, A, B]
        push_cast
        ring
      · have htd2_eq : t = d + 2 := by omega
        subst htd2_eq
        have hnot_3 : ¬ d + 3 ≤ d + 2 := by omega
        have hnot_1 : ¬ d + 2 ≤ d + 1 := by omega
        have hnot_0 : ¬ d + 2 ≤ d := by omega
        simp only [cert, term, show d + 2 + 1 = d + 3 by rfl, hnot_3, le_rfl, hnot_1, hnot_0,
          ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, mul_one, mul_zero, add_zero, zero_sub,
          sub_zero]
        ring
  have htel : ∑ t ∈ Finset.range (d + 3), (cert (t + 1) - cert t) = 0 := by
    rw [Finset.sum_range_sub (f := cert) (d + 3)]
    have hc3 : cert (d + 3) = 0 := by
      have hnot : ¬ d + 3 ≤ d + 2 := by omega
      simp [cert, hnot]
    have hc0 : cert 0 = 0 := by simp [cert]
    rw [hc3, hc0, sub_zero]
  rw [← hsum_term (d + 2) le_rfl, ← hsum_term (d + 1) (by omega), ← hsum_term d (by omega),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_congr rfl hstep]
  exact htel

/-- **Lemma 4.6(ii) (`\label{lemma:4.6}`, Integer Evaluation Form)**: Three-term Eberlein
recurrence at integer argument `j` (`0 ≤ j ≤ k`, `2 ≤ i ≤ k`). -/
theorem eberleinPoly_recurrence_natCast {n k i j : ℕ} (_hk : 1 ≤ k) (_hn : k ≤ n) (hi : 2 ≤ i)
    (_hik : i ≤ k) (_hjk : j ≤ k) :
    eberleinPoly i (j : ℝ) n k =
      ((eberleinAlpha n k i - eberleinBeta n (j : ℝ) + ((i : ℝ) - 1) ^ 2) / ((i : ℝ) ^ 2)) *
          eberleinPoly (i - 1) (j : ℝ) n k -
        (eberleinAlpha n k (i - 1) / ((i : ℝ) ^ 2)) * eberleinPoly (i - 2) (j : ℝ) n k :=
  eberleinPoly_recurrence hi (j : ℝ)

/-! ### 2. Dynamic Programming Algorithm for Johnson Graph Powers -/

/-- Four-array state `(eberPrev, eberCurr, temp, lam)` of size `k + 1` used in Algorithms 4.7 and
4.8. -/
structure JohnsonDPState (k : ℕ) where
  /-- Eberlein polynomial evaluations from iteration `i - 2` (`eberPrev[0..k]`). -/
  eberPrev : Fin (k + 1) → ℝ
  /-- Eberlein polynomial evaluations from iteration `i - 1` (`eberCurr[0..k]`). -/
  eberCurr : Fin (k + 1) → ℝ
  /-- Scratch array facilitating the two-step state shift (`temp[0..k]`). -/
  temp : Fin (k + 1) → ℝ
  /-- Accumulated partial eigenvalue sums (`lambda[0..k]`). -/
  lam : Fin (k + 1) → ℝ

/-- Single iteration $i \in \{1, \dots, p\}$ of Step 5 of Algorithm 4.7 (`main.tex:653-669`). -/
noncomputable def johnsonDPStep (n k i : ℕ) (st : JohnsonDPState k) : JohnsonDPState k :=
  if i = 1 then
    let eberCurr' : Fin (k + 1) → ℝ := fun j ↦ eberleinAlpha n k 1 - eberleinBeta n (j.val : ℝ)
    let lam' : Fin (k + 1) → ℝ := fun j ↦ st.lam j + eberCurr' j
    ⟨st.eberPrev, eberCurr', st.temp, lam'⟩
  else
    let temp' : Fin (k + 1) → ℝ := fun j ↦
      ((eberleinAlpha n k i - eberleinBeta n (j.val : ℝ) + ((i : ℝ) - 1) ^ 2) / ((i : ℝ) ^ 2)) *
          st.eberCurr j -
        (eberleinAlpha n k (i - 1) / ((i : ℝ) ^ 2)) * st.eberPrev j
    let eberPrev' := st.eberCurr
    let eberCurr' := temp'
    let lam' : Fin (k + 1) → ℝ := fun j ↦ st.lam j + eberCurr' j
    ⟨eberPrev', eberCurr', temp', lam'⟩

/-- Execution of Steps 1--5 of Algorithm 4.7 across $i = 1, 2, \dots, p$ (`main.tex:649-669`). -/
noncomputable def johnsonDPRun (n k p : ℕ) : JohnsonDPState k :=
  ((List.range p).map (· + 1)).foldl (fun st i ↦ johnsonDPStep n k i st)
    ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- **Algorithm 4.7**: Dynamic programming computation of the Hoffman lower
bound for the Johnson graph power $J(n, k)^p$. -/
noncomputable def johnsonHoffmanDP (n k p : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    let st := johnsonDPRun n k p
    let lamMax := st.lam 0
    let lamMin := (Finset.Icc (1 : ℕ) k).inf' (Finset.nonempty_Icc.mpr hk) fun j ↦
      if hj : j ≤ k then st.lam ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    1 + lamMax / (-lamMin)
  else 1

/-- **Loop Invariant for Algorithm 4.7**: after $p$ iterations:
- `lam[j]` equals $\sum_{i=1}^p \mathcal{E}_i(j; n, k)$ for all $p \ge 0$;
- when $p \ge 1$, `eberPrev[j] = \mathcal{E}_{p-1}(j; n, k)` and
  `eberCurr[j] = \mathcal{E}_p(j; n, k)`. -/
theorem johnsonDPRun_invariant (n k p : ℕ) (j : Fin (k + 1)) :
    (johnsonDPRun n k p).lam j = ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j.val : ℝ) n k ∧
      (1 ≤ p →
        (johnsonDPRun n k p).eberPrev j = eberleinPoly (p - 1) (j.val : ℝ) n k ∧
          (johnsonDPRun n k p).eberCurr j = eberleinPoly p (j.val : ℝ) n k) := by
  induction p with
  | zero =>
    simp [johnsonDPRun]
  | succ m ih =>
    have hrun : johnsonDPRun n k (m + 1) = johnsonDPStep n k (m + 1) (johnsonDPRun n k m) := by
      simp [johnsonDPRun, List.range_succ]
    rw [hrun]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [johnsonDPStep, ↓reduceIte, johnsonDPRun, List.range_zero, List.map_nil,
        List.foldl_nil, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        eberleinPoly_zero, le_rfl, true_imp_iff]
      have h1 := (eberleinPoly_one_eq_alpha_sub_beta (j.val : ℝ) n k).symm
      exact ⟨h1, trivial, h1⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hne1 : m + 1 ≠ 1 := by omega
      rcases ih with ⟨hlam_m, hrec_m⟩
      rcases hrec_m hm1 with ⟨hprev_m, hcurr_m⟩
      dsimp only [johnsonDPStep]
      simp only [hne1, ↓reduceIte, Nat.add_sub_cancel]
      have hcurr_next :
          ((eberleinAlpha n k (m + 1) - eberleinBeta n (j.val : ℝ) +
              (((m + 1 : ℕ) : ℝ) - 1) ^ 2) / (((m + 1 : ℕ) : ℝ) ^ 2)) *
            (johnsonDPRun n k m).eberCurr j -
            (eberleinAlpha n k m / (((m + 1 : ℕ) : ℝ) ^ 2)) *
              (johnsonDPRun n k m).eberPrev j =
          eberleinPoly (m + 1) (j.val : ℝ) n k := by
        rw [hcurr_m, hprev_m]
        have hrec := eberleinPoly_recurrence (n := n) (k := k) (i := m + 1) (by omega) (j.val : ℝ)
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : m + 1 - 2 = m - 1 := by omega
        rw [hsub1, hsub2] at hrec
        exact hrec.symm
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      refine ⟨?_, fun _ ↦ ⟨hcurr_m, hcurr_next⟩⟩
      rw [hlam_m, hcurr_next, hIcc, Finset.sum_insert (by simp), add_comm]

/-- **Correctness of Algorithm 4.7**: for `1 ≤ k` and `k ≤ n`,
`johnsonHoffmanDP n k p` evaluates to the exact Hoffman bound of Theorem 4.5(i). -/
theorem johnsonHoffmanDP_eq_closed_form {n k p : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    johnsonHoffmanDP n k p =
      1 + (∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)) /
        (-(Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k)) := by
  dsimp only [johnsonHoffmanDP]
  simp only [hk, ↓reduceDIte]
  have h0 : (johnsonDPRun n k p).lam 0 =
      ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    rw [(johnsonDPRun_invariant n k p 0).1]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa using eberleinPoly_at_zero (i := i) hn
  have hmin : ((Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) fun j ↦
      if hj : j ≤ k then (johnsonDPRun n k p).lam ⟨j, Nat.lt_succ_of_le hj⟩ else 0) =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) := by
    refine Finset.inf'_congr (Finset.nonempty_Icc.mpr hk) rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    simp only [hjk, ↓reduceDIte]
    exact (johnsonDPRun_invariant n k p ⟨j, Nat.lt_succ_of_le hjk⟩).1
  rw [h0, hmin]

/-- **Chromatic Soundness of Algorithm 4.7**: for all `1 ≤ k`, `k ≤ n`, and
`1 ≤ p ≤ min k (n - k)`, `johnsonHoffmanDP n k p` bounds $\chi(J(n, k)^p)$ from below. -/
theorem johnsonHoffmanDP_le_chromaticNumber {n k p : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hp1 : 1 ≤ p)
    (hp_le : p ≤ min k (n - k)) :
    johnsonHoffmanDP n k p ≤ (((johnsonGraphJ n k).graphPower p).chromaticNumber.toNat : ℝ) := by
  rw [johnsonHoffmanDP_eq_closed_form hk hn]
  exact johnson_power_hoffman_bound hk hn hp1 hp_le

/-- Total constant-time array updates across Step 5 of Algorithm 4.7 (`main.tex:681`): `2(k + 1)`
updates at $i = 1$ and `4(k + 1)` updates (`temp`, two array copies, and `lambda`) at each $i \ge
2$. -/
def johnsonDPStepUpdates (k p : ℕ) : ℕ :=
  (((List.range p).map (· + 1)).map fun i ↦
    if i = 1 then 2 * (k + 1) else 4 * (k + 1)).sum

/-- Total allocated array entries across `eberPrev`, `eberCurr`, `temp`, and `lambda` in
Algorithm 4.7 (`main.tex:681`). -/
def johnsonDPSpaceCells (k : ℕ) : ℕ :=
  4 * (k + 1)

/-- For `1 ≤ k`, Step 5 of Algorithm 4.7 performs at most `8 * k * p` ($O(kp)$) constant-time array
updates using `4 * (k + 1) ≤ 8 * k` ($O(k)$) space, independent of $n$. -/
theorem johnsonDPStepUpdates_bound {k p : ℕ} (hk : 1 ≤ k) :
    johnsonDPStepUpdates k p ≤ 8 * k * p ∧ johnsonDPSpaceCells k ≤ 8 * k := by
  refine ⟨?_, by dsimp [johnsonDPSpaceCells]; omega⟩
  dsimp only [johnsonDPStepUpdates]
  have hle : ∀ l : List ℕ,
      (l.map fun i ↦ if i = 1 then 2 * (k + 1) else 4 * (k + 1)).sum ≤
        l.length * (4 * (k + 1)) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      split_ifs <;> nlinarith
  have h1 := hle ((List.range p).map (· + 1))
  simp only [List.length_map, List.length_range] at h1
  nlinarith

/-! ### 3. Dynamic Programming Algorithm for Kneser Graph Powers -/

/-- Single iteration $i \in \{1, \dots, k\}$ of Step 6 of Algorithm 4.8 (`main.tex:696-715`),
updating the Eberlein state unconditionally and accumulating into `lam` precisely when `i ∈ S`. -/
noncomputable def kneserDPStep (n k : ℕ) (S : Finset ℕ) (i : ℕ) (st : JohnsonDPState k) :
    JohnsonDPState k :=
  if i = 1 then
    let eberCurr' : Fin (k + 1) → ℝ := fun j ↦ eberleinAlpha n k 1 - eberleinBeta n (j.val : ℝ)
    let lam' : Fin (k + 1) → ℝ := if i ∈ S then fun j ↦ st.lam j + eberCurr' j else st.lam
    ⟨st.eberPrev, eberCurr', st.temp, lam'⟩
  else
    let temp' : Fin (k + 1) → ℝ := fun j ↦
      ((eberleinAlpha n k i - eberleinBeta n (j.val : ℝ) + ((i : ℝ) - 1) ^ 2) / ((i : ℝ) ^ 2)) *
          st.eberCurr j -
        (eberleinAlpha n k (i - 1) / ((i : ℝ) ^ 2)) * st.eberPrev j
    let eberPrev' := st.eberCurr
    let eberCurr' := temp'
    let lam' : Fin (k + 1) → ℝ := if i ∈ S then fun j ↦ st.lam j + eberCurr' j else st.lam
    ⟨eberPrev', eberCurr', temp', lam'⟩

/-- Execution of Steps 1--6 of Algorithm 4.8 across $i = 1, 2, \dots, m$ (`main.tex:691-715`). -/
noncomputable def kneserDPRunAux (n k p m : ℕ) : JohnsonDPState k :=
  let S := (Finset.Icc 1 k).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p
  ((List.range m).map (· + 1)).foldl (fun st i ↦ kneserDPStep n k S i st)
    ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Full outer-loop execution ($m = k$) of Steps 1--6 of Algorithm 4.8 (`main.tex:691-715`). -/
noncomputable def kneserDPRun (n k p : ℕ) : JohnsonDPState k :=
  kneserDPRunAux n k p k

/-- **Algorithm 4.8**: Dynamic programming computation of the Hoffman lower
bound for the Kneser graph power $K(n, k)^p$. -/
noncomputable def kneserHoffmanDP (n k p : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    let st := kneserDPRun n k p
    let lamMax := st.lam 0
    let lamMin := (Finset.Icc (1 : ℕ) k).inf' (Finset.nonempty_Icc.mpr hk) fun j ↦
      if hj : j ≤ k then st.lam ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    1 + lamMax / (-lamMin)
  else 1

/-- **Loop Invariant for Algorithm 4.8**: after $m$ iterations:
- `lam[j]` accumulates $\mathcal{E}_i(j; n, k)$ over all $i \in S \cap \{1, \dots, m\}$;
- when $m \ge 1$, `eberPrev[j] = \mathcal{E}_{m-1}(j; n, k)` and
  `eberCurr[j] = \mathcal{E}_m(j; n, k)`. -/
theorem kneserDPRun_invariant (n k p m : ℕ) (j : Fin (k + 1)) :
    let S := (Finset.Icc 1 k).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p
    (kneserDPRunAux n k p m).lam j =
        ∑ i ∈ S.filter (fun i ↦ i ≤ m), eberleinPoly i (j.val : ℝ) n k ∧
      (1 ≤ m →
        (kneserDPRunAux n k p m).eberPrev j = eberleinPoly (m - 1) (j.val : ℝ) n k ∧
          (kneserDPRunAux n k p m).eberCurr j = eberleinPoly m (j.val : ℝ) n k) := by
  let S := (Finset.Icc 1 k).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p
  change (kneserDPRunAux n k p m).lam j =
      ∑ i ∈ S.filter (fun i ↦ i ≤ m), eberleinPoly i (j.val : ℝ) n k ∧ _
  induction m with
  | zero =>
    have hempty : S.filter (fun i ↦ i ≤ 0) = ∅ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty]
    simp [kneserDPRunAux]
  | succ r ih =>
    have hrun : kneserDPRunAux n k p (r + 1) =
        kneserDPStep n k S (r + 1) (kneserDPRunAux n k p r) := by
      simp [kneserDPRunAux, S, List.range_succ]
    rw [hrun]
    have hfilt_split : S.filter (fun i ↦ i ≤ r + 1) =
        if r + 1 ∈ S then insert (r + 1) (S.filter (fun i ↦ i ≤ r))
        else S.filter (fun i ↦ i ≤ r) := by
      by_cases hmem : r + 1 ∈ S
      · simp only [hmem, ↓reduceIte]
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        refine ⟨fun ⟨hiS, hle⟩ ↦ ?_, ?_⟩
        · by_cases hir : i = r + 1
          · exact Or.inl hir
          · exact Or.inr ⟨hiS, by omega⟩
        · rintro (rfl | ⟨hiS, hle⟩)
          · exact ⟨hmem, le_rfl⟩
          · exact ⟨hiS, by omega⟩
      · simp only [hmem, ↓reduceIte]
        ext i
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hiS, hle⟩ ↦ ⟨hiS, ?_⟩, fun ⟨hiS, hle⟩ ↦ ⟨hiS, by omega⟩⟩
        have hne : i ≠ r + 1 := fun h ↦ hmem (h ▸ hiS)
        omega
    by_cases hr0 : r = 0
    · subst hr0
      have hempty0 : S.filter (fun i ↦ i ≤ 0) = ∅ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      dsimp only [kneserDPStep]
      simp only [zero_add, ↓reduceIte, kneserDPRunAux, List.range_zero, List.map_nil,
        List.foldl_nil, Nat.sub_self, eberleinPoly_zero, le_rfl, true_imp_iff]
      have h1 := (eberleinPoly_one_eq_alpha_sub_beta (j.val : ℝ) n k).symm
      refine ⟨?_, trivial, h1⟩
      rw [hfilt_split, hempty0]
      by_cases h1S : 1 ∈ S <;> simp [h1S, h1]
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hne1 : r + 1 ≠ 1 := by omega
      rcases ih with ⟨hlam_r, hrec_r⟩
      rcases hrec_r hr1 with ⟨hprev_r, hcurr_r⟩
      dsimp only [kneserDPStep]
      simp only [hne1, ↓reduceIte, Nat.add_sub_cancel]
      have hcurr_next :
          ((eberleinAlpha n k (r + 1) - eberleinBeta n (j.val : ℝ) +
              (((r + 1 : ℕ) : ℝ) - 1) ^ 2) / (((r + 1 : ℕ) : ℝ) ^ 2)) *
            (kneserDPRunAux n k p r).eberCurr j -
            (eberleinAlpha n k r / (((r + 1 : ℕ) : ℝ) ^ 2)) *
              (kneserDPRunAux n k p r).eberPrev j =
          eberleinPoly (r + 1) (j.val : ℝ) n k := by
        rw [hcurr_r, hprev_r]
        have hrec := eberleinPoly_recurrence (n := n) (k := k) (i := r + 1) (by omega) (j.val : ℝ)
        have hsub1 : r + 1 - 1 = r := by omega
        have hsub2 : r + 1 - 2 = r - 1 := by omega
        rw [hsub1, hsub2] at hrec
        exact hrec.symm
      refine ⟨?_, fun _ ↦ ⟨hcurr_r, hcurr_next⟩⟩
      rw [hfilt_split]
      by_cases hmem : r + 1 ∈ S
      · simp only [hmem, ↓reduceIte]
        have hnot : r + 1 ∉ S.filter (fun i ↦ i ≤ r) := by simp
        rw [Finset.sum_insert hnot, hlam_r, hcurr_next, add_comm]
      · simp [hmem, hlam_r]

/-- **Correctness of Algorithm 4.8**: for `1 ≤ k` and `2 * k < n`,
`kneserHoffmanDP n k p` evaluates to the exact Hoffman bound of Theorem 4.5(ii). -/
theorem kneserHoffmanDP_eq_closed_form {n k p : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    kneserHoffmanDP n k p =
      1 + (∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)) /
        (-(Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k)) := by
  dsimp only [kneserHoffmanDP, kneserDPRun]
  simp only [hk, ↓reduceDIte]
  let S := (Finset.Icc 1 k).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p
  have hS_eq : S.filter (fun i ↦ i ≤ k) = kneserPreimage n k p := by
    rw [kneserPreimage_eq_filter_Icc hn]
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have h0 : (kneserDPRunAux n k p k).lam 0 =
      ∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    have hinv0 := (kneserDPRun_invariant n k p k 0).1
    rw [hinv0, hS_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa using eberleinPoly_at_zero (i := i) (by omega)
  have hmin : ((Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) fun j ↦
      if hj : j ≤ k then (kneserDPRunAux n k p k).lam ⟨j, Nat.lt_succ_of_le hj⟩ else 0) =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun j ↦ ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k) := by
    refine Finset.inf'_congr (Finset.nonempty_Icc.mpr hk) rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    simp only [hjk, ↓reduceDIte]
    have hinvj := (kneserDPRun_invariant n k p k ⟨j, Nat.lt_succ_of_le hjk⟩).1
    rwa [hS_eq] at hinvj
  rw [h0, hmin]

/-- **Chromatic Soundness of Algorithm 4.8**: for all `1 ≤ k`, `2 * k < n`,
and `1 ≤ p ≤ diam(K(n, k))`, `kneserHoffmanDP n k p` bounds $\chi(K(n, k)^p)$ from below. -/
theorem kneserHoffmanDP_le_chromaticNumber {n k p : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (hp1 : 1 ≤ p) (hp_le : p ≤ ⌈((k - 1 : ℝ) / (n - 2 * k : ℝ))⌉₊ + 1) :
    kneserHoffmanDP n k p ≤ (((kneserGraphK n k).graphPower p).chromaticNumber.toNat : ℝ) := by
  rw [kneserHoffmanDP_eq_closed_form hk hn]
  exact kneser_power_hoffman_bound hk hn hp1 hp_le

/-- Total constant-time operations across Step 1 (`k` distance checks) and Step 6 (`k` outer-loop
iterations) of Algorithm 4.8 (`main.tex:725`). -/
noncomputable def kneserDPStepUpdates (n k p : ℕ) : ℕ :=
  let S := (Finset.Icc 1 k).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p
  k + (((List.range k).map (· + 1)).map fun i ↦
    (if i = 1 then k + 1 else 3 * (k + 1)) + (if i ∈ S then k + 1 else 0)).sum

/-- Total allocated array entries across `eberPrev`, `eberCurr`, `temp`, and `lambda` in
Algorithm 4.8 (`main.tex:725`). -/
def kneserDPSpaceCells (k : ℕ) : ℕ :=
  4 * (k + 1)

/-- For `1 ≤ k`, Algorithm 4.8 performs at most `9 * k ^ 2` ($O(k^2)$) constant-time updates using
`4 * (k + 1) ≤ 8 * k` ($O(k)$) space, independent of both $n$ and $p$. -/
theorem kneserDPStepUpdates_bound {n k p : ℕ} (hk : 1 ≤ k) :
    kneserDPStepUpdates n k p ≤ 9 * k ^ 2 ∧ kneserDPSpaceCells k ≤ 8 * k := by
  refine ⟨?_, by dsimp [kneserDPSpaceCells]; omega⟩
  dsimp only [kneserDPStepUpdates]
  let S := (Finset.Icc 1 k).filter fun i ↦ 1 ≤ kneserDistMap n k i ∧ kneserDistMap n k i ≤ p
  have hle : ∀ l : List ℕ,
      (l.map fun i ↦
        (if i = 1 then k + 1 else 3 * (k + 1)) + (if i ∈ S then k + 1 else 0)).sum ≤
        l.length * (4 * (k + 1)) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      by_cases h1 : hd = 1
      · subst h1
        by_cases h2 : 1 ∈ S <;> simp only [↓reduceIte, h2] <;> nlinarith
      · by_cases h2 : hd ∈ S <;> simp only [h1, h2, ↓reduceIte] <;> nlinarith
  have h1 := hle ((List.range k).map (· + 1))
  simp only [List.length_map, List.length_range] at h1
  dsimp only [S] at h1
  nlinarith

end Papers.arxiv_2601_01962

end
