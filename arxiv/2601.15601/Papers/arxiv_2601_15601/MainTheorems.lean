module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Malik, Rishabh Sarma, "Overpartitions
   with repeated smallest non-overlined part", arXiv:2601.15601 (v2),
   https://arxiv.org/abs/2601.15601. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15601.Defs
public import Papers.arxiv_2601_15601.SptGenFun
public import Papers.arxiv_2601_15601.QSeriesIdentities
public import Papers.arxiv_2601_15601.RationalClosedForms

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Main Generating-Function and Rational Closed-Form Theorems

This module assembles Theorems 1.1, 1.3, and 2.1--2.7 from Sections 1 and 2 of Malik and Sarma's
paper *"Overpartitions with repeated smallest non-overlined part"* (`arXiv:2601.15601v2`) (with
Theorem 1.2 proved in `Papers.arxiv_2601_15601.RationalClosedForms`) by combining:

- the combinatorial generating-function identities in `Papers.arxiv_2601_15601.SptGenFun`,
- the analytic $q$-series evaluations in `Papers.arxiv_2601_15601.QSeriesIdentities`,
- the algebraic rational closed forms in `Papers.arxiv_2601_15601.RationalClosedForms`, and
- real power-series coefficient comparison on `‖q‖ < 1` (for Theorem 1.3).

All theorems hold under standard Lean axioms over any complete normed field `𝕜` with `‖q‖ < 1`
(or any field `K` with the stated denominator nonvanishing conditions for the rational closed
forms, and over `ℤ` / `ℕ` for Theorem 1.3).
-/

public section

namespace Papers.arxiv_2601_15601

section AnalyticMainTheorems

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-! ### Andrews--Bachraoui Generating Function (`sptDistinctCount`) -/

/-- Generating function (`HasSum` form) for partitions whose smallest part is repeated `k` times
and whose remaining parts are distinct, expressed via `abPoly k q`. -/
theorem hasSum_theorem_1_1 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptDistinctCount k n : 𝕜) * q ^ n)
      (abPoly k q * TauCeti.qPochhammerInf (-q) q +
        (-1 : 𝕜) ^ k * TauCeti.qPochhammer q q (k - 1)) := by
  simpa only [tsum_ab_qseries hq hk] using hasSum_sptDistinctCount hq hk

/-- Generating function (`tsum` form, indexed from `n + 1`) for partitions whose smallest part is
repeated `k` times and whose remaining parts are distinct. -/
theorem theorem_1_1 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptDistinctCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      abPoly k q * TauCeti.qPochhammerInf (-q) q +
        (-1 : 𝕜) ^ k * TauCeti.qPochhammer q q (k - 1) :=
  (tsum_sptDistinctCount_succ hq hk).trans (tsum_ab_qseries hq hk)

/-! ### Overpartitions with `k`-Repeated Smallest Non-Overlined Part (`sptOverpartitionCount`) -/

/-- Generating function (`HasSum` form) for overpartitions whose smallest non-overlined part is
repeated `k` times and strictly smaller than every overlined part. -/
theorem hasSum_theorem_2_1 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptOverpartitionCount k n : 𝕜) * q ^ n)
      (pBar k q *
          (TauCeti.qPochhammerInf (-(q ^ 2)) q / TauCeti.qPochhammerInf (q ^ 2) q) +
        (-1 : 𝕜) ^ k *
          (TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-q) q k)) := by
  simpa only [tsum_sptk_qseries hq hk] using hasSum_sptOverpartitionCount hq hk

/-- Generating function (`tsum` form, indexed from `n + 1`) for overpartitions whose smallest
non-overlined part is repeated `k` times and strictly smaller than every overlined part. -/
theorem theorem_2_1 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptOverpartitionCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      pBar k q *
          (TauCeti.qPochhammerInf (-(q ^ 2)) q / TauCeti.qPochhammerInf (q ^ 2) q) +
        (-1 : 𝕜) ^ k *
          (TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-q) q k) :=
  (tsum_sptOverpartitionCount_succ hq hk).trans (tsum_sptk_qseries hq hk)

/-! ### Signed Overpartition Difference (`sptDiffCount`) -/

/-- Generating function (`HasSum` form) for the signed difference between overpartitions in
`sptOverpartitions k n` with an even versus odd number of parts greater than the smallest part. -/
theorem hasSum_theorem_2_3 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptDiffCount k n : 𝕜) * q ^ n)
      (TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-q) q k -
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q) := by
  simpa only [tsum_sptk'_qseries hq hk] using hasSum_sptDiffCount hq hk

/-- Generating function (`tsum` form, indexed from `n + 1`) for the signed difference
`sptDiffCount k n`. -/
theorem theorem_2_3 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptDiffCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-q) q k -
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q :=
  (tsum_sptDiffCount_succ hq hk).trans (tsum_sptk'_qseries hq hk)

/-! ### Parity-Incongruent Smallest-Part Overpartitions (`sptOddOverpartitionCount`) -/

/-- Generating function (`HasSum` form) for overpartitions in `sptOddOverpartitions k n`, where
all parts other than the `k`-repeated smallest non-overlined part have opposite parity to it. -/
theorem hasSum_theorem_2_4 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptOddOverpartitionCount k n : 𝕜) * q ^ n)
      (vBar k q *
          (TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
        wBar k q *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) +
        2 * (-q) ^ k *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k)) := by
  simpa only [tsum_sptko_qseries hq hk] using hasSum_sptOddOverpartitionCount hq hk

/-- Generating function (`tsum` form, indexed from `n + 1`) for `sptOddOverpartitionCount k n`. -/
theorem theorem_2_4 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptOddOverpartitionCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      vBar k q *
          (TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
        wBar k q *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) +
        2 * (-q) ^ k *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) :=
  (tsum_sptOddOverpartitionCount_succ hq hk).trans (tsum_sptko_qseries hq hk)

/-! ### Signed Parity-Incongruent Difference (`sptOddDiffCount`) -/

/-- Generating function (`HasSum` form) for the signed parity-incongruent difference
`sptOddDiffCount k n`. -/
theorem hasSum_theorem_2_6 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptOddDiffCount k n : 𝕜) * q ^ n)
      (tBar k q *
          (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-q) (q ^ 2)) +
        2 * q ^ k *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k)) := by
  simpa only [tsum_sptko'_qseries hq hk] using hasSum_sptOddDiffCount hq hk

/-- Generating function (`tsum` form, indexed from `n + 1`) for `sptOddDiffCount k n`. -/
theorem theorem_2_6 {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptOddDiffCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      tBar k q *
          (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-q) (q ^ 2)) +
        2 * q ^ k *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) :=
  (tsum_sptOddDiffCount_succ hq hk).trans (tsum_sptko'_qseries hq hk)

end AnalyticMainTheorems

/-! ### Rational Closed-Form Identities -/

section RationalMainTheorems

/-- Closed rational formula for `\overline{P}_k(q)` over any field under the denominator
nonvanishing hypotheses `1 + q^m ≠ 0` (`1 ≤ m ≤ k`) and `1 - q^m ≠ 0` (`1 ≤ m < k`). -/
theorem theorem_2_2 {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ k → 1 + q ^ m ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < k → 1 - q ^ m ≠ 0) :
    pBar k q = pBarClosed k q :=
  pBar_eq_pBarClosed hk hpos hneg

/-- Closed rational formula for `\overline{P}_k(q)` on the open unit disk `‖q‖ < 1` of any
normed field. -/
theorem theorem_2_2_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    pBar k q = pBarClosed k q :=
  pBar_eq_pBarClosed_of_norm_lt_one hk hq

/-- Closed rational formulas for `\overline{V}_k(q)` and `\overline{W}_k(q)` over any field
under `q ≠ 0` and the denominator nonvanishing hypotheses `1 + q^{2m} ≠ 0` (`1 ≤ m ≤ k`) and
`1 - q^{2m} ≠ 0` (`1 ≤ m < k`). -/
theorem theorem_2_5 {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q : K} (hq0 : q ≠ 0)
    (hpos : ∀ m, 1 ≤ m → m ≤ k → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < k → 1 - q ^ (2 * m) ≠ 0) :
    vBar k q = vBarClosed k q ∧ wBar k q = wBarClosed k q :=
  ⟨vBar_eq_vBarClosed hk hpos hneg, wBar_eq_wBarClosed hk hq0 hpos hneg⟩

/-- Closed rational formulas for `\overline{V}_k(q)` and `\overline{W}_k(q)` on the punctured
open unit disk `0 < ‖q‖ < 1` of any normed field. -/
theorem theorem_2_5_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    vBar k q = vBarClosed k q ∧ wBar k q = wBarClosed k q :=
  ⟨vBar_eq_vBarClosed_of_norm_lt_one hk hq, wBar_eq_wBarClosed_of_norm_lt_one hk hq0 hq⟩

/-- Closed rational formula for `\overline{T}_k(q)` over any field under the denominator
nonvanishing hypotheses `1 + q^{2m} ≠ 0` (`1 ≤ m ≤ k`) and `1 - q^{2m} ≠ 0` (`1 ≤ m < k`). -/
theorem theorem_2_7 {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ k → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < k → 1 - q ^ (2 * m) ≠ 0) :
    tBar k q = tBarClosed k q :=
  tBar_eq_tBarClosed hk hpos hneg

/-- Closed rational formula for `\overline{T}_k(q)` on the open unit disk `‖q‖ < 1` of any
normed field. -/
theorem theorem_2_7_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    tBar k q = tBarClosed k q :=
  tBar_eq_tBarClosed_of_norm_lt_one hk hq

end RationalMainTheorems

/-! ### Andrews--Bachraoui Distinct-Parts Identity (`theorem_1_3`) -/

section DistinctPartsIdentity

private theorem power_series_coeff_eq_zero {c : ℕ → ℝ}
    (hc : ∀ q : ℝ, ‖q‖ < 1 → Summable (fun n ↦ c n * q ^ n) ∧ ∑' n, c n * q ^ n = 0) :
    ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hshift : ∀ q : ℝ, ‖q‖ < 1 → q ≠ 0 →
        Summable (fun m ↦ c (m + n) * q ^ m) ∧ ∑' m, c (m + n) * q ^ m = 0 := by
      intro q hq hq0
      obtain ⟨hsum, htsum⟩ := hc q hq
      have hsplit := hsum.sum_add_tsum_nat_add n
      have hfin : ∑ k ∈ Finset.range n, c k * q ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      rw [hfin, zero_add, htsum] at hsplit
      have htail : Summable fun m ↦ c (m + n) * q ^ (m + n) :=
        hsum.comp_injective (add_left_injective n)
      have hfac : (fun m ↦ c (m + n) * q ^ (m + n)) = fun m ↦ q ^ n * (c (m + n) * q ^ m) := by
        ext m; rw [pow_add]; ring
      rw [hfac] at htail hsplit
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
      have hred : Summable fun m ↦ c (m + n) * q ^ m := by
        simpa only [inv_mul_cancel_left₀ hqn] using htail.mul_left (q ^ n)⁻¹
      rw [tsum_mul_left] at hsplit
      exact ⟨hred, (mul_eq_zero.mp hsplit).resolve_left hqn⟩
    have hhalf : Summable fun m ↦ c (m + n) * (1 / 2 : ℝ) ^ m :=
      (hshift (1 / 2) (by norm_num) (by norm_num)).1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhalf.tendsto_atTop_zero 1 zero_lt_one
    set M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖c (k + n) * (1 / 2 : ℝ) ^ k‖
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖c (k + n) * (1 / 2 : ℝ) ^ k‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hM_pos : 0 < M := by linarith
    have hbound : ∀ m, ‖c (m + n) * (1 / 2 : ℝ) ^ m‖ ≤ M := fun m ↦ by
      by_cases hm : m < N
      · have := Finset.single_le_sum (f := fun k ↦ ‖c (k + n) * (1 / 2 : ℝ) ^ k‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
        linarith
      · have hlt := hN m (Nat.le_of_not_lt hm); rw [dist_zero_right] at hlt; linarith
    by_contra hne
    have hpos : 0 < |c n| := abs_pos.mpr hne
    set q : ℝ := min (1 / 4 : ℝ) (|c n| / (8 * M))
    have hq_pos : 0 < q := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hq_le_quarter : q ≤ 1 / 4 := min_le_left _ _
    have hq_le_bound : q ≤ |c n| / (8 * M) := min_le_right _ _
    have hq_norm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq_pos]; linarith
    obtain ⟨hq_sum, hq_tsum⟩ := hshift q hq_norm (ne_of_gt hq_pos)
    have hzero_add := hq_sum.tsum_eq_zero_add
    rw [hq_tsum, zero_add, pow_zero, mul_one] at hzero_add
    have hcn_eq : c n = -∑' m : ℕ, c (m + 1 + n) * q ^ (m + 1) := by linarith
    have h2q_lt : 2 * q < 1 := by linarith
    have h2q_nn : 0 ≤ 2 * q := by linarith
    have hgeom : Summable fun m : ℕ ↦ M * (2 * q) ^ (m + 1) :=
      ((summable_geometric_of_lt_one h2q_nn h2q_lt).mul_left (M * (2 * q))).congr fun m ↦ by
        rw [pow_succ']; ring
    have hterm_le : ∀ m : ℕ, ‖c (m + 1 + n) * q ^ (m + 1)‖ ≤ M * (2 * q) ^ (m + 1) := fun m ↦ by
      have hrew : c (m + 1 + n) * q ^ (m + 1) =
          (c (m + 1 + n) * (1 / 2 : ℝ) ^ (m + 1)) * (2 * q) ^ (m + 1) := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring
      rw [hrew, norm_mul, norm_pow, Real.norm_of_nonneg h2q_nn]
      exact mul_le_mul_of_nonneg_right (hbound (m + 1)) (pow_nonneg h2q_nn _)
    have htail_norm : Summable fun m : ℕ ↦ ‖c (m + 1 + n) * q ^ (m + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    have hgeom_tsum : ∑' m : ℕ, M * (2 * q) ^ (m + 1) = M * (2 * q) * (1 - 2 * q)⁻¹ := by
      have hrew : (fun m : ℕ ↦ M * (2 * q) ^ (m + 1)) = fun m ↦ (M * (2 * q)) * (2 * q) ^ m := by
        ext m; rw [pow_succ']; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one h2q_nn h2q_lt]
    have hinv_le : (1 - 2 * q)⁻¹ ≤ 2 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by norm_num)
    have hfinal : |c n| ≤ |c n| / 2 := calc
      |c n| = ‖-∑' m : ℕ, c (m + 1 + n) * q ^ (m + 1)‖ := by rw [← Real.norm_eq_abs, hcn_eq]
      _ = ‖∑' m : ℕ, c (m + 1 + n) * q ^ (m + 1)‖ := norm_neg _
      _ ≤ ∑' m : ℕ, ‖c (m + 1 + n) * q ^ (m + 1)‖ := norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' m : ℕ, M * (2 * q) ^ (m + 1) := Summable.tsum_le_tsum hterm_le htail_norm hgeom
      _ = M * (2 * q) * (1 - 2 * q)⁻¹ := hgeom_tsum
      _ ≤ M * (2 * q) * 2 :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (le_of_lt hM_pos) h2q_nn)
      _ = 4 * M * q := by ring
      _ ≤ 4 * M * (|c n| / (8 * M)) := mul_le_mul_of_nonneg_left hq_le_bound (by linarith)
      _ = |c n| / 2 := by field_simp [ne_of_gt hM_pos]; ring
    linarith

private theorem power_series_coeff_eq {a b : ℕ → ℝ}
    (h : ∀ q : ℝ, ‖q‖ < 1 →
      Summable (fun n ↦ a n * q ^ n) ∧ Summable (fun n ↦ b n * q ^ n) ∧
        ∑' n, a n * q ^ n = ∑' n, b n * q ^ n) :
    ∀ n, a n = b n := by
  have hzero : ∀ n, a n - b n = 0 := power_series_coeff_eq_zero fun q hq ↦ by
    obtain ⟨ha, hb, heq⟩ := h q hq
    have hsub : (fun n ↦ (a n - b n) * q ^ n) = fun n ↦ a n * q ^ n - b n * q ^ n := by
      ext n; exact sub_mul _ _ _
    rw [hsub]
    exact ⟨ha.sub hb, by rw [ha.tsum_sub hb, heq, sub_self]⟩
  exact fun n ↦ sub_eq_zero.mp (hzero n)

private theorem hasSum_shift_pow {f : ℕ → ℝ} {L q : ℝ} (d : ℕ)
    (hf : HasSum (fun n ↦ f n * q ^ n) L) :
    HasSum (fun n ↦ (if d ≤ n then f (n - d) else 0) * q ^ n) (q ^ d * L) := by
  rw [← hasSum_nat_add_iff' d]
  have hfin : ∑ i ∈ Finset.range d, (if d ≤ i then f (i - d) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hfin, sub_zero]
  refine (hf.mul_left (q ^ d)).congr_fun fun m ↦ ?_
  simp only [Nat.le_add_left d m, ↓reduceIte, Nat.add_sub_cancel]
  rw [pow_add]; ring

private theorem hasSum_single_pow (k : ℕ) (c q : ℝ) :
    HasSum (fun n : ℕ ↦ (if n = k then c else 0) * q ^ n) (c * q ^ k) :=
  (hasSum_ite_eq k (c * q ^ k)).congr_fun fun n ↦ by split_ifs with h <;> simp [h]

private theorem distinctAP_one_one (m : ℕ) : distinctAP 1 1 m = Nat.Partition.distincts m := by
  ext p
  simp only [mem_distinctAP, Nat.mod_one, and_true, and_iff_left_iff_imp]
  intro _ a ha
  exact p.parts_pos ha

/-- Natural-number identity `\mathrm{spt}2_d(n) + p_d(n) = 2 p_d(n - 1)` for `n > 2`, where
`p_d(m) = (Nat.Partition.distincts m).card` is the number of partitions of `m` into distinct
parts. -/
theorem theorem_1_3_nat {n : ℕ} (hn : 2 < n) :
    sptDistinctCount 2 n + (Nat.Partition.distincts n).card =
      2 * (Nat.Partition.distincts (n - 1)).card := by
  let a : ℕ → ℝ := fun m ↦
    (sptDistinctCount 2 m : ℝ) + ((Nat.Partition.distincts m).card : ℝ)
  let b : ℕ → ℝ := fun m ↦
    (if 1 ≤ m then 2 * ((Nat.Partition.distincts (m - 1)).card : ℝ) else 0) +
      (if m = 0 then 1 else 0) - (if m = 1 then 1 else 0)
  have hcoeff : ∀ m, a m = b m := power_series_coeff_eq fun q hq ↦ by
    have h1 := hasSum_theorem_1_1 (𝕜 := ℝ) hq (by omega : 1 ≤ 2)
    have hpd0 := hasSum_distinctAPSigned (𝕜 := ℝ) (a₀ := 1) (d := 1) le_rfl le_rfl (ε := 1)
      (by simp) hq
    have hpd : HasSum (fun m : ℕ ↦ ((Nat.Partition.distincts m).card : ℝ) * q ^ m)
        (TauCeti.qPochhammerInf (-q) q) := by
      have hcard : ∀ m : ℕ, (distinctAPSigned 1 1 1 m : ℝ) =
          ((Nat.Partition.distincts m).card : ℝ) := fun m ↦ by
        simp [distinctAPSigned_def, distinctAP_one_one]
      simpa only [hcard, Int.cast_one, neg_mul, one_mul, pow_one] using hpd0
    have hab2 : abPoly 2 q = 2 * q - 1 := by
      rw [abPoly_succ_succ 0 q, abPoly_one, pow_one]; ring
    have hpoch1 : (-1 : ℝ) ^ 2 * TauCeti.qPochhammer q q (2 - 1) = 1 - q := by
      change (-1 : ℝ) ^ 2 * TauCeti.qPochhammer q q 1 = 1 - q
      rw [TauCeti.qPochhammer_one]; ring
    have ha_has : HasSum (fun m ↦ a m * q ^ m)
        (2 * q * TauCeti.qPochhammerInf (-q) q + 1 - q) := by
      have hsum : HasSum (fun m ↦ a m * q ^ m) _ :=
        (h1.add hpd).congr_fun fun m ↦ by dsimp only [a]; ring
      rw [hab2, hpoch1] at hsum
      have hrhs :
          (2 * q - 1) * TauCeti.qPochhammerInf (-q) q + (1 - q) +
              TauCeti.qPochhammerInf (-q) q =
            2 * q * TauCeti.qPochhammerInf (-q) q + 1 - q := by ring
      rwa [hrhs] at hsum
    have h2pd : HasSum (fun m : ℕ ↦ (2 * ((Nat.Partition.distincts m).card : ℝ)) * q ^ m)
        (2 * TauCeti.qPochhammerInf (-q) q) :=
      (hpd.mul_left 2).congr_fun fun m ↦ by ring
    have hb_has : HasSum (fun m ↦ b m * q ^ m)
        (2 * q * TauCeti.qPochhammerInf (-q) q + 1 - q) := by
      have hsum : HasSum (fun m ↦ b m * q ^ m) _ :=
        (((hasSum_shift_pow 1 h2pd).add (hasSum_single_pow 0 1 q)).sub
          (hasSum_single_pow 1 1 q)).congr_fun fun m ↦ by dsimp only [b]; ring
      have hrhs :
          q ^ 1 * (2 * TauCeti.qPochhammerInf (-q) q) + 1 * q ^ 0 - 1 * q ^ 1 =
            2 * q * TauCeti.qPochhammerInf (-q) q + 1 - q := by ring
      rwa [hrhs] at hsum
    exact ⟨ha_has.summable, hb_has.summable, ha_has.tsum_eq.trans hb_has.tsum_eq.symm⟩
  have hn' := hcoeff n
  have h1le : 1 ≤ n := by omega
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  simp only [a, b, h1le, hne0, hne1, ↓reduceIte, add_zero, sub_zero] at hn'
  exact_mod_cast hn'

/-- For every `n > 2`, `\mathrm{spt}2_d(n) = 2 p_d(n - 1) - p_d(n)` in `ℤ`, where `p_d(m)` is
the number of partitions of `m` into distinct parts (`(Nat.Partition.distincts m).card`). -/
theorem theorem_1_3 {n : ℕ} (hn : 2 < n) :
    (sptDistinctCount 2 n : ℤ) =
      2 * ((Nat.Partition.distincts (n - 1)).card : ℤ) -
        ((Nat.Partition.distincts n).card : ℤ) := by
  have h : (sptDistinctCount 2 n : ℤ) + ((Nat.Partition.distincts n).card : ℤ) =
      2 * ((Nat.Partition.distincts (n - 1)).card : ℤ) := by
    exact_mod_cast theorem_1_3_nat hn
  omega

end DistinctPartsIdentity

end Papers.arxiv_2601_15601
