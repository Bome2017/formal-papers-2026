module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.TwoDissection
public import Papers.arxiv_2610_20135.Defs
public import Papers.arxiv_2610_20135.GeneratingFunctions

import PaperLib.Analysis.QCalculus.QGauss
import Papers.arxiv_2610_20135.MockThetaAnalytic
import Papers.arxiv_2610_20135.MockThetaWatsonProof
import Papers.arxiv_2610_20135.OpenDiscEval

/-!
# Ramanujan's Third-Order Mock Theta Identities (`\label{thm:watson}`)

Formalization of Watson's and Fine's identities (`\label{thm:watson}`, `\eqref{W1}`, `\eqref{W2}`,
`\eqref{thm:fine}`) for Ramanujan's third-order mock theta functions $f(q), \omega(q), \nu(q),
\psi(q)$ over arbitrary commutative Hausdorff topological rings.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `watson_W1`: $f(q^8) + 2 q \omega(q) + 2 q^3 \omega(-q^4) =
  (q^2; q^2)_\infty (q^4; q^4)_\infty^6 / ((q)_\infty^2 (q^8; q^8)_\infty^4)$ (`\eqref{W1}`).
* `watson_W2`: $f(q) + 4 \psi(-q) = (q)_\infty^3 / (q^2; q^2)_\infty^2$ (`\eqref{W2}`).
* `fine_identity`: $\nu(-q) = q \omega(q^2) + (q^4; q^4)_\infty^3 / (q^2; q^2)_\infty^2$
  (`\eqref{thm:fine}`).

## Source correspondence

Section 2 (`\label{thm:watson}`, `\eqref{W1}`, `\eqref{W2}`, `\eqref{thm:fine}`)
of `UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

@[expose] public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Analytic $q$-Series Identities on the Open Disc $\lVert z \rVert < 1 / 32$ -/

section AnalyticIdentities

private lemma norm_pow_lt_of_lt {z : ℂ} (hz : ‖z‖ < 1 / 32) {m : ℕ} (hm : 1 ≤ m) :
    ‖z ^ m‖ < 1 / 32 := by
  rw [norm_pow]
  calc ‖z‖ ^ m ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg z) (by linarith) hm
    _ = ‖z‖ := pow_one _
    _ < 1 / 32 := hz

private lemma sum_qBinom_mul_qPochhammer_eq_one (b Q : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      b ^ n * Q ^ (n * (n - 1)) * qBinom Q N n *
        TauCeti.qPochhammer (b * Q ^ n) Q (N - n)) = 1 := by
  induction N generalizing b with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, Nat.zero_sub, mul_zero, mul_one, one_mul, qBinom_zero_right,
      Nat.succ_sub_succ_eq_sub]
    have hsplit : (∑ k ∈ Finset.range (N + 1),
        b ^ (k + 1) * Q ^ ((k + 1) * k) * qBinom Q (N + 1) (k + 1) *
          TauCeti.qPochhammer (b * Q ^ (k + 1)) Q (N - k)) =
        (∑ k ∈ Finset.range (N + 1),
          (1 - b * Q ^ N) * (b ^ (k + 1) * Q ^ ((k + 1) * k) * qBinom Q N (k + 1) *
            TauCeti.qPochhammer (b * Q ^ (k + 1)) Q (N - 1 - k))) +
        ∑ k ∈ Finset.range (N + 1),
          (b * Q ^ N) * ((b * Q) ^ k * Q ^ (k * (k - 1)) * qBinom Q N k *
            TauCeti.qPochhammer (b * Q * Q ^ k) Q (N - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [qBinom_succ_succ', mul_add, add_mul]
      congr 1
      · by_cases hlt : k < N
        · have hsub : N - k = (N - 1 - k) + 1 := by omega
          have hexp : b * Q ^ (k + 1) * Q ^ (N - 1 - k) = b * Q ^ N := by
            rw [mul_assoc, ← pow_add]; congr 2; omega
          rw [hsub, TauCeti.qPochhammer_succ, hexp]
          ring
        · have heq : k = N := by omega
          subst heq
          rw [qBinom_eq_zero_of_lt Q (Nat.lt_succ_self k)]
          ring
      · have hexp : (k + 1) * k + (N - k) = N + k + k * (k - 1) := by
          cases k with
          | zero => simp
          | succ m =>
            have h1 : (m + 1 + 1) * (m + 1) = (m + 1) + (m + 1) + (m + 1) * m := by ring
            simp only [Nat.add_sub_cancel]; omega
        rw [mul_pow, show b * Q ^ (k + 1) = b * Q * Q ^ k by ring]
        calc b ^ (k + 1) * Q ^ ((k + 1) * k) * (Q ^ (N - k) * qBinom Q N k) *
              TauCeti.qPochhammer (b * Q * Q ^ k) Q (N - k)
            = b ^ (k + 1) * Q ^ ((k + 1) * k + (N - k)) * qBinom Q N k *
                TauCeti.qPochhammer (b * Q * Q ^ k) Q (N - k) := by rw [pow_add]; ring
          _ = b ^ (k + 1) * Q ^ (N + k + k * (k - 1)) * qBinom Q N k *
                TauCeti.qPochhammer (b * Q * Q ^ k) Q (N - k) := by rw [hexp]
          _ = b * Q ^ N * (b ^ k * Q ^ k * Q ^ (k * (k - 1)) * qBinom Q N k *
                TauCeti.qPochhammer (b * Q * Q ^ k) Q (N - k)) := by
              rw [pow_succ' b k, pow_add, pow_add]; ring
    have hshift : (∑ k ∈ Finset.range (N + 1),
        (1 - b * Q ^ N) * (b ^ (k + 1) * Q ^ ((k + 1) * k) * qBinom Q N (k + 1) *
          TauCeti.qPochhammer (b * Q ^ (k + 1)) Q (N - 1 - k))) +
        TauCeti.qPochhammer b Q (N + 1) =
        (1 - b * Q ^ N) * ∑ n ∈ Finset.range (N + 1),
          b ^ n * Q ^ (n * (n - 1)) * qBinom Q N n *
            TauCeti.qPochhammer (b * Q ^ n) Q (N - n) := by
      rw [TauCeti.qPochhammer_succ b Q N]
      nth_rw 2 [Finset.sum_range_succ']
      rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt Q (Nat.lt_succ_self N)]
      simp only [Nat.sub_zero, pow_zero, Nat.zero_sub, mul_zero, mul_one, one_mul,
        qBinom_zero_right, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
      have hsub_eq : ∀ x : ℕ, N - (x + 1) = N - 1 - x := fun x ↦ by omega
      have hrhs_eq : (∑ x ∈ Finset.range N, b ^ (x + 1) * Q ^ ((x + 1) * x) * qBinom Q N (x + 1) *
          TauCeti.qPochhammer (b * Q ^ (x + 1)) Q (N - (x + 1))) =
          ∑ x ∈ Finset.range N, b ^ (x + 1) * Q ^ ((x + 1) * x) * qBinom Q N (x + 1) *
            TauCeti.qPochhammer (b * Q ^ (x + 1)) Q (N - 1 - x) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hsub_eq x]
      rw [hrhs_eq, ← Finset.mul_sum]
      ring
    rw [hsplit, add_right_comm, hshift, ih b, ← Finset.mul_sum, ih (b * Q)]
    ring

private lemma rogers_fine_zero_left {b t Q : ℂ} (hQ : ‖Q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ n : ℕ, b * Q ^ n ≠ 1) (hb1 : ‖b‖ < 1) :
    (1 - t) * (∑' n : ℕ, t ^ n / TauCeti.qPochhammer b Q n) =
      ∑' n : ℕ, b ^ n * t ^ n * Q ^ (n * (n - 1)) /
        (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer (t * Q) Q n) := by
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at ht)
  have hQ0 : ∀ n : ℕ, TauCeti.qPochhammer Q Q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hQ
  have hb0 : ∀ n : ℕ, TauCeti.qPochhammer b Q n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb k
  have hcB := norm_qPochhammerInf_le_norm_qPochhammer hb1 hQ
  have hcQ := norm_qPochhammerInf_le_norm_qPochhammer hQ hQ
  have hb' : ‖‖b‖‖ < 1 := by simpa using hb1
  have hQ' : ‖‖Q‖‖ < 1 := by simpa using hQ
  have hposB : 0 < ‖TauCeti.qPochhammerInf (‖b‖) (‖Q‖)‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ' hb')
  have hposQ : 0 < ‖TauCeti.qPochhammerInf (‖Q‖) (‖Q‖)‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ' hQ')
  let C : ℝ := Real.exp (1 / (1 - ‖Q‖)) /
    (‖TauCeti.qPochhammerInf (‖b‖) (‖Q‖)‖ * ‖TauCeti.qPochhammerInf (‖Q‖) (‖Q‖)‖)
  have hsumm : Summable fun p : ℕ × ℕ ↦
      b ^ p.1 * Q ^ (p.1 * (p.1 - 1)) * TauCeti.qPochhammer (Q ^ (p.1 + 1)) Q p.2 /
        (TauCeti.qPochhammer b Q p.1 * TauCeti.qPochhammer Q Q p.2) * t ^ (p.1 + p.2) := by
    refine Summable.of_norm_bounded
      (summable_prod_mul_pow (C := C) (by positivity) (norm_nonneg t) ht)
      fun ⟨n, k⟩ ↦ ?_
    dsimp only
    have h1 : ‖b ^ n * Q ^ (n * (n - 1))‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      exact le_trans
        (mul_le_mul (pow_le_one₀ (norm_nonneg b) hb1.le)
          (pow_le_one₀ (norm_nonneg Q) hQ.le) (by positivity) zero_le_one)
        (by norm_num)
    have h2 : ‖TauCeti.qPochhammer (Q ^ (n + 1)) Q k‖ ≤ Real.exp (1 / (1 - ‖Q‖)) := by
      refine (QCalculus.norm_qPochhammer_le_exp _ hQ k).trans (Real.exp_le_exp.mpr ?_)
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg Q) hQ.le
    rw [norm_mul, norm_div, norm_mul (b ^ n * Q ^ (n * (n - 1))),
      norm_mul (TauCeti.qPochhammer b Q n), norm_pow]
    calc ‖b ^ n * Q ^ (n * (n - 1))‖ * ‖TauCeti.qPochhammer (Q ^ (n + 1)) Q k‖ /
            (‖TauCeti.qPochhammer b Q n‖ * ‖TauCeti.qPochhammer Q Q k‖) * ‖t‖ ^ (n + k)
        ≤ (1 * Real.exp (1 / (1 - ‖Q‖))) /
            (‖TauCeti.qPochhammerInf (‖b‖) (‖Q‖)‖ * ‖TauCeti.qPochhammerInf (‖Q‖) (‖Q‖)‖) *
            ‖t‖ ^ (n + k) := by
          refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) ?_
            (mul_pos hposB hposQ) (mul_le_mul (hcB n) (hcQ k) hposQ.le (norm_nonneg _)))
            (by positivity)
          exact mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = C * ‖t‖ ^ (n + k) := by dsimp [C]; ring
  have hrhs : (1 - t)⁻¹ * (∑' n : ℕ, b ^ n * t ^ n * Q ^ (n * (n - 1)) /
      (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer (t * Q) Q n)) =
      ∑' n : ℕ, ∑' k : ℕ,
        b ^ n * Q ^ (n * (n - 1)) * TauCeti.qPochhammer (Q ^ (n + 1)) Q k /
          (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer Q Q k) * t ^ (n + k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hinner : (∑' k : ℕ, b ^ n * Q ^ (n * (n - 1)) * TauCeti.qPochhammer (Q ^ (n + 1)) Q k /
        (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer Q Q k) * t ^ (n + k)) =
        (b ^ n * t ^ n * Q ^ (n * (n - 1)) / TauCeti.qPochhammer b Q n) *
          ∑' k : ℕ, TauCeti.qPochhammer (Q ^ (n + 1)) Q k / TauCeti.qPochhammer Q Q k * t ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [pow_add]; ring
    rw [hinner, QCalculus.tsum_qBinomial_pow (n + 1) hQ ht, TauCeti.qPochhammer_succ_left]
    field_simp [ht1, hb0 n]
  rw [eq_comm, ← inv_mul_eq_iff_eq_mul₀ ht1, hrhs]
  have hswap : (∑' n : ℕ, ∑' k : ℕ,
      b ^ n * Q ^ (n * (n - 1)) * TauCeti.qPochhammer (Q ^ (n + 1)) Q k /
        (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer Q Q k) * t ^ (n + k)) =
      ∑' N : ℕ, ∑ n ∈ Finset.range (N + 1),
        b ^ n * Q ^ (n * (n - 1)) * TauCeti.qPochhammer (Q ^ (n + 1)) Q (N - n) /
          (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer Q Q (N - n)) * t ^ (n + (N - n)) := by
    rw [tsum_sum_range_succ_eq (f := fun N n ↦
      b ^ n * Q ^ (n * (n - 1)) * TauCeti.qPochhammer (Q ^ (n + 1)) Q (N - n) /
        (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer Q Q (N - n)) * t ^ (n + (N - n)))
      (hsumm.congr fun ⟨n, k⟩ ↦ by dsimp only; rw [Nat.add_sub_cancel_left])]
    refine tsum_congr fun n ↦ tsum_congr fun k ↦ ?_
    rw [Nat.add_sub_cancel_left]
  rw [hswap]
  refine tsum_congr fun N ↦ ?_
  have hfin : (∑ n ∈ Finset.range (N + 1),
      b ^ n * Q ^ (n * (n - 1)) * TauCeti.qPochhammer (Q ^ (n + 1)) Q (N - n) /
        (TauCeti.qPochhammer b Q n * TauCeti.qPochhammer Q Q (N - n)) * t ^ (n + (N - n))) =
      (∑ n ∈ Finset.range (N + 1),
        b ^ n * Q ^ (n * (n - 1)) * qBinom Q N n *
          TauCeti.qPochhammer (b * Q ^ n) Q (N - n)) *
        (t ^ N / TauCeti.qPochhammer b Q N) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hQ_split : TauCeti.qPochhammer Q Q N =
        TauCeti.qPochhammer Q Q n * TauCeti.qPochhammer (Q ^ (n + 1)) Q (N - n) := by
      nth_rw 1 [← Nat.add_sub_of_le hnN]
      rw [TauCeti.qPochhammer_add, ← pow_succ']
    have hb_split : TauCeti.qPochhammer b Q N =
        TauCeti.qPochhammer b Q n * TauCeti.qPochhammer (b * Q ^ n) Q (N - n) := by
      nth_rw 1 [← Nat.add_sub_of_le hnN]
      exact TauCeti.qPochhammer_add b Q n (N - n)
    rw [Nat.add_sub_of_le hnN, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hQ hnN,
      hQ_split, hb_split]
    field_simp [hb0 n, hQ0 n, hQ0 (N - n),
      show TauCeti.qPochhammer (b * Q ^ n) Q (N - n) ≠ 0 by
        intro h; apply hb0 N; rw [hb_split, h, mul_zero]]
  rw [hfin, sum_qBinom_mul_qPochhammer_eq_one, one_mul]

private lemma evalAt_fine_identity {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (mockThetaNu ℂ).evalAt (-z) =
      z * (mockThetaOmega ℂ).evalAt (z ^ 2) +
        (pentagonalSeries ℂ).evalAt (z ^ 4) ^ 3 *
          ((pentagonalSeries ℂ).evalAt (z ^ 2) ^ 2)⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [evalAt_mockThetaNu hz, evalAt_mockThetaOmega hz, evalAt_pentagonalSeries hz]
    rw [tsum_eq_single (0 : ℕ) (fun n hn ↦ by simp [hn])]
    simp
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hz4 : ‖z ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
  have hz6 : ‖z ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
  have hz2' : ‖‖z ^ 2‖‖ < 1 := by simpa using hz2
  have hz4' : ‖‖z ^ 4‖‖ < 1 := by simpa using hz4
  have hnegz : ‖-z‖ < 1 / 32 := by simpa using hz
  have hz2_32 : ‖z ^ 2‖ < 1 / 32 := norm_pow_lt_of_lt hz (by norm_num)
  have hz4_32 : ‖z ^ 4‖ < 1 / 32 := norm_pow_lt_of_lt hz (by norm_num)
  have hne_pow : ∀ m : ℕ, 1 ≤ m → 1 - z ^ m ≠ 0 := fun m hm h ↦ by
    have h1 : ‖z ^ m‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    linarith
  have hq2_ne : ∀ n : ℕ, TauCeti.qPochhammer (z ^ 2) (z ^ 2) n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hz2
  have hq4_ne : ∀ n : ℕ, TauCeti.qPochhammer (z ^ 4) (z ^ 4) n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hz4
  have hqz_ne : ∀ n : ℕ, TauCeti.qPochhammer z (z ^ 2) n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
      rw [← pow_mul, ← pow_succ']
      exact fun h ↦ hne_pow (2 * k + 1) (by omega) (sub_eq_zero.mpr h.symm)
  have hqz24_ne : ∀ n : ℕ, TauCeti.qPochhammer (z ^ 2) (z ^ 4) n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
      rw [← pow_mul, ← pow_add, add_comm]
      exact fun h ↦ hne_pow (4 * k + 2) (by omega) (sub_eq_zero.mpr h.symm)
  have hqz64_ne : ∀ n : ℕ, TauCeti.qPochhammer (z ^ 6) (z ^ 4) n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
      rw [← pow_mul, ← pow_add, add_comm]
      exact fun h ↦ hne_pow (4 * k + 6) (by omega) (sub_eq_zero.mpr h.symm)
  have hc2 := norm_qPochhammerInf_le_norm_qPochhammer hz2 hz2
  have hc4 := norm_qPochhammerInf_le_norm_qPochhammer hz4 hz4
  have hp2 : 0 < ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2' hz2')
  have hp4 : 0 < ‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4' hz4')
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have h1sub_ge : ∀ m : ℕ, 1 ≤ m → 1 - ‖z‖ ≤ ‖1 - z ^ m‖ := fun m hm ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (z ^ m)
    rw [norm_one, norm_pow] at h1
    have hpow : ‖z‖ ^ m ≤ ‖z‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg z) hz1.le hm
    linarith
  have hstep1 : (mockThetaNu ℂ).evalAt (-z) =
      ∑' k : ℕ, z ^ (k * (k + 1)) / TauCeti.qPochhammer z (z ^ 2) (k + 1) := by
    rw [evalAt_mockThetaNu hnegz]
    simp only [neg_neg, neg_sq]
    let C1 : ℝ := Real.exp (1 / (1 - ‖z ^ 2‖)) /
      (‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ * ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖)
    have hs1 : Summable fun p : ℕ × ℕ ↦
        z ^ (p.1 ^ 2) * (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (p.1 + p.2) /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) p.1 * TauCeti.qPochhammer (z ^ 2) (z ^ 2) p.2)) *
          z ^ (p.1 + p.2) := by
      refine Summable.of_norm_bounded
        (summable_prod_mul_pow (C := C1) (by positivity) (norm_nonneg z) hz1)
        fun ⟨k, m⟩ ↦ ?_
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_pow]
      have h1 : ‖z‖ ^ k ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1.le
      have h2 : ‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) (k + m)‖ ≤
          Real.exp (1 / (1 - ‖z ^ 2‖)) :=
        (QCalculus.norm_qPochhammer_le_exp (z ^ 2) hz2 (k + m)).trans
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz2.le (by linarith)))
      calc ‖z‖ ^ k ^ 2 * (‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) (k + m)‖ /
              (‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) k‖ * ‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) m‖)) *
              ‖z‖ ^ (k + m)
          ≤ 1 * (Real.exp (1 / (1 - ‖z ^ 2‖)) /
              (‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ *
                ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖)) * ‖z‖ ^ (k + m) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul h1
              (div_le_div₀ (by positivity) h2 (mul_pos hp2 hp2)
                (mul_le_mul (hc2 k) (hc2 m) hp2.le (norm_nonneg _)))
              (by positivity) zero_le_one) (by positivity)
        _ = C1 * ‖z‖ ^ (k + m) := by dsimp [C1]; ring
    have hrew : (∑' n : ℕ, TauCeti.qPochhammer (-z) (z ^ 2) n * z ^ n) =
        ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          z ^ (k ^ 2) * (TauCeti.qPochhammer (z ^ 2) (z ^ 2) n /
            (TauCeti.qPochhammer (z ^ 2) (z ^ 2) k *
              TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - k))) * z ^ n := by
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.qPochhammer_eq_sum_qBinom (-z) (z ^ 2) n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hz2 hkn, neg_pow z k]
      have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul]; simp
      have hexp : (z ^ 2) ^ k.choose 2 * z ^ k = z ^ (k ^ 2) := by
        rw [← pow_mul, ← pow_add]; congr 1
        cases k with
        | zero => simp
        | succ m =>
          have hdiv : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1)))
          have hc := Nat.choose_two_right (m + 1)
          simp only [Nat.add_sub_cancel] at hc
          rw [hc, hdiv]
          ring
      calc (-1 : ℂ) ^ k * (z ^ 2) ^ k.choose 2 *
            (TauCeti.qPochhammer (z ^ 2) (z ^ 2) n /
              (TauCeti.qPochhammer (z ^ 2) (z ^ 2) k *
                TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - k))) *
            ((-1 : ℂ) ^ k * z ^ k) * z ^ n
          = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((z ^ 2) ^ k.choose 2 * z ^ k) *
              (TauCeti.qPochhammer (z ^ 2) (z ^ 2) n /
                (TauCeti.qPochhammer (z ^ 2) (z ^ 2) k *
                  TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - k))) * z ^ n := by ring
        _ = z ^ (k ^ 2) * (TauCeti.qPochhammer (z ^ 2) (z ^ 2) n /
              (TauCeti.qPochhammer (z ^ 2) (z ^ 2) k *
                TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - k))) * z ^ n := by
            rw [hneg1, one_mul, hexp]
    rw [hrew, tsum_sum_range_succ_eq
      (hs1.congr fun ⟨k, m⟩ ↦ by dsimp only; rw [Nat.add_sub_cancel_left])]
    refine tsum_congr fun k ↦ ?_
    have hinner : (∑' m : ℕ, z ^ (k ^ 2) * (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (k + m) /
        (TauCeti.qPochhammer (z ^ 2) (z ^ 2) k *
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (k + m - k))) * z ^ (k + m)) =
        (z ^ (k * (k + 1)) / TauCeti.qPochhammer (z ^ 2) (z ^ 2) k) *
          ∑' m : ℕ, TauCeti.qPochhammer (z ^ 2) (z ^ 2) (k + m) /
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) m * z ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [Nat.add_sub_cancel_left, show k * (k + 1) = k ^ 2 + k by ring, pow_add, pow_add]
      ring
    rw [hinner, QCalculus.tsum_qPochhammer_add_div_self_mul_pow k hz2 hz1]
    field_simp [hq2_ne k, hqz_ne (k + 1)]
  have hstep2 : (∑' k : ℕ, z ^ (k * (k + 1)) / TauCeti.qPochhammer z (z ^ 2) (k + 1)) =
      TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) *
        ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j * (j + 1)) /
          (TauCeti.qPochhammer (z ^ 4) (z ^ 4) j * (1 - z ^ (2 * j + 1))) := by
    let C2 : ℝ := 1 / (‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ *
      ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ * (1 - ‖z‖))
    have hs2 : Summable fun p : ℕ × ℕ ↦
        z ^ ((p.1 + p.2) * (p.1 + p.2 + 1)) *
          ((-1 : ℂ) ^ p.1 * (z ^ 2) ^ (p.1.choose 2 + p.1) /
            (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (p.1 + p.2 - p.1) *
              TauCeti.qPochhammer (z ^ 2) (z ^ 2) p.1 * (1 - z * (z ^ 2) ^ p.1))) := by
      refine Summable.of_norm_bounded
        (summable_prod_mul_pow (C := C2) (by positivity) (norm_nonneg z) hz1)
        fun ⟨j, m⟩ ↦ ?_
      dsimp only
      rw [Nat.add_sub_cancel_left, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow,
        norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      have h1 : ‖z‖ ^ ((j + m) * (j + m + 1)) ≤ ‖z‖ ^ (j + m) :=
        pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
      have h2 : ‖z ^ 2‖ ^ (j.choose 2 + j) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz2.le
      have h3 : 1 - ‖z‖ ≤ ‖1 - z * (z ^ 2) ^ j‖ := by
        rw [← pow_mul, ← pow_succ']
        exact h1sub_ge (2 * j + 1) (by omega)
      calc ‖z‖ ^ ((j + m) * (j + m + 1)) * (‖z ^ 2‖ ^ (j.choose 2 + j) /
              (‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) m‖ *
                ‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) j‖ * ‖1 - z * (z ^ 2) ^ j‖))
          ≤ ‖z‖ ^ (j + m) * (1 / (‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ *
              ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ * (1 - ‖z‖))) := by
            refine mul_le_mul h1 (div_le_div₀ zero_le_one h2
              (mul_pos (mul_pos hp2 hp2) h1z_pos)
              (mul_le_mul (mul_le_mul (hc2 m) (hc2 j) hp2.le (norm_nonneg _)) h3 h1z_pos.le
                (by positivity))) (by positivity) (by positivity)
        _ = C2 * ‖z‖ ^ (j + m) := by dsimp [C2]; ring
    have hrew2 : (∑' k : ℕ, z ^ (k * (k + 1)) / TauCeti.qPochhammer z (z ^ 2) (k + 1)) =
        ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
          z ^ (k * (k + 1)) * ((-1 : ℂ) ^ j * (z ^ 2) ^ (j.choose 2 + j) /
            (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (k - j) *
              TauCeti.qPochhammer (z ^ 2) (z ^ 2) j * (1 - z * (z ^ 2) ^ j))) := by
      refine tsum_congr fun k ↦ ?_
      rw [div_eq_mul_inv, ← one_div, ← QCalculus.sum_qChuVandermonde_inv_one_sub (hq2_ne k)
        (hqz_ne (k + 1)), Finset.mul_sum]
    rw [hrew2, tsum_sum_range_succ_eq hs2, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hinner2 : (∑' m : ℕ, z ^ ((j + m) * (j + m + 1)) *
        ((-1 : ℂ) ^ j * (z ^ 2) ^ (j.choose 2 + j) /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (j + m - j) *
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) j * (1 - z * (z ^ 2) ^ j)))) =
        ((-1 : ℂ) ^ j * z ^ (2 * j * (j + 1)) /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) j * (1 - z ^ (2 * j + 1)))) *
          ∑' m : ℕ, (-1 : ℂ) ^ m * (z ^ 2) ^ m.choose 2 * (-(z ^ (2 * j + 2))) ^ m /
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [Nat.add_sub_cancel_left, neg_pow (z ^ (2 * j + 2)) m]
      have hp1 : z * (z ^ 2) ^ j = z ^ (2 * j + 1) := by rw [← pow_mul, ← pow_succ']
      rw [hp1, ← pow_mul, ← pow_mul, ← pow_mul]
      have hneg1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← pow_add, ← two_mul]; simp
      have hcj : 2 * j.choose 2 + j = j ^ 2 := by
        rw [Nat.choose_two_right]
        cases j with
        | zero => simp
        | succ r =>
          have hdiv : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (r + 1)))
          simp only [Nat.add_sub_cancel] at hdiv ⊢
          rw [hdiv]; ring
      have hcm : 2 * m.choose 2 + m = m ^ 2 := by
        rw [Nat.choose_two_right]
        cases m with
        | zero => simp
        | succ r =>
          have hdiv : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (r + 1)))
          simp only [Nat.add_sub_cancel] at hdiv ⊢
          rw [hdiv]; ring
      have hexp : (j + m) * (j + m + 1) + 2 * (j.choose 2 + j) =
          2 * j * (j + 1) + (2 * m.choose 2 + (2 * j + 2) * m) := by
        calc (j + m) * (j + m + 1) + 2 * (j.choose 2 + j)
            = j ^ 2 + 2 * j * m + m ^ 2 + j + m + (2 * j.choose 2 + j) + j := by ring
          _ = 2 * j ^ 2 + 2 * j * m + 2 * j + (m ^ 2 + m) := by rw [hcj]; ring
          _ = 2 * j ^ 2 + 2 * j * m + 2 * j + (2 * m.choose 2 + m + m) := by rw [hcm]
          _ = 2 * j * (j + 1) + (2 * m.choose 2 + (2 * j + 2) * m) := by ring
      have hpow_l : z ^ ((j + m) * (j + m + 1)) * z ^ (2 * (j.choose 2 + j)) =
          z ^ (2 * j * (j + 1)) * z ^ (2 * m.choose 2 + (2 * j + 2) * m) := by
        rw [← pow_add, ← pow_add, hexp]
      field_simp [hq2_ne j, hq2_ne m, hne_pow (2 * j + 1) (by omega)]
      have hneg1_sq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hpow_l, hneg1_sq]
      ring
    rw [hinner2, QCalculus.tsum_euler_qPochhammerInf hz2 (-(z ^ (2 * j + 2)))]
    have hinf_split : TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) =
        TauCeti.qPochhammer (-z ^ 2) (z ^ 2) j *
          TauCeti.qPochhammerInf (-(z ^ (2 * j + 2))) (z ^ 2) := by
      have harg : -z ^ 2 * (z ^ 2) ^ j = -(z ^ (2 * j + 2)) := by
        rw [← pow_mul, neg_mul, ← pow_add]; congr 2; omega
      rw [← harg]
      exact TauCeti.qPochhammerInf_eq_qPochhammer_mul hz2 (-z ^ 2) j
    have hsq : TauCeti.qPochhammer (z ^ 4) (z ^ 4) j =
        TauCeti.qPochhammer (z ^ 2) (z ^ 2) j * TauCeti.qPochhammer (-z ^ 2) (z ^ 2) j := by
      have h := QCalculus.qPochhammer_sq_sq (z ^ 2) (z ^ 2) j
      have hz24 : (z ^ 2) ^ 2 = z ^ 4 := by ring
      rwa [hz24] at h
    rw [hinf_split, hsq]
    have hqneg_ne : TauCeti.qPochhammer (-z ^ 2) (z ^ 2) j ≠ 0 := by
      intro h; apply hq4_ne j; rw [hsq, h, mul_zero]
    field_simp [hq2_ne j, hqneg_ne, hne_pow (2 * j + 1) (by omega)]
  let A : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j * z ^ (2 * j * (j + 1)) /
    (TauCeti.qPochhammer (z ^ 4) (z ^ 4) j * (1 - z ^ (4 * j + 2)))
  let B : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j * z ^ (2 * j * (j + 2)) /
    (TauCeti.qPochhammer (z ^ 4) (z ^ 4) j * (1 - z ^ (4 * j + 2)))
  have hsumA : Summable A := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left
      (1 / (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ * (1 - ‖z‖)))) fun j ↦ ?_
    dsimp [A]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h1 : ‖z‖ ^ (2 * j * (j + 1)) ≤ ‖z‖ ^ j :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    calc ‖z‖ ^ (2 * j * (j + 1)) / (‖TauCeti.qPochhammer (z ^ 4) (z ^ 4) j‖ *
            ‖1 - z ^ (4 * j + 2)‖)
        ≤ ‖z‖ ^ j / (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ * (1 - ‖z‖)) :=
          div_le_div₀ (by positivity) h1 (mul_pos hp4 h1z_pos)
            (mul_le_mul (hc4 j) (h1sub_ge (4 * j + 2) (by omega)) h1z_pos.le (norm_nonneg _))
      _ = 1 / (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ * (1 - ‖z‖)) * ‖z‖ ^ j := by ring
  have hsumB : Summable B := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left
      (1 / (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ * (1 - ‖z‖)))) fun j ↦ ?_
    dsimp [B]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h1 : ‖z‖ ^ (2 * j * (j + 2)) ≤ ‖z‖ ^ j :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    calc ‖z‖ ^ (2 * j * (j + 2)) / (‖TauCeti.qPochhammer (z ^ 4) (z ^ 4) j‖ *
            ‖1 - z ^ (4 * j + 2)‖)
        ≤ ‖z‖ ^ j / (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ * (1 - ‖z‖)) :=
          div_le_div₀ (by positivity) h1 (mul_pos hp4 h1z_pos)
            (mul_le_mul (hc4 j) (h1sub_ge (4 * j + 2) (by omega)) h1z_pos.le (norm_nonneg _))
      _ = 1 / (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ * (1 - ‖z‖)) * ‖z‖ ^ j := by ring
  have hsplit3 : (∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j * (j + 1)) /
      (TauCeti.qPochhammer (z ^ 4) (z ^ 4) j * (1 - z ^ (2 * j + 1)))) =
      (∑' j : ℕ, A j) + z * (∑' j : ℕ, B j) := by
    rw [← tsum_mul_left, ← hsumA.tsum_add (hsumB.mul_left z)]
    refine tsum_congr fun j ↦ ?_
    dsimp [A, B]
    have hpow_eq : z ^ (4 * j + 2) = (z ^ (2 * j + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    have hpow_shift : z * z ^ (2 * j * (j + 2)) = z ^ (2 * j * (j + 1)) * z ^ (2 * j + 1) := by
      rw [← pow_succ', ← pow_add, show 2 * j * (j + 2) + 1 = 2 * j * (j + 1) + (2 * j + 1) by ring]
    have hfac : 1 - z ^ (4 * j + 2) = (1 - z ^ (2 * j + 1)) * (1 + z ^ (2 * j + 1)) := by
      rw [hpow_eq]; ring
    have h1 : 1 - z ^ (2 * j + 1) ≠ 0 := hne_pow (2 * j + 1) (by omega)
    have h2 : 1 + z ^ (2 * j + 1) ≠ 0 := by
      intro h
      have hsq : 1 - z ^ (4 * j + 2) = 0 := by rw [hfac, h, mul_zero]
      exact hne_pow (4 * j + 2) (by omega) hsq
    have h3 : 1 - z ^ (4 * j + 2) ≠ 0 := hne_pow (4 * j + 2) (by omega)
    field_simp [hq4_ne j, h1, h3]
    calc z ^ (2 * j * (j + 1)) * (1 - z ^ (4 * j + 2))
        = z ^ (2 * j * (j + 1)) * ((1 - z ^ (2 * j + 1)) * (1 + z ^ (2 * j + 1))) := by
          rw [hfac]
      _ = (1 - z ^ (2 * j + 1)) * (z ^ (2 * j * (j + 1)) +
            z ^ (2 * j * (j + 1)) * z ^ (2 * j + 1)) := by ring
      _ = (1 - z ^ (2 * j + 1)) * (z ^ (2 * j * (j + 1)) + z * z ^ (2 * j * (j + 2))) := by
          rw [hpow_shift]
  have hA_val : TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) * (∑' j : ℕ, A j) =
      (pentagonalSeries ℂ).evalAt (z ^ 4) ^ 3 * ((pentagonalSeries ℂ).evalAt (z ^ 2) ^ 2)⁻¹ := by
    have hay : TauCeti.qPochhammerInf (z ^ 2 * z ^ 4) (z ^ 4) ≠ 0 := by
      have harg : z ^ 2 * z ^ 4 = z ^ 6 := by ring
      rw [harg]
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4 hz6
    have hA_rew : (∑' j : ℕ, A j) = (1 - z ^ 2)⁻¹ *
        ∑' j : ℕ, (-1 : ℂ) ^ j * (z ^ 4) ^ j.choose 2 *
          TauCeti.qPochhammer (z ^ 2) (z ^ 4) j /
          (TauCeti.qPochhammer (z ^ 4) (z ^ 4) j * TauCeti.qPochhammer (z ^ 6) (z ^ 4) j) *
          (z ^ 4) ^ j := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp [A]
      have hqp_rel : (1 - z ^ 2) * TauCeti.qPochhammer (z ^ 6) (z ^ 4) j =
          TauCeti.qPochhammer (z ^ 2) (z ^ 4) j * (1 - z ^ (4 * j + 2)) := by
        have h1 := TauCeti.qPochhammer_succ_left (z ^ 2) (z ^ 4) j
        have h2 := TauCeti.qPochhammer_succ (z ^ 2) (z ^ 4) j
        have harg1 : z ^ 2 * z ^ 4 = z ^ 6 := by ring
        have harg2 : z ^ 2 * (z ^ 4) ^ j = z ^ (4 * j + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [harg1] at h1
        rw [harg2] at h2
        rw [← h1, h2]
      have hexp : z ^ (2 * j * (j + 1)) = (z ^ 4) ^ j.choose 2 * (z ^ 4) ^ j := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
        rw [Nat.choose_two_right]
        cases j with
        | zero => simp
        | succ r =>
          have hdiv : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (r + 1)))
          simp only [Nat.add_sub_cancel] at hdiv ⊢
          linarith [hdiv]
      rw [hexp]
      have h4j2 : 1 - z ^ (4 * j + 2) ≠ 0 := hne_pow (4 * j + 2) (by omega)
      have h12 : 1 - z ^ 2 ≠ 0 := hne_pow 2 (by omega)
      have hrel' : (1 - z ^ (4 * j + 2))⁻¹ = (1 - z ^ 2)⁻¹ *
          (TauCeti.qPochhammer (z ^ 2) (z ^ 4) j / TauCeti.qPochhammer (z ^ 6) (z ^ 4) j) := by
        field_simp [h4j2, h12, hqz64_ne j]
        rw [hqp_rel]
        ring
      rw [div_eq_mul_inv, mul_inv, hrel']
      ring
    have hcg := QCalculus.tsum_confluent_qGauss (z ^ 2) (z ^ 4) hz4 hay
    have harg6 : z ^ 2 * z ^ 4 = z ^ 6 := by ring
    rw [harg6] at hcg
    rw [hA_rew, hcg, evalAt_pentagonalSeries hz4_32, evalAt_pentagonalSeries hz2_32]
    have hshift : TauCeti.qPochhammerInf (z ^ 2) (z ^ 4) =
        (1 - z ^ 2) * TauCeti.qPochhammerInf (z ^ 6) (z ^ 4) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hz4 (z ^ 2)
      rwa [harg6] at h
    have hsq : TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) =
        TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) := by
      have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (z ^ 2) hz2
      have hz24 : (z ^ 2) ^ 2 = z ^ 4 := by ring
      rwa [hz24] at h
    have heo : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) =
        TauCeti.qPochhammerInf (z ^ 2) (z ^ 4) * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) := by
      have h := QCalculus.qPochhammerInf_eq_mul_even_odd (z ^ 2) hz2
      have hz24 : (z ^ 2) ^ 2 = z ^ 4 := by ring
      have hz22 : z ^ 2 * z ^ 2 = z ^ 4 := by ring
      rwa [hz24, hz22] at h
    have hne_z2 : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2 hz2
    have hne_z24 : TauCeti.qPochhammerInf (z ^ 2) (z ^ 4) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4 hz2
    have hne_z64 : TauCeti.qPochhammerInf (z ^ 6) (z ^ 4) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4 hz6
    have h12 : 1 - z ^ 2 ≠ 0 := hne_pow 2 (by omega)
    field_simp [h12, hne_z2, hne_z24, hne_z64]
    calc TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) *
          TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 2
        = (TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2)) *
            TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) := by
          ring
      _ = TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) ^ 2 *
            (TauCeti.qPochhammerInf (z ^ 2) (z ^ 4) * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4)) := by
          rw [← hsq, ← heo]; ring
      _ = (1 - z ^ 2) * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) ^ 3 *
            TauCeti.qPochhammerInf (z ^ 6) (z ^ 4) := by rw [hshift]; ring
  have hB_val : TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) * (∑' j : ℕ, B j) =
      (mockThetaOmega ℂ).evalAt (z ^ 2) := by
    let C3 : ℝ := 1 / ‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖
    have hs3 : Summable (Function.uncurry fun m j : ℕ ↦
        (-1 : ℂ) ^ j * z ^ (2 * j * (j + 2)) / TauCeti.qPochhammer (z ^ 4) (z ^ 4) j *
          (z ^ (4 * j + 2)) ^ m) := by
      refine Summable.of_norm_bounded
        ((summable_prod_mul_pow (C := C3) (by positivity) (norm_nonneg z) hz1).comp_injective
          Prod.swap_injective)
        fun ⟨m, j⟩ ↦ ?_
      dsimp [Function.uncurry, Prod.swap]
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_pow, norm_pow, ← pow_mul, div_mul_eq_mul_div, ← pow_add]
      have h1 : ‖z‖ ^ (2 * j * (j + 2) + (4 * j + 2) * m) ≤ ‖z‖ ^ (j + m) :=
        pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
      calc ‖z‖ ^ (2 * j * (j + 2) + (4 * j + 2) * m) / ‖TauCeti.qPochhammer (z ^ 4) (z ^ 4) j‖
          ≤ ‖z‖ ^ (j + m) / ‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ :=
            div_le_div₀ (by positivity) h1 hp4 (hc4 j)
        _ = C3 * ‖z‖ ^ (j + m) := by dsimp [C3]; ring
    have hB_geom : (∑' j : ℕ, B j) = ∑' m : ℕ, z ^ (2 * m) *
        ∑' j : ℕ, (-1 : ℂ) ^ j * (z ^ 4) ^ j.choose 2 * (z ^ (4 * m + 6)) ^ j /
          TauCeti.qPochhammer (z ^ 4) (z ^ 4) j := by
      have h1 : (∑' j : ℕ, B j) = ∑' j : ℕ, ∑' m : ℕ,
          (-1 : ℂ) ^ j * z ^ (2 * j * (j + 2)) / TauCeti.qPochhammer (z ^ 4) (z ^ 4) j *
            (z ^ (4 * j + 2)) ^ m := by
        refine tsum_congr fun j ↦ ?_
        dsimp [B]
        have hnz : ‖z ^ (4 * j + 2)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
        rw [← div_div, div_eq_mul_inv _ (1 - z ^ (4 * j + 2)),
          ← tsum_geometric_of_norm_lt_one hnz, ← tsum_mul_left]
      rw [h1, hs3.tsum_comm]
      refine tsum_congr fun m ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      have hcj : 2 * j.choose 2 + j = j ^ 2 := by
        rw [Nat.choose_two_right]
        cases j with
        | zero => simp
        | succ r =>
          have hdiv : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (r + 1)))
          simp only [Nat.add_sub_cancel] at hdiv ⊢
          rw [hdiv]; ring
      have hexp : 2 * j * (j + 2) + (4 * j + 2) * m =
          2 * m + (4 * j.choose 2 + (4 * m + 6) * j) := by
        have hsqj : 2 * j * (j + 2) = 2 * (2 * j.choose 2 + j) + 4 * j := by
          calc 2 * j * (j + 2) = 2 * j ^ 2 + 4 * j := by ring
            _ = 2 * (2 * j.choose 2 + j) + 4 * j := by rw [hcj]
        rw [hsqj]; ring
      have hpow : z ^ (2 * j * (j + 2)) * z ^ ((4 * j + 2) * m) =
          z ^ (2 * m) * z ^ (4 * j.choose 2) * z ^ ((4 * m + 6) * j) := by
        rw [← pow_add, ← pow_add, ← pow_add, hexp, add_assoc]
      calc (-1 : ℂ) ^ j * z ^ (2 * j * (j + 2)) / TauCeti.qPochhammer (z ^ 4) (z ^ 4) j *
            z ^ ((4 * j + 2) * m)
          = (-1 : ℂ) ^ j * (z ^ (2 * j * (j + 2)) * z ^ ((4 * j + 2) * m)) /
              TauCeti.qPochhammer (z ^ 4) (z ^ 4) j := by ring
        _ = z ^ (2 * m) * ((-1 : ℂ) ^ j * z ^ (4 * j.choose 2) * z ^ ((4 * m + 6) * j) /
              TauCeti.qPochhammer (z ^ 4) (z ^ 4) j) := by rw [hpow]; ring
    have hB_euler : (∑' j : ℕ, B j) =
        ∑' m : ℕ, z ^ (2 * m) * TauCeti.qPochhammerInf (z ^ (4 * m + 6)) (z ^ 4) := by
      rw [hB_geom]
      refine tsum_congr fun m ↦ ?_
      rw [QCalculus.tsum_euler_qPochhammerInf hz4 (z ^ (4 * m + 6))]
    have hinf_neg : TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) *
        TauCeti.qPochhammerInf (z ^ 2) (z ^ 4) = 1 := by
      have hsq : TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) =
          TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) := by
        have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (z ^ 2) hz2
        have hz24 : (z ^ 2) ^ 2 = z ^ 4 := by ring
        rwa [hz24] at h
      have heo : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) =
          TauCeti.qPochhammerInf (z ^ 2) (z ^ 4) * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) := by
        have h := QCalculus.qPochhammerInf_eq_mul_even_odd (z ^ 2) hz2
        have hz24 : (z ^ 2) ^ 2 = z ^ 4 := by ring
        have hz22 : z ^ 2 * z ^ 2 = z ^ 4 := by ring
        rwa [hz24, hz22] at h
      have hne_z2 : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ≠ 0 :=
        TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2 hz2
      have hne_z4 : TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) ≠ 0 :=
        TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4 hz4
      have hmul : (TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) *
          TauCeti.qPochhammerInf (z ^ 2) (z ^ 4)) *
          (TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) *
            TauCeti.qPochhammerInf (z ^ 4) (z ^ 4)) =
          1 * (TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) *
            TauCeti.qPochhammerInf (z ^ 4) (z ^ 4)) := by
        calc (TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) *
              TauCeti.qPochhammerInf (z ^ 2) (z ^ 4)) *
              (TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4))
            = (TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2)) *
                (TauCeti.qPochhammerInf (z ^ 2) (z ^ 4) *
                  TauCeti.qPochhammerInf (z ^ 4) (z ^ 4)) := by
              ring
          _ = TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) := by
              rw [← hsq, ← heo]
          _ = 1 * (TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) *
                TauCeti.qPochhammerInf (z ^ 4) (z ^ 4)) := by
              ring
      exact mul_right_cancel₀ (mul_ne_zero hne_z2 hne_z4) hmul
    have hB_qp : TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) * (∑' j : ℕ, B j) =
        ∑' m : ℕ, z ^ (2 * m) / TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1) := by
      rw [hB_euler, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hrel := TauCeti.qPochhammerInf_eq_qPochhammer_mul hz4 (z ^ 2) (m + 1)
      have harg : z ^ 2 * (z ^ 4) ^ (m + 1) = z ^ (4 * m + 6) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [harg] at hrel
      calc TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) *
            (z ^ (2 * m) * TauCeti.qPochhammerInf (z ^ (4 * m + 6)) (z ^ 4))
          = (TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) *
              (TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1) *
                TauCeti.qPochhammerInf (z ^ (4 * m + 6)) (z ^ 4))) *
              (z ^ (2 * m) / TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1)) := by
            field_simp [hqz24_ne (m + 1)]
        _ = (TauCeti.qPochhammerInf (-z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (z ^ 2) (z ^ 4)) *
              (z ^ (2 * m) / TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1)) := by rw [← hrel]
        _ = z ^ (2 * m) / TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1) := by rw [hinf_neg, one_mul]
    have hrf := rogers_fine_zero_left (b := z ^ 6) (t := z ^ 2) (Q := z ^ 4) hz4 hz2
      (fun n h ↦ by
        rw [← pow_mul, ← pow_add] at h
        exact hne_pow (6 + 4 * n) (by omega) (sub_eq_zero.mpr h.symm)) hz6
    have harg6 : z ^ 2 * z ^ 4 = z ^ 6 := by ring
    rw [harg6] at hrf
    have h12 : 1 - z ^ 2 ≠ 0 := hne_pow 2 (by omega)
    rw [hB_qp, evalAt_mockThetaOmega hz2_32]
    have hleft : (1 - z ^ 2) ^ 2 *
        (∑' m : ℕ, z ^ (2 * m) / TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1)) =
        (1 - z ^ 2) * ∑' m : ℕ, (z ^ 2) ^ m / TauCeti.qPochhammer (z ^ 6) (z ^ 4) m := by
      rw [sq, mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left, harg6, ← pow_mul]
      field_simp [h12, hqz64_ne m]
    have hright : (∑' m : ℕ, (z ^ 6) ^ m * (z ^ 2) ^ m * (z ^ 4) ^ (m * (m - 1)) /
        (TauCeti.qPochhammer (z ^ 6) (z ^ 4) m * TauCeti.qPochhammer (z ^ 6) (z ^ 4) m)) =
        (1 - z ^ 2) ^ 2 *
          ∑' m : ℕ, (z ^ 2) ^ (2 * m * (m + 1)) /
            TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1) ^ 2 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left, harg6]
      have hexp : (z ^ 6) ^ m * (z ^ 2) ^ m * (z ^ 4) ^ (m * (m - 1)) =
          (z ^ 2) ^ (2 * m * (m + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        cases m with
        | zero => norm_num
        | succ r =>
          have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
          rw [hsub]; ring
      rw [hexp]
      field_simp [h12, hqz64_ne m]
    have hcomb : (1 - z ^ 2) ^ 2 *
        (∑' m : ℕ, z ^ (2 * m) / TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1)) =
        (1 - z ^ 2) ^ 2 *
          ∑' m : ℕ, (z ^ 2) ^ (2 * m * (m + 1)) /
            TauCeti.qPochhammer (z ^ 2) (z ^ 4) (m + 1) ^ 2 := by
      rw [hleft, hrf, hright]
    have hcancel := mul_left_cancel₀ (pow_ne_zero 2 h12) hcomb
    simpa only [← pow_mul] using hcancel
  rw [hstep1, hstep2, hsplit3, mul_add, ← mul_assoc, mul_comm _ z, mul_assoc z, hB_val, hA_val,
    add_comm]

end AnalyticIdentities

/-! ### Watson's and Fine's Identities over Arbitrary Commutative Rings (`\label{thm:watson}`) -/

section PublicIdentities

private lemma watson_W1_C :
    expand 8 (NeZero.ne 8) (mockThetaF ℂ) + (2 : ℕ) • (X * mockThetaOmega ℂ) +
      (2 : ℕ) • (X ^ 3 * expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega ℂ))) =
    expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) * expand 4 (NeZero.ne 4) (pentagonalSeries ℂ) ^ 6 *
      Ring.inverse (pentagonalSeries ℂ ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 4) := by
  have h1 : (expand 8 (NeZero.ne 8) (mockThetaF ℂ)).OnOpenDisc (1 / 32) :=
    onOpenDisc_expand onOpenDisc_mockThetaF (NeZero.ne 8)
  have h2 : (X * mockThetaOmega ℂ).OnOpenDisc (1 / 32) :=
    onOpenDisc_X.mul onOpenDisc_mockThetaOmega
  have h3 : (X ^ 3 *
      expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega ℂ))).OnOpenDisc (1 / 32) :=
    (onOpenDisc_X.pow 3).mul
      (onOpenDisc_expand (onOpenDisc_rescale_neg_one onOpenDisc_mockThetaOmega) (NeZero.ne 4))
  have hL : (expand 8 (NeZero.ne 8) (mockThetaF ℂ) + (2 : ℕ) • (X * mockThetaOmega ℂ) +
      (2 : ℕ) • (X ^ 3 * expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega ℂ)))).OnOpenDisc
        (1 / 32) := by
    rw [two_nsmul, two_nsmul]
    exact (h1.add (h2.add h2)).add (h3.add h3)
  have hR1 : (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ)).OnOpenDisc (1 / 32) :=
    onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 2)
  have hR2 : (expand 4 (NeZero.ne 4) (pentagonalSeries ℂ) ^ 6).OnOpenDisc (1 / 32) :=
    (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 4)).pow 6
  have hR : (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) *
      expand 4 (NeZero.ne 4) (pentagonalSeries ℂ) ^ 6 *
      Ring.inverse (pentagonalSeries ℂ ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 4)).OnOpenDisc (1 / 32) :=
    (hR1.mul hR2).mul onOpenDisc_inv_pentagonalSeries_sq_mul_expand8_pow4
  refine eq_of_onOpenDisc_evalAt_eq hL hR fun z hz ↦ ?_
  have hu : IsUnit (pentagonalSeries ℂ ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 4) :=
    ((isUnit_pentagonalSeries ℂ).pow 2).mul ((isUnit_expand_pentagonalSeries ℂ (NeZero.ne 8)).pow 4)
  have hP_od : (pentagonalSeries ℂ ^ 2 *
      expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 4).OnOpenDisc (1 / 32) :=
    (onOpenDisc_pentagonalSeries.pow 2).mul
      ((onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 8)).pow 4)
  rw [two_nsmul, two_nsmul, (h1.add (h2.add h2)).evalAt_add (h3.add h3) hz,
    h1.evalAt_add (h2.add h2) hz, h2.evalAt_add h2 hz, h3.evalAt_add h3 hz,
    evalAt_expand (NeZero.ne 8) z, onOpenDisc_X.evalAt_mul onOpenDisc_mockThetaOmega hz, evalAt_X,
    (onOpenDisc_X.pow 3).evalAt_mul
      (onOpenDisc_expand (onOpenDisc_rescale_neg_one onOpenDisc_mockThetaOmega) (NeZero.ne 4)) hz,
    evalAt_pow_onOpenDisc onOpenDisc_X 3 hz, evalAt_X, evalAt_expand (NeZero.ne 4) z,
    evalAt_rescale_neg_one,
    (hR1.mul hR2).evalAt_mul onOpenDisc_inv_pentagonalSeries_sq_mul_expand8_pow4 hz,
    hR1.evalAt_mul hR2 hz, evalAt_expand (NeZero.ne 2) z,
    evalAt_pow_onOpenDisc (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 4)) 6 hz,
    evalAt_expand (NeZero.ne 4) z,
    evalAt_ringInverse_of_isUnit hu hP_od onOpenDisc_inv_pentagonalSeries_sq_mul_expand8_pow4 hz,
    (onOpenDisc_pentagonalSeries.pow 2).evalAt_mul
      ((onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 8)).pow 4) hz,
    evalAt_pow_onOpenDisc onOpenDisc_pentagonalSeries 2 hz,
    evalAt_pow_onOpenDisc (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 8)) 4 hz,
    evalAt_expand (NeZero.ne 8) z]
  have hlhs : (mockThetaF ℂ).evalAt (z ^ 8) +
      (z * (mockThetaOmega ℂ).evalAt z + z * (mockThetaOmega ℂ).evalAt z) +
      (z ^ 3 * (mockThetaOmega ℂ).evalAt (-(z ^ 4)) +
        z ^ 3 * (mockThetaOmega ℂ).evalAt (-(z ^ 4))) =
      (mockThetaF ℂ).evalAt (z ^ 8) + 2 * (z * (mockThetaOmega ℂ).evalAt z) +
        2 * (z ^ 3 * (mockThetaOmega ℂ).evalAt (-(z ^ 4))) := by ring
  rw [hlhs]
  exact evalAt_watson_W1 hz

private lemma watson_W2_C :
    mockThetaF ℂ + (4 : ℕ) • rescale (-1) (mockThetaPsi ℂ) =
      pentagonalSeries ℂ ^ 3 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2) := by
  have h2 : (rescale (-1) (mockThetaPsi ℂ)).OnOpenDisc (1 / 32) :=
    onOpenDisc_rescale_neg_one onOpenDisc_mockThetaPsi
  have h4 : ((4 : ℕ) • rescale (-1) (mockThetaPsi ℂ)).OnOpenDisc (1 / 32) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
    exact (h2.add h2).add (h2.add h2)
  have hL : (mockThetaF ℂ + (4 : ℕ) • rescale (-1) (mockThetaPsi ℂ)).OnOpenDisc (1 / 32) :=
    onOpenDisc_mockThetaF.add h4
  have hR : (pentagonalSeries ℂ ^ 3 *
      Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2)).OnOpenDisc (1 / 32) :=
    (onOpenDisc_pentagonalSeries.pow 3).mul
      (onOpenDisc_expand onOpenDisc_inv_pentagonalSeries_sq (NeZero.ne 2) |> fun h ↦ by
        rwa [expand_ringInverse_of_isUnit (NeZero.ne 2) ((isUnit_pentagonalSeries ℂ).pow 2),
          map_pow] at h)
  refine eq_of_onOpenDisc_evalAt_eq hL hR fun z hz ↦ ?_
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℂ (NeZero.ne 2)).pow 2
  have hP_od : (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2).OnOpenDisc (1 / 32) :=
    (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 2)).pow 2
  have hinv_od : (Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2)).OnOpenDisc
      (1 / 32) := by
    have h := onOpenDisc_expand onOpenDisc_inv_pentagonalSeries_sq (NeZero.ne 2)
    rwa [expand_ringInverse_of_isUnit (NeZero.ne 2) ((isUnit_pentagonalSeries ℂ).pow 2),
      map_pow] at h
  rw [onOpenDisc_mockThetaF.evalAt_add h4 hz,
    show (4 : ℕ) • rescale (-1) (mockThetaPsi ℂ) =
      (rescale (-1) (mockThetaPsi ℂ) + rescale (-1) (mockThetaPsi ℂ)) +
      (rescale (-1) (mockThetaPsi ℂ) + rescale (-1) (mockThetaPsi ℂ)) by
        rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul],
    (h2.add h2).evalAt_add (h2.add h2) hz, h2.evalAt_add h2 hz, evalAt_rescale_neg_one,
    (onOpenDisc_pentagonalSeries.pow 3).evalAt_mul hinv_od hz,
    evalAt_pow_onOpenDisc onOpenDisc_pentagonalSeries 3 hz,
    evalAt_ringInverse_of_isUnit hu hP_od hinv_od hz,
    evalAt_pow_onOpenDisc (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 2)) 2 hz,
    evalAt_expand (NeZero.ne 2) z]
  have hlhs : (mockThetaF ℂ).evalAt z +
      (((mockThetaPsi ℂ).evalAt (-z) + (mockThetaPsi ℂ).evalAt (-z)) +
       ((mockThetaPsi ℂ).evalAt (-z) + (mockThetaPsi ℂ).evalAt (-z))) =
      (mockThetaF ℂ).evalAt z + 4 * (mockThetaPsi ℂ).evalAt (-z) := by ring
  rw [hlhs]
  exact evalAt_watson_W2 hz

private lemma fine_identity_C :
    rescale (-1) (mockThetaNu ℂ) =
      X * expand 2 (NeZero.ne 2) (mockThetaOmega ℂ) +
        expand 4 (NeZero.ne 4) (pentagonalSeries ℂ) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2) := by
  have hL : (rescale (-1) (mockThetaNu ℂ)).OnOpenDisc (1 / 32) :=
    onOpenDisc_rescale_neg_one onOpenDisc_mockThetaNu
  have hR1 : (X * expand 2 (NeZero.ne 2) (mockThetaOmega ℂ)).OnOpenDisc (1 / 32) :=
    onOpenDisc_X.mul (onOpenDisc_expand onOpenDisc_mockThetaOmega (NeZero.ne 2))
  have hinv_od : (Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2)).OnOpenDisc
      (1 / 32) := by
    have h := onOpenDisc_expand onOpenDisc_inv_pentagonalSeries_sq (NeZero.ne 2)
    rwa [expand_ringInverse_of_isUnit (NeZero.ne 2) ((isUnit_pentagonalSeries ℂ).pow 2),
      map_pow] at h
  have hR2 : (expand 4 (NeZero.ne 4) (pentagonalSeries ℂ) ^ 3 *
      Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2)).OnOpenDisc (1 / 32) :=
    ((onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 4)).pow 3).mul hinv_od
  refine eq_of_onOpenDisc_evalAt_eq hL (hR1.add hR2) fun z hz ↦ ?_
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℂ (NeZero.ne 2)).pow 2
  have hP_od : (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 2).OnOpenDisc (1 / 32) :=
    (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 2)).pow 2
  rw [evalAt_rescale_neg_one, hR1.evalAt_add hR2 hz,
    onOpenDisc_X.evalAt_mul (onOpenDisc_expand onOpenDisc_mockThetaOmega (NeZero.ne 2)) hz,
    evalAt_X, evalAt_expand (NeZero.ne 2) z,
    ((onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 4)).pow 3).evalAt_mul hinv_od hz,
    evalAt_pow_onOpenDisc (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 4)) 3 hz,
    evalAt_expand (NeZero.ne 4) z,
    evalAt_ringInverse_of_isUnit hu hP_od hinv_od hz,
    evalAt_pow_onOpenDisc (onOpenDisc_expand onOpenDisc_pentagonalSeries (NeZero.ne 2)) 2 hz,
    evalAt_expand (NeZero.ne 2) z]
  exact evalAt_fine_identity hz

private lemma watson_W1_Z :
    let _ : TopologicalSpace ℤ := ⊥
    expand 8 (NeZero.ne 8) (mockThetaF ℤ) + (2 : ℕ) • (X * mockThetaOmega ℤ) +
      (2 : ℕ) • (X ^ 3 * expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega ℤ))) =
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 6 *
      Ring.inverse (pentagonalSeries ℤ ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 4) := by
  let _ : TopologicalSpace ℤ := ⊥
  refine PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
  have hu : IsUnit (pentagonalSeries ℤ ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 4) :=
    ((isUnit_pentagonalSeries ℤ).pow 2).mul ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 8)).pow 4)
  simp only [map_add, map_mul, map_pow, map_nsmul, map_X, map_expand, map_rescale_neg_one,
    map_mockThetaF, map_mockThetaOmega, map_pentagonalSeries, map_ringInverse_of_isUnit _ hu]
  exact watson_W1_C

private lemma watson_W2_Z :
    let _ : TopologicalSpace ℤ := ⊥
    mockThetaF ℤ + (4 : ℕ) • rescale (-1) (mockThetaPsi ℤ) =
      pentagonalSeries ℤ ^ 3 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) := by
  let _ : TopologicalSpace ℤ := ⊥
  refine PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 2
  simp only [map_add, map_mul, map_pow, map_nsmul, map_expand, map_rescale_neg_one,
    map_mockThetaF, map_mockThetaPsi, map_pentagonalSeries, map_ringInverse_of_isUnit _ hu]
  exact watson_W2_C

private lemma fine_identity_Z :
    let _ : TopologicalSpace ℤ := ⊥
    rescale (-1) (mockThetaNu ℤ) =
      X * expand 2 (NeZero.ne 2) (mockThetaOmega ℤ) +
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) := by
  let _ : TopologicalSpace ℤ := ⊥
  refine PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 2
  simp only [map_add, map_mul, map_pow, map_X, map_expand, map_rescale_neg_one,
    map_mockThetaNu, map_mockThetaOmega, map_pentagonalSeries, map_ringInverse_of_isUnit _ hu]
  exact fine_identity_C

/-- Watson's third-order mock theta identity (`\eqref{W1}` in `\label{thm:watson}`):
$f(q^8) + 2 q \omega(q) + 2 q^3 \omega(-q^4) =
(q^2; q^2)_\infty (q^4; q^4)_\infty^6 / ((q)_\infty^2 (q^8; q^8)_\infty^4)$. -/
theorem watson_W1 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    expand 8 (NeZero.ne 8) (mockThetaF R) + (2 : ℕ) • (X * mockThetaOmega R) +
      (2 : ℕ) • (X ^ 3 * expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega R))) =
    expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
      Ring.inverse (pentagonalSeries R ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4) := by
  let _ : TopologicalSpace ℤ := ⊥
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) watson_W1_Z
  have hu : IsUnit (pentagonalSeries ℤ ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 4) :=
    ((isUnit_pentagonalSeries ℤ).pow 2).mul ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 8)).pow 4)
  simpa only [map_add, map_mul, map_pow, map_nsmul, map_X, map_expand, map_rescale_neg_one,
    map_mockThetaF, map_mockThetaOmega, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ hu] using h

/-- Watson's third-order mock theta identity (`\eqref{W2}` in `\label{thm:watson}`):
$f(q) + 4 \psi(-q) = (q)_\infty^3 / (q^2; q^2)_\infty^2$. -/
theorem watson_W2 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    mockThetaF R + (4 : ℕ) • rescale (-1) (mockThetaPsi R) =
      pentagonalSeries R ^ 3 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) := by
  let _ : TopologicalSpace ℤ := ⊥
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) watson_W2_Z
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 2
  simpa only [map_add, map_mul, map_pow, map_nsmul, map_expand, map_rescale_neg_one,
    map_mockThetaF, map_mockThetaPsi, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ hu] using h

/-- Fine's third-order mock theta identity (`\eqref{thm:fine}` in `\label{thm:watson}`):
$\nu(-q) = q \omega(q^2) + (q^4; q^4)_\infty^3 / (q^2; q^2)_\infty^2$. -/
theorem fine_identity (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    rescale (-1) (mockThetaNu R) =
      X * expand 2 (NeZero.ne 2) (mockThetaOmega R) +
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) := by
  let _ : TopologicalSpace ℤ := ⊥
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fine_identity_Z
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 2
  simpa only [map_add, map_mul, map_pow, map_X, map_expand, map_rescale_neg_one,
    map_mockThetaNu, map_mockThetaOmega, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ hu] using h

end PublicIdentities

end Papers.arxiv_2610_20135
