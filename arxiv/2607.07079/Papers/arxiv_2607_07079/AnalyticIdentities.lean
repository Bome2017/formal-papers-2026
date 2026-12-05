module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Analytic
   proofs of Andrews-Bachraoui identities related to two-color partitions with evens in one
   color", arXiv:2607.07079, https://arxiv.org/abs/2607.07079. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Summation

/-!
# Analytic Proofs of the Andrews--Bachraoui $q$-Series Identities

Formalization of Section 3 of Gaurab Bardhan and Nipen Saikia, *"Analytic proofs of
Andrews-Bachraoui identities related to two-color partitions with evens in one color"*
(`arXiv:2607.07079`), establishing the two $q$-series identities connected with the two-color
partition functions $F(n)$ and $H(n)$ via elementary telescoping partial sums and infinite-product
limits over complete normed fields.

## Main declarations

* First Andrews--Bachraoui identity:
  `Papers.arxiv_2607_07079.openProblemOne_lhs_partial_sum`,
  `Papers.arxiv_2607_07079.openProblemOne_rhs_partial_sum`,
  `Papers.arxiv_2607_07079.hasSum_openProblemOne_lhs`,
  `Papers.arxiv_2607_07079.tsum_openProblemOne_lhs`,
  `Papers.arxiv_2607_07079.hasSum_openProblemOne_rhs`,
  `Papers.arxiv_2607_07079.tsum_openProblemOne_rhs`,
  `Papers.arxiv_2607_07079.openProblemOne_eq`.
* Second Andrews--Bachraoui identity:
  `Papers.arxiv_2607_07079.openProblemTwo_lhs_partial_sum`,
  `Papers.arxiv_2607_07079.openProblemTwo_rhs_partial_sum`,
  `Papers.arxiv_2607_07079.hasSum_openProblemTwo_lhs`,
  `Papers.arxiv_2607_07079.tsum_openProblemTwo_lhs`,
  `Papers.arxiv_2607_07079.hasSum_openProblemTwo_rhs`,
  `Papers.arxiv_2607_07079.tsum_openProblemTwo_rhs`,
  `Papers.arxiv_2607_07079.openProblemTwo_eq`.
* Concrete non-vacuity witnesses at $q = 1 / 2$ on $\mathbb{R}$ and $\mathbb{C}$:
  `Papers.arxiv_2607_07079.openProblemOne_witness_real`,
  `Papers.arxiv_2607_07079.openProblemOne_witness_complex`,
  `Papers.arxiv_2607_07079.openProblemTwo_witness_real`,
  `Papers.arxiv_2607_07079.openProblemTwo_witness_complex`.

## Source correspondence

* `2-color-ident.tex`, Section 3:
  - Equation `(3.2)`: `Papers.arxiv_2607_07079.openProblemOne_lhs_partial_sum`.
  - Equation `(3.3)`: `Papers.arxiv_2607_07079.hasSum_openProblemOne_lhs`,
    `Papers.arxiv_2607_07079.tsum_openProblemOne_lhs`.
  - Equation `(3.5)`: `Papers.arxiv_2607_07079.openProblemOne_rhs_partial_sum`.
  - Equation `(3.6)`: `Papers.arxiv_2607_07079.hasSum_openProblemOne_rhs`,
    `Papers.arxiv_2607_07079.tsum_openProblemOne_rhs`.
  - Identity `(1.1)`: `Papers.arxiv_2607_07079.openProblemOne_eq`.
  - Equation `(3.8)`: `Papers.arxiv_2607_07079.openProblemTwo_lhs_partial_sum`.
  - Equation `(3.9)`: `Papers.arxiv_2607_07079.hasSum_openProblemTwo_lhs`,
    `Papers.arxiv_2607_07079.tsum_openProblemTwo_lhs`.
  - Equation `(3.11)`: `Papers.arxiv_2607_07079.openProblemTwo_rhs_partial_sum`.
  - Equation `(3.12)`: `Papers.arxiv_2607_07079.hasSum_openProblemTwo_rhs`,
    `Papers.arxiv_2607_07079.tsum_openProblemTwo_rhs`.
  - Identity `(1.2)`: `Papers.arxiv_2607_07079.openProblemTwo_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07079

/-! ### Internal norm, nonvanishing, and convergence helpers -/

section Helpers

private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) : 1 - q ^ m ≠ 0 := by
  intro h
  have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_add_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) : 1 + q ^ m ≠ 0 := by
  intro h
  have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm
  have hqm : q ^ m = -1 := eq_neg_of_add_eq_zero_right h
  rw [hqm, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammerInf_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    TauCeti.qPochhammerInf (q ^ m) (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm)

private lemma qPochhammerInf_neg_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    TauCeti.qPochhammerInf (-q ^ m) (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
    (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm)

private lemma tendsto_pow_two_mul_add {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ q ^ (2 * n + k)) Filter.atTop (nhds 0) := by
  have h : (fun n : ℕ ↦ q ^ (2 * n + k)) = fun n : ℕ ↦ q ^ k * (q ^ 2) ^ n :=
    funext fun n ↦ by rw [← pow_mul, ← pow_add, add_comm]
  rw [h]
  simpa only [mul_zero] using
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_sq_lt_one hq))

private lemma tendsto_qPochhammerInf_pow_two_mul_add {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (q ^ (2 * n + k)) (q ^ 2))
      Filter.atTop (nhds 1) :=
  TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_sq_lt_one hq)
    (tendsto_pow_two_mul_add hq k)

private lemma tendsto_qPochhammerInf_neg_pow_two_mul_add {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (-q ^ (2 * n + k)) (q ^ 2))
      Filter.atTop (nhds 1) :=
  TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_sq_lt_one hq)
    (by simpa only [neg_zero] using (tendsto_pow_two_mul_add hq k).neg)

private lemma summable_norm_pow_two_mul_mul_of_tendsto {𝕜 : Type*} [NormedField 𝕜]
    {g : ℕ → 𝕜} {L q : 𝕜} (hq : ‖q‖ < 1) (hg : Filter.Tendsto g Filter.atTop (nhds L)) :
    Summable fun n : ℕ ↦ ‖q ^ (2 * n) * g n‖ := by
  have hq2 := norm_sq_lt_one hq
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left (‖L‖ + 1)) ?_
  filter_upwards [hg.eventually (Metric.ball_mem_nhds L one_pos)] with n hn
  rw [dist_eq_norm] at hn
  rw [norm_norm, norm_mul, pow_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_le_norm_sub_add (g n) L])
    (pow_nonneg (norm_nonneg (q ^ 2)) n)

private lemma hasSum_of_tendsto_range_succ {𝕜 : Type*} [NormedField 𝕜]
    {f : ℕ → 𝕜} {L : 𝕜} (hnorm : Summable fun n : ℕ ↦ ‖f n‖)
    (htend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), f n)
      Filter.atTop (nhds L)) :
    HasSum f L :=
  (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr
    ((Filter.tendsto_add_atTop_iff_nat 1).mp htend)

end Helpers

/-! ### First Andrews--Bachraoui $q$-series identity -/

section OpenProblemOne

private lemma openProblemOne_lhs_step {K : Type*} [Field K] (q : K) (n : ℕ)
    (hq2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) ≠ 0)
    (hq1 : TauCeti.qPochhammer q (q ^ 2) (n + 2) ≠ 0) :
    1 / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
          TauCeti.qPochhammer q (q ^ 2) (n + 2) ^ 2) -
        1 / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer q (q ^ 2) (n + 1) ^ 2) =
      q ^ (2 * (n + 1)) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
          TauCeti.qPochhammer q (q ^ 2) (n + 1) ^ 2) *
        (1 + q / (1 - q ^ (2 * (n + 1) + 1)) + q / (1 - q ^ (2 * (n + 1) + 1)) ^ 2) := by
  have h2_s := TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) n
  have h1_s := TauCeti.qPochhammer_succ q (q ^ 2) (n + 1)
  have h2_n : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 :=
    left_ne_zero_of_mul (h2_s ▸ hq2)
  have h1_n : TauCeti.qPochhammer q (q ^ 2) (n + 1) ≠ 0 :=
    left_ne_zero_of_mul (h1_s ▸ hq1)
  have hp2 : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * n + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp3 : q * (q ^ 2) ^ (n + 1) = q * q ^ (2 * n + 2) := by
    rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
  have h2_f : 1 - q ^ (2 * n + 2) ≠ 0 := by
    have h := right_ne_zero_of_mul (h2_s ▸ hq2)
    rwa [hp2] at h
  have h1_f : 1 - q * q ^ (2 * n + 2) ≠ 0 := by
    have h := right_ne_zero_of_mul (h1_s ▸ hq1)
    rwa [hp3] at h
  rw [h2_s, h1_s, hp2, hp3,
    show 2 * (n + 1) = 2 * n + 2 by omega,
    show 2 * n + 2 + 1 = 2 * n + 3 by omega,
    show q ^ (2 * n + 3) = q * q ^ (2 * n + 2) by rw [pow_succ']]
  revert h2_f h1_f
  generalize q ^ (2 * n + 2) = u
  intro h2_f h1_f
  field_simp [h2_n, h1_n, h2_f, h1_f]
  ring

/-- Finite telescoping partial-sum formula for the left-hand side of the first
Andrews--Bachraoui $q$-series identity over any field `K`:
$\sum_{n=0}^N \frac{q^{2n}}{(q^2; q^2)_n (q; q^2)_n^2}
\left(1 + \frac{q}{1 - q^{2n+1}} + \frac{q}{(1 - q^{2n+1})^2}\right) =
\frac{1}{(q^2; q^2)_N (q; q^2)_{N+1}^2}$. -/
theorem openProblemOne_lhs_partial_sum {K : Type*} [Field K] (q : K) (N : ℕ)
    (hq2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) N ≠ 0)
    (hq1 : TauCeti.qPochhammer q (q ^ 2) (N + 1) ≠ 0) :
    (∑ n ∈ Finset.range (N + 1),
      q ^ (2 * n) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
        (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N *
        TauCeti.qPochhammer q (q ^ 2) (N + 1) ^ 2) := by
  induction N with
  | zero =>
    have h1 : 1 - q ≠ 0 := by simpa using hq1
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, zero_add, pow_one,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, one_mul]
    field_simp [h1]
    ring
  | succ N ih =>
    have hq2_N : TauCeti.qPochhammer (q ^ 2) (q ^ 2) N ≠ 0 :=
      left_ne_zero_of_mul (TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) N ▸ hq2)
    have hq1_N : TauCeti.qPochhammer q (q ^ 2) (N + 1) ≠ 0 :=
      left_ne_zero_of_mul (TauCeti.qPochhammer_succ q (q ^ 2) (N + 1) ▸ hq1)
    rw [Finset.sum_range_succ, ih hq2_N hq1_N, ← openProblemOne_lhs_step q N hq2 hq1]
    ring

private lemma openProblemOne_rhs_step {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    1 / (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2) -
        1 / (TauCeti.qPochhammerInf (q ^ (2 * (n + 1) + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * (n + 1) + 1)) (q ^ 2) ^ 2) =
      q ^ (2 * n + 1) /
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
        (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2) := by
  have hq2 := norm_sq_lt_one hq
  have hs1 : TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) =
      (1 - q ^ (2 * n + 2)) * TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 * n + 2)),
      show q ^ (2 * n + 2) * q ^ 2 = q ^ (2 * n + 4) by rw [← pow_add]]
  have hs2 : TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) =
      (1 - q ^ (2 * n + 1)) * TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 * n + 1)),
      show q ^ (2 * n + 1) * q ^ 2 = q ^ (2 * n + 3) by rw [← pow_add]]
  have hp4 : TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq (by omega)
  have hp3 : TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq (by omega)
  have hf2 : 1 - q * q ^ (2 * n + 1) ≠ 0 := by
    rw [← pow_succ']; exact one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
  have hf1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
  rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
    hs1, hs2, show q ^ (2 * n + 2) = q * q ^ (2 * n + 1) by rw [pow_succ']]
  revert hf2 hf1
  generalize q ^ (2 * n + 1) = u
  intro hf2 hf1
  field_simp [hp4, hp3, hf2, hf1]
  ring

/-- Finite telescoping partial-sum formula for the right-hand side series of the first
Andrews--Bachraoui $q$-series identity over any complete normed field `𝕜` with
$\lVert q \rVert < 1$. -/
theorem openProblemOne_rhs_partial_sum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      q ^ (2 * n + 1) /
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
        (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) -
        1 / (TauCeti.qPochhammerInf (q ^ (2 * N + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * N + 3)) (q ^ 2) ^ 2) := by
  let B : ℕ → 𝕜 := fun n ↦
    1 / (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)
  rw [← Finset.sum_congr rfl fun n _ ↦ openProblemOne_rhs_step hq n,
    Finset.sum_range_sub' B (N + 1)]
  simp only [B, mul_zero, zero_add, pow_one,
    show 2 * (N + 1) + 2 = 2 * N + 4 by omega,
    show 2 * (N + 1) + 1 = 2 * N + 3 by omega]

/-- Left-hand series of the first Andrews--Bachraoui $q$-series identity (`HasSum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_openProblemOne_lhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (2 * n) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
          (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2))
      (1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)) := by
  have hq2 := norm_sq_lt_one hq
  have hp2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq two_ne_zero
  have hp1 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    by simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq one_ne_zero
  have hprod : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf q (q ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero hp2 (pow_ne_zero 2 hp1)
  have hg_tend : Filter.Tendsto
      (fun n : ℕ ↦
        1 / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
          (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2))
      Filter.atTop
      (nhds (1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
        (1 + q / (1 - (0 : 𝕜)) + q / (1 - (0 : 𝕜)) ^ 2))) := by
    have hden := (TauCeti.tendsto_qPochhammer hq2 (q ^ 2)).mul
      ((TauCeti.tendsto_qPochhammer hq2 q).pow 2)
    have h1q : Filter.Tendsto (fun n : ℕ ↦ 1 - q ^ (2 * n + 1)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_two_mul_add hq 1)
    have hfac : Filter.Tendsto
        (fun n : ℕ ↦ 1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)
        Filter.atTop (nhds (1 + q / (1 - (0 : 𝕜)) + q / (1 - (0 : 𝕜)) ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div h1q (by norm_num))).add
        (tendsto_const_nhds.div (h1q.pow 2) (by norm_num))
    exact (tendsto_const_nhds.div hden hprod).mul hfac
  have hnorm : Summable fun n : ℕ ↦
      ‖q ^ (2 * n) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
        (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)‖ := by
    refine (summable_norm_pow_two_mul_mul_of_tendsto hq hg_tend).congr fun n ↦ ?_
    congr 1; simp only [div_eq_mul_inv]; ring
  refine hasSum_of_tendsto_range_succ hnorm ?_
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1),
        q ^ (2 * n) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
          (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)) =
        1 / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) N *
          TauCeti.qPochhammer q (q ^ 2) (N + 1) ^ 2) := fun N ↦ by
    refine openProblemOne_lhs_partial_sum q N ?_ ?_
    · rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) N] at hp2
      exact left_ne_zero_of_mul hp2
    · rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (N + 1)] at hp1
      exact left_ne_zero_of_mul hp1
  simp_rw [hpart]
  refine tendsto_const_nhds.div ((TauCeti.tendsto_qPochhammer hq2 (q ^ 2)).mul
    (((TauCeti.tendsto_qPochhammer hq2 q).comp (Filter.tendsto_add_atTop_nat 1)).pow 2)) hprod

/-- Left-hand series of the first Andrews--Bachraoui $q$-series identity (`tsum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tsum_openProblemOne_lhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      q ^ (2 * n) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
        (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) :=
  (hasSum_openProblemOne_lhs hq).tsum_eq

/-- Right-hand series of the first Andrews--Bachraoui $q$-series identity (`HasSum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_openProblemOne_rhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (2 * n + 1) /
          (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
          (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2))
      (1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2) - 1) := by
  have hg_tend : Filter.Tendsto
      (fun n : ℕ ↦
        q * (1 / (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
          (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)))
      Filter.atTop
      (nhds (q * (1 / ((1 : 𝕜) * (1 : 𝕜) ^ 2) *
        (q + 1 / (1 - (0 : 𝕜)) + 1 / (1 - (0 : 𝕜)) ^ 2)))) := by
    have hden := (tendsto_qPochhammerInf_pow_two_mul_add hq 2).mul
      ((tendsto_qPochhammerInf_pow_two_mul_add hq 3).pow 2)
    have h1q : Filter.Tendsto (fun n : ℕ ↦ 1 - q ^ (2 * n + 1)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_two_mul_add hq 1)
    have hfac : Filter.Tendsto
        (fun n : ℕ ↦ q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)
        Filter.atTop (nhds (q + 1 / (1 - (0 : 𝕜)) + 1 / (1 - (0 : 𝕜)) ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div h1q (by norm_num))).add
        (tendsto_const_nhds.div (h1q.pow 2) (by norm_num))
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.div hden (by norm_num)).mul hfac)
  have hnorm : Summable fun n : ℕ ↦
      ‖q ^ (2 * n + 1) /
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
        (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)‖ := by
    refine (summable_norm_pow_two_mul_mul_of_tendsto hq hg_tend).congr fun n ↦ ?_
    congr 1; rw [pow_succ']; simp only [div_eq_mul_inv]; ring
  refine hasSum_of_tendsto_range_succ hnorm ?_
  simp_rw [openProblemOne_rhs_partial_sum hq]
  have htail : Filter.Tendsto
      (fun N : ℕ ↦
        1 / (TauCeti.qPochhammerInf (q ^ (2 * N + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * N + 3)) (q ^ 2) ^ 2))
      Filter.atTop (nhds 1) := by
    simpa only [Pi.div_def, one_mul, one_pow, div_one] using
      tendsto_const_nhds.div ((tendsto_qPochhammerInf_pow_two_mul_add hq 4).mul
        ((tendsto_qPochhammerInf_pow_two_mul_add hq 3).pow 2)) (by norm_num)
  exact tendsto_const_nhds.sub htail

/-- Right-hand series of the first Andrews--Bachraoui $q$-series identity (`tsum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tsum_openProblemOne_rhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    1 + (∑' n : ℕ,
      q ^ (2 * n + 1) /
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
        (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
  rw [(hasSum_openProblemOne_rhs hq).tsum_eq, add_sub_cancel]

/-- First Andrews--Bachraoui $q$-series identity over any complete normed field `𝕜` with
$\lVert q \rVert < 1$:
$\sum_{n=0}^{\infty} \frac{q^{2n}}{(q^2;q^2)_n(q;q^2)_n^2}
\left(1+\frac{q}{1-q^{2n+1}}+\frac{q}{(1-q^{2n+1})^2}\right) =
1 + \sum_{n=0}^{\infty} \frac{q^{2n+1}}{(q^{2n+2};q^2)_\infty(q^{2n+3};q^2)_\infty^2}
\left(q+\frac{1}{1-q^{2n+1}}+\frac{1}{(1-q^{2n+1})^2}\right) =
\frac{1}{(q^2;q^2)_\infty(q;q^2)_\infty^2}$. -/
theorem openProblemOne_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      q ^ (2 * n) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
        (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 + (∑' n : ℕ,
        q ^ (2 * n + 1) /
          (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
          (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) ∧
    1 + (∑' n : ℕ,
      q ^ (2 * n + 1) /
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
        (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) :=
  ⟨(tsum_openProblemOne_lhs hq).trans (tsum_openProblemOne_rhs hq).symm,
    tsum_openProblemOne_rhs hq⟩

end OpenProblemOne

/-! ### Second Andrews--Bachraoui $q$-series identity -/

section OpenProblemTwo

private lemma openProblemTwo_lhs_step {K : Type*} [Field K] (q : K) (n : ℕ)
    (hn : 1 + q ^ (2 * (n + 1) + 1) ≠ 0) :
    (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (n + 2) *
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 2) ^ 2 - 1) -
        (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (n + 1) *
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 - 1) =
      q ^ (2 * (n + 1) + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (n + 1) *
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 2) ^ 2 *
        (q + 1 / (1 + q ^ (2 * (n + 1) + 1)) + 1 / (1 + q ^ (2 * (n + 1) + 1)) ^ 2) := by
  have h2_s : TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (n + 2) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (n + 1) * (1 + q ^ (2 * n + 4)) := by
    rw [TauCeti.qPochhammer_succ, sub_eq_add_neg, neg_mul, neg_neg,
      show q ^ 2 * (q ^ 2) ^ (n + 1) = q ^ (2 * n + 4) by
        rw [← pow_mul, ← pow_add]; congr 1; omega]
  have h1_s : TauCeti.qPochhammer (-q) (q ^ 2) (n + 2) =
      TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) * (1 + q ^ (2 * n + 3)) := by
    rw [TauCeti.qPochhammer_succ, sub_eq_add_neg, neg_mul, neg_neg,
      show q * (q ^ 2) ^ (n + 1) = q ^ (2 * n + 3) by
        rw [← pow_mul, ← pow_succ', show 2 * (n + 1) + 1 = 2 * n + 3 by omega]]
  have hn' : 1 + q ^ (2 * n + 3) ≠ 0 := by
    rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at hn
  rw [h2_s, h1_s, show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
    show q ^ (2 * n + 4) = q * q ^ (2 * n + 3) by rw [pow_succ']]
  revert hn'
  generalize q ^ (2 * n + 3) = u
  intro hn'
  field_simp [hn']
  ring

/-- Finite telescoping partial-sum formula for the left-hand side of the second
Andrews--Bachraoui $q$-series identity over any field `K`:
$\sum_{n=0}^N q^{2n+1} (-q^2; q^2)_n (-q; q^2)_{n+1}^2
\left(q + \frac{1}{1 + q^{2n+1}} + \frac{1}{(1 + q^{2n+1})^2}\right) =
(-q^2; q^2)_{N+1} (-q; q^2)_{N+1}^2 - 1$. -/
theorem openProblemTwo_lhs_partial_sum {K : Type*} [Field K] (q : K) (N : ℕ)
    (hq : ∀ k ≤ N, 1 + q ^ (2 * k + 1) ≠ 0) :
    (∑ n ∈ Finset.range (N + 1),
      q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
        (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (N + 1) *
        TauCeti.qPochhammer (-q) (q ^ 2) (N + 1) ^ 2 - 1 := by
  induction N with
  | zero =>
    have h0 : 1 + q ≠ 0 := by simpa using hq 0 (Nat.zero_le 0)
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, mul_one, sub_neg_eq_add]
    field_simp [h0]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih fun k hk ↦ hq k (Nat.le_succ_of_le hk),
      ← openProblemTwo_lhs_step q N (hq (N + 1) le_rfl)]
    ring

private lemma openProblemTwo_rhs_step {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) -
        TauCeti.qPochhammerInf (-q ^ (2 * (n + 1) + 1)) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (-q ^ (2 * (n + 1) + 2)) (q ^ 2) =
      q ^ (2 * n + 1) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
        (1 + 1 / (1 + q ^ (2 * n + 1)) +
          q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2)))) := by
  have hq2 := norm_sq_lt_one hq
  have hs1 : TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) =
      (1 + q ^ (2 * n + 1)) * TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q ^ (2 * n + 1)), sub_neg_eq_add,
      show -q ^ (2 * n + 1) * q ^ 2 = -q ^ (2 * n + 3) by rw [neg_mul, ← pow_add]]
  have hs2 : TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) =
      (1 + q ^ (2 * n + 2)) * TauCeti.qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q ^ (2 * n + 2)), sub_neg_eq_add,
      show -q ^ (2 * n + 2) * q ^ 2 = -q ^ (2 * n + 4) by rw [neg_mul, ← pow_add]]
  have hf1 : 1 + q ^ (2 * n + 1) ≠ 0 := one_add_pow_ne_zero_of_norm_lt_one hq (by omega)
  have hf2 : 1 + q * q ^ (2 * n + 1) ≠ 0 := by
    rw [← pow_succ']; exact one_add_pow_ne_zero_of_norm_lt_one hq (by omega)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
    show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
    hs1, hs2, show q ^ (2 * n + 2) = q * q ^ (2 * n + 1) by rw [pow_succ']]
  revert hf1 hf2
  generalize q ^ (2 * n + 1) = u
  intro hf1 hf2
  have halg : u * ((1 + u) * (1 + q * u)) *
      (1 + 1 / (1 + u) + q / ((1 + u) * (1 + q * u))) =
      (1 + u) ^ 2 * (1 + q * u) - 1 := by
    calc
      u * ((1 + u) * (1 + q * u)) * (1 + 1 / (1 + u) + q / ((1 + u) * (1 + q * u)))
          = u * ((1 + u) * (1 + q * u)) +
              u * (1 + q * u) * ((1 + u) * (1 / (1 + u))) +
              u * q * (((1 + u) * (1 + q * u)) * (1 / ((1 + u) * (1 + q * u)))) := by ring
      _ = u * ((1 + u) * (1 + q * u)) + u * (1 + q * u) * 1 + u * q * 1 := by
            rw [mul_one_div_cancel hf1, mul_one_div_cancel (mul_ne_zero hf1 hf2)]
      _ = (1 + u) ^ 2 * (1 + q * u) - 1 := by ring
  calc
    ((1 + u) * TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) ^ 2 *
          ((1 + q * u) * TauCeti.qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2)) -
        TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2)
        = ((1 + u) ^ 2 * (1 + q * u) - 1) *
            (TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2) ^ 2 *
              TauCeti.qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2)) := by ring
    _ = _ := by rw [← halg]; ring

/-- Finite telescoping partial-sum formula for the right-hand side series of the second
Andrews--Bachraoui $q$-series identity over any complete normed field `𝕜` with
$\lVert q \rVert < 1$. -/
theorem openProblemTwo_rhs_partial_sum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      q ^ (2 * n + 1) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
        (1 + 1 / (1 + q ^ (2 * n + 1)) +
          q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) -
        TauCeti.qPochhammerInf (-q ^ (2 * N + 3)) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (-q ^ (2 * N + 4)) (q ^ 2) := by
  let D : ℕ → 𝕜 := fun n ↦
    TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) ^ 2 *
      TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2)
  rw [← Finset.sum_congr rfl fun n _ ↦ openProblemTwo_rhs_step hq n,
    Finset.sum_range_sub' D (N + 1)]
  simp only [D, mul_zero, zero_add, pow_one,
    show 2 * (N + 1) + 1 = 2 * N + 3 by omega,
    show 2 * (N + 1) + 2 = 2 * N + 4 by omega]

/-- Left-hand series of the second Andrews--Bachraoui $q$-series identity (`HasSum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_openProblemTwo_lhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
          (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1) := by
  have hq2 := norm_sq_lt_one hq
  have hg_tend : Filter.Tendsto
      (fun n : ℕ ↦
        q * (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
          (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)))
      Filter.atTop
      (nhds (q * (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 *
        (q + 1 / (1 + (0 : 𝕜)) + 1 / (1 + (0 : 𝕜)) ^ 2)))) := by
    have hprod := (TauCeti.tendsto_qPochhammer hq2 (-q ^ 2)).mul
      (((TauCeti.tendsto_qPochhammer hq2 (-q)).comp (Filter.tendsto_add_atTop_nat 1)).pow 2)
    have h1q : Filter.Tendsto (fun n : ℕ ↦ 1 + q ^ (2 * n + 1)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_two_mul_add hq 1)
    have hfac : Filter.Tendsto
        (fun n : ℕ ↦ q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)
        Filter.atTop (nhds (q + 1 / (1 + (0 : 𝕜)) + 1 / (1 + (0 : 𝕜)) ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div h1q (by norm_num))).add
        (tendsto_const_nhds.div (h1q.pow 2) (by norm_num))
    exact tendsto_const_nhds.mul (hprod.mul hfac)
  have hnorm : Summable fun n : ℕ ↦
      ‖q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
        (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)‖ := by
    refine (summable_norm_pow_two_mul_mul_of_tendsto hq hg_tend).congr fun n ↦ ?_
    congr 1; rw [pow_succ']; ring
  refine hasSum_of_tendsto_range_succ hnorm ?_
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1),
        q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
          (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)) =
        TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (N + 1) *
          TauCeti.qPochhammer (-q) (q ^ 2) (N + 1) ^ 2 - 1 := fun N ↦
    openProblemTwo_lhs_partial_sum q N fun k _ ↦ one_add_pow_ne_zero_of_norm_lt_one hq (by omega)
  simp_rw [hpart]
  exact (((TauCeti.tendsto_qPochhammer hq2 (-q ^ 2)).comp
    (Filter.tendsto_add_atTop_nat 1)).mul
    (((TauCeti.tendsto_qPochhammer hq2 (-q)).comp
      (Filter.tendsto_add_atTop_nat 1)).pow 2)).sub_const 1

/-- Left-hand series of the second Andrews--Bachraoui $q$-series identity (`tsum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tsum_openProblemTwo_lhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
        (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1 :=
  (hasSum_openProblemTwo_lhs hq).tsum_eq

/-- Right-hand series of the second Andrews--Bachraoui $q$-series identity (`HasSum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_openProblemTwo_rhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (2 * n + 1) *
          (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
          (1 + 1 / (1 + q ^ (2 * n + 1)) +
            q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2)))))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1) := by
  have hg_tend : Filter.Tendsto
      (fun n : ℕ ↦
        q * ((TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
          (1 + 1 / (1 + q ^ (2 * n + 1)) +
            q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))))
      Filter.atTop
      (nhds (q * (((1 : 𝕜) * 1 * 1) *
        (1 + 1 / (1 + (0 : 𝕜)) + q / ((1 + (0 : 𝕜)) * (1 + (0 : 𝕜))))))) := by
    have hprod := ((tendsto_qPochhammerInf_neg_pow_two_mul_add hq 1).mul
      (tendsto_qPochhammerInf_neg_pow_two_mul_add hq 2)).mul
      (tendsto_qPochhammerInf_neg_pow_two_mul_add hq 3)
    have h1q1 : Filter.Tendsto (fun n : ℕ ↦ 1 + q ^ (2 * n + 1)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_two_mul_add hq 1)
    have h1q2 : Filter.Tendsto (fun n : ℕ ↦ 1 + q ^ (2 * n + 2)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_two_mul_add hq 2)
    have hfac : Filter.Tendsto
        (fun n : ℕ ↦
          1 + 1 / (1 + q ^ (2 * n + 1)) +
            q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))
        Filter.atTop
        (nhds (1 + 1 / (1 + (0 : 𝕜)) + q / ((1 + (0 : 𝕜)) * (1 + (0 : 𝕜))))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div h1q1 (by norm_num))).add
        (tendsto_const_nhds.div (h1q1.mul h1q2) (by norm_num))
    exact tendsto_const_nhds.mul (hprod.mul hfac)
  have hnorm : Summable fun n : ℕ ↦
      ‖q ^ (2 * n + 1) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
        (1 + 1 / (1 + q ^ (2 * n + 1)) +
          q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))‖ := by
    refine (summable_norm_pow_two_mul_mul_of_tendsto hq hg_tend).congr fun n ↦ ?_
    congr 1; rw [pow_succ']; ring
  refine hasSum_of_tendsto_range_succ hnorm ?_
  simp_rw [openProblemTwo_rhs_partial_sum hq]
  rw [mul_comm (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2)]
  have htail : Filter.Tendsto
      (fun N : ℕ ↦
        TauCeti.qPochhammerInf (-q ^ (2 * N + 3)) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (-q ^ (2 * N + 4)) (q ^ 2))
      Filter.atTop (nhds 1) := by
    simpa only [one_pow, one_mul] using
      ((tendsto_qPochhammerInf_neg_pow_two_mul_add hq 3).pow 2).mul
        (tendsto_qPochhammerInf_neg_pow_two_mul_add hq 4)
  exact tendsto_const_nhds.sub htail

/-- Right-hand series of the second Andrews--Bachraoui $q$-series identity (`tsum` form) over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tsum_openProblemTwo_rhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      q ^ (2 * n + 1) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
        (1 + 1 / (1 + q ^ (2 * n + 1)) +
          q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1 :=
  (hasSum_openProblemTwo_rhs hq).tsum_eq

/-- Second Andrews--Bachraoui $q$-series identity over any complete normed field `𝕜` with
$\lVert q \rVert < 1$:
$\sum_{n=0}^{\infty} q^{2n+1}(-q^2;q^2)_n(-q;q^2)_{n+1}^2
\left(q+\frac{1}{1+q^{2n+1}}+\frac{1}{(1+q^{2n+1})^2}\right) =
\sum_{n=0}^{\infty} q^{2n+1}(-q^{2n+1},-q^{2n+2},-q^{2n+3};q^2)_\infty
\left(1+\frac{1}{1+q^{2n+1}}+\frac{q}{(1+q^{2n+1})(1+q^{2n+2})}\right) =
(-q^2;q^2)_\infty(-q;q^2)_\infty^2 - 1$. -/
theorem openProblemTwo_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
        (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)) =
      (∑' n : ℕ,
        q ^ (2 * n + 1) *
          (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
          (1 + 1 / (1 + q ^ (2 * n + 1)) +
            q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) ∧
    (∑' n : ℕ,
      q ^ (2 * n + 1) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
        (1 + 1 / (1 + q ^ (2 * n + 1)) +
          q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1 :=
  ⟨(tsum_openProblemTwo_lhs hq).trans (tsum_openProblemTwo_rhs hq).symm,
    tsum_openProblemTwo_rhs hq⟩

end OpenProblemTwo

/-! ### Concrete non-vacuity witnesses at $q = 1 / 2$ on $\mathbb{R}$ and $\mathbb{C}$ -/

section Witnesses

private lemma one_le_qPochhammer_of_nonpos {a r : ℝ} (ha : a ≤ 0) (hr : 0 ≤ r) (n : ℕ) :
    1 ≤ TauCeti.qPochhammer a r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ]
    have hfac : 1 ≤ 1 - a * r ^ n := by
      have hnonneg : 0 ≤ -a * r ^ n := mul_nonneg (neg_nonneg.mpr ha) (pow_nonneg hr n)
      linarith
    nlinarith

private lemma one_sub_le_qPochhammerInf_real {a r : ℝ} (ha : a ≤ 0) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 - a ≤ TauCeti.qPochhammerInf a r := by
  have hge : ∀ n : ℕ, 1 - a ≤ TauCeti.qPochhammer a r (n + 1) := fun n ↦ by
    rw [TauCeti.qPochhammer_succ_left]
    exact le_mul_of_one_le_right (by linarith)
      (one_le_qPochhammer_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hr0) hr0 n)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((TauCeti.tendsto_qPochhammer (by rwa [Real.norm_of_nonneg hr0]) a).comp
      (Filter.tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall hge)

private lemma qPochhammerInf_ofReal (a : ℝ) {q : ℝ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) = ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) n)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    TauCeti.tendsto_qPochhammer (by simpa only [Complex.norm_real] using hq) (a : ℂ)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) n)
      Filter.atTop (nhds ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) := by
    have hmap : (fun n : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) n) =
        fun n : ℕ ↦ ((TauCeti.qPochhammer a q n : ℝ) : ℂ) :=
      funext fun n ↦ (TauCeti.map_qPochhammer Complex.ofRealHom a q n).symm
    rw [hmap]
    exact (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)
  exact tendsto_nhds_unique h1 h2

private lemma openProblemTwo_limit_real_gt_one :
    (1 : ℝ) < TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) *
      TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) ^ 2 := by
  have h1 : (5 / 4 : ℝ) ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) :=
    (by norm_num : (5 / 4 : ℝ) ≤ 1 - -(1 / 2 : ℝ) ^ 2).trans
      (one_sub_le_qPochhammerInf_real (by norm_num) (by norm_num) (by norm_num))
  have h2 : (3 / 2 : ℝ) ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) :=
    (by norm_num : (3 / 2 : ℝ) ≤ 1 - -(1 / 2 : ℝ)).trans
      (one_sub_le_qPochhammerInf_real (by norm_num) (by norm_num) (by norm_num))
  have hsq : (9 / 4 : ℝ) ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) ^ 2 := by
    nlinarith
  nlinarith

/-- Concrete non-vacuity witness for the first Andrews--Bachraoui $q$-series identity at
$q = 1 / 2$ over $\mathbb{R}$, verifying both the three-way equality and nonvanishing of the
limiting infinite product. -/
theorem openProblemOne_witness_real :
    let q : ℝ := 1 / 2
    ((∑' n : ℕ,
      q ^ (2 * n) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
        (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 + (∑' n : ℕ,
        q ^ (2 * n + 1) /
          (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
          (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) ∧
    1 + (∑' n : ℕ,
      q ^ (2 * n + 1) /
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
        (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)) ∧
    1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  refine ⟨openProblemOne_eq hq, one_div_ne_zero (mul_ne_zero
    (qPochhammerInf_pow_ne_zero hq two_ne_zero)
    (pow_ne_zero 2 (by simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq one_ne_zero)))⟩

/-- Concrete non-vacuity witness for the first Andrews--Bachraoui $q$-series identity at
$q = 1 / 2$ over $\mathbb{C}$, verifying both the three-way equality and nonvanishing of the
limiting infinite product. -/
theorem openProblemOne_witness_complex :
    let q : ℂ := 1 / 2
    ((∑' n : ℕ,
      q ^ (2 * n) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2) *
        (1 + q / (1 - q ^ (2 * n + 1)) + q / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 + (∑' n : ℕ,
        q ^ (2 * n + 1) /
          (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
          (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) ∧
    1 + (∑' n : ℕ,
      q ^ (2 * n + 1) /
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) *
        (q + 1 / (1 - q ^ (2 * n + 1)) + 1 / (1 - q ^ (2 * n + 1)) ^ 2)) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)) ∧
    1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨openProblemOne_eq hq, one_div_ne_zero (mul_ne_zero
    (qPochhammerInf_pow_ne_zero hq two_ne_zero)
    (pow_ne_zero 2 (by simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq one_ne_zero)))⟩

/-- Concrete non-vacuity witness for the second Andrews--Bachraoui $q$-series identity at
$q = 1 / 2$ over $\mathbb{R}$, verifying both the three-way equality and strict positivity (hence
nonvanishing) of the limiting infinite product minus one. -/
theorem openProblemTwo_witness_real :
    let q : ℝ := 1 / 2
    ((∑' n : ℕ,
      q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
        (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)) =
      (∑' n : ℕ,
        q ^ (2 * n + 1) *
          (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
          (1 + 1 / (1 + q ^ (2 * n + 1)) +
            q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) ∧
    (∑' n : ℕ,
      q ^ (2 * n + 1) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
        (1 + 1 / (1 + q ^ (2 * n + 1)) +
          q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1) ∧
    0 < TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1 :=
  ⟨openProblemTwo_eq (by norm_num), sub_pos.mpr openProblemTwo_limit_real_gt_one⟩

/-- Concrete non-vacuity witness for the second Andrews--Bachraoui $q$-series identity at
$q = 1 / 2$ over $\mathbb{C}$, verifying both the three-way equality and nonvanishing of the
limiting infinite product minus one. -/
theorem openProblemTwo_witness_complex :
    let q : ℂ := 1 / 2
    ((∑' n : ℕ,
      q ^ (2 * n + 1) * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ^ 2 *
        (q + 1 / (1 + q ^ (2 * n + 1)) + 1 / (1 + q ^ (2 * n + 1)) ^ 2)) =
      (∑' n : ℕ,
        q ^ (2 * n + 1) *
          (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
          (1 + 1 / (1 + q ^ (2 * n + 1)) +
            q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) ∧
    (∑' n : ℕ,
      q ^ (2 * n + 1) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 3)) (q ^ 2)) *
        (1 + 1 / (1 + q ^ (2 * n + 1)) +
          q / ((1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2))))) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1) ∧
    TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1 ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨openProblemTwo_eq hq, ?_⟩
  have hcast :
      TauCeti.qPochhammerInf (-(1 / 2 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 2) *
        TauCeti.qPochhammerInf (-(1 / 2 : ℂ)) ((1 / 2 : ℂ) ^ 2) ^ 2 - 1 =
      (((TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) *
        TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) ^ 2 - 1 : ℝ)) : ℂ) := by
    have h1 := qPochhammerInf_ofReal (-(1 / 2 : ℝ) ^ 2) (q := (1 / 2 : ℝ) ^ 2) (by norm_num)
    have h2 := qPochhammerInf_ofReal (-(1 / 2 : ℝ)) (q := (1 / 2 : ℝ) ^ 2) (by norm_num)
    push_cast at h1 h2 ⊢
    rw [h1, h2]
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr openProblemTwo_limit_real_gt_one).ne'

end Witnesses

end Papers.arxiv_2607_07079
