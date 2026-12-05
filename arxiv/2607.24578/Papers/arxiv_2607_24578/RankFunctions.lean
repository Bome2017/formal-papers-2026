module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import PaperLib.LinearAlgebra.FiniteDimensional.RowSpaceCount
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Field.ZMod

/-!
# Finite-Field Rank-Enumeration Functions and Section IV–V Analytical Series

Shared closed-form rank-enumeration helper functions, full-rank decoding-time distributions,
asynchronization series, Erdős–Borwein overhead sums, and communication/security performance
metrics for Sections IV and V (and Appendices A–D) of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed,
*Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`), proved under standard Lean
axioms.

To capture both the exact stochastic RLNC model of Section II ($a_{ti} \sim \mathrm{Bern}(0.5)$
i.i.d. over $\mathbb{F}_2^N$) and the closed-form expressions printed in Section IV (see
`README.md#formalization-notes`), this module defines side-by-side:
- The exact finite-field matrix-rank count $\Phi(m, n, r)$ (`rankCountPhi`), exact uniform matrix
  rank probability $\Psi(m, n, r) = 2^{-mn}\Phi(m, n, r)$ (`rankProbPsi`), and prescribed
  row-submatrix rank conditional probability $\Theta(m, N, R, K, r'')$ (`submatrixRankTheta`),
  bridged directly to `Matrix.natCard_rank_eq` and `Matrix.natCard_rank_eq_and_submatrix_rank_eq`.
- Both the exact uniform-RLNC decoding-time distribution (`bobF1Exact`, `bobAckTimePmf`,
  `bobJointRankPmf`) and the paper's printed formulas (`bobF1Paper`, `bobAckTimePdfPaper`,
  `bobJointRankPdfPaper`), which differ by the constant factor $\frac{2^N}{2^N - 1}$.
- The conditional asynchronization probability `condAsyncProb` ($P_{\mathrm{asy}\mid T',T,M}$) and
  the unconditional block asynchronization series `asyncProbExact` and `asyncProbPaper`.
- The finite full-rank coupon-collector overhead $\delta_N = \sum_{k=1}^N \frac{1}{2^k - 1}$
  (`erdosBorweinPartial`), the Erdős–Borwein constant $\sum_{k=1}^\infty \frac{1}{2^k - 1}$
  (`erdosBorweinConst`), and the exact vs. paper-surrogate formulas for $\tau_{\mathrm{asy}}$,
  $\tau_{\mathrm{cmp}}$, packet latency $\ell$, block throughput $\eta$, and interpretation
  uncertainty $\epsilon$.

## Main declarations

* `rankCountPhi`, `rankProbPsi`, `submatrixRankTheta`: closed-form rank count $\Phi$, uniform rank
  probability $\Psi$, and row-submatrix rank conditional probability $\Theta$, bridged to
  `MatrixRankCount`.
* `bobF1Exact`, `bobF1Paper`, `bobF2`, `bobF3`, `bobAckTimePmf`, `bobAckTimePdfPaper`,
  `bobJointRankPmf`, `bobJointRankPdfPaper`, `aliceStopDist`: Section IV Theorem 1 and convolution
  building blocks.
* `condAsyncProb`, `asyncProbExact`, `asyncProbPaper`: Section IV Theorem 2 conditional and
  unconditional eavesdropper asynchronization series.
* `erdosBorweinPartial`, `erdosBorweinConst`, `tauAsyExact`, `tauAsyPaper`, `tauCmpExact`,
  `tauCmpPaper`, `packetLatencyExact`, `packetLatencyPaper`, `blockThroughputExact`,
  `blockThroughputPaper`, `interpretationUncertainty`: Section IV Corollaries 3–4 and Section V-B
  metrics.

## Source correspondence

* Section IV, Theorem 1 (`\label{Lemma_Bob_Ack_time_pdf}`, `\label{eq:Bob_Ack_time_pdf}`,
  `\label{eq:defining_F1_F2}`, `\label{eq:Defining_F3}`), `\label{eq:T_prime_pdf}`:
  `bobF1Paper`, `bobF1Exact`, `bobF2`, `bobF3`, `bobAckTimePdfPaper`, `bobAckTimePmf`,
  `aliceStopDist`.
* Section IV, Theorem 2 (`\label{Lemma:P_async}`, `\label{eq:theorem_Pasy_exact_G}`,
  `\label{eq:theorem_fBM_G}`, `\label{eq:theorem_Pasy_cond_exact_G}`, `\label{eq:theorem_Psi_def}`,
  `\label{eq:theorem_Theta_final_H}`, `\label{eq:theorem_Phi_def_H}`) & Appendices B–C
  (`\label{Appendix:rank_r_with_m_rows}`, `\label{appendix:Helper function}`):
  `rankCountPhi`, `rankProbPsi`, `submatrixRankTheta`, `bobJointRankPdfPaper`, `bobJointRankPmf`,
  `condAsyncProb`, `asyncProbPaper`, `asyncProbExact`.
* Section IV, Corollaries 3 & 4 (`\label{Theorem:T_asy}`, `\label{eq:T_asy}`,
  `\label{Theorem:Computational_power}`, `\label{eq:brute_force_computational_power}`) &
  Section V-B: `erdosBorweinPartial`, `erdosBorweinConst`, `tauAsyPaper`, `tauAsyExact`,
  `tauCmpPaper`, `tauCmpExact`, `packetLatencyExact`, `packetLatencyPaper`, `blockThroughputExact`,
  `blockThroughputPaper`, `interpretationUncertainty`.

## Formalization notes

* Theorem 1 (`\label{eq:Bob_Ack_time_pdf}`) and Theorem 2 (`\label{eq:theorem_fBM_G}`) divide the
  final full-rank transition step by $2^N - 1$ rather than $2^N$, scaling $f_{\mathrm{B}}$ and
  $P_{\mathrm{asy}}$ by $\frac{2^N}{2^N - 1}$; both exact and printed forms are defined here and
  related by `bobAckTimePdfPaper_eq_mul_exact` and `asyncProbPaper_eq_mul_exact` (see
  `README.md#formalization-notes`).
* Corollaries 3 and 4 (`\label{eq:T_asy}`, `\label{eq:brute_force_computational_power}`) replace
  the exact finite-block overhead $\delta_N = \sum_{k=1}^N \frac{1}{2^k - 1}$ by the rounded
  constant $1.6$; both exact and surrogate metrics are provided (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Matrix
open scoped BigOperators

/-! ### 1. Finite-Field Matrix Rank Helpers $\Phi$, $\Psi$, and $\Theta$ -/

section RankHelpers

/-- Closed-form count $\Phi(m, n, r) = \frac{\prod_{i=0}^{r-1}(2^m - 2^i)(2^n - 2^i)}
{\prod_{i=0}^{r-1}(2^r - 2^i)}$ of rank-$r$ matrices in $\mathbb{F}_2^{m \times n}$. -/
def rankCountPhi (m n r : ℕ) : ℝ :=
  (∏ i ∈ Finset.range r, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) * ((2 : ℝ) ^ n - (2 : ℝ) ^ i)) /
    (∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i))

/-- Definitional unfolding of `rankCountPhi`. -/
theorem rankCountPhi_def (m n r : ℕ) :
    rankCountPhi m n r =
      (∏ i ∈ Finset.range r, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) * ((2 : ℝ) ^ n - (2 : ℝ) ^ i)) /
        (∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i)) := (rfl)

@[simp, grind =] theorem rankCountPhi_zero_right (m n : ℕ) : rankCountPhi m n 0 = 1 := by
  simp [rankCountPhi]

/-- Exact bridge from `rankCountPhi` to the cardinality of the rank-$r$ stratum in
`Matrix (Fin m) (Fin n) (ZMod 2)` for every $m, n, r \in \mathbb{N}$. -/
theorem rankCountPhi_eq_natCard_rank (m n r : ℕ) :
    rankCountPhi m n r =
      (Nat.card { A : Matrix (Fin m) (Fin n) (ZMod 2) // A.rank = r } : ℝ) := by
  rw [Matrix.natCard_rank_eq (F := ZMod 2) (ι := Fin m) (κ := Fin n) r, ZMod.card,
    Fintype.card_fin, Fintype.card_fin,
    Matrix.rankCount_cast_eq_prod_div (K := ℝ) (by norm_num) m n r (fun i hi ↦
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hi).ne')]
  simp [rankCountPhi_def, Finset.prod_div_distrib]

/-- Nonnegativity of `rankCountPhi` for all $m, n, r \in \mathbb{N}$. -/
theorem rankCountPhi_nonneg (m n r : ℕ) : 0 ≤ rankCountPhi m n r := by
  rw [rankCountPhi_eq_natCard_rank]
  exact Nat.cast_nonneg _

/-- `rankCountPhi m n r = 0` whenever $m < r$. -/
theorem rankCountPhi_eq_zero_of_lt_left {m n r : ℕ} (h : m < r) : rankCountPhi m n r = 0 := by
  rw [rankCountPhi_eq_natCard_rank,
    Matrix.natCard_rank_eq (F := ZMod 2) (ι := Fin m) (κ := Fin n) r,
    Fintype.card_fin, Matrix.rankCount_eq_zero_of_lt_left h, Nat.cast_zero]

/-- `rankCountPhi m n r = 0` whenever $n < r$. -/
theorem rankCountPhi_eq_zero_of_lt_right {m n r : ℕ} (h : n < r) : rankCountPhi m n r = 0 := by
  rw [rankCountPhi_eq_natCard_rank,
    Matrix.natCard_rank_eq (F := ZMod 2) (ι := Fin m) (κ := Fin n) r,
    Fintype.card_fin, Fintype.card_fin, Matrix.rankCount_eq_zero_of_lt_right h, Nat.cast_zero]

/-- Strict positivity of `rankCountPhi m n r` whenever $r \le m$ and $r \le n$. -/
theorem rankCountPhi_pos {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n) : 0 < rankCountPhi m n r := by
  rw [rankCountPhi_def]
  refine div_pos (Finset.prod_pos fun i hi ↦ ?_) (Finset.prod_pos fun i hi ↦ ?_)
  · have hi' : i < r := Finset.mem_range.mp hi
    exact mul_pos
      (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (lt_of_lt_of_le hi' hm)))
      (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (lt_of_lt_of_le hi' hn)))
  · exact sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.mp hi))

/-- Partition of all $2^{mn}$ binary $m \times n$ matrices by rank:
$\sum_{r=0}^n \Phi(m, n, r) = 2^{mn}$. -/
theorem sum_rankCountPhi_range_succ (m n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), rankCountPhi m n r = (2 : ℝ) ^ (m * n) := by
  classical
  have hsum_nat :
      (∑ r ∈ Finset.range (n + 1),
          Nat.card { A : Matrix (Fin m) (Fin n) (ZMod 2) // A.rank = r }) =
        2 ^ (m * n) := by
    have hcard_all : Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) = 2 ^ (m * n) := by
      change Fintype.card (Fin m → Fin n → ZMod 2) = 2 ^ (m * n)
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
        ← pow_mul, mul_comm]
    rw [← hcard_all]
    have hpart := Finset.card_biUnion
      (s := Finset.range (n + 1))
      (t := fun r ↦ Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) ↦ A.rank = r)
      (fun r₁ _ r₂ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))
    have huniv :
        (Finset.range (n + 1)).biUnion
            (fun r ↦ Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) ↦ A.rank = r) =
          Finset.univ := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨A.rank, Nat.lt_succ_of_le
        ((Matrix.rank_le_width A).trans (by simp)), rfl⟩⟩
    rw [huniv, Finset.card_univ] at hpart
    rw [hpart]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcast : ((∑ r ∈ Finset.range (n + 1),
      Nat.card { A : Matrix (Fin m) (Fin n) (ZMod 2) // A.rank = r } : ℕ) : ℝ) =
        ((2 ^ (m * n) : ℕ) : ℝ) := congrArg Nat.cast hsum_nat
  push_cast at hcast
  simpa [rankCountPhi_eq_natCard_rank] using hcast

/-- Upper bound $\Phi(m, n, r) \le 2^{mn}$ for all $m, n, r \in \mathbb{N}$. -/
theorem rankCountPhi_le_two_pow (m n r : ℕ) : rankCountPhi m n r ≤ (2 : ℝ) ^ (m * n) := by
  by_cases hr : r ≤ n
  · rw [← sum_rankCountPhi_range_succ m n]
    exact Finset.single_le_sum (fun k _ ↦ rankCountPhi_nonneg m n k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  · rw [rankCountPhi_eq_zero_of_lt_right (Nat.lt_of_not_ge hr)]
    positivity

/-- Closed-form probability $\Psi(m, n, r) = 2^{-mn}\Phi(m, n, r)$ that a uniformly random matrix
in $\mathbb{F}_2^{m \times n}$ has rank $r$. -/
def rankProbPsi (m n r : ℕ) : ℝ :=
  ((2 : ℝ) ^ (m * n))⁻¹ * rankCountPhi m n r

/-- Definitional unfolding of `rankProbPsi`. -/
theorem rankProbPsi_def (m n r : ℕ) :
    rankProbPsi m n r = ((2 : ℝ) ^ (m * n))⁻¹ * rankCountPhi m n r := (rfl)

/-- Integer-power rewrite $\Psi(m, n, r) = 2^{-mn}\Phi(m, n, r)$. -/
theorem rankProbPsi_eq_zpow (m n r : ℕ) :
    rankProbPsi m n r = (2 : ℝ) ^ (-((m : ℤ) * (n : ℤ))) * rankCountPhi m n r := by
  rw [rankProbPsi_def, zpow_neg, ← Int.natCast_mul, zpow_natCast]

@[simp, grind =] theorem rankProbPsi_zero_left_zero (n : ℕ) : rankProbPsi 0 n 0 = 1 := by
  simp [rankProbPsi]

/-- Nonnegativity of `rankProbPsi` for all $m, n, r \in \mathbb{N}$. -/
theorem rankProbPsi_nonneg (m n r : ℕ) : 0 ≤ rankProbPsi m n r :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (rankCountPhi_nonneg m n r)

/-- Exact normalization $\sum_{r=0}^n \Psi(m, n, r) = 1$. -/
theorem sum_rankProbPsi_range_succ (m n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), rankProbPsi m n r = 1 := by
  simp_rw [rankProbPsi_def, ← Finset.mul_sum, sum_rankCountPhi_range_succ]
  exact inv_mul_cancel₀ (by positivity)

/-- Upper bound $\Psi(m, n, r) \le 1$ for all $m, n, r \in \mathbb{N}$. -/
theorem rankProbPsi_le_one (m n r : ℕ) : rankProbPsi m n r ≤ 1 := by
  by_cases hr : r ≤ n
  · rw [← sum_rankProbPsi_range_succ m n]
    exact Finset.single_le_sum (fun k _ ↦ rankProbPsi_nonneg m n k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  · rw [rankProbPsi_def, rankCountPhi_eq_zero_of_lt_right (Nat.lt_of_not_ge hr), mul_zero]
    norm_num

/-- Conditional probability $\Theta(m, N, R, K, r'')$ that a $K$-row submatrix of a uniformly
random rank-$R$ matrix in $\mathbb{F}_2^{m \times N}$ has rank $r''$ (`0` when $R < r''$). -/
def submatrixRankTheta (m N R K rSub : ℕ) : ℝ :=
  if rSub ≤ R then
    (rankCountPhi K N rSub * (2 : ℝ) ^ ((m - K) * rSub) *
      rankCountPhi (m - K) (N - rSub) (R - rSub)) / rankCountPhi m N R
  else 0

/-- Definitional unfolding of `submatrixRankTheta`. -/
theorem submatrixRankTheta_def (m N R K rSub : ℕ) :
    submatrixRankTheta m N R K rSub =
      if rSub ≤ R then
        (rankCountPhi K N rSub * (2 : ℝ) ^ ((m - K) * rSub) *
          rankCountPhi (m - K) (N - rSub) (R - rSub)) / rankCountPhi m N R
      else 0 := (rfl)

/-- For $r'' \le R$, `submatrixRankTheta` equals the exact quotient in
`\label{eq:theorem_Theta_final_H}`. -/
@[simp, grind =] theorem submatrixRankTheta_of_le (m N K : ℕ) {R rSub : ℕ} (h : rSub ≤ R) :
    submatrixRankTheta m N R K rSub =
      (rankCountPhi K N rSub * (2 : ℝ) ^ ((m - K) * rSub) *
        rankCountPhi (m - K) (N - rSub) (R - rSub)) / rankCountPhi m N R := by
  simp [submatrixRankTheta_def, h]

@[simp, grind =] theorem submatrixRankTheta_of_lt (m N K : ℕ) {R rSub : ℕ} (h : R < rSub) :
    submatrixRankTheta m N R K rSub = 0 := by
  simp [submatrixRankTheta_def, Nat.not_le.mpr h]

/-- Nonnegativity of `submatrixRankTheta` for all parameters. -/
theorem submatrixRankTheta_nonneg (m N R K rSub : ℕ) : 0 ≤ submatrixRankTheta m N R K rSub := by
  rw [submatrixRankTheta_def]
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg (rankCountPhi_nonneg _ _ _) (by positivity))
      (rankCountPhi_nonneg _ _ _)) (rankCountPhi_nonneg _ _ _)
  · exact le_rfl

/-- **Appendix C exact enumeration bridge (`\label{eq:Theta_def_H}`, `\label{eq:Theta_final_H}`)**:
for any subset $S \subseteq \mathrm{Fin}\,m$ of cardinality $K = |S|$ and any $R \le m$, $R \le N$,
the fraction of rank-$R$ matrices $A \in \mathbb{F}_2^{m \times N}$ whose row submatrix $A|_S$ has
rank $r''$ equals `submatrixRankTheta m N R S.card rSub`. -/
theorem submatrixRankTheta_eq_cond_card {m N R : ℕ}
    (S : Finset (Fin m)) (rSub : ℕ) :
    (Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) //
        A.rank = R ∧ (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank = rSub } : ℝ) /
      (Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) // A.rank = R } : ℝ) =
        submatrixRankTheta m N R S.card rSub := by
  have hcard_count := Matrix.natCard_rank_eq_and_submatrix_rank_eq (F := ZMod 2) (n := Fin N)
    S R rSub
  rw [Fintype.card_fin, Fintype.card_fin, ZMod.card] at hcard_count
  rw [← rankCountPhi_eq_natCard_rank m N R]
  by_cases hr : rSub ≤ R
  · simp only [hr, ↓reduceIte] at hcard_count
    have hcast : ((Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) //
        A.rank = R ∧ (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank = rSub } : ℕ) : ℝ) =
      rankCountPhi S.card N rSub * (2 : ℝ) ^ ((m - S.card) * rSub) *
        rankCountPhi (m - S.card) (N - rSub) (R - rSub) := by
      rw [hcard_count]
      push_cast
      rw [← rankCountPhi_eq_natCard_rank S.card N rSub,
        ← rankCountPhi_eq_natCard_rank (m - S.card) (N - rSub) (R - rSub)]
    rw [hcast, submatrixRankTheta_of_le _ _ _ hr]
  · simp only [hr, ↓reduceIte] at hcard_count
    rw [hcard_count, Nat.cast_zero, zero_div, submatrixRankTheta_of_lt _ _ _ (Nat.lt_of_not_ge hr)]

private lemma submatrix_rank_le_rank {m N : ℕ} (S : Finset (Fin m))
    (A : Matrix (Fin m) (Fin N) (ZMod 2)) :
    (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank ≤ A.rank := by
  rw [← Matrix.finrank_range_vecMulLinear, ← Matrix.finrank_range_vecMulLinear A]
  refine Submodule.finrank_mono ?_
  rintro v ⟨u, rfl⟩
  classical
  refine ⟨fun j ↦ if hj : j ∈ S then u ⟨j, hj⟩ else 0, ?_⟩
  ext c
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun j _ hj ↦ by simp [hj])]
  rw [← Finset.sum_attach S]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- Normalization of $\Theta(m, N, R, K, \cdot)$ over $0 \le r'' \le \min(K, R)$ whenever
$K \le m$, $R \le m$, and $R \le N$. -/
theorem sum_submatrixRankTheta_eq_one {m N R K : ℕ} (hK : K ≤ m) (hm : R ≤ m) (hN : R ≤ N) :
    ∑ rSub ∈ Finset.range (min K R + 1), submatrixRankTheta m N R K rSub = 1 := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < K
  have hScard : S.card = K := by
    have hbij : S = Finset.map ⟨fun i : Fin K ↦ ⟨i.1, lt_of_lt_of_le i.2 hK⟩,
        fun i j h ↦ Fin.ext (congrArg (fun x : Fin m ↦ (x : ℕ)) h)⟩ Finset.univ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [← hScard]
  simp_rw [← submatrixRankTheta_eq_cond_card S, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hpos : 0 < (Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) // A.rank = R } : ℝ) := by
    rw [← rankCountPhi_eq_natCard_rank]; exact rankCountPhi_pos hm hN
  rw [div_eq_one_iff_eq hpos.ne']
  have hpart_nat :
      (∑ rSub ∈ Finset.range (min S.card R + 1),
          Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) //
            A.rank = R ∧ (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank = rSub }) =
        Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) // A.rank = R } := by
    have hpart := Finset.card_biUnion
      (s := Finset.range (min S.card R + 1))
      (t := fun rSub ↦ Finset.univ.filter fun A : Matrix (Fin m) (Fin N) (ZMod 2) ↦
        A.rank = R ∧ (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank = rSub)
      (fun r₁ _ r₂ _ hne ↦ Finset.disjoint_filter.mpr
        fun _ _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2))
    have hbi :
        (Finset.range (min S.card R + 1)).biUnion
            (fun rSub ↦ Finset.univ.filter fun A : Matrix (Fin m) (Fin N) (ZMod 2) ↦
              A.rank = R ∧ (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank = rSub) =
          Finset.univ.filter fun A : Matrix (Fin m) (Fin N) (ZMod 2) ↦ A.rank = R := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨_, _, hR, _⟩ ↦ hR, fun hR ↦ ⟨_, ?_, hR, rfl⟩⟩
      have hle1 : (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank ≤ S.card := by
        simpa [Fintype.card_coe] using
          Matrix.rank_le_card_height (A.submatrix (fun i : S ↦ (i : Fin m)) id)
      have hle2 : (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank ≤ R :=
        hR ▸ submatrix_rank_le_rank S A
      exact Nat.lt_succ_of_le (le_min hle1 hle2)
    rw [hbi] at hpart
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hpart]
    refine Finset.sum_congr rfl fun rSub _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast hpart_nat

end RankHelpers

/-! ### 2. Section IV Theorem 1 & Theorem 2 Closed-Form Series -/

section SectionIVSeries

/-- Paper's printed factor $F_1(M, N) = \frac{2^{-(M-2)N - 1}}{2^N - 1}$ in
`\label{eq:defining_F1_F2}`. -/
def bobF1Paper (M N : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((M : ℤ) - 2) * (N : ℤ)) - 1) / ((2 : ℝ) ^ N - 1)

/-- Definitional unfolding of `bobF1Paper`. -/
theorem bobF1Paper_def (M N : ℕ) :
    bobF1Paper M N = (2 : ℝ) ^ (-(((M : ℤ) - 2) * (N : ℤ)) - 1) / ((2 : ℝ) ^ N - 1) := (rfl)

/-- Exact uniform-RLNC factor $F_1^{\mathrm{exact}}(M, N) = \frac{2^{-(M-2)N - 1}}{2^N}
= 2^{-(M-1)N - 1}$ under $a_{ti} \sim \mathrm{Bern}(0.5)$ i.i.d. -/
def bobF1Exact (M N : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((M : ℤ) - 1) * (N : ℤ)) - 1)

/-- Definitional unfolding of `bobF1Exact`. -/
theorem bobF1Exact_def (M N : ℕ) :
    bobF1Exact M N = (2 : ℝ) ^ (-(((M : ℤ) - 1) * (N : ℤ)) - 1) := (rfl)

/-- Exact scaling relation $F_1^{\mathrm{paper}}(M, N) =
\frac{2^N}{2^N - 1} F_1^{\mathrm{exact}}(M, N)$ for all $M, N \in \mathbb{N}$. -/
theorem bobF1Paper_eq_mul_exact (M N : ℕ) :
    bobF1Paper M N = ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)) * bobF1Exact M N := by
  rw [bobF1Paper_def, bobF1Exact_def, div_mul_eq_mul_div]
  congr 1
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ (by norm_num)]
  congr 1
  ring

/-- Binomial reception factor $F_2(T, M, P_{\mathrm{B}}) = \binom{T-1}{M-1} P_{\mathrm{B}}^M
(1 - P_{\mathrm{B}})^{T - M}$ in `\label{eq:defining_F1_F2}`. -/
def bobF2 (T M : ℕ) (pB : ℝ) : ℝ :=
  ((T - 1).choose (M - 1) : ℝ) * pB ^ M * (1 - pB) ^ (T - M)

/-- Definitional unfolding of `bobF2`. -/
theorem bobF2_def (T M : ℕ) (pB : ℝ) :
    bobF2 T M pB = ((T - 1).choose (M - 1) : ℝ) * pB ^ M * (1 - pB) ^ (T - M) := (rfl)

/-- Rank-enumeration product factor $F_3(M, N) = \prod_{i=0}^{N-2} \frac{(2^{M-1} - 2^i)(2^N - 2^i)}
{2^{N-1} - 2^i}$ in `\label{eq:Defining_F3}`. -/
def bobF3 (M N : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (N - 1),
    (((2 : ℝ) ^ (M - 1) - (2 : ℝ) ^ i) * ((2 : ℝ) ^ N - (2 : ℝ) ^ i)) /
      ((2 : ℝ) ^ (N - 1) - (2 : ℝ) ^ i)

/-- Definitional unfolding of `bobF3`. -/
theorem bobF3_def (M N : ℕ) :
    bobF3 M N =
      ∏ i ∈ Finset.range (N - 1),
        (((2 : ℝ) ^ (M - 1) - (2 : ℝ) ^ i) * ((2 : ℝ) ^ N - (2 : ℝ) ^ i)) /
          ((2 : ℝ) ^ (N - 1) - (2 : ℝ) ^ i) := (rfl)

/-- Exact identity $F_3(M, N) = \Phi(M - 1, N, N - 1)$ for all $M, N \in \mathbb{N}$. -/
@[simp, grind =] theorem bobF3_eq_rankCountPhi (M N : ℕ) :
    bobF3 M N = rankCountPhi (M - 1) N (N - 1) := by
  rw [bobF3_def, rankCountPhi_def, Finset.prod_div_distrib]

/-- Exact joint probability $f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M)$ that Bob first reaches rank
$N$ at time slot $T$ upon his $M$-th received packet under uniform $\mathbb{F}_2^N$ RLNC. -/
def bobJointRankPmf (N : ℕ) (pB : ℝ) (T M : ℕ) : ℝ :=
  rankProbPsi (M - 1) N (N - 1) *
    (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M)) * (pB / 2)

/-- Definitional unfolding of `bobJointRankPmf`. -/
theorem bobJointRankPmf_def (N : ℕ) (pB : ℝ) (T M : ℕ) :
    bobJointRankPmf N pB T M =
      rankProbPsi (M - 1) N (N - 1) *
        (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M)) * (pB / 2) := (rfl)

/-- Paper's printed joint term $f_{\mathrm{B}, M}(T, M)$ in Theorem 2
(`\label{eq:theorem_fBM_G}`). -/
def bobJointRankPdfPaper (N : ℕ) (pB : ℝ) (T M : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((M : ℤ) - 1) * (N : ℤ))) * rankCountPhi (M - 1) N (N - 1) *
    (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M)) *
    pB * (((2 : ℝ) ^ N - (2 : ℝ) ^ (N - 1)) / ((2 : ℝ) ^ N - 1))

/-- Definitional unfolding of `bobJointRankPdfPaper`. -/
theorem bobJointRankPdfPaper_def (N : ℕ) (pB : ℝ) (T M : ℕ) :
    bobJointRankPdfPaper N pB T M =
      (2 : ℝ) ^ (-(((M : ℤ) - 1) * (N : ℤ))) * rankCountPhi (M - 1) N (N - 1) *
        (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M)) *
        pB * (((2 : ℝ) ^ N - (2 : ℝ) ^ (N - 1)) / ((2 : ℝ) ^ N - 1)) := (rfl)

/-- Exact identity between the Theorem 1 summand $F_1^{\mathrm{exact}} F_2 F_3$ and
`bobJointRankPmf` for $M \ge 1$. -/
theorem bobF1Exact_mul_bobF2_mul_bobF3 {M : ℕ} (hM : 1 ≤ M) (N T : ℕ) (pB : ℝ) :
    bobF1Exact M N * bobF2 T M pB * bobF3 M N = bobJointRankPmf N pB T M := by
  have hM' : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Int.ofNat_sub hM
  have hpB : pB ^ M = pB ^ (M - 1) * pB := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ]
  rw [bobF1Exact_def, bobF2_def, bobF3_eq_rankCountPhi, bobJointRankPmf_def, rankProbPsi_eq_zpow,
    hM', hpB, zpow_sub₀ (by norm_num), zpow_one]
  ring

/-- Exact scaling relation $f_{\mathrm{B}, M}^{\mathrm{paper}}(T, M) =
\frac{2^N}{2^N - 1} f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M)$ for $1 \le N$ and $1 \le M$. -/
theorem bobJointRankPdfPaper_eq_mul_exact {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (pB : ℝ) (T : ℕ) :
    bobJointRankPdfPaper N pB T M =
      ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)) * bobJointRankPmf N pB T M := by
  have hM' : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Int.ofNat_sub hM
  have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
  have hpow : (2 : ℝ) ^ N - (2 : ℝ) ^ (N - 1) = (2 : ℝ) ^ N / 2 := by linarith
  rw [bobJointRankPdfPaper_def, bobJointRankPmf_def, rankProbPsi_eq_zpow, hM', hpow]
  ring

/-- Exact identity between the Theorem 1 printed summand $F_1 F_2 F_3$ and Theorem 2's
$f_{\mathrm{B}, M}(T, M)$ for $1 \le N$ and $1 \le M$. -/
theorem bobF1Paper_mul_bobF2_mul_bobF3 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (T : ℕ) (pB : ℝ) :
    bobF1Paper M N * bobF2 T M pB * bobF3 M N = bobJointRankPdfPaper N pB T M := by
  rw [bobF1Paper_eq_mul_exact, mul_assoc, mul_assoc, ← mul_assoc (bobF1Exact M N),
    bobF1Exact_mul_bobF2_mul_bobF3 hM, bobJointRankPdfPaper_eq_mul_exact hN hM]

/-- Exact probability mass function $f_{\mathrm{B}}^{\mathrm{exact}}(T)$ of Bob's full-rank
decoding time $T$ under uniform $\mathbb{F}_2^N$ RLNC. -/
def bobAckTimePmf (N : ℕ) (pB : ℝ) (T : ℕ) : ℝ :=
  if 1 ≤ N ∧ N ≤ T then ∑ M ∈ Finset.Icc N T, bobF1Exact M N * bobF2 T M pB * bobF3 M N else 0

/-- Definitional unfolding of `bobAckTimePmf`. -/
theorem bobAckTimePmf_def (N : ℕ) (pB : ℝ) (T : ℕ) :
    bobAckTimePmf N pB T =
      if 1 ≤ N ∧ N ≤ T then
        ∑ M ∈ Finset.Icc N T, bobF1Exact M N * bobF2 T M pB * bobF3 M N
      else 0 := (rfl)

/-- Paper's printed function $f_{\mathrm{B}}(T)$ in Theorem 1 (`\label{eq:Bob_Ack_time_pdf}`). -/
def bobAckTimePdfPaper (N : ℕ) (pB : ℝ) (T : ℕ) : ℝ :=
  if 1 ≤ N ∧ N ≤ T then ∑ M ∈ Finset.Icc N T, bobF1Paper M N * bobF2 T M pB * bobF3 M N else 0

/-- Definitional unfolding of `bobAckTimePdfPaper`. -/
theorem bobAckTimePdfPaper_def (N : ℕ) (pB : ℝ) (T : ℕ) :
    bobAckTimePdfPaper N pB T =
      if 1 ≤ N ∧ N ≤ T then
        ∑ M ∈ Finset.Icc N T, bobF1Paper M N * bobF2 T M pB * bobF3 M N
      else 0 := (rfl)

@[simp, grind =] theorem bobAckTimePmf_of_lt {N T : ℕ} (pB : ℝ) (h : T < N) :
    bobAckTimePmf N pB T = 0 := by
  simp [bobAckTimePmf_def, Nat.not_le.mpr h]

@[simp, grind =] theorem bobAckTimePdfPaper_of_lt {N T : ℕ} (pB : ℝ) (h : T < N) :
    bobAckTimePdfPaper N pB T = 0 := by
  simp [bobAckTimePdfPaper_def, Nat.not_le.mpr h]

/-- Exact scaling relation $f_{\mathrm{B}}^{\mathrm{paper}}(T) =
\frac{2^N}{2^N - 1} f_{\mathrm{B}}^{\mathrm{exact}}(T)$ for every $N, T \in \mathbb{N}$. -/
theorem bobAckTimePdfPaper_eq_mul_exact (N : ℕ) (pB : ℝ) (T : ℕ) :
    bobAckTimePdfPaper N pB T = ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)) * bobAckTimePmf N pB T := by
  rw [bobAckTimePdfPaper_def, bobAckTimePmf_def]
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [bobF1Paper_eq_mul_exact]
    ring
  · ring

/-- Discrete convolution $f_{\mathrm{A}}(t) = (f_{\mathrm{B}} * f_{\mathrm{ACK}})(t) =
\sum_{u=0}^t f_{\mathrm{B}}(u) f_{\mathrm{ACK}}(t - u)$ in `\label{eq:T_prime_pdf}`. -/
def aliceStopDist (fB fAck : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (t + 1), fB u * fAck (t - u)

/-- Definitional unfolding of `aliceStopDist`. -/
theorem aliceStopDist_def (fB fAck : ℕ → ℝ) (t : ℕ) :
    aliceStopDist fB fAck t = ∑ u ∈ Finset.range (t + 1), fB u * fAck (t - u) := (rfl)

/-- Conditional asynchronization probability $P_{\mathrm{asy}\mid T', T, M}$ in Theorem 2
(`\label{eq:theorem_Pasy_cond_exact_G}`; depends on $T'$ and $M$). -/
def condAsyncProb (N : ℕ) (pE : ℝ) (T' M : ℕ) : ℝ :=
  ∑ z ∈ Finset.range 2,
    pE ^ z * (1 - pE) ^ (1 - z) *
    ∑ kPre ∈ Finset.range M,
      ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
      ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
        submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
        ∑ kExtra ∈ Finset.range (T' - M + 1),
          ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
          ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
            rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
              (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))

/-- Definitional unfolding of `condAsyncProb`. -/
theorem condAsyncProb_def (N : ℕ) (pE : ℝ) (T' M : ℕ) :
    condAsyncProb N pE T' M =
      ∑ z ∈ Finset.range 2,
        pE ^ z * (1 - pE) ^ (1 - z) *
        ∑ kPre ∈ Finset.range M,
          ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
            ∑ kExtra ∈ Finset.range (T' - M + 1),
              ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
              ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                  (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := (rfl)

/-- Exact unconditional block asynchronization probability $P_{\mathrm{asy}}^{\mathrm{exact}}$
under uniform $\mathbb{F}_2^N$ RLNC. -/
def asyncProbExact (N : ℕ) (pB pE : ℝ) (fAck : ℕ → ℝ) : ℝ :=
  ∑' T' : ℕ, ∑ T ∈ Finset.Icc N T', fAck (T' - T) *
    ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M

/-- Definitional unfolding of `asyncProbExact`. -/
theorem asyncProbExact_def (N : ℕ) (pB pE : ℝ) (fAck : ℕ → ℝ) :
    asyncProbExact N pB pE fAck =
      ∑' T' : ℕ, ∑ T ∈ Finset.Icc N T', fAck (T' - T) *
        ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M := (rfl)

/-- Paper's printed block asynchronization series $P_{\mathrm{asy}}$ in Theorem 2
(`\label{eq:theorem_Pasy_exact_G}`). -/
def asyncProbPaper (N : ℕ) (pB pE : ℝ) (fAck : ℕ → ℝ) : ℝ :=
  ∑' T' : ℕ, ∑ T ∈ Finset.Icc N T', fAck (T' - T) *
    ∑ M ∈ Finset.Icc N T, bobJointRankPdfPaper N pB T M * condAsyncProb N pE T' M

/-- Definitional unfolding of `asyncProbPaper`. -/
theorem asyncProbPaper_def (N : ℕ) (pB pE : ℝ) (fAck : ℕ → ℝ) :
    asyncProbPaper N pB pE fAck =
      ∑' T' : ℕ, ∑ T ∈ Finset.Icc N T', fAck (T' - T) *
        ∑ M ∈ Finset.Icc N T, bobJointRankPdfPaper N pB T M * condAsyncProb N pE T' M := (rfl)

/-- Exact scaling relation $P_{\mathrm{asy}}^{\mathrm{paper}} =
\frac{2^N}{2^N - 1} P_{\mathrm{asy}}^{\mathrm{exact}}$ for all $N \ge 1$. -/
theorem asyncProbPaper_eq_mul_exact {N : ℕ} (hN : 1 ≤ N) (pB pE : ℝ) (fAck : ℕ → ℝ) :
    asyncProbPaper N pB pE fAck =
      ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)) * asyncProbExact N pB pE fAck := by
  rw [asyncProbPaper_def, asyncProbExact_def]
  have hterm : ∀ T' : ℕ,
      (∑ T ∈ Finset.Icc N T', fAck (T' - T) *
          ∑ M ∈ Finset.Icc N T, bobJointRankPdfPaper N pB T M * condAsyncProb N pE T' M) =
        ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)) *
          ∑ T ∈ Finset.Icc N T', fAck (T' - T) *
            ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M := by
    intro T'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hinner :
        (∑ M ∈ Finset.Icc N T, bobJointRankPdfPaper N pB T M * condAsyncProb N pE T' M) =
          ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)) *
            ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hM1 : 1 ≤ M := le_trans hN (Finset.mem_Icc.mp hM).1
      rw [bobJointRankPdfPaper_eq_mul_exact hN hM1, mul_assoc]
    rw [hinner]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]

end SectionIVSeries

/-! ### 3. Erdős–Borwein Overhead, Renewal Times, Complexity, and Section V-B Metrics -/

section Metrics

/-- Finite full-rank coupon-collector overhead $\delta_N = \sum_{k=1}^N \frac{1}{2^k - 1}$ in
expected received packets $\mathbb{E}[M_{\mathrm{full}}] = N + \delta_N$. -/
def erdosBorweinPartial (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, 1 / ((2 : ℝ) ^ k - 1)

/-- Definitional unfolding of `erdosBorweinPartial`. -/
theorem erdosBorweinPartial_def (N : ℕ) :
    erdosBorweinPartial N = ∑ k ∈ Finset.Icc 1 N, 1 / ((2 : ℝ) ^ k - 1) := (rfl)

@[simp, grind =] theorem erdosBorweinPartial_zero : erdosBorweinPartial 0 = 0 := by
  simp [erdosBorweinPartial]

@[simp, grind =] theorem erdosBorweinPartial_one : erdosBorweinPartial 1 = 1 := by
  simp [erdosBorweinPartial]
  norm_num

/-- Nonnegativity of `erdosBorweinPartial N` for every $N \in \mathbb{N}$. -/
theorem erdosBorweinPartial_nonneg (N : ℕ) : 0 ≤ erdosBorweinPartial N := by
  rw [erdosBorweinPartial_def]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1
  exact div_nonneg zero_le_one (by linarith)

/-- The Erdős–Borwein constant $E_{\mathrm{EB}} = \sum_{k=1}^\infty \frac{1}{2^k - 1} \approx
1.606695$. -/
def erdosBorweinConst : ℝ :=
  ∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)

/-- Definitional unfolding of `erdosBorweinConst`. -/
theorem erdosBorweinConst_def :
    erdosBorweinConst = ∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1) := (rfl)

/-- Exact expected time to first asynchronization $\tau_{\mathrm{asy}}^{\mathrm{exact}} =
\frac{\tau_q}{P_{\mathrm{asy}}}\bigl(\frac{N + \delta_N}{P_{\mathrm{B}}} +
\mu_{\mathrm{ack}}\bigr)$. -/
def tauAsyExact (N : ℕ) (τq pB μAck pAsy : ℝ) : ℝ :=
  (τq / pAsy) * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck)

/-- Definitional unfolding of `tauAsyExact`. -/
theorem tauAsyExact_def (N : ℕ) (τq pB μAck pAsy : ℝ) :
    tauAsyExact N τq pB μAck pAsy =
      (τq / pAsy) * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) := (rfl)

/-- Paper's printed expected time to first asynchronization
$\tau_{\mathrm{asy}} = \frac{\tau_q}{P_{\mathrm{asy}}}\bigl(\frac{N + 1.6}{P_{\mathrm{B}}} +
\mu_{\mathrm{ack}}\bigr)$ in Corollary 3 (`\label{eq:T_asy}`). -/
def tauAsyPaper (N : ℕ) (τq pB μAck pAsy : ℝ) : ℝ :=
  (τq / pAsy) * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck)

/-- Definitional unfolding of `tauAsyPaper`. -/
theorem tauAsyPaper_def (N : ℕ) (τq pB μAck pAsy : ℝ) :
    tauAsyPaper N τq pB μAck pAsy =
      (τq / pAsy) * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) := (rfl)

/-- Exact expected resynchronization computation time per second of communication
$\tau_{\mathrm{cmp}}^{\mathrm{exact}} = \binom{N}{D} \frac{D P_{\mathrm{B}} P_{\mathrm{asy}}
C_{\mathrm{E}}^{-1}}{\tau_q (N + \delta_N + P_{\mathrm{B}} \mu_{\mathrm{ack}})}$. -/
def tauCmpExact (N D : ℕ) (τq pB μAck pAsy cE : ℝ) : ℝ :=
  (N.choose D : ℝ) * ((D : ℝ) * pB * pAsy * cE⁻¹) /
    (τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck))

/-- Definitional unfolding of `tauCmpExact`. -/
theorem tauCmpExact_def (N D : ℕ) (τq pB μAck pAsy cE : ℝ) :
    tauCmpExact N D τq pB μAck pAsy cE =
      (N.choose D : ℝ) * ((D : ℝ) * pB * pAsy * cE⁻¹) /
        (τq * ((N : ℝ) + erdosBorweinPartial N + pB * μAck)) := (rfl)

/-- Paper's printed expected resynchronization computation time per second of communication
$\tau_{\mathrm{cmp}}$ in Corollary 4 (`\label{eq:brute_force_computational_power}`). -/
def tauCmpPaper (N D : ℕ) (τq pB μAck pAsy cE : ℝ) : ℝ :=
  (N.choose D : ℝ) * ((D : ℝ) * pB * pAsy * cE⁻¹) /
    (τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck))

/-- Definitional unfolding of `tauCmpPaper`. -/
theorem tauCmpPaper_def (N D : ℕ) (τq pB μAck pAsy cE : ℝ) :
    tauCmpPaper N D τq pB μAck pAsy cE =
      (N.choose D : ℝ) * ((D : ℝ) * pB * pAsy * cE⁻¹) /
        (τq * ((N : ℝ) + (8 / 5 : ℝ) + pB * μAck)) := (rfl)

/-- Exact packet latency $\ell^{\mathrm{exact}} = \tau_q \mathbb{E}[T] =
\tau_q \frac{N + \delta_N}{P_{\mathrm{B}}}$ in Section V-B. -/
def packetLatencyExact (N : ℕ) (τq pB : ℝ) : ℝ :=
  τq * (((N : ℝ) + erdosBorweinPartial N) / pB)

/-- Definitional unfolding of `packetLatencyExact`. -/
theorem packetLatencyExact_def (N : ℕ) (τq pB : ℝ) :
    packetLatencyExact N τq pB = τq * (((N : ℝ) + erdosBorweinPartial N) / pB) := (rfl)

/-- Surrogate packet latency $\ell^{\mathrm{paper}} = \tau_q \frac{N + 1.6}{P_{\mathrm{B}}}$. -/
def packetLatencyPaper (N : ℕ) (τq pB : ℝ) : ℝ :=
  τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB)

/-- Definitional unfolding of `packetLatencyPaper`. -/
theorem packetLatencyPaper_def (N : ℕ) (τq pB : ℝ) :
    packetLatencyPaper N τq pB = τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB) := (rfl)

/-- Exact block throughput $\eta^{\mathrm{exact}} = \frac{N - D}{\tau_q (\mathbb{E}[T] +
\mathbb{E}[T_{\mathrm{ack}}])}$ in Section V-B. -/
def blockThroughputExact (N D : ℕ) (τq pB μAck : ℝ) : ℝ :=
  ((N - D : ℕ) : ℝ) / (τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck))

/-- Definitional unfolding of `blockThroughputExact`. -/
theorem blockThroughputExact_def (N D : ℕ) (τq pB μAck : ℝ) :
    blockThroughputExact N D τq pB μAck =
      ((N - D : ℕ) : ℝ) / (τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck)) := (rfl)

/-- Paper's surrogate block throughput $\eta^{\mathrm{paper}} =
\frac{N - D}{\tau_q (\frac{N + 1.6}{P_{\mathrm{B}}} + \mu_{\mathrm{ack}})}$. -/
def blockThroughputPaper (N D : ℕ) (τq pB μAck : ℝ) : ℝ :=
  ((N - D : ℕ) : ℝ) / (τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck))

/-- Definitional unfolding of `blockThroughputPaper`. -/
theorem blockThroughputPaper_def (N D : ℕ) (τq pB μAck : ℝ) :
    blockThroughputPaper N D τq pB μAck =
      ((N - D : ℕ) : ℝ) / (τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck)) := (rfl)

/-- Interpretation uncertainty $\epsilon = \frac{D}{N}$ in Section V-B. -/
def interpretationUncertainty (N D : ℕ) : ℝ :=
  (D : ℝ) / (N : ℝ)

/-- Definitional unfolding of `interpretationUncertainty`. -/
theorem interpretationUncertainty_def (N D : ℕ) :
    interpretationUncertainty N D = (D : ℝ) / (N : ℝ) := (rfl)

end Metrics

end Papers.arxiv_2607_24578

end
