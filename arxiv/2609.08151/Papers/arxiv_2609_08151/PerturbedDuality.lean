module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sangyeop Woo, and Ernest K. Ryu,
"M-duality in fixed-point problems for general normed spaces", arXiv:2609.08151 (v1),
https://arxiv.org/abs/2609.08151v1. Original paper copyright (c) 2026 Jongmin Lee, Sangyeop Woo,
and Ernest K. Ryu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_08151.PerturbedDualHalpern
public import Papers.arxiv_2609_08151.Tightness

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed Dual-Halpern Main Theorem and Dual Perturbed Dual-Halpern Corollary

This module completes the formalization of Section 4 of Lee, Woo, and Ryu, *M-duality in
fixed-point problems for general normed spaces* (`arXiv:2609.08151v1`).

We derive the quadratic expansion $d_{i,j}(0, \delta_1) = d_{i,j}(0, 0) + u_{i,j}\delta_1 +
\ell v_{i,j}\delta_1^2$ for the initial-row perturbation $\delta_1$, prove $0 \le v_{i,j} \le 1$,
combine the $\delta_2$ and $\delta_1$ decreases with Picard-tail extension to establish
Theorem 2, and formalize the Dual Perturbed Dual-Halpern
iteration together with its residual-bound invariance corollary via M-duality.

## Main declarations

- `pdhFirstOrderU`, `pdhFirstOrderU_def`, `pdhFirstOrderU_rec`, `pdhQuadV`, `pdhQuadV_def`,
  `pdhQuadV_nonneg`, `pdhQuadV_le_one`.
- `mannOTDist_pdhMannCoeffs_delta2_zero`, `mannResidualBound_pdhMannCoeffs_le`.
- `mannResidualBound_pdhPicardMannCoeffs_le`, `worstCaseMannResidual_pdhPicardMannCoeffs_le`,
  `worstCaseMannResidualSubtype_pdhPicardMannCoeffs_le`.
- `dualPdhMannCoeffs`, `dualPdhMannCoeffs_def`, `mDualCoeff_pdhMannCoeffs`,
  `mannIter_dualPdhMannCoeffs_one`, `mannIter_dualPdhMannCoeffs_mid`,
  `mannIter_dualPdhMannCoeffs_last`, `mannResidualBound_dualPdhMannCoeffs`,
  `worstCaseMannResidual_dualPdhMannCoeffs`, `worstCaseMannResidualSubtype_dualPdhMannCoeffs`.

## Source correspondence

- `\label{thm:perturbed-dual-halpern}`: `pdhFirstOrderU`, `pdhQuadV`,
  `mannOTDist_pdhMannCoeffs_delta2_zero`, `mannResidualBound_pdhMannCoeffs_le`,
  `mannResidualBound_pdhPicardMannCoeffs_le`, `worstCaseMannResidual_pdhPicardMannCoeffs_le`,
  `worstCaseMannResidualSubtype_pdhPicardMannCoeffs_le`.
- `\label{sec4}` (Dual Perturbed Dual-Halpern & Corollary): `dualPdhMannCoeffs`,
  `mDualCoeff_pdhMannCoeffs`, `mannIter_dualPdhMannCoeffs_one`,
  `mannIter_dualPdhMannCoeffs_mid`, `mannIter_dualPdhMannCoeffs_last`,
  `mannResidualBound_dualPdhMannCoeffs`, `worstCaseMannResidual_dualPdhMannCoeffs`,
  `worstCaseMannResidualSubtype_dualPdhMannCoeffs`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_08151

/-! ### 1. Linear and quadratic perturbation sensitivities `u_{i, j}` and `v_{i, j}` -/

/-- Closed-form first-order sensitivity `u_{i, j}` (`0 ≤ i < j ≤ N`) of `d_{i, j}(0, δ₁)` with
respect to `δ₁` (`main.tex:1244-1254`). -/
@[expose] noncomputable def pdhFirstOrderU (N i j : ℕ) : ℝ :=
  if i = 0 then if j = 1 then -1 else 0
  else
    (∏ r ∈ Finset.Icc (N - i) (N - 2), halpernScaledSeq r) *
      if j = i + 1 then
        1 - halpernScaledSeq (N - 1) - halpernScaledSeq N
      else
        1 + halpernScaledSeq (N - i - 1) - halpernScaledSeq (N - 1) - halpernScaledSeq N

/-- Unfolding formula for `pdhFirstOrderU`. -/
theorem pdhFirstOrderU_def (N i j : ℕ) :
    pdhFirstOrderU N i j =
      if i = 0 then if j = 1 then -1 else 0
      else
        (∏ r ∈ Finset.Icc (N - i) (N - 2), halpernScaledSeq r) *
          if j = i + 1 then
            1 - halpernScaledSeq (N - 1) - halpernScaledSeq N
          else
            1 + halpernScaledSeq (N - i - 1) - halpernScaledSeq (N - 1) - halpernScaledSeq N := rfl

private lemma pdhMannCoeffs_one_row_val (N : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (j : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ 1 j =
      if j = 0 then 1 - α N + δ₁ else if j = 1 then α N - δ₁ else 0 := by
  rw [pdhMannCoeffs_def, ite_eq_right (by omega)]
  simp only [↓reduceIte]

private lemma pdhMannCoeffs_mid_row_val {N n : ℕ} (hn2 : 2 ≤ n) (hnN : n < N) (α : ℕ → ℝ)
    (δ₂ δ₁ : ℝ) (j : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ n j =
      if j = 0 then 1 - α N
      else if j < n then α (N + 1 - j) - α (N - j)
      else if j = n then α (N + 1 - n)
      else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [pdhMannCoeffs_def]
  simp only [hn0, hn1, hnN, ↓reduceIte]

private lemma pdhMannCoeffs_last_row_val {N : ℕ} (hN : 2 ≤ N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (j : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ N j =
      if j = 0 then 1 - α N - δ₂
      else if j < N then α (N + 1 - j) - α (N - j)
      else if j = N then α 1 + δ₂
      else 0 := by
  rw [pdhMannCoeffs_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  simp only [↓reduceIte]

private lemma pdhMannCoeffs_subdiag_val {N r c : ℕ} (hr2 : 2 ≤ r) (hrN : r ≤ N)
    (hc1 : 1 ≤ c) (hcr : c < r) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    pdhMannCoeffs N α δ₂ δ₁ r c = α (N + 1 - c) - α (N - c) := by
  rcases lt_or_eq_of_le hrN with hrlt | rfl
  · rw [pdhMannCoeffs_mid_row_val hr2 hrlt]
    simp only [show c ≠ 0 by omega, hcr, ↓reduceIte]
  · rw [pdhMannCoeffs_last_row_val hr2]
    simp only [show c ≠ 0 by omega, hcr, ↓reduceIte]

private lemma pdhMannCoeffs_zero_col_val {N n : ℕ} (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    pdhMannCoeffs N α δ₂ δ₁ n 0 =
      1 - α N + (if n = 1 then δ₁ else 0) - (if n = N then δ₂ else 0) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · rw [pdhMannCoeffs_one_row_val]; simp only [↓reduceIte, show (1 : ℕ) ≠ N by omega]; ring
  · rcases lt_or_eq_of_le hnN with hnlt | rfl
    · rw [pdhMannCoeffs_mid_row_val hn2 hnlt]; simp only [↓reduceIte, hnlt.ne, show n ≠ 1 by omega]
      ring
    · have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      rw [pdhMannCoeffs_def]
      simp only [h0, h1, lt_irrefl n, ↓reduceIte]; ring

private lemma sum_Ico_halpernScaledSeq_telescoping {N a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ N) :
    ∑ q ∈ Finset.Ico a b, (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) =
      halpernScaledSeq (N + 1 - a) - halpernScaledSeq (N + 1 - b) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b - a = d := ⟨b - a, rfl⟩
  induction d generalizing a with
  | zero =>
    obtain rfl : b = a := by omega
    simp
  | succ d ih =>
    have hab' : a < b := by omega
    have hsplit : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega) (by omega) (by omega),
      show N + 1 - (a + 1) = N - a by omega]
    ring

/-- Recursive relation satisfied by `pdhFirstOrderU` for `2 ≤ i < j ≤ N` (`main.tex:1246`). -/
theorem pdhFirstOrderU_rec {N i j : ℕ} (hi2 : 2 ≤ i) (hij : i < j) (hjN : j ≤ N) :
    pdhFirstOrderU N i j =
      (∑ q ∈ Finset.Ico (i + 1) j,
        (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
          pdhFirstOrderU N (i - 1) (q - 1)) +
      halpernScaledSeq (N + 1 - j) * pdhFirstOrderU N (i - 1) (j - 1) := by
  have hins : Finset.Icc (N - i) (N - 2) =
      insert (N - i) (Finset.Icc (N - (i - 1)) (N - 2)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N - i ∉ Finset.Icc (N - (i - 1)) (N - 2) := by
    simp only [Finset.mem_Icc]; omega
  set P := ∏ r ∈ Finset.Icc (N - (i - 1)) (N - 2), halpernScaledSeq r
  set C := 1 - halpernScaledSeq (N - 1) - halpernScaledSeq N
  have hi0 : i ≠ 0 := by omega
  have him1 : i - 1 ≠ 0 := by omega
  have hisucc : i = i - 1 + 1 := by omega
  rcases eq_or_lt_of_le (show i + 1 ≤ j from hij) with rfl | hjgt
  · simp only [Finset.Ico_self, Finset.sum_empty, zero_add, add_tsub_cancel_right]
    rw [pdhFirstOrderU_def, pdhFirstOrderU_def, ← hisucc]
    simp only [hi0, him1, ↓reduceIte]
    rw [hins, Finset.prod_insert hnotmem, show N + 1 - (i + 1) = N - i by omega]
    ring
  · have hsplit : Finset.Ico (i + 1) j = insert (i + 1) (Finset.Ico (i + 2) j) := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_tsub_cancel_right]
    have hu_base : pdhFirstOrderU N (i - 1) i = P * C := by
      rw [pdhFirstOrderU_def, ← hisucc]
      simp only [him1, ↓reduceIte]
      rfl
    have hu_mid : ∀ q ∈ Finset.Ico (i + 2) j,
        pdhFirstOrderU N (i - 1) (q - 1) = P * (C + halpernScaledSeq (N - i)) := by
      intro q hq
      rw [Finset.mem_Ico] at hq
      have hqne : q - 1 ≠ i - 1 + 1 := by omega
      rw [pdhFirstOrderU_def]
      simp only [him1, hqne, ↓reduceIte]
      rw [show N - (i - 1) - 1 = N - i by omega]
      dsimp only [P, C]; ring
    have hu_last : pdhFirstOrderU N (i - 1) (j - 1) = P * (C + halpernScaledSeq (N - i)) := by
      have hjne : j - 1 ≠ i - 1 + 1 := by omega
      rw [pdhFirstOrderU_def]
      simp only [him1, hjne, ↓reduceIte]
      rw [show N - (i - 1) - 1 = N - i by omega]
      dsimp only [P, C]; ring
    have hsum_mid :
        (∑ q ∈ Finset.Ico (i + 2) j,
          (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
            pdhFirstOrderU N (i - 1) (q - 1)) =
        (halpernScaledSeq (N - i - 1) - halpernScaledSeq (N + 1 - j)) *
          (P * (C + halpernScaledSeq (N - i))) := by
      have hcongr :
          (∑ q ∈ Finset.Ico (i + 2) j,
            (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
              pdhFirstOrderU N (i - 1) (q - 1)) =
          (∑ q ∈ Finset.Ico (i + 2) j,
            (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q))) *
            (P * (C + halpernScaledSeq (N - i))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q hq ↦ by rw [hu_mid q hq]
      rw [hcongr, sum_Ico_halpernScaledSeq_telescoping (by omega) (by omega) hjN,
        show N + 1 - (i + 2) = N - i - 1 by omega]
    have hjne' : j ≠ i + 1 := by omega
    rw [hu_base, hsum_mid, hu_last, show N + 1 - (i + 1) = N - i by omega,
      pdhFirstOrderU_def]
    simp only [hi0, hjne', ↓reduceIte]
    rw [hins, Finset.prod_insert hnotmem, show N - (i + 1) = N - i - 1 by omega]
    dsimp only [P, C]; ring

/-- Quadratic perturbation coefficient `v_{i, j}` (`0 ≤ i < j ≤ N`) in
`d_{i, j}(0, δ₁) = d_{i, j}(0, 0) + u_{i, j} δ₁ + ℓ v_{i, j} δ₁^2` (`main.tex:1271-1273`). -/
@[expose] noncomputable def pdhQuadV (N : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, j => if j = 2 then 1 else 0
  | i + 2, j =>
    (∑ q ∈ Finset.Ico (i + 3) j,
      (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
        pdhQuadV N (i + 1) (q - 1)) +
    halpernScaledSeq (N + 1 - j) * pdhQuadV N (i + 1) (j - 1)

/-- Unfolding formula for `pdhQuadV` at row `i ≥ 2`. -/
theorem pdhQuadV_succ_succ (N i j : ℕ) :
    pdhQuadV N (i + 2) j =
      (∑ q ∈ Finset.Ico (i + 3) j,
        (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
          pdhQuadV N (i + 1) (q - 1)) +
      halpernScaledSeq (N + 1 - j) * pdhQuadV N (i + 1) (j - 1) := rfl

/-- Nonnegativity `0 ≤ v_{i, j}` for all `0 ≤ i < j ≤ N` (`main.tex:1273`). -/
theorem pdhQuadV_nonneg (N : ℕ) : ∀ {i j : ℕ}, i < j → j ≤ N → 0 ≤ pdhQuadV N i j
  | 0, _, _, _ => le_rfl
  | 1, j, _, _ => by simp only [pdhQuadV]; split_ifs <;> norm_num
  | i + 2, j, hij, hjN => by
    rw [pdhQuadV_succ_succ]
    refine add_nonneg (Finset.sum_nonneg fun q hq ↦ ?_) ?_
    · rw [Finset.mem_Ico] at hq
      refine mul_nonneg (sub_nonneg.mpr (strictMono_halpernScaledSeq.monotone (by omega))) ?_
      exact pdhQuadV_nonneg N (by omega) (by omega)
    · exact mul_nonneg (halpernScaledSeq_nonneg _) (pdhQuadV_nonneg N (by omega) (by omega))

/-- Upper bound `v_{i, j} ≤ 1` for all `0 ≤ i < j ≤ N` (`main.tex:1273`). -/
theorem pdhQuadV_le_one (N : ℕ) : ∀ {i j : ℕ}, i < j → j ≤ N → pdhQuadV N i j ≤ 1
  | 0, _, _, _ => zero_le_one
  | 1, j, _, _ => by simp only [pdhQuadV]; split_ifs <;> norm_num
  | i + 2, j, hij, hjN => by
    rw [pdhQuadV_succ_succ]
    have hsum :
        (∑ q ∈ Finset.Ico (i + 3) j,
          (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
            pdhQuadV N (i + 1) (q - 1)) ≤
        ∑ q ∈ Finset.Ico (i + 3) j,
          (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_Ico] at hq
      exact mul_le_of_le_one_right
        (sub_nonneg.mpr (strictMono_halpernScaledSeq.monotone (by omega)))
        (pdhQuadV_le_one N (by omega) (by omega))
    have hlast : halpernScaledSeq (N + 1 - j) * pdhQuadV N (i + 1) (j - 1) ≤
        halpernScaledSeq (N + 1 - j) :=
      mul_le_of_le_one_right (halpernScaledSeq_nonneg _) (pdhQuadV_le_one N (by omega) (by omega))
    rw [sum_Ico_halpernScaledSeq_telescoping (by omega) (by omega) hjN] at hsum
    have hlt1 := (halpernScaledSeq_lt_one (N + 1 - (i + 3))).le
    linarith

/-! ### 2. Quadratic expansion `d_{i, j}(0, δ₁)` and combined residual bound -/

private lemma sum_Ico_seq_telescoping (α : ℕ → ℝ) {N a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ N) :
    ∑ q ∈ Finset.Ico a b, (α (N + 1 - q) - α (N - q)) =
      α (N + 1 - a) - α (N + 1 - b) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b - a = d := ⟨b - a, rfl⟩
  induction d generalizing a with
  | zero =>
    obtain rfl : b = a := by omega
    simp
  | succ d ih =>
    have hab' : a < b := by omega
    have hsplit : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega) (by omega) (by omega),
      show N + 1 - (a + 1) = N - a by omega]
    ring

/-- Exact quadratic expansion `d_{i, j}(0, δ₁) = d_{i, j}(0, 0) + u_{i, j} δ₁ + ℓ v_{i, j} δ₁^2`
for `0 ≤ i < j ≤ N` in the unclipped regime (`main.tex:1242`). -/
theorem mannOTDist_pdhMannCoeffs_delta2_zero {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ₁ : ℓ ≤ 1) (hNlt : minimaxHalpernSeq ℓ N < 1) {δ₁ : ℝ}
    (hδ₁_0 : 0 ≤ δ₁) (hδ₁_1 : δ₁ < minimaxHalpernSeq ℓ 1) :
    ∀ {i j : ℕ}, i < j → j ≤ N →
      mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁) ℓ (i : ℤ) (j : ℤ) =
        mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ (i : ℤ) (j : ℤ) +
          pdhFirstOrderU N i j * δ₁ + ℓ * pdhQuadV N i j * δ₁ ^ 2 := by
  have hℓ₀ : 0 < ℓ := by linarith
  have hm := isMannCoeffs_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hNlt le_rfl (sub_nonneg.mpr hNlt.le) hδ₁_0 hδ₁_1
  have hmono := isMonotoneMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl) le_rfl hδ₁_0 hδ₁_1
  have hsim := isSimpleOTMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hNlt le_rfl (sub_nonneg.mpr hNlt.le) hδ₁_0 hδ₁_1
  have hm0 := isMannCoeffs_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hNlt le_rfl (sub_nonneg.mpr hNlt.le)
    le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hmono0 := isMonotoneMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    le_rfl le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hsim0 := isSimpleOTMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hNlt le_rfl (sub_nonneg.mpr hNlt.le) le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hx : ∀ r ≤ N, ℓ * minimaxHalpernSeq ℓ r = halpernScaledSeq r := fun r hr ↦
    mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt hr
  intro i
  induction i with
  | zero =>
    intro j hij hjN
    rw [Nat.cast_zero, mannOTDist_zero_left hm hℓ₀ hjN, mannOTDist_zero_left hm0 hℓ₀ hjN,
      pdhFirstOrderU_def, pdhQuadV, mul_zero, zero_mul, add_zero]
    simp only [↓reduceIte]
    rcases eq_or_lt_of_le (show 1 ≤ j from hij) with rfl | hj2
    · simp only [↓reduceIte]
      rw [pdhMannCoeffs_zero_col_val hN le_rfl (by omega),
        pdhMannCoeffs_zero_col_val hN le_rfl (by omega)]
      simp only [↓reduceIte, show (1 : ℕ) ≠ N by omega]; ring
    · rw [ite_eq_right (by omega)]
      rw [pdhMannCoeffs_zero_col_val hN (by omega) hjN,
        pdhMannCoeffs_zero_col_val hN (by omega) hjN]
      simp only [show j ≠ 1 by omega, ↓reduceIte]; ring
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
    · intro j hij hjN
      rw [mannOTDist_eq_sum_simple hm hmono hsim hℓ₀ hℓ₁ hij hjN,
        mannOTDist_eq_sum_simple hm0 hmono0 hsim0 hℓ₀ hℓ₁ hij hjN,
        Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
      have h00_neg :
          ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁) ℓ
            (((0 : ℕ) : ℤ) - 1) ((j : ℤ) - 1) = 1 ∧
          ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
            (((0 : ℕ) : ℤ) - 1) ((j : ℤ) - 1) = 1 := by
        rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
          mannOTDist_neg_one_right _ _ (by omega), mannOTDist_neg_one_right _ _ (by omega),
          mul_one_div_cancel hℓ₀.ne']
        exact ⟨rfl, rfl⟩
      have hdiff0 :
          (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ 1 0 -
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j 0) -
          (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 1 0 -
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j 0) = δ₁ := by
        rw [pdhMannCoeffs_zero_col_val hN le_rfl (by omega),
          pdhMannCoeffs_zero_col_val hN (by omega) hjN,
          pdhMannCoeffs_zero_col_val hN le_rfl (by omega),
          pdhMannCoeffs_zero_col_val hN (by omega) hjN]
        simp only [↓reduceIte, show (1 : ℕ) ≠ N by omega, show j ≠ 1 by omega]; ring
      have hd0_other : ∀ r : ℕ, 2 ≤ r → r ≤ N →
          mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁) ℓ ((0 : ℕ) : ℤ) (r : ℤ) =
            mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ ((0 : ℕ) : ℤ) (r : ℤ) ∧
          mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ ((0 : ℕ) : ℤ) (r : ℤ) =
            minimaxHalpernSeq ℓ N := by
        intro r hr2 hrN
        rw [ih (by omega) hrN, Nat.cast_zero, mannOTDist_zero_left hm0 hℓ₀ hrN]
        simp only [pdhFirstOrderU_def, show r ≠ 0 + 1 by omega, ↓reduceIte, pdhQuadV,
          zero_mul, add_zero, mul_zero]
        rw [pdhMannCoeffs_zero_col_val hN (by omega) hrN]
        simp only [show r ≠ 1 by omega, ↓reduceIte]
        exact ⟨trivial, by simp⟩
      have hd0_one :
          mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁) ℓ ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) =
            minimaxHalpernSeq ℓ N - δ₁ ∧
          mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) =
            minimaxHalpernSeq ℓ N := by
        rw [ih Nat.zero_lt_one (by omega), Nat.cast_zero, mannOTDist_zero_left hm0 hℓ₀ (by omega),
          pdhFirstOrderU_def, pdhQuadV, mul_zero, zero_mul, add_zero]
        simp only [↓reduceIte]
        rw [pdhMannCoeffs_zero_col_val hN le_rfl (by omega)]
        simp only [↓reduceIte, show (1 : ℕ) ≠ N by omega]
        exact ⟨by ring, by ring⟩
      rcases eq_or_lt_of_le (show 2 ≤ j from hij) with rfl | hj3
      · simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.Ico_succ_singleton,
          Finset.sum_singleton]
        have h11 : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ 1 1 =
            minimaxHalpernSeq ℓ N - δ₁ := by
          rw [pdhMannCoeffs_one_row_val]; simp only [Nat.one_ne_zero, ↓reduceIte]
        have h11' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 1 1 =
            minimaxHalpernSeq ℓ N := by
          rw [pdhMannCoeffs_one_row_val]; simp only [Nat.one_ne_zero, ↓reduceIte]; ring
        have h21 : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ 2 1 =
            minimaxHalpernSeq ℓ N - minimaxHalpernSeq ℓ (N - 1) := by
          rcases eq_or_lt_of_le hN with hN2 | hN3
          · rw [← hN2, pdhMannCoeffs_last_row_val le_rfl]
            simp only [Nat.one_ne_zero, show (1 : ℕ) < 2 by omega, ↓reduceIte,
              show 2 + 1 - 1 = 2 by omega]
          · rw [pdhMannCoeffs_mid_row_val le_rfl hN3]
            simp only [Nat.one_ne_zero, show (1 : ℕ) < 2 by omega, ↓reduceIte,
              show N + 1 - 1 = N by omega]
        have h21' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 2 1 =
            minimaxHalpernSeq ℓ N - minimaxHalpernSeq ℓ (N - 1) := by
          rcases eq_or_lt_of_le hN with hN2 | hN3
          · rw [← hN2, pdhMannCoeffs_last_row_val le_rfl]
            simp only [Nat.one_ne_zero, show (1 : ℕ) < 2 by omega, ↓reduceIte,
              show 2 + 1 - 1 = 2 by omega]
          · rw [pdhMannCoeffs_mid_row_val le_rfl hN3]
            simp only [Nat.one_ne_zero, show (1 : ℕ) < 2 by omega, ↓reduceIte,
              show N + 1 - 1 = N by omega]
        have hu : pdhFirstOrderU N 1 2 =
            1 - halpernScaledSeq (N - 1) - halpernScaledSeq N := by
          rw [pdhFirstOrderU_def, ite_eq_right Nat.one_ne_zero,
            Finset.Icc_eq_empty_of_lt (by omega : N - 2 < N - 1), Finset.prod_empty, one_mul]
          simp only [↓reduceIte]
        have hv : pdhQuadV N 1 2 = 1 := by simp [pdhQuadV]
        rw [h00_neg.1, h00_neg.2, mul_one, mul_one,
          show (((1 : ℕ) : ℤ) - 1) = ((0 : ℕ) : ℤ) by omega,
          show (((2 : ℕ) : ℤ) - 1) = ((1 : ℕ) : ℤ) by omega,
          hd0_one.1, hd0_one.2, h11, h11', h21, h21', hu, hv]
        have hxN := hx N le_rfl
        have hxNm1 := hx (N - 1) (by omega)
        calc
          (minimaxHalpernSeq ℓ N - δ₁ - (minimaxHalpernSeq ℓ N - minimaxHalpernSeq ℓ (N - 1))) *
              (ℓ * (minimaxHalpernSeq ℓ N - δ₁)) +
            (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ 1 0 -
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ 2 0)
          _ = (minimaxHalpernSeq ℓ N - (minimaxHalpernSeq ℓ N - minimaxHalpernSeq ℓ (N - 1))) *
                (ℓ * minimaxHalpernSeq ℓ N) +
              (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 1 0 -
                pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 2 0) +
              (1 - ℓ * minimaxHalpernSeq ℓ (N - 1) - ℓ * minimaxHalpernSeq ℓ N) * δ₁ +
              ℓ * 1 * δ₁ ^ 2 := by linarith [hdiff0, (show (minimaxHalpernSeq ℓ N - δ₁ -
                (minimaxHalpernSeq ℓ N - minimaxHalpernSeq ℓ (N - 1))) *
                (ℓ * (minimaxHalpernSeq ℓ N - δ₁)) =
                (minimaxHalpernSeq ℓ N - (minimaxHalpernSeq ℓ N - minimaxHalpernSeq ℓ (N - 1))) *
                  (ℓ * minimaxHalpernSeq ℓ N) -
                (ℓ * minimaxHalpernSeq ℓ (N - 1) + ℓ * minimaxHalpernSeq ℓ N) * δ₁ +
                ℓ * 1 * δ₁ ^ 2 by ring)]
          _ = _ := by rw [hxN, hxNm1]
      · have hico_split : Finset.Ico 2 j = insert 2 (Finset.Ico 3 j) := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hmid_rest :
            (∑ s ∈ Finset.Ico 3 j,
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s *
                (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁) ℓ
                  (((1 : ℕ) : ℤ) - 1) ((s : ℤ) - 1))) =
            ∑ s ∈ Finset.Ico 3 j,
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s *
                (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
                  (((1 : ℕ) : ℤ) - 1) ((s : ℤ) - 1)) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_Ico] at hs
          have hc : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s =
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s := by
            rw [pdhMannCoeffs_def, pdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
          rw [hc, show (((1 : ℕ) : ℤ) - 1) = ((0 : ℕ) : ℤ) by omega,
            show ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) by omega,
            (hd0_other (s - 1) (by omega) (by omega)).1]
        have hj2_coeff :
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j 2 =
              minimaxHalpernSeq ℓ (N - 1) - minimaxHalpernSeq ℓ (N - 2) ∧
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j 2 =
              minimaxHalpernSeq ℓ (N - 1) - minimaxHalpernSeq ℓ (N - 2) := by
          rw [pdhMannCoeffs_def, pdhMannCoeffs_def]
          split_ifs <;> first | exfalso; omega |
            exact ⟨by rw [show N + 1 - 2 = N - 1 by omega],
              by rw [show N + 1 - 2 = N - 1 by omega]⟩
        have hmid_last :
            (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ 1 1 -
              ∑ s ∈ Finset.Ico 1 j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s) =
            (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 1 1 -
              ∑ s ∈ Finset.Ico 1 j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s) - δ₁ := by
          have h11 : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ 1 1 =
              minimaxHalpernSeq ℓ N - δ₁ := by
            rw [pdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
          have h11' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 1 1 =
              minimaxHalpernSeq ℓ N := by
            rw [pdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
          have hs_eq : ∑ s ∈ Finset.Ico 1 j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s =
              ∑ s ∈ Finset.Ico 1 j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s :=
            Finset.sum_congr rfl fun s hs ↦ by
              rw [Finset.mem_Ico] at hs
              rw [pdhMannCoeffs_def, pdhMannCoeffs_def]
              split_ifs <;> first | exfalso; omega | rfl
          rw [h11, h11', hs_eq]; ring
        have hu : pdhFirstOrderU N 1 j =
            1 + halpernScaledSeq (N - 2) - halpernScaledSeq (N - 1) - halpernScaledSeq N := by
          simp only [pdhFirstOrderU_def, Nat.one_ne_zero, show j ≠ 1 + 1 by omega, ↓reduceIte,
            Finset.Icc_eq_empty_of_lt (by omega : N - 2 < N - 1), Finset.prod_empty, one_mul,
            show N - 1 - 1 = N - 2 by omega]
        have hv : pdhQuadV N 1 j = 0 := by simp only [pdhQuadV, show j ≠ 2 by omega, ↓reduceIte]
        rw [Nat.zero_add, h00_neg.1, h00_neg.2, mul_one, mul_one, hmid_rest,
          show (((1 : ℕ) : ℤ) - 1) = ((0 : ℕ) : ℤ) by omega,
          show (((2 : ℕ) : ℤ) - 1) = ((1 : ℕ) : ℤ) by omega,
          show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega,
          hd0_one.1, hd0_one.2, hj2_coeff.1, hj2_coeff.2,
          (hd0_other (j - 1) (by omega) (by omega)).1, (hd0_other (j - 1) (by omega) (by omega)).2,
          hmid_last, hu, hv, mul_zero, zero_mul, add_zero]
        have hxN := hx N le_rfl
        have hxNm1 := hx (N - 1) (by omega)
        have hxNm2 := hx (N - 2) (by omega)
        rw [← hxN, ← hxNm1, ← hxNm2]
        linarith [show (minimaxHalpernSeq ℓ (N - 1) - minimaxHalpernSeq ℓ (N - 2)) *
              (ℓ * (minimaxHalpernSeq ℓ N - δ₁)) =
            (minimaxHalpernSeq ℓ (N - 1) - minimaxHalpernSeq ℓ (N - 2)) *
              (ℓ * minimaxHalpernSeq ℓ N) -
            (ℓ * minimaxHalpernSeq ℓ (N - 1) - ℓ * minimaxHalpernSeq ℓ (N - 2)) * δ₁ by ring,
          show ((pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 1 1 -
              ∑ s ∈ Finset.Ico 1 j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s) - δ₁) *
              (ℓ * minimaxHalpernSeq ℓ N) =
            (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 1 1 -
              ∑ s ∈ Finset.Ico 1 j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s) *
              (ℓ * minimaxHalpernSeq ℓ N) -
            (ℓ * minimaxHalpernSeq ℓ N) * δ₁ by ring]
    · intro j hij hjN
      rw [mannOTDist_eq_sum_simple hm hmono hsim hℓ₀ hℓ₁ hij hjN,
        mannOTDist_eq_sum_simple hm0 hmono0 hsim0 hℓ₀ hℓ₁ hij hjN]
      have hcol_eq : ∀ (δ : ℝ) {s : ℕ}, s < k + 1 →
          pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ (k + 1) s =
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ j s := by
        intro δ s hsk
        have hkN : k + 1 < N := lt_of_lt_of_le hij hjN
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs1
        · rw [pdhMannCoeffs_zero_col_val hN (by omega) hkN.le,
            pdhMannCoeffs_zero_col_val hN (by omega) hjN]
          simp only [show k + 1 ≠ 1 by omega, show j ≠ 1 by omega, hkN.ne, ↓reduceIte]
          rcases lt_or_eq_of_le hjN with hjlt | hj_eq
          · simp [hjlt.ne]
          · simp [hj_eq]
        · rw [pdhMannCoeffs_mid_row_val (by omega) hkN]
          simp only [hs1.ne', hsk, ↓reduceIte]
          rcases lt_or_eq_of_le hjN with hjlt | hj_eq
          · rw [pdhMannCoeffs_mid_row_val (by omega) hjlt]
            simp only [hs1.ne', show s < j by omega, ↓reduceIte]
          · subst hj_eq
            rw [pdhMannCoeffs_last_row_val hN]
            simp only [hs1.ne', show s < j by omega, ↓reduceIte]
      have htail1 :
          (∑ s ∈ Finset.range (k + 1),
            (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ (k + 1) s -
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s) *
              (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁) ℓ
                ((s : ℤ) - 1) ((j : ℤ) - 1))) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [hcol_eq δ₁ (Finset.mem_range.mp hs), sub_self, zero_mul]
      have htail0 :
          (∑ s ∈ Finset.range (k + 1),
            (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 (k + 1) s -
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s) *
              (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
                ((s : ℤ) - 1) ((j : ℤ) - 1))) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [hcol_eq 0 (Finset.mem_range.mp hs), sub_self, zero_mul]
      have hsubdiag_j : ∀ (δ : ℝ) {s : ℕ}, 1 ≤ s → s < j →
          pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ j s =
            minimaxHalpernSeq ℓ (N + 1 - s) - minimaxHalpernSeq ℓ (N - s) := by
        intro δ s hs1 hsj
        rcases lt_or_eq_of_le hjN with hjlt | hj_eq
        · rw [pdhMannCoeffs_mid_row_val (by omega) hjlt]
          simp only [show s ≠ 0 by omega, hsj, ↓reduceIte]
        · subst hj_eq
          rw [pdhMannCoeffs_last_row_val hN]
          simp only [show s ≠ 0 by omega, hsj, ↓reduceIte]
      have hcoeff_q : ∀ q ∈ Finset.Ico (k + 2) j,
          pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j q * ℓ =
            halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q) ∧
          pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j q * ℓ =
            halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q) := by
        intro q hq
        rw [Finset.mem_Ico] at hq
        rw [hsubdiag_j δ₁ (by omega) hq.2, hsubdiag_j 0 (by omega) hq.2,
          sub_mul, mul_comm _ ℓ, mul_comm _ ℓ,
          hx (N + 1 - q) (by omega), hx (N - q) (by omega)]
        exact ⟨rfl, rfl⟩
      have hcoeff_last :
          (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ (k + 1) (k + 1) -
            ∑ s ∈ Finset.Ico (k + 1) j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s) * ℓ =
            halpernScaledSeq (N + 1 - j) ∧
          (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 (k + 1) (k + 1) -
            ∑ s ∈ Finset.Ico (k + 1) j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s) * ℓ =
            halpernScaledSeq (N + 1 - j) := by
        have hkN : k + 1 < N := lt_of_lt_of_le hij hjN
        have hkk : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ (k + 1) (k + 1) =
            minimaxHalpernSeq ℓ (N + 1 - (k + 1)) := by
          rw [pdhMannCoeffs_mid_row_val (by omega) hkN]
          simp only [show k + 1 ≠ 0 by omega, lt_irrefl (k + 1), ↓reduceIte]
        have hkk0 : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 (k + 1) (k + 1) =
            minimaxHalpernSeq ℓ (N + 1 - (k + 1)) := by
          rw [pdhMannCoeffs_mid_row_val (by omega) hkN]
          simp only [show k + 1 ≠ 0 by omega, lt_irrefl (k + 1), ↓reduceIte]
        have hs1 : ∑ s ∈ Finset.Ico (k + 1) j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s =
            minimaxHalpernSeq ℓ (N + 1 - (k + 1)) - minimaxHalpernSeq ℓ (N + 1 - j) := by
          have hcongr : ∑ s ∈ Finset.Ico (k + 1) j,
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j s =
              ∑ s ∈ Finset.Ico (k + 1) j,
                (minimaxHalpernSeq ℓ (N + 1 - s) - minimaxHalpernSeq ℓ (N - s)) :=
            Finset.sum_congr rfl fun s hs ↦ by
              rw [Finset.mem_Ico] at hs
              exact hsubdiag_j δ₁ (by omega) hs.2
          rw [hcongr, sum_Ico_seq_telescoping (minimaxHalpernSeq ℓ) (by omega) hij.le hjN]
        have hs0 : ∑ s ∈ Finset.Ico (k + 1) j, pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s =
            minimaxHalpernSeq ℓ (N + 1 - (k + 1)) - minimaxHalpernSeq ℓ (N + 1 - j) := by
          have hcongr : ∑ s ∈ Finset.Ico (k + 1) j,
              pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j s =
              ∑ s ∈ Finset.Ico (k + 1) j,
                (minimaxHalpernSeq ℓ (N + 1 - s) - minimaxHalpernSeq ℓ (N - s)) :=
            Finset.sum_congr rfl fun s hs ↦ by
              rw [Finset.mem_Ico] at hs
              exact hsubdiag_j 0 (by omega) hs.2
          rw [hcongr, sum_Ico_seq_telescoping (minimaxHalpernSeq ℓ) (by omega) hij.le hjN]
        rw [hkk, hkk0, hs1, hs0, sub_sub_cancel, mul_comm, hx (N + 1 - j) (by omega)]
        exact ⟨rfl, rfl⟩
      rw [htail1, htail0, add_zero, add_zero,
        show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
        show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega]
      have hsum_exp :
          (∑ q ∈ Finset.Ico (k + 2) j,
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁ j q *
              (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 δ₁) ℓ
                (k : ℤ) ((q : ℤ) - 1))) =
          (∑ q ∈ Finset.Ico (k + 2) j,
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 j q *
              (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
                (k : ℤ) ((q : ℤ) - 1))) +
          (∑ q ∈ Finset.Ico (k + 2) j,
            (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
              pdhFirstOrderU N k (q - 1)) * δ₁ +
          ℓ * (∑ q ∈ Finset.Ico (k + 2) j,
            (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
              pdhQuadV N k (q - 1)) * δ₁ ^ 2 := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨hc1, hc0⟩ := hcoeff_q q hq
        rw [Finset.mem_Ico] at hq
        have hqm : ((q : ℤ) - 1) = ((q - 1 : ℕ) : ℤ) := by omega
        rw [hqm, ih (by omega) (by omega), ← mul_assoc, ← mul_assoc, hc1, hc0]
        ring
      have hqv : pdhQuadV N (k + 1) j =
          (∑ q ∈ Finset.Ico (k + 2) j,
            (halpernScaledSeq (N + 1 - q) - halpernScaledSeq (N - q)) *
              pdhQuadV N k (q - 1)) +
          halpernScaledSeq (N + 1 - j) * pdhQuadV N k (j - 1) := by
        rw [show k + 1 = (k - 1) + 2 by omega, pdhQuadV_succ_succ,
          show k - 1 + 1 = k by omega, show k - 1 + 3 = k + 2 by omega]
      rw [hsum_exp, ← mul_assoc, ← mul_assoc, hcoeff_last.1, hcoeff_last.2,
        ih (by omega) (by omega), pdhFirstOrderU_rec (by omega) hij hjN, hqv,
        Nat.add_sub_cancel]
      ring

/-- Unclipped-regime strict improvement bound (`main.tex:1286`): for `N ≥ 2`, `5/8 < ℓ ≤ 1`, and
`m^N(ℓ) < 1`, Perturbed Dual-Halpern with `δ₂ = pdhDelta2 ℓ N` and `δ₁ = pdhDelta1 ℓ N` satisfies
`R_N(δ₂, δ₁) ≤ R_N^H - ℓ (δ₂^2 / 3 + δ₁^2)`. -/
theorem mannResidualBound_pdhMannCoeffs_le {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ₁ : ℓ ≤ 1) (hNlt : minimaxHalpernSeq ℓ N < 1) :
    mannResidualBound N
        (pdhMannCoeffs N (minimaxHalpernSeq ℓ) (pdhDelta2 ℓ N) (pdhDelta1 ℓ N)) ℓ ≤
      mannResidualBound N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ -
        ℓ * (pdhDelta2 ℓ N ^ 2 / 3 + pdhDelta1 ℓ N ^ 2) := by
  have hℓ₀ : 0 < ℓ := by linarith
  have hKN : minimaxHalpernHorizon ℓ N = N := by
    rw [minimaxHalpernHorizon_def, min_eq_right]
    · exact ENat.toNat_natCast N
    · rw [minimaxHalpernStop_def]
      refine le_sInf fun n ⟨k, hk1, hn, hkseq⟩ ↦ ?_
      subst hn
      by_contra hlt
      have hle : k + 1 ≤ N := by
        have : k < N := by exact_mod_cast not_le.mp hlt
        omega
      exact hNlt.ne (minimaxHalpernSeq_eq_one_of_ge hℓ₀ hkseq hle)
  have hδ₂_0 : 0 ≤ pdhDelta2 ℓ N := (pdhDelta2_pos hℓ hN).le
  have hδ₂_1 : pdhDelta2 ℓ N ≤ 1 - minimaxHalpernSeq ℓ N := by
    have h := pdhDelta2_le_sub hℓ hN; rwa [hKN] at h
  have hδ₁_0 : 0 ≤ pdhDelta1 ℓ N := (pdhDelta1_pos hℓ hN).le
  have hδ₁_1 : pdhDelta1 ℓ N < minimaxHalpernSeq ℓ 1 := pdhDelta1_lt_minimaxHalpernSeq_one hℓ hN
  have hm := isMannCoeffs_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hNlt hδ₂_0 hδ₂_1 hδ₁_0 hδ₁_1
  have hmono := isMonotoneMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl) hδ₂_0 hδ₁_0 hδ₁_1
  have hsim := isSimpleOTMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hNlt hδ₂_0 hδ₂_1 hδ₁_0 hδ₁_1
  have hm0 := isMannCoeffs_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hNlt le_rfl (sub_nonneg.mpr hNlt.le) hδ₁_0 hδ₁_1
  have hmono0 := isMonotoneMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl) le_rfl hδ₁_0 hδ₁_1
  have hsim0 := isSimpleOTMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hNlt le_rfl (sub_nonneg.mpr hNlt.le) hδ₁_0 hδ₁_1
  have hmaster := mannResidualBound_pdhMannCoeffs_sub_delta2_zero hN hℓ₀ hℓ₁
    hm hmono hsim hm0 hmono0 hsim0
  have hd_last := mannOTDist_pdhMannCoeffs_delta2_zero hN hℓ hℓ₁ hNlt hδ₁_0 hδ₁_1
    (by omega : N - 1 < N) le_rfl
  rw [show ((N - 1 : ℕ) : ℤ) = ((N : ℤ) - 1) by omega] at hd_last
  have hstep0 := mannOTDist_pdhMannCoeffs_zero_zero_step hN hℓ hℓ₁ hNlt (by omega : N - 1 < N)
  rw [show N - (N - 1) = 1 by omega, show N - 1 + 1 = N by omega,
    show ((N - 1 : ℕ) : ℤ) = ((N : ℤ) - 1) by omega] at hstep0
  have hpow : ℓ * (ℓ ^ (N - 1) * ∏ r ∈ Finset.Icc 1 N, minimaxHalpernSeq ℓ r) =
      ℓ ^ N * ∏ r ∈ Finset.Icc 1 N, minimaxHalpernSeq ℓ r := by
    rw [← mul_assoc, ← pow_succ', show N - 1 + 1 = N by omega]
  have hu_last : pdhFirstOrderU N (N - 1) N =
      halpernScaledProd (N - 2) * (1 - halpernScaledSeq (N - 1) - halpernScaledSeq N) := by
    rw [pdhFirstOrderU_def, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega), show N - (N - 1) = 1 by omega, halpernScaledProd_def]
  have hR0_exp :
      mannResidualBound N (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N)) ℓ =
      mannResidualBound N (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ -
        halpernLinCoeff N * pdhDelta1 ℓ N +
        ℓ * (∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) * pdhQuadV N i N) *
          pdhDelta1 ℓ N ^ 2 := by
    have hN_eq : N = (N - 1) + 1 := by omega
    rw [mannResidualBound_def, mannResidualBound_def,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have h0_eq :
        pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N 0 *
          (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N)) ℓ
            (((0 : ℕ) : ℤ) - 1) (N : ℤ)) =
        pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N 0 *
          (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
            (((0 : ℕ) : ℤ) - 1) (N : ℤ)) := by
      have hN0 : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N 0 =
          1 - minimaxHalpernSeq ℓ N := by
        rw [pdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
      have hN0' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N 0 =
          1 - minimaxHalpernSeq ℓ N := by
        rw [pdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
      rw [hN0, hN0', show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
        mannOTDist_neg_one_nat, mannOTDist_neg_one_nat]
    have h1_eq :
        pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N 1 *
          (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N)) ℓ
            (((1 : ℕ) : ℤ) - 1) (N : ℤ)) =
        pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N 1 *
          (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
            (((1 : ℕ) : ℤ) - 1) (N : ℤ)) := by
      have hN1 : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N 1 =
          pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N 1 := by
        rw [pdhMannCoeffs_def, pdhMannCoeffs_def]
        split_ifs <;> first | exfalso; omega | rfl
      have hd0 : mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N)) ℓ
          (((1 : ℕ) : ℤ) - 1) (N : ℤ) =
          mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
            (((1 : ℕ) : ℤ) - 1) (N : ℤ) := by
        have h10 : (((1 : ℕ) : ℤ) - 1) = ((0 : ℕ) : ℤ) := rfl
        rw [h10, mannOTDist_pdhMannCoeffs_delta2_zero hN hℓ hℓ₁ hNlt hδ₁_0 hδ₁_1
          (by omega : 0 < N) le_rfl]
        have hu0 : pdhFirstOrderU N 0 N = 0 := by
          have hN1 : N ≠ 1 := by omega
          rw [pdhFirstOrderU_def]
          simp only [hN1, ↓reduceIte]
        have hv0 : pdhQuadV N 0 N = 0 := rfl
        rw [hu0, hv0]; ring
      rw [hN1, hd0]
    have hshift :
        (∑ k ∈ Finset.range (N - 1),
          pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N (k + 1 + 1) *
            (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N)) ℓ
              (((k + 1 + 1 : ℕ) : ℤ) - 1) (N : ℤ))) =
        ∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) *
            mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N)) ℓ
              (i : ℤ) (N : ℤ) := by
      have hico : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hico, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.add_comm 1 k]
      have hc : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N (k + 1 + 1) * ℓ =
          halpernScaledSeq (N - (k + 1)) - halpernScaledSeq (N - (k + 1) - 1) := by
        rcases lt_or_eq_of_le (show k + 1 ≤ N - 1 by omega) with hilt | heq
        · have hc' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N (k + 1 + 1) =
              minimaxHalpernSeq ℓ (N - (k + 1)) - minimaxHalpernSeq ℓ (N - (k + 1) - 1) := by
            rw [pdhMannCoeffs_last_row_val hN]
            split_ifs <;> first | exfalso; omega |
              rw [show N + 1 - (k + 1 + 1) = N - (k + 1) by omega,
                show N - (k + 1 + 1) = N - (k + 1) - 1 by omega]
          rw [hc', sub_mul, mul_comm _ ℓ, mul_comm _ ℓ,
            mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt (by omega),
            mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt (by omega)]
        · have hc' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N) N (k + 1 + 1) =
              minimaxHalpernSeq ℓ 1 := by
            rw [pdhMannCoeffs_last_row_val hN]
            split_ifs <;> first | exfalso; omega | ring
          rw [hc', show N - (k + 1) = 1 by omega, show (1 : ℕ) - 1 = 0 by omega,
            halpernScaledSeq_zero, sub_zero, mul_comm,
            mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt (by omega)]
      rw [show (((k + 1 + 1 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega, ← mul_assoc, hc]
    have hshift0 :
        (∑ k ∈ Finset.range (N - 1),
          pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N (k + 1 + 1) *
            (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
              (((k + 1 + 1 : ℕ) : ℤ) - 1) (N : ℤ))) =
        ∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) *
            mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ (i : ℤ) (N : ℤ) := by
      have hico : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hico, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.add_comm 1 k]
      have hc : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N (k + 1 + 1) * ℓ =
          halpernScaledSeq (N - (k + 1)) - halpernScaledSeq (N - (k + 1) - 1) := by
        rcases lt_or_eq_of_le (show k + 1 ≤ N - 1 by omega) with hilt | heq
        · have hc' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N (k + 1 + 1) =
              minimaxHalpernSeq ℓ (N - (k + 1)) - minimaxHalpernSeq ℓ (N - (k + 1) - 1) := by
            rw [pdhMannCoeffs_last_row_val hN]
            split_ifs <;> first | exfalso; omega |
              rw [show N + 1 - (k + 1 + 1) = N - (k + 1) by omega,
                show N - (k + 1 + 1) = N - (k + 1) - 1 by omega]
          rw [hc', sub_mul, mul_comm _ ℓ, mul_comm _ ℓ,
            mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt (by omega),
            mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt (by omega)]
        · have hc' : pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 N (k + 1 + 1) =
              minimaxHalpernSeq ℓ 1 := by
            rw [pdhMannCoeffs_last_row_val hN]
            split_ifs <;> first | exfalso; omega | ring
          rw [hc', show N - (k + 1) = 1 by omega, show (1 : ℕ) - 1 = 0 by omega,
            halpernScaledSeq_zero, sub_zero, mul_comm,
            mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt (by omega)]
      rw [show (((k + 1 + 1 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega, ← mul_assoc, hc]
    have hlin_bij :
        (∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) * pdhFirstOrderU N i N) =
        -halpernLinCoeff N := by
      rw [halpernLinCoeff_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun i _ ↦ N - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro t ht; rw [Finset.mem_Icc] at ht
        exact ⟨N - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [pdhFirstOrderU_def, ite_eq_right_iff.mpr (by omega)]
        rcases lt_or_eq_of_le hi.2 with hilt | rfl
        · rw [ite_eq_right_iff.mpr (by omega)]
          ring
        · rw [ite_eq_left_iff.mpr (by omega),
            show N - (N - 1) - 1 = 0 by omega, halpernScaledSeq_zero]
          ring
    have hexp_sum :
        (∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) *
            mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 (pdhDelta1 ℓ N)) ℓ
              (i : ℤ) (N : ℤ)) =
        (∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) *
            mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ (i : ℤ) (N : ℤ)) +
        (∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) * pdhFirstOrderU N i N) *
          pdhDelta1 ℓ N +
        ℓ * (∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) * pdhQuadV N i N) *
          pdhDelta1 ℓ N ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [mannOTDist_pdhMannCoeffs_delta2_zero hN hℓ hℓ₁ hNlt hδ₁_0 hδ₁_1 (by omega) le_rfl]
      ring
    conv_lhs => arg 1; arg 1; rw [hN_eq]
    conv_rhs => arg 1; arg 1; arg 1; arg 1; rw [hN_eq]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', h0_eq, h1_eq, hshift, hshift0,
      hexp_sum, hlin_bij]
    ring
  have h00_eq :
      mannResidualBound N (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ =
      mannResidualBound N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ := by
    rw [mannResidualBound_congr (fun n hn i hi ↦ pdhMannCoeffs_zero_zero hN _ hn hi) ℓ,
      mannResidualBound_dualHalpernMannCoeffs
        (isMannCoeffs_halpernMannCoeffs_minimax hℓ₀ N)
        (isMonotoneMann_halpernMannCoeffs_minimax hℓ₀ N)
        (isSimpleOTMann_halpernMannCoeffs_minimax hℓ₀ N) hℓ₀ hℓ₁]
  set c := ℓ * pdhDelta2 ℓ N
  set bN := ∑ i ∈ Finset.Icc 1 (N - 1),
    (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) * pdhQuadV N i N
  have hbN_nn : 0 ≤ bN := Finset.sum_nonneg fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    exact mul_nonneg (sub_nonneg.mpr (strictMono_halpernScaledSeq.monotone (by omega)))
      (pdhQuadV_nonneg N (by omega) le_rfl)
  have hbN_le : bN ≤ halpernScaledSeq (N - 1) := by
    have h1 : bN ≤ ∑ i ∈ Finset.Icc 1 (N - 1),
        (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact mul_le_of_le_one_right
        (sub_nonneg.mpr (strictMono_halpernScaledSeq.monotone (by omega)))
        (pdhQuadV_le_one N (by omega) le_rfl)
    have h2 : ∑ i ∈ Finset.Icc 1 (N - 1),
        (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) =
        halpernScaledSeq (N - 1) := by
      have hbij : ∑ i ∈ Finset.Icc 1 (N - 1),
          (halpernScaledSeq (N - i) - halpernScaledSeq (N - i - 1)) =
          ∑ k ∈ Finset.range (N - 1), (halpernScaledSeq (k + 1) - halpernScaledSeq k) := by
        refine Finset.sum_bij (fun i _ ↦ N - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨N - 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; rw [Finset.mem_Icc] at hi
          rw [show N - 1 - i + 1 = N - i by omega, show N - 1 - i = N - i - 1 by omega]
      rw [hbij, Finset.sum_range_sub halpernScaledSeq (N - 1), halpernScaledSeq_zero, sub_zero]
    linarith
  have hv_last_nn : 0 ≤ pdhQuadV N (N - 1) N := pdhQuadV_nonneg N (by omega) le_rfl
  have hv_last_le : pdhQuadV N (N - 1) N ≤ 1 := pdhQuadV_le_one N (by omega) le_rfl
  have hc_nn : 0 ≤ c := mul_nonneg hℓ₀.le hδ₂_0
  have hc_le : c ≤ 1 - halpernScaledSeq (N - 1) := by
    have h1 : c ≤ ℓ * (1 - minimaxHalpernSeq ℓ N) := mul_le_mul_of_nonneg_left hδ₂_1 hℓ₀.le
    have hxN := mul_minimaxHalpernSeq_eq_halpernScaledSeq hℓ₀ hNlt le_rfl
    have hmono_x := strictMono_halpernScaledSeq.monotone (show N - 1 ≤ N by omega)
    linarith
  have hβ_le : bN + c * pdhQuadV N (N - 1) N ≤ 1 := by
    have hcv : c * pdhQuadV N (N - 1) N ≤ c := mul_le_of_le_one_right hc_nn hv_last_le
    linarith
  have hα_extra : 0 ≤ (halpernScaledSeq (N - 1) + halpernScaledSeq N - 1) *
      halpernScaledProd (N - 2) * c := by
    have h1 := one_lt_halpernScaledSeq_add hN
    have h2 := halpernScaledProd_nonneg (N - 2)
    positivity
  have hquad1 := pdhDelta1_linCoeff_quad_ge hℓ hN
  have hquad2 := pdhDelta2_gain_quad_ge hℓ hℓ₁ hN
  rw [hKN] at hquad1 hquad2
  have hcomb :
      mannResidualBound N
        (pdhMannCoeffs N (minimaxHalpernSeq ℓ) (pdhDelta2 ℓ N) (pdhDelta1 ℓ N)) ℓ =
      (mannResidualBound N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ -
          halpernGain ℓ N * pdhDelta2 ℓ N + ℓ * pdhDelta2 ℓ N ^ 2) -
        (halpernLinCoeff N +
          (halpernScaledSeq (N - 1) + halpernScaledSeq N - 1) *
            halpernScaledProd (N - 2) * c) * pdhDelta1 ℓ N +
        ℓ * (bN + c * pdhQuadV N (N - 1) N) * pdhDelta1 ℓ N ^ 2 := by
    rw [hmaster, hR0_exp, h00_eq, hd_last, hstep0, halpernGain_def, hu_last]
    dsimp only [c, bN]
    linear_combination pdhDelta2 ℓ N * hpow
  have hsq1 : ℓ * (bN + c * pdhQuadV N (N - 1) N) * pdhDelta1 ℓ N ^ 2 ≤ ℓ * pdhDelta1 ℓ N ^ 2 := by
    have hpos : 0 ≤ ℓ * pdhDelta1 ℓ N ^ 2 := by positivity
    calc
      ℓ * (bN + c * pdhQuadV N (N - 1) N) * pdhDelta1 ℓ N ^ 2
      _ = (bN + c * pdhQuadV N (N - 1) N) * (ℓ * pdhDelta1 ℓ N ^ 2) := by ring
      _ ≤ 1 * (ℓ * pdhDelta1 ℓ N ^ 2) := mul_le_mul_of_nonneg_right hβ_le hpos
      _ = ℓ * pdhDelta1 ℓ N ^ 2 := one_mul _
  have hlin_sub :
      halpernLinCoeff N * pdhDelta1 ℓ N ≤
      (halpernLinCoeff N +
        (halpernScaledSeq (N - 1) + halpernScaledSeq N - 1) *
          halpernScaledProd (N - 2) * c) * pdhDelta1 ℓ N :=
    mul_le_mul_of_nonneg_right (by linarith) hδ₁_0
  linarith

/-! ### 3. Main Theorem 2 -/

private lemma minimaxHalpernHorizon_idem {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) {N : ℕ} (hN : 2 ≤ N) :
    minimaxHalpernHorizon ℓ (minimaxHalpernHorizon ℓ N) = minimaxHalpernHorizon ℓ N := by
  set K := minimaxHalpernHorizon ℓ N
  have hK2 : 2 ≤ K := two_le_minimaxHalpernHorizon hℓ hN
  have hKlt : minimaxHalpernSeq ℓ K < 1 := minimaxHalpernSeq_horizon_lt_one hℓ hN
  rw [minimaxHalpernHorizon_def, min_eq_right]
  · exact ENat.toNat_natCast K
  · rw [minimaxHalpernStop_def]
    refine le_sInf fun n ⟨k, hk1, hn, hkseq⟩ ↦ ?_
    subst hn
    by_contra hlt
    have hle : k + 1 ≤ K := by
      have : k < K := by exact_mod_cast not_le.mp hlt
      omega
    exact hKlt.ne (minimaxHalpernSeq_eq_one_of_ge (by linarith) hkseq hle)

private lemma isMannCoeffs_pdhPicardMannCoeffs_minimax_horizon {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) :
    IsMannCoeffs N
      (pdhPicardMannCoeffs N (minimaxHalpernHorizon ℓ N)
        (minimaxHalpernSeq ℓ) (pdhDelta2 ℓ N) (pdhDelta1 ℓ N)) := by
  have hℓ₀ : 0 < ℓ := by linarith
  set K := minimaxHalpernHorizon ℓ N
  have hK2 : 2 ≤ K := two_le_minimaxHalpernHorizon hℓ hN
  have hKN : K ≤ N := minimaxHalpernHorizon_le ℓ N
  have hKlt : minimaxHalpernSeq ℓ K < 1 := minimaxHalpernSeq_horizon_lt_one hℓ hN
  exact isMannCoeffs_pdhPicardMannCoeffs hKN
    (isMannCoeffs_pdhMannCoeffs hK2 (monotone_minimaxHalpernSeq hℓ₀)
      (minimaxHalpernSeq_pos hℓ₀ le_rfl) hKlt (pdhDelta2_pos hℓ hN).le
      (pdhDelta2_le_sub hℓ hN) (pdhDelta1_pos hℓ hN).le (pdhDelta1_lt_minimaxHalpernSeq_one hℓ hN))

/-- Theorem 2: for `N ≥ 2` and `5/8 < ℓ ≤ 1`, running
Perturbed Dual-Halpern iteration for `N_*` iterations followed by `N - N_*` Picard iterations
strictly improves upon the minimax-optimal Halpern residual bound:
`R_N ≤ R_N^H - ℓ ^ (N - N_* + 1) * (δ₂^2 / 3 + δ₁^2)`. -/
theorem mannResidualBound_pdhPicardMannCoeffs_le {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    mannResidualBound N
        (pdhPicardMannCoeffs N (minimaxHalpernHorizon ℓ N)
          (minimaxHalpernSeq ℓ) (pdhDelta2 ℓ N) (pdhDelta1 ℓ N)) ℓ ≤
      mannResidualBound N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ -
        ℓ ^ (N - minimaxHalpernHorizon ℓ N + 1) *
          (pdhDelta2 ℓ N ^ 2 / 3 + pdhDelta1 ℓ N ^ 2) := by
  have hℓ₀ : 0 < ℓ := by linarith
  set K := minimaxHalpernHorizon ℓ N
  have hK2 : 2 ≤ K := two_le_minimaxHalpernHorizon hℓ hN
  have hKN : K ≤ N := minimaxHalpernHorizon_le ℓ N
  have hKlt : minimaxHalpernSeq ℓ K < 1 := minimaxHalpernSeq_horizon_lt_one hℓ hN
  have hKidem : minimaxHalpernHorizon ℓ K = K := minimaxHalpernHorizon_idem hℓ hN
  have hd2_eq : pdhDelta2 ℓ K = pdhDelta2 ℓ N := by
    rw [pdhDelta2_def, pdhDelta2_def, hKidem]
  have hd1_eq : pdhDelta1 ℓ K = pdhDelta1 ℓ N := by
    rw [pdhDelta1_def, pdhDelta1_def, hKidem]
  have hmK := isMannCoeffs_pdhMannCoeffs hK2 (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hKlt (pdhDelta2_pos hℓ hN).le
    (pdhDelta2_le_sub hℓ hN) (pdhDelta1_pos hℓ hN).le (pdhDelta1_lt_minimaxHalpernSeq_one hℓ hN)
  rw [mannResidualBound_pdhPicardMannCoeffs_eq hKN _ _ _ ℓ hmK,
    mannResidualBound_minimaxHalpern_eq_horizon hℓ N]
  have hK_bound := mannResidualBound_pdhMannCoeffs_le hK2 hℓ hℓ₁ hKlt
  rw [hd2_eq, hd1_eq] at hK_bound
  have hmul := mul_le_mul_of_nonneg_left hK_bound (pow_nonneg hℓ₀.le (N - K))
  have hpow : ℓ ^ (N - K) * (ℓ * (pdhDelta2 ℓ N ^ 2 / 3 + pdhDelta1 ℓ N ^ 2)) =
      ℓ ^ (N - K + 1) * (pdhDelta2 ℓ N ^ 2 / 3 + pdhDelta1 ℓ N ^ 2) := by
    rw [← mul_assoc, ← pow_succ]
  linarith

/-- Theorem 2 (`\label{thm:perturbed-dual-halpern}`, universal worst-case residual over normed
spaces): `R(PDH + Picard, ℓ) ≤ R(Halpern, ℓ) - ℓ ^ (N - N_* + 1) * (δ₂^2 / 3 + δ₁^2)`. -/
theorem worstCaseMannResidual_pdhPicardMannCoeffs_le.{u} {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidual.{u} N
        (pdhPicardMannCoeffs N (minimaxHalpernHorizon ℓ N)
          (minimaxHalpernSeq ℓ) (pdhDelta2 ℓ N) (pdhDelta1 ℓ N)) ℓ ≤
      worstCaseMannResidual.{u} N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ -
        ℓ ^ (N - minimaxHalpernHorizon ℓ N + 1) *
          (pdhDelta2 ℓ N ^ 2 / 3 + pdhDelta1 ℓ N ^ 2) := by
  have hℓ₀ : 0 < ℓ := by linarith
  rw [worstCaseMannResidual_eq_mannResidualBound.{u}
        (isMannCoeffs_pdhPicardMannCoeffs_minimax_horizon hN hℓ) hℓ₀ hℓ₁,
    worstCaseMannResidual_eq_mannResidualBound.{u}
        (isMannCoeffs_halpernMannCoeffs_minimax hℓ₀ N) hℓ₀ hℓ₁]
  exact mannResidualBound_pdhPicardMannCoeffs_le hN hℓ hℓ₁

/-- Theorem 2 (`\label{thm:perturbed-dual-halpern}`, domain-subtype self-map formulation over
nonempty convex sets `B ⊆ X`). -/
theorem worstCaseMannResidualSubtype_pdhPicardMannCoeffs_le.{u} {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidualSubtype.{u} N
        (pdhPicardMannCoeffs N (minimaxHalpernHorizon ℓ N)
          (minimaxHalpernSeq ℓ) (pdhDelta2 ℓ N) (pdhDelta1 ℓ N)) ℓ ≤
      worstCaseMannResidualSubtype.{u} N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ -
        ℓ ^ (N - minimaxHalpernHorizon ℓ N + 1) *
          (pdhDelta2 ℓ N ^ 2 / 3 + pdhDelta1 ℓ N ^ 2) := by
  have hℓ₀ : 0 < ℓ := by linarith
  rw [worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u}
        (isMannCoeffs_pdhPicardMannCoeffs_minimax_horizon hN hℓ),
    worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u}
        (isMannCoeffs_halpernMannCoeffs_minimax hℓ₀ N)]
  exact worstCaseMannResidual_pdhPicardMannCoeffs_le.{u} hN hℓ hℓ₁

/-! ### 4. Dual Perturbed Dual-Halpern iteration and Corollary 3 (`main.tex:1300-1311`) -/

/-- Dual Perturbed Dual-Halpern Mann coefficient array (`main.tex:1302-1306`) at horizon `N ≥ 2`:
`m^0_0 = 1`, `m^n_0 = 1 - α_n - δ₂`, `m^n_1` carries `+ δ₂` (and `+ δ₁` when `n = N = 2`),
`m^N_{N-1}` carries `+ δ₁` when `N ≥ 3`, and `m^n_n = α_n - (if n = N then δ₁ else 0)`. -/
@[expose] def dualPdhMannCoeffs (N : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (n i : ℕ) : ℝ :=
  if n = 0 then if i = 0 then 1 else 0
  else if i = 0 then 1 - α n - δ₂
  else
    (if i = 1 then δ₂ else 0) +
    (if n = N ∧ i = N - 1 then δ₁ else 0) +
    (if i = n then α n - (if n = N then δ₁ else 0) else 0)

/-- Unfolding formula for `dualPdhMannCoeffs`. -/
theorem dualPdhMannCoeffs_def (N : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (n i : ℕ) :
    dualPdhMannCoeffs N α δ₂ δ₁ n i =
      if n = 0 then if i = 0 then 1 else 0
      else if i = 0 then 1 - α n - δ₂
      else
        (if i = 1 then δ₂ else 0) +
        (if n = N ∧ i = N - 1 then δ₁ else 0) +
        (if i = n then α n - (if n = N then δ₁ else 0) else 0) := rfl

/-- M-dual of `pdhMannCoeffs N α δ₂ δ₁` coincides with `dualPdhMannCoeffs N α δ₂ δ₁` on
`0 ≤ i ≤ n ≤ N` for `N ≥ 2`. -/
theorem mDualCoeff_pdhMannCoeffs {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ} {δ₂ δ₁ : ℝ}
    (hm : IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁)) {i n : ℕ} (hin : i ≤ n) (hn : n ≤ N) :
    mDualCoeff N (pdhMannCoeffs N α δ₂ δ₁) n i = dualPdhMannCoeffs N α δ₂ δ₁ n i := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hin
    rw [mDualCoeff_zero_eq_sum hm (Nat.zero_le N), Nat.sub_zero, hm.sum_eq_one le_rfl,
      dualPdhMannCoeffs_def]
    simp
  · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [mDualCoeff_zero_eq_sum hm hn, dualPdhMannCoeffs_def]
      simp only [hn1.ne', ↓reduceIte]
      have htot := hm.sum_eq_one le_rfl
      rw [← Finset.sum_range_add_sum_Ico (pdhMannCoeffs N α δ₂ δ₁ N)
        (by omega : N - n + 1 ≤ N + 1), Finset.sum_range_succ,
        Finset.sum_Ico_succ_top (by omega : N - n + 1 ≤ N)] at htot
      have hNN : pdhMannCoeffs N α δ₂ δ₁ N N = α 1 + δ₂ := by
        rw [pdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
      have hrest : ∑ k ∈ Finset.Ico (N - n + 1) N, pdhMannCoeffs N α δ₂ δ₁ N k =
          α n - α 1 := by
        have hcongr : ∑ k ∈ Finset.Ico (N - n + 1) N, pdhMannCoeffs N α δ₂ δ₁ N k =
            ∑ k ∈ Finset.Ico (N - n + 1) N, (α (N + 1 - k) - α (N - k)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            rw [pdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
        have hbij : ∑ k ∈ Finset.Ico (N - n + 1) N, (α (N + 1 - k) - α (N - k)) =
            ∑ r ∈ Finset.range (n - 1), (α (r + 2) - α (r + 1)) := by
          refine Finset.sum_bij (fun k _ ↦ N - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro r hr; rw [Finset.mem_range] at hr
            exact ⟨N - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Ico] at hk
            rw [show N - 1 - k + 2 = N + 1 - k by omega, show N - 1 - k + 1 = N - k by omega]
        rw [hcongr, hbij, Finset.sum_range_sub (fun r ↦ α (r + 1)) (n - 1),
          show n - 1 + 1 = n by omega, Nat.zero_add]
      rw [hNN, hrest] at htot
      rw [Finset.sum_range_succ]
      linarith
    · have hcond : 1 ≤ i ∧ i ≤ n ∧ n ≤ N := ⟨hi1, hin, hn⟩
      rw [mDualCoeff_def, dualPdhMannCoeffs_def]
      simp only [hcond, and_self, hi1.ne', hn1.ne', ↓reduceIte]
      rcases lt_or_eq_of_le hin with hlt | rfl
      · obtain ⟨m1, hm1⟩ : ∃ m1, n - i = m1 + 1 := ⟨n - i - 1, by omega⟩
        rw [hm1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcancel :
            ∑ k ∈ Finset.range m1, pdhMannCoeffs N α δ₂ δ₁ (N - i + 1) (N - n + 1 + k) =
              ∑ k ∈ Finset.range m1, pdhMannCoeffs N α δ₂ δ₁ (N - i) (N - n + 1 + k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' := Finset.mem_range.mp hk
          have hiN : i + (N - i) = N := Nat.add_sub_of_le (by omega)
          have hnN : n + (N - n) = N := Nat.add_sub_of_le hn
          have hin_sub : i + (n - i) = n := Nat.add_sub_of_le hin
          have hrow2 : 2 ≤ N - i := by omega
          have hrowN : N - i < N := by omega
          have hcol_lt : N - n + 1 + k < N - i := by
            rw [← Nat.sub_add_sub_cancel hn hin]; omega
          rw [pdhMannCoeffs_subdiag_val (by omega) (by omega) (by omega)
              (Nat.lt_succ_of_lt hcol_lt),
            pdhMannCoeffs_subdiag_val hrow2 hrowN.le (by omega) hcol_lt]
        rw [hcancel, show N - n + 1 + (m1 + 1) = N - i + 1 by omega,
          show N - n + 1 + m1 = N - i by omega]
        have hdiag_top : pdhMannCoeffs N α δ₂ δ₁ (N - i + 1) (N - i + 1) =
            α i + if i = 1 then δ₂ else 0 := by
          rcases (Nat.succ_le_of_lt hi1).eq_or_lt with h1 | hi2
          · subst h1
            rw [show N - 1 + 1 = N by omega, pdhMannCoeffs_last_row_val hN]
            simp only [show N ≠ 0 by omega, lt_irrefl N, ↓reduceIte]
          · rw [pdhMannCoeffs_mid_row_val (by omega) (by omega)]
            simp only [show N - i + 1 ≠ 0 by omega, lt_irrefl (N - i + 1), ↓reduceIte,
              show N + 1 - (N - i + 1) = i by omega, show i ≠ 1 by omega, add_zero]
        have hsubdiag : pdhMannCoeffs N α δ₂ δ₁ (N - i + 1) (N - i) = α (i + 1) - α i := by
          rcases (Nat.succ_le_of_lt hi1).eq_or_lt with h1 | hi2
          · subst h1
            rw [show N - 1 + 1 = N by omega, pdhMannCoeffs_last_row_val hN]
            simp only [show N - 1 ≠ 0 by omega, show N - 1 < N by omega, ↓reduceIte,
              show N + 1 - (N - 1) = 2 by omega, show N - (N - 1) = 1 by omega]
          · rw [pdhMannCoeffs_mid_row_val (by omega) (by omega)]
            simp only [show N - i ≠ 0 by omega, show N - i < N - i + 1 by omega, ↓reduceIte,
              show N + 1 - (N - i) = i + 1 by omega, show N - (N - i) = i by omega]
        have hdiag_bot : pdhMannCoeffs N α δ₂ δ₁ (N - i) (N - i) =
            α (i + 1) - if i = N - 1 then δ₁ else 0 := by
          by_cases hiN1 : i = N - 1
          · subst hiN1
            rw [show N - (N - 1) = 1 by omega, pdhMannCoeffs_one_row_val]
            simp only [Nat.one_ne_zero, ↓reduceIte, show N - 1 + 1 = N by omega]
          · rw [pdhMannCoeffs_mid_row_val (by omega) (by omega)]
            simp only [show N - i ≠ 0 by omega, lt_irrefl (N - i), ↓reduceIte,
              show N + 1 - (N - i) = i + 1 by omega, hiN1, sub_zero]
        rw [hdiag_top, hsubdiag, hdiag_bot]
        simp only [hlt.ne, ↓reduceIte]
        by_cases hlast : n = N ∧ i = N - 1
        · simp only [hlast, true_and, ↓reduceIte]; ring
        · have hiN1 : i ≠ N - 1 := fun h ↦ hlast ⟨by omega, h⟩
          simp only [hiN1, and_false, ↓reduceIte]; ring
      · simp only [Nat.sub_self, Nat.zero_add, Finset.sum_range_one, Finset.range_zero,
          Finset.sum_empty, sub_zero, Nat.add_zero, ↓reduceIte]
        rcases (Nat.succ_le_of_lt hi1).eq_or_lt with h1 | hi2
        · subst h1
          simp only [show N - 1 + 1 = N by omega, show (1 : ℕ) ≠ N by omega,
            false_and, ↓reduceIte]
          rw [pdhMannCoeffs_last_row_val hN]
          simp only [show N ≠ 0 by omega, lt_irrefl N, ↓reduceIte]; ring
        · simp only [hi2.ne', ↓reduceIte]
          rcases lt_or_eq_of_le hn with hilt | hin_eq
          · simp only [hilt.ne, false_and, ↓reduceIte, zero_add, sub_zero]
            rw [pdhMannCoeffs_mid_row_val (by omega) (by omega)]
            simp only [show N - i + 1 ≠ 0 by omega, lt_irrefl (N - i + 1), ↓reduceIte,
              show N + 1 - (N - i + 1) = i by omega]
          · subst hin_eq
            simp only [show i ≠ i - 1 by omega, and_false, ↓reduceIte,
              show i - i + 1 = 1 by omega]
            rw [pdhMannCoeffs_one_row_val]
            simp only [Nat.one_ne_zero, ↓reduceIte]; ring

/-- First step of Dual Perturbed Dual-Halpern iteration (`main.tex:1303`):
`x^1 = (1 - α_1 - δ₂) • x^0 + (α_1 + δ₂) • T x^0`. -/
theorem mannIter_dualPdhMannCoeffs_one {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) {N : ℕ} (hN : 2 ≤ N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    mannIter T (dualPdhMannCoeffs N α δ₂ δ₁) x₀ 1 =
      (1 - α 1 - δ₂) • x₀ + (α 1 + δ₂) • T x₀ := by
  have hm0 : dualPdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [dualPdhMannCoeffs_def]
  have h10 : dualPdhMannCoeffs N α δ₂ δ₁ 1 0 = 1 - α 1 - δ₂ := by
    rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
  have h11 : dualPdhMannCoeffs N α δ₂ δ₁ 1 1 = α 1 + δ₂ := by
    rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
  rw [mannIter_eq_sum T hm0 x₀ 1, Finset.sum_range_succ, Finset.sum_range_one,
    mannStepEval_zero, mannStepEval_succ, mannIter_zero, h10, h11]

/-- Intermediate steps `2 ≤ n ≤ N - 1` of Dual Perturbed Dual-Halpern iteration (`main.tex:1304`):
`x^n = (1 - α_n - δ₂) • x^0 + δ₂ • T x^0 + α_n • T x^{n-1}`. -/
theorem mannIter_dualPdhMannCoeffs_mid {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) {N n : ℕ} (hn2 : 2 ≤ n) (hnN : n < N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    mannIter T (dualPdhMannCoeffs N α δ₂ δ₁) x₀ n =
      (1 - α n - δ₂) • x₀ + δ₂ • T x₀ +
        α n • T (mannIter T (dualPdhMannCoeffs N α δ₂ δ₁) x₀ (n - 1)) := by
  have hm0 : dualPdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [dualPdhMannCoeffs_def]
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  rw [mannIter_eq_sum T hm0 x₀ (d + 2), Finset.sum_range_succ', mannStepEval_zero,
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [mannStepEval_succ, mannIter_zero]
  have h0 : dualPdhMannCoeffs N α δ₂ δ₁ (d + 2) 0 = 1 - α (d + 2) - δ₂ := by
    rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
  have h1 : dualPdhMannCoeffs N α δ₂ δ₁ (d + 2) 1 = δ₂ := by
    rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
  have htop : dualPdhMannCoeffs N α δ₂ δ₁ (d + 2) (d + 2) = α (d + 2) := by
    rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
  have hmid : ∑ k ∈ Finset.range d,
      dualPdhMannCoeffs N α δ₂ δ₁ (d + 2) (k + 2) •
        T (mannIter T (dualPdhMannCoeffs N α δ₂ δ₁) x₀ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hc : dualPdhMannCoeffs N α δ₂ δ₁ (d + 2) (k + 2) = 0 := by
        rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
      rw [hc, zero_smul]
  rw [h0, h1, htop, hmid, zero_add]
  ac_rfl

/-- Terminal step `n = N` of Dual Perturbed Dual-Halpern iteration (`main.tex:1305`, `N ≥ 2`):
`x^N = (1 - α_N - δ₂) • x^0 + δ₂ • T x^0 + δ₁ • T x^{N-2} + (α_N - δ₁) • T x^{N-1}`. -/
theorem mannIter_dualPdhMannCoeffs_last {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) {N : ℕ} (hN : 2 ≤ N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    mannIter T (dualPdhMannCoeffs N α δ₂ δ₁) x₀ N =
      (1 - α N - δ₂) • x₀ + δ₂ • T x₀ +
        δ₁ • T (mannIter T (dualPdhMannCoeffs N α δ₂ δ₁) x₀ (N - 2)) +
        (α N - δ₁) • T (mannIter T (dualPdhMannCoeffs N α δ₂ δ₁) x₀ (N - 1)) := by
  have hm0 : dualPdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [dualPdhMannCoeffs_def]
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [mannIter_eq_sum T hm0 x₀ 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [mannStepEval_zero, mannStepEval_succ, mannIter_zero, Nat.sub_self]
    have h20 : dualPdhMannCoeffs 2 α δ₂ δ₁ 2 0 = 1 - α 2 - δ₂ := by
      rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
    have h21 : dualPdhMannCoeffs 2 α δ₂ δ₁ 2 1 = δ₂ + δ₁ := by
      rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
    have h22 : dualPdhMannCoeffs 2 α δ₂ δ₁ 2 2 = α 2 - δ₁ := by
      rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
    rw [h20, h21, h22, add_smul]
    abel
  · obtain ⟨d, rfl⟩ : ∃ d, N = d + 3 := ⟨N - 3, by omega⟩
    rw [mannIter_eq_sum T hm0 x₀ (d + 3), Finset.sum_range_succ', mannStepEval_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [mannStepEval_succ, mannIter_zero]
    have h0 : dualPdhMannCoeffs (d + 3) α δ₂ δ₁ (d + 3) 0 = 1 - α (d + 3) - δ₂ := by
      rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
    have h1 : dualPdhMannCoeffs (d + 3) α δ₂ δ₁ (d + 3) 1 = δ₂ := by
      rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
    have hpen : dualPdhMannCoeffs (d + 3) α δ₂ δ₁ (d + 3) (d + 2) = δ₁ := by
      rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
    have htop : dualPdhMannCoeffs (d + 3) α δ₂ δ₁ (d + 3) (d + 3) = α (d + 3) - δ₁ := by
      rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
    have hmid : ∑ k ∈ Finset.range d,
        dualPdhMannCoeffs (d + 3) α δ₂ δ₁ (d + 3) (k + 2) •
          T (mannIter T (dualPdhMannCoeffs (d + 3) α δ₂ δ₁) x₀ (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        have hc : dualPdhMannCoeffs (d + 3) α δ₂ δ₁ (d + 3) (k + 2) = 0 := by
          rw [dualPdhMannCoeffs_def]; split_ifs <;> first | exfalso; omega | ring
        rw [hc, zero_smul]
    rw [h0, h1, hpen, htop, hmid, zero_add]
    ac_rfl

private lemma isMannCoeffs_dualPdhMannCoeffs {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ} {δ₂ δ₁ : ℝ}
    (hm : IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁))
    (hmono : IsMonotoneMann N (pdhMannCoeffs N α δ₂ δ₁)) :
    IsMannCoeffs N (dualPdhMannCoeffs N α δ₂ δ₁) :=
  isMannCoeffs_iff.mpr ⟨fun n hn i hi ↦ by
    rw [← mDualCoeff_pdhMannCoeffs hN hm hi hn]
    exact (isMannCoeffs_mDualCoeff hm hmono).nonneg hn hi,
  fun n hn ↦ by
    rw [← (isMannCoeffs_mDualCoeff hm hmono).sum_eq_one hn]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (mDualCoeff_pdhMannCoeffs hN hm hi' hn).symm⟩

/-- Corollary 3 (`main.tex:1308-1311`): under `IsMonotoneMann` and `IsSimpleOTMann`, the
Perturbed Dual-Halpern iteration and Dual Perturbed Dual-Halpern iteration have the same
residual bound `R_N`. -/
theorem mannResidualBound_dualPdhMannCoeffs {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ} {δ₂ δ₁ ℓ : ℝ}
    (hm : IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁))
    (hmono : IsMonotoneMann N (pdhMannCoeffs N α δ₂ δ₁))
    (hsim : IsSimpleOTMann N (pdhMannCoeffs N α δ₂ δ₁)) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    mannResidualBound N (dualPdhMannCoeffs N α δ₂ δ₁) ℓ =
      mannResidualBound N (pdhMannCoeffs N α δ₂ δ₁) ℓ := by
  have heq : mannResidualBound N (dualPdhMannCoeffs N α δ₂ δ₁) ℓ =
      mannResidualBound N (mDualCoeff N (pdhMannCoeffs N α δ₂ δ₁)) ℓ :=
    mannResidualBound_congr (fun n hn i hi ↦ (mDualCoeff_pdhMannCoeffs hN hm hi hn).symm) ℓ
  rw [heq, mannResidualBound_mDualCoeff hm hmono hsim hℓ₀ hℓ₁]

/-- Corollary 3 (`main.tex:1308-1311`, universal worst-case residual formulation): Perturbed
Dual-Halpern and Dual Perturbed Dual-Halpern share the same worst-case normalized residual. -/
theorem worstCaseMannResidual_dualPdhMannCoeffs.{u} {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ}
    {δ₂ δ₁ ℓ : ℝ} (hm : IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁))
    (hmono : IsMonotoneMann N (pdhMannCoeffs N α δ₂ δ₁))
    (hsim : IsSimpleOTMann N (pdhMannCoeffs N α δ₂ δ₁)) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidual.{u} N (dualPdhMannCoeffs N α δ₂ δ₁) ℓ =
      worstCaseMannResidual.{u} N (pdhMannCoeffs N α δ₂ δ₁) ℓ := by
  rw [worstCaseMannResidual_eq_mannResidualBound.{u}
        (isMannCoeffs_dualPdhMannCoeffs hN hm hmono) hℓ₀ hℓ₁,
    worstCaseMannResidual_eq_mannResidualBound.{u} hm hℓ₀ hℓ₁,
    mannResidualBound_dualPdhMannCoeffs hN hm hmono hsim hℓ₀ hℓ₁]

/-- Corollary 3 (`main.tex:1308-1311`, domain-subtype self-map formulation over nonempty convex
subsets `B ⊆ X`). -/
theorem worstCaseMannResidualSubtype_dualPdhMannCoeffs.{u} {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ}
    {δ₂ δ₁ ℓ : ℝ} (hm : IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁))
    (hmono : IsMonotoneMann N (pdhMannCoeffs N α δ₂ δ₁))
    (hsim : IsSimpleOTMann N (pdhMannCoeffs N α δ₂ δ₁)) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidualSubtype.{u} N (dualPdhMannCoeffs N α δ₂ δ₁) ℓ =
      worstCaseMannResidualSubtype.{u} N (pdhMannCoeffs N α δ₂ δ₁) ℓ := by
  rw [worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u}
        (isMannCoeffs_dualPdhMannCoeffs hN hm hmono),
    worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u} hm,
    worstCaseMannResidual_dualPdhMannCoeffs.{u} hN hm hmono hsim hℓ₀ hℓ₁]

end Papers.arxiv_2609_08151
