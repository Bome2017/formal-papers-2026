module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2602_14241.LinearProgram

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dual-Slack Comparison Bounds for Sigma-Irregularity

Formalization of the dual-slack $F(i, j)$ comparison lemmas from Section 4 of Milan Bašić,
*On the maximum $\sigma$-irregularity of trees with given order and maximum degree*
(`main.tex`, `arXiv:2602.14241v1`).

All proofs avoid cross-file unfolding of `sigmaDualSlack`, `sigmaDualLambda`, and `sigmaDualMu`,
expanding them solely through `sigmaDualSlack_def`, `sigmaDualLambda_def`, and
`sigmaDualMu_def`.

## Main declarations

- **Strict Case 1 bound and repaired `1 ≤ j ≤ Δ` minimization**:
  `Papers.«arxiv-2602.14241».lem_optimal_pair_F_case1_strict_lt_Icc`,
  `Papers.«arxiv-2602.14241».optimal_pair_slack_case1_not_attained_below_delta`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_le_of_le_half_plus_three`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_two_le_of_half_plus_four_le`.
- **Domination of $F(\Delta, \Delta)$ by high and middle intermediate degrees**:
  `Papers.«arxiv-2602.14241».sigmaDualSlack_self_lt_mul_two`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_three_delta_le_delta`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_self_lt_pred_mul_delta`.
- **Small-degree block lower bound and small-pair inequalities**:
  `Papers.«arxiv-2602.14241».sigmaDualSlack_three_delta_le_of_le_half_plus_three`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_self_lt_one_two`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_self_lt_two_two`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Section 4:
- `\label{lem:optimal-pair-F}` (lines 792–913):
  `lem_optimal_pair_F_case1_strict_lt_Icc`, `optimal_pair_slack_case1_not_attained_below_delta`,
  `sigmaDualSlack_le_of_le_half_plus_three`, `sigmaDualSlack_two_le_of_half_plus_four_le`.
- `\label{lem:iF-i2-dominates-DD}` (`\label{eq:Dx-expanded}`, `\label{eq:D-Delta-1}`,
  lines 931–1015): `sigmaDualSlack_self_lt_mul_two`.
- `\label{lem:Delta-1FiDelta}` (`\label{eq:phi-min-at-3}`, lines 1019–1081):
  `sigmaDualSlack_three_delta_le_delta`, `sigmaDualSlack_self_lt_pred_mul_delta`.
- `\label{lem:Fpq-lower-by-F3D}` (`\label{eq:Fpq-lower-by-F3D}`, lines 1154–1223):
  `sigmaDualSlack_three_delta_le_of_le_half_plus_three`.
- Small-pair strict inequalities (lines 1344–1349):
  `sigmaDualSlack_self_lt_one_two`, `sigmaDualSlack_self_lt_two_two`.

## Mathematical notes

In `arXiv:2602.14241v1` (Section 4, `\label{lem:optimal-pair-F}`, lines 798–801), the first
bullet states that for $3 \le i \le \lfloor (\Delta + 3)/2 \rfloor$, the function
$j \mapsto F(i, j)$ on the domain $1 \le j \le \Delta - 1$ attains its minimum at $j = \Delta$.
However, $\Delta \notin \{1, \dots, \Delta - 1\}$, and in fact $F(i, \Delta) < F(i, j)$ holds
strictly for every $1 \le j \le \Delta - 1$ (`lem_optimal_pair_F_case1_strict_lt_Icc`, with the
concrete witness $\Delta = 4, i = 3$ in `optimal_pair_slack_case1_not_attained_below_delta`).
Similarly, the second bullet prints the domain $1 \le j \le \Delta - 1$ while its proof checks
$j = \Delta$ as well. Repaired on the intended domain $1 \le j \le \Delta$, both minimization
claims hold (`sigmaDualSlack_le_of_le_half_plus_three` and
`sigmaDualSlack_two_le_of_half_plus_four_le`).
-/

@[expose] public section

namespace Papers.arxiv_2602_14241

private lemma sigmaDualSlack_eq (Δ i j : ℕ) :
    sigmaDualSlack Δ i j =
      (4 * (Δ : ℝ) - 6) * ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) +
        ((Δ : ℝ) ^ 2 - 6 * (Δ : ℝ) + 3 + 6 / (Δ : ℝ)) -
        ((i : ℝ) - (j : ℝ)) ^ 2 := by
  rw [sigmaDualSlack_def, sigmaDualLambda_def, sigmaDualMu_def]

/-! ### 1. Minimum Location of `j ↦ F(i, j)` -/

private lemma sigmaDualSlack_delta_lt_of_lt {Δ i j : ℕ} (hΔ : 4 ≤ Δ)
    (hi3 : 3 ≤ i) (hit : i ≤ (Δ + 3) / 2) (hj1 : 1 ≤ j) (hjlt : j < Δ) :
    sigmaDualSlack Δ i Δ < sigmaDualSlack Δ i j := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have h2i : (2 * (i : ℝ)) ≤ (Δ : ℝ) + 3 := by
    have hnat : 2 * i ≤ Δ + 3 := by omega
    exact_mod_cast hnat
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjΔr : (j : ℝ) < (Δ : ℝ) := by exact_mod_cast hjlt
  have hΔ0 : (Δ : ℝ) ≠ 0 := by linarith
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : (j : ℝ) ≠ 0 := by linarith
  have hdiff :
      (j : ℝ) * (Δ : ℝ) * (sigmaDualSlack Δ i j - sigmaDualSlack Δ i Δ) =
        ((Δ : ℝ) - (j : ℝ)) *
          ((4 * (Δ : ℝ) - 6) -
            (j : ℝ) * (Δ : ℝ) * (2 * (i : ℝ) - (Δ : ℝ) - (j : ℝ))) := by
    rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
    field_simp
    ring
  have hj_quad : 0 ≤ ((j : ℝ) - 1) * ((j : ℝ) - 2) := by
    rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj2
    · norm_num
    · have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      nlinarith
  have hpoly : (j : ℝ) * (2 * (i : ℝ) - (Δ : ℝ) - (j : ℝ)) ≤ 2 := by
    have h1 : (j : ℝ) * (2 * (i : ℝ) - (Δ : ℝ) - (j : ℝ)) ≤ (j : ℝ) * (3 - (j : ℝ)) := by
      nlinarith
    nlinarith
  have hfac2 :
      0 < (4 * (Δ : ℝ) - 6) -
        (j : ℝ) * (Δ : ℝ) * (2 * (i : ℝ) - (Δ : ℝ) - (j : ℝ)) := by
    have hmul : (j : ℝ) * (Δ : ℝ) * (2 * (i : ℝ) - (Δ : ℝ) - (j : ℝ)) ≤ 2 * (Δ : ℝ) := by
      nlinarith
    linarith
  have hmul_pos : 0 < (j : ℝ) * (Δ : ℝ) * (sigmaDualSlack Δ i j - sigmaDualSlack Δ i Δ) := by
    rw [hdiff]
    exact mul_pos (by linarith) hfac2
  have hsub_pos : 0 < sigmaDualSlack Δ i j - sigmaDualSlack Δ i Δ :=
    pos_of_mul_pos_right hmul_pos (by positivity)
  linarith

/-- Strict discrepancy for the printed `1 ≤ j ≤ Δ - 1` domain in Case 1: for `4 ≤ Δ` and
`3 ≤ i ≤ (Δ + 3) / 2`, `F(i, Δ)` is strictly smaller than `F(i, j)` at every
`j ∈ Finset.Icc 1 (Δ - 1)`. -/
theorem lem_optimal_pair_F_case1_strict_lt_Icc {Δ i : ℕ} (hΔ : 4 ≤ Δ)
    (hi3 : 3 ≤ i) (hit : i ≤ (Δ + 3) / 2) :
    ∀ j ∈ Finset.Icc 1 (Δ - 1), sigmaDualSlack Δ i Δ < sigmaDualSlack Δ i j := by
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj_le⟩
  exact sigmaDualSlack_delta_lt_of_lt hΔ hi3 hit hj1 (by omega)

/-- Concrete witness at `Δ = 4, i = 3` showing that `Δ ∉ Finset.Icc 1 (Δ - 1)` and
`F(4, 3, 4) < F(4, 3, j)` for every `j ∈ Finset.Icc 1 3`. -/
theorem optimal_pair_slack_case1_not_attained_below_delta :
    4 ∉ Finset.Icc 1 3 ∧
      ∀ j ∈ Finset.Icc 1 3, sigmaDualSlack 4 3 4 < sigmaDualSlack 4 3 j := by
  refine ⟨by decide, ?_⟩
  exact lem_optimal_pair_F_case1_strict_lt_Icc (le_rfl) (by decide) (by decide)

/-- Repaired Case 1 of the optimal-pair slack lemma on `1 ≤ j ≤ Δ`: for `4 ≤ Δ` and
`3 ≤ i ≤ (Δ + 3) / 2`, the minimum of `j ↦ F(i, j)` over `1 ≤ j ≤ Δ` is attained at `j = Δ`. -/
theorem sigmaDualSlack_le_of_le_half_plus_three {Δ i j : ℕ} (hΔ : 4 ≤ Δ)
    (hi3 : 3 ≤ i) (hit : i ≤ (Δ + 3) / 2) (hj1 : 1 ≤ j) (hjΔ : j ≤ Δ) :
    sigmaDualSlack Δ i Δ ≤ sigmaDualSlack Δ i j := by
  rcases eq_or_lt_of_le hjΔ with rfl | hjlt
  · exact le_rfl
  · exact (sigmaDualSlack_delta_lt_of_lt hΔ hi3 hit hj1 hjlt).le

/-- Case 2 of the optimal-pair slack lemma on `1 ≤ j ≤ Δ`: for `4 ≤ Δ` and
`(Δ + 3) / 2 + 1 ≤ i ≤ Δ - 1`, the minimum of `j ↦ F(i, j)` over `1 ≤ j ≤ Δ` is attained at
`j = 2`. -/
theorem sigmaDualSlack_two_le_of_half_plus_four_le {Δ i j : ℕ} (hΔ : 4 ≤ Δ)
    (hit : (Δ + 3) / 2 + 1 ≤ i) (hiΔ : i ≤ Δ - 1) (hj1 : 1 ≤ j) (hjΔ : j ≤ Δ) :
    sigmaDualSlack Δ i 2 ≤ sigmaDualSlack Δ i j := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have h2i : (Δ : ℝ) + 4 ≤ 2 * (i : ℝ) := by
    have hnat : Δ + 4 ≤ 2 * i := by omega
    exact_mod_cast hnat
  have hiΔr : (i : ℝ) ≤ (Δ : ℝ) - 1 := by
    have hnat : i + 1 ≤ Δ := by omega
    have hcast : (i : ℝ) + 1 ≤ (Δ : ℝ) := by exact_mod_cast hnat
    linarith
  rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj3
  · have hdiff : sigmaDualSlack Δ i 1 - sigmaDualSlack Δ i 2 = 2 * ((Δ : ℝ) - (i : ℝ)) := by
      rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
      ring
    linarith
  · exact le_rfl
  · have hj3r : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
    have hjΔr : (j : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hjΔ
    have hj0 : (j : ℝ) ≠ 0 := by linarith
    let q : ℝ → ℝ := fun k ↦ 2 * k * (2 * (i : ℝ) - k - 2) - (4 * (Δ : ℝ) - 6)
    have hdiff :
        2 * (j : ℝ) * (sigmaDualSlack Δ i j - sigmaDualSlack Δ i 2) =
          ((j : ℝ) - 2) * q (j : ℝ) := by
      rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
      dsimp [q]
      field_simp
      ring
    have hconc :
        ((Δ : ℝ) - 3) * q (j : ℝ) =
          ((Δ : ℝ) - (j : ℝ)) * q 3 + ((j : ℝ) - 3) * q (Δ : ℝ) +
            2 * ((Δ : ℝ) - 3) * ((Δ : ℝ) - (j : ℝ)) * ((j : ℝ) - 3) := by
      dsimp [q]
      ring
    have hq3 : 0 ≤ q 3 := by
      dsimp [q]
      linarith
    have hqΔ : 0 < q (Δ : ℝ) := by
      dsimp [q]
      have hmul : 2 * (Δ : ℝ) ≤ (Δ : ℝ) * (2 * (i : ℝ) - (Δ : ℝ) - 2) := by
        nlinarith
      linarith
    have hrem_nn : 0 ≤ 2 * ((Δ : ℝ) - 3) * ((Δ : ℝ) - (j : ℝ)) * ((j : ℝ) - 3) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
        (by linarith)
    have hcomb_nn : 0 ≤ ((Δ : ℝ) - (j : ℝ)) * q 3 + ((j : ℝ) - 3) * q (Δ : ℝ) :=
      add_nonneg (mul_nonneg (by linarith) hq3) (mul_nonneg (by linarith) hqΔ.le)
    have hq_nn : 0 ≤ q (j : ℝ) := by
      have hmul : 0 ≤ ((Δ : ℝ) - 3) * q (j : ℝ) := by linarith
      exact nonneg_of_mul_nonneg_right hmul (by linarith)
    have hmul_nn : 0 ≤ 2 * (j : ℝ) * (sigmaDualSlack Δ i j - sigmaDualSlack Δ i 2) := by
      rw [hdiff]
      exact mul_nonneg (by linarith) hq_nn
    have hsub_nn : 0 ≤ sigmaDualSlack Δ i j - sigmaDualSlack Δ i 2 :=
      nonneg_of_mul_nonneg_right hmul_nn (by positivity)
    linarith

/-! ### 2. Comparison of High and Middle Degree Slacks with `F(Δ, Δ)` -/

/-- For `4 ≤ Δ` and `(Δ + 3) / 2 + 1 ≤ i ≤ Δ - 1`, `F(Δ, Δ) < i * F(i, 2)`. -/
theorem sigmaDualSlack_self_lt_mul_two {Δ i : ℕ} (hΔ : 4 ≤ Δ)
    (hit : (Δ + 3) / 2 + 1 ≤ i) (hiΔ : i ≤ Δ - 1) :
    sigmaDualSlack Δ Δ Δ < (i : ℝ) * sigmaDualSlack Δ i 2 := by
  have hΔ6 : 6 ≤ Δ := by omega
  let a : ℕ := (Δ + 3) / 2 + 1
  let b : ℕ := Δ - 1
  have hai : a ≤ i := hit
  have hib : i ≤ b := hiΔ
  have hΔr : (6 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ6
  have hΔ0 : (Δ : ℝ) ≠ 0 := by linarith
  let D : ℝ → ℝ := fun x ↦
    -x ^ 3 + 4 * x ^ 2 +
      x * ((Δ : ℝ) ^ 2 - 4 * (Δ : ℝ) - 4 + 6 / (Δ : ℝ)) -
      (Δ : ℝ) ^ 2 + 10 * (Δ : ℝ) - 17 + 6 / (Δ : ℝ)
  have hD_eval : (i : ℝ) * sigmaDualSlack Δ i 2 - sigmaDualSlack Δ Δ Δ = D (i : ℝ) := by
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
    dsimp [D]
    field_simp
    ring
  have hDb : 0 < D (b : ℝ) := by
    have hb_cast : (b : ℝ) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    have hDb_eq : D (b : ℝ) = ((Δ : ℝ) - 2) * ((Δ : ℝ) + 1) := by
      rw [hb_cast]
      dsimp [D]
      field_simp
      ring
    rw [hDb_eq]
    nlinarith
  have hDa : 0 < D (a : ℝ) := by
    rcases Nat.even_or_odd Δ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm3 : 3 ≤ m := by omega
      have ha_eq : a = m + 2 := by omega
      have hmr : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      have ha_cast : (a : ℝ) = (m : ℝ) + 2 := by exact_mod_cast ha_eq
      have hΔ_cast : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      have hpoly :
          (m : ℝ) * D (a : ℝ) =
            3 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 2 * (m : ℝ) - 1) +
              7 * (m : ℝ) * ((m : ℝ) - 2) + 9 := by
        dsimp [D]
        rw [ha_cast, hΔ_cast]
        field_simp
        ring
      have h1 : 0 < (m : ℝ) ^ 2 - 2 * (m : ℝ) - 1 := by nlinarith
      have hmul_pos : 0 < (m : ℝ) * D (a : ℝ) := by
        rw [hpoly]
        nlinarith
      exact pos_of_mul_pos_right hmul_pos (by linarith)
    · have hm3 : 3 ≤ m := by omega
      have ha_eq : a = m + 3 := by omega
      have hmr : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have ha_cast : (a : ℝ) = (m : ℝ) + 3 := by exact_mod_cast ha_eq
      have hΔ_cast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      have hpoly :
          (2 * (m : ℝ) + 1) * D (a : ℝ) =
            (m : ℝ) ^ 2 * (6 * (m : ℝ) ^ 2 + (m : ℝ) - 27) +
              2 * (m : ℝ) * (7 * (m : ℝ) - 20) + 4 := by
        dsimp [D]
        rw [ha_cast, hΔ_cast]
        field_simp
        ring
      have h1 : 0 < 6 * (m : ℝ) ^ 2 + (m : ℝ) - 27 := by nlinarith
      have h2 : 0 < 7 * (m : ℝ) - 20 := by linarith
      have hmul_pos : 0 < (2 * (m : ℝ) + 1) * D (a : ℝ) := by
        rw [hpoly]
        nlinarith
      exact pos_of_mul_pos_right hmul_pos (by linarith)
  have hDi : 0 < D (i : ℝ) := by
    rcases eq_or_lt_of_le (by omega : a ≤ b) with hab | hab
    · have hib_eq : i = b := by omega
      rw [hib_eq]
      exact hDb
    · have habr : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      have hair : (a : ℝ) ≤ (i : ℝ) := by exact_mod_cast hai
      have hibr : (i : ℝ) ≤ (b : ℝ) := by exact_mod_cast hib
      have ha3 : (3 : ℝ) ≤ (a : ℝ) := by
        have ha_nat : 3 ≤ a := by omega
        exact_mod_cast ha_nat
      have hconc :
          ((b : ℝ) - (a : ℝ)) * D (i : ℝ) =
            ((b : ℝ) - (i : ℝ)) * D (a : ℝ) + ((i : ℝ) - (a : ℝ)) * D (b : ℝ) +
              ((b : ℝ) - (a : ℝ)) * ((b : ℝ) - (i : ℝ)) * ((i : ℝ) - (a : ℝ)) *
                ((i : ℝ) + (a : ℝ) + (b : ℝ) - 4) := by
        dsimp [D]
        ring
      have hrem :
          0 ≤ ((b : ℝ) - (a : ℝ)) * ((b : ℝ) - (i : ℝ)) * ((i : ℝ) - (a : ℝ)) *
            ((i : ℝ) + (a : ℝ) + (b : ℝ) - 4) := by
        have hsum4 : 0 ≤ (i : ℝ) + (a : ℝ) + (b : ℝ) - 4 := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hsum4
      have hcomb : 0 < ((b : ℝ) - (i : ℝ)) * D (a : ℝ) + ((i : ℝ) - (a : ℝ)) * D (b : ℝ) := by
        rcases eq_or_lt_of_le hair with hai_eq | hai_lt
        · rw [← hai_eq, sub_self, zero_mul, add_zero]
          exact mul_pos (by linarith) hDa
        · have h1 : 0 ≤ ((b : ℝ) - (i : ℝ)) * D (a : ℝ) :=
            mul_nonneg (by linarith) hDa.le
          have h2 : 0 < ((i : ℝ) - (a : ℝ)) * D (b : ℝ) :=
            mul_pos (by linarith) hDb
          linarith
      have hmul_pos : 0 < ((b : ℝ) - (a : ℝ)) * D (i : ℝ) := by linarith
      exact pos_of_mul_pos_right hmul_pos (by linarith)
  linarith

/-- Monotonicity of `i ↦ F(i, Δ)` above `3`: for `4 ≤ Δ` and `3 ≤ i ≤ (Δ + 3) / 2`,
`F(3, Δ) ≤ F(i, Δ)`. -/
theorem sigmaDualSlack_three_delta_le_delta {Δ i : ℕ} (hΔ : 4 ≤ Δ)
    (hi3 : 3 ≤ i) (hit : i ≤ (Δ + 3) / 2) :
    sigmaDualSlack Δ 3 Δ ≤ sigmaDualSlack Δ i Δ := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hir : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi3
  have h2i : 2 * (i : ℝ) ≤ (Δ : ℝ) + 3 := by
    have hnat : 2 * i ≤ Δ + 3 := by omega
    exact_mod_cast hnat
  have hi0 : (i : ℝ) ≠ 0 := by linarith
  have hdiff :
      3 * (i : ℝ) * (sigmaDualSlack Δ i Δ - sigmaDualSlack Δ 3 Δ) =
        ((i : ℝ) - 3) *
          (3 * (i : ℝ) * (2 * (Δ : ℝ) - (i : ℝ) - 3) - (4 * (Δ : ℝ) - 6)) := by
    rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
    field_simp
    ring
  have hgap : 0 ≤ 2 * (Δ : ℝ) - (i : ℝ) - 3 := by linarith
  have hlin : 0 ≤ 3 * (i : ℝ) * (2 * (Δ : ℝ) - (i : ℝ) - 3) - (4 * (Δ : ℝ) - 6) := by
    have hstep1 : 9 * (2 * (Δ : ℝ) - (i : ℝ) - 3) ≤ 3 * (i : ℝ) * (2 * (Δ : ℝ) - (i : ℝ) - 3) := by
      nlinarith
    linarith
  have hmul_nn : 0 ≤ 3 * (i : ℝ) * (sigmaDualSlack Δ i Δ - sigmaDualSlack Δ 3 Δ) := by
    rw [hdiff]
    exact mul_nonneg (by linarith) hlin
  have hsub_nn : 0 ≤ sigmaDualSlack Δ i Δ - sigmaDualSlack Δ 3 Δ :=
    nonneg_of_mul_nonneg_right hmul_nn (by positivity)
  linarith

/-- For `4 ≤ Δ` and `3 ≤ i ≤ (Δ + 3) / 2`, `F(Δ, Δ) < (Δ - 1) * F(i, Δ)`. -/
theorem sigmaDualSlack_self_lt_pred_mul_delta {Δ i : ℕ} (hΔ : 4 ≤ Δ)
    (hi3 : 3 ≤ i) (hit : i ≤ (Δ + 3) / 2) :
    sigmaDualSlack Δ Δ Δ < ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ i Δ := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ0 : (Δ : ℝ) ≠ 0 := by linarith
  have hpred : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
  have hbase :
      ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ 3 Δ - sigmaDualSlack Δ Δ Δ =
        ((Δ : ℝ) - 3) * ((Δ : ℝ) - 1) * ((Δ : ℝ) + 6) / (3 * (Δ : ℝ)) := by
    rw [hpred, sigmaDualSlack_eq, sigmaDualSlack_eq]
    field_simp
    ring
  have hbase_pos : sigmaDualSlack Δ Δ Δ < ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ 3 Δ := by
    have hdiv : 0 < ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ 3 Δ - sigmaDualSlack Δ Δ Δ := by
      rw [hbase]
      exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  have hmono : sigmaDualSlack Δ 3 Δ ≤ sigmaDualSlack Δ i Δ :=
    sigmaDualSlack_three_delta_le_delta hΔ hi3 hit
  have hmul :
      ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ 3 Δ ≤ ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ i Δ :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  linarith

/-! ### 3. Lower Bound on Small-Degree Pairs and Small-Pair Inequalities -/

/-- Lower bound for small-degree pairs: for `4 ≤ Δ` and `1 ≤ p ≤ q ≤ (Δ + 3) / 2`,
`F(3, Δ) ≤ F(p, q)`. -/
theorem sigmaDualSlack_three_delta_le_of_le_half_plus_three {Δ p q : ℕ} (hΔ : 4 ≤ Δ)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ (Δ + 3) / 2) :
    sigmaDualSlack Δ 3 Δ ≤ sigmaDualSlack Δ p q := by
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hΔ8 : 8 ≤ Δ
  · have hΔr : (8 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ8
    let t : ℕ := (Δ + 3) / 2
    have ht1 : 1 ≤ t := by omega
    have h2t : 2 * (t : ℝ) ≤ (Δ : ℝ) + 3 := by
      have hnat : 2 * t ≤ Δ + 3 := by omega
      exact_mod_cast hnat
    have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpqr : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    have hqr : (q : ℝ) ≤ (t : ℝ) := by exact_mod_cast hq
    have htr : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have hrec_p : 1 / (t : ℝ) ≤ 1 / (p : ℝ) :=
      one_div_le_one_div_of_le (by linarith) (hpqr.trans hqr)
    have hrec_q : 1 / (t : ℝ) ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le (by linarith) hqr
    have hrec_t : 4 / ((Δ : ℝ) + 3) ≤ 1 / (t : ℝ) + 1 / (t : ℝ) := by
      have ht0 : (t : ℝ) ≠ 0 := by linarith
      have hΔ30 : (Δ : ℝ) + 3 ≠ 0 := by linarith
      have hmul : 4 * (t : ℝ) ≤ 2 * ((Δ : ℝ) + 3) := by linarith
      rw [div_le_iff₀ (by linarith)]
      have hlhs : (1 / (t : ℝ) + 1 / (t : ℝ)) * ((Δ : ℝ) + 3) = 2 * ((Δ : ℝ) + 3) / (t : ℝ) := by
        field_simp
        ring
      rw [hlhs, le_div_iff₀ (by linarith)]
      exact hmul
    have hrec : 4 / ((Δ : ℝ) + 3) ≤ 1 / (p : ℝ) + 1 / (q : ℝ) :=
      hrec_t.trans (add_le_add hrec_p hrec_q)
    have hsq_pq : ((p : ℝ) - (q : ℝ)) ^ 2 ≤ ((t : ℝ) - 1) ^ 2 := by
      have hqp : (q : ℝ) - (p : ℝ) ≤ (t : ℝ) - 1 := by linarith
      nlinarith
    have hsq_t : ((t : ℝ) - 1) ^ 2 ≤ (((Δ : ℝ) + 1) / 2) ^ 2 := by
      have ht_bd : (t : ℝ) - 1 ≤ ((Δ : ℝ) + 1) / 2 := by linarith
      nlinarith
    have hlam : 0 ≤ 4 * (Δ : ℝ) - 6 := by linarith
    have hlow :
        (4 * (Δ : ℝ) - 6) * (4 / ((Δ : ℝ) + 3) - 1 / 3 - 1 / (Δ : ℝ)) +
            (((Δ : ℝ) - 3) ^ 2 - (((Δ : ℝ) + 1) / 2) ^ 2) ≤
          sigmaDualSlack Δ p q - sigmaDualSlack Δ 3 Δ := by
      rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
      have hmul := mul_le_mul_of_nonneg_left hrec hlam
      linarith
    have hpoly :
        12 * (Δ : ℝ) * ((Δ : ℝ) + 3) *
            ((4 * (Δ : ℝ) - 6) * (4 / ((Δ : ℝ) + 3) - 1 / 3 - 1 / (Δ : ℝ)) +
              (((Δ : ℝ) - 3) ^ 2 - (((Δ : ℝ) + 1) / 2) ^ 2)) =
          ((Δ : ℝ) - 8) *
              (9 * (Δ : ℝ) ^ 3 + 5 * (Δ : ℝ) ^ 2 + 31 * (Δ : ℝ) + 275) +
            2416 := by
      have hΔ30 : (Δ : ℝ) + 3 ≠ 0 := by linarith
      field_simp
      ring
    have hmul_pos :
        0 < 12 * (Δ : ℝ) * ((Δ : ℝ) + 3) *
          ((4 * (Δ : ℝ) - 6) * (4 / ((Δ : ℝ) + 3) - 1 / 3 - 1 / (Δ : ℝ)) +
            (((Δ : ℝ) - 3) ^ 2 - (((Δ : ℝ) + 1) / 2) ^ 2)) := by
      rw [hpoly]
      have hcub : 0 < 9 * (Δ : ℝ) ^ 3 + 5 * (Δ : ℝ) ^ 2 + 31 * (Δ : ℝ) + 275 := by positivity
      nlinarith
    have hlow_pos :
        0 < (4 * (Δ : ℝ) - 6) * (4 / ((Δ : ℝ) + 3) - 1 / 3 - 1 / (Δ : ℝ)) +
          (((Δ : ℝ) - 3) ^ 2 - (((Δ : ℝ) + 1) / 2) ^ 2) :=
      pos_of_mul_pos_right hmul_pos (by positivity)
    linarith
  · have hfinite :
        ∀ Δ' ∈ Finset.Icc (4 : ℕ) 7, ∀ p' ∈ Finset.Icc (1 : ℕ) ((Δ' + 3) / 2),
          ∀ q' ∈ Finset.Icc p' ((Δ' + 3) / 2),
            (0 : ℤ) ≤
              (4 * (Δ' : ℤ) - 6) *
                  (3 * (Δ' : ℤ) * (q' : ℤ) + 3 * (Δ' : ℤ) * (p' : ℤ) -
                    (Δ' : ℤ) * (p' : ℤ) * (q' : ℤ) - 3 * (p' : ℤ) * (q' : ℤ)) +
                3 * (Δ' : ℤ) * (p' : ℤ) * (q' : ℤ) *
                  (((Δ' : ℤ) - 3) ^ 2 - ((p' : ℤ) - (q' : ℤ)) ^ 2) := by
      decide
    have hmemΔ : Δ ∈ Finset.Icc (4 : ℕ) 7 := Finset.mem_Icc.mpr ⟨hΔ, by omega⟩
    have hmemp : p ∈ Finset.Icc (1 : ℕ) ((Δ + 3) / 2) := Finset.mem_Icc.mpr ⟨hp, by omega⟩
    have hmemq : q ∈ Finset.Icc p ((Δ + 3) / 2) := Finset.mem_Icc.mpr ⟨hpq, hq⟩
    have hint :
        (0 : ℝ) ≤
          (4 * (Δ : ℝ) - 6) *
              (3 * (Δ : ℝ) * (q : ℝ) + 3 * (Δ : ℝ) * (p : ℝ) -
                (Δ : ℝ) * (p : ℝ) * (q : ℝ) - 3 * (p : ℝ) * (q : ℝ)) +
            3 * (Δ : ℝ) * (p : ℝ) * (q : ℝ) *
              (((Δ : ℝ) - 3) ^ 2 - ((p : ℝ) - (q : ℝ)) ^ 2) := by
      exact_mod_cast hfinite Δ hmemΔ p hmemp q hmemq
    have hdiff :
        3 * (Δ : ℝ) * (p : ℝ) * (q : ℝ) * (sigmaDualSlack Δ p q - sigmaDualSlack Δ 3 Δ) =
          (4 * (Δ : ℝ) - 6) *
              (3 * (Δ : ℝ) * (q : ℝ) + 3 * (Δ : ℝ) * (p : ℝ) -
                (Δ : ℝ) * (p : ℝ) * (q : ℝ) - 3 * (p : ℝ) * (q : ℝ)) +
            3 * (Δ : ℝ) * (p : ℝ) * (q : ℝ) *
              (((Δ : ℝ) - 3) ^ 2 - ((p : ℝ) - (q : ℝ)) ^ 2) := by
      rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
      field_simp
      ring
    have hmul_nn :
        0 ≤ 3 * (Δ : ℝ) * (p : ℝ) * (q : ℝ) * (sigmaDualSlack Δ p q - sigmaDualSlack Δ 3 Δ) := by
      rw [hdiff]
      exact hint
    have hsub_nn : 0 ≤ sigmaDualSlack Δ p q - sigmaDualSlack Δ 3 Δ :=
      nonneg_of_mul_nonneg_right hmul_nn (by positivity)
    linarith

/-- Strict inequality `F(Δ, Δ) < F(1, 2)` for `4 ≤ Δ`. -/
theorem sigmaDualSlack_self_lt_one_two {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    sigmaDualSlack Δ Δ Δ < sigmaDualSlack Δ 1 2 := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ0 : (Δ : ℝ) ≠ 0 := by linarith
  have hdiff :
      2 * (Δ : ℝ) * (sigmaDualSlack Δ 1 2 - sigmaDualSlack Δ Δ Δ) =
        12 * ((Δ : ℝ) - 1) * ((Δ : ℝ) - 2) := by
    rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
    field_simp
    ring
  have hmul_pos : 0 < 2 * (Δ : ℝ) * (sigmaDualSlack Δ 1 2 - sigmaDualSlack Δ Δ Δ) := by
    rw [hdiff]
    nlinarith
  have hsub_pos : 0 < sigmaDualSlack Δ 1 2 - sigmaDualSlack Δ Δ Δ :=
    pos_of_mul_pos_right hmul_pos (by positivity)
  linarith

/-- Strict inequality `F(Δ, Δ) < F(2, 2)` for `4 ≤ Δ`. -/
theorem sigmaDualSlack_self_lt_two_two {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    sigmaDualSlack Δ Δ Δ < sigmaDualSlack Δ 2 2 := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ0 : (Δ : ℝ) ≠ 0 := by linarith
  have hdiff :
      (Δ : ℝ) * (sigmaDualSlack Δ 2 2 - sigmaDualSlack Δ Δ Δ) =
        (4 * (Δ : ℝ) - 6) * ((Δ : ℝ) - 2) := by
    rw [sigmaDualSlack_eq, sigmaDualSlack_eq]
    field_simp
    ring
  have hmul_pos : 0 < (Δ : ℝ) * (sigmaDualSlack Δ 2 2 - sigmaDualSlack Δ Δ Δ) := by
    rw [hdiff]
    nlinarith
  have hsub_pos : 0 < sigmaDualSlack Δ 2 2 - sigmaDualSlack Δ Δ Δ :=
    pos_of_mul_pos_right hmul_pos (by positivity)
  linarith

end Papers.arxiv_2602_14241
