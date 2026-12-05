module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.DynamicProgramming
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Data.Finset.Card

/-!
# Time and Space Complexity Analysis (Section 5 and Appendix A)

This module formalizes the explicit and asymptotic time and space complexity bounds in Section 5
(`computation.tex`) and Appendix A (`appendix.tex`) of Florian Ingels, Antoine Limasset, Camille
Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based
minimizer* (`arXiv:2602.03337v1`), proved directly on the instrumented step and cell counters of
the concrete preprocessing and bottom-up dynamic programming algorithms:

1. **Preprocessing complexity (`\label{lemma:preprocess}`)**:
   - `zArraySteps_le_two_mul_m`, `zArraySteps_add_suffixInds_size_le`: linear-time Z-array and
     suffix-indicator bounds.
   - `preprocessSteps_le`, `preprocessSteps_isBigO`: $O(m^2 \cdot |\Sigma|)$ preprocessing time on
     `preprocessSteps`.
   - `preprocessCells_le`, `preprocessCells_le_of_card_le`, `preprocessCells_isBigO`: explicit
     dense-table cell bounds and unconditional fixed-alphabet $O(m^2)$ space on `preprocessCells`.
2. **Antemer DP complexity (`\label{lemma:antemers_computation}`)**:
   - `antemerDPSteps_le`, `antemerDPSteps_isBigO`: $O(|\Sigma| \cdot i_{\max}^2 \cdot \alpha)$ time
     on `antemerDPSteps`.
   - `antemerDPCells_le`, `antemerDPCells_isBigO`: $O(i_{\max} \cdot \alpha)$ space on
     `antemerDPCells`.
3. **Postmer DP complexity (`\label{lemma:postmers_computation}`)**:
   - `postmerDPSteps_le`, `postmerDPSteps_isBigO`: $O(|\Sigma| \cdot m^2 \cdot \beta)$ time on
     `postmerDPSteps`.
   - `postmerDPCells_eq_of_le`, `postmerDPCells_le`, `postmerDPCells_le_of_card_le`,
     `postmerDPCells_isBigO`: working alphabet buffers gated on $m < \beta$ and unconditional
     fixed-alphabet $O(m \cdot \beta)$ space on `postmerDPCells`.
4. **Total vigemin counting complexity (`\label{th:complexity}`)**:
   - `dpPiCountSteps_le`, `dpPiCountSteps_isBigO`: $O(|\Sigma| \cdot k m^2)$ time on
     `dpPiCountSteps`.
   - `dpPiCountCells_le`, `dpPiCountCells_le_of_card_le`, `dpPiCountCells_isBigO`: explicit cell
     bounds and unconditional fixed-alphabet $O(k m)$ space on `dpPiCountCells`.

## Main declarations

- `Papers.arxiv_2602_03337.preprocessSteps_le`,
  `Papers.arxiv_2602_03337.preprocessSteps_isBigO`,
  `Papers.arxiv_2602_03337.preprocessCells_le`,
  `Papers.arxiv_2602_03337.preprocessCells_le_of_card_le`,
  `Papers.arxiv_2602_03337.preprocessCells_isBigO`: preprocessing complexity bounds.
- `Papers.arxiv_2602_03337.antemerDPSteps_le`,
  `Papers.arxiv_2602_03337.antemerDPSteps_isBigO`,
  `Papers.arxiv_2602_03337.antemerDPCells_le`,
  `Papers.arxiv_2602_03337.antemerDPCells_isBigO`: antemer DP complexity bounds.
- `Papers.arxiv_2602_03337.postmerDPSteps_le`,
  `Papers.arxiv_2602_03337.postmerDPSteps_isBigO`,
  `Papers.arxiv_2602_03337.postmerDPCells_eq_of_le`,
  `Papers.arxiv_2602_03337.postmerDPCells_le`,
  `Papers.arxiv_2602_03337.postmerDPCells_le_of_card_le`,
  `Papers.arxiv_2602_03337.postmerDPCells_isBigO`: postmer DP complexity bounds.
- `Papers.arxiv_2602_03337.dpPiCountSteps_le`,
  `Papers.arxiv_2602_03337.dpPiCountSteps_isBigO`,
  `Papers.arxiv_2602_03337.dpPiCountCells_le`,
  `Papers.arxiv_2602_03337.dpPiCountCells_le_of_card_le`,
  `Papers.arxiv_2602_03337.dpPiCountCells_isBigO`: combined DP complexity bounds.

## Source correspondence

- `computation.tex` (Section 5, lines 5–10) and
  `appendix.tex` (Appendix A, lines 5–43):
  - `\label{lemma:preprocess}`: `preprocessSteps_le`, `preprocessSteps_isBigO`,
    `preprocessCells_le`, `preprocessCells_le_of_card_le`, `preprocessCells_isBigO`.
  - `\label{lemma:antemers_computation}`: `antemerDPSteps_le`, `antemerDPSteps_isBigO`,
    `antemerDPCells_le`, `antemerDPCells_isBigO`.
  - `\label{lemma:postmers_computation}`: `postmerDPSteps_le`, `postmerDPSteps_isBigO`,
    `postmerDPCells_eq_of_le`, `postmerDPCells_le`, `postmerDPCells_le_of_card_le`,
    `postmerDPCells_isBigO`.
  - `\label{th:complexity}`: `dpPiCountSteps_le`, `dpPiCountSteps_isBigO`, `dpPiCountCells_le`,
    `dpPiCountCells_le_of_card_le`, `dpPiCountCells_isBigO`.
-/

public section

namespace Papers.arxiv_2602_03337

open Asymptotics Filter

section ComplexityBounds

variable {α : Type*} {m : ℕ}

/-! ### 1. Z-Array and Preprocessing Complexity (`\label{lemma:preprocess}`) -/

/-- Gusfield's `zArray` on any `m`-mer `w : List.Vector α m` executes at most `2 * m`
comparisons. -/
theorem zArraySteps_le_two_mul_m [DecidableEq α] (w : List.Vector α m) :
    zArraySteps w.toList ≤ 2 * m := by
  simpa [vec_len w] using zArraySteps_le w.toList

/-- Gusfield's `zArray` comparisons plus `m` suffix-indicator lookups in `computePreprocessTables`
require at most `3 * m` elementary operations. -/
theorem zArraySteps_add_suffixInds_size_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) :
    zArraySteps w.toList + (computePreprocessTables w γ k).suffixInds.size ≤ 3 * m := by
  have hz := zArraySteps_le_two_mul_m w
  have hs := computePreprocessTables_suffixInds_size w γ k
  omega

/-- Explicit preprocessing step bound (`\label{lemma:preprocess}`): for all `1 ≤ m`,
`preprocessSteps w γ k ≤ 28 * (m ^ 2 * Fintype.card α)`. -/
theorem preprocessSteps_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) :
    preprocessSteps w γ k ≤ 28 * (m ^ 2 * Fintype.card α) :=
  (preprocessSteps_and_cells_le w γ k hm).1

/-- Asymptotic preprocessing time bound (`\label{lemma:preprocess}`): for any family of inputs
`(w m, γ m, k m)`, `preprocessSteps (w m) (γ m) (k m) = O(m^2 * |Σ|)` as `m → ∞`. -/
theorem preprocessSteps_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : ∀ m : ℕ, List.Vector α m) (k : ℕ → ℕ) :
    (fun m : ℕ ↦ (preprocessSteps (w m) (γ m) (k m) : ℝ))
      =O[Filter.atTop]
    (fun m : ℕ ↦ (m : ℝ) ^ 2 * (Fintype.card α : ℝ)) := by
  refine IsBigO.of_bound 28 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hle : (preprocessSteps (w m) (γ m) (k m) : ℝ) ≤
      28 * ((m : ℝ) ^ 2 * (Fintype.card α : ℝ)) := by
    exact_mod_cast preprocessSteps_le (w m) (γ m) (k m) hm
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Explicit preprocessing cell bound (`\label{lemma:preprocess}`): for all `1 ≤ m`,
`preprocessCells w γ k ≤ 18 * (m ^ 2 + m * Fintype.card α)`. -/
theorem preprocessCells_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) :
    preprocessCells w γ k ≤ 18 * (m ^ 2 + m * Fintype.card α) :=
  (preprocessSteps_and_cells_le w γ k hm).2

/-- Explicit single-term preprocessing cell bound when `Fintype.card α ≤ m`:
`preprocessCells w γ k ≤ 36 * m ^ 2`. -/
theorem preprocessCells_le_of_card_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) (hsm : Fintype.card α ≤ m) :
    preprocessCells w γ k ≤ 36 * m ^ 2 := by
  have h := preprocessCells_le w γ k hm
  have hms : m * Fintype.card α ≤ m ^ 2 := by
    calc
      m * Fintype.card α ≤ m * m := Nat.mul_le_mul_left m hsm
      _ = m ^ 2 := (sq m).symm
  omega

/-- Unconditional fixed-alphabet asymptotic preprocessing space bound (`\label{lemma:preprocess}`):
for any fixed finite alphabet `α` and any family `(w m, γ m, k m)`,
`preprocessCells (w m) (γ m) (k m) = O(m^2)` as `m → ∞`. -/
theorem preprocessCells_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : ∀ m : ℕ, List.Vector α m) (k : ℕ → ℕ) :
    (fun m : ℕ ↦ (preprocessCells (w m) (γ m) (k m) : ℝ))
      =O[Filter.atTop]
    (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
  refine IsBigO.of_bound 36 ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Fintype.card α))] with m hm
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hsm : Fintype.card α ≤ m := le_trans (le_max_right _ _) hm
  have hle : (preprocessCells (w m) (γ m) (k m) : ℝ) ≤ 36 * (m : ℝ) ^ 2 := by
    exact_mod_cast preprocessCells_le_of_card_le (w m) (γ m) (k m) hm1 hsm
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-! ### 2. Antemer Dynamic Programming Complexity (`\label{lemma:antemers_computation}`) -/

private theorem antemer_steps_scale_arith {sigma imax αmax : ℕ}
    (hi : 1 ≤ imax) (hα : 1 ≤ αmax) :
    6 * (sigma * (imax + 1) ^ 2 * (αmax + 1)) ≤ 48 * (sigma * imax ^ 2 * αmax) := by
  have himax_sq : (imax + 1) ^ 2 ≤ 4 * imax ^ 2 := by nlinarith
  have hα_le : αmax + 1 ≤ 2 * αmax := by omega
  have h1 : sigma * (imax + 1) ^ 2 ≤ sigma * (4 * imax ^ 2) :=
    Nat.mul_le_mul_left sigma himax_sq
  have h2 : sigma * (imax + 1) ^ 2 * (αmax + 1) ≤ sigma * (4 * imax ^ 2) * (2 * αmax) :=
    Nat.mul_le_mul h1 hα_le
  calc
    6 * (sigma * (imax + 1) ^ 2 * (αmax + 1))
        ≤ 6 * (sigma * (4 * imax ^ 2) * (2 * αmax)) := Nat.mul_le_mul_left 6 h2
    _ = 48 * (sigma * imax ^ 2 * αmax) := by ring

/-- Explicit antemer DP step bound (`\label{lemma:antemers_computation}`): for `1 ≤ m`,
`1 ≤ iMax w γ`, and `1 ≤ αmax`,
`antemerDPSteps (computePreprocessTables w γ k) αmax ≤ 48 * (|Σ| * iMax^2 * αmax)`. -/
theorem antemerDPSteps_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {αmax : ℕ}
    (hm : 1 ≤ m) (hi : 1 ≤ iMax w γ) (hα : 1 ≤ αmax) :
    antemerDPSteps (computePreprocessTables w γ k) αmax ≤
      48 * (Fintype.card α * (iMax w γ) ^ 2 * αmax) :=
  le_trans (antemerDPSteps_le_succ w γ k hm αmax) (antemer_steps_scale_arith hi hα)

/-- Asymptotic antemer DP time bound (`\label{lemma:antemers_computation}`): when `1 ≤ m` and
`1 ≤ iMax w γ`, `antemerDPSteps (computePreprocessTables w γ k) αmax = O(|Σ| * iMax^2 * αmax)`. -/
theorem antemerDPSteps_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ iMax w γ) :
    (fun αmax : ℕ ↦ (antemerDPSteps (computePreprocessTables w γ k) αmax : ℝ))
      =O[Filter.atTop]
    (fun αmax : ℕ ↦ (Fintype.card α : ℝ) * (iMax w γ : ℝ) ^ 2 * (αmax : ℝ)) := by
  refine IsBigO.of_bound 48 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with αmax hα
  have hle : (antemerDPSteps (computePreprocessTables w γ k) αmax : ℝ) ≤
      48 * ((Fintype.card α : ℝ) * (iMax w γ : ℝ) ^ 2 * (αmax : ℝ)) := by
    exact_mod_cast antemerDPSteps_le w γ k hm hi hα
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Explicit antemer DP cell bound (`\label{lemma:antemers_computation}`): for `1 ≤ iMax w γ` and
`1 ≤ αmax`, `antemerDPCells (computePreprocessTables w γ k) αmax ≤ 6 * (iMax w γ * αmax)`. -/
theorem antemerDPCells_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {αmax : ℕ} (hi : 1 ≤ iMax w γ) (hα : 1 ≤ αmax) :
    antemerDPCells (computePreprocessTables w γ k) αmax ≤ 6 * (iMax w γ * αmax) := by
  rw [antemerDPCells_eq, computePreprocessTables_imax]
  have h1 : (iMax w γ + 2) * (αmax + 1) ≤ (3 * iMax w γ) * (2 * αmax) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    (iMax w γ + 2) * (αmax + 1) ≤ (3 * iMax w γ) * (2 * αmax) := h1
    _ = 6 * (iMax w γ * αmax) := by ring

/-- Asymptotic antemer DP space bound (`\label{lemma:antemers_computation}`): when `1 ≤ iMax w γ`,
`antemerDPCells (computePreprocessTables w γ k) αmax = O(iMax * αmax)`. -/
theorem antemerDPCells_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hi : 1 ≤ iMax w γ) :
    (fun αmax : ℕ ↦ (antemerDPCells (computePreprocessTables w γ k) αmax : ℝ))
      =O[Filter.atTop]
    (fun αmax : ℕ ↦ (iMax w γ : ℝ) * (αmax : ℝ)) := by
  refine IsBigO.of_bound 6 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with αmax hα
  have hle : (antemerDPCells (computePreprocessTables w γ k) αmax : ℝ) ≤
      6 * ((iMax w γ : ℝ) * (αmax : ℝ)) := by
    exact_mod_cast antemerDPCells_le w γ k hi hα
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-! ### 3. Postmer Dynamic Programming Complexity (`\label{lemma:postmers_computation}`) -/

/-- Explicit postmer DP step bound (`\label{lemma:postmers_computation}`): for `1 ≤ m` and
`1 ≤ βmax`,
`postmerDPSteps (computePreprocessTables w γ k) βmax ≤ 44 * (|Σ| * m^2 * βmax)`. -/
theorem postmerDPSteps_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {βmax : ℕ} (hm : 1 ≤ m) (hβ : 1 ≤ βmax) :
    postmerDPSteps (computePreprocessTables w γ k) βmax ≤
      44 * (Fintype.card α * m ^ 2 * βmax) := by
  have h := postmerDPSteps_le_succ w γ k hm βmax
  have hβ_le : βmax + 1 ≤ 2 * βmax := by omega
  have hmul : 22 * (Fintype.card α * m ^ 2 * (βmax + 1)) ≤
      22 * (Fintype.card α * m ^ 2 * (2 * βmax)) :=
    Nat.mul_le_mul_left 22 (Nat.mul_le_mul_left _ hβ_le)
  calc
    postmerDPSteps (computePreprocessTables w γ k) βmax
        ≤ 22 * (Fintype.card α * m ^ 2 * (βmax + 1)) := h
    _ ≤ 22 * (Fintype.card α * m ^ 2 * (2 * βmax)) := hmul
    _ = 44 * (Fintype.card α * m ^ 2 * βmax) := by ring

/-- Asymptotic postmer DP time bound (`\label{lemma:postmers_computation}`): when `1 ≤ m`,
`postmerDPSteps (computePreprocessTables w γ k) βmax = O(|Σ| * m^2 * βmax)`. -/
theorem postmerDPSteps_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) :
    (fun βmax : ℕ ↦ (postmerDPSteps (computePreprocessTables w γ k) βmax : ℝ))
      =O[Filter.atTop]
    (fun βmax : ℕ ↦ (Fintype.card α : ℝ) * (m : ℝ) ^ 2 * (βmax : ℝ)) := by
  refine IsBigO.of_bound 44 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with βmax hβ
  have hle : (postmerDPSteps (computePreprocessTables w γ k) βmax : ℝ) ≤
      44 * ((Fintype.card α : ℝ) * (m : ℝ) ^ 2 * (βmax : ℝ)) := by
    exact_mod_cast postmerDPSteps_le w γ k hm hβ
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- When `βmax ≤ m`, `buildPostmerTableWithCost` never enters the `β' > m` branch and allocates
zero working alphabet buffers: `postmerDPCells = (m + 2) * (βmax + 1)`. -/
theorem postmerDPCells_eq_of_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k βmax : ℕ) (hβm : βmax ≤ m) :
    postmerDPCells (computePreprocessTables w γ k) βmax = (m + 2) * (βmax + 1) := by
  have hnot : ¬ (m < βmax) := by omega
  simp [postmerDPCells_eq, hnot]

/-- Explicit postmer DP cell bound (`\label{lemma:postmers_computation}`): for `1 ≤ m` and
`1 ≤ βmax`, `postmerDPCells ≤ 6 * (m * βmax) + (if m < βmax then 3 * |Σ| else 0)`. -/
theorem postmerDPCells_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {βmax : ℕ} (hm : 1 ≤ m) (hβ : 1 ≤ βmax) :
    postmerDPCells (computePreprocessTables w γ k) βmax ≤
      6 * (m * βmax) + (if m < βmax then 3 * Fintype.card α else 0) := by
  rw [postmerDPCells_eq, computePreprocessTables_alph_size]
  have h1 : (m + 2) * (βmax + 1) ≤ 6 * (m * βmax) := by
    calc
      (m + 2) * (βmax + 1) ≤ (3 * m) * (2 * βmax) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (m * βmax) := by ring
  exact Nat.add_le_add_right h1 _

/-- Explicit single-term postmer DP cell bound when `Fintype.card α ≤ m * βmax`:
`postmerDPCells (computePreprocessTables w γ k) βmax ≤ 9 * (m * βmax)`. -/
theorem postmerDPCells_le_of_card_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {βmax : ℕ}
    (hm : 1 ≤ m) (hβ : 1 ≤ βmax) (hsmb : Fintype.card α ≤ m * βmax) :
    postmerDPCells (computePreprocessTables w γ k) βmax ≤ 9 * (m * βmax) := by
  have h := postmerDPCells_le w γ k hm hβ
  have hbuf : (if m < βmax then 3 * Fintype.card α else 0) ≤ 3 * (m * βmax) := by
    split_ifs <;> omega
  omega

/-- Unconditional fixed-alphabet asymptotic postmer DP space bound
(`\label{lemma:postmers_computation}`): for any fixed finite alphabet `α` and `1 ≤ m`,
`postmerDPCells (computePreprocessTables w γ k) βmax = O(m * βmax)` as `βmax → ∞`. -/
theorem postmerDPCells_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) :
    (fun βmax : ℕ ↦ (postmerDPCells (computePreprocessTables w γ k) βmax : ℝ))
      =O[Filter.atTop]
    (fun βmax : ℕ ↦ (m : ℝ) * (βmax : ℝ)) := by
  refine IsBigO.of_bound 9 ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Fintype.card α))] with βmax hβ
  have hβ1 : 1 ≤ βmax := le_trans (le_max_left _ _) hβ
  have hsβ : Fintype.card α ≤ βmax := le_trans (le_max_right _ _) hβ
  have hsmb : Fintype.card α ≤ m * βmax :=
    le_trans hsβ (Nat.le_mul_of_pos_left βmax hm)
  have hle : (postmerDPCells (computePreprocessTables w γ k) βmax : ℝ) ≤
      9 * ((m : ℝ) * (βmax : ℝ)) := by
    exact_mod_cast postmerDPCells_le_of_card_le w γ k hm hβ1 hsmb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-! ### 4. Combined Vigemin Counting DP Complexity (`\label{th:complexity}`) -/

/-- Explicit total step bound (`\label{th:complexity}`): for all `1 ≤ m ≤ k`,
`dpPiCountSteps k γ w ≤ 85 * (Fintype.card α * k * m ^ 2)`. -/
theorem dpPiCountSteps_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) (hm : 1 ≤ m) (hmk : m ≤ k) :
    dpPiCountSteps k γ w ≤ 85 * (Fintype.card α * k * m ^ 2) := by
  have hs : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨0⟩
  have hk : 1 ≤ k := le_trans hm hmk
  have hbmax_le : betaMax w γ k ≤ k - m := betaMax_le_sub w γ k
  have hβ_le : m + betaMax w γ k ≤ k := by omega
  have hβ_pos : 1 ≤ m + betaMax w γ k := by omega
  have himax_le : iMax w γ + 1 ≤ m := iMax_lt_of_pos w γ hm
  have hprep : preprocessSteps w γ k ≤ 28 * (Fintype.card α * k * m ^ 2) := by
    have h1 := preprocessSteps_le w γ k hm
    have h2 : m ^ 2 * Fintype.card α ≤ Fintype.card α * k * m ^ 2 := by
      rw [show Fintype.card α * k * m ^ 2 = (m ^ 2 * Fintype.card α) * k by ring]
      exact Nat.le_mul_of_pos_right _ hk
    exact le_trans h1 (Nat.mul_le_mul_left 28 h2)
  have hant : antemerDPSteps (computePreprocessTables w γ k) (k - m) ≤
      12 * (Fintype.card α * k * m ^ 2) := by
    have h1 := antemerDPSteps_le_succ w γ k hm (k - m)
    have h2 : (iMax w γ + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left himax_le 2
    have h3 : (k - m) + 1 ≤ 2 * k := by omega
    have h4 : Fintype.card α * (iMax w γ + 1) ^ 2 * ((k - m) + 1) ≤
        Fintype.card α * m ^ 2 * (2 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
    calc
      antemerDPSteps (computePreprocessTables w γ k) (k - m)
          ≤ 6 * (Fintype.card α * (iMax w γ + 1) ^ 2 * ((k - m) + 1)) := h1
      _ ≤ 6 * (Fintype.card α * m ^ 2 * (2 * k)) := Nat.mul_le_mul_left 6 h4
      _ = 12 * (Fintype.card α * k * m ^ 2) := by ring
  have hpost : postmerDPSteps (computePreprocessTables w γ k) (m + betaMax w γ k) ≤
      44 * (Fintype.card α * k * m ^ 2) := by
    have h1 := postmerDPSteps_le w γ k hm hβ_pos
    have h2 : Fintype.card α * m ^ 2 * (m + betaMax w γ k) ≤ Fintype.card α * m ^ 2 * k :=
      Nat.mul_le_mul_left _ hβ_le
    calc
      postmerDPSteps (computePreprocessTables w γ k) (m + betaMax w γ k)
          ≤ 44 * (Fintype.card α * m ^ 2 * (m + betaMax w γ k)) := h1
      _ ≤ 44 * (Fintype.card α * m ^ 2 * k) := Nat.mul_le_mul_left 44 h2
      _ = 44 * (Fintype.card α * k * m ^ 2) := by ring
  have hsum : betaMax w γ k + 1 ≤ Fintype.card α * k * m ^ 2 := by
    have h1 : betaMax w γ k + 1 ≤ k := by omega
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
    have h2 : k ≤ Fintype.card α * k * m ^ 2 := by
      rw [show Fintype.card α * k * m ^ 2 = k * (Fintype.card α * m ^ 2) by ring]
      exact Nat.le_mul_of_pos_right k (Nat.mul_pos hs hm2)
    exact le_trans h1 h2
  rw [dpPiCountSteps_eq_of_le k γ w hmk]
  omega

/-- Asymptotic total time bound (`\label{th:complexity}`): for any `γ, w : List.Vector α m`
(`1 ≤ m`), `dpPiCountSteps k γ w = O(|Σ| * k * m^2)` as `k → ∞`. -/
theorem dpPiCountSteps_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (γ w : List.Vector α m) (hm : 1 ≤ m) :
    (fun k : ℕ ↦ (dpPiCountSteps k γ w : ℝ))
      =O[Filter.atTop]
    (fun k : ℕ ↦ (Fintype.card α : ℝ) * (k : ℝ) * (m : ℝ) ^ 2) := by
  refine IsBigO.of_bound 85 ?_
  filter_upwards [Filter.eventually_ge_atTop m] with k hmk
  have hle : (dpPiCountSteps k γ w : ℝ) ≤
      85 * ((Fintype.card α : ℝ) * (k : ℝ) * (m : ℝ) ^ 2) := by
    exact_mod_cast dpPiCountSteps_le k γ w hm hmk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Explicit total cell bound (`\label{th:complexity}`): for all `1 ≤ m ≤ k`,
`dpPiCountCells k γ w ≤ 27 * (k * m) + 21 * (m * Fintype.card α)`. -/
theorem dpPiCountCells_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) (hm : 1 ≤ m) (hmk : m ≤ k) :
    dpPiCountCells k γ w ≤ 27 * (k * m) + 21 * (m * Fintype.card α) := by
  have hbmax_le : betaMax w γ k ≤ k - m := betaMax_le_sub w γ k
  have hβ_le : m + betaMax w γ k ≤ k := by omega
  have hβ_pos : 1 ≤ m + betaMax w γ k := by omega
  have himax_le : iMax w γ + 1 ≤ m := iMax_lt_of_pos w γ hm
  have hprep : preprocessCells w γ k ≤ 18 * (k * m) + 18 * (m * Fintype.card α) := by
    have h1 := preprocessCells_le w γ k hm
    have hm_sq : m ^ 2 ≤ k * m := by
      calc
        m ^ 2 = m * m := sq m
        _ ≤ k * m := Nat.mul_le_mul_right m hmk
    omega
  have hant : antemerDPCells (computePreprocessTables w γ k) (k - m) ≤ 3 * (k * m) := by
    rw [antemerDPCells_eq, computePreprocessTables_imax]
    have h1 : (iMax w γ + 2) * ((k - m) + 1) ≤ (2 * m) * k :=
      Nat.mul_le_mul (by omega) (by omega)
    calc
      (iMax w γ + 2) * ((k - m) + 1) ≤ (2 * m) * k := h1
      _ = 2 * (k * m) := by ring
      _ ≤ 3 * (k * m) := by omega
  have hpost : postmerDPCells (computePreprocessTables w γ k) (m + betaMax w γ k) ≤
      6 * (k * m) + 3 * (m * Fintype.card α) := by
    have h1 := postmerDPCells_le w γ k hm hβ_pos
    have h2 : m * (m + betaMax w γ k) ≤ k * m := by
      rw [Nat.mul_comm k m]
      exact Nat.mul_le_mul_left m hβ_le
    have h3 : (if m < m + betaMax w γ k then 3 * Fintype.card α else 0) ≤
        3 * (m * Fintype.card α) := by
      have hs_le : Fintype.card α ≤ m * Fintype.card α := Nat.le_mul_of_pos_left _ hm
      split_ifs <;> omega
    omega
  rw [dpPiCountCells_eq_of_le k γ w hmk]
  omega

/-- Explicit single-term total cell bound when `Fintype.card α ≤ k`:
`dpPiCountCells k γ w ≤ 48 * (k * m)`. -/
theorem dpPiCountCells_le_of_card_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) (hm : 1 ≤ m) (hmk : m ≤ k) (hsk : Fintype.card α ≤ k) :
    dpPiCountCells k γ w ≤ 48 * (k * m) := by
  have h := dpPiCountCells_le k γ w hm hmk
  have hms : m * Fintype.card α ≤ k * m := by
    calc
      m * Fintype.card α ≤ m * k := Nat.mul_le_mul_left m hsk
      _ = k * m := Nat.mul_comm m k
  omega

/-- Unconditional fixed-alphabet asymptotic total space bound (`\label{th:complexity}`): for any
fixed finite alphabet `α` and any `γ, w : List.Vector α m` (`1 ≤ m`),
`dpPiCountCells k γ w = O(k * m)` as `k → ∞`. -/
theorem dpPiCountCells_isBigO [AddCommGroup α] [LinearOrder α] [Fintype α]
    (γ w : List.Vector α m) (hm : 1 ≤ m) :
    (fun k : ℕ ↦ (dpPiCountCells k γ w : ℝ))
      =O[Filter.atTop]
    (fun k : ℕ ↦ (k : ℝ) * (m : ℝ)) := by
  refine IsBigO.of_bound 48 ?_
  filter_upwards [Filter.eventually_ge_atTop (max m (Fintype.card α))] with k hk
  have hmk : m ≤ k := le_trans (le_max_left _ _) hk
  have hsk : Fintype.card α ≤ k := le_trans (le_max_right _ _) hk
  have hle : (dpPiCountCells k γ w : ℝ) ≤ 48 * ((k : ℝ) * (m : ℝ)) := by
    exact_mod_cast dpPiCountCells_le_of_card_le k γ w hm hmk hsk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

end ComplexityBounds

end Papers.arxiv_2602_03337
