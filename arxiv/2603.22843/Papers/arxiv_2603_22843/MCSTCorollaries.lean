module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Jimbo, Tomomi Matsui, "Approximating
   the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games",
   arXiv:2603.22843, https://arxiv.org/abs/2603.22843. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22843.MonteCarlo
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollaries for Minimum Cost Spanning Tree Games

This module formalizes Section 6.1 (`subsection:MCSTgames`, `main.tex:1852-1989`) of Jimbo–Matsui
(`arXiv:2603.22843`), translating the null-player characterizations, Shapley bounds, and FPRAS
guarantees for MCST-saving games back to the underlying MCST cost games `(N, c)`.

## Main definitions

* `Papers.arxiv_2603_22843.algoCostEstimator`: **Algorithm 3** (`algo-Cost`,
  `main.tex:1895-1911`) computing the approximate MCST Shapley value `φ^A_i = w(r, i) - ϕ^A_i`.

## Main results

* `Papers.arxiv_2603_22843.cor_mcst_shapley_le_root`, `cor_mcst_dummy_tfae`,
  `cor_mcst_zeroOne_not_dummy_iff`, `cor_mcst_zeroOne_shapley_ub`: **Corollary 6.1**
  (`main.tex:1857-1889`).
* `Papers.arxiv_2603_22843.cor_mcst_fpras_zeroOne_single`, `cor_mcst_fpras_zeroOne_all`,
  `cor_mcst_fpras_nonneg_single`, `cor_mcst_fpras_nonneg_all`: **Corollary 6.2**
  (`main.tex:1915-1989`).
* `Papers.arxiv_2603_22843.exists_nondegenerate_zeroOne_instance`,
  `Papers.arxiv_2603_22843.exists_nondegenerate_nonneg_instance`: unconditional non-degenerate
  3-player joint-hypothesis witnesses inhabiting the 0–1 and multi-weight theorems.
-/

public section

namespace Papers.arxiv_2603_22843

open Cslib.GameTheory

/-! ### Corollary 6.1 (`main.tex:1857-1889`) -/

/-- **Corollary 6.1 (upper bound)** (`main.tex:1862`): in an MCST game `(N, c)`, every player
`i ∈ N` satisfies `φ_i ≤ w(r, i)`. -/
theorem cor_mcst_shapley_le_root {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    shapleyValue (mcstGame w) i ≤ w s(none, some i) := by
  have hnonneg := mcstSavingGame_shapleyValue_nonneg w i
  have hadd := mcstSavingGame_shapley_add_mcstGame_shapley w i
  linarith

/-- **Corollary 6.1 (0)–(3)** (`main.tex:1863-1873`): for any player `i ∈ N` in the MCST game
`(N, c)`, the following four statements are equivalent:
(0) `φ_i = w(r, i)`;
(1) `i` is a dummy player in `(N, c)`;
(2) `∀ j ∈ N \ {i}, c({i, j}) = c({i}) + c({j})`;
(3) `∀ j ∈ N \ {i}, w(r, i) ≤ w(i, j) ∧ w(r, j) ≤ w(i, j)`. -/
theorem cor_mcst_dummy_tfae {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    [ shapleyValue (mcstGame w) i = w s(none, some i),
      IsDummyCostPlayer (mcstGame w) i,
      ∀ j : N, j ≠ i →
        (mcstGame w).cost {i, j} = (mcstGame w).cost {i} + (mcstGame w).cost {j},
      ∀ j : N, j ≠ i →
        w s(none, some i) ≤ w s(some i, some j) ∧ w s(none, some j) ≤ w s(some i, some j)
    ].TFAE := by
  have htfae := theorem_null_player w i
  have h0 : shapleyValue (mcstGame w) i = w s(none, some i) ↔
      coopShapleyValue (mcstSavingGame w) i = 0 := by
    have hadd := mcstSavingGame_shapley_add_mcstGame_shapley w i
    constructor <;> intro h <;> linarith
  have h1 : IsDummyCostPlayer (mcstGame w) i ↔ IsNullPlayer (mcstSavingGame w) i :=
    (mcstSavingGame_null_iff_dummy w i).symm
  have h2 :
      (∀ j : N, j ≠ i →
        (mcstGame w).cost {i, j} = (mcstGame w).cost {i} + (mcstGame w).cost {j}) ↔
      (∀ j : N, j ≠ i → (mcstSavingGame w).val {i, j} = (mcstSavingGame w).val {j}) := by
    refine forall_congr' fun j => imp_congr_right fun hji => ?_
    have hij : i ≠ j := hji.symm
    rw [mcstSavingGame_val_singleton, mcstSavingGame_val_eq, Finset.sum_pair hij]
    simp only [mcstGame_cost, mcstCost_singleton]
    constructor <;> intro h <;> linarith
  tfae_have 1 ↔ 2 := h0.trans ((htfae.out 1 2).trans h1.symm)
  tfae_have 2 ↔ 3 := h1.trans ((htfae.out 2 3).trans h2.symm)
  tfae_have 2 ↔ 4 := h1.trans (htfae.out 2 4)
  tfae_finish

/-- **Corollary 6.1 (4)** (`main.tex:1881-1885`): in a simple MCST game defined by a 0–1 weighted
complete graph, player `i` is not a dummy player in `(N, c)` iff there exists `j ≠ i` with
`(w(r, i), w(i, j), w(r, j)) ∈ {(1, 0, 0), (1, 0, 1), (0, 0, 1)}`. -/
theorem cor_mcst_zeroOne_not_dummy_iff {N : Type*} [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) (i : N) :
    ¬ IsDummyCostPlayer (mcstGame w) i ↔
      ∃ j : N, j ≠ i ∧
        (w s(none, some i), w s(some i, some j), w s(none, some j)) ∈ activeZeroOneTriples := by
  rw [← mcstSavingGame_null_iff_dummy w i]
  exact not_isNullPlayer_zeroOne_iff hw i

/-- **Corollary 6.1 (5)** (`main.tex:1886-1888`): in a simple MCST game defined by a 0–1 weighted
complete graph, if player `i` is not a dummy player in `(N, c)`, then
`φ_i ≤ w(r, i) - 1 / (n * (n - 1))`. -/
theorem cor_mcst_zeroOne_shapley_ub {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) {i : N}
    (hnondummy : ¬ IsDummyCostPlayer (mcstGame w) i) :
    shapleyValue (mcstGame w) i ≤
      w s(none, some i) - 1 / ((Fintype.card N : ℝ) * ((Fintype.card N : ℝ) - 1)) := by
  have hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i :=
    mt (mcstSavingGame_null_iff_dummy w i).mp hnondummy
  have hlb := cor_shapley_lb_of_not_null hw hnonnull
  have hadd := mcstSavingGame_shapley_add_mcstGame_shapley w i
  linarith

/-! ### Algorithm 3 (`algo-Cost`, `main.tex:1895-1911`) -/

/-- **Algorithm 3** (`algo-Cost`, `main.tex:1895-1911`): approximate Shapley value `φ^A_i` for the
MCST game `(N, c)`, obtained by executing Algorithm 1 with `M` samples to produce `ϕ^A` and
outputting `φ^A_i = w(r, i) - ϕ^A_i`. -/
noncomputable def algoCostEstimator {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (M : ℕ)
    (ω : Fin M → (Fin (Fintype.card N) ≃ N)) (i : N) : ℝ :=
  w s(none, some i) - algo1Estimator w M ω i

/-- Exact relative-error identity connecting Algorithm 3 (`φ^A`) and Algorithm 1 (`ϕ^A`):
`|φ^A_i - φ_i| / (w(r, i) - φ_i) = |ϕ^A_i - ϕ_i| / ϕ_i`. -/
theorem algoCostEstimator_rel_err_eq {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (M : ℕ)
    (ω : Fin M → (Fin (Fintype.card N) ≃ N)) (i : N) :
    |algoCostEstimator w M ω i - shapleyValue (mcstGame w) i| /
      (w s(none, some i) - shapleyValue (mcstGame w) i) =
    |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
      coopShapleyValue (mcstSavingGame w) i := by
  have hadd := mcstSavingGame_shapley_add_mcstGame_shapley w i
  have hdenom : w s(none, some i) - shapleyValue (mcstGame w) i =
      coopShapleyValue (mcstSavingGame w) i := by linarith
  have hnum : algoCostEstimator w M ω i - shapleyValue (mcstGame w) i =
      -(algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i) := by
    simp only [algoCostEstimator]
    linarith
  rw [hnum, abs_neg, hdenom]

/-! ### Corollary 6.2 (`main.tex:1915-1989`) -/

/-- **Corollary 6.2 (1)** (`main.tex:1925-1935`): single-player relative-error guarantee of
Algorithm 3 for a simple MCST game defined by a 0–1 weighted complete graph. -/
theorem cor_mcst_fpras_zeroOne_single {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) {i : N}
    (hnondummy : ¬ IsDummyCostPlayer (mcstGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 / δ)) / (2 * ε ^ 2) ≤ (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | |algoCostEstimator w M ω i - shapleyValue (mcstGame w) i| /
          (w s(none, some i) - shapleyValue (mcstGame w) i) < ε}).toReal := by
  simp_rw [algoCostEstimator_rel_err_eq]
  have hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i :=
    mt (mcstSavingGame_null_iff_dummy w i).mp hnondummy
  exact theorem_fpras_zeroOne_single hw hnonnull hε hδ0 hδ1 hM

/-- **Corollary 6.2 (2)** (`main.tex:1937-1948`): simultaneous all-player relative-error guarantee
of Algorithm 3 for a simple MCST game defined by a 0–1 weighted complete graph. -/
theorem cor_mcst_fpras_zeroOne_all {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w)
    (hnondummy : ∀ i : N, ¬ IsDummyCostPlayer (mcstGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 * (Fintype.card N : ℝ) / δ)) / (2 * ε ^ 2) ≤ (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | ∀ i : N, |algoCostEstimator w M ω i - shapleyValue (mcstGame w) i| /
          (w s(none, some i) - shapleyValue (mcstGame w) i) < ε}).toReal := by
  simp_rw [algoCostEstimator_rel_err_eq]
  have hnonnull : ∀ i : N, ¬ IsNullPlayer (mcstSavingGame w) i := fun i =>
    mt (mcstSavingGame_null_iff_dummy w i).mp (hnondummy i)
  exact theorem_fpras_zeroOne_all hw hnonnull hε hδ0 hδ1 hM

/-- **Corollary 6.2 (3)** (`main.tex:1964-1974`): single-player relative-error guarantee of
Algorithm 3 for an MCST game defined by a non-negatively weighted complete graph. -/
theorem cor_mcst_fpras_nonneg_single {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) {i : N}
    (hnondummy : ¬ IsDummyCostPlayer (mcstGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 * (numPosWeights w : ℝ) / δ)) / (2 * ε ^ 2) ≤ (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | |algoCostEstimator w M ω i - shapleyValue (mcstGame w) i| /
          (w s(none, some i) - shapleyValue (mcstGame w) i) < ε}).toReal := by
  simp_rw [algoCostEstimator_rel_err_eq]
  have hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i :=
    mt (mcstSavingGame_null_iff_dummy w i).mp hnondummy
  exact theorem_fpras_nonneg_single hw hnonnull hε hδ0 hδ1 hM

/-- **Corollary 6.2 (4)** (`main.tex:1976-1987`): simultaneous all-player relative-error guarantee
of Algorithm 3 for an MCST game defined by a non-negatively weighted complete graph. -/
theorem cor_mcst_fpras_nonneg_all {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w)
    (hnondummy : ∀ i : N, ¬ IsDummyCostPlayer (mcstGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 * (Fintype.card N : ℝ) * (numPosWeights w : ℝ) / δ)) / (2 * ε ^ 2) ≤
      (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | ∀ i : N, |algoCostEstimator w M ω i - shapleyValue (mcstGame w) i| /
          (w s(none, some i) - shapleyValue (mcstGame w) i) < ε}).toReal := by
  simp_rw [algoCostEstimator_rel_err_eq]
  have hnonnull : ∀ i : N, ¬ IsNullPlayer (mcstSavingGame w) i := fun i =>
    mt (mcstSavingGame_null_iff_dummy w i).mp (hnondummy i)
  exact theorem_fpras_nonneg_all hw hnonnull hε hδ0 hδ1 hM

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- A 3-player 0–1 weighted complete graph with all root edges of weight `1` and all player–player
edges of weight `0`. -/
private def threePlayerZeroOneWeight : Sym2 (Option (Fin 3)) → ℝ :=
  Sym2.lift ⟨fun u v =>
    match u, v with
    | none, some _ => 1
    | some _, none => 1
    | _, _ => 0,
    by intro u v; cases u <;> cases v <;> rfl⟩

/-- A 3-player multi-weight non-negative complete graph with distinct positive weights `{1, 2, 3}`
(`w(r, 0) = 2`, `w(r, 1) = w(r, 2) = 3`, `w(0, 1) = w(1, 2) = 1`, `w(0, 2) = 2`). -/
private def threePlayerMultiWeight : Sym2 (Option (Fin 3)) → ℝ :=
  Sym2.lift ⟨fun u v =>
    match u, v with
    | none, some 0 => 2
    | some 0, none => 2
    | none, some _ => 3
    | some _, none => 3
    | some 0, some 1 => 1
    | some 1, some 0 => 1
    | some 1, some 2 => 1
    | some 2, some 1 => 1
    | some 0, some 2 => 2
    | some 2, some 0 => 2
    | _, _ => 0,
    by intro u v; cases u with
      | none => cases v with
        | none => rfl
        | some j => fin_cases j <;> rfl
      | some i => cases v with
        | none => fin_cases i <;> rfl
        | some j => fin_cases i <;> fin_cases j <;> rfl⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the 0–1 weighted theorems
(Corollary 3.2, Theorem 4.4, Corollary 6.1(4)–(5), Corollary 6.2(1)–(2)) on `Fin 3`. -/
theorem exists_nondegenerate_zeroOne_instance :
    ∃ (w : Sym2 (Option (Fin 3)) → ℝ) (ε δ : ℝ) (M : ℕ),
      IsZeroOneWeight w ∧
      2 ≤ Fintype.card (Fin 3) ∧
      (∀ i : Fin 3, ¬ IsNullPlayer (mcstSavingGame w) i) ∧
      (∀ i : Fin 3, ¬ IsDummyCostPlayer (mcstGame w) i) ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      ((Fintype.card (Fin 3) : ℝ) ^ 2 * ((Fintype.card (Fin 3) : ℝ) - 1) ^ 4 *
        Real.log (2 * (Fintype.card (Fin 3) : ℝ) / δ)) / (2 * ε ^ 2) ≤ (M : ℝ) := by
  let w := threePlayerZeroOneWeight
  have hw01 : IsZeroOneWeight w := by
    rw [isZeroOneWeight_iff]
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      cases u <;> cases v <;> simp [w, threePlayerZeroOneWeight]
  have hnonnull : ∀ i : Fin 3, ¬ IsNullPlayer (mcstSavingGame w) i := by
    intro i
    rw [not_isNullPlayer_mcstSavingGame_iff]
    fin_cases i
    · exact ⟨1, by decide, Or.inl (by norm_num [w, threePlayerZeroOneWeight])⟩
    · exact ⟨0, by decide, Or.inl (by norm_num [w, threePlayerZeroOneWeight])⟩
    · exact ⟨0, by decide, Or.inl (by norm_num [w, threePlayerZeroOneWeight])⟩
  have hnondummy : ∀ i : Fin 3, ¬ IsDummyCostPlayer (mcstGame w) i := fun i =>
    mt (mcstSavingGame_null_iff_dummy w i).mpr (hnonnull i)
  obtain ⟨M, hM⟩ := exists_nat_ge
    (((Fintype.card (Fin 3) : ℝ) ^ 2 * ((Fintype.card (Fin 3) : ℝ) - 1) ^ 4 *
      Real.log (2 * (Fintype.card (Fin 3) : ℝ) / (1 / 2 : ℝ))) / (2 * (1 / 2 : ℝ) ^ 2))
  exact ⟨w, 1 / 2, 1 / 2, M, hw01, by simp, hnonnull, hnondummy,
    by norm_num, by norm_num, by norm_num, hM⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the general non-negative weighted
theorems (Theorem 4.5, Corollary 4.6, Theorem 4.7, Corollary 6.2(3)–(4)) on `Fin 3`, with
genuinely non-binary weights (`¬ IsZeroOneWeight w`) and `2 ≤ numPosWeights w`. -/
theorem exists_nondegenerate_nonneg_instance :
    ∃ (w : Sym2 (Option (Fin 3)) → ℝ) (ε δ : ℝ) (M : ℕ),
      IsNonnegWeight w ∧
      ¬ IsZeroOneWeight w ∧
      2 ≤ numPosWeights w ∧
      2 ≤ Fintype.card (Fin 3) ∧
      (∀ i : Fin 3, ¬ IsNullPlayer (mcstSavingGame w) i) ∧
      (∀ i : Fin 3, ¬ IsDummyCostPlayer (mcstGame w) i) ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      ((Fintype.card (Fin 3) : ℝ) ^ 2 * ((Fintype.card (Fin 3) : ℝ) - 1) ^ 4 *
        Real.log (2 * (Fintype.card (Fin 3) : ℝ) * (numPosWeights w : ℝ) / δ)) /
        (2 * ε ^ 2) ≤ (M : ℝ) := by
  let w := threePlayerMultiWeight
  have hwnonneg : IsNonnegWeight w := by
    rw [isNonnegWeight_iff]
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | none => cases v with
        | none => norm_num [w, threePlayerMultiWeight]
        | some j => fin_cases j <;> norm_num [w, threePlayerMultiWeight]
      | some i => cases v with
        | none => fin_cases i <;> norm_num [w, threePlayerMultiWeight]
        | some j => fin_cases i <;> fin_cases j <;> norm_num [w, threePlayerMultiWeight]
  have hnot01 : ¬ IsZeroOneWeight w := by
    intro h01
    have hval := h01.root (0 : Fin 3)
    have heq : w s(none, some (0 : Fin 3)) = 2 := rfl
    rw [heq] at hval
    norm_num at hval
  have hH2 : 2 ≤ numPosWeights w := by
    have h1mem : (1 : ℝ) ∈ posEdgeWeights w := by
      rw [mem_posEdgeWeights_iff]
      refine ⟨s(some (0 : Fin 3), some (1 : Fin 3)), ?_, rfl, by norm_num⟩
      simp [Sym2.mk_isDiag_iff]
    have h2mem : (2 : ℝ) ∈ posEdgeWeights w := by
      rw [mem_posEdgeWeights_iff]
      refine ⟨s(none, some (0 : Fin 3)), ?_, rfl, by norm_num⟩
      simp [Sym2.mk_isDiag_iff]
    have hsub : ({1, 2} : Finset ℝ) ⊆ posEdgeWeights w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({1, 2} : Finset ℝ).card ≤ numPosWeights w := card_le_numPosWeights hsub
    rw [Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)] at hcard
    exact hcard
  have hnonnull : ∀ i : Fin 3, ¬ IsNullPlayer (mcstSavingGame w) i := by
    intro i
    rw [not_isNullPlayer_mcstSavingGame_iff]
    fin_cases i
    · exact ⟨1, by decide, Or.inl (by norm_num [w, threePlayerMultiWeight])⟩
    · exact ⟨0, by decide, Or.inl (by norm_num [w, threePlayerMultiWeight])⟩
    · exact ⟨1, by decide, Or.inl (by norm_num [w, threePlayerMultiWeight])⟩
  have hnondummy : ∀ i : Fin 3, ¬ IsDummyCostPlayer (mcstGame w) i := fun i =>
    mt (mcstSavingGame_null_iff_dummy w i).mpr (hnonnull i)
  obtain ⟨M, hM⟩ := exists_nat_ge
    (((Fintype.card (Fin 3) : ℝ) ^ 2 * ((Fintype.card (Fin 3) : ℝ) - 1) ^ 4 *
      Real.log (2 * (Fintype.card (Fin 3) : ℝ) * (numPosWeights w : ℝ) / (1 / 2 : ℝ))) /
      (2 * (1 / 2 : ℝ) ^ 2))
  exact ⟨w, 1 / 2, 1 / 2, M, hwnonneg, hnot01, hH2, by simp, hnonnull, hnondummy,
    by norm_num, by norm_num, by norm_num, hM⟩

end Papers.arxiv_2603_22843
