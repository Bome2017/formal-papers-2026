module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.AugmentedCovering

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extension to $\mathbb{R}$ and Proof of Main Counterexample Theorem (`thm:Lason-counterex`)

This module completes Subsection 4.8 (`sec:extend`) of Salo–Vukusic–Wilson (`arXiv:2610.28376v1`)
under standard Lean axioms:

- Telescoping convergence of `(realConstrFun k)` in `ColouringSpace` to a measurable limit
  colouring `realLimitColouring` satisfying $d_{\mathbb{R}}(f, f_k) \le \Delta_{k+1}$.
- Localization of any putative abelian square of `realLimitColouring` inside `augState M 0` and
  replay along micro-steps to `stageEnd M`.
- Proof that `realLimitColouring` avoids abelian squares on all of $\mathbb{R}$
  (`thm_Lason_counterex_avoid`, `thm_Lason_counterex`, `thm_Lason_counterex_measure`).

## Main declarations

- `Papers.«arxiv-2610.28376».realLimitColouring`,
  `Papers.«arxiv-2610.28376».measurable_realLimitColouring`,
  `Papers.«arxiv-2610.28376».tendsto_realConstrFun`,
  `Papers.«arxiv-2610.28376».distReal_realLimitColouring_le`: measurable limit colouring on
  $\mathbb{R}$ and $d_{\mathbb{R}}$-tail bound.
- `Papers.«arxiv-2610.28376».thm_Lason_counterex_avoid`,
  `Papers.«arxiv-2610.28376».thm_Lason_counterex`,
  `Papers.«arxiv-2610.28376».thm_Lason_counterex_measure`: existence of a measurable
  $3$-colouring of $\mathbb{R}$ avoiding abelian squares (`thm:Lason-counterex`).

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Section 1 and Subsection 4.8
  (`sec:extend`, `thm:Lason-counterex`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Convergence of `realConstrFun` to `realLimitColouring` -/

theorem realConstrFun_distReal_step (k : ℕ) :
    distReal (realConstrFun (k + 1)) (realConstrFun k) ≤ ENNReal.ofReal (deltaSeq (k + 1)) := by
  rw [realConstrFun_def, realConstrFun_def, realConstrState_g_succ]
  exact stepConstrState_distReal k (realConstrState k)

theorem exists_realLimitColouring :
    ∃ gLim : ℝ → Colour, ∃ hgLim : Measurable gLim,
      Tendsto (fun k ↦
        ColouringSpace.mk (realConstrFun k) (measurable_realConstrFun k).nullMeasurable)
        atTop (𝓝 (ColouringSpace.mk gLim hgLim.nullMeasurable)) ∧
        ∀ k, distReal gLim (realConstrFun k) ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
  exists_measurable_limit_of_distReal_step_le (fun k ↦ (measurable_realConstrFun k).nullMeasurable)
    realConstrFun_distReal_step

/-- Borel measurable (hence Lebesgue measurable) limit three-colouring
$f = \lim_{k \to \infty} f_k : \mathbb{R} \to \{R, G, B\}$ avoiding abelian squares on
$\mathbb{R}$ (`thm:Lason-counterex`). -/
noncomputable def realLimitColouring : ℝ → Colour :=
  exists_realLimitColouring.choose

/-- Borel measurability (hence Lebesgue measurability) of `realLimitColouring`. -/
theorem measurable_realLimitColouring : Measurable realLimitColouring :=
  exists_realLimitColouring.choose_spec.choose

/-- Convergence of `(realConstrFun k)` to `realLimitColouring` in `ColouringSpace`
($\mathcal{M}$). -/
theorem tendsto_realConstrFun :
    Tendsto (fun k ↦
      ColouringSpace.mk (realConstrFun k) (measurable_realConstrFun k).nullMeasurable)
      atTop (𝓝 (ColouringSpace.mk realLimitColouring
        measurable_realLimitColouring.nullMeasurable)) :=
  exists_realLimitColouring.choose_spec.choose_spec.1

/-- Tail $d_{\mathbb{R}}$ distance bound $d_{\mathbb{R}}(f, f_k) \le \Delta_{k+1}$ for the
$\mathbb{R}$ construction. -/
theorem distReal_realLimitColouring_le (k : ℕ) :
    distReal realLimitColouring (realConstrFun k) ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
  exists_realLimitColouring.choose_spec.choose_spec.2 k

/-! ### Localization of abelian squares and replay along `augState` -/

private lemma deltaTail_one_lt_half : deltaTail 1 < 1 / 2 := by
  have h := deltaTail_succ_lt_div_400 0
  rw [deltaSeq_zero] at h
  linarith

private lemma two_pow_ge_four {n : ℕ} (hn : 2 ≤ n) : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  norm_num at h
  exact h

private lemma mem_augState0_of_mem_S0 {U : Set ℝ} {I : SquareArea} (hI : I ∈ (realConstrState 0).S)
    {M : ℕ} (hM : 1 ≤ M) (hU : U ⊆ expandIcc I.set (deltaTail 1)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ hm_lt : m + 1 < (augState M 0 (stageOf_zero_le M)).S.length,
      U ⊆ expandIcc ((augState M 0 (stageOf_zero_le M)).S[m]'(by omega)).set (deltaTail 1) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hI
  have h0 : stageOf 0 = 0 := stageOf_zero
  have hS : (augState M 0 (stageOf_zero_le M)).S =
      leftSeg 5 M ++ (realConstrState 0).S ++ rightSeg 5 M := by
    simpa only [h0, Nat.sub_zero] using augState_S M 0 (stageOf_zero_le M)
  have hLlen : (leftSeg 5 M).length = M := leftSeg_length 5 M
  have hRlen : (rightSeg 5 M).length = M := rightSeg_length 5 M
  have hm_lt : (leftSeg 5 M).length + q + 1 < (augState M 0 (stageOf_zero_le M)).S.length := by
    rw [hS, List.length_append, List.length_append]
    omega
  refine ⟨(leftSeg 5 M).length + q, by omega, hm_lt, ?_⟩
  simpa only [getElem_append_mid (leftSeg 5 M) (realConstrState 0).S (rightSeg 5 M) hS hq]
    using hU

private lemma realLimit_abelianSquare_init_loc {U : Set ℝ}
    (hU_sq : IsAbelianSquare realLimitColouring U) :
    ∃ B : ℕ, 2 ≤ B ∧ (∀ t ∈ U, -(2 : ℝ) ^ B + 1 / 2 ≤ t ∧ t ≤ (2 : ℝ) ^ B - 1 / 2) ∧
      ∀ M : ℕ, B + 1 ≤ M →
        ∃ m : ℕ, 1 ≤ m ∧ ∃ hm_lt : m + 1 < (augState M 0 (stageOf_zero_le M)).S.length,
          U ⊆ expandIcc ((augState M 0 (stageOf_zero_le M)).S[m]'(by omega)).set (deltaTail 1) := by
  have hdist0 : distReal realLimitColouring dyadicBaseColouring ≤ ENNReal.ofReal (deltaTail 1) := by
    rw [← realConstrState_zero_g, ← realConstrFun_def]
    exact distReal_realLimitColouring_le 0
  have hloc := exists_subset_baseInterval_of_isAbelianSquare
    measurable_realLimitColouring.nullMeasurable (deltaTail_nonneg 1) deltaTail_one_lt_half
    hdist0 hU_sq
  have hδ1_lt : deltaTail 1 < 1 / 2 := deltaTail_one_lt_half
  have hδ1_nn : 0 ≤ deltaTail 1 := deltaTail_nonneg 1
  rcases hloc with hC | ⟨i₀, hi2, hL | hR⟩
  · refine ⟨2, le_rfl, fun t ht ↦ ?_, fun M hM ↦ ?_⟩
    · have ht' := hC ht
      rw [expandIcc_Icc (by norm_num : (-1 : ℝ) ≤ 2)] at ht'
      norm_num
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    · refine mem_augState0_of_mem_S0 (I := realCenterArea) ?_ (by omega) ?_
      · rw [realConstrState_zero_S, realInitCovering_def]
        simp
      · simpa only [SquareArea.set_eq, realCenterArea_x, realCenterArea_y] using hC
  · refine ⟨i₀, hi2, fun t ht ↦ ?_, fun M hM ↦ ?_⟩
    · have hpow_lt : -(2 : ℝ) ^ i₀ + 1 ≤ -(2 : ℝ) ^ (i₀ - 1) + 1 := by
        have : (2 : ℝ) ^ (i₀ - 1) ≤ (2 : ℝ) ^ i₀ := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hpow1 : (2 : ℝ) ≤ (2 : ℝ) ^ (i₀ - 1) := by
        have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i₀ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h; exact h
      have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ i₀ := two_pow_ge_four hi2
      have ht' := hL ht
      rw [expandIcc_Icc hpow_lt] at ht'
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    · have hU_ld : U ⊆ expandIcc (leftDummy i₀).set (deltaTail 1) := by
        simpa [SquareArea.set_eq, leftDummy_x, leftDummy_y] using hL
      have h4 : i₀ = 2 ∨ i₀ = 3 ∨ i₀ = 4 ∨ 5 ≤ i₀ := by omega
      rcases h4 with rfl | rfl | rfl | hi5
      · refine mem_augState0_of_mem_S0 ?_ (by omega) hU_ld
        rw [realConstrState_zero_S, realInitCovering_def]; simp
      · refine mem_augState0_of_mem_S0 ?_ (by omega) hU_ld
        rw [realConstrState_zero_S, realInitCovering_def]; simp
      · refine mem_augState0_of_mem_S0 ?_ (by omega) hU_ld
        rw [realConstrState_zero_S, realInitCovering_def]; simp
      · have h0 : stageOf 0 = 0 := stageOf_zero
        have hS : (augState M 0 (stageOf_zero_le M)).S =
            leftSeg 5 M ++ (realConstrState 0).S ++ rightSeg 5 M := by
          simpa only [h0, Nat.sub_zero] using augState_S M 0 (stageOf_zero_le M)
        obtain ⟨q, hq, hEq⟩ := leftSeg_exists_getElem (a := 5) (d := M - 1) hi5 (by omega)
        have hM1 : M = (M - 1) + 1 := by omega
        have hL_eq : leftSeg 5 M = leftDummy (5 + (M - 1)) :: leftSeg 5 (M - 1) := by
          conv_lhs => rw [hM1]
          exact leftSeg_succ 5 (M - 1)
        have hq1_lt : q + 1 < (leftSeg 5 M).length := by
          rw [hL_eq, List.length_cons]
          exact Nat.succ_lt_succ hq
        have hq1_eq : (leftSeg 5 M)[q + 1]'hq1_lt = leftDummy i₀ := by
          have h1 : (leftSeg 5 M)[q + 1]'hq1_lt =
              (leftDummy (5 + (M - 1)) :: leftSeg 5 (M - 1))[q + 1]'(by
                rw [List.length_cons]; exact Nat.succ_lt_succ hq) := by
            congr 1
          rw [h1, List.getElem_cons_succ, hEq]
        have hS0_pos : 1 ≤ ((realConstrState 0).S ++ rightSeg 5 M).length := by
          have := (realConstrState 0).hlen
          simp; omega
        have hm_lt : q + 1 + 1 < (augState M 0 (stageOf_zero_le M)).S.length := by
          rw [hS, List.append_assoc, List.length_append]
          omega
        refine ⟨q + 1, by omega, hm_lt, ?_⟩
        have hget : (augState M 0 (stageOf_zero_le M)).S[q + 1]'(by omega) = leftDummy i₀ := by
          have h1 : (augState M 0 (stageOf_zero_le M)).S[q + 1]'(by omega) =
              (leftSeg 5 M ++ ((realConstrState 0).S ++ rightSeg 5 M))[q + 1]'(by
                rw [← List.append_assoc, ← hS]; omega) := by
            congr 1; rw [hS, List.append_assoc]
          rw [h1, List.getElem_append_left hq1_lt, hq1_eq]
        rwa [hget]
  · refine ⟨i₀, hi2, fun t ht ↦ ?_, fun M hM ↦ ?_⟩
    · have hpow_lt : (2 : ℝ) ^ (i₀ - 1) - 1 ≤ (2 : ℝ) ^ i₀ - 1 := by
        have : (2 : ℝ) ^ (i₀ - 1) ≤ (2 : ℝ) ^ i₀ := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hpow1 : (2 : ℝ) ≤ (2 : ℝ) ^ (i₀ - 1) := by
        have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i₀ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h; exact h
      have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ i₀ := two_pow_ge_four hi2
      have ht' := hR ht
      rw [expandIcc_Icc hpow_lt] at ht'
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    · have hU_rd : U ⊆ expandIcc (rightDummy i₀).set (deltaTail 1) := by
        simpa [SquareArea.set_eq, rightDummy_x, rightDummy_y] using hR
      have h4 : i₀ = 2 ∨ i₀ = 3 ∨ i₀ = 4 ∨ 5 ≤ i₀ := by omega
      rcases h4 with rfl | rfl | rfl | hi5
      · refine mem_augState0_of_mem_S0 ?_ (by omega) hU_rd
        rw [realConstrState_zero_S, realInitCovering_def]; simp
      · refine mem_augState0_of_mem_S0 ?_ (by omega) hU_rd
        rw [realConstrState_zero_S, realInitCovering_def]; simp
      · refine mem_augState0_of_mem_S0 ?_ (by omega) hU_rd
        rw [realConstrState_zero_S, realInitCovering_def]; simp
      · have h0 : stageOf 0 = 0 := stageOf_zero
        have hS : (augState M 0 (stageOf_zero_le M)).S =
            leftSeg 5 M ++ (realConstrState 0).S ++ rightSeg 5 M := by
          simpa only [h0, Nat.sub_zero] using augState_S M 0 (stageOf_zero_le M)
        obtain ⟨q, hq, hEq⟩ := rightSeg_exists_getElem (a := 5) (d := M - 1) hi5 (by omega)
        have hM1 : M = (M - 1) + 1 := by omega
        have hR_eq : rightSeg 5 M = rightSeg 5 (M - 1) ++ [rightDummy (5 + (M - 1))] := by
          conv_lhs => rw [hM1]
          exact rightSeg_succ 5 (M - 1)
        have hRm1 : (rightSeg 5 (M - 1)).length = M - 1 := rightSeg_length 5 (M - 1)
        have hRlen : (rightSeg 5 M).length = M := rightSeg_length 5 M
        have hLlen : (leftSeg 5 M).length = M := leftSeg_length 5 M
        have hq_lt : q < (rightSeg 5 M).length := by omega
        have hq_eq : (rightSeg 5 M)[q]'hq_lt = rightDummy i₀ := by
          have h1 : (rightSeg 5 M)[q]'hq_lt =
              (rightSeg 5 (M - 1) ++ [rightDummy (5 + (M - 1))])[q]'(by
                rw [List.length_append, List.length_singleton]; omega) := by
            congr 1
          rw [h1, List.getElem_append_left hq, hEq]
        let base := (leftSeg 5 M).length + (realConstrState 0).S.length
        have hbase_def : base = (leftSeg 5 M).length + (realConstrState 0).S.length := rfl
        have hbase_pos : 1 ≤ base := by omega
        have hm_lt : base + q + 1 < (augState M 0 (stageOf_zero_le M)).S.length := by
          rw [hS, List.length_append, List.length_append]
          omega
        refine ⟨base + q, by omega, hm_lt, ?_⟩
        have hget : (augState M 0 (stageOf_zero_le M)).S[base + q]'(by omega) = rightDummy i₀ := by
          have h1 : (augState M 0 (stageOf_zero_le M)).S[base + q]'(by omega) =
              ((leftSeg 5 M ++ (realConstrState 0).S) ++ rightSeg 5 M)[base + q]'(by
                rw [← hS]; omega) := by
            congr 1
          have hlen_pre : (leftSeg 5 M ++ (realConstrState 0).S).length = base := by
            simp [base]
          rw [h1, List.getElem_append_right (by omega)]
          simpa only [hlen_pre, Nat.add_sub_cancel_left] using hq_eq
        rwa [hget]

private lemma realLimit_abelianSquare_stageEnd_loc {U : Set ℝ}
    (hU_sq : IsAbelianSquare realLimitColouring U) {B M : ℕ} (hB : 2 ≤ B) (hM : B + 1 ≤ M)
    (hU_box : ∀ t ∈ U, -(2 : ℝ) ^ B + 1 / 2 ≤ t ∧ t ≤ (2 : ℝ) ^ B - 1 / 2)
    (hinit : ∃ m : ℕ, 1 ≤ m ∧ ∃ hm_lt : m + 1 < (augState M 0 (stageOf_zero_le M)).S.length,
      U ⊆ expandIcc ((augState M 0 (stageOf_zero_le M)).S[m]'(by omega)).set (deltaTail 1)) :
    ∀ k : ℕ, ∀ hk_le : k ≤ stageEnd M,
      ∃ m : ℕ, 1 ≤ m ∧
        ∃ hm_lt : m + 1 < (augState M k (stageOf_le_of_le_stageEnd hk_le)).S.length,
          U ⊆ expandIcc
            ((augState M k (stageOf_le_of_le_stageEnd hk_le)).S[m]'(by omega)).set
            (deltaTail (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact hinit
  | succ k ih =>
    intro hk1_le
    have hk_lt : k < stageEnd M := by omega
    have hk_le : k ≤ stageEnd M := hk_lt.le
    have hk_of : stageOf k ≤ M := stageOf_le_of_le_stageEnd hk_le
    have hk1_of : stageOf (k + 1) ≤ M := stageOf_le_of_le_stageEnd hk1_le
    obtain ⟨m, hm1, hm_lt, hUm⟩ := ih hk_le
    let L := leftSeg (stageOf k + 5) (M - stageOf k)
    let R := rightSeg (stageOf k + 5) (M - stageOf k)
    have hS : (augState M k hk_of).S = L ++ (realConstrState k).S ++ R := augState_S M k hk_of
    let c0 : StepChoice (realConstrState k).S := (chooseStep k (realConstrState k)).choice
    let c' : StepChoice (augState M k hk_of).S := shiftChoice L R hS c0
    have hc'_fun : c'.nextFun (augState M k hk_of) = realConstrFun (k + 1) := by
      have hg : (augState M k hk_of).g = (realConstrState k).g :=
        (augState_g M k hk_of).trans (realConstrFun_def k)
      rw [shiftChoice_nextFun L R hg hS c0, ← stepConstrState_g k (realConstrState k),
        ← realConstrState_g_succ k, realConstrFun_def]
    have hc'_list : c'.nextList k = (augState M (k + 1) hk1_of).S := by
      rw [shiftChoice_nextList k L R hS c0, ← stepConstrState_S k (realConstrState k),
        ← augState_S_step hk_lt hk1_of]
    have hdist : distReal realLimitColouring (c'.nextFun (augState M k hk_of)) ≤
        ENNReal.ofReal (deltaTail (k + 2)) := by
      rw [hc'_fun]
      exact distReal_realLimitColouring_le (k + 1)
    have hU_bd : U ⊆ Icc ((augState M k hk_of).S[0]'(by
          have := (augState M k hk_of).hlen; omega)).y
        ((augState M k hk_of).S[(augState M k hk_of).S.length - 1]'(by
          have := (augState M k hk_of).hlen; omega)).x := by
      obtain ⟨h0, hlast⟩ := augState_endpoints M k hk_of
      rw [h0, hlast, leftDummy_y, rightDummy_x, show M + 4 - 1 = M + 3 by omega]
      intro t ht
      obtain ⟨htL, htR⟩ := hU_box t ht
      have hpow : 2 * (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (M + 3) := by
        have h1 : (2 : ℝ) ^ (B + 1) ≤ (2 : ℝ) ^ (M + 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by rw [pow_succ']
        linarith
      have hpowB : (4 : ℝ) ≤ (2 : ℝ) ^ B := two_pow_ge_four hB
      exact ⟨by linarith, by linarith⟩
    have hstep := c'.nextList_step_abelianSquare (augState M k hk_of)
      measurable_realLimitColouring.nullMeasurable hU_sq hdist hU_bd hm1 hm_lt hUm
    simpa only [hc'_list] using hstep

/-! ### Main Theorem (`thm:Lason-counterex`) -/

/-- **Theorem (`thm:Lason-counterex`)**: The limit colouring `realLimitColouring` avoids abelian
squares on all of $\mathbb{R}$. -/
theorem thm_Lason_counterex_avoid : AvoidsAbelianSquares realLimitColouring := by
  rw [avoidsAbelianSquares_def]
  intro U hU_sq
  obtain ⟨mU, lU, hlU, hU_eq, -⟩ := hU_sq.exists_mid_len
  have hmU_mem : mU ∈ U := by rw [hU_eq]; exact ⟨by linarith, by linarith⟩
  obtain ⟨B, hB2, hU_box, hinit⟩ := realLimit_abelianSquare_init_loc hU_sq
  have hlen_bound : ∀ M : ℕ, B + 1 ≤ M →
      intervalLength U ≤ 3 / (M + 1 : ℝ) + 2 * deltaTail (M + 1) := by
    intro M hM
    obtain ⟨p, hp1, hp_lt, hUp⟩ :=
      realLimit_abelianSquare_stageEnd_loc hU_sq hB2 hM hU_box (hinit M hM)
        (stageEnd M) le_rfl
    have hof : stageOf (stageEnd M) = M := stageOf_stageEnd M
    have hS_eq : (augState M (stageEnd M) (stageOf_le_of_le_stageEnd le_rfl)).S =
        leftDummy (M + 4) :: ((macroStage M).st.S ++ [rightDummy (M + 4)]) := by
      rw [augState_S, hof, Nat.sub_self, leftSeg_zero, rightSeg_zero,
        List.nil_append, List.append_nil, realConstrState_stageEnd_S]
    let ms := (macroStage M).st
    let q := p - 1
    have hms_len : ms.S.length = (macroStage M).st.S.length := rfl
    have hq_def : q = p - 1 := rfl
    have hq_lt : q < ms.S.length := by
      have hp_lt' := hp_lt
      rw [hS_eq, List.length_cons, List.length_append, List.length_singleton] at hp_lt'
      omega
    have hIp_eq : (augState M (stageEnd M) (stageOf_le_of_le_stageEnd le_rfl)).S[p]'(by omega) =
        ms.S[q]'hq_lt := by
      have h1 : (augState M (stageEnd M) (stageOf_le_of_le_stageEnd le_rfl)).S[p]'(by omega) =
          (leftDummy (M + 4) :: (ms.S ++ [rightDummy (M + 4)]))[p]'(by
            rw [← hS_eq]; omega) := by
        congr 1
      have h2 : p = q + 1 := by omega
      rw [h1]
      simp only [h2, List.getElem_cons_succ]
      exact List.getElem_append_left hq_lt
    rw [hIp_eq] at hUp
    have hdelta_le1 : deltaTail (stageEnd M + 1) ≤ deltaTail 1 :=
      deltaTail_antitone (by omega)
    have hdelta_half : deltaTail (stageEnd M + 1) < 1 / 2 :=
      hdelta_le1.trans_lt deltaTail_one_lt_half
    have hpow_big : 8 * (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (M + 2) := by
      have h1 : (2 : ℝ) ^ (B + 3) ≤ (2 : ℝ) ^ (M + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (B + 3) = 8 * (2 : ℝ) ^ B := by rw [pow_add]; ring
      linarith
    have hpow_B : (4 : ℝ) ≤ (2 : ℝ) ^ B := two_pow_ge_four hB2
    have hq_not_zero : q ≠ 0 := by
      intro hq0
      have hfirst : ms.S[0]'(by have := ms.hlen; omega) = leftDummy (M + 3) :=
        (macroStage M).hfirst
      have hq_eq : ms.S[q]'hq_lt = leftDummy (M + 3) := by simpa only [hq0] using hfirst
      have ht_mem := hUp hmU_mem
      rw [hq_eq, SquareArea.set_eq, leftDummy_x, leftDummy_y,
        show M + 3 - 1 = M + 2 by omega,
        expandIcc_Icc (by
          have : (2 : ℝ) ^ (M + 2) ≤ (2 : ℝ) ^ (M + 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith)] at ht_mem
      have ht_box := hU_box mU hmU_mem
      linarith [ht_mem.2, ht_box.1]
    have hq_not_last : q ≠ ms.S.length - 1 := by
      intro hq_last
      have hlast : ms.S[ms.S.length - 1]'(by have := ms.hlen; omega) = rightDummy (M + 3) :=
        (macroStage M).hlast
      have hq_eq : ms.S[q]'hq_lt = rightDummy (M + 3) := by
        simpa only [hq_last] using hlast
      have ht_mem := hUp hmU_mem
      rw [hq_eq, SquareArea.set_eq, rightDummy_x, rightDummy_y,
        show M + 3 - 1 = M + 2 by omega,
        expandIcc_Icc (by
          have : (2 : ℝ) ^ (M + 2) ≤ (2 : ℝ) ^ (M + 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith)] at ht_mem
      have ht_box := hU_box mU hmU_mem
      linarith [ht_mem.1, ht_box.2]
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_not_zero
    have hq_int : q + 1 < ms.S.length := by omega
    have hM_lt : (ms.S[q]'hq_lt).x < (ms.S[q]'hq_lt).y :=
      (ms.hS.valid_getElem q hq_lt).lt
    have hfin : volume (Icc ((ms.S[q]'hq_lt).x - deltaTail (stageEnd M + 1))
        ((ms.S[q]'hq_lt).y + deltaTail (stageEnd M + 1))) ≠ ⊤ :=
      measure_Icc_lt_top.ne
    have hmr : intervalLength U ≤
        (ms.S[q]'hq_lt).length + 2 * deltaTail (stageEnd M + 1) := by
      rw [SquareArea.set_eq, expandIcc_Icc hM_lt.le] at hUp
      have h := measureReal_mono hUp hfin
      rw [Real.volume_real_Icc_of_le (by linarith [deltaTail_nonneg (stageEnd M + 1)])] at h
      rw [intervalLength_def, SquareArea.length_eq]
      linarith
    have hlen_ms : (ms.S[q]'hq_lt).length ≤ 3 / (M + 1 : ℝ) :=
      (le_interiorMaxLen hq1 hq_int).trans (macroStage M).hlen_max
    have htail_le : deltaTail (stageEnd M + 1) ≤ deltaTail (M + 1) :=
      deltaTail_antitone (by have := le_stageEnd M; omega)
    linarith
  have htend_three : Tendsto (fun M : ℕ ↦ 3 / ((M : ℝ) + 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun M : ℕ ↦ (M : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  have htend_delta : Tendsto (fun M : ℕ ↦ 2 * deltaTail (M + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_deltaTail_zero.comp (tendsto_add_atTop_nat 1)).const_mul 2
  have htend_zero : Tendsto (fun M : ℕ ↦ 3 / ((M : ℝ) + 1) + 2 * deltaTail (M + 1))
      atTop (𝓝 0) := by
    simpa using htend_three.add htend_delta
  have hle_zero : intervalLength U ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend_zero
      (eventually_atTop.mpr ⟨B + 1, hlen_bound⟩)
  exact absurd hle_zero (not_le_of_gt hU_sq.intervalLength_pos)

/-- **Theorem (`thm:Lason-counterex`)**: There exists a Borel measurable (hence Lebesgue
measurable) three-colouring $f : \mathbb{R} \to \{R, G, B\}$ that avoids abelian squares on
$\mathbb{R}$. -/
theorem thm_Lason_counterex :
    ∃ f : ℝ → Colour, Measurable f ∧ AvoidsAbelianSquares f :=
  ⟨realLimitColouring, measurable_realLimitColouring, thm_Lason_counterex_avoid⟩

/-- Unfolded interval-measure formulation of **Theorem (`thm:Lason-counterex`)** (Borel
measurability implies Lebesgue measurability). -/
theorem thm_Lason_counterex_measure :
    ∃ f : ℝ → Colour, Measurable f ∧
      ∀ m l : ℝ, 0 < l →
        ∃ X : Colour,
          volume (f ⁻¹' {X} ∩ Icc (m - l) m) ≠ volume (f ⁻¹' {X} ∩ Icc m (m + l)) :=
  ⟨realLimitColouring, measurable_realLimitColouring,
    (avoidsAbelianSquares_iff_forall_mid_len realLimitColouring).mp thm_Lason_counterex_avoid⟩

end Papers.arxiv_2610_28376
