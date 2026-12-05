module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang, Lilu Zhao, "A converse to
   the Erdős-Fuchs theorem", arXiv:2609.27673v1, https://arxiv.org/abs/2609.27673v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27673.BoundedDifferencesEst

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Tail Bound, Almost-Sure Asymptotic, and Converse to the Erdős-Fuchs Theorem

This module formalizes Section 4 and the main theorem of Quan-Hui Yang and Lilu Zhao,
*A converse to the Erdős-Fuchs theorem* (`arXiv:2609.27673`):

1. **Exponential tail inequality (`prob_pairSquareCount_sub_pi_mul_ge_le`)**: for every real
   `N ≥ 16` and every `t > 0`,
   `ℙ(|S(N) - π N / 4| > 4 + t) ≤ 2 exp(-2 t² / (C₀ √N))`,
   deduced from `bounded_differences_inequality`, `expectation_pairSquareCount_sub_le`, and
   `sum_coordDiffBound_sq_le` with `C₀ = coordSumSqConst = 4000`.
2. **Almost-sure asymptotic (`ae_pairSquareCount_isBigO_nat`, `ae_pairSquareCount_isBigO`)**:
   via the Borel-Cantelli lemma (`MeasureTheory.ae_eventually_notMem`), almost surely
   `S(N) = π N / 4 + O(N^{1/4} √(log N))` along both `ℕ` and `ℝ`.
3. **Main theorem (`exists_infinite_sumRepCountUpTo_isBigO`)**: instantiating the canonical
   product probability space `(canonicalProbMeasure, canonicalU)` and setting
   `a_j = ⌊x_j²⌋` yields an infinite subset `A = range a ⊆ ℕ` satisfying
   `R_A(N) = π N / 4 + O(N^{1/4} √(log N))`.

## Main declarations

- `Papers.«arxiv-2609.27673».prob_pairSquareCount_sub_pi_mul_ge_le`
- `Papers.«arxiv-2609.27673».ae_pairSquareCount_isBigO_nat`
- `Papers.«arxiv-2609.27673».ae_pairSquareCount_isBigO`
- `Papers.«arxiv-2609.27673».exists_infinite_sumRepCountUpTo_isBigO`

## Source correspondence

- `\label{lem:tail}`: `prob_pairSquareCount_sub_pi_mul_ge_le`
- `\label{prop:almost-sure}`: `ae_pairSquareCount_isBigO_nat`, `ae_pairSquareCount_isBigO`
- `\label{thm:main}`: `exists_infinite_sumRepCountUpTo_isBigO`
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27673

/-! ### 1. Exponential Tail Inequality (`\label{lem:tail}`) -/

section TailBound

private noncomputable def extUnitSeq {m : ℕ} (y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1) (k : ℕ) : ℝ :=
  if hk : k < m + 1 then (y ⟨k, hk⟩ : ℝ) else 1 / 2

private lemma extUnitSeq_mem_Ioo {m : ℕ} (y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    extUnitSeq y k ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold extUnitSeq
  split_ifs with hk
  · exact (y ⟨k, hk⟩).2
  · norm_num

private lemma measurable_pairSquareCount_extUnitSeq (m : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (hm : Real.sqrt N < 2 * ((m + 1 : ℕ) : ℝ)) :
    Measurable fun y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1 ↦
      (pairSquareCount (pairedSeq (extUnitSeq y)) N : ℝ) := by
  have hm0 : Real.sqrt (max N 0) < 2 * ((m + 1 : ℕ) : ℝ) := by rwa [max_eq_left hN]
  have heq : (fun y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1 ↦
        (pairSquareCount (pairedSeq (extUnitSeq y)) N : ℝ)) =
      fun y ↦ ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
          if pairedSeq (extUnitSeq y) i ^ 2 + pairedSeq (extUnitSeq y) j ^ 2 ≤ N then (1 : ℝ)
          else 0 := by
    ext y
    exact pairSquareCount_eq_sum_pairs (fun j ↦ lt_pairedSeq (extUnitSeq_mem_Ioo y (j / 2))) hm0
  rw [heq]
  refine Finset.measurable_sum _ fun k hk ↦ Finset.measurable_sum _ fun l hl ↦
    Finset.measurable_sum _ fun i hi ↦ Finset.measurable_sum _ fun j hj ↦ ?_
  have hcoord : ∀ idx : ℕ, idx / 2 < m + 1 →
      Measurable fun y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1 ↦ pairedSeq (extUnitSeq y) idx := by
    intro idx hidx
    have hpi : Measurable fun y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1 ↦
        extUnitSeq y (idx / 2) := by
      have hev : (fun y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1 ↦ extUnitSeq y (idx / 2)) =
          fun y ↦ (y ⟨idx / 2, hidx⟩ : ℝ) := by
        ext y
        simp only [extUnitSeq, hidx, ↓reduceDIte]
      rw [hev]
      exact measurable_subtype_coe.comp (measurable_pi_apply (⟨idx / 2, hidx⟩ : Fin (m + 1)))
    have hps : (fun y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1 ↦ pairedSeq (extUnitSeq y) idx) =
        fun y ↦ if idx % 2 = 0 then (idx : ℝ) + extUnitSeq y (idx / 2)
          else (idx : ℝ) + 1 - extUnitSeq y (idx / 2) := by
      ext y; rw [pairedSeq_def]
    rw [hps]
    split_ifs
    · exact measurable_const.add hpi
    · exact (measurable_const.add measurable_const).sub hpi
  rw [Finset.mem_range] at hk hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hi_div : i / 2 < m + 1 := by rcases hi with rfl | rfl <;> omega
  have hj_div : j / 2 < m + 1 := by rcases hj with rfl | rfl <;> omega
  have hsum_meas : Measurable fun y : Fin (m + 1) → Set.Ioo (0 : ℝ) 1 ↦
      pairedSeq (extUnitSeq y) i ^ 2 + pairedSeq (extUnitSeq y) j ^ 2 :=
    ((hcoord i hi_div).pow_const 2).add ((hcoord j hj_div).pow_const 2)
  exact Measurable.ite (measurableSet_le hsum_meas measurable_const) measurable_const
    measurable_const

/-- **Exponential tail bound** (`\label{lem:tail}`): for every `N ≥ 16` and `t > 0`,
`ℙ(|S(N) - π N / 4| > 4 + t) ≤ 2 exp(-2 t² / (C₀ √N))` where `C₀ = coordSumSqConst`. -/
theorem prob_pairSquareCount_sub_pi_mul_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} (hUi : iIndepFun U P)
    (hU : ∀ k, pdf.IsUniform (U k) (Set.Ioo (0 : ℝ) 1) P volume)
    {N : ℝ} (hN : 16 ≤ N) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 4 + t < |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) -
        Real.pi / 4 * N|} ≤
      2 * Real.exp (-2 * t ^ 2 / (coordSumSqConst * Real.sqrt N)) := by
  have hN0 : 0 ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let m : ℕ := Nat.floor (Real.sqrt N / 2)
  have hm_lt : Real.sqrt N < 2 * ((m + 1 : ℕ) : ℝ) := by
    have h1 : Real.sqrt N / 2 < ((m + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    linarith
  have hm0 : Real.sqrt (max N 0) < 2 * ((m + 1 : ℕ) : ℝ) := by rwa [max_eq_left hN0]
  let V : Fin (m + 1) → Ω → Set.Ioo (0 : ℝ) 1 := fun k ω ↦ clampUnitOpen (U k.1 ω)
  have hVm : ∀ k, AEMeasurable (V k) P := fun k ↦
    measurable_clampUnitOpen.comp_aemeasurable (hU k.1).aemeasurable
  have hVi : iIndepFun V P :=
    (hUi.precomp Fin.val_injective).comp (fun _ ↦ clampUnitOpen)
      fun _ ↦ measurable_clampUnitOpen
  let F : (Fin (m + 1) → Set.Ioo (0 : ℝ) 1) → ℝ := fun y ↦
    (pairSquareCount (pairedSeq (extUnitSeq y)) N : ℝ)
  have hFm : Measurable F := measurable_pairSquareCount_extUnitSeq m hN0 hm_lt
  let c : Fin (m + 1) → ℝ := fun k ↦ coordDiffBound N k.1
  have hbd : HasBoundedDifferences F c := by
    rw [hasBoundedDifferences_iff]
    intro k y y' hyy'
    have heq : ∀ l : ℕ, l ≠ k.1 → extUnitSeq y l = extUnitSeq y' l := by
      intro l hl
      dsimp [extUnitSeq]
      split_ifs with hlt
      · have hne : (⟨l, hlt⟩ : Fin (m + 1)) ≠ k := fun h ↦ hl (congrArg Fin.val h)
        exact congrArg Subtype.val (hyy' ⟨l, hlt⟩ hne)
      · rfl
    exact pairSquareCount_sub_le_coordDiffBound (extUnitSeq_mem_Ioo y)
      (extUnitSeq_mem_Ioo y') heq hN0
  have hae_U : ∀ᵐ ω ∂P, ∀ k : ℕ, U k ω ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    exact ((hU k).ae_iff measurableSet_Ioo.mem).mpr (ae_cond_mem measurableSet_Ioo)
  have hae_F : (fun ω ↦ F (fun k ↦ V k ω)) =ᵐ[P]
      fun ω ↦ (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) := by
    filter_upwards [hae_U] with ω hω
    have hxU : ∀ j : ℕ, (j : ℝ) < pairedVar U j ω := fun j ↦ lt_pairedSeq (hω (j / 2))
    have hxV : ∀ j : ℕ, (j : ℝ) < pairedSeq (extUnitSeq fun k ↦ V k ω) j :=
      fun j ↦ lt_pairedSeq (extUnitSeq_mem_Ioo _ (j / 2))
    dsimp [F]
    rw [pairSquareCount_eq_sum_pairs hxV hm0, pairSquareCount_eq_sum_pairs hxU hm0]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hk hl
    have hi_eq : pairedSeq (extUnitSeq fun k ↦ V k ω) i = pairedVar U i ω := by
      have hidiv : i / 2 < m + 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> omega
      rw [pairedVar_def, pairedSeq_def, pairedSeq_def]
      simp only [extUnitSeq, hidiv, ↓reduceDIte, V, coe_clampUnitOpen_of_mem (hω (i / 2))]
    have hj_eq : pairedSeq (extUnitSeq fun k ↦ V k ω) j = pairedVar U j ω := by
      have hjdiv : j / 2 < m + 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega
      rw [pairedVar_def, pairedSeq_def, pairedSeq_def]
      simp only [extUnitSeq, hjdiv, ↓reduceDIte, V, coe_clampUnitOpen_of_mem (hω (j / 2))]
    rw [hi_eq, hj_eq]
  have hE_eq : ∫ ω', F (fun k ↦ V k ω') ∂P =
      ∫ ω', (pairSquareCount (fun j ↦ pairedVar U j ω') N : ℝ) ∂P :=
    integral_congr_ae hae_F
  have hmean := expectation_pairSquareCount_sub_le hUi hU hN0
  have hsub_ae : {ω | 4 + t < |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) -
      Real.pi / 4 * N|} ≤ᵐ[P]
      {ω | t < |F (fun k ↦ V k ω) - ∫ ω', F (fun k ↦ V k ω') ∂P|} := by
    filter_upwards [hae_F] with ω hω
    intro hlt
    rw [hω, hE_eq]
    have htri : |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N| ≤
        |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) -
          ∫ ω', (pairSquareCount (fun j ↦ pairedVar U j ω') N : ℝ) ∂P| +
        |(∫ ω', (pairSquareCount (fun j ↦ pairedVar U j ω') N : ℝ) ∂P) - Real.pi / 4 * N| :=
      abs_sub_le _ _ _
    linarith
  have hm_bd : P.real {ω | 4 + t < |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) -
        Real.pi / 4 * N|} ≤
      P.real {ω | t < |F (fun k ↦ V k ω) - ∫ ω', F (fun k ↦ V k ω') ∂P|} := by
    simp only [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have hBD := bounded_differences_inequality hVm hVi hFm hbd ht.le
  have hsum_le : ∑ k : Fin (m + 1), c k ^ 2 ≤ coordSumSqConst * Real.sqrt N := by
    calc ∑ k : Fin (m + 1), c k ^ 2
        = ∑ k : Fin (m + 1), coordDiffBound N k.1 ^ 2 := rfl
      _ = ∑ k ∈ Finset.range (m + 1), coordDiffBound N k ^ 2 :=
          Fin.sum_univ_eq_sum_range (fun k ↦ coordDiffBound N k ^ 2) (m + 1)
      _ ≤ coordSumSqConst * Real.sqrt N := sum_coordDiffBound_sq_le hN1 (m + 1)
  have hsum_pos : 0 < ∑ k : Fin (m + 1), c k ^ 2 := by
    have hc0 : 0 < coordDiffBound N 0 := by
      have hR : 4 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
      have hcond : 2 * ((0 : ℕ) : ℝ) + 2 ≤ Real.sqrt N - 1 := by norm_num; linarith
      simp only [coordDiffBound_def, hcond, ↓reduceIte]
      have hδ : 0 ≤ Real.sqrt N - (2 * ((0 : ℕ) : ℝ) + 2) := by linarith
      positivity
    have hmem : coordDiffBound N 0 ^ 2 ≤ ∑ k : Fin (m + 1), c k ^ 2 := by
      change c 0 ^ 2 ≤ ∑ k : Fin (m + 1), c k ^ 2
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (m + 1)))
    exact lt_of_lt_of_le (sq_pos_of_pos hc0) hmem
  have hexp_le : Real.exp (-2 * t ^ 2 / ∑ k : Fin (m + 1), c k ^ 2) ≤
      Real.exp (-2 * t ^ 2 / (coordSumSqConst * Real.sqrt N)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : 2 * t ^ 2 / (coordSumSqConst * Real.sqrt N) ≤
        2 * t ^ 2 / ∑ k : Fin (m + 1), c k ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
    have h1 : -2 * t ^ 2 / ∑ k : Fin (m + 1), c k ^ 2 =
        -(2 * t ^ 2 / ∑ k : Fin (m + 1), c k ^ 2) := by ring
    have h2 : -2 * t ^ 2 / (coordSumSqConst * Real.sqrt N) =
        -(2 * t ^ 2 / (coordSumSqConst * Real.sqrt N)) := by ring
    linarith
  exact hm_bd.trans (hBD.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))

end TailBound

/-! ### 2. Almost-Sure Asymptotic (`\label{prop:almost-sure}`) -/

section AlmostSure

private lemma two_le_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 16 := by
    calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 3 * 3 := mul_lt_mul hexp1 hexp1.le (Real.exp_pos 1) zero_le_three
      _ < 16 := by norm_num
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) (by linarith)

private lemma two_le_rpow_quarter_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    2 ≤ x ^ ((1 : ℝ) / 4) := by
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    norm_num
  calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := h16.symm
    _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)

/-- **Almost-sure asymptotic along `ℕ`** (`\label{prop:almost-sure}`):
with probability one, `S(N) = π N / 4 + O(N^{1/4} √(log N))` as `N → ∞` over `ℕ`. -/
theorem ae_pairSquareCount_isBigO_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} (hUi : iIndepFun U P)
    (hU : ∀ k, pdf.IsUniform (U k) (Set.Ioo (0 : ℝ) 1) P volume) :
    ∀ᵐ ω ∂P,
      (fun N : ℕ ↦ (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N)
        =O[Filter.atTop]
        fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N) := by
  let tSeq (N : ℕ) : ℝ :=
    Real.sqrt coordSumSqConst * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ))
  let bad (N : ℕ) : Set Ω :=
    {ω | 16 ≤ N ∧
      4 + tSeq N < |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N|}
  have hbound : ∀ N : ℕ, P (bad N) ≤ ENNReal.ofReal (2 / (N : ℝ) ^ 2) := by
    intro N
    by_cases hN : 16 ≤ N
    · have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog : 2 ≤ Real.log (N : ℝ) := two_le_log_of_sixteen_le hN_real
      have hq : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := two_le_rpow_quarter_of_sixteen_le hN_real
      have ht_pos : 0 < tSeq N := by
        have hc0 : 0 < Real.sqrt coordSumSqConst := by rw [coordSumSqConst_def]; norm_num
        have hsqlog : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
        dsimp [tSeq]
        positivity
      have hbad_eq : bad N = {ω | 4 + tSeq N <
          |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N|} := by
        ext ω
        simp only [bad, Set.mem_ofPred_eq, hN, true_and]
      have htail := prob_pairSquareCount_sub_pi_mul_ge_le hUi hU hN_real ht_pos
      have hexp_val : 2 * Real.exp (-2 * tSeq N ^ 2 / (coordSumSqConst * Real.sqrt (N : ℝ))) =
          2 / (N : ℝ) ^ 2 := by
        have hc0 : 0 < coordSumSqConst := by rw [coordSumSqConst_def]; norm_num
        have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
        have hq2 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Real.sqrt_eq_rpow]
          norm_num
        have ht2 : tSeq N ^ 2 = coordSumSqConst * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          dsimp [tSeq]
          rw [mul_pow, mul_pow, Real.sq_sqrt hc0.le, hq2, Real.sq_sqrt (by linarith)]
        have harg : -2 * tSeq N ^ 2 / (coordSumSqConst * Real.sqrt (N : ℝ)) =
            -(Real.log (N : ℝ) + Real.log (N : ℝ)) := by
          rw [ht2]
          have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
          field_simp
          ring
        rw [harg, Real.exp_neg, Real.exp_add, Real.exp_log hN_pos]
        ring
      rw [← hbad_eq] at htail
      rw [hexp_val] at htail
      calc P (bad N) = ENNReal.ofReal (P (bad N)).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top P (bad N))).symm
        _ = ENNReal.ofReal (P.real (bad N)) := rfl
        _ ≤ ENNReal.ofReal (2 / (N : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal htail
    · have hempty : bad N = ∅ := by
        ext ω
        simp only [bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h
        exact absurd h hN
      rw [hempty, measure_empty]
      exact bot_le
  have hsum_real : Summable fun N : ℕ ↦ (2 : ℝ) / (N : ℝ) ^ 2 := by
    convert (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2 using 1
    ext N
    simp [div_eq_mul_inv]
  have hsum_P : (∑' N : ℕ, P (bad N)) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum_real.tsum_ofReal_ne_top (tsum_le_tsum hbound)
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum_P] with ω hω
  rw [Filter.eventually_atTop] at hω
  obtain ⟨N₀, hN₀⟩ := hω
  refine IsBigO.of_bound (2 + Real.sqrt coordSumSqConst) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 16, fun N hN ↦ ?_⟩
  have hN16 : 16 ≤ N := (le_max_right N₀ 16).trans hN
  have hnot := hN₀ N ((le_max_left N₀ 16).trans hN)
  simp only [bad, Set.mem_ofPred_eq, hN16, true_and, not_lt] at hnot
  have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hq : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := two_le_rpow_quarter_of_sixteen_le hN_real
  have hlog : 2 ≤ Real.log (N : ℝ) := two_le_log_of_sixteen_le hN_real
  have hsqlog : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have htwo : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ)) := by
    nlinarith
  have hrhs_nonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg]
  calc |(pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N|
      ≤ 4 + tSeq N := hnot
    _ ≤ 2 * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ))) + tSeq N := by linarith
    _ = (2 + Real.sqrt coordSumSqConst) *
          ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ))) := by
        dsimp [tSeq]; ring

/-- **Almost-sure asymptotic over `ℝ`** (`\label{prop:almost-sure}`):
with probability one, `S(N) = π N / 4 + O(N^{1/4} √(log N))` as `N → ∞` over `ℝ`. -/
theorem ae_pairSquareCount_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} (hUi : iIndepFun U P)
    (hU : ∀ k, pdf.IsUniform (U k) (Set.Ioo (0 : ℝ) 1) P volume) :
    ∀ᵐ ω ∂P,
      (fun N : ℝ ↦ (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N)
        =O[Filter.atTop]
        fun N : ℝ ↦ N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N) := by
  have hae_mem : ∀ᵐ ω ∂P, ∀ j : ℕ, (j : ℝ) < pairedVar U j ω := by
    have hmem : ∀ k : ℕ, ∀ᵐ ω ∂P, U k ω ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
      ((hU k).ae_iff measurableSet_Ioo.mem).mpr (ae_cond_mem measurableSet_Ioo)
    rw [← ae_all_iff] at hmem
    filter_upwards [hmem] with ω hω j
    exact lt_pairedSeq (hω (j / 2))
  filter_upwards [ae_pairSquareCount_isBigO_nat hUi hU, hae_mem] with ω hbig hω
  rw [isBigO_iff'] at hbig
  obtain ⟨C, hC0, hC⟩ := hbig
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  refine IsBigO.of_bound (4 * C + 1) ?_
  rw [Filter.eventually_atTop]
  refine ⟨(max N₀ 16 : ℕ), fun N hN ↦ ?_⟩
  have hN16 : (16 : ℝ) ≤ N := le_trans (by exact_mod_cast le_max_right N₀ 16) hN
  let n : ℕ := Nat.floor N
  have hn_ge : max N₀ 16 ≤ n := Nat.le_floor hN
  have hn0 : N₀ ≤ n := (le_max_left N₀ 16).trans hn_ge
  have hn16 : 16 ≤ n := (le_max_right N₀ 16).trans hn_ge
  have hn_le : (n : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hN_lt : N < (n : ℝ) + 1 := Nat.lt_floor_add_one N
  have hS_lo : (pairSquareCount (fun j ↦ pairedVar U j ω) n : ℝ) ≤
      (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) := by
    exact_mod_cast pairSquareCount_mono hω hn_le
  have hS_hi : (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) ≤
      (pairSquareCount (fun j ↦ pairedVar U j ω) ((n + 1 : ℕ) : ℝ) : ℝ) := by
    exact_mod_cast pairSquareCount_mono hω (by push_cast; exact hN_lt.le)
  have hb_n := hN₀ n hn0
  have hb_n1 := hN₀ (n + 1) (by omega)
  have hnr_ge : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hn1r_ge : (16 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlog_N : 2 ≤ Real.log N := two_le_log_of_sixteen_le hN16
  have hq_N : 2 ≤ N ^ ((1 : ℝ) / 4) := two_le_rpow_quarter_of_sixteen_le hN16
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))] at hb_n
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))] at hb_n1
  have hwn_le : (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (n : ℝ)) ≤
      4 * (N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N)) := by
    have hq : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
    have hl : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log N) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hn_le)
    have hrhs0 : 0 ≤ N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N) :=
      mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ N) _) (Real.sqrt_nonneg _)
    calc (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (n : ℝ))
        ≤ N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N) :=
          mul_le_mul hq hl (Real.sqrt_nonneg _) (by positivity)
      _ ≤ 4 * (N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N)) := by linarith [hrhs0]
  have hwn1_le : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ)) ≤
      4 * (N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N)) := by
    have hn1_2N : ((n + 1 : ℕ) : ℝ) ≤ 2 * N := by push_cast; linarith
    have hq : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * N ^ ((1 : ℝ) / 4) := by
      calc ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * N) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hn1_2N (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow zero_le_two (by linarith)
        _ ≤ 2 * N ^ ((1 : ℝ) / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
            calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hl : Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (Real.log N) := by
      have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 4 * Real.log N := by
        calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * N) := Real.log_le_log (by positivity) hn1_2N
          _ = Real.log 2 + Real.log N := Real.log_mul two_ne_zero (by linarith)
          _ ≤ Real.log N + Real.log N := by
              linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ N)]
          _ ≤ 4 * Real.log N := by linarith
      calc Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ)) ≤ Real.sqrt (4 * Real.log N) :=
            Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt (2 ^ 2 * Real.log N) := by norm_num
        _ = 2 * Real.sqrt (Real.log N) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    calc ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ))
        ≤ (2 * N ^ ((1 : ℝ) / 4)) * (2 * Real.sqrt (Real.log N)) :=
          mul_le_mul hq hl (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N)) := by ring
  have hpi4 : Real.pi / 4 ≤ N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N) := by
    have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have hsqlog : 1 ≤ Real.sqrt (Real.log N) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hlo : -((4 * C + 1) * (N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N))) ≤
      (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N := by
    have h1 := (abs_le.mp hb_n).1
    have hpi_diff : Real.pi / 4 * N - Real.pi / 4 * (n : ℝ) ≤ Real.pi / 4 := by
      have : Real.pi / 4 * N - Real.pi / 4 * (n : ℝ) = Real.pi / 4 * (N - (n : ℝ)) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    nlinarith [hS_lo, hwn_le, hpi_diff, hpi4]
  have hhi : (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) - Real.pi / 4 * N ≤
      (4 * C + 1) * (N ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N)) := by
    have h2 := (abs_le.mp hb_n1).2
    have hpi_diff : Real.pi / 4 * ((n + 1 : ℕ) : ℝ) - Real.pi / 4 * N ≤ Real.pi / 4 := by
      have : Real.pi / 4 * ((n + 1 : ℕ) : ℝ) - Real.pi / 4 * N =
          Real.pi / 4 * (((n : ℝ) + 1) - N) := by push_cast; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    nlinarith [hS_hi, hwn1_le, hpi_diff, hpi4]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))]
  exact abs_le.mpr ⟨hlo, hhi⟩

end AlmostSure

/-! ### 3. Main Theorem (`\label{thm:main}`) -/

section MainTheorem

/-- **Main theorem** (`\label{thm:main}`, converse to the Erdős-Fuchs theorem):
there exists an infinite subset `A ⊆ ℕ` such that
`R_A(N) = (π / 4) N + O(N^{1/4} √(log N))`. -/
theorem exists_infinite_sumRepCountUpTo_isBigO :
    ∃ A : Set ℕ, A.Infinite ∧
      (fun N : ℕ ↦ (sumRepCountUpTo A N : ℝ) - Real.pi / 4 * N) =O[Filter.atTop]
        fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N) := by
  have hae := ae_pairSquareCount_isBigO iIndepFun_canonicalU isUniform_canonicalU
  obtain ⟨ω, hω⟩ := hae.exists
  let x : ℕ → ℝ := fun j ↦ pairedVar canonicalU j ω
  have hx_mem : ∀ j : ℕ, x j ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) :=
    fun j ↦ pairedSeq_mem_Ioo (canonicalU_mem_Ioo (j / 2) ω)
  let a : ℕ → ℕ := fun j ↦ Nat.floor (x j ^ 2)
  have ha_bounds : ∀ j : ℕ, j ^ 2 ≤ a j ∧ a j < (j + 1) ^ 2 := by
    intro j
    have hlo : ((j ^ 2 : ℕ) : ℝ) ≤ x j ^ 2 := by
      push_cast
      exact sq_le_sq' (by linarith [(hx_mem j).1]) (hx_mem j).1.le
    have hhi : x j ^ 2 < (((j + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact sq_lt_sq' (by linarith [(hx_mem j).1]) (hx_mem j).2
    have hx2_nonneg : 0 ≤ x j ^ 2 := sq_nonneg _
    have hfl_ge : j ^ 2 ≤ a j := Nat.le_floor hlo
    have hfl_lt : a j < (j + 1) ^ 2 := by
      have hle : (a j : ℝ) ≤ x j ^ 2 := Nat.floor_le hx2_nonneg
      exact_mod_cast hle.trans_lt hhi
    exact ⟨hfl_ge, hfl_lt⟩
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (ha_bounds j).2 (ha_bounds (j + 1)).1
  let A : Set ℕ := Set.range a
  refine ⟨A, Set.infinite_range_of_injective ha_mono.injective, ?_⟩
  have hcomp : ∀ N : ℕ, pairSquareCount x N ≤ sumRepCountUpTo A N ∧
      sumRepCountUpTo A N ≤ pairSquareCount x ((N + 2 : ℕ) : ℝ) := by
    intro N
    have hfin : ∀ M : ℝ, {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ M}.Finite := by
      intro M
      let B := Nat.floor (Real.sqrt (max M 0)) + 1
      refine ((Set.finite_Iio B).prod (Set.finite_Iio B)).subset ?_
      rintro ⟨i, j⟩ hij
      rw [Set.mem_ofPred_eq] at hij
      have hxi : (i : ℝ) < Real.sqrt (max M 0) :=
        lt_of_lt_of_le (hx_mem i).1 (Real.le_sqrt_of_sq_le
          (le_trans (by linarith [sq_nonneg (x j)]) (le_max_left M 0)))
      have hxj : (j : ℝ) < Real.sqrt (max M 0) :=
        lt_of_lt_of_le (hx_mem j).1 (Real.le_sqrt_of_sq_le
          (le_trans (by linarith [sq_nonneg (x i)]) (le_max_left M 0)))
      exact ⟨Nat.lt_of_le_of_lt (Nat.le_floor hxi.le) (Nat.lt_succ_self _),
        Nat.lt_of_le_of_lt (Nat.le_floor hxj.le) (Nat.lt_succ_self _)⟩
    have ha_le : ∀ j : ℕ, (a j : ℝ) ≤ x j ^ 2 ∧ x j ^ 2 < (a j : ℝ) + 1 := fun j ↦
      ⟨Nat.floor_le (sq_nonneg _), Nat.lt_floor_add_one _⟩
    rw [sumRepCountUpTo_range_eq_ncard ha_mono N, pairSquareCount_def, pairSquareCount_def]
    constructor
    · refine Set.ncard_le_ncard (fun ⟨i, j⟩ hij ↦ ?_) ?_
      · rw [Set.mem_ofPred_eq] at hij ⊢
        have hreal : ((a i + a j : ℕ) : ℝ) ≤ (N : ℝ) := by
          push_cast
          linarith [(ha_le i).1, (ha_le j).1]
        exact_mod_cast hreal
      · refine (hfin (N + 2)).subset fun ⟨i, j⟩ hij ↦ ?_
        rw [Set.mem_ofPred_eq] at hij ⊢
        have hij_real : ((a i + a j : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij
        push_cast at hij_real
        linarith [(ha_le i).2, (ha_le j).2]
    · refine Set.ncard_le_ncard (fun ⟨i, j⟩ hij ↦ ?_) (hfin ((N + 2 : ℕ) : ℝ))
      rw [Set.mem_ofPred_eq] at hij ⊢
      have hij_real : ((a i + a j : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij
      push_cast at hij_real ⊢
      linarith [(ha_le i).2, (ha_le j).2]
  rw [isBigO_iff'] at hω
  obtain ⟨C, hC0, hC⟩ := hω
  rw [Filter.eventually_atTop] at hC
  obtain ⟨M₀, hM₀⟩ := hC
  refine IsBigO.of_bound (4 * C + 1) ?_
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (max M₀ 16), fun N hN ↦ ?_⟩
  have hN16 : (16 : ℝ) ≤ (N : ℝ) :=
    le_trans (le_max_right M₀ 16) (le_trans (Nat.le_ceil _) (by exact_mod_cast hN))
  have hNM : M₀ ≤ (N : ℝ) :=
    le_trans (le_max_left M₀ 16) (le_trans (Nat.le_ceil _) (by exact_mod_cast hN))
  have hN2M : M₀ ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hbN := hM₀ (N : ℝ) hNM
  have hbN2 := hM₀ ((N + 2 : ℕ) : ℝ) hN2M
  have hlogN : 2 ≤ Real.log (N : ℝ) := two_le_log_of_sixteen_le hN16
  have hqN : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := two_le_rpow_quarter_of_sixteen_le hN16
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.sqrt_nonneg _))]
    at hbN
  have hw2_nonneg : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (Real.log ((N + 2 : ℕ) : ℝ)) := by
    have hlog2 : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by push_cast; linarith)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw2_nonneg] at hbN2
  have hw2_le : ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N + 2 : ℕ) : ℝ)) ≤
      4 * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ))) := by
    have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hq : ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hN2_le (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow zero_le_two (Nat.cast_nonneg N)
        _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
            calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hl : Real.sqrt (Real.log ((N + 2 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
      have hlog_le : Real.log ((N + 2 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by
        calc Real.log ((N + 2 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
              Real.log_le_log (by positivity) hN2_le
          _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul two_ne_zero (by linarith)
          _ ≤ Real.log (N : ℝ) + Real.log (N : ℝ) := by
              linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ (N : ℝ))]
          _ ≤ 4 * Real.log (N : ℝ) := by linarith
      calc Real.sqrt (Real.log ((N + 2 : ℕ) : ℝ)) ≤ Real.sqrt (4 * Real.log (N : ℝ)) :=
            Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt (2 ^ 2 * Real.log (N : ℝ)) := by norm_num
        _ = 2 * Real.sqrt (Real.log (N : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    calc ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N + 2 : ℕ) : ℝ))
        ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 4)) * (2 * Real.sqrt (Real.log (N : ℝ))) :=
          mul_le_mul hq hl (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ))) := by ring
  have hpi2 : Real.pi / 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ)) := by
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hsqlog : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  obtain ⟨hS_lo, hS_hi⟩ := hcomp N
  have hS_lo' : (pairSquareCount x N : ℝ) ≤ (sumRepCountUpTo A N : ℝ) := by exact_mod_cast hS_lo
  have hS_hi' : (sumRepCountUpTo A N : ℝ) ≤ (pairSquareCount x ((N + 2 : ℕ) : ℝ) : ℝ) := by
    exact_mod_cast hS_hi
  have hlo : -((4 * C + 1) * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ)))) ≤
      (sumRepCountUpTo A N : ℝ) - Real.pi / 4 * N := by
    have h1 := (abs_le.mp hbN).1
    nlinarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1 : ℝ) / 4))
      (Real.sqrt_nonneg (Real.log (N : ℝ)))]
  have hhi : (sumRepCountUpTo A N : ℝ) - Real.pi / 4 * N ≤
      (4 * C + 1) * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (N : ℝ))) := by
    have h2 := (abs_le.mp hbN2).2
    have hpi_eq : Real.pi / 4 * ((N + 2 : ℕ) : ℝ) - Real.pi / 4 * N = Real.pi / 2 := by
      push_cast; ring
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.sqrt_nonneg _))]
  exact abs_le.mpr ⟨hlo, hhi⟩

end MainTheorem

end Papers.arxiv_2609_27673
