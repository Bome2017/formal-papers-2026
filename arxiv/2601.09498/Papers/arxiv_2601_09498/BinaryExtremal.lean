module

/-
Source paper attribution (adapted work):
- Authors: Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund
- Title: "Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy"
- Source: arXiv:2601.09498 (v2), https://arxiv.org/abs/2601.09498
  DOI: 10.1109/ISIT62367.2026.11653807
- Copyright © 2026 Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 license).
- Adaptation notice: This Lean 4 formalization module is an AI-generated mathematical adaptation
  of definitions and results from the source paper above.
- Non-endorsement notice: Neither the original authors nor any attribution parties endorse this
  adaptation or its use.
-/

public import Papers.arxiv_2601_09498.LowPrivacyAndReduction

/-!
# Binary Extremal Constructions for Pointwise Maximal Leakage Mechanisms (`arXiv:2601.09498v2`)

This module formalizes Section III-A (`\label{thm:summary}`, `sections/privacyregions.tex:56-62`)
and Section III-C (`sections/higherprivacy.tex:14-66`) of Leonhard Grosse, Sara Saeidian,
Tobias J. Oechtering, and Mikael Skoglund, *Dobrushin Coefficients of Private Mechanisms Beyond
Local Differential Privacy* (`arXiv:2601.09498v2`):

- **Theorem 3 (`\label{thm:M1bound}`, `sections/higherprivacy.tex:14-39`)**: proved directly via
  Lemma 3 + Lemma 4 (`maxTVContraction_le_of_lt_log`, `maxTVContraction_eq_of_lt_log`), stating
  `η_TV(ε, c) ≤ (e^ε - 1) / (e^ε (1 - Nc) + 1)` for `N ≥ 2`, `c ∈ (0, 1 / N]`, and
  `0 ≤ ε < log (2 / (N * c))`.
- **Theorem 1 (`\label{thm:summary}`, `sections/privacyregions.tex:56-62`)**, **Remark 1
  (`sections/higherprivacy.tex:41-43`)**, **Remark 2 (`\label{rem:optimalM}`,
  `sections/higherprivacy.tex:44-54`)**, and **Example 1 (`\label{ex:binary}`,
  `sections/higherprivacy.tex:56-66`)**: two-level (`twoLevelVec`) and balanced three-level
  (`balancedOptimalKernel`) optimal mechanisms, tight equality `maxTVContraction_eq_xiCoeff`,
  `c → 0⁺` and `c = 1 / N` limits, and the binary-input mechanism `optimalBinaryInputKernel`.

## Main declarations

- `Papers.arxiv_2601_09498.twoLevelMinVal`, `Papers.arxiv_2601_09498.twoLevelMaxVal`,
  `Papers.arxiv_2601_09498.twoLevelMaxVal_sub_twoLevelMinVal`,
  `Papers.arxiv_2601_09498.twoLevelVec`,
  `Papers.arxiv_2601_09498.discreteDobrushinCoeff_and_binaryF_twoLevelVec`,
  `Papers.arxiv_2601_09498.binaryVecKernel_twoLevelVec_mem_pmlMechanismClass`.
- `Papers.arxiv_2601_09498.balancedOptimalVec`,
  `Papers.arxiv_2601_09498.balancedOptimalKernel`,
  `balancedOptimalKernel_mem_pmlMechanismClass_and_discreteDobrushinCoeff`.
- `Papers.arxiv_2601_09498.maxTVContraction_fin2_eq_of_lt_log`,
  `Papers.arxiv_2601_09498.maxTVContraction_le_of_lt_log`,
  `Papers.arxiv_2601_09498.maxTVContraction_eq_of_lt_log`,
  `Papers.arxiv_2601_09498.maxTVContraction_eq_xiCoeff`.
- `Papers.arxiv_2601_09498.xiCoeff_zero`, `Papers.arxiv_2601_09498.tendsto_xiCoeff_zero`,
  `Papers.arxiv_2601_09498.tendsto_maxTVContraction_nhdsWithin_zero`,
  `Papers.arxiv_2601_09498.xiCoeff_one_div_card`,
  `Papers.arxiv_2601_09498.maxTVContraction_one_div_card`,
  `Papers.arxiv_2601_09498.maxTVContraction_one_div_card_of_le_log_two`,
  `Papers.arxiv_2601_09498.remark1_literal_counterexample`.
- `Papers.arxiv_2601_09498.optimalBinaryInputKernel`,
  `Papers.arxiv_2601_09498.optimalBinaryInputKernel_eq_binaryVecKernel`,
  `Papers.arxiv_2601_09498.discreteDobrushinCoeff_optimalBinaryInputKernel`,
  `Papers.arxiv_2601_09498.optimalBinaryInputKernel_mem_pmlMechanismClass`,
  `Papers.arxiv_2601_09498.optimalBinaryInputKernel_zero`,
  `Papers.arxiv_2601_09498.mem_priorRegion_fin2_iff_l1_ball`,
  `Papers.arxiv_2601_09498.mem_priorRegion_fin2_iff_finTvDist_uniform`.
- `Papers.arxiv_2601_09498.twoLevelMaxVal_gt_one_and_twoLevelMinVal_lt_zero_fin3`.

## Source correspondence

- Section III-A (`sections/privacyregions.tex:56-62`, summary contraction theorem
  `\label{thm:summary}`):
  `maxTVContraction_eq_xiCoeff`.
- Section III-C (`sections/higherprivacy.tex:14-66`, Remark 1):
  `twoLevelMinVal`, `twoLevelMaxVal`, `twoLevelVec`, `balancedOptimalVec`,
  `balancedOptimalKernel`, `maxTVContraction_le_of_lt_log`, `maxTVContraction_eq_of_lt_log`,
  `maxTVContraction_fin2_eq_of_lt_log`, `xiCoeff_zero`, `tendsto_xiCoeff_zero`,
  `tendsto_maxTVContraction_nhdsWithin_zero`, `xiCoeff_one_div_card`,
  `maxTVContraction_one_div_card`, `maxTVContraction_one_div_card_of_le_log_two`,
  `remark1_literal_counterexample`, `optimalBinaryInputKernel`,
  `mem_priorRegion_fin2_iff_l1_ball`, `mem_priorRegion_fin2_iff_finTvDist_uniform`,
  `twoLevelMaxVal_gt_one_and_twoLevelMinVal_lt_zero_fin3`.

## Formalization notes

- **Remark 1 (`sections/higherprivacy.tex:41-43`)**: holds verbatim in Theorem 3's regime
  `0 ≤ ε < log 2` (`maxTVContraction_one_div_card_of_le_log_two`), and requires
  `min (exp ε - 1) 1` for general `ε ≥ 0` (`maxTVContraction_one_div_card`,
  `remark1_literal_counterexample`).
- **Remark 2 (`\label{rem:optimalM}`, `sections/higherprivacy.tex:44-54`)**: the two-level
  values `m, M` satisfy `p ∈ [0, 1]^N` iff `exp ε * c * q ≤ 1` and `exp ε * c * (N - q) ≤ 1`
  (and `(0, 1)^N` under strict `<`, `binaryVecKernel_twoLevelVec_mem_pmlMechanismClass`);
  `twoLevelMaxVal_gt_one_and_twoLevelMinVal_lt_zero_fin3` refutes unrestricted
  `q ∈ {1, ..., N - 1}` on `Fin 3`, `c = 1 / 4`, `ε = log (9 / 4)`, while `balancedOptimalKernel`
  achieves the bound for all `N ≥ 2`, `c ∈ (0, 1 / N]`, `0 ≤ ε < log (2 / (N * c))`.
-/

public section

open ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2601_09498

section BinaryExtremalAndTheorem1

variable {X Y : Type*}

private lemma binaryVecKernel_pos_of_oo {p : X → ℝ} {x : X}
    (h0 : 0 < p x) (h1 : p x < 1) (y : Fin 2) :
    0 < binaryVecKernel p x y := by
  rw [binaryVecKernel_apply]; split_ifs
  · exact h0
  · linarith

/-- Minimum entry value `m_q = (1 - exp ε * c * q) / (1 + exp ε * (1 - |X| * c))` of the
two-level extremal binary mechanism with `q` maximal entries. -/
noncomputable def twoLevelMinVal (X : Type*) [Fintype X] (ε c : ℝ) (q : ℕ) : ℝ :=
  (1 - Real.exp ε * c * (q : ℝ)) / (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))

/-- Definitional unfolding of `twoLevelMinVal`. -/
lemma twoLevelMinVal_def (X : Type*) [Fintype X] (ε c : ℝ) (q : ℕ) :
    twoLevelMinVal X ε c q =
      (1 - Real.exp ε * c * (q : ℝ)) / (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c)) := by
  rfl

/-- Pointwise evaluation of `twoLevelMinVal`. -/
@[simp, grind =]
lemma twoLevelMinVal_apply [Fintype X] (ε c : ℝ) (q : ℕ) :
    twoLevelMinVal X ε c q =
      (1 - Real.exp ε * c * (q : ℝ)) / (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c)) := by
  rfl

/-- Maximum entry value `M_q = (exp ε * (1 - c * q)) / (1 + exp ε * (1 - |X| * c))` of the
two-level extremal binary mechanism with `q` maximal entries. -/
noncomputable def twoLevelMaxVal (X : Type*) [Fintype X] (ε c : ℝ) (q : ℕ) : ℝ :=
  (Real.exp ε * (1 - c * (q : ℝ))) / (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))

/-- Definitional unfolding of `twoLevelMaxVal`. -/
lemma twoLevelMaxVal_def (X : Type*) [Fintype X] (ε c : ℝ) (q : ℕ) :
    twoLevelMaxVal X ε c q =
      (Real.exp ε * (1 - c * (q : ℝ))) / (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c)) := by
  rfl

/-- Pointwise evaluation of `twoLevelMaxVal`. -/
@[simp, grind =]
lemma twoLevelMaxVal_apply [Fintype X] (ε c : ℝ) (q : ℕ) :
    twoLevelMaxVal X ε c q =
      (Real.exp ε * (1 - c * (q : ℝ))) / (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c)) := by
  rfl

/-- Difference identity `M_q - m_q = (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem twoLevelMaxVal_sub_twoLevelMinVal [Fintype X] (ε c : ℝ) (q : ℕ) :
    twoLevelMaxVal X ε c q - twoLevelMinVal X ε c q =
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
  rw [twoLevelMaxVal_apply, twoLevelMinVal_apply, ← sub_div]; congr 1 <;> ring

/-- Two-level column vector assigning `twoLevelMaxVal X ε c S.card` on `S ⊆ X` and
`twoLevelMinVal X ε c S.card` on `X \ S`. -/
noncomputable def twoLevelVec [Fintype X] [DecidableEq X] (S : Finset X) (ε c : ℝ) (x : X) : ℝ :=
  if x ∈ S then twoLevelMaxVal X ε c S.card else twoLevelMinVal X ε c S.card

/-- Definitional unfolding of `twoLevelVec`. -/
lemma twoLevelVec_def [Fintype X] [DecidableEq X] (S : Finset X) (ε c : ℝ) :
    twoLevelVec S ε c = fun x ↦
      if x ∈ S then twoLevelMaxVal X ε c S.card else twoLevelMinVal X ε c S.card := by
  rfl

/-- Pointwise evaluation of `twoLevelVec`. -/
@[simp, grind =]
lemma twoLevelVec_apply [Fintype X] [DecidableEq X] (S : Finset X) (ε c : ℝ) (x : X) :
    twoLevelVec S ε c x =
      if x ∈ S then twoLevelMaxVal X ε c S.card else twoLevelMinVal X ε c S.card := by
  rfl

/-- For `ε ≥ 0`, `c ≤ 1 / |X|`, and a nontrivial proper subset `S ⊂ X`,
`sup' (twoLevelVec S ε c) = M_{|S|}` and `inf' (twoLevelVec S ε c) = m_{|S|}`. -/
lemma sup'_and_inf'_twoLevelVec [Fintype X] [DecidableEq X] [Nonempty X] {S : Finset X}
    (hS_ne : S.Nonempty) (hS_lt : S.card < Fintype.card X)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    Finset.sup' Finset.univ Finset.univ_nonempty (twoLevelVec S ε c) =
      twoLevelMaxVal X ε c S.card ∧
    Finset.inf' Finset.univ Finset.univ_nonempty (twoLevelVec S ε c) =
      twoLevelMinVal X ε c S.card := by
  obtain ⟨x₁, hx₁⟩ := hS_ne
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hle : twoLevelMinVal X ε c S.card ≤ twoLevelMaxVal X ε c S.card := by
    rw [← sub_nonneg, twoLevelMaxVal_sub_twoLevelMinVal]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by positivity [Real.exp_pos ε])
  obtain ⟨x₂, hx₂_univ, hx₂⟩ : ∃ x ∈ (Finset.univ : Finset X), x ∉ S :=
    Finset.exists_mem_notMem_of_card_lt_card (by simpa using hS_lt)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [Finset.sup'_le_iff]; intro x _; rw [twoLevelVec_apply]; split_ifs <;> linarith
  · have hx₁_eq : twoLevelVec S ε c x₁ = twoLevelMaxVal X ε c S.card := by
      simp [twoLevelVec_apply, hx₁]
    rw [← hx₁_eq]; exact Finset.le_sup' (twoLevelVec S ε c) (Finset.mem_univ x₁)
  · have hx₂_eq : twoLevelVec S ε c x₂ = twoLevelMinVal X ε c S.card := by
      simp [twoLevelVec_apply, hx₂]
    rw [← hx₂_eq]; exact Finset.inf'_le (twoLevelVec S ε c) hx₂_univ
  · rw [Finset.le_inf'_iff]; intro x _; rw [twoLevelVec_apply]; split_ifs <;> linarith

private lemma sum_ite_twoLevelVec [Fintype X] [DecidableEq X] {S : Finset X}
    (hS : S.card ≤ Fintype.card X) (ε c : ℝ) :
    ∑ x : X, twoLevelVec S ε c x =
      (S.card : ℝ) * twoLevelMaxVal X ε c S.card +
        ((Fintype.card X : ℝ) - (S.card : ℝ)) * twoLevelMinVal X ε c S.card := by
  rw [← Finset.sum_add_sum_compl S]
  have h1 : ∑ x ∈ S, twoLevelVec S ε c x = (S.card : ℝ) * twoLevelMaxVal X ε c S.card := by
    trans ∑ _ ∈ S, twoLevelMaxVal X ε c S.card
    · exact Finset.sum_congr rfl fun x hx ↦ by simp only [twoLevelVec_apply, hx, ↓reduceIte]
    · rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ Sᶜ, twoLevelVec S ε c x =
      ((Fintype.card X : ℝ) - (S.card : ℝ)) * twoLevelMinVal X ε c S.card := by
    trans ∑ _ ∈ Sᶜ, twoLevelMinVal X ε c S.card
    · exact Finset.sum_congr rfl fun x hx ↦ by
        simp only [twoLevelVec_apply, Finset.mem_compl.mp hx, ↓reduceIte]
    · rw [Finset.sum_const, Finset.card_compl, nsmul_eq_mul, Nat.cast_sub hS]
  rw [h1, h2]

/-- For `ε ≥ 0`, `c ≤ 1 / |X|`, and a nontrivial proper subset `S ⊂ X`, the two-level mechanism
`binaryVecKernel (twoLevelVec S ε c)` satisfies both `F₁ = 0` and `F₂ = 0`, and achieves
`discreteDobrushinCoeff = (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem discreteDobrushinCoeff_and_binaryF_twoLevelVec [Fintype X] [DecidableEq X] [Nonempty X]
    {S : Finset X} (hS_ne : S.Nonempty) (hS_lt : S.card < Fintype.card X)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    discreteDobrushinCoeff (binaryVecKernel (twoLevelVec S ε c)) =
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) ∧
    binaryF1 X ε c (twoLevelVec S ε c) = 0 ∧
    binaryF2 X ε c (twoLevelVec S ε c) = 0 := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hdenom : 1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c) ≠ 0 := by
    positivity [Real.exp_pos ε]
  have hdenom' : Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1 ≠ 0 := by
    positivity [Real.exp_pos ε]
  obtain ⟨hsup, hinf⟩ := sup'_and_inf'_twoLevelVec hS_ne hS_lt hε hc1
  have hdob : discreteDobrushinCoeff (binaryVecKernel (twoLevelVec S ε c)) =
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
    rw [discreteDobrushinCoeff_binaryVecKernel, hsup, hinf, twoLevelMaxVal_sub_twoLevelMinVal]
  have hF1 : binaryF1 X ε c (twoLevelVec S ε c) = 0 := by
    rw [binaryF1_apply, hsup, hinf, sum_ite_twoLevelVec hS_lt.le,
      twoLevelMaxVal_apply, twoLevelMinVal_apply]
    field_simp [hdenom]; ring
  have hF2 : binaryF2 X ε c (twoLevelVec S ε c) = 0 := by
    have hadd := binaryF1_add_binaryF2 ε c (twoLevelVec S ε c)
    rw [hsup, hinf, twoLevelMaxVal_sub_twoLevelMinVal, hF1, zero_add] at hadd
    have hcancel : (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c)) *
        ((Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1)) =
        Real.exp ε - 1 := by
      rw [add_comm (1 : ℝ), mul_div_cancel₀ _ hdenom']
    linarith
  exact ⟨hdob, hF1, hF2⟩

/-- When `exp ε * c * |S| < 1` and `exp ε * c * (|X| - |S|) < 1`, the two-level mechanism
`binaryVecKernel (twoLevelVec S ε c)` belongs to `ℳ(ε, c)` with strictly positive entries. -/
theorem binaryVecKernel_twoLevelVec_mem_pmlMechanismClass [Fintype X] [DecidableEq X]
    {S : Finset X} (hS_ne : S.Nonempty) (hS_lt : S.card < Fintype.card X)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hSq : Real.exp ε * c * (S.card : ℝ) < 1)
    (hScompl : Real.exp ε * c * ((Fintype.card X : ℝ) - (S.card : ℝ)) < 1) :
    binaryVecKernel (twoLevelVec S ε c) ∈ pmlMechanismClass X (Fin 2) ε c ∧
      ∀ x : X, ∀ y : Fin 2, 0 < binaryVecKernel (twoLevelVec S ε c) x y := by
  obtain ⟨x₁, hx₁⟩ := hS_ne
  have : Nonempty X := ⟨x₁⟩
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hdenom : 0 < 1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c) := by
    positivity [Real.exp_pos ε]
  have hm_pos : 0 < twoLevelMinVal X ε c S.card := div_pos (sub_pos.mpr hSq) hdenom
  have hM_lt_one : twoLevelMaxVal X ε c S.card < 1 := by
    rw [twoLevelMaxVal_apply, div_lt_iff₀ hdenom]; linarith
  have hm_le_M : twoLevelMinVal X ε c S.card ≤ twoLevelMaxVal X ε c S.card := by
    rw [← sub_nonneg, twoLevelMaxVal_sub_twoLevelMinVal]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by linarith)
  have hbounds : ∀ x : X, 0 < twoLevelVec S ε c x ∧ twoLevelVec S ε c x < 1 := fun x ↦ by
    rw [twoLevelVec_apply]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨_, hF1, hF2⟩ := discreteDobrushinCoeff_and_binaryF_twoLevelVec ⟨x₁, hx₁⟩ hS_lt hε hc1
  rw [binaryVecKernel_mem_pmlMechanismClass_iff hc0 hc1, mem_binaryFeasibleSet_iff]
  exact ⟨⟨fun x ↦ ⟨(hbounds x).1.le, (hbounds x).2.le⟩, hF1.le, hF2.le⟩,
    fun x y ↦ binaryVecKernel_pos_of_oo (hbounds x).1 (hbounds x).2 y⟩

/-- Balanced optimal first-column vector assigning
`M_{N/2} = (exp ε * (1 - |X| * c / 2)) / (1 + exp ε * (1 - |X| * c))` to `x₀`,
`m_{N/2} = (1 - exp ε * |X| * c / 2) / (1 + exp ε * (1 - |X| * c))` to `x₁`, and `1 / 2`
to all `x ∉ {x₀, x₁}`. -/
noncomputable def balancedOptimalVec [Fintype X] [DecidableEq X] (x₀ x₁ : X) (ε c : ℝ)
    (x : X) : ℝ :=
  if x = x₀ then
    (Real.exp ε * (1 - (Fintype.card X : ℝ) * c / 2)) /
      (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))
  else if x = x₁ then
    (1 - Real.exp ε * ((Fintype.card X : ℝ) * c / 2)) /
      (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))
  else 1 / 2

/-- Definitional unfolding of `balancedOptimalVec`. -/
lemma balancedOptimalVec_def [Fintype X] [DecidableEq X] (x₀ x₁ : X) (ε c : ℝ) :
    balancedOptimalVec x₀ x₁ ε c = fun x ↦
      if x = x₀ then
        (Real.exp ε * (1 - (Fintype.card X : ℝ) * c / 2)) /
          (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))
      else if x = x₁ then
        (1 - Real.exp ε * ((Fintype.card X : ℝ) * c / 2)) /
          (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))
      else 1 / 2 := by
  rfl

/-- Pointwise evaluation of `balancedOptimalVec`. -/
@[simp, grind =]
lemma balancedOptimalVec_apply [Fintype X] [DecidableEq X] (x₀ x₁ : X) (ε c : ℝ) (x : X) :
    balancedOptimalVec x₀ x₁ ε c x =
      if x = x₀ then
        (Real.exp ε * (1 - (Fintype.card X : ℝ) * c / 2)) /
          (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))
      else if x = x₁ then
        (1 - Real.exp ε * ((Fintype.card X : ℝ) * c / 2)) /
          (1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c))
      else 1 / 2 := by
  rfl

/-- Balanced optimal binary-output mechanism `binaryVecKernel (balancedOptimalVec x₀ x₁ ε c)`. -/
noncomputable def balancedOptimalKernel [Fintype X] [DecidableEq X] (x₀ x₁ : X) (ε c : ℝ) :
    X → Fin 2 → ℝ :=
  binaryVecKernel (balancedOptimalVec x₀ x₁ ε c)

/-- Definitional unfolding of `balancedOptimalKernel`. -/
lemma balancedOptimalKernel_def [Fintype X] [DecidableEq X] (x₀ x₁ : X) (ε c : ℝ) :
    balancedOptimalKernel x₀ x₁ ε c = binaryVecKernel (balancedOptimalVec x₀ x₁ ε c) := by
  rfl

/-- For `x₀ ≠ x₁ ∈ X`, `0 < c ≤ 1 / |X|`, and `0 ≤ ε < log (2 / (|X| * c))`,
`balancedOptimalKernel x₀ x₁ ε c ∈ ℳ(ε, c)` (with strictly positive entries) and achieves
`discreteDobrushinCoeff = (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem balancedOptimalKernel_mem_pmlMechanismClass_and_discreteDobrushinCoeff
    [Fintype X] [DecidableEq X] {x₀ x₁ : X} (hx : x₀ ≠ x₁)
    {ε c : ℝ} (hε0 : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε_lt : ε < Real.log (2 / ((Fintype.card X : ℝ) * c))) :
    balancedOptimalKernel x₀ x₁ ε c ∈ pmlMechanismClass X (Fin 2) ε c ∧
      discreteDobrushinCoeff (balancedOptimalKernel x₀ x₁ ε c) =
        (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) ∧
      ∀ x : X, ∀ y : Fin 2, 0 < balancedOptimalKernel x₀ x₁ ε c x y := by
  have : Nonempty X := ⟨x₀⟩
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  set D := 1 + Real.exp ε * (1 - (Fintype.card X : ℝ) * c)
  have hD : 0 < D := by positivity [Real.exp_pos ε]
  have hD' : Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1 ≠ 0 := by positivity [Real.exp_pos ε]
  set M := (Real.exp ε * (1 - (Fintype.card X : ℝ) * c / 2)) / D
  set m := (1 - Real.exp ε * ((Fintype.card X : ℝ) * c / 2)) / D
  have hMm_add : M + m = 1 := by
    dsimp [M, m, D]; rw [← add_div, div_eq_one_iff_eq hD.ne']; ring
  have hMm_sub : M - m = (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
    dsimp [M, m, D]; rw [← sub_div, add_comm (1 : ℝ)]; congr 1; ring
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  have hMm_ge0 : 0 ≤ M - m := by
    rw [hMm_sub]; exact div_nonneg (sub_nonneg.mpr hexp_ge) (by positivity [Real.exp_pos ε])
  have hm_le_half : m ≤ 1 / 2 := by linarith
  have hhalf_le_M : 1 / 2 ≤ M := by linarith
  have hexp_lt : Real.exp ε < 2 / ((Fintype.card X : ℝ) * c) := by
    rw [← Real.exp_log (div_pos two_pos (mul_pos hN hc0))]; exact Real.exp_lt_exp.mpr hε_lt
  have hprod_lt : Real.exp ε * ((Fintype.card X : ℝ) * c / 2) < 1 := by
    have h := (lt_div_iff₀ (mul_pos hN hc0)).mp hexp_lt; linarith
  have hm_pos : 0 < m := div_pos (sub_pos.mpr hprod_lt) hD
  have hM_lt1 : M < 1 := by linarith
  set p := balancedOptimalVec x₀ x₁ ε c
  have hp_bounds : ∀ x : X, m ≤ p x ∧ p x ≤ M := fun x ↦ by
    change m ≤ balancedOptimalVec x₀ x₁ ε c x ∧ balancedOptimalVec x₀ x₁ ε c x ≤ M
    rw [balancedOptimalVec_apply]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty p = M := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro x _; exact (hp_bounds x).2
    · have hp0 : p x₀ = M := by dsimp [p]; simp [M, D]
      rw [← hp0]; exact Finset.le_sup' p (Finset.mem_univ x₀)
  have hinf : Finset.inf' Finset.univ Finset.univ_nonempty p = m := by
    apply le_antisymm
    · have hp1 : p x₁ = m := by dsimp [p]; simp [hx.symm, m, D]
      rw [← hp1]; exact Finset.inf'_le p (Finset.mem_univ x₁)
    · rw [Finset.le_inf'_iff]; intro x _; exact (hp_bounds x).1
  have hsum : ∑ x : X, p x = (Fintype.card X : ℝ) / 2 := by
    have h1 := (Finset.add_sum_erase Finset.univ p (Finset.mem_univ x₀)).symm
    have hx1_mem : x₁ ∈ Finset.univ.erase x₀ :=
      Finset.mem_erase.mpr ⟨hx.symm, Finset.mem_univ x₁⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase x₀) p hx1_mem).symm
    have hrest : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, p x =
        ∑ _ ∈ (Finset.univ.erase x₀).erase x₁, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun x hx_mem ↦ by
        have hne1 : x ≠ x₁ := (Finset.mem_erase.mp hx_mem).1
        have hne0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
        change balancedOptimalVec x₀ x₁ ε c x = 1 / 2
        simp [balancedOptimalVec_apply, hne0, hne1]
    rw [Finset.sum_const, nsmul_eq_mul] at hrest
    have hcard : (((Finset.univ.erase x₀).erase x₁).card : ℝ) + 2 = (Fintype.card X : ℝ) := by
      have hc1 := Finset.card_erase_add_one hx1_mem
      have hc0 := Finset.card_erase_add_one (Finset.mem_univ x₀)
      rw [Finset.card_univ] at hc0; exact_mod_cast by omega
    rw [h1, h2, hrest]
    have hp0 : p x₀ = M := by dsimp [p]; simp [M, D]
    have hp1 : p x₁ = m := by dsimp [p]; simp [hx.symm, m, D]
    rw [hp0, hp1]; linarith
  have hF1 : binaryF1 X ε c p = 0 := by
    rw [binaryF1_apply, hsup, hinf, hsum]; dsimp [M, m, D]; field_simp [hD.ne']; ring
  have hF2 : binaryF2 X ε c p = 0 := by
    have hadd := binaryF1_add_binaryF2 ε c p
    rw [hsup, hinf, hMm_sub, hF1, zero_add] at hadd
    have hcancel : D * ((Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1)) =
        Real.exp ε - 1 := by
      dsimp [D]; rw [add_comm (1 : ℝ), mul_div_cancel₀ _ hD']
    linarith
  have hdob : discreteDobrushinCoeff (balancedOptimalKernel x₀ x₁ ε c) =
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
    rw [balancedOptimalKernel_def, discreteDobrushinCoeff_binaryVecKernel, hsup, hinf, hMm_sub]
  have hstrict : ∀ x : X, 0 < p x ∧ p x < 1 := fun x ↦
    ⟨hm_pos.trans_le (hp_bounds x).1, (hp_bounds x).2.trans_lt hM_lt1⟩
  refine ⟨?_, hdob, fun x y ↦ binaryVecKernel_pos_of_oo (hstrict x).1 (hstrict x).2 y⟩
  rw [balancedOptimalKernel_def, binaryVecKernel_mem_pmlMechanismClass_iff hc0.le hc1,
    mem_binaryFeasibleSet_iff]
  exact ⟨fun x ↦ ⟨(hstrict x).1.le, (hstrict x).2.le⟩, hF1.le, hF2.le⟩

/-- In the higher-privacy regime `0 ≤ ε < log (2 / (|X| * c))`,
`maxTVContraction X (Fin 2) ε c = (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem maxTVContraction_fin2_eq_of_lt_log [Fintype X] (hX : 1 < Fintype.card X)
    {ε c : ℝ} (hε0 : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε_lt : ε < Real.log (2 / ((Fintype.card X : ℝ) * c))) :
    maxTVContraction X (Fin 2) ε c =
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := Fintype.exists_pair_of_one_lt_card hX
  have : Nonempty X := ⟨x₀⟩
  rw [maxTVContraction_eq_sSup_discreteDobrushinCoeff]
  set S : Set ℝ := {r : ℝ | ∃ K ∈ pmlMechanismClass X (Fin 2) ε c, r = discreteDobrushinCoeff K}
  set B := (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1)
  have hle : ∀ r ∈ S, r ≤ B := by
    rintro r ⟨K, hK_mem, rfl⟩
    exact discreteDobrushinCoeff_le_of_mem_pmlMechanismClass hc0.le hc1 hK_mem
  obtain ⟨hmem, hdob, _⟩ :=
    balancedOptimalKernel_mem_pmlMechanismClass_and_discreteDobrushinCoeff hx hε0 hc0 hc1 hε_lt
  have hB_mem : B ∈ S := ⟨balancedOptimalKernel x₀ x₁ ε c, hmem, hdob.symm⟩
  exact le_antisymm (csSup_le ⟨B, hB_mem⟩ hle) (le_csSup ⟨B, hle⟩ hB_mem)

/-- **Theorem 3 (`\label{thm:M1bound}`, `sections/higherprivacy.tex:14-39`)**: for `1 < |X|`,
`1 < |Y|`, `0 < c ≤ 1 / |X|`, and `0 ≤ ε < log (2 / (|X| * c))`,
`maxTVContraction X Y ε c ≤ (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem maxTVContraction_le_of_lt_log [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hε0 : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε_lt : ε < Real.log (2 / ((Fintype.card X : ℝ) * c))) :
    maxTVContraction X Y ε c ≤
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := Fintype.exists_pair_of_one_lt_card hX
  have : Nonempty X := ⟨x₀⟩
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hdenom : 0 < Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1 := by
    positivity [Real.exp_pos ε]
  rw [maxTVContraction_eq_maxTVContraction_fin2 hY,
    maxTVContraction_eq_sSup_discreteDobrushinCoeff]
  set S : Set ℝ :=
    {r : ℝ | ∃ K ∈ pmlMechanismClass X (Fin 2) ε c, r = discreteDobrushinCoeff K}
  obtain ⟨hmem, _, _⟩ :=
    balancedOptimalKernel_mem_pmlMechanismClass_and_discreteDobrushinCoeff hx hε0 hc0 hc1 hε_lt
  have hS_ne : S.Nonempty := ⟨_, balancedOptimalKernel x₀ x₁ ε c, hmem, rfl⟩
  refine csSup_le hS_ne ?_
  rintro r ⟨K, hK_mem, rfl⟩
  have hK : IsDiscreteMarkovKernel K := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
  let p : X → ℝ := fun x ↦ K x 0
  have hK_eq : K = binaryVecKernel p := eq_binaryVecKernel_of_isDiscreteMarkovKernel hK
  have hp : p ∈ binaryFeasibleSet X ε c := by
    rw [← binaryVecKernel_mem_pmlMechanismClass_iff hc0.le hc1, ← hK_eq]
    exact hK_mem
  obtain ⟨_, hF1, hF2⟩ := mem_binaryFeasibleSet_iff.mp hp
  have hsum := binaryF1_add_binaryF2 ε c p
  rw [hK_eq, discreteDobrushinCoeff_binaryVecKernel, le_div_iff₀ hdenom, mul_comm,
    add_comm (Real.exp ε * (1 - (Fintype.card X : ℝ) * c)) 1]
  linarith

/-- **Theorem 3 (`\label{thm:M1bound}`, tight equality)**: for `1 < |X|`, `1 < |Y|`,
`0 < c ≤ 1 / |X|`, and `0 ≤ ε < log (2 / (|X| * c))`,
`maxTVContraction X Y ε c = (exp ε - 1) / (exp ε * (1 - |X| * c) + 1)`. -/
theorem maxTVContraction_eq_of_lt_log [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hε0 : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε_lt : ε < Real.log (2 / ((Fintype.card X : ℝ) * c))) :
    maxTVContraction X Y ε c =
      (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (zero_lt_one.trans hX)
  rw [maxTVContraction_eq_maxTVContraction_fin2 hY,
    maxTVContraction_fin2_eq_of_lt_log hX hε0 hc0 hc1 hε_lt]

/-- **Theorem 1 (`\label{thm:summary}`, tight equality)**: for finite `X, Y` with `1 < |X|` and
`1 < |Y|`, `0 < c ≤ 1 / |X|`, and `0 ≤ ε`, `maxTVContraction X Y ε c = xiCoeff X ε c`. -/
theorem maxTVContraction_eq_xiCoeff [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε c : ℝ} (hε0 : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    maxTVContraction X Y ε c = xiCoeff X ε c := by
  have : Nonempty X := Fintype.card_pos_iff.mp (zero_lt_one.trans hX)
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hdenom : 0 < Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1 := by
    positivity [Real.exp_pos ε]
  rcases lt_or_ge ε (Real.log (2 / ((Fintype.card X : ℝ) * c))) with hlt | hge
  · rw [maxTVContraction_eq_maxTVContraction_fin2 hY,
      maxTVContraction_fin2_eq_of_lt_log hX hε0 hc0 hc1 hlt, xiCoeff_apply, min_eq_left]
    rw [div_le_one hdenom]
    have hexp_lt : Real.exp ε < 2 / ((Fintype.card X : ℝ) * c) := by
      rw [← Real.exp_log (div_pos two_pos (mul_pos hN hc0))]; exact Real.exp_lt_exp.mpr hlt
    have hprod : Real.exp ε * ((Fintype.card X : ℝ) * c) < 2 :=
      (lt_div_iff₀ (mul_pos hN hc0)).mp hexp_lt
    linarith
  · rw [maxTVContraction_eq_one_of_log_two_div_le hX hY hc0 hc1 hge, xiCoeff_apply, min_eq_right]
    rw [one_le_div hdenom]
    have hexp_ge : 2 / ((Fintype.card X : ℝ) * c) ≤ Real.exp ε := by
      rw [← Real.exp_log (div_pos two_pos (mul_pos hN hc0))]; exact Real.exp_le_exp.mpr hge
    have hprod : 2 ≤ Real.exp ε * ((Fintype.card X : ℝ) * c) :=
      (div_le_iff₀ (mul_pos hN hc0)).mp hexp_ge
    linarith

/-- At `c = 0`, `xiCoeff X ε 0 = (exp ε - 1) / (exp ε + 1)` (LDP bound). -/
theorem xiCoeff_zero [Fintype X] (ε : ℝ) :
    xiCoeff X ε 0 = (Real.exp ε - 1) / (Real.exp ε + 1) := by
  rw [xiCoeff_apply, mul_zero, sub_zero, mul_one, min_eq_left]
  rw [div_le_one (by positivity [Real.exp_pos ε])]; linarith

/-- **Remark 1 (`c → 0` limit of `xiCoeff`)**: `xiCoeff X ε c → (exp ε - 1) / (exp ε + 1)` as
`c → 0`. -/
theorem tendsto_xiCoeff_zero [Fintype X] (ε : ℝ) :
    Filter.Tendsto (xiCoeff X ε) (𝓝 0) (𝓝 ((Real.exp ε - 1) / (Real.exp ε + 1))) := by
  have hden : Filter.Tendsto
      (fun c : ℝ ↦ Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1)
      (𝓝 0) (𝓝 (Real.exp ε + 1)) := by
    simpa using
      (Continuous.tendsto (by fun_prop :
        Continuous fun c : ℝ ↦ Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1) 0)
  have hratio : Filter.Tendsto
      (fun c : ℝ ↦ (Real.exp ε - 1) / (Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1))
      (𝓝 0) (𝓝 ((Real.exp ε - 1) / (Real.exp ε + 1))) :=
    tendsto_const_nhds.div hden (by positivity [Real.exp_pos ε])
  have hmin : Filter.Tendsto (fun c ↦ xiCoeff X ε c) (𝓝 0)
      (𝓝 (min ((Real.exp ε - 1) / (Real.exp ε + 1)) 1)) := by
    simp_rw [xiCoeff_apply]
    exact hratio.min (tendsto_const_nhds (x := (1 : ℝ)))
  rwa [min_eq_left ((div_le_one (by positivity [Real.exp_pos ε])).mpr (by linarith))] at hmin

/-- **Remark 1 (`c → 0⁺` limit of `maxTVContraction`)**: for `1 < |X|`, `1 < |Y|`, and `0 ≤ ε`,
`maxTVContraction X Y ε c → (exp ε - 1) / (exp ε + 1)` as `c → 0⁺`. -/
theorem tendsto_maxTVContraction_nhdsWithin_zero [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y) {ε : ℝ} (hε : 0 ≤ ε) :
    Filter.Tendsto (maxTVContraction X Y ε) (𝓝[>] 0)
      (𝓝 ((Real.exp ε - 1) / (Real.exp ε + 1))) := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (zero_lt_one.trans hX)
  have hmem : Set.Ioc (0 : ℝ) (1 / (Fintype.card X : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (one_div_pos.mpr hN)
  refine ((tendsto_xiCoeff_zero (X := X) ε).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hmem] with c hc
  exact (maxTVContraction_eq_xiCoeff hX hY hε hc.1 hc.2).symm

/-- At `c = 1 / |X|` on nonempty finite `X`, `xiCoeff X ε (1 / |X|) = min (exp ε - 1) 1`. -/
theorem xiCoeff_one_div_card [Fintype X] [Nonempty X] (ε : ℝ) :
    xiCoeff X ε (1 / (Fintype.card X : ℝ)) = min (Real.exp ε - 1) 1 := by
  have hN : (Fintype.card X : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [xiCoeff_apply, mul_one_div_cancel hN, sub_self, mul_zero, zero_add, div_one]

/-- **Repaired Remark 1 (`c = 1 / |X|`)**: for `1 < |X|`, `1 < |Y|`, and `0 ≤ ε`,
`maxTVContraction X Y ε (1 / |X|) = min (exp ε - 1) 1`. -/
theorem maxTVContraction_one_div_card [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y) {ε : ℝ} (hε : 0 ≤ ε) :
    maxTVContraction X Y ε (1 / (Fintype.card X : ℝ)) = min (Real.exp ε - 1) 1 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (zero_lt_one.trans hX)
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (zero_lt_one.trans hX)
  rw [maxTVContraction_eq_xiCoeff hX hY hε (one_div_pos.mpr hN) le_rfl, xiCoeff_one_div_card]

/-- In the sub-threshold regime `0 ≤ ε ≤ log 2`, Remark 1's untruncated identity holds:
`maxTVContraction X Y ε (1 / |X|) = exp ε - 1`. -/
theorem maxTVContraction_one_div_card_of_le_log_two [Fintype X] [Fintype Y]
    (hX : 1 < Fintype.card X) (hY : 1 < Fintype.card Y)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ Real.log 2) :
    maxTVContraction X Y ε (1 / (Fintype.card X : ℝ)) = Real.exp ε - 1 := by
  rw [maxTVContraction_one_div_card hX hY hε0, min_eq_left]
  have hexp : Real.exp ε ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hε2
  linarith

/-- **Literal Remark 1 counterexample (`sections/higherprivacy.tex:41-43`)**: when `ε > log 2`,
the untruncated claim `η_TV(ε, 1 / |X|) = exp ε - 1` fails; on `Fin 2`, `c = 1 / 2`, `ε = log 3`,
`maxTVContraction (Fin 2) (Fin 2) (log 3) (1 / 2) = 1 < 2 = exp (log 3) - 1`. -/
theorem remark1_literal_counterexample :
    0 ≤ Real.log 3 ∧
    (1 / 2 : ℝ) = 1 / (Fintype.card (Fin 2) : ℝ) ∧
    maxTVContraction (Fin 2) (Fin 2) (Real.log 3) (1 / 2) = 1 ∧
    Real.exp (Real.log 3) - 1 = 2 ∧
    maxTVContraction (Fin 2) (Fin 2) (Real.log 3) (1 / 2) < Real.exp (Real.log 3) - 1 := by
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hcard : (1 / 2 : ℝ) = 1 / (Fintype.card (Fin 2) : ℝ) := by simp
  have hexp : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hmax : maxTVContraction (Fin 2) (Fin 2) (Real.log 3) (1 / 2) = 1 := by
    rw [hcard, maxTVContraction_one_div_card (by decide) (by decide) hlog, hexp]
    norm_num
  refine ⟨hlog, hcard, hmax, by linarith, by linarith⟩

/-- Optimal `2 × 2` binary-input, binary-output `(ε, c)`-PML mechanism. -/
noncomputable def optimalBinaryInputKernel (ε c : ℝ) (x y : Fin 2) : ℝ :=
  if x = y then
    (Real.exp ε * (1 - c)) / (Real.exp ε * (1 - 2 * c) + 1)
  else
    (1 - Real.exp ε * c) / (Real.exp ε * (1 - 2 * c) + 1)

/-- Definitional unfolding of `optimalBinaryInputKernel`. -/
lemma optimalBinaryInputKernel_def (ε c : ℝ) :
    optimalBinaryInputKernel ε c = fun x y : Fin 2 ↦
      if x = y then
        (Real.exp ε * (1 - c)) / (Real.exp ε * (1 - 2 * c) + 1)
      else
        (1 - Real.exp ε * c) / (Real.exp ε * (1 - 2 * c) + 1) := by
  rfl

/-- Pointwise evaluation of `optimalBinaryInputKernel`. -/
@[simp, grind =]
lemma optimalBinaryInputKernel_apply (ε c : ℝ) (x y : Fin 2) :
    optimalBinaryInputKernel ε c x y =
      if x = y then
        (Real.exp ε * (1 - c)) / (Real.exp ε * (1 - 2 * c) + 1)
      else
        (1 - Real.exp ε * c) / (Real.exp ε * (1 - 2 * c) + 1) := by
  rfl

/-- For `c ≤ 1 / 2`, `optimalBinaryInputKernel ε c` coincides with the two-level binary mechanism
`binaryVecKernel (twoLevelVec {0} ε c)` on `Fin 2`. -/
theorem optimalBinaryInputKernel_eq_binaryVecKernel {ε c : ℝ} (hc1 : c ≤ 1 / 2) :
    optimalBinaryInputKernel ε c =
      binaryVecKernel (twoLevelVec ({0} : Finset (Fin 2)) ε c) := by
  have h12c : 0 ≤ 1 - 2 * c := by linarith
  have hdenom : 1 + Real.exp ε * (1 - 2 * c) ≠ 0 := by positivity [Real.exp_pos ε]
  have hM : (Real.exp ε * (1 - c)) / (Real.exp ε * (1 - 2 * c) + 1) =
      twoLevelMaxVal (Fin 2) ε c 1 := by
    rw [twoLevelMaxVal_apply]; simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, mul_one]
    rw [add_comm (1 : ℝ)]
  have hm : (1 - Real.exp ε * c) / (Real.exp ε * (1 - 2 * c) + 1) =
      twoLevelMinVal (Fin 2) ε c 1 := by
    rw [twoLevelMinVal_apply]; simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, mul_one]
    rw [add_comm (1 : ℝ)]
  have hM1 : 1 - twoLevelMaxVal (Fin 2) ε c 1 = twoLevelMinVal (Fin 2) ε c 1 := by
    rw [twoLevelMaxVal_apply, twoLevelMinVal_apply]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, mul_one]
    rw [one_sub_div hdenom]; congr 1; ring
  have hm1 : 1 - twoLevelMinVal (Fin 2) ε c 1 = twoLevelMaxVal (Fin 2) ε c 1 := by linarith [hM1]
  ext x y
  simp only [optimalBinaryInputKernel_apply, binaryVecKernel_apply, twoLevelVec_apply,
    Finset.mem_singleton, Finset.card_singleton, hM, hm]
  fin_cases x <;> fin_cases y
  · simp
  · simpa using hM1.symm
  · simp
  · simpa using hm1.symm

/-- For `0 ≤ ε` and `c ≤ 1 / 2`, the Dobrushin coefficient of `optimalBinaryInputKernel ε c` is
`(exp ε - 1) / (exp ε * (1 - 2 * c) + 1)`. -/
theorem discreteDobrushinCoeff_optimalBinaryInputKernel {ε c : ℝ}
    (hε : 0 ≤ ε) (hc1 : c ≤ 1 / 2) :
    discreteDobrushinCoeff (optimalBinaryInputKernel ε c) =
      (Real.exp ε - 1) / (Real.exp ε * (1 - 2 * c) + 1) := by
  rw [optimalBinaryInputKernel_eq_binaryVecKernel hc1]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hc1' : c ≤ 1 / (Fintype.card (Fin 2) : ℝ) := by rwa [hcard]
  have hdob := (discreteDobrushinCoeff_and_binaryF_twoLevelVec
    (S := ({0} : Finset (Fin 2))) (Finset.singleton_nonempty 0) (by decide) hε hc1').1
  rwa [hcard] at hdob

/-- For `0 < c ≤ 1 / 2` and `0 ≤ ε < log (1 / c)`,
`optimalBinaryInputKernel ε c ∈ ℳ(ε, c)` with strictly positive entries. -/
theorem optimalBinaryInputKernel_mem_pmlMechanismClass {ε c : ℝ}
    (hε0 : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hε_lt : ε < Real.log (1 / c)) :
    optimalBinaryInputKernel ε c ∈ pmlMechanismClass (Fin 2) (Fin 2) ε c ∧
      ∀ x y : Fin 2, 0 < optimalBinaryInputKernel ε c x y := by
  rw [optimalBinaryInputKernel_eq_binaryVecKernel hc1]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hc1' : c ≤ 1 / (Fintype.card (Fin 2) : ℝ) := by rwa [hcard]
  have hexp_lt : Real.exp ε < 1 / c := by
    rw [← Real.exp_log (one_div_pos.mpr hc0)]; exact Real.exp_lt_exp.mpr hε_lt
  have hprod : Real.exp ε * c < 1 := (lt_div_iff₀ hc0).mp hexp_lt
  exact binaryVecKernel_twoLevelVec_mem_pmlMechanismClass
    (Finset.singleton_nonempty 0) (by decide) hε0 hc0.le hc1'
    (by simp [hprod]) (by simp only [Finset.card_singleton, Nat.cast_one, hcard]; linarith)

/-- At `c = 0`, `optimalBinaryInputKernel ε 0` simplifies to Warner's binary randomized response. -/
theorem optimalBinaryInputKernel_zero (ε : ℝ) (x y : Fin 2) :
    optimalBinaryInputKernel ε 0 x y =
      if x = y then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1) := by
  simp [optimalBinaryInputKernel_apply]

/-- **Example 1 footnote (`sections/higherprivacy.tex:65`, `ℓ₁`-ball)**: for any probability
distribution `P` on `Fin 2`, `P ∈ priorRegion (Fin 2) c` iff
`∑ x : Fin 2, |P x - 1 / 2| ≤ 1 - 2 * c`. -/
theorem mem_priorRegion_fin2_iff_l1_ball {P : Fin 2 → ℝ} (hP : IsProbDist P) (c : ℝ) :
    P ∈ priorRegion (Fin 2) c ↔ (∑ x : Fin 2, |P x - 1 / 2|) ≤ 1 - 2 * c := by
  have hsum : P 0 + P 1 = 1 := by simpa [Fin.sum_univ_two] using hP.sum_eq_one
  have hl1 : (∑ x : Fin 2, |P x - 1 / 2|) = 2 * |P 0 - 1 / 2| := by
    rw [Fin.sum_univ_two, show P 1 - 1 / 2 = -(P 0 - 1 / 2) by linarith, abs_neg]; ring
  rw [mem_priorRegion_iff, hl1, Fin.forall_fin_two]
  refine ⟨fun ⟨_, hc0, hc1⟩ ↦ ?_, fun hle ↦ ⟨hP, ?_, ?_⟩⟩
  · have h0 : -(1 / 2 - c) ≤ P 0 - 1 / 2 := by linarith
    have h1 : P 0 - 1 / 2 ≤ 1 / 2 - c := by linarith
    linarith [abs_le.mpr ⟨h0, h1⟩]
  · have hab : |P 0 - 1 / 2| ≤ 1 / 2 - c := by linarith
    linarith [(abs_le.mp hab).1]
  · have hab : |P 0 - 1 / 2| ≤ 1 / 2 - c := by linarith
    linarith [(abs_le.mp hab).2]

/-- **Example 1 footnote (`sections/higherprivacy.tex:65`, TV ball)**: for any probability
distribution `P` on `Fin 2`, `P ∈ priorRegion (Fin 2) c` iff
`finTvDist P (uniformDist (Fin 2)) ≤ 1 / 2 - c`. -/
theorem mem_priorRegion_fin2_iff_finTvDist_uniform {P : Fin 2 → ℝ} (hP : IsProbDist P) (c : ℝ) :
    P ∈ priorRegion (Fin 2) c ↔ finTvDist P (uniformDist (Fin 2)) ≤ 1 / 2 - c := by
  have htv : finTvDist P (uniformDist (Fin 2)) = (1 / 2 : ℝ) * ∑ x : Fin 2, |P x - 1 / 2| := by
    rw [finTvDist_apply]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [uniformDist_apply (Fin 2) x, Fintype.card_fin]; norm_num
  rw [mem_priorRegion_fin2_iff_l1_ball hP c, htv]
  constructor <;> intro h <;> linarith

/-- **Remark 2 counterexample (`sections/higherprivacy.tex:44-54`)**: for `X = Fin 3`, `c = 1 / 4`,
and `ε = log (9 / 4)`, the two-level values `M₁ = 27 / 25 > 1` (`q = 1`) and `m₂ = -2 / 25 < 0`
(`q = 2`) fall outside `[0, 1]`. -/
theorem twoLevelMaxVal_gt_one_and_twoLevelMinVal_lt_zero_fin3 :
    0 < (1 / 4 : ℝ) ∧
    (1 / 4 : ℝ) ≤ 1 / (Fintype.card (Fin 3) : ℝ) ∧
    0 ≤ Real.log (9 / 4 : ℝ) ∧
    Real.log (9 / 4 : ℝ) < Real.log (2 / ((Fintype.card (Fin 3) : ℝ) * (1 / 4 : ℝ))) ∧
    1 < twoLevelMaxVal (Fin 3) (Real.log (9 / 4 : ℝ)) (1 / 4 : ℝ) 1 ∧
    twoLevelMinVal (Fin 3) (Real.log (9 / 4 : ℝ)) (1 / 4 : ℝ) 2 < 0 := by
  have hexp : Real.exp (Real.log (9 / 4 : ℝ)) = 9 / 4 := Real.exp_log (by norm_num)
  refine ⟨by norm_num, by simp; norm_num, Real.log_nonneg (by norm_num), ?_, ?_, ?_⟩
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [twoLevelMaxVal_apply, hexp]; simp; norm_num
  · rw [twoLevelMinVal_apply, hexp]; simp; norm_num

end BinaryExtremalAndTheorem1

end Papers.arxiv_2601_09498
