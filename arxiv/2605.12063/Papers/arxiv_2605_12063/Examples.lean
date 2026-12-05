module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Papers.arxiv_2605_12063.ExamplesNonIndicator

/-!
# Examples Part 2: Non-Indicator Maximizer Uniqueness and Weak vs. Strong LFD Separation

Continues `ExamplesNonIndicator` for Section VI and Appendix B of Managoli and Prabhakaran
(`arXiv:2605.12063v2`) under standard Lean axioms.

## Main declarations
* `nonIndicator_maximizer_unique_up_to_scaling`, `nonIndicator_maximizers_eq`
  (`\label{lm:eg_achievability}`, App. B-A), `IsIndicatorWeight`, and
  `gammaObj_nonIndicator_lt_advGamma_of_disjoint_sets` (Sec. VI-A).
* `weakLFDExampleP0`, `weakLFDExampleP1`, `isWeakLFDPair_weakLFDExample`,
  `not_isLFDPair_weakLFDExample`, `exists_weakLFDPair_without_isLFDPair` (Sec. II-B Remark 1,
  Sec. VI-B `\label{sec:example_weak_vs_strong}`,
  App. B-C `\label{sec:example_weak_vs_strong_extra}`).

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section VI-A (`\label{sec:example_nonindicator}`, lines 601–611) and Appendix B-A
    (`\label{lm:eg_achievability}`, lines 987–1012).
  - Section VI-B (`\label{sec:example_weak_vs_strong}`, lines 613–617) and Appendix B-C
    (`\label{sec:example_weak_vs_strong_extra}`, lines 1057–1091).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

private theorem sum_fin_three (f : Fin 3 → ℝ) : (∑ x : Fin 3, f x) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private theorem gammaObj_le_of_mem {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {fPlus fMinus p q : X → ℝ} (hp : p ∈ P0) (hq : q ∈ P1) :
    gammaObj P0 P1 fPlus fMinus ≤ gammaRatio fPlus fMinus p q := by
  rw [gammaObj_def]; exact (biInf_le _ hp).trans (biInf_le _ hq)

private theorem ennreal_div_le_of_le_mul {a b c : ℝ≥0∞} (h : a ≤ c * b) : a / b ≤ c := by
  by_cases hb0 : b = 0
  · subst hb0; rw [mul_zero, nonpos_iff_eq_zero] at h; simp [h]
  · by_cases hbt : b = ⊤
    · subst hbt; simp
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mpr h

private theorem cRatio_le_of_mul_le {X : Type*} [Fintype X] {fPlus fMinus p p' q q' : X → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hqP : 0 ≤ distExpect q fPlus) (hq'M : 0 ≤ distExpect q' fMinus)
    (h : distExpect q fPlus * distExpect p fMinus ≤
      c * (distExpect q' fMinus * distExpect p' fPlus)) :
    cRatio fPlus fMinus p p' q q' ≤ ENNReal.ofReal c := by
  rw [cRatio_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def, ennrealExpect_def,
    ← ENNReal.ofReal_mul hqP, ← ENNReal.ofReal_mul hq'M]
  exact ennreal_div_le_of_le_mul (ENNReal.ofReal_mul hc ▸ ENNReal.ofReal_le_ofReal h)

private theorem iSup_extLikelihoodRatio_eq {X : Type*} {p q : X → ℝ} {r : ℝ}
    (hp : ∀ x, 0 < p x) (x₀ : X) (hle : ∀ x, q x / p x ≤ r) (heq : q x₀ / p x₀ = r) :
    (⨆ x : X, extLikelihoodRatio p q x) = ENNReal.ofReal r := by
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [extLikelihoodRatio_eq_ofReal_div (hp x)]; exact ENNReal.ofReal_le_ofReal (hle x)
  · rw [← heq, ← extLikelihoodRatio_eq_ofReal_div (hp x₀)]; exact le_iSup _ x₀

private theorem distExpect_nonIndicatorQ (f : Fin 3 → ℝ) :
    distExpect nonIndicatorQ f = (f 0 + f 1 + f 2) / 3 := by
  rw [distExpect_def, sum_fin_three]; simp only [nonIndicatorQ_apply]; ring

private theorem distExpect_nonIndicatorP0Dist (lam : ℝ) (f : Fin 3 → ℝ) :
    distExpect (nonIndicatorP0Dist lam) f =
      lam * (f 0 + f 2) / 2 + (1 - lam) * (f 1 + 3 * f 2) / 4 := by
  rw [distExpect_def, sum_fin_three, nonIndicatorP0Dist_def]; dsimp; ring

/-! ### Section 1: 3-Letter Optimal Weight Uniqueness and Indicator Suboptimality -/

/-- Positive scaling of `(nonIndicatorOptFPlus, nonIndicatorOptFMinus)` preserves `gammaObj = 4`. -/
theorem gammaObj_smul_nonIndicatorOpt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gammaObj nonIndicatorP0 nonIndicatorP1
      (α • nonIndicatorOptFPlus) (β • nonIndicatorOptFMinus) = 4 := by
  rw [← gammaObj_nonIndicatorOpt, gammaObj_def, gammaObj_def]
  exact iInf_congr fun p ↦ iInf_congr fun _ ↦ iInf_congr fun q ↦ iInf_congr fun _ ↦
    gammaRatio_smul hα hβ nonIndicatorOptFPlus nonIndicatorOptFMinus p q

private theorem eq_smul_nonIndicatorOptFPlus {f : Fin 3 → ℝ}
    (h1 : f 1 = 3 * f 0) (h2 : f 2 = 0) : f = f 1 • nonIndicatorOptFPlus := by
  ext x; fin_cases x <;>
    · simp only [Pi.smul_apply, smul_eq_mul, nonIndicatorOptFPlus_def]; dsimp; linarith

private theorem eq_smul_nonIndicatorOptFMinus {f : Fin 3 → ℝ}
    (h0 : f 0 = 0) (h1 : f 1 = 0) : f = f 2 • nonIndicatorOptFMinus := by
  ext x; fin_cases x <;>
    · simp only [Pi.smul_apply, smul_eq_mul, nonIndicatorOptFMinus_def]; dsimp; linarith

private theorem mul_le_of_four_le_gammaRatio {fPlus fMinus p q : Fin 3 → ℝ}
    (hqP : 0 ≤ distExpect q fPlus) (hpM : 0 ≤ distExpect p fMinus)
    (hqM : 0 < distExpect q fMinus) (hpP : 0 < distExpect p fPlus)
    (h : (4 : ℝ≥0∞) ≤ gammaRatio fPlus fMinus p q) :
    4 * (distExpect q fMinus * distExpect p fPlus) ≤
      distExpect q fPlus * distExpect p fMinus := by
  rw [gammaRatio_eq_ofReal hqP hqM hpP, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg hqP hpM) (mul_pos hqM hpP).le)] at h
  exact (le_div_iff₀ (mul_pos hqM hpP)).mp h

/-- Uniqueness of the maximizing weight pair up to independent positive scaling: a valid weight
pair `(f_+, f_-)` achieves `gammaObj nonIndicatorP0 nonIndicatorP1 f_+ f_- = 4` if and only if
`f_+ = α • (1 / 3, 1, 0)` and `f_- = β • (0, 0, 1)` for some `α > 0` and `β > 0`. -/
theorem nonIndicator_maximizer_unique_up_to_scaling {fPlus fMinus : Fin 3 → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs (Fin 3)) :
    gammaObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus = 4 ↔
      ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
        fPlus = α • nonIndicatorOptFPlus ∧ fMinus = β • nonIndicatorOptFMinus := by
  refine ⟨fun h_eq ↦ ?_, fun ⟨α, hα, β, hβ, h1, h2⟩ ↦
    h1 ▸ h2 ▸ gammaObj_smul_nonIndicatorOpt hα hβ⟩
  rcases mem_validWeightPairs_iff.mp hfg with ⟨hfP, hfM, _⟩
  dsimp at hfP hfM
  have hfP0 := hfP 0; have hfP1 := hfP 1; have hfP2 := hfP 2
  have hfM0 := hfM 0; have hfM1 := hfM 1; have hfM2 := hfM 2
  have h_le : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      (4 : ℝ≥0∞) ≤ gammaRatio fPlus fMinus (nonIndicatorP0Dist lam) nonIndicatorQ :=
    fun lam hlam ↦ h_eq ▸ gammaObj_le_of_mem (nonIndicatorP0Dist_mem hlam)
      (mem_nonIndicatorP1_iff.mpr rfl)
  have h_star := h_le (1 / 3) ⟨by norm_num, by norm_num⟩
  have h_p0 := h_le 0 ⟨le_rfl, zero_le_one⟩
  have h_p1 := h_le 1 ⟨zero_le_one, le_rfl⟩
  have hqP := distExpect_nonIndicatorQ fPlus
  have hqM := distExpect_nonIndicatorQ fMinus
  have hstarP : distExpect (nonIndicatorP0Dist (1 / 3)) fPlus =
      (fPlus 0 + fPlus 1 + 4 * fPlus 2) / 6 := by rw [distExpect_nonIndicatorP0Dist]; ring
  have hstarM : distExpect (nonIndicatorP0Dist (1 / 3)) fMinus =
      (fMinus 0 + fMinus 1 + 4 * fMinus 2) / 6 := by rw [distExpect_nonIndicatorP0Dist]; ring
  have hfP_sum_pos : 0 < fPlus 0 + fPlus 1 + fPlus 2 := by
    by_contra hnot
    have h0 : ennrealExpect nonIndicatorQ fPlus = 0 := by
      rw [ennrealExpect_def, hqP]; exact ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [gammaRatio_def, h0, zero_mul, ENNReal.zero_div] at h_star
    exact absurd h_star (by norm_num)
  have hfM_sum_pos : 0 < fMinus 0 + fMinus 1 + fMinus 2 := by
    by_contra hnot
    have h0 : ennrealExpect (nonIndicatorP0Dist (1 / 3)) fMinus = 0 := by
      rw [ennrealExpect_def, hstarM]; exact ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [gammaRatio_def, h0, mul_zero, ENNReal.zero_div] at h_star
    exact absurd h_star (by norm_num)
  have h_star_mul := mul_le_of_four_le_gammaRatio (by linarith) (by linarith)
    (by linarith) (by linarith) h_star
  rw [hqP, hstarM, hqM, hstarP] at h_star_mul
  have h_ident :
      3 * ((fPlus 0 + fPlus 1) * (fMinus 0 + fMinus 1)) +
        15 * (fPlus 2 * (fMinus 0 + fMinus 1)) + 12 * (fPlus 2 * fMinus 2) ≤ 0 := by
    rw [show 3 * ((fPlus 0 + fPlus 1) * (fMinus 0 + fMinus 1)) +
        15 * (fPlus 2 * (fMinus 0 + fMinus 1)) + 12 * (fPlus 2 * fMinus 2) =
        18 * (4 * ((fMinus 0 + fMinus 1 + fMinus 2) / 3 *
          ((fPlus 0 + fPlus 1 + 4 * fPlus 2) / 6)) -
          (fPlus 0 + fPlus 1 + fPlus 2) / 3 *
            ((fMinus 0 + fMinus 1 + 4 * fMinus 2) / 6)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h_star_mul)
  have h_t1 := mul_nonneg (add_nonneg hfP0 hfP1) (add_nonneg hfM0 hfM1)
  have h_t2 := mul_nonneg hfP2 (add_nonneg hfM0 hfM1)
  have h_t3 := mul_nonneg hfP2 hfM2
  have h_fP2_fM2 : fPlus 2 * fMinus 2 = 0 := by linarith only [h_ident, h_t1, h_t2, h_t3]
  have h_fP_fM01 : (fPlus 0 + fPlus 1) * (fMinus 0 + fMinus 1) = 0 := by
    linarith only [h_ident, h_t1, h_t2, h_t3]
  have h_fP2_fM01 : fPlus 2 * (fMinus 0 + fMinus 1) = 0 := by
    linarith only [h_ident, h_t1, h_t2, h_t3]
  have h_fM2_pos : 0 < fMinus 2 := by
    by_contra hnot
    have hfM2_zero : fMinus 2 = 0 := le_antisymm (not_lt.mp hnot) hfM2
    have h_m01_pos : 0 < fMinus 0 + fMinus 1 := by linarith
    have hfP01_zero := (mul_eq_zero.mp h_fP_fM01).resolve_right h_m01_pos.ne'
    have hfP2_zero := (mul_eq_zero.mp h_fP2_fM01).resolve_right h_m01_pos.ne'
    linarith
  have hfP2_zero : fPlus 2 = 0 := (mul_eq_zero.mp h_fP2_fM2).resolve_right h_fM2_pos.ne'
  have h_fP01_pos : 0 < fPlus 0 + fPlus 1 := by linarith
  have h_fM01_zero := (mul_eq_zero.mp h_fP_fM01).resolve_left h_fP01_pos.ne'
  have hfM0_zero : fMinus 0 = 0 := by linarith
  have hfM1_zero : fMinus 1 = 0 := by linarith
  have hp0P : distExpect (nonIndicatorP0Dist 0) fPlus = fPlus 1 / 4 := by
    rw [distExpect_nonIndicatorP0Dist, hfP2_zero]; ring
  have hp0M : distExpect (nonIndicatorP0Dist 0) fMinus = 3 * fMinus 2 / 4 := by
    rw [distExpect_nonIndicatorP0Dist, hfM0_zero, hfM1_zero]; ring
  have hp1P : distExpect (nonIndicatorP0Dist 1) fPlus = fPlus 0 / 2 := by
    rw [distExpect_nonIndicatorP0Dist, hfP2_zero]; ring
  have hp1M : distExpect (nonIndicatorP0Dist 1) fMinus = fMinus 2 / 2 := by
    rw [distExpect_nonIndicatorP0Dist, hfM0_zero, hfM1_zero]; ring
  have hfP1_pos : 0 < fPlus 1 := by
    by_contra hnot
    have hfP1_zero : fPlus 1 = 0 := le_antisymm (not_lt.mp hnot) hfP1
    have hfP0_pos : 0 < fPlus 0 := by linarith
    have hm := mul_le_of_four_le_gammaRatio (by linarith) (by linarith)
      (by linarith) (by linarith) h_p1
    rw [hqP, hp1M, hqM, hp1P, hfP1_zero, hfP2_zero, hfM0_zero, hfM1_zero] at hm
    nlinarith only [hm, hfP0_pos, h_fM2_pos]
  have h_p0_mul := mul_le_of_four_le_gammaRatio (by linarith) (by linarith)
    (by linarith) (by linarith) h_p0
  rw [hqP, hp0M, hqM, hp0P, hfP2_zero, hfM0_zero, hfM1_zero] at h_p0_mul
  have hfP1_le : fPlus 1 ≤ 3 * fPlus 0 := by nlinarith only [h_p0_mul, h_fM2_pos]
  have hfP0_pos : 0 < fPlus 0 := by linarith only [hfP1_pos, hfP1_le]
  have h_p1_mul := mul_le_of_four_le_gammaRatio (by linarith) (by linarith)
    (by linarith) (by linarith) h_p1
  rw [hqP, hp1M, hqM, hp1P, hfP2_zero, hfM0_zero, hfM1_zero] at h_p1_mul
  have hfP1_eq : fPlus 1 = 3 * fPlus 0 := by nlinarith only [hfP1_le, h_p1_mul, h_fM2_pos]
  exact ⟨fPlus 1, hfP1_pos, fMinus 2, h_fM2_pos,
    eq_smul_nonIndicatorOptFPlus hfP1_eq hfP2_zero,
    eq_smul_nonIndicatorOptFMinus hfM0_zero hfM1_zero⟩

/-- Exact characterization of the valid weight pairs attaining `gammaObj = 4`: `(f_+, f_-)` is a
valid weight pair with `gammaObj nonIndicatorP0 nonIndicatorP1 f_+ f_- = 4` if and only if
`f_+ = α • (1 / 4, 3 / 4, 0)` and `f_- = β • (0, 0, 1)` for some `α ∈ (0, 4 / 3]` and
`β ∈ (0, 1]`. -/
theorem nonIndicator_maximizers_eq {fPlus fMinus : Fin 3 → ℝ} :
    ((fPlus, fMinus) ∈ validWeightPairs (Fin 3) ∧
      gammaObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus = 4) ↔
      ∃ α ∈ Set.Ioc (0 : ℝ) (4 / 3), ∃ β ∈ Set.Ioc (0 : ℝ) 1,
        fPlus = α • nonIndicatorOptFPlusProb ∧ fMinus = β • nonIndicatorOptFMinus := by
  have h_scale (α : ℝ) : α • nonIndicatorOptFPlusProb = (3 * α / 4) • nonIndicatorOptFPlus := by
    ext x; fin_cases x <;>
      · simp only [Pi.smul_apply, smul_eq_mul, nonIndicatorOptFPlusProb_def,
          nonIndicatorOptFPlus_def]; dsimp; ring
  constructor
  · rintro ⟨hfg, h_eq⟩
    obtain ⟨α₀, hα₀, β, hβ, hfP, hfM⟩ :=
      (nonIndicator_maximizer_unique_up_to_scaling hfg).mp h_eq
    rcases mem_validWeightPairs_iff.mp hfg with ⟨_, _, hsum⟩
    have hsum1 := hsum 1
    have hsum2 := hsum 2
    rw [hfP, hfM] at hsum1 hsum2
    simp only [Pi.smul_apply, smul_eq_mul, nonIndicatorOptFPlus_def, nonIndicatorOptFMinus_def]
      at hsum1 hsum2
    dsimp at hsum1 hsum2
    refine ⟨4 * α₀ / 3, ⟨by linarith, by linarith⟩, β, ⟨hβ, by linarith⟩, ?_, hfM⟩
    rw [h_scale, show 3 * (4 * α₀ / 3) / 4 = α₀ by ring, hfP]
  · rintro ⟨α, ⟨hα0, hα1⟩, β, ⟨hβ0, hβ1⟩, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_validWeightPairs_iff]
      refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
      · fin_cases x <;> · simp only [Pi.smul_apply, smul_eq_mul,
          nonIndicatorOptFPlusProb_def]; dsimp; linarith
      · fin_cases x <;> · simp only [Pi.smul_apply, smul_eq_mul,
          nonIndicatorOptFMinus_def]; dsimp; linarith
      · fin_cases x <;> · simp only [Pi.smul_apply, smul_eq_mul,
          nonIndicatorOptFPlusProb_def, nonIndicatorOptFMinus_def]; dsimp; linarith
    · rw [h_scale]
      exact gammaObj_smul_nonIndicatorOpt (by linarith) hβ0

/-- A weight function `f : X → ℝ` is an indicator weight if `f(x) ∈ {0, 1}` for every `x : X`. -/
def IsIndicatorWeight {X : Type*} (f : X → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

theorem isIndicatorWeight_def {X : Type*} (f : X → ℝ) :
    IsIndicatorWeight f = ∀ x, f x = 0 ∨ f x = 1 := by rfl

@[simp] theorem isIndicatorWeight_iff {X : Type*} {f : X → ℝ} :
    IsIndicatorWeight f ↔ ∀ x, f x = 0 ∨ f x = 1 := by rfl

/-- The indicator weight pair `f_+ = (0, 1, 0)` and `f_- = (0, 0, 1)` attains
`gammaObj nonIndicatorP0 nonIndicatorP1 ![0, 1, 0] ![0, 0, 1] = 3`. -/
theorem gammaObj_nonIndicator_indicator_three :
    gammaObj nonIndicatorP0 nonIndicatorP1 ![0, 1, 0] ![0, 0, 1] = 3 := by
  have hfP : ∀ x : Fin 3, 0 ≤ (![0, 1, 0] : Fin 3 → ℝ) x := fun x ↦ by fin_cases x <;> norm_num
  have hfM : ∀ x : Fin 3, 0 ≤ (![0, 0, 1] : Fin 3 → ℝ) x := fun x ↦ by fin_cases x <;> norm_num
  rw [gammaObj_nonIndicator_eq_min_endpoints hfP hfM]
  have hp0 : gammaRatio ![0, 1, 0] ![0, 0, 1] (nonIndicatorP0Dist 0) nonIndicatorQ = 3 := by
    rw [gammaRatio_eq_ofReal (by rw [distExpect_nonIndicatorQ]; norm_num)
      (by rw [distExpect_nonIndicatorQ]; norm_num)
      (by rw [distExpect_nonIndicatorP0Dist]; norm_num), distExpect_nonIndicatorQ,
      distExpect_nonIndicatorQ, distExpect_nonIndicatorP0Dist, distExpect_nonIndicatorP0Dist]
    norm_num
  have hp1 : gammaRatio ![0, 1, 0] ![0, 0, 1] (nonIndicatorP0Dist 1) nonIndicatorQ = ⊤ := by
    have hnum : ennrealExpect nonIndicatorQ ![0, 1, 0] *
        ennrealExpect (nonIndicatorP0Dist 1) ![0, 0, 1] ≠ 0 := by
      rw [ennrealExpect_def, ennrealExpect_def, distExpect_nonIndicatorQ,
        distExpect_nonIndicatorP0Dist]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hden : ennrealExpect (nonIndicatorP0Dist 1) ![0, 1, 0] = 0 := by
      rw [ennrealExpect_def, distExpect_nonIndicatorP0Dist]; norm_num
    rw [gammaRatio_def, hden, mul_zero, ENNReal.div_zero hnum]
  rw [hp0, hp1]; simp

/-- Any valid weight pair `(f_+, f_-)` whose rightward weight `f_+` is `{0, 1}`-valued satisfies
`gammaObj nonIndicatorP0 nonIndicatorP1 f_+ f_- ≤ 3` (including any indicator `f_-`). -/
theorem gammaObj_nonIndicator_le_three_of_isIndicatorWeight {fPlus fMinus : Fin 3 → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs (Fin 3)) (hfPlus : IsIndicatorWeight fPlus) :
    gammaObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus ≤ 3 := by
  rcases mem_validWeightPairs_iff.mp hfg with ⟨hfP, hfM, h_sum_le⟩
  dsimp at hfP hfM h_sum_le
  have h0_sum := h_sum_le 0; have h1_sum := h_sum_le 1; have h2_sum := h_sum_le 2
  have h_p : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      distExpect nonIndicatorQ fPlus * distExpect (nonIndicatorP0Dist lam) fMinus ≤
        3 * (distExpect nonIndicatorQ fMinus * distExpect (nonIndicatorP0Dist lam) fPlus) →
      gammaObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus ≤ 3 := fun lam hlam hmul ↦ by
    refine (gammaObj_le_of_mem (nonIndicatorP0Dist_mem hlam)
      (mem_nonIndicatorP1_iff.mpr rfl)).trans ?_
    rw [← cRatio_diag]
    exact (cRatio_le_of_mul_le (by norm_num)
      (distExpect_nonneg isProbDist_nonIndicatorQ.nonneg hfP)
      (distExpect_nonneg isProbDist_nonIndicatorQ.nonneg hfM) hmul).trans (by norm_num)
  have h_or :
      distExpect nonIndicatorQ fPlus * distExpect (nonIndicatorP0Dist 0) fMinus ≤
        3 * (distExpect nonIndicatorQ fMinus * distExpect (nonIndicatorP0Dist 0) fPlus) ∨
      distExpect nonIndicatorQ fPlus * distExpect (nonIndicatorP0Dist 1) fMinus ≤
        3 * (distExpect nonIndicatorQ fMinus * distExpect (nonIndicatorP0Dist 1) fPlus) := by
    rw [distExpect_nonIndicatorQ, distExpect_nonIndicatorQ,
      distExpect_nonIndicatorP0Dist, distExpect_nonIndicatorP0Dist,
      distExpect_nonIndicatorP0Dist, distExpect_nonIndicatorP0Dist]
    have hm0 := hfM 0; have hm1 := hfM 1; have hm2 := hfM 2
    rcases hfPlus 0 with a | a <;> rcases hfPlus 1 with b | b <;> rcases hfPlus 2 with c | c
    · left; rw [a, b, c]; linarith
    · left; rw [a, b, c, show fMinus 2 = 0 by linarith]; linarith
    · left; rw [a, b, c, show fMinus 1 = 0 by linarith]; linarith
    · left; rw [a, b, c, show fMinus 1 = 0 by linarith, show fMinus 2 = 0 by linarith]; linarith
    · right; rw [a, b, c, show fMinus 0 = 0 by linarith]; linarith
    · left; rw [a, b, c, show fMinus 0 = 0 by linarith, show fMinus 2 = 0 by linarith]; linarith
    · right; rw [a, b, c, show fMinus 0 = 0 by linarith, show fMinus 1 = 0 by linarith]; linarith
    · left; rw [a, b, c, show fMinus 0 = 0 by linarith, show fMinus 1 = 0 by linarith,
        show fMinus 2 = 0 by linarith]; norm_num
  exact h_or.elim (h_p 0 ⟨le_rfl, zero_le_one⟩) (h_p 1 ⟨zero_le_one, le_rfl⟩)

/-- Strict suboptimality when `f_+` is `{0, 1}`-valued:
`gammaObj nonIndicatorP0 nonIndicatorP1 f_+ f_- < advGamma nonIndicatorP0 nonIndicatorP1`. -/
theorem gammaObj_nonIndicator_lt_advGamma_of_isIndicatorWeight {fPlus fMinus : Fin 3 → ℝ}
    (hfg : (fPlus, fMinus) ∈ validWeightPairs (Fin 3)) (hfPlus : IsIndicatorWeight fPlus) :
    gammaObj nonIndicatorP0 nonIndicatorP1 fPlus fMinus <
      advGamma nonIndicatorP0 nonIndicatorP1 := by
  rw [advGamma_nonIndicator_eq_four]
  exact lt_of_le_of_lt (gammaObj_nonIndicator_le_three_of_isIndicatorWeight hfg hfPlus)
    (by norm_num)

/-- Choosing any disjoint transition sets `X_+, X_- ⊆ Fin 3` and setting `f_+ = 1_{X_+}`,
`f_- = 1_{X_-}` gives strictly smaller objective than `advGamma = 4`. -/
theorem gammaObj_nonIndicator_lt_advGamma_of_disjoint_sets {XPlus XMinus : Set (Fin 3)}
    (hdisj : Disjoint XPlus XMinus) :
    gammaObj nonIndicatorP0 nonIndicatorP1 (XPlus.indicator 1) (XMinus.indicator 1) <
      advGamma nonIndicatorP0 nonIndicatorP1 := by
  refine gammaObj_nonIndicator_lt_advGamma_of_isIndicatorWeight ?_ fun x ↦ ?_
  · rw [mem_validWeightPairs_iff]
    refine ⟨fun x ↦ by by_cases hx : x ∈ XPlus <;> simp [hx],
      fun x ↦ by by_cases hx : x ∈ XMinus <;> simp [hx], fun x ↦ ?_⟩
    by_cases hxP : x ∈ XPlus
    · simp [hxP, Set.disjoint_left.mp hdisj hxP]
    · by_cases hxM : x ∈ XMinus <;> simp [hxP, hxM]
  · by_cases hx : x ∈ XPlus <;> simp [hx]

/-! ### Section 2: 5-Letter Example Separating Weak LFD Pairs from Strong LFD Pairs -/

/-- The alternative distribution `q = (9 / 50, 4 / 15, 4 / 15, 4 / 15, 1 / 50)` on `Fin 5`. -/
noncomputable def weakLFDExampleQ : Fin 5 → ℝ := ![9 / 50, 4 / 15, 4 / 15, 4 / 15, 1 / 50]

theorem weakLFDExampleQ_def :
    weakLFDExampleQ = ![9 / 50, 4 / 15, 4 / 15, 4 / 15, 1 / 50] := by rfl

/-- The parameterized null distribution
`p_λ = (1 / 50, 2 λ / 5, (1 - λ) / 5, (3 - λ) / 5, 9 / 50)` on `Fin 5`. -/
noncomputable def weakLFDExampleP (lam : ℝ) : Fin 5 → ℝ :=
  ![1 / 50, 2 * lam / 5, (1 - lam) / 5, (3 - lam) / 5, 9 / 50]

theorem weakLFDExampleP_def (lam : ℝ) :
    weakLFDExampleP lam = ![1 / 50, 2 * lam / 5, (1 - lam) / 5, (3 - lam) / 5, 9 / 50] := by rfl

/-- The null hypothesis set `P₀ = {weakLFDExampleP λ | λ ∈ [0, 1]}`. -/
noncomputable def weakLFDExampleP0 : Set (Fin 5 → ℝ) := weakLFDExampleP '' Set.Icc (0 : ℝ) 1

theorem weakLFDExampleP0_def : weakLFDExampleP0 = weakLFDExampleP '' Set.Icc (0 : ℝ) 1 := by rfl

/-- The singleton alternative hypothesis set `P₁ = {weakLFDExampleQ}`. -/
noncomputable def weakLFDExampleP1 : Set (Fin 5 → ℝ) := {weakLFDExampleQ}

theorem weakLFDExampleP1_def : weakLFDExampleP1 = {weakLFDExampleQ} := by rfl

private theorem sum_fin_five (f : Fin 5 → ℝ) :
    (∑ x : Fin 5, f x) = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

/-- The distribution `weakLFDExampleQ` is a probability distribution on `Fin 5`. -/
theorem isProbDist_weakLFDExampleQ : IsProbDist weakLFDExampleQ :=
  isProbDist_iff.mpr ⟨fun x ↦ by fin_cases x <;> dsimp [weakLFDExampleQ] <;> norm_num,
    by rw [sum_fin_five]; dsimp [weakLFDExampleQ]; norm_num⟩

/-- Every coordinate of `weakLFDExampleQ` is strictly positive. -/
theorem weakLFDExampleQ_pos (x : Fin 5) : 0 < weakLFDExampleQ x := by
  fin_cases x <;> dsimp [weakLFDExampleQ] <;> norm_num

/-- The singleton `weakLFDExampleP1 = {weakLFDExampleQ}` is a valid hypothesis set in `Δ(Fin 5)`. -/
theorem isHypothesisSet_weakLFDExampleP1 : IsHypothesisSet weakLFDExampleP1 :=
  isHypothesisSet_singleton isProbDist_weakLFDExampleQ

/-- For `λ ∈ [0, 1]`, `weakLFDExampleP λ` is a probability distribution on `Fin 5`. -/
theorem isProbDist_weakLFDExampleP {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (weakLFDExampleP lam) := by
  rcases hlam with ⟨h0, h1⟩
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, by rw [sum_fin_five]; dsimp [weakLFDExampleP]; ring⟩
  fin_cases x <;> dsimp [weakLFDExampleP] <;> linarith

/-- For `λ ∈ (0, 1)`, `weakLFDExampleP λ` is strictly positive at every symbol of `Fin 5`. -/
theorem weakLFDExampleP_pos {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (x : Fin 5) :
    0 < weakLFDExampleP lam x := by
  rcases hlam with ⟨h0, h1⟩; fin_cases x <;> dsimp [weakLFDExampleP] <;> linarith

/-- The map `λ ↦ weakLFDExampleP λ` is continuous. -/
theorem continuous_weakLFDExampleP : Continuous weakLFDExampleP := by
  refine continuous_pi fun x ↦ ?_; fin_cases x <;> dsimp [weakLFDExampleP] <;> fun_prop

/-- Affine combination property of `weakLFDExampleP` when `a + b = 1`. -/
theorem weakLFDExampleP_affine {lam₁ lam₂ a b : ℝ} (hab : a + b = 1) :
    weakLFDExampleP (a * lam₁ + b * lam₂) =
      a • weakLFDExampleP lam₁ + b • weakLFDExampleP lam₂ := by
  ext x
  fin_cases x <;> simp only [weakLFDExampleP, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    dsimp <;> nlinarith [hab]

/-- The set `weakLFDExampleP0` is a valid non-empty, closed, convex hypothesis set in `Δ(Fin 5)`. -/
theorem isHypothesisSet_weakLFDExampleP0 : IsHypothesisSet weakLFDExampleP0 := by
  rw [isHypothesisSet_iff]
  refine ⟨⟨weakLFDExampleP 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
    (isCompact_Icc.image continuous_weakLFDExampleP).isClosed, ?_, ?_⟩
  · rintro _ ⟨lam₁, hlam₁, rfl⟩ _ ⟨lam₂, hlam₂, rfl⟩ a b ha hb hab
    exact ⟨a * lam₁ + b * lam₂, convex_Icc (0 : ℝ) 1 hlam₁ hlam₂ ha hb hab,
      weakLFDExampleP_affine hab⟩
  · rintro _ ⟨lam, hlam, rfl⟩; exact isProbDist_weakLFDExampleP hlam

/-- The null hypothesis set `weakLFDExampleP0` coincides with the convex hull of its two boundary
distributions `weakLFDExampleP 0` and `weakLFDExampleP 1`. -/
theorem weakLFDExampleP0_eq_convexHull :
    weakLFDExampleP0 = convexHull ℝ {weakLFDExampleP 0, weakLFDExampleP 1} := by
  refine le_antisymm ?_ (convexHull_min ?_ isHypothesisSet_weakLFDExampleP0.convex)
  · rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    have h_eq : weakLFDExampleP lam =
        (1 - lam) • weakLFDExampleP 0 + lam • weakLFDExampleP 1 := by
      simpa using weakLFDExampleP_affine (lam₁ := 0) (lam₂ := 1) (a := 1 - lam) (b := lam)
        (by ring)
    rw [h_eq]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) (by linarith) h0 (by ring)
  · rintro p (rfl | rfl)
    exacts [⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩]

/-- For `λ ∈ (2 / 27, 23 / 27)`, `maxLRSet (weakLFDExampleP λ) weakLFDExampleQ = {0}`. -/
theorem maxLRSet_weakLFDExample {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (2 / 27 : ℝ) (23 / 27)) :
    maxLRSet (weakLFDExampleP lam) weakLFDExampleQ = {0} := by
  rcases hlam with ⟨h_gt, h_lt⟩
  have hp_pos := weakLFDExampleP_pos (lam := lam) ⟨by linarith, by linarith⟩
  have h0_val : weakLFDExampleQ 0 / weakLFDExampleP lam 0 = 9 := by
    dsimp [weakLFDExampleQ, weakLFDExampleP]; norm_num
  have h_strict : ∀ y : Fin 5, y ≠ 0 →
      weakLFDExampleQ y / weakLFDExampleP lam y < weakLFDExampleQ 0 / weakLFDExampleP lam 0 := by
    intro y hy; rw [h0_val]; fin_cases y
    · exact False.elim (hy rfl)
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; rw [div_lt_iff₀ (by linarith)]; linarith
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; rw [div_lt_iff₀ (by linarith)]; linarith
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; rw [div_lt_iff₀ (by linarith)]; linarith
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; norm_num
  ext x
  rw [mem_maxLRSet_iff_le_div hp_pos isProbDist_weakLFDExampleQ.nonneg, Set.mem_singleton_iff]
  exact ⟨fun hx ↦ by by_contra hne; exact not_lt_of_ge (hx 0) (h_strict x hne),
    fun hx y ↦ by subst hx; exact if hy : y = 0 then hy ▸ le_rfl else (h_strict y hy).le⟩

/-- For `λ ∈ (2 / 27, 23 / 27)`, `minLRSet (weakLFDExampleP λ) weakLFDExampleQ = {4}`. -/
theorem minLRSet_weakLFDExample {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (2 / 27 : ℝ) (23 / 27)) :
    minLRSet (weakLFDExampleP lam) weakLFDExampleQ = {4} := by
  rcases hlam with ⟨h_gt, h_lt⟩
  have hp_pos := weakLFDExampleP_pos (lam := lam) ⟨by linarith, by linarith⟩
  have h4_val : weakLFDExampleQ 4 / weakLFDExampleP lam 4 = 1 / 9 := by
    dsimp [weakLFDExampleQ, weakLFDExampleP]; norm_num
  have h_strict : ∀ y : Fin 5, y ≠ 4 →
      weakLFDExampleQ 4 / weakLFDExampleP lam 4 < weakLFDExampleQ y / weakLFDExampleP lam y := by
    intro y hy; rw [h4_val]; fin_cases y
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; norm_num
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; rw [lt_div_iff₀ (by linarith)]; linarith
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; rw [lt_div_iff₀ (by linarith)]; linarith
    · dsimp [weakLFDExampleQ, weakLFDExampleP]; rw [lt_div_iff₀ (by linarith)]; linarith
    · exact False.elim (hy rfl)
  ext x
  rw [mem_minLRSet_iff_div_le hp_pos isProbDist_weakLFDExampleQ.nonneg, Set.mem_singleton_iff]
  exact ⟨fun hx ↦ by by_contra hne; exact not_lt_of_ge (hx 4) (h_strict x hne),
    fun hx y ↦ by subst hx; exact if hy : y = 4 then hy ▸ le_rfl else (h_strict y hy).le⟩

/-- For `λ ∈ (2 / 27, 23 / 27)`, `gammaHC (weakLFDExampleP λ) weakLFDExampleQ = 81` in `ℝ≥0∞`. -/
theorem gammaHC_weakLFDExample {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (2 / 27 : ℝ) (23 / 27)) :
    gammaHC (weakLFDExampleP lam) weakLFDExampleQ = 81 := by
  rcases hlam with ⟨h_gt, h_lt⟩
  have hp_pos := weakLFDExampleP_pos (lam := lam) ⟨by linarith, by linarith⟩
  have hSup1 := iSup_extLikelihoodRatio_eq (q := weakLFDExampleQ) (r := 9) hp_pos 0
    (fun x ↦ by
      fin_cases x <;> dsimp [weakLFDExampleQ, weakLFDExampleP]
      · norm_num
      · rw [div_le_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
      · norm_num)
    (by dsimp [weakLFDExampleQ, weakLFDExampleP]; norm_num)
  have hSup2 := iSup_extLikelihoodRatio_eq (q := weakLFDExampleP lam) (r := 9) weakLFDExampleQ_pos 4
    (fun x ↦ by fin_cases x <;> dsimp [weakLFDExampleQ, weakLFDExampleP] <;> linarith)
    (by dsimp [weakLFDExampleQ, weakLFDExampleP]; norm_num)
  rw [gammaHC_def, hSup1, hSup2]; norm_num

/-- Every `λ ∈ (2 / 27, 23 / 27)` yields a weak LFD pair `(weakLFDExampleP λ, weakLFDExampleQ)` on
`(weakLFDExampleP0, weakLFDExampleP1)`. -/
theorem isWeakLFDPair_weakLFDExample {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (2 / 27 : ℝ) (23 / 27)) :
    IsWeakLFDPair weakLFDExampleP0 weakLFDExampleP1
      (weakLFDExampleP lam) weakLFDExampleQ := by
  rcases hlam with ⟨h_gt, h_lt⟩
  rw [isWeakLFDPair_def]
  refine ⟨⟨lam, ⟨by linarith, by linarith⟩, rfl⟩, rfl, fun _ hp ↦ ?_,
    fun _ hq ↦ hq ▸ ⟨le_rfl, le_rfl⟩⟩
  rcases hp with ⟨_, _, rfl⟩
  rw [maxLRSet_weakLFDExample ⟨h_gt, h_lt⟩, minLRSet_weakLFDExample ⟨h_gt, h_lt⟩,
    distSetProb_singleton, distSetProb_singleton, distSetProb_singleton, distSetProb_singleton]
  exact ⟨le_rfl, le_rfl⟩

/-- At boundary `λ = 0`, `extLikelihoodRatio (weakLFDExampleP 0) weakLFDExampleQ 1 = ⊤`. -/
theorem extLikelihoodRatio_weakLFDExample_zero_at_one :
    extLikelihoodRatio (weakLFDExampleP 0) weakLFDExampleQ 1 = ⊤ := by
  have hq := ENNReal.ofReal_pos.mpr (weakLFDExampleQ_pos 1)
  have hp : ENNReal.ofReal (weakLFDExampleP 0 1) = 0 := by dsimp [weakLFDExampleP]; norm_num
  rw [extLikelihoodRatio_def, hp, ENNReal.div_zero hq.ne']

/-- At boundary `λ = 1`, `extLikelihoodRatio (weakLFDExampleP 1) weakLFDExampleQ 2 = ⊤`. -/
theorem extLikelihoodRatio_weakLFDExample_one_at_two :
    extLikelihoodRatio (weakLFDExampleP 1) weakLFDExampleQ 2 = ⊤ := by
  have hq := ENNReal.ofReal_pos.mpr (weakLFDExampleQ_pos 2)
  have hp : ENNReal.ofReal (weakLFDExampleP 1 2) = 0 := by dsimp [weakLFDExampleP]; norm_num
  rw [extLikelihoodRatio_def, hp, ENNReal.div_zero hq.ne']

private theorem upperSet_weakLFDExample_ten_at_one :
    {x : Fin 5 | ENNReal.ofReal 10 <
      lfdLikelihoodRatio (weakLFDExampleP 1) weakLFDExampleQ x} = {2} := by
  have hp := isProbDist_weakLFDExampleP ⟨zero_le_one, le_rfl⟩
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
    lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inr (weakLFDExampleQ_pos x).ne'),
    ofReal_lt_extLikelihoodRatio_iff (hp.nonneg x) (by norm_num : (0 : ℝ) < 10)]
  fin_cases x <;> dsimp [weakLFDExampleP, weakLFDExampleQ] <;> norm_num

private theorem upperSet_weakLFDExample_two_thirds {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    {x : Fin 5 | ENNReal.ofReal (2 / 3) <
      lfdLikelihoodRatio (weakLFDExampleP lam) weakLFDExampleQ x} = {0, 1, 2} := by
  have hp := isProbDist_weakLFDExampleP ⟨hlam0, le_of_lt hlam1⟩
  ext x
  rw [Set.mem_ofPred_eq,
    lfdLikelihoodRatio_eq_extLikelihoodRatio_of_ne (Or.inr (weakLFDExampleQ_pos x).ne'),
    ofReal_lt_extLikelihoodRatio_iff (hp.nonneg x) (by norm_num : (0 : ℝ) < 2 / 3)]
  fin_cases x <;> dsimp [weakLFDExampleP, weakLFDExampleQ] <;> simp <;> linarith

private theorem distSetProb_weakLFDExample_zero_one_two (lam : ℝ) :
    distSetProb (weakLFDExampleP lam) ({0, 1, 2} : Set (Fin 5)) = 1 / 50 + (1 + lam) / 5 := by
  classical
  rw [distSetProb_def, sum_fin_five]; dsimp [weakLFDExampleP]; norm_num; ring

/-- No strong LFD pair exists on the full `[0, 1]` segment `(weakLFDExampleP0, weakLFDExampleP1)`.
-/
theorem not_isLFDPair_weakLFDExample :
    ¬ ∃ pStar qStar, IsLFDPair weakLFDExampleP0 weakLFDExampleP1 pStar qStar := by
  rintro ⟨pStar, qStar, hLFD⟩
  rw [isLFDPair_def] at hLFD
  rcases hLFD with ⟨⟨lam, ⟨hlam0, hlam1⟩, rfl⟩, rfl, hLFD0, _⟩
  rcases lt_or_eq_of_le hlam1 with h_lt | rfl
  · have h_test := hLFD0 (2 / 3) (by norm_num)
      (weakLFDExampleP 1) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [upperSet_weakLFDExample_two_thirds hlam0 h_lt,
      distSetProb_weakLFDExample_zero_one_two 1,
      distSetProb_weakLFDExample_zero_one_two lam] at h_test
    linarith
  · have h_test := hLFD0 10 (by norm_num)
      (weakLFDExampleP 0) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [upperSet_weakLFDExample_ten_at_one, distSetProb_singleton, distSetProb_singleton] at h_test
    dsimp [weakLFDExampleP] at h_test; norm_num at h_test

/-- The converse to `IsLFDPair.isWeakLFDPair` fails: `(weakLFDExampleP0, weakLFDExampleP1)` are
valid hypothesis sets admitting a weak LFD pair `(weakLFDExampleP (1 / 2), weakLFDExampleQ)`, yet
no strong LFD pair exists. -/
theorem exists_weakLFDPair_without_isLFDPair :
    IsHypothesisSet weakLFDExampleP0 ∧
      IsHypothesisSet weakLFDExampleP1 ∧
      IsWeakLFDPair weakLFDExampleP0 weakLFDExampleP1
        (weakLFDExampleP (1 / 2)) weakLFDExampleQ ∧
      ¬ ∃ pStar qStar, IsLFDPair weakLFDExampleP0 weakLFDExampleP1 pStar qStar :=
  ⟨isHypothesisSet_weakLFDExampleP0,
    isHypothesisSet_weakLFDExampleP1,
    isWeakLFDPair_weakLFDExample ⟨by norm_num, by norm_num⟩,
    not_isLFDPair_weakLFDExample⟩

end Papers.arxiv_2605_12063

end
