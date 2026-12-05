module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Large Sets of Integers with
   No Harmonic Triples", arXiv:2607.05823, https://arxiv.org/abs/2607.05823. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2607_05823.Basic
public import Papers.arxiv_2607_05823.Construction

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Main Lower Bound on Harmonic-Triple-Free Sets and the Density-Zero Question

This module concludes the formalization of Samuel Korsky,
*Large Sets of Integers with No Harmonic Triples* (`arXiv:2607.05823`), establishing the main
asymptotic lower bound on `maxHarmonicTripleFreeIcc N` (`f(N)`) and formalizing the open
density-zero question `f(N) = o(N)`.

## Main declarations

- `maxHarmonicTripleFreeIcc_lower_bound_ehps`, `exists_const_maxHarmonicTripleFreeIcc_ehps`,
  `exists_o_maxHarmonicTripleFreeIcc_ehps`: the main EHPS-exponent lower bound
  `f(N) ≫ N * exp (-(2 * √(log (24 / 7)) + o(1)) * √(log (log N)))`.
- `maxHarmonicTripleFreeIcc_lower_bound_behrend`,
  `exists_const_maxHarmonicTripleFreeIcc_behrend`, `exists_o_maxHarmonicTripleFreeIcc_behrend`:
  unconditional Behrend-exponent (`2 * √(log 4)`) counterparts proved under standard Lean axioms.
- `HarmonicTripleFreeDensityZeroQuestion`: the open question asking whether `f(N) = o(N)` as
  `N → ∞`, with equivalence characterizations and basic density sanity checks.

## Source correspondence

- `HM_bounds.tex`:
  - Theorem `\label{thm:main}`:
    `maxHarmonicTripleFreeIcc_lower_bound_ehps`, `exists_const_maxHarmonicTripleFreeIcc_ehps`,
    `exists_o_maxHarmonicTripleFreeIcc_ehps`.
  - Question `\label{ques:density-zero}`: `HarmonicTripleFreeDensityZeroQuestion`,
    `harmonicTripleFreeDensityZeroQuestion_iff_forall`,
    `harmonicTripleFreeDensityZeroQuestion_iff_harmonicTripleFree`,
    `not_forall_linear_lower_bound_of_densityZeroQuestion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05823

open Filter

section MainTheorem

/-- **Main lower bound on `maxHarmonicTripleFreeIcc` (`ε`-form)**: assuming
`Behrend.EHPSRothNumberHypothesis`, for every `ε > 0`, for all sufficiently large `N`,
`(1 / 12) * N * exp (-(Behrend.ehpsConstant + ε) * √(log (log N))) ≤ maxHarmonicTripleFreeIcc N`.
-/
theorem maxHarmonicTripleFreeIcc_lower_bound_ehps (hEHPS : Behrend.EHPSRothNumberHypothesis)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 12 : ℝ) * (N : ℝ) *
          Real.exp (-(Behrend.ehpsConstant + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ≤
        (maxHarmonicTripleFreeIcc N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_harmonicTripleFree_Icc_ehps hEHPS ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := hN₀ N hN
  have hle : (B.card : ℝ) ≤ (maxHarmonicTripleFreeIcc N : ℝ) := by
    exact_mod_cast card_le_maxHarmonicTripleFreeIcc hBsub hBfree
  exact hBcard.trans hle

/-- **Main lower bound on `maxHarmonicTripleFreeIcc` (uniform-constant form)**: assuming
`Behrend.EHPSRothNumberHypothesis`, there exists an absolute constant `c > 0` such that for every
`ε > 0`, eventually
`c * N * exp (-(Behrend.ehpsConstant + ε) * √(log (log N))) ≤ maxHarmonicTripleFreeIcc N`. -/
theorem exists_const_maxHarmonicTripleFreeIcc_ehps (hEHPS : Behrend.EHPSRothNumberHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) *
          Real.exp (-(Behrend.ehpsConstant + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ≤
        (maxHarmonicTripleFreeIcc N : ℝ) :=
  ⟨1 / 12, by norm_num, maxHarmonicTripleFreeIcc_lower_bound_ehps hEHPS⟩

/-- **Main lower bound on `maxHarmonicTripleFreeIcc` (`o(1)`-form)**: assuming
`Behrend.EHPSRothNumberHypothesis`, there exist an absolute constant `c > 0` and `o : ℕ → ℝ`
with `o N → 0` as `N → ∞` such that for all `N ≥ 3`,
`c * N * exp (-(Behrend.ehpsConstant + o N) * √(log (log N))) ≤ maxHarmonicTripleFreeIcc N`. -/
theorem exists_o_maxHarmonicTripleFreeIcc_ehps (hEHPS : Behrend.EHPSRothNumberHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ N : ℕ, 3 ≤ N →
        c * (N : ℝ) *
            Real.exp (-(Behrend.ehpsConstant + o N) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ≤
          (maxHarmonicTripleFreeIcc N : ℝ) := by
  obtain ⟨o, ho_lim, ho_bound⟩ := exists_harmonicTripleFree_Icc_ehps_o_bound hEHPS
  refine ⟨1 / 12, by norm_num, o, ho_lim, fun N hN3 ↦ ?_⟩
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := ho_bound N hN3
  have hle : (B.card : ℝ) ≤ (maxHarmonicTripleFreeIcc N : ℝ) := by
    exact_mod_cast card_le_maxHarmonicTripleFreeIcc hBsub hBfree
  exact hBcard.trans hle

/-- **Unconditional Behrend counterpart (`ε`-form, under standard Lean axioms)**: for every
`ε > 0`, eventually
`(1 / 12) * N * exp (-(2 * √(log 4) + ε) * √(log (log N))) ≤ maxHarmonicTripleFreeIcc N`. -/
theorem maxHarmonicTripleFreeIcc_lower_bound_behrend (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 12 : ℝ) * (N : ℝ) *
          Real.exp (-(2 * Real.sqrt (Real.log 4) + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ≤
        (maxHarmonicTripleFreeIcc N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_harmonicTripleFree_Icc_behrend ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := hN₀ N hN
  have hle : (B.card : ℝ) ≤ (maxHarmonicTripleFreeIcc N : ℝ) := by
    exact_mod_cast card_le_maxHarmonicTripleFreeIcc hBsub hBfree
  exact hBcard.trans hle

/-- **Unconditional Behrend counterpart (uniform-constant form, under standard Lean axioms)**:
there exists `c > 0` such that for every `ε > 0`, eventually
`c * N * exp (-(2 * √(log 4) + ε) * √(log (log N))) ≤ maxHarmonicTripleFreeIcc N`. -/
theorem exists_const_maxHarmonicTripleFreeIcc_behrend :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) *
          Real.exp (-(2 * Real.sqrt (Real.log 4) + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ≤
        (maxHarmonicTripleFreeIcc N : ℝ) :=
  ⟨1 / 12, by norm_num, maxHarmonicTripleFreeIcc_lower_bound_behrend⟩

/-- **Unconditional Behrend counterpart (`o(1)`-form, under standard Lean axioms)**: there exist
`c > 0` and `o : ℕ → ℝ` tending to `0` such that for all `N ≥ 3`,
`c * N * exp (-(2 * √(log 4) + o N) * √(log (log N))) ≤ maxHarmonicTripleFreeIcc N`. -/
theorem exists_o_maxHarmonicTripleFreeIcc_behrend :
    ∃ c : ℝ, 0 < c ∧ ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ N : ℕ, 3 ≤ N →
        c * (N : ℝ) *
            Real.exp
              (-(2 * Real.sqrt (Real.log 4) + o N) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ≤
          (maxHarmonicTripleFreeIcc N : ℝ) := by
  obtain ⟨o, ho_lim, ho_bound⟩ := exists_harmonicTripleFree_Icc_behrend_o_bound
  refine ⟨1 / 12, by norm_num, o, ho_lim, fun N hN3 ↦ ?_⟩
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := ho_bound N hN3
  have hle : (B.card : ℝ) ≤ (maxHarmonicTripleFreeIcc N : ℝ) := by
    exact_mod_cast card_le_maxHarmonicTripleFreeIcc hBsub hBfree
  exact hBcard.trans hle

end MainTheorem

section DensityZeroQuestion

/-- Open density-zero question for harmonic-triple-free sets: does
`maxHarmonicTripleFreeIcc N / N → 0` as `N → ∞`? -/
def HarmonicTripleFreeDensityZeroQuestion : Prop :=
  Tendsto (fun N : ℕ ↦ (maxHarmonicTripleFreeIcc N : ℝ) / (N : ℝ)) atTop (nhds 0)

/-- Definitional unfolding of `HarmonicTripleFreeDensityZeroQuestion`. -/
theorem harmonicTripleFreeDensityZeroQuestion_def :
    HarmonicTripleFreeDensityZeroQuestion =
      Tendsto (fun N : ℕ ↦ (maxHarmonicTripleFreeIcc N : ℝ) / (N : ℝ)) atTop (nhds 0) := rfl

/-- Logical characterization of `HarmonicTripleFreeDensityZeroQuestion`. -/
@[simp, grind =]
theorem harmonicTripleFreeDensityZeroQuestion_iff :
    HarmonicTripleFreeDensityZeroQuestion ↔
      Tendsto (fun N : ℕ ↦ (maxHarmonicTripleFreeIcc N : ℝ) / (N : ℝ)) atTop (nhds 0) := Iff.rfl

/-- Elementary `ε`-`N₀` characterization of `HarmonicTripleFreeDensityZeroQuestion`. -/
theorem harmonicTripleFreeDensityZeroQuestion_iff_forall :
    HarmonicTripleFreeDensityZeroQuestion ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (maxHarmonicTripleFreeIcc N : ℝ) ≤ ε * (N : ℝ) := by
  rw [harmonicTripleFreeDensityZeroQuestion_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨max M 1, fun N hN ↦ ?_⟩
    have hN_ge : M ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      positivity
    have hdist := hM N hN_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact (div_le_iff₀ hN_pos).mp hdist.le
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := h (ε / 2) (half_pos hε)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      positivity
    have hle := (div_le_iff₀ hN_pos).mpr (hN₀ N hN_ge)
    have hlt : (maxHarmonicTripleFreeIcc N : ℝ) / (N : ℝ) < ε := by linarith
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]

/-- Equivalent subset-level formulation of `HarmonicTripleFreeDensityZeroQuestion`. -/
theorem harmonicTripleFreeDensityZeroQuestion_iff_harmonicTripleFree :
    HarmonicTripleFreeDensityZeroQuestion ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → HarmonicTripleFree (A : Set ℕ) →
          (A.card : ℝ) ≤ ε * (N : ℝ) := by
  rw [harmonicTripleFreeDensityZeroQuestion_iff_forall]
  constructor
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := h ε hε
    refine ⟨N₀, fun N hN A hsub hfree ↦ ?_⟩
    have hcard : (A.card : ℝ) ≤ (maxHarmonicTripleFreeIcc N : ℝ) := by
      exact_mod_cast card_le_maxHarmonicTripleFreeIcc hsub hfree
    exact hcard.trans (hN₀ N hN)
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := h ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨A, hsub, hfree, hcard⟩ := maxHarmonicTripleFreeIcc_spec N
    rw [← hcard]
    exact hN₀ N hN A hsub hfree

/-- If `HarmonicTripleFreeDensityZeroQuestion` holds, no positive linear lower bound `c * N`
can hold for all sufficiently large `N`. -/
theorem not_forall_linear_lower_bound_of_densityZeroQuestion
    (hq : HarmonicTripleFreeDensityZeroQuestion) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ (maxHarmonicTripleFreeIcc N : ℝ) < c * (N : ℝ) := by
  rw [harmonicTripleFreeDensityZeroQuestion_iff_forall] at hq
  obtain ⟨N₀, hN₀⟩ := hq (c / 2) (half_pos hc)
  refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
  have hle := hN₀ (max N₀ 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) := by
    have : 1 ≤ max N₀ 1 := le_max_right _ _
    positivity
  linarith [mul_lt_mul_of_pos_right (half_lt_self hc) hpos]

/-- Trivial density upper bound `maxHarmonicTripleFreeIcc N / N ≤ 1` for all `N ≥ 1`. -/
theorem maxHarmonicTripleFreeIcc_div_le_one {N : ℕ} (hN : 1 ≤ N) :
    (maxHarmonicTripleFreeIcc N : ℝ) / (N : ℝ) ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  exact (div_le_one hN_pos).mpr (by exact_mod_cast maxHarmonicTripleFreeIcc_le N)

/-- Concrete density value at `N = 6`: `maxHarmonicTripleFreeIcc 6 / 6 = 5 / 6`. -/
theorem maxHarmonicTripleFreeIcc_six_density :
    (maxHarmonicTripleFreeIcc 6 : ℝ) / (6 : ℝ) = 5 / 6 := by
  rw [maxHarmonicTripleFreeIcc_six]
  norm_num

end DensityZeroQuestion

end Papers.arxiv_2607_05823
