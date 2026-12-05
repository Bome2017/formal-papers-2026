module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Empirical-Bayes Monte Carlo EM M-Step for Elastic-Net ERGMs

This module formalizes the empirical-Bayes Monte Carlo Expectation-Maximization (MCEM) objective,
reparameterization, score equations, truncated-Gamma mean analysis, and unique global M-step
maximizer for elastic-net Bayesian Exponential Random Graph Models (ERGMs), corresponding to
Section 2.5 and Appendix Section 7.2 of Han, Modisette, Li, and Haque (`arXiv:2608.25280v1`).

## Main declarations

* `mcemDelta`, `mcemSummaryA`, `mcemSummaryB`:
  the reparameterized scale ratio $\delta = \lambda_1^2 / (4 \lambda_2)$ and Monte Carlo latent
  summaries $A_M$ and $B_M$, together with domain-authenticity positivity theorems
  (`mcemSummaryA_pos`, `one_lt_mcemSummaryB_div`).
* `mcemObjective`, `mcemObjectiveSep`:
  the Monte Carlo $Q$-objective $\widehat{Q}_M(\lambda_1, \lambda_2)$ and its separated
  reparameterization $\widehat{Q}_M(\delta, \lambda_2)$, together with the exact
  reparameterization identity (`mcemObjective_reparam_eq`) and smooth bijection on
  $(0, \infty) \times (0, \infty)$ (`mcemToSep_bijOn`, `mcemFromSep_bijOn`, `mcemToSep_invOn`,
  `contDiffOn_mcemToSep`, `contDiffOn_mcemFromSep`).
* `mcemAuxFnH`, `mcemScoreLambda1`, `mcemScoreLambda2`, `mcemRootFnG`, `mcemTruncGammaMean`:
  the incomplete-Gamma hazard ratio $h(\delta)$, partial score functions, one-dimensional
  M-step root equation $g_k(\lambda_1)$, and mean function of a $\mathrm{Gamma}(1/2, \delta)$
  random variable truncated to $(1, \infty)$.
* `mcemTruncGammaMean_eq_integral_ratio`, `hasDerivAt_mcemTruncGammaMean`,
  `strictAntiOn_mcemTruncGammaMean`, `continuousOn_mcemTruncGammaMean`,
  `one_lt_mcemTruncGammaMean`, `mcemTruncGammaMean_le_of_one_lt`,
  `tendsto_mcemTruncGammaMean_nhdsGT_zero`, `tendsto_mcemTruncGammaMean_atTop`:
  integral representation, negative variance derivative, strict antitonicity, sharp bounds, and
  boundary limits of the truncated-Gamma mean.
* `existsUnique_mcem_delta_root`, `isMaxOn_mcemObjectiveSep_iff`,
  `existsUnique_mcemObjectiveSep_max`, `existsUnique_mcemObjective_max`,
  `isMaxOn_mcemObjective_characterization`, `existsUnique_mcemRootFnG_root`,
  `existsUnique_mcem_score_zero`:
  existence, uniqueness, and score-equation characterization of the global MCEM M-step maximizer.

## Source correspondence

* `main.tex` (`\label{sec:model}`, Section 2.5, and Appendix
  Section 7.2):
  - Equations `\eqref{eq:AM_main}`–`\eqref{eq:BM_main}`: `mcemSummaryA` and `mcemSummaryB`.
  - Equations `\eqref{eq:Qhat_clean}` and `\eqref{eq:Qhat_delta_parameterization}`: `mcemObjective`
    and `mcemObjectiveSep`.
  - Equations `\eqref{eq:lambda2_update_main}`–`\eqref{eq:deltam_main}`, `\eqref{eq:h_definition}`,
    and `\eqref{eq:Qhat_score_lambda1}`–`\eqref{eq:lambda1_MC_equation_clean}`: `mcemAuxFnH`,
    `mcemScoreLambda1`, `mcemScoreLambda2`, `mcemRootFnG`, and `mcemTruncGammaMean`.
  - Proposition 1, equation `\eqref{eq:delta_unique_root}`:
    `existsUnique_mcem_delta_root`, `isMaxOn_mcemObjectiveSep_iff`,
    `existsUnique_mcemObjectiveSep_max`, and `existsUnique_mcemObjective_max`. In the source paper
    $p \ge 1$ is the dimension of the ERGM sufficient-statistic vector $\boldsymbol{\theta} \in
    \mathbb{R}^p$; we make `0 < p` explicit so that $B_M / p$ and $p / (2 A_M)$ avoid division
    by zero.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_25280

/-! ### Reparameterization ratio and Monte Carlo summaries -/

/-- The scale-ratio parameter `δ(λ₁, λ₂) = λ₁ ^ 2 / (4 * λ₂)` used to separate the Monte Carlo
EM objective. -/
def mcemDelta (lam₁ lam₂ : ℝ) : ℝ :=
  lam₁ ^ 2 / (4 * lam₂)

/-- Unfolding lemma for `mcemDelta`. -/
theorem mcemDelta_def (lam₁ lam₂ : ℝ) :
    mcemDelta lam₁ lam₂ = lam₁ ^ 2 / (4 * lam₂) := by rfl

@[simp, grind =]
theorem mcemDelta_zero_left (lam₂ : ℝ) : mcemDelta 0 lam₂ = 0 := by
  simp [mcemDelta_def]

@[simp, grind =]
theorem mcemDelta_zero_right (lam₁ : ℝ) : mcemDelta lam₁ 0 = 0 := by
  simp [mcemDelta_def]

@[simp, grind =]
theorem mcemDelta_neg_left (lam₁ lam₂ : ℝ) : mcemDelta (-lam₁) lam₂ = mcemDelta lam₁ lam₂ := by
  simp [mcemDelta_def]

/-- Positivity of `mcemDelta` on the positive orthant `0 < lam₁`, `0 < lam₂`. -/
theorem mcemDelta_pos {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    0 < mcemDelta lam₁ lam₂ := by
  rw [mcemDelta_def]
  positivity

/-- Nonnegativity of `mcemDelta` when `0 ≤ lam₂`. -/
theorem mcemDelta_nonneg {lam₁ lam₂ : ℝ} (h₂ : 0 ≤ lam₂) : 0 ≤ mcemDelta lam₁ lam₂ := by
  rw [mcemDelta_def]
  positivity

/-- Evaluating `mcemDelta` at `lam₁ = 2 * √(δ * lam₂)` recovers `δ` whenever `0 ≤ δ` and
`0 < lam₂`. -/
theorem mcemDelta_two_mul_sqrt {δ lam₂ : ℝ} (hδ : 0 ≤ δ) (h₂ : 0 < lam₂) :
    mcemDelta (2 * Real.sqrt (δ * lam₂)) lam₂ = δ := by
  rw [mcemDelta_def, mul_pow, Real.sq_sqrt (mul_nonneg hδ h₂.le)]
  field_simp [h₂.ne']
  ring

/-- Recovering `lam₁` from `δ = mcemDelta lam₁ lam₂` via `2 * √(δ * lam₂)` when `0 ≤ lam₁` and
`0 < lam₂`. -/
theorem two_mul_sqrt_mcemDelta_mul {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 < lam₂) :
    2 * Real.sqrt (mcemDelta lam₁ lam₂ * lam₂) = lam₁ := by
  rw [mcemDelta_def]
  have hsq : lam₁ ^ 2 / (4 * lam₂) * lam₂ = (lam₁ / 2) ^ 2 := by
    field_simp [h₂.ne']
    ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  ring

/-- The forward reparameterization `(lam₁, lam₂) ↦ (mcemDelta lam₁ lam₂, lam₂)` is a bijection
from `(0, ∞) × (0, ∞)` onto `(0, ∞) × (0, ∞)`. -/
theorem mcemToSep_bijOn :
    Set.BijOn (fun p : ℝ × ℝ ↦ (mcemDelta p.1 p.2, p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  refine ⟨fun p hp ↦ ⟨mcemDelta_pos (Set.mem_Ioi.1 hp.1) (Set.mem_Ioi.1 hp.2), hp.2⟩, ?_, ?_⟩
  · intro p hp q hq heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    ext
    · rw [← two_mul_sqrt_mcemDelta_mul (Set.mem_Ioi.1 hp.1).le (Set.mem_Ioi.1 hp.2),
        ← two_mul_sqrt_mcemDelta_mul (Set.mem_Ioi.1 hq.1).le (Set.mem_Ioi.1 hq.2), h1, h2]
    · exact h2
  · intro q hq
    have hq1 : 0 < q.1 := Set.mem_Ioi.1 hq.1
    have hq2 : 0 < q.2 := Set.mem_Ioi.1 hq.2
    refine ⟨(2 * Real.sqrt (q.1 * q.2), q.2), ⟨?_, hq.2⟩, ?_⟩
    · exact Set.mem_Ioi.2 (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos hq1 hq2)))
    · ext
      · exact mcemDelta_two_mul_sqrt hq1.le hq2
      · rfl

/-- The inverse reparameterization `(δ, lam₂) ↦ (2 * √(δ * lam₂), lam₂)` is a bijection from
`(0, ∞) × (0, ∞)` onto `(0, ∞) × (0, ∞)`. -/
theorem mcemFromSep_bijOn :
    Set.BijOn (fun q : ℝ × ℝ ↦ (2 * Real.sqrt (q.1 * q.2), q.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  refine ⟨fun q hq ↦ ⟨Set.mem_Ioi.2 (mul_pos two_pos
    (Real.sqrt_pos.2 (mul_pos (Set.mem_Ioi.1 hq.1) (Set.mem_Ioi.1 hq.2)))), hq.2⟩, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    ext
    · rw [← mcemDelta_two_mul_sqrt (Set.mem_Ioi.1 hq₁.1).le (Set.mem_Ioi.1 hq₁.2),
        ← mcemDelta_two_mul_sqrt (Set.mem_Ioi.1 hq₂.1).le (Set.mem_Ioi.1 hq₂.2), h1, h2]
    · exact h2
  · intro p hp
    have hp1 : 0 < p.1 := Set.mem_Ioi.1 hp.1
    have hp2 : 0 < p.2 := Set.mem_Ioi.1 hp.2
    refine ⟨(mcemDelta p.1 p.2, p.2), ⟨Set.mem_Ioi.2 (mcemDelta_pos hp1 hp2), hp.2⟩, ?_⟩
    ext
    · exact two_mul_sqrt_mcemDelta_mul hp1.le hp2
    · rfl

/-- The forward and inverse reparameterizations are mutually inverse on `(0, ∞) × (0, ∞)`. -/
theorem mcemToSep_invOn :
    Set.InvOn (fun q : ℝ × ℝ ↦ (2 * Real.sqrt (q.1 * q.2), q.2))
      (fun p : ℝ × ℝ ↦ (mcemDelta p.1 p.2, p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · ext
    · exact two_mul_sqrt_mcemDelta_mul (Set.mem_Ioi.1 hp.1).le (Set.mem_Ioi.1 hp.2)
    · rfl
  · ext
    · exact mcemDelta_two_mul_sqrt (Set.mem_Ioi.1 hq.1).le (Set.mem_Ioi.1 hq.2)
    · rfl

/-- The forward reparameterization `(lam₁, lam₂) ↦ (mcemDelta lam₁ lam₂, lam₂)` is smooth (`C^∞`)
on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_mcemToSep :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (mcemDelta p.1 p.2, p.2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have h1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 ^ 2 / (4 * p.2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (contDiff_fst.pow 2).contDiffOn.div (contDiff_const.mul contDiff_snd).contDiffOn
      fun p hp ↦ mul_ne_zero four_ne_zero (Set.mem_Ioi.1 hp.2).ne'
  simpa only [mcemDelta_def] using h1.prodMk contDiff_snd.contDiffOn

/-- The inverse reparameterization `(δ, lam₂) ↦ (2 * √(δ * lam₂), lam₂)` is smooth (`C^∞`) on
`(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_mcemFromSep :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ (2 * Real.sqrt (q.1 * q.2), q.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hmul : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 * q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (contDiff_fst.mul contDiff_snd).contDiffOn
  have hsqrt : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 * q.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hmul.sqrt fun q hq ↦ (mul_pos (Set.mem_Ioi.1 hq.1) (Set.mem_Ioi.1 hq.2)).ne'
  exact (contDiffOn_const.mul hsqrt).prodMk contDiff_snd.contDiffOn

/-- The Monte Carlo summary `A_M` of quadratic forms `(t_j^{(m)} / (t_j^{(m)} - 1)) (θ_j^{(m)})^2`
averaged over `M` posterior draws and summed over `p` coordinates. -/
def mcemSummaryA {M p : ℕ} (θ t : Fin M → Fin p → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ∑ j : Fin p, (t m j / (t m j - 1)) * (θ m j) ^ 2

/-- Unfolding lemma for `mcemSummaryA`. -/
theorem mcemSummaryA_def {M p : ℕ} (θ t : Fin M → Fin p → ℝ) :
    mcemSummaryA θ t =
      (1 / (M : ℝ)) * ∑ m : Fin M, ∑ j : Fin p, (t m j / (t m j - 1)) * (θ m j) ^ 2 := by rfl

/-- The Monte Carlo summary `B_M` of latent scales `t_j^{(m)}` averaged over `M` posterior draws
and summed over `p` coordinates. -/
def mcemSummaryB {M p : ℕ} (t : Fin M → Fin p → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ∑ j : Fin p, t m j

/-- Unfolding lemma for `mcemSummaryB`. -/
theorem mcemSummaryB_def {M p : ℕ} (t : Fin M → Fin p → ℝ) :
    mcemSummaryB t = (1 / (M : ℝ)) * ∑ m : Fin M, ∑ j : Fin p, t m j := by rfl

@[simp, grind =]
theorem mcemSummaryA_zero_left {M p : ℕ} (t : Fin M → Fin p → ℝ) : mcemSummaryA 0 t = 0 := by
  simp [mcemSummaryA_def]

@[simp, grind =]
theorem mcemSummaryA_zero_sample {p : ℕ} (θ t : Fin 0 → Fin p → ℝ) : mcemSummaryA θ t = 0 := by
  simp [mcemSummaryA_def]

@[simp, grind =]
theorem mcemSummaryA_zero_dim {M : ℕ} (θ t : Fin M → Fin 0 → ℝ) : mcemSummaryA θ t = 0 := by
  simp [mcemSummaryA_def]

@[simp, grind =]
theorem mcemSummaryB_zero_sample {p : ℕ} (t : Fin 0 → Fin p → ℝ) : mcemSummaryB t = 0 := by
  simp [mcemSummaryB_def]

@[simp, grind =]
theorem mcemSummaryB_zero_dim {M : ℕ} (t : Fin M → Fin 0 → ℝ) : mcemSummaryB t = 0 := by
  simp [mcemSummaryB_def]

/-- Nonnegativity of `mcemSummaryA` whenever all latent scales exceed `1`. -/
theorem mcemSummaryA_nonneg {M p : ℕ} {θ t : Fin M → Fin p → ℝ} (ht : ∀ m j, 1 < t m j) :
    0 ≤ mcemSummaryA θ t := by
  rw [mcemSummaryA_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  have htm : 0 < t m j := zero_lt_one.trans (ht m j)
  have hsub : 0 < t m j - 1 := sub_pos.2 (ht m j)
  positivity

/-- Strict positivity of `mcemSummaryA` when `0 < M`, all latent scales satisfy `1 < t m j`,
and at least one sampled coefficient `θ m j` is nonzero. -/
theorem mcemSummaryA_pos {M p : ℕ} (hM : 0 < M) {θ t : Fin M → Fin p → ℝ}
    (ht : ∀ m j, 1 < t m j) (hθ : ∃ m j, θ m j ≠ 0) :
    0 < mcemSummaryA θ t := by
  obtain ⟨m₀, j₀, hθ₀⟩ := hθ
  rw [mcemSummaryA_def]
  have hterm_nonneg : ∀ m j, 0 ≤ (t m j / (t m j - 1)) * (θ m j) ^ 2 := fun m j ↦ by
    have htm : 0 < t m j := zero_lt_one.trans (ht m j)
    have hsub : 0 < t m j - 1 := sub_pos.2 (ht m j)
    positivity
  have hterm_pos : 0 < (t m₀ j₀ / (t m₀ j₀ - 1)) * (θ m₀ j₀) ^ 2 := by
    have htm : 0 < t m₀ j₀ := zero_lt_one.trans (ht m₀ j₀)
    have hsub : 0 < t m₀ j₀ - 1 := sub_pos.2 (ht m₀ j₀)
    positivity
  have hinner_pos : 0 < ∑ j : Fin p, (t m₀ j / (t m₀ j - 1)) * (θ m₀ j) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun j _ ↦ hterm_nonneg m₀ j) (Finset.mem_univ j₀))
  have houter_pos : 0 < ∑ m : Fin M, ∑ j : Fin p, (t m j / (t m j - 1)) * (θ m j) ^ 2 :=
    lt_of_lt_of_le hinner_pos
      (Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg m j)
        (Finset.mem_univ m₀))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  positivity

/-- Domain-authenticity lower bound `1 < mcemSummaryB t / p` when `0 < M`, `0 < p`, and every
latent scale satisfies `1 < t m j`. -/
theorem one_lt_mcemSummaryB_div {M p : ℕ} (hM : 0 < M) (hp : 0 < p) {t : Fin M → Fin p → ℝ}
    (ht : ∀ m j, 1 < t m j) :
    1 < mcemSummaryB t / (p : ℝ) := by
  have hp_ne : (Finset.univ : Finset (Fin p)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hp⟩⟩
  have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hM⟩⟩
  have hinner : ∀ m : Fin M, (p : ℝ) < ∑ j : Fin p, t m j := fun m ↦ by
    have hlt := Finset.sum_lt_sum_of_nonempty hp_ne (fun j _ ↦ ht m j)
    simpa using hlt
  have houter : (M : ℝ) * (p : ℝ) < ∑ m : Fin M, ∑ j : Fin p, t m j := by
    have hlt := Finset.sum_lt_sum_of_nonempty hM_ne (fun m _ ↦ hinner m)
    simpa [nsmul_eq_mul] using hlt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  rw [mcemSummaryB_def, lt_div_iff₀ hp_pos]
  calc
    1 * (p : ℝ) = (1 / (M : ℝ)) * ((M : ℝ) * (p : ℝ)) := by field_simp [hM_pos.ne']
    _ < (1 / (M : ℝ)) * ∑ m : Fin M, ∑ j : Fin p, t m j :=
      mul_lt_mul_of_pos_left houter (by positivity)

/-- Positivity of `mcemSummaryB` when `0 < M`, `0 < p`, and `∀ m j, 1 < t m j`. -/
theorem mcemSummaryB_pos {M p : ℕ} (hM : 0 < M) (hp : 0 < p) {t : Fin M → Fin p → ℝ}
    (ht : ∀ m j, 1 < t m j) :
    0 < mcemSummaryB t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have h := (one_lt_mcemSummaryB_div hM hp ht).trans' zero_lt_one
  exact (div_pos_iff_of_pos_right hp_pos).1 h

/-! ### Monte Carlo EM objective, separated reparameterization, and score functions -/

/-- The Monte Carlo approximation `\widehat{Q}_M(\lambda_1, \lambda_2)` of the EM `Q`-function
in the original penalty parameterization `(lam₁, lam₂)`. -/
def mcemObjective (p : ℕ) (A_M B_M lam₁ lam₂ : ℝ) : ℝ :=
  (p : ℝ) * Real.log lam₁ -
    (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) (mcemDelta lam₁ lam₂)) -
    lam₂ * A_M - mcemDelta lam₁ lam₂ * B_M

/-- Unfolding lemma for `mcemObjective`. -/
theorem mcemObjective_def (p : ℕ) (A_M B_M lam₁ lam₂ : ℝ) :
    mcemObjective p A_M B_M lam₁ lam₂ =
      (p : ℝ) * Real.log lam₁ -
        (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) (mcemDelta lam₁ lam₂)) -
        lam₂ * A_M - mcemDelta lam₁ lam₂ * B_M := by rfl

/-- The separated Monte Carlo objective `\widehat{Q}_M(\delta, \lambda_2)` in the
reparameterized coordinates `(δ, lam₂)`, with explicit additive constant `p * log 2`. -/
def mcemObjectiveSep (p : ℕ) (A_M B_M δ lam₂ : ℝ) : ℝ :=
  ((p : ℝ) / 2) * Real.log lam₂ - lam₂ * A_M + ((p : ℝ) / 2) * Real.log δ -
    (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) δ) - δ * B_M + (p : ℝ) * Real.log 2

/-- Unfolding lemma for `mcemObjectiveSep`. -/
theorem mcemObjectiveSep_def (p : ℕ) (A_M B_M δ lam₂ : ℝ) :
    mcemObjectiveSep p A_M B_M δ lam₂ =
      ((p : ℝ) / 2) * Real.log lam₂ - lam₂ * A_M + ((p : ℝ) / 2) * Real.log δ -
        (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) δ) -
        δ * B_M + (p : ℝ) * Real.log 2 := by rfl

@[simp, grind =]
theorem mcemObjective_zero_dim (A_M B_M lam₁ lam₂ : ℝ) :
    mcemObjective 0 A_M B_M lam₁ lam₂ = -lam₂ * A_M - mcemDelta lam₁ lam₂ * B_M := by
  simp [mcemObjective_def]

@[simp, grind =]
theorem mcemObjectiveSep_zero_dim (A_M B_M δ lam₂ : ℝ) :
    mcemObjectiveSep 0 A_M B_M δ lam₂ = -lam₂ * A_M - δ * B_M := by
  simp [mcemObjectiveSep_def]

/-- Exact reparameterization identity connecting `mcemObjective` and `mcemObjectiveSep` under
`lam₁ = 2 * √(δ * lam₂)` for `0 < δ` and `0 < lam₂`. -/
theorem mcemObjective_reparam_eq (p : ℕ) (A_M B_M : ℝ) {δ lam₂ : ℝ} (hδ : 0 < δ)
    (h₂ : 0 < lam₂) :
    mcemObjective p A_M B_M (2 * Real.sqrt (δ * lam₂)) lam₂ =
      mcemObjectiveSep p A_M B_M δ lam₂ := by
  have hprod : 0 < δ * lam₂ := mul_pos hδ h₂
  have hsqrt : 0 < Real.sqrt (δ * lam₂) := Real.sqrt_pos.2 hprod
  have hlog : Real.log (2 * Real.sqrt (δ * lam₂)) =
      Real.log 2 + (Real.log δ + Real.log lam₂) / 2 := by
    rw [Real.log_mul two_ne_zero hsqrt.ne', Real.log_sqrt hprod.le, Real.log_mul hδ.ne' h₂.ne']
  rw [mcemObjective_def, mcemObjectiveSep_def, mcemDelta_two_mul_sqrt hδ.le h₂, hlog]
  ring

/-- Reparameterization identity expressing `mcemObjective p A_M B_M lam₁ lam₂` in separated
coordinates `(mcemDelta lam₁ lam₂, lam₂)` for `0 < lam₁` and `0 < lam₂`. -/
theorem mcemObjective_eq_mcemObjectiveSep (p : ℕ) (A_M B_M : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    mcemObjective p A_M B_M lam₁ lam₂ = mcemObjectiveSep p A_M B_M (mcemDelta lam₁ lam₂) lam₂ := by
  have hδ : 0 < mcemDelta lam₁ lam₂ := mcemDelta_pos h₁ h₂
  conv_lhs => rw [← two_mul_sqrt_mcemDelta_mul h₁.le h₂]
  exact mcemObjective_reparam_eq p A_M B_M hδ h₂

/-- The auxiliary incomplete-Gamma hazard ratio
`h(δ) = exp (-δ) / (Γ(1/2, δ) * √δ)`. -/
def mcemAuxFnH (δ : ℝ) : ℝ :=
  Real.exp (-δ) / (Real.upperIncompleteGamma (1 / 2) δ * Real.sqrt δ)

/-- Unfolding lemma for `mcemAuxFnH`. -/
theorem mcemAuxFnH_def (δ : ℝ) :
    mcemAuxFnH δ = Real.exp (-δ) / (Real.upperIncompleteGamma (1 / 2) δ * Real.sqrt δ) := by rfl

@[simp, grind =]
theorem mcemAuxFnH_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) : mcemAuxFnH δ = 0 := by
  rw [mcemAuxFnH_def, Real.sqrt_eq_zero_of_nonpos hδ, mul_zero, div_zero]

/-- Positivity of `mcemAuxFnH` for `0 < δ`. -/
theorem mcemAuxFnH_pos {δ : ℝ} (hδ : 0 < δ) : 0 < mcemAuxFnH δ := by
  rw [mcemAuxFnH_def]
  exact div_pos (Real.exp_pos _)
    (mul_pos (Real.upperIncompleteGamma_pos_of_pos_right hδ) (Real.sqrt_pos.2 hδ))

/-- The partial score function `\partial \widehat{Q}_M / \partial \lambda_1` with respect to
the `L₁` penalty parameter `lam₁`. -/
def mcemScoreLambda1 (p : ℕ) (B_M lam₁ lam₂ : ℝ) : ℝ :=
  (p : ℝ) / lam₁ + (p : ℝ) * (lam₁ / (2 * lam₂)) * mcemAuxFnH (mcemDelta lam₁ lam₂) -
    (lam₁ / (2 * lam₂)) * B_M

/-- Unfolding lemma for `mcemScoreLambda1`. -/
theorem mcemScoreLambda1_def (p : ℕ) (B_M lam₁ lam₂ : ℝ) :
    mcemScoreLambda1 p B_M lam₁ lam₂ =
      (p : ℝ) / lam₁ + (p : ℝ) * (lam₁ / (2 * lam₂)) * mcemAuxFnH (mcemDelta lam₁ lam₂) -
        (lam₁ / (2 * lam₂)) * B_M := by rfl

@[simp, grind =]
theorem mcemScoreLambda1_zero_left (p : ℕ) (B_M lam₂ : ℝ) :
    mcemScoreLambda1 p B_M 0 lam₂ = 0 := by
  simp [mcemScoreLambda1_def]

/-- The partial score function `\partial \widehat{Q}_M / \partial \lambda_2` with respect to
the `L₂` penalty parameter `lam₂`. -/
def mcemScoreLambda2 (p : ℕ) (A_M B_M lam₁ lam₂ : ℝ) : ℝ :=
  -(p : ℝ) * (lam₁ ^ 2 / (4 * lam₂ ^ 2)) * mcemAuxFnH (mcemDelta lam₁ lam₂) - A_M +
    (lam₁ ^ 2 / (4 * lam₂ ^ 2)) * B_M

/-- Unfolding lemma for `mcemScoreLambda2`. -/
theorem mcemScoreLambda2_def (p : ℕ) (A_M B_M lam₁ lam₂ : ℝ) :
    mcemScoreLambda2 p A_M B_M lam₁ lam₂ =
      -(p : ℝ) * (lam₁ ^ 2 / (4 * lam₂ ^ 2)) * mcemAuxFnH (mcemDelta lam₁ lam₂) - A_M +
        (lam₁ ^ 2 / (4 * lam₂ ^ 2)) * B_M := by rfl

@[simp, grind =]
theorem mcemScoreLambda2_zero_dim (A_M B_M lam₁ lam₂ : ℝ) :
    mcemScoreLambda2 0 A_M B_M lam₁ lam₂ = -A_M + (lam₁ ^ 2 / (4 * lam₂ ^ 2)) * B_M := by
  simp [mcemScoreLambda2_def]

/-- The one-dimensional M-step root function `g_k(lam₁)` obtained by substituting the closed-form
update `lam₂^{(k)} = p / (2 * A_M)` into the `lam₁`-score equation. -/
def mcemRootFnG (p : ℕ) (A_M B_M lam₁ : ℝ) : ℝ :=
  let lam₂ : ℝ := (p : ℝ) / (2 * A_M)
  (p : ℝ) / lam₁ + (p : ℝ) * (lam₁ / (2 * lam₂)) * mcemAuxFnH (mcemDelta lam₁ lam₂) -
    (lam₁ / (2 * lam₂)) * B_M

/-- Unfolding lemma for `mcemRootFnG`. -/
theorem mcemRootFnG_def (p : ℕ) (A_M B_M lam₁ : ℝ) :
    mcemRootFnG p A_M B_M lam₁ =
      let lam₂ : ℝ := (p : ℝ) / (2 * A_M)
      (p : ℝ) / lam₁ + (p : ℝ) * (lam₁ / (2 * lam₂)) * mcemAuxFnH (mcemDelta lam₁ lam₂) -
        (lam₁ / (2 * lam₂)) * B_M := by rfl

@[simp, grind =]
theorem mcemRootFnG_eq_mcemScoreLambda1 (p : ℕ) (A_M B_M lam₁ : ℝ) :
    mcemRootFnG p A_M B_M lam₁ = mcemScoreLambda1 p B_M lam₁ ((p : ℝ) / (2 * A_M)) := by
  rfl

/-- The mean function `1 / (2 * δ) + h(δ)` of a Gamma random variable with shape `1 / 2` and
rate `δ` truncated to `(1, ∞)`. -/
def mcemTruncGammaMean (δ : ℝ) : ℝ :=
  1 / (2 * δ) + mcemAuxFnH δ

/-- Unfolding lemma for `mcemTruncGammaMean`. -/
theorem mcemTruncGammaMean_def (δ : ℝ) :
    mcemTruncGammaMean δ = 1 / (2 * δ) + mcemAuxFnH δ := by rfl

@[simp, grind =]
theorem mcemTruncGammaMean_zero : mcemTruncGammaMean 0 = 0 := by
  simp [mcemTruncGammaMean_def]

/-- Algebraic factorization of `mcemScoreLambda1` in terms of `mcemTruncGammaMean` for `0 < p`,
`0 < lam₁`, and `0 < lam₂`. -/
theorem mcemScoreLambda1_eq_mul_sub {p : ℕ} (hp : 0 < p) (B_M : ℝ) {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂) :
    mcemScoreLambda1 p B_M lam₁ lam₂ =
      ((p : ℝ) * lam₁ / (2 * lam₂)) *
        (mcemTruncGammaMean (mcemDelta lam₁ lam₂) - B_M / (p : ℝ)) := by
  rw [mcemScoreLambda1_def, mcemTruncGammaMean_def, mcemDelta_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  field_simp [h₁.ne', h₂.ne', hp_pos.ne']
  ring

/-- Algebraic rewrite of `mcemScoreLambda2` in terms of `δ = mcemDelta lam₁ lam₂` for `0 < lam₂`. -/
theorem mcemScoreLambda2_eq (p : ℕ) (A_M B_M : ℝ) {lam₁ lam₂ : ℝ} (h₂ : 0 < lam₂) :
    mcemScoreLambda2 p A_M B_M lam₁ lam₂ =
      (mcemDelta lam₁ lam₂ / lam₂) * (B_M - (p : ℝ) * mcemAuxFnH (mcemDelta lam₁ lam₂)) - A_M := by
  rw [mcemScoreLambda2_def, mcemDelta_def]
  field_simp [h₂.ne']
  ring

private lemma hasDerivAt_neg_log_upperIncompleteGamma {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun x : ℝ ↦ -Real.log (Real.upperIncompleteGamma (1 / 2) x)) (mcemAuxFnH δ) δ := by
  have hG : HasDerivAt (Real.upperIncompleteGamma (1 / 2))
      (-(δ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-δ))) δ :=
    Real.hasDerivAt_upperIncompleteGamma (1 / 2) hδ
  have hG_pos : 0 < Real.upperIncompleteGamma (1 / 2) δ :=
    Real.upperIncompleteGamma_pos_of_pos_right hδ
  have hlog := (Real.hasDerivAt_log hG_pos.ne').comp δ hG
  rw [Function.comp_def] at hlog
  refine hlog.neg.congr_deriv ?_
  rw [mcemAuxFnH_def]
  have hrpow : δ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt δ)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hδ.le,
      Real.sqrt_eq_rpow]
  have hs_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  rw [hrpow]
  field_simp [hG_pos.ne', hs_ne]

/-- Partial derivative of `mcemObjectiveSep p A_M B_M · lam₂` with respect to `δ` on `(0, ∞)`. -/
theorem hasDerivAt_mcemObjectiveSep_left (p : ℕ) (A_M B_M lam₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun x : ℝ ↦ mcemObjectiveSep p A_M B_M x lam₂)
      ((p : ℝ) / (2 * δ) + (p : ℝ) * mcemAuxFnH δ - B_M) δ := by
  have hlog : HasDerivAt (fun x : ℝ ↦ ((p : ℝ) / 2) * Real.log x) (((p : ℝ) / 2) * δ⁻¹) δ :=
    (Real.hasDerivAt_log hδ.ne').const_mul ((p : ℝ) / 2)
  have hgam : HasDerivAt (fun x : ℝ ↦ -((p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) x)))
      ((p : ℝ) * mcemAuxFnH δ) δ := by
    simpa [mul_neg] using (hasDerivAt_neg_log_upperIncompleteGamma hδ).const_mul (p : ℝ)
  have hlin : HasDerivAt (fun x : ℝ ↦ x * B_M) B_M δ := by
    simpa using (hasDerivAt_id' δ).mul_const B_M
  have hconst1 : HasDerivAt (fun _ : ℝ ↦ ((p : ℝ) / 2) * Real.log lam₂ - lam₂ * A_M) 0 δ :=
    hasDerivAt_const δ _
  have hconst2 : HasDerivAt (fun _ : ℝ ↦ (p : ℝ) * Real.log 2) 0 δ :=
    hasDerivAt_const δ _
  have htot := (((hconst1.add hlog).add hgam).sub hlin).add hconst2
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · rw [mcemObjectiveSep_def]
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  · field_simp [hδ.ne']
    ring

/-- Partial derivative of `mcemObjectiveSep p A_M B_M δ ·` with respect to `lam₂` on `(0, ∞)`. -/
theorem hasDerivAt_mcemObjectiveSep_right (p : ℕ) (A_M B_M δ : ℝ) {lam₂ : ℝ} (h₂ : 0 < lam₂) :
    HasDerivAt (fun y : ℝ ↦ mcemObjectiveSep p A_M B_M δ y) ((p : ℝ) / (2 * lam₂) - A_M) lam₂ := by
  have hlog : HasDerivAt (fun y : ℝ ↦ ((p : ℝ) / 2) * Real.log y) (((p : ℝ) / 2) * lam₂⁻¹) lam₂ :=
    (Real.hasDerivAt_log h₂.ne').const_mul ((p : ℝ) / 2)
  have hlin : HasDerivAt (fun y : ℝ ↦ y * A_M) A_M lam₂ := by
    simpa using (hasDerivAt_id' lam₂).mul_const A_M
  have hconst : HasDerivAt
      (fun _ : ℝ ↦ ((p : ℝ) / 2) * Real.log δ -
        (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) δ) - δ * B_M + (p : ℝ) * Real.log 2)
      0 lam₂ := hasDerivAt_const lam₂ _
  have htot := (hlog.sub hlin).add hconst
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · rw [mcemObjectiveSep_def]
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  · field_simp [h₂.ne']
    ring

/-- Partial derivative of `mcemObjective p A_M B_M · lam₂` with respect to `lam₁` on `(0, ∞)`. -/
theorem hasDerivAt_mcemObjective_left (p : ℕ) (A_M B_M : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    HasDerivAt (fun x : ℝ ↦ mcemObjective p A_M B_M x lam₂)
      (mcemScoreLambda1 p B_M lam₁ lam₂) lam₁ := by
  have hδ : 0 < mcemDelta lam₁ lam₂ := mcemDelta_pos h₁ h₂
  have hdelta_deriv : HasDerivAt (fun x : ℝ ↦ mcemDelta x lam₂) (lam₁ / (2 * lam₂)) lam₁ := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (4 * lam₂)) ((2 * lam₁) / (4 * lam₂)) lam₁ :=
      ((hasDerivAt_pow 2 lam₁).div_const (4 * lam₂)).congr_deriv (by ring)
    refine hpow.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (mcemDelta_def x lam₂).symm)
      |>.congr_deriv ?_
    field_simp [h₂.ne']
    ring
  have hlog : HasDerivAt (fun x : ℝ ↦ (p : ℝ) * Real.log x) ((p : ℝ) * lam₁⁻¹) lam₁ :=
    (Real.hasDerivAt_log h₁.ne').const_mul (p : ℝ)
  have hgam : HasDerivAt
      (fun x : ℝ ↦ -((p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) (mcemDelta x lam₂))))
      (((p : ℝ) * mcemAuxFnH (mcemDelta lam₁ lam₂)) * (lam₁ / (2 * lam₂))) lam₁ := by
    have hcomp := (hasDerivAt_neg_log_upperIncompleteGamma hδ).comp lam₁ hdelta_deriv
    rw [Function.comp_def] at hcomp
    simpa [mul_neg, mul_assoc] using hcomp.const_mul (p : ℝ)
  have hlin : HasDerivAt (fun x : ℝ ↦ mcemDelta x lam₂ * B_M) ((lam₁ / (2 * lam₂)) * B_M) lam₁ :=
    hdelta_deriv.mul_const B_M
  have hconst : HasDerivAt (fun _ : ℝ ↦ lam₂ * A_M) 0 lam₁ := hasDerivAt_const lam₁ _
  have htot := ((hlog.add hgam).sub hconst).sub hlin
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · rw [mcemObjective_def]
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  · rw [mcemScoreLambda1_def]
    field_simp [h₁.ne', h₂.ne']
    ring

/-- Partial derivative of `mcemObjective p A_M B_M lam₁ ·` with respect to `lam₂` on `(0, ∞)`. -/
theorem hasDerivAt_mcemObjective_right (p : ℕ) (A_M B_M : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    HasDerivAt (fun y : ℝ ↦ mcemObjective p A_M B_M lam₁ y)
      (mcemScoreLambda2 p A_M B_M lam₁ lam₂) lam₂ := by
  have hδ : 0 < mcemDelta lam₁ lam₂ := mcemDelta_pos h₁ h₂
  have hdelta_deriv :
      HasDerivAt (fun y : ℝ ↦ mcemDelta lam₁ y) (-(lam₁ ^ 2 / (4 * lam₂ ^ 2))) lam₂ := by
    have hinv : HasDerivAt (fun y : ℝ ↦ (4 * y)⁻¹) (-(4 * 1) / (4 * lam₂) ^ 2) lam₂ :=
      ((hasDerivAt_id' lam₂).const_mul 4).inv (mul_ne_zero four_ne_zero h₂.ne')
    have hmul := hinv.const_mul (lam₁ ^ 2)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
    · rw [mcemDelta_def, div_eq_mul_inv]
    · field_simp [h₂.ne']
  have hconst : HasDerivAt (fun _ : ℝ ↦ (p : ℝ) * Real.log lam₁) 0 lam₂ := hasDerivAt_const lam₂ _
  have hgam : HasDerivAt
      (fun y : ℝ ↦ -((p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) (mcemDelta lam₁ y))))
      (((p : ℝ) * mcemAuxFnH (mcemDelta lam₁ lam₂)) * (-(lam₁ ^ 2 / (4 * lam₂ ^ 2)))) lam₂ := by
    have hcomp := (hasDerivAt_neg_log_upperIncompleteGamma hδ).comp lam₂ hdelta_deriv
    rw [Function.comp_def] at hcomp
    simpa [mul_neg, mul_assoc] using hcomp.const_mul (p : ℝ)
  have hlin1 : HasDerivAt (fun y : ℝ ↦ y * A_M) A_M lam₂ := by
    simpa using (hasDerivAt_id' lam₂).mul_const A_M
  have hlin2 : HasDerivAt (fun y : ℝ ↦ mcemDelta lam₁ y * B_M)
      ((-(lam₁ ^ 2 / (4 * lam₂ ^ 2))) * B_M) lam₂ :=
    hdelta_deriv.mul_const B_M
  have htot := ((hconst.add hgam).sub hlin1).sub hlin2
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · rw [mcemObjective_def]
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  · rw [mcemScoreLambda2_def]
    ring

/-! ### Truncated-Gamma mean analysis -/

private lemma integral_Ioi_one_neg_half {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (1 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t)) =
      δ ^ (-(1 / 2 : ℝ)) * Real.upperIncompleteGamma (1 / 2) δ := by
  have h := Real.integral_Ioi_rpow_mul_exp_neg_mul (1 / 2) hδ zero_le_one
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  simpa only [hexp, mul_one] using h

private lemma integral_Ioi_one_pos_half {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (1 : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-(δ * t)) =
      δ ^ (-(3 / 2 : ℝ)) * Real.upperIncompleteGamma (3 / 2) δ := by
  have h := Real.integral_Ioi_rpow_mul_exp_neg_mul (3 / 2) hδ zero_le_one
  have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  simpa only [hexp, mul_one] using h

private lemma integral_Ioi_one_three_halves {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (1 : ℝ), t ^ (3 / 2 : ℝ) * Real.exp (-(δ * t)) =
      δ ^ (-(5 / 2 : ℝ)) * Real.upperIncompleteGamma (5 / 2) δ := by
  have h := Real.integral_Ioi_rpow_mul_exp_neg_mul (5 / 2) hδ zero_le_one
  have hexp : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
  simpa only [hexp, mul_one] using h

private lemma rpow_half_factor {t : ℝ} (ht : 0 < t) :
    t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) ∧ t ^ (3 / 2 : ℝ) = t ^ 2 * t ^ (-(1 / 2 : ℝ)) := by
  constructor
  · nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    congr 1
    norm_num
  · rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    congr 1
    norm_num

/-- Integral-ratio identity: for `0 < δ`, `mcemTruncGammaMean δ` equals the mean of a
`Gamma(1/2, δ)` random variable truncated to `(1, ∞)`. -/
theorem mcemTruncGammaMean_eq_integral_ratio {δ : ℝ} (hδ : 0 < δ) :
    mcemTruncGammaMean δ =
      (∫ t in Set.Ioi (1 : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-(δ * t))) /
        (∫ t in Set.Ioi (1 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t))) := by
  rw [integral_Ioi_one_pos_half hδ, integral_Ioi_one_neg_half hδ]
  have hrec : Real.upperIncompleteGamma (3 / 2) δ =
      (1 / 2) * Real.upperIncompleteGamma (1 / 2) δ + δ ^ (1 / 2 : ℝ) * Real.exp (-δ) := by
    simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using
      Real.upperIncompleteGamma_add_one_of_pos_right (1 / 2) hδ
  have hpow_split : δ ^ (-(3 / 2 : ℝ)) = δ⁻¹ * δ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ]
    congr 1
    norm_num
  have hG_ne : Real.upperIncompleteGamma (1 / 2) δ ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right hδ).ne'
  have hrpow_ne : δ ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hs_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  rw [hrec, hpow_split, ← Real.sqrt_eq_rpow, mcemTruncGammaMean_def, mcemAuxFnH_def]
  generalize hG_def : Real.upperIncompleteGamma (1 / 2) δ = G at hG_ne ⊢
  generalize hs_def : Real.sqrt δ = s at hs_ne ⊢
  have hs2 : s ^ 2 = δ := by rw [← hs_def, Real.sq_sqrt hδ.le]
  rw [← hs2]
  field_simp [hG_ne, hrpow_ne, hs_ne]

private lemma variance_integral_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ t in Ioi (1 : ℝ), (t - mcemTruncGammaMean δ) ^ 2 *
      (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t))) := by
  set μ : ℝ := mcemTruncGammaMean δ
  let f : ℝ → ℝ := fun t ↦ (t - μ) ^ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t)))
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t))) (Ioi 1) := by
    simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1 / 2) hδ zero_lt_one
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-(δ * t))) (Ioi 1) := by
    simpa only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 3 / 2) hδ zero_lt_one
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) * Real.exp (-(δ * t))) (Ioi 1) := by
    simpa only [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 5 / 2) hδ zero_lt_one
  have hint_expand : IntegrableOn
      (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) * Real.exp (-(δ * t)) -
        2 * μ * (t ^ (1 / 2 : ℝ) * Real.exp (-(δ * t))) +
        μ ^ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t)))) (Ioi 1) :=
    (hint2.sub (hint1.const_mul (2 * μ))).add (hint0.const_mul (μ ^ 2))
  have hintf : IntegrableOn f (Ioi 1) := by
    refine hint_expand.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    obtain ⟨ht1, ht2⟩ := rpow_half_factor (zero_lt_one.trans ht)
    dsimp only [f]
    rw [ht1, ht2]
    ring
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hintf).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht_pos : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_nonneg _))
  · have hsub : Ioi (|μ| + 2) ⊆ Function.support f ∩ Ioi 1 := by
      intro t ht
      rw [mem_Ioi] at ht
      have ht1 : 1 < t := by linarith [abs_nonneg μ]
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hdiff_ne : t - μ ≠ 0 := by linarith [le_abs_self μ]
      refine ⟨Function.mem_support.2 (mul_pos (sq_pos_of_ne_zero hdiff_ne)
        (mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.exp_pos _))).ne', ht1⟩
    have hvol : 0 < volume (Ioi (|μ| + 2)) := by
      rw [Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    exact hvol.trans_le (measure_mono hsub)

/-- Differentiability of `mcemTruncGammaMean` on `(0, ∞)` with negative variance derivative. -/
theorem hasDerivAt_mcemTruncGammaMean {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, HasDerivAt mcemTruncGammaMean d δ ∧ d < 0 := by
  have hG : HasDerivAt (Real.upperIncompleteGamma (1 / 2))
      (-(δ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-δ))) δ :=
    Real.hasDerivAt_upperIncompleteGamma (1 / 2) hδ
  have hSqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt δ)) δ :=
    Real.hasDerivAt_sqrt hδ.ne'
  have hExp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-δ)) δ := by
    simpa using (hasDerivAt_neg δ).exp
  have hG_pos : 0 < Real.upperIncompleteGamma (1 / 2) δ :=
    Real.upperIncompleteGamma_pos_of_pos_right hδ
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hD_ne : Real.upperIncompleteGamma (1 / 2) δ * Real.sqrt δ ≠ 0 :=
    (mul_pos hG_pos hs_pos).ne'
  have h_inv : HasDerivAt (fun x : ℝ ↦ 1 / (2 * x)) (-(1 / (2 * δ ^ 2))) δ := by
    have h2 : HasDerivAt (fun x : ℝ ↦ (2 * x)⁻¹) (-(2 * 1) / (2 * δ) ^ 2) δ :=
      ((hasDerivAt_id' δ).const_mul 2).inv (mul_ne_zero two_ne_zero hδ.ne')
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ one_div (2 * x))
      |>.congr_deriv ?_
    field_simp [hδ.ne']
  have h_quot : HasDerivAt
      (fun x : ℝ ↦ Real.exp (-x) / (Real.upperIncompleteGamma (1 / 2) x * Real.sqrt x))
      ((-Real.exp (-δ) * (Real.upperIncompleteGamma (1 / 2) δ * Real.sqrt δ) -
        Real.exp (-δ) * (-(δ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-δ)) * Real.sqrt δ +
          Real.upperIncompleteGamma (1 / 2) δ * (1 / (2 * Real.sqrt δ)))) /
        (Real.upperIncompleteGamma (1 / 2) δ * Real.sqrt δ) ^ 2) δ :=
    hExp.div (hG.mul hSqrt) hD_ne
  set μ : ℝ := mcemTruncGammaMean δ
  set d : ℝ := μ ^ 2 - (3 / (4 * δ ^ 2) + (3 / (2 * δ)) * mcemAuxFnH δ + mcemAuxFnH δ)
  refine ⟨d, ?_, ?_⟩
  · refine (h_inv.add h_quot).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (mcemTruncGammaMean_def x).symm) |>.congr_deriv ?_
    have hrpow : δ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt δ)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hδ.le,
        Real.sqrt_eq_rpow]
    have hG_ne : Real.upperIncompleteGamma (1 / 2) δ ≠ 0 := hG_pos.ne'
    have hs_ne : Real.sqrt δ ≠ 0 := hs_pos.ne'
    dsimp only [d, μ]
    rw [mcemTruncGammaMean_def, mcemAuxFnH_def, hrpow]
    generalize hG_def : Real.upperIncompleteGamma (1 / 2) δ = G at hG_ne ⊢
    generalize hs_def : Real.sqrt δ = s at hs_ne ⊢
    have hs2 : s ^ 2 = δ := by rw [← hs_def, Real.sq_sqrt hδ.le]
    rw [← hs2]
    field_simp [hG_ne, hs_ne]
    ring
  · set I₀ : ℝ := ∫ t in Ioi (1 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t))
    set I₁ : ℝ := ∫ t in Ioi (1 : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-(δ * t))
    set I₂ : ℝ := ∫ t in Ioi (1 : ℝ), t ^ (3 / 2 : ℝ) * Real.exp (-(δ * t))
    have hI₀_eq : I₀ = δ ^ (-(1 / 2 : ℝ)) * Real.upperIncompleteGamma (1 / 2) δ :=
      integral_Ioi_one_neg_half hδ
    have hI₀_pos : 0 < I₀ := by
      rw [hI₀_eq]
      exact mul_pos (Real.rpow_pos_of_pos hδ _) hG_pos
    have hI₁_eq : I₁ = I₀ * μ := by
      have hrat := mcemTruncGammaMean_eq_integral_ratio hδ
      change μ = I₁ / I₀ at hrat
      exact ((eq_div_iff hI₀_pos.ne').1 hrat).symm.trans (mul_comm μ I₀)
    have hI₂_eq : I₂ = I₀ * (3 / (4 * δ ^ 2) + (3 / (2 * δ)) * mcemAuxFnH δ + mcemAuxFnH δ) := by
      rw [show I₂ = δ ^ (-(5 / 2 : ℝ)) * Real.upperIncompleteGamma (5 / 2) δ from
        integral_Ioi_one_three_halves hδ, hI₀_eq]
      have hrec2 : Real.upperIncompleteGamma (5 / 2) δ =
          (3 / 2) * Real.upperIncompleteGamma (3 / 2) δ + δ ^ (3 / 2 : ℝ) * Real.exp (-δ) := by
        simpa only [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] using
          Real.upperIncompleteGamma_add_one_of_pos_right (3 / 2) hδ
      have hrec1 : Real.upperIncompleteGamma (3 / 2) δ =
          (1 / 2) * Real.upperIncompleteGamma (1 / 2) δ + δ ^ (1 / 2 : ℝ) * Real.exp (-δ) := by
        simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using
          Real.upperIncompleteGamma_add_one_of_pos_right (1 / 2) hδ
      have hpow5 : δ ^ (-(5 / 2 : ℝ)) = (δ ^ 2)⁻¹ * δ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ]
        congr 1
        norm_num
      have hpow3 : δ ^ (3 / 2 : ℝ) = δ * δ ^ (1 / 2 : ℝ) := by
        nth_rw 2 [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ]
        congr 1
        norm_num
      have hG_ne : Real.upperIncompleteGamma (1 / 2) δ ≠ 0 := hG_pos.ne'
      have hrpow_ne : δ ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
      have hs_ne : Real.sqrt δ ≠ 0 := hs_pos.ne'
      rw [hrec2, hrec1, hpow5, hpow3, ← Real.sqrt_eq_rpow, mcemAuxFnH_def]
      generalize hG_def : Real.upperIncompleteGamma (1 / 2) δ = G at hG_ne ⊢
      generalize hs_def : Real.sqrt δ = s at hs_ne ⊢
      have hs2 : s ^ 2 = δ := by rw [← hs_def, Real.sq_sqrt hδ.le]
      rw [← hs2]
      field_simp [hG_ne, hrpow_ne, hs_ne]
      ring
    have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t))) (Ioi 1) := by
      simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using
        Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1 / 2) hδ zero_lt_one
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-(δ * t))) (Ioi 1) := by
      simpa only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
        Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 3 / 2) hδ zero_lt_one
    have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) * Real.exp (-(δ * t))) (Ioi 1) := by
      simpa only [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
        Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 5 / 2) hδ zero_lt_one
    have hvar_eq :
        ∫ t in Ioi (1 : ℝ), (t - μ) ^ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t))) =
          I₂ - 2 * μ * I₁ + μ ^ 2 * I₀ := by
      have hcongr :
          ∫ t in Ioi (1 : ℝ), (t - μ) ^ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t))) =
            ∫ t in Ioi (1 : ℝ), (t ^ (3 / 2 : ℝ) * Real.exp (-(δ * t)) -
              2 * μ * (t ^ (1 / 2 : ℝ) * Real.exp (-(δ * t))) +
              μ ^ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ * t)))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
        obtain ⟨ht1, ht2⟩ := rpow_half_factor (zero_lt_one.trans ht)
        rw [ht1, ht2]
        ring
      have h_add := integral_add (hint2.sub (hint1.const_mul (2 * μ))) (hint0.const_mul (μ ^ 2))
      have h_sub := integral_sub hint2 (hint1.const_mul (2 * μ))
      dsimp only [Pi.add_apply, Pi.sub_apply] at h_add h_sub
      rw [hcongr, h_add, h_sub, integral_const_mul, integral_const_mul]
    have hvar_pos : 0 < I₂ - 2 * μ * I₁ + μ ^ 2 * I₀ := by
      rw [← hvar_eq]
      exact variance_integral_pos hδ
    have hprod_neg : 0 < I₀ * (-d) := by
      calc
        0 < I₂ - 2 * μ * I₁ + μ ^ 2 * I₀ := hvar_pos
        _ = I₀ * (-d) := by
          rw [hI₁_eq, hI₂_eq]
          dsimp only [d]
          ring
    have hneg_d : 0 < -d := (mul_pos_iff_of_pos_left hI₀_pos).1 hprod_neg
    linarith

/-- Strict negativity of `deriv mcemTruncGammaMean δ` for every `0 < δ`. -/
theorem deriv_mcemTruncGammaMean_neg {δ : ℝ} (hδ : 0 < δ) :
    deriv mcemTruncGammaMean δ < 0 := by
  obtain ⟨d, hd, hneg⟩ := hasDerivAt_mcemTruncGammaMean hδ
  rwa [hd.deriv]

/-- Differentiability of `mcemTruncGammaMean` on `(0, ∞)`. -/
theorem differentiableOn_mcemTruncGammaMean :
    DifferentiableOn ℝ mcemTruncGammaMean (Set.Ioi 0) := fun _ hδ ↦
  let ⟨_, hd, _⟩ := hasDerivAt_mcemTruncGammaMean hδ
  hd.differentiableAt.differentiableWithinAt

/-- Continuity of `mcemTruncGammaMean` on `(0, ∞)`. -/
theorem continuousOn_mcemTruncGammaMean :
    ContinuousOn mcemTruncGammaMean (Set.Ioi 0) :=
  differentiableOn_mcemTruncGammaMean.continuousOn

/-- Strict antitonicity of `mcemTruncGammaMean` on `(0, ∞)`. -/
theorem strictAntiOn_mcemTruncGammaMean :
    StrictAntiOn mcemTruncGammaMean (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_mcemTruncGammaMean fun δ hδ ↦ ?_
  rw [interior_Ioi] at hδ
  exact deriv_mcemTruncGammaMean_neg hδ

/-- Lower bound `1 ≤ mcemAuxFnH δ` for all `0 < δ`, derived from `Γ(1/2, δ) ≤ δ ^ (-1/2) e^(-δ)`. -/
theorem one_le_mcemAuxFnH {δ : ℝ} (hδ : 0 < δ) : 1 ≤ mcemAuxFnH δ := by
  have hub := Real.upperIncompleteGamma_le_rpow_mul_exp_of_le_one (a := 1 / 2) (by norm_num) hδ
  have hrpow : δ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt δ)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hδ.le,
      Real.sqrt_eq_rpow]
  have hG_pos : 0 < Real.upperIncompleteGamma (1 / 2) δ :=
    Real.upperIncompleteGamma_pos_of_pos_right hδ
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  rw [mcemAuxFnH_def, le_div_iff₀ (mul_pos hG_pos hs_pos), one_mul]
  rw [hrpow, inv_mul_eq_div, le_div_iff₀ hs_pos] at hub
  exact hub

/-- Sharp lower bound `1 + 1 / (2 * δ) ≤ mcemTruncGammaMean δ` for all `0 < δ`. -/
theorem one_add_inv_two_mul_le_mcemTruncGammaMean {δ : ℝ} (hδ : 0 < δ) :
    1 + 1 / (2 * δ) ≤ mcemTruncGammaMean δ := by
  rw [mcemTruncGammaMean_def]
  linarith [one_le_mcemAuxFnH hδ]

/-- Strict lower bound `1 < mcemTruncGammaMean δ` for all `0 < δ`. -/
theorem one_lt_mcemTruncGammaMean {δ : ℝ} (hδ : 0 < δ) : 1 < mcemTruncGammaMean δ := by
  have h1 : 0 < 1 / (2 * δ) := by positivity
  linarith [one_add_inv_two_mul_le_mcemTruncGammaMean hδ]

/-- Upper bound `mcemTruncGammaMean δ ≤ 1 / (2 * δ) + 1 / (1 - 1 / (2 * δ))` for `1 < δ`. -/
theorem mcemTruncGammaMean_le_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    mcemTruncGammaMean δ ≤ 1 / (2 * δ) + 1 / (1 - 1 / (2 * δ)) := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (-1 / 2) hδ0
  have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hhalf] at hrec
  have hub := Real.upperIncompleteGamma_le_rpow_mul_exp_of_le_one (a := -1 / 2) (by norm_num) hδ0
  have hrpow1 : δ ^ (-1 / 2 : ℝ) = (Real.sqrt δ)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hδ0.le, Real.sqrt_eq_rpow]
  have hrpow2 : δ ^ ((-1 / 2 : ℝ) - 1) = δ⁻¹ * (Real.sqrt δ)⁻¹ := by
    rw [show (-1 / 2 : ℝ) - 1 = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hδ0,
      Real.rpow_neg_one, Real.rpow_neg hδ0.le, Real.sqrt_eq_rpow]
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
  have hG_pos : 0 < Real.upperIncompleteGamma (1 / 2) δ :=
    Real.upperIncompleteGamma_pos_of_pos_right hδ0
  have hden_pos : 0 < 1 - 1 / (2 * δ) := by
    have : 1 / (2 * δ) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
    linarith
  have hG_lb : (1 - 1 / (2 * δ)) * (Real.sqrt δ)⁻¹ * Real.exp (-δ) ≤
      Real.upperIncompleteGamma (1 / 2) δ := by
    rw [hrpow2] at hub
    rw [hrpow1] at hrec
    have hub_half : (1 / 2 : ℝ) * Real.upperIncompleteGamma (-1 / 2) δ ≤
        (1 / 2 : ℝ) * (δ⁻¹ * ((Real.sqrt δ)⁻¹ * Real.exp (-δ))) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hub (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlin : (Real.sqrt δ)⁻¹ * Real.exp (-δ) -
        (1 / 2 : ℝ) * (δ⁻¹ * ((Real.sqrt δ)⁻¹ * Real.exp (-δ))) ≤
        Real.upperIncompleteGamma (1 / 2) δ := by linarith
    refine hlin.trans_eq' ?_
    ring
  have hh_ub : mcemAuxFnH δ ≤ 1 / (1 - 1 / (2 * δ)) := by
    rw [mcemAuxFnH_def, div_le_div_iff₀ (mul_pos hG_pos hs_pos) hden_pos, one_mul]
    calc
      Real.exp (-δ) * (1 - 1 / (2 * δ)) =
          ((1 - 1 / (2 * δ)) * (Real.sqrt δ)⁻¹ * Real.exp (-δ)) * Real.sqrt δ := by
        field_simp [hs_pos.ne']
      _ ≤ Real.upperIncompleteGamma (1 / 2) δ * Real.sqrt δ :=
        mul_le_mul_of_nonneg_right hG_lb hs_pos.le
  rw [mcemTruncGammaMean_def]
  linarith

/-- Divergence of `mcemTruncGammaMean δ` to `+∞` as `δ → 0⁺`. -/
theorem tendsto_mcemTruncGammaMean_nhdsGT_zero :
    Tendsto mcemTruncGammaMean (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun δ : ℝ ↦ 2 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun δ : ℝ ↦ 2 * δ) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
        tendsto_id.const_mul (2 : ℝ)
      simpa only [mul_zero] using h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact mul_pos two_pos hδ
  have h2 : Tendsto (fun δ : ℝ ↦ 1 + 1 / (2 * δ)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      tendsto_atTop_add_const_left (𝓝[>] 0) (1 : ℝ) (tendsto_inv_nhdsGT_zero.comp h1)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  exact one_add_inv_two_mul_le_mcemTruncGammaMean hδ

/-- Convergence of `mcemTruncGammaMean δ` to `1` as `δ → +∞`. -/
theorem tendsto_mcemTruncGammaMean_atTop :
    Tendsto mcemTruncGammaMean atTop (𝓝 1) := by
  have h_inv : Tendsto (fun δ : ℝ ↦ 1 / (2 * δ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, id_eq] using
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h_sub : Tendsto (fun δ : ℝ ↦ 1 - 1 / (2 * δ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h_inv
  have h_quot : Tendsto (fun δ : ℝ ↦ 1 / (1 - 1 / (2 * δ))) atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div h_sub one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun δ ↦ by simp [Pi.div_apply]
  have h_ub : Tendsto (fun δ : ℝ ↦ 1 / (2 * δ) + 1 / (1 - 1 / (2 * δ))) atTop (𝓝 1) := by
    simpa only [zero_add] using h_inv.add h_quot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    exact (one_lt_mcemTruncGammaMean hδ).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with δ hδ
    exact mcemTruncGammaMean_le_of_one_lt hδ

/-! ### Unique global maximizer of the Monte Carlo M-step -/

/-- Existence and uniqueness of the positive root `δ > 0` solving
`mcemTruncGammaMean δ = B_M / p` whenever `0 < p` and `1 < B_M / p`. -/
theorem existsUnique_mcem_delta_root {p : ℕ} {B_M : ℝ} (hp : 0 < p) (hB : 1 < B_M / (p : ℝ)) :
    ∃! δ : ℝ, 0 < δ ∧ mcemTruncGammaMean δ = B_M / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hB_pos : 0 < B_M := by
    have := (lt_div_iff₀ hp_pos).1 hB
    linarith
  let a : ℝ := (p : ℝ) / (2 * B_M)
  have ha_pos : 0 < a := by positivity
  have ha_gt : B_M / (p : ℝ) < mcemTruncGammaMean a := by
    have hlow := one_add_inv_two_mul_le_mcemTruncGammaMean ha_pos
    have hcalc : 1 + 1 / (2 * a) = 1 + B_M / (p : ℝ) := by
      dsimp only [a]
      field_simp [hp_pos.ne', hB_pos.ne']
    linarith
  obtain ⟨b, hb_lt, hab⟩ :=
    ((tendsto_mcemTruncGammaMean_atTop.eventually (Iio_mem_nhds hB)).and
      (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn mcemTruncGammaMean (Icc a b) :=
    continuousOn_mcemTruncGammaMean.mono fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨δ, ⟨ha_pos.trans_le hδ_mem.1, hδ_eq⟩, ?_⟩
  intro δ' ⟨hδ'_pos, hδ'_eq⟩
  exact strictAntiOn_mcemTruncGammaMean.injOn hδ'_pos (ha_pos.trans_le hδ_mem.1)
    (hδ'_eq.trans hδ_eq.symm)

private lemma strict_max_of_deriv_sign {f : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcont : ContinuousOn f (Ioi 0))
    (hpos : ∀ x ∈ Ioo 0 x₀, 0 < deriv f x)
    (hneg : ∀ x ∈ Ioi x₀, deriv f x < 0) :
    ∀ x ∈ Ioi 0, x ≠ x₀ → f x < f x₀ := by
  have hmono : StrictMonoOn f (Ioc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x₀) (hcont.mono Ioc_subset_Ioi_self) ?_
    rwa [interior_Ioc]
  have hanti : StrictAntiOn f (Ici x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x₀) (hcont.mono (Ici_subset_Ioi.2 hx₀)) ?_
    rwa [interior_Ici]
  intro x hx hne
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · exact hmono ⟨hx, hlt.le⟩ ⟨hx₀, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact hanti le_rfl hgt.le hgt

private lemma objective_delta_part_lt {p : ℕ} {B_M δhat δ : ℝ} (hp : 0 < p) (hδhat : 0 < δhat)
    (hroot : mcemTruncGammaMean δhat = B_M / (p : ℝ)) (hδ : 0 < δ) (hne : δ ≠ δhat) :
    ((p : ℝ) / 2) * Real.log δ - (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) δ) -
        δ * B_M <
      ((p : ℝ) / 2) * Real.log δhat -
        (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) δhat) - δhat * B_M := by
  let f : ℝ → ℝ := fun x ↦
    ((p : ℝ) / 2) * Real.log x - (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) x) -
      x * B_M
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hderiv :
      ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f ((p : ℝ) * (mcemTruncGammaMean x - B_M / (p : ℝ))) x :=
    fun x hx ↦ by
      have hx_pos : 0 < x := Set.mem_Ioi.1 hx
      have hlog : HasDerivAt (fun t : ℝ ↦ ((p : ℝ) / 2) * Real.log t) (((p : ℝ) / 2) * x⁻¹) x :=
        (Real.hasDerivAt_log hx_pos.ne').const_mul ((p : ℝ) / 2)
      have hgam : HasDerivAt
          (fun t : ℝ ↦ -((p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) t)))
          ((p : ℝ) * mcemAuxFnH x) x := by
        simpa [mul_neg] using (hasDerivAt_neg_log_upperIncompleteGamma hx_pos).const_mul (p : ℝ)
      have hlin : HasDerivAt (fun t : ℝ ↦ t * B_M) B_M x := by
        simpa using (hasDerivAt_id' x).mul_const B_M
      refine ((hlog.add hgam).sub hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
      · dsimp only [f, Pi.add_apply, Pi.sub_apply]
        ring
      · rw [mcemTruncGammaMean_def]
        field_simp [hx_pos.ne', hp_pos.ne']
  have hcont : ContinuousOn f (Ioi 0) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  refine strict_max_of_deriv_sign hδhat hcont ?_ ?_ δ hδ hne
  · intro x hx
    rw [(hderiv x hx.1).deriv]
    have hgt : mcemTruncGammaMean δhat < mcemTruncGammaMean x :=
      strictAntiOn_mcemTruncGammaMean hx.1 hδhat hx.2
    exact mul_pos hp_pos (sub_pos.2 (hroot ▸ hgt))
  · intro x hx
    rw [(hderiv x (hδhat.trans hx)).deriv]
    have hlt : mcemTruncGammaMean x < mcemTruncGammaMean δhat :=
      strictAntiOn_mcemTruncGammaMean hδhat (hδhat.trans hx) hx
    exact mul_neg_of_pos_of_neg hp_pos (sub_neg.2 (hroot ▸ hlt))

private lemma objective_lambda2_part_lt {p : ℕ} {A_M lam₂hat lam₂ : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hlam₂hat : lam₂hat = (p : ℝ) / (2 * A_M)) (hlam₂ : 0 < lam₂) (hne : lam₂ ≠ lam₂hat) :
    ((p : ℝ) / 2) * Real.log lam₂ - lam₂ * A_M <
      ((p : ℝ) / 2) * Real.log lam₂hat - lam₂hat * A_M := by
  let g : ℝ → ℝ := fun y ↦ ((p : ℝ) / 2) * Real.log y - y * A_M
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂hat_pos : 0 < lam₂hat := by rw [hlam₂hat]; positivity
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt g ((p : ℝ) / (2 * y) - A_M) y := fun y hy ↦ by
    have hy_pos : 0 < y := Set.mem_Ioi.1 hy
    have hlog : HasDerivAt (fun t : ℝ ↦ ((p : ℝ) / 2) * Real.log t) (((p : ℝ) / 2) * y⁻¹) y :=
      (Real.hasDerivAt_log hy_pos.ne').const_mul ((p : ℝ) / 2)
    have hlin : HasDerivAt (fun t : ℝ ↦ t * A_M) A_M y := by
      simpa using (hasDerivAt_id' y).mul_const A_M
    refine (hlog.sub hlin).congr_deriv ?_
    field_simp [hy_pos.ne']
  have hcont : ContinuousOn g (Ioi 0) := fun y hy ↦
    (hderiv y hy).continuousAt.continuousWithinAt
  refine strict_max_of_deriv_sign hlam₂hat_pos hcont ?_ ?_ lam₂ hlam₂ hne
  · intro y hy
    rw [(hderiv y hy.1).deriv, sub_pos, lt_div_iff₀ (mul_pos two_pos hy.1)]
    have hlt : 2 * A_M * y < (p : ℝ) := by
      have hy_lt : y < (p : ℝ) / (2 * A_M) := hlam₂hat ▸ hy.2
      have h1 := (lt_div_iff₀ (mul_pos two_pos hA)).1 hy_lt
      linarith
    linarith
  · intro y hy
    rw [(hderiv y (hlam₂hat_pos.trans hy)).deriv, sub_neg,
      div_lt_iff₀ (mul_pos two_pos (hlam₂hat_pos.trans hy))]
    have hy_gt : (p : ℝ) / (2 * A_M) < y := hlam₂hat ▸ hy
    have h1 := (div_lt_iff₀ (mul_pos two_pos hA)).1 hy_gt
    linarith

/-- Strict inequality: for `(δ, lam₂) ∈ (0, ∞) × (0, ∞)` distinct from `(δhat, lam₂hat)`,
`mcemObjectiveSep p A_M B_M δ lam₂ < mcemObjectiveSep p A_M B_M δhat lam₂hat`. -/
theorem mcemObjectiveSep_lt_of_ne {p : ℕ} {A_M B_M δhat lam₂hat δ lam₂ : ℝ} (hp : 0 < p)
    (hA : 0 < A_M) (hδhat : 0 < δhat) (hroot : mcemTruncGammaMean δhat = B_M / (p : ℝ))
    (hlam₂hat : lam₂hat = (p : ℝ) / (2 * A_M)) (hδ : 0 < δ) (hlam₂ : 0 < lam₂)
    (hne : (δ, lam₂) ≠ (δhat, lam₂hat)) :
    mcemObjectiveSep p A_M B_M δ lam₂ < mcemObjectiveSep p A_M B_M δhat lam₂hat := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂hat_pos : 0 < lam₂hat := by rw [hlam₂hat]; positivity
  have h1_le : ((p : ℝ) / 2) * Real.log δ -
      (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) δ) - δ * B_M ≤
      ((p : ℝ) / 2) * Real.log δhat -
        (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) δhat) - δhat * B_M := by
    rcases eq_or_ne δ δhat with rfl | hδ_ne
    · exact le_rfl
    · exact (objective_delta_part_lt hp hδhat hroot hδ hδ_ne).le
  have h2_le : ((p : ℝ) / 2) * Real.log lam₂ - lam₂ * A_M ≤
      ((p : ℝ) / 2) * Real.log lam₂hat - lam₂hat * A_M := by
    rcases eq_or_ne lam₂ lam₂hat with rfl | h2_ne
    · exact le_rfl
    · exact (objective_lambda2_part_lt hp hA hlam₂hat hlam₂ h2_ne).le
  rw [mcemObjectiveSep_def, mcemObjectiveSep_def]
  rcases eq_or_ne δ δhat with rfl | hδ_ne
  · have h2_ne : lam₂ ≠ lam₂hat := fun h ↦ hne (Prod.ext rfl h)
    linarith [objective_lambda2_part_lt hp hA hlam₂hat hlam₂ h2_ne]
  · linarith [objective_delta_part_lt hp hδhat hroot hδ hδ_ne]

/-- Global optimality of `(δhat, lam₂hat)` for `mcemObjectiveSep p A_M B_M` on `(0, ∞) × (0, ∞)`. -/
theorem isMaxOn_mcemObjectiveSep {p : ℕ} {A_M B_M δhat lam₂hat : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hδhat : 0 < δhat) (hroot : mcemTruncGammaMean δhat = B_M / (p : ℝ))
    (hlam₂hat : lam₂hat = (p : ℝ) / (2 * A_M)) :
    IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjectiveSep p A_M B_M x.1 x.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) (δhat, lam₂hat) := by
  intro q hq
  rcases eq_or_ne q (δhat, lam₂hat) with rfl | hne
  · exact le_rfl
  · exact (mcemObjectiveSep_lt_of_ne hp hA hδhat hroot hlam₂hat
      (Set.mem_Ioi.1 hq.1) (Set.mem_Ioi.1 hq.2) hne).le

/-- Uniqueness characterization of the global maximizer of `mcemObjectiveSep p A_M B_M` on
`(0, ∞) × (0, ∞)`. -/
theorem isMaxOn_mcemObjectiveSep_iff {p : ℕ} {A_M B_M δhat lam₂hat : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hδhat : 0 < δhat) (hroot : mcemTruncGammaMean δhat = B_M / (p : ℝ))
    (hlam₂hat : lam₂hat = (p : ℝ) / (2 * A_M)) {q : ℝ × ℝ} (hq : q ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjectiveSep p A_M B_M x.1 x.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) q ↔ q = (δhat, lam₂hat) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂hat_pos : 0 < lam₂hat := by rw [hlam₂hat]; positivity
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · by_contra hne
    have hlt := mcemObjectiveSep_lt_of_ne hp hA hδhat hroot hlam₂hat
      (Set.mem_Ioi.1 hq.1) (Set.mem_Ioi.1 hq.2) hne
    have hle := hmax (Set.mk_mem_prod (Set.mem_Ioi.2 hδhat) (Set.mem_Ioi.2 hlam₂hat_pos))
    exact not_le_of_gt hlt hle
  · rintro rfl
    exact isMaxOn_mcemObjectiveSep hp hA hδhat hroot hlam₂hat

/-- Existence and uniqueness of the global maximizer of `mcemObjectiveSep p A_M B_M` on
`(0, ∞) × (0, ∞)`. -/
theorem existsUnique_mcemObjectiveSep_max {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) :
    ∃! q : ℝ × ℝ, q ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
      IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjectiveSep p A_M B_M x.1 x.2)
        (Set.Ioi 0 ×ˢ Set.Ioi 0) q := by
  obtain ⟨δhat, ⟨hδhat, hroot⟩, _⟩ := existsUnique_mcem_delta_root hp hB
  let lam₂hat : ℝ := (p : ℝ) / (2 * A_M)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂hat_pos : 0 < lam₂hat := by dsimp only [lam₂hat]; positivity
  have hmem : (δhat, lam₂hat) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    Set.mk_mem_prod (Set.mem_Ioi.2 hδhat) (Set.mem_Ioi.2 hlam₂hat_pos)
  refine ⟨(δhat, lam₂hat), ⟨hmem, isMaxOn_mcemObjectiveSep hp hA hδhat hroot rfl⟩, ?_⟩
  intro q ⟨hq_mem, hq_max⟩
  exact (isMaxOn_mcemObjectiveSep_iff hp hA hδhat hroot rfl hq_mem).1 hq_max

/-- Uniqueness characterization of the global maximizer `(lam₁hat, lam₂hat)` of
`mcemObjective p A_M B_M` on `(0, ∞) × (0, ∞)`. -/
theorem isMaxOn_mcemObjective_iff {p : ℕ} {A_M B_M δhat lam₁hat lam₂hat : ℝ} (hp : 0 < p)
    (hA : 0 < A_M) (hδhat : 0 < δhat) (hroot : mcemTruncGammaMean δhat = B_M / (p : ℝ))
    (hlam₂hat : lam₂hat = (p : ℝ) / (2 * A_M)) (hlam₁hat : lam₁hat = 2 * Real.sqrt (δhat * lam₂hat))
    {r : ℝ × ℝ} (hr : r ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjective p A_M B_M x.1 x.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) r ↔ r = (lam₁hat, lam₂hat) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂hat_pos : 0 < lam₂hat := by rw [hlam₂hat]; positivity
  have hr1 : 0 < r.1 := Set.mem_Ioi.1 hr.1
  have hr2 : 0 < r.2 := Set.mem_Ioi.1 hr.2
  have hmax_iff :
      IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjective p A_M B_M x.1 x.2)
          (Set.Ioi 0 ×ˢ Set.Ioi 0) r ↔
        IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjectiveSep p A_M B_M x.1 x.2)
          (Set.Ioi 0 ×ˢ Set.Ioi 0) (mcemDelta r.1 r.2, r.2) := by
    constructor
    · intro hmax q hq
      have hfrom := mcemFromSep_bijOn.mapsTo hq
      have hle := hmax hfrom
      change mcemObjective p A_M B_M (2 * Real.sqrt (q.1 * q.2)) q.2 ≤
        mcemObjective p A_M B_M r.1 r.2 at hle
      change mcemObjectiveSep p A_M B_M q.1 q.2 ≤
        mcemObjectiveSep p A_M B_M (mcemDelta r.1 r.2) r.2
      rw [mcemObjective_reparam_eq p A_M B_M (Set.mem_Ioi.1 hq.1) (Set.mem_Ioi.1 hq.2),
        mcemObjective_eq_mcemObjectiveSep p A_M B_M hr1 hr2] at hle
      exact hle
    · intro hmax x hx
      have hto := mcemToSep_bijOn.mapsTo hx
      have hle := hmax hto
      change mcemObjectiveSep p A_M B_M (mcemDelta x.1 x.2) x.2 ≤
        mcemObjectiveSep p A_M B_M (mcemDelta r.1 r.2) r.2 at hle
      change mcemObjective p A_M B_M x.1 x.2 ≤ mcemObjective p A_M B_M r.1 r.2
      rw [← mcemObjective_eq_mcemObjectiveSep p A_M B_M
            (Set.mem_Ioi.1 hx.1) (Set.mem_Ioi.1 hx.2),
        ← mcemObjective_eq_mcemObjectiveSep p A_M B_M hr1 hr2] at hle
      exact hle
  rw [hmax_iff, isMaxOn_mcemObjectiveSep_iff hp hA hδhat hroot hlam₂hat
    (q := (mcemDelta r.1 r.2, r.2)) ⟨Set.mem_Ioi.2 (mcemDelta_pos hr1 hr2), hr.2⟩]
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    ext
    · rw [← two_mul_sqrt_mcemDelta_mul hr1.le hr2, h1, h2, hlam₁hat]
    · exact h2
  · rintro rfl
    ext
    · rw [hlam₁hat]
      exact mcemDelta_two_mul_sqrt hδhat.le hlam₂hat_pos
    · rfl

private lemma exists_mcem_candidate {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) :
    ∃ δhat lam₁hat lam₂hat : ℝ,
      0 < δhat ∧ mcemTruncGammaMean δhat = B_M / (p : ℝ) ∧
      (∀ δ' : ℝ, 0 < δ' ∧ mcemTruncGammaMean δ' = B_M / (p : ℝ) → δ' = δhat) ∧
      lam₂hat = (p : ℝ) / (2 * A_M) ∧
      lam₁hat = 2 * Real.sqrt (δhat * lam₂hat) ∧
      0 < lam₁hat ∧ 0 < lam₂hat := by
  obtain ⟨δhat, ⟨hδhat, hroot⟩, hδ_uniq⟩ := existsUnique_mcem_delta_root hp hB
  let lam₂hat : ℝ := (p : ℝ) / (2 * A_M)
  let lam₁hat : ℝ := 2 * Real.sqrt (δhat * lam₂hat)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂hat_pos : 0 < lam₂hat := by dsimp only [lam₂hat]; positivity
  have hlam₁hat_pos : 0 < lam₁hat :=
    mul_pos two_pos (Real.sqrt_pos.2 (mul_pos hδhat hlam₂hat_pos))
  exact ⟨δhat, lam₁hat, lam₂hat, hδhat, hroot, hδ_uniq, rfl, rfl, hlam₁hat_pos, hlam₂hat_pos⟩

/-- Existence and uniqueness of the global maximizer `(lam₁hat, lam₂hat)` of
`mcemObjective p A_M B_M` on `(0, ∞) × (0, ∞)`. -/
theorem existsUnique_mcemObjective_max {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) :
    ∃! r : ℝ × ℝ, r ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
      IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjective p A_M B_M x.1 x.2)
        (Set.Ioi 0 ×ˢ Set.Ioi 0) r := by
  obtain ⟨δhat, lam₁hat, lam₂hat, hδhat, hroot, _, hlam₂hat, hlam₁hat,
    hlam₁hat_pos, hlam₂hat_pos⟩ := exists_mcem_candidate hp hA hB
  have hr_mem : (lam₁hat, lam₂hat) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    ⟨Set.mem_Ioi.2 hlam₁hat_pos, Set.mem_Ioi.2 hlam₂hat_pos⟩
  refine ⟨(lam₁hat, lam₂hat), ⟨hr_mem,
    (isMaxOn_mcemObjective_iff hp hA hδhat hroot hlam₂hat hlam₁hat hr_mem).2 rfl⟩, ?_⟩
  intro r ⟨hr_mem', hr_max⟩
  exact (isMaxOn_mcemObjective_iff hp hA hδhat hroot hlam₂hat hlam₁hat hr_mem').1 hr_max

/-- Complete score-equation and closed-form characterization of the global maximizer of
`mcemObjective p A_M B_M` on `(0, ∞) × (0, ∞)`. -/
theorem isMaxOn_mcemObjective_characterization {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) {r : ℝ × ℝ} (hr : r ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjective p A_M B_M x.1 x.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) r ↔
      r.2 = (p : ℝ) / (2 * A_M) ∧
        mcemTruncGammaMean (mcemDelta r.1 r.2) = B_M / (p : ℝ) ∧
        r.1 = 2 * Real.sqrt (mcemDelta r.1 r.2 * r.2) ∧
        mcemScoreLambda1 p B_M r.1 r.2 = 0 ∧
        mcemScoreLambda2 p A_M B_M r.1 r.2 = 0 ∧
        mcemRootFnG p A_M B_M r.1 = 0 := by
  obtain ⟨δhat, lam₁hat, lam₂hat, hδhat, hroot, hδ_uniq, rfl, rfl,
    hlam₁hat_pos, hlam₂hat_pos⟩ := exists_mcem_candidate hp hA hB
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  rw [isMaxOn_mcemObjective_iff hp hA hδhat hroot rfl rfl hr]
  constructor
  · rintro rfl
    have hδ_eq : mcemDelta (2 * Real.sqrt (δhat * ((p : ℝ) / (2 * A_M)))) ((p : ℝ) / (2 * A_M)) =
        δhat := mcemDelta_two_mul_sqrt hδhat.le hlam₂hat_pos
    have hsc1 : mcemScoreLambda1 p B_M (2 * Real.sqrt (δhat * ((p : ℝ) / (2 * A_M))))
        ((p : ℝ) / (2 * A_M)) = 0 := by
      rw [mcemScoreLambda1_eq_mul_sub hp B_M hlam₁hat_pos hlam₂hat_pos,
        hδ_eq, hroot, sub_self, mul_zero]
    have hsc2 : mcemScoreLambda2 p A_M B_M (2 * Real.sqrt (δhat * ((p : ℝ) / (2 * A_M))))
        ((p : ℝ) / (2 * A_M)) = 0 := by
      rw [mcemScoreLambda2_eq p A_M B_M hlam₂hat_pos, hδ_eq]
      have hB_eq : B_M = (p : ℝ) * (1 / (2 * δhat) + mcemAuxFnH δhat) := by
        have := (div_eq_iff hp_pos.ne').1 hroot.symm
        rw [mcemTruncGammaMean_def] at this
        linarith
      rw [hB_eq]
      field_simp [hδhat.ne', hp_pos.ne', hA.ne']
      ring
    refine ⟨rfl, ?_,
      (two_mul_sqrt_mcemDelta_mul hlam₁hat_pos.le hlam₂hat_pos).symm, hsc1, hsc2, ?_⟩
    · rw [hδ_eq, hroot]
    · rw [mcemRootFnG_eq_mcemScoreLambda1]
      exact hsc1
  · rintro ⟨hr2, hmean, hr1, _, _, _⟩
    have hδ_eq : mcemDelta r.1 r.2 = δhat :=
      hδ_uniq (mcemDelta r.1 r.2)
        ⟨mcemDelta_pos (Set.mem_Ioi.1 hr.1) (Set.mem_Ioi.1 hr.2), hmean⟩
    ext
    · rw [hr1, hδ_eq, hr2]
    · exact hr2

/-- Equivalence between global maximization of `mcemObjective` on `(0, ∞) × (0, ∞)` and vanishing
of both partial score functions `mcemScoreLambda1` and `mcemScoreLambda2`. -/
theorem isMaxOn_mcemObjective_iff_score_zero {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) {r : ℝ × ℝ} (hr : r ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjective p A_M B_M x.1 x.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) r ↔
      mcemScoreLambda1 p B_M r.1 r.2 = 0 ∧ mcemScoreLambda2 p A_M B_M r.1 r.2 = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hr1_pos : 0 < r.1 := Set.mem_Ioi.1 hr.1
  have hr2_pos : 0 < r.2 := Set.mem_Ioi.1 hr.2
  rw [isMaxOn_mcemObjective_characterization hp hA hB hr]
  refine ⟨fun ⟨_, _, _, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have h1_orig : mcemScoreLambda1 p B_M r.1 r.2 = 0 := h1
  have h2_orig : mcemScoreLambda2 p A_M B_M r.1 r.2 = 0 := h2
  rw [mcemScoreLambda1_eq_mul_sub hp B_M hr1_pos hr2_pos] at h1
  have hfac_ne : (p : ℝ) * r.1 / (2 * r.2) ≠ 0 := by positivity
  have hmean : mcemTruncGammaMean (mcemDelta r.1 r.2) = B_M / (p : ℝ) :=
    sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hfac_ne)
  rw [mcemScoreLambda2_eq p A_M B_M hr2_pos] at h2
  have hB_eq : B_M =
      (p : ℝ) * (1 / (2 * mcemDelta r.1 r.2) + mcemAuxFnH (mcemDelta r.1 r.2)) := by
    have := (div_eq_iff hp_pos.ne').1 hmean.symm
    rw [mcemTruncGammaMean_def] at this
    linarith
  have hδ_pos : 0 < mcemDelta r.1 r.2 := mcemDelta_pos hr1_pos hr2_pos
  rw [hB_eq] at h2
  have hr2 : r.2 = (p : ℝ) / (2 * A_M) := by
    have hsimp : (p : ℝ) / (2 * r.2) - A_M = 0 := by
      convert h2 using 1
      field_simp [hr2_pos.ne', hδ_pos.ne']
      ring
    have hdiv : (p : ℝ) / (2 * r.2) = A_M := sub_eq_zero.1 hsimp
    rw [div_eq_iff (mul_pos two_pos hr2_pos).ne'] at hdiv
    rw [eq_div_iff (mul_pos two_pos hA).ne']
    linarith
  have hr1 : r.1 = 2 * Real.sqrt (mcemDelta r.1 r.2 * r.2) :=
    (two_mul_sqrt_mcemDelta_mul hr1_pos.le hr2_pos).symm
  have hg : mcemRootFnG p A_M B_M r.1 = 0 := by
    rw [mcemRootFnG_eq_mcemScoreLambda1, ← hr2]
    exact h1_orig
  exact ⟨hr2, hmean, hr1, h1_orig, h2_orig, hg⟩

/-- Existence and uniqueness of the positive solution to the joint score equations
`mcemScoreLambda1 = 0` and `mcemScoreLambda2 = 0` on `(0, ∞) × (0, ∞)`. -/
theorem existsUnique_mcem_score_zero {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) :
    ∃! r : ℝ × ℝ, r ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
      mcemScoreLambda1 p B_M r.1 r.2 = 0 ∧
      mcemScoreLambda2 p A_M B_M r.1 r.2 = 0 := by
  obtain ⟨rhat, ⟨hr_mem, hr_max⟩, hr_uniq⟩ := existsUnique_mcemObjective_max hp hA hB
  refine ⟨rhat, ⟨hr_mem, (isMaxOn_mcemObjective_iff_score_zero hp hA hB hr_mem).1 hr_max⟩, ?_⟩
  intro r ⟨hr_mem', hr_sc⟩
  exact hr_uniq r ⟨hr_mem', (isMaxOn_mcemObjective_iff_score_zero hp hA hB hr_mem').2 hr_sc⟩

/-- Existence and uniqueness of the positive root `lam₁ > 0` of the one-dimensional M-step
equation `mcemRootFnG p A_M B_M lam₁ = 0`. -/
theorem existsUnique_mcemRootFnG_root {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) :
    ∃! lam₁ : ℝ, 0 < lam₁ ∧ mcemRootFnG p A_M B_M lam₁ = 0 := by
  obtain ⟨δhat, _, _, hδhat, hroot, hδ_uniq, rfl, rfl,
    hlam₁hat_pos, hlam₂hat_pos⟩ := exists_mcem_candidate hp hA hB
  refine ⟨2 * Real.sqrt (δhat * ((p : ℝ) / (2 * A_M))), ⟨hlam₁hat_pos, ?_⟩, ?_⟩
  · rw [mcemRootFnG_eq_mcemScoreLambda1,
      mcemScoreLambda1_eq_mul_sub hp B_M hlam₁hat_pos hlam₂hat_pos,
      mcemDelta_two_mul_sqrt hδhat.le hlam₂hat_pos, hroot, sub_self, mul_zero]
  · intro lam₁ ⟨hlam₁_pos, hg_zero⟩
    rw [mcemRootFnG_eq_mcemScoreLambda1,
      mcemScoreLambda1_eq_mul_sub hp B_M hlam₁_pos hlam₂hat_pos] at hg_zero
    have hfac_ne : (p : ℝ) * lam₁ / (2 * ((p : ℝ) / (2 * A_M))) ≠ 0 := by positivity
    have hmean : mcemTruncGammaMean (mcemDelta lam₁ ((p : ℝ) / (2 * A_M))) = B_M / (p : ℝ) :=
      sub_eq_zero.1 ((mul_eq_zero.1 hg_zero).resolve_left hfac_ne)
    have hδ_eq : mcemDelta lam₁ ((p : ℝ) / (2 * A_M)) = δhat :=
      hδ_uniq (mcemDelta lam₁ ((p : ℝ) / (2 * A_M)))
        ⟨mcemDelta_pos hlam₁_pos hlam₂hat_pos, hmean⟩
    rw [← two_mul_sqrt_mcemDelta_mul hlam₁_pos.le hlam₂hat_pos, hδ_eq]

/-- End-to-end sample corollary: for any `M > 0` posterior draws `(θ, t)` of dimension `p > 0`
with `1 < t m j` everywhere and at least one nonzero entry `θ m j`, the empirical Monte Carlo
objective `mcemObjective p (mcemSummaryA θ t) (mcemSummaryB t)` has a unique global maximizer on
`(0, ∞) × (0, ∞)`. -/
theorem existsUnique_mcemObjective_max_of_samples {M p : ℕ} (hM : 0 < M) (hp : 0 < p)
    {θ t : Fin M → Fin p → ℝ} (ht : ∀ m j, 1 < t m j) (hθ : ∃ m j, θ m j ≠ 0) :
    ∃! r : ℝ × ℝ, r ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
      IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjective p (mcemSummaryA θ t) (mcemSummaryB t) x.1 x.2)
        (Set.Ioi 0 ×ˢ Set.Ioi 0) r :=
  existsUnique_mcemObjective_max hp (mcemSummaryA_pos hM ht hθ) (one_lt_mcemSummaryB_div hM hp ht)

end Papers.arxiv_2608_25280

end
