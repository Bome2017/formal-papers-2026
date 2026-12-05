module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import PaperLib.Probability.GaussianTail.LatticeCoverage
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Preliminaries: Symmetric Rényi Unlearning, Event Transfer, and Empty-Request Utility

This module formalizes Section 2 (`\label{sec:preliminaries}`) and Appendix A
(`\label{sec:supporting-lemmas}`, Lemma A.1) of Radić, Singhal, and Sanyal,
*Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`):

1. **Symmetric $\alpha$-Rényi divergence**:
   $d_\alpha(P, Q) \coloneqq \max\{D_\alpha(P \Vert Q), D_\alpha(Q \Vert P)\}$
   (`Papers.«arxiv-2610.10519».symMaxRenyiDiv`), together with symmetry, positive definiteness,
   order
   monotonicity, and Markov-kernel data processing (`symMaxRenyiDiv_comp_right_le`,
   `symMaxRenyiDiv_map_le`).
2. **Lemma A.1 — Event transfer (`\label{lem:renyi-event-transfer}`)**:
   for $\alpha > 1$, $\varepsilon \ge 0$, $\gamma = \frac{\alpha - 1}{\alpha}$, and any measurable
   event $E$, $D_\alpha(P \Vert Q) \le \varepsilon$ implies
   $P(E) \le e^{\gamma \varepsilon} Q(E)^\gamma$
   (`Papers.«arxiv-2610.10519».measureReal_le_exp_mul_rpow_of_renyiDiv_le` and its two-sided
   symmetric
   corollary `Papers.«arxiv-2610.10519».measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le`).
3. **Datasets, learners, forget-only unlearners, and Definition 1
   (`\label{def:renyi-unlearning}`)**:
   finite datasets modeled as `Multiset X`, deletion requests $U \le S$ with $|U| \le m$, retained
   dataset $S - U$, randomized learners `Multiset X → Measure W`, deterministic learners
   `Papers.«arxiv-2610.10519».deterministicLearner`, forget-only unlearners `Multiset X → Kernel W
   W`, and
   $(\alpha, \varepsilon)$-Rényi unlearning at fixed dataset size $n$
   (`Papers.«arxiv-2610.10519».IsRenyiUnlearningAtSize`) and across all datasets
   (`Papers.«arxiv-2610.10519».IsRenyiUnlearning`).
4. **Definition 2 — $\Gamma$-utility on empty requests (`\label{def:gamma-utility}`)**:
   general metric/dissimilarity empty-request utility
   (`Papers.«arxiv-2610.10519».HasEmptyRequestUtility`),
   normed-space specialization (`Papers.«arxiv-2610.10519».HasNormEmptyRequestUtility`), discrete
   zero-one
   metric (`Papers.«arxiv-2610.10519».discreteZeroOneDist`) and discrete empty-request utility
   (`Papers.«arxiv-2610.10519».HasDiscreteEmptyRequestUtility`), the $r = 0$ reduction
   `HasEmptyRequestUtility.hasDiscreteEmptyRequestUtility`, and closed-ball lower bounds.
5. **Example 1 — Gaussian empty-request map (`\label{ex:gaussian-utility}`)**:
   for $\mathcal{W} = \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and
   $\bar{\mathcal{A}}(w, \emptyset) = w + Z$ with $Z \sim \mathcal{N}(0, \sigma^2 I_d)$
   (`Papers.«arxiv-2610.10519».gaussianEmptyRequestMeasure`,
   `Papers.«arxiv-2610.10519».gaussianEmptyRequestKernel`), the profile
   $\Gamma(r) = 1$ for $r < \sigma \sqrt{d}$ and
   $\Gamma(r) = \exp(-(r - \sigma\sqrt{d})^2 / (2\sigma^2))$ for $r \ge \sigma \sqrt{d}$
   (`Papers.«arxiv-2610.10519».gaussianUtilityGamma`) satisfies $(\|\cdot\|_2, \Gamma)$-utility on
   empty
   requests (`Papers.«arxiv-2610.10519».hasNormEmptyRequestUtility_gaussianEmptyRequestKernel`).

## Main declarations

* `Papers.«arxiv-2610.10519».symMaxRenyiDiv`, `Papers.«arxiv-2610.10519».symMaxRenyiDiv_def`,
  `Papers.«arxiv-2610.10519».symMaxRenyiDiv_self`, `Papers.«arxiv-2610.10519».symMaxRenyiDiv_comm`,
  `Papers.«arxiv-2610.10519».renyiDiv_left_le_symMaxRenyiDiv`,
  `Papers.«arxiv-2610.10519».renyiDiv_right_le_symMaxRenyiDiv`,
  `Papers.«arxiv-2610.10519».symMaxRenyiDiv_le_iff`,
  `Papers.«arxiv-2610.10519».symMaxRenyiDiv_eq_zero_iff`,
  `Papers.«arxiv-2610.10519».symMaxRenyiDiv_mono`,
  `Papers.«arxiv-2610.10519».symMaxRenyiDiv_map_le`,
  `Papers.«arxiv-2610.10519».symMaxRenyiDiv_comp_right_le`:
  symmetric $\alpha$-Rényi divergence $d_\alpha(P, Q)$ and its basic properties.
* `Papers.«arxiv-2610.10519».measureReal_le_exp_mul_rpow_of_renyiDiv_le`,
  `Papers.«arxiv-2610.10519».measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le`:
  Lemma A.1 (event transfer under Rényi divergence).
* `Papers.«arxiv-2610.10519».deterministicLearner`,
  `Papers.«arxiv-2610.10519».deterministicLearner_apply`,
  `Papers.«arxiv-2610.10519».IsRenyiUnlearningAtSize`,
  `Papers.«arxiv-2610.10519».isRenyiUnlearningAtSize_def`,
  `Papers.«arxiv-2610.10519».isRenyiUnlearningAtSize_iff`,
  `Papers.«arxiv-2610.10519».IsRenyiUnlearning`,
  `Papers.«arxiv-2610.10519».isRenyiUnlearning_def`,
  `Papers.«arxiv-2610.10519».isRenyiUnlearning_iff`,
  `Papers.«arxiv-2610.10519».IsRenyiUnlearning.atSize`,
  `Papers.«arxiv-2610.10519».isRenyiUnlearning_iff_forall_atSize`,
  `Papers.«arxiv-2610.10519».isRenyiUnlearningAtSize_deterministicLearner_iff`,
  `Papers.«arxiv-2610.10519».isRenyiUnlearning_deterministicLearner_iff`:
  Definition 1 ($(\alpha, \varepsilon)$-Rényi unlearning).
* `Papers.«arxiv-2610.10519».HasEmptyRequestUtility`,
  `Papers.«arxiv-2610.10519».hasEmptyRequestUtility_def`,
  `Papers.«arxiv-2610.10519».hasEmptyRequestUtility_iff`,
  `Papers.«arxiv-2610.10519».HasNormEmptyRequestUtility`,
  `Papers.«arxiv-2610.10519».hasNormEmptyRequestUtility_def`,
  `Papers.«arxiv-2610.10519».hasNormEmptyRequestUtility_iff`,
  `Papers.«arxiv-2610.10519».discreteZeroOneDist`,
  `Papers.«arxiv-2610.10519».HasDiscreteEmptyRequestUtility`,
  `Papers.«arxiv-2610.10519».HasEmptyRequestUtility.hasDiscreteEmptyRequestUtility`,
  `Papers.«arxiv-2610.10519».HasEmptyRequestUtility.one_sub_le_measureReal_le`,
  `Papers.«arxiv-2610.10519».HasNormEmptyRequestUtility.one_sub_le_measureReal_norm_sub_le`:
  Definition 2 ($\Gamma$-utility on empty requests) and its normed and discrete specializations.
* `Papers.«arxiv-2610.10519».stdIsoGaussianEuclidean`,
  `Papers.«arxiv-2610.10519».gaussianEmptyRequestMeasure`,
  `Papers.«arxiv-2610.10519».gaussianEmptyRequestKernel`,
  `Papers.«arxiv-2610.10519».gaussianUtilityGamma`,
  `Papers.«arxiv-2610.10519».gaussianUtilityGamma_mem_Icc`,
  `Papers.«arxiv-2610.10519».antitone_gaussianUtilityGamma`,
  `Papers.«arxiv-2610.10519».antitoneOn_gaussianUtilityGamma`,
  `Papers.«arxiv-2610.10519».measureReal_gaussianEmptyRequestMeasure_gt_le`,
  `Papers.«arxiv-2610.10519».hasNormEmptyRequestUtility_gaussianEmptyRequestKernel`:
  Example 1 (Gaussian empty-request mechanism and Laurent–Massart tail verification).

## Source correspondence

* `section_prelims.tex`:
  - Lines 37–60 (symmetric $\alpha$-Rényi divergence $d_\alpha(P, Q)$):
    `Papers.«arxiv-2610.10519».symMaxRenyiDiv`.
  - `\label{def:renyi-unlearning}` (Definition 1, Rényi unlearning):
    `Papers.«arxiv-2610.10519».IsRenyiUnlearningAtSize`,
    `Papers.«arxiv-2610.10519».IsRenyiUnlearning`.
  - `\label{def:gamma-utility}` (Definition 2, $\Gamma$-utility on empty requests, plus discrete
    zero-one and normed specializations):
    `Papers.«arxiv-2610.10519».HasEmptyRequestUtility`,
    `Papers.«arxiv-2610.10519».HasNormEmptyRequestUtility`,
    `Papers.«arxiv-2610.10519».HasDiscreteEmptyRequestUtility`,
    `Papers.«arxiv-2610.10519».HasEmptyRequestUtility.hasDiscreteEmptyRequestUtility`.
  - `\label{ex:gaussian-utility}` (Example 1, Gaussian empty-request map):
    `Papers.«arxiv-2610.10519».gaussianEmptyRequestMeasure`,
    `Papers.«arxiv-2610.10519».gaussianEmptyRequestKernel`,
    `Papers.«arxiv-2610.10519».gaussianUtilityGamma`,
    `Papers.«arxiv-2610.10519».measureReal_gaussianEmptyRequestMeasure_gt_le`,
    `Papers.«arxiv-2610.10519».hasNormEmptyRequestUtility_gaussianEmptyRequestKernel`.
* `appendix_supporting_lemmas.tex`:
  - `\label{lem:renyi-event-transfer}` (Lemma A.1, Event transfer):
    `Papers.«arxiv-2610.10519».measureReal_le_exp_mul_rpow_of_renyiDiv_le`,
    `Papers.«arxiv-2610.10519».measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10519

/-! ### 1. Symmetric $\alpha$-Rényi divergence $d_\alpha(P, Q)$ -/

section SymMaxRenyiDiv

variable {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']

/-- The **symmetric $\alpha$-Rényi divergence**
$d_\alpha(P, Q) \coloneqq \max\{D_\alpha(P \Vert Q), D_\alpha(Q \Vert P)\}$ between measures $P$
and $Q$ on a measurable space $W$. -/
noncomputable def symMaxRenyiDiv (α : ℝ) (P Q : Measure W) : ℝ≥0∞ :=
  max (renyiDiv (ENNReal.ofReal α) P Q) (renyiDiv (ENNReal.ofReal α) Q P)

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».symMaxRenyiDiv`. -/
theorem symMaxRenyiDiv_def (α : ℝ) (P Q : Measure W) :
    symMaxRenyiDiv α P Q =
      max (renyiDiv (ENNReal.ofReal α) P Q) (renyiDiv (ENNReal.ofReal α) Q P) := by
  rfl

/-- For any probability measure $P$, the self symmetric Rényi divergence $d_\alpha(P, P)$
vanishes. -/
@[simp, grind =]
theorem symMaxRenyiDiv_self (α : ℝ) (P : Measure W) [IsProbabilityMeasure P] :
    symMaxRenyiDiv α P P = 0 := by
  simp [symMaxRenyiDiv_def]

/-- Symmetry of $d_\alpha(P, Q)$: $d_\alpha(P, Q) = d_\alpha(Q, P)$. -/
theorem symMaxRenyiDiv_comm (α : ℝ) (P Q : Measure W) :
    symMaxRenyiDiv α P Q = symMaxRenyiDiv α Q P :=
  max_comm _ _

/-- The forward Rényi divergence $D_\alpha(P \Vert Q)$ is bounded above by $d_\alpha(P, Q)$. -/
theorem renyiDiv_left_le_symMaxRenyiDiv (α : ℝ) (P Q : Measure W) :
    renyiDiv (ENNReal.ofReal α) P Q ≤ symMaxRenyiDiv α P Q :=
  le_max_left _ _

/-- The reverse Rényi divergence $D_\alpha(Q \Vert P)$ is bounded above by $d_\alpha(P, Q)$. -/
theorem renyiDiv_right_le_symMaxRenyiDiv (α : ℝ) (P Q : Measure W) :
    renyiDiv (ENNReal.ofReal α) Q P ≤ symMaxRenyiDiv α P Q :=
  le_max_right _ _

/-- Upper-bound characterization of $d_\alpha(P, Q) \le c$ as simultaneous bounds on
$D_\alpha(P \Vert Q)$ and $D_\alpha(Q \Vert P)$. -/
@[simp, grind =]
theorem symMaxRenyiDiv_le_iff {α : ℝ} {P Q : Measure W} {c : ℝ≥0∞} :
    symMaxRenyiDiv α P Q ≤ c ↔
      renyiDiv (ENNReal.ofReal α) P Q ≤ c ∧ renyiDiv (ENNReal.ofReal α) Q P ≤ c :=
  max_le_iff

/-- Positive definiteness of $d_\alpha(P, Q)$ for $\alpha > 0$ on probability measures:
$d_\alpha(P, Q) = 0$ if and only if $P = Q$. -/
theorem symMaxRenyiDiv_eq_zero_iff {α : ℝ} (hα : 0 < α) {P Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    symMaxRenyiDiv α P Q = 0 ↔ P = Q := by
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  rw [← nonpos_iff_eq_zero, symMaxRenyiDiv_le_iff, nonpos_iff_eq_zero, nonpos_iff_eq_zero,
    renyiDiv_eq_zero_iff hα0, renyiDiv_eq_zero_iff hα0]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- Order monotonicity of symmetric Rényi divergence: if $\alpha \le \beta$, then
$d_\alpha(P, Q) \le d_\beta(P, Q)$. -/
theorem symMaxRenyiDiv_mono {α β : ℝ} (hαβ : α ≤ β) (P Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    symMaxRenyiDiv α P Q ≤ symMaxRenyiDiv β P Q :=
  max_le_max (renyiDiv_mono (ENNReal.ofReal_le_ofReal hαβ))
    (renyiDiv_mono (ENNReal.ofReal_le_ofReal hαβ))

/-- Data processing inequality for symmetric Rényi divergence under measurable pushforwards. -/
theorem symMaxRenyiDiv_map_le (α : ℝ) (P Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : W → W'} (hg : Measurable g) :
    symMaxRenyiDiv α (P.map g) (Q.map g) ≤ symMaxRenyiDiv α P Q :=
  max_le_max (renyiDiv_map_le _ hg) (renyiDiv_map_le _ hg)

/-- Data processing inequality for symmetric Rényi divergence under a Markov kernel $\kappa$:
$d_\alpha(\kappa \circ P, \kappa \circ Q) \le d_\alpha(P, Q)$. -/
theorem symMaxRenyiDiv_comp_right_le (α : ℝ) (P Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ : Kernel W W') [IsMarkovKernel κ] :
    symMaxRenyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) ≤ symMaxRenyiDiv α P Q :=
  max_le_max (renyiDiv_comp_right_le _ κ) (renyiDiv_comp_right_le _ κ)

end SymMaxRenyiDiv

/-! ### 2. Lemma A.1 — Event transfer (`\label{lem:renyi-event-transfer}`) -/

section EventTransfer

variable {W : Type*} [MeasurableSpace W]

/-- **Lemma A.1 (Event transfer)**: for probability measures $P, Q$, order $\alpha > 1$, threshold
$\varepsilon \ge 0$ with $D_\alpha(P \Vert Q) \le \varepsilon$, and any measurable event $E$,
$P(E) \le \exp(\frac{\alpha - 1}{\alpha} \varepsilon) Q(E)^{(\alpha - 1) / \alpha}$. -/
theorem measureReal_le_exp_mul_rpow_of_renyiDiv_le
    {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hdiv : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε)
    {E : Set W} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp (((α - 1) / α) * ε) * (Q.real E) ^ ((α - 1) / α) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα_sub : 0 < α - 1 := sub_pos.2 hα
  have hγ_nn : 0 ≤ (α - 1) / α := div_nonneg hα_sub.le hα₀.le
  let αe : ℝ≥0∞ := ENNReal.ofReal α
  have hαe₀ : αe ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have hαe₁ : αe ≠ 1 := fun h ↦
    hα.ne' (by simpa [αe, hα₀.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) hαe₀ hαe₁ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα₀.le] at hexp
  have hH_le : hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
    rw [← hexp]
    have hmul : ((α - 1 : ℝ) : EReal) * (renyiDiv αe P Q : EReal) ≤
        ((α - 1 : ℝ) : EReal) * (ENNReal.ofReal ε : EReal) :=
      mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 hdiv)
        (EReal.coe_nonneg.2 hα_sub.le)
    have hcoe : ((ENNReal.ofReal ε : ℝ≥0∞) : EReal) = (ε : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hε]
    rw [hcoe, ← EReal.coe_mul] at hmul
    exact (EReal.exp_monotone hmul).trans_eq (EReal.exp_coe _)
  have hPQ : P ≪ Q := by
    by_contra hnot
    rw [hellingerIntegral_of_one_lt_of_not_ac hα hnot, top_le_iff] at hH_le
    exact ENNReal.ofReal_ne_top hH_le
  have hconc := (measure_rpow_le_measure_rpow_mul_hellingerIntegral hα hPQ hE).trans
    (mul_le_mul_of_nonneg_left hH_le zero_le)
  have hrpow := ENNReal.rpow_le_rpow hconc (inv_nonneg.2 hα₀.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα₀.le), ← ENNReal.rpow_mul,
    ← div_eq_mul_inv] at hrpow
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hγ_nn (measure_ne_top Q E))
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hα₀.le) ENNReal.ofReal_ne_top)) hrpow
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_mul, mul_comm] at hreal
  simpa only [Measure.real, show (α - 1) * ε * α⁻¹ = (α - 1) / α * ε by ring] using hreal

/-- Two-sided event transfer under symmetric Rényi divergence $d_\alpha(P, Q) \le \varepsilon$:
for $\alpha > 1$, $\varepsilon \ge 0$, and any measurable event $E$, both
$P(E) \le \exp(\frac{\alpha - 1}{\alpha}\varepsilon) Q(E)^{(\alpha - 1)/\alpha}$ and
$Q(E) \le \exp(\frac{\alpha - 1}{\alpha}\varepsilon) P(E)^{(\alpha - 1)/\alpha}$ hold. -/
theorem measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le
    {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hdiv : symMaxRenyiDiv α P Q ≤ ENNReal.ofReal ε)
    {E : Set W} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp (((α - 1) / α) * ε) * (Q.real E) ^ ((α - 1) / α) ∧
      Q.real E ≤ Real.exp (((α - 1) / α) * ε) * (P.real E) ^ ((α - 1) / α) :=
  ⟨measureReal_le_exp_mul_rpow_of_renyiDiv_le hα hε (symMaxRenyiDiv_le_iff.1 hdiv).1 hE,
   measureReal_le_exp_mul_rpow_of_renyiDiv_le hα hε (symMaxRenyiDiv_le_iff.1 hdiv).2 hE⟩

end EventTransfer

/-! ### 3. Datasets, learners, forget-only unlearners & Definition 1 -/

section RenyiUnlearning

variable {X W : Type*} [MeasurableSpace W]

/-- A deterministic learning algorithm $f \colon \mathcal{X}^\star \to \mathcal{W}$ viewed as a
measure-valued learner $S \mapsto \delta_{f(S)}$. -/
noncomputable def deterministicLearner (f : Multiset X → W) (S : Multiset X) : Measure W :=
  Measure.dirac (f S)

/-- Evaluation of `Papers.«arxiv-2610.10519».deterministicLearner` at dataset $S$. -/
@[simp, grind =]
theorem deterministicLearner_apply (f : Multiset X → W) (S : Multiset X) :
    deterministicLearner f S = Measure.dirac (f S) := by
  rfl

instance instIsProbabilityMeasureDeterministicLearner (f : Multiset X → W) (S : Multiset X) :
    IsProbabilityMeasure (deterministicLearner f S) :=
  Measure.dirac.isProbabilityMeasure

/-- The retained dataset $S \setminus U$ obtained by removing the deletion multiset $U$ from $S$
(`section_prelims.tex` line 8). -/
noncomputable def retainedDataset (S U : Multiset X) : Multiset X := by
  classical exact S - U

/-- Under `[DecidableEq X]`, `retainedDataset S U` agrees definitionally with multiset subtraction
`S - U`. -/
theorem retainedDataset_eq_sub [DecidableEq X] (S U : Multiset X) :
    retainedDataset S U = S - U := by
  unfold retainedDataset
  congr!

/-- Deleting the empty request `0` leaves the dataset $S$ unchanged. -/
@[simp, grind =]
theorem retainedDataset_zero (S : Multiset X) :
    retainedDataset S 0 = S := by
  classical simp [retainedDataset]

/-- Deleting $U$ from $R + U$ recovers $R$. -/
@[simp, grind =]
theorem retainedDataset_add_right (R U : Multiset X) :
    retainedDataset (R + U) U = R := by
  classical simp [retainedDataset]

/-- Deleting $U$ from $U + R$ recovers $R$. -/
@[simp, grind =]
theorem retainedDataset_add_left (U R : Multiset X) :
    retainedDataset (U + R) U = R := by
  classical simp [retainedDataset]

/-- For $U \le S$, `retainedDataset S U + U = S`. -/
theorem retainedDataset_add_cancel {S U : Multiset X} (h : U ≤ S) :
    retainedDataset S U + U = S := by
  classical exact Multiset.sub_add_cancel h

/-- For $U \le S$, the cardinality of `retainedDataset S U` is $|S| - |U|$. -/
@[simp, grind =]
theorem card_retainedDataset {S U : Multiset X} (h : U ≤ S) :
    (retainedDataset S U).card = S.card - U.card := by
  classical simp [retainedDataset, Multiset.card_sub h]

/-- **Definition 1 (Rényi unlearning at dataset size $n$)**: a pair `(learn, unlearn)` satisfies
$(\alpha, \varepsilon)$-Rényi unlearning over datasets of size $n$ and deletion requests of size
at most $m$ if for every dataset $S$ with $|S| = n$ and every deletion request $U \le S$ with
$|U| \le m$,
$d_\alpha(\mathrm{unlearn}(U) \circ \mathrm{learn}(S),
\mathrm{unlearn}(\emptyset) \circ \mathrm{learn}(S \setminus U)) \le \varepsilon$. -/
def IsRenyiUnlearningAtSize (n m : ℕ) (α ε : ℝ)
    (learn : Multiset X → Measure W) (unlearn : Multiset X → Kernel W W) : Prop :=
  ∀ S : Multiset X, S.card = n → ∀ U : Multiset X, U ≤ S → U.card ≤ m →
    symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
      ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».IsRenyiUnlearningAtSize`. -/
theorem isRenyiUnlearningAtSize_def (n m : ℕ) (α ε : ℝ)
    (learn : Multiset X → Measure W) (unlearn : Multiset X → Kernel W W) :
    IsRenyiUnlearningAtSize n m α ε learn unlearn =
      (∀ S : Multiset X, S.card = n → ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
          ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε) := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».IsRenyiUnlearningAtSize`. -/
@[simp, grind =]
theorem isRenyiUnlearningAtSize_iff {n m : ℕ} {α ε : ℝ}
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W} :
    IsRenyiUnlearningAtSize n m α ε learn unlearn ↔
      ∀ S : Multiset X, S.card = n → ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
          ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- **Definition 1 (Rényi unlearning across all finite datasets)**: a pair `(learn, unlearn)`
satisfies $(\alpha, \varepsilon)$-Rényi unlearning over deletion sets of size at most $m$ if for
every finite dataset $S$ and every deletion request $U \le S$ with $|U| \le m$,
$d_\alpha(\mathrm{unlearn}(U) \circ \mathrm{learn}(S),
\mathrm{unlearn}(\emptyset) \circ \mathrm{learn}(S \setminus U)) \le \varepsilon$. -/
def IsRenyiUnlearning (m : ℕ) (α ε : ℝ)
    (learn : Multiset X → Measure W) (unlearn : Multiset X → Kernel W W) : Prop :=
  ∀ S : Multiset X, ∀ U : Multiset X, U ≤ S → U.card ≤ m →
    symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
      ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».IsRenyiUnlearning`. -/
theorem isRenyiUnlearning_def (m : ℕ) (α ε : ℝ)
    (learn : Multiset X → Measure W) (unlearn : Multiset X → Kernel W W) :
    IsRenyiUnlearning m α ε learn unlearn =
      (∀ S : Multiset X, ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
          ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε) := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».IsRenyiUnlearning`. -/
@[simp, grind =]
theorem isRenyiUnlearning_iff {m : ℕ} {α ε : ℝ}
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W} :
    IsRenyiUnlearning m α ε learn unlearn ↔
      ∀ S : Multiset X, ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
          ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- `IsRenyiUnlearning` implies `IsRenyiUnlearningAtSize n` for every dataset size $n$. -/
theorem IsRenyiUnlearning.atSize {m : ℕ} {α ε : ℝ}
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    (h : IsRenyiUnlearning m α ε learn unlearn) (n : ℕ) :
    IsRenyiUnlearningAtSize n m α ε learn unlearn :=
  fun S _ U hUS hUm ↦ h S U hUS hUm

/-- `IsRenyiUnlearning` holds if and only if `IsRenyiUnlearningAtSize n` holds for every dataset
size $n \in \mathbb{N}$. -/
theorem isRenyiUnlearning_iff_forall_atSize {m : ℕ} {α ε : ℝ}
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W} :
    IsRenyiUnlearning m α ε learn unlearn ↔
      ∀ n : ℕ, IsRenyiUnlearningAtSize n m α ε learn unlearn :=
  ⟨fun h n ↦ h.atSize n, fun h S U hUS hUm ↦ h S.card S rfl U hUS hUm⟩

/-- For a deterministic learner `deterministicLearner f`, `IsRenyiUnlearningAtSize` reduces directly
to kernel evaluations `unlearn U (f S)` and `unlearn 0 (f (retainedDataset S U))`. -/
theorem isRenyiUnlearningAtSize_deterministicLearner_iff (n m : ℕ) (α ε : ℝ)
    (f : Multiset X → W) (unlearn : Multiset X → Kernel W W) :
    IsRenyiUnlearningAtSize n m α ε (deterministicLearner f) unlearn ↔
      ∀ S : Multiset X, S.card = n → ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α (unlearn U (f S)) (unlearn 0 (f (retainedDataset S U))) ≤
          ENNReal.ofReal ε := by
  simp only [isRenyiUnlearningAtSize_iff, deterministicLearner_apply]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ forall_congr' fun U ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [Measure.dirac_bind (unlearn U).measurable, Measure.dirac_bind (unlearn 0).measurable]

/-- For a deterministic learner `deterministicLearner f`, `IsRenyiUnlearning` reduces directly to
kernel evaluations `unlearn U (f S)` and `unlearn 0 (f (retainedDataset S U))`. -/
theorem isRenyiUnlearning_deterministicLearner_iff (m : ℕ) (α ε : ℝ)
    (f : Multiset X → W) (unlearn : Multiset X → Kernel W W) :
    IsRenyiUnlearning m α ε (deterministicLearner f) unlearn ↔
      ∀ S : Multiset X, ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α (unlearn U (f S)) (unlearn 0 (f (retainedDataset S U))) ≤
          ENNReal.ofReal ε := by
  simp only [isRenyiUnlearning_iff, deterministicLearner_apply]
  refine forall_congr' fun S ↦ forall_congr' fun U ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [Measure.dirac_bind (unlearn U).measurable, Measure.dirac_bind (unlearn 0).measurable]

end RenyiUnlearning

/-! ### 4. Definition 2 — $\Gamma$-utility on empty requests (`\label{def:gamma-utility}`) -/

section EmptyRequestUtility

/-- The discrete zero-one metric $d_{\mathcal{W}}(w', w) = \mathbf{1}\{w' \ne w\}$ on a type $W$. -/
noncomputable def discreteZeroOneDist {W : Type*} (w' w : W) : ℝ := by
  classical exact if w' ≠ w then 1 else 0

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».discreteZeroOneDist`. -/
theorem discreteZeroOneDist_def {W : Type*} (w' w : W) :
    discreteZeroOneDist w' w = by classical exact if w' ≠ w then 1 else 0 := by
  rfl

/-- Self-distance under `Papers.«arxiv-2610.10519».discreteZeroOneDist` is zero. -/
@[simp, grind =]
theorem discreteZeroOneDist_self {W : Type*} (w : W) :
    discreteZeroOneDist w w = 0 := by
  classical simp [discreteZeroOneDist_def]

/-- For $w' \ne w$, `Papers.«arxiv-2610.10519».discreteZeroOneDist w' w = 1`. -/
theorem discreteZeroOneDist_of_ne {W : Type*} {w' w : W} (h : w' ≠ w) :
    discreteZeroOneDist w' w = 1 := by
  classical rw [discreteZeroOneDist_def, ite_eq_left h]

/-- Symmetry of `Papers.«arxiv-2610.10519».discreteZeroOneDist`. -/
theorem discreteZeroOneDist_comm {W : Type*} (w' w : W) :
    discreteZeroOneDist w' w = discreteZeroOneDist w w' := by
  classical simp only [discreteZeroOneDist_def, ne_comm]

variable {X W : Type*} [MeasurableSpace W]

/-- **Definition 2 ($\Gamma$-utility on empty requests)**: for a distance/dissimilarity function
$d_{\mathcal{W}} \colon \mathcal{W} \times \mathcal{W} \to \mathbb{R}$ and profile
$\Gamma \colon \mathbb{R} \to \mathbb{R}$, an unlearner `unlearn` has
$(d_{\mathcal{W}}, \Gamma)$-utility on empty requests if $\Gamma$ maps $[0, \infty)$ into $[0, 1]$,
is non-increasing (`AntitoneOn`) on $[0, \infty)$, and for every $w \in \mathcal{W}$ and radius
$r \ge 0$,
$\mathbb{P}_{W^\emptyset \sim \mathrm{unlearn}(\emptyset)(w)}
[d_{\mathcal{W}}(W^\emptyset, w) > r] \le \Gamma(r)$. -/
def HasEmptyRequestUtility (dW : W → W → ℝ) (Γ : ℝ → ℝ)
    (unlearn : Multiset X → Kernel W W) : Prop :=
  (∀ r ≥ 0, Γ r ∈ Set.Icc (0 : ℝ) 1) ∧
    AntitoneOn Γ (Set.Ici 0) ∧
    ∀ w : W, ∀ r : ℝ, 0 ≤ r → (unlearn 0 w).real {w' : W | r < dW w' w} ≤ Γ r

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».HasEmptyRequestUtility`. -/
theorem hasEmptyRequestUtility_def (dW : W → W → ℝ) (Γ : ℝ → ℝ)
    (unlearn : Multiset X → Kernel W W) :
    HasEmptyRequestUtility dW Γ unlearn =
      ((∀ r ≥ 0, Γ r ∈ Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn Γ (Set.Ici 0) ∧
        ∀ w : W, ∀ r : ℝ, 0 ≤ r → (unlearn 0 w).real {w' : W | r < dW w' w} ≤ Γ r) := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».HasEmptyRequestUtility`. -/
@[simp, grind =]
theorem hasEmptyRequestUtility_iff {dW : W → W → ℝ} {Γ : ℝ → ℝ}
    {unlearn : Multiset X → Kernel W W} :
    HasEmptyRequestUtility dW Γ unlearn ↔
      (∀ r ≥ 0, Γ r ∈ Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn Γ (Set.Ici 0) ∧
        ∀ w : W, ∀ r : ℝ, 0 ≤ r → (unlearn 0 w).real {w' : W | r < dW w' w} ≤ Γ r :=
  Iff.rfl

/-- Normed/seminormed space specialization of Definition 2: $(\|\cdot\|, \Gamma)$-utility on empty
requests, using $d_{\mathcal{W}}(w', w) = \|w' - w\|$. -/
def HasNormEmptyRequestUtility [SeminormedAddCommGroup W] (Γ : ℝ → ℝ)
    (unlearn : Multiset X → Kernel W W) : Prop :=
  HasEmptyRequestUtility (fun w' w ↦ ‖w' - w‖) Γ unlearn

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».HasNormEmptyRequestUtility`. -/
theorem hasNormEmptyRequestUtility_def [SeminormedAddCommGroup W] (Γ : ℝ → ℝ)
    (unlearn : Multiset X → Kernel W W) :
    HasNormEmptyRequestUtility Γ unlearn =
      HasEmptyRequestUtility (fun w' w ↦ ‖w' - w‖) Γ unlearn := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».HasNormEmptyRequestUtility`. -/
@[simp, grind =]
theorem hasNormEmptyRequestUtility_iff [SeminormedAddCommGroup W] {Γ : ℝ → ℝ}
    {unlearn : Multiset X → Kernel W W} :
    HasNormEmptyRequestUtility Γ unlearn ↔
      HasEmptyRequestUtility (fun w' w ↦ ‖w' - w‖) Γ unlearn :=
  Iff.rfl

/-- Discrete empty-request utility with error budget $\eta \in [0, 1]$: for every
$w \in \mathcal{W}$,
$\mathbb{P}_{W^\emptyset \sim \mathrm{unlearn}(\emptyset)(w)}[W^\emptyset \ne w] \le \eta$. -/
def HasDiscreteEmptyRequestUtility (η : ℝ) (unlearn : Multiset X → Kernel W W) : Prop :=
  0 ≤ η ∧ η ≤ 1 ∧ ∀ w : W, (unlearn 0 w).real {w' : W | w' ≠ w} ≤ η

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».HasDiscreteEmptyRequestUtility`. -/
theorem hasDiscreteEmptyRequestUtility_def (η : ℝ) (unlearn : Multiset X → Kernel W W) :
    HasDiscreteEmptyRequestUtility η unlearn =
      (0 ≤ η ∧ η ≤ 1 ∧ ∀ w : W, (unlearn 0 w).real {w' : W | w' ≠ w} ≤ η) := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».HasDiscreteEmptyRequestUtility`. -/
@[simp, grind =]
theorem hasDiscreteEmptyRequestUtility_iff {η : ℝ} {unlearn : Multiset X → Kernel W W} :
    HasDiscreteEmptyRequestUtility η unlearn ↔
      0 ≤ η ∧ η ≤ 1 ∧ ∀ w : W, (unlearn 0 w).real {w' : W | w' ≠ w} ≤ η :=
  Iff.rfl

/-- Evaluating $(d_{\mathcal{W}}, \Gamma)$-utility for the discrete zero-one metric at $r = 0$
yields discrete empty-request utility with parameter $\eta = \Gamma(0)$
(`section_prelims.tex` lines 106–109). -/
theorem HasEmptyRequestUtility.hasDiscreteEmptyRequestUtility
    {Γ : ℝ → ℝ} {unlearn : Multiset X → Kernel W W}
    (h : HasEmptyRequestUtility discreteZeroOneDist Γ unlearn) :
    HasDiscreteEmptyRequestUtility (Γ 0) unlearn := by
  rcases h with ⟨hIcc, _, hbound⟩
  obtain ⟨h0, h1⟩ := hIcc 0 le_rfl
  refine ⟨h0, h1, fun w ↦ ?_⟩
  have hset : {w' : W | w' ≠ w} = {w' : W | 0 < discreteZeroOneDist w' w} := by
    ext w'
    by_cases hne : w' = w
    · subst hne; simp
    · simp [discreteZeroOneDist_of_ne hne, hne]
  rw [hset]
  exact hbound w 0 le_rfl

/-- Complement closed-ball lower bound for `HasEmptyRequestUtility`: if `unlearn 0` is a Markov
kernel and $\{w' \mid d_{\mathcal{W}}(w', w) \le r\}$ is measurable, then
$\mathbb{P}_{W^\emptyset \sim \mathrm{unlearn}(\emptyset)(w)}
[d_{\mathcal{W}}(W^\emptyset, w) \le r] \ge 1 - \Gamma(r)$. -/
theorem HasEmptyRequestUtility.one_sub_le_measureReal_le
    {dW : W → W → ℝ} {Γ : ℝ → ℝ} {unlearn : Multiset X → Kernel W W}
    [IsMarkovKernel (unlearn 0)]
    (h : HasEmptyRequestUtility dW Γ unlearn) (w : W) {r : ℝ} (hr : 0 ≤ r)
    (hmeas : MeasurableSet {w' : W | dW w' w ≤ r}) :
    1 - Γ r ≤ (unlearn 0 w).real {w' : W | dW w' w ≤ r} := by
  have hcompl : {w' : W | r < dW w' w} = {w' : W | dW w' w ≤ r}ᶜ := by
    ext w'; simp [not_le]
  have hub := h.2.2 w r hr
  rw [hcompl, measureReal_compl hmeas, probReal_univ] at hub
  linarith

/-- Complement closed-ball lower bound for `HasNormEmptyRequestUtility`: in a seminormed group with
`OpensMeasurableSpace W`, if `unlearn 0` is a Markov kernel, then for every $w \in W$ and
$r \ge 0$,
$\mathbb{P}_{W^\emptyset \sim \mathrm{unlearn}(\emptyset)(w)}
[\|W^\emptyset - w\| \le r] \ge 1 - \Gamma(r)$. -/
theorem HasNormEmptyRequestUtility.one_sub_le_measureReal_norm_sub_le
    [SeminormedAddCommGroup W] [OpensMeasurableSpace W]
    {Γ : ℝ → ℝ} {unlearn : Multiset X → Kernel W W}
    [IsMarkovKernel (unlearn 0)]
    (h : HasNormEmptyRequestUtility Γ unlearn) (w : W) {r : ℝ} (hr : 0 ≤ r) :
    1 - Γ r ≤ (unlearn 0 w).real {w' : W | ‖w' - w‖ ≤ r} :=
  HasEmptyRequestUtility.one_sub_le_measureReal_le h w hr
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet

end EmptyRequestUtility

/-! ### 5. Example 1 — Gaussian empty-request map (`\label{ex:gaussian-utility}`) -/

section GaussianEmptyRequest

/-- The standard isotropic Gaussian distribution $\mathcal{N}(0, I_d)$ on
`EuclideanSpace ℝ (Fin d)`, defined as the pushforward of the product of $d$ standard normal
measures under `(WithLp.equiv 2 (Fin d → ℝ)).symm`. -/
noncomputable def stdIsoGaussianEuclidean (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».stdIsoGaussianEuclidean`. -/
theorem stdIsoGaussianEuclidean_def (d : ℕ) :
    stdIsoGaussianEuclidean d =
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm := by
  rfl

instance instIsProbabilityMeasureStdIsoGaussianEuclidean (d : ℕ) :
    IsProbabilityMeasure (stdIsoGaussianEuclidean d) :=
  ⟨by
    have he : Measurable ((WithLp.equiv 2 (Fin d → ℝ)).symm) :=
      WithLp.measurable_toLp 2 (Fin d → ℝ)
    rw [stdIsoGaussianEuclidean_def, Measure.map_apply he MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The Gaussian empty-request output measure $\mathrm{Law}(w + Z)$ with
$Z \sim \mathcal{N}(0, \sigma^2 I_d)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianEmptyRequestMeasure (d : ℕ) (σ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdIsoGaussianEuclidean d).map (fun z ↦ w + σ • z)

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».gaussianEmptyRequestMeasure`. -/
theorem gaussianEmptyRequestMeasure_def (d : ℕ) (σ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gaussianEmptyRequestMeasure d σ w =
      (stdIsoGaussianEuclidean d).map (fun z ↦ w + σ • z) := by
  rfl

private lemma measurable_gaussianShift (d : ℕ) (σ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ w + σ • z := by
  fun_prop

instance instIsProbabilityMeasureGaussianEmptyRequestMeasure (d : ℕ) (σ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gaussianEmptyRequestMeasure d σ w) :=
  ⟨by
    rw [gaussianEmptyRequestMeasure_def,
      Measure.map_apply (measurable_gaussianShift d σ w) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The Gaussian empty-request transition kernel $w \mapsto \mathrm{Law}(w + Z)$ with
$Z \sim \mathcal{N}(0, \sigma^2 I_d)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianEmptyRequestKernel (d : ℕ) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun := gaussianEmptyRequestMeasure d σ
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have h_eq : (fun w ↦ gaussianEmptyRequestMeasure d σ w s) =
        fun w ↦ ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + σ • z)
          ∂stdIsoGaussianEuclidean d := by
      ext w
      have hshift := measurable_gaussianShift d σ w
      rw [gaussianEmptyRequestMeasure, Measure.map_apply hshift hs,
        ← lintegral_indicator_one (hs.preimage hshift)]
      rfl
    rw [h_eq]
    have hadd_meas :
        Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1 + σ • p.2 := by
      fun_prop
    have h_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + σ • p.2)) :=
      (measurable_const.indicator hs).comp hadd_meas
    exact h_meas.lintegral_prod_right'

/-- Evaluation of `Papers.«arxiv-2610.10519».gaussianEmptyRequestKernel` at $w$. -/
@[simp, grind =]
theorem gaussianEmptyRequestKernel_apply (d : ℕ) (σ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gaussianEmptyRequestKernel d σ w = gaussianEmptyRequestMeasure d σ w := by
  rfl

instance instIsMarkovKernelGaussianEmptyRequestKernel (d : ℕ) (σ : ℝ) :
    IsMarkovKernel (gaussianEmptyRequestKernel d σ) :=
  ⟨fun w ↦ by rw [gaussianEmptyRequestKernel_apply]; infer_instance⟩

/-- The empty-request utility profile $\Gamma$ of Example 1 (`\label{ex:gaussian-utility}`):
$\Gamma(r) = 1$ for $r < \sigma \sqrt{d}$, and
$\Gamma(r) = \exp(-(r - \sigma \sqrt{d})^2 / (2\sigma^2))$ for $r \ge \sigma \sqrt{d}$. -/
noncomputable def gaussianUtilityGamma (d : ℕ) (σ r : ℝ) : ℝ :=
  if r < σ * Real.sqrt d then 1 else Real.exp (-(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».gaussianUtilityGamma`. -/
theorem gaussianUtilityGamma_def (d : ℕ) (σ r : ℝ) :
    gaussianUtilityGamma d σ r =
      if r < σ * Real.sqrt d then 1 else Real.exp (-(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Below $\sigma \sqrt{d}$, `gaussianUtilityGamma d σ r = 1`. -/
theorem gaussianUtilityGamma_of_lt {d : ℕ} {σ r : ℝ} (h : r < σ * Real.sqrt d) :
    gaussianUtilityGamma d σ r = 1 := by
  rw [gaussianUtilityGamma_def, ite_eq_left h]

/-- For $r \ge \sigma \sqrt{d}$,
`gaussianUtilityGamma d σ r = Real.exp (-(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2))`. -/
theorem gaussianUtilityGamma_of_le {d : ℕ} {σ r : ℝ} (h : σ * Real.sqrt d ≤ r) :
    gaussianUtilityGamma d σ r = Real.exp (-(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianUtilityGamma_def, ite_eq_right (not_lt.2 h)]

/-- `gaussianUtilityGamma d σ r` takes values in $[0, 1]$ for all $r \in \mathbb{R}$. -/
theorem gaussianUtilityGamma_mem_Icc (d : ℕ) (σ r : ℝ) :
    gaussianUtilityGamma d σ r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gaussianUtilityGamma_def]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
      (mul_nonneg zero_le_two (sq_nonneg σ))

/-- `gaussianUtilityGamma d σ` is globally non-increasing (`Antitone`) on $\mathbb{R}$. -/
theorem antitone_gaussianUtilityGamma (d : ℕ) (σ : ℝ) :
    Antitone (gaussianUtilityGamma d σ) := by
  intro r₁ r₂ hr
  rw [gaussianUtilityGamma_def, gaussianUtilityGamma_def]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (hr.trans_lt h2) h1
  · exact Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
        (mul_nonneg zero_le_two (sq_nonneg σ)))
  · refine Real.exp_le_exp.2
      (div_le_div_of_nonneg_right ?_ (mul_nonneg zero_le_two (sq_nonneg σ)))
    have h1' : 0 ≤ r₁ - σ * Real.sqrt d := sub_nonneg.2 (not_lt.1 h1)
    have h2' : r₁ - σ * Real.sqrt d ≤ r₂ - σ * Real.sqrt d := sub_le_sub_right hr _
    nlinarith

/-- `gaussianUtilityGamma d σ` is `AntitoneOn` on $[0, \infty)$. -/
theorem antitoneOn_gaussianUtilityGamma (d : ℕ) (σ : ℝ) :
    AntitoneOn (gaussianUtilityGamma d σ) (Set.Ici 0) :=
  (antitone_gaussianUtilityGamma d σ).antitoneOn _

/-- **Example 1 tail bound (`\label{ex:gaussian-utility}`)**: for $\sigma > 0$, every
$w \in \mathbb{R}^d$, and every radius $r \in \mathbb{R}$, under $W^\emptyset = w + Z$ with
$Z \sim \mathcal{N}(0, \sigma^2 I_d)$,
$\mathbb{P}(\|W^\emptyset - w\|_2 > r) \le \Gamma(r)$. -/
theorem measureReal_gaussianEmptyRequestMeasure_gt_le (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (w : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (gaussianEmptyRequestMeasure d σ w).real
        {w' : EuclideanSpace ℝ (Fin d) | r < ‖w' - w‖} ≤
      gaussianUtilityGamma d σ r := by
  by_cases hlt : r < σ * Real.sqrt d
  · rw [gaussianUtilityGamma_of_lt hlt]
    exact measureReal_le_one
  · push Not at hlt
    rw [gaussianUtilityGamma_of_le hlt]
    have hshift := measurable_gaussianShift d σ w
    have hset : MeasurableSet {w' : EuclideanSpace ℝ (Fin d) | r < ‖w' - w‖} :=
      measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
    rw [gaussianEmptyRequestMeasure, Measure.real, Measure.map_apply hshift hset]
    set u : ℝ := r / σ - Real.sqrt d
    have hu_nn : 0 ≤ u := by
      dsimp only [u]
      rw [sub_nonneg, le_div_iff₀' hσ]
      exact hlt
    set x : ℝ := (r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2)
    have hx_nn : 0 ≤ x := by positivity
    have hx_eq : x = u ^ 2 / 2 := by
      dsimp only [x, u]
      field_simp [hσ.ne']
    have hthresh : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ (r / σ) ^ 2 := by
      have hsq_d : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      have h2x : 2 * x = u ^ 2 := by rw [hx_eq]; ring
      have hsqrt_le : Real.sqrt ((d : ℝ) * x) ≤ Real.sqrt d * u := by
        rw [Real.sqrt_le_iff]
        refine ⟨mul_nonneg (Real.sqrt_nonneg d) hu_nn, ?_⟩
        rw [mul_pow, hsq_d, hx_eq]
        nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg u]
      have hsum_u : Real.sqrt d + u = r / σ := add_sub_cancel _ _
      calc
        (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x
          ≤ Real.sqrt d ^ 2 + 2 * (Real.sqrt d * u) + u ^ 2 := by
            linarith [hsq_d, hsqrt_le, h2x]
        _ = (Real.sqrt d + u) ^ 2 := by ring
        _ = (r / σ) ^ 2 := by rw [hsum_u]
    have hsub : (fun z : EuclideanSpace ℝ (Fin d) ↦ w + σ • z) ⁻¹'
          {w' : EuclideanSpace ℝ (Fin d) | r < ‖w' - w‖} ⊆
        {z : EuclideanSpace ℝ (Fin d) |
          (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ ‖z‖ ^ 2} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hσ] at hz ⊢
      have hr_div : r / σ < ‖z‖ := by rwa [div_lt_iff₀' hσ]
      have hr_nn : 0 ≤ r / σ := (Real.sqrt_nonneg d).trans (sub_nonneg.1 hu_nn)
      have hsq_lt : (r / σ) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      exact hthresh.trans hsq_lt
    have hmono := measureReal_mono (μ := stdIsoGaussianEuclidean d) hsub
    rw [Measure.real] at hmono
    have hlm := ProbabilityTheory.measureReal_euclideanSpace_norm_sq_ge_laurent_massart d hx_nn
    rw [Measure.real, ← stdIsoGaussianEuclidean_def] at hlm
    have hexp_eq : -x = -(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) := by
      dsimp only [x]; ring
    rw [← hexp_eq]
    exact hmono.trans hlm

/-- **Example 1 (`\label{ex:gaussian-utility}`)**: for $\sigma > 0$, any unlearning algorithm
whose empty-request kernel is `gaussianEmptyRequestKernel d σ` satisfies
$(\|\cdot\|_2, \Gamma)$-utility on empty requests with `Γ = gaussianUtilityGamma d σ`. -/
theorem hasNormEmptyRequestUtility_gaussianEmptyRequestKernel {X : Type*} (d : ℕ) {σ : ℝ}
    (hσ : 0 < σ)
    (unlearn : Multiset X → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (h0 : unlearn 0 = gaussianEmptyRequestKernel d σ) :
    HasNormEmptyRequestUtility (gaussianUtilityGamma d σ) unlearn := by
  refine ⟨fun r _ ↦ gaussianUtilityGamma_mem_Icc d σ r,
    antitoneOn_gaussianUtilityGamma d σ, fun w r _ ↦ ?_⟩
  rw [h0, gaussianEmptyRequestKernel_apply]
  exact measureReal_gaussianEmptyRequestMeasure_gt_le d hσ w r

end GaussianEmptyRequest

end Papers.arxiv_2610_10519
