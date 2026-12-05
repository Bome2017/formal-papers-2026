module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, "Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy", arXiv:2606.23096 (v1),
https://arxiv.org/abs/2606.23096. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_23096/README.md. -/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Real

/-!
# Interactive Statistical Decision Making Framework and Minimax Quantile Criteria

This module formalizes Section III and Section IV.A of Raghav Bongole, Amirreza Zamani, Tobias
J. Oechtering, and
Mikael Skoglund, *"Minimax Quantile Lower Bounds for Interactive Statistical Decision Making with
Privacy"* (`arXiv:2606.23096v1`):

1. **ISDM framework and quantile criteria (Section III.B)**:
   - Expected loss `expectedLoss P L M alg` (`\mathbb{E}^{M,\mathrm{ALG}}[L(M, X)]`).
   - Minimax risk `minimaxRisk P L` (`\mathfrak{M}`, Definition 1).
   - Strict loss quantile `lossQuantile μ ℓ δ` (`\mathrm{Quantile}(1 - \delta, \mu, \ell)`,
     Definition 2).
   - Strict minimax quantile `strictMinimaxQuantile P L δ` (`\mathfrak{M}(\delta)`, Definition 3).
   - Lower minimax quantile `lowerMinimaxQuantile P L δ` (`\mathfrak{M}_{-}(\delta)`, Definition 4).
2. **Strict and weak tail conventions (Section III.C and Section VI.G)**:
   - Weak loss quantile `weakLossQuantile μ ℓ δ` (`\mathrm{WQuantile}(1 - \delta, \mu, \ell)`) and
     minimax weak quantile `weakMinimaxQuantile P L δ` (`\mathfrak{M}_W(\delta)`).
   - Comparison inequalities `lossQuantile_le_weakLossQuantile`,
     `strictMinimaxQuantile_le_weakMinimaxQuantile`, and `strictMinimaxQuantile_le_of_weak_tail_le`.
   - Atom witnesses `weak_tail_strict_tail_atom_witness` and
     `lossQuantile_zero_of_weak_tail_ge_atom_witness` showing that at an atom with positive
     probability `\mathbb{P}(L = r) > 0`, weak-tail lower bounds `\mathbb{P}(L \ge r) > \delta` or
     `\mathbb{P}(L \ge r) \ge \delta` do not imply strict-tail or strict-quantile lower bounds.
3. **Bridges between expectation, tails, and quantiles (Section IV.A)**:
   - Pointwise quantile-to-expectation bound `mul_lossQuantile_le_expectedLoss` and minimax
     conversion `quantile_to_expectation`.
   - Structural equivalence between strict and lower minimax quantiles:
     `lowerMinimaxQuantile_le_strictMinimaxQuantile`,
     `strictMinimaxQuantile_le_lowerMinimaxQuantile_sub`,
     `countable_strictMinimaxQuantile_ne_lowerMinimaxQuantile`,
     `le_lowerMinimaxQuantile_of_lt_iInf_iSup`, `le_strictMinimaxQuantile_of_lt_iInf_iSup`, and
     the bundled theorem `lower_minimax_quantile_relation`.

## Main declarations

- `Papers.arxiv_2606_23096.expectedLoss`: expected loss `\mathbb{E}^{M,\mathrm{ALG}}[L(M, X)]`.
- `Papers.arxiv_2606_23096.minimaxRisk`: minimax risk `\mathfrak{M}` (Definition 1).
- `Papers.arxiv_2606_23096.lossQuantile`: strict `(1 - \delta)`-quantile of loss (Definition 2).
- `Papers.arxiv_2606_23096.strictMinimaxQuantile`: strict minimax quantile `\mathfrak{M}(\delta)`
  (Definition 3).
- `Papers.arxiv_2606_23096.lowerMinimaxQuantile`: lower minimax quantile
  `\mathfrak{M}_{-}(\delta)` (Definition 4).
- `Papers.arxiv_2606_23096.weakLossQuantile`: weak `(1 - \delta)`-quantile of loss
  (Section III.C).
- `Papers.arxiv_2606_23096.weakMinimaxQuantile`: minimax weak quantile `\mathfrak{M}_W(\delta)`
  (Section III.C).
- `Papers.arxiv_2606_23096.strictMinimaxQuantile_le_of_weak_tail_le`: weak-tail upper bounds
  imply strict minimax-quantile upper bounds (Section VI.G).
- `Papers.arxiv_2606_23096.mul_lossQuantile_le_expectedLoss`: pointwise quantile-to-expectation
  conversion.
- `Papers.arxiv_2606_23096.quantile_to_expectation`: minimax quantile-to-expectation conversion.
- `Papers.arxiv_2606_23096.lowerMinimaxQuantile_le_strictMinimaxQuantile`:
  `\mathfrak{M}_{-}(\delta) \le \mathfrak{M}(\delta)`.
- `Papers.arxiv_2606_23096.strictMinimaxQuantile_le_lowerMinimaxQuantile_sub`:
  `\mathfrak{M}(\delta) \le \mathfrak{M}_{-}(\delta - \xi)` for `0 < \xi < \delta`.
- `Papers.arxiv_2606_23096.countable_strictMinimaxQuantile_ne_lowerMinimaxQuantile`:
  `\mathfrak{M}(\delta) = \mathfrak{M}_{-}(\delta)` for all `\delta \in (0, 1]` outside a
  countable set.
- `Papers.arxiv_2606_23096.le_lowerMinimaxQuantile_of_lt_iInf_iSup`: strict tail lower bound
  implies `\mathfrak{M}_{-}(\delta) \ge r`.
- `Papers.arxiv_2606_23096.le_strictMinimaxQuantile_of_lt_iInf_iSup`: strict tail lower bound
  implies `\mathfrak{M}(\delta) \ge r`.
- `Papers.arxiv_2606_23096.lower_minimax_quantile_relation`: full relation between strict and
  lower minimax quantiles.

## Source correspondence

- `\label{sec:framework}` (Section III.B, Definition 1) → `Papers.arxiv_2606_23096.minimaxRisk`
- `\label{sec:framework}` (Section III.B, Definition 2) → `Papers.arxiv_2606_23096.lossQuantile`
- `\label{sec:framework}` (Section III.B, Definition 3) →
  `Papers.arxiv_2606_23096.strictMinimaxQuantile`
- `\label{sec:framework}` (Section III.B, Definition 4) →
  `Papers.arxiv_2606_23096.lowerMinimaxQuantile`
- `\label{sec:framework}` (Section III.C) → `Papers.arxiv_2606_23096.weakLossQuantile`,
  `Papers.arxiv_2606_23096.weakMinimaxQuantile`,
  `Papers.arxiv_2606_23096.lossQuantile_le_weakLossQuantile`,
  `Papers.arxiv_2606_23096.strictMinimaxQuantile_le_weakMinimaxQuantile`,
  `Papers.arxiv_2606_23096.weak_tail_strict_tail_atom_witness`,
  `Papers.arxiv_2606_23096.lossQuantile_zero_of_weak_tail_ge_atom_witness`
- `\label{sec:upper-bounds-comparison}` (Section VI.G) →
  `Papers.arxiv_2606_23096.strictMinimaxQuantile_le_of_weak_tail_le`
- `\label{thm:quantile-to-expectation}` → `Papers.arxiv_2606_23096.quantile_to_expectation`,
  `Papers.arxiv_2606_23096.mul_lossQuantile_le_expectedLoss`
- `\label{thm:lower-minimax-quantile-relation}` →
  `Papers.arxiv_2606_23096.lower_minimax_quantile_relation`,
  `Papers.arxiv_2606_23096.lowerMinimaxQuantile_le_strictMinimaxQuantile`,
  `Papers.arxiv_2606_23096.strictMinimaxQuantile_le_lowerMinimaxQuantile_sub`,
  `Papers.arxiv_2606_23096.countable_strictMinimaxQuantile_ne_lowerMinimaxQuantile`,
  `Papers.arxiv_2606_23096.le_lowerMinimaxQuantile_of_lt_iInf_iSup`,
  `Papers.arxiv_2606_23096.le_strictMinimaxQuantile_of_lt_iInf_iSup`

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2606_23096

variable {𝓜 𝓓 𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma le_of_forall_gt {a b : ℝ≥0∞} (h : ∀ r > b, a ≤ r) : a ≤ b := by
  by_contra! hab
  obtain ⟨r, hbr, hra⟩ := exists_between hab
  exact hra.not_ge (h r hbr)

/-! ### Section III.B: Expected loss, minimax risk, and minimax quantiles -/

/-- The expected loss `\mathbb{E}^{M,\mathrm{ALG}}[L(M, X)] = \int^{-} x, L(M, x)\,d(P M alg)`
of a decision rule `alg : 𝓓` under model `M : 𝓜`, with induced outcome law `P M alg` and loss
function `L : 𝓜 → 𝒳 → ℝ≥0∞`. -/
noncomputable def expectedLoss (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (M : 𝓜) (alg : 𝓓) :
    ℝ≥0∞ :=
  ∫⁻ x, L M x ∂(P M alg)

theorem expectedLoss_def (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (M : 𝓜) (alg : 𝓓) :
    expectedLoss P L M alg = ∫⁻ x, L M x ∂(P M alg) := by
  rfl

@[simp, grind =]
theorem expectedLoss_zero_loss (P : 𝓜 → 𝓓 → Measure 𝒳) (M : 𝓜) (alg : 𝓓) :
    expectedLoss P (fun _ _ ↦ 0) M alg = 0 := by
  simp [expectedLoss]

/-- The minimax risk
`\mathfrak{M} := \inf_{\mathrm{ALG} \in \mathcal{D}} \sup_{M \in \mathcal{M}}`
`\mathbb{E}^{M,\mathrm{ALG}}[L(M, X)]` of an interactive statistical decision making (ISDM)
instance `(\mathcal{X}, \mathcal{M}, \mathcal{D}, L)` with induced outcome laws `P`. -/
noncomputable def minimaxRisk (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ alg : 𝓓, ⨆ M : 𝓜, expectedLoss P L M alg

theorem minimaxRisk_def (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) :
    minimaxRisk P L = ⨅ alg : 𝓓, ⨆ M : 𝓜, expectedLoss P L M alg := by
  rfl

/-- For any decision rule `alg : 𝓓`, the minimax risk is bounded above by the worst-case expected
loss of `alg` across the model class `𝓜`. -/
theorem minimaxRisk_le_iSup (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (alg : 𝓓) :
    minimaxRisk P L ≤ ⨆ M : 𝓜, expectedLoss P L M alg :=
  iInf_le _ alg

theorem le_minimaxRisk_iff (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) {c : ℝ≥0∞} :
    c ≤ minimaxRisk P L ↔ ∀ alg : 𝓓, c ≤ ⨆ M : 𝓜, expectedLoss P L M alg :=
  le_iInf_iff

@[simp, grind =]
theorem minimaxRisk_zero_loss [Nonempty 𝓓] (P : 𝓜 → 𝓓 → Measure 𝒳) :
    minimaxRisk P (fun _ _ ↦ 0) = 0 := by
  simp [minimaxRisk]

/-- The strict `(1 - \delta)`-quantile
`\mathrm{Quantile}(1 - \delta, \mu, \ell) :=`
`\inf \{r \in [0, \infty] : \mu(\{x : \ell(x) > r\}) \le \delta\}`
of a loss function `ℓ : 𝒳 → ℝ≥0∞` under an outcome measure `μ : Measure 𝒳`. -/
noncomputable def lossQuantile (μ : Measure 𝒳) (ℓ : 𝒳 → ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | μ {x | r < ℓ x} ≤ ENNReal.ofReal δ}

theorem lossQuantile_def (μ : Measure 𝒳) (ℓ : 𝒳 → ℝ≥0∞) (δ : ℝ) :
    lossQuantile μ ℓ δ = sInf {r : ℝ≥0∞ | μ {x | r < ℓ x} ≤ ENNReal.ofReal δ} := by
  rfl

/-- If the strict tail measure `μ {x | r < ℓ x}` is at most `ENNReal.ofReal δ`, then
`lossQuantile μ ℓ δ ≤ r`. -/
theorem lossQuantile_le_of_measure_le {μ : Measure 𝒳} {ℓ : 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞}
    (h : μ {x | r < ℓ x} ≤ ENNReal.ofReal δ) :
    lossQuantile μ ℓ δ ≤ r :=
  sInf_le h

/-- If `r < lossQuantile μ ℓ δ`, then the strict tail measure satisfies
`ENNReal.ofReal δ < μ {x | r < ℓ x}`. -/
theorem lt_measure_of_lt_lossQuantile {μ : Measure 𝒳} {ℓ : 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞}
    (h : r < lossQuantile μ ℓ δ) :
    ENNReal.ofReal δ < μ {x | r < ℓ x} := by
  by_contra! hle
  exact h.not_ge (lossQuantile_le_of_measure_le hle)

theorem le_lossQuantile_iff {μ : Measure 𝒳} {ℓ : 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞} :
    r ≤ lossQuantile μ ℓ δ ↔ ∀ s : ℝ≥0∞, μ {x | s < ℓ x} ≤ ENNReal.ofReal δ → r ≤ s :=
  le_sInf_iff

/-- The strict loss quantile `δ ↦ lossQuantile μ ℓ δ` is antitone (non-increasing) in `δ`. -/
theorem antitone_lossQuantile (μ : Measure 𝒳) (ℓ : 𝒳 → ℝ≥0∞) :
    Antitone (lossQuantile μ ℓ) := by
  intro δ₁ δ₂ hδ
  refine sInf_le_sInf fun r hr ↦ ?_
  exact le_trans hr (ENNReal.ofReal_le_ofReal hδ)

@[simp, grind =]
theorem lossQuantile_zero_loss (μ : Measure 𝒳) (δ : ℝ) :
    lossQuantile μ (fun _ ↦ 0) δ = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine lossQuantile_le_of_measure_le ?_
  simp

/-- The strict minimax quantile
`\mathfrak{M}(\delta) := \inf_{\mathrm{ALG} \in \mathcal{D}} \sup_{M \in \mathcal{M}}`
`\mathrm{Quantile}(1 - \delta, P^{M,\mathrm{ALG}}, L(M, \cdot))`
at confidence parameter `δ`. -/
noncomputable def strictMinimaxQuantile (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    ℝ≥0∞ :=
  ⨅ alg : 𝓓, ⨆ M : 𝓜, lossQuantile (P M alg) (L M) δ

theorem strictMinimaxQuantile_def (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    strictMinimaxQuantile P L δ = ⨅ alg : 𝓓, ⨆ M : 𝓜, lossQuantile (P M alg) (L M) δ := by
  rfl

/-- For any decision rule `alg : 𝓓`, the strict minimax quantile is bounded above by the
worst-case strict loss quantile of `alg` across `𝓜`. -/
theorem strictMinimaxQuantile_le_iSup
    (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) (alg : 𝓓) :
    strictMinimaxQuantile P L δ ≤ ⨆ M : 𝓜, lossQuantile (P M alg) (L M) δ :=
  iInf_le _ alg

theorem le_strictMinimaxQuantile_iff
    (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) {c : ℝ≥0∞} :
    c ≤ strictMinimaxQuantile P L δ ↔
      ∀ alg : 𝓓, c ≤ ⨆ M : 𝓜, lossQuantile (P M alg) (L M) δ :=
  le_iInf_iff

/-- The strict minimax quantile `δ ↦ strictMinimaxQuantile P L δ` is antitone in `δ`. -/
theorem antitone_strictMinimaxQuantile (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) :
    Antitone (strictMinimaxQuantile P L) := by
  intro δ₁ δ₂ hδ
  refine iInf_mono fun alg ↦ iSup_mono fun M ↦ ?_
  exact antitone_lossQuantile (P M alg) (L M) hδ

@[simp, grind =]
theorem strictMinimaxQuantile_zero_loss [Nonempty 𝓓] (P : 𝓜 → 𝓓 → Measure 𝒳) (δ : ℝ) :
    strictMinimaxQuantile P (fun _ _ ↦ 0) δ = 0 := by
  simp [strictMinimaxQuantile]

/-- The lower minimax quantile
`\mathfrak{M}_{-}(\delta) := \inf \{r \in [0, \infty] :`
`\inf_{\mathrm{ALG} \in \mathcal{D}} \sup_{M \in \mathcal{M}}`
`P^{M,\mathrm{ALG}}(L(M, X) > r) \le \delta\}`
at confidence parameter `δ`. -/
noncomputable def lowerMinimaxQuantile (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | (⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x}) ≤ ENNReal.ofReal δ}

theorem lowerMinimaxQuantile_def (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    lowerMinimaxQuantile P L δ =
      sInf {r : ℝ≥0∞ | (⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x}) ≤ ENNReal.ofReal δ} := by
  rfl

/-- If `\inf_{\mathrm{ALG}} \sup_{M} P^{M,\mathrm{ALG}}(L(M, X) > r) \le \delta`, then
`lowerMinimaxQuantile P L δ ≤ r`. -/
theorem lowerMinimaxQuantile_le_of_iInf_iSup_le
    {P : 𝓜 → 𝓓 → Measure 𝒳} {L : 𝓜 → 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞}
    (h : (⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x}) ≤ ENNReal.ofReal δ) :
    lowerMinimaxQuantile P L δ ≤ r :=
  sInf_le h

/-- If `r < lowerMinimaxQuantile P L δ`, then
`\delta < \inf_{\mathrm{ALG}} \sup_{M} P^{M,\mathrm{ALG}}(L(M, X) > r)`. -/
theorem lt_iInf_iSup_of_lt_lowerMinimaxQuantile
    {P : 𝓜 → 𝓓 → Measure 𝒳} {L : 𝓜 → 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞}
    (h : r < lowerMinimaxQuantile P L δ) :
    ENNReal.ofReal δ < ⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x} := by
  by_contra! hle
  exact h.not_ge (lowerMinimaxQuantile_le_of_iInf_iSup_le hle)

theorem le_lowerMinimaxQuantile_iff
    {P : 𝓜 → 𝓓 → Measure 𝒳} {L : 𝓜 → 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞} :
    r ≤ lowerMinimaxQuantile P L δ ↔
      ∀ s : ℝ≥0∞, (⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | s < L M x}) ≤ ENNReal.ofReal δ → r ≤ s :=
  le_sInf_iff

/-- The lower minimax quantile `δ ↦ lowerMinimaxQuantile P L δ` is antitone in `δ`. -/
theorem antitone_lowerMinimaxQuantile (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) :
    Antitone (lowerMinimaxQuantile P L) := by
  intro δ₁ δ₂ hδ
  refine sInf_le_sInf fun r hr ↦ ?_
  exact le_trans hr (ENNReal.ofReal_le_ofReal hδ)

@[simp, grind =]
theorem lowerMinimaxQuantile_zero_loss [Nonempty 𝓓] (P : 𝓜 → 𝓓 → Measure 𝒳) (δ : ℝ) :
    lowerMinimaxQuantile P (fun _ _ ↦ 0) δ = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine lowerMinimaxQuantile_le_of_iInf_iSup_le (r := 0) ?_
  simp

/-! ### Section III.C and Section VI.G: Weak tail conventions -/

/-- The weak `(1 - \delta)`-quantile
`\mathrm{WQuantile}(1 - \delta, \mu, \ell) :=`
`\inf \{r \in [0, \infty] : \mu(\{x : \ell(x) \ge r\}) \le \delta\}`
defined through weak-tail events `\{\ell \ge r\}`. -/
noncomputable def weakLossQuantile (μ : Measure 𝒳) (ℓ : 𝒳 → ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | μ {x | r ≤ ℓ x} ≤ ENNReal.ofReal δ}

theorem weakLossQuantile_def (μ : Measure 𝒳) (ℓ : 𝒳 → ℝ≥0∞) (δ : ℝ) :
    weakLossQuantile μ ℓ δ = sInf {r : ℝ≥0∞ | μ {x | r ≤ ℓ x} ≤ ENNReal.ofReal δ} := by
  rfl

/-- The minimax weak quantile
`\mathfrak{M}_W(\delta) := \inf_{\mathrm{ALG} \in \mathcal{D}} \sup_{M \in \mathcal{M}}`
`\mathrm{WQuantile}(1 - \delta, P^{M,\mathrm{ALG}}, L(M, \cdot))`
defined through weak-tail events `\{L \ge r\}`. -/
noncomputable def weakMinimaxQuantile (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    ℝ≥0∞ :=
  ⨅ alg : 𝓓, ⨆ M : 𝓜, weakLossQuantile (P M alg) (L M) δ

theorem weakMinimaxQuantile_def (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    weakMinimaxQuantile P L δ = ⨅ alg : 𝓓, ⨆ M : 𝓜, weakLossQuantile (P M alg) (L M) δ := by
  rfl

/-- The strict loss quantile is bounded above by the weak loss quantile because
`{x | r < ℓ x} ⊆ {x | r ≤ ℓ x}`. -/
theorem lossQuantile_le_weakLossQuantile (μ : Measure 𝒳) (ℓ : 𝒳 → ℝ≥0∞) (δ : ℝ) :
    lossQuantile μ ℓ δ ≤ weakLossQuantile μ ℓ δ := by
  refine sInf_le_sInf fun r hr ↦ ?_
  have h_sub : {x : 𝒳 | r < ℓ x} ⊆ {x : 𝒳 | r ≤ ℓ x} :=
    fun _ (hx : r < ℓ _) ↦ show r ≤ ℓ _ from le_of_lt hx
  exact le_trans (measure_mono h_sub) hr

/-- The strict minimax quantile is bounded above by the minimax weak quantile:
`\mathfrak{M}(\delta) \le \mathfrak{M}_W(\delta)`. -/
theorem strictMinimaxQuantile_le_weakMinimaxQuantile
    (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    strictMinimaxQuantile P L δ ≤ weakMinimaxQuantile P L δ := by
  refine iInf_mono fun alg ↦ iSup_mono fun M ↦ ?_
  exact lossQuantile_le_weakLossQuantile (P M alg) (L M) δ

/-- Any weak-tail upper bound
`\sup_{M \in \mathcal{M}} P^{M,\mathrm{ALG}}(L(M, X) \ge r) \le \delta`
for an algorithm `alg` implies both the minimax weak-quantile upper bound
`\mathfrak{M}_W(\delta) \le r` and the strict minimax-quantile upper bound
`\mathfrak{M}(\delta) \le r`. -/
theorem strictMinimaxQuantile_le_of_weak_tail_le
    {P : 𝓜 → 𝓓 → Measure 𝒳} {L : 𝓜 → 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞} {alg : 𝓓}
    (h : ∀ M : 𝓜, P M alg {x | r ≤ L M x} ≤ ENNReal.ofReal δ) :
    strictMinimaxQuantile P L δ ≤ r ∧ weakMinimaxQuantile P L δ ≤ r := by
  have hw : weakMinimaxQuantile P L δ ≤ r := by
    refine le_trans (iInf_le _ alg) (iSup_le fun M ↦ ?_)
    exact sInf_le (h M)
  exact ⟨le_trans (strictMinimaxQuantile_le_weakMinimaxQuantile P L δ) hw, hw⟩

/-- Concrete probability-measure atom witness: when a loss function has an atom at `r > 0` with
positive probability `μ {x | ℓ x = r} > 0`, a weak-tail lower bound `μ {x | r ≤ ℓ x} > δ` does not
imply the strict-tail lower bound `μ {x | r < ℓ x} > δ`. -/
theorem weak_tail_strict_tail_atom_witness :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (ℓ : Unit → ℝ≥0∞) (r : ℝ≥0∞) (δ : ℝ),
      0 < r ∧ δ ∈ Ioc (0 : ℝ) 1 ∧
      0 < μ {x | ℓ x = r} ∧
      ENNReal.ofReal δ < μ {x | r ≤ ℓ x} ∧
      μ {x | r < ℓ x} ≤ ENNReal.ofReal δ := by
  refine ⟨Measure.dirac (), inferInstance, fun _ ↦ 1, 1, 1 / 2, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · simp
  · have h_univ : {x : Unit | (1 : ℝ≥0∞) ≤ 1} = univ := by ext; simp
    rw [h_univ, Measure.dirac_apply_of_mem (mem_univ ())]
    rw [ENNReal.ofReal_lt_one]
    norm_num
  · simp

/-- Concrete probability-measure quantile witness: when a loss function on `Bool` has an atom at
`r > 0` of mass `δ = 1 / 2` and vanishes on the complement, the weak-tail event `{ℓ ≥ r}` has
measure `δ`, yet the strict loss quantile `lossQuantile μ ℓ δ` is `0 < r`. -/
theorem lossQuantile_zero_of_weak_tail_ge_atom_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (ℓ : Bool → ℝ≥0∞) (r : ℝ≥0∞) (δ : ℝ),
      0 < r ∧ δ ∈ Ioc (0 : ℝ) 1 ∧
      0 < μ {x | ℓ x = r} ∧
      ENNReal.ofReal δ ≤ μ {x | r ≤ ℓ x} ∧
      lossQuantile μ ℓ δ < r := by
  let μ : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨μ, hprob, fun b ↦ if b then 1 else 0, 1, 1 / 2, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · have h_set : {x : Bool | (if x then (1 : ℝ≥0∞) else 0) = 1} = {true} := by
      ext b; cases b <;> simp
    rw [h_set]
    simp [μ]
  · have h_set : {x : Bool | (1 : ℝ≥0∞) ≤ if x then 1 else 0} = {true} := by
      ext b; cases b <;> simp
    rw [h_set]
    simp [μ]
  · refine lt_of_le_of_lt (lossQuantile_le_of_measure_le (r := 0) ?_) zero_lt_one
    have h_set : {x : Bool | (0 : ℝ≥0∞) < if x then 1 else 0} = {true} := by
      ext b; cases b <;> simp
    rw [h_set]
    simp [μ]

/-! ### Section IV.A: Bridges between expectation, tails, and quantiles -/

/-- Pointwise quantile-to-expectation conversion: for any measure `μ : Measure 𝒳`, measurable loss
`ℓ : 𝒳 → ℝ≥0∞`, and confidence parameter `δ : ℝ`,
`ENNReal.ofReal δ * lossQuantile μ ℓ δ ≤ ∫⁻ x, ℓ x ∂μ`. -/
theorem mul_lossQuantile_le_expectedLoss (μ : Measure 𝒳) {ℓ : 𝒳 → ℝ≥0∞} (hℓ : Measurable ℓ)
    (δ : ℝ) :
    ENNReal.ofReal δ * lossQuantile μ ℓ δ ≤ ∫⁻ x, ℓ x ∂μ := by
  have h_sup : sSup (Iio (lossQuantile μ ℓ δ)) = lossQuantile μ ℓ δ :=
    le_antisymm (sSup_le fun _ hs ↦ le_of_lt hs)
      (le_of_forall_lt_imp_le_of_dense fun _ hs ↦ le_sSup hs)
  rw [← h_sup, ENNReal.mul_sSup]
  refine iSup₂_le fun s hs ↦ ?_
  have h_lt : ENNReal.ofReal δ < μ {x | s < ℓ x} := lt_measure_of_lt_lossQuantile hs
  have h_sub : {x : 𝒳 | s < ℓ x} ⊆ {x : 𝒳 | s ≤ ℓ x} :=
    fun _ (hx : s < ℓ _) ↦ show s ≤ ℓ _ from le_of_lt hx
  have h_le : ENNReal.ofReal δ ≤ μ {x | s ≤ ℓ x} :=
    le_trans h_lt.le (measure_mono h_sub)
  calc
    ENNReal.ofReal δ * s = s * ENNReal.ofReal δ := mul_comm _ _
    _ ≤ s * μ {x | s ≤ ℓ x} := mul_le_mul_right h_le s
    _ ≤ ∫⁻ x, ℓ x ∂μ := mul_meas_ge_le_lintegral hℓ s

/-- Quantile-to-expectation conversion in ISDM: for any family of outcome laws
`P : 𝓜 → 𝓓 → Measure 𝒳`, modelwise measurable loss `L : 𝓜 → 𝒳 → ℝ≥0∞`, and confidence parameter
`δ : ℝ`, the minimax risk satisfies
`\delta \, \mathfrak{M}(\delta) \le \mathfrak{M}`. -/
theorem quantile_to_expectation (P : 𝓜 → 𝓓 → Measure 𝒳) {L : 𝓜 → 𝒳 → ℝ≥0∞}
    (hL : ∀ M : 𝓜, Measurable (L M)) (δ : ℝ) :
    ENNReal.ofReal δ * strictMinimaxQuantile P L δ ≤ minimaxRisk P L := by
  refine le_iInf fun alg ↦ ?_
  calc
    ENNReal.ofReal δ * strictMinimaxQuantile P L δ
      ≤ ENNReal.ofReal δ * ⨆ M : 𝓜, lossQuantile (P M alg) (L M) δ := by
        gcongr
        exact iInf_le _ alg
    _ = ⨆ M : 𝓜, ENNReal.ofReal δ * lossQuantile (P M alg) (L M) δ :=
        ENNReal.mul_iSup _ _
    _ ≤ ⨆ M : 𝓜, expectedLoss P L M alg := by
        refine iSup_mono fun M ↦ ?_
        exact mul_lossQuantile_le_expectedLoss (P M alg) (hL M) δ

/-- The lower minimax quantile is always bounded above by the strict minimax quantile:
`\mathfrak{M}_{-}(\delta) \le \mathfrak{M}(\delta)`. -/
theorem lowerMinimaxQuantile_le_strictMinimaxQuantile
    (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) (δ : ℝ) :
    lowerMinimaxQuantile P L δ ≤ strictMinimaxQuantile P L δ := by
  refine le_iInf fun alg ↦ ?_
  refine le_of_forall_gt fun r hr ↦ ?_
  refine lowerMinimaxQuantile_le_of_iInf_iSup_le ?_
  refine le_trans (iInf_le (fun alg' ↦ ⨆ M : 𝓜, P M alg' {x | r < L M x}) alg)
    (iSup_le fun M ↦ ?_)
  have hM : lossQuantile (P M alg) (L M) δ < r :=
    lt_of_le_of_lt (le_iSup (fun M' ↦ lossQuantile (P M' alg) (L M') δ) M) hr
  obtain ⟨s, hs_mem, hsr⟩ := sInf_lt_iff.mp hM
  have h_sub : {x : 𝒳 | r < L M x} ⊆ {x : 𝒳 | s < L M x} := fun _ hx ↦ lt_trans hsr hx
  exact le_trans (measure_mono h_sub) hs_mem

/-- For any `0 < ξ < δ`, the strict minimax quantile at `δ` is bounded above by the lower minimax
quantile at `δ - ξ`: `\mathfrak{M}(\delta) \le \mathfrak{M}_{-}(\delta - \xi)`. -/
theorem strictMinimaxQuantile_le_lowerMinimaxQuantile_sub
    (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) {δ ξ : ℝ} (hξ₀ : 0 < ξ) (hξδ : ξ < δ) :
    strictMinimaxQuantile P L δ ≤ lowerMinimaxQuantile P L (δ - ξ) := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨s, hs_mem, hsr⟩ := sInf_lt_iff.mp hr
  have h_ofReal : ENNReal.ofReal (δ - ξ) < ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have h_lt : (⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | s < L M x}) < ENNReal.ofReal δ :=
    lt_of_le_of_lt hs_mem h_ofReal
  obtain ⟨alg, halg⟩ := iInf_lt_iff.mp h_lt
  refine le_trans (strictMinimaxQuantile_le_iSup P L δ alg) (iSup_le fun M ↦ ?_)
  have hM : P M alg {x | s < L M x} ≤ ENNReal.ofReal δ :=
    le_trans (le_iSup (fun M' ↦ P M' alg {x | s < L M' x}) M) halg.le
  exact le_trans (lossQuantile_le_of_measure_le hM) hsr.le

/-- The strict minimax quantile and the lower minimax quantile coincide for all `δ ∈ (0, 1]`
outside a countable set. -/
theorem countable_strictMinimaxQuantile_ne_lowerMinimaxQuantile
    (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) :
    {δ ∈ Ioc (0 : ℝ) 1 | strictMinimaxQuantile P L δ ≠ lowerMinimaxQuantile P L δ}.Countable := by
  refine ((antitone_lowerMinimaxQuantile P L).countable_not_continuousAt).mono ?_
  rintro δ ⟨⟨hδ₀, _⟩, hne⟩ hcont
  have h_neBot : (𝓝[Ioo 0 δ] δ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hδ₀.ne]
    exact ⟨hδ₀.le, le_rfl⟩
  have h_tendsto :
      Tendsto (lowerMinimaxQuantile P L) (𝓝[Ioo 0 δ] δ) (𝓝 (lowerMinimaxQuantile P L δ)) :=
    hcont.continuousWithinAt
  have h_ev : ∀ᶠ y in 𝓝[Ioo 0 δ] δ, strictMinimaxQuantile P L δ ≤ lowerMinimaxQuantile P L y := by
    refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    have h_eq : y = δ - (δ - y) := by ring
    rw [h_eq]
    exact strictMinimaxQuantile_le_lowerMinimaxQuantile_sub P L (sub_pos.mpr hy.2)
      (sub_lt_self δ hy.1)
  have h_le : strictMinimaxQuantile P L δ ≤ lowerMinimaxQuantile P L δ :=
    ge_of_tendsto h_tendsto h_ev
  exact hne (le_antisymm h_le (lowerMinimaxQuantile_le_strictMinimaxQuantile P L δ))

/-- If `\inf_{\mathrm{ALG}} \sup_{M} P^{M,\mathrm{ALG}}(L(M, X) > r) > \delta`, then
`\mathfrak{M}_{-}(\delta) \ge r`. -/
theorem le_lowerMinimaxQuantile_of_lt_iInf_iSup
    {P : 𝓜 → 𝓓 → Measure 𝒳} {L : 𝓜 → 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞}
    (h : ENNReal.ofReal δ < ⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x}) :
    r ≤ lowerMinimaxQuantile P L δ := by
  refine le_sInf fun s hs ↦ ?_
  by_contra! hsr
  have h_mono :
      (⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x}) ≤
        ⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | s < L M x} := by
    refine iInf_mono fun alg ↦ iSup_mono fun M ↦ ?_
    have h_sub : {x : 𝒳 | r < L M x} ⊆ {x : 𝒳 | s < L M x} :=
      fun _ (hx : r < L M _) ↦ show s < L M _ from lt_trans hsr hx
    exact measure_mono h_sub
  exact h.not_ge (le_trans h_mono hs)

/-- If `\inf_{\mathrm{ALG}} \sup_{M} P^{M,\mathrm{ALG}}(L(M, X) > r) > \delta`, then
`\mathfrak{M}(\delta) \ge r`. -/
theorem le_strictMinimaxQuantile_of_lt_iInf_iSup
    {P : 𝓜 → 𝓓 → Measure 𝒳} {L : 𝓜 → 𝒳 → ℝ≥0∞} {δ : ℝ} {r : ℝ≥0∞}
    (h : ENNReal.ofReal δ < ⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x}) :
    r ≤ strictMinimaxQuantile P L δ :=
  le_trans (le_lowerMinimaxQuantile_of_lt_iInf_iSup h)
    (lowerMinimaxQuantile_le_strictMinimaxQuantile P L δ)

/-- Lower minimax quantile relation in ISDM:
1. For every `\delta \in (0, 1]` and `\xi \in (0, \delta)`,
   `\mathfrak{M}_{-}(\delta) \le \mathfrak{M}(\delta) \le \mathfrak{M}_{-}(\delta - \xi)`.
2. Consequently, `\mathfrak{M}(\delta) = \mathfrak{M}_{-}(\delta)` for all `\delta \in (0, 1]`
   outside a countable set.
3. If `\inf_{\mathrm{ALG}} \sup_{M} P^{M,\mathrm{ALG}}(L(M, X) > r) > \delta`,
   then `\mathfrak{M}(\delta) \ge \mathfrak{M}_{-}(\delta) \ge r`. -/
theorem lower_minimax_quantile_relation (P : 𝓜 → 𝓓 → Measure 𝒳) (L : 𝓜 → 𝒳 → ℝ≥0∞) :
    (∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ξ ∈ Ioo (0 : ℝ) δ,
      lowerMinimaxQuantile P L δ ≤ strictMinimaxQuantile P L δ ∧
        strictMinimaxQuantile P L δ ≤ lowerMinimaxQuantile P L (δ - ξ)) ∧
    {δ ∈ Ioc (0 : ℝ) 1 | strictMinimaxQuantile P L δ ≠ lowerMinimaxQuantile P L δ}.Countable ∧
    (∀ (δ : ℝ) (r : ℝ≥0∞),
      ENNReal.ofReal δ < (⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x}) →
        r ≤ lowerMinimaxQuantile P L δ ∧
          lowerMinimaxQuantile P L δ ≤ strictMinimaxQuantile P L δ) :=
  ⟨fun δ _ _ hξ ↦
    ⟨lowerMinimaxQuantile_le_strictMinimaxQuantile P L δ,
      strictMinimaxQuantile_le_lowerMinimaxQuantile_sub P L hξ.1 hξ.2⟩,
    countable_strictMinimaxQuantile_ne_lowerMinimaxQuantile P L,
    fun δ _ hr ↦
      ⟨le_lowerMinimaxQuantile_of_lt_iInf_iSup hr,
        lowerMinimaxQuantile_le_strictMinimaxQuantile P L δ⟩⟩

end Papers.arxiv_2606_23096
