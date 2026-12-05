module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Korpelevich
public import Papers.arxiv_2608_07336.ProblemFormulation

/-!
# Extragradient Convergence and Ergodic Rate Comparison (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of the primal and augmented-game extragradient
baselines in Section 2.1 and the convergence-rate comparison in Section 4.4 of Alberto Bemporad and
Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via
Quadratic Programming* (`arXiv:2608.07336v1`, `main.tex`,
lines 163–197 and 528–546).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- `lqExtragradientY`, `lqExtragradientStep`, `lqExtragradientSeq`, `lqExtragradientYSeq`,
  `lqErgodicExtragradientY`, `lqExtragradientSeq_mem`, `lqExtragradientYSeq_mem`,
  `lqErgodicExtragradientY_mem`.
- `exists_isVGNE_tendsto_lqExtragradientSeq`, `exists_isVGNE_tendsto_lqExtragradientSeq_of_lt_div`,
  `exists_isVGNE_tendsto_lqExtragradientSeq_of_isCompact`,
  `exists_isVGNE_isGNE_tendsto_lqExtragradientSeq`.
- `lqPrimalGap`, `lqMintyGap`, `lqPrimalGap_eq_zero_iff_isVGNE`, `lqMintyGap_le_lqPrimalGap`,
  `lqMintyGap_le_lqPrimalGap_of_isCompact`, `isAppGNE_of_lqPrimalGap_le`,
  `isAppGNE_of_lqPrimalGap_le_of_isCompact`.
- `lqMintyGap_ergodicExtragradient_le`, `lqMintyGap_ergodicExtragradient_le_of_le_div`,
  `isBigO_lqMintyGap_ergodicExtragradient`.
- `lqErgodicGapBound`, `lqPrimalGap_ergodicExtragradient_le_of_diam`,
  `lqPrimalGap_ergodicExtragradient_le`, `isBigO_lqPrimalGap_ergodicExtragradient`,
  `isAppGNE_ergodicExtragradient_of_diam`, `isAppGNE_ergodicExtragradient_lqErgodicGapBound`,
  `exists_const_ergodicExtragradient_isAppGNE`,
  `exists_nonPotential_compactBox_ergodicExtragradient_rates`.
- `augExtragradientExtrap`, `augExtragradientStep`, `augExtragradientSeq`,
  `augExtragradientExtrapSeq`, `augExtragradientExtrap_packPrimalDual`,
  `augExtragradientStep_packPrimalDual`, `exists_isJointKKT_tendsto_augExtragradientSeq`,
  `exists_isJointKKT_tendsto_augExtragradientSeq_of_lt_div`.
- `literalAugForwardHalf`, `literalAugForwardStep`, `literalAugForwardSeq`,
  `exists_literalAugForwardSeq_diverges`.

## Source correspondence

Anchored to `main.tex` (lines 163–197, 286–342, and 528–546):
- `\label{sec:extragradient}`,
  `\label{eq:extragradient_x}`: `lqExtragradientY`, `lqExtragradientY_eq_hilbertProjection`,
  `lqExtragradientStep`, `lqExtragradientStep_eq_hilbertProjection`, `lqExtragradientSeq`,
  `lqExtragradientYSeq`, `lqExtragradientSeq_mem`, `lqExtragradientYSeq_mem`,
  `exists_isVGNE_tendsto_lqExtragradientSeq`,
  `exists_isVGNE_tendsto_lqExtragradientSeq_of_lt_div`,
  `exists_isVGNE_tendsto_lqExtragradientSeq_of_isCompact`,
  `exists_isVGNE_isGNE_tendsto_lqExtragradientSeq`.
- `\label{eq:extragradient_aug}` (lines 180–197): `augExtragradientExtrap`,
  `augExtragradientStep`, `augExtragradientSeq`, `augExtragradientExtrapSeq`,
  `augExtragradientExtrap_mem`, `augExtragradientStep_mem`, `augExtragradientSeq_mem`,
  `augExtragradientExtrapSeq_mem`, `augExtragradientExtrap_packPrimalDual`,
  `augExtragradientStep_packPrimalDual`, `exists_isJointKKT_tendsto_augExtragradientSeq`,
  `exists_isJointKKT_tendsto_augExtragradientSeq_of_lt_div`, `literalAugForwardHalf`,
  `literalAugForwardStep`, `literalAugForwardStep_packPrimalDual`, `literalAugForwardSeq`,
  `exists_literalAugForwardSeq_diverges`.
- `\label{eq:Gap}` and Section 4.4 (lines 528–535): `lqPrimalGap`, `lqMintyGap`,
  `bddAbove_lqPrimalGap_of_isCompact`, `bddAbove_lqMintyGap_of_isCompact`,
  `lqPrimalGap_eq_zero_iff_isVGNE`, `lqMintyGap_le_lqPrimalGap`,
  `lqMintyGap_le_lqPrimalGap_of_isCompact`, `isAppGNE_of_lqPrimalGap_le`,
  `isAppGNE_of_lqPrimalGap_le_of_isCompact`.
- Section 4.4 ergodic rates and benchmark (lines 536–546): `lqErgodicExtragradientY`,
  `lqErgodicExtragradientY_eq_sum`, `lqErgodicExtragradientY_mem`,
  `lqMintyGap_ergodicExtragradient_le`, `lqMintyGap_ergodicExtragradient_le_of_le_div`,
  `isBigO_lqMintyGap_ergodicExtragradient`, `lqErgodicGapBound`,
  `lqPrimalGap_ergodicExtragradient_le_of_diam`, `lqPrimalGap_ergodicExtragradient_le`,
  `isBigO_lqPrimalGap_ergodicExtragradient`, `isAppGNE_ergodicExtragradient_of_diam`,
  `isAppGNE_ergodicExtragradient_lqErgodicGapBound`,
  `exists_const_ergodicExtragradient_isAppGNE`,
  `exists_nonPotential_compactBox_ergodicExtragradient_rates`.

## Formalization Notes

In `\label{eq:extragradient_aug}` (`main.tex`, lines 191–193),
equations (7d)–(7f) write $\bar{x}^k, \bar{\lambda}^k, \bar{\nu}^k$ in place of
$x^k, \lambda^k, \nu^k$ as the base point of the corrector update, turning one iteration of
(7a)–(7f) into two consecutive projected forward steps (`literalAugForwardStep`). On a 1-player
monotone equality-constrained LQ-GNEP with unit augmented Lipschitz constant
(`exists_literalAugForwardSeq_diverges`), `literalAugForwardSeq` satisfies
$\|z^k\|_2 = (1 + \beta^2)^k \to \infty$ for every $\beta > 0$ (in particular every
$0 < \beta < 1 / L_{\mathrm{aug}}$). Anchoring the corrector update at $(x^k, \lambda^k, \nu^k)$
while evaluating the augmented pseudogradient at $(\bar{x}^k, \bar{\lambda}^k, \bar{\nu}^k)$
(`augExtragradientStep_packPrimalDual`) preserves nonnegative-orthant clipping and converges to a
joint KKT point (`exists_isJointKKT_tendsto_augExtragradientSeq`).
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators Topology

namespace Papers.arxiv_2608_07336

open GameTheory

/-! ### 1. Extragradient Sequences and Korpelevich Convergence on `sharedConstraintSet` -/

section ExtragradientDefs
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {μ κ : Type*}
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
  (hne : (sharedConstraintSet A b E e).Nonempty)
  (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) (α : ℝ)

/-- Extrapolated half-step $y = P_{\mathcal{X}}(x - \alpha \phi(x))$ of the extragradient method on
`sharedConstraintSet A b E e` for `pseudogradient F f`. -/
noncomputable def lqExtragradientY (x : EuclideanSpace ℝ (Σ k, ν k)) :
    EuclideanSpace ℝ (Σ k, ν k) :=
  Optimization.extragradientMid (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x

/-- Definitional unfolding of `lqExtragradientY`. -/
theorem lqExtragradientY_def (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientY A b E e hne F f α x =
      Optimization.extragradientMid (sharedConstraintSet A b E e) hne
        (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
        (pseudogradient F f) α x := by rfl

/-- Metric-projection representation $y = P_{\mathcal{X}}(x - \alpha \phi(x))$ of
`lqExtragradientY`. -/
theorem lqExtragradientY_eq_hilbertProjection (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientY A b E e hne F f α x =
      hilbertProjection (sharedConstraintSet A b E e) hne
        (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
        (x - α • pseudogradient F f x) := by
  rw [lqExtragradientY_def, Optimization.extragradientMid_apply]

/-- Corrector full-step $x^+ = P_{\mathcal{X}}(x - \alpha \phi(y))$ of the extragradient method on
`sharedConstraintSet A b E e` for `pseudogradient F f`. -/
noncomputable def lqExtragradientStep (x : EuclideanSpace ℝ (Σ k, ν k)) :
    EuclideanSpace ℝ (Σ k, ν k) :=
  Optimization.extragradientStep (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x

/-- Definitional unfolding of `lqExtragradientStep`. -/
theorem lqExtragradientStep_def (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientStep A b E e hne F f α x =
      Optimization.extragradientStep (sharedConstraintSet A b E e) hne
        (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
        (pseudogradient F f) α x := by rfl

/-- Metric-projection representation $x^+ = P_{\mathcal{X}}(x - \alpha \phi(y))$ of
`lqExtragradientStep` in terms of `lqExtragradientY`. -/
theorem lqExtragradientStep_eq_hilbertProjection (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientStep A b E e hne F f α x =
      hilbertProjection (sharedConstraintSet A b E e) hne
        (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
        (x - α • pseudogradient F f (lqExtragradientY A b E e hne F f α x)) := by
  rw [lqExtragradientStep_def, Optimization.extragradientStep_apply, lqExtragradientY_def]

/-- Primal iterate sequence $x^0, x^1, \ldots$ generated by the extragradient method on
`sharedConstraintSet A b E e` for `pseudogradient F f`. -/
noncomputable def lqExtragradientSeq (x₀ : EuclideanSpace ℝ (Σ k, ν k)) :
    ℕ → EuclideanSpace ℝ (Σ k, ν k) :=
  Optimization.extragradientSeq (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x₀

/-- Definitional unfolding of `lqExtragradientSeq`. -/
theorem lqExtragradientSeq_def (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (k : ℕ) :
    lqExtragradientSeq A b E e hne F f α x₀ k =
      Optimization.extragradientSeq (sharedConstraintSet A b E e) hne
        (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
        (pseudogradient F f) α x₀ k := by rfl

@[simp, grind =]
theorem lqExtragradientSeq_zero (x₀ : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientSeq A b E e hne F f α x₀ 0 = x₀ := by
  rw [lqExtragradientSeq_def, Optimization.extragradientSeq_zero]

@[simp, grind =]
theorem lqExtragradientSeq_succ (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (k : ℕ) :
    lqExtragradientSeq A b E e hne F f α x₀ (k + 1) =
      lqExtragradientStep A b E e hne F f α (lqExtragradientSeq A b E e hne F f α x₀ k) := by
  rw [lqExtragradientSeq_def, Optimization.extragradientSeq_succ, lqExtragradientStep_def,
    lqExtragradientSeq_def]

/-- Extrapolated iterate sequence $y^k = P_{\mathcal{X}}(x^k - \alpha \phi(x^k))$ accompanying
`lqExtragradientSeq`. -/
noncomputable def lqExtragradientYSeq (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (k : ℕ) :
    EuclideanSpace ℝ (Σ k, ν k) :=
  Optimization.extragradientMidSeq (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x₀ k

/-- Definitional unfolding of `lqExtragradientYSeq`. -/
theorem lqExtragradientYSeq_def (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (k : ℕ) :
    lqExtragradientYSeq A b E e hne F f α x₀ k =
      Optimization.extragradientMidSeq (sharedConstraintSet A b E e) hne
        (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
        (pseudogradient F f) α x₀ k := by rfl

/-- Each extrapolated iterate `lqExtragradientYSeq` applies `lqExtragradientY` to the corresponding
primal iterate `lqExtragradientSeq`. -/
theorem lqExtragradientYSeq_eq_lqExtragradientY (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (k : ℕ) :
    lqExtragradientYSeq A b E e hne F f α x₀ k =
      lqExtragradientY A b E e hne F f α (lqExtragradientSeq A b E e hne F f α x₀ k) := by
  rw [lqExtragradientYSeq_def, Optimization.extragradientMidSeq_apply, lqExtragradientY_def,
    lqExtragradientSeq_def]

@[simp, grind =]
theorem lqExtragradientYSeq_zero (x₀ : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientYSeq A b E e hne F f α x₀ 0 = lqExtragradientY A b E e hne F f α x₀ := by
  rw [lqExtragradientYSeq_eq_lqExtragradientY, lqExtragradientSeq_zero]

@[simp, grind =]
theorem lqExtragradientYSeq_succ (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (k : ℕ) :
    lqExtragradientYSeq A b E e hne F f α x₀ (k + 1) =
      lqExtragradientY A b E e hne F f α
        (lqExtragradientStep A b E e hne F f α (lqExtragradientSeq A b E e hne F f α x₀ k)) := by
  rw [lqExtragradientYSeq_eq_lqExtragradientY, lqExtragradientSeq_succ]

/-- Ergodic average $\bar{y}^K = \frac{1}{K} \sum_{k=0}^{K-1} y^k$ of the extrapolated iterates
`lqExtragradientYSeq` over horizon `K`. -/
noncomputable def lqErgodicExtragradientY (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (K : ℕ) :
    EuclideanSpace ℝ (Σ k, ν k) :=
  ergodicExtragradient (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x₀ K

/-- Definitional unfolding of `lqErgodicExtragradientY`. -/
theorem lqErgodicExtragradientY_def (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (K : ℕ) :
    lqErgodicExtragradientY A b E e hne F f α x₀ K =
      ergodicExtragradient (sharedConstraintSet A b E e) hne
        (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
        (pseudogradient F f) α x₀ K := by rfl

/-- Explicit Cesàro-sum formula $\bar{y}^K = K^{-1} \sum_{k=0}^{K-1} y^k$ for
`lqErgodicExtragradientY`. -/
theorem lqErgodicExtragradientY_eq_sum (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (K : ℕ) :
    lqErgodicExtragradientY A b E e hne F f α x₀ K =
      (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, lqExtragradientYSeq A b E e hne F f α x₀ k := by
  rw [lqErgodicExtragradientY_def, ergodicExtragradient_def]; rfl

@[simp, grind =]
theorem lqErgodicExtragradientY_zero (x₀ : EuclideanSpace ℝ (Σ k, ν k)) :
    lqErgodicExtragradientY A b E e hne F f α x₀ 0 = 0 := by
  simp [lqErgodicExtragradientY_eq_sum]

@[simp, grind =]
theorem lqErgodicExtragradientY_one (x₀ : EuclideanSpace ℝ (Σ k, ν k)) :
    lqErgodicExtragradientY A b E e hne F f α x₀ 1 = lqExtragradientY A b E e hne F f α x₀ := by
  simp [lqErgodicExtragradientY_eq_sum]

/-- Every extrapolated half-step `lqExtragradientY` belongs to `sharedConstraintSet A b E e`. -/
theorem lqExtragradientY_mem (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientY A b E e hne F f α x ∈ sharedConstraintSet A b E e :=
  Optimization.extragradientMid_mem (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x

/-- Every corrector full-step `lqExtragradientStep` belongs to `sharedConstraintSet A b E e`. -/
theorem lqExtragradientStep_mem (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqExtragradientStep A b E e hne F f α x ∈ sharedConstraintSet A b E e :=
  Optimization.extragradientStep_mem (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x

/-- Every extrapolated iterate `lqExtragradientYSeq` belongs to `sharedConstraintSet A b E e`. -/
theorem lqExtragradientYSeq_mem (x₀ : EuclideanSpace ℝ (Σ k, ν k)) (k : ℕ) :
    lqExtragradientYSeq A b E e hne F f α x₀ k ∈ sharedConstraintSet A b E e :=
  Optimization.extragradientMidSeq_mem (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x₀ k

/-- For every horizon `1 ≤ K`, the ergodic average `lqErgodicExtragradientY` belongs to
`sharedConstraintSet A b E e`. -/
theorem lqErgodicExtragradientY_mem (x₀ : EuclideanSpace ℝ (Σ k, ν k)) {K : ℕ} (hK : 1 ≤ K) :
    lqErgodicExtragradientY A b E e hne F f α x₀ K ∈ sharedConstraintSet A b E e :=
  ergodicExtragradient_mem (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α x₀ hK

end ExtragradientDefs

section ExtragradientConvergence
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {μ κ : Type*}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Whenever `x₀ ∈ sharedConstraintSet A b E e`, every primal iterate `lqExtragradientSeq` belongs
to `sharedConstraintSet A b E e`. -/
theorem lqExtragradientSeq_mem (hne : (sharedConstraintSet A b E e).Nonempty)
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) (α : ℝ)
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e) (k : ℕ) :
    lqExtragradientSeq A b E e hne F f α x₀ k ∈ sharedConstraintSet A b E e :=
  Optimization.extragradientSeq_mem (sharedConstraintSet A b E e) hne
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
    (pseudogradient F f) α hx₀ k

private lemma exists_isVGNE_of_isCompact_aux
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (hne : (sharedConstraintSet A b E e).Nonempty)
    (hK : IsCompact (sharedConstraintSet A b E e)) :
    ∃ xStar, IsVGNE F f A b E e xStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isVariationalInequalitySol_of_compact_convex hne hK
    (convex_sharedConstraintSet A b E e) (continuous_pseudogradient F f).continuousOn
  exact ⟨xStar, by rwa [isVGNE_def]⟩

/-- **Korpelevich last-iterate convergence for monotone LQ-GNEPs**: if `IsMonotonePseudograd F f`
holds, `x₀ ∈ sharedConstraintSet A b E e`, `0 < α`, `α * Matrix.spectralNorm F < 1`, and at least
one v-GNE exists, then both `lqExtragradientSeq` and `lqExtragradientYSeq` converge to a common
v-GNE `xLim`. -/
theorem exists_isVGNE_tendsto_lqExtragradientSeq [DecidableEq (Σ k, ν k)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) {x₀ : EuclideanSpace ℝ (Σ k, ν k)}
    (hx₀ : x₀ ∈ sharedConstraintSet A b E e) {α : ℝ} (hα : 0 < α)
    (hαL : α * Matrix.spectralNorm F < 1) (hSol : ∃ xStar, IsVGNE F f A b E e xStar) :
    ∃ xLim, IsVGNE F f A b E e xLim ∧
      Filter.Tendsto (lqExtragradientSeq A b E e ⟨x₀, hx₀⟩ F f α x₀) Filter.atTop (𝓝 xLim) ∧
      Filter.Tendsto (lqExtragradientYSeq A b E e ⟨x₀, hx₀⟩ F f α x₀) Filter.atTop (𝓝 xLim) := by
  have hSol_vi : ∃ xStar,
      IsVariationalInequalitySol (sharedConstraintSet A b E e) (pseudogradient F f) xStar := by
    rcases hSol with ⟨xStar, hxStar⟩
    exact ⟨xStar, by rwa [← isVGNE_def]⟩
  obtain ⟨xLim, hxLim, hx_tendsto, hy_tendsto⟩ :=
    Optimization.exists_tendsto_extragradientSeq ⟨x₀, hx₀⟩
      (isClosed_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e)
      hα (Matrix.spectralNorm_nonneg F) hαL (hmon.isMonotoneOperatorOn _)
      (fun u _ v _ ↦ lipschitzWith_pseudogradient F f u v) hx₀ hSol_vi
  exact ⟨xLim, by rwa [isVGNE_def], hx_tendsto, hy_tendsto⟩

/-- Ratio-form Korpelevich convergence under `0 < Matrix.spectralNorm F` and
`α < 1 / Matrix.spectralNorm F` ($\alpha < 1 / L$ with $L = \|F\|_2$). -/
theorem exists_isVGNE_tendsto_lqExtragradientSeq_of_lt_div [DecidableEq (Σ k, ν k)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) {x₀ : EuclideanSpace ℝ (Σ k, ν k)}
    (hx₀ : x₀ ∈ sharedConstraintSet A b E e) (hF : 0 < Matrix.spectralNorm F)
    {α : ℝ} (hα : 0 < α) (hα_lt : α < 1 / Matrix.spectralNorm F)
    (hSol : ∃ xStar, IsVGNE F f A b E e xStar) :
    ∃ xLim, IsVGNE F f A b E e xLim ∧
      Filter.Tendsto (lqExtragradientSeq A b E e ⟨x₀, hx₀⟩ F f α x₀) Filter.atTop (𝓝 xLim) ∧
      Filter.Tendsto (lqExtragradientYSeq A b E e ⟨x₀, hx₀⟩ F f α x₀) Filter.atTop (𝓝 xLim) :=
  exists_isVGNE_tendsto_lqExtragradientSeq hmon hx₀ hα ((lt_div_iff₀ hF).mp hα_lt) hSol

/-- Compact-domain Korpelevich convergence: when `sharedConstraintSet A b E e` is compact, a v-GNE
exists automatically from `x₀ ∈ sharedConstraintSet A b E e` and both extragradient sequences
converge to a common v-GNE whenever `0 < α` and `α * Matrix.spectralNorm F < 1`. -/
theorem exists_isVGNE_tendsto_lqExtragradientSeq_of_isCompact [DecidableEq (Σ k, ν k)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e) {α : ℝ}
    (hα : 0 < α) (hαL : α * Matrix.spectralNorm F < 1) :
    ∃ xLim, IsVGNE F f A b E e xLim ∧
      Filter.Tendsto (lqExtragradientSeq A b E e ⟨x₀, hx₀⟩ F f α x₀) Filter.atTop (𝓝 xLim) ∧
      Filter.Tendsto (lqExtragradientYSeq A b E e ⟨x₀, hx₀⟩ F f α x₀) Filter.atTop (𝓝 xLim) :=
  exists_isVGNE_tendsto_lqExtragradientSeq hmon hx₀ hα hαL
    (exists_isVGNE_of_isCompact_aux F f ⟨x₀, hx₀⟩ hK)

/-- Assembled-game Korpelevich convergence: under symmetric player Hessians `hQ` and monotone
assembled pseudogradient, the common limit `xLim` of `lqExtragradientSeq` and
`lqExtragradientYSeq` satisfies both `IsVGNE` and `IsGNE`. -/
theorem exists_isVGNE_isGNE_tendsto_lqExtragradientSeq [DecidableEq (Σ k, ν k)]
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e) {α : ℝ}
    (hα : 0 < α) (hαL : α * Matrix.spectralNorm (pseudogradMat Q) < 1)
    (hSol : ∃ xStar, IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e xStar) :
    ∃ xLim, IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e xLim ∧
      IsGNE Q c A b E e xLim ∧
      Filter.Tendsto
        (lqExtragradientSeq A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀)
        Filter.atTop (𝓝 xLim) ∧
      Filter.Tendsto
        (lqExtragradientYSeq A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀)
        Filter.atTop (𝓝 xLim) := by
  obtain ⟨xLim, hvgne, hx_lim, hy_lim⟩ :=
    exists_isVGNE_tendsto_lqExtragradientSeq hmon hx₀ hα hαL hSol
  exact ⟨xLim, hvgne, hvgne.isGNE hQ hmon, hx_lim, hy_lim⟩

end ExtragradientConvergence

/-! ### 2. Primal & Restricted Minty Gaps and $\varepsilon$-appGNE Certification -/

section PrimalAndMintyGaps
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {μ κ : Type*}

/-- Primal (Stampacchia) gap $\mathrm{Gap}(x) = \sup_{z \in \mathcal{X}} \phi(x)^\top (x - z)$ of
an LQ-GNEP over `sharedConstraintSet A b E e` for `pseudogradient F f`. -/
noncomputable def lqPrimalGap (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) : ℝ :=
  stampacchiaGap (sharedConstraintSet A b E e) (pseudogradient F f) x

/-- Definitional unfolding of `lqPrimalGap`. -/
theorem lqPrimalGap_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqPrimalGap F f A b E e x =
      stampacchiaGap (sharedConstraintSet A b E e) (pseudogradient F f) x := by rfl

/-- Restricted Minty gap $m(x) = \sup_{z \in \mathcal{X}} \phi(z)^\top (x - z)$ of an LQ-GNEP over
`sharedConstraintSet A b E e` for `pseudogradient F f`. -/
noncomputable def lqMintyGap (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) : ℝ :=
  mintyGap (sharedConstraintSet A b E e) (pseudogradient F f) x

/-- Definitional unfolding of `lqMintyGap`. -/
theorem lqMintyGap_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqMintyGap F f A b E e x =
      mintyGap (sharedConstraintSet A b E e) (pseudogradient F f) x := by rfl

section GapProperties
variable {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- When `sharedConstraintSet A b E e` is compact, the primal gap integrand is bounded above. -/
theorem bddAbove_lqPrimalGap_of_isCompact (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (hK : IsCompact (sharedConstraintSet A b E e))
    (x : EuclideanSpace ℝ (Σ k, ν k)) :
    BddAbove ((fun z ↦ inner ℝ (pseudogradient F f x) (x - z)) '' sharedConstraintSet A b E e) :=
  bddAbove_stampacchiaGap_of_isCompact hK (pseudogradient F f) x

/-- When `sharedConstraintSet A b E e` is compact, the restricted Minty gap integrand is bounded
above by continuity of `pseudogradient F f`. -/
theorem bddAbove_lqMintyGap_of_isCompact (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (hK : IsCompact (sharedConstraintSet A b E e))
    (x : EuclideanSpace ℝ (Σ k, ν k)) :
    BddAbove ((fun z ↦ inner ℝ (pseudogradient F f z) (x - z)) '' sharedConstraintSet A b E e) :=
  bddAbove_mintyGap_of_isCompact hK (continuous_pseudogradient F f).continuousOn x

/-- Nonnegativity of `lqPrimalGap` at any feasible `x ∈ sharedConstraintSet A b E e` under
`BddAbove`. -/
theorem lqPrimalGap_nonneg {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {x : EuclideanSpace ℝ (Σ k, ν k)} (hx : x ∈ sharedConstraintSet A b E e)
    (hbdd : BddAbove
      ((fun z ↦ inner ℝ (pseudogradient F f x) (x - z)) '' sharedConstraintSet A b E e)) :
    0 ≤ lqPrimalGap F f A b E e x :=
  stampacchiaGap_nonneg hx hbdd

/-- Nonnegativity of `lqMintyGap` at any feasible `x ∈ sharedConstraintSet A b E e` under
`BddAbove`. -/
theorem lqMintyGap_nonneg {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {x : EuclideanSpace ℝ (Σ k, ν k)} (hx : x ∈ sharedConstraintSet A b E e)
    (hbdd : BddAbove
      ((fun z ↦ inner ℝ (pseudogradient F f z) (x - z)) '' sharedConstraintSet A b E e)) :
    0 ≤ lqMintyGap F f A b E e x :=
  mintyGap_nonneg hx hbdd

/-- A feasible profile `x ∈ sharedConstraintSet A b E e` with bounded-above primal gap integrand has
`lqPrimalGap F f A b E e x = 0` if and only if `IsVGNE F f A b E e x`. -/
theorem lqPrimalGap_eq_zero_iff_isVGNE {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {x : EuclideanSpace ℝ (Σ k, ν k)} (hx : x ∈ sharedConstraintSet A b E e)
    (hbdd : BddAbove
      ((fun z ↦ inner ℝ (pseudogradient F f x) (x - z)) '' sharedConstraintSet A b E e)) :
    lqPrimalGap F f A b E e x = 0 ↔ IsVGNE F f A b E e x := by
  rw [lqPrimalGap_def, isVGNE_def, stampacchiaGap_eq_zero_iff_isVariationalInequalitySol hx hbdd]

/-- Monotonicity ordering $m(x) \le \mathrm{Gap}(x)$: under `IsMonotonePseudograd F f` and
`BddAbove`, the restricted Minty gap is bounded above by the primal gap at every feasible point. -/
theorem lqMintyGap_le_lqPrimalGap {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) {x : EuclideanSpace ℝ (Σ k, ν k)}
    (hx : x ∈ sharedConstraintSet A b E e)
    (hbdd : BddAbove
      ((fun z ↦ inner ℝ (pseudogradient F f x) (x - z)) '' sharedConstraintSet A b E e)) :
    lqMintyGap F f A b E e x ≤ lqPrimalGap F f A b E e x :=
  mintyGap_le_stampacchiaGap (hmon.isMonotoneOperatorOn _) hx hbdd

/-- Compact-domain ordering $m(x) \le \mathrm{Gap}(x)$ without an explicit `BddAbove` assumption. -/
theorem lqMintyGap_le_lqPrimalGap_of_isCompact
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) (hK : IsCompact (sharedConstraintSet A b E e))
    {x : EuclideanSpace ℝ (Σ k, ν k)} (hx : x ∈ sharedConstraintSet A b E e) :
    lqMintyGap F f A b E e x ≤ lqPrimalGap F f A b E e x :=
  lqMintyGap_le_lqPrimalGap hmon hx (bddAbove_lqPrimalGap_of_isCompact F f hK x)

/-- Primal-gap certification of an `ε`-appGNE: if `x ∈ sharedConstraintSet A b E e` has
bounded-above primal gap integrand and
`lqPrimalGap (pseudogradMat Q) (pseudogradVec c) A b E e x ≤ ε`, then `IsAppGNE Q c A b E e ε x`
holds under symmetric player Hessians and monotone pseudogradient. -/
theorem isAppGNE_of_lqPrimalGap_le {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {x : EuclideanSpace ℝ (Σ k, ν k)} (hx : x ∈ sharedConstraintSet A b E e)
    (hbdd : BddAbove
      ((fun z ↦ inner ℝ (pseudogradient (pseudogradMat Q) (pseudogradVec c) x) (x - z)) ''
        sharedConstraintSet A b E e))
    {ε : ℝ} (hgap : lqPrimalGap (pseudogradMat Q) (pseudogradVec c) A b E e x ≤ ε) :
    IsAppGNE Q c A b E e ε x :=
  isAppGNE_of_forall_inner_pseudogradient_le hQ hmon hx fun _ hz ↦
    (inner_le_stampacchiaGap hbdd hz).trans hgap

/-- Compact-domain primal-gap certification of an `ε`-appGNE without an explicit `BddAbove`
hypothesis. -/
theorem isAppGNE_of_lqPrimalGap_le_of_isCompact {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hK : IsCompact (sharedConstraintSet A b E e))
    {x : EuclideanSpace ℝ (Σ k, ν k)} (hx : x ∈ sharedConstraintSet A b E e)
    {ε : ℝ} (hgap : lqPrimalGap (pseudogradMat Q) (pseudogradVec c) A b E e x ≤ ε) :
    IsAppGNE Q c A b E e ε x :=
  isAppGNE_of_lqPrimalGap_le hQ hmon hx
    (bddAbove_lqPrimalGap_of_isCompact (pseudogradMat Q) (pseudogradVec c) hK x) hgap

end GapProperties
end PrimalAndMintyGaps

/-! ### 3. Nemirovski Ergodic $O(1/K)$ Minty-Gap and $O(1/\sqrt{K})$-appGNE Guarantees -/

section ErgodicConvergenceRates
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {μ κ : Type*}

private lemma mul_le_one_of_mul_sqrt_two_le_one {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (h : α * (Real.sqrt 2 * L) ≤ 1) : α * L ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL h1) hα).trans h

private lemma mul_sqrt_two_spectralNorm_le_one_of_imp [DecidableEq (Σ k, ν k)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {α : ℝ}
    (h : 0 < Matrix.spectralNorm F → α ≤ 1 / (Real.sqrt 2 * Matrix.spectralNorm F)) :
    α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1 := by
  rcases eq_or_lt_of_le (Matrix.spectralNorm_nonneg F) with h0 | hpos
  · rw [← h0, mul_zero, mul_zero]; exact zero_le_one
  · exact (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hpos)).mp (h hpos)

/-- Explicit diameter-based suboptimality bound
$\varepsilon_{\mathrm{EG}}(K) = (\sqrt{2 \|F\|_2 / \alpha}\, D^2 + D^2 / (2 \alpha)) / \sqrt{K}$,
where $D = \mathrm{diam}(\mathcal{X})$, for `lqErgodicExtragradientY` at horizon `K`. -/
noncomputable def lqErgodicGapBound [DecidableEq (Σ k, ν k)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (α : ℝ) (K : ℕ) : ℝ :=
  (Real.sqrt (2 * Matrix.spectralNorm F / α) * Metric.diam (sharedConstraintSet A b E e) ^ 2 +
    Metric.diam (sharedConstraintSet A b E e) ^ 2 / (2 * α)) / Real.sqrt (K : ℝ)

/-- Definitional unfolding of `lqErgodicGapBound`. -/
theorem lqErgodicGapBound_def [DecidableEq (Σ k, ν k)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (α : ℝ) (K : ℕ) :
    lqErgodicGapBound F A b E e α K =
      (Real.sqrt (2 * Matrix.spectralNorm F / α) * Metric.diam (sharedConstraintSet A b E e) ^ 2 +
        Metric.diam (sharedConstraintSet A b E e) ^ 2 / (2 * α)) / Real.sqrt (K : ℝ) := by rfl

/-- Nonnegativity of `lqErgodicGapBound` for any positive stepsize `0 < α`. -/
theorem lqErgodicGapBound_nonneg [DecidableEq (Σ k, ν k)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    {α : ℝ} (hα : 0 < α) (K : ℕ) :
    0 ≤ lqErgodicGapBound F A b E e α K := by
  rw [lqErgodicGapBound_def]; positivity

section AffineErgodicRates
variable [DecidableEq (Σ k, ν k)] {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- **Nemirovski ergodic $O(1/K)$ Minty-gap bound for monotone LQ-GNEPs**: on a compact shared
constraint set `sharedConstraintSet A b E e`, for `x₀ ∈ sharedConstraintSet A b E e`, `0 < α`,
`α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1`, and `1 ≤ K`, the ergodic extrapolated iterate
satisfies
$m(\bar{y}^K) \le \frac{1}{2 \alpha K} \sup_{z \in \mathcal{X}} \|x^0 - z\|^2$. -/
theorem lqMintyGap_ergodicExtragradient_le
    (hmon : IsMonotonePseudograd F f) (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α) (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1)
    {K : ℕ} (hK_pos : 1 ≤ K) :
    lqMintyGap F f A b E e (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K) ≤
      (1 / (2 * α * (K : ℝ))) * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' sharedConstraintSet A b E e) :=
  mintyGap_ergodicExtragradient_le_of_sqrt_two ⟨x₀, hx₀⟩
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e) hK
    (hmon.isMonotoneOperatorOn _) (Matrix.spectralNorm_nonneg F)
    (fun u _ v _ ↦ lipschitzWith_pseudogradient F f u v) hx₀ hα hα_sqrt hK_pos

/-- Guarded ratio-form Nemirovski ergodic Minty-gap bound under
`0 < Matrix.spectralNorm F → α ≤ 1 / (Real.sqrt 2 * Matrix.spectralNorm F)`
($\alpha \le 1 / (\sqrt{2} L)$). -/
theorem lqMintyGap_ergodicExtragradient_le_of_le_div
    (hmon : IsMonotonePseudograd F f) (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α)
    (hα_div : 0 < Matrix.spectralNorm F → α ≤ 1 / (Real.sqrt 2 * Matrix.spectralNorm F))
    {K : ℕ} (hK_pos : 1 ≤ K) :
    lqMintyGap F f A b E e (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K) ≤
      (1 / (2 * α * (K : ℝ))) * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' sharedConstraintSet A b E e) :=
  lqMintyGap_ergodicExtragradient_le hmon hK hx₀ hα
    (mul_sqrt_two_spectralNorm_le_one_of_imp hα_div) hK_pos

/-- Asymptotic $O(1/K)$ restricted Minty-gap decay $m(\bar{y}^K) = \mathcal{O}(1/K)$ of the ergodic
extragradient average on a compact shared constraint set. -/
theorem isBigO_lqMintyGap_ergodicExtragradient
    (hmon : IsMonotonePseudograd F f) (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α) (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun K : ℕ ↦ lqMintyGap F f A b E e
        (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K))
      (fun K : ℕ ↦ 1 / (K : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    ((1 / (2 * α)) * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' sharedConstraintSet A b E e))
    (Filter.eventually_atTop.mpr ⟨1, fun K hK_pos ↦ ?_⟩)
  have hy_mem := lqErgodicExtragradientY_mem A b E e ⟨x₀, hx₀⟩ F f α x₀ hK_pos
  have hnonneg := lqMintyGap_nonneg hy_mem (bddAbove_lqMintyGap_of_isCompact F f hK _)
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg K))]
  exact (lqMintyGap_ergodicExtragradient_le hmon hK hx₀ hα hα_sqrt hK_pos).trans_eq (by ring)

/-- Explicit finite-horizon $O(1/\sqrt{K})$ primal-gap bound for `lqErgodicExtragradientY` on any
`sharedConstraintSet A b E e` of Euclidean diameter at most `D`. -/
theorem lqPrimalGap_ergodicExtragradient_le_of_diam
    {D : ℝ} (hD : ∀ u ∈ sharedConstraintSet A b E e, ∀ v ∈ sharedConstraintSet A b E e,
      ‖u - v‖ ≤ D)
    (hmon : IsMonotonePseudograd F f) {x₀ : EuclideanSpace ℝ (Σ k, ν k)}
    (hx₀ : x₀ ∈ sharedConstraintSet A b E e) {α : ℝ} (hα : 0 < α)
    (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1) {K : ℕ} (hK_pos : 1 ≤ K) :
    lqPrimalGap F f A b E e (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K) ≤
      (Real.sqrt (2 * Matrix.spectralNorm F / α) * D ^ 2 + D ^ 2 / (2 * α)) /
        Real.sqrt (K : ℝ) := by
  have hαL := mul_le_one_of_mul_sqrt_two_le_one hα.le (Matrix.spectralNorm_nonneg F) hα_sqrt
  exact (stampacchiaGap_ergodicExtragradient_le_of_diam ⟨x₀, hx₀⟩
    (isComplete_sharedConstraintSet A b E e) (convex_sharedConstraintSet A b E e) hD
    (hmon.isMonotoneOperatorOn _) (Matrix.spectralNorm_nonneg F)
    (fun u _ v _ ↦ lipschitzWith_pseudogradient F f u v) hx₀ hα hαL hK_pos).trans_eq
    (mul_one_div _ _)

/-- Explicit finite-horizon primal-gap bound `lqErgodicGapBound` on a compact shared constraint
set `sharedConstraintSet A b E e`. -/
theorem lqPrimalGap_ergodicExtragradient_le
    (hmon : IsMonotonePseudograd F f) (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α) (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1)
    {K : ℕ} (hK_pos : 1 ≤ K) :
    lqPrimalGap F f A b E e (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K) ≤
      lqErgodicGapBound F A b E e α K := by
  have hD : ∀ u ∈ sharedConstraintSet A b E e, ∀ v ∈ sharedConstraintSet A b E e,
      ‖u - v‖ ≤ Metric.diam (sharedConstraintSet A b E e) := fun u hu v hv ↦ by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hK.isBounded hu hv
  exact lqPrimalGap_ergodicExtragradient_le_of_diam hD hmon hx₀ hα hα_sqrt hK_pos

/-- Asymptotic $O(1/\sqrt{K})$ primal-gap convergence rate of `lqErgodicExtragradientY` on any
compact shared constraint set. -/
theorem isBigO_lqPrimalGap_ergodicExtragradient
    (hmon : IsMonotonePseudograd F f) (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α) (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun K : ℕ ↦ lqPrimalGap F f A b E e
        (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K))
      (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) :=
  isBigO_stampacchiaGap_ergodicExtragradient ⟨x₀, hx₀⟩ (isComplete_sharedConstraintSet A b E e)
    (convex_sharedConstraintSet A b E e) hK (hmon.isMonotoneOperatorOn _)
    (Matrix.spectralNorm_nonneg F) (fun u _ v _ ↦ lipschitzWith_pseudogradient F f u v) hx₀ hα
    (mul_le_one_of_mul_sqrt_two_le_one hα.le (Matrix.spectralNorm_nonneg F) hα_sqrt)

end AffineErgodicRates

section AssembledErgodicAppGNE
variable [DecidableEq (Σ k, ν k)]
  {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Explicit finite-horizon $O(1/\sqrt{K})$-appGNE guarantee on any `sharedConstraintSet A b E e`
of Euclidean diameter at most `D`. -/
theorem isAppGNE_ergodicExtragradient_of_diam
    {D : ℝ} (hD : ∀ u ∈ sharedConstraintSet A b E e, ∀ v ∈ sharedConstraintSet A b E e,
      ‖u - v‖ ≤ D)
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α)
    (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat Q)) ≤ 1)
    {K : ℕ} (hK_pos : 1 ≤ K) :
    IsAppGNE Q c A b E e
      ((Real.sqrt (2 * Matrix.spectralNorm (pseudogradMat Q) / α) * D ^ 2 + D ^ 2 / (2 * α)) /
        Real.sqrt (K : ℝ))
      (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀ K) := by
  set yBar :=
    lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀ K
  have hy_mem : yBar ∈ sharedConstraintSet A b E e :=
    lqErgodicExtragradientY_mem A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀ hK_pos
  have hαL :=
    mul_le_one_of_mul_sqrt_two_le_one hα.le (Matrix.spectralNorm_nonneg (pseudogradMat Q)) hα_sqrt
  have hbdd_minty : BddAbove
      ((fun z ↦ inner ℝ (pseudogradient (pseudogradMat Q) (pseudogradVec c) z) (yBar - z)) ''
        sharedConstraintSet A b E e) := by
    refine ⟨D ^ 2 / (2 * α * (K : ℝ)), ?_⟩; rintro _ ⟨z, hz, rfl⟩
    exact (inner_ergodicExtragradient_le ⟨x₀, hx₀⟩ (isComplete_sharedConstraintSet A b E e)
      (convex_sharedConstraintSet A b E e) (hmon.isMonotoneOperatorOn _)
      (Matrix.spectralNorm_nonneg (pseudogradMat Q))
      (fun u _ v _ ↦ lipschitzWith_pseudogradient (pseudogradMat Q) (pseudogradVec c) u v)
      hx₀ hα hαL hK_pos hz).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD x₀ hx₀ z hz) 2)
        (by positivity))
  have hbdd_primal := bddAbove_stampacchiaGap_of_mintyGap (convex_sharedConstraintSet A b E e)
    hy_mem hD (Matrix.spectralNorm_nonneg (pseudogradMat Q))
    (fun u _ v _ ↦ lipschitzWith_pseudogradient (pseudogradMat Q) (pseudogradVec c) u v)
    hbdd_minty
  exact isAppGNE_of_lqPrimalGap_le hQ hmon hy_mem hbdd_primal
    (lqPrimalGap_ergodicExtragradient_le_of_diam hD hmon hx₀ hα hα_sqrt hK_pos)

/-- Explicit diameter-based suboptimality guarantee `lqErgodicGapBound` certifying that
`lqErgodicExtragradientY` is an $\varepsilon_{\mathrm{EG}}(K)$-appGNE at every horizon `1 ≤ K` on a
compact shared constraint set. -/
theorem isAppGNE_ergodicExtragradient_lqErgodicGapBound
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α)
    (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat Q)) ≤ 1)
    {K : ℕ} (hK_pos : 1 ≤ K) :
    IsAppGNE Q c A b E e (lqErgodicGapBound (pseudogradMat Q) A b E e α K)
      (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀ K) :=
  isAppGNE_of_lqPrimalGap_le_of_isCompact hQ hmon hK
    (lqErgodicExtragradientY_mem A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀
      hK_pos)
    (lqPrimalGap_ergodicExtragradient_le hmon hK hx₀ hα hα_sqrt hK_pos)

/-- **Ergodic $O(1/\sqrt{K})$-appGNE theorem for monotone LQ-GNEPs**: under symmetric player
Hessians `hQ`, monotone assembled pseudogradient, compact `sharedConstraintSet A b E e`, feasible
initial iterate `x₀`, and stepsize `0 < α` with
`α * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat Q)) ≤ 1`, there exists a constant `C ≥ 0`
such that for every `K ≥ 1`, the ergodic extragradient average $\bar{y}^K$ is a
$(C / \sqrt{K})$-appGNE. -/
theorem exists_const_ergodicExtragradient_isAppGNE
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    {α : ℝ} (hα : 0 < α)
    (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat Q)) ≤ 1) :
    ∃ C ≥ 0, ∀ K ≥ (1 : ℕ),
      IsAppGNE Q c A b E e (C / Real.sqrt (K : ℝ))
        (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) α x₀ K) := by
  refine ⟨Real.sqrt (2 * Matrix.spectralNorm (pseudogradMat Q) / α) *
      Metric.diam (sharedConstraintSet A b E e) ^ 2 +
      Metric.diam (sharedConstraintSet A b E e) ^ 2 / (2 * α), by positivity, fun K hK_pos ↦ ?_⟩
  exact isAppGNE_ergodicExtragradient_lqErgodicGapBound hQ hmon hK hx₀ hα hα_sqrt hK_pos

end AssembledErgodicAppGNE
end ErgodicConvergenceRates

/-! ### 4. Concrete Non-Potential Two-Player Compact-Box Benchmark -/

section NonPotentialCompactBoxBenchmark

private def boxIdx0 : Σ _ : Fin 2, Fin 1 := ⟨0, 0⟩
private def boxIdx1 : Σ _ : Fin 2, Fin 1 := ⟨1, 0⟩

private def boxQ : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ
  | 0 => Matrix.of fun p q ↦ if p.1 = q.1 then 0 else -1
  | 1 => Matrix.of fun p q ↦ if p.1 = q.1 then 0 else 1

private def boxC : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ := fun _ _ ↦ 0

private def boxA :
    Matrix ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) (Σ _ : Fin 2, Fin 1) ℝ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl p => if col = p then 1 else 0
    | Sum.inr p => if col = p then -1 else 0

private def boxB : (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1) → ℝ := fun _ ↦ 1

private def boxE : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun r _ ↦ Fin.elim0 r

private lemma sum_sigma_box (g : (Σ _ : Fin 2, Fin 1) → ℝ) :
    (∑ p : Σ _ : Fin 2, Fin 1, g p) = g boxIdx0 + g boxIdx1 := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]; rfl

private lemma norm_sq_box (x : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) :
    ‖x‖ ^ 2 = x.ofLp boxIdx0 ^ 2 + x.ofLp boxIdx1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_sigma_box]; simp [Real.norm_eq_abs, sq_abs]

private lemma boxA_mulVec_inl (x : (Σ _ : Fin 2, Fin 1) → ℝ) (p : Σ _ : Fin 2, Fin 1) :
    (boxA *ᵥ x) (Sum.inl p) = x p := by
  classical simp [boxA, mulVec, dotProduct, ite_mul, one_mul, zero_mul]

private lemma boxA_mulVec_inr (x : (Σ _ : Fin 2, Fin 1) → ℝ) (p : Σ _ : Fin 2, Fin 1) :
    (boxA *ᵥ x) (Sum.inr p) = -x p := by
  classical simp [boxA, mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul]

private lemma isCompact_sharedConstraintSet_box :
    IsCompact (sharedConstraintSet boxA boxB boxE Fin.elim0) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) 2).of_isClosed_subset
    (isClosed_sharedConstraintSet boxA boxB boxE Fin.elim0) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hA := (mem_sharedConstraintSet_iff.mp hx).1
  have h0_hi : x.ofLp boxIdx0 ≤ 1 := by simpa [boxA_mulVec_inl, boxB] using hA (Sum.inl boxIdx0)
  have h0_lo : -1 ≤ x.ofLp boxIdx0 := by
    have h := hA (Sum.inr boxIdx0); rw [boxA_mulVec_inr, boxB] at h; linarith
  have h1_hi : x.ofLp boxIdx1 ≤ 1 := by simpa [boxA_mulVec_inl, boxB] using hA (Sum.inl boxIdx1)
  have h1_lo : -1 ≤ x.ofLp boxIdx1 := by
    have h := hA (Sum.inr boxIdx1); rw [boxA_mulVec_inr, boxB] at h; linarith
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_box]
    nlinarith [sq_abs (x.ofLp boxIdx0), sq_abs (x.ofLp boxIdx1),
      abs_le.mpr ⟨h0_lo, h0_hi⟩, abs_le.mpr ⟨h1_lo, h1_hi⟩]
  nlinarith [norm_nonneg x]

private lemma spectralNorm_pseudogradMat_boxQ : Matrix.spectralNorm (pseudogradMat boxQ) = 1 := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have hiso : ∀ x : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1),
      ‖(WithLp.toLp 2 (pseudogradMat boxQ *ᵥ x.ofLp) :
        EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_box, norm_sq_box]
    simp only [mulVec, dotProduct, sum_sigma_box, pseudogradMat_apply, boxIdx0, boxIdx1, boxQ,
      Matrix.of_apply, h10, h01, ↓reduceIte]
    ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; exact (hiso x).le
  · let e₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 1 else 0
    have he₀_norm : ‖e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_box]; simp [e₀, boxIdx0, boxIdx1, h10]
    have hle :
        ‖(WithLp.toLp 2 (pseudogradMat boxQ *ᵥ e₀.ofLp) :
          EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ ≤
          Matrix.spectralNorm (pseudogradMat boxQ) * ‖e₀‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm (pseudogradMat boxQ) e₀
    rw [hiso e₀, he₀_norm, mul_one] at hle; exact hle

/-- Concrete non-potential two-player compact-box bilinear LQ-GNEP on $[-1, 1]^2$ with player costs
$J_0(x_0, x_1) = -x_0 x_1$ and $J_1(x_0, x_1) = x_0 x_1$, skew-symmetric pseudogradient matrix of
unit spectral norm, merely monotone pseudogradient (`Matrix.symPart = 0`), non-equilibrium initial
point $x^0 = (1, 0)$ with positive initial Minty gap, and verified stepsize $\alpha = 1 / 2$
simultaneously realizing Nemirovski's $O(1/K)$ Minty-gap bound, the $O(1/\sqrt{K})$-appGNE
guarantee, and Korpelevich last-iterate convergence. -/
theorem exists_nonPotential_compactBox_ergodicExtragradient_rates :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ)
      (A : Matrix ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) (Σ _ : Fin 2, Fin 1) ℝ)
      (b : (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1) → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (x₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) (hx₀ : x₀ ∈ sharedConstraintSet A b E e),
      (∀ i, (Q i).IsSymm) ∧
      pseudogradMat Q ≠ Matrix.symPart (pseudogradMat Q) ∧
      Matrix.symPart (pseudogradMat Q) = 0 ∧
      IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c) ∧
      IsCompact (sharedConstraintSet A b E e) ∧
      Matrix.spectralNorm (pseudogradMat Q) = 1 ∧
      (1 / 2 : ℝ) * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat Q)) ≤ 1 ∧
      1 ≤ lqMintyGap (pseudogradMat Q) (pseudogradVec c) A b E e x₀ ∧
      (∀ K ≥ (1 : ℕ),
        lqMintyGap (pseudogradMat Q) (pseudogradVec c) A b E e
          (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c)
            (1 / 2) x₀ K) ≤
          (1 / (K : ℝ)) * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' sharedConstraintSet A b E e)) ∧
      (∃ C ≥ 0, ∀ K ≥ (1 : ℕ),
        IsAppGNE Q c A b E e (C / Real.sqrt (K : ℝ))
          (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c)
            (1 / 2) x₀ K)) ∧
      (∃ xLim, IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e xLim ∧
        IsGNE Q c A b E e xLim ∧
        Filter.Tendsto
          (lqExtragradientSeq A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) (1 / 2) x₀)
          Filter.atTop (𝓝 xLim) ∧
        Filter.Tendsto
          (lqExtragradientYSeq A b E e ⟨x₀, hx₀⟩ (pseudogradMat Q) (pseudogradVec c) (1 / 2) x₀)
          Filter.atTop (𝓝 xLim)) := by
  let x₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then 1 else 0
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hx₀ : x₀ ∈ sharedConstraintSet boxA boxB boxE Fin.elim0 := by
    rw [mem_sharedConstraintSet_iff]
    refine ⟨fun row ↦ ?_, funext fun r ↦ Fin.elim0 r⟩
    rcases row with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
      simp [boxA_mulVec_inl, boxA_mulVec_inr, boxB, x₀]
  have hQ : ∀ i, (boxQ i).IsSymm := fun i ↦ by fin_cases i <;> ext p q <;> simp [boxQ, eq_comm]
  have hsym0 : Matrix.symPart (pseudogradMat boxQ) = 0 := by
    ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [symPart_apply, pseudogradMat_apply, boxQ]
  have hnonpot : pseudogradMat boxQ ≠ Matrix.symPart (pseudogradMat boxQ) := fun heq ↦ by
    have h01 := congrFun (congrFun heq boxIdx0) boxIdx1
    norm_num [boxIdx0, boxIdx1, boxQ, pseudogradMat_apply, symPart_apply] at h01
  have hmon : IsMonotonePseudograd (pseudogradMat boxQ) (pseudogradVec boxC) := by
    rw [isMonotonePseudograd_iff_posSemidef_symPart, hsym0]
    exact Matrix.PosSemidef.zero
  have hK : IsCompact (sharedConstraintSet boxA boxB boxE Fin.elim0) :=
    isCompact_sharedConstraintSet_box
  have hα_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hα_sqrt :
      (1 / 2 : ℝ) * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat boxQ)) ≤ 1 := by
    rw [spectralNorm_pseudogradMat_boxQ, mul_one]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hα_lt : (1 / 2 : ℝ) * Matrix.spectralNorm (pseudogradMat boxQ) < 1 := by
    rw [spectralNorm_pseudogradMat_boxQ]; norm_num
  have hgap_init : 1 ≤ lqMintyGap (pseudogradMat boxQ) (pseudogradVec boxC)
      boxA boxB boxE Fin.elim0 x₀ := by
    let zTest : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 1 else -1
    have hz_mem : zTest ∈ sharedConstraintSet boxA boxB boxE Fin.elim0 := by
      rw [mem_sharedConstraintSet_iff]
      refine ⟨fun row ↦ ?_, funext fun r ↦ Fin.elim0 r⟩
      rcases row with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
        simp [boxA_mulVec_inl, boxA_mulVec_inr, boxB, zTest]
    have hval : inner ℝ (pseudogradient (pseudogradMat boxQ) (pseudogradVec boxC) zTest)
        (x₀ - zTest) = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [ofLp_pseudogradient, mulVec, dotProduct, sum_sigma_box, pseudogradMat_apply,
        pseudogradVec_apply, boxIdx0, boxIdx1, boxQ, boxC, x₀, zTest, h10]
    exact hval ▸ inner_le_mintyGap
      (bddAbove_lqMintyGap_of_isCompact (pseudogradMat boxQ) (pseudogradVec boxC) hK x₀) hz_mem
  have hminty_rate : ∀ K ≥ 1,
      lqMintyGap (pseudogradMat boxQ) (pseudogradVec boxC) boxA boxB boxE Fin.elim0
        (lqErgodicExtragradientY boxA boxB boxE Fin.elim0 ⟨x₀, hx₀⟩
          (pseudogradMat boxQ) (pseudogradVec boxC) (1 / 2) x₀ K) ≤
        (1 / (K : ℝ)) *
          sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' sharedConstraintSet boxA boxB boxE Fin.elim0) :=
    fun K hK_pos ↦ (lqMintyGap_ergodicExtragradient_le hmon hK hx₀ hα_pos hα_sqrt hK_pos).trans_eq
      (by ring)
  exact ⟨boxQ, boxC, boxA, boxB, boxE, Fin.elim0, x₀, hx₀, hQ, hnonpot, hsym0, hmon, hK,
    spectralNorm_pseudogradMat_boxQ, hα_sqrt, hgap_init, hminty_rate,
    exists_const_ergodicExtragradient_isAppGNE hQ hmon hK hx₀ hα_pos hα_sqrt,
    exists_isVGNE_isGNE_tendsto_lqExtragradientSeq hQ hmon hx₀ hα_pos hα_lt
      (exists_isVGNE_of_isCompact_aux _ _ ⟨x₀, hx₀⟩ hK)⟩

end NonPotentialCompactBoxBenchmark

/-! ### 5. Augmented-Game Extragradient Method (`EG-aug`) and Clipping Formulas -/

private lemma packPrimalDual_sub_smul {ι : Type*} {ν : ι → Type*} {μ κ : Type*}
    (x₁ x₂ : EuclideanSpace ℝ (Σ k, ν k)) (lam₁ lam₂ : μ → ℝ) (nu₁ nu₂ : κ → ℝ) (β : ℝ) :
    packPrimalDual x₁ lam₁ nu₁ - β • packPrimalDual x₂ lam₂ nu₂ =
      packPrimalDual (x₁ - β • x₂) (lam₁ - β • lam₂) (nu₁ - β • nu₂) := by
  ext (p | j | r) <;> simp

/-- The augmented primal-dual cone `augConstraintSet` is nonempty (containing `0`). -/
theorem augConstraintSet_nonempty {ι : Type*} {ν : ι → Type*} {μ κ : Type*} :
    (augConstraintSet (ν := ν) (μ := μ) (κ := κ)).Nonempty :=
  ⟨0, zero_mem_augConstraintSet⟩

section AugmentedExtragradientDefs
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]
  (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (β : ℝ)

/-- Extrapolated primal-dual half-step
$\bar{z} = P_{\mathcal{K}_{\mathrm{aug}}}(z - \beta \Phi_{\mathrm{aug}}(z))$ of `EG-aug`. -/
noncomputable def augExtragradientExtrap (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  Optimization.extragradientMid augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z
theorem augExtragradientExtrap_def (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augExtragradientExtrap F f A b E e β z =
      Optimization.extragradientMid augConstraintSet augConstraintSet_nonempty
        isComplete_augConstraintSet convex_augConstraintSet
        (augPseudogradient F f A b E e) β z := by rfl

/-- Corrector primal-dual full-step
$z^+ = P_{\mathcal{K}_{\mathrm{aug}}}(z - \beta \Phi_{\mathrm{aug}}(\bar{z}))$ anchored at `z`. -/
noncomputable def augExtragradientStep (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  Optimization.extragradientStep augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z
theorem augExtragradientStep_def (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augExtragradientStep F f A b E e β z =
      Optimization.extragradientStep augConstraintSet augConstraintSet_nonempty
        isComplete_augConstraintSet convex_augConstraintSet
        (augPseudogradient F f A b E e) β z := by rfl

/-- Primal-dual iterate sequence $z^0, z^1, \ldots$ of Korpelevich's `EG-aug` method. -/
noncomputable def augExtragradientSeq (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  Optimization.extragradientSeq augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z₀
theorem augExtragradientSeq_def (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    augExtragradientSeq F f A b E e β z₀ k =
      Optimization.extragradientSeq augConstraintSet augConstraintSet_nonempty
        isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z₀
        k := by rfl
@[simp, grind =] theorem augExtragradientSeq_zero (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augExtragradientSeq F f A b E e β z₀ 0 = z₀ := by
  rw [augExtragradientSeq_def, Optimization.extragradientSeq_zero]
@[simp, grind =] theorem augExtragradientSeq_succ (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    (k : ℕ) : augExtragradientSeq F f A b E e β z₀ (k + 1) =
      augExtragradientStep F f A b E e β (augExtragradientSeq F f A b E e β z₀ k) := by
  rw [augExtragradientSeq_def, Optimization.extragradientSeq_succ, augExtragradientStep_def,
    augExtragradientSeq_def]

/-- Extrapolated primal-dual iterate sequence $\bar{z}^k$ accompanying `augExtragradientSeq`. -/
noncomputable def augExtragradientExtrapSeq (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  Optimization.extragradientMidSeq augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z₀ k
theorem augExtragradientExtrapSeq_def (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    augExtragradientExtrapSeq F f A b E e β z₀ k =
      Optimization.extragradientMidSeq augConstraintSet augConstraintSet_nonempty
        isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z₀
        k := by rfl
@[simp, grind =] theorem augExtragradientExtrapSeq_zero
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augExtragradientExtrapSeq F f A b E e β z₀ 0 = augExtragradientExtrap F f A b E e β z₀ := by
  rw [augExtragradientExtrapSeq_def, Optimization.extragradientMidSeq_apply,
    Optimization.extragradientSeq_zero, augExtragradientExtrap_def]
@[simp, grind =] theorem augExtragradientExtrapSeq_succ
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    augExtragradientExtrapSeq F f A b E e β z₀ (k + 1) =
      augExtragradientExtrap F f A b E e β
        (augExtragradientStep F f A b E e β (augExtragradientSeq F f A b E e β z₀ k)) := by
  rw [augExtragradientExtrapSeq_def, Optimization.extragradientMidSeq_apply,
    Optimization.extragradientSeq_succ, augExtragradientExtrap_def, augExtragradientStep_def,
    augExtragradientSeq_def]

/-- Every extrapolated half-step `augExtragradientExtrap` belongs to `augConstraintSet`. -/
theorem augExtragradientExtrap_mem (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augExtragradientExtrap F f A b E e β z ∈ augConstraintSet :=
  Optimization.extragradientMid_mem augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z

/-- Every corrector full-step `augExtragradientStep` belongs to `augConstraintSet`. -/
theorem augExtragradientStep_mem (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augExtragradientStep F f A b E e β z ∈ augConstraintSet :=
  Optimization.extragradientStep_mem augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z

/-- Every extrapolated iterate `augExtragradientExtrapSeq` belongs to `augConstraintSet`. -/
theorem augExtragradientExtrapSeq_mem (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    augExtragradientExtrapSeq F f A b E e β z₀ k ∈ augConstraintSet :=
  Optimization.extragradientMidSeq_mem augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β z₀ k

/-- Explicit componentwise formula for `augExtragradientExtrap` on `packPrimalDual x lam nu`,
matching equations (7a)–(7c) of `\label{eq:extragradient_aug}` via `orthantClip`. -/
theorem augExtragradientExtrap_packPrimalDual
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    augExtragradientExtrap F f A b E e β (packPrimalDual x lam nu) =
      packPrimalDual (x - β • WithLp.toLp 2 (F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu))
        (orthantClip (lam - β • (b - A *ᵥ x.ofLp))) (nu - β • (e - E *ᵥ x.ofLp)) := by
  rw [augExtragradientExtrap_def, Optimization.extragradientMid_apply,
    augPseudogradient_packPrimalDual, packPrimalDual_sub_smul,
    hilbertProjection_augConstraintSet_packPrimalDual]

/-- Explicit componentwise formula for `augExtragradientStep` on `packPrimalDual x lam nu`,
anchoring the corrector step at `(x, lam, nu)` while evaluating `augPseudogradient` at
`(xBar, lamBar, nuBar)` via `orthantClip`. -/
theorem augExtragradientStep_packPrimalDual
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    let xBar :=
      (unpackPrimalDual (augExtragradientExtrap F f A b E e β (packPrimalDual x lam nu))).1
    let lamBar :=
      (unpackPrimalDual (augExtragradientExtrap F f A b E e β (packPrimalDual x lam nu))).2.1
    let nuBar :=
      (unpackPrimalDual (augExtragradientExtrap F f A b E e β (packPrimalDual x lam nu))).2.2
    augExtragradientStep F f A b E e β (packPrimalDual x lam nu) =
      packPrimalDual (x - β • WithLp.toLp 2 (F *ᵥ xBar.ofLp + f + Aᵀ *ᵥ lamBar + Eᵀ *ᵥ nuBar))
        (orthantClip (lam - β • (b - A *ᵥ xBar.ofLp))) (nu - β • (e - E *ᵥ xBar.ofLp)) := by
  dsimp only
  rw [augExtragradientStep_def, Optimization.extragradientStep_apply, augExtragradientExtrap_def,
    augPseudogradient_def, packPrimalDual_sub_smul,
    hilbertProjection_augConstraintSet_packPrimalDual]

end AugmentedExtragradientDefs

section AugmentedExtragradientConvergence
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]
  {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Whenever `z₀ ∈ augConstraintSet`, every iterate `augExtragradientSeq` belongs to
`augConstraintSet`. -/
theorem augExtragradientSeq_mem (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (β : ℝ)
    {z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)} (hz₀ : z₀ ∈ augConstraintSet) (k : ℕ) :
    augExtragradientSeq F f A b E e β z₀ k ∈ augConstraintSet :=
  Optimization.extragradientSeq_mem augConstraintSet augConstraintSet_nonempty
    isComplete_augConstraintSet convex_augConstraintSet (augPseudogradient F f A b E e) β hz₀ k

/-- **Korpelevich last-iterate convergence for the augmented game (`EG-aug`)**: under
`IsMonotonePseudograd F f`, `z₀ ∈ augConstraintSet`, `0 < β`,
`β * Matrix.spectralNorm (augPseudogradMat F A E) < 1`, and existence of a v-GNE, there exist
`(xLim, lamLim, nuLim)` satisfying `IsJointKKT` and `IsVGNE` to which both `augExtragradientSeq`
and `augExtragradientExtrapSeq` converge. -/
theorem exists_isJointKKT_tendsto_augExtragradientSeq [DecidableEq ((Σ k, ν k) ⊕ μ ⊕ κ)]
    (hmon : IsMonotonePseudograd F f)
    {z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)} (hz₀ : z₀ ∈ augConstraintSet) {β : ℝ} (hβ : 0 < β)
    (hβL : β * Matrix.spectralNorm (augPseudogradMat F A E) < 1)
    (hSol : ∃ xStar, IsVGNE F f A b E e xStar) :
    ∃ (xLim : EuclideanSpace ℝ (Σ k, ν k)) (lamLim : μ → ℝ) (nuLim : κ → ℝ),
      IsJointKKT F f A b E e xLim lamLim nuLim ∧ IsVGNE F f A b E e xLim ∧
      Filter.Tendsto (augExtragradientSeq F f A b E e β z₀) Filter.atTop
        (𝓝 (packPrimalDual xLim lamLim nuLim)) ∧
      Filter.Tendsto (augExtragradientExtrapSeq F f A b E e β z₀) Filter.atTop
        (𝓝 (packPrimalDual xLim lamLim nuLim)) := by
  obtain ⟨xStar, hxStar⟩ := hSol
  obtain ⟨lamStar, nuStar, hkktStar⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hxStar
  obtain ⟨zLim, hzLim, hz_tendsto, hw_tendsto⟩ :=
    Optimization.exists_tendsto_extragradientSeq
      ⟨0, zero_mem_augConstraintSet⟩ isClosed_augConstraintSet convex_augConstraintSet
      hβ (Matrix.spectralNorm_nonneg (augPseudogradMat F A E)) hβL
      (isMonotoneOperatorOn_augPseudogradient hmon A b E e augConstraintSet)
      (fun u _ v _ ↦ lipschitzWith_augPseudogradient F f A b E e u v) hz₀
      ⟨packPrimalDual xStar lamStar nuStar,
        (isVariationalInequalitySol_augConstraintSet_packPrimalDual_iff_isJointKKT
          F f A b E e xStar lamStar nuStar).mpr hkktStar⟩
  set xLim := (unpackPrimalDual zLim).1
  set lamLim := (unpackPrimalDual zLim).2.1
  set nuLim := (unpackPrimalDual zLim).2.2
  rw [← packPrimalDual_unpackPrimalDual zLim] at hzLim hz_tendsto hw_tendsto
  have hkktLim : IsJointKKT F f A b E e xLim lamLim nuLim :=
    (isVariationalInequalitySol_augConstraintSet_packPrimalDual_iff_isJointKKT
      F f A b E e xLim lamLim nuLim).mp hzLim
  exact ⟨xLim, lamLim, nuLim, hkktLim,
    (isVGNE_iff_exists_isJointKKT F f A b E e xLim).mpr ⟨lamLim, nuLim, hkktLim⟩,
    hz_tendsto, hw_tendsto⟩

/-- Guarded ratio-form Korpelevich convergence for `augExtragradientSeq` and
`augExtragradientExtrapSeq` under `0 < Matrix.spectralNorm (augPseudogradMat F A E)` and
`β < 1 / Matrix.spectralNorm (augPseudogradMat F A E)`. -/
theorem exists_isJointKKT_tendsto_augExtragradientSeq_of_lt_div [DecidableEq ((Σ k, ν k) ⊕ μ ⊕ κ)]
    (hmon : IsMonotonePseudograd F f)
    {z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)} (hz₀ : z₀ ∈ augConstraintSet)
    (hL : 0 < Matrix.spectralNorm (augPseudogradMat F A E)) {β : ℝ} (hβ : 0 < β)
    (hβ_lt : β < 1 / Matrix.spectralNorm (augPseudogradMat F A E))
    (hSol : ∃ xStar, IsVGNE F f A b E e xStar) :
    ∃ (xLim : EuclideanSpace ℝ (Σ k, ν k)) (lamLim : μ → ℝ) (nuLim : κ → ℝ),
      IsJointKKT F f A b E e xLim lamLim nuLim ∧ IsVGNE F f A b E e xLim ∧
      Filter.Tendsto (augExtragradientSeq F f A b E e β z₀) Filter.atTop
        (𝓝 (packPrimalDual xLim lamLim nuLim)) ∧
      Filter.Tendsto (augExtragradientExtrapSeq F f A b E e β z₀) Filter.atTop
        (𝓝 (packPrimalDual xLim lamLim nuLim)) :=
  exists_isJointKKT_tendsto_augExtragradientSeq hmon hz₀ hβ ((lt_div_iff₀ hL).mp hβ_lt) hSol

end AugmentedExtragradientConvergence

/-! ### 6. Literal Equations (7d)–(7f) and Divergence Counterexample -/

section LiteralAugForward
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]
  (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (β : ℝ)

/-- Single projected forward step on `augConstraintSet`, coinciding with
`augExtragradientExtrap`. -/
noncomputable def literalAugForwardHalf (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  augExtragradientExtrap F f A b E e β z
theorem literalAugForwardHalf_def (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    literalAugForwardHalf F f A b E e β z =
      augExtragradientExtrap F f A b E e β z := by rfl

/-- Literal full update of equations (7a)–(7f), applying two consecutive projected forward steps
by using $(\bar{x}^k, \bar{\lambda}^k, \bar{\nu}^k)$ as the base point of (7d)–(7f). -/
noncomputable def literalAugForwardStep (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  literalAugForwardHalf F f A b E e β (literalAugForwardHalf F f A b E e β z)
theorem literalAugForwardStep_def (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    literalAugForwardStep F f A b E e β z =
      literalAugForwardHalf F f A b E e β
        (literalAugForwardHalf F f A b E e β z) := by rfl

/-- Componentwise expansion of `literalAugForwardStep` on `packPrimalDual x lam nu`, matching the
literal equations (7d)–(7f) with base point `(xBar, lamBar, nuBar)`. -/
theorem literalAugForwardStep_packPrimalDual
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    let xBar :=
      (unpackPrimalDual (literalAugForwardHalf F f A b E e β (packPrimalDual x lam nu))).1
    let lamBar :=
      (unpackPrimalDual (literalAugForwardHalf F f A b E e β (packPrimalDual x lam nu))).2.1
    let nuBar :=
      (unpackPrimalDual (literalAugForwardHalf F f A b E e β (packPrimalDual x lam nu))).2.2
    literalAugForwardStep F f A b E e β (packPrimalDual x lam nu) =
      packPrimalDual (xBar - β • WithLp.toLp 2 (F *ᵥ xBar.ofLp + f + Aᵀ *ᵥ lamBar + Eᵀ *ᵥ nuBar))
        (orthantClip (lamBar - β • (b - A *ᵥ xBar.ofLp))) (nuBar - β • (e - E *ᵥ xBar.ofLp)) := by
  dsimp only
  rw [literalAugForwardStep_def, literalAugForwardHalf_def, literalAugForwardHalf_def]
  conv_lhs =>
    rw [← packPrimalDual_unpackPrimalDual
      (augExtragradientExtrap F f A b E e β (packPrimalDual x lam nu))]
  exact augExtragradientExtrap_packPrimalDual F f A b E e β _ _ _

/-- Primal-dual iterate sequence generated by repeating `literalAugForwardStep` from `z₀`. -/
noncomputable def literalAugForwardSeq (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)
  | 0 => z₀
  | k + 1 => literalAugForwardStep F f A b E e β (literalAugForwardSeq z₀ k)
theorem literalAugForwardSeq_def (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ∀ k : ℕ, literalAugForwardSeq F f A b E e β z₀ k =
      match k with
      | 0 => z₀
      | m + 1 => literalAugForwardStep F f A b E e β (literalAugForwardSeq F f A b E e β z₀ m)
  | 0 => rfl
  | _ + 1 => rfl
@[simp, grind =] theorem literalAugForwardSeq_zero (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    literalAugForwardSeq F f A b E e β z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem literalAugForwardSeq_succ (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    (k : ℕ) : literalAugForwardSeq F f A b E e β z₀ (k + 1) =
      literalAugForwardStep F f A b E e β (literalAugForwardSeq F f A b E e β z₀ k) := by rfl

end LiteralAugForward

section LiteralAugForwardCounterexample

private def litQ : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := fun _ ↦ 0
private def litC : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ := fun _ ↦ 0
private def litA : Matrix (Fin 0) (Σ _ : Fin 1, Fin 1) ℝ := 0
private def litE : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
private def litIdx : Σ _ : Fin 1, Fin 1 := ⟨0, 0⟩
private def litInl : (Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1 := Sum.inl litIdx
private def litInr : (Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1 := Sum.inr (Sum.inr 0)

private lemma sum_sigma_fin1_fin1 (g : (Σ _ : Fin 1, Fin 1) → ℝ) :
    (∑ p : Σ _ : Fin 1, Fin 1, g p) = g litIdx := by
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]; rfl

private lemma sum_aug_fin1 (g : ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1) → ℝ) :
    (∑ idx : (Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1, g idx) = g litInl + g litInr := by
  simp [Fintype.sum_sum_type, sum_sigma_fin1_fin1, litInl, litInr]

private lemma norm_sq_aug_fin1 (z : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1)) :
    ‖z‖ ^ 2 = z.ofLp litInl ^ 2 + z.ofLp litInr ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_aug_fin1]; simp [Real.norm_eq_abs, sq_abs]

private lemma litAugMat_00 :
    augPseudogradMat (pseudogradMat litQ) litA litE litInl litInl = 0 := by
  simp [augPseudogradMat_def, litQ, litInl, litIdx]
private lemma litAugMat_01 :
    augPseudogradMat (pseudogradMat litQ) litA litE litInl litInr = 1 := by
  simp [augPseudogradMat_def, litE, litInl, litInr]
private lemma litAugMat_10 :
    augPseudogradMat (pseudogradMat litQ) litA litE litInr litInl = -1 := by
  simp [augPseudogradMat_def, litE, litInl, litInr]
private lemma litAugMat_11 :
    augPseudogradMat (pseudogradMat litQ) litA litE litInr litInr = 0 := by
  simp [augPseudogradMat_def, litInr]

private lemma spectralNorm_augPseudogradMat_lit :
    Matrix.spectralNorm (augPseudogradMat (pseudogradMat litQ) litA litE) = 1 := by
  have hiso : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1),
      ‖(WithLp.toLp 2 (augPseudogradMat (pseudogradMat litQ) litA litE *ᵥ z.ofLp) :
        EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1))‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_aug_fin1, norm_sq_aug_fin1]
    simp only [mulVec, dotProduct, sum_aug_fin1, litAugMat_00, litAugMat_01, litAugMat_10,
      litAugMat_11]
    ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]; exact (hiso z).le
  · let z₀ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1) :=
      packPrimalDual (WithLp.toLp 2 fun _ ↦ 1) Fin.elim0 0
    have hz₀_norm : ‖z₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_sq_aug_fin1]; simp [z₀, litInl, litInr])
    have hle :
        ‖(WithLp.toLp 2 (augPseudogradMat (pseudogradMat litQ) litA litE *ᵥ z₀.ofLp) :
          EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1))‖ ≤
          Matrix.spectralNorm (augPseudogradMat (pseudogradMat litQ) litA litE) * ‖z₀‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm _ z₀
    rw [hiso z₀, hz₀_norm, mul_one] at hle; exact hle

private lemma norm_sq_literalAugForwardHalf_lit (β : ℝ)
    (z : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1)) :
    ‖literalAugForwardHalf (pseudogradMat litQ) (pseudogradVec litC) litA Fin.elim0 litE 0 β z‖ ^ 2
      = (1 + β ^ 2) * ‖z‖ ^ 2 := by
  conv_lhs => rw [← packPrimalDual_unpackPrimalDual z]
  rw [literalAugForwardHalf_def, augExtragradientExtrap_packPrimalDual, norm_sq_aug_fin1,
    norm_sq_aug_fin1]
  simp only [litInl, litInr, ofLp_packPrimalDual_inl, ofLp_packPrimalDual_inr_inr,
    WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp, unpackPrimalDual_def,
    Function.comp_apply, mulVec, dotProduct, sum_sigma_fin1_fin1, Fin.sum_univ_zero,
    Fin.sum_univ_one, pseudogradMat_apply, pseudogradVec_apply, litQ, litC, litE,
    Matrix.of_apply, Matrix.zero_apply, transpose_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  ring

private lemma norm_literalAugForwardStep_lit (β : ℝ)
    (z : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1)) :
    ‖literalAugForwardStep (pseudogradMat litQ) (pseudogradVec litC) litA Fin.elim0 litE 0 β z‖ =
      (1 + β ^ 2) * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [literalAugForwardStep_def, norm_sq_literalAugForwardHalf_lit,
    norm_sq_literalAugForwardHalf_lit]
  ring

/-- **Divergence of the literal equations (7a)–(7f) on a monotone equality-constrained LQ-GNEP**:
on the 1-player game (`ι = Fin 1`, `ν _ = Fin 1`, `μ = Fin 0`, `κ = Fin 1`, $Q = 0$, $c = 0$,
$A = 0$, $b = \mathrm{Fin.elim0}$, $E = [1]$, $e = 0$) with symmetric Hessian, monotone
pseudogradient, unique v-GNE `0`, unique joint KKT triple `(0, Fin.elim0, 0)`, and
`Matrix.spectralNorm (augPseudogradMat (pseudogradMat Q) A E) = 1`, starting from
`z₀ = packPrimalDual (WithLp.toLp 2 fun _ ↦ 1) Fin.elim0 0 ∈ augConstraintSet`, every `0 < β` gives
`‖literalAugForwardSeq ... β z₀ k‖ = (1 + β ^ 2) ^ k → +∞`, whereas for every
`0 < β < 1 / Matrix.spectralNorm (augPseudogradMat ...)`, `augExtragradientSeq` and
`augExtragradientExtrapSeq` converge to `packPrimalDual 0 Fin.elim0 0`. -/
theorem exists_literalAugForwardSeq_diverges :
    ∃ (Q : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ)
      (c : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ)
      (A : Matrix (Fin 0) (Σ _ : Fin 1, Fin 1) ℝ) (b : Fin 0 → ℝ)
      (E : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ) (e : Fin 1 → ℝ),
      let F := pseudogradMat Q
      let f := pseudogradVec c
      let z₀ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1) :=
        packPrimalDual (WithLp.toLp 2 fun _ ↦ 1) Fin.elim0 0
      (∀ i, (Q i).IsSymm) ∧ IsMonotonePseudograd F f ∧
      (∀ xStar, IsVGNE F f A b E e xStar ↔ xStar = 0) ∧
      (∀ xStar lamStar nuStar,
        IsJointKKT F f A b E e xStar lamStar nuStar ↔
          xStar = 0 ∧ lamStar = Fin.elim0 ∧ nuStar = 0) ∧
      Matrix.spectralNorm (augPseudogradMat F A E) = 1 ∧ z₀ ∈ augConstraintSet ∧
      (∀ β : ℝ, 0 < β →
        (∀ k : ℕ, ‖literalAugForwardSeq F f A b E e β z₀ k‖ = (1 + β ^ 2) ^ k) ∧
        Filter.Tendsto (fun k ↦ ‖literalAugForwardSeq F f A b E e β z₀ k‖)
          Filter.atTop Filter.atTop ∧
        ¬ ∃ zLim, Filter.Tendsto (literalAugForwardSeq F f A b E e β z₀)
          Filter.atTop (𝓝 zLim)) ∧
      (∀ β : ℝ, 0 < β → β < 1 / Matrix.spectralNorm (augPseudogradMat F A E) →
        Filter.Tendsto (augExtragradientSeq F f A b E e β z₀) Filter.atTop
          (𝓝 (packPrimalDual 0 Fin.elim0 0)) ∧
        Filter.Tendsto (augExtragradientExtrapSeq F f A b E e β z₀) Filter.atTop
          (𝓝 (packPrimalDual 0 Fin.elim0 0))) := by
  let z₀ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 0 ⊕ Fin 1) :=
    packPrimalDual (WithLp.toLp 2 fun _ ↦ 1) Fin.elim0 0
  have hQ : ∀ i, (litQ i).IsSymm := fun _ ↦ Matrix.isSymm_zero
  have hsym0 : Matrix.symPart (pseudogradMat litQ) = 0 := by ext p q; simp [litQ, symPart_apply]
  have hmon : IsMonotonePseudograd (pseudogradMat litQ) (pseudogradVec litC) := by
    rw [isMonotonePseudograd_iff_posSemidef_symPart, hsym0]; exact Matrix.PosSemidef.zero
  have hEx_eq : ∀ x : EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1), litE *ᵥ x.ofLp = 0 ↔ x = 0 :=
    fun x ↦ ⟨fun hx ↦ by
      ext ⟨i, j⟩; fin_cases i; fin_cases j
      simpa [litE, mulVec, dotProduct, sum_sigma_fin1_fin1, litIdx] using congrFun hx 0,
      fun hx ↦ by simp [hx]⟩
  have hvgne_uniq : ∀ xStar,
      IsVGNE (pseudogradMat litQ) (pseudogradVec litC) litA Fin.elim0 litE 0 xStar ↔
        xStar = 0 := fun xStar ↦ by
    rw [isVGNE_iff, mem_sharedConstraintSet_iff]
    refine ⟨fun ⟨⟨_, heq⟩, _⟩ ↦ (hEx_eq xStar).mp heq, ?_⟩
    rintro rfl; refine ⟨⟨fun j ↦ Fin.elim0 j, (hEx_eq 0).mpr rfl⟩, fun y _ ↦ ?_⟩
    have hp0 : pseudogradient (pseudogradMat litQ) (pseudogradVec litC) 0 = 0 := by
      ext p; simp [litC]
    rw [hp0, inner_zero_left]
  have hkkt_uniq : ∀ xStar lamStar nuStar,
      IsJointKKT (pseudogradMat litQ) (pseudogradVec litC) litA Fin.elim0 litE 0
        xStar lamStar nuStar ↔
        xStar = 0 ∧ lamStar = Fin.elim0 ∧ nuStar = 0 := fun xStar lamStar nuStar ↦ by
    rw [isJointKKT_iff]
    refine ⟨fun ⟨hstat, heq, _, _, _⟩ ↦
      ⟨(hEx_eq xStar).mp heq, funext fun j ↦ Fin.elim0 j, ?_⟩, ?_⟩
    · ext r; fin_cases r
      simpa [litQ, litC, litE, mulVec, dotProduct, Fin.sum_univ_zero, Fin.sum_univ_one] using
        congrFun hstat litIdx
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by ext p; simp [litC], (hEx_eq 0).mpr rfl, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, by simp [dotProduct]⟩
  have hz₀_mem : z₀ ∈ augConstraintSet := mem_augConstraintSet_iff.mpr fun j ↦ Fin.elim0 j
  have hz₀_norm : ‖z₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [norm_sq_aug_fin1]; simp [z₀, litInl, litInr])
  have hnorm_seq : ∀ (β : ℝ) (k : ℕ),
      ‖literalAugForwardSeq (pseudogradMat litQ) (pseudogradVec litC) litA Fin.elim0 litE 0 β
        z₀ k‖ = (1 + β ^ 2) ^ k := fun β k ↦ by
    induction k with
    | zero => simp [hz₀_norm]
    | succ m ih =>
      rw [literalAugForwardSeq_succ, norm_literalAugForwardStep_lit, ih]
      exact (pow_succ' (1 + β ^ 2) m).symm
  refine ⟨litQ, litC, litA, Fin.elim0, litE, 0, hQ, hmon, hvgne_uniq, hkkt_uniq,
    spectralNorm_augPseudogradMat_lit, hz₀_mem, fun β hβ ↦ ?_, fun β hβ hβ_lt ↦ ?_⟩
  · have htop : Filter.Tendsto
        (fun k ↦ ‖literalAugForwardSeq (pseudogradMat litQ) (pseudogradVec litC) litA Fin.elim0
          litE 0 β z₀ k‖) Filter.atTop Filter.atTop := by
      simp_rw [hnorm_seq β]
      exact tendsto_pow_atTop_atTop_of_one_lt (by linarith [sq_pos_of_pos hβ])
    refine ⟨hnorm_seq β, htop, fun ⟨zLim, hlim⟩ ↦ ?_⟩
    obtain ⟨k, hk_ge, hk_lt⟩ := ((Filter.tendsto_atTop.mp htop (‖zLim‖ + 1)).and
      ((tendsto_order.mp hlim.norm).2 (‖zLim‖ + 1) (lt_add_one _))).exists
    linarith
  · have hL_pos :
        0 < Matrix.spectralNorm (augPseudogradMat (pseudogradMat litQ) litA litE) := by
      rw [spectralNorm_augPseudogradMat_lit]; exact zero_lt_one
    obtain ⟨xLim, lamLim, nuLim, hkktLim, -, hz_lim, hw_lim⟩ :=
      exists_isJointKKT_tendsto_augExtragradientSeq_of_lt_div hmon hz₀_mem hL_pos hβ hβ_lt
        ⟨0, (hvgne_uniq 0).mpr rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := (hkkt_uniq xLim lamLim nuLim).mp hkktLim
    exact ⟨hz_lim, hw_lim⟩

end LiteralAugForwardCounterexample

end Papers.arxiv_2608_07336
