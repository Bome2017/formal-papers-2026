module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, Qingyin Ma, John
   Stachurski, "Monotone Mixing and Distribution Dynamics", arXiv:2609.33900,
   https://arxiv.org/abs/2609.33900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LatticeIntervals
public import Papers.arxiv_2609_33900.Defs

import Mathlib.Topology.Order.Compact

/-!
# Main Convergence Theorems and Univariate MMC Equivalence

Formalization of the main results in Sections 3, 4, and 6 (`\label{s:main}`, `\label{s:mmc}`,
`\label{s:proofs}`) of Takashi Kamihigashi, Qingyin Ma, and John Stachurski, *Monotone Mixing and
Distribution Dynamics* (`arXiv:2609.33900`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.33900».figure_pd_partialDominance`: quantile-tail restriction certificate for
  partial stochastic dominance on `[a, b] ⊂ ℝ` (`\label{f:pd}`).
* `Papers.«arxiv-2609.33900».lemma_straddle`, `Papers.«arxiv-2609.33900».mmc_implies_wmmc`:
  straddle-point partial dominance lemma (`\label{l:straddle}`, `\eqref{eq:mpnp}`) and implication
  from the monotone mixing condition (MMC) to the weak monotone mixing condition (WMMC).
* `Papers.«arxiv-2609.33900».theorem_main_rate`, `Papers.«arxiv-2609.33900».theorem_main_iff`,
  `Papers.«arxiv-2609.33900».theorem_main`: characterization of global stability via the WMMC and
  the explicit geometric convergence bound `\eqref{eq:rate}` (`\label{t:main}`).
* `Papers.«arxiv-2609.33900».prop_real`: equivalence between positive partial stochastic dominance
  and existence of a straddle point on `[a, b] ⊂ ℝ` (`\label{p:real}`).
* `Papers.«arxiv-2609.33900».theorem_mmc`: equivalence between global stability and the MMC for
  stochastically monotone Markov kernels on `[a, b] ⊂ ℝ` (`\label{t:mmc}`).
* `Papers.«arxiv-2609.33900».resetKernel`, `Papers.«arxiv-2609.33900».isGloballyStable_resetKernel`:
  concrete non-degenerate univariate witness confirming joint satisfiability of all hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2609_33900

/-! ### Quantile Tail Restriction and Straddle Point Lemma (Sections 3, 4.1, and 6) -/

section StraddlePoint

/-- General lower-tail / upper-tail restriction certificate for partial stochastic dominance:
if `x₁ ≤ x₂` and `μ [⊥, x₁] ≥ ε`, `ν [x₂, ⊤] ≥ ε` with `0 < ε`, then restricting `μ` to `[⊥, x₁]`
and `ν` to `[x₂, ⊤]` and rescaling each to mass `ε` yields `IsPartiallyDominatedAt μ ν ε`. -/
private lemma isPartiallyDominatedAt_of_Icc_bot_top_ge
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (μ ν : MeasureTheory.ProbabilityMeasure X)
    (x₁ x₂ : X) (hx : x₁ ≤ x₂) {ε : ℝ} (hε : 0 < ε)
    (hμ : ENNReal.ofReal ε ≤ (μ : MeasureTheory.Measure X) (Set.Icc ⊥ x₁))
    (hν : ENNReal.ofReal ε ≤ (ν : MeasureTheory.Measure X) (Set.Icc x₂ ⊤)) :
    ProbabilityTheory.IsPartiallyDominatedAt
      (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure X) ε := by
  let p : ℝ := (μ : MeasureTheory.Measure X).real (Set.Icc ⊥ x₁)
  let q : ℝ := (ν : MeasureTheory.Measure X).real (Set.Icc x₂ ⊤)
  have hp_ofReal : ENNReal.ofReal p = (μ : MeasureTheory.Measure X) (Set.Icc ⊥ x₁) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hq_ofReal : ENNReal.ofReal q = (ν : MeasureTheory.Measure X) (Set.Icc x₂ ⊤) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hε_le_p : ε ≤ p := (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).1 (hp_ofReal ▸ hμ)
  have hε_le_q : ε ≤ q := (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).1 (hq_ofReal ▸ hν)
  have hp_pos : 0 < p := hε.trans_le hε_le_p
  have hq_pos : 0 < q := hε.trans_le hε_le_q
  let μ' : MeasureTheory.Measure X :=
    (ENNReal.ofReal (ε / p)) • (μ : MeasureTheory.Measure X).restrict (Set.Icc ⊥ x₁)
  let ν' : MeasureTheory.Measure X :=
    (ENNReal.ofReal (ε / q)) • (ν : MeasureTheory.Measure X).restrict (Set.Icc x₂ ⊤)
  rw [ProbabilityTheory.isPartiallyDominatedAt_iff]
  refine ⟨μ', ν', ?_, ?_, ?_, ?_, ?_⟩
  · refine Measure.le_iff'.2 fun s ↦ ?_
    have hc : ENNReal.ofReal (ε / p) ≤ 1 :=
      ENNReal.ofReal_le_one.2 ((div_le_one hp_pos).2 hε_le_p)
    calc μ' s = ENNReal.ofReal (ε / p) *
            (μ : MeasureTheory.Measure X).restrict (Set.Icc ⊥ x₁) s := rfl
      _ ≤ 1 * (μ : MeasureTheory.Measure X) s :=
            mul_le_mul' hc (Measure.restrict_apply_le (Set.Icc ⊥ x₁) s)
      _ = (μ : MeasureTheory.Measure X) s := one_mul _
  · refine Measure.le_iff'.2 fun s ↦ ?_
    have hc : ENNReal.ofReal (ε / q) ≤ 1 :=
      ENNReal.ofReal_le_one.2 ((div_le_one hq_pos).2 hε_le_q)
    calc ν' s = ENNReal.ofReal (ε / q) *
            (ν : MeasureTheory.Measure X).restrict (Set.Icc x₂ ⊤) s := rfl
      _ ≤ 1 * (ν : MeasureTheory.Measure X) s :=
            mul_le_mul' hc (Measure.restrict_apply_le (Set.Icc x₂ ⊤) s)
      _ = (ν : MeasureTheory.Measure X) s := one_mul _
  · simp only [μ', smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hp_ofReal]
    rw [← ENNReal.ofReal_mul (div_nonneg hε.le hp_pos.le), div_mul_cancel₀ ε hp_pos.ne']
  · simp only [ν', smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hq_ofReal]
    rw [← ENNReal.ofReal_mul (div_nonneg hε.le hq_pos.le), div_mul_cancel₀ ε hq_pos.ne']
  · rw [ProbabilityTheory.isStochasticallyDominated_iff]
    refine ⟨?_, fun U hU_meas hU_upper ↦ ?_⟩
    · simp only [μ', ν', smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ← hp_ofReal, ← hq_ofReal]
      rw [← ENNReal.ofReal_mul (div_nonneg hε.le hp_pos.le), div_mul_cancel₀ ε hp_pos.ne',
        ← ENNReal.ofReal_mul (div_nonneg hε.le hq_pos.le), div_mul_cancel₀ ε hq_pos.ne']
    · by_cases hx₂U : x₂ ∈ U
      · have hsub : Set.Icc x₂ ⊤ ⊆ U := fun _ hy ↦ hU_upper hy.1 hx₂U
        have hν'_U : ν' U = ENNReal.ofReal ε := by
          change ENNReal.ofReal (ε / q) *
            (ν : MeasureTheory.Measure X).restrict (Set.Icc x₂ ⊤) U = ENNReal.ofReal ε
          rw [Measure.restrict_apply hU_meas, inter_eq_right.2 hsub, ← hq_ofReal,
            ← ENNReal.ofReal_mul (div_nonneg hε.le hq_pos.le), div_mul_cancel₀ ε hq_pos.ne']
        have hμ'_U : μ' U ≤ ENNReal.ofReal ε := by
          have huniv : μ' Set.univ = ENNReal.ofReal ε := by
            simp only [μ', smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hp_ofReal]
            rw [← ENNReal.ofReal_mul (div_nonneg hε.le hp_pos.le), div_mul_cancel₀ ε hp_pos.ne']
          exact huniv ▸ measure_mono (subset_univ U)
        exact hν'_U ▸ hμ'_U
      · have hdisj : U ∩ Set.Icc ⊥ x₁ = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          intro hyU _ hyx₁
          exact hx₂U (hU_upper (hyx₁.trans hx) hyU)
        have hμ'_U : μ' U = 0 := by
          change ENNReal.ofReal (ε / p) *
            (μ : MeasureTheory.Measure X).restrict (Set.Icc ⊥ x₁) U = 0
          rw [Measure.restrict_apply hU_meas, hdisj, measure_empty, mul_zero]
        rw [hμ'_U]
        exact zero_le

/-- **Figure 1 (`\label{f:pd}`): Quantile tail partial dominance on `[a, b]`.**
If `xμ ≤ xν` in `[a, b]` satisfy `μ [a, xμ] ≥ ε` and `ν [xν, b] ≥ ε` for `ε > 0`, then `μ` is
partially stochastically dominated by `ν` at level `ε`. -/
theorem figure_pd_partialDominance {a b : ℝ} [Fact (a ≤ b)]
    (μ ν : MeasureTheory.ProbabilityMeasure (Set.Icc a b))
    {ε : ℝ} {xμ xν : Set.Icc a b} (hε : 0 < ε) (hxμν : xμ ≤ xν)
    (hμ : ENNReal.ofReal ε ≤ (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc ⊥ xμ))
    (hν : ENNReal.ofReal ε ≤ (ν : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc xν ⊤)) :
    ProbabilityTheory.IsPartiallyDominatedAt
      (μ : MeasureTheory.Measure (Set.Icc a b))
      (ν : MeasureTheory.Measure (Set.Icc a b)) ε :=
  isPartiallyDominatedAt_of_Icc_bot_top_ge μ ν xμ xν hxμν hε hμ hν

/-- **Lemma 2 (`\label{l:straddle}`): Straddle point partial dominance.**
If `s : X` is a straddle point for `(μ, ν)`, then `ε := min (μ.real [⊥, s]) (ν.real [s, ⊤])` is
strictly positive and `μ` is partially stochastically dominated by `ν` at level `ε`. -/
theorem lemma_straddle
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {μ ν : MeasureTheory.ProbabilityMeasure X} {s : X} (hs : IsStraddlePoint μ ν s) :
    0 < min ((μ : MeasureTheory.Measure X).real (Set.Icc ⊥ s))
          ((ν : MeasureTheory.Measure X).real (Set.Icc s ⊤)) ∧
      ProbabilityTheory.IsPartiallyDominatedAt
        (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure X)
        (min ((μ : MeasureTheory.Measure X).real (Set.Icc ⊥ s))
          ((ν : MeasureTheory.Measure X).real (Set.Icc s ⊤))) := by
  let p : ℝ := (μ : MeasureTheory.Measure X).real (Set.Icc ⊥ s)
  let q : ℝ := (ν : MeasureTheory.Measure X).real (Set.Icc s ⊤)
  have hp_pos : 0 < p := ENNReal.toReal_pos hs.1.ne' (measure_ne_top _ _)
  have hq_pos : 0 < q := ENNReal.toReal_pos hs.2.ne' (measure_ne_top _ _)
  have hε_pos : 0 < min p q := lt_min hp_pos hq_pos
  refine ⟨hε_pos, isPartiallyDominatedAt_of_Icc_bot_top_ge μ ν s s le_rfl hε_pos ?_ ?_⟩
  · calc ENNReal.ofReal (min p q) ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal (min_le_left p q)
      _ = (μ : MeasureTheory.Measure X) (Set.Icc ⊥ s) := ENNReal.ofReal_toReal (measure_ne_top _ _)
  · calc ENNReal.ofReal (min p q) ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (min_le_right p q)
      _ = (ν : MeasureTheory.Measure X) (Set.Icc s ⊤) := ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **Section 4.2: MMC implies WMMC.** Every Markov kernel on an order-bounded preordered
measurable space satisfying the monotone mixing condition satisfies the weak monotone mixing
condition. -/
theorem mmc_implies_wmmc
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    (hMMC : SatisfiesMMC P) :
    SatisfiesWMMC P := by
  obtain ⟨n, s, hs⟩ := (satisfiesMMC_iff_exists_isStraddlePoint P).1 hMMC
  obtain ⟨hε, hpd⟩ := lemma_straddle hs
  refine ⟨n, min ((ProbabilityTheory.kernelEval (P ^ n) ⊤ : MeasureTheory.Measure X).real
      (Set.Icc ⊥ s))
    ((ProbabilityTheory.kernelEval (P ^ n) ⊥ : MeasureTheory.Measure X).real (Set.Icc s ⊤)),
    hε, ?_⟩
  simpa only [ProbabilityTheory.coe_kernelEval] using hpd

end StraddlePoint

/-! ### Main Convergence Theorem (Section 3, `\label{t:main}`, `\eqref{eq:rate}`) -/

section MainTheorem

private lemma kernelEval_eq_mk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] (x : X) :
    ProbabilityTheory.kernelEval κ x = ⟨κ x, inferInstance⟩ :=
  Subtype.ext (ProbabilityTheory.coe_kernelEval κ x)

private lemma kernelPushforward_eq_mk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (μ : MeasureTheory.ProbabilityMeasure X) :
    ProbabilityTheory.kernelPushforward κ μ = ⟨κ ∘ₘ (μ : MeasureTheory.Measure X), inferInstance⟩ :=
  Subtype.ext (ProbabilityTheory.coe_kernelPushforward κ μ)

private lemma exists_invariant_rate_and_unique_of_wmmcAt
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    (hP : ProbabilityTheory.IsStochasticallyMonotoneKernel P)
    {n : ℕ} {ε : ℝ} (hW : SatisfiesWMMCAt P n ε) :
    ∃ μStar : MeasureTheory.ProbabilityMeasure X,
      IsStationary P μStar ∧
      (∀ (μ : MeasureTheory.ProbabilityMeasure X) (t : ℕ),
        ProbabilityTheory.kolmogorovOrderDist
          (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar ≤
            4 * (1 - ε) ^ (t / n)) ∧
      (∀ μ' : MeasureTheory.ProbabilityMeasure X, IsStationary P μ' → μ' = μStar) := by
  have hminor : ∀ x x' : X, ε ≤ ProbabilityTheory.orderedAffinity
      ⟨(P ^ n) x, inferInstance⟩ ⟨(P ^ n) x', inferInstance⟩ := by
    simpa only [kernelEval_eq_mk] using hW.orderedAffinity_kernelEval_ge hP
  obtain ⟨μStar, ⟨hinv, hrate⟩, huniq⟩ :=
    ProbabilityTheory.existsUnique_invariant_of_orderedAffinity_pos (n := n) hP hW.pos hminor
  have h1mε_nn : 0 ≤ 1 - ε := sub_nonneg.2 hW.le_one
  refine ⟨μStar, hinv, fun μ t ↦ ?_, fun μ' hinv' ↦ huniq μ' ⟨hinv', fun μ t ↦ ?_⟩⟩
  · have hrate' : ProbabilityTheory.totalOrderedVariation
        (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar ≤
          (1 - ε) ^ (t / n) * ProbabilityTheory.totalOrderedVariation μ μStar := by
      simpa only [kernelPushforward_eq_mk] using hrate μ t
    calc ProbabilityTheory.kolmogorovOrderDist
          (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar
        ≤ 2 * ProbabilityTheory.totalOrderedVariation
            (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar :=
          ProbabilityTheory.kolmogorovOrderDist_le_two_mul_totalOrderedVariation _ _
      _ ≤ 2 * ((1 - ε) ^ (t / n) * ProbabilityTheory.totalOrderedVariation μ μStar) :=
          mul_le_mul_of_nonneg_left hrate' zero_le_two
      _ ≤ 2 * ((1 - ε) ^ (t / n) * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (ProbabilityTheory.totalOrderedVariation_le_two μ μStar)
              (pow_nonneg h1mε_nn _))
            zero_le_two
      _ = 4 * (1 - ε) ^ (t / n) := by ring
  · have hfix : ProbabilityTheory.kernelPushforward (P ^ t) μ' = μ' :=
      hinv'.kernelPushforward_pow_eq t
    have hcontr : ProbabilityTheory.totalOrderedVariation
        (ProbabilityTheory.kernelPushforward (P ^ t) μ)
        (ProbabilityTheory.kernelPushforward (P ^ t) μ') ≤
          (1 - ε) ^ (t / n) * ProbabilityTheory.totalOrderedVariation μ μ' := by
      simpa only [kernelPushforward_eq_mk] using
        ProbabilityTheory.totalOrderedVariation_pow_comp_le_div hP hminor μ μ' t
    calc ProbabilityTheory.totalOrderedVariation
          ⟨(P ^ t : ProbabilityTheory.Kernel X X) ∘ₘ (μ : MeasureTheory.Measure X), inferInstance⟩
          μ'
        = ProbabilityTheory.totalOrderedVariation
            (ProbabilityTheory.kernelPushforward (P ^ t) μ)
            (ProbabilityTheory.kernelPushforward (P ^ t) μ') := by
          rw [← kernelPushforward_eq_mk, hfix]
      _ ≤ (1 - ε) ^ (t / n) * ProbabilityTheory.totalOrderedVariation μ μ' := hcontr

/-- **Geometric convergence rate (`\eqref{eq:rate}`).** If `P` is a stochastically monotone Markov
kernel satisfying `SatisfiesWMMCAt P n ε`, then `P` admits a unique stationary distribution `μStar`
and `kolmogorovOrderDist (μ P^t) μStar ≤ 4 * (1 - ε) ^ (t / n)` for all `μ` and `t : ℕ`. -/
theorem theorem_main_rate
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    (hP : ProbabilityTheory.IsStochasticallyMonotoneKernel P)
    {n : ℕ} {ε : ℝ} (hW : SatisfiesWMMCAt P n ε) :
    ∃! μStar : MeasureTheory.ProbabilityMeasure X,
      IsStationary P μStar ∧
      ∀ (μ : MeasureTheory.ProbabilityMeasure X) (t : ℕ),
        ProbabilityTheory.kolmogorovOrderDist
          (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar ≤
            4 * (1 - ε) ^ (t / n) := by
  obtain ⟨μStar, hinv, hrate, huniq⟩ := exists_invariant_rate_and_unique_of_wmmcAt hP hW
  exact ⟨μStar, ⟨hinv, hrate⟩, fun μ' ⟨hinv', _⟩ ↦ huniq μ' hinv'⟩

private lemma subsingleton_of_isPartiallyDominatedAt_dirac_top_bot
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [OrderBot X] [OrderTop X]
    {ε : ℝ} (hε : 0 < ε)
    (hpd : ProbabilityTheory.IsPartiallyDominatedAt
      (MeasureTheory.Measure.dirac (⊤ : X))
      (MeasureTheory.Measure.dirac (⊥ : X)) ε) :
    Subsingleton X := by
  obtain ⟨μ', ν', hμ', hν', hμ'_univ, _, hdom⟩ :=
    ProbabilityTheory.isPartiallyDominatedAt_iff.1 hpd
  have hle_bot : ENNReal.ofReal ε ≤ MeasureTheory.Measure.dirac (⊥ : X) (Set.Ici (⊤ : X)) :=
    calc ENNReal.ofReal ε = μ' Set.univ := hμ'_univ.symm
      _ = μ' (Set.Ici (⊤ : X)) + μ' (Set.Ici (⊤ : X))ᶜ :=
          (measure_add_measure_compl isClosed_Ici.measurableSet).symm
      _ = μ' (Set.Ici (⊤ : X)) := by
          have hsub : (Set.Ici (⊤ : X))ᶜ ⊆ ({(⊤ : X)} : Set X)ᶜ := fun z hz hzt ↦
            hz (mem_Ici.2 (le_of_eq hzt.symm))
          have hdir_top : MeasureTheory.Measure.dirac (⊤ : X) {(⊤ : X)}ᶜ = 0 := by
            rw [Measure.dirac_apply' (⊤ : X) isClosed_singleton.measurableSet.compl]
            simp
          have hzero : μ' (Set.Ici (⊤ : X))ᶜ = 0 :=
            measure_mono_null hsub (le_antisymm ((hμ' {(⊤ : X)}ᶜ).trans hdir_top.le) zero_le)
          rw [hzero, add_zero]
      _ ≤ ν' (Set.Ici (⊤ : X)) :=
          hdom.measure_upperSet_le isClosed_Ici.measurableSet (IsUpperSet.Ici (⊤ : X))
      _ ≤ MeasureTheory.Measure.dirac (⊥ : X) (Set.Ici (⊤ : X)) := hν' (Set.Ici (⊤ : X))
  have htop_le_bot : (⊤ : X) ≤ (⊥ : X) := by
    by_contra hnot
    have hdir0 : MeasureTheory.Measure.dirac (⊥ : X) (Set.Ici (⊤ : X)) = 0 := by
      rw [Measure.dirac_apply' (⊥ : X) isClosed_Ici.measurableSet, indicator_of_notMem hnot]
    rw [hdir0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle_bot
    linarith
  exact ⟨fun x y ↦ le_antisymm
    ((le_top : x ≤ ⊤).trans (htop_le_bot.trans (bot_le : ⊥ ≤ y)))
    ((le_top : y ≤ ⊤).trans (htop_le_bot.trans (bot_le : ⊥ ≤ x)))⟩

/-- **Theorem 1 (`\label{t:main}`): Global stability equivalence.**
A stochastically monotone Markov kernel `P` on a compact metrizable order-closed poset with `⊥`
and `⊤` is globally stable if and only if it satisfies the weak monotone mixing condition. -/
theorem theorem_main_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    (hP : ProbabilityTheory.IsStochasticallyMonotoneKernel P) :
    IsGloballyStable P ↔ SatisfiesWMMC P := by
  refine ⟨fun hGS ↦ ?_, fun ⟨n, ε, hW⟩ ↦ ?_⟩
  · obtain ⟨μStar, ⟨_, hconv⟩, _⟩ := hGS
    let u : ℕ → MeasureTheory.ProbabilityMeasure X :=
      fun t ↦ ProbabilityTheory.kernelEval (P ^ t) ⊤
    let v : ℕ → MeasureTheory.ProbabilityMeasure X :=
      fun t ↦ ProbabilityTheory.kernelEval (P ^ t) ⊥
    have hu : Filter.Tendsto
        (fun t : ℕ ↦ ProbabilityTheory.kolmogorovOrderDist (u t) μStar)
        Filter.atTop (nhds 0) := by
      simpa only [u, ← kernelPushforward_diracProba] using
        hconv (MeasureTheory.diracProba ⊤)
    have hv : Filter.Tendsto
        (fun t : ℕ ↦ ProbabilityTheory.kolmogorovOrderDist (v t) μStar)
        Filter.atTop (nhds 0) := by
      simpa only [v, ← kernelPushforward_diracProba] using
        hconv (MeasureTheory.diracProba ⊥)
    have hkol : Filter.Tendsto
        (fun t : ℕ ↦ ProbabilityTheory.kolmogorovOrderDist (u t) (v t))
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hu.add hv)
        (fun t ↦ ProbabilityTheory.kolmogorovOrderDist_nonneg (u t) (v t))
        (fun t ↦ (ProbabilityTheory.kolmogorovOrderDist_triangle (u t) μStar (v t)).trans_eq
          (by rw [ProbabilityTheory.kolmogorovOrderDist_comm μStar (v t)]))
    have htov : Filter.Tendsto
        (fun t : ℕ ↦ ProbabilityTheory.totalOrderedVariation (u t) (v t))
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hkol
        (fun t ↦ ProbabilityTheory.totalOrderedVariation_nonneg (u t) (v t))
        (fun t ↦ ProbabilityTheory.totalOrderedVariation_le_kolmogorovOrderDist (u t) (v t))
    have h1m : Filter.Tendsto
        (fun t : ℕ ↦ 1 - ProbabilityTheory.orderedAffinity (u t) (v t))
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htov
        (fun t ↦ sub_nonneg.2 (ProbabilityTheory.orderedAffinity_le_one (u t) (v t)))
        (fun t ↦ by
          rw [ProbabilityTheory.totalOrderedVariation_def]
          linarith [ProbabilityTheory.orderedAffinity_le_one (v t) (u t)])
    have haff : Filter.Tendsto
        (fun t : ℕ ↦ ProbabilityTheory.orderedAffinity (u t) (v t))
        Filter.atTop (nhds 1) := by
      simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1m
    obtain ⟨n, hn⟩ := (haff.eventually (lt_mem_nhds zero_lt_one)).exists
    exact (satisfiesWMMC_iff_exists_orderedAffinity_pos P).2 ⟨n, hn⟩
  · obtain ⟨μStar, hinv, hrate, huniq⟩ := exists_invariant_rate_and_unique_of_wmmcAt hP hW
    refine ⟨μStar, ⟨hinv, fun μ ↦ ?_⟩, fun μ' ⟨hinv', _⟩ ↦ huniq μ' hinv'⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hpd0 : ProbabilityTheory.IsPartiallyDominatedAt
          (MeasureTheory.Measure.dirac (⊤ : X))
          (MeasureTheory.Measure.dirac (⊥ : X)) ε := by
        simpa only [pow_zero, Kernel.one_def, Kernel.id_apply] using hW.2
      have _ : Subsingleton X := subsingleton_of_isPartiallyDominatedAt_dirac_top_bot hW.pos hpd0
      have hsubP : Subsingleton (MeasureTheory.ProbabilityMeasure X) := ⟨fun a b ↦ Subtype.ext <| by
        ext s _
        by_cases hx : (⊤ : X) ∈ s
        · have hsu : s = Set.univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y ⊤ ▸ hx
          rw [hsu, a.prop.measure_univ, b.prop.measure_univ]
        · have hse : s = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hx (Subsingleton.elim ⊤ y ▸ hy)
          rw [hse, measure_empty, measure_empty]⟩
      have h0 : ∀ t : ℕ, ProbabilityTheory.kolmogorovOrderDist
          (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar = 0 := fun t ↦ by
        rw [Subsingleton.elim (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar,
          ProbabilityTheory.kolmogorovOrderDist_self]
      simp only [h0, tendsto_const_nhds]
    · have hlim_rhs : Filter.Tendsto (fun t : ℕ ↦ 4 * (1 - ε) ^ (t / n))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hW.le_one)
            (sub_lt_self 1 hW.pos)).comp (Nat.tendsto_div_const_atTop hn_pos.ne')).const_mul 4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        (fun t ↦ ProbabilityTheory.kolmogorovOrderDist_nonneg _ _)
        (fun t ↦ hrate μ t)

/-- **Theorem 1 (`\label{t:main}`): Unified main convergence theorem.**
Combines the equivalence `IsGloballyStable P ↔ SatisfiesWMMC P` with the explicit geometric rate
bound `\eqref{eq:rate}`. -/
theorem theorem_main
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    (hP : ProbabilityTheory.IsStochasticallyMonotoneKernel P) :
    (IsGloballyStable P ↔ SatisfiesWMMC P) ∧
      ∀ {n : ℕ} {ε : ℝ}, SatisfiesWMMCAt P n ε →
        ∃! μStar : MeasureTheory.ProbabilityMeasure X,
          IsStationary P μStar ∧
          ∀ (μ : MeasureTheory.ProbabilityMeasure X) (t : ℕ),
            ProbabilityTheory.kolmogorovOrderDist
              (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar ≤
                4 * (1 - ε) ^ (t / n) :=
  ⟨theorem_main_iff hP, fun hW ↦ theorem_main_rate hP hW⟩

end MainTheorem

/-! ### Univariate Straddle Characterization and MMC Theorem (Sections 4.3 and 6) -/

section UnivariateMMC

/-- **Proposition 5 (`\label{p:real}`): Straddle point characterization on `[a, b] ⊂ ℝ`.**
For probability measures `μ, ν` on `[a, b]`, `μ` is partially stochastically dominated by `ν` at
some positive level `ε > 0` if and only if `(μ, ν)` admits a straddle point `s ∈ [a, b]`. -/
theorem prop_real {a b : ℝ} [Fact (a ≤ b)]
    (μ ν : MeasureTheory.ProbabilityMeasure (Set.Icc a b)) :
    (∃ ε > 0,
      ProbabilityTheory.IsPartiallyDominatedAt
        (μ : MeasureTheory.Measure (Set.Icc a b))
        (ν : MeasureTheory.Measure (Set.Icc a b)) ε) ↔
      ∃ s : Set.Icc a b, IsStraddlePoint μ ν s := by
  refine ⟨fun hpd ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have haff_pos : 0 < ProbabilityTheory.orderedAffinity μ ν :=
      (ProbabilityTheory.orderedAffinity_pos_iff μ ν).2 hpd
    by_contra hno_straddle
    push Not at hno_straddle
    have hdisj : ∀ s : Set.Icc a b,
        (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc ⊥ s) = 0 ∨
          (ν : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc s ⊤) = 0 := by
      intro s
      have hnot := hno_straddle s
      rw [isStraddlePoint_iff, not_and_or] at hnot
      exact hnot.imp (fun h ↦ nonpos_iff_eq_zero.1 (not_lt.1 h))
        (fun h ↦ nonpos_iff_eq_zero.1 (not_lt.1 h))
    have hab : a ≤ b := Fact.out
    let S : Set ℝ :=
      {a} ∪ {r : ℝ | ∃ hr : r ∈ Set.Icc a b,
        (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc ⊥ ⟨r, hr⟩) = 0}
    have hS_ne : S.Nonempty := ⟨a, Or.inl rfl⟩
    have hS_bdd : BddAbove S := ⟨b, by
      rintro r (rfl | ⟨hr, _⟩)
      · exact hab
      · exact hr.2⟩
    let τ : ℝ := sSup S
    have ha_le_τ : a ≤ τ := le_csSup hS_bdd (Or.inl rfl)
    have hτ_le_b : τ ≤ b := csSup_le hS_ne fun r hr ↦ by
      rcases hr with rfl | ⟨hr, _⟩
      · exact hab
      · exact hr.2
    have hτ_mem : τ ∈ Set.Icc a b := ⟨ha_le_τ, hτ_le_b⟩
    let s₀ : Set.Icc a b := ⟨τ, hτ_mem⟩
    have hlt_τ_zero : ∀ {r : ℝ} (hr : r ∈ Set.Icc a b), r < τ →
        (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc ⊥ ⟨r, hr⟩) = 0 := by
      intro r hr hr_lt
      obtain ⟨r', hr'S, hrr'⟩ := exists_lt_of_lt_csSup hS_ne hr_lt
      have hr'_ne_a : r' ≠ a := ne_of_gt (hr.1.trans_lt hrr')
      rcases hr'S with rfl | ⟨hr', hμr'⟩
      · exact absurd rfl hr'_ne_a
      · refine measure_mono_null (fun y hy ↦ Set.mem_Icc.2 ⟨(Set.mem_Icc.1 hy).1, ?_⟩) hμr'
        exact (Subtype.coe_le_coe.1 (Set.mem_Icc.1 hy).2).trans hrr'.le
    have hgt_τ_nu : ∀ s : Set.Icc a b, τ < (s : ℝ) →
        (ν : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc s ⊤) = 0 := by
      intro s hs_gt
      have hμ_ne : (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc ⊥ s) ≠ 0 := by
        intro hμ0
        have hs_mem : (s : ℝ) ∈ S := Or.inr ⟨s.2, hμ0⟩
        exact not_le_of_gt hs_gt (le_csSup hS_bdd hs_mem)
      exact (hdisj s).resolve_left hμ_ne
    have hIio_zero : (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Iio s₀) = 0 := by
      rcases eq_or_lt_of_le ha_le_τ with ha_eq | ha_lt
      · have hs₀_bot : s₀ = ⊥ := Subtype.ext (by simp [s₀, Set.Icc.coe_bot, ha_eq])
        rw [hs₀_bot, Set.Iio_bot, measure_empty]
      · let seq : ℕ → ℝ := fun n ↦ max a (τ - 1 / (n + 1 : ℝ))
        have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc a b := fun n ↦
          ⟨le_max_left _ _, max_le hab (by
            have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
            linarith)⟩
        have hseq_lt : ∀ n : ℕ, seq n < τ := fun n ↦
          max_lt ha_lt (by
            have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
            linarith)
        have hsub : Set.Iio s₀ ⊆ ⋃ n : ℕ, Set.Icc ⊥ ⟨seq n, hseq_mem n⟩ := by
          intro y hy
          have hy_lt : (y : ℝ) < τ := hy
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy_lt)
          refine mem_iUnion.2 ⟨n, bot_le, Subtype.coe_le_coe.1 ?_⟩
          exact (le_of_lt (by linarith)).trans (le_max_right a (τ - 1 / (n + 1 : ℝ)))
        refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
        exact hlt_τ_zero (hseq_mem n) (hseq_lt n)
    have hex_I : ∃ I : Set (Set.Icc a b), MeasurableSet I ∧ IsUpperSet I ∧
        (μ : MeasureTheory.Measure (Set.Icc a b)).real I = 1 ∧
        (ν : MeasureTheory.Measure (Set.Icc a b)).real I = 0 := by
      by_cases hsing : (μ : MeasureTheory.Measure (Set.Icc a b)) {s₀} = 0
      · refine ⟨Set.Ioi s₀, isOpen_Ioi.measurableSet, IsUpperSet.Ioi s₀, ?_, ?_⟩
        · have hcompl : (Set.Ioi s₀)ᶜ = Set.Iio s₀ ∪ {s₀} := by
            ext y; simp [le_iff_lt_or_eq]
          have hcompl0 : (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Ioi s₀)ᶜ = 0 := by
            rw [hcompl]
            exact measure_union_null hIio_zero hsing
          have hsum := measureReal_add_measureReal_compl (s := Set.Ioi s₀)
            (μ := (μ : MeasureTheory.Measure (Set.Icc a b))) isOpen_Ioi.measurableSet
          rw [probReal_univ, measureReal_def, measureReal_def, hcompl0,
            ENNReal.toReal_zero, add_zero] at hsum
          exact hsum
        · have hτ_lt_b : τ < b := by
            refine lt_of_le_of_ne hτ_le_b fun hτb ↦ ?_
            have hs₀_top : s₀ = ⊤ := Subtype.ext (by simp [s₀, Set.Icc.coe_top, hτb])
            have huniv_eq : (Set.univ : Set (Set.Icc a b)) = Set.Iio s₀ ∪ {s₀} := by
              ext y
              simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, true_iff]
              rcases lt_or_eq_of_le (hs₀_top ▸ (le_top : y ≤ ⊤)) with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr heq
            have huniv0 : (μ : MeasureTheory.Measure (Set.Icc a b)) Set.univ = 0 := by
              rw [huniv_eq]
              exact measure_union_null hIio_zero hsing
            exact one_ne_zero (measure_univ.symm.trans huniv0)
          let rseq : ℕ → ℝ := fun n ↦ min b (τ + 1 / (n + 1 : ℝ))
          have hrseq_mem : ∀ n : ℕ, rseq n ∈ Set.Icc a b := fun n ↦
            ⟨le_min hab (by
              have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
              linarith), min_le_left _ _⟩
          have hrseq_gt : ∀ n : ℕ, τ < rseq n := fun n ↦
            lt_min hτ_lt_b (by
              have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
              linarith)
          have hsub : Set.Ioi s₀ ⊆ ⋃ n : ℕ, Set.Icc ⟨rseq n, hrseq_mem n⟩ ⊤ := by
            intro y hy
            have hy_gt : τ < (y : ℝ) := hy
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy_gt)
            refine mem_iUnion.2 ⟨n, Subtype.coe_le_coe.1 ?_, le_top⟩
            exact (min_le_right b (τ + 1 / (n + 1 : ℝ))).trans (by linarith)
          have hν0 : (ν : MeasureTheory.Measure (Set.Icc a b)) (Set.Ioi s₀) = 0 :=
            measure_mono_null hsub (measure_iUnion_null fun n ↦ hgt_τ_nu _ (hrseq_gt n))
          rw [measureReal_def, hν0, ENNReal.toReal_zero]
      · refine ⟨Set.Ici s₀, isClosed_Ici.measurableSet, IsUpperSet.Ici s₀, ?_, ?_⟩
        · have hcompl : (Set.Ici s₀)ᶜ = Set.Iio s₀ := Set.compl_Ici
          have hsum := measureReal_add_measureReal_compl (s := Set.Ici s₀)
            (μ := (μ : MeasureTheory.Measure (Set.Icc a b))) isClosed_Ici.measurableSet
          rw [probReal_univ, hcompl, measureReal_def, measureReal_def, hIio_zero,
            ENNReal.toReal_zero, add_zero] at hsum
          exact hsum
        · have hμ_pos : 0 < (μ : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc ⊥ s₀) :=
            lt_of_lt_of_le (pos_iff_ne_zero.2 hsing)
              (measure_mono (singleton_subset_iff.2 ⟨bot_le, le_rfl⟩))
          have hν_Icc0 : (ν : MeasureTheory.Measure (Set.Icc a b)) (Set.Icc s₀ ⊤) = 0 :=
            (hdisj s₀).resolve_left hμ_pos.ne'
          rw [measureReal_def, ← Set.Icc_top, hν_Icc0, ENNReal.toReal_zero]
    obtain ⟨I, hIm, hIu, hμI, hνI⟩ := hex_I
    have hle := ProbabilityTheory.orderedAffinity_le_one_sub_measureReal_upperSet μ ν hIm hIu
    linarith
  · obtain ⟨hε, hdom⟩ := lemma_straddle hs
    exact ⟨_, hε, hdom⟩

/-- **Theorem 3 (`\label{t:mmc}`): Univariate equivalence between global stability and the MMC.**
On `[a, b] ⊂ ℝ`, a stochastically monotone Markov kernel `P` is globally stable if and only if
it satisfies the monotone mixing condition. -/
theorem theorem_mmc {a b : ℝ} [Fact (a ≤ b)]
    {P : ProbabilityTheory.Kernel (Set.Icc a b) (Set.Icc a b)}
    [ProbabilityTheory.IsMarkovKernel P]
    (hP : ProbabilityTheory.IsStochasticallyMonotoneKernel P) :
    IsGloballyStable P ↔ SatisfiesMMC P := by
  refine (theorem_main_iff hP).trans ?_
  rw [satisfiesWMMC_iff_exists_orderedAffinity_pos, satisfiesMMC_iff_exists_isStraddlePoint]
  refine exists_congr fun n ↦ ?_
  rw [ProbabilityTheory.orderedAffinity_pos_iff]
  simpa only [ProbabilityTheory.coe_kernelEval] using
    prop_real (ProbabilityTheory.kernelEval (P ^ n) ⊤)
      (ProbabilityTheory.kernelEval (P ^ n) ⊥)

end UnivariateMMC

/-! ### Concrete Non-Degenerate Univariate Witness -/

section ConcreteWitness

/-- Midpoint `1 / 2` of the unit interval `[0, 1]`. -/
def unitIntervalMidpoint : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Constant reset Markov kernel on `[0, 1]` jumping to `unitIntervalMidpoint` in one step. -/
def resetKernel : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  ProbabilityTheory.Kernel.const (Set.Icc (0 : ℝ) 1)
    (MeasureTheory.Measure.dirac unitIntervalMidpoint)

instance instIsMarkovKernelResetKernel : ProbabilityTheory.IsMarkovKernel resetKernel :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel
    (ProbabilityTheory.Kernel.const (Set.Icc (0 : ℝ) 1)
      (MeasureTheory.Measure.dirac unitIntervalMidpoint)))

/-- `resetKernel` is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_resetKernel :
    ProbabilityTheory.IsStochasticallyMonotoneKernel resetKernel :=
  ProbabilityTheory.isStochasticallyMonotoneKernel_const _

/-- `resetKernel` satisfies the monotone mixing condition at `n = 1` with straddle point
`unitIntervalMidpoint`. -/
theorem satisfiesMMC_resetKernel :
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨by norm_num⟩
    SatisfiesMMC resetKernel := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨by norm_num⟩
  refine ⟨1, unitIntervalMidpoint, ?_, ?_⟩
  · simp [resetKernel, pow_one]
  · simp [resetKernel, pow_one]

/-- `resetKernel` is globally stable by `theorem_mmc`. -/
theorem isGloballyStable_resetKernel : IsGloballyStable resetKernel := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨by norm_num⟩
  exact (theorem_mmc isStochasticallyMonotoneKernel_resetKernel).2 satisfiesMMC_resetKernel

end ConcreteWitness

end Papers.arxiv_2609_33900
