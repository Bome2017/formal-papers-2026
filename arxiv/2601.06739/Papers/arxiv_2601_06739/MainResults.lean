module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Munoz George, Humberto
   Muñoz-George, Kevin Muñoz George, "Probabilities of random monomial ideals associated to
   large graphs", arXiv:2601.06739, https://arxiv.org/abs/2601.06739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06739.EmptyAndCycleMoments
public import Papers.arxiv_2601_06739.TrianglePairMoments

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Asymptotic Probabilities for Random Monomial Ideals of Large Erdős–Rényi Graphs

This module proves all main asymptotic theorems and corollaries of the paper for Erdős–Rényi
random edge ideals $I(\mathcal{G})$ and vertex-cover ideals $I_c(\mathcal{G})$ under
`ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)`, together with explicit intended-domain
non-vacuity witnesses for every asymptotic parameter regime:

1. **Normality of random edge ideals** (`tendsto_prob_isNormalIdeal_edgeIdeal_one`,
   `tendsto_prob_isNormalIdeal_edgeIdeal_zero`, `mul_one_sub_rpow_three_halves_le`):
   $\mathbb{P}(I(\mathcal{G})\text{ is normal}) \to 1$ when $p = o(1/n)$ and $\to 0$ when
   $1/n = o(p(1-p)^{3/2})$.
2. **Normality of random vertex-cover ideals** (`tendsto_prob_isNormalIdeal_coverIdeal_one`,
   `tendsto_prob_not_isNormalIdeal_coverIdeal_and_indepNum_le_two_zero`):
   $\mathbb{P}(I_c(\mathcal{G})\text{ is normal}) \to 1$ when $p = o(1/n)$, and
   $\mathbb{P}(I_c(\mathcal{G})\text{ is not normal} \land \beta_0(\mathcal{G}) \le 2) \to 0$
   when $1 - p = o(1/n)$.
3. **Krull dimension threshold and concentration** (`tendsto_prob_le_ringKrullDim_edgeIdeal_zero`,
   `tendsto_prob_le_ringKrullDim_edgeIdeal_one`, `tendsto_prob_ringKrullDim_edgeIdeal_eq_one`):
   $n^{-2/(t-1)}$ is a threshold function for $q = 1 - p$ with respect to
   $\dim(S/I(\mathcal{G})) \ge t$ for every integer $t > 1$, and
   $\mathbb{P}(\dim(S/I(\mathcal{G})) = t) \to 1$ whenever
   $n^{-2/(t-1)} \ll q \ll n^{-2/t}$.
4. **Asymptotic upper bounds for regularity and $v$-number**
   (`tendsto_prob_polyReg_edgeIdeal_le_sub_one`, `tendsto_prob_vNumber_edgeIdeal_le_sub_one`,
   `tendsto_prob_vNumberNat_edgeIdeal_le_sub_one`):
   for every integer $t > 1$, if $q = o(n^{-2/(t-1)})$ then both
   $\mathrm{reg}(S/I(\mathcal{G})) \le t - 1$ and $\mathrm{v}(I(\mathcal{G})) \le t - 1$ hold
   asymptotically almost surely.
5. **Non-vacuity witnesses for all parameter regimes**:
   explicit sequences `p : ℕ → unitInterval` inhabiting each asymptotic regime, including the
   two-sided Krull-dimension concentration window $n^{-2/(t-1)} \ll q \ll n^{-2/t}$ for every
   $t > 1$.

## Main declarations

- `Papers.arxiv_2601_06739.tendsto_prob_isNormalIdeal_edgeIdeal_one`
- `Papers.arxiv_2601_06739.tendsto_prob_isNormalIdeal_edgeIdeal_zero`
- `Papers.arxiv_2601_06739.mul_one_sub_rpow_three_halves_le`
- `Papers.arxiv_2601_06739.tendsto_prob_isNormalIdeal_coverIdeal_one`
- `Papers.arxiv_2601_06739.tendsto_prob_not_isNormalIdeal_coverIdeal_and_indepNum_le_two_zero`
- `Papers.arxiv_2601_06739.tendsto_prob_le_ringKrullDim_edgeIdeal_zero`
- `Papers.arxiv_2601_06739.tendsto_prob_le_ringKrullDim_edgeIdeal_one`
- `Papers.arxiv_2601_06739.tendsto_prob_ringKrullDim_edgeIdeal_eq_one`
- `Papers.arxiv_2601_06739.tendsto_prob_polyReg_edgeIdeal_le_sub_one`
- `Papers.arxiv_2601_06739.tendsto_prob_vNumber_edgeIdeal_le_sub_one`
- `Papers.arxiv_2601_06739.tendsto_prob_vNumberNat_edgeIdeal_le_sub_one`
- `Papers.arxiv_2601_06739.exists_regime_subcritical_inv_n`
- `Papers.arxiv_2601_06739.exists_regime_supercritical_pq_three_halves`
- `Papers.arxiv_2601_06739.exists_regime_krull_window`

## Source correspondence

- `\label{Theorem: Main theorem normality 1}`:
  `tendsto_prob_isNormalIdeal_edgeIdeal_one`, `tendsto_prob_isNormalIdeal_edgeIdeal_zero`.
- Remark after `\label{Theorem: Main theorem normality 1}`: `mul_one_sub_rpow_three_halves_le`.
- `\label{Theorem: Main theorem normality 3}`: `tendsto_prob_isNormalIdeal_coverIdeal_one`.
- `\label{Theorem: Main theorem normality 2}`:
  `tendsto_prob_not_isNormalIdeal_coverIdeal_and_indepNum_le_two_zero`.
- `\label{Theorem: Main resul Krull}`:
  `tendsto_prob_le_ringKrullDim_edgeIdeal_zero`, `tendsto_prob_le_ringKrullDim_edgeIdeal_one`.
- `\label{Corollary: Main theorem Krull}`: `tendsto_prob_ringKrullDim_edgeIdeal_eq_one`.
- `\label{Corollary: Main result regularity}`: `tendsto_prob_polyReg_edgeIdeal_le_sub_one`.
- `\label{Corollary: Main result v number}`:
  `tendsto_prob_vNumber_edgeIdeal_le_sub_one`, `tendsto_prob_vNumberNat_edgeIdeal_le_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Asymptotics Topology

namespace Papers.arxiv_2601_06739

/-! ### 1. Asymptotic Normality of Random Edge and Cover Ideals -/

section NormalityResults

/-- Elementary parameter comparison $p (1 - p)^{3/2} \le p$ for $p \in [0, 1]$. -/
theorem mul_one_sub_rpow_three_halves_le (p : unitInterval) :
    (p : ℝ) * (1 - (p : ℝ)) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hq0 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hq1 : 1 - (p : ℝ) ≤ 1 := unitInterval.one_sub_le_one p
  have hr : (1 - (p : ℝ)) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hq0 hq1 (by norm_num)
  calc
    (p : ℝ) * (1 - (p : ℝ)) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hr hp0
    _ = (p : ℝ) := mul_one _

/-- Subcritical normality of random edge ideals: if $p(n) = o(1/n)$, then
$\mathbb{P}(I(\mathcal{G})\text{ is normal}) \to 1$ as $n \to \infty$. -/
theorem tendsto_prob_isNormalIdeal_edgeIdeal_one (K : Type*) [Field K] (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | (G.edgeIdeal K).IsNormalIdeal})
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_erdosRenyiMeasure_isAcyclic p hp) tendsto_const_nhds
    (fun n ↦ measureReal_mono (fun G hG ↦ by
      by_contra hnot
      exact not_isAcyclic_of_not_isNormalIdeal_edgeIdeal K hnot hG) (measure_ne_top _ _))
    (fun _ ↦ measureReal_le_one)

/-- Supercritical non-normality of random edge ideals: if $1/n = o(p(n)(1 - p(n))^{3/2})$, then
$\mathbb{P}(I(\mathcal{G})\text{ is normal}) \to 0$ as $n \to \infty$. -/
theorem tendsto_prob_isNormalIdeal_edgeIdeal_zero (K : Type*) [Field K] (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (1 : ℝ) / n) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | (G.edgeIdeal K).IsNormalIdeal})
      Filter.atTop (nhds 0) := by
  have hsub : ∀ n : ℕ,
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | (G.edgeIdeal K).IsNormalIdeal} ≤
        1 - (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G} := by
    intro n
    let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)
    have hmono : μ.real {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G} ≤
        μ.real {G : SimpleGraph (Fin n) | ¬ (G.edgeIdeal K).IsNormalIdeal} :=
      measureReal_mono
        (fun G hG ↦ not_isNormalIdeal_edgeIdeal_of_zero_lt_inducedSubgraphCount_graphT K hG)
        (measure_ne_top _ _)
    have hcompl := probReal_compl_eq_one_sub (μ := μ)
      (s := {G : SimpleGraph (Fin n) | (G.edgeIdeal K).IsNormalIdeal})
      (Set.toFinite _).measurableSet
    change μ.real {G : SimpleGraph (Fin n) | ¬ (G.edgeIdeal K).IsNormalIdeal} =
      1 - μ.real {G : SimpleGraph (Fin n) | (G.edgeIdeal K).IsNormalIdeal} at hcompl
    linarith
  have hlim : Filter.Tendsto
      (fun n ↦ 1 - (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G})
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_prob_inducedSubgraphCount_graphT_one p hp)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hsub hlim

/-- Subcritical normality of random vertex-cover ideals: if $p(n) = o(1/n)$, then
$\mathbb{P}(I_c(\mathcal{G})\text{ is normal}) \to 1$ as $n \to \infty$. -/
theorem tendsto_prob_isNormalIdeal_coverIdeal_one (K : Type*) [Field K] (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | (G.coverIdeal K).IsNormalIdeal})
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_erdosRenyiMeasure_isAcyclic p hp) tendsto_const_nhds
    (fun n ↦ measureReal_mono
      (fun G hG ↦ isNormalIdeal_coverIdeal_of_isAcyclic K hG) (measure_ne_top _ _))
    (fun _ ↦ measureReal_le_one)

/-- Dense-regime non-normality vanishing for random vertex-cover ideals on graphs with
$\beta_0(\mathcal{G}) \le 2$: if $1 - p(n) = o(1/n)$, then
$\mathbb{P}(I_c(\mathcal{G})\text{ is not normal} \land \beta_0(\mathcal{G}) \le 2) \to 0$. -/
theorem tendsto_prob_not_isNormalIdeal_coverIdeal_and_indepNum_le_two_zero (K : Type*) [Field K]
    (p : ℕ → unitInterval)
    (hq : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | ¬ (G.coverIdeal K).IsNormalIdeal ∧ G.indepNum ≤ 2})
      Filter.atTop (nhds 0) := by
  let q : ℕ → unitInterval := fun n ↦ unitInterval.symm (p n)
  have hq_o : (fun n : ℕ ↦ (q n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
    simpa [q, unitInterval.coe_symm_eq] using hq
  have hle : ∀ n : ℕ,
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | ¬ (G.coverIdeal K).IsNormalIdeal ∧ G.indepNum ≤ 2} ≤
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) (q n)).real
          {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} := by
    intro n
    have hsub : (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | ¬ (G.coverIdeal K).IsNormalIdeal ∧ G.indepNum ≤ 2} ≤
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | ¬ Gᶜ.IsAcyclic} :=
      measureReal_mono
        (fun G hG ↦ not_isAcyclic_compl_of_not_isNormalIdeal_coverIdeal_and_indepNum_le_two K hG)
        (measure_ne_top _ _)
    have hm_compl : Measurable (Compl.compl : SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
      fun _ _ ↦ (Set.toFinite _).measurableSet
    have hm_set : MeasurableSet {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} :=
      (Set.toFinite _).measurableSet
    have hpre : {G : SimpleGraph (Fin n) | ¬ Gᶜ.IsAcyclic} =
        Compl.compl ⁻¹' {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} := rfl
    have hmap : (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | ¬ Gᶜ.IsAcyclic} =
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) (q n)).real
          {G : SimpleGraph (Fin n) | ¬ G.IsAcyclic} := by
      rw [hpre, measureReal_def, ← Measure.map_apply hm_compl hm_set,
        ProbabilityTheory.erdosRenyiMeasure_map_compl, ← measureReal_def]
    exact hsub.trans_eq hmap
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle
    (tendsto_erdosRenyiMeasure_not_isAcyclic q hq_o)

end NormalityResults

/-! ### 2. Krull Dimension Threshold and Concentration -/

section KrullDimensionResults

/-- Subcritical Krull dimension threshold: for any integer $t > 1$, if
$1 - p(n) = o(n^{-2/(t-1)})$, then $\mathbb{P}(\dim(S/I(\mathcal{G})) \ge t) \to 0$. -/
theorem tendsto_prob_le_ringKrullDim_edgeIdeal_zero (K : Type*) [Field K] (t : ℕ) (ht : 1 < t)
    (p : ℕ → unitInterval)
    (hq : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)})
      Filter.atTop (nhds 0) := by
  have heq : ∀ n : ℕ,
      {G : SimpleGraph (Fin n) |
          (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)} =
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G} := by
    intro n; ext G
    exact le_ringKrullDim_quotient_edgeIdeal_iff K t G
  simpa only [heq] using tendsto_prob_inducedSubgraphCount_graphEt_zero t ht p hq

/-- Supercritical Krull dimension threshold: for any integer $t > 1$, if
$n^{-2/(t-1)} = o(1 - p(n))$, then $\mathbb{P}(\dim(S/I(\mathcal{G})) \ge t) \to 1$. -/
theorem tendsto_prob_le_ringKrullDim_edgeIdeal_one (K : Type*) [Field K] (t : ℕ) (ht : 1 < t)
    (p : ℕ → unitInterval)
    (hq : (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ 1 - (p n : ℝ))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)})
      Filter.atTop (nhds 1) := by
  have heq : ∀ n : ℕ,
      {G : SimpleGraph (Fin n) |
          (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)} =
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G} := by
    intro n; ext G
    exact le_ringKrullDim_quotient_edgeIdeal_iff K t G
  simpa only [heq] using tendsto_prob_inducedSubgraphCount_graphEt_one t ht p hq

/-- Krull dimension concentration: for any integer $t > 1$, if $1 - p(n) = o(n^{-2/t})$ and
$n^{-2/(t-1)} = o(1 - p(n))$, then $\mathbb{P}(\dim(S/I(\mathcal{G})) = t) \to 1$. -/
theorem tendsto_prob_ringKrullDim_edgeIdeal_eq_one (K : Type*) [Field K] (t : ℕ) (ht : 1 < t)
    (p : ℕ → unitInterval)
    (hq_upper : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / (t : ℝ))))
    (hq_lower : (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ 1 - (p n : ℝ))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K) = (t : WithBot ℕ∞)})
      Filter.atTop (nhds 1) := by
  have hq_succ : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / (((t + 1 : ℕ) : ℝ) - 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using hq_upper
  have h1 := tendsto_prob_le_ringKrullDim_edgeIdeal_one K t ht p hq_lower
  have h0 := tendsto_prob_le_ringKrullDim_edgeIdeal_zero K (t + 1) (by omega) p hq_succ
  have hdiff : ∀ n : ℕ,
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K) = (t : WithBot ℕ∞)} =
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
            {G : SimpleGraph (Fin n) |
              (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)} -
          (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
            {G : SimpleGraph (Fin n) |
              ((t + 1 : ℕ) : WithBot ℕ∞) ≤
                ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)} := by
    intro n
    let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)
    let A : Set (SimpleGraph (Fin n)) :=
      {G | (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)}
    let B : Set (SimpleGraph (Fin n)) :=
      {G | ((t + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K)}
    have hBA : B ⊆ A := fun G hG ↦ by
      have hle : (t : WithBot ℕ∞) ≤ ((t + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.le_succ t
      exact hle.trans hG
    have hset : {G : SimpleGraph (Fin n) |
        ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K) = (t : WithBot ℕ∞)} = A \ B := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A, B,
        le_ringKrullDim_quotient_edgeIdeal_iff K, ringKrullDim_quotient_edgeIdeal_eq_iff K]
    change μ.real _ = μ.real A - μ.real B
    rw [hset]
    exact measureReal_sdiff (μ := μ) hBA (Set.toFinite B).measurableSet
  simp_rw [hdiff]
  simpa using h1.sub h0

end KrullDimensionResults

/-! ### 3. Asymptotic Regularity and $v$-Number Bounds -/

section RegularityAndVNumberResults

private lemma tendsto_prob_of_not_le_indepNum {t : ℕ} (ht : 1 < t) (p : ℕ → unitInterval)
    (hq : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1))))
    (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop)
    (hP : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ t ≤ G.indepNum → P n G) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | P n G})
      Filter.atTop (nhds 1) := by
  have hlow_lim : Filter.Tendsto
      (fun n ↦ 1 - (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G})
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_prob_inducedSubgraphCount_graphEt_zero t ht p hq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)
  have hcompl := probReal_compl_eq_one_sub (μ := μ)
    (s := {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount (graphEt t) G})
    (Set.toFinite _).measurableSet
  rw [← hcompl]
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  have hnot_indep : ¬ t ≤ G.indepNum := by
    rwa [le_indepNum_iff_zero_lt_inducedSubgraphCount_graphEt]
  exact hP n G hnot_indep

/-- Asymptotic regularity upper bound: for any integer $t > 1$, if
$1 - p(n) = o(n^{-2/(t-1)})$, then $\mathbb{P}(\mathrm{reg}(S/I(\mathcal{G})) \le t - 1) \to 1$.
-/
theorem tendsto_prob_polyReg_edgeIdeal_le_sub_one (K : Type) [Field K] (t : ℕ) (ht : 1 < t)
    (p : ℕ → unitInterval)
    (hq : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (G.edgeIdeal K)
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K
              ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K).symm ▸
                MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal K
                  G.indepLowerSet).isMonomialIdeal)) ≤
            (((t - 1 : ℕ) : ℤ) : WithBot ℤ)})
      Filter.atTop (nhds 1) :=
  tendsto_prob_of_not_le_indepNum ht p hq _ fun _ _ hnot ↦
    polyReg_edgeIdeal_le_sub_one_of_not_le_indepNum K (by omega) hnot

/-- Asymptotic $v$-number upper bound in `ℕ∞`: for any integer $t > 1$, if
$1 - p(n) = o(n^{-2/(t-1)})$, then $\mathbb{P}(\mathrm{v}(I(\mathcal{G})) \le t - 1) \to 1$. -/
theorem tendsto_prob_vNumber_edgeIdeal_le_sub_one (K : Type*) [Field K] (t : ℕ) (ht : 1 < t)
    (p : ℕ → unitInterval)
    (hq : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | (G.edgeIdeal K).vNumber ≤ ((t - 1 : ℕ) : ℕ∞)})
      Filter.atTop (nhds 1) :=
  tendsto_prob_of_not_le_indepNum ht p hq _ fun _ _ hnot ↦
    vNumber_edgeIdeal_le_sub_one_of_not_le_indepNum K (by omega) hnot

/-- Asymptotic $v$-number upper bound in `ℕ`: for any integer $t > 1$, if
$1 - p(n) = o(n^{-2/(t-1)})$, then $\mathbb{P}(\mathrm{v}_{\mathbb{N}}(I(\mathcal{G})) \le t - 1)
\to 1$. -/
theorem tendsto_prob_vNumberNat_edgeIdeal_le_sub_one (K : Type*) [Field K] (t : ℕ) (ht : 1 < t)
    (p : ℕ → unitInterval)
    (hq : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1)))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | (G.edgeIdeal K).vNumberNat ≤ t - 1})
      Filter.atTop (nhds 1) :=
  tendsto_prob_of_not_le_indepNum ht p hq _ fun _ _ hnot ↦
    vNumberNat_edgeIdeal_le_sub_one_of_not_le_indepNum K (by omega) hnot

end RegularityAndVNumberResults

/-! ### 4. Intended-Domain Non-Vacuity Witnesses for All Parameter Regimes -/

section ParameterRegimeWitnesses

/-- Non-vacuity of the subcritical regime $p(n) = o(1/n)$ (and, by complementation, $q(n) = o(1/n)$)
witnessed by $p(n) = 1 / (n^2 + 1) \in (0, 1]$. -/
theorem exists_regime_subcritical_inv_n :
    ∃ p : ℕ → unitInterval,
      (∀ n : ℕ, 0 < (p n : ℝ)) ∧
      (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  refine ⟨fun n ↦ ⟨(1 : ℝ) / ((n : ℝ) ^ 2 + 1), by positivity, by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith
    exact (div_le_one (by positivity)).mpr h1⟩, fun n ↦ by positivity, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by have := (le_max_right N 1).trans hn; omega : 0 < n)
  have h1c : 1 / c < (n : ℝ) := hN.trans_le hN_le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hcn : 1 < c * (n : ℝ) := (div_lt_iff₀ hc).mp h1c |> fun h ↦ by linarith
  have hsq : (n : ℝ) < c * ((n : ℝ) ^ 2 + 1) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  calc
    (1 : ℝ) = (n : ℝ) / (n : ℝ) := (div_self hn_pos.ne').symm
    _ ≤ (c * ((n : ℝ) ^ 2 + 1)) / (n : ℝ) := div_le_div_of_nonneg_right hsq.le hn_pos.le
    _ = c * (1 / (n : ℝ)) * ((n : ℝ) ^ 2 + 1) := by ring

/-- Non-vacuity of the supercritical regime $1/n = o(p(n) (1 - p(n))^{3/2})$, witnessed by the
constant sequence $p(n) = 1/2$. -/
theorem exists_regime_supercritical_pq_three_halves :
    ∃ p : ℕ → unitInterval,
      (∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) ∧
      (fun n : ℕ ↦ (1 : ℝ) / n) =o[Filter.atTop]
        (fun n : ℕ ↦ (p n : ℝ) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2)) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨fun _ ↦ p₀, fun _ ↦ by constructor <;> norm_num [p₀], ?_⟩
  have hc_pos : (0 : ℝ) < (p₀ : ℝ) * (1 - (p₀ : ℝ)) ^ ((3 : ℝ) / 2) := by
    have h1 : (0 : ℝ) < (p₀ : ℝ) := by norm_num [p₀]
    have h2 : (0 : ℝ) < 1 - (p₀ : ℝ) := by norm_num [p₀]
    positivity
  rw [Asymptotics.isLittleO_const_iff hc_pos.ne']
  simpa [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma isLittleO_nat_rpow {a b : ℝ} (hab : a < b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact absurd h0 (Real.rpow_pos_of_pos hn_pos b).ne')]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(b - a)))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [neg_sub, Real.rpow_sub hn_pos]

/-- Non-vacuity of the Krull-dimension concentration window
$n^{-2/(t-1)} \ll 1 - p(n) \ll n^{-2/t}$ for every integer $t > 1$, witnessed by
$1 - p(n) = (n + 2)^{-\alpha}$ with $\alpha = \frac{1}{t} + \frac{1}{t - 1}$. -/
theorem exists_regime_krull_window (t : ℕ) (ht : 1 < t) :
    ∃ p : ℕ → unitInterval,
      (∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) ∧
      (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / (t : ℝ))) ∧
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / ((t : ℝ) - 1))) =o[Filter.atTop]
        (fun n : ℕ ↦ 1 - (p n : ℝ)) := by
  let α : ℝ := (1 : ℝ) / (t : ℝ) + (1 : ℝ) / ((t : ℝ) - 1)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have htR : (1 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    linarith
  have hα_pos : 0 < α := by positivity
  have hlt : (1 : ℝ) / (t : ℝ) < (1 : ℝ) / ((t : ℝ) - 1) :=
    one_div_lt_one_div_of_lt ht1_pos (by linarith)
  have hα_gt : (2 : ℝ) / (t : ℝ) < α := by
    have h2t : (2 : ℝ) / (t : ℝ) = (1 : ℝ) / (t : ℝ) + (1 : ℝ) / (t : ℝ) := by ring
    dsimp only [α]; linarith
  have hα_lt : α < (2 : ℝ) / ((t : ℝ) - 1) := by
    have h2t1 : (2 : ℝ) / ((t : ℝ) - 1) =
        (1 : ℝ) / ((t : ℝ) - 1) + (1 : ℝ) / ((t : ℝ) - 1) := by ring
    dsimp only [α]; linarith
  let q : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ α
  have hq_bounds : ∀ n : ℕ, 0 < q n ∧ q n < 1 := fun n ↦ by
    have hbase : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrpow : (1 : ℝ) < ((n : ℝ) + 2) ^ α := Real.one_lt_rpow hbase hα_pos
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr hrpow⟩
  let p : ℕ → unitInterval := fun n ↦
    ⟨1 - q n, by linarith [(hq_bounds n).2], by linarith [(hq_bounds n).1]⟩
  have hp_sub : ∀ n : ℕ, 1 - (p n : ℝ) = q n := fun n ↦ by simp [p]
  refine ⟨p, fun n ↦ ⟨by linarith [(hq_bounds n).2], by linarith [(hq_bounds n).1]⟩, ?_, ?_⟩
  · simp_rw [hp_sub]
    have hcomp := isLittleO_nat_rpow (a := -α) (b := -((2 : ℝ) / (t : ℝ))) (by linarith)
    have hq_le : (fun n : ℕ ↦ q n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (hq_bounds n).1.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul,
        Real.rpow_neg hn_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le (by linarith) hα_pos.le)
    refine (hq_le.trans_isLittleO hcomp).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.rpow_neg hn_pos.le, one_div]
  · simp_rw [hp_sub]
    have hcomp :=
      isLittleO_nat_rpow (a := -((2 : ℝ) / ((t : ℝ) - 1))) (b := -α) (by linarith)
    have hpow_le : (fun n : ℕ ↦ (n : ℝ) ^ (-α)) =O[Filter.atTop] (fun n : ℕ ↦ q n) := by
      refine Asymptotics.IsBigO.of_bound ((3 : ℝ) ^ α) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Real.norm_of_nonneg (hq_bounds n).1.le, Real.rpow_neg hn_pos.le]
      have hmul : ((n : ℝ) + 2) ^ α ≤ (3 : ℝ) ^ α * (n : ℝ) ^ α := by
        rw [← Real.mul_rpow (by norm_num) hn_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le
      dsimp only [q]
      rw [← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      have hpos3 : 0 < ((n : ℝ) + 2) ^ α := by positivity
      calc
        (1 : ℝ) = ((n : ℝ) + 2) ^ α / ((n : ℝ) + 2) ^ α := (div_self hpos3.ne').symm
        _ ≤ ((3 : ℝ) ^ α * (n : ℝ) ^ α) / ((n : ℝ) + 2) ^ α :=
            div_le_div_of_nonneg_right hmul hpos3.le
        _ = (3 : ℝ) ^ α * (1 / ((n : ℝ) + 2) ^ α) * (n : ℝ) ^ α := by ring
    refine (hcomp.trans_isBigO hpow_le).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.rpow_neg hn_pos.le, one_div]

end ParameterRegimeWitnesses

end Papers.arxiv_2601_06739

end
