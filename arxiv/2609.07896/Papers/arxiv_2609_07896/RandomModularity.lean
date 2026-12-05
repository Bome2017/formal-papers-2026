module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_07896.AdditiveStability
public import Papers.arxiv_2609_07896.PlantedModularity
public import Papers.arxiv_2609_07896.RandomGraphConcentration
public import Papers.arxiv_2609_07896.RelativeStability

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Asymptotic Modularity of Random and Planted Partition Graphs

This module formalizes the main probabilistic modularity theorems of Mikhail Koshelev,
*Modularity in planted partition model* (`arXiv:2609.07896`):

1. **Corresponding Random Graph Bridge**: exact law equality between `plantedPartition n k p q`
   (`G(n, k, p, q)`) and `correspondingRandomGraph (plantedExpectedWeight n k p q)`.
2. **Modularity Convergence for Corresponding Random Graphs**: for any sequence of
   `(n, d_n, λ_n)`-weighted graphs with weights in `[0, 1]`, `d_n = ω(√n)`, and
   `limsup (λ_n / d_n) < 1`, `|q*(H_n) - q*(H'_n)| → 0` almost surely (for both arbitrary
   marginal couplings and the canonical `Measure.infinitePi` product space).
3. **Asymptotic Modularity Bounds for `G(n, k, p, q)`**: explicit boundedness guards for
   `Filter.liminf` and `Filter.limsup`, the repaired almost-sure `liminf`/`limsup` modularity
   bounds (under a summable exponential tail `∑ exp(-C n_i k_i) < ∞` and under injective vertex
   counts `n_i * k_i`), and convergence in probability under `n_i * k_i → ∞`.
4. **Sharp Asymptotic Modularity in the Dense-Cluster Regime**: almost-sure equality of
   `limsup` and `liminf` of `q*(G(n_i, k_i, p_i, q_i))` with
   `((n_i - 1)p_i - n_i q_i) / ((n_i - 1)p_i + (n_i k_i - k_i)q_i)` when `k_i → ∞` and
   `(n_i - 2)p_i > n_i q_i`, together with convergence in probability without the summability
   hypothesis.

## Main declarations

- `plantedPartition_eq_correspondingRandomGraph`.
- `tendsto_div_sqrt_atTop_of_isLittleO`.
- `ae_tendsto_abs_modularity_sub_graphModularity`,
  `ae_tendsto_abs_modularity_sub_graphModularity_infinitePi`.
- `plantedModularityLowerBound`, `plantedModularityUpperBound`.
- `ae_eventually_graphModularity_plantedPartition_bounds`,
  `ae_liminf_limsup_graphModularity_plantedPartition`,
  `ae_liminf_limsup_graphModularity_plantedPartition_infinitePi`,
  `ae_liminf_limsup_graphModularity_plantedPartition_of_injective`,
  `ae_liminf_limsup_graphModularity_plantedPartition_infinitePi_of_injective`,
  `tendsto_measureReal_plantedPartition_modularity_bounds`,
  `tendsto_measureReal_plantedPartition_not_modularity_bounds`.
- `ae_limsup_liminf_graphModularity_plantedPartition_eq`,
  `ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi`,
  `ae_limsup_liminf_graphModularity_plantedPartition_eq_of_injective`,
  `ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi_of_injective`,
  `tendsto_measureReal_plantedPartition_abs_sub_sectionOne`.

## Source correspondence

`main.tex`:
- Theorem 3.1 (`\label{ProbMain}`, `main.tex:246-255`) and Section 3.3 (`\label{mproof}`,
  `main.tex:397-436`): `ae_tendsto_abs_modularity_sub_graphModularity`,
  `ae_tendsto_abs_modularity_sub_graphModularity_infinitePi`.
- Section 4 corresponding random graph bridge (`main.tex:440-452`, `497`):
  `plantedPartition_eq_correspondingRandomGraph`.
- Theorem 1.1 (`\label{main}`, `main.tex:129-142`): `plantedModularityLowerBound`,
  `plantedModularityUpperBound`, `ae_liminf_limsup_graphModularity_plantedPartition`,
  `ae_liminf_limsup_graphModularity_plantedPartition_infinitePi`,
  `ae_liminf_limsup_graphModularity_plantedPartition_of_injective`,
  `tendsto_measureReal_plantedPartition_modularity_bounds`.
- Corollary 1.1 (`main.tex:152-162`): `ae_limsup_liminf_graphModularity_plantedPartition_eq`,
  `ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi`,
  `ae_limsup_liminf_graphModularity_plantedPartition_eq_of_injective`,
  `tendsto_measureReal_plantedPartition_abs_sub_sectionOne`.

## Formalization notes

In `main.tex:129-142` (Theorem 1.1) and `main.tex:152-162` (Corollary 1.1), the hypotheses
`n_i * k_i → ∞` and `k_i → ∞` alone do not prevent sub-logarithmic repetition of parameters
`(n_i, k_i, p_i, q_i)` along which independent graphs fail concentration infinitely often by the
second Borel–Cantelli lemma (see `README.md#formalization-notes`). Consequently, the
almost-sure `liminf`/`limsup` statements here assume
`∃ C > 0, Summable (fun i ↦ exp (-C * n_i * k_i))` (or the sufficient condition
`Function.Injective (fun i ↦ n_i * k_i)`), while convergence in probability
(`tendsto_measureReal_plantedPartition_modularity_bounds` and
`tendsto_measureReal_plantedPartition_abs_sub_sectionOne`) holds under the verbatim divergence
hypotheses.
-/

public section

namespace Papers.arxiv_2609_07896

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval
  WeightedGraph
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Corresponding Random Graph Bridge for `G(n, k, p, q)` -/

section PlantedBridge

private lemma inhomogeneousWeight_congr_offDiag {V : Type*} [Fintype V]
    {p₁ p₂ : Sym2 V → unitInterval} (h : ∀ e, ¬ e.IsDiag → p₁ e = p₂ e)
    (G : SimpleGraph V) :
    inhomogeneousWeight p₁ G = inhomogeneousWeight p₂ G := by
  classical
  rw [inhomogeneousWeight_def, inhomogeneousWeight_def]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [h e (mem_nonDiagSym2Finset_iff.mp he)]

private lemma inhomogeneousRandomMeasure_congr_offDiag {V : Type*} [Fintype V]
    {p₁ p₂ : Sym2 V → unitInterval} (h : ∀ e, ¬ e.IsDiag → p₁ e = p₂ e) :
    inhomogeneousRandomMeasure V p₁ = inhomogeneousRandomMeasure V p₂ := by
  classical
  ext A
  rw [inhomogeneousRandomMeasure_apply, inhomogeneousRandomMeasure_apply]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  dsimp only [Set.indicator]
  split_ifs
  · rw [inhomogeneousWeight_congr_offDiag h G]
  · rfl

/-- The equal-cluster planted partition model `G(n, k, p, q)` coincides in law with the
corresponding random graph of the expected weighted graph `H(n, k, p, q)`. -/
theorem plantedPartition_eq_correspondingRandomGraph (n k : ℕ) (p q : unitInterval) :
    plantedPartition n k p q =
      correspondingRandomGraph (plantedExpectedWeight n k p q)
        (plantedExpectedWeight_comm n k p q)
        (isGraphWeight_plantedExpectedWeight p.2.1 q.2.1).nonneg
        (plantedExpectedWeight_le_one p.2.2 q.2.2) := by
  rw [plantedPartition_def, correspondingRandomGraph_def]
  refine inhomogeneousRandomMeasure_congr_offDiag fun e he ↦ ?_
  induction e using Sym2.ind with | _ i j =>
  have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he
  apply Subtype.ext
  simp [plantedPartitionEdgeProb_mk, correspondingRandomEdgeProb_mk, plantedExpectedWeight_def,
    hij]
  split_ifs <;> rfl

end PlantedBridge

/-! ### 2. Asymptotic Growth Bridge and Random Graph Modularity Convergence -/

section RandomGraphConvergence

/-- If `d` is eventually nonnegative and `√N_n = o(d_n)`, then `d_n / √N_n → ∞`. -/
theorem tendsto_div_sqrt_atTop_of_isLittleO {N : ℕ → ℕ} {d : ℕ → ℝ}
    (hN : ∀ᶠ n in atTop, 1 ≤ N n) (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_omega : (fun n : ℕ ↦ Real.sqrt (N n : ℝ)) =o[atTop] d) :
    Tendsto (fun n ↦ d n / Real.sqrt (N n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let B : ℝ := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have ho := (Asymptotics.isLittleO_iff.mp hd_omega) (inv_pos.mpr hB)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hN.and (hd_nn.and ho))
  refine ⟨M, fun n hn ↦ ?_⟩
  rcases hM n hn with ⟨hNn, hdnn, hbd⟩
  have hsqrt_pos : 0 < Real.sqrt (N n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNn)
  rw [Real.norm_of_nonneg hsqrt_pos.le, Real.norm_of_nonneg hdnn] at hbd
  have hmul : B * Real.sqrt (N n : ℝ) ≤ d n := by
    have h1 := mul_le_mul_of_nonneg_left hbd hB.le
    rwa [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul] at h1
  exact (le_max_left b 1).trans ((le_div_iff₀ hsqrt_pos).mpr hmul)

private lemma tendsto_sqrt_div_zero_of_div_atTop {N : ℕ → ℕ} {d : ℕ → ℝ}
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (N n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ Real.sqrt (Real.sqrt (N n : ℝ) / d n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ (d n / Real.sqrt (N n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hd
  have heq : (fun n ↦ Real.sqrt (Real.sqrt (N n : ℝ) / d n)) =
      fun n ↦ Real.sqrt ((d n / Real.sqrt (N n : ℝ))⁻¹) := by
    ext n; rw [inv_div]
  rw [heq]
  simpa using hinv.sqrt

private lemma tendsto_six_mul_div_one_sub_sq_zero {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ 6 * δ n / (1 - δ n) ^ 2) atTop (𝓝 0) := by
  have hnum : Tendsto (fun n ↦ 6 * δ n) atTop (𝓝 (6 * 0)) := tendsto_const_nhds.mul hδ
  have hden : Tendsto (fun n ↦ (1 - δ n) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    ((tendsto_const_nhds.sub hδ).pow 2)
  have hdiv : Tendsto (fun n ↦ 6 * δ n / (1 - δ n) ^ 2) atTop (𝓝 (6 * 0 / (1 - 0) ^ 2)) :=
    hnum.div hden (by norm_num)
  simpa using hdiv

/-- Almost-sure convergence `|q*(H_n) - q*(H'_n)| → 0` for any sequence of
`(n, d_n, λ_n)`-weighted graphs with weights in `[0, 1]`, `d_n = ω(√n)`, and
`limsup (λ_n / d_n) < 1`, over an arbitrary coupling space `(Ω, μ)`. -/
theorem ae_tendsto_abs_modularity_sub_graphModularity
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {w : ∀ n, V n → V n → ℝ} {d lam : ℕ → ℝ}
    (hnd : ∀ n, IsNDLambdaGraph (w n) n (d n) (lam n)) (hw1 : ∀ n u v, w n u v ≤ 1)
    (hd_omega : (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =o[atTop] d)
    (hgap : limsup (fun n ↦ ((lam n / d n : ℝ) : EReal)) atTop < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H' : ∀ n, Ω → SimpleGraph (V n)} (hmeas : ∀ n, Measurable (H' n))
    (hlaw : ∀ n, μ.map (H' n) =
      correspondingRandomGraph (w n) (hnd n).isGraphWeight.symm
        (hnd n).isGraphWeight.nonneg (hw1 n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ |modularity (w n) - graphModularity (H' n ω)|) atTop (𝓝 0) := by
  classical
  have hd_nn : ∀ᶠ n in atTop, 0 ≤ d n :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (hnd n).deg_nonneg hn
  have hd_div : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop :=
    tendsto_div_sqrt_atTop_of_isLittleO (eventually_ge_atTop 1) hd_nn hd_omega
  let δ : ℕ → ℝ := fun n ↦ Real.sqrt (Real.sqrt (n : ℝ) / d n)
  have hδ0 : ∀ n, 0 ≤ δ n := fun n ↦ Real.sqrt_nonneg _
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_sqrt_div_zero_of_div_atTop hd_div
  have herr_lim : Tendsto (fun n ↦ 6 * δ n / (1 - δ n) ^ 2) atTop (𝓝 0) :=
    tendsto_six_mul_div_one_sub_sq_zero hδ_lim
  have hδ1 : ∀ᶠ n in atTop, δ n < 1 := hδ_lim (Iio_mem_nhds zero_lt_one)
  have hd_pos : ∀ᶠ n in atTop, 0 < d n := by
    filter_upwards [eventually_ge_atTop 1, hd_div.eventually_ge_atTop 1] with n hn hdn
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hmul := mul_le_mul_of_nonneg_right hdn hsq.le
    rw [div_mul_cancel₀ _ hsq.ne'] at hmul
    linarith
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |modularity (w n) - graphModularity (H' n ω)| < 1 / ((m : ℝ) + 1) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / 10 by positivity)
    let k : ℕ := M + 2
    have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk_err : 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 < ε / 2 := by
      have hk_ge : (M : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : M + 1 ≤ k)
      have hk_inv : 1 / (k : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hk_ge
      have hk_sq : 1 / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hk_pos (by nlinarith)
      have h4k : 4 / (k : ℝ) = 4 * (1 / (k : ℝ)) := by ring
      linarith
    have herr_lt : ∀ᶠ n in atTop, 6 * δ n / (1 - δ n) ^ 2 < ε / 2 :=
      herr_lim (Iio_mem_nhds (by positivity))
    have hae_tot := ae_eventually_abs_edgeSet_ncard_sub_lt hnd hw1 hd_div hmeas hlaw
    have hae_cut := ae_eventually_abs_interedges_compl_sub_lt hnd hw1 hd_div hgap hk1 hmeas hlaw
    have hae_deg := ae_eventually_abs_sum_degree_sub_lt hnd hw1 hd_div hk1 hmeas hlaw
    filter_upwards [hae_tot, hae_cut, hae_deg] with ω hω_tot hω_cut hω_deg
    filter_upwards [eventually_ge_atTop 1, hd_pos, hδ1, herr_lt, hω_tot, hω_cut, hω_deg] with
      n hn hdn hδn herrn htot_n hcut_n hdeg_n
    have hdeg_n' : ∀ A : Finset (V n), n ≤ k * A.card →
        |(∑ v ∈ A, ((H' n ω).degree v : ℝ)) - d n * (A.card : ℝ)| ≤
          δ n * (d n * (A.card : ℝ)) := by
      intro A hA
      have hsum_deg : ∑ v ∈ A, weightedDegree (w n) v = d n * (A.card : ℝ) := by
        simp [(hnd n).weightedDegree_eq, mul_comm]
      have hle : |(∑ v ∈ A, ((H' n ω).degree v : ℝ)) - d n * (A.card : ℝ)| <
          δ n * (d n * (A.card : ℝ)) := by
        simpa only [hsum_deg] using hdeg_n A hA
      exact hle.le
    have hcut_n' : ∀ A : Finset (V n), n ≤ k * A.card → k * A.card ≤ (k - 1) * n →
        |(#((H' n ω).interedges A Aᶜ) : ℝ) - interWeight (w n) A Aᶜ| ≤
          δ n * interWeight (w n) A Aᶜ :=
      fun A hA1 hA2 ↦ (hcut_n A hA1 hA2).le
    have hlo := modularity_le_graphModularity_add (H' n ω) (hnd n).isRegularWeight
      (hnd n).card_eq hn hk2 hdn (hδ0 n) hδn htot_n.le hcut_n' hdeg_n'
    have hhi := graphModularity_le_modularity_add (H' n ω) (hnd n).isRegularWeight
      (hnd n).card_eq hn hk2 hdn (hδ0 n) hδn htot_n.le hcut_n' hdeg_n'
    have h34 : 3 / (k : ℝ) ≤ 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
      have hnn : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
      have hle : 3 / (k : ℝ) ≤ 4 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hk_pos.le
      linarith
    rw [abs_lt]
    constructor <;> linarith
  refine (ae_all_iff.mpr hae_m).mono fun ω hω ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact (hN n hn).trans hm

/-- Canonical `Measure.infinitePi` product-space specialization of almost-sure modularity
convergence `|q*(H_n) - q*(H'_n)| → 0` for independent corresponding random graphs. -/
theorem ae_tendsto_abs_modularity_sub_graphModularity_infinitePi
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {w : ∀ n, V n → V n → ℝ} {d lam : ℕ → ℝ}
    (hnd : ∀ n, IsNDLambdaGraph (w n) n (d n) (lam n)) (hw1 : ∀ n u v, w n u v ≤ 1)
    (hd_omega : (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =o[atTop] d)
    (hgap : limsup (fun n ↦ ((lam n / d n : ℝ) : EReal)) atTop < 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun n : ℕ ↦
        correspondingRandomGraph (w n) (hnd n).isGraphWeight.symm
          (hnd n).isGraphWeight.nonneg (hw1 n)),
      Tendsto (fun n ↦ |modularity (w n) - graphModularity (ω n)|) atTop (𝓝 0) :=
  ae_tendsto_abs_modularity_sub_graphModularity hnd hw1 hd_omega hgap
    (fun n ↦ measurable_pi_apply n)
    (fun n ↦ Measure.infinitePi_map_eval
      (μ := fun k : ℕ ↦ correspondingRandomGraph (w k) (hnd k).isGraphWeight.symm
        (hnd k).isGraphWeight.nonneg (hw1 k)) n)

end RandomGraphConvergence

/-! ### 3. Asymptotic Modularity Bounds for `G(n, k, p, q)` -/

section PlantedBounds

/-- Lower asymptotic modularity bound expression
`(n_i - 1)p_i / ((n_i - 1)p_i + (n_i k_i - k_i)q_i) - 1 / k_i` for `G(n_i, k_i, p_i, q_i)`. -/
noncomputable def plantedModularityLowerBound (n k : ℕ → ℕ) (p q : ℕ → unitInterval)
    (i : ℕ) : ℝ :=
  ((n i : ℝ) - 1) * (p i : ℝ) / plantedSectionOneDenom (n i) (k i) (p i) (q i) - 1 / (k i : ℝ)

/-- Definitional expansion of `plantedModularityLowerBound`. -/
theorem plantedModularityLowerBound_def (n k : ℕ → ℕ) (p q : ℕ → unitInterval) (i : ℕ) :
    plantedModularityLowerBound n k p q i =
      ((n i : ℝ) - 1) * (p i : ℝ) / plantedSectionOneDenom (n i) (k i) (p i) (q i) -
        1 / (k i : ℝ) := by
  rfl

/-- Upper asymptotic modularity bound expression
`max(p_i, |(n_i - 1)p_i - n_i q_i|) / ((n_i - 1)p_i + (n_i k_i - k_i)q_i)` for
`G(n_i, k_i, p_i, q_i)`. -/
noncomputable def plantedModularityUpperBound (n k : ℕ → ℕ) (p q : ℕ → unitInterval)
    (i : ℕ) : ℝ :=
  max (p i : ℝ) |((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)| /
    plantedSectionOneDenom (n i) (k i) (p i) (q i)

/-- Definitional expansion of `plantedModularityUpperBound`. -/
theorem plantedModularityUpperBound_def (n k : ℕ → ℕ) (p q : ℕ → unitInterval) (i : ℕ) :
    plantedModularityUpperBound n k p q i =
      max (p i : ℝ) |((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)| /
        plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
  rfl

/-- Unconditional `[0, 1]` enclosure for `graphModularity`. -/
theorem graphModularity_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphModularity G ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨graphModularity_nonneg G, graphModularity_le_one G⟩

/-- Boundedness and coboundedness guards for `fun i ↦ graphModularity (G i)` in `ℝ`. -/
theorem isBoundedUnder_graphModularity {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) :
    atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ graphModularity (G i)) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun i ↦ graphModularity (G i)) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (fun i ↦ graphModularity (G i)) ∧
      atTop.IsCoboundedUnder (· ≥ ·) (fun i ↦ graphModularity (G i)) := by
  have hb_le : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ graphModularity (G i)) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun i ↦ graphModularity_le_one (G i))
  have hb_ge : atTop.IsBoundedUnder (· ≥ ·) (fun i ↦ graphModularity (G i)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i ↦ graphModularity_nonneg (G i))
  exact ⟨hb_le, hb_ge, hb_ge.isCoboundedUnder_le, hb_le.isCoboundedUnder_ge⟩

private lemma plantedSectionOneDenom_nonneg {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ plantedSectionOneDenom n k p q := by
  rw [plantedSectionOneDenom_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ ((n : ℝ) - 1) * p := mul_nonneg (by linarith) hp
  have h2 : 0 ≤ ((n * k : ℝ) - k) * q := mul_nonneg (by nlinarith) hq
  linarith

private lemma isBoundedUnder_le_add_const {f : ℕ → ℝ} (h : atTop.IsBoundedUnder (· ≤ ·) f)
    (c : ℝ) : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ f i + c) := by
  rcases h with ⟨b, hb⟩
  exact ⟨b + c, Filter.eventually_map.mpr
    ((Filter.eventually_map.mp hb).mono fun i hi ↦ by dsimp only at hi ⊢; linarith)⟩

private lemma isBoundedUnder_ge_add_const {f : ℕ → ℝ} (h : atTop.IsBoundedUnder (· ≥ ·) f)
    (c : ℝ) : atTop.IsBoundedUnder (· ≥ ·) (fun i ↦ f i + c) := by
  rcases h with ⟨b, hb⟩
  exact ⟨b + c, Filter.eventually_map.mpr
    ((Filter.eventually_map.mp hb).mono fun i hi ↦ by dsimp only at hi ⊢; linarith)⟩

private lemma isCoboundedUnder_le_add_const {f : ℕ → ℝ} (h : atTop.IsBoundedUnder (· ≥ ·) f)
    (c : ℝ) : atTop.IsCoboundedUnder (· ≤ ·) (fun i ↦ f i + c) :=
  (isBoundedUnder_ge_add_const h c).isCoboundedUnder_le

private lemma isCoboundedUnder_ge_add_const {f : ℕ → ℝ} (h : atTop.IsBoundedUnder (· ≤ ·) f)
    (c : ℝ) : atTop.IsCoboundedUnder (· ≥ ·) (fun i ↦ f i + c) :=
  (isBoundedUnder_le_add_const h c).isCoboundedUnder_ge

/-- Whenever `1 ≤ n_i` and `1 ≤ k_i`, `plantedModularityLowerBound n k p q i ∈ [-1, 1]`
(guarding `Filter.liminf` and `Filter.limsup` in `ℝ` against `0 / 0` edge cases). -/
theorem plantedModularityLowerBound_mem_Icc {n k : ℕ → ℕ} (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i)
    (p q : ℕ → unitInterval) (i : ℕ) :
    plantedModularityLowerBound n k p q i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [plantedModularityLowerBound_def]
  have hk1 : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
  have hinv_nn : 0 ≤ 1 / (k i : ℝ) := by positivity
  have hinv_le : 1 / (k i : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1
  have hn1 : (1 : ℝ) ≤ n i := by exact_mod_cast hn i
  have hnum_nn : 0 ≤ ((n i : ℝ) - 1) * (p i : ℝ) := mul_nonneg (by linarith) (p i).2.1
  have hden_nn : 0 ≤ plantedSectionOneDenom (n i) (k i) (p i) (q i) :=
    plantedSectionOneDenom_nonneg (hn i) (hk i) (p i).2.1 (q i).2.1
  have hfrac_nn : 0 ≤ ((n i : ℝ) - 1) * (p i : ℝ) /
      plantedSectionOneDenom (n i) (k i) (p i) (q i) := div_nonneg hnum_nn hden_nn
  have hfrac_le : ((n i : ℝ) - 1) * (p i : ℝ) /
      plantedSectionOneDenom (n i) (k i) (p i) (q i) ≤ 1 := by
    by_cases hD0 : plantedSectionOneDenom (n i) (k i) (p i) (q i) = 0
    · rw [hD0, div_zero]; exact zero_le_one
    · have hD_pos : 0 < plantedSectionOneDenom (n i) (k i) (p i) (q i) :=
        lt_of_le_of_ne hden_nn (Ne.symm hD0)
      rw [div_le_one hD_pos, plantedSectionOneDenom_def]
      have hq_term : 0 ≤ ((n i * k i : ℝ) - k i) * (q i : ℝ) :=
        mul_nonneg (by nlinarith) (q i).2.1
      linarith
  exact ⟨by linarith, by linarith⟩

/-- Boundedness and coboundedness guards for `plantedModularityLowerBound n k p q` in `ℝ`. -/
theorem isBoundedUnder_plantedModularityLowerBound {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval) :
    atTop.IsBoundedUnder (· ≤ ·) (plantedModularityLowerBound n k p q) ∧
      atTop.IsBoundedUnder (· ≥ ·) (plantedModularityLowerBound n k p q) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (plantedModularityLowerBound n k p q) ∧
      atTop.IsCoboundedUnder (· ≥ ·) (plantedModularityLowerBound n k p q) := by
  have hb_le : atTop.IsBoundedUnder (· ≤ ·) (plantedModularityLowerBound n k p q) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun i ↦ (plantedModularityLowerBound_mem_Icc hn hk p q i).2)
  have hb_ge : atTop.IsBoundedUnder (· ≥ ·) (plantedModularityLowerBound n k p q) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun i ↦ (plantedModularityLowerBound_mem_Icc hn hk p q i).1)
  exact ⟨hb_le, hb_ge, hb_ge.isCoboundedUnder_le, hb_le.isCoboundedUnder_ge⟩

/-- Whenever `1 ≤ n_i` and `1 ≤ k_i`, `plantedModularityUpperBound n k p q i ∈ [0, 2]`
(guarding `Filter.liminf` and `Filter.limsup` in `ℝ` against `0 / 0` and `n_i = 2, k_i = 1`
edge cases). -/
theorem plantedModularityUpperBound_mem_Icc {n k : ℕ → ℕ} (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i)
    (p q : ℕ → unitInterval) (i : ℕ) :
    plantedModularityUpperBound n k p q i ∈ Set.Icc (0 : ℝ) 2 := by
  rw [plantedModularityUpperBound_def]
  have hden_nn : 0 ≤ plantedSectionOneDenom (n i) (k i) (p i) (q i) :=
    plantedSectionOneDenom_nonneg (hn i) (hk i) (p i).2.1 (q i).2.1
  have hmax_nn : 0 ≤ max (p i : ℝ) |((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)| :=
    le_max_of_le_left (p i).2.1
  refine ⟨div_nonneg hmax_nn hden_nn, ?_⟩
  by_cases hn1 : n i = 1
  · have hD0 : plantedSectionOneDenom (n i) (k i) (p i) (q i) = 0 := by
      rw [plantedSectionOneDenom_def, hn1]; simp
    rw [hD0, div_zero]; norm_num
  · have hni2 : 2 ≤ n i := by have := hn i; omega
    have hn2 : (2 : ℝ) ≤ n i := by exact_mod_cast hni2
    have hk1 : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
    by_cases hD0 : plantedSectionOneDenom (n i) (k i) (p i) (q i) = 0
    · rw [hD0, div_zero]; norm_num
    · have hD_pos : 0 < plantedSectionOneDenom (n i) (k i) (p i) (q i) :=
        lt_of_le_of_ne hden_nn (Ne.symm hD0)
      rw [div_le_iff₀ hD_pos, plantedSectionOneDenom_def]
      have hp_le : (p i : ℝ) ≤ ((n i : ℝ) - 1) * (p i : ℝ) := by nlinarith [(p i).2.1]
      have hq_term_nn : 0 ≤ ((n i * k i : ℝ) - k i) * (q i : ℝ) :=
        mul_nonneg (by nlinarith) (q i).2.1
      have hnq_le : (n i : ℝ) * (q i : ℝ) ≤ 2 * (((n i * k i : ℝ) - k i) * (q i : ℝ)) := by
        have hnk : (n i : ℝ) ≤ 2 * ((n i * k i : ℝ) - k i) := by nlinarith
        nlinarith [(q i).2.1]
      have hnp_nn : 0 ≤ ((n i : ℝ) - 1) * (p i : ℝ) := mul_nonneg (by linarith) (p i).2.1
      have hnq_nn : 0 ≤ (n i : ℝ) * (q i : ℝ) := mul_nonneg (Nat.cast_nonneg _) (q i).2.1
      have habs_le : |((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)| ≤
          ((n i : ℝ) - 1) * (p i : ℝ) + (n i : ℝ) * (q i : ℝ) := by
        simpa [abs_of_nonneg hnp_nn, abs_of_nonneg hnq_nn] using
          abs_sub (((n i : ℝ) - 1) * (p i : ℝ)) ((n i : ℝ) * (q i : ℝ))
      refine max_le (by linarith) ?_
      linarith

/-- Boundedness and coboundedness guards for `plantedModularityUpperBound n k p q` in `ℝ`. -/
theorem isBoundedUnder_plantedModularityUpperBound {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval) :
    atTop.IsBoundedUnder (· ≤ ·) (plantedModularityUpperBound n k p q) ∧
      atTop.IsBoundedUnder (· ≥ ·) (plantedModularityUpperBound n k p q) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (plantedModularityUpperBound n k p q) ∧
      atTop.IsCoboundedUnder (· ≥ ·) (plantedModularityUpperBound n k p q) := by
  have hb_le : atTop.IsBoundedUnder (· ≤ ·) (plantedModularityUpperBound n k p q) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun i ↦ (plantedModularityUpperBound_mem_Icc hn hk p q i).2)
  have hb_ge : atTop.IsBoundedUnder (· ≥ ·) (plantedModularityUpperBound n k p q) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun i ↦ (plantedModularityUpperBound_mem_Icc hn hk p q i).1)
  exact ⟨hb_le, hb_ge, hb_ge.isCoboundedUnder_le, hb_le.isCoboundedUnder_ge⟩

private lemma plantedPartition_interedges_tail_le {n k K : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hK : 2 ≤ K) (p q : unitInterval) {η c_min : ℝ} (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4)
    (hc_min : 0 < c_min) (hD_pos : 0 < plantedSectionOneDenom n k p q)
    (hd_ge : c_min * plantedSectionOneDenom n k p q ≤ plantedExpectedDeg n k p q) :
    (plantedPartition n k p q).real
        {G : SimpleGraph (Fin (n * k)) |
          5 / (K : ℝ) + 26 * (K : ℝ) * η <
            |modularity (plantedExpectedWeight n k p q) - graphModularity G|} ≤
      2 * (4 : ℝ) ^ (n * k) *
        Real.exp (-(η ^ 2 * c_min ^ 2 / 2) * plantedSectionOneDenom n k p q ^ 2) := by
  classical
  have hd_pos : 0 < plantedExpectedDeg n k p q :=
    lt_of_lt_of_le (mul_pos hc_min hD_pos) hd_ge
  have hsub : {G : SimpleGraph (Fin (n * k)) |
        5 / (K : ℝ) + 26 * (K : ℝ) * η <
          |modularity (plantedExpectedWeight n k p q) - graphModularity G|} ⊆
      {G : SimpleGraph (Fin (n * k)) |
        ∃ A B : Finset (Fin (n * k)),
          η * (plantedExpectedDeg n k p q * ((n * k : ℕ) : ℝ)) ≤
            |(#(G.interedges A B) : ℝ) -
              interWeight (plantedExpectedWeight n k p q) A B|} := by
    intro G hG
    by_contra hnone
    have hnone' : ∀ A B : Finset (Fin (n * k)),
        |(#(G.interedges A B) : ℝ) - interWeight (plantedExpectedWeight n k p q) A B| ≤
          η * (plantedExpectedDeg n k p q * ((n * k : ℕ) : ℝ)) := by
      intro A B
      by_contra hgt
      exact hnone ⟨A, B, le_of_not_ge hgt⟩
    have hstab := abs_modularity_sub_graphModularity_le_of_interWeight_approx G
      (isRegularWeight_plantedExpectedWeight hn hk p.2.1 q.2.1) (Fintype.card_fin _)
      (Nat.mul_pos hn hk) hK hd_pos hη0 hη4 hnone'
    exact (not_le_of_gt hG) hstab
  have htail := measureReal_exists_abs_interedges_sub_ge_le (V := Fin (n * k))
    (w := plantedExpectedWeight n k p q) (n := n * k) (d := plantedExpectedDeg n k p q)
    (η := η) (Fintype.card_fin _) (isGraphWeight_plantedExpectedWeight p.2.1 q.2.1)
    (plantedExpectedWeight_le_one p.2.2 q.2.2) (Nat.mul_pos hn hk) hd_pos.le hη0
  rw [← plantedPartition_eq_correspondingRandomGraph] at htail
  have hexp_le : -η ^ 2 * plantedExpectedDeg n k p q ^ 2 / 2 ≤
      -(η ^ 2 * c_min ^ 2 / 2) * plantedSectionOneDenom n k p q ^ 2 := by
    have hsq : (c_min * plantedSectionOneDenom n k p q) ^ 2 ≤
        plantedExpectedDeg n k p q ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc_min.le hD_pos.le) hd_ge 2
    nlinarith [sq_nonneg η]
  exact ((measureReal_mono hsub).trans htail).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

private lemma eventually_two_mul_four_pow_mul_exp_le {N : ℕ → ℕ} {D : ℕ → ℝ}
    (hN : ∀ᶠ i in atTop, 1 ≤ N i)
    (hdiv : Tendsto (fun i ↦ D i / Real.sqrt (N i : ℝ)) atTop atTop)
    {α C : ℝ} (hα : 0 < α) (_hC : 0 < C) :
    ∀ᶠ i in atTop,
      2 * (4 : ℝ) ^ (N i) * Real.exp (-α * D i ^ 2) ≤ Real.exp (-C * (N i : ℝ)) := by
  let M : ℝ := max 1 ((Real.log 2 + Real.log 4 + C) / α)
  filter_upwards [hN, hdiv.eventually_ge_atTop (Real.sqrt M)] with i hNi hdi
  have hN1 : (1 : ℝ) ≤ N i := by exact_mod_cast hNi
  have hN_pos : (0 : ℝ) < N i := lt_of_lt_of_le zero_lt_one hN1
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hsq_le : M ≤ (D i / Real.sqrt (N i : ℝ)) ^ 2 := by
    simpa [Real.sq_sqrt hM_nn] using pow_le_pow_left₀ (Real.sqrt_nonneg M) hdi 2
  have hdiv_sq : (D i / Real.sqrt (N i : ℝ)) ^ 2 = D i ^ 2 / (N i : ℝ) := by
    rw [div_pow, Real.sq_sqrt hN_pos.le]
  rw [hdiv_sq, le_div_iff₀ hN_pos] at hsq_le
  have hlog_bd : (Real.log 2 + Real.log 4 + C) * (N i : ℝ) ≤ α * D i ^ 2 := by
    have hM_ge : (Real.log 2 + Real.log 4 + C) / α ≤ M := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hM_ge hN_pos.le)
      hsq_le) hα.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hα.ne'] at h1
  rw [show 2 * (4 : ℝ) ^ (N i) = Real.exp (Real.log 2 + (N i : ℝ) * Real.log 4) by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity),
      Real.exp_log (by positivity)], ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog2 : Real.log 2 ≤ (N i : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  linarith

private lemma eventually_measureReal_plantedPartition_not_bounds_le {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ i in atTop,
      (plantedPartition (n i) (k i) (p i) (q i)).real
        {H : SimpleGraph (Fin (n i * k i)) |
          ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
            graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)} ≤
        Real.exp (-C * ((n i * k i : ℕ) : ℝ)) := by
  let N : ℕ → ℕ := fun i ↦ n i * k i
  let D : ℕ → ℝ := fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)
  have hN1 : ∀ᶠ i in atTop, 1 ≤ N i := Eventually.of_forall fun i ↦ Nat.mul_pos (hn i) (hk i)
  have hD_nn : ∀ᶠ i in atTop, 0 ≤ D i :=
    Eventually.of_forall fun i ↦ plantedSectionOneDenom_nonneg (hn i) (hk i) (p i).2.1 (q i).2.1
  have hD_div : Tendsto (fun i ↦ D i / Real.sqrt (N i : ℝ)) atTop atTop :=
    tendsto_div_sqrt_atTop_of_isLittleO hN1 hD_nn hd_omega
  have hD_atTop : Tendsto D atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hD_div.eventually_ge_atTop (max b 1))
    refine ⟨M, fun i hi ↦ ?_⟩
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (N i : ℝ) := by
      have : (1 : ℝ) ≤ (N i : ℝ) := by exact_mod_cast Nat.mul_pos (hn i) (hk i)
      simpa using Real.sqrt_le_sqrt this
    have hmul := mul_le_mul_of_nonneg_right (hM i hi) (by positivity : 0 ≤ Real.sqrt (N i : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    exact (le_max_left b 1).trans (le_trans (by nlinarith [le_max_right b 1]) hmul)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (show 0 < ε / 20 by positivity)
  let K : ℕ := M₀ + 2
  have hK2 : 2 ≤ K := by omega
  let η : ℝ := min (1 / 4) (ε / (104 * (K : ℝ)))
  have hη0 : 0 ≤ η := le_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hK_err : 5 / (K : ℝ) + 26 * (K : ℝ) * η ≤ ε / 2 := by
    have hK_ge : (M₀ : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : M₀ + 1 ≤ K)
    have h5K : 5 / (K : ℝ) < ε / 4 := by
      have h1 : 1 / (K : ℝ) ≤ 1 / ((M₀ : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hK_ge
      have h5 : 5 / (K : ℝ) = 5 * (1 / (K : ℝ)) := by ring
      linarith
    have h26K : 26 * (K : ℝ) * η ≤ ε / 4 := by
      have hη_le : η ≤ ε / (104 * (K : ℝ)) := min_le_right _ _
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      calc
        26 * (K : ℝ) * η ≤ 26 * (K : ℝ) * (ε / (104 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = ε / 4 := by field_simp [hK_ne]; norm_num
    linarith
  let c_min : ℝ := min (1 / 2) (ε / 4)
  have hc_min : 0 < c_min := lt_min (by norm_num) (by positivity)
  let α : ℝ := η ^ 2 * c_min ^ 2 / 2
  have hα : 0 < α := by
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    positivity
  filter_upwards [hD_atTop.eventually_gt_atTop 0, hD_atTop.eventually_ge_atTop (4 / ε),
    eventually_two_mul_four_pow_mul_exp_le hN1 hD_div hα hC] with i hD_pos hD_big hexp_bd
  have h2_div_D : 2 / D i ≤ ε / 2 := by
    rw [div_le_iff₀ hD_pos]
    have hmul := mul_le_mul_of_nonneg_left hD_big hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  have hn2 : 2 ≤ n i := by
    by_contra hlt
    have hn1 : n i = 1 := by have := hn i; omega
    have hD0 : D i = 0 := by dsimp only [D]; rw [plantedSectionOneDenom_def, hn1]; simp
    linarith
  by_cases hk2 : 2 ≤ k i
  · have hd_ge : c_min * D i ≤ plantedExpectedDeg (n i) (k i) (p i) (q i) := by
      have hle2 := plantedSectionOneDenom_le_two_mul_plantedExpectedDeg (hn i) hk2
        (p i).2.1 (q i).2.1
      have hc12 : c_min ≤ 1 / 2 := min_le_left _ _
      calc
        c_min * D i ≤ (1 / 2) * D i := mul_le_mul_of_nonneg_right hc12 hD_pos.le
        _ ≤ plantedExpectedDeg (n i) (k i) (p i) (q i) := by linarith
    have htail := plantedPartition_interedges_tail_le (hn i) (hk i) hK2 (p i) (q i) hη0 hη4
      hc_min hD_pos hd_ge
    have hset : {H : SimpleGraph (Fin (n i * k i)) |
          ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
            graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)} ⊆
        {H : SimpleGraph (Fin (n i * k i)) |
          5 / (K : ℝ) + 26 * (K : ℝ) * η <
            |modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
              graphModularity H|} := by
      intro H hH
      by_contra hle
      have hle' : |modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
          graphModularity H| ≤ 5 / (K : ℝ) + 26 * (K : ℝ) * η := le_of_not_gt hle
      have hlo_H := sectionOne_sub_le_modularity_plantedExpectedWeight hn2 hk2
        (p i).2.1 (p i).2.2 (q i).2.1 hD_pos
      have hhi_H := modularity_plantedExpectedWeight_le_sectionOne hn2 hk2
        (p i).2.1 (q i).2.1 hD_pos
      rw [← plantedModularityLowerBound_def] at hlo_H
      rw [← plantedModularityUpperBound_def] at hhi_H
      have habs := abs_le.mp (hle'.trans hK_err)
      exact hH ⟨by linarith, by linarith⟩
    exact ((measureReal_mono hset).trans htail).trans hexp_bd
  · have hk1 : k i = 1 := by have := hk i; omega
    have hlo_det : ∀ H : SimpleGraph (Fin (n i * k i)),
        plantedModularityLowerBound n k p q i - ε ≤ graphModularity H := by
      intro H
      have hL_nonpos : plantedModularityLowerBound n k p q i ≤ 0 := by
        rw [plantedModularityLowerBound_def, hk1, Nat.cast_one, div_one]
        have hfrac1 : ((n i : ℝ) - 1) * (p i : ℝ) / D i ≤ 1 := by
          rw [div_le_one hD_pos]; dsimp only [D]; rw [plantedSectionOneDenom_def, hk1]
          have : 0 ≤ (((n i : ℝ) * ((1 : ℕ) : ℝ)) - ((1 : ℕ) : ℝ)) * (q i : ℝ) := by
            have : (1 : ℝ) ≤ n i := by exact_mod_cast hn i
            exact mul_nonneg (by nlinarith) (q i).2.1
          linarith
        dsimp only [D] at hfrac1
        rw [hk1] at hfrac1
        linarith
      linarith [graphModularity_nonneg H]
    by_cases hsmall : ((n i : ℝ) - 1) * (p i : ℝ) ≤ (ε / 4) * D i
    · have hhi_det : ∀ H : SimpleGraph (Fin (n i * k i)),
          graphModularity H ≤ plantedModularityUpperBound n k p q i + ε := by
        intro H
        have hD_k1 : D i = ((n i : ℝ) - 1) * (p i : ℝ) + ((n i : ℝ) - 1) * (q i : ℝ) := by
          dsimp only [D]; rw [plantedSectionOneDenom_def, hk1]; push_cast; ring
        have hnq_ge : D i - ((n i : ℝ) - 1) * (p i : ℝ) ≤ (n i : ℝ) * (q i : ℝ) := by
          have : ((n i : ℝ) - 1) * (q i : ℝ) ≤ (n i : ℝ) * (q i : ℝ) := by
            nlinarith [(q i).2.1]
          linarith
        have hnum_ge : (1 - ε / 2) * D i ≤
            max (p i : ℝ) |((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)| := by
          have h1 : (1 - ε / 2) * D i ≤ (n i : ℝ) * (q i : ℝ) - ((n i : ℝ) - 1) * (p i : ℝ) := by
            nlinarith
          have h2 : (n i : ℝ) * (q i : ℝ) - ((n i : ℝ) - 1) * (p i : ℝ) ≤
              |((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)| := by
            simpa [neg_sub] using neg_le_abs (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ))
          exact h1.trans (h2.trans (le_max_right _ _))
        have hU_ge : 1 - ε / 2 ≤ plantedModularityUpperBound n k p q i := by
          rw [plantedModularityUpperBound_def, le_div_iff₀ hD_pos]
          exact hnum_ge
        linarith [graphModularity_le_one H]
      have h_empty : {H : SimpleGraph (Fin (n i * k i)) |
          ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
            graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)} = ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact ⟨hlo_det H, hhi_det H⟩
      rw [h_empty, measureReal_empty]; positivity
    · push Not at hsmall
      have hd_eq : plantedExpectedDeg (n i) (k i) (p i) (q i) =
          ((n i : ℝ) - 1) * (p i : ℝ) := by
        rw [plantedExpectedDeg_def, hk1]; push_cast; ring
      have hc_eq4 : c_min ≤ ε / 4 := min_le_right _ _
      have hd_ge : c_min * D i ≤ plantedExpectedDeg (n i) (k i) (p i) (q i) := by
        rw [hd_eq]
        exact (mul_le_mul_of_nonneg_right hc_eq4 hD_pos.le).trans hsmall.le
      have hd_pos : 0 < plantedExpectedDeg (n i) (k i) (p i) (q i) := by
        rw [hd_eq]
        exact lt_of_lt_of_le (mul_pos (by positivity : 0 < ε / 4) hD_pos) hsmall.le
      have hmod0 : modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) = 0 := by
        rw [modularity_plantedExpectedWeight_eq (hn i) (hk i) (p i).2.1 (q i).2.1 hd_pos,
          hd_eq, div_self (hd_eq ▸ hd_pos.ne'), hk1, Nat.cast_one, div_one, sub_self, max_self]
      have htail := plantedPartition_interedges_tail_le (hn i) (hk i) hK2 (p i) (q i) hη0 hη4
        hc_min hD_pos hd_ge
      have hset : {H : SimpleGraph (Fin (n i * k i)) |
            ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
              graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)} ⊆
          {H : SimpleGraph (Fin (n i * k i)) |
            5 / (K : ℝ) + 26 * (K : ℝ) * η <
              |modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
                graphModularity H|} := by
        intro H hH
        by_contra hle
        have hle' : |modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
            graphModularity H| ≤ 5 / (K : ℝ) + 26 * (K : ℝ) * η := le_of_not_gt hle
        have hG_le : graphModularity H ≤ ε / 2 := by
          have hle2 := hle'.trans hK_err
          rw [hmod0, zero_sub, abs_neg, abs_of_nonneg (graphModularity_nonneg H)] at hle2
          exact hle2
        have hU_nn : 0 ≤ plantedModularityUpperBound n k p q i :=
          (plantedModularityUpperBound_mem_Icc hn hk p q i).1
        exact hH ⟨hlo_det H, by linarith⟩
      exact ((measureReal_mono hset).trans htail).trans hexp_bd

/-- Almost-sure `ε`-relaxed asymptotic modularity bounds for `G(n_i, k_i, p_i, q_i)` under
summable exponential vertex-count tails and `D_{1, i} = ω(√(n_i k_i))`. -/
theorem ae_eventually_graphModularity_plantedPartition_bounds {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hsum : ∃ C > 0, Summable (fun i : ℕ ↦ Real.exp (-C * ((n i * k i : ℕ) : ℝ))))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ i, Ω → SimpleGraph (Fin (n i * k i))} (hmeas : ∀ i, Measurable (G i))
    (hlaw : ∀ i, μ.map (G i) = plantedPartition (n i) (k i) (p i) (q i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop,
      plantedModularityLowerBound n k p q i - ε ≤ graphModularity (G i ω) ∧
        graphModularity (G i ω) ≤ plantedModularityUpperBound n k p q i + ε := by
  obtain ⟨C, hC, hC_sum⟩ := hsum
  let Q : ∀ i, Set (SimpleGraph (Fin (n i * k i))) := fun i ↦
    {H : SimpleGraph (Fin (n i * k i)) |
      ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
        graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)}
  have hQ : ∀ᶠ i in atTop, μ.real (G i ⁻¹' Q i) ≤ Real.exp (-C * ((n i * k i : ℕ) : ℝ)) := by
    filter_upwards [eventually_measureReal_plantedPartition_not_bounds_le hn hk p q hd_omega
      hε hC] with i hi
    have : Countable (Fin (n i * k i)) := Finite.to_countable
    have hmap : μ.real (G i ⁻¹' Q i) = (plantedPartition (n i) (k i) (p i) (q i)).real (Q i) := by
      rw [measureReal_def, ← Measure.map_apply (hmeas i) (Q i).toFinite.measurableSet, hlaw i,
        ← measureReal_def]
    exact hmap.trans_le hi
  exact (ae_eventually_notMem_of_measureReal_le_exp_neg_seq hC_sum hQ).mono fun ω hω ↦
    hω.mono fun i hi ↦ not_not.mp hi

/-- Almost-sure `liminf` and `limsup` modularity bounds for `G(n_i, k_i, p_i, q_i)` over any
marginal coupling under summable `∑ exp(-C n_i k_i) < ∞` and `D_{1, i} = ω(√(n_i k_i))`. -/
theorem ae_liminf_limsup_graphModularity_plantedPartition {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hsum : ∃ C > 0, Summable (fun i : ℕ ↦ Real.exp (-C * ((n i * k i : ℕ) : ℝ))))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ i, Ω → SimpleGraph (Fin (n i * k i))} (hmeas : ∀ i, Measurable (G i))
    (hlaw : ∀ i, μ.map (G i) = plantedPartition (n i) (k i) (p i) (q i)) :
    ∀ᵐ ω ∂μ,
      (liminf (plantedModularityLowerBound n k p q) atTop ≤
          liminf (fun i ↦ graphModularity (G i ω)) atTop ∧
        liminf (fun i ↦ graphModularity (G i ω)) atTop ≤
          liminf (plantedModularityUpperBound n k p q) atTop) ∧
      (limsup (plantedModularityLowerBound n k p q) atTop ≤
          limsup (fun i ↦ graphModularity (G i ω)) atTop ∧
        limsup (fun i ↦ graphModularity (G i ω)) atTop ≤
          limsup (plantedModularityUpperBound n k p q) atTop) := by
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ i in atTop,
      plantedModularityLowerBound n k p q i - 1 / ((m : ℝ) + 1) ≤ graphModularity (G i ω) ∧
        graphModularity (G i ω) ≤ plantedModularityUpperBound n k p q i + 1 / ((m : ℝ) + 1) :=
    fun m ↦ ae_eventually_graphModularity_plantedPartition_bounds hn hk p q hsum hd_omega
      hmeas hlaw (by positivity)
  refine (ae_all_iff.mpr hae_m).mono fun ω hω ↦ ?_
  have hL := isBoundedUnder_plantedModularityLowerBound hn hk p q
  have hU := isBoundedUnder_plantedModularityUpperBound hn hk p q
  have hG := isBoundedUnder_graphModularity (fun i ↦ G i ω)
  have hlim_lo : liminf (plantedModularityLowerBound n k p q) atTop ≤
      liminf (fun i ↦ graphModularity (G i ω)) atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle : liminf (fun i ↦ plantedModularityLowerBound n k p q i +
        -(1 / ((m : ℝ) + 1))) atTop ≤ liminf (fun i ↦ graphModularity (G i ω)) atTop :=
      Filter.liminf_le_liminf ((hω m).mono fun i hi ↦ by linarith [hi.1])
        (isBoundedUnder_ge_add_const hL.2.1 (-(1 / ((m : ℝ) + 1)))) hG.2.2.2
    have hshift : liminf (fun i ↦ plantedModularityLowerBound n k p q i +
        -(1 / ((m : ℝ) + 1))) atTop =
        liminf (plantedModularityLowerBound n k p q) atTop + -(1 / ((m : ℝ) + 1)) :=
      liminf_add_const atTop (plantedModularityLowerBound n k p q) (-(1 / ((m : ℝ) + 1)))
        hL.2.2.2 hL.2.1
    linarith
  have hlim_hi : liminf (fun i ↦ graphModularity (G i ω)) atTop ≤
      liminf (plantedModularityUpperBound n k p q) atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle := Filter.liminf_le_liminf ((hω m).mono fun i hi ↦ hi.2)
      hG.2.1 (isCoboundedUnder_ge_add_const hU.1 (1 / ((m : ℝ) + 1)))
    have hshift : liminf (fun i ↦ plantedModularityUpperBound n k p q i + 1 / ((m : ℝ) + 1)) atTop =
        liminf (plantedModularityUpperBound n k p q) atTop + 1 / ((m : ℝ) + 1) :=
      liminf_add_const atTop (plantedModularityUpperBound n k p q) (1 / ((m : ℝ) + 1))
        hU.2.2.2 hU.2.1
    linarith
  have hsup_lo : limsup (plantedModularityLowerBound n k p q) atTop ≤
      limsup (fun i ↦ graphModularity (G i ω)) atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle : limsup (fun i ↦ plantedModularityLowerBound n k p q i +
        -(1 / ((m : ℝ) + 1))) atTop ≤ limsup (fun i ↦ graphModularity (G i ω)) atTop :=
      Filter.limsup_le_limsup ((hω m).mono fun i hi ↦ by linarith [hi.1])
        (isCoboundedUnder_le_add_const hL.2.1 (-(1 / ((m : ℝ) + 1)))) hG.1
    have hshift : limsup (fun i ↦ plantedModularityLowerBound n k p q i +
        -(1 / ((m : ℝ) + 1))) atTop =
        limsup (plantedModularityLowerBound n k p q) atTop + -(1 / ((m : ℝ) + 1)) :=
      limsup_add_const atTop (plantedModularityLowerBound n k p q) (-(1 / ((m : ℝ) + 1)))
        hL.1 hL.2.2.1
    linarith
  have hsup_hi : limsup (fun i ↦ graphModularity (G i ω)) atTop ≤
      limsup (plantedModularityUpperBound n k p q) atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle := Filter.limsup_le_limsup ((hω m).mono fun i hi ↦ hi.2)
      hG.2.2.1 (isBoundedUnder_le_add_const hU.1 (1 / ((m : ℝ) + 1)))
    have hshift : limsup (fun i ↦ plantedModularityUpperBound n k p q i + 1 / ((m : ℝ) + 1)) atTop =
        limsup (plantedModularityUpperBound n k p q) atTop + 1 / ((m : ℝ) + 1) :=
      limsup_add_const atTop (plantedModularityUpperBound n k p q) (1 / ((m : ℝ) + 1))
        hU.1 hU.2.2.1
    linarith
  exact ⟨⟨hlim_lo, hlim_hi⟩, ⟨hsup_lo, hsup_hi⟩⟩

/-- Canonical `Measure.infinitePi` product-space specialization of the almost-sure `liminf` and
`limsup` modularity bounds for independent planted partition graphs `G(n_i, k_i, p_i, q_i)`. -/
theorem ae_liminf_limsup_graphModularity_plantedPartition_infinitePi {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hsum : ∃ C > 0, Summable (fun i : ℕ ↦ Real.exp (-C * ((n i * k i : ℕ) : ℝ))))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun i : ℕ ↦ plantedPartition (n i) (k i) (p i) (q i)),
      (liminf (plantedModularityLowerBound n k p q) atTop ≤
          liminf (fun i ↦ graphModularity (ω i)) atTop ∧
        liminf (fun i ↦ graphModularity (ω i)) atTop ≤
          liminf (plantedModularityUpperBound n k p q) atTop) ∧
      (limsup (plantedModularityLowerBound n k p q) atTop ≤
          limsup (fun i ↦ graphModularity (ω i)) atTop ∧
        limsup (fun i ↦ graphModularity (ω i)) atTop ≤
          limsup (plantedModularityUpperBound n k p q) atTop) :=
  ae_liminf_limsup_graphModularity_plantedPartition hn hk p q hsum hd_omega
    (fun i ↦ measurable_pi_apply i)
    (fun i ↦ Measure.infinitePi_map_eval
      (μ := fun j : ℕ ↦ plantedPartition (n j) (k j) (p j) (q j)) i)

private lemma exists_summable_exp_neg_of_injective {N : ℕ → ℕ} (hinj : Function.Injective N) :
    ∃ C > 0, Summable (fun i : ℕ ↦ Real.exp (-C * (N i : ℝ))) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-1)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have heq : (fun i : ℕ ↦ Real.exp (-(1 : ℝ) * (N i : ℝ))) =
      (fun m : ℕ ↦ (Real.exp (-1)) ^ m) ∘ N := by
    ext i; rw [Function.comp_apply, ← Real.exp_nat_mul, mul_comm, mul_neg_one]
  rw [heq]
  exact hgeom.comp_injective hinj

/-- Almost-sure `liminf` and `limsup` modularity bounds for `G(n_i, k_i, p_i, q_i)` whenever the
vertex counts `i ↦ n_i * k_i` are injective. -/
theorem ae_liminf_limsup_graphModularity_plantedPartition_of_injective {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hinj : Function.Injective (fun i ↦ n i * k i))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ i, Ω → SimpleGraph (Fin (n i * k i))} (hmeas : ∀ i, Measurable (G i))
    (hlaw : ∀ i, μ.map (G i) = plantedPartition (n i) (k i) (p i) (q i)) :
    ∀ᵐ ω ∂μ,
      (liminf (plantedModularityLowerBound n k p q) atTop ≤
          liminf (fun i ↦ graphModularity (G i ω)) atTop ∧
        liminf (fun i ↦ graphModularity (G i ω)) atTop ≤
          liminf (plantedModularityUpperBound n k p q) atTop) ∧
      (limsup (plantedModularityLowerBound n k p q) atTop ≤
          limsup (fun i ↦ graphModularity (G i ω)) atTop ∧
        limsup (fun i ↦ graphModularity (G i ω)) atTop ≤
          limsup (plantedModularityUpperBound n k p q) atTop) :=
  ae_liminf_limsup_graphModularity_plantedPartition hn hk p q
    (exists_summable_exp_neg_of_injective hinj) hd_omega hmeas hlaw

/-- Canonical `Measure.infinitePi` specialization of the injective vertex-count modularity
bounds for `G(n_i, k_i, p_i, q_i)`. -/
theorem ae_liminf_limsup_graphModularity_plantedPartition_infinitePi_of_injective {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hinj : Function.Injective (fun i ↦ n i * k i))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun i : ℕ ↦ plantedPartition (n i) (k i) (p i) (q i)),
      (liminf (plantedModularityLowerBound n k p q) atTop ≤
          liminf (fun i ↦ graphModularity (ω i)) atTop ∧
        liminf (fun i ↦ graphModularity (ω i)) atTop ≤
          liminf (plantedModularityUpperBound n k p q) atTop) ∧
      (limsup (plantedModularityLowerBound n k p q) atTop ≤
          limsup (fun i ↦ graphModularity (ω i)) atTop ∧
        limsup (fun i ↦ graphModularity (ω i)) atTop ≤
          limsup (plantedModularityUpperBound n k p q) atTop) :=
  ae_liminf_limsup_graphModularity_plantedPartition_infinitePi hn hk p q
    (exists_summable_exp_neg_of_injective hinj) hd_omega

/-- Failure-probability convergence to `0` for `G(n_i, k_i, p_i, q_i)` modularity bounds under the
unmodified `n_i * k_i → ∞` divergence hypothesis. -/
theorem tendsto_measureReal_plantedPartition_not_modularity_bounds {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hN : Tendsto (fun i ↦ n i * k i) atTop atTop)
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (plantedPartition (n i) (k i) (p i) (q i)).real
      {H : SimpleGraph (Fin (n i * k i)) |
        ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
          graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)}) atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun i ↦ Real.exp (-1 * ((n i * k i : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun i ↦ -1 * ((n i * k i : ℕ) : ℝ)) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro b
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hN.eventually_ge_atTop (Nat.ceil (-b)))
      refine ⟨M, fun i hi ↦ ?_⟩
      have hcast : -b ≤ ((n i * k i : ℕ) : ℝ) :=
        (Nat.le_ceil (-b)).trans (by exact_mod_cast hM i hi)
      linarith
    exact Real.tendsto_exp_atBot.comp hnat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_measureReal_plantedPartition_not_bounds_le hn hk p q hd_omega hε zero_lt_one)

/-- Convergence in probability of `q*(G(n_i, k_i, p_i, q_i))` to the `ε`-relaxed asymptotic
interval under the unmodified `n_i * k_i → ∞` divergence hypothesis. -/
theorem tendsto_measureReal_plantedPartition_modularity_bounds {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (p q : ℕ → unitInterval)
    (hN : Tendsto (fun i ↦ n i * k i) atTop atTop)
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (plantedPartition (n i) (k i) (p i) (q i)).real
      {H : SimpleGraph (Fin (n i * k i)) |
        plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
          graphModularity H ≤ plantedModularityUpperBound n k p q i + ε}) atTop (𝓝 1) := by
  have hzero := tendsto_measureReal_plantedPartition_not_modularity_bounds hn hk p q hN hd_omega hε
  have heq : ∀ i, (plantedPartition (n i) (k i) (p i) (q i)).real
      {H : SimpleGraph (Fin (n i * k i)) |
        plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
          graphModularity H ≤ plantedModularityUpperBound n k p q i + ε} =
      1 - (plantedPartition (n i) (k i) (p i) (q i)).real
        {H : SimpleGraph (Fin (n i * k i)) |
          ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
            graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)} := by
    intro i
    let S : Set (SimpleGraph (Fin (n i * k i))) :=
      {H | plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
        graphModularity H ≤ plantedModularityUpperBound n k p q i + ε}
    have : Countable (Fin (n i * k i)) := Finite.to_countable
    have hm : MeasurableSet S := S.toFinite.measurableSet
    have hcomp := measureReal_compl (μ := plantedPartition (n i) (k i) (p i) (q i)) hm
    have h1 : (plantedPartition (n i) (k i) (p i) (q i)).real Set.univ = 1 := by
      simp [measureReal_def]
    rw [h1] at hcomp
    change (plantedPartition (n i) (k i) (p i) (q i)).real S =
      1 - (plantedPartition (n i) (k i) (p i) (q i)).real Sᶜ
    linarith
  simp_rw [heq]
  have hsub : Tendsto (fun i ↦ 1 - (plantedPartition (n i) (k i) (p i) (q i)).real
      {H : SimpleGraph (Fin (n i * k i)) |
        ¬ (plantedModularityLowerBound n k p q i - ε ≤ graphModularity H ∧
          graphModularity H ≤ plantedModularityUpperBound n k p q i + ε)}) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  simpa using hsub

end PlantedBounds

/-! ### 4. Dense-Cluster Exact Asymptotic Modularity -/

section DenseClusterCorollary

private lemma eventually_measureReal_plantedPartition_abs_sub_sectionOne_le
    {n k : ℕ → ℕ} (hn : ∀ i, 1 ≤ n i) (hk_tendsto : Tendsto k atTop atTop)
    (p q : ℕ → unitInterval)
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    (hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ))
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ i in atTop,
      (plantedPartition (n i) (k i) (p i) (q i)).real
        {H : SimpleGraph (Fin (n i * k i)) |
          ε < |graphModularity H -
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)|} ≤
        Real.exp (-C * ((n i * k i : ℕ) : ℝ)) := by
  let N : ℕ → ℕ := fun i ↦ n i * k i
  let D : ℕ → ℝ := fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)
  have hk2_ev : ∀ᶠ i in atTop, 2 ≤ k i := hk_tendsto.eventually_ge_atTop 2
  have hN1 : ∀ᶠ i in atTop, 1 ≤ N i := hk2_ev.mono fun i hki ↦ Nat.mul_pos (hn i) (by omega)
  have hD_nn : ∀ᶠ i in atTop, 0 ≤ D i := hk2_ev.mono fun i hki ↦
    plantedSectionOneDenom_nonneg (hn i) (by omega) (p i).2.1 (q i).2.1
  have hD_div : Tendsto (fun i ↦ D i / Real.sqrt (N i : ℝ)) atTop atTop :=
    tendsto_div_sqrt_atTop_of_isLittleO hN1 hD_nn hd_omega
  have hD_atTop : Tendsto D atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hN1.and (hD_div.eventually_ge_atTop (max b 1)))
    refine ⟨M, fun i hi ↦ ?_⟩
    rcases hM i hi with ⟨hNi, hdi⟩
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (N i : ℝ) := by
      have : (1 : ℝ) ≤ (N i : ℝ) := by exact_mod_cast hNi
      simpa using Real.sqrt_le_sqrt this
    have hmul := mul_le_mul_of_nonneg_right hdi (by positivity : 0 ≤ Real.sqrt (N i : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    exact (le_max_left b 1).trans (le_trans (by nlinarith [le_max_right b 1]) hmul)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (show 0 < ε / 20 by positivity)
  let K : ℕ := M₀ + 2
  have hK2 : 2 ≤ K := by omega
  let η : ℝ := min (1 / 4) (ε / (104 * (K : ℝ)))
  have hη0 : 0 ≤ η := le_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hK_err : 5 / (K : ℝ) + 26 * (K : ℝ) * η ≤ ε / 2 := by
    have hK_ge : (M₀ : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : M₀ + 1 ≤ K)
    have h5K : 5 / (K : ℝ) < ε / 4 := by
      have h1 : 1 / (K : ℝ) ≤ 1 / ((M₀ : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hK_ge
      have h5 : 5 / (K : ℝ) = 5 * (1 / (K : ℝ)) := by ring
      linarith
    have h26K : 26 * (K : ℝ) * η ≤ ε / 4 := by
      have hη_le : η ≤ ε / (104 * (K : ℝ)) := min_le_right _ _
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      calc
        26 * (K : ℝ) * η ≤ 26 * (K : ℝ) * (ε / (104 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = ε / 4 := by field_simp [hK_ne]; norm_num
    linarith
  have hk_big : ∀ᶠ i in atTop, 5 / (k i : ℝ) ≤ ε / 4 := by
    obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (show 0 < ε / 20 by positivity)
    filter_upwards [hk_tendsto.eventually_ge_atTop (M₁ + 1)] with i hi
    have hge : (M₁ : ℝ) + 1 ≤ k i := by exact_mod_cast hi
    have h1 : 1 / (k i : ℝ) ≤ 1 / ((M₁ : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hge
    have h5 : 5 / (k i : ℝ) = 5 * (1 / (k i : ℝ)) := by ring
    linarith
  let α : ℝ := η ^ 2 * (1 / 2 : ℝ) ^ 2 / 2
  have hα : 0 < α := by
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    positivity
  filter_upwards [hk2_ev, hk_big, hD_atTop.eventually_gt_atTop 0,
    hD_atTop.eventually_ge_atTop (8 / ε),
    eventually_two_mul_four_pow_mul_exp_le hN1 hD_div hα hC] with
    i hk2 h5k hD_pos hD_big hexp_bd
  have h2_div_D : 2 / D i ≤ ε / 4 := by
    rw [div_le_iff₀ hD_pos]
    have hmul := mul_le_mul_of_nonneg_left hD_big hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  have hdet := abs_modularity_plantedExpectedWeight_sub_sectionOne_le hk2 (p i).2.1 (p i).2.2
    (q i).2.1 (hgap i)
  have hd_ge : (1 / 2 : ℝ) * D i ≤ plantedExpectedDeg (n i) (k i) (p i) (q i) := by
    have hle2 := plantedSectionOneDenom_le_two_mul_plantedExpectedDeg (hn i) hk2
      (p i).2.1 (q i).2.1
    linarith
  have htail := plantedPartition_interedges_tail_le (hn i) (by omega) hK2 (p i) (q i) hη0 hη4
    (by norm_num) hD_pos hd_ge
  have hset : {H : SimpleGraph (Fin (n i * k i)) |
        ε < |graphModularity H -
          (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) / D i|} ⊆
      {H : SimpleGraph (Fin (n i * k i)) |
        5 / (K : ℝ) + 26 * (K : ℝ) * η <
          |modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
            graphModularity H|} := by
    intro H hH
    rw [Set.mem_ofPred_eq] at hH
    by_contra hle
    rw [Set.mem_ofPred_eq] at hle
    have h1 := (le_of_not_gt hle).trans hK_err
    dsimp only [D] at h2_div_D hH
    have htri : |graphModularity H -
        (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
          plantedSectionOneDenom (n i) (k i) (p i) (q i)| ≤
        |modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) - graphModularity H| +
          |modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)| := by
      have hid : graphModularity H -
          (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
            plantedSectionOneDenom (n i) (k i) (p i) (q i) =
          -(modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) - graphModularity H) +
            (modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
              (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
                plantedSectionOneDenom (n i) (k i) (p i) (q i)) := by ring
      rw [hid, ← abs_neg (modularity (plantedExpectedWeight (n i) (k i) (p i) (q i)) -
        graphModularity H)]
      exact abs_add_le _ _
    linarith
  exact ((measureReal_mono hset).trans htail).trans hexp_bd

private lemma isBoundedUnder_target_of_gap {n k : ℕ → ℕ} (hk_tendsto : Tendsto k atTop atTop)
    (p q : ℕ → unitInterval)
    (hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ)) :
    let target : ℕ → ℝ := fun i ↦
      (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
        plantedSectionOneDenom (n i) (k i) (p i) (q i)
    atTop.IsBoundedUnder (· ≤ ·) target ∧
      atTop.IsBoundedUnder (· ≥ ·) target ∧
      atTop.IsCoboundedUnder (· ≤ ·) target ∧
      atTop.IsCoboundedUnder (· ≥ ·) target := by
  intro target
  have hev : ∀ᶠ i in atTop, target i ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hk_tendsto.eventually_ge_atTop 2] with i hk2
    have hp_pos : 0 < (p i : ℝ) := by
      by_contra h0
      have hpeq : (p i : ℝ) = 0 := le_antisymm (not_lt.mp h0) (p i).2.1
      have hnq : 0 ≤ (n i : ℝ) * (q i : ℝ) := mul_nonneg (Nat.cast_nonneg _) (q i).2.1
      have hgi := hgap i
      rw [hpeq, mul_zero] at hgi
      linarith
    have hn3 : 3 ≤ n i := by
      by_contra hlt
      have hn2 : (n i : ℝ) ≤ 2 := by exact_mod_cast (by omega : n i ≤ 2)
      have : ((n i : ℝ) - 2) * (p i : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (p i).2.1
      have : 0 ≤ (n i : ℝ) * (q i : ℝ) := mul_nonneg (Nat.cast_nonneg _) (q i).2.1
      linarith [hgap i]
    have hn3_r : (3 : ℝ) ≤ n i := by exact_mod_cast hn3
    have hk2_r : (2 : ℝ) ≤ k i := by exact_mod_cast hk2
    have hD_pos : 0 < plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
      rw [plantedSectionOneDenom_def]
      have h1 : 0 < ((n i : ℝ) - 1) * (p i : ℝ) := mul_pos (by linarith) hp_pos
      have h2 : 0 ≤ ((n i * k i : ℝ) - k i) * (q i : ℝ) := mul_nonneg (by nlinarith) (q i).2.1
      linarith
    have hnum_nn : 0 ≤ ((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ) := by
      linarith [hgap i, (p i).2.1]
    have hnum_le : ((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ) ≤
        plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
      rw [plantedSectionOneDenom_def]
      have hnq_nn : 0 ≤ (n i : ℝ) * (q i : ℝ) := mul_nonneg (Nat.cast_nonneg _) (q i).2.1
      have hq_nn : 0 ≤ ((n i * k i : ℝ) - k i) * (q i : ℝ) := mul_nonneg (by nlinarith) (q i).2.1
      linarith
    exact ⟨div_nonneg hnum_nn hD_pos.le, (div_le_one hD_pos).mpr hnum_le⟩
  have hb_le : atTop.IsBoundedUnder (· ≤ ·) target :=
    isBoundedUnder_of_eventually_le (hev.mono fun _ hi ↦ hi.2)
  have hb_ge : atTop.IsBoundedUnder (· ≥ ·) target :=
    isBoundedUnder_of_eventually_ge (hev.mono fun _ hi ↦ hi.1)
  exact ⟨hb_le, hb_ge, hb_ge.isCoboundedUnder_le, hb_le.isCoboundedUnder_ge⟩

/-- Sharp almost-sure `limsup` and `liminf` modularity evaluation for `G(n_i, k_i, p_i, q_i)`
over any marginal coupling when `k_i → ∞`, `∑ exp(-C n_i k_i) < ∞`,
`D_{1, i} = ω(√(n_i k_i))`, and `(n_i - 2)p_i > n_i q_i`. -/
theorem ae_limsup_liminf_graphModularity_plantedPartition_eq {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk_tendsto : Tendsto k atTop atTop) (p q : ℕ → unitInterval)
    (hsum : ∃ C > 0, Summable (fun i : ℕ ↦ Real.exp (-C * ((n i * k i : ℕ) : ℝ))))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    (hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ i, Ω → SimpleGraph (Fin (n i * k i))} (hmeas : ∀ i, Measurable (G i))
    (hlaw : ∀ i, μ.map (G i) = plantedPartition (n i) (k i) (p i) (q i)) :
    ∀ᵐ ω ∂μ,
      limsup (fun i ↦ graphModularity (G i ω)) atTop =
          limsup (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop ∧
        liminf (fun i ↦ graphModularity (G i ω)) atTop =
          liminf (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop := by
  let target : ℕ → ℝ := fun i ↦
    (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
      plantedSectionOneDenom (n i) (k i) (p i) (q i)
  obtain ⟨C, hC, hC_sum⟩ := hsum
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ i in atTop,
      |graphModularity (G i ω) - target i| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    let Q : ∀ i, Set (SimpleGraph (Fin (n i * k i))) := fun i ↦
      {H : SimpleGraph (Fin (n i * k i)) | 1 / ((m : ℝ) + 1) < |graphModularity H - target i|}
    have hQ : ∀ᶠ i in atTop, μ.real (G i ⁻¹' Q i) ≤ Real.exp (-C * ((n i * k i : ℕ) : ℝ)) := by
      filter_upwards [eventually_measureReal_plantedPartition_abs_sub_sectionOne_le hn hk_tendsto
        p q hd_omega hgap (ε := 1 / ((m : ℝ) + 1)) (C := C) (by positivity) hC] with i hi
      have : Countable (Fin (n i * k i)) := Finite.to_countable
      have hmap : μ.real (G i ⁻¹' Q i) = (plantedPartition (n i) (k i) (p i) (q i)).real (Q i) := by
        rw [measureReal_def, ← Measure.map_apply (hmeas i) (Q i).toFinite.measurableSet, hlaw i,
          ← measureReal_def]
      exact hmap.trans_le hi
    exact (ae_eventually_notMem_of_measureReal_le_exp_neg_seq hC_sum hQ).mono fun ω hω ↦
      hω.mono fun i hi ↦ not_lt.mp hi
  refine (ae_all_iff.mpr hae_m).mono fun ω hω ↦ ?_
  have hT := isBoundedUnder_target_of_gap hk_tendsto p q hgap
  have hG := isBoundedUnder_graphModularity (fun i ↦ G i ω)
  have hsup_le : limsup (fun i ↦ graphModularity (G i ω)) atTop ≤ limsup target atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle := Filter.limsup_le_limsup
      ((hω m).mono fun i hi ↦ by linarith [(abs_le.mp hi).2])
      hG.2.2.1 (isBoundedUnder_le_add_const hT.1 (1 / ((m : ℝ) + 1)))
    have hshift : limsup (fun i ↦ target i + 1 / ((m : ℝ) + 1)) atTop =
        limsup target atTop + 1 / ((m : ℝ) + 1) :=
      limsup_add_const atTop target (1 / ((m : ℝ) + 1)) hT.1 hT.2.2.1
    linarith
  have hsup_ge : limsup target atTop ≤ limsup (fun i ↦ graphModularity (G i ω)) atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle : limsup (fun i ↦ target i + -(1 / ((m : ℝ) + 1))) atTop ≤
        limsup (fun i ↦ graphModularity (G i ω)) atTop :=
      Filter.limsup_le_limsup
        ((hω m).mono fun i hi ↦ by linarith [(abs_le.mp hi).1])
        (isCoboundedUnder_le_add_const hT.2.1 (-(1 / ((m : ℝ) + 1)))) hG.1
    have hshift : limsup (fun i ↦ target i + -(1 / ((m : ℝ) + 1))) atTop =
        limsup target atTop + -(1 / ((m : ℝ) + 1)) :=
      limsup_add_const atTop target (-(1 / ((m : ℝ) + 1))) hT.1 hT.2.2.1
    linarith
  have hinf_le : liminf (fun i ↦ graphModularity (G i ω)) atTop ≤ liminf target atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle := Filter.liminf_le_liminf
      ((hω m).mono fun i hi ↦ by linarith [(abs_le.mp hi).2])
      hG.2.1 (isCoboundedUnder_ge_add_const hT.1 (1 / ((m : ℝ) + 1)))
    have hshift : liminf (fun i ↦ target i + 1 / ((m : ℝ) + 1)) atTop =
        liminf target atTop + 1 / ((m : ℝ) + 1) :=
      liminf_add_const atTop target (1 / ((m : ℝ) + 1)) hT.2.2.2 hT.2.1
    linarith
  have hinf_ge : liminf target atTop ≤ liminf (fun i ↦ graphModularity (G i ω)) atTop := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hle : liminf (fun i ↦ target i + -(1 / ((m : ℝ) + 1))) atTop ≤
        liminf (fun i ↦ graphModularity (G i ω)) atTop :=
      Filter.liminf_le_liminf
        ((hω m).mono fun i hi ↦ by linarith [(abs_le.mp hi).1])
        (isBoundedUnder_ge_add_const hT.2.1 (-(1 / ((m : ℝ) + 1)))) hG.2.2.2
    have hshift : liminf (fun i ↦ target i + -(1 / ((m : ℝ) + 1))) atTop =
        liminf target atTop + -(1 / ((m : ℝ) + 1)) :=
      liminf_add_const atTop target (-(1 / ((m : ℝ) + 1))) hT.2.2.2 hT.2.1
    linarith
  exact ⟨le_antisymm hsup_le hsup_ge, le_antisymm hinf_le hinf_ge⟩

/-- Canonical `Measure.infinitePi` product-space specialization of the sharp almost-sure
`limsup` and `liminf` modularity evaluation in the dense-cluster regime. -/
theorem ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk_tendsto : Tendsto k atTop atTop) (p q : ℕ → unitInterval)
    (hsum : ∃ C > 0, Summable (fun i : ℕ ↦ Real.exp (-C * ((n i * k i : ℕ) : ℝ))))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    (hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun i : ℕ ↦ plantedPartition (n i) (k i) (p i) (q i)),
      limsup (fun i ↦ graphModularity (ω i)) atTop =
          limsup (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop ∧
        liminf (fun i ↦ graphModularity (ω i)) atTop =
          liminf (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop :=
  ae_limsup_liminf_graphModularity_plantedPartition_eq hn hk_tendsto p q hsum hd_omega hgap
    (fun i ↦ measurable_pi_apply i)
    (fun i ↦ Measure.infinitePi_map_eval
      (μ := fun j : ℕ ↦ plantedPartition (n j) (k j) (p j) (q j)) i)

/-- Sharp almost-sure `limsup` and `liminf` modularity evaluation whenever `i ↦ n_i * k_i` is
injective in the dense-cluster regime. -/
theorem ae_limsup_liminf_graphModularity_plantedPartition_eq_of_injective {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk_tendsto : Tendsto k atTop atTop) (p q : ℕ → unitInterval)
    (hinj : Function.Injective (fun i ↦ n i * k i))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    (hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ i, Ω → SimpleGraph (Fin (n i * k i))} (hmeas : ∀ i, Measurable (G i))
    (hlaw : ∀ i, μ.map (G i) = plantedPartition (n i) (k i) (p i) (q i)) :
    ∀ᵐ ω ∂μ,
      limsup (fun i ↦ graphModularity (G i ω)) atTop =
          limsup (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop ∧
        liminf (fun i ↦ graphModularity (G i ω)) atTop =
          liminf (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop :=
  ae_limsup_liminf_graphModularity_plantedPartition_eq hn hk_tendsto p q
    (exists_summable_exp_neg_of_injective hinj) hd_omega hgap hmeas hlaw

/-- Canonical `Measure.infinitePi` specialization of the injective vertex-count sharp
`limsup` and `liminf` modularity evaluation. -/
theorem ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi_of_injective
    {n k : ℕ → ℕ} (hn : ∀ i, 1 ≤ n i) (hk_tendsto : Tendsto k atTop atTop)
    (p q : ℕ → unitInterval) (hinj : Function.Injective (fun i ↦ n i * k i))
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    (hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun i : ℕ ↦ plantedPartition (n i) (k i) (p i) (q i)),
      limsup (fun i ↦ graphModularity (ω i)) atTop =
          limsup (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop ∧
        liminf (fun i ↦ graphModularity (ω i)) atTop =
          liminf (fun i ↦
            (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
              plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop :=
  ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi hn hk_tendsto p q
    (exists_summable_exp_neg_of_injective hinj) hd_omega hgap

/-- Convergence in probability of `q*(G(n_i, k_i, p_i, q_i))` to
`((n_i - 1)p_i - n_i q_i) / ((n_i - 1)p_i + (n_i k_i - k_i)q_i)` under the unmodified
`k_i → ∞`, `D_{1, i} = ω(√(n_i k_i))`, and `(n_i - 2)p_i > n_i q_i` hypotheses. -/
theorem tendsto_measureReal_plantedPartition_abs_sub_sectionOne {n k : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hk_tendsto : Tendsto k atTop atTop) (p q : ℕ → unitInterval)
    (hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      (fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)))
    (hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (plantedPartition (n i) (k i) (p i) (q i)).real
      {H : SimpleGraph (Fin (n i * k i)) |
        ε < |graphModularity H -
          (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
            plantedSectionOneDenom (n i) (k i) (p i) (q i)|}) atTop (𝓝 0) := by
  have hN : Tendsto (fun i ↦ n i * k i) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hk_tendsto.eventually_ge_atTop b)
    refine ⟨M, fun i hi ↦ ?_⟩
    calc
      b ≤ k i := hM i hi
      _ = 1 * k i := (one_mul _).symm
      _ ≤ n i * k i := Nat.mul_le_mul_right (k i) (hn i)
  have hexp_lim : Tendsto (fun i ↦ Real.exp (-1 * ((n i * k i : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun i ↦ -1 * ((n i * k i : ℕ) : ℝ)) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro b
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hN.eventually_ge_atTop (Nat.ceil (-b)))
      refine ⟨M, fun i hi ↦ ?_⟩
      have hcast : -b ≤ ((n i * k i : ℕ) : ℝ) :=
        (Nat.le_ceil (-b)).trans (by exact_mod_cast hM i hi)
      linarith
    exact Real.tendsto_exp_atBot.comp hnat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_measureReal_plantedPartition_abs_sub_sectionOne_le hn hk_tendsto p q hd_omega
      hgap hε zero_lt_one)

end DenseClusterCorollary

end Papers.arxiv_2609_07896
