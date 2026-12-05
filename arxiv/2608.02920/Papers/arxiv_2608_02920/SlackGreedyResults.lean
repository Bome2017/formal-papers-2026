module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02920.SlackGreedy
public import Papers.arxiv_2608_02920.SlackGreedyFrequency
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Procedure `Slack_Greedy`: Main Guarantees, Palette Symmetry, and Tradeoffs (§§4.4 & 1.3)

This module completes the formalization of Algorithm 2 (`Slack_Greedy`) from
Amit Nir and David Peleg, *"Diameter-Free Distributed Frequency Control for Graph Coloring in the
CONGEST Model"* (`arXiv:2608.02920`), unconditionally under standard Lean axioms:

* Sequential rejection-sampling work bound (`χ / (χ - r) ≤ deg(v) + 1`, summing to `2 m + n`).
* **Theorem 4.5 (`thm:slack-greedy`)**: general high-probability proper `Ψ_{p, χ}`-upper-balanced
  coloring guarantee, `2 T = O((λ + 1) lg n)` `CONGEST` rounds, `Nat.clog 2 χ + 1`-bit messages,
  and `(2 m + n) T` expected sequential work.
* **Remark 4.6 (`rem:balance-expectation`)**: exact palette-permutation invariance of Algorithm 2
  and uniform expected frequency `E[f(i)] = (n - E[|U_T|]) / χ ≥ (n - n^{-(λ + 2)}) / χ`.
* **Corollary 4.7 (`cor:slack-greedy-fractional`)**: fractional palette slack
  `χ = Δ + ⌈ρ (Δ + 1)⌉ ≤ (1 + ρ) (Δ + 1)` with cap `min {n, O((λ + 1) (σ lg n / ρ + lg n))}`.
* **Corollary 4.8 (`cor:slack-greedy-near-exact`)**: near-exact palette
  `χ = Δ + ⌈(Δ + 1) / ⌈ln n⌉⌉` (`n ≥ 3`) with cap `min {n, C₀ (λ + 1) (σ lg² n + lg n)}`.
* **Corollary 4.9 (`cor:slack-greedy-sublog`)**: high-slack sublogarithmic-round endpoint
  `χ = Δ + ⌈(Δ + 1) ln n / ln ln n⌉` (`n ≥ 16`) with `O(lg n / lg lg n)` rounds and cap
  `O(σ + lg n)`.
* **Theorem B (Section 1.3)**: unified headline statement combining Theorem 4.5 and
  Corollaries 4.7–4.8.

## Main results

* `Papers.arxiv_2608_02920.rejection_sampling_expected_draws_le`,
  `Papers.arxiv_2608_02920.sum_rejection_sampling_work_eq`
* `Papers.arxiv_2608_02920.slack_greedy_main`: **Theorem 4.5** (`thm:slack-greedy`)
* `Papers.arxiv_2608_02920.slack_greedy_perm_invariant`,
  `Papers.arxiv_2608_02920.slack_greedy_expected_frequency_eq`,
  `Papers.arxiv_2608_02920.slack_greedy_expected_frequency_ge`: **Remark 4.6**
  (`rem:balance-expectation`)
* `Papers.arxiv_2608_02920.slack_greedy_fractional`: **Corollary 4.7**
  (`cor:slack-greedy-fractional`)
* `Papers.arxiv_2608_02920.slack_greedy_near_exact`: **Corollary 4.8**
  (`cor:slack-greedy-near-exact`)
* `Papers.arxiv_2608_02920.slack_greedy_sublog`: **Corollary 4.9** (`cor:slack-greedy-sublog`)
* `Papers.arxiv_2608_02920.thmB_slack_greedy`: **Theorem B** (Section 1.3)
-/

public section

namespace Papers.arxiv_2608_02920

open scoped ENNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

/-! ### Sequential Rejection-Sampling Work Bound and Theorem 4.5 (`thm:slack-greedy`) -/

/-- Rejection-sampling expected draw count bound (proof of Theorem 4.5): when a vertex `v` has
`r ≤ deg(v) ≤ Δ < χ` distinct colored-neighbor colors, repeatedly sampling uniformly from `[χ]`
until hitting `P_t(v)` takes expected `χ / (χ - r) = 1 + r / (χ - r) ≤ r + 1 ≤ deg(v) + 1`
draws. -/
theorem rejection_sampling_expected_draws_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {χ r : ℕ} {v : V} (hχ : G.maxDegree < χ) (hr : r ≤ G.degree v) :
    (χ : ℝ) / ((χ : ℝ) - (r : ℝ)) ≤ (G.degree v : ℝ) + 1 := by
  have hdeg : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  have hge1 : (1 : ℝ) ≤ (χ : ℝ) - (r : ℝ) := by
    have : r + 1 ≤ χ := by omega
    have hR : (r : ℝ) + 1 ≤ (χ : ℝ) := by exact_mod_cast this
    linarith
  have hpos : 0 < (χ : ℝ) - (r : ℝ) := by linarith
  have hrew : (χ : ℝ) / ((χ : ℝ) - (r : ℝ)) = 1 + (r : ℝ) / ((χ : ℝ) - (r : ℝ)) := by
    field_simp
    ring
  rw [hrew]
  have hdiv : (r : ℝ) / ((χ : ℝ) - (r : ℝ)) ≤ (r : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hrR : (r : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hr
  linarith

/-- Per-iteration sequential work sum across all vertices:
`∑ v, (deg(v) + 1) = 2 * |E| + |V|`. -/
theorem sum_rejection_sampling_work_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v + 1) = 2 * edgeCount G + Fintype.card V := by
  rw [Finset.sum_add_distrib, sum_degrees_eq_two_mul_edgeCount, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]

/-- Helper: complement-probability sum for any `PMF` on a finite space. -/
private theorem pmf_prob_add_compl {Ω : Type*} [Finite Ω] (μ : PMF Ω) (E : Set Ω) :
    (μ.toOuterMeasure E).toReal + (μ.toOuterMeasure Eᶜ).toReal = 1 := by
  classical
  let _ := Fintype.ofFinite Ω
  have h1 : μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
    have hpt : ∀ ω, E.indicator (⇑μ) ω + Eᶜ.indicator (⇑μ) ω = μ ω := fun ω => by
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h), add_zero]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, zero_add]
    simp_rw [hpt]
    have htsum := μ.tsum_coe
    rwa [tsum_fintype] at htsum
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_add (toOuterMeasure_ne_top μ _) (toOuterMeasure_ne_top μ _),
    ENNReal.toReal_one] at h2

/-- Helper: real union bound for two events under a finite `PMF`. -/
private theorem pmf_prob_union_le {Ω : Type*} [Finite Ω] (μ : PMF Ω) (A B : Set Ω) :
    (μ.toOuterMeasure (A ∪ B)).toReal ≤
      (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := by
  classical
  let _ := Fintype.ofFinite Ω
  rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite,
    toOuterMeasure_toReal_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

/-- Helper: `n^{-(λ + 2)} + n^{-(λ + 3)} ≤ n^{-λ}` for `n ≥ 2`. -/
private theorem rpow_neg_add_two_add_three_le {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(lam + 2)) + (n : ℝ) ^ (-(lam + 3)) ≤ (n : ℝ) ^ (-lam) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2 : (n : ℝ) ^ (-(lam + 2)) = (n : ℝ) ^ (-lam) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
  have h3 : (n : ℝ) ^ (-(lam + 3)) = (n : ℝ) ^ (-lam) * ((n : ℝ) ^ (3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
  rw [h2, h3, ← mul_add]
  have h2ge : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 2
    linarith
  have h3ge : (8 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 3
    linarith
  have hinv2 : ((n : ℝ) ^ (2 : ℝ))⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2ge
  have hinv3 : ((n : ℝ) ^ (3 : ℝ))⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3ge
  have hsum_le : ((n : ℝ) ^ (2 : ℝ))⁻¹ + ((n : ℝ) ^ (3 : ℝ))⁻¹ ≤ 1 := by linarith
  have hrp_nn : 0 ≤ (n : ℝ) ^ (-lam) := Real.rpow_nonneg hn_pos.le _
  nlinarith

/-- **Theorem 4.5 (`thm:slack-greedy`)**: For every finite graph `G` with `Δ ≥ 1` (hence `n ≥ 2`),
every `λ ≥ 1`, and every integer `χ > Δ`, Algorithm 2 (`slackGreedyProtocol`):
1. computes, with probability at least `1 - n^{-λ}`, a full proper `Ψ_{p, χ}`-upper-balanced
   coloring using at most `χ` colors;
2. runs in `2 * T` `CONGEST` rounds where
   `T ≤ (2 ln 2 / ln (4 / 3) + 1) (λ + 1) lg n` (no dependence on diameter `D`);
3. sends at most `Nat.clog 2 χ + 1` bits per edge message; and
4. incurs `(∑ v, (deg(v) + 1)) * T = (2 m + n) * T` total expected sequential rejection-sampling
   work across all `T` iterations. -/
theorem slack_greedy_main {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {χ : ℕ} {lam : ℝ} (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ) (hlam : 1 ≤ lam) :
    let proto := slackGreedyProtocol G χ hΔ hχ lam
    let outPMF := proto.run (slackInitState χ)
    let T := slackT (Fintype.card V) G.maxDegree χ lam
    let Ψ := slackPsi (Fintype.card V) G.maxDegree χ lam
    (1 - (Fintype.card V : ℝ) ^ (-lam) ≤
      (outPMF.toOuterMeasure
        {φ : V → Option (Fin χ) |
          ∃ hfull : ∀ v : V, (φ v).isSome,
            IsUpperBalanced G (Ψ : ℝ) (partialToTotal φ hfull)}).toReal) ∧
    proto.rounds = 2 * T ∧
    (T : ℝ) ≤ (2 * Real.log 2 / Real.log (4 / 3) + 1) * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
    proto.HasBandwidthLe (Nat.clog 2 χ + 1) ∧
    (∑ v : V, (G.degree v + 1)) * T = (2 * edgeCount G + Fintype.card V) * T := by
  intro proto outPMF T Ψ
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  refine ⟨?_, slackGreedyProtocol_rounds G χ hΔ hχ lam,
    slackT_le_asymptotic hn2 hΔ hχ hlam, slackGreedyProtocol_hasBandwidthLe G χ hΔ hχ lam, ?_⟩
  · -- Combine Corollary 4.2 (`1 - n^{-(λ + 2)}`) and Lemma 4.3 (`1 - n^{-(λ + 3)}`).
    set E_term : Set (V → Option (Fin χ)) :=
      {φ | IsProperPartialColoring G φ ∧ ∀ v : V, (φ v).isSome}
    set E_freq : Set (V → Option (Fin χ)) := {φ | ∀ i : Fin χ, partialColorFreq φ i ≤ Ψ}
    set E_main : Set (V → Option (Fin χ)) :=
      {φ | ∃ hfull : ∀ v : V, (φ v).isSome,
        IsUpperBalanced G (Ψ : ℝ) (partialToTotal φ hfull)}
    have hsub : E_term ∩ E_freq ⊆ E_main := by
      rintro φ ⟨⟨hprop, hfull⟩, hcap⟩
      refine ⟨hfull, isUpperBalanced_iff.mpr ⟨isProperColoring_partialToTotal hprop hfull, ?_⟩⟩
      intro i _
      rw [colorFreq_partialToTotal φ hfull i]
      exact_mod_cast hcap i
    have hterm := slack_greedy_termination G hΔ hχ hlam
    have hfreq := slack_greedy_frequency G hΔ hχ hlam
    have hbad1 : (outPMF.toOuterMeasure E_termᶜ).toReal ≤ (Fintype.card V : ℝ) ^ (-(lam + 2)) := by
      have hc := pmf_prob_add_compl outPMF E_term
      linarith
    have hbad2 : (outPMF.toOuterMeasure E_freqᶜ).toReal ≤ (Fintype.card V : ℝ) ^ (-(lam + 3)) := by
      have hc := pmf_prob_add_compl outPMF E_freq
      linarith
    have hbad_inter : (outPMF.toOuterMeasure (E_term ∩ E_freq)ᶜ).toReal ≤
        (Fintype.card V : ℝ) ^ (-lam) := by
      rw [Set.compl_inter]
      calc (outPMF.toOuterMeasure (E_termᶜ ∪ E_freqᶜ)).toReal
          ≤ (outPMF.toOuterMeasure E_termᶜ).toReal + (outPMF.toOuterMeasure E_freqᶜ).toReal :=
            pmf_prob_union_le outPMF E_termᶜ E_freqᶜ
        _ ≤ (Fintype.card V : ℝ) ^ (-(lam + 2)) + (Fintype.card V : ℝ) ^ (-(lam + 3)) :=
            add_le_add hbad1 hbad2
        _ ≤ (Fintype.card V : ℝ) ^ (-lam) := rpow_neg_add_two_add_three_le hn2
    have hgood_inter : 1 - (Fintype.card V : ℝ) ^ (-lam) ≤
        (outPMF.toOuterMeasure (E_term ∩ E_freq)).toReal := by
      have hc := pmf_prob_add_compl outPMF (E_term ∩ E_freq)
      linarith
    exact hgood_inter.trans
      (ENNReal.toReal_mono (toOuterMeasure_ne_top outPMF _) (outPMF.toOuterMeasure.mono hsub))
  · rw [sum_rejection_sampling_work_eq]

/-! ### Remark 4.6 (`rem:balance-expectation`): Palette Symmetry & Uniform Expectation -/

/-- Relabel all colors in a partial coloring by a palette permutation `π`. -/
private def relabelPartial {V : Type*} {χ : ℕ} (π : Equiv.Perm (Fin χ))
    (φ : V → Option (Fin χ)) : V → Option (Fin χ) :=
  fun v => (φ v).map π

/-- `relabelPartial π` is a bijection on partial colorings. -/
private def relabelPartialEquiv {V : Type*} {χ : ℕ} (π : Equiv.Perm (Fin χ)) :
    (V → Option (Fin χ)) ≃ (V → Option (Fin χ)) where
  toFun := relabelPartial π
  invFun := relabelPartial π.symm
  left_inv φ := by funext v; simp only [relabelPartial]; cases φ v <;> simp
  right_inv φ := by funext v; simp only [relabelPartial]; cases φ v <;> simp

/-- Available palettes commute with palette relabeling. -/
private theorem partialAllowedColors_relabel {V : Type*} [Fintype V] {χ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Equiv.Perm (Fin χ))
    (φ : V → Option (Fin χ)) (v : V) :
    partialAllowedColors G (relabelPartial π φ) v =
      (partialAllowedColors G φ v).map π.toEmbedding := by
  ext c
  simp only [mem_partialAllowedColors, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hc
    refine ⟨π.symm c, ?_, π.apply_symm_apply c⟩
    intro u hvu hφu
    apply hc u hvu
    simp [relabelPartial, hφu]
  · rintro ⟨c₀, hc₀, rfl⟩ u hvu hEq
    cases hφu : φ u with
    | none => simp [relabelPartial, hφu] at hEq
    | some cu =>
      simp only [relabelPartial, hφu, Option.map_some, Option.some.injEq] at hEq
      have hcu : cu = c₀ := π.injective hEq
      subst hcu
      exact hc₀ u hvu hφu

/-- Single-vertex proposal law commutes with palette relabeling. -/
private theorem slackVertexProp_map_relabel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : Equiv.Perm (Fin χ)) (φ : V → Option (Fin χ)) (v : V) :
    (slackVertexProp G χ hχ p hp0 hp1 φ v).map (Option.map π) =
      slackVertexProp G χ hχ p hp0 hp1 (relabelPartial π φ) v := by
  classical
  let eOpt : Option (Fin χ) ≃ Option (Fin χ) := Equiv.optionCongr π
  have hmap : ∀ o : Option (Fin χ),
      ((slackVertexProp G χ hχ p hp0 hp1 φ v).map (Option.map π)) o =
        slackVertexProp G χ hχ p hp0 hp1 φ v (Option.map π.symm o) := by
    intro o
    rw [PMF.map_apply, tsum_eq_single (Option.map π.symm o)]
    · have hinv : Option.map π (Option.map π.symm o) = o := by cases o <;> simp
      rw [hinv, ite_eq_left rfl]
    · intro a ha
      rw [ite_eq_right]
      intro hEq
      apply ha
      rw [hEq]
      cases a <;> simp
  ext o
  rw [hmap o]
  cases o with
  | none =>
    simp only [Option.map_none, slackVertexProp_none, relabelPartial, Option.isSome_map]
  | some c =>
    simp only [Option.map_some, slackVertexProp_some]
    have hcard : (partialAllowedColors G (relabelPartial π φ) v).card =
        (partialAllowedColors G φ v).card := by
      rw [partialAllowedColors_relabel, Finset.card_map]
    have hiff : (φ v = none ∧ π.symm c ∈ partialAllowedColors G φ v) ↔
        (relabelPartial π φ v = none ∧ c ∈ partialAllowedColors G (relabelPartial π φ) v) := by
      rw [partialAllowedColors_relabel, Finset.mem_map]
      constructor
      · rintro ⟨hnone, hc⟩
        refine ⟨by simp [relabelPartial, hnone], π.symm c, hc, by simp⟩
      · rintro ⟨hnone, c₀, hc₀, hc_eq⟩
        have hφnone : φ v = none := by cases h : φ v <;> simp [relabelPartial, h] at hnone ⊢
        have hc₀_eq : c₀ = π.symm c := by
          have : π c₀ = c := hc_eq
          rw [← this, Equiv.symm_apply_apply]
        exact ⟨hφnone, hc₀_eq ▸ hc₀⟩
    rw [hcard]
    by_cases hcond : φ v = none ∧ π.symm c ∈ partialAllowedColors G φ v
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
    · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond)]

/-- Acceptance rule commutes with palette relabeling. -/
private theorem slackGreedyAccept_relabel {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Equiv.Perm (Fin χ)) (φ prop : V → Option (Fin χ)) :
    relabelPartial π (slackGreedyAccept G φ prop) =
      slackGreedyAccept G (relabelPartial π φ) (relabelPartial π prop) := by
  funext v
  dsimp only [relabelPartial]
  cases hφv : φ v with
  | some c =>
    rw [slackGreedyAccept_of_some hφv, Option.map_some]
    have hrel : relabelPartial π φ v = some (π c) := by simp [relabelPartial, hφv]
    rw [slackGreedyAccept_of_some hrel]
  | none =>
    rw [slackGreedyAccept_of_none hφv]
    have hrel : relabelPartial π φ v = none := by simp [relabelPartial, hφv]
    rw [slackGreedyAccept_of_none hrel]
    cases hpv : prop v with
    | none => simp [relabelPartial, hpv]
    | some c =>
      have hprel : relabelPartial π prop v = some (π c) := by simp [relabelPartial, hpv]
      rw [hprel]
      dsimp only
      have hiff : (∀ u : V, G.Adj v u → prop u ≠ some c) ↔
          (∀ u : V, G.Adj v u → relabelPartial π prop u ≠ some (π c)) := by
        constructor
        · intro h u hvu hEq
          cases hpu : prop u with
          | none => simp [relabelPartial, hpu] at hEq
          | some cu =>
            simp only [relabelPartial, hpu, Option.map_some, Option.some.injEq] at hEq
            exact h u hvu (by rw [hpu, π.injective hEq])
        · intro h u hvu hpu
          exact h u hvu (by simp [relabelPartial, hpu])
      by_cases hok : ∀ u : V, G.Adj v u → prop u ≠ some c
      · rw [ite_eq_left hok, ite_eq_left (hiff.mp hok), Option.map_some]
      · rw [ite_eq_right hok, ite_eq_right (mt hiff.mpr hok), Option.map_none]

/-- **Remark 4.6, palette-permutation invariance (`rem:balance-expectation`)**: Relabeling the
palette by any permutation `π : Equiv.Perm (Fin χ)` leaves the law of Algorithm 2 after any number
`t` of iterations strictly invariant. -/
theorem slack_greedy_perm_invariant {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : Equiv.Perm (Fin χ)) (t : ℕ) :
    let C := slackGreedyChain G χ hχ p hp0 hp1
    ((C ^ t) (fun _ => none)).map (fun φ v => (φ v).map π) = (C ^ t) (fun _ => none) := by
  classical
  intro C
  have hstep_comm : ∀ φ : V → Option (Fin χ),
      (C.step φ).map (relabelPartial π) = C.step (relabelPartial π φ) := by
    intro φ
    dsimp only [C]
    rw [slackGreedyChain_step_eq, slackGreedyChain_step_eq, PMF.map_comp]
    have hpi_comm : (pi fun v : V => slackVertexProp G χ hχ p hp0 hp1 φ v).map (relabelPartial π) =
        pi fun v : V => slackVertexProp G χ hχ p hp0 hp1 (relabelPartial π φ) v := by
      ext prop
      rw [PMF.map_apply, tsum_eq_single (relabelPartial π.symm prop)]
      · have hinv : relabelPartial π (relabelPartial π.symm prop) = prop :=
          (relabelPartialEquiv π).apply_symm_apply prop
        rw [hinv, ite_eq_left rfl, pi_apply, pi_apply]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← slackVertexProp_map_relabel G χ hχ p hp0 hp1 π φ v, PMF.map_apply,
          tsum_eq_single (Option.map π.symm (prop v))]
        · have h1 : Option.map π (Option.map π.symm (prop v)) = prop v := by
            cases prop v <;> simp
          rw [h1, ite_eq_left rfl]
          rfl
        · intro a ha
          rw [ite_eq_right]
          intro hEq
          apply ha
          rw [hEq]
          cases a <;> simp
      · intro a ha
        rw [ite_eq_right]
        intro hEq
        apply ha
        have h1 := congrArg (relabelPartial π.symm) hEq
        have h2 : relabelPartial π.symm (relabelPartial π a) = a :=
          (relabelPartialEquiv π).symm_apply_apply a
        rw [h2] at h1
        exact h1.symm
    rw [← hpi_comm, PMF.map_comp]
    congr 1
    funext prop
    exact slackGreedyAccept_relabel G π φ prop
  change ((C ^ t) (fun _ => none)).map (relabelPartial π) = (C ^ t) (fun _ => none)
  induction t with
  | zero =>
    rw [pow_zero]
    change (PMF.pure (fun _ : V => (none : Option (Fin χ)))).map (relabelPartial π) =
      PMF.pure (fun _ => none)
    rw [PMF.pure_map]
    congr 1
  | succ k ih =>
    rw [pow_succ_apply, PMF.map_bind]
    have hrew : (fun φ => (C.step φ).map (relabelPartial π)) =
        (C.step ∘ relabelPartial π) := funext hstep_comm
    rw [hrew, ← PMF.bind_map, ih]

/-- **Remark 4.6, exact uniform expectation (`rem:balance-expectation`)**: Every palette color
`i ∈ [χ]` has the exact same expected frequency
`E[f(i)] = (n - E[|U_T|]) / χ` at termination of Algorithm 2. -/
theorem slack_greedy_expected_frequency_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} {lam : ℝ} (hΔ : 1 ≤ G.maxDegree)
    (hχ : G.maxDegree < χ) (i : Fin χ) :
    let outPMF := (slackGreedyProtocol G χ hΔ hχ lam).run (slackInitState χ)
    pmfExpect outPMF (fun φ => (partialColorFreq φ i : ℝ)) =
      ((Fintype.card V : ℝ) - pmfExpect outPMF (fun φ => ((uncoloredSet φ).card : ℝ))) /
        (χ : ℝ) := by
  classical
  intro outPMF
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hχ
  have hout : outPMF =
      ((slackGreedyChain G χ hχ (slackP G.maxDegree χ) (slackP_nonneg hΔ hχ)
          (slackP_le_one G.maxDegree χ) ^ slackT (Fintype.card V) G.maxDegree χ lam)
        (fun _ => none)) := slackGreedyProtocol_run_eq G χ hΔ hχ lam
  -- All colors have identical expected frequency by `slack_greedy_perm_invariant`.
  have hall_eq : ∀ j : Fin χ,
      pmfExpect outPMF (fun φ => (partialColorFreq φ j : ℝ)) =
        pmfExpect outPMF (fun φ => (partialColorFreq φ i : ℝ)) := by
    intro j
    let π : Equiv.Perm (Fin χ) := Equiv.swap i j
    have hinv : outPMF.map (fun φ v => (φ v).map π) = outPMF := by
      rw [hout]
      exact slack_greedy_perm_invariant G hχ (slackP_nonneg hΔ hχ)
        (slackP_le_one G.maxDegree χ) π _
    conv_lhs => rw [← hinv]
    rw [pmfExpect_eq_sum, sum_map_mul, pmfExpect_eq_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    congr 1
    have hfreq : partialColorFreq (fun v => (φ v).map π) j = partialColorFreq φ i := by
      rw [partialColorFreq_eq_card_filter, partialColorFreq_eq_card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hφv : φ v with
      | none => simp
      | some c =>
        simp only [Option.map_some, Option.some.injEq]
        constructor
        · intro hc
          have : π c = π i := by rw [hc]; simp [π]
          exact π.injective this
        · rintro rfl; simp [π]
    rw [hfreq]
  have hsum : ∑ j : Fin χ, pmfExpect outPMF (fun φ => (partialColorFreq φ j : ℝ)) +
      pmfExpect outPMF (fun φ => ((uncoloredSet φ).card : ℝ)) = (Fintype.card V : ℝ) := by
    rw [← pmfExpect_sum, ← pmfExpect_add]
    have hconst : (fun φ : V → Option (Fin χ) =>
          (∑ j : Fin χ, (partialColorFreq φ j : ℝ)) + ((uncoloredSet φ).card : ℝ)) =
        fun _ => (Fintype.card V : ℝ) := by
      funext φ
      exact_mod_cast sum_partialColorFreq_add_card_uncolored φ
    rw [hconst, pmfExpect_const]
  have hχ_mul : (χ : ℝ) * pmfExpect outPMF (fun φ => (partialColorFreq φ i : ℝ)) +
      pmfExpect outPMF (fun φ => ((uncoloredSet φ).card : ℝ)) = (Fintype.card V : ℝ) := by
    have h1 : ∑ j : Fin χ, pmfExpect outPMF (fun φ => (partialColorFreq φ j : ℝ)) =
        (χ : ℝ) * pmfExpect outPMF (fun φ => (partialColorFreq φ i : ℝ)) := by
      simp_rw [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  rw [eq_div_iff hχ_pos.ne']
  linarith

/-- **Remark 4.6, lower bound on expected frequency (`rem:balance-expectation`)**:
For every palette color `i ∈ [χ]`,
`E[f(i)] ≥ (n - n^{-(λ + 2)}) / χ`. -/
theorem slack_greedy_expected_frequency_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} {lam : ℝ} (hΔ : 1 ≤ G.maxDegree)
    (hχ : G.maxDegree < χ) (hlam : 1 ≤ lam) (i : Fin χ) :
    let outPMF := (slackGreedyProtocol G χ hΔ hχ lam).run (slackInitState χ)
    ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) ^ (-(lam + 2))) / (χ : ℝ) ≤
      pmfExpect outPMF (fun φ => (partialColorFreq φ i : ℝ)) := by
  classical
  intro outPMF
  rw [slack_greedy_expected_frequency_eq G hΔ hχ i]
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hχ
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hout : outPMF =
      ((slackGreedyChain G χ hχ (slackP G.maxDegree χ) (slackP_nonneg hΔ hχ)
          (slackP_le_one G.maxDegree χ) ^ slackT (Fintype.card V) G.maxDegree χ lam)
        (fun _ => none)) := slackGreedyProtocol_run_eq G χ hΔ hχ lam
  have huncol_le : pmfExpect outPMF (fun φ => ((uncoloredSet φ).card : ℝ)) ≤
      (Fintype.card V : ℝ) ^ (-(lam + 2)) := by
    have hcard : ∀ φ : V → Option (Fin χ),
        ((uncoloredSet φ).card : ℝ) = ∑ v : V, if φ v = none then (1 : ℝ) else 0 := fun φ => by
      have h1 : (uncoloredSet φ).card = (Finset.univ.filter fun v : V => φ v = none).card := by
        congr 1; ext v; simp [mem_uncoloredSet]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard]
    rw [pmfExpect_sum]
    calc ∑ v : V, pmfExpect outPMF (fun φ => if φ v = none then (1 : ℝ) else 0)
        = ∑ v : V, (outPMF.toOuterMeasure {φ | φ v = none}).toReal := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [pmfExpect_eq_sum, toOuterMeasure_toReal_eq_sum_ite]
            exact Finset.sum_congr rfl fun φ _ => by simp only [Set.mem_ofPred_eq]
      _ ≤ ∑ _v : V, slackTheta G.maxDegree χ ^ slackT (Fintype.card V) G.maxDegree χ lam := by
            rw [hout]
            exact Finset.sum_le_sum fun v _ => slack_greedy_uncolored_prob_le G hΔ hχ _ v
      _ = (Fintype.card V : ℝ) *
            slackTheta G.maxDegree χ ^ slackT (Fintype.card V) G.maxDegree χ lam := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (-(lam + 3)) :=
            mul_le_mul_of_nonneg_left (slackTheta_pow_slackT_le hn2 hΔ hχ hlam) hn_pos.le
      _ = (Fintype.card V : ℝ) ^ (-(lam + 2)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (Fintype.card V : ℝ)]
            rw [← Real.rpow_add hn_pos]
            congr 1; ring
  exact div_le_div_of_nonneg_right (by linarith) hχ_pos.le

/-! ### Corollaries 4.7, 4.8, 4.9, and Theorem B -/

/-- Helper: `G.maxDegree + 1 ≤ Fintype.card V` whenever `1 ≤ G.maxDegree`. -/
private theorem maxDegree_add_one_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) : G.maxDegree + 1 ≤ Fintype.card V := by
  have : Nonempty V := nonempty_of_maxDegree_pos G hΔ
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-- Helper: `Real.log x < x / 2` for every `x > 0`. -/
private theorem log_lt_half {x : ℝ} (hx : 0 < x) : Real.log x < x / 2 := by
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx.ne' (by norm_num)
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  linarith

/-- Helper: bandwidth bound `Nat.clog 2 χ + 1 ≤ (K + 2) * lg n` whenever `n ≥ 2`, `1 ≤ K`,
`1 ≤ χ`, and `χ ≤ n ^ K`. -/
private theorem clog_add_one_le_of_le_pow {n χ K : ℕ} (hn : 2 ≤ n) (hχ : 1 ≤ χ)
    (hχ_le : (χ : ℝ) ≤ (n : ℝ) ^ K) :
    ((Nat.clog 2 χ + 1 : ℕ) : ℝ) ≤ ((K : ℝ) + 2) * lg (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hlg_ge1 : 1 ≤ lg (n : ℝ) := one_le_lg_of_two_le hn
  have hclog : (Nat.clog 2 χ : ℝ) ≤ lg (χ : ℝ) + 1 := nat_clog_two_le_logb_add_one hχ
  have hlg_le : lg (χ : ℝ) ≤ (K : ℝ) * lg (n : ℝ) := by
    rw [lg_eq_log_div, lg_eq_log_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    calc Real.log (χ : ℝ) ≤ Real.log ((n : ℝ) ^ K) := Real.log_le_log hχ_pos hχ_le
      _ = (K : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) K
  push_cast
  nlinarith

/-- Helper: monotonicity of the full upper-balanced coloring probability in the frequency cap. -/
private theorem upperBalanced_prob_mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {χ : ℕ} {μ : PMF (V → Option (Fin χ))} {F₁ F₂ p : ℝ} (hF : F₁ ≤ F₂)
    (hp : p ≤ (μ.toOuterMeasure {φ | ∃ hfull : ∀ v : V, (φ v).isSome,
      IsUpperBalanced G F₁ (partialToTotal φ hfull)}).toReal) :
    p ≤ (μ.toOuterMeasure {φ | ∃ hfull : ∀ v : V, (φ v).isSome,
      IsUpperBalanced G F₂ (partialToTotal φ hfull)}).toReal := by
  refine hp.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono ?_))
  rintro φ ⟨hfull, hbal⟩
  obtain ⟨hprop, hcap⟩ := isUpperBalanced_iff.mp hbal
  exact ⟨hfull, isUpperBalanced_iff.mpr ⟨hprop, fun i hi => (hcap i hi).trans hF⟩⟩

/-- **Corollary 4.7 (`cor:slack-greedy-fractional`)**: For any fractional palette slack `0 < ρ ≤ 1`
and `χ = Δ + ⌈ρ (Δ + 1)⌉`, Algorithm 2 uses `χ ≤ (1 + ρ) (Δ + 1)` colors and, with probability at
least `1 - n^{-λ}`, outputs a proper upper-balanced coloring with cap
`min {n, C_cap (λ + 1) (σ lg n / ρ + lg n)}` (for an explicit absolute constant `C_cap > 0`),
in `O((λ + 1) lg n)` `CONGEST` rounds, `O(lg n)`-bit messages, and `O((m + n) (λ + 1) lg n)`
expected sequential time. -/
theorem slack_greedy_fractional :
    ∃ C_cap C_round C_bw : ℝ, 0 < C_cap ∧ 0 < C_round ∧ 0 < C_bw ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {lam ρ : ℝ}, 1 ≤ lam → 0 < ρ → ρ ≤ 1 → ∀ (hΔ : 1 ≤ G.maxDegree),
        let χ := G.maxDegree + ⌈ρ * ((G.maxDegree : ℝ) + 1)⌉₊
        ∃ hχ : G.maxDegree < χ,
          let proto := slackGreedyProtocol G χ hΔ hχ lam
          let F := min (Fintype.card V : ℝ)
            (C_cap * (lam + 1) *
              (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ +
                lg (Fintype.card V : ℝ)))
          (χ : ℝ) ≤ (1 + ρ) * ((G.maxDegree : ℝ) + 1) ∧
          (1 - (Fintype.card V : ℝ) ^ (-lam) ≤ ((proto.run (slackInitState χ)).toOuterMeasure
            {φ : V → Option (Fin χ) | ∃ hfull : ∀ v : V, (φ v).isSome,
              IsUpperBalanced G F (partialToTotal φ hfull)}).toReal) ∧
          (proto.rounds : ℝ) ≤ C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
          proto.HasBandwidthLe (Nat.clog 2 χ + 1) ∧
          ((Nat.clog 2 χ + 1 : ℕ) : ℝ) ≤ C_bw * lg (Fintype.card V : ℝ) ∧
          (((2 * edgeCount G + Fintype.card V) *
              slackT (Fintype.card V) G.maxDegree χ lam : ℕ) : ℝ) ≤
            (C_round / 2) *
              (((2 * edgeCount G + Fintype.card V : ℕ) : ℝ) *
                ((lam + 1) * lg (Fintype.card V : ℝ))) := by
  let C_T : ℝ := 2 * Real.log 2 / Real.log (4 / 3) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hCT_pos : 0 < C_T := by positivity
  let C_cap : ℝ := max (2 * C_T) (7 * Real.log 2 / 2 + 1)
  refine ⟨C_cap, 2 * C_T, 4, by positivity, by positivity, by norm_num, ?_⟩
  intro V _ G _ lam ρ hlam hρ0 hρ1 hΔ χ
  have hΔ1_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hceil_pos : 0 < ⌈ρ * ((G.maxDegree : ℝ) + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hχ : G.maxDegree < χ := by dsimp only [χ]; omega
  refine ⟨hχ, ?_⟩
  intro proto F
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hlg1 : 1 ≤ lg (Fintype.card V : ℝ) := one_le_lg_of_two_le hn2
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hχ_upper : (χ : ℝ) ≤ (1 + ρ) * ((G.maxDegree : ℝ) + 1) := by
    dsimp only [χ]
    push_cast
    have hceil_lt : (⌈ρ * ((G.maxDegree : ℝ) + 1)⌉₊ : ℝ) < ρ * ((G.maxDegree : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hχ_le_n2 : (χ : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℕ) := by
    have hΔn : (G.maxDegree : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast maxDegree_add_one_le_card G hΔ
    have hn2R : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hs_ge : ρ * ((G.maxDegree : ℝ) + 1) ≤ (χ : ℝ) - (G.maxDegree : ℝ) := by
    dsimp only [χ]
    push_cast
    have hle : ρ * ((G.maxDegree : ℝ) + 1) ≤ (⌈ρ * ((G.maxDegree : ℝ) + 1)⌉₊ : ℝ) :=
      Nat.le_ceil _
    linarith
  have hs_pos : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := lt_of_lt_of_le (by positivity) hs_ge
  obtain ⟨hprob, hrounds, hT_le, hbw, _⟩ := slack_greedy_main G hΔ hχ hlam
  -- Bound `slackPsi ≤ F`.
  have hμ_le : slackMu (Fintype.card V) G.maxDegree χ lam ≤
      C_T * (lam + 1) *
        (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ) := by
    rw [slackMu_eq, baseIdealFreq_eq_div]
    have hp1 : slackP G.maxDegree χ ≤ 1 := slackP_le_one G.maxDegree χ
    have hnum : slackP G.maxDegree χ * (Fintype.card V : ℝ) *
        (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) ≤
        (Fintype.card V : ℝ) * (C_T * ((lam + 1) * lg (Fintype.card V : ℝ))) := by
      have h1 : slackP G.maxDegree χ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) := by
        nlinarith [slackP_nonneg hΔ hχ]
      calc slackP G.maxDegree χ * (Fintype.card V : ℝ) *
              (slackT (Fintype.card V) G.maxDegree χ lam : ℝ)
          ≤ (Fintype.card V : ℝ) * (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ (Fintype.card V : ℝ) * (C_T * ((lam + 1) * lg (Fintype.card V : ℝ))) :=
            mul_le_mul_of_nonneg_left hT_le hn_pos.le
    calc slackP G.maxDegree χ * (Fintype.card V : ℝ) *
            (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ))
        ≤ ((Fintype.card V : ℝ) * (C_T * ((lam + 1) * lg (Fintype.card V : ℝ)))) /
            (ρ * ((G.maxDegree : ℝ) + 1)) := by
          exact (div_le_div_of_nonneg_right hnum hs_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hs_ge)
      _ = C_T * (lam + 1) *
            ((Fintype.card V : ℝ) / ((G.maxDegree + 1 : ℕ) : ℝ) * lg (Fintype.card V : ℝ) / ρ) := by
          push_cast; field_simp
  have hR_le : slackRprop (Fintype.card V) χ lam ≤
      3 * Real.log 2 * ((lam + 1) * lg (Fintype.card V : ℝ)) := by
    rw [slackRprop_eq]
    have hlog_eq : Real.log (Fintype.card V : ℝ) = Real.log 2 * lg (Fintype.card V : ℝ) := by
      rw [lg_eq_log_div, mul_div_cancel₀ _ hlog2.ne']
    have hlogχ : Real.log (χ : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) := by
      calc Real.log (χ : ℝ) ≤ Real.log ((Fintype.card V : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < χ)) hχ_le_n2
        _ = 2 * Real.log (Fintype.card V : ℝ) := by rw [Real.log_pow]; norm_num
    have hlogn_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    have hlam5 : lam + 5 ≤ 3 * (lam + 1) := by linarith
    rw [hlog_eq] at hlogχ ⊢
    nlinarith
  have hΨ_le_F : (slackPsi (Fintype.card V) G.maxDegree χ lam : ℝ) ≤ F := by
    refine le_min (by exact_mod_cast slackPsi_le_left _ _ _ _) ?_
    have hlin := slackPsi_le_linear (n := Fintype.card V) (by omega) hΔ hχ hlam
    have hC1 : 2 * C_T ≤ C_cap := le_max_left _ _
    have hC2 : 7 * Real.log 2 / 2 + 1 ≤ C_cap := le_max_right _ _
    have h1le : 1 ≤ (lam + 1) * lg (Fintype.card V : ℝ) := by nlinarith
    have hterm_nn : 0 ≤ (lam + 1) *
        (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ) := by
      have := baseIdealFreq_nonneg (Fintype.card V) G.maxDegree
      positivity
    have hlg_nn : 0 ≤ (lam + 1) * lg (Fintype.card V : ℝ) := by positivity
    calc (slackPsi (Fintype.card V) G.maxDegree χ lam : ℝ)
        ≤ 2 * slackMu (Fintype.card V) G.maxDegree χ lam +
            7 * slackRprop (Fintype.card V) χ lam / 6 + 1 := hlin
      _ ≤ 2 * (C_T * (lam + 1) *
              (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ)) +
            7 * (3 * Real.log 2 * ((lam + 1) * lg (Fintype.card V : ℝ))) / 6 +
            (lam + 1) * lg (Fintype.card V : ℝ) := by linarith
      _ = (2 * C_T) * ((lam + 1) *
              (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ)) +
            (7 * Real.log 2 / 2 + 1) * ((lam + 1) * lg (Fintype.card V : ℝ)) := by ring
      _ ≤ C_cap * ((lam + 1) *
              (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ)) +
            C_cap * ((lam + 1) * lg (Fintype.card V : ℝ)) := by nlinarith
      _ = C_cap * (lam + 1) *
            (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ +
              lg (Fintype.card V : ℝ)) := by ring
  refine ⟨hχ_upper, upperBalanced_prob_mono hΨ_le_F hprob, ?_, hbw, ?_, ?_⟩
  · rw [hrounds]
    push_cast
    linarith
  · have hbw_bound := clog_add_one_le_of_le_pow (K := 2) hn2 (by omega) hχ_le_n2
    push_cast at hbw_bound ⊢
    linarith
  · push_cast
    have hmul := mul_le_mul_of_nonneg_left hT_le
      (show (0 : ℝ) ≤ ((2 * edgeCount G + Fintype.card V : ℕ) : ℝ) by positivity)
    push_cast at hmul ⊢
    linarith

/-- **Corollary 4.8 (`cor:slack-greedy-near-exact`)**: For every finite graph `G` with `Δ ≥ 1`,
`n ≥ 3`, and `L = ⌈ln n⌉₊`, setting `χ = Δ + ⌈(Δ + 1) / L⌉₊ ≤ (1 + 1 / L) (Δ + 1)` yields,
for an explicit absolute constant `C₀ > 0`, a proper coloring with frequency cap
`min {n, C₀ (λ + 1) (σ lg² n + lg n)}` with probability at least `1 - n^{-λ}`, in
`O((λ + 1) lg n)` `CONGEST` rounds, `O(lg n)`-bit messages, and `O((m + n) (λ + 1) lg n)`
expected sequential time. -/
theorem slack_greedy_near_exact :
    ∃ C₀ C_round C_bw : ℝ, 0 < C₀ ∧ 0 < C_round ∧ 0 < C_bw ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {lam : ℝ}, 1 ≤ lam → 3 ≤ Fintype.card V → ∀ (hΔ : 1 ≤ G.maxDegree),
        let L := ⌈Real.log (Fintype.card V : ℝ)⌉₊
        let χ := G.maxDegree + ⌈((G.maxDegree : ℝ) + 1) / (L : ℝ)⌉₊
        ∃ hχ : G.maxDegree < χ,
          let proto := slackGreedyProtocol G χ hΔ hχ lam
          let F := min (Fintype.card V : ℝ)
            (C₀ * (lam + 1) *
              (baseIdealFreq (Fintype.card V) G.maxDegree * (lg (Fintype.card V : ℝ)) ^ 2 +
                lg (Fintype.card V : ℝ)))
          (χ : ℝ) ≤ (1 + 1 / (L : ℝ)) * ((G.maxDegree : ℝ) + 1) ∧
          (1 - (Fintype.card V : ℝ) ^ (-lam) ≤ ((proto.run (slackInitState χ)).toOuterMeasure
            {φ : V → Option (Fin χ) | ∃ hfull : ∀ v : V, (φ v).isSome,
              IsUpperBalanced G F (partialToTotal φ hfull)}).toReal) ∧
          (proto.rounds : ℝ) ≤ C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
          proto.HasBandwidthLe (Nat.clog 2 χ + 1) ∧
          ((Nat.clog 2 χ + 1 : ℕ) : ℝ) ≤ C_bw * lg (Fintype.card V : ℝ) ∧
          (((2 * edgeCount G + Fintype.card V) *
              slackT (Fintype.card V) G.maxDegree χ lam : ℕ) : ℝ) ≤
            (C_round / 2) *
              (((2 * edgeCount G + Fintype.card V : ℕ) : ℝ) *
                ((lam + 1) * lg (Fintype.card V : ℝ))) := by
  obtain ⟨C_cap, C_round, C_bw, hCcap, hCr, hCbw, hfrac⟩ := slack_greedy_fractional
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₀ : ℝ := C_cap * (Real.log 2 + 1)
  refine ⟨C₀, C_round, C_bw, by positivity, hCr, hCbw, ?_⟩
  intro V _ G _ lam hlam hn3 hΔ L χ
  have hln_gt1 : 1 < Real.log (Fintype.card V : ℝ) := by
    have he3 : Real.exp 1 < (Fintype.card V : ℝ) := by
      have h3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn3
      linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  have hL_ge1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  let ρ : ℝ := 1 / (L : ℝ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [div_le_one hL_pos]; exact hL_ge1R
  have hχ_eq : χ = G.maxDegree + ⌈ρ * ((G.maxDegree : ℝ) + 1)⌉₊ := by
    dsimp only [χ, ρ]
    rw [one_div_mul_eq_div]
  have hlg1 : 1 ≤ lg (Fintype.card V : ℝ) := one_le_lg_of_two_le (by omega)
  have hL_le : (L : ℝ) ≤ (Real.log 2 + 1) * lg (Fintype.card V : ℝ) := by
    have hceil : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le
    have hlog_eq : Real.log (Fintype.card V : ℝ) = Real.log 2 * lg (Fintype.card V : ℝ) := by
      rw [lg_eq_log_div, mul_div_cancel₀ _ hlog2.ne']
    rw [hlog_eq] at hceil
    nlinarith
  have hF_le : min (Fintype.card V : ℝ)
      (C_cap * (lam + 1) *
        (baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ +
          lg (Fintype.card V : ℝ))) ≤
      min (Fintype.card V : ℝ)
        (C₀ * (lam + 1) *
          (baseIdealFreq (Fintype.card V) G.maxDegree * (lg (Fintype.card V : ℝ)) ^ 2 +
            lg (Fintype.card V : ℝ))) := by
    refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
    have hdiv_ρ : baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) / ρ =
        baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) * (L : ℝ) := by
      dsimp only [ρ]; field_simp
    rw [hdiv_ρ]
    have hσ_nn : 0 ≤ baseIdealFreq (Fintype.card V) G.maxDegree :=
      baseIdealFreq_nonneg (Fintype.card V) G.maxDegree
    have h1 : baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) * (L : ℝ) ≤
        (Real.log 2 + 1) *
          (baseIdealFreq (Fintype.card V) G.maxDegree * (lg (Fintype.card V : ℝ)) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hL_le
        (show 0 ≤ baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) by
          positivity)
      linarith [show baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) *
          ((Real.log 2 + 1) * lg (Fintype.card V : ℝ)) =
        (Real.log 2 + 1) *
          (baseIdealFreq (Fintype.card V) G.maxDegree * (lg (Fintype.card V : ℝ)) ^ 2) by ring]
    have h2 : lg (Fintype.card V : ℝ) ≤ (Real.log 2 + 1) * lg (Fintype.card V : ℝ) := by
      nlinarith
    have h3 : baseIdealFreq (Fintype.card V) G.maxDegree * lg (Fintype.card V : ℝ) * (L : ℝ) +
        lg (Fintype.card V : ℝ) ≤
        (Real.log 2 + 1) *
          (baseIdealFreq (Fintype.card V) G.maxDegree * (lg (Fintype.card V : ℝ)) ^ 2 +
            lg (Fintype.card V : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C_cap * (lam + 1) by positivity)
    dsimp only [C₀]
    linarith
  -- Transfer Corollary 4.7 across the definitional equality `χ = Δ + ⌈ρ (Δ + 1)⌉₊`.
  have htransfer : ∀ (χ₁ : ℕ), χ₁ = G.maxDegree + ⌈ρ * ((G.maxDegree : ℝ) + 1)⌉₊ →
      ∃ hχ : G.maxDegree < χ₁,
        let proto := slackGreedyProtocol G χ₁ hΔ hχ lam
        let F := min (Fintype.card V : ℝ)
          (C₀ * (lam + 1) *
            (baseIdealFreq (Fintype.card V) G.maxDegree * (lg (Fintype.card V : ℝ)) ^ 2 +
              lg (Fintype.card V : ℝ)))
        (χ₁ : ℝ) ≤ (1 + 1 / (L : ℝ)) * ((G.maxDegree : ℝ) + 1) ∧
        (1 - (Fintype.card V : ℝ) ^ (-lam) ≤
          ((proto.run (slackInitState χ₁)).toOuterMeasure
            {φ : V → Option (Fin χ₁) |
              ∃ hfull : ∀ v : V, (φ v).isSome,
                IsUpperBalanced G F (partialToTotal φ hfull)}).toReal) ∧
        (proto.rounds : ℝ) ≤ C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
        proto.HasBandwidthLe (Nat.clog 2 χ₁ + 1) ∧
        ((Nat.clog 2 χ₁ + 1 : ℕ) : ℝ) ≤ C_bw * lg (Fintype.card V : ℝ) ∧
        (((2 * edgeCount G + Fintype.card V) *
            slackT (Fintype.card V) G.maxDegree χ₁ lam : ℕ) : ℝ) ≤
          (C_round / 2) *
            (((2 * edgeCount G + Fintype.card V : ℕ) : ℝ) *
              ((lam + 1) * lg (Fintype.card V : ℝ))) := by
    rintro _ rfl
    obtain ⟨hχ', hχ_upper, hprob, hrounds, hbw, hbw_lg, hwork⟩ := hfrac G hlam hρ0 hρ1 hΔ
    exact ⟨hχ', hχ_upper, upperBalanced_prob_mono hF_le hprob, hrounds, hbw, hbw_lg, hwork⟩
  exact htransfer χ hχ_eq

/-- **Corollary 4.9 (`cor:slack-greedy-sublog`)**: For fixed `λ ≥ 1` and all `n ≥ 16`, setting
`χ = Δ + ⌈(Δ + 1) ln n / ln ln n⌉` in Algorithm 2 uses
`O((Δ + 1) lg n / lg lg n)` colors, achieves frequency cap `min {n, O_λ(σ + lg n)}`, and runs
in `O_λ(lg n / lg lg n)` `CONGEST` rounds (`O(lg n)`-bit messages) and
`O_λ((m + n) lg n / lg lg n)` expected sequential time, with probability at least `1 - n^{-λ}`. -/
theorem slack_greedy_sublog {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ (N₀ : ℕ) (C_χ C_cap C_round C_bw : ℝ),
      0 < C_χ ∧ 0 < C_cap ∧ 0 < C_round ∧ 0 < C_bw ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → ∀ (hΔ : 1 ≤ G.maxDegree),
        let χ := G.maxDegree +
          ⌈((G.maxDegree : ℝ) + 1) * Real.log (Fintype.card V : ℝ) /
            Real.log (Real.log (Fintype.card V : ℝ))⌉₊
        ∃ hχ : G.maxDegree < χ,
          let proto := slackGreedyProtocol G χ hΔ hχ lam
          let ratio := lg (Fintype.card V : ℝ) / lg (lg (Fintype.card V : ℝ))
          let F := min (Fintype.card V : ℝ)
            (C_cap * (baseIdealFreq (Fintype.card V) G.maxDegree + lg (Fintype.card V : ℝ)))
          (χ : ℝ) ≤ C_χ * ((G.maxDegree : ℝ) + 1) * ratio ∧
          (1 - (Fintype.card V : ℝ) ^ (-lam) ≤ ((proto.run (slackInitState χ)).toOuterMeasure
            {φ : V → Option (Fin χ) | ∃ hfull : ∀ v : V, (φ v).isSome,
              IsUpperBalanced G F (partialToTotal φ hfull)}).toReal) ∧
          (proto.rounds : ℝ) ≤ C_round * ratio ∧
          proto.HasBandwidthLe (Nat.clog 2 χ + 1) ∧
          ((Nat.clog 2 χ + 1 : ℕ) : ℝ) ≤ C_bw * lg (Fintype.card V : ℝ) ∧
          (((2 * edgeCount G + Fintype.card V) *
              slackT (Fintype.card V) G.maxDegree χ lam : ℕ) : ℝ) ≤
            (C_round / 2) * (((2 * edgeCount G + Fintype.card V : ℕ) : ℝ) * ratio) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  let C_Tlam : ℝ := 2 * (2 * lam + 7)
  let C_cap : ℝ := max (2 * (2 * lam + 7)) (7 * (lam + 6) * Real.log 2 / 6 + 1)
  refine ⟨16, 3, C_cap, 2 * C_Tlam, 5, by norm_num, by positivity, by positivity, by norm_num, ?_⟩
  intro V _ G _ hn16 hΔ χ
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hΔ1_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  -- Key logarithm bounds for `n ≥ 16`: `ln n > exp 1`, so `ln (ln n) > 1 > 0`.
  have hln_gt_e : Real.exp 1 < Real.log (Fintype.card V : ℝ) := by
    have h16 : (16 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn16
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog_ge : 4 * Real.log 2 ≤ Real.log (Fintype.card V : ℝ) := by
      rw [← hlog16]; exact Real.log_le_log (by norm_num) h16
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hln_pos : 0 < Real.log (Fintype.card V : ℝ) := lt_trans (Real.exp_pos 1) hln_gt_e
  have hlnln_gt1 : 1 < Real.log (Real.log (Fintype.card V : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos 1) hln_gt_e
    rwa [Real.log_exp] at this
  have hlnln_pos : 0 < Real.log (Real.log (Fintype.card V : ℝ)) := by linarith
  -- Compare `ln n / ln (ln n)` with `ratio = lg n / lg (lg n)`.
  set r_nat : ℝ := Real.log (Fintype.card V : ℝ) / Real.log (Real.log (Fintype.card V : ℝ))
  have hr_nat_gt2 : 2 < r_nat := by
    dsimp only [r_nat]
    rw [lt_div_iff₀ hlnln_pos]
    have hlt := log_lt_half hln_pos
    linarith
  have hlg_ge1 : 1 ≤ lg (Fintype.card V : ℝ) := one_le_lg_of_two_le hn2
  have hlg_pos : 0 < lg (Fintype.card V : ℝ) := by linarith
  have hlog_lg : Real.log (lg (Fintype.card V : ℝ)) =
      Real.log (Real.log (Fintype.card V : ℝ)) - Real.log (Real.log 2) := by
    rw [lg_eq_log_div, Real.log_div hln_pos.ne' hlog2.ne']
  have hloglog2_neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2 hlog2_lt1
  have hneg_loglog2_lt1 : -Real.log (Real.log 2) < 1 := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log (1 / 2 : ℝ) < Real.log (Real.log 2) :=
      Real.log_lt_log (by norm_num) h1
    rw [one_div, Real.log_inv] at h2
    linarith
  have hlog_lg_pos : 0 < Real.log (lg (Fintype.card V : ℝ)) := by linarith
  have hlog_lg_le : Real.log (lg (Fintype.card V : ℝ)) ≤
      2 * Real.log (Real.log (Fintype.card V : ℝ)) := by linarith
  have hratio_eq : lg (Fintype.card V : ℝ) / lg (lg (Fintype.card V : ℝ)) =
      Real.log (Fintype.card V : ℝ) / Real.log (lg (Fintype.card V : ℝ)) := by
    rw [lg_eq_log_div (lg (Fintype.card V : ℝ)), lg_eq_log_div (Fintype.card V : ℝ),
      div_div_div_cancel_right₀ hlog2.ne']
  have hr_nat_le_2ratio : r_nat ≤ 2 * (lg (Fintype.card V : ℝ) / lg (lg (Fintype.card V : ℝ))) := by
    rw [hratio_eq]
    dsimp only [r_nat]
    have h1 : Real.log (Fintype.card V : ℝ) / (2 * Real.log (Real.log (Fintype.card V : ℝ))) ≤
        Real.log (Fintype.card V : ℝ) / Real.log (lg (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_left hln_pos.le hlog_lg_pos hlog_lg_le
    have h2 : 2 * (Real.log (Fintype.card V : ℝ) /
        (2 * Real.log (Real.log (Fintype.card V : ℝ)))) =
        Real.log (Fintype.card V : ℝ) / Real.log (Real.log (Fintype.card V : ℝ)) := by
      field_simp
    linarith
  -- Palette bounds: `χ ≥ 2 Δ` and `χ ≤ 3 (Δ + 1) ratio`.
  have hceil_pos : 0 < ⌈((G.maxDegree : ℝ) + 1) * r_nat⌉₊ :=
    Nat.ceil_pos.mpr (by positivity)
  have hχ : G.maxDegree < χ := by
    have hrew : χ = G.maxDegree + ⌈((G.maxDegree : ℝ) + 1) * r_nat⌉₊ := by
      dsimp only [χ, r_nat]; rw [mul_div_assoc]
    omega
  refine ⟨hχ, ?_⟩
  intro proto ratio F
  have hs_ge : ((G.maxDegree : ℝ) + 1) * r_nat ≤ (χ : ℝ) - (G.maxDegree : ℝ) := by
    have hrew : χ = G.maxDegree + ⌈((G.maxDegree : ℝ) + 1) * r_nat⌉₊ := by
      dsimp only [χ, r_nat]; rw [mul_div_assoc]
    rw [hrew]
    push_cast
    have hle : ((G.maxDegree : ℝ) + 1) * r_nat ≤ (⌈((G.maxDegree : ℝ) + 1) * r_nat⌉₊ : ℝ) :=
      Nat.le_ceil _
    linarith
  have hs_pos : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := lt_of_lt_of_le (by positivity) hs_ge
  have hχ_ge_2Δ : 2 * G.maxDegree ≤ χ := by
    have h1 : (2 * G.maxDegree : ℝ) ≤ (χ : ℝ) := by
      nlinarith
    exact_mod_cast h1
  have hχ_le_rnat : (χ : ℝ) ≤ (3 / 2 : ℝ) * ((G.maxDegree : ℝ) + 1) * r_nat := by
    have hrew : χ = G.maxDegree + ⌈((G.maxDegree : ℝ) + 1) * r_nat⌉₊ := by
      dsimp only [χ, r_nat]; rw [mul_div_assoc]
    rw [hrew]
    push_cast
    have hceil_lt : (⌈((G.maxDegree : ℝ) + 1) * r_nat⌉₊ : ℝ) <
        ((G.maxDegree : ℝ) + 1) * r_nat + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hχ_upper : (χ : ℝ) ≤ 3 * ((G.maxDegree : ℝ) + 1) * ratio := by
    dsimp only [ratio]
    nlinarith
  have hχ_le_n3 : (χ : ℝ) ≤ (Fintype.card V : ℝ) ^ (3 : ℕ) := by
    have hΔn : (G.maxDegree : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast maxDegree_add_one_le_card G hΔ
    have hr_le_n : r_nat ≤ (Fintype.card V : ℝ) := by
      dsimp only [r_nat]
      calc Real.log (Fintype.card V : ℝ) / Real.log (Real.log (Fintype.card V : ℝ))
          ≤ Real.log (Fintype.card V : ℝ) / 1 :=
            div_le_div_of_nonneg_left hln_pos.le zero_lt_one hlnln_gt1.le
        _ = Real.log (Fintype.card V : ℝ) := div_one _
        _ ≤ (Fintype.card V : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
        _ ≤ (Fintype.card V : ℝ) := by linarith
    have hn16R : (16 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn16
    have h1 : (χ : ℝ) ≤ (3 / 2 : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
      nlinarith
    nlinarith [sq_nonneg (Fintype.card V : ℝ)]
  -- Since `χ ≥ 2 Δ`, `p = 1`, `θ = Δ / χ`, and `ln(1 / θ) ≥ (1 / 2) ln (ln n)`.
  have hθ_eq : slackTheta G.maxDegree χ = (G.maxDegree : ℝ) / (χ : ℝ) :=
    (slackTheta_cases hΔ hχ).2 hχ_ge_2Δ
  have hθ_pos : 0 < slackTheta G.maxDegree χ := (slackTheta_bounds hΔ hχ).1
  have hinv_ge : r_nat ≤ 1 / slackTheta G.maxDegree χ := by
    rw [hθ_eq, one_div_div, le_div_iff₀ hΔ_pos]
    nlinarith
  have hlog_inv_ge : Real.log (Real.log (Fintype.card V : ℝ)) / 2 ≤
      Real.log (1 / slackTheta G.maxDegree χ) := by
    have h1 : Real.log r_nat ≤ Real.log (1 / slackTheta G.maxDegree χ) :=
      Real.log_le_log (by positivity) hinv_ge
    have h2 : Real.log r_nat =
        Real.log (Real.log (Fintype.card V : ℝ)) -
          Real.log (Real.log (Real.log (Fintype.card V : ℝ))) :=
      Real.log_div hln_pos.ne' hlnln_pos.ne'
    have h3 : Real.log (Real.log (Real.log (Fintype.card V : ℝ))) <
        Real.log (Real.log (Fintype.card V : ℝ)) / 2 := log_lt_half hlnln_pos
    linarith
  have hlog_inv_pos : 0 < Real.log (1 / slackTheta G.maxDegree χ) := by linarith
  -- Bound `T ≤ (2 λ + 7) r_nat ≤ C_Tlam * ratio`.
  have hT_le_rnat : (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) ≤ (2 * lam + 7) * r_nat := by
    rw [slackT_eq]
    have hceil : (⌈(lam + 3) * Real.log (Fintype.card V : ℝ) /
          Real.log (1 / slackTheta G.maxDegree χ)⌉₊ : ℝ) ≤
        (lam + 3) * Real.log (Fintype.card V : ℝ) / Real.log (1 / slackTheta G.maxDegree χ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv : (lam + 3) * Real.log (Fintype.card V : ℝ) /
          Real.log (1 / slackTheta G.maxDegree χ) ≤
        (lam + 3) * Real.log (Fintype.card V : ℝ) /
          (Real.log (Real.log (Fintype.card V : ℝ)) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_inv_ge
    have hrew : (lam + 3) * Real.log (Fintype.card V : ℝ) /
          (Real.log (Real.log (Fintype.card V : ℝ)) / 2) = (2 * lam + 6) * r_nat := by
      dsimp only [r_nat]; field_simp; ring
    linarith
  have hT_le_ratio : (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) ≤ C_Tlam * ratio := by
    dsimp only [C_Tlam, ratio]
    nlinarith
  -- Bound `μ ≤ (2 λ + 7) σ` and `R_prop ≤ (λ + 6) ln 2 * lg n`.
  have hμ_le : slackMu (Fintype.card V) G.maxDegree χ lam ≤
      (2 * lam + 7) * baseIdealFreq (Fintype.card V) G.maxDegree := by
    rw [slackMu_eq, baseIdealFreq_eq_div]
    have hp1 : slackP G.maxDegree χ ≤ 1 := slackP_le_one G.maxDegree χ
    have hnum : slackP G.maxDegree χ * (Fintype.card V : ℝ) *
        (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) ≤
        (Fintype.card V : ℝ) * ((2 * lam + 7) * r_nat) := by
      have h1 : slackP G.maxDegree χ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) := by
        nlinarith [slackP_nonneg hΔ hχ]
      exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hT_le_rnat hn_pos.le)
    calc slackP G.maxDegree χ * (Fintype.card V : ℝ) *
            (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ))
        ≤ ((Fintype.card V : ℝ) * ((2 * lam + 7) * r_nat)) /
            (((G.maxDegree : ℝ) + 1) * r_nat) :=
          (div_le_div_of_nonneg_right hnum hs_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hs_ge)
      _ = (2 * lam + 7) * ((Fintype.card V : ℝ) / ((G.maxDegree + 1 : ℕ) : ℝ)) := by
          have hr_ne : r_nat ≠ 0 := by linarith
          push_cast; field_simp
  have hR_le : slackRprop (Fintype.card V) χ lam ≤
      (lam + 6) * Real.log 2 * lg (Fintype.card V : ℝ) := by
    rw [slackRprop_eq]
    have hlog_eq : Real.log (Fintype.card V : ℝ) = Real.log 2 * lg (Fintype.card V : ℝ) := by
      rw [lg_eq_log_div, mul_div_cancel₀ _ hlog2.ne']
    have hlogχ : Real.log (χ : ℝ) ≤ 3 * Real.log (Fintype.card V : ℝ) := by
      calc Real.log (χ : ℝ) ≤ Real.log ((Fintype.card V : ℝ) ^ (3 : ℕ)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < χ)) hχ_le_n3
        _ = 3 * Real.log (Fintype.card V : ℝ) := by rw [Real.log_pow]; norm_num
    rw [hlog_eq] at hlogχ ⊢
    linarith
  have hΨ_le_F : (slackPsi (Fintype.card V) G.maxDegree χ lam : ℝ) ≤ F := by
    refine le_min (by exact_mod_cast slackPsi_le_left _ _ _ _) ?_
    have hlin := slackPsi_le_linear (n := Fintype.card V) (by omega) hΔ hχ hlam
    have hC1 : 2 * (2 * lam + 7) ≤ C_cap := le_max_left _ _
    have hC2 : 7 * (lam + 6) * Real.log 2 / 6 + 1 ≤ C_cap := le_max_right _ _
    have hσ_nn : 0 ≤ baseIdealFreq (Fintype.card V) G.maxDegree :=
      baseIdealFreq_nonneg (Fintype.card V) G.maxDegree
    calc (slackPsi (Fintype.card V) G.maxDegree χ lam : ℝ)
        ≤ 2 * slackMu (Fintype.card V) G.maxDegree χ lam +
            7 * slackRprop (Fintype.card V) χ lam / 6 + 1 := hlin
      _ ≤ 2 * ((2 * lam + 7) * baseIdealFreq (Fintype.card V) G.maxDegree) +
            7 * ((lam + 6) * Real.log 2 * lg (Fintype.card V : ℝ)) / 6 +
            lg (Fintype.card V : ℝ) := by linarith
      _ = (2 * (2 * lam + 7)) * baseIdealFreq (Fintype.card V) G.maxDegree +
            (7 * (lam + 6) * Real.log 2 / 6 + 1) * lg (Fintype.card V : ℝ) := by ring
      _ ≤ C_cap * baseIdealFreq (Fintype.card V) G.maxDegree +
            C_cap * lg (Fintype.card V : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hC1 hσ_nn)
              (mul_le_mul_of_nonneg_right hC2 hlg_pos.le)
      _ = C_cap * (baseIdealFreq (Fintype.card V) G.maxDegree + lg (Fintype.card V : ℝ)) := by
            ring
  obtain ⟨hprob, hrounds, _, hbw, _⟩ := slack_greedy_main G hΔ hχ hlam
  refine ⟨hχ_upper, upperBalanced_prob_mono hΨ_le_F hprob, ?_, hbw, ?_, ?_⟩
  · rw [hrounds]
    push_cast
    linarith
  · have hbw_bound := clog_add_one_le_of_le_pow (K := 3) hn2 (by omega) hχ_le_n3
    push_cast at hbw_bound ⊢
    linarith
  · push_cast
    have hmul := mul_le_mul_of_nonneg_left hT_le_ratio
      (show (0 : ℝ) ≤ ((2 * edgeCount G + Fintype.card V : ℕ) : ℝ) by positivity)
    push_cast at hmul ⊢
    linarith

/-- **Theorem B (Section 1.3)**:
1. For every `K ≥ 1`, there exist constants `C_K, C_round, C_bw > 0` such that for every finite
   graph `G` with `Δ ≥ 1`, every `λ ≥ 1`, and every integer `χ` with `Δ < χ ≤ n ^ K` (i.e.,
   `O(lg n)`-bit color identifiers), `slackGreedyProtocol` runs in at most
   `C_round (λ + 1) lg n` `CONGEST` rounds (independent of diameter `D`) with at most
   `C_bw lg n`-bit messages and, with probability at least `1 - n^{-λ}`, computes a proper
   coloring using at most `χ` colors in which every used color has frequency at most
   `min {n, C_K (λ + 1) (n lg n / (χ - Δ) + lg n)}`.
2. In particular, for `n ≥ 3` and the near-exact palette `χ = Δ + ⌈(Δ + 1) / ⌈ln n⌉₊⌉₊`, there
   exist absolute constants `C₀, C_round₀, C_bw₀ > 0` achieving cap
   `min {n, C₀ (λ + 1) (σ lg² n + lg n)}` in `≤ C_round₀ (λ + 1) lg n` `CONGEST` rounds with
   `≤ C_bw₀ lg n`-bit messages. -/
theorem thmB_slack_greedy :
    (∀ (K : ℕ), 1 ≤ K →
      ∃ C_K C_round C_bw : ℝ, 0 < C_K ∧ 0 < C_round ∧ 0 < C_bw ∧
        ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
          {χ : ℕ} {lam : ℝ} (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ),
          (χ : ℝ) ≤ (Fintype.card V : ℝ) ^ K → 1 ≤ lam →
          let proto := slackGreedyProtocol G χ hΔ hχ lam
          let F := min (Fintype.card V : ℝ)
            (C_K * (lam + 1) *
              ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) /
                  ((χ : ℝ) - (G.maxDegree : ℝ)) +
                lg (Fintype.card V : ℝ)))
          (proto.rounds : ℝ) ≤ C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
          proto.HasBandwidthLe (Nat.clog 2 χ + 1) ∧
          ((Nat.clog 2 χ + 1 : ℕ) : ℝ) ≤ C_bw * lg (Fintype.card V : ℝ) ∧
          1 - (Fintype.card V : ℝ) ^ (-lam) ≤
            ((proto.run (slackInitState χ)).toOuterMeasure
              {φ : V → Option (Fin χ) |
                ∃ hfull : ∀ v : V, (φ v).isSome,
                  IsUpperBalanced G F (partialToTotal φ hfull)}).toReal) ∧
    (∃ C₀ C_round₀ C_bw₀ : ℝ, 0 < C₀ ∧ 0 < C_round₀ ∧ 0 < C_bw₀ ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {lam : ℝ}, 1 ≤ lam → 3 ≤ Fintype.card V → ∀ (hΔ : 1 ≤ G.maxDegree),
        let L := ⌈Real.log (Fintype.card V : ℝ)⌉₊
        let χ := G.maxDegree + ⌈((G.maxDegree : ℝ) + 1) / (L : ℝ)⌉₊
        ∃ hχ : G.maxDegree < χ,
          let proto := slackGreedyProtocol G χ hΔ hχ lam
          let F := min (Fintype.card V : ℝ)
            (C₀ * (lam + 1) *
              (baseIdealFreq (Fintype.card V) G.maxDegree * (lg (Fintype.card V : ℝ)) ^ 2 +
                lg (Fintype.card V : ℝ)))
          (proto.rounds : ℝ) ≤ C_round₀ * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
          proto.HasBandwidthLe (Nat.clog 2 χ + 1) ∧
          ((Nat.clog 2 χ + 1 : ℕ) : ℝ) ≤ C_bw₀ * lg (Fintype.card V : ℝ) ∧
          1 - (Fintype.card V : ℝ) ^ (-lam) ≤
            ((proto.run (slackInitState χ)).toOuterMeasure
              {φ : V → Option (Fin χ) |
                ∃ hfull : ∀ v : V, (φ v).isSome,
                  IsUpperBalanced G F (partialToTotal φ hfull)}).toReal) := by
  constructor
  · intro K hK
    let C_T : ℝ := 2 * Real.log 2 / Real.log (4 / 3) + 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hCT_pos : 0 < C_T := by positivity
    let C_K : ℝ := max (2 * C_T) (7 * ((K : ℝ) + 3) * Real.log 2 / 6 + 1)
    refine ⟨C_K, 2 * C_T, (K : ℝ) + 2, by positivity, by positivity, by positivity, ?_⟩
    intro V _ G _ χ lam hΔ hχ hχ_pow hlam proto F
    have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hlg1 : 1 ≤ lg (Fintype.card V : ℝ) := one_le_lg_of_two_le hn2
    have hs_pos : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by
      have : (G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
      linarith
    obtain ⟨hprob, hrounds, hT_le, hbw, _⟩ := slack_greedy_main G hΔ hχ hlam
    have hμ_le : slackMu (Fintype.card V) G.maxDegree χ lam ≤
        C_T * (lam + 1) *
          ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ))) := by
      rw [slackMu_eq]
      have hp1 : slackP G.maxDegree χ ≤ 1 := slackP_le_one G.maxDegree χ
      have hnum : slackP G.maxDegree χ * (Fintype.card V : ℝ) *
          (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) ≤
          (Fintype.card V : ℝ) * (C_T * ((lam + 1) * lg (Fintype.card V : ℝ))) := by
        have h1 : slackP G.maxDegree χ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) := by
          nlinarith [slackP_nonneg hΔ hχ]
        exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hT_le hn_pos.le)
      calc slackP G.maxDegree χ * (Fintype.card V : ℝ) *
              (slackT (Fintype.card V) G.maxDegree χ lam : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ))
          ≤ ((Fintype.card V : ℝ) * (C_T * ((lam + 1) * lg (Fintype.card V : ℝ)))) /
              ((χ : ℝ) - (G.maxDegree : ℝ)) :=
            div_le_div_of_nonneg_right hnum hs_pos.le
        _ = C_T * (lam + 1) *
              ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) /
                ((χ : ℝ) - (G.maxDegree : ℝ))) := by ring
    have hR_le : slackRprop (Fintype.card V) χ lam ≤
        ((K : ℝ) + 3) * Real.log 2 * ((lam + 1) * lg (Fintype.card V : ℝ)) := by
      rw [slackRprop_eq]
      have hlog_eq : Real.log (Fintype.card V : ℝ) = Real.log 2 * lg (Fintype.card V : ℝ) := by
        rw [lg_eq_log_div, mul_div_cancel₀ _ hlog2.ne']
      have hlogχ : Real.log (χ : ℝ) ≤ (K : ℝ) * Real.log (Fintype.card V : ℝ) := by
        calc Real.log (χ : ℝ) ≤ Real.log ((Fintype.card V : ℝ) ^ K) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < χ)) hχ_pow
          _ = (K : ℝ) * Real.log (Fintype.card V : ℝ) := Real.log_pow _ K
      have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hlamK : lam + 3 + (K : ℝ) ≤ ((K : ℝ) + 3) * (lam + 1) := by nlinarith
      rw [hlog_eq] at hlogχ ⊢
      have hln_nn : 0 ≤ Real.log 2 * lg (Fintype.card V : ℝ) := by positivity
      nlinarith
    have hΨ_le_F : (slackPsi (Fintype.card V) G.maxDegree χ lam : ℝ) ≤ F := by
      refine le_min (by exact_mod_cast slackPsi_le_left _ _ _ _) ?_
      have hlin := slackPsi_le_linear (n := Fintype.card V) (by omega) hΔ hχ hlam
      have hC1 : 2 * C_T ≤ C_K := le_max_left _ _
      have hC2 : 7 * ((K : ℝ) + 3) * Real.log 2 / 6 + 1 ≤ C_K := le_max_right _ _
      have h1le : 1 ≤ (lam + 1) * lg (Fintype.card V : ℝ) := by nlinarith
      have hterm_nn : 0 ≤ (lam + 1) *
          ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ))) := by
        positivity
      have hlg_nn : 0 ≤ (lam + 1) * lg (Fintype.card V : ℝ) := by positivity
      calc (slackPsi (Fintype.card V) G.maxDegree χ lam : ℝ)
          ≤ 2 * slackMu (Fintype.card V) G.maxDegree χ lam +
              7 * slackRprop (Fintype.card V) χ lam / 6 + 1 := hlin
        _ ≤ 2 * (C_T * (lam + 1) *
                ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) /
                  ((χ : ℝ) - (G.maxDegree : ℝ)))) +
              7 * (((K : ℝ) + 3) * Real.log 2 * ((lam + 1) * lg (Fintype.card V : ℝ))) / 6 +
              (lam + 1) * lg (Fintype.card V : ℝ) := by linarith
        _ = (2 * C_T) * ((lam + 1) *
                ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) /
                  ((χ : ℝ) - (G.maxDegree : ℝ)))) +
              (7 * ((K : ℝ) + 3) * Real.log 2 / 6 + 1) * ((lam + 1) * lg (Fintype.card V : ℝ)) := by
              ring
        _ ≤ C_K * ((lam + 1) *
                ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) /
                  ((χ : ℝ) - (G.maxDegree : ℝ)))) +
              C_K * ((lam + 1) * lg (Fintype.card V : ℝ)) := by nlinarith
        _ = C_K * (lam + 1) *
              ((Fintype.card V : ℝ) * lg (Fintype.card V : ℝ) /
                  ((χ : ℝ) - (G.maxDegree : ℝ)) +
                lg (Fintype.card V : ℝ)) := by ring
    refine ⟨?_, hbw, clog_add_one_le_of_le_pow hn2 (by omega) hχ_pow,
      upperBalanced_prob_mono hΨ_le_F hprob⟩
    rw [hrounds]; push_cast; linarith
  · obtain ⟨C₀, C_round₀, C_bw₀, hC0, hCr0, hCbw0, hne⟩ := slack_greedy_near_exact
    refine ⟨C₀, C_round₀, C_bw₀, hC0, hCr0, hCbw0, ?_⟩
    intro V _ G _ lam hlam hn3 hΔ L χ
    obtain ⟨hχ, _, hprob, hrounds, hbw, hbw_lg, _⟩ := hne G hlam hn3 hΔ
    exact ⟨hχ, hrounds, hbw, hbw_lg, hprob⟩

end Papers.arxiv_2608_02920
