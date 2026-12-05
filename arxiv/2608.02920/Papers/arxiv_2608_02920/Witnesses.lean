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

public import Papers.arxiv_2608_02920.SamplerBalance
public import Papers.arxiv_2608_02920.SlackGreedyResults
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2608.02920`)

This module constructs concrete, non-degenerate finite graphs (`K₃` on `Fin 3` with `Δ = 2`, and
perfect matching graphs `matchingGraph k` on `Fin k × Bool` with `n = 2 k`, `Δ = 1`) and verifies
joint hypothesis satisfiability for every headline theorem in `Papers.arxiv_2608_02920` under
standard Lean axioms:

* **Fact 2.2** & **Lemma 3.2** (`uniform_color_frequency_upper`, `uniform_color_frequency_lower`)
  on `K₃` with `χ = 5`.
* **Fact 3.1** (`distributed_coloring_sampler`) on `K₃` with `δ = 1`, `χ = 6`, `ζ = 1 / 10`.
* **Theorem 3.3(a)** (`sampler_balance_explicit`) & **Theorem A** (`thmA_sampler_balance`) on `K₃`.
* **Theorem 3.3(b)** (`sampler_balance_relative`, explicitly discharging the load condition
  Eq. `eq:sampler-load`) on `matchingGraph 2000` (`n = 4000`, `Δ = 1`, `χ = 3`, `δ = 1`, `η = 1`).
* **Theorem 4.5** (`slack_greedy_main`) and **Remark 4.6** (`slack_greedy_expected_frequency_ge`)
  on `K₃` with `χ = 4`, `λ = 1`.
* **Corollaries 4.7–4.9** and **Theorem B** on `K₃` (`n = 3`, `Δ = 2`) and `matchingGraph k`
  (`n = 2 k ≥ N₀`, `Δ = 1`).

## Main definitions

* `Papers.arxiv_2608_02920.matchingGraph`: `k`-edge perfect matching on `Fin k × Bool`.

## Main results

* `Papers.arxiv_2608_02920.witness_paulin_self_bounding`
* `Papers.arxiv_2608_02920.witness_distributed_coloring_sampler`
* `Papers.arxiv_2608_02920.witness_sampler_balance_explicit`
* `Papers.arxiv_2608_02920.witness_sampler_balance_relative`
* `Papers.arxiv_2608_02920.witness_slack_greedy_main`
* `Papers.arxiv_2608_02920.witness_slack_greedy_fractional`
* `Papers.arxiv_2608_02920.witness_slack_greedy_near_exact`
* `Papers.arxiv_2608_02920.witness_slack_greedy_sublog`
-/

public section

namespace Papers.arxiv_2608_02920

open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

/-! ### Concrete Non-Degenerate Graphs: Perfect Matching `matchingGraph k` and Triangle `K₃` -/

/-- Perfect matching graph of `k` disjoint edges on `Fin k × Bool` (`n = 2 k`, `Δ = 1`). -/
def matchingGraph (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance instDecidableRelMatchingGraph (k : ℕ) : DecidableRel (matchingGraph k).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- Every vertex in `matchingGraph k` has exact degree `1`. -/
theorem matchingGraph_degree (k : ℕ) (v : Fin k × Bool) :
    (matchingGraph k).degree v = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (matchingGraph k).neighborFinset v = {(v.1, !v.2)} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases v with ⟨i, b⟩
    rcases w with ⟨j, c⟩
    cases b <;> cases c <;> simp [matchingGraph, Prod.ext_iff, eq_comm]
  rw [hset, Finset.card_singleton]

/-- Maximum degree of `matchingGraph k` is `1` whenever `k ≥ 1`. -/
theorem matchingGraph_maxDegree {k : ℕ} (hk : 1 ≤ k) :
    (matchingGraph k).maxDegree = 1 := by
  have : Nonempty (Fin k × Bool) := ⟨(⟨0, by omega⟩, false)⟩
  obtain ⟨v, hv⟩ := (matchingGraph k).exists_maximal_degree_vertex
  rw [hv, matchingGraph_degree]

/-- Complete graph `K₃` on `Fin 3` has maximum degree `2`. -/
theorem completeGraph_fin3_maxDegree :
    (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin 3)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin 3)).exists_maximal_degree_vertex
  rw [hv, hdeg v]

/-! ### Non-Vacuity Witnesses for Sections 2–4 and Theorems A & B -/

/-- Non-degenerate joint non-vacuity witness for **Fact 2.2** (`paulin_self_bounding_upper`,
`paulin_self_bounding_lower`) and **Lemma 3.2** (`uniform_color_frequency_upper`,
`uniform_color_frequency_lower`) on `K₃` with `χ = 5` (`Δ = 2`, `2 Δ < χ`). -/
theorem witness_paulin_self_bounding :
    let G : SimpleGraph (Fin 3) := ⊤
    let h5 : G.maxDegree < 5 := by rw [completeGraph_fin3_maxDegree]; norm_num
    let π := uniformProperColoring G 5 h5
    (∀ t : ℝ, 0 ≤ t →
      (π.toOuterMeasure
          {x : Fin 3 → Fin 5 | idealFreq 3 5 + t ≤ (colorFreq x 0 : ℝ)}).toReal ≤
        Real.exp (-(samplerGamma G.maxDegree 5 * t ^ 2 / (2 * (idealFreq 3 5 + t))))) ∧
    (∀ t : ℝ, 0 ≤ t →
      (π.toOuterMeasure
          {x : Fin 3 → Fin 5 | (colorFreq x 0 : ℝ) ≤ idealFreq 3 5 - t}).toReal ≤
        Real.exp (-(samplerGamma G.maxDegree 5 * t ^ 2 / (8 * idealFreq 3 5)))) := by
  intro G h5 π
  have h2Δ : 2 * G.maxDegree < 5 := by rw [completeGraph_fin3_maxDegree]; norm_num
  exact ⟨fun t ht => uniform_color_frequency_upper G h2Δ 0 ht,
    fun t ht => uniform_color_frequency_lower G h2Δ 0 ht⟩

/-- Non-degenerate joint non-vacuity witness for **Fact 3.1** (`distributed_coloring_sampler`)
on `K₃` with `δ = 1`, `χ = 6`, `ζ = 1 / 10`. -/
theorem witness_distributed_coloring_sampler :
    let G : SimpleGraph (Fin 3) := ⊤
    let h6 : G.maxDegree < 6 := by rw [completeGraph_fin3_maxDegree]; norm_num
    let hδ : (0 : ℝ) < 1 := by norm_num
    let x₀ : Fin 3 → Fin 6 := fun _ => 0
    let t : ℕ := ⌈samplerConst 1 * (Real.log 3 + Real.log 10)⌉₊
    dist ((lazyLocalMetropolisChain G 6 (by norm_num) (pDelta 1)
        (pDelta_nonneg hδ) (pDelta_le_one 1) ^ t) x₀)
        (uniformProperColoring G 6 h6) ≤
      (1 / 10 : ℝ) := by
  intro G h6 hδ x₀ t
  have hχ_ge : (2 + (1 : ℝ)) * (G.maxDegree : ℝ) ≤ (6 : ℝ) := by
    rw [completeGraph_fin3_maxDegree]; norm_num
  have ht : samplerConst 1 * (Real.log (Fintype.card (Fin 3) : ℝ) +
      Real.log (1 / (1 / 10 : ℝ))) ≤ (t : ℝ) := by
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
    have hinv : (1 / (1 / 10 : ℝ)) = 10 := by norm_num
    rw [hcard, hinv]
    exact Nat.le_ceil _
  exact (distributed_coloring_sampler G hδ (by norm_num : 0 < 6) hχ_ge
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) ht x₀).1

/-- Non-degenerate joint non-vacuity witness for **Theorem 3.3(a)** (`sampler_balance_explicit`)
and **Theorem A** (`thmA_sampler_balance`) on `K₃` with `δ = 1`, `λ = 1`. -/
theorem witness_sampler_balance_explicit :
    let G : SimpleGraph (Fin 3) := ⊤
    let hΔ : 1 ≤ G.maxDegree := by rw [completeGraph_fin3_maxDegree]; norm_num
    let hδ : (0 : ℝ) < 1 := by norm_num
    let χ := samplerChi G 1
    let x₀ : Fin 3 → Fin χ := fun _ => ⟨0, samplerChi_pos G hδ hΔ⟩
    let outPMF := (samplerBalanceProtocol G 1 1 hδ hΔ).run (fun v => (x₀ v, true))
    1 - (3 : ℝ) ^ (-(1 : ℝ)) ≤
      (outPMF.toOuterMeasure
        {out : Fin 3 → Option (Fin χ) |
          ∃ hfull : ∀ v, (out v).isSome,
            IsAdditivelyBalanced G (samplerB 3 G.maxDegree χ 1)
              (partialToTotal out hfull)}).toReal := by
  intro G hΔ hδ χ x₀ outPMF
  have h := sampler_balance_explicit G hδ le_rfl hΔ x₀
  refine h.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top outPMF _)
    (outPMF.toOuterMeasure.mono fun out hout => ?_))
  obtain ⟨hfull, hbal, _⟩ := hout
  exact ⟨hfull, hbal⟩

/-- Non-degenerate joint non-vacuity witness for **Theorem 3.3(b)** (`sampler_balance_relative`),
explicitly discharging the load condition `σ_χ ≥ 8 R_samp / (γ η²)` (Eq. `eq:sampler-load`) on the
concrete `4000`-vertex perfect matching `matchingGraph 2000` (`Δ = 1`, `χ = 3`, `δ = 1`, `λ = 1`,
`η = 1`). -/
theorem witness_sampler_balance_relative :
    let G := matchingGraph 2000
    let hΔ : 1 ≤ G.maxDegree := by rw [matchingGraph_maxDegree (by norm_num)]
    let hδ : (0 : ℝ) < 1 := by norm_num
    let χ := samplerChi G 1
    let x₀ : Fin 2000 × Bool → Fin χ := fun _ => ⟨0, samplerChi_pos G hδ hΔ⟩
    let outPMF := (samplerBalanceProtocol G 1 1 hδ hΔ).run (fun v => (x₀ v, true))
    1 - (4000 : ℝ) ^ (-(1 : ℝ)) ≤
      (outPMF.toOuterMeasure
        {out : Fin 2000 × Bool → Option (Fin χ) |
          ∃ hfull : ∀ v, (out v).isSome,
            IsRelativelyBalanced G 1 (partialToTotal out hfull)}).toReal := by
  intro G hΔ hδ χ x₀ outPMF
  have hcard : Fintype.card (Fin 2000 × Bool) = 4000 := by simp
  have hcardR : (Fintype.card (Fin 2000 × Bool) : ℝ) = 4000 := by exact_mod_cast hcard
  have hmax : G.maxDegree = 1 := matchingGraph_maxDegree (by norm_num)
  have hχ_eq : χ = 3 := by
    dsimp only [χ]
    rw [samplerChi_eq, hmax]
    norm_num
  have hγ_ge : (1 / 2 : ℝ) ≤ samplerGamma G.maxDegree χ := by
    have h1 := samplerGamma_ge hδ hΔ (mul_maxDegree_le_samplerChi G 1)
    norm_num at h1
    exact h1
  have hγ_pos : 0 < samplerGamma G.maxDegree χ := by linarith
  have hlog2_lt : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog4000 : Real.log (4000 : ℝ) ≤ 12 * Real.log 2 := by
    calc Real.log (4000 : ℝ) ≤ Real.log ((2 : ℝ) ^ (12 : ℕ)) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 12 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog6 : Real.log (6 : ℝ) ≤ 3 * Real.log 2 := by
    calc Real.log (6 : ℝ) ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hRsamp_le : samplerRsamp (Fintype.card (Fin 2000 × Bool)) χ 1 ≤ 45 := by
    rw [samplerRsamp_eq, hcard, hχ_eq]
    have h1 : ((4000 : ℕ) : ℝ) = 4000 := by norm_num
    have h2 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    rw [h1, h2]
    linarith
  have hload : 8 * samplerRsamp (Fintype.card (Fin 2000 × Bool)) χ 1 /
      (samplerGamma G.maxDegree χ * (1 : ℝ) ^ 2) ≤
      idealFreq (Fintype.card (Fin 2000 × Bool)) χ := by
    rw [idealFreq_eq_div, hcardR, div_le_iff₀ (mul_pos hγ_pos (by norm_num))]
    have hχR : (χ : ℝ) = 3 := by exact_mod_cast hχ_eq
    rw [hχR]
    have hmul : (4000 : ℝ) / 3 * ((1 / 2 : ℝ) * (1 : ℝ) ^ 2) ≤
        (4000 : ℝ) / 3 * (samplerGamma G.maxDegree χ * (1 : ℝ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have hnum : 8 * samplerRsamp (Fintype.card (Fin 2000 × Bool)) χ 1 ≤
        (4000 : ℝ) / 3 * ((1 / 2 : ℝ) * (1 : ℝ) ^ 2) := by
      linarith
    linarith
  have hres := sampler_balance_relative G hδ le_rfl hΔ (by norm_num) le_rfl hload x₀
  rw [hcardR] at hres
  exact hres

/-- Non-degenerate joint non-vacuity witness for **Theorem 4.5** (`slack_greedy_main`) and
**Remark 4.6** (`slack_greedy_expected_frequency_ge`) on `K₃` with `χ = 4`, `λ = 1`. -/
theorem witness_slack_greedy_main :
    let G : SimpleGraph (Fin 3) := ⊤
    let hΔ : 1 ≤ G.maxDegree := by rw [completeGraph_fin3_maxDegree]; norm_num
    let hχ : G.maxDegree < 4 := by rw [completeGraph_fin3_maxDegree]; norm_num
    let proto := slackGreedyProtocol G 4 hΔ hχ 1
    let outPMF := proto.run (slackInitState 4)
    (1 - (3 : ℝ) ^ (-(1 : ℝ)) ≤
      (outPMF.toOuterMeasure
        {φ : Fin 3 → Option (Fin 4) |
          ∃ hfull : ∀ v, (φ v).isSome,
            IsUpperBalanced G (slackPsi 3 G.maxDegree 4 1 : ℝ)
              (partialToTotal φ hfull)}).toReal) ∧
    ((3 : ℝ) - (3 : ℝ) ^ (-(3 : ℝ))) / 4 ≤
      pmfExpect outPMF (fun φ => (partialColorFreq φ 0 : ℝ)) := by
  intro G hΔ hχ proto outPMF
  refine ⟨(slack_greedy_main G hΔ hχ le_rfl).1, ?_⟩
  have hrem := slack_greedy_expected_frequency_ge G hΔ hχ le_rfl (0 : Fin 4)
  simpa [show -((1 : ℝ) + 2) = -(3 : ℝ) by norm_num] using hrem

/-- Non-degenerate joint non-vacuity witness for **Corollary 4.7** (`slack_greedy_fractional`)
on `K₃` with `ρ = 1 / 2`, `λ = 1`. -/
theorem witness_slack_greedy_fractional :
    ∃ C_frac : ℝ, 0 < C_frac ∧
      let G : SimpleGraph (Fin 3) := ⊤
      let hΔ : 1 ≤ G.maxDegree := by rw [completeGraph_fin3_maxDegree]; norm_num
      let χ := G.maxDegree + ⌈(1 / 2 : ℝ) * ((G.maxDegree : ℝ) + 1)⌉₊
      ∃ hχ : G.maxDegree < χ,
        1 - (3 : ℝ) ^ (-(1 : ℝ)) ≤
          (((slackGreedyProtocol G χ hΔ hχ 1).run (slackInitState χ)).toOuterMeasure
            {φ : Fin 3 → Option (Fin χ) |
              ∃ hfull : ∀ v, (φ v).isSome,
                IsUpperBalanced G
                  (min 3 (C_frac * 2 * (baseIdealFreq 3 G.maxDegree * lg 3 / (1 / 2) + lg 3)))
                  (partialToTotal φ hfull)}).toReal := by
  obtain ⟨C_frac, _, _, hCf, _, _, hfrac⟩ := slack_greedy_fractional
  refine ⟨C_frac, hCf, ?_⟩
  intro G hΔ χ
  obtain ⟨hχ, _, hprob, _⟩ := hfrac G (lam := 1) (ρ := 1 / 2) le_rfl (by norm_num) (by norm_num) hΔ
  refine ⟨hχ, ?_⟩
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hprob

/-- Non-degenerate joint non-vacuity witness for **Corollary 4.8** (`slack_greedy_near_exact`)
and **Theorem B** on `K₃` (`n = 3`, `Δ = 2`, `λ = 1`). -/
theorem witness_slack_greedy_near_exact :
    ∃ C_ne : ℝ, 0 < C_ne ∧
      let G : SimpleGraph (Fin 3) := ⊤
      let hΔ : 1 ≤ G.maxDegree := by rw [completeGraph_fin3_maxDegree]; norm_num
      let L := ⌈Real.log (Fintype.card (Fin 3) : ℝ)⌉₊
      let χ := G.maxDegree + ⌈((G.maxDegree : ℝ) + 1) / (L : ℝ)⌉₊
      ∃ hχ : G.maxDegree < χ,
        1 - (3 : ℝ) ^ (-(1 : ℝ)) ≤
          (((slackGreedyProtocol G χ hΔ hχ 1).run (slackInitState χ)).toOuterMeasure
            {φ : Fin 3 → Option (Fin χ) |
              ∃ hfull : ∀ v, (φ v).isSome,
                IsUpperBalanced G
                  (min 3 (C_ne * 2 * (baseIdealFreq 3 G.maxDegree * (lg 3) ^ 2 + lg 3)))
                  (partialToTotal φ hfull)}).toReal := by
  obtain ⟨C_ne, _, _, hCne, _, _, hne⟩ := slack_greedy_near_exact
  refine ⟨C_ne, hCne, ?_⟩
  intro G hΔ L χ
  obtain ⟨hχ, _, hprob, _⟩ := hne G (lam := 1) le_rfl (by simp) hΔ
  refine ⟨hχ, ?_⟩
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hprob

/-- Non-degenerate joint non-vacuity witness for **Corollary 4.9** (`slack_greedy_sublog`)
on `matchingGraph k` (`n = 2 k ≥ N₀`, `Δ = 1`, `λ = 1`). -/
theorem witness_slack_greedy_sublog :
    ∃ (C_sub : ℝ) (k : ℕ) (hk : 1 ≤ k), 0 < C_sub ∧
      let G := matchingGraph k
      let hΔ : 1 ≤ G.maxDegree := by rw [matchingGraph_maxDegree hk]
      let n := Fintype.card (Fin k × Bool)
      let χ := G.maxDegree +
        ⌈((G.maxDegree : ℝ) + 1) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌉₊
      ∃ hχ : G.maxDegree < χ,
        1 - (n : ℝ) ^ (-(1 : ℝ)) ≤
          (((slackGreedyProtocol G χ hΔ hχ 1).run (slackInitState χ)).toOuterMeasure
            {φ : Fin k × Bool → Option (Fin χ) |
              ∃ hfull : ∀ v, (φ v).isSome,
                IsUpperBalanced G
                  (min (n : ℝ) (C_sub * (baseIdealFreq n G.maxDegree + lg (n : ℝ))))
                  (partialToTotal φ hfull)}).toReal := by
  obtain ⟨N₀, _, C_sub, _, _, _, hCsub, _, _, hsub⟩ := slack_greedy_sublog (lam := 1) le_rfl
  refine ⟨C_sub, max 1 N₀, le_max_left _ _, hCsub, ?_⟩
  intro G hΔ n χ
  have hn : N₀ ≤ n := by
    dsimp only [n]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hle : N₀ ≤ max 1 N₀ := le_max_right _ _
    omega
  obtain ⟨hχ, _, hprob, _⟩ := hsub G hn hΔ
  exact ⟨hχ, hprob⟩

end Papers.arxiv_2608_02920
