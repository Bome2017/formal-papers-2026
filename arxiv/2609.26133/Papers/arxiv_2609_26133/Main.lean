module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "A rate for the average
   vacancy of uniformly random matchings in linear hypergraphs", arXiv:2609.26133,
   https://arxiv.org/abs/2609.26133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26133.ColoringMatching
public import Papers.arxiv_2609_26133.Nibble

import Papers.arxiv_2609_26133.Shearer

/-!
# Order-Uniform Matching Enumeration and Average Vacancy Bounds

This module formalizes Section 1 and Section 7 (`\label{eq:Zlower}`, and the proofs of the main
results) of
`main.tex` (`arXiv:2609.26133`).

## Main declarations

- **Engine loss function and asymptotic expansions**:
  `Papers.arxiv_2609_26133.engineLoss`, `Papers.arxiv_2609_26133.engineLoss_def`,
  `Papers.arxiv_2609_26133.tendsto_mrEta_mul_trimLog_atTop`,
  `Papers.arxiv_2609_26133.tendsto_engineLoss_sub_expansion`,
  `Papers.arxiv_2609_26133.tendsto_engineLoss_div`,
  `Papers.arxiv_2609_26133.eventually_engineLoss_le_trimLog`.
- **Uniform matching enumeration and many large matchings**:
  `Papers.arxiv_2609_26133.engine_and_manylarge_of_bound`,
  `Papers.arxiv_2609_26133.log_matchingCount_ge_engine`,
  `Papers.arxiv_2609_26133.log_matchingCount_ge_engine_regular`,
  `Papers.arxiv_2609_26133.card_large_matchings_ge`,
  `Papers.arxiv_2609_26133.card_large_matchings_ge_regular`.
- **Order-uniform average vacancy rate**:
  `Papers.arxiv_2609_26133.avgVacancy_le_engine_bound`,
  `Papers.arxiv_2609_26133.avgVacancy_le_main`,
  `Papers.arxiv_2609_26133.supRegularAvgVacancy_le_main`,
  `Papers.arxiv_2609_26133.tendsto_supRegularAvgVacancy_main`.
- **Near-regular hypergraphs**:
  `Papers.arxiv_2609_26133.antitoneOn_log_log_div_log`,
  `Papers.arxiv_2609_26133.avgVacancy_le_nearRegular`,
  `Papers.arxiv_2609_26133.tendsto_avgVacancy_of_nearRegular`.
- **Density of high-vacancy vertices**:
  `Papers.arxiv_2609_26133.card_filter_vacancyProb_ge_div_card_le`,
  `Papers.arxiv_2609_26133.card_filter_vacancyProb_ge_div_card_le_nibble`,
  `Papers.arxiv_2609_26133.card_filter_vacancyProb_ge_div_card_le_two`,
  `Papers.arxiv_2609_26133.no_positive_density_high_vacancy`.
- **Joint intended-domain non-vacuity witness**:
  `Papers.arxiv_2609_26133.exists_affineLineHypergraph_main_witness`.

## Source correspondence

- `main.tex`, Sections 1 and 7:
  - `\label{eq:Cd}`: `Papers.arxiv_2609_26133.engineLoss`,
    `Papers.arxiv_2609_26133.engineLoss_def`.
  - `\label{eq:etaL}`: `Papers.arxiv_2609_26133.tendsto_mrEta_mul_trimLog_atTop`.
  - `\label{eq:Casymp}`: `Papers.arxiv_2609_26133.tendsto_engineLoss_sub_expansion`,
    `Papers.arxiv_2609_26133.tendsto_engineLoss_div`,
    `Papers.arxiv_2609_26133.eventually_engineLoss_le_trimLog`.
  - `\label{eq:Zlower}`, `\label{thm:engine}`:
    `Papers.arxiv_2609_26133.engine_and_manylarge_of_bound`,
    `Papers.arxiv_2609_26133.log_matchingCount_ge_engine`,
    `Papers.arxiv_2609_26133.log_matchingCount_ge_engine_regular`.
  - `\label{cor:manylarge}`: `Papers.arxiv_2609_26133.card_large_matchings_ge`,
    `Papers.arxiv_2609_26133.card_large_matchings_ge_regular`.
  - `\label{eq:final}`, `\label{thm:main}`:
    `Papers.arxiv_2609_26133.avgVacancy_le_engine_bound`,
    `Papers.arxiv_2609_26133.avgVacancy_le_main`,
    `Papers.arxiv_2609_26133.supRegularAvgVacancy_le_main`,
    `Papers.arxiv_2609_26133.tendsto_supRegularAvgVacancy_main`.
  - `\label{cor:nearregular}`: `Papers.arxiv_2609_26133.antitoneOn_log_log_div_log`,
    `Papers.arxiv_2609_26133.avgVacancy_le_nearRegular`,
    `Papers.arxiv_2609_26133.tendsto_avgVacancy_of_nearRegular`.
  - `\label{cor:nodensity}`:
    `Papers.arxiv_2609_26133.card_filter_vacancyProb_ge_div_card_le`,
    `Papers.arxiv_2609_26133.card_filter_vacancyProb_ge_div_card_le_nibble`,
    `Papers.arxiv_2609_26133.card_filter_vacancyProb_ge_div_card_le_two`,
    `Papers.arxiv_2609_26133.no_positive_density_high_vacancy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped BigOperators ENNReal Topology unitInterval

/-! ### 1. Engine Loss Function and Asymptotic Expansions -/

section EngineLoss

/-- The engine counting loss `C_D = η_D log D + (1 - η_D) log a + log 2`. -/
noncomputable def engineLoss (k : ℕ) (c : ℝ) (D : ℕ) : ℝ :=
  mrEta k c D * trimLog D + (1 - mrEta k c D) * Real.log (trimTargetDeg k D : ℝ) + Real.log 2

/-- Definitional unfolding of `Papers.arxiv_2609_26133.engineLoss`. -/
lemma engineLoss_def (k : ℕ) (c : ℝ) (D : ℕ) :
    engineLoss k c D =
      mrEta k c D * trimLog D + (1 - mrEta k c D) * Real.log (trimTargetDeg k D : ℝ) +
        Real.log 2 := rfl

private lemma tendsto_trimLog_atTop_main : Tendsto trimLog atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).congr fun D ↦ (trimLog_def D).symm

private lemma tendsto_log_trimLog_atTop_main :
    Tendsto (fun D : ℕ ↦ Real.log (trimLog D)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_trimLog_atTop_main).congr fun _ ↦ rfl

private lemma tendsto_log_div_self_atTop_main :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos).tendsto_div_nhds_zero

/-- As `D → ∞`, `mrEta k c D * trimLog D → 2` for `k ≥ 2` and `c ≥ 0`. -/
theorem tendsto_mrEta_mul_trimLog_atTop (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (fun D : ℕ ↦ mrEta k c D * trimLog D) atTop (𝓝 2) :=
  (tendsto_trimLog_mul_mrEta k c hk hc).congr fun _ ↦ mul_comm _ _

/-- Explicit secondary expansion of `engineLoss k c D`: for `k ≥ 2` and
`c ≥ 0`, `engineLoss k c D - (k log (log D) + 5k log (log (log D)) + 2 + log 2) → 0`. -/
theorem tendsto_engineLoss_sub_expansion (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (fun D : ℕ ↦
      engineLoss k c D -
        ((k : ℝ) * Real.log (trimLog D) +
          (5 * k : ℝ) * Real.log (Real.log (trimLog D)) + 2 + Real.log 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun D : ℕ ↦ mrEta k c D * trimLog D - 2) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_mrEta_mul_trimLog_atTop k c hk hc).sub (tendsto_const_nhds (x := (2 : ℝ)))
  have h2 := tendsto_log_trimTargetDeg_sub k hk
  have hlogL_div_L : Tendsto (fun D : ℕ ↦ Real.log (trimLog D) / trimLog D) atTop (𝓝 0) :=
    tendsto_log_div_self_atTop_main.comp tendsto_trimLog_atTop_main
  have hloga_div_L :
      Tendsto (fun D : ℕ ↦ Real.log (trimTargetDeg k D : ℝ) / trimLog D) atTop (𝓝 0) := by
    have hprod : Tendsto (fun D : ℕ ↦
        (Real.log (trimTargetDeg k D : ℝ) / Real.log (trimLog D)) *
          (Real.log (trimLog D) / trimLog D)) atTop (𝓝 ((k : ℝ) * 0)) :=
      (tendsto_log_trimTargetDeg_div k hk).mul hlogL_div_L
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [tendsto_trimLog_atTop_main.eventually_ge_atTop 2,
      tendsto_log_trimLog_atTop_main.eventually_ge_atTop 1] with D hL hLL
    have hL0 : trimLog D ≠ 0 := by linarith
    have hLL0 : Real.log (trimLog D) ≠ 0 := by linarith
    field_simp [hL0, hLL0]
  have h3 : Tendsto (fun D : ℕ ↦ mrEta k c D * Real.log (trimTargetDeg k D : ℝ)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun D : ℕ ↦
        (mrEta k c D * trimLog D) * (Real.log (trimTargetDeg k D : ℝ) / trimLog D))
        atTop (𝓝 (2 * 0)) :=
      (tendsto_mrEta_mul_trimLog_atTop k c hk hc).mul hloga_div_L
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [tendsto_trimLog_atTop_main.eventually_ge_atTop 2] with D hL
    have hL0 : trimLog D ≠ 0 := by linarith
    field_simp [hL0]
  have hcomb : Tendsto (fun D : ℕ ↦
      (mrEta k c D * trimLog D - 2) +
        (Real.log (trimTargetDeg k D : ℝ) -
          ((k : ℝ) * Real.log (trimLog D) + (5 * k : ℝ) * Real.log (Real.log (trimLog D)))) -
        mrEta k c D * Real.log (trimTargetDeg k D : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero, sub_zero] using (h1.add h2).sub h3
  refine hcomb.congr fun D ↦ ?_
  rw [engineLoss_def]
  ring

/-- Leading asymptotic ratio of `engineLoss`: for `k ≥ 2` and `c ≥ 0`,
`engineLoss k c D / Real.log (trimLog D) → (k : ℝ)` as `D → ∞`. -/
theorem tendsto_engineLoss_div (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (fun D : ℕ ↦ engineLoss k c D / Real.log (trimLog D)) atTop (𝓝 (k : ℝ)) := by
  have hinv : Tendsto (fun D : ℕ ↦ (Real.log (trimLog D))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_log_trimLog_atTop_main).congr fun _ ↦ rfl
  have h1 : Tendsto (fun D : ℕ ↦
      (mrEta k c D * trimLog D + Real.log 2) * (Real.log (trimLog D))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_mrEta_mul_trimLog_atTop k c hk hc).add tendsto_const_nhds).mul hinv
  have h2 : Tendsto (fun D : ℕ ↦
      (1 - mrEta k c D) * (Real.log (trimTargetDeg k D : ℝ) / Real.log (trimLog D)))
      atTop (𝓝 (k : ℝ)) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mrEta_atTop k c hk hc)).mul
        (tendsto_log_trimTargetDeg_div k hk)
  have hsum : Tendsto (fun D : ℕ ↦
      (mrEta k c D * trimLog D + Real.log 2) * (Real.log (trimLog D))⁻¹ +
        (1 - mrEta k c D) * (Real.log (trimTargetDeg k D : ℝ) / Real.log (trimLog D)))
      atTop (𝓝 (k : ℝ)) := by
    simpa only [zero_add] using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [tendsto_log_trimLog_atTop_main.eventually_ge_atTop 1] with D hu
  have hu0 : Real.log (trimLog D) ≠ 0 := by linarith
  rw [engineLoss_def]
  field_simp [hu0]
  ring

/-- Eventually as `D → ∞`, `engineLoss k c D ≤ trimLog D` for `k ≥ 2` and `c ≥ 0`. -/
theorem eventually_engineLoss_le_trimLog (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    ∀ᶠ D : ℕ in atTop, engineLoss k c D ≤ trimLog D := by
  have hlogL_div_L : Tendsto (fun D : ℕ ↦ Real.log (trimLog D) / trimLog D) atTop (𝓝 0) :=
    tendsto_log_div_self_atTop_main.comp tendsto_trimLog_atTop_main
  have hdiv : Tendsto (fun D : ℕ ↦ engineLoss k c D / trimLog D) atTop (𝓝 0) := by
    have hprod : Tendsto (fun D : ℕ ↦
        (engineLoss k c D / Real.log (trimLog D)) * (Real.log (trimLog D) / trimLog D))
        atTop (𝓝 ((k : ℝ) * 0)) :=
      (tendsto_engineLoss_div k c hk hc).mul hlogL_div_L
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [tendsto_trimLog_atTop_main.eventually_ge_atTop 2,
      tendsto_log_trimLog_atTop_main.eventually_ge_atTop 1] with D hL hLL
    have hL0 : trimLog D ≠ 0 := by linarith
    have hLL0 : Real.log (trimLog D) ≠ 0 := by linarith
    field_simp [hL0, hLL0]
  filter_upwards [tendsto_trimLog_atTop_main.eventually_ge_atTop 2,
    hdiv.eventually_lt_const zero_lt_one] with D hL hlt
  have hL_pos : 0 < trimLog D := by linarith
  exact ((div_lt_one hL_pos).mp hlt).le

end EngineLoss

/-! ### 2. Uniform Enumeration and Many Large Matchings -/

section UniformEnumeration

/-- Parametric under standard Lean axioms form of `\label{thm:engine}` and
`\label{cor:manylarge}`: given `k ≥ 2`, `c ≥ 0`, and a Molloy--Reed matching
lower bound `hMR`, there exists `D₀ ≥ 3` (depending only on `k` and `c`) such that for all
`D ≥ D₀`, `engineLoss k c D ≤ trimLog D` and every nonempty linear `k`-uniform hypergraph `H` of
maximum degree `D` satisfies both the size-resolved matching count lower bound and the logarithmic
partition-function lower bound. -/
theorem engine_and_manylarge_of_bound.{u} (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c)
    (hMR : ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V)
      {T : ℝ}, G.edges.Nonempty → 1 ≤ k → G.IsLinear → (G.maxDegree : ℝ) ≤ T → 1 ≤ T →
        ∃ M ⊆ G.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧
          (#G.edges : ℝ) / molloyReedPsi k c T ≤ (#M : ℝ)) :
    ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      engineLoss k c D ≤ trimLog D ∧
      0 < mrEta k c D ∧
      mrEta k c D < 1 ∧
      2 ≤ trimTargetDeg k D ∧
      trimTargetDeg k D < D ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
        H.edges.Nonempty → H.IsLinear → H.maxDegree = D →
          (1 / 2 : ℝ) * ((D : ℝ) / (trimTargetDeg k D : ℝ)) ^
              mrTargetSize k c D (#H.edges) ≤
            (#((matchingsFinset H).filter fun M ↦
              mrTargetSize k c D (#H.edges) ≤ (#M : ℝ)) : ℝ) ∧
          ((#H.edges : ℝ) / (D : ℝ)) * (Real.log (D : ℝ) - engineLoss k c D) ≤
            Real.log (matchingCount H : ℝ) := by
  obtain ⟨D₁, hD₁_ge3, hprob_all⟩ := prob_exists_matching_trimmed_ge_half_of_bound.{u} k c hk hc hMR
  obtain ⟨D₂, hloss_all⟩ := (eventually_engineLoss_le_trimLog k c hk hc).exists_forall_of_atTop
  refine ⟨max D₁ D₂, hD₁_ge3.trans (le_max_left D₁ D₂), fun D hD ↦ ?_⟩
  obtain ⟨hη0, hη1, hp0, hp1, ha2, hprob⟩ := hprob_all D ((le_max_left D₁ D₂).trans hD)
  have hloss_le : engineLoss k c D ≤ trimLog D := hloss_all D ((le_max_right D₁ D₂).trans hD)
  have hD3 : 3 ≤ D := (hD₁_ge3.trans (le_max_left D₁ D₂)).trans hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have ha_pos : (0 : ℝ) < (trimTargetDeg k D : ℝ) := by
    exact_mod_cast (by omega : 0 < trimTargetDeg k D)
  have ha_lt_D : trimTargetDeg k D < D := by
    have hlt : (trimTargetDeg k D : ℝ) < (D : ℝ) := by
      rw [trimSampleProb_def, div_lt_one hD_pos] at hp1
      exact hp1
    exact_mod_cast hlt
  refine ⟨hloss_le, hη0, hη1, ha2, ha_lt_D, fun {V} _ _ _ H hne hlin hmax ↦ ?_⟩
  have hpU_coe : (trimSampleProbUnit k D : ℝ) = trimSampleProb k D :=
    trimSampleProbUnit_coe_eq hp0.le hp1.le
  have hpU0 : 0 < (trimSampleProbUnit k D : ℝ) := hpU_coe ▸ hp0
  have hpU1 : (trimSampleProbUnit k D : ℝ) < 1 := hpU_coe ▸ hp1
  have hphalf := hprob H hne hlin hmax
  have hcard := card_matchings_ge_of_sampleMeasure_prob H hpU0 hpU1 hphalf
  have hrpow_eq : (trimSampleProbUnit k D : ℝ) ^ (-mrTargetSize k c D (#H.edges)) =
      ((D : ℝ) / (trimTargetDeg k D : ℝ)) ^ mrTargetSize k c D (#H.edges) := by
    rw [hpU_coe, trimSampleProb_def, Real.rpow_neg (div_pos ha_pos hD_pos).le,
      ← Real.inv_rpow (div_pos ha_pos hD_pos).le, inv_div]
  have hmany : (1 / 2 : ℝ) * ((D : ℝ) / (trimTargetDeg k D : ℝ)) ^
      mrTargetSize k c D (#H.edges) ≤
      (#((matchingsFinset H).filter fun M ↦ mrTargetSize k c D (#H.edges) ≤ (#M : ℝ)) : ℝ) := by
    rwa [hrpow_eq] at hcard
  have hlog_tr := log_matchingCount_ge_of_sampleMeasure_prob H hpU0 hpU1
    (by norm_num : (0 : ℝ) < 1 / 2) hphalf
  have hED_ge1 : 1 ≤ (#H.edges : ℝ) / (D : ℝ) := by
    rw [one_le_div hD_pos]
    have hnat : D ≤ #H.edges := hmax ▸ H.maxDegree_le_card_edges
    exact_mod_cast hnat
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le : Real.log 2 ≤ ((#H.edges : ℝ) / (D : ℝ)) * Real.log 2 := by
    nlinarith
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog_p : Real.log (trimSampleProbUnit k D : ℝ) =
      Real.log (trimTargetDeg k D : ℝ) - Real.log (D : ℝ) := by
    rw [hpU_coe, trimSampleProb_def, Real.log_div ha_pos.ne' hD_pos.ne']
  have heng_alg : ((#H.edges : ℝ) / (D : ℝ)) * (Real.log (D : ℝ) - engineLoss k c D) ≤
      Real.log (1 / 2 : ℝ) - mrTargetSize k c D (#H.edges) *
        Real.log (trimSampleProbUnit k D : ℝ) := by
    rw [hlog_half, hlog_p, engineLoss_def, trimLog_def, mrTargetSize_def]
    linarith
  exact ⟨hmany, heng_alg.trans hlog_tr⟩

/-- **Uniform enumeration of matchings**: for every
`k ≥ 2`, there exist `c ≥ 0` and `D₀ ≥ 3` such that `engineLoss k c` satisfies both asymptotic
expansions (`engineLoss k c D / log (log D) → k` and the secondary expansion) and every finite
nonempty linear `k`-uniform hypergraph `H` of maximum degree `D ≥ D₀` satisfies
`((#H.edges : ℝ) / D) * (log D - engineLoss k c D) ≤ log Z(H)`. -/
theorem log_matchingCount_ge_engine.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (fun D : ℕ ↦ engineLoss k c D / Real.log (trimLog D)) atTop (𝓝 (k : ℝ)) ∧
      Tendsto (fun D : ℕ ↦
        engineLoss k c D -
          ((k : ℝ) * Real.log (trimLog D) +
            (5 * k : ℝ) * Real.log (Real.log (trimLog D)) + 2 + Real.log 2)) atTop (𝓝 0) ∧
      ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        engineLoss k c D ≤ trimLog D ∧
        ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → H.maxDegree = D →
            ((#H.edges : ℝ) / (D : ℝ)) * (Real.log (D : ℝ) - engineLoss k c D) ≤
              Real.log (matchingCount H : ℝ) := by
  obtain ⟨c, hc, hMR⟩ := molloyReed_exists_isEdgeMatching_card_ge.{u} k
  obtain ⟨D₀, hD₀_ge3, heng⟩ := engine_and_manylarge_of_bound.{u} k c hk hc hMR
  refine ⟨c, hc, tendsto_engineLoss_div k c hk hc, tendsto_engineLoss_sub_expansion k c hk hc,
    D₀, hD₀_ge3, fun D hD ↦ ⟨(heng D hD).1, fun {V} _ _ _ H hne hlin hmax ↦ ?_⟩⟩
  exact ((heng D hD).2.2.2.2.2 H hne hlin hmax).2

private lemma nonempty_of_edges_nonempty {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (hne : H.edges.Nonempty) (hk : 1 ≤ k) : Nonempty V := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
  exact ⟨v⟩

private lemma maxDegree_eq_of_regular {k d : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} (hreg : ∀ v : V, H.degree v = d) : H.maxDegree = d :=
  le_antisymm (H.maxDegree_le_of_forall_degree_le fun v ↦ (hreg v).le)
    ((hreg (Classical.arbitrary V)).symm.trans_le (H.degree_le_maxDegree _))

private lemma card_edges_div_eq_of_regular {k d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 1 ≤ k) (hd : 1 ≤ d) (hreg : ∀ v : V, H.degree v = d) :
    (#H.edges : ℝ) / (d : ℝ) = (Fintype.card V : ℝ) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hhand : (k : ℝ) * (#H.edges : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast regular_mul_card_edges_eq hreg
  field_simp [hk_ne, hd_ne]
  linarith

/-- **Regular specialization of `\label{thm:engine}`**: for every `k ≥ 2`, there exist `c ≥ 0` and
`d₀ ≥ 3` with `engineLoss k c d / log (log d) → k` such that every nonempty `d`-regular (`d ≥ d₀`)
linear `k`-uniform hypergraph `H` satisfies
`((|V| : ℝ) / k) * (log d - engineLoss k c d) ≤ log Z(H)`. -/
theorem log_matchingCount_ge_engine_regular.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (fun d : ℕ ↦ engineLoss k c d / Real.log (trimLog d)) atTop (𝓝 (k : ℝ)) ∧
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        engineLoss k c d ≤ trimLog d ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
            ((Fintype.card V : ℝ) / (k : ℝ)) * (Real.log (d : ℝ) - engineLoss k c d) ≤
              Real.log (matchingCount H : ℝ) := by
  obtain ⟨c, hc, hdiv, _, d₀, hd₀_ge3, heng⟩ := log_matchingCount_ge_engine.{u} k hk
  refine ⟨c, hc, hdiv, d₀, hd₀_ge3, fun d hd ↦ ⟨(heng d hd).1, fun {V} _ _ H hne hlin hreg ↦ ?_⟩⟩
  have hneV : Nonempty V := nonempty_of_edges_nonempty hne (by omega)
  have hmax : H.maxDegree = d := maxDegree_eq_of_regular hreg
  have hbound := (heng d hd).2 H hne hlin hmax
  rwa [card_edges_div_eq_of_regular (by omega) (by omega : 1 ≤ d) hreg] at hbound

/-- **Many large matchings**: for every `k ≥ 2`,
there exist `c ≥ 0` (with `mrEta k c → 0`) and `D₀ ≥ 3` such that every finite nonempty linear
`k`-uniform hypergraph `H` of maximum degree `D ≥ D₀` has at least
`(1 / 2) * (D / trimTargetDeg k D) ^ (mrTargetSize k c D #H.edges)` matchings of size at least
`mrTargetSize k c D #H.edges`. -/
theorem card_large_matchings_ge.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (mrEta k c) atTop (𝓝 0) ∧
      ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        0 < mrEta k c D ∧
        mrEta k c D < 1 ∧
        2 ≤ trimTargetDeg k D ∧
        trimTargetDeg k D < D ∧
        ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → H.maxDegree = D →
            (1 / 2 : ℝ) * ((D : ℝ) / (trimTargetDeg k D : ℝ)) ^
                mrTargetSize k c D (#H.edges) ≤
              (#((matchingsFinset H).filter fun M ↦
                mrTargetSize k c D (#H.edges) ≤ (#M : ℝ)) : ℝ) := by
  obtain ⟨c, hc, hMR⟩ := molloyReed_exists_isEdgeMatching_card_ge.{u} k
  obtain ⟨D₀, hD₀_ge3, heng⟩ := engine_and_manylarge_of_bound.{u} k c hk hc hMR
  refine ⟨c, hc, tendsto_mrEta_atTop k c hk hc, D₀, hD₀_ge3, fun D hD ↦ ?_⟩
  obtain ⟨_, hη0, hη1, ha2, haD, hH⟩ := heng D hD
  exact ⟨hη0, hη1, ha2, haD, fun {V} _ _ _ H hne hlin hmax ↦ (hH H hne hlin hmax).1⟩

/-- **Regular specialization of `\label{cor:manylarge}`**: for every `k ≥ 2`, there exist `c ≥ 0`
(with `mrEta k c → 0`) and `d₀ ≥ 3` such that every nonempty `d`-regular (`d ≥ d₀`) linear
`k`-uniform hypergraph `H` has at least
`(1 / 2) * (d / trimTargetDeg k d) ^ ((1 - mrEta k c d) * (|V| / k))` matchings of size at least
`(1 - mrEta k c d) * (|V| / k)`. -/
theorem card_large_matchings_ge_regular.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (mrEta k c) atTop (𝓝 0) ∧
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        0 < mrEta k c d ∧
        mrEta k c d < 1 ∧
        2 ≤ trimTargetDeg k d ∧
        trimTargetDeg k d < d ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
            (1 / 2 : ℝ) * ((d : ℝ) / (trimTargetDeg k d : ℝ)) ^
                ((1 - mrEta k c d) * ((Fintype.card V : ℝ) / (k : ℝ))) ≤
              (#((matchingsFinset H).filter fun M ↦
                (1 - mrEta k c d) * ((Fintype.card V : ℝ) / (k : ℝ)) ≤ (#M : ℝ)) : ℝ) := by
  obtain ⟨c, hc, hη, d₀, hd₀_ge3, hmany⟩ := card_large_matchings_ge.{u} k hk
  refine ⟨c, hc, hη, d₀, hd₀_ge3, fun d hd ↦ ?_⟩
  obtain ⟨hη0, hη1, ha2, had, hH⟩ := hmany d hd
  refine ⟨hη0, hη1, ha2, had, fun {V} _ _ H hne hlin hreg ↦ ?_⟩
  have hneV : Nonempty V := nonempty_of_edges_nonempty hne (by omega)
  have hmax : H.maxDegree = d := maxDegree_eq_of_regular hreg
  have hs_eq : mrTargetSize k c d (#H.edges) =
      (1 - mrEta k c d) * ((Fintype.card V : ℝ) / (k : ℝ)) := by
    rw [mrTargetSize_def, card_edges_div_eq_of_regular (by omega) (by omega : 1 ≤ d) hreg]
  have hbound := hH H hne hlin hmax
  rwa [hs_eq] at hbound

end UniformEnumeration

/-! ### 3. Order-Uniform Average Vacancy Rate -/

section MainTheorem

private lemma avgVacancy_le_of_log_matchingCount_ge {k D : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] {H : UniformHypergraph k V} {C : ℝ}
    (hne : H.edges.Nonempty) (hk : 1 ≤ k) (hD : 2 ≤ D) (hmax : H.maxDegree = D)
    (heng : ((#H.edges : ℝ) / (D : ℝ)) * (Real.log (D : ℝ) - C) ≤
      Real.log (matchingCount H : ℝ)) :
    avgVacancy H ≤ 1 - betaParam H + (betaParam H * C + Real.log 2) / Real.log (D : ℝ) := by
  have hshearer := log_matchingCount_le_shearer_maxDegree (H := H) hne hk
  rw [hmax] at hshearer
  have hcomb := heng.trans hshearer
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_pos hk_pos hn_pos).le
  have hlhs : ((k : ℝ) / (Fintype.card V : ℝ)) *
      (((#H.edges : ℝ) / (D : ℝ)) * (Real.log (D : ℝ) - C)) =
      betaParam H * (Real.log (D : ℝ) - C) := by
    rw [betaParam_def, hmax]
    field_simp [hn_pos.ne', hD_pos.ne']
  have hrhs : ((k : ℝ) / (Fintype.card V : ℝ)) *
      (((Fintype.card V : ℝ) / (k : ℝ)) *
        (Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * Real.log (D : ℝ))) =
      Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * Real.log (D : ℝ) := by
    field_simp [hk_pos.ne', hn_pos.ne']
  rw [hlhs, hrhs] at hmul
  have hbin : Real.binEntropy (avgVacancy H) ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hqL : avgVacancy H * Real.log (D : ℝ) ≤
      (1 - betaParam H) * Real.log (D : ℝ) + (betaParam H * C + Real.log 2) := by
    linarith
  calc avgVacancy H = (avgVacancy H * Real.log (D : ℝ)) / Real.log (D : ℝ) := by
        field_simp [hlogD_pos.ne']
    _ ≤ ((1 - betaParam H) * Real.log (D : ℝ) + (betaParam H * C + Real.log 2)) /
          Real.log (D : ℝ) := div_le_div_of_nonneg_right hqL hlogD_pos.le
    _ = 1 - betaParam H + (betaParam H * C + Real.log 2) / Real.log (D : ℝ) := by
        field_simp [hlogD_pos.ne']

/-- **Explicit engine average-vacancy bound**: for every `k ≥ 2`, there exist
`c ≥ 0` and `D₀ ≥ 3` (with `engineLoss k c D / log (log D) → k` and
`engineLoss k c D ≤ trimLog D` for `D ≥ D₀`) such that every finite nonempty linear `k`-uniform
hypergraph `H` of maximum degree `D ≥ D₀` satisfies
`avgVacancy H ≤ 1 - betaParam H + (betaParam H * engineLoss k c D + log 2) / log D`. -/
theorem avgVacancy_le_engine_bound.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (fun D : ℕ ↦ engineLoss k c D / Real.log (trimLog D)) atTop (𝓝 (k : ℝ)) ∧
      ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        engineLoss k c D ≤ trimLog D ∧
        ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → H.maxDegree = D →
            avgVacancy H ≤
              1 - betaParam H +
                (betaParam H * engineLoss k c D + Real.log 2) / Real.log (D : ℝ) := by
  obtain ⟨c, hc, hdiv, _, D₀, hD₀_ge3, heng⟩ := log_matchingCount_ge_engine.{u} k hk
  refine ⟨c, hc, hdiv, D₀, hD₀_ge3, fun D hD ↦ ⟨(heng D hD).1, fun {V} _ _ _ H hne hlin hmax ↦ ?_⟩⟩
  have hD2 : 2 ≤ D := by omega
  exact avgVacancy_le_of_log_matchingCount_ge hne (by omega) hD2 hmax
    ((heng D hD).2 H hne hlin hmax)

private lemma log_log_div_log_pos_main {d : ℕ} (hd : 3 ≤ d) :
    0 < Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := by
  have hL1 : 1 < trimLog d := one_lt_trimLog hd
  rw [trimLog_def] at hL1
  exact div_pos (Real.log_pos hL1) (by linarith)

private lemma tendsto_engineErr_atTop (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (fun D : ℕ ↦
      (|engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| + Real.log 2) /
        Real.log (Real.log (D : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun D : ℕ ↦ |engineLoss k c D / Real.log (trimLog D) - (k : ℝ)|)
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun D : ℕ ↦ engineLoss k c D / Real.log (trimLog D) - (k : ℝ))
        atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_engineLoss_div k c hk hc).sub (tendsto_const_nhds (x := (k : ℝ)))
    have habs_comp := continuous_abs.continuousAt.tendsto.comp hsub
    rw [abs_zero] at habs_comp
    exact habs_comp.congr fun _ ↦ rfl
  have hinv : Tendsto (fun D : ℕ ↦ (Real.log (trimLog D))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_log_trimLog_atTop_main).congr fun _ ↦ rfl
  have h2 : Tendsto (fun D : ℕ ↦ Real.log 2 * (Real.log (trimLog D))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.log 2)).mul hinv
  have hsum : Tendsto (fun D : ℕ ↦
      |engineLoss k c D / Real.log (trimLog D) - (k : ℝ)| +
        Real.log 2 * (Real.log (trimLog D))⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [tendsto_log_trimLog_atTop_main.eventually_ge_atTop 1] with D hu
  have hu_pos : 0 < Real.log (trimLog D) := by linarith
  have habs : |engineLoss k c D - (k : ℝ) * Real.log (trimLog D)| / Real.log (trimLog D) =
      |engineLoss k c D / Real.log (trimLog D) - (k : ℝ)| := by
    have hinside : (engineLoss k c D - (k : ℝ) * Real.log (trimLog D)) / Real.log (trimLog D) =
        engineLoss k c D / Real.log (trimLog D) - (k : ℝ) := by
      field_simp [hu_pos.ne']
    rw [← hinside, abs_div, abs_of_pos hu_pos]
  rw [trimLog_def] at habs ⊢
  rw [add_div, habs, div_eq_mul_inv (Real.log 2)]

/-- **Order-uniform average vacancy bound**: for every `k ≥ 2`, there exist
`err : ℕ → ℝ` tending to `0` and `D₀ ≥ 3` (depending only on `k`) such that every finite nonempty
linear `k`-uniform hypergraph `H` of maximum degree `D ≥ D₀` satisfies
`avgVacancy H ≤ 1 - betaParam H + (betaParam H * k + err D) * (log (log D) / log D)`. -/
theorem avgVacancy_le_main.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → H.maxDegree = D →
            avgVacancy H ≤
              1 - betaParam H +
                (betaParam H * (k : ℝ) + err D) *
                  (Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ)) := by
  obtain ⟨c, hc, _, D₀, hD₀_ge3, heng⟩ := avgVacancy_le_engine_bound.{u} k hk
  let err : ℕ → ℝ := fun D ↦
    (|engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| + Real.log 2) /
      Real.log (Real.log (D : ℝ))
  refine ⟨err, tendsto_engineErr_atTop k c hk hc, D₀, hD₀_ge3,
    fun D hD {V} _ _ _ H hne hlin hmax ↦ ?_⟩
  have hD3 : 3 ≤ D := hD₀_ge3.trans hD
  have hL1 : 1 < Real.log (D : ℝ) := by simpa only [trimLog_def] using one_lt_trimLog hD3
  have hL_pos : 0 < Real.log (D : ℝ) := by linarith
  have hLL_pos : 0 < Real.log (Real.log (D : ℝ)) := Real.log_pos hL1
  have hβ0 : 0 ≤ betaParam H := betaParam_nonneg H
  have hβ1 : betaParam H ≤ 1 := betaParam_le_one H
  have hbase := (heng D hD).2 H hne hlin hmax
  have hnum : betaParam H * engineLoss k c D + Real.log 2 ≤
      (betaParam H * (k : ℝ) + err D) * Real.log (Real.log (D : ℝ)) := by
    have hdiff_le : betaParam H * (engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))) ≤
        |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| := by
      calc betaParam H * (engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ)))
          ≤ betaParam H * |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hβ0
        _ ≤ 1 * |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| :=
            mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
        _ = |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| := one_mul _
    have herr_mul : err D * Real.log (Real.log (D : ℝ)) =
        |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| + Real.log 2 := by
      dsimp only [err]
      exact div_mul_cancel₀ _ hLL_pos.ne'
    linarith
  have hdiv : (betaParam H * engineLoss k c D + Real.log 2) / Real.log (D : ℝ) ≤
      (betaParam H * (k : ℝ) + err D) * (Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ)) := by
    calc (betaParam H * engineLoss k c D + Real.log 2) / Real.log (D : ℝ)
        ≤ ((betaParam H * (k : ℝ) + err D) * Real.log (Real.log (D : ℝ))) / Real.log (D : ℝ) :=
          div_le_div_of_nonneg_right hnum hL_pos.le
      _ = (betaParam H * (k : ℝ) + err D) * (Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ)) :=
          mul_div_assoc _ _ _
  linarith

/-- **Extremal regular average-vacancy rate**: for every `k ≥ 2`, there exists
`err : ℕ → ℝ` tending to `0` such that for all `d ≥ 3`,
`supRegularAvgVacancy k d ≤ (k + err d) * (log (log d) / log d)`. -/
theorem supRegularAvgVacancy_le_main (k : ℕ) (hk : 2 ≤ k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        supRegularAvgVacancy k d ≤
          ((k : ℝ) + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  obtain ⟨err₀, herr₀, d₀, hd₀_ge3, hmain⟩ := avgVacancy_le_main.{0} k hk
  let err : ℕ → ℝ := fun d ↦
    if d < d₀ then
      supRegularAvgVacancy k d / (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) - (k : ℝ)
    else err₀ d
  have herr : Tendsto err atTop (𝓝 0) := by
    refine herr₀.congr' ?_
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have hnot : ¬ d < d₀ := not_lt.mpr hd
    simp [err, hnot]
  refine ⟨err, herr, fun d hd3 ↦ ?_⟩
  by_cases hlt : d < d₀
  · have hr_pos : 0 < Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := log_log_div_log_pos_main hd3
    simp only [err, hlt, ↓reduceIte]
    have hid : ((k : ℝ) + (supRegularAvgVacancy k d /
        (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) - (k : ℝ))) *
        (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) = supRegularAvgVacancy k d := by
      rw [add_sub_cancel, div_mul_cancel₀ _ hr_pos.ne']
    exact hid.ge
  · have hd : d₀ ≤ d := not_lt.mp hlt
    have hnot : ¬ d < d₀ := hlt
    simp only [err, hnot, ↓reduceIte]
    have hne : {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
        H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧
          q = avgVacancy H}.Nonempty :=
      regularAvgVacancy_set_nonempty hk (by omega)
    rw [supRegularAvgVacancy_def]
    refine csSup_le hne ?_
    rintro _ ⟨n, H, hHne, hlin, hreg, rfl⟩
    have hneV : Nonempty (Fin n) := nonempty_of_edges_nonempty hHne (by omega)
    have hmax : H.maxDegree = d := maxDegree_eq_of_regular hreg
    have hβ1 : betaParam H = 1 := betaParam_eq_one_of_regular hreg (by omega)
    have hb := hmain d hd H hHne hlin hmax
    rwa [hβ1, sub_self, zero_add, one_mul] at hb

/-- **Qualitative extremal convergence**: for every `k ≥ 2`,
`supRegularAvgVacancy k d → 0` as `d → ∞`. -/
theorem tendsto_supRegularAvgVacancy_main (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (supRegularAvgVacancy k) atTop (𝓝 0) := by
  obtain ⟨err, herr, hsup⟩ := supRegularAvgVacancy_le_main k hk
  have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hrate : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))
      atTop (𝓝 0) :=
    (tendsto_log_div_self_atTop_main.comp tendsto_trimLog_atTop_main).congr fun d ↦ by
      simp [Function.comp_apply, trimLog_def]
  have hupper : Tendsto (fun d : ℕ ↦
      ((k : ℝ) + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_const_nhds (x := (k : ℝ))).add herr).mul hrate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hupper
    (Eventually.of_forall fun d ↦ supRegularAvgVacancy_nonneg k d) ?_
  filter_upwards [eventually_ge_atTop 3] with d hd
  exact hsup d hd

end MainTheorem

/-! ### 4. Near-Regular Hypergraphs -/

section NearRegular

/-- `x ↦ Real.log (Real.log x) / Real.log x` is antitone on `[27, ∞)` (`Real.exp 3 < 27`). -/
theorem antitoneOn_log_log_div_log :
    AntitoneOn (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) (Set.Ici 27) := by
  intro x hx y _ hxy
  have h1lt : 1 < Real.log 3 := by
    simpa only [trimLog_def, Nat.cast_ofNat] using one_lt_trimLog (D := 3) le_rfl
  have hexp1 : Real.exp 1 < 3 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_lt_exp.mpr h1lt
  have hexp3 : Real.exp 3 < 27 := by
    have hpow : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hx27 : (27 : ℝ) ≤ x := hx
  have hx_gt : Real.exp 3 < x := hexp3.trans_le hx27
  have hu_gt3 : 3 < Real.log x := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) hx_gt
  have hu_pos : 0 < Real.log x := by linarith
  have hlog_u_ge1 : 1 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (hexp1.trans hu_gt3).le
  have hv_ge_u : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  let t : ℝ := Real.log y / Real.log x
  have ht1 : 1 ≤ t := (one_le_div hu_pos).mpr hv_ge_u
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hlog_t : Real.log t ≤ (t - 1) * Real.log (Real.log x) := by
    calc Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      _ = (t - 1) * 1 := (mul_one _).symm
      _ ≤ (t - 1) * Real.log (Real.log x) := mul_le_mul_of_nonneg_left hlog_u_ge1 (by linarith)
  have hv_eq : Real.log y = t * Real.log x := (div_mul_cancel₀ _ hu_pos.ne').symm
  have hlog_v : Real.log (Real.log y) ≤ t * Real.log (Real.log x) := by
    rw [hv_eq, Real.log_mul ht_pos.ne' hu_pos.ne']
    linarith
  calc Real.log (Real.log y) / Real.log y
      = Real.log (Real.log y) / (t * Real.log x) := by rw [hv_eq]
    _ ≤ (t * Real.log (Real.log x)) / (t * Real.log x) :=
        div_le_div_of_nonneg_right hlog_v (mul_pos ht_pos hu_pos).le
    _ = Real.log (Real.log x) / Real.log x := mul_div_mul_left _ _ ht_pos.ne'

private lemma finset_Icc_half_two_nonempty (d : ℕ) : (Finset.Icc (d / 2) (2 * d)).Nonempty :=
  ⟨d, Finset.mem_Icc.mpr ⟨Nat.div_le_self d 2, by omega⟩⟩

private lemma tendsto_sup_Icc_half_two_zero {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ (Finset.Icc (d / 2) (2 * d)).sup' (finset_Icc_half_two_nonempty d) g)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨2 * N, fun d hd ↦ ?_⟩
  let S : Finset ℕ := Finset.Icc (d / 2) (2 * d)
  have hd_mem : d ∈ S := Finset.mem_Icc.mpr ⟨Nat.div_le_self d 2, by omega⟩
  have hsup_nn : 0 ≤ S.sup' (finset_Icc_half_two_nonempty d) g :=
    (hg0 d).trans (Finset.le_sup' g hd_mem)
  have hsup_le : S.sup' (finset_Icc_half_two_nonempty d) g ≤ ε / 2 := by
    refine Finset.sup'_le _ _ fun D hD ↦ ?_
    have hDN : N ≤ D := (by omega : N ≤ d / 2).trans (Finset.mem_Icc.mp hD).1
    have hdist := hN D hDN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 D)] at hdist
    exact hdist.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

private lemma tendsto_log_half_div_log :
    Tendsto (fun d : ℕ ↦ Real.log ((d / 2 : ℕ) : ℝ) / Real.log (d : ℝ)) atTop (𝓝 1) := by
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hinvL : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_trimLog_atTop_main).congr fun d ↦ by
      simp [Function.comp_apply, trimLog_def]
  have hlow : Tendsto (fun d : ℕ ↦ 1 - Real.log 4 * (Real.log (d : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      hone.sub ((tendsto_const_nhds (x := Real.log 4)).mul hinvL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hone ?_ ?_
  · filter_upwards [eventually_ge_atTop 6] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hL_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hquarter : (d : ℝ) / 4 ≤ ((d / 2 : ℕ) : ℝ) := by
      have hnat : d ≤ 4 * (d / 2) := by omega
      have hreal : (d : ℝ) ≤ 4 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog_ge : Real.log (d : ℝ) - Real.log 4 ≤ Real.log ((d / 2 : ℕ) : ℝ) := by
      rw [← Real.log_div hd_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) hquarter
    calc 1 - Real.log 4 * (Real.log (d : ℝ))⁻¹
        = (Real.log (d : ℝ) - Real.log 4) / Real.log (d : ℝ) := by field_simp [hL_pos.ne']
      _ ≤ Real.log ((d / 2 : ℕ) : ℝ) / Real.log (d : ℝ) :=
          div_le_div_of_nonneg_right hlog_ge hL_pos.le
  · filter_upwards [eventually_ge_atTop 4] with d hd
    have hL_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hhalf_pos : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < d / 2)
    have hle : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d 2
    exact (div_le_one hL_pos).mpr (Real.log_le_log hhalf_pos hle)

private lemma tendsto_log_log_div_log_half_ratio :
    Tendsto (fun d : ℕ ↦
      (Real.log (Real.log ((d / 2 : ℕ) : ℝ)) / Real.log ((d / 2 : ℕ) : ℝ)) /
        (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) atTop (𝓝 1) := by
  have hlog_diff : Tendsto (fun d : ℕ ↦
      Real.log (Real.log ((d / 2 : ℕ) : ℝ) / Real.log (d : ℝ))) atTop (𝓝 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_log_half_div_log
    rw [Real.log_one] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  have hinvLL : Tendsto (fun d : ℕ ↦ (Real.log (Real.log (d : ℝ)))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_log_trimLog_atTop_main).congr fun d ↦ by
      simp [Function.comp_apply, trimLog_def]
  have hll_ratio : Tendsto (fun d : ℕ ↦
      Real.log (Real.log ((d / 2 : ℕ) : ℝ)) / Real.log (Real.log (d : ℝ))) atTop (𝓝 1) := by
    have hsum : Tendsto (fun d : ℕ ↦
        1 + Real.log (Real.log ((d / 2 : ℕ) : ℝ) / Real.log (d : ℝ)) *
          (Real.log (Real.log (d : ℝ)))⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_diff.mul hinvLL)
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 6,
      tendsto_log_trimLog_atTop_main.eventually_ge_atTop 1] with d hd hu
    have hhalf_ge3 : 3 ≤ d / 2 := by omega
    have hLh_pos : 0 < Real.log ((d / 2 : ℕ) : ℝ) := by
      simpa only [trimLog_def] using trimLog_pos (by omega : 2 ≤ d / 2)
    have hLd_pos : 0 < Real.log (d : ℝ) := by
      simpa only [trimLog_def] using trimLog_pos (by omega : 2 ≤ d)
    have hu_pos : 0 < Real.log (Real.log (d : ℝ)) := by
      rw [trimLog_def] at hu; linarith
    rw [Real.log_div hLh_pos.ne' hLd_pos.ne']
    field_simp [hu_pos.ne']
    ring
  have hquot : Tendsto (fun d : ℕ ↦
      (Real.log (Real.log ((d / 2 : ℕ) : ℝ)) / Real.log (Real.log (d : ℝ))) /
        (Real.log ((d / 2 : ℕ) : ℝ) / Real.log (d : ℝ))) atTop (𝓝 1) := by
    have hd := hll_ratio.div tendsto_log_half_div_log one_ne_zero
    rw [div_one] at hd
    exact hd.congr fun _ ↦ rfl
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 6,
    tendsto_log_trimLog_atTop_main.eventually_ge_atTop 1] with d hd hu
  have hLh_pos : 0 < Real.log ((d / 2 : ℕ) : ℝ) := by
    simpa only [trimLog_def] using trimLog_pos (by omega : 2 ≤ d / 2)
  have hLd_pos : 0 < Real.log (d : ℝ) := by
    simpa only [trimLog_def] using trimLog_pos (by omega : 2 ≤ d)
  have hu_pos : 0 < Real.log (Real.log (d : ℝ)) := by
    rw [trimLog_def] at hu; linarith
  field_simp [hLh_pos.ne', hLd_pos.ne', hu_pos.ne']

/-- **Near-regular average-vacancy bound**: for every `k ≥ 2`, there
exist `err : ℕ → ℝ` tending to `0` and `d₀ ≥ 3` (depending only on `k`, independent of `γ` and `H`)
such that for all `d ≥ d₀`, `γ ∈ [0, 1 / 2]`, and finite nonempty linear `k`-uniform hypergraphs
`H` whose vertex degrees all lie in `[(1 - γ) d, (1 + γ) d]`,
`avgVacancy H ≤ 2 γ / (1 + γ) + (k * ((1 - γ) / (1 + γ)) + err d) * (log (log d) / log d)`. -/
theorem avgVacancy_le_nearRegular.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        ∀ γ ∈ Set.Icc (0 : ℝ) (1 / 2),
          ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
            H.edges.Nonempty → H.IsLinear →
              (∀ v : V, (1 - γ) * (d : ℝ) ≤ (H.degree v : ℝ) ∧
                (H.degree v : ℝ) ≤ (1 + γ) * (d : ℝ)) →
              avgVacancy H ≤
                2 * γ / (1 + γ) +
                  ((k : ℝ) * ((1 - γ) / (1 + γ)) + err d) *
                    (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  obtain ⟨c, hc, _, D₀, hD₀_ge3, heng⟩ := avgVacancy_le_engine_bound.{u} k hk
  let rawErr : ℕ → ℝ := fun D ↦
    (|engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| + Real.log 2) /
      Real.log (Real.log (D : ℝ))
  let δ : ℕ → ℝ := fun D ↦ max 0 (rawErr D)
  have hδ0 : ∀ D, 0 ≤ δ D := fun D ↦ le_max_left 0 _
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    simpa only [max_self] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (tendsto_engineErr_atTop k c hk hc)
  let M : ℕ → ℝ := fun d ↦ (Finset.Icc (d / 2) (2 * d)).sup' (finset_Icc_half_two_nonempty d) δ
  have hM_tendsto : Tendsto M atTop (𝓝 0) := tendsto_sup_Icc_half_two_zero hδ0 hδ_tendsto
  let f : ℝ → ℝ := fun x ↦ Real.log (Real.log x) / Real.log x
  let ratio : ℕ → ℝ := fun d ↦ f ((d / 2 : ℕ) : ℝ) / f (d : ℝ)
  have hratio : Tendsto ratio atTop (𝓝 1) := tendsto_log_log_div_log_half_ratio
  let err : ℕ → ℝ := fun d ↦ (k : ℝ) * max 0 (ratio d - 1) + M d * ratio d
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have hsub1 : Tendsto (fun d : ℕ ↦ ratio d - 1) atTop (𝓝 0) := by
      simpa only [sub_self] using hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hmax_sub : Tendsto (fun d : ℕ ↦ max 0 (ratio d - 1)) atTop (𝓝 0) := by
      simpa only [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub1
    simpa only [mul_zero, mul_one, add_zero] using
      ((tendsto_const_nhds (x := (k : ℝ))).mul hmax_sub).add (hM_tendsto.mul hratio)
  let d₀ : ℕ := max 54 (2 * D₀)
  refine ⟨err, herr_tendsto, d₀, (by omega : 3 ≤ d₀),
    fun d hd γ hγ {V} _ _ _ H hne hlin hdeg ↦ ?_⟩
  obtain ⟨hγ0, hγ_half⟩ := hγ
  have hd54 : 54 ≤ d := (le_max_left 54 (2 * D₀)).trans hd
  have hdD₀ : 2 * D₀ ≤ d := (le_max_right 54 (2 * D₀)).trans hd
  let D : ℕ := H.maxDegree
  have hD_ge_half_real : (1 / 2 : ℝ) * (d : ℝ) ≤ (D : ℝ) := by
    let v₀ : V := Classical.arbitrary V
    have hv₀ := (hdeg v₀).1
    have hle_max : (H.degree v₀ : ℝ) ≤ (D : ℝ) := by exact_mod_cast H.degree_le_maxDegree v₀
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  have hhalf_le_D : d / 2 ≤ D := by
    have hdiv_le : ((d / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ) := by
      have hnat : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
      have hreal : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
      linarith
    exact_mod_cast hdiv_le.trans hD_ge_half_real
  have hD_le_real : (D : ℝ) ≤ (1 + γ) * (d : ℝ) := by
    have hnn : 0 ≤ (1 + γ) * (d : ℝ) := by positivity
    have hD_le_floor : D ≤ Nat.floor ((1 + γ) * (d : ℝ)) :=
      H.maxDegree_le_of_forall_degree_le fun v ↦ (Nat.le_floor_iff hnn).mpr (hdeg v).2
    exact (show (D : ℝ) ≤ (Nat.floor ((1 + γ) * (d : ℝ)) : ℝ) by exact_mod_cast hD_le_floor).trans
      (Nat.floor_le hnn)
  have hD_le_2d : D ≤ 2 * d := by
    have hreal : (D : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
      push_cast
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    exact_mod_cast hreal
  have hD_mem : D ∈ Finset.Icc (d / 2) (2 * d) := Finset.mem_Icc.mpr ⟨hhalf_le_D, hD_le_2d⟩
  have hD_ge_D₀ : D₀ ≤ D := (by omega : D₀ ≤ d / 2).trans hhalf_le_D
  have hhalf_ge27 : 27 ≤ d / 2 := by omega
  have hD_ge3 : 3 ≤ D := by omega
  obtain ⟨hCD_le, hvac_eng⟩ := heng D hD_ge_D₀
  have hbase : avgVacancy H ≤
      1 - betaParam H + (betaParam H * engineLoss k c D + Real.log 2) / Real.log (D : ℝ) :=
    hvac_eng H hne hlin rfl
  let b : ℝ := (1 - γ) / (1 + γ)
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hb0 : 0 ≤ b := div_nonneg (by linarith) h1γ_pos.le
  have hb1 : b ≤ 1 := (div_le_one h1γ_pos).mpr (by linarith)
  have hb_le_β : b ≤ betaParam H := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hsum_ge : (Fintype.card V : ℝ) * ((1 - γ) * (d : ℝ)) ≤ (k : ℝ) * (#H.edges : ℝ) := by
      have hdeg_sum : ∑ _v : V, (1 - γ) * (d : ℝ) ≤ ∑ v : V, (H.degree v : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ (hdeg v).1
      have hconst : (∑ _v : V, (1 - γ) * (d : ℝ)) = (Fintype.card V : ℝ) * ((1 - γ) * (d : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hhand : (∑ v : V, (H.degree v : ℝ)) = (k : ℝ) * (#H.edges : ℝ) := by
        exact_mod_cast H.sum_degree_eq_mul_card_edges
      linarith
    rw [betaParam_def, show (H.maxDegree : ℝ) = (D : ℝ) from rfl]
    rw [div_le_div_iff₀ h1γ_pos (mul_pos hn_pos hD_pos)]
    have h1 : (1 - γ) * ((Fintype.card V : ℝ) * (D : ℝ)) ≤
        (1 - γ) * ((Fintype.card V : ℝ) * ((1 + γ) * (d : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le_real hn_pos.le) (by linarith)
    have h2 : (1 - γ) * ((Fintype.card V : ℝ) * ((1 + γ) * (d : ℝ))) =
        (Fintype.card V : ℝ) * ((1 - γ) * (d : ℝ)) * (1 + γ) := by ring
    have h3 : (Fintype.card V : ℝ) * ((1 - γ) * (d : ℝ)) * (1 + γ) ≤
        (k : ℝ) * (#H.edges : ℝ) * (1 + γ) :=
      mul_le_mul_of_nonneg_right hsum_ge h1γ_pos.le
    exact h1.trans (h2.symm ▸ h3)
  have hLD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hCD_le' : engineLoss k c D ≤ Real.log (D : ℝ) := by rwa [trimLog_def] at hCD_le
  have hmono_β : 1 - betaParam H +
        (betaParam H * engineLoss k c D + Real.log 2) / Real.log (D : ℝ) ≤
      1 - b + (b * engineLoss k c D + Real.log 2) / Real.log (D : ℝ) := by
    have hdiff_nn : 0 ≤ (betaParam H - b) * (Real.log (D : ℝ) - engineLoss k c D) /
        Real.log (D : ℝ) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hLD_pos.le
    have hid : (1 - b + (b * engineLoss k c D + Real.log 2) / Real.log (D : ℝ)) -
        (1 - betaParam H + (betaParam H * engineLoss k c D + Real.log 2) / Real.log (D : ℝ)) =
        (betaParam H - b) * (Real.log (D : ℝ) - engineLoss k c D) / Real.log (D : ℝ) := by
      field_simp [hLD_pos.ne']
      ring
    linarith
  have hLLD_pos : 0 < Real.log (Real.log (D : ℝ)) := by
    have hL1 : 1 < Real.log (D : ℝ) := by simpa only [trimLog_def] using one_lt_trimLog hD_ge3
    exact Real.log_pos hL1
  have hstep_D : (b * engineLoss k c D + Real.log 2) / Real.log (D : ℝ) ≤
      ((k : ℝ) * b + δ D) * f (D : ℝ) := by
    have hraw_nn : 0 ≤ rawErr D :=
      div_nonneg (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) hLLD_pos.le
    have hδ_eq : δ D = rawErr D := max_eq_right hraw_nn
    have hdiff_le : b * (engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))) ≤
        |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| := by
      calc b * (engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ)))
          ≤ b * |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hb0
        _ ≤ 1 * |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| :=
            mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
        _ = |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| := one_mul _
    have hraw_mul : rawErr D * Real.log (Real.log (D : ℝ)) =
        |engineLoss k c D - (k : ℝ) * Real.log (Real.log (D : ℝ))| + Real.log 2 :=
      div_mul_cancel₀ _ hLLD_pos.ne'
    have hnum : b * engineLoss k c D + Real.log 2 ≤
        ((k : ℝ) * b + δ D) * Real.log (Real.log (D : ℝ)) := by
      rw [hδ_eq]; linarith
    calc (b * engineLoss k c D + Real.log 2) / Real.log (D : ℝ)
        ≤ (((k : ℝ) * b + δ D) * Real.log (Real.log (D : ℝ))) / Real.log (D : ℝ) :=
          div_le_div_of_nonneg_right hnum hLD_pos.le
      _ = ((k : ℝ) * b + δ D) * f (D : ℝ) := mul_div_assoc _ _ _
  have hfD_le_fhalf : f (D : ℝ) ≤ f ((d / 2 : ℕ) : ℝ) := by
    refine antitoneOn_log_log_div_log ?_ ?_ (by exact_mod_cast hhalf_le_D)
    · change (27 : ℝ) ≤ ((d / 2 : ℕ) : ℝ); exact_mod_cast hhalf_ge27
    · change (27 : ℝ) ≤ (D : ℝ); exact_mod_cast hhalf_ge27.trans hhalf_le_D
  have hfD_pos : 0 < f (D : ℝ) := log_log_div_log_pos_main hD_ge3
  have hfd_pos : 0 < f (d : ℝ) := log_log_div_log_pos_main (by omega : 3 ≤ d)
  have hδ_le_M : δ D ≤ M d := Finset.le_sup' δ hD_mem
  have hstep_d : ((k : ℝ) * b + δ D) * f (D : ℝ) ≤ ((k : ℝ) * b + err d) * f (d : ℝ) := by
    have h1 : ((k : ℝ) * b + δ D) * f (D : ℝ) ≤ ((k : ℝ) * b + M d) * f ((d / 2 : ℕ) : ℝ) :=
      mul_le_mul (add_le_add_right hδ_le_M _) hfD_le_fhalf hfD_pos.le
        (add_nonneg (by positivity) ((hδ0 D).trans hδ_le_M))
    have hfhalf_eq : f ((d / 2 : ℕ) : ℝ) = ratio d * f (d : ℝ) :=
      (div_mul_cancel₀ _ hfd_pos.ne').symm
    have hkb_le : (k : ℝ) * b * (ratio d - 1) ≤ (k : ℝ) * max 0 (ratio d - 1) := by
      calc (k : ℝ) * b * (ratio d - 1)
          ≤ (k : ℝ) * b * max 0 (ratio d - 1) :=
            mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)
        _ ≤ (k : ℝ) * 1 * max 0 (ratio d - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1 (by positivity))
              (le_max_left 0 _)
        _ = (k : ℝ) * max 0 (ratio d - 1) := by ring
    have h2 : ((k : ℝ) * b + M d) * (ratio d * f (d : ℝ)) ≤
        ((k : ℝ) * b + err d) * f (d : ℝ) := by
      have hexp : ((k : ℝ) * b + M d) * ratio d ≤ (k : ℝ) * b + err d := by
        dsimp only [err]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hexp hfd_pos.le
    rw [hfhalf_eq] at h1
    exact h1.trans h2
  have h1_sub_b : 1 - b = 2 * γ / (1 + γ) := by
    dsimp only [b]
    field_simp [h1γ_pos.ne']
    ring
  calc avgVacancy H
      ≤ 1 - b + (b * engineLoss k c D + Real.log 2) / Real.log (D : ℝ) := hbase.trans hmono_β
    _ ≤ 2 * γ / (1 + γ) + ((k : ℝ) * b + err d) * f (d : ℝ) := by
        rw [h1_sub_b]
        exact add_le_add_right (hstep_D.trans hstep_d) _

/-- **Qualitative near-regular convergence**: for every `k ≥ 2`, along
any filter `l` with `d i → ∞` and `0 ≤ γ i → 0`, any family of finite nonempty linear `k`-uniform
hypergraphs `H i` whose degrees lie in `[(1 - γ i) d i, (1 + γ i) d i]` satisfies
`avgVacancy (H i) → 0`. -/
theorem tendsto_avgVacancy_of_nearRegular.{u} {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} {l : Filter ι} {d : ι → ℕ} {γ : ι → ℝ}
    {V : ι → Type u} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, UniformHypergraph k (V i))
    (hd : Tendsto d l atTop) (hγ : Tendsto γ l (𝓝 0)) (hγ0 : ∀ᶠ i in l, 0 ≤ γ i)
    (hH : ∀ᶠ i in l, (H i).edges.Nonempty ∧ (H i).IsLinear ∧
      ∀ v : V i, (1 - γ i) * (d i : ℝ) ≤ ((H i).degree v : ℝ) ∧
        ((H i).degree v : ℝ) ≤ (1 + γ i) * (d i : ℝ)) :
    Tendsto (fun i ↦ avgVacancy (H i)) l (𝓝 0) := by
  obtain ⟨err, herr, d₀, _, hnear⟩ := avgVacancy_le_nearRegular.{u} k hk
  have hrate_nat : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ))
      atTop (𝓝 0) :=
    (tendsto_log_div_self_atTop_main.comp tendsto_trimLog_atTop_main).congr fun m ↦ by
      simp [Function.comp_apply, trimLog_def]
  have h1 : Tendsto (fun i ↦ 2 * γ i / (1 + γ i)) l (𝓝 0) := by
    have hnum : Tendsto (fun i ↦ 2 * γ i) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hγ
    have hden : Tendsto (fun i ↦ 1 + γ i) l (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hγ
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have h2 : Tendsto (fun i ↦
      ((k : ℝ) * ((1 - γ i) / (1 + γ i)) + err (d i)) *
        (Real.log (Real.log (d i : ℝ)) / Real.log (d i : ℝ))) l (𝓝 0) := by
    have hb : Tendsto (fun i ↦ (1 - γ i) / (1 + γ i)) l (𝓝 1) := by
      have hnum : Tendsto (fun i ↦ 1 - γ i) l (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hγ
      have hden : Tendsto (fun i ↦ 1 + γ i) l (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hγ
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    have herr_comp : Tendsto (fun i ↦ err (d i)) l (𝓝 0) := (herr.comp hd).congr fun _ ↦ rfl
    have hrate_comp : Tendsto (fun i ↦ Real.log (Real.log (d i : ℝ)) / Real.log (d i : ℝ))
        l (𝓝 0) := (hrate_nat.comp hd).congr fun _ ↦ rfl
    simpa only [mul_one, add_zero, mul_zero] using
      (((tendsto_const_nhds (x := (k : ℝ))).mul hb).add herr_comp).mul hrate_comp
  have hupper : Tendsto (fun i ↦
      2 * γ i / (1 + γ i) +
        ((k : ℝ) * ((1 - γ i) / (1 + γ i)) + err (d i)) *
          (Real.log (Real.log (d i : ℝ)) / Real.log (d i : ℝ))) l (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun i ↦ avgVacancy_nonneg (H i)) ?_
  filter_upwards [hd.eventually_ge_atTop d₀, hγ0,
    hγ.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), hH] with i hdi hγi0 hγi_lt
      ⟨hne, hlin, hdeg⟩
  exact hnear (d i) hdi (γ i) ⟨hγi0, hγi_lt.le⟩ (H i) hne hlin hdeg

end NearRegular

/-! ### 5. Density of High-Vacancy Vertices -/

section HighVacancyDensity

/-- **Markov's inequality for vertex vacancy**: on any nonempty finite
vertex type `V`, for every `c > 0`, the fraction of vertices `v : V` with `c ≤ vacancyProb H v` is
at most `avgVacancy H / c`. -/
theorem card_filter_vacancyProb_ge_div_card_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (H : UniformHypergraph k V) {c : ℝ} (hc : 0 < c) :
    (#(Finset.univ.filter fun v : V ↦ c ≤ vacancyProb H v) : ℝ) / (Fintype.card V : ℝ) ≤
      avgVacancy H / c := by
  let S : Finset V := Finset.univ.filter fun v : V ↦ c ≤ vacancyProb H v
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum_ge : c * (#S : ℝ) ≤ ∑ v : V, vacancyProb H v := by
    calc c * (#S : ℝ) = ∑ _v ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, vacancyProb H v :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : V, vacancyProb H v :=
          Finset.sum_le_univ_sum_of_nonneg fun v ↦ vacancyProb_nonneg H v
  rw [avgVacancy_def, div_le_div_iff₀ hn_pos hc]
  calc (#S : ℝ) * c = c * (#S : ℝ) := mul_comm _ _
    _ ≤ ∑ v : V, vacancyProb H v := hsum_ge
    _ = (∑ v : V, vacancyProb H v) / (Fintype.card V : ℝ) * (Fintype.card V : ℝ) :=
        (div_mul_cancel₀ _ hn_pos.ne').symm

/-- **High-vacancy density rate for `k ≥ 3`**: for every `k ≥ 3` and
`c > 0`, there exists `err : ℕ → ℝ` tending to `0` such that every nonempty `d`-regular (`d ≥ 3`)
linear `k`-uniform hypergraph `H` satisfies
`#{v | c ≤ q_H(v)} / |V| ≤ (nibbleRho k / c + err d) * (log (log d) / log d)`. -/
theorem card_filter_vacancyProb_ge_div_card_le_nibble.{u} (k : ℕ) (hk : 3 ≤ k)
    {c : ℝ} (hc : 0 < c) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
            (#(Finset.univ.filter fun v : V ↦ c ≤ vacancyProb H v) : ℝ) /
                (Fintype.card V : ℝ) ≤
              (nibbleRho k / c + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  obtain ⟨err₀, herr₀, hnib⟩ := avgVacancy_le_nibble.{u} k hk
  let err : ℕ → ℝ := fun d ↦ err₀ d / c
  have herr : Tendsto err atTop (𝓝 0) := by
    have hd := herr₀.div (tendsto_const_nhds (x := c)) hc.ne'
    rw [zero_div] at hd
    exact hd.congr fun _ ↦ rfl
  refine ⟨err, herr, fun d hd {V} _ _ _ H hne hlin hreg ↦ ?_⟩
  have hmarkov := card_filter_vacancyProb_ge_div_card_le H hc
  have hvac := hnib d hd H hne hlin hreg
  have hdiv : avgVacancy H / c ≤
      (nibbleRho k / c + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
    calc avgVacancy H / c
        ≤ ((nibbleRho k + err₀ d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) / c :=
          div_le_div_of_nonneg_right hvac hc.le
      _ = (nibbleRho k / c + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
          dsimp only [err]
          field_simp [hc.ne']
  exact hmarkov.trans hdiv

/-- **High-vacancy density rate for `k = 2`**: for every `c > 0`, there
exists `err : ℕ → ℝ` tending to `0` such that every nonempty `d`-regular (`d ≥ 3`) linear
`2`-uniform hypergraph `H` satisfies
`#{v | c ≤ q_H(v)} / |V| ≤ (2 / c + err d) * (log (log d) / log d)`. -/
theorem card_filter_vacancyProb_ge_div_card_le_two.{u} {c : ℝ} (hc : 0 < c) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph 2 V),
          H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
            (#(Finset.univ.filter fun v : V ↦ c ≤ vacancyProb H v) : ℝ) /
                (Fintype.card V : ℝ) ≤
              (2 / c + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  obtain ⟨err₀, herr₀, hsup⟩ := supRegularAvgVacancy_le_main 2 (by decide)
  let err : ℕ → ℝ := fun d ↦ err₀ d / c
  have herr : Tendsto err atTop (𝓝 0) := by
    have hd := herr₀.div (tendsto_const_nhds (x := c)) hc.ne'
    rw [zero_div] at hd
    exact hd.congr fun _ ↦ rfl
  refine ⟨err, herr, fun d hd {V} _ _ _ H hne hlin hreg ↦ ?_⟩
  have hmarkov := card_filter_vacancyProb_ge_div_card_le H hc
  have hvac : avgVacancy H ≤
      ((2 : ℝ) + err₀ d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
    exact (avgVacancy_le_supRegularAvgVacancy hne hlin hreg).trans
      (by simpa only [Nat.cast_ofNat] using hsup d hd)
  have hdiv : avgVacancy H / c ≤
      (2 / c + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
    calc avgVacancy H / c
        ≤ (((2 : ℝ) + err₀ d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) / c :=
          div_le_div_of_nonneg_right hvac hc.le
      _ = (2 / c + err d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
          dsimp only [err]
          field_simp [hc.ne']
  exact hmarkov.trans hdiv

/-- **No positive density of bounded-away-from-zero vacancy**: for every
`k ≥ 2`, `c > 0`, and `ε > 0`, there exists `d₀ ≥ 3` such that every nonempty `d`-regular (`d ≥ d₀`)
linear `k`-uniform hypergraph has strictly less than an `ε`-fraction of vertices with vacancy at
least `c`. -/
theorem no_positive_density_high_vacancy.{u} (k : ℕ) (hk : 2 ≤ k) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
        H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
          (#(Finset.univ.filter fun v : V ↦ c ≤ vacancyProb H v) : ℝ) /
              (Fintype.card V : ℝ) < ε := by
  have htend := tendsto_supRegularAvgVacancy_main k hk
  obtain ⟨d₁, hd₁⟩ := (htend.eventually_lt_const (mul_pos hc hε)).exists_forall_of_atTop
  refine ⟨max 3 d₁, le_max_left 3 d₁, fun d hd {V} _ _ _ H hne hlin hreg ↦ ?_⟩
  have hmarkov := card_filter_vacancyProb_ge_div_card_le H hc
  have hvac_lt : avgVacancy H < c * ε :=
    (avgVacancy_le_supRegularAvgVacancy hne hlin hreg).trans_lt
      (hd₁ d ((le_max_right 3 d₁).trans hd))
  have hdiv_lt : avgVacancy H / c < ε := (div_lt_iff₀' hc).mpr hvac_lt
  exact hmarkov.trans_lt hdiv_lt

end HighVacancyDensity

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness (`affineLineHypergraph`) -/

section Witnesses

/-- **Joint intended-domain non-vacuity witness**: for every `k ≥ 2` and `c₀ > 0`, there exist
`c₁, c₂ ≥ 0`, error functions `errMain, errNear, errDens : ℕ → ℝ` all tending to `0`, and `d₀ ≥ 3`
such that for every `d ≥ d₀`, a prime `q = m + 1 ≥ max k d` yields a `d`-regular linear `k`-uniform
`affineLineHypergraph` on `Fin k × ZMod (m + 1)` simultaneously satisfying all hypotheses and
conclusions of `log_matchingCount_ge_engine`, `card_large_matchings_ge`, `avgVacancy_le_main`,
`avgVacancy_le_nearRegular` (for all `γ ∈ [0, 1 / 2]`), and the high-vacancy density bounds of
`\label{cor:nodensity}`. -/
theorem exists_affineLineHypergraph_main_witness (k : ℕ) (hk : 2 ≤ k) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let coeff : ℝ := if k = 2 then 2 else nibbleRho k
    ∃ (c₁ c₂ : ℝ) (errMain errNear errDens : ℕ → ℝ),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      Tendsto errMain atTop (𝓝 0) ∧
      Tendsto errNear atTop (𝓝 0) ∧
      Tendsto errDens atTop (𝓝 0) ∧
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        ∃ (m : ℕ) (hq : Nat.Prime (m + 1)) (hkq : k ≤ m + 1) (hd : 1 ≤ d) (hdq : d ≤ m + 1),
          let H := affineLineHypergraph k d (m + 1) hq hk hkq hd hdq
          let hneV : Nonempty (Fin k × ZMod (m + 1)) := ⟨(⟨0, by omega⟩, 0)⟩
          H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v, H.degree v = d) ∧
            @maxDegree k (Fin k × ZMod (m + 1)) inferInstance inferInstance hneV H = d ∧
            @betaParam k (Fin k × ZMod (m + 1)) inferInstance hneV inferInstance H = 1 ∧
            ((#H.edges : ℝ) / (d : ℝ)) * (Real.log (d : ℝ) - engineLoss k c₁ d) ≤
              Real.log (matchingCount H : ℝ) ∧
            (1 / 2 : ℝ) * ((d : ℝ) / (trimTargetDeg k d : ℝ)) ^ mrTargetSize k c₂ d (#H.edges) ≤
              (#((matchingsFinset H).filter fun M ↦
                mrTargetSize k c₂ d (#H.edges) ≤ (#M : ℝ)) : ℝ) ∧
            avgVacancy H ≤
              ((k : ℝ) + errMain d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ∧
            (∀ γ ∈ Set.Icc (0 : ℝ) (1 / 2),
              (∀ v, (1 - γ) * (d : ℝ) ≤ (H.degree v : ℝ) ∧
                (H.degree v : ℝ) ≤ (1 + γ) * (d : ℝ)) ∧
              avgVacancy H ≤
                2 * γ / (1 + γ) +
                  ((k : ℝ) * ((1 - γ) / (1 + γ)) + errNear d) *
                    (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))) ∧
            (#(Finset.univ.filter fun v ↦ c₀ ≤ vacancyProb H v) : ℝ) /
                (Fintype.card (Fin k × ZMod (m + 1)) : ℝ) ≤
              (coeff / c₀ + errDens d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
  intro coeff
  obtain ⟨c₁, hc₁, _, _, D₁, hD₁_ge3, heng⟩ := log_matchingCount_ge_engine.{0} k hk
  obtain ⟨c₂, hc₂, _, D₂, _, hmany⟩ := card_large_matchings_ge.{0} k hk
  obtain ⟨errMain, herrMain, D₃, _, hmain⟩ := avgVacancy_le_main.{0} k hk
  obtain ⟨errNear, herrNear, d₄, _, hnear⟩ := avgVacancy_le_nearRegular.{0} k hk
  have hdens_ex : ∃ errDens : ℕ → ℝ, Tendsto errDens atTop (𝓝 0) ∧
      ∀ d : ℕ, 3 ≤ d →
        ∀ {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → (∀ v : V, H.degree v = d) →
            (#(Finset.univ.filter fun v : V ↦ c₀ ≤ vacancyProb H v) : ℝ) /
                (Fintype.card V : ℝ) ≤
              (coeff / c₀ + errDens d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
    by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨err₂, herr₂, hb₂⟩ := card_filter_vacancyProb_ge_div_card_le_two.{0} hc₀
      exact ⟨err₂, herr₂, fun d hd {V} _ _ _ H hne hlin hreg ↦ by
        simpa only [coeff, ↓reduceIte] using hb₂ d hd H hne hlin hreg⟩
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨err₃, herr₃, hb₃⟩ := card_filter_vacancyProb_ge_div_card_le_nibble.{0} k hk3 hc₀
      exact ⟨err₃, herr₃, fun d hd {V} _ _ _ H hne hlin hreg ↦ by
        simpa only [coeff, hk2, ↓reduceIte] using hb₃ d hd H hne hlin hreg⟩
  obtain ⟨errDens, herrDens, hdens⟩ := hdens_ex
  let d₀ : ℕ := max (max D₁ D₂) (max D₃ d₄)
  have hd₀_ge3 : 3 ≤ d₀ := hD₁_ge3.trans ((le_max_left D₁ D₂).trans (le_max_left _ _))
  refine ⟨c₁, c₂, errMain, errNear, errDens, hc₁, hc₂, herrMain, herrNear, herrDens,
    d₀, hd₀_ge3, fun d hd ↦ ?_⟩
  have hd_D₁ : D₁ ≤ d := ((le_max_left D₁ D₂).trans (le_max_left _ _)).trans hd
  have hd_D₂ : D₂ ≤ d := ((le_max_right D₁ D₂).trans (le_max_left _ _)).trans hd
  have hd_D₃ : D₃ ≤ d := ((le_max_left D₃ d₄).trans (le_max_right _ _)).trans hd
  have hd_d₄ : d₄ ≤ d := ((le_max_right D₃ d₄).trans (le_max_right _ _)).trans hd
  obtain ⟨q, hmax, hq_prime⟩ := Nat.exists_infinite_primes (max k d)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_prime.ne_zero
  have hkq : k ≤ m + 1 := (le_max_left k d).trans hmax
  have hd1 : 1 ≤ d := by omega
  have hdq : d ≤ m + 1 := (le_max_right k d).trans hmax
  let H := affineLineHypergraph k d (m + 1) hq_prime hk hkq hd1 hdq
  let hneV : Nonempty (Fin k × ZMod (m + 1)) := ⟨(⟨0, by omega⟩, 0)⟩
  have hne : H.edges.Nonempty := by
    rw [← Finset.card_pos, card_edges_affineLineHypergraph]
    exact Nat.mul_pos hd1 hq_prime.pos
  have hlin : H.IsLinear := isLinear_affineLineHypergraph k d (m + 1) hq_prime hk hkq hd1 hdq
  have hdeg : ∀ v, H.degree v = d :=
    degree_affineLineHypergraph k d (m + 1) hq_prime hk hkq hd1 hdq
  have hmax_deg : H.maxDegree = d := maxDegree_eq_of_regular hdeg
  have hβ1 : betaParam H = 1 := betaParam_eq_one_of_regular hdeg hd1
  have heng_H := (heng d hd_D₁).2 H hne hlin hmax_deg
  have hmany_H := (hmany d hd_D₂).2.2.2.2 H hne hlin hmax_deg
  have hmain_H : avgVacancy H ≤
      ((k : ℝ) + errMain d) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
    have hb := hmain d hd_D₃ H hne hlin hmax_deg
    rwa [hβ1, sub_self, zero_add, one_mul] at hb
  have hnear_H : ∀ γ ∈ Set.Icc (0 : ℝ) (1 / 2),
      (∀ v, (1 - γ) * (d : ℝ) ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + γ) * (d : ℝ)) ∧
      avgVacancy H ≤
        2 * γ / (1 + γ) +
          ((k : ℝ) * ((1 - γ) / (1 + γ)) + errNear d) *
            (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) := by
    intro γ hγ
    have hdeg_γ : ∀ v, (1 - γ) * (d : ℝ) ≤ (H.degree v : ℝ) ∧
        (H.degree v : ℝ) ≤ (1 + γ) * (d : ℝ) := by
      intro v
      rw [hdeg v]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hγ0 : 0 ≤ γ := hγ.1
      exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨hdeg_γ, hnear d hd_d₄ γ hγ H hne hlin hdeg_γ⟩
  have hdens_H := hdens d (hd₀_ge3.trans hd) H hne hlin hdeg
  exact ⟨m, hq_prime, hkq, hd1, hdq, hne, hlin, hdeg, hmax_deg, hβ1, heng_H, hmany_H, hmain_H,
    hnear_H, hdens_H⟩

end Witnesses

end Papers.arxiv_2609_26133
