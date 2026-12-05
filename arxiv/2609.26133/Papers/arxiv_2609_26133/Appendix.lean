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

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2609_26133.ColoringMatching

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_26133.Shearer

/-!
# Explicit Appendix A Rate Functions and Regular `L^4` Vacancy Bound

This module formalizes the explicit rate formulas and the analytic `a = L ^ 4` regular vacancy
bound from Appendix A of `main.tex`
(certified rational enclosures for Appendix A and the accompanying computations of Appendix B live
in `Papers.arxiv_2609_26133.AppendixChecks`):

1. **Explicit Appendix A rate formulas**:
   - The theorem-parameter family `appAStar`, `appEpsStar`, `appKappaStar`, `appEtaStar`,
     `appCStar`, and `appBStar`, with exact agreement lemmas (`appAStar_trimLog`,
     `appEpsStar_trimLog`, `appKappaStar_trimLog`, `appEtaStar_trimLog`) matching `Trimming` and
     `ColoringMatching` at `k = 3`, `L = trimLog D`.
   - The transparent `a = L ^ 4` specialization `appEpsFour`, `appKappaFour`, `appEtaFour`,
     `appCFour`, and `appBFour`.
2. **Analytic `a = L ^ 4` regular vacancy bound**:
   - Both the pure conditional form `avgVacancy_le_appBFour_of_bound` under standard Lean axioms
     and the non-parametric (Molloy--Reed) forms `avgVacancy_le_appBFour` and
     `avgVacancy_le_appBFour_eventually`, together with `eventually_appFour_params_valid` and
     a joint non-vacuity witness `exists_affineLineHypergraph_appBFour_witness` on
     `affineLineHypergraph`.

## Main declarations

- `Papers.arxiv_2609_26133.appAStar`, `appEpsStar`, `appKappaStar`, `appEtaStar`, `appCStar`,
  `appBStar`, `appEpsFour`, `appKappaFour`, `appEtaFour`, `appCFour`, `appBFour`.
- `Papers.arxiv_2609_26133.appAStar_trimLog`, `appEpsStar_trimLog`, `appKappaStar_trimLog`,
  `appEtaStar_trimLog`.
- `Papers.arxiv_2609_26133.avgVacancy_le_appBFour_of_bound`,
  `Papers.arxiv_2609_26133.eventually_appFour_params_valid`,
  `Papers.arxiv_2609_26133.avgVacancy_le_appBFour`,
  `Papers.arxiv_2609_26133.avgVacancy_le_appBFour_eventually`,
  `Papers.arxiv_2609_26133.exists_affineLineHypergraph_appBFour_witness`.

## Source correspondence

- `main.tex`, Appendix A:
  - `\label{app:rate}` definitions and `Trimming`/`ColoringMatching` specialization:
    `appAStar`, `appEpsStar`, `appKappaStar`, `appEtaStar`, `appCStar`, `appBStar`, `appEpsFour`,
    `appKappaFour`, `appEtaFour`, `appCFour`, `appBFour`, `appAStar_trimLog`, `appEpsStar_trimLog`,
    `appKappaStar_trimLog`, `appEtaStar_trimLog`.
  - `\label{app:rate}` regular `a = L^4` theorem: `avgVacancy_le_appBFour_of_bound`,
    `eventually_appFour_params_valid`, `avgVacancy_le_appBFour`,
    `avgVacancy_le_appBFour_eventually`, `exists_affineLineHypergraph_appBFour_witness`.
  - See `Papers.arxiv_2609_26133.AppendixChecks` for the Appendix A numerical enclosures and
    Appendix B rational checks.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped ENNReal unitInterval Topology

/-! ### 1. Explicit Appendix A Rate Functions -/

section AppendixRateDefs

/-- Theorem-parameter sampled degree scale `a_⋆ = ⌊L^3 (log L)^15⌋` (`k = 3`). -/
noncomputable def appAStar (L : ℝ) : ℕ :=
  Nat.floor (L ^ 3 * (Real.log L) ^ 15)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appAStar`. -/
lemma appAStar_def (L : ℝ) : appAStar L = Nat.floor (L ^ 3 * (Real.log L) ^ 15) := rfl

/-- Theorem-parameter tail bound `ε_⋆ = exp (-((L⁻¹)^2 * a_⋆) / 24)`. -/
noncomputable def appEpsStar (L : ℝ) : ℝ :=
  Real.exp (-(((L⁻¹ : ℝ) ^ 2 * (appAStar L : ℝ)) / 24))

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appEpsStar`. -/
lemma appEpsStar_def (L : ℝ) :
    appEpsStar L = Real.exp (-(((L⁻¹ : ℝ) ^ 2 * (appAStar L : ℝ)) / 24)) := rfl

/-- `appEpsStar L` is strictly positive for every `L : ℝ`. -/
theorem appEpsStar_pos (L : ℝ) : 0 < appEpsStar L := by
  rw [appEpsStar_def]; exact Real.exp_pos _

/-- Theorem-parameter colouring loss
`κ_⋆ = c₃ * (1 + L⁻¹)^(2/3) * a_⋆^(-1/3) * (log ((1 + L⁻¹) * a_⋆))^4`. -/
noncomputable def appKappaStar (L c₃ : ℝ) : ℝ :=
  c₃ * (1 + L⁻¹) ^ (2 / 3 : ℝ) * (appAStar L : ℝ) ^ (-1 / 3 : ℝ) *
    (Real.log ((1 + L⁻¹) * (appAStar L : ℝ))) ^ 4

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appKappaStar`. -/
lemma appKappaStar_def (L c₃ : ℝ) :
    appKappaStar L c₃ =
      c₃ * (1 + L⁻¹) ^ (2 / 3 : ℝ) * (appAStar L : ℝ) ^ (-1 / 3 : ℝ) *
        (Real.log ((1 + L⁻¹) * (appAStar L : ℝ))) ^ 4 := rfl

/-- When `0 ≤ L` and `0 ≤ c₃`, `0 ≤ appKappaStar L c₃`. -/
theorem appKappaStar_nonneg {L c₃ : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c₃) :
    0 ≤ appKappaStar L c₃ := by
  rw [appKappaStar_def]
  have h1 : 0 ≤ 1 + L⁻¹ := by positivity
  have hpow4 : 0 ≤ (Real.log ((1 + L⁻¹) * (appAStar L : ℝ))) ^ 4 := by
    rw [show (Real.log ((1 + L⁻¹) * (appAStar L : ℝ))) ^ 4 =
      ((Real.log ((1 + L⁻¹) * (appAStar L : ℝ))) ^ 2) ^ 2 by ring]
    exact sq_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg h1 _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hpow4

/-- Theorem-parameter pigeonhole loss
`η_⋆ = (2 * L⁻¹ + κ_⋆ + 3 * √ε_⋆) / (1 + L⁻¹ + κ_⋆)`. -/
noncomputable def appEtaStar (L c₃ : ℝ) : ℝ :=
  (2 * L⁻¹ + appKappaStar L c₃ + 3 * Real.sqrt (appEpsStar L)) /
    (1 + L⁻¹ + appKappaStar L c₃)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appEtaStar`. -/
lemma appEtaStar_def (L c₃ : ℝ) :
    appEtaStar L c₃ =
      (2 * L⁻¹ + appKappaStar L c₃ + 3 * Real.sqrt (appEpsStar L)) /
        (1 + L⁻¹ + appKappaStar L c₃) := rfl

/-- When `1 + L⁻¹ + appKappaStar L c₃ ≠ 0`, `appEtaStar L c₃` equals
`1 - (1 - L⁻¹ - 3 * √(appEpsStar L)) / (1 + L⁻¹ + appKappaStar L c₃)`. -/
theorem appEtaStar_eq_one_sub {L c₃ : ℝ} (hden : 1 + L⁻¹ + appKappaStar L c₃ ≠ 0) :
    appEtaStar L c₃ =
      1 - (1 - L⁻¹ - 3 * Real.sqrt (appEpsStar L)) / (1 + L⁻¹ + appKappaStar L c₃) := by
  rw [appEtaStar_def]; field_simp [hden]; ring

/-- Theorem-parameter enumeration loss `C_⋆ = η_⋆ * L + (1 - η_⋆) * log a_⋆ + log 2`. -/
noncomputable def appCStar (L c₃ : ℝ) : ℝ :=
  appEtaStar L c₃ * L + (1 - appEtaStar L c₃) * Real.log (appAStar L : ℝ) + Real.log 2

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appCStar`. -/
lemma appCStar_def (L c₃ : ℝ) :
    appCStar L c₃ =
      appEtaStar L c₃ * L + (1 - appEtaStar L c₃) * Real.log (appAStar L : ℝ) + Real.log 2 := rfl

/-- Theorem-parameter average-vacancy upper bound `B_⋆ = (C_⋆ + log 2) / L`. -/
noncomputable def appBStar (L c₃ : ℝ) : ℝ := (appCStar L c₃ + Real.log 2) / L

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appBStar`. -/
lemma appBStar_def (L c₃ : ℝ) : appBStar L c₃ = (appCStar L c₃ + Real.log 2) / L := rfl

/-- Transparent `a = L ^ 4` tail bound `ε^(4) = exp (-L^2 / 24)`. -/
noncomputable def appEpsFour (L : ℝ) : ℝ :=
  Real.exp (-(L ^ 2 / 24))

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appEpsFour`. -/
lemma appEpsFour_def (L : ℝ) :
    appEpsFour L = Real.exp (-(L ^ 2 / 24)) := rfl

/-- `appEpsFour L` is strictly positive for every `L : ℝ`. -/
theorem appEpsFour_pos (L : ℝ) : 0 < appEpsFour L := by
  rw [appEpsFour_def]; exact Real.exp_pos _

/-- Transparent `a = L ^ 4` colouring loss
`κ^(4) = c₃ * (1 + L⁻¹)^(2/3) * L^(-4/3) * (log ((1 + L⁻¹) * L^4))^4`. -/
noncomputable def appKappaFour (L c₃ : ℝ) : ℝ :=
  c₃ * (1 + L⁻¹) ^ (2 / 3 : ℝ) * L ^ (-4 / 3 : ℝ) *
    (Real.log ((1 + L⁻¹) * L ^ 4)) ^ 4

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appKappaFour`. -/
lemma appKappaFour_def (L c₃ : ℝ) :
    appKappaFour L c₃ =
      c₃ * (1 + L⁻¹) ^ (2 / 3 : ℝ) * L ^ (-4 / 3 : ℝ) *
        (Real.log ((1 + L⁻¹) * L ^ 4)) ^ 4 := rfl

/-- When `0 ≤ L` and `0 ≤ c₃`, `0 ≤ appKappaFour L c₃`. -/
theorem appKappaFour_nonneg {L c₃ : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c₃) :
    0 ≤ appKappaFour L c₃ := by
  rw [appKappaFour_def]
  have h1 : 0 ≤ 1 + L⁻¹ := by positivity
  have hpow4 : 0 ≤ (Real.log ((1 + L⁻¹) * L ^ 4)) ^ 4 := by
    rw [show (Real.log ((1 + L⁻¹) * L ^ 4)) ^ 4 =
      ((Real.log ((1 + L⁻¹) * L ^ 4)) ^ 2) ^ 2 by ring]
    exact sq_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg h1 _))
    (Real.rpow_nonneg hL _)) hpow4

/-- Transparent `a = L ^ 4` pigeonhole loss
`η^(4) = (2 * L⁻¹ + κ^(4) + 3 * √ε^(4)) / (1 + L⁻¹ + κ^(4))`. -/
noncomputable def appEtaFour (L c₃ : ℝ) : ℝ :=
  (2 * L⁻¹ + appKappaFour L c₃ + 3 * Real.sqrt (appEpsFour L)) /
    (1 + L⁻¹ + appKappaFour L c₃)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appEtaFour`. -/
lemma appEtaFour_def (L c₃ : ℝ) :
    appEtaFour L c₃ =
      (2 * L⁻¹ + appKappaFour L c₃ + 3 * Real.sqrt (appEpsFour L)) /
        (1 + L⁻¹ + appKappaFour L c₃) := rfl

/-- When `1 + L⁻¹ + appKappaFour L c₃ ≠ 0`, `appEtaFour L c₃` equals
`1 - (1 - L⁻¹ - 3 * √(appEpsFour L)) / (1 + L⁻¹ + appKappaFour L c₃)`. -/
theorem appEtaFour_eq_one_sub {L c₃ : ℝ} (hden : 1 + L⁻¹ + appKappaFour L c₃ ≠ 0) :
    appEtaFour L c₃ =
      1 - (1 - L⁻¹ - 3 * Real.sqrt (appEpsFour L)) / (1 + L⁻¹ + appKappaFour L c₃) := by
  rw [appEtaFour_def]; field_simp [hden]; ring

/-- Transparent `a = L ^ 4` enumeration loss
`C^(4) = η^(4) * L + (1 - η^(4)) * log (L^4) + log 2`. -/
noncomputable def appCFour (L c₃ : ℝ) : ℝ :=
  appEtaFour L c₃ * L + (1 - appEtaFour L c₃) * Real.log (L ^ 4) + Real.log 2

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appCFour`. -/
lemma appCFour_def (L c₃ : ℝ) :
    appCFour L c₃ =
      appEtaFour L c₃ * L + (1 - appEtaFour L c₃) * Real.log (L ^ 4) + Real.log 2 := rfl

/-- Transparent `a = L ^ 4` average-vacancy upper bound `B_4 = (C^(4) + log 2) / L`. -/
noncomputable def appBFour (L c₃ : ℝ) : ℝ :=
  (appCFour L c₃ + Real.log 2) / L

/-- Definitional unfolding of `Papers.arxiv_2609_26133.appBFour`. -/
lemma appBFour_def (L c₃ : ℝ) :
    appBFour L c₃ = (appCFour L c₃ + Real.log 2) / L := rfl

/-- Agreement of `appAStar (trimLog D)` with `trimTargetDeg 3 D`. -/
theorem appAStar_trimLog (D : ℕ) : appAStar (trimLog D) = trimTargetDeg 3 D := by
  rw [appAStar_def, trimTargetDeg_def]

/-- Agreement of `appEpsStar (trimLog D)` with `trimTailEps 3 D`. -/
theorem appEpsStar_trimLog (D : ℕ) : appEpsStar (trimLog D) = trimTailEps 3 D := by
  rw [appEpsStar_def, trimTailEps_def, trimDelta_def, appAStar_trimLog]

/-- Agreement of `appKappaStar (trimLog D) c₃` with `mrKappa 3 c₃ D`. -/
theorem appKappaStar_trimLog (D : ℕ) (c₃ : ℝ) :
    appKappaStar (trimLog D) c₃ = mrKappa 3 c₃ D := by
  rw [appKappaStar_def, mrKappa_def, trimDegThreshold_def, trimDelta_def, appAStar_trimLog]
  have h1 : (2 / 3 : ℝ) = 1 - ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have h2 : (-1 / 3 : ℝ) = -((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h1, h2]

/-- Agreement of `appEtaStar (trimLog D) c₃` with `mrEta 3 c₃ D` when `0 ≤ c₃`. -/
theorem appEtaStar_trimLog (D : ℕ) {c₃ : ℝ} (hc : 0 ≤ c₃) :
    appEtaStar (trimLog D) c₃ = mrEta 3 c₃ D := by
  have hden : 1 + trimDelta D + mrKappa 3 c₃ D ≠ 0 :=
    (zero_lt_one.trans_le (one_le_one_add_trimDelta_add_mrKappa 3 hc D)).ne'
  rw [mrEta_eq_add_div hden, appEtaStar_def, trimDelta_def, appKappaStar_trimLog,
    appEpsStar_trimLog]
  norm_num

end AppendixRateDefs

/-! ### 2. Analytic Regular `a = L ^ 4` Vacancy Bound -/

section RegularAppBFourBound

private lemma three_le_of_two_le_log_cube {d : ℕ} (hL3 : 2 ≤ Real.log (d : ℝ) ^ 3) :
    3 ≤ d := by
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0))
  have h1L : 1 < Real.log (d : ℝ) := by
    by_contra! hle
    linarith [pow_le_pow_left₀ hlog_nn hle 3]
  have hd_pos : 0 < d := by
    by_contra! h0
    have hd0 : d = 0 := by omega
    subst hd0; simp at h1L; linarith
  have hexp : Real.exp 1 < (d : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.exp_pos 1) (by exact_mod_cast hd_pos), Real.log_exp]
    exact h1L
  exact_mod_cast Real.exp_one_gt_two.trans hexp

private lemma trimmed_goodEvent_prob_ge_half {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {d : ℕ} (hreg : ∀ v, H.degree v = d) (hne : H.edges.Nonempty)
    {a δ : ℝ} (hd2 : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδa : 2 ≤ δ * a)
    (pU : unitInterval) (hpU : (pU : ℝ) = a / (d : ℝ)) (hd_le_E : d ≤ #H.edges)
    (hprob : Real.exp (-(δ ^ 2 * a / 2)) + Real.sqrt (Real.exp (-(δ ^ 2 * a / 24))) ≤ 1 / 2) :
    let τ := (1 + δ) * a
    let ε := Real.exp (-(δ ^ 2 * a / 24))
    let bad := fun ω ↦ Finset.univ.filter fun v ↦ τ < (sampledDegree H v ω : ℝ)
    let trimG := fun ω : ↥H.edges → Bool ↦
      ({ edges := (sampledEdges H ω).filter fun e ↦ Disjoint e (bad ω)
         edge_card := fun e he ↦
           H.edge_card e (sampledEdges_subset_edges H ω (Finset.mem_filter.mp he).1) } :
        UniformHypergraph 3 V)
    let delCount := fun ω ↦ #(sampledEdges H ω) - #(trimG ω).edges
    let good := {ω | (1 - δ) * ((pU : ℝ) * (#H.edges : ℝ)) ≤ (#(sampledEdges H ω) : ℝ) ∧
      (delCount ω : ℝ) ≤ (pU : ℝ) * 3 * (#H.edges : ℝ) * Real.sqrt ε}
    1 / 2 ≤ (sampleMeasure H pU).real good := by
  classical
  intro τ ε bad trimG delCount good
  set P : Measure (↥H.edges → Bool) := sampleMeasure H pU
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ha_pos : 0 < a := by
    by_contra! ha0
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ0.le ha0]
  have hp_pos : 0 < (pU : ℝ) := by rw [hpU]; exact div_pos ha_pos hd_pos
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hG_sub_S : ∀ ω, (trimG ω).edges ⊆ sampledEdges H ω :=
    fun ω _ he ↦ (Finset.mem_filter.mp he).1
  have hdel_le : ∀ ω, (delCount ω : ℝ) ≤
      ∑ v : V, (sampledDegree H v ω : ℝ) *
        (if τ < (sampledDegree H v ω : ℝ) then 1 else 0) := fun ω ↦ by
    have hsub : sampledEdges H ω \ (trimG ω).edges ⊆
        (bad ω).biUnion fun v ↦ H.incEdges v ∩ sampledEdges H ω := fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨heS, heG⟩
      have hnd : ¬ Disjoint e (bad ω) := fun hdisj ↦
        heG (Finset.mem_filter.mpr ⟨heS, hdisj⟩)
      obtain ⟨v, hve, hvB⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_inter.mpr
        ⟨mem_incEdges_iff.mpr ⟨sampledEdges_subset_edges H ω heS, hve⟩, heS⟩⟩
    have hnat : delCount ω ≤ ∑ v ∈ bad ω, sampledDegree H v ω := by
      dsimp only [delCount]
      rw [← Finset.card_sdiff_of_subset (hG_sub_S ω)]
      exact (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans_eq (by simp [sampledDegree_def]))
    refine (Nat.cast_le.mpr hnat : (delCount ω : ℝ) ≤ _).trans_eq ?_
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  let A : Set (↥H.edges → Bool) :=
    {ω | (#(sampledEdges H ω) : ℝ) < (1 - δ) * ((pU : ℝ) * (#H.edges : ℝ))}
  let B : Set (↥H.edges → Bool) :=
    {ω | (pU : ℝ) * 3 * (#H.edges : ℝ) * Real.sqrt ε < (delCount ω : ℝ)}
  have hcompl_eq : goodᶜ = A ∪ B := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, Set.mem_union,
      good, A, B]
  have hA_le : P.real A ≤ Real.exp (-(δ ^ 2 * a / 2)) := by
    have hchern := chernoff_lower_lt (hasLaw_card_sampledEdges H pU) hδ0 hδ1
    rw [show (#H.edges : ℝ) * (pU : ℝ) = (pU : ℝ) * (#H.edges : ℝ) by ring] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    have hEp : a ≤ (pU : ℝ) * (#H.edges : ℝ) := by
      rw [hpU]
      have hle : (d : ℝ) ≤ (#H.edges : ℝ) := by exact_mod_cast hd_le_E
      calc a = (a / (d : ℝ)) * (d : ℝ) := by field_simp [hd_pos.ne']
        _ ≤ (a / (d : ℝ)) * (#H.edges : ℝ) := by gcongr
    nlinarith [sq_nonneg δ]
  have hB_le : P.real B ≤ Real.sqrt ε := by
    set μ' : ℝ := ((d - 1 : ℕ) : ℝ) * (pU : ℝ)
    have hμ'_le : μ' ≤ a := by
      dsimp only [μ']; rw [hpU]
      have hsub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      calc ((d - 1 : ℕ) : ℝ) * (a / (d : ℝ))
          ≤ (d : ℝ) * (a / (d : ℝ)) := by gcongr
        _ = a := mul_div_cancel₀ _ hd_pos.ne'
    have hμ'_ge : a / 2 ≤ μ' := by
      dsimp only [μ']; rw [hpU, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have h2d : (d : ℝ) ≤ 2 * ((d : ℝ) - 1) := by
        have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      calc a / 2 = a * (d : ℝ) / (2 * (d : ℝ)) := by field_simp [hd_pos.ne']
        _ ≤ a * (2 * ((d : ℝ) - 1)) / (2 * (d : ℝ)) := by gcongr
        _ = ((d : ℝ) - 1) * (a / (d : ℝ)) := by field_simp [hd_pos.ne']
    have htail : Bin(d - 1, pU).real {y : ℕ | τ < 1 + (y : ℝ)} ≤ ε := by
      have hthresh : (1 + δ / 2) * μ' ≤ τ - 1 := by
        have h1 := mul_le_mul_of_nonneg_left hμ'_le (by linarith : 0 ≤ 1 + δ / 2)
        dsimp only [τ]; linarith
      have hsub : {y : ℕ | τ < 1 + (y : ℝ)} ⊆ {y : ℕ | (1 + δ / 2) * μ' < (y : ℝ)} :=
        fun y hy ↦ by simp only [Set.mem_ofPred_eq] at hy ⊢; linarith
      have hchern := chernoff_upper_gt (HasLaw.id (μ := Bin(d - 1, pU)))
        (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1)
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hchern.trans ?_)
      refine Real.exp_le_exp.mpr ?_
      change -((δ / 2) ^ 2 * μ' / 3) ≤ -(δ ^ 2 * a / 24)
      nlinarith [sq_nonneg δ]
    have hsum_exp : ∫ ω, (delCount ω : ℝ) ∂P ≤ (pU : ℝ) * 3 * (#H.edges : ℝ) * ε := by
      calc ∫ ω, (delCount ω : ℝ) ∂P
          ≤ ∫ ω, ∑ v : V, (sampledDegree H v ω : ℝ) *
              (if τ < (sampledDegree H v ω : ℝ) then 1 else 0) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hdel_le
        _ = ∑ v : V, ∫ ω, (sampledDegree H v ω : ℝ) *
              (if τ < (sampledDegree H v ω : ℝ) then 1 else 0) ∂P :=
            integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
        _ ≤ ∑ v : V, (H.degree v : ℝ) * (pU : ℝ) *
              Bin(d - 1, pU).real {y : ℕ | τ < 1 + (y : ℝ)} :=
            Finset.sum_le_sum fun v _ ↦
              ProbabilityTheory.integral_mul_indicator_gt_le_of_hasLaw_binomial
                (hreg v).le (by omega : 1 ≤ d) (hasLaw_sampledDegree H v pU) _
        _ ≤ ∑ v : V, (H.degree v : ℝ) * (pU : ℝ) * ε :=
            Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left htail (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)
        _ = (pU : ℝ) * 3 * (#H.edges : ℝ) * ε := by
            have hhand : (∑ v : V, (H.degree v : ℝ)) = (3 : ℝ) * (#H.edges : ℝ) := by
              exact_mod_cast H.sum_degree_eq_mul_card_edges
            rw [← Finset.sum_mul, ← Finset.sum_mul, hhand]; ring
    set c : ℝ := (pU : ℝ) * 3 * (#H.edges : ℝ) * Real.sqrt ε
    have hc_pos : 0 < c := by positivity
    have hmul_le : c * P.real B ≤ c * Real.sqrt ε := by
      calc c * P.real B
          ≤ c * P.real {ω | c ≤ (delCount ω : ℝ)} :=
            mul_le_mul_of_nonneg_left
              (measureReal_mono (fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le)
                (measure_ne_top P _)) hc_pos.le
        _ ≤ ∫ ω, (delCount ω : ℝ) ∂P :=
            mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ Nat.cast_nonneg _)
              Integrable.of_finite c
        _ ≤ (pU : ℝ) * 3 * (#H.edges : ℝ) * ε := hsum_exp
        _ = c * Real.sqrt ε := by
            dsimp only [c]
            rw [mul_assoc ((pU : ℝ) * 3 * (#H.edges : ℝ)), Real.mul_self_sqrt (Real.exp_pos _).le]
    exact le_of_mul_le_mul_left hmul_le hc_pos
  have hgood_meas : MeasurableSet good := by
    rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial
  have hcompl_le : P.real goodᶜ ≤ 1 / 2 := by
    rw [hcompl_eq]
    exact ((measureReal_union_le A B).trans (add_le_add hA_le hB_le)).trans hprob
  linarith [probReal_compl_eq_one_sub (μ := P) hgood_meas]

private lemma card_filter_matchings_ge_of_prob {V : Type*}
    (H : UniformHypergraph 3 V) {pU : unitInterval} (hp0 : 0 < (pU : ℝ)) (hp1 : (pU : ℝ) < 1)
    {s : ℝ}
    (hprob : 1 / 2 ≤ (sampleMeasure H pU).real
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω}) :
    (1 / 2 : ℝ) * (pU : ℝ) ^ (-s) ≤ (matchingCount H : ℝ) := by
  classical
  let toAtt : Finset (Finset V) → Finset ↥H.edges :=
    fun M ↦ H.edges.attach.filter fun e ↦ e.1 ∈ M
  let ℱ : Finset (Finset ↥H.edges) := (matchingsFinset H).image toAtt
  have htoAtt_card : ∀ M ∈ matchingsFinset H, #(toAtt M) = #M := fun M hM ↦ by
    have hME : M ⊆ H.edges := (mem_matchingsFinset_iff.mp hM).1
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun e₁ _ e₂ _ hEq ↦ Subtype.ext hEq) (fun e he ↦ ?_)
    exact ⟨⟨e, hME he⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩, rfl⟩
  have hℱ_sub : ∀ F ∈ ℱ, F ⊆ H.edges.attach := fun F hF ↦ by
    rcases Finset.mem_image.mp hF with ⟨M, _, rfl⟩
    exact Finset.filter_subset _ _
  have hmatch_att_sub :
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} ⊆
        {ω : ↥H.edges → Bool |
          ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ ProbabilityTheory.sampleFinset H.edges.attach ω} := by
    rintro ω ⟨M, hM, hsM, hMsamp⟩
    refine ⟨toAtt M, Finset.mem_image_of_mem toAtt hM, ?_, ?_⟩
    · rwa [htoAtt_card M hM]
    · intro e he
      have heM : e.1 ∈ M := (Finset.mem_filter.mp he).2
      rcases mem_sampledEdges_iff.mp (hMsamp heM) with ⟨_, hω⟩
      exact ProbabilityTheory.mem_sampleFinset.mpr ⟨Finset.mem_attach _ _, hω⟩
  have hprob_att : 1 / 2 ≤ (ProbabilityTheory.bernoulliHomMeasure (↥H.edges) pU).real
      {ω : ↥H.edges → Bool |
        ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ ProbabilityTheory.sampleFinset H.edges.attach ω} := by
    have hmono := measureReal_mono hmatch_att_sub (measure_ne_top (sampleMeasure H pU) _)
    rw [sampleMeasure_def] at hmono hprob
    exact hprob.trans hmono
  have hcount_att := ProbabilityTheory.card_filter_ge_of_prob_exists_subset_bernoulliHomMeasure
    hp0 hp1 hℱ_sub hprob_att
  have hcount_le : #(ℱ.filter fun F ↦ s ≤ (#F : ℝ)) ≤ matchingCount H := by
    rw [matchingCount_def]
    refine Finset.card_le_card_of_injOn (fun F ↦ F.map ⟨Subtype.val, Subtype.val_injective⟩)
      ?_ ?_
    · intro F hF
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hF) with ⟨hFℱ, _⟩
      rcases Finset.mem_image.mp hFℱ with ⟨M, hM, rfl⟩
      have hME : M ⊆ H.edges := (mem_matchingsFinset_iff.mp hM).1
      have hmap : (toAtt M).map ⟨Subtype.val, Subtype.val_injective⟩ = M := by
        ext e
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, toAtt]
        exact ⟨fun ⟨_, he, hEq⟩ ↦ hEq ▸ he, fun he ↦ ⟨⟨e, hME he⟩, he, rfl⟩⟩
      dsimp only
      rw [hmap]
      exact Finset.mem_coe.mpr hM
    · intro F₁ _ F₂ _ hEq
      exact (Finset.mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩).injective hEq
  exact hcount_att.trans (by exact_mod_cast hcount_le)

private lemma avgVacancy_le_appParam_of_bound.{u}
    {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {d : ℕ} (hlin : H.IsLinear) (hreg : ∀ v, H.degree v = d)
    {c₃ : ℝ} (hc : 0 ≤ c₃)
    (hMR : ∀ {n : ℕ} [NeZero n] (G : UniformHypergraph 3 (Fin n)),
      G.IsLinear → 1 ≤ G.maxDegree →
        (G.listChromaticIndex : ℝ) ≤
          (G.maxDegree : ℝ) +
            c₃ * (G.maxDegree : ℝ) ^ (1 - (3 : ℝ)⁻¹) * (Real.log (G.maxDegree : ℝ)) ^ 4)
    {a : ℝ} (hd3 : 3 ≤ d) (had : a < (d : ℝ))
    (hLa : 2 ≤ (Real.log (d : ℝ))⁻¹ * a)
    (hprob : Real.exp (-((Real.log (d : ℝ))⁻¹ ^ 2 * a / 2)) +
      Real.sqrt (Real.exp (-((Real.log (d : ℝ))⁻¹ ^ 2 * a / 24))) ≤ 1 / 2)
    (hpos : (Real.log (d : ℝ))⁻¹ +
      3 * Real.sqrt (Real.exp (-((Real.log (d : ℝ))⁻¹ ^ 2 * a / 24))) < 1) :
    let L := Real.log (d : ℝ)
    let δ := L⁻¹
    let ε := Real.exp (-(δ ^ 2 * a / 24))
    let κ := c₃ * (1 + δ) ^ (2 / 3 : ℝ) * a ^ (-1 / 3 : ℝ) * (Real.log ((1 + δ) * a)) ^ 4
    let η := (2 * δ + κ + 3 * Real.sqrt ε) / (1 + δ + κ)
    avgVacancy H ≤ ((η * L + (1 - η) * Real.log a + Real.log 2) + Real.log 2) / L := by
  classical
  intro L δ ε κ η
  let p : ℝ := a / (d : ℝ)
  let τ : ℝ := (1 + δ) * a
  have h1L : 1 < L := by
    have htr := one_lt_trimLog hd3
    rwa [trimLog_def] at htr
  have hL_pos : 0 < L := zero_lt_one.trans h1L
  have hδ_pos : 0 < δ := inv_pos.mpr hL_pos
  have hδ_lt1 : δ < 1 := inv_lt_one_of_one_lt₀ h1L
  have ha_ge2 : 2 ≤ a := by
    have hmul : 2 * L ≤ a := by
      calc 2 * L = L * 2 := mul_comm 2 L
        _ ≤ L * (L⁻¹ * a) := mul_le_mul_of_nonneg_left hLa hL_pos.le
        _ = a := by rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    linarith
  have ha_pos : 0 < a := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp_pos : 0 < p := div_pos ha_pos hd_pos
  have hp_lt1 : p < 1 := (div_lt_one hd_pos).mpr had
  let pU : unitInterval := ⟨p, hp_pos.le, hp_lt1.le⟩
  have hne : H.edges.Nonempty := by
    let v₀ : V := Classical.arbitrary V
    have hdeg_pos : 0 < H.degree v₀ := by rw [hreg v₀]; omega
    rw [degree_def] at hdeg_pos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hdeg_pos
    exact ⟨e, (mem_incEdges_iff.mp he).1⟩
  have hmax_deg : H.maxDegree = d := le_antisymm
    (H.maxDegree_le_of_forall_degree_le fun v ↦ (hreg v).le)
    ((hreg (Classical.arbitrary V)).symm.trans_le (H.degree_le_maxDegree _))
  have hd_le_E : d ≤ #H.edges := hmax_deg ▸ H.maxDegree_le_card_edges
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hgood_half := trimmed_goodEvent_prob_ge_half H hreg hne (by omega : 2 ≤ d)
    hδ_pos hδ_lt1 hLa pU rfl hd_le_E hprob
  let bad : (↥H.edges → Bool) → Finset V := fun ω ↦
    Finset.univ.filter fun v ↦ τ < (sampledDegree H v ω : ℝ)
  let trimG : (↥H.edges → Bool) → UniformHypergraph 3 V := fun ω ↦
    { edges := (sampledEdges H ω).filter fun e ↦ Disjoint e (bad ω)
      edge_card := fun e he ↦
        H.edge_card e (sampledEdges_subset_edges H ω (Finset.mem_filter.mp he).1) }
  let s : ℝ := (1 - η) * ((#H.edges : ℝ) / (d : ℝ))
  have h1δ_pos : 0 < 1 + δ := by positivity
  have hκ_nn : 0 ≤ κ := by
    have hpow4 : 0 ≤ (Real.log τ) ^ 4 := by
      rw [show (Real.log τ) ^ 4 = ((Real.log τ) ^ 2) ^ 2 by ring]; exact sq_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg h1δ_pos.le _))
      (Real.rpow_nonneg ha_pos.le _)) hpow4
  have hden_pos : 0 < 1 + δ + κ := by linarith
  have h1η_eq : 1 - η = (1 - δ - 3 * Real.sqrt ε) / (1 + δ + κ) := by
    dsimp only [η]; field_simp [hden_pos.ne']; ring
  have hpos_fac : 0 < 1 - δ - 3 * Real.sqrt ε := by linarith
  have hgood_sub :
      {ω : ↥H.edges → Bool |
        (1 - δ) * ((pU : ℝ) * (#H.edges : ℝ)) ≤ (#(sampledEdges H ω) : ℝ) ∧
        ((#(sampledEdges H ω) - #(trimG ω).edges : ℕ) : ℝ) ≤
          (pU : ℝ) * 3 * (#H.edges : ℝ) * Real.sqrt ε} ⊆
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} := by
    rintro ω ⟨hS, hR⟩
    have hG_sub_S : (trimG ω).edges ⊆ sampledEdges H ω := fun _ he ↦ (Finset.mem_filter.mp he).1
    have hG_card : p * (#H.edges : ℝ) * (1 - δ - 3 * Real.sqrt ε) ≤ (#(trimG ω).edges : ℝ) := by
      have hcast : (#(trimG ω).edges : ℝ) =
          (#(sampledEdges H ω) : ℝ) - ((#(sampledEdges H ω) - #(trimG ω).edges : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Finset.card_le_card hG_sub_S)]; ring
      rw [hcast]; change (1 - δ) * (p * (#H.edges : ℝ)) ≤ _ at hS
      change ((#(sampledEdges H ω) - #(trimG ω).edges : ℕ) : ℝ) ≤
        p * 3 * (#H.edges : ℝ) * Real.sqrt ε at hR
      linarith
    have hG_ne : (trimG ω).edges.Nonempty := Finset.card_pos.mp
      (by exact_mod_cast (mul_pos (mul_pos hp_pos hE_pos) hpos_fac).trans_le hG_card)
    have hG_deg : 1 ≤ (trimG ω).maxDegree := one_le_maxDegree hG_ne (by omega)
    have hG_lin : (trimG ω).IsLinear :=
      hlin.subset (hG_sub_S.trans (sampledEdges_subset_edges H ω))
    have hG_max : ((trimG ω).maxDegree : ℝ) ≤ τ := by
      suffices hforall : ∀ v : V, ((trimG ω).degree v : ℝ) ≤ τ by
        rw [maxDegree_def]
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp
          ((Finset.univ.image (trimG ω).degree).max'_mem (Finset.univ_nonempty.image _))
        exact hv ▸ hforall v
      intro v; by_cases hv : v ∈ bad ω
      · have hinc : (trimG ω).incEdges v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
          exact Finset.disjoint_left.mp (Finset.mem_filter.mp heG).2 hve hv
        rw [degree_def, hinc, Finset.card_empty, Nat.cast_zero]; positivity
      · have hsub : (trimG ω).incEdges v ⊆ H.incEdges v ∩ sampledEdges H ω := fun e he ↦ by
          rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
          have heS := (Finset.mem_filter.mp heG).1
          exact Finset.mem_inter.mpr
            ⟨mem_incEdges_iff.mpr ⟨sampledEdges_subset_edges H ω heS, hve⟩, heS⟩
        have hnot_gt : (sampledDegree H v ω : ℝ) ≤ τ := by
          simpa [bad, Finset.mem_filter, not_lt] using hv
        have hdeg_le : (trimG ω).degree v ≤ sampledDegree H v ω := by
          rw [degree_def, sampledDegree_def]; exact Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hdeg_le).trans hnot_gt
    have hτ1 : 1 ≤ τ := by dsimp only [τ]; nlinarith
    have hMR_G : ((trimG ω).listChromaticIndex : ℝ) ≤ molloyReedPsi 3 c₃ τ := by
      let n : ℕ := Fintype.card V; have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
      let φ : V ≃ Fin n := Fintype.equivFin V; let G' := (trimG ω).mapEquiv φ
      have hdeg_eq : G'.maxDegree = (trimG ω).maxDegree :=
        ((trimG ω).isoMapEquiv φ).maxDegree_eq.symm
      have hlci_eq : G'.listChromaticIndex = (trimG ω).listChromaticIndex :=
        listChromaticIndex_mapEquiv φ (trimG ω)
      have hMR_fin := hMR G' (hG_lin.mapEquiv φ) (hdeg_eq ▸ hG_deg)
      rw [hdeg_eq, hlci_eq] at hMR_fin
      exact listChromaticIndex_le_molloyReedPsi_of_le hc hG_deg hG_max hMR_fin
    obtain ⟨M, hMG, hMdisj, hMcard⟩ :=
      exists_isEdgeMatching_card_ge_of_listChromaticIndex_le hG_ne
        (zero_lt_one.trans_le (one_le_molloyReedPsi hc hτ1)) hMR_G
    have hψ_eq : molloyReedPsi 3 c₃ τ = a * (1 + δ + κ) := by
      rw [molloyReedPsi_def, show 1 - ((3 : ℕ) : ℝ)⁻¹ = (2 / 3 : ℝ) by norm_num]
      dsimp only [τ, κ]; rw [Real.mul_rpow h1δ_pos.le ha_pos.le]
      have ha_pow : a * a ^ (-1 / 3 : ℝ) = a ^ (2 / 3 : ℝ) := by
        calc a * a ^ (-1 / 3 : ℝ) = a ^ (1 : ℝ) * a ^ (-1 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (1 + (-1 / 3 : ℝ)) := (Real.rpow_add ha_pos _ _).symm
          _ = a ^ (2 / 3 : ℝ) := by norm_num
      calc (1 + δ) * a +
            c₃ * ((1 + δ) ^ (2 / 3 : ℝ) * a ^ (2 / 3 : ℝ)) * Real.log ((1 + δ) * a) ^ 4
          = a * (1 + δ) +
              c₃ * ((1 + δ) ^ (2 / 3 : ℝ) * (a * a ^ (-1 / 3 : ℝ))) *
                Real.log ((1 + δ) * a) ^ 4 := by rw [ha_pow]; ring
        _ = a * (1 + δ + c₃ * (1 + δ) ^ (2 / 3 : ℝ) * a ^ (-1 / 3 : ℝ) *
              Real.log ((1 + δ) * a) ^ 4) := by ring
    have hs_le : s ≤ (#(trimG ω).edges : ℝ) / molloyReedPsi 3 c₃ τ := by
      rw [hψ_eq]; dsimp only [s]; rw [h1η_eq]
      rw [show (1 - δ - 3 * Real.sqrt ε) / (1 + δ + κ) * ((#H.edges : ℝ) / (d : ℝ)) =
        (p * (#H.edges : ℝ) * (1 - δ - 3 * Real.sqrt ε)) / (a * (1 + δ + κ)) by
        dsimp only [p]; field_simp [hd_pos.ne', ha_pos.ne', hden_pos.ne']]
      exact div_le_div_of_nonneg_right hG_card (mul_pos ha_pos hden_pos).le
    exact ⟨M, mem_matchingsFinset_iff.mpr
      ⟨hMG.trans (hG_sub_S.trans (sampledEdges_subset_edges H ω)), hMdisj⟩,
      hs_le.trans hMcard, hMG.trans hG_sub_S⟩
  have hprob_match : 1 / 2 ≤ (sampleMeasure H pU).real
      {ω | ∃ M ∈ matchingsFinset H, s ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} :=
    hgood_half.trans (measureReal_mono hgood_sub (measure_ne_top _ _))
  have hZ_ge := card_filter_matchings_ge_of_prob H hp_pos hp_lt1 hprob_match
  have hZ_pos : (0 : ℝ) < (1 / 2 : ℝ) * (pU : ℝ) ^ (-s) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hp_pos (-s))
  have hlog_lhs :
      Real.log ((1 / 2 : ℝ) * (pU : ℝ) ^ (-s)) = s * (L - Real.log a) - Real.log 2 := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hp_pos (-s)).ne',
      Real.log_rpow hp_pos, Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one,
      zero_sub]
    change -Real.log 2 + -s * Real.log p = s * (L - Real.log a) - Real.log 2
    rw [show Real.log p = Real.log a - L from Real.log_div ha_pos.ne' hd_pos.ne']; ring
  have hedg_eq : (#H.edges : ℝ) / (d : ℝ) = (Fintype.card V : ℝ) / 3 := by
    have hreg_eq : (3 * #H.edges : ℝ) = (Fintype.card V * d : ℝ) := by
      exact_mod_cast regular_mul_card_edges_eq hreg
    field_simp [hd_pos.ne']; linarith
  have hn3_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) / 3 := by
    rw [← hedg_eq, one_le_div hd_pos]; exact_mod_cast hd_le_E
  have hZ_lower :
      ((Fintype.card V : ℝ) / 3) * (L - (η * L + (1 - η) * Real.log a + Real.log 2)) ≤
        Real.log (matchingCount H : ℝ) := by
    have hs_eq : s = (1 - η) * ((Fintype.card V : ℝ) / 3) := by dsimp only [s]; rw [hedg_eq]
    have hsub : Real.log 2 ≤ ((Fintype.card V : ℝ) / 3) * Real.log 2 := by
      calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
        _ ≤ ((Fintype.card V : ℝ) / 3) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hn3_ge1 (Real.log_nonneg (by norm_num))
    calc ((Fintype.card V : ℝ) / 3) * (L - (η * L + (1 - η) * Real.log a + Real.log 2))
        = s * (L - Real.log a) - ((Fintype.card V : ℝ) / 3) * Real.log 2 := by rw [hs_eq]; ring
      _ ≤ s * (L - Real.log a) - Real.log 2 := by linarith
      _ = Real.log ((1 / 2 : ℝ) * (pU : ℝ) ^ (-s)) := hlog_lhs.symm
      _ ≤ Real.log (matchingCount H : ℝ) := Real.log_le_log hZ_pos hZ_ge
  have hshearer := log_matchingCount_le_shearer H (D := d) (by omega) (by omega)
    fun v ↦ (hreg v).le
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show Real.log (d : ℝ) = L from rfl] at hshearer
  have hcombined : L - (η * L + (1 - η) * Real.log a + Real.log 2) ≤
      Real.binEntropy (avgVacancy H) + (1 - avgVacancy H) * L :=
    le_of_mul_le_mul_left (hZ_lower.trans hshearer)
      (by linarith : (0 : ℝ) < (Fintype.card V : ℝ) / 3)
  have hbin : Real.binEntropy (avgVacancy H) ≤ Real.log 2 := Real.binEntropy_le_log_two
  exact (le_div_iff₀ hL_pos).mpr (by linarith)

/-- **Conditional under standard Lean axioms `a = L^4` regular bound**:
given `c₃ ≥ 0` and any Molloy–Reed list-chromatic-index bound `hMR` at `k = 3`, every finite
nonempty `d`-regular linear `3`-uniform hypergraph `H` in the large-degree `a = L^4` regime
satisfies `avgVacancy H ≤ appBFour (Real.log d) c₃`. -/
theorem avgVacancy_le_appBFour_of_bound.{u} {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {d : ℕ} (hlin : H.IsLinear) (hreg : ∀ v, H.degree v = d)
    {c₃ : ℝ} (hc : 0 ≤ c₃)
    (hMR : ∀ {n : ℕ} [NeZero n] (G : UniformHypergraph 3 (Fin n)),
      G.IsLinear → 1 ≤ G.maxDegree →
        (G.listChromaticIndex : ℝ) ≤
          (G.maxDegree : ℝ) +
            c₃ * (G.maxDegree : ℝ) ^ (1 - (3 : ℝ)⁻¹) * (Real.log (G.maxDegree : ℝ)) ^ 4)
    (hL3 : 2 ≤ Real.log (d : ℝ) ^ 3)
    (hLd : Real.log (d : ℝ) ^ 4 < (d : ℝ))
    (hprob : Real.exp (-(Real.log (d : ℝ) ^ 2 / 2)) +
      Real.sqrt (appEpsFour (Real.log (d : ℝ))) ≤ 1 / 2)
    (hpos : (Real.log (d : ℝ))⁻¹ + 3 * Real.sqrt (appEpsFour (Real.log (d : ℝ))) < 1) :
    avgVacancy H ≤ appBFour (Real.log (d : ℝ)) c₃ := by
  have hd3 : 3 ≤ d := three_le_of_two_le_log_cube hL3
  have hL_pos : 0 < Real.log (d : ℝ) :=
    zero_lt_one.trans (by have h := one_lt_trimLog hd3; rwa [trimLog_def] at h)
  have hLa : 2 ≤ (Real.log (d : ℝ))⁻¹ * Real.log (d : ℝ) ^ 4 := by
    rwa [show (Real.log (d : ℝ))⁻¹ * Real.log (d : ℝ) ^ 4 = Real.log (d : ℝ) ^ 3 by
      field_simp [hL_pos.ne']]
  have hsq : (Real.log (d : ℝ))⁻¹ ^ 2 * Real.log (d : ℝ) ^ 4 = Real.log (d : ℝ) ^ 2 := by
    field_simp [hL_pos.ne']
  have hprob' :
      Real.exp (-((Real.log (d : ℝ))⁻¹ ^ 2 * Real.log (d : ℝ) ^ 4 / 2)) +
        Real.sqrt (Real.exp (-((Real.log (d : ℝ))⁻¹ ^ 2 * Real.log (d : ℝ) ^ 4 / 24))) ≤
      1 / 2 := by
    rwa [hsq, ← appEpsFour_def]
  have hpos' :
      (Real.log (d : ℝ))⁻¹ +
        3 * Real.sqrt (Real.exp (-((Real.log (d : ℝ))⁻¹ ^ 2 * Real.log (d : ℝ) ^ 4 / 24))) <
      1 := by
    rwa [hsq, ← appEpsFour_def]
  have hmain := avgVacancy_le_appParam_of_bound H hlin hreg hc hMR hd3 hLd hLa hprob' hpos'
  have hrpow : (Real.log (d : ℝ) ^ 4) ^ (-1 / 3 : ℝ) = Real.log (d : ℝ) ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (Real.log (d : ℝ)) 4, ← Real.rpow_mul hL_pos.le]; norm_num
  simpa only [appBFour_def, appCFour_def, appEtaFour_def, appKappaFour_def, appEpsFour_def,
    hsq, hrpow] using hmain

/-- All explicit `a = L^4` parameter regime conditions hold for all sufficiently large `d : ℕ`. -/
theorem eventually_appFour_params_valid :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      2 ≤ Real.log (d : ℝ) ^ 3 ∧
      Real.log (d : ℝ) ^ 4 < (d : ℝ) ∧
      Real.exp (-(Real.log (d : ℝ) ^ 2 / 2)) +
        Real.sqrt (appEpsFour (Real.log (d : ℝ))) ≤ 1 / 2 ∧
      (Real.log (d : ℝ))⁻¹ + 3 * Real.sqrt (appEpsFour (Real.log (d : ℝ))) < 1 := by
  have hL_tendsto : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL4_div : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) ^ (4 : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) one_pos).tendsto_div_nhds_zero
    simp only [Real.rpow_one] at h
    exact h.comp tendsto_natCast_atTop_atTop
  have hL_inv : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL_tendsto
  have hL2 : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hL_tendsto
  have hexp1 : Tendsto (fun d : ℕ ↦ Real.exp (-(Real.log (d : ℝ) ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const (by norm_num) hL2))
  have hexp2 : Tendsto (fun d : ℕ ↦ Real.sqrt (appEpsFour (Real.log (d : ℝ)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d : ℕ ↦ appEpsFour (Real.log (d : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const (by norm_num) hL2))).congr
        fun _ ↦ (appEpsFour_def _).symm
    have hc := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at hc
  have hsum1 : Tendsto (fun d : ℕ ↦
      Real.exp (-(Real.log (d : ℝ) ^ 2 / 2)) + Real.sqrt (appEpsFour (Real.log (d : ℝ))))
      atTop (𝓝 0) := by simpa only [add_zero] using hexp1.add hexp2
  have hsum2 : Tendsto (fun d : ℕ ↦
      (Real.log (d : ℝ))⁻¹ + 3 * Real.sqrt (appEpsFour (Real.log (d : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hL_inv.add (tendsto_const_nhds.mul hexp2)
  obtain ⟨d₀, hd₀⟩ :=
    ((eventually_ge_atTop 3).and
      ((hL_tendsto.eventually_ge_atTop 2).and
        ((hL4_div.eventually_lt_const zero_lt_one).and
          ((hsum1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
            (hsum2.eventually_lt_const zero_lt_one))))).exists_forall_of_atTop
  refine ⟨max 3 d₀, le_max_left 3 d₀, fun d hd ↦ ?_⟩
  obtain ⟨hd3, hL2_ge, hdiv, hs1, hs2⟩ := hd₀ d ((le_max_right 3 d₀).trans hd)
  have hL_cube : 2 ≤ Real.log (d : ℝ) ^ 3 :=
    hL2_ge.trans (le_self_pow₀ (by linarith) (by decide))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL4_lt : Real.log (d : ℝ) ^ 4 < (d : ℝ) := by
    rw [show Real.log (d : ℝ) ^ (4 : ℝ) = Real.log (d : ℝ) ^ (4 : ℕ) by simp] at hdiv
    exact (div_lt_one hd_pos).mp hdiv
  exact ⟨hL_cube, hL4_lt, hs1, hs2⟩

/-- **Unconditional `a = L^4` regular bound**: instantiated with
`molloyReed_listChromaticIndex_le 3`, there exists `c₃ ≥ 0` such that every finite nonempty
`d`-regular linear `3`-uniform hypergraph satisfying the explicit `a = L^4` regime bounds obeys
`avgVacancy H ≤ appBFour (Real.log d) c₃`. -/
theorem avgVacancy_le_appBFour.{u} :
    ∃ c₃ : ℝ, 0 ≤ c₃ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
        (H : UniformHypergraph 3 V) {d : ℕ},
        H.IsLinear → (∀ v, H.degree v = d) →
        2 ≤ Real.log (d : ℝ) ^ 3 →
        Real.log (d : ℝ) ^ 4 < (d : ℝ) →
        Real.exp (-(Real.log (d : ℝ) ^ 2 / 2)) +
          Real.sqrt (appEpsFour (Real.log (d : ℝ))) ≤ 1 / 2 →
        (Real.log (d : ℝ))⁻¹ + 3 * Real.sqrt (appEpsFour (Real.log (d : ℝ))) < 1 →
        avgVacancy H ≤ appBFour (Real.log (d : ℝ)) c₃ := by
  obtain ⟨c₃, hc, hMR⟩ := molloyReed_listChromaticIndex_le 3
  exact ⟨c₃, hc, fun {V} _ _ _ H {d} hlin hreg hL3 hLd hprob hpos ↦
    avgVacancy_le_appBFour_of_bound H hlin hreg hc hMR hL3 hLd hprob hpos⟩

/-- **Asymptotic threshold form of the `a = L^4` regular bound**: there exist
`c₃ ≥ 0` and `d₀ ≥ 3` such that for all `d ≥ d₀`, every finite nonempty `d`-regular linear
`3`-uniform hypergraph satisfies `avgVacancy H ≤ appBFour (Real.log d) c₃`. -/
theorem avgVacancy_le_appBFour_eventually.{u} :
    ∃ c₃ : ℝ, 0 ≤ c₃ ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
        (H : UniformHypergraph 3 V) {d : ℕ},
        d₀ ≤ d → H.IsLinear → (∀ v, H.degree v = d) →
        avgVacancy H ≤ appBFour (Real.log (d : ℝ)) c₃ := by
  obtain ⟨c₃, hc, hbound⟩ := avgVacancy_le_appBFour.{u}
  obtain ⟨d₀, hd₀_ge, hd₀⟩ := eventually_appFour_params_valid
  refine ⟨c₃, hc, d₀, hd₀_ge, fun {V} _ _ _ H {d} hd hlin hreg ↦ ?_⟩
  obtain ⟨hL3, hLd, hprob, hpos⟩ := hd₀ d hd
  exact hbound H hlin hreg hL3 hLd hprob hpos

/-- **Joint non-vacuity witness on `affineLineHypergraph`**: for all sufficiently large `d`,
the prime-order affine-line hypergraphs inhabit every hypothesis and conclusion of
`avgVacancy_le_appBFour_eventually` and `avgVacancy_le_appBFour`. -/
theorem exists_affineLineHypergraph_appBFour_witness :
    ∃ c₃ : ℝ, 0 ≤ c₃ ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (m : ℕ) (hq : Nat.Prime (m + 1)) (hkq : 3 ≤ m + 1) (hd : 1 ≤ d) (hdq : d ≤ m + 1),
        let H := affineLineHypergraph 3 d (m + 1) hq (by decide) hkq hd hdq
        H.IsLinear ∧ (∀ v, H.degree v = d) ∧
          avgVacancy H ≤ appBFour (Real.log (d : ℝ)) c₃ := by
  obtain ⟨c₃, hc, d₀, hd₀_ge, hbound⟩ := avgVacancy_le_appBFour_eventually.{0}
  refine ⟨c₃, hc, d₀, hd₀_ge, fun d hd ↦ ?_⟩
  obtain ⟨q, hmax, hq_prime⟩ := Nat.exists_infinite_primes (max 3 d)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_prime.ne_zero
  have hkq : 3 ≤ m + 1 := (le_max_left 3 d).trans hmax
  have hd1 : 1 ≤ d := by omega
  have hdq : d ≤ m + 1 := (le_max_right 3 d).trans hmax
  let H := affineLineHypergraph 3 d (m + 1) hq_prime (by decide) hkq hd1 hdq
  have hlin : H.IsLinear :=
    isLinear_affineLineHypergraph 3 d (m + 1) hq_prime (by decide) hkq hd1 hdq
  have hdeg : ∀ v, H.degree v = d :=
    degree_affineLineHypergraph 3 d (m + 1) hq_prime (by decide) hkq hd1 hdq
  have hne : Nonempty (Fin 3 × ZMod (m + 1)) := ⟨(0, 0)⟩
  exact ⟨m, hq_prime, hkq, hd1, hdq, hlin, hdeg, hbound H hd hlin hdeg⟩

end RegularAppBFourBound

end Papers.arxiv_2609_26133
