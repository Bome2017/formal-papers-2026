module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16055.LowerBound
public import Papers.arxiv_2610_16055.POR
public import Papers.arxiv_2610_16055.UpperBound

/-!
# First-Order Asymptotic Robust Optimality of `m`E-RCUSUM

This module formalizes Theorem 5 (`\label{thm:robust-optimality}`, `main.tex:1234–1252`) of
Lubenia and Banerjee, *Robust Quickest Change Detection with Cost-Efficient Experiment Design and
Unknown Post-Change Model* (`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».mercPolicyAt` — `m`E-RCUSUM policy instantiated at threshold
  `A = Real.log γ` for `γ > 1`.
* `Papers.«arxiv-2610.16055».thm_robust_optimality` — Theorem 5 (`\label{thm:robust-optimality}`):
  existence of threshold-independent parameters `(a_1, ..., a_m, N_0, ..., N_{m-1}, μ)` such
  that setting `A = Real.log γ` satisfies all ARLFA and POR constraints for every `γ > 1` and
  matches the universal minimax lower bound `(1 ± ε) * log γ / D(Gbar_{m-1} ‖ F_{m-1})` as
  `γ → ∞`.
* `Papers.«arxiv-2610.16055».thm_robust_optimality_tendsto` — ratio-limit formulation showing that
  the worst-case detection delay of `m`E-RCUSUM and the minimax optimal delay over all admissible
  policies both have ratio `1` to `log γ / D(Gbar_{m-1} ‖ F_{m-1})` and to each other as `γ → ∞`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

section RobustOptimality

/-- The `m`E-RCUSUM policy instantiated at threshold `A = Real.log γ` for `γ > 1`. -/
noncomputable def mercPolicyAt {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
    (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j) (μ : ℝ) (hμ : 0 < μ)
    {γ : ℝ} (hγ : 1 < γ) : Policy m 𝓧 :=
  mercPolicyOfModel M
    { A := Real.log γ, hA := Real.log_pos hγ, a := a, ha := ha, N := N, hN := hN,
      μ := μ, hμ := hμ }

/-- Definitional unfolding of `mercPolicyAt`. -/
theorem mercPolicyAt_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
    (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j) (μ : ℝ) (hμ : 0 < μ)
    {γ : ℝ} (hγ : 1 < γ) :
    mercPolicyAt M a ha N hN μ hμ hγ =
      mercPolicyOfModel M
        { A := Real.log γ, hA := Real.log_pos hγ, a := a, ha := ha, N := N, hN := hN,
          μ := μ, hμ := hμ } := by
  rw [mercPolicyAt]

private lemma isAdmissible_mercPolicyAt_of_por {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (β : Fin m → ℝ)
    (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
    (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j) (μ : ℝ) (hμ : 0 < μ)
    (hpor : ∀ (A : ℝ) (hA : 0 < A) (i : Fin m),
      por M.F (mercPolicyOfModel M
        { A := A, hA := hA, a := a, ha := ha, N := N, hN := hN, μ := μ, hμ := hμ }) i ≤ β i)
    {γ : ℝ} (hγ : 1 < γ) :
    IsAdmissible M.F (ENNReal.ofReal γ) β (mercPolicyAt M a ha N hN μ hμ hγ) := by
  refine (isAdmissible_iff M.F (ENNReal.ofReal γ) β _).mpr ⟨?_, ?_⟩
  · rw [mercPolicyAt_def]
    exact thm_arlfa M a ha N hN μ hμ hγ
  · intro i
    rw [mercPolicyAt_def]
    exact hpor (Real.log γ) (Real.log_pos hγ) i

/-- **First-order asymptotic robust optimality (`\label{thm:robust-optimality}`)**:
for every `β_i > 0` (`i = 1, ..., m`) with `∑ i, β_i < 1`, there exist threshold-independent
parameters `(a, N, μ)` such that setting `A = log γ` satisfies all ARLFA and POR constraints for
every `γ > 1`, and for every `ε > 0`, as `γ → ∞`, both the minimax optimal worst-case delay over
all admissible policies and the worst-case delay of `m`E-RCUSUM lie between
`(1 - ε) * log γ / D(Gbar_{m-1} ‖ F_{m-1})` and `(1 + ε) * log γ / D(Gbar_{m-1} ‖ F_{m-1})`. -/
theorem thm_robust_optimality {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) {β : Fin m → ℝ}
    (hβ_pos : ∀ i : Fin m, 0 < β i) (hβ_sum : ∑ i : Fin m, β i < 1) :
    ∃ (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
      (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j)
      (μ : ℝ) (hμ : 0 < μ),
      (∀ {γ : ℝ} (hγ : 1 < γ),
        IsAdmissible M.F (ENNReal.ofReal γ) β (mercPolicyAt M a ha N hN μ hμ hγ)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ᶠ γ : ℝ in Filter.atTop, ∀ (hγ : 1 < γ),
        let kl := M.klReal ⟨m - 1, by have := M.hm; omega⟩
        let wMRC := ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G (mercPolicyAt M a ha N hN μ hμ hγ)
        let wOpt := ⨅ (ψ : Policy m 𝓧) (_ : IsAdmissible M.F (ENNReal.ofReal γ) β ψ),
          ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ
        ENNReal.ofReal ((1 - ε) * Real.log γ / kl) ≤ wOpt ∧
          wOpt ≤ wMRC ∧
          wMRC ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / kl)) := by
  obtain ⟨a, ha, N, hN, μ, hμ, hpor⟩ := thm_por M hβ_pos hβ_sum
  refine ⟨a, ha, N, hN, μ, hμ, ?_, ?_⟩
  · intro γ hγ
    exact isAdmissible_mercPolicyAt_of_por M β a ha N hN μ hμ hpor hγ
  · intro ε hε
    have harl_ev := thm_lower_bound M β hε
    have hub_ev := Real.tendsto_log_atTop.eventually (thm_upper_bound M a ha N hN μ hμ hε)
    filter_upwards [harl_ev, hub_ev] with γ hlow hub hγ
    have hadm := isAdmissible_mercPolicyAt_of_por M β a ha N hN μ hμ hpor hγ
    refine ⟨le_iInf₂ fun ψ hψ ↦ hlow ψ hψ, iInf₂_le _ hadm, ?_⟩
    rw [mercPolicyAt_def]
    exact hub (Real.log_pos hγ)

private lemma tendsto_ratio_of_bounds {kl : ℝ} (hkl : 0 < kl) {f : Set.Ioi (1 : ℝ) → ℝ≥0∞}
    (hf : ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ γ : Set.Ioi (1 : ℝ) in Filter.comap Subtype.val Filter.atTop,
        ENNReal.ofReal ((1 - ε) * Real.log γ.1 / kl) ≤ f γ ∧
          f γ ≤ ENNReal.ofReal ((1 + ε) * Real.log γ.1 / kl)) :
    Filter.Tendsto
      (fun γ : Set.Ioi (1 : ℝ) ↦ (f γ).toReal / (Real.log γ.1 / kl))
      (Filter.comap Subtype.val Filter.atTop) (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_lt : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_delta : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  filter_upwards [hf hε_pos] with γ hbounds
  rcases hbounds with ⟨hlow, hup⟩
  have hL_pos : 0 < Real.log γ.1 / kl := div_pos (Real.log_pos γ.2) hkl
  have h1m_nn : 0 ≤ (1 - ε) * Real.log γ.1 / kl := by
    rw [mul_div_assoc]; exact mul_nonneg (sub_nonneg.mpr hε_lt.le) hL_pos.le
  have h1p_nn : 0 ≤ (1 + ε) * Real.log γ.1 / kl := by
    rw [mul_div_assoc]; exact mul_nonneg (by linarith) hL_pos.le
  have hf_ne_top : f γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hlow' : (1 - ε) * (Real.log γ.1 / kl) ≤ (f γ).toReal := by
    have h := ENNReal.toReal_mono hf_ne_top hlow
    rw [ENNReal.toReal_ofReal h1m_nn, mul_div_assoc] at h
    exact h
  have hup' : (f γ).toReal ≤ (1 + ε) * (Real.log γ.1 / kl) := by
    have h := ENNReal.toReal_le_of_le_ofReal h1p_nn hup
    rwa [mul_div_assoc] at h
  have hdiv_low : 1 - ε ≤ (f γ).toReal / (Real.log γ.1 / kl) := (le_div_iff₀ hL_pos).mpr hlow'
  have hdiv_up : (f γ).toReal / (Real.log γ.1 / kl) ≤ 1 + ε := (div_le_iff₀ hL_pos).mpr hup'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Ratio-limit corollary of `thm_robust_optimality`: for threshold-independent parameters
`(a, N, μ)` guaranteeing feasibility for all `γ > 1`, the ratios of both the worst-case delay of
`m`E-RCUSUM and the minimax optimal delay to `log γ / D(Gbar_{m-1} ‖ F_{m-1})`, as well as their
mutual ratio, tend to `1` as `γ → ∞`. -/
theorem thm_robust_optimality_tendsto {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) {β : Fin m → ℝ}
    (hβ_pos : ∀ i : Fin m, 0 < β i) (hβ_sum : ∑ i : Fin m, β i < 1) :
    ∃ (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
      (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j)
      (μ : ℝ) (hμ : 0 < μ),
      (∀ {γ : ℝ} (hγ : 1 < γ),
        IsAdmissible M.F (ENNReal.ofReal γ) β (mercPolicyAt M a ha N hN μ hμ hγ)) ∧
      let kl := M.klReal ⟨m - 1, by have := M.hm; omega⟩
      let F := Filter.comap (Subtype.val : Set.Ioi (1 : ℝ) → ℝ) Filter.atTop
      let wMRC := fun γ : Set.Ioi (1 : ℝ) ↦
        ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G (mercPolicyAt M a ha N hN μ hμ γ.2)
      let wOpt := fun γ : Set.Ioi (1 : ℝ) ↦
        ⨅ (ψ : Policy m 𝓧) (_ : IsAdmissible M.F (ENNReal.ofReal γ.1) β ψ),
          ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ
      Filter.Tendsto (fun γ ↦ (wMRC γ).toReal / (Real.log γ.1 / kl)) F (nhds 1) ∧
      Filter.Tendsto (fun γ ↦ (wOpt γ).toReal / (Real.log γ.1 / kl)) F (nhds 1) ∧
      Filter.Tendsto (fun γ ↦ (wMRC γ).toReal / (wOpt γ).toReal) F (nhds 1) := by
  obtain ⟨a, ha, N, hN, μ, hμ, hadm, hasymp⟩ := thm_robust_optimality M hβ_pos hβ_sum
  refine ⟨a, ha, N, hN, μ, hμ, hadm, ?_⟩
  dsimp only
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  have hkl : 0 < M.klReal iTop := M.klReal_pos iTop
  have hmrc_bounds : ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ γ : Set.Ioi (1 : ℝ) in Filter.comap Subtype.val Filter.atTop,
        ENNReal.ofReal ((1 - ε) * Real.log γ.1 / M.klReal iTop) ≤
          (⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G (mercPolicyAt M a ha N hN μ hμ γ.2)) ∧
        (⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G (mercPolicyAt M a ha N hN μ hμ γ.2)) ≤
          ENNReal.ofReal ((1 + ε) * Real.log γ.1 / M.klReal iTop) := by
    intro ε hε
    filter_upwards [(hasymp hε).comap Subtype.val] with γ hγ
    rcases hγ γ.2 with ⟨h1, h2, h3⟩
    exact ⟨h1.trans h2, h3⟩
  have hopt_bounds : ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ γ : Set.Ioi (1 : ℝ) in Filter.comap Subtype.val Filter.atTop,
        ENNReal.ofReal ((1 - ε) * Real.log γ.1 / M.klReal iTop) ≤
          (⨅ (ψ : Policy m 𝓧) (_ : IsAdmissible M.F (ENNReal.ofReal γ.1) β ψ),
            ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ) ∧
        (⨅ (ψ : Policy m 𝓧) (_ : IsAdmissible M.F (ENNReal.ofReal γ.1) β ψ),
            ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ) ≤
          ENNReal.ofReal ((1 + ε) * Real.log γ.1 / M.klReal iTop) := by
    intro ε hε
    filter_upwards [(hasymp hε).comap Subtype.val] with γ hγ
    rcases hγ γ.2 with ⟨h1, h2, h3⟩
    exact ⟨h1, h2.trans h3⟩
  have htMRC := tendsto_ratio_of_bounds hkl hmrc_bounds
  have htOpt := tendsto_ratio_of_bounds hkl hopt_bounds
  refine ⟨htMRC, htOpt, ?_⟩
  have hcongr : ∀ γ : Set.Ioi (1 : ℝ),
      ((⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G (mercPolicyAt M a ha N hN μ hμ γ.2)).toReal /
          (Real.log γ.1 / M.klReal iTop)) /
        ((⨅ (ψ : Policy m 𝓧) (_ : IsAdmissible M.F (ENNReal.ofReal γ.1) β ψ),
            ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ).toReal /
          (Real.log γ.1 / M.klReal iTop)) =
        (⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G (mercPolicyAt M a ha N hN μ hμ γ.2)).toReal /
          (⨅ (ψ : Policy m 𝓧) (_ : IsAdmissible M.F (ENNReal.ofReal γ.1) β ψ),
            ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ).toReal := fun γ ↦
    div_div_div_cancel_right₀ (div_pos (Real.log_pos γ.2) hkl).ne' _ _
  simpa only [div_one] using (htMRC.div htOpt one_ne_zero).congr hcongr

end RobustOptimality

end Papers.arxiv_2610_16055
