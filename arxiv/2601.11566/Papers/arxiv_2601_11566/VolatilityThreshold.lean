module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, Priyank Sinha, "On
   Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth",
   arXiv:2601.11566 (v1), https://arxiv.org/abs/2601.11566. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11566.Defs
public import Papers.arxiv_2601_11566.ProcurementOptimization
public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Papers.arxiv_2601_11566.ModelFormulation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Basic

/-!
# Volatility Threshold and Node Importance (`arXiv:2601.11566`, Sections 3.2–3.3)

This module formalizes Sections 3.2 and 3.3 of Gurkirat Wadhwa and Priyank Sinha, *"On Analyzing
the Conditions for Stability of Opportunistic Supply Chains Under Network Growth"*
(`arXiv:2601.11566v1`):

1. **Section 3.2 — Critical volatility threshold**: `linkUtility`, `linkActivationProb`,
`meanLinkSurvivalFun`,
   `criticalVolatility`, `(0, 1)` bounds (`meanLinkSurvivalFun_mem_Ioo`), continuity and
   monotonicity (`continuousOn_meanLinkSurvivalFun`, `antitoneOn_meanLinkSurvivalFun`), limit
   `exists_tendsto_meanLinkSurvivalFun_atTop`, threshold characterization
   (`volatilityThreshold_spec`, `volatilityThreshold`), and concrete instantiation
   (`exampleVolatilityThreshold`).
2. **Section 3.3 — Node importance**: `influenceIndex`, `networkStabilityMeasure`, continuity and
   conditional monotonicity (`continuous_influenceIndex`, `influenceIndex_mono_expProfit`,
   `influenceIndex_mono_trust`), nonnegativity of optimal procurement profit
   (`procurementObjective_max_nonneg`, `influenceIndex_mono_trust_of_optimalProcurement`),
   statement-discrepancy counterexample (`influenceIndex_not_monotone_trust_of_neg_profit`),
   Assumption **C.1** bridge from `linkActivationProb` and `Real.sigmoid`
   (`hasFDerivAt_linkActivationProb_comp`, `hasFDerivAt_linkActivationProb_sigmoid`),
   directional-derivative criticality (`hasDerivAt_networkStability_perturbation`,
   `eventually_lt_networkStability_perturbation`, `hasDerivAt_influenceIndex_perturbation`,
   `div_deriv_networkStability_influenceIndex_pos`,
   `div_deriv_networkStability_influenceIndex_pos_of_linkActivationProb`), and concrete
   instantiation (`exampleNodeImportance_stability_and_ratio`).

## Source correspondence

Anchored to `output.tex`:
- Section 3.2 (lines 437–575) and Appendix B proof of Theorem 2 (lines 1181–1205).
- Section 3.3 (lines 584–649) and Appendix B proof of Theorem 3 (lines 1207–1230).

## Formalization Notes

- **Theorem 3(1) (`thm:node_importance`, lines 631–634 and 1212)**: Statement discrepancy — the
  monotonicity claim omits the nonnegativity hypothesis `𝔼[π_j^t(i)] ≥ 0` (along with
  `B_{ij}(t) ≥ 0`) implicitly used on line 1212. Under Assumptions **A.2–A.3** and **C.1**,
  `expectedDistributorProfit` can be strictly negative at high supplier spot prices `p_i^t` even
  under exact material-balance flow conservation `q_down 1 = q_up = 1`, causing `influenceIndex`
  to strictly decrease in downstream trust `B_{ij} ∈ (0, 1)`; see
  `influenceIndex_not_monotone_trust_of_neg_profit` and `README.md#formalization-notes`. (By
  contrast, when procurement is chosen optimally on `[0, q_max]`, `procurementObjective_max_nonneg`
  gives `0 ≤ 𝔼[π_j^t(i)]` and `influenceIndex_mono_trust_of_optimalProcurement` recovers trust
  monotonicity.)
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2601_11566

/-! ### Section 3.2: Definitions and Volatility-Dependent Link Survival -/

/-- Additive utility `U_{ij}(σ; G) = Ψ_{ij}(σ; G) + T_{ij}(σ; G) + Z_{ij}(G)` of candidate
link `e = (i, j)` in configuration `G` at volatility `σ`, combining economic, trust, and
structural components. -/
def linkUtility {V : Type*} (Ψ T : ℝ → Finset (V × V) → V × V → ℝ)
    (Z : Finset (V × V) → V × V → ℝ) (σ : ℝ) (G : Finset (V × V)) (e : V × V) : ℝ :=
  Ψ σ G e + T σ G e + Z G e

/-- Definitional equation for `linkUtility`. -/
theorem linkUtility_def {V : Type*} (Ψ T : ℝ → Finset (V × V) → V × V → ℝ)
    (Z : Finset (V × V) → V × V → ℝ) (σ : ℝ) (G : Finset (V × V)) (e : V × V) :
    linkUtility Ψ T Z σ G e = Ψ σ G e + T σ G e + Z G e := by
  rfl

@[simp, grind =]
theorem linkUtility_apply {V : Type*} (Ψ T : ℝ → Finset (V × V) → V × V → ℝ)
    (Z : Finset (V × V) → V × V → ℝ) (σ : ℝ) (G : Finset (V × V)) (e : V × V) :
    linkUtility Ψ T Z σ G e = Ψ σ G e + T σ G e + Z G e := by
  rfl

/-- LOLOG link-activation probability `π_{ij}(σ; G) = F(U_{ij}(σ; G))` applying link-response
function `F` to the additive link utility. -/
def linkActivationProb {V : Type*} (F : ℝ → ℝ) (Ψ T : ℝ → Finset (V × V) → V × V → ℝ)
    (Z : Finset (V × V) → V × V → ℝ) (σ : ℝ) (G : Finset (V × V)) (e : V × V) : ℝ :=
  F (linkUtility Ψ T Z σ G e)

/-- Definitional equation for `linkActivationProb`. -/
theorem linkActivationProb_def {V : Type*} (F : ℝ → ℝ)
    (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (σ : ℝ) (G : Finset (V × V)) (e : V × V) :
    linkActivationProb F Ψ T Z σ G e = F (linkUtility Ψ T Z σ G e) := by
  rfl

@[simp, grind =]
theorem linkActivationProb_apply {V : Type*} (F : ℝ → ℝ)
    (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (σ : ℝ) (G : Finset (V × V)) (e : V × V) :
    linkActivationProb F Ψ T Z σ G e = F (Ψ σ G e + T σ G e + Z G e) := by
  rw [linkActivationProb_def, linkUtility_apply]

/-- Mean link-survival function
`S(σ) = |𝒢|⁻¹ ∑_{G ∈ 𝒢} |N(G)|⁻¹ ∑_{e ∈ N(G)} pi(σ, G, e)` averaging link-activation
probabilities across candidate links `N(G)` and configurations `G ∈ 𝒢`. -/
def meanLinkSurvivalFun {V : Type*} (𝒢 : Finset (Finset (V × V)))
    (N : Finset (V × V) → Finset (V × V)) (pi : ℝ → Finset (V × V) → V × V → ℝ)
    (σ : ℝ) : ℝ :=
  ((𝒢.card : ℝ)⁻¹) * ∑ G ∈ 𝒢, ((N G).card : ℝ)⁻¹ * ∑ e ∈ N G, pi σ G e

/-- Definitional equation for `meanLinkSurvivalFun`. -/
theorem meanLinkSurvivalFun_def {V : Type*} (𝒢 : Finset (Finset (V × V)))
    (N : Finset (V × V) → Finset (V × V)) (pi : ℝ → Finset (V × V) → V × V → ℝ)
    (σ : ℝ) :
    meanLinkSurvivalFun 𝒢 N pi σ =
      ((𝒢.card : ℝ)⁻¹) * ∑ G ∈ 𝒢, ((N G).card : ℝ)⁻¹ * ∑ e ∈ N G, pi σ G e := by
  rfl

@[simp, grind =]
theorem meanLinkSurvivalFun_apply {V : Type*} (𝒢 : Finset (Finset (V × V)))
    (N : Finset (V × V) → Finset (V × V)) (pi : ℝ → Finset (V × V) → V × V → ℝ)
    (σ : ℝ) :
    meanLinkSurvivalFun 𝒢 N pi σ =
      ((𝒢.card : ℝ)⁻¹) * ∑ G ∈ 𝒢, ((N G).card : ℝ)⁻¹ * ∑ e ∈ N G, pi σ G e := by
  rfl

/-- Critical volatility threshold `σ_c := inf {σ ≥ 0 : S(σ) < s_star}` associated with survival
threshold `s_star`. -/
def criticalVolatility (S : ℝ → ℝ) (s_star : ℝ) : ℝ :=
  sInf {σ : ℝ | 0 ≤ σ ∧ S σ < s_star}

/-- Definitional equation for `criticalVolatility`. -/
theorem criticalVolatility_def (S : ℝ → ℝ) (s_star : ℝ) :
    criticalVolatility S s_star = sInf {σ : ℝ | 0 ≤ σ ∧ S σ < s_star} := by
  rfl

@[simp, grind =]
theorem criticalVolatility_apply (S : ℝ → ℝ) (s_star : ℝ) :
    criticalVolatility S s_star = sInf {σ : ℝ | 0 ≤ σ ∧ S σ < s_star} := by
  rfl

/-- When the economic and trust utility terms are continuous on `[0, ∞)`,
`σ ↦ linkUtility Ψ T Z σ G e` is continuous on `[0, ∞)`. -/
theorem continuousOn_linkUtility {V : Type*} (Ψ T : ℝ → Finset (V × V) → V × V → ℝ)
    (Z : Finset (V × V) → V × V → ℝ) (G : Finset (V × V)) (e : V × V)
    (hΨ : ContinuousOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT : ContinuousOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    ContinuousOn (fun σ ↦ linkUtility Ψ T Z σ G e) (Set.Ici 0) := by
  have heq : (fun σ ↦ linkUtility Ψ T Z σ G e) = fun σ ↦ Ψ σ G e + T σ G e + Z G e := by
    ext σ; exact linkUtility_def Ψ T Z σ G e
  rw [heq]; exact (hΨ.add hT).add continuousOn_const

/-- When the economic and trust utility terms are nonincreasing on `[0, ∞)`,
`σ ↦ linkUtility Ψ T Z σ G e` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_linkUtility {V : Type*} (Ψ T : ℝ → Finset (V × V) → V × V → ℝ)
    (Z : Finset (V × V) → V × V → ℝ) (G : Finset (V × V)) (e : V × V)
    (hΨ : AntitoneOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT : AntitoneOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    AntitoneOn (fun σ ↦ linkUtility Ψ T Z σ G e) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hle
  dsimp only; rw [linkUtility_apply, linkUtility_apply]
  linarith [hΨ hσ₁ hσ₂ hle, hT hσ₁ hσ₂ hle]

/-- When the link-response function `F` maps into `(0, 1)`, every LOLOG link-activation
probability lies in `(0, 1)`. -/
theorem linkActivationProb_mem_Ioo {V : Type*} (F : ℝ → ℝ)
    (hF : ∀ u, F u ∈ Set.Ioo (0 : ℝ) 1) (Ψ T : ℝ → Finset (V × V) → V × V → ℝ)
    (Z : Finset (V × V) → V × V → ℝ) (σ : ℝ) (G : Finset (V × V)) (e : V × V) :
    linkActivationProb F Ψ T Z σ G e ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [linkActivationProb_def]; exact hF _

/-- When `F` is continuous and the economic and trust utility terms are continuous on `[0, ∞)`,
`σ ↦ linkActivationProb F Ψ T Z σ G e` is continuous on `[0, ∞)`. -/
theorem continuousOn_linkActivationProb {V : Type*} (F : ℝ → ℝ) (hF : Continuous F)
    (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (G : Finset (V × V)) (e : V × V)
    (hΨ : ContinuousOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT : ContinuousOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    ContinuousOn (fun σ ↦ linkActivationProb F Ψ T Z σ G e) (Set.Ici 0) := by
  have heq :
      (fun σ ↦ linkActivationProb F Ψ T Z σ G e) = F ∘ fun σ ↦ linkUtility Ψ T Z σ G e := by
    ext σ; exact linkActivationProb_def F Ψ T Z σ G e
  rw [heq]; exact hF.comp_continuousOn (continuousOn_linkUtility Ψ T Z G e hΨ hT)

/-- When `F` is strictly increasing and the economic and trust utility terms are nonincreasing on
`[0, ∞)`, `σ ↦ linkActivationProb F Ψ T Z σ G e` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_linkActivationProb {V : Type*} (F : ℝ → ℝ) (hF : StrictMono F)
    (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (G : Finset (V × V)) (e : V × V)
    (hΨ : AntitoneOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT : AntitoneOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    AntitoneOn (fun σ ↦ linkActivationProb F Ψ T Z σ G e) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hle
  dsimp only; rw [linkActivationProb_def, linkActivationProb_def]
  exact hF.monotone (antitoneOn_linkUtility Ψ T Z G e hΨ hT hσ₁ hσ₂ hle)

/-! ### Section 3.2: Theorem 2 (`thm:volatility`) -/

private theorem finset_avg_mem_Ioo {α : Type*} {s : Finset α} {f : α → ℝ}
    (hs : s.Nonempty) (hf : ∀ a ∈ s, f a ∈ Set.Ioo (0 : ℝ) 1) :
    ((s.card : ℝ)⁻¹) * ∑ a ∈ s, f a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rcases hs with ⟨a₀, ha₀⟩
  have hpos : 0 < ∑ a ∈ s, f a := Finset.sum_pos (fun a ha ↦ (hf a ha).1) ⟨a₀, ha₀⟩
  have hlt : ∑ a ∈ s, f a < (s.card : ℝ) := by
    calc ∑ a ∈ s, f a
        < ∑ _a ∈ s, (1 : ℝ) :=
          Finset.sum_lt_sum (fun a ha ↦ (hf a ha).2.le) ⟨a₀, ha₀, (hf a₀ ha₀).2⟩
      _ = (s.card : ℝ) := by simp
  refine ⟨mul_pos (inv_pos.mpr hcard) hpos, ?_⟩
  calc (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a
      < (s.card : ℝ)⁻¹ * (s.card : ℝ) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcard)
    _ = 1 := inv_mul_cancel₀ hcard.ne'

/-- When `F` maps into `(0, 1)` and `𝒢` and every candidate link set `N G` are nonempty,
`meanLinkSurvivalFun` maps every `σ : ℝ` into `(0, 1)`. -/
theorem meanLinkSurvivalFun_mem_Ioo {V : Type*}
    {𝒢 : Finset (Finset (V × V))} {N : Finset (V × V) → Finset (V × V)}
    (F : ℝ → ℝ) (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (σ : ℝ) (hF : ∀ u, F u ∈ Set.Ioo (0 : ℝ) 1) (h𝒢 : 𝒢.Nonempty)
    (hN : ∀ G ∈ 𝒢, (N G).Nonempty) :
    meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z) σ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [meanLinkSurvivalFun_apply]
  exact finset_avg_mem_Ioo h𝒢 fun G hG ↦
    finset_avg_mem_Ioo (hN G hG) fun e _ ↦ linkActivationProb_mem_Ioo F hF Ψ T Z σ G e

/-- Continuity of `meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)` on `[0, ∞)` when `F` is
continuous and each economic and trust component is continuous on `[0, ∞)`. -/
theorem continuousOn_meanLinkSurvivalFun {V : Type*}
    (𝒢 : Finset (Finset (V × V))) (N : Finset (V × V) → Finset (V × V))
    (F : ℝ → ℝ) (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (hF : Continuous F)
    (hΨ : ∀ G ∈ 𝒢, ∀ e ∈ N G, ContinuousOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT : ∀ G ∈ 𝒢, ∀ e ∈ N G, ContinuousOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    ContinuousOn (meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)) (Set.Ici 0) := by
  have heq :
      meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z) =
        fun σ ↦ ((𝒢.card : ℝ)⁻¹) * ∑ G ∈ 𝒢, ((N G).card : ℝ)⁻¹ *
          ∑ e ∈ N G, linkActivationProb F Ψ T Z σ G e := by
    ext σ; exact meanLinkSurvivalFun_def 𝒢 N (linkActivationProb F Ψ T Z) σ
  rw [heq]
  refine continuousOn_const.mul (continuousOn_finsetSum 𝒢 fun G hG ↦ ?_)
  refine continuousOn_const.mul (continuousOn_finsetSum (N G) fun e he ↦ ?_)
  exact continuousOn_linkActivationProb F hF Ψ T Z G e (hΨ G hG e he) (hT G hG e he)

/-- `meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)` is nonincreasing on `[0, ∞)` when `F`
is strictly increasing and each economic and trust component is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_meanLinkSurvivalFun {V : Type*}
    (𝒢 : Finset (Finset (V × V))) (N : Finset (V × V) → Finset (V × V))
    (F : ℝ → ℝ) (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (hF : StrictMono F)
    (hΨ : ∀ G ∈ 𝒢, ∀ e ∈ N G, AntitoneOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT : ∀ G ∈ 𝒢, ∀ e ∈ N G, AntitoneOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    AntitoneOn (meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hle
  rw [meanLinkSurvivalFun_apply, meanLinkSurvivalFun_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G hG ↦ ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ ?_) (by positivity)
  exact antitoneOn_linkActivationProb F hF Ψ T Z G e (hΨ G hG e he) (hT G hG e he)
    hσ₁ hσ₂ hle

/-- Existence of the asymptotic survival limit `S_inf = lim_{σ → ∞} S(σ) ∈ [0, 1]` for a
nonincreasing `(0, 1)`-valued mean link-survival function on `[0, ∞)`. -/
theorem exists_tendsto_meanLinkSurvivalFun_atTop {V : Type*}
    {𝒢 : Finset (Finset (V × V))} {N : Finset (V × V) → Finset (V × V)}
    (F : ℝ → ℝ) (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (hF_range : ∀ u, F u ∈ Set.Ioo (0 : ℝ) 1) (hF_mono : StrictMono F)
    (h𝒢 : 𝒢.Nonempty) (hN : ∀ G ∈ 𝒢, (N G).Nonempty)
    (hΨ : ∀ G ∈ 𝒢, ∀ e ∈ N G, AntitoneOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT : ∀ G ∈ 𝒢, ∀ e ∈ N G, AntitoneOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    ∃ S_inf : ℝ,
      Tendsto (meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)) atTop (𝓝 S_inf) ∧
        S_inf ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ σ ≥ 0, S_inf ≤ meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z) σ := by
  let S := meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)
  have hanti := antitoneOn_meanLinkSurvivalFun 𝒢 N F Ψ T Z hF_mono hΨ hT
  have hbdd : ∀ σ, S σ ∈ Set.Icc (0 : ℝ) 1 :=
    fun σ ↦ Set.Ioo_subset_Icc_self (meanLinkSurvivalFun_mem_Ioo F Ψ T Z σ hF_range h𝒢 hN)
  let img : Set ℝ := S '' Set.Ici 0
  let S_inf : ℝ := sInf img
  have himg_ne : img.Nonempty := ⟨S 0, 0, le_rfl, rfl⟩
  have himg_bdd : BddBelow img := ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact (hbdd σ).1⟩
  have hle_all : ∀ σ ≥ 0, S_inf ≤ S σ := fun σ hσ ↦ csInf_le himg_bdd ⟨σ, hσ, rfl⟩
  have h0 : 0 ≤ S_inf := le_csInf himg_ne (by rintro _ ⟨σ, _, rfl⟩; exact (hbdd σ).1)
  refine ⟨S_inf, ?_, ⟨h0, (hle_all 0 le_rfl).trans (hbdd 0).2⟩, hle_all⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨σ₀, hσ₀, rfl⟩, hy_lt⟩ :=
    exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right S_inf hε)
  refine ⟨σ₀, fun σ hσ ↦ ?_⟩
  have hσ0 : 0 ≤ σ := hσ₀.trans hσ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle_all σ hσ0))]
  linarith [hanti hσ₀ hσ0 hσ]

/-- Critical volatility threshold characterization: for any continuous, nonincreasing
`S : ℝ → ℝ` on `[0, ∞)` with asymptotic limit `S_inf < s_star < S 0`,
`σ_c = criticalVolatility S s_star` satisfies `0 < σ_c`, `s_star ≤ S σ` on `[0, σ_c)`,
`S σ < s_star` for `σ > σ_c`, and `S σ_c = s_star`. -/
theorem volatilityThreshold_spec {S : ℝ → ℝ} {S_inf s_star : ℝ}
    (hcont : ContinuousOn S (Set.Ici 0)) (hanti : AntitoneOn S (Set.Ici 0))
    (hlim : Tendsto S atTop (𝓝 S_inf)) (hinf_lt : S_inf < s_star) (hlt_zero : s_star < S 0) :
    let σ_c := criticalVolatility S s_star
    0 < σ_c ∧ (∀ σ ∈ Set.Ico 0 σ_c, s_star ≤ S σ) ∧ (∀ σ > σ_c, S σ < s_star) ∧
      S σ_c = s_star := by
  set σ_c := criticalVolatility S s_star
  let A : Set ℝ := {σ : ℝ | 0 ≤ σ ∧ S σ < s_star}
  have hne : A.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (isOpen_Iio.mem_nhds hinf_lt))
    exact ⟨max 0 M, le_max_left 0 M, hM (max 0 M) (le_max_right 0 M)⟩
  have hbdd : BddBelow A := ⟨0, fun _ hσ ↦ hσ.1⟩
  have hσc_pos : 0 < σ_c := by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hcont 0 le_rfl) (isOpen_Ioi.mem_nhds hlt_zero))
    refine lt_of_lt_of_le hδ (le_csInf hne fun σ hσ ↦ ?_)
    by_contra hlt; push Not at hlt
    have hmem : σ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici (0 : ℝ) :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]; exact hlt, hσ.1⟩
    exact (lt_asymm hσ.2 (hball hmem)).elim
  have hle_below : ∀ σ ∈ Set.Ico 0 σ_c, s_star ≤ S σ := fun σ hσ ↦ by
    by_contra hlt; push Not at hlt
    exact (not_le_of_gt hσ.2) (csInf_le hbdd ⟨hσ.1, hlt⟩)
  have hlt_above : ∀ σ > σ_c, S σ < s_star := fun σ hσ ↦ by
    obtain ⟨σ₁, hσ₁, hσ₁_lt⟩ := exists_lt_of_csInf_lt hne hσ
    exact (hanti hσ₁.1 (hσ₁.1.trans hσ₁_lt.le) hσ₁_lt.le).trans_lt hσ₁.2
  have heq_at : S σ_c = s_star := by
    have hcont_at : ContinuousAt S σ_c := hcont.continuousAt (Ici_mem_nhds hσc_pos)
    have hge : s_star ≤ S σ_c := by
      by_contra hlt; push Not at hlt
      have h1 : Set.Ioi (0 : ℝ) ∈ 𝓝 σ_c := isOpen_Ioi.mem_nhds hσc_pos
      have h2 : {σ : ℝ | S σ < s_star} ∈ 𝓝 σ_c :=
        hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
      let r : ℝ := max (σ_c / 2) (σ_c - δ / 2)
      have hr_lt : r < σ_c := max_lt (by linarith) (by linarith)
      have hr_ge_sub : σ_c - δ / 2 ≤ r := le_max_right _ _
      have hr_ball : r ∈ Metric.ball σ_c δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      have hr_prop := hball hr_ball
      exact (not_le_of_gt hr_lt) (csInf_le hbdd ⟨hr_prop.1.le, hr_prop.2⟩)
    have hle : S σ_c ≤ s_star := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.mp (hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
      have hcontr : σ_c + δ ≤ σ_c := by
        refine le_csInf hne fun x hx ↦ ?_
        by_contra hx_lt; push Not at hx_lt
        have hx_ge : σ_c ≤ x := csInf_le hbdd hx
        have hx_ball : x ∈ Metric.ball σ_c δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        exact (lt_asymm hx.2 (hball hx_ball)).elim
      linarith
    exact le_antisymm hle hge
  exact ⟨hσc_pos, hle_below, hlt_above, heq_at⟩

/-- Critical volatility threshold for network stability:
`S = meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)` is continuous and nonincreasing on
`[0, ∞)`, converges to an asymptotic limit `S_inf ∈ [0, 1]`, and admits a positive critical
volatility threshold `σ_c = criticalVolatility S s_star` whenever `S_inf < s_star < S 0`. -/
theorem volatilityThreshold {V : Type*}
    (𝒢 : Finset (Finset (V × V))) (N : Finset (V × V) → Finset (V × V))
    (F : ℝ → ℝ) (Ψ T : ℝ → Finset (V × V) → V × V → ℝ) (Z : Finset (V × V) → V × V → ℝ)
    (hF_range : ∀ u, F u ∈ Set.Ioo (0 : ℝ) 1) (hF_cont : Continuous F)
    (hF_mono : StrictMono F) (h𝒢 : 𝒢.Nonempty) (hN : ∀ G ∈ 𝒢, (N G).Nonempty)
    (hΨ_cont : ∀ G ∈ 𝒢, ∀ e ∈ N G, ContinuousOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hΨ_anti : ∀ G ∈ 𝒢, ∀ e ∈ N G, AntitoneOn (fun σ ↦ Ψ σ G e) (Set.Ici 0))
    (hT_cont : ∀ G ∈ 𝒢, ∀ e ∈ N G, ContinuousOn (fun σ ↦ T σ G e) (Set.Ici 0))
    (hT_anti : ∀ G ∈ 𝒢, ∀ e ∈ N G, AntitoneOn (fun σ ↦ T σ G e) (Set.Ici 0)) :
    let S := meanLinkSurvivalFun 𝒢 N (linkActivationProb F Ψ T Z)
    ContinuousOn S (Set.Ici 0) ∧ AntitoneOn S (Set.Ici 0) ∧
      ∃ S_inf : ℝ, Tendsto S atTop (𝓝 S_inf) ∧ S_inf ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ s_star : ℝ, S_inf < s_star → s_star < S 0 →
          let σ_c := criticalVolatility S s_star
          0 < σ_c ∧ (∀ σ ∈ Set.Ico 0 σ_c, s_star ≤ S σ) ∧ (∀ σ > σ_c, S σ < s_star) ∧
            S σ_c = s_star := by
  dsimp only
  have hcont := continuousOn_meanLinkSurvivalFun 𝒢 N F Ψ T Z hF_cont hΨ_cont hT_cont
  have hanti := antitoneOn_meanLinkSurvivalFun 𝒢 N F Ψ T Z hF_mono hΨ_anti hT_anti
  obtain ⟨S_inf, hlim, hS_inf_mem, _⟩ :=
    exists_tendsto_meanLinkSurvivalFun_atTop F Ψ T Z hF_range hF_mono h𝒢 hN hΨ_anti hT_anti
  exact ⟨hcont, hanti, S_inf, hlim, hS_inf_mem,
    fun _ hinf_lt hlt_zero ↦ volatilityThreshold_spec hcont hanti hlim hinf_lt hlt_zero⟩

/-! ### Section 3.2: Concrete Instantiation (`V = Fin 2`, `Real.sigmoid`) -/

/-- Concrete two-agent instantiation of the critical volatility threshold on `V = Fin 2` with
`𝒢 = {{(0, 1)}, {(0, 1), (1, 0)}}`, `N _ = {(0, 1), (1, 0)}`, `F = Real.sigmoid`,
`Ψ σ _ _ = 2 - σ`, `T σ _ _ = 1 - σ`, `Z _ _ = 0`, and survival threshold `1 / 2`. -/
theorem exampleVolatilityThreshold :
    let S := meanLinkSurvivalFun
      ({({(0, 1)} : Finset (Fin 2 × Fin 2)), {(0, 1), (1, 0)}} :
        Finset (Finset (Fin 2 × Fin 2)))
      (fun _ ↦ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)))
      (linkActivationProb Real.sigmoid (fun s _ _ ↦ 2 - s) (fun s _ _ ↦ 1 - s) (fun _ _ ↦ 0))
    (∀ σ, S σ = Real.sigmoid (3 - 2 * σ)) ∧
      ContinuousOn S (Set.Ici 0) ∧ AntitoneOn S (Set.Ici 0) ∧
      Tendsto S atTop (𝓝 0) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < Real.sigmoid 3 ∧
      Real.sigmoid 3 = S 0 ∧ criticalVolatility S (1 / 2) = 3 / 2 ∧ S (3 / 2) = 1 / 2 ∧
      (∀ σ ∈ Set.Ico 0 (3 / 2 : ℝ), 1 / 2 ≤ S σ) ∧ (∀ σ > (3 / 2 : ℝ), S σ < 1 / 2) := by
  dsimp only
  let 𝒢 : Finset (Finset (Fin 2 × Fin 2)) := {{(0, 1)}, {(0, 1), (1, 0)}}
  let N : Finset (Fin 2 × Fin 2) → Finset (Fin 2 × Fin 2) := fun _ ↦ {(0, 1), (1, 0)}
  let Ψ : ℝ → Finset (Fin 2 × Fin 2) → Fin 2 × Fin 2 → ℝ := fun s _ _ ↦ 2 - s
  let T : ℝ → Finset (Fin 2 × Fin 2) → Fin 2 × Fin 2 → ℝ := fun s _ _ ↦ 1 - s
  let S := meanLinkSurvivalFun 𝒢 N (linkActivationProb Real.sigmoid Ψ T (fun _ _ ↦ 0))
  have h𝒢 : 𝒢.Nonempty := ⟨{(0, 1)}, by simp [𝒢]⟩
  have hN : ∀ G ∈ 𝒢, (N G).Nonempty := fun _ _ ↦ ⟨(0, 1), by simp [N]⟩
  have hcont := continuousOn_meanLinkSurvivalFun 𝒢 N Real.sigmoid Ψ T (fun _ _ ↦ 0)
    continuous_sigmoid (fun _ _ _ _ ↦ (continuous_const.sub continuous_id).continuousOn)
    (fun _ _ _ _ ↦ (continuous_const.sub continuous_id).continuousOn)
  have hanti := antitoneOn_meanLinkSurvivalFun 𝒢 N Real.sigmoid Ψ T (fun _ _ ↦ 0)
    Real.sigmoid_strictMono
    (fun _ _ _ _ _ _ _ _ h ↦ by dsimp [Ψ]; linarith)
    (fun _ _ _ _ _ _ _ _ h ↦ by dsimp [T]; linarith)
  have hS_eq : ∀ σ, S σ = Real.sigmoid (3 - 2 * σ) := fun σ ↦ by
    have hinner : ∀ G ∈ 𝒢,
        ((N G).card : ℝ)⁻¹ * ∑ e ∈ N G,
          linkActivationProb Real.sigmoid Ψ T (fun _ _ ↦ 0) σ G e =
          Real.sigmoid (3 - 2 * σ) := fun G hG ↦ by
      have ht : ∀ e ∈ N G,
          linkActivationProb Real.sigmoid Ψ T (fun _ _ ↦ 0) σ G e =
            Real.sigmoid (3 - 2 * σ) :=
        fun _ _ ↦ by rw [linkActivationProb_apply]; dsimp [Ψ, T]; ring_nf
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr (hN G hG).card_pos).ne', one_mul]
    dsimp only [S]
    rw [meanLinkSurvivalFun_apply, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr h𝒢.card_pos).ne', one_mul]
  have hlim : Tendsto S atTop (𝓝 0) := by
    have heq : S = fun σ ↦ Real.sigmoid (3 + -(2 * σ)) := by
      ext σ; rw [hS_eq]; ring_nf
    rw [heq]
    exact Real.tendsto_sigmoid_atBot.comp
      (tendsto_const_nhds.add_atBot
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))))
  have hlog0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
  have hS0 : Real.sigmoid 3 = S 0 := by rw [hS_eq]; ring_nf
  have hlt : (1 / 2 : ℝ) < Real.sigmoid 3 := by
    rw [← hlog0]; exact Real.sigmoid_strictMono (by norm_num)
  have hset : {σ : ℝ | 0 ≤ σ ∧ S σ < 1 / 2} = Set.Ioi (3 / 2 : ℝ) := by
    ext σ; change (0 ≤ σ ∧ S σ < 1 / 2) ↔ 3 / 2 < σ; rw [hS_eq, ← hlog0]
    exact ⟨fun ⟨_, hσ⟩ ↦ by linarith [Real.sigmoid_strictMono.lt_iff_lt.mp hσ],
      fun hσ ↦ ⟨by linarith, Real.sigmoid_strictMono (by linarith)⟩⟩
  have hσc : criticalVolatility S (1 / 2) = 3 / 2 := by
    rw [criticalVolatility_apply, hset, csInf_Ioi]
  have hspec := volatilityThreshold_spec hcont hanti hlim (by norm_num) (hS0 ▸ hlt)
  rw [hσc] at hspec
  exact ⟨hS_eq, hcont, hanti, hlim, by norm_num, hlt, hS0, hσc,
    hspec.2.2.2, hspec.2.1, hspec.2.2.1⟩

/-! ### Section 3.3: Node Importance and Structural Influence (`thm:node_importance`) -/

/-- Trust-weighted expected influence index `I_i(G) = ∑_{(i,j) ∈ E} 𝔼[π_j^t(i)] B_{ij}(t)` of
agent `i` across its outgoing links in network `(V, E)`. -/
def influenceIndex {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (expProfit trust : V × V → ℝ) (i : V) : ℝ :=
  ∑ e ∈ outgoingLinks E i, expProfit e * trust e

/-- Definitional equation for `influenceIndex`. -/
theorem influenceIndex_def {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (expProfit trust : V × V → ℝ) (i : V) :
    influenceIndex E expProfit trust i = ∑ e ∈ outgoingLinks E i, expProfit e * trust e := by
  rfl

@[simp, grind =]
theorem influenceIndex_apply {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (expProfit trust : V × V → ℝ) (i : V) :
    influenceIndex E expProfit trust i = ∑ e ∈ outgoingLinks E i, expProfit e * trust e := by
  rfl

/-- Fixed-network stability measure `S = |E|⁻¹ ∑_{e ∈ E} pi ep tr e` averaging link-retention
probabilities across active links `e ∈ E`. -/
def networkStabilityMeasure {V : Type*} (E : Finset (V × V))
    (pi : (V × V → ℝ) → (V × V → ℝ) → V × V → ℝ) (ep tr : V × V → ℝ) : ℝ :=
  ((E.card : ℝ)⁻¹) * ∑ e ∈ E, pi ep tr e

/-- Definitional equation for `networkStabilityMeasure`. -/
theorem networkStabilityMeasure_def {V : Type*} (E : Finset (V × V))
    (pi : (V × V → ℝ) → (V × V → ℝ) → V × V → ℝ) (ep tr : V × V → ℝ) :
    networkStabilityMeasure E pi ep tr = ((E.card : ℝ)⁻¹) * ∑ e ∈ E, pi ep tr e := by
  rfl

@[simp, grind =]
theorem networkStabilityMeasure_apply {V : Type*} (E : Finset (V × V))
    (pi : (V × V → ℝ) → (V × V → ℝ) → V × V → ℝ) (ep tr : V × V → ℝ) :
    networkStabilityMeasure E pi ep tr = ((E.card : ℝ)⁻¹) * ∑ e ∈ E, pi ep tr e := by
  rfl

/-- Compatibility between `networkStabilityMeasure` on edge set `E` and `meanLinkSurvivalFun`
on `{E}` with candidate link set `E`. -/
theorem networkStabilityMeasure_eq_meanLinkSurvivalFun {V : Type*} (E : Finset (V × V))
    (pi : (V × V → ℝ) → (V × V → ℝ) → V × V → ℝ) (ep tr : V × V → ℝ) (σ : ℝ) :
    networkStabilityMeasure E pi ep tr =
      meanLinkSurvivalFun {E} (fun _ ↦ E) (fun _ _ e ↦ pi ep tr e) σ := by
  rw [networkStabilityMeasure_apply, meanLinkSurvivalFun_apply, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, inv_one, one_mul]

/-- `influenceIndex E · · i` is jointly continuous in expected profit and trust beliefs on
`(V × V → ℝ) × (V × V → ℝ)` equipped with the product topology. -/
theorem continuous_influenceIndex {V : Type*} [DecidableEq V] (E : Finset (V × V)) (i : V) :
    Continuous (fun p : (V × V → ℝ) × (V × V → ℝ) ↦ influenceIndex E p.1 p.2 i) := by
  have heq :
      (fun p : (V × V → ℝ) × (V × V → ℝ) ↦ influenceIndex E p.1 p.2 i) =
        fun p ↦ ∑ e ∈ outgoingLinks E i, p.1 e * p.2 e := by
    ext p; exact influenceIndex_def E p.1 p.2 i
  rw [heq]
  refine continuous_finsetSum (outgoingLinks E i) fun e _ ↦ ?_
  exact ((continuous_apply e).comp continuous_fst).mul ((continuous_apply e).comp continuous_snd)

/-- Monotonicity of `influenceIndex` in expected profit when outgoing trust beliefs are
nonnegative. -/
theorem influenceIndex_mono_expProfit {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (i : V) {trust : V × V → ℝ}
    (htr : ∀ e ∈ outgoingLinks E i, 0 ≤ trust e) :
    Monotone (fun ep ↦ influenceIndex E ep trust i) := fun _ _ hep ↦ by
  dsimp only; rw [influenceIndex_apply, influenceIndex_apply]
  exact Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right (hep e) (htr e he)

/-- Monotonicity of `influenceIndex` in downstream trust when outgoing expected profits are
nonnegative. -/
theorem influenceIndex_mono_trust {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (i : V) {expProfit : V × V → ℝ}
    (hep : ∀ e ∈ outgoingLinks E i, 0 ≤ expProfit e) :
    Monotone (fun tr ↦ influenceIndex E expProfit tr i) := fun _ _ htr ↦ by
  dsimp only; rw [influenceIndex_apply, influenceIndex_apply]
  exact Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (htr e) (hep e he)

/-- Evaluating `procurementObjective` at zero order quantity gives zero expected profit. -/
theorem procurementObjective_zero {V Ω : Type*} [MeasurableSpace Ω] (K_j : Finset V) (B : V → ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ) :
    procurementObjective K_j B P_resale P p_i β_i 0 = 0 := by
  simp [procurementObjective_apply]

/-- When zero procurement is feasible (`0 ≤ q_max`), any maximizer `q_star` of
`procurementObjective` on `[0, q_max]` attains nonnegative expected profit. -/
theorem procurementObjective_max_nonneg {V Ω : Type*} [MeasurableSpace Ω] (K_j : Finset V)
    (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ)
    {q_max q_star : ℝ} (hqmax : 0 ≤ q_max)
    (hmax : IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q_star) :
    0 ≤ procurementObjective K_j B P_resale P p_i β_i q_star := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 q_max := ⟨le_rfl, hqmax⟩
  have hle := isMaxOn_iff.mp hmax 0 h0
  rw [procurementObjective_zero] at hle
  exact hle

/-- When each outgoing link realizes its optimal procurement profit on `[0, q_max e]`
(`0 ≤ q_max e`), `influenceIndex` is monotone in downstream trust. -/
theorem influenceIndex_mono_trust_of_optimalProcurement {V Ω : Type*} [DecidableEq V]
    [MeasurableSpace Ω] (E : Finset (V × V)) (i : V) (K_j : V × V → Finset V)
    (B : V × V → V → ℝ) (P_resale : V × V → V → ℝ → Ω → ℝ) (P : V × V → Measure Ω)
    (p_i q_max q_star : V × V → ℝ) (β_i : V × V → ℝ → ℝ) (expProfit : V × V → ℝ)
    (hqmax : ∀ e ∈ outgoingLinks E i, 0 ≤ q_max e)
    (hmax : ∀ e ∈ outgoingLinks E i,
      IsMaxOn (procurementObjective (K_j e) (B e) (P_resale e) (P e) (p_i e) (β_i e))
        (Set.Icc 0 (q_max e)) (q_star e))
    (hexp : ∀ e ∈ outgoingLinks E i,
      expProfit e =
        procurementObjective (K_j e) (B e) (P_resale e) (P e) (p_i e) (β_i e) (q_star e)) :
    Monotone (fun tr ↦ influenceIndex E expProfit tr i) :=
  influenceIndex_mono_trust E i fun e he ↦ by
    rw [hexp e he]
    exact procurementObjective_max_nonneg (K_j e) (B e) (P_resale e) (P e) (p_i e) (β_i e)
      (hqmax e he) (hmax e he)

/-- The logistic link-activation rule `q ↦ Real.sigmoid (q.1 + q.2)` is Fréchet differentiable
everywhere on `ℝ × ℝ` with equal strictly positive partial derivatives. -/
theorem hasFDerivAt_sigmoid_add (p₀ b₀ : ℝ) :
    let c := Real.sigmoid (p₀ + b₀) * (1 - Real.sigmoid (p₀ + b₀))
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sigmoid (q.1 + q.2))
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₀, b₀) ∧
      0 < c := by
  dsimp only
  let c := Real.sigmoid (p₀ + b₀) * (1 - Real.sigmoid (p₀ + b₀))
  have hc : 0 < c :=
    mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
  refine ⟨?_, hc⟩
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (p₀, b₀) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hcomp := (Real.hasDerivAt_sigmoid (p₀ + b₀)).hasFDerivAt.comp (p₀, b₀) hsum
  have hmap :
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) =
        c • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul, mul_comm]
  rw [← hmap]; exact hcomp

/-- Identification of Section 3.2's `linkActivationProb` with the bivariate response form
`F (ψ p + τ b + z)` under additive utility `Ψ + T + Z`. -/
theorem linkActivationProb_eq_comp {V : Type*} (F ψ τ : ℝ → ℝ) (z p b σ : ℝ)
    (G : Finset (V × V)) (e : V × V) :
    linkActivationProb F (fun _ _ _ ↦ ψ p) (fun _ _ _ ↦ τ b) (fun _ _ ↦ z) σ G e =
      F (ψ p + τ b + z) := by
  rw [linkActivationProb_apply]

/-- Composite **C.1** differentiability and partial-derivative positivity for
`F (ψ q.1 + τ q.2 + z)` (matching `linkActivationProb` on economic, trust, and structural
components). -/
theorem hasFDerivAt_linkActivationProb_comp {F ψ τ : ℝ → ℝ} {z p₀ b₀ f' ψ' τ' : ℝ}
    (hF : HasDerivAt F f' (ψ p₀ + τ b₀ + z)) (hψ : HasDerivAt ψ ψ' p₀)
    (hτ : HasDerivAt τ τ' b₀) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ F (ψ q.1 + τ q.2 + z))
      ((f' * ψ') • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (f' * τ') • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p₀, b₀) ∧
      (0 < f' → 0 < ψ' → 0 < τ' → 0 < f' * ψ' ∧ 0 < f' * τ') := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ ψ q.1)
      (ψ' • ContinuousLinearMap.fst ℝ ℝ ℝ) (p₀, b₀) := by
    refine (hψ.comp_hasFDerivAt (p₀, b₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul]
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ τ q.2)
      (τ' • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₀, b₀) := by
    refine (hτ.comp_hasFDerivAt (p₀, b₀)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul]
  have hu : HasFDerivAt (fun q : ℝ × ℝ ↦ ψ q.1 + τ q.2 + z)
      (ψ' • ContinuousLinearMap.fst ℝ ℝ ℝ + τ' • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₀, b₀) :=
    (h1.add h2).add_const z
  refine ⟨?_, fun hf hψp hτp ↦ ⟨mul_pos hf hψp, mul_pos hf hτp⟩⟩
  refine (hF.comp_hasFDerivAt (p₀, b₀) hu).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul]; ring

/-- Direct `linkActivationProb` form of `hasFDerivAt_linkActivationProb_comp`. -/
theorem hasFDerivAt_linkActivationProb {V : Type*} (F ψ τ : ℝ → ℝ) (z σ : ℝ)
    (G : Finset (V × V)) (e : V × V) {p₀ b₀ f' ψ' τ' : ℝ}
    (hF : HasDerivAt F f' (ψ p₀ + τ b₀ + z)) (hψ : HasDerivAt ψ ψ' p₀)
    (hτ : HasDerivAt τ τ' b₀) :
    HasFDerivAt
      (fun q : ℝ × ℝ ↦
        linkActivationProb F (fun _ _ _ ↦ ψ q.1) (fun _ _ _ ↦ τ q.2) (fun _ _ ↦ z) σ G e)
      ((f' * ψ') • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (f' * τ') • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p₀, b₀) ∧
      (0 < f' → 0 < ψ' → 0 < τ' → 0 < f' * ψ' ∧ 0 < f' * τ') := by
  simpa only [linkActivationProb_eq_comp] using hasFDerivAt_linkActivationProb_comp hF hψ hτ

/-- Logistic specialization of `hasFDerivAt_linkActivationProb_comp`: with `F = Real.sigmoid` and
`0 < ψ'`, `0 < τ'`, `Real.sigmoid (ψ q.1 + τ q.2 + z)` satisfies Assumption **C.1** with strictly
positive partial derivatives `s * (1 - s) * ψ'` and `s * (1 - s) * τ'`. -/
theorem hasFDerivAt_linkActivationProb_sigmoid {ψ τ : ℝ → ℝ} {z p₀ b₀ ψ' τ' : ℝ}
    (hψ : HasDerivAt ψ ψ' p₀) (hτ : HasDerivAt τ τ' b₀) (hψp : 0 < ψ') (hτp : 0 < τ') :
    let s := Real.sigmoid (ψ p₀ + τ b₀ + z)
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sigmoid (ψ q.1 + τ q.2 + z))
      ((s * (1 - s) * ψ') • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (s * (1 - s) * τ') • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p₀, b₀) ∧
      0 < s * (1 - s) * ψ' ∧ 0 < s * (1 - s) * τ' := by
  dsimp only
  let s := Real.sigmoid (ψ p₀ + τ b₀ + z)
  have hs_pos : 0 < s * (1 - s) :=
    mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
  obtain ⟨hfd, hpos⟩ :=
    hasFDerivAt_linkActivationProb_comp (Real.hasDerivAt_sigmoid (ψ p₀ + τ b₀ + z)) hψ hτ
  exact ⟨hfd, hpos hs_pos hψp hτp⟩

/-- Counterexample to unconditional trust-monotonicity of `influenceIndex`: under strictly
decreasing concave linear downstream demand `linearDemandPrice 10 1`, convex constant procurement
cost `effectiveUnitCost 6 0`, downstream belief `1 / 2 ∈ (0, 1)`, exact flow balance
`∑ k ∈ K_j, q_down k = 1 = q_up`, and Fréchet-differentiable logistic link activation
`Real.sigmoid (p + b)` satisfying Assumption **C.1**, spot price `p_i = 6` yields
`expectedDistributorProfit = -3 / 2 < 0`, causing `influenceIndex` to strictly decrease from
`-3 / 8` to `-9 / 8` as `(0, 1)`-valued trust rises from `1 / 4` to `3 / 4`. -/
theorem influenceIndex_not_monotone_trust_of_neg_profit :
    let E : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let K_j : Finset (Fin 2) := {1}
    let B_down : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let P_jk : ℝ → ℝ := linearDemandPrice 10 1
    let E_rev : Fin 2 → ℝ → ℝ := fun _ q ↦ P_jk q * q
    let q_down : Fin 2 → ℝ := fun _ ↦ 1
    let p_i : ℝ := 6
    let β_i : ℝ → ℝ := fun _ ↦ 0
    let q_up : ℝ := 1
    let expProfit : Fin 2 × Fin 2 → ℝ :=
      fun _ ↦ expectedDistributorProfit K_j B_down E_rev q_down p_i β_i q_up
    let tr₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    let tr₂ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 3 / 4
    let pi_link : Fin 2 × Fin 2 → ℝ → ℝ → ℝ := fun _ p b ↦ Real.sigmoid (p + b)
    (∑ k ∈ K_j, q_down k = q_up) ∧
      StrictAnti P_jk ∧ ConcaveOn ℝ Set.univ P_jk ∧ (∀ q, HasDerivAt P_jk (-1) q) ∧
      Monotone (effectiveUnitCost p_i β_i) ∧
      ConvexOn ℝ Set.univ (effectiveUnitCost p_i β_i) ∧
      (∀ q, HasDerivAt (effectiveUnitCost p_i β_i) 0 q) ∧
      (∀ k, B_down k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ e p b, ∃ c : ℝ, 0 < c ∧
        HasFDerivAt (fun q : ℝ × ℝ ↦ pi_link e q.1 q.2)
          (c • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b)) ∧
      (∀ e, expProfit e = -(3 / 2 : ℝ)) ∧
      tr₁ ≤ tr₂ ∧ (∀ e, tr₁ e ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ e, tr₂ e ∈ Set.Ioo (0 : ℝ) 1) ∧
      influenceIndex E expProfit tr₁ 0 = -(3 / 8 : ℝ) ∧
      influenceIndex E expProfit tr₂ 0 = -(9 / 8 : ℝ) ∧
      influenceIndex E expProfit tr₂ 0 < influenceIndex E expProfit tr₁ 0 ∧
      ¬ MonotoneOn (fun tr : Fin 2 × Fin 2 → ℝ ↦ influenceIndex E expProfit tr 0)
          {tr | ∀ e, tr e ∈ Set.Ioo (0 : ℝ) 1} ∧
      ¬ Monotone (fun tr : Fin 2 × Fin 2 → ℝ ↦ influenceIndex E expProfit tr 0) := by
  dsimp only
  let E : Finset (Fin 2 × Fin 2) := {(0, 1)}
  let K_j : Finset (Fin 2) := {1}
  let B_down : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let P_jk : ℝ → ℝ := linearDemandPrice 10 1
  let E_rev : Fin 2 → ℝ → ℝ := fun _ q ↦ P_jk q * q
  let q_down : Fin 2 → ℝ := fun _ ↦ 1
  let p_i : ℝ := 6
  let β_i : ℝ → ℝ := fun _ ↦ 0
  let q_up : ℝ := 1
  let expProfit : Fin 2 × Fin 2 → ℝ :=
    fun _ ↦ expectedDistributorProfit K_j B_down E_rev q_down p_i β_i q_up
  let tr₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
  let tr₂ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 3 / 4
  have hflow : ∑ k ∈ K_j, q_down k = q_up := by simp [K_j, q_down, q_up]
  have hP_anti : StrictAnti P_jk := fun _ _ hxy ↦ by
    simp only [P_jk, linearDemandPrice_apply]; linarith
  have hP_conc : ConcaveOn ℝ Set.univ P_jk := by
    refine ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ ?_⟩
    simp only [P_jk, linearDemandPrice_apply, smul_eq_mul]
    linarith
  have hP_deriv : ∀ q, HasDerivAt P_jk (-1) q := fun q ↦ by
    have heq : P_jk = fun x ↦ 10 - x := funext fun x ↦ by simp [P_jk, linearDemandPrice_apply]
    rw [heq]
    exact (hasDerivAt_id q).const_sub 10
  have hc_eq : effectiveUnitCost p_i β_i = fun _ ↦ (6 : ℝ) :=
    funext fun _ ↦ by simp [effectiveUnitCost_apply, p_i, β_i]
  have hc_mono : Monotone (effectiveUnitCost p_i β_i) := fun _ _ _ ↦ by
    simp [effectiveUnitCost_apply, p_i, β_i]
  have hc_conv : ConvexOn ℝ Set.univ (effectiveUnitCost p_i β_i) := by
    rw [hc_eq]
    refine ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]; linarith
  have hc_deriv : ∀ q, HasDerivAt (effectiveUnitCost p_i β_i) 0 q := fun q ↦ by
    rw [hc_eq]; exact hasDerivAt_const q 6
  have hexp : ∀ e, expProfit e = -(3 / 2 : ℝ) := fun _ ↦ by
    simp only [expProfit, expectedDistributorProfit_apply, K_j, B_down, E_rev, P_jk,
      linearDemandPrice_apply, q_down, p_i, β_i, q_up, Finset.sum_singleton]
    norm_num
  have hout : outgoingLinks E 0 = {(0, 1)} := by
    rw [outgoingLinks_def, Finset.filter_singleton]; simp
  have hI1 : influenceIndex E expProfit tr₁ 0 = -(3 / 8 : ℝ) := by
    rw [influenceIndex_apply, hout, Finset.sum_singleton, hexp (0, 1)]; norm_num [tr₁]
  have hI2 : influenceIndex E expProfit tr₂ 0 = -(9 / 8 : ℝ) := by
    rw [influenceIndex_apply, hout, Finset.sum_singleton, hexp (0, 1)]; norm_num [tr₂]
  have hlt : influenceIndex E expProfit tr₂ 0 < influenceIndex E expProfit tr₁ 0 := by
    linarith
  have htr1 : ∀ e, tr₁ e ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by simp [tr₁]; norm_num
  have htr2 : ∀ e, tr₂ e ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by simp [tr₂]; norm_num
  have htr_le : tr₁ ≤ tr₂ := fun _ ↦ by simp [tr₁, tr₂]; norm_num
  refine ⟨hflow, hP_anti, hP_conc, hP_deriv, hc_mono, hc_conv, hc_deriv,
    fun _ ↦ by norm_num,
    fun _ p b ↦ ⟨_, (hasFDerivAt_sigmoid_add p b).2, (hasFDerivAt_sigmoid_add p b).1⟩,
    hexp, htr_le, htr1, htr2, hI1, hI2, hlt,
    fun hmono ↦ (not_le_of_gt hlt) (hmono htr1 htr2 htr_le),
    fun hmono ↦ (not_le_of_gt hlt) (hmono htr_le)⟩

/-! ### Section 3.3: Structural Criticality and Directional Derivatives (Assumption C.1) -/

/-- When each outgoing link-retention probability has strictly positive partial derivatives with
respect to expected profit and trust, any componentwise nonnegative, nonzero perturbation
`(Δ_ep, Δ_tr)` supported on `outgoingLinks E i` yields a strictly positive directional derivative
of `networkStabilityMeasure` at `t = 0`. -/
theorem hasDerivAt_networkStability_perturbation {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (i : V) (pi_link : V × V → ℝ → ℝ → ℝ)
    (ep₀ tr₀ Δ_ep Δ_tr dπ_dp dπ_db : V × V → ℝ)
    (hderiv : ∀ e ∈ outgoingLinks E i,
      HasFDerivAt (fun p : ℝ × ℝ ↦ pi_link e p.1 p.2)
        (dπ_dp e • ContinuousLinearMap.fst ℝ ℝ ℝ +
          dπ_db e • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ep₀ e, tr₀ e))
    (hC1 : ∀ e ∈ outgoingLinks E i, 0 < dπ_dp e ∧ 0 < dπ_db e)
    (hnonneg : ∀ e ∈ outgoingLinks E i, 0 ≤ Δ_ep e ∧ 0 ≤ Δ_tr e)
    (hsupp : ∀ e ∈ E, e ∉ outgoingLinks E i → Δ_ep e = 0 ∧ Δ_tr e = 0)
    (hnontriv : ∃ e₀ ∈ outgoingLinks E i, 0 < Δ_ep e₀ ∨ 0 < Δ_tr e₀) :
    let S_deriv := ((E.card : ℝ)⁻¹) *
      ∑ e ∈ outgoingLinks E i, (dπ_dp e * Δ_ep e + dπ_db e * Δ_tr e)
    HasDerivAt
      (fun t : ℝ ↦
        networkStabilityMeasure E (fun ep tr e ↦ pi_link e (ep e) (tr e))
          (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr))
      S_deriv 0 ∧ 0 < S_deriv := by
  dsimp only
  have hd :
      HasDerivAt
        (fun t : ℝ ↦
          networkStabilityMeasure E (fun ep tr e ↦ pi_link e (ep e) (tr e))
            (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr))
        (((E.card : ℝ)⁻¹) *
          ∑ e ∈ outgoingLinks E i, (dπ_dp e * Δ_ep e + dπ_db e * Δ_tr e))
        0 := by
    have heq :
        (fun t : ℝ ↦
          networkStabilityMeasure E (fun ep tr e ↦ pi_link e (ep e) (tr e))
            (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr)) =
          fun t ↦ ((E.card : ℝ)⁻¹) *
            ∑ e ∈ E, pi_link e (ep₀ e + t * Δ_ep e) (tr₀ e + t * Δ_tr e) := by
      ext t; simp [networkStabilityMeasure_apply]
    rw [heq]
    have hterm : ∀ e ∈ E,
        HasDerivAt (fun t : ℝ ↦ pi_link e (ep₀ e + t * Δ_ep e) (tr₀ e + t * Δ_tr e))
          (if e ∈ outgoingLinks E i then dπ_dp e * Δ_ep e + dπ_db e * Δ_tr e else 0) 0 := by
      intro e heE
      split_ifs with he
      · have harg1 : HasDerivAt (fun t : ℝ ↦ ep₀ e + t * Δ_ep e) (Δ_ep e) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δ_ep e)).const_add (ep₀ e)
        have harg2 : HasDerivAt (fun t : ℝ ↦ tr₀ e + t * Δ_tr e) (Δ_tr e) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δ_tr e)).const_add (tr₀ e)
        have hderiv0 :
            HasFDerivAt (fun p : ℝ × ℝ ↦ pi_link e p.1 p.2)
              (dπ_dp e • ContinuousLinearMap.fst ℝ ℝ ℝ +
                dπ_db e • ContinuousLinearMap.snd ℝ ℝ ℝ)
              (ep₀ e + 0 * Δ_ep e, tr₀ e + 0 * Δ_tr e) := by simpa using hderiv e he
        simpa [Function.comp_def] using
          hderiv0.comp_hasDerivAt (0 : ℝ) (HasDerivAt.prodMk harg1 harg2)
      · rcases hsupp e heE he with ⟨h01, h02⟩
        have hconst :
            (fun t : ℝ ↦ pi_link e (ep₀ e + t * Δ_ep e) (tr₀ e + t * Δ_tr e)) =
              fun _ ↦ pi_link e (ep₀ e) (tr₀ e) := by ext t; simp [h01, h02]
        rw [hconst]; exact hasDerivAt_const 0 _
    have hsum := HasDerivAt.fun_sum hterm
    have hfilter : E.filter (fun e ↦ e ∈ outgoingLinks E i) = outgoingLinks E i := by
      ext e; simp [mem_outgoingLinks_iff]
    rw [← Finset.sum_filter, hfilter] at hsum
    exact hsum.const_mul ((E.card : ℝ)⁻¹)
  refine ⟨hd, ?_⟩
  rcases hnontriv with ⟨e₀, he₀, hpos₀⟩
  have hE_ne : E.Nonempty := ⟨e₀, outgoingLinks_subset E i he₀⟩
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
  have hterm_nonneg : ∀ e ∈ outgoingLinks E i, 0 ≤ dπ_dp e * Δ_ep e + dπ_db e * Δ_tr e :=
    fun e he ↦ add_nonneg (mul_nonneg (hC1 e he).1.le (hnonneg e he).1)
      (mul_nonneg (hC1 e he).2.le (hnonneg e he).2)
  have hterm_pos : 0 < dπ_dp e₀ * Δ_ep e₀ + dπ_db e₀ * Δ_tr e₀ := by
    rcases hpos₀ with hep₀ | htr₀
    · exact add_pos_of_pos_of_nonneg (mul_pos (hC1 e₀ he₀).1 hep₀)
        (mul_nonneg (hC1 e₀ he₀).2.le (hnonneg e₀ he₀).2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hC1 e₀ he₀).1.le (hnonneg e₀ he₀).1)
        (mul_pos (hC1 e₀ he₀).2 htr₀)
  exact mul_pos (inv_pos.mpr hE_pos)
    (lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nonneg he₀))

private theorem tendsto_slope_zero_right {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) :
    Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 g') := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp (hg.hasDerivWithinAt (s := Set.Ioi 0))
  have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
  have hslope : slope g 0 = fun t : ℝ ↦ (g t - g 0) / t :=
    funext fun t ↦ by rw [slope_def_field, sub_zero]
  rwa [hset, hslope] at ht

/-- For sufficiently small `t > 0`, any componentwise nonnegative, nonzero perturbation supported
on `outgoingLinks E i` strictly raises `networkStabilityMeasure` when outgoing link-retention
probabilities have strictly positive partial derivatives. -/
theorem eventually_lt_networkStability_perturbation {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (i : V) (pi_link : V × V → ℝ → ℝ → ℝ)
    (ep₀ tr₀ Δ_ep Δ_tr dπ_dp dπ_db : V × V → ℝ)
    (hderiv : ∀ e ∈ outgoingLinks E i,
      HasFDerivAt (fun p : ℝ × ℝ ↦ pi_link e p.1 p.2)
        (dπ_dp e • ContinuousLinearMap.fst ℝ ℝ ℝ +
          dπ_db e • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ep₀ e, tr₀ e))
    (hC1 : ∀ e ∈ outgoingLinks E i, 0 < dπ_dp e ∧ 0 < dπ_db e)
    (hnonneg : ∀ e ∈ outgoingLinks E i, 0 ≤ Δ_ep e ∧ 0 ≤ Δ_tr e)
    (hsupp : ∀ e ∈ E, e ∉ outgoingLinks E i → Δ_ep e = 0 ∧ Δ_tr e = 0)
    (hnontriv : ∃ e₀ ∈ outgoingLinks E i, 0 < Δ_ep e₀ ∨ 0 < Δ_tr e₀) :
    let S := networkStabilityMeasure E (fun ep tr e ↦ pi_link e (ep e) (tr e))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), S ep₀ tr₀ < S (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) := by
  dsimp only
  obtain ⟨hd, hpos⟩ :=
    hasDerivAt_networkStability_perturbation E i pi_link ep₀ tr₀ Δ_ep Δ_tr dπ_dp dπ_db
      hderiv hC1 hnonneg hsupp hnontriv
  have hpos_slope := (tendsto_slope_zero_right hd).eventually (isOpen_Ioi.mem_nhds hpos)
  filter_upwards [self_mem_nhdsWithin, hpos_slope] with t ht hst
  exact sub_pos.mp (by simpa [ht.ne'] using mul_pos hst ht)

/-- Exact directional derivative of `influenceIndex` at `(ep₀, tr₀)` along `(Δ_ep, Δ_tr)`. -/
theorem hasDerivAt_influenceIndex_perturbation {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (i : V) (ep₀ tr₀ Δ_ep Δ_tr : V × V → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ influenceIndex E (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) i)
      (∑ e ∈ outgoingLinks E i, (Δ_ep e * tr₀ e + ep₀ e * Δ_tr e))
      0 := by
  have heq :
      (fun t : ℝ ↦ influenceIndex E (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) i) =
        fun t ↦ ∑ e ∈ outgoingLinks E i, (ep₀ e + t * Δ_ep e) * (tr₀ e + t * Δ_tr e) := by
    ext t; simp [influenceIndex_apply]
  rw [heq]
  refine HasDerivAt.fun_sum fun e _ ↦ ?_
  have harg1 : HasDerivAt (fun t : ℝ ↦ ep₀ e + t * Δ_ep e) (Δ_ep e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δ_ep e)).const_add (ep₀ e)
  have harg2 : HasDerivAt (fun t : ℝ ↦ tr₀ e + t * Δ_tr e) (Δ_tr e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δ_tr e)).const_add (tr₀ e)
  simpa [zero_mul, add_zero] using HasDerivAt.fun_mul harg1 harg2

/-- Under strictly positive link-retention partial derivatives and nonnegative baseline weights
with at least one positively weighted perturbed coordinate, the marginal ratio
`S_deriv / I_deriv` is strictly positive and equals the right-hand limit of the
stability-to-influence difference quotient as `t → 0+`. -/
theorem div_deriv_networkStability_influenceIndex_pos {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (i : V) (pi_link : V × V → ℝ → ℝ → ℝ)
    (ep₀ tr₀ Δ_ep Δ_tr dπ_dp dπ_db : V × V → ℝ)
    (hderiv : ∀ e ∈ outgoingLinks E i,
      HasFDerivAt (fun p : ℝ × ℝ ↦ pi_link e p.1 p.2)
        (dπ_dp e • ContinuousLinearMap.fst ℝ ℝ ℝ +
          dπ_db e • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ep₀ e, tr₀ e))
    (hC1 : ∀ e ∈ outgoingLinks E i, 0 < dπ_dp e ∧ 0 < dπ_db e)
    (hbase : ∀ e ∈ outgoingLinks E i, 0 ≤ ep₀ e ∧ 0 ≤ tr₀ e)
    (hnonneg : ∀ e ∈ outgoingLinks E i, 0 ≤ Δ_ep e ∧ 0 ≤ Δ_tr e)
    (hsupp : ∀ e ∈ E, e ∉ outgoingLinks E i → Δ_ep e = 0 ∧ Δ_tr e = 0)
    (hw : ∃ e₀ ∈ outgoingLinks E i,
      (0 < tr₀ e₀ ∧ 0 < Δ_ep e₀) ∨ (0 < ep₀ e₀ ∧ 0 < Δ_tr e₀)) :
    let S := networkStabilityMeasure E (fun ep tr e ↦ pi_link e (ep e) (tr e))
    let S_deriv := ((E.card : ℝ)⁻¹) *
      ∑ e ∈ outgoingLinks E i, (dπ_dp e * Δ_ep e + dπ_db e * Δ_tr e)
    let I_deriv := ∑ e ∈ outgoingLinks E i, (Δ_ep e * tr₀ e + ep₀ e * Δ_tr e)
    0 < S_deriv / I_deriv ∧
      Tendsto
        (fun t : ℝ ↦
          (S (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) - S ep₀ tr₀) /
            (influenceIndex E (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) i -
              influenceIndex E ep₀ tr₀ i))
        (𝓝[>] (0 : ℝ)) (𝓝 (S_deriv / I_deriv)) := by
  dsimp only
  have hnontriv : ∃ e₀ ∈ outgoingLinks E i, 0 < Δ_ep e₀ ∨ 0 < Δ_tr e₀ := by
    rcases hw with ⟨e₀, he₀, ⟨_, hdep⟩ | ⟨_, hdtr⟩⟩
    · exact ⟨e₀, he₀, Or.inl hdep⟩
    · exact ⟨e₀, he₀, Or.inr hdtr⟩
  obtain ⟨hS, hS_pos⟩ :=
    hasDerivAt_networkStability_perturbation E i pi_link ep₀ tr₀ Δ_ep Δ_tr dπ_dp dπ_db
      hderiv hC1 hnonneg hsupp hnontriv
  have hI := hasDerivAt_influenceIndex_perturbation E i ep₀ tr₀ Δ_ep Δ_tr
  have hI_pos : 0 < ∑ e ∈ outgoingLinks E i, (Δ_ep e * tr₀ e + ep₀ e * Δ_tr e) := by
    rcases hw with ⟨e₀, he₀, hcase⟩
    have hterm_nonneg : ∀ e ∈ outgoingLinks E i, 0 ≤ Δ_ep e * tr₀ e + ep₀ e * Δ_tr e :=
      fun e he ↦ add_nonneg (mul_nonneg (hnonneg e he).1 (hbase e he).2)
        (mul_nonneg (hbase e he).1 (hnonneg e he).2)
    have hterm_pos : 0 < Δ_ep e₀ * tr₀ e₀ + ep₀ e₀ * Δ_tr e₀ := by
      rcases hcase with ⟨htr, hdep⟩ | ⟨hep, hdtr⟩
      · exact add_pos_of_pos_of_nonneg (mul_pos hdep htr)
          (mul_nonneg (hbase e₀ he₀).1 (hnonneg e₀ he₀).2)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (hnonneg e₀ he₀).1 (hbase e₀ he₀).2)
          (mul_pos hep hdtr)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nonneg he₀)
  refine ⟨div_pos hS_pos hI_pos, ?_⟩
  refine ((tendsto_slope_zero_right hS).div (tendsto_slope_zero_right hI) hI_pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htz : t ≠ 0 := ht.ne'
  simp only [Pi.div_apply, zero_smul, add_zero]
  field_simp

/-- End-to-end Section 3.2 → Section 3.3 **C.1** bridge: applying `linkActivationProb`
(`F(Ψ + T + Z)`) on each outgoing link `e ∈ outgoingLinks E i` with positive response, economic,
and trust derivatives yields a strictly positive directional derivative and marginal ratio
`S_deriv / I_deriv`. -/
theorem div_deriv_networkStability_influenceIndex_pos_of_linkActivationProb
    {V : Type*} [DecidableEq V] (E : Finset (V × V)) (i : V)
    (F : ℝ → ℝ) (ψ τ : V × V → ℝ → ℝ) (z : V × V → ℝ)
    (ep₀ tr₀ Δ_ep Δ_tr f' ψ' τ' : V × V → ℝ)
    (hF : ∀ e ∈ outgoingLinks E i, HasDerivAt F (f' e) (ψ e (ep₀ e) + τ e (tr₀ e) + z e))
    (hψ : ∀ e ∈ outgoingLinks E i, HasDerivAt (ψ e) (ψ' e) (ep₀ e))
    (hτ : ∀ e ∈ outgoingLinks E i, HasDerivAt (τ e) (τ' e) (tr₀ e))
    (hpos : ∀ e ∈ outgoingLinks E i, 0 < f' e ∧ 0 < ψ' e ∧ 0 < τ' e)
    (hbase : ∀ e ∈ outgoingLinks E i, 0 ≤ ep₀ e ∧ 0 ≤ tr₀ e)
    (hnonneg : ∀ e ∈ outgoingLinks E i, 0 ≤ Δ_ep e ∧ 0 ≤ Δ_tr e)
    (hsupp : ∀ e ∈ E, e ∉ outgoingLinks E i → Δ_ep e = 0 ∧ Δ_tr e = 0)
    (hw : ∃ e₀ ∈ outgoingLinks E i,
      (0 < tr₀ e₀ ∧ 0 < Δ_ep e₀) ∨ (0 < ep₀ e₀ ∧ 0 < Δ_tr e₀)) :
    let pi_link : V × V → ℝ → ℝ → ℝ :=
      fun e p b ↦ linkActivationProb F (fun _ _ _ ↦ ψ e p) (fun _ _ _ ↦ τ e b)
        (fun _ _ ↦ z e) 0 E e
    let S := networkStabilityMeasure E (fun ep tr e ↦ pi_link e (ep e) (tr e))
    let S_deriv := ((E.card : ℝ)⁻¹) *
      ∑ e ∈ outgoingLinks E i, ((f' e * ψ' e) * Δ_ep e + (f' e * τ' e) * Δ_tr e)
    let I_deriv := ∑ e ∈ outgoingLinks E i, (Δ_ep e * tr₀ e + ep₀ e * Δ_tr e)
    0 < S_deriv / I_deriv ∧
      Tendsto
        (fun t : ℝ ↦
          (S (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) - S ep₀ tr₀) /
            (influenceIndex E (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) i -
              influenceIndex E ep₀ tr₀ i))
        (𝓝[>] (0 : ℝ)) (𝓝 (S_deriv / I_deriv)) :=
  div_deriv_networkStability_influenceIndex_pos E i
    (fun e p b ↦ linkActivationProb F (fun _ _ _ ↦ ψ e p) (fun _ _ _ ↦ τ e b)
      (fun _ _ ↦ z e) 0 E e)
    ep₀ tr₀ Δ_ep Δ_tr (fun e ↦ f' e * ψ' e) (fun e ↦ f' e * τ' e)
    (fun e he ↦ (hasFDerivAt_linkActivationProb F (ψ e) (τ e) (z e) 0 E e
      (hF e he) (hψ e he) (hτ e he)).1)
    (fun e he ↦
      let ⟨hf, hψp, hτp⟩ := hpos e he
      (hasFDerivAt_linkActivationProb F (ψ e) (τ e) (z e) 0 E e
        (hF e he) (hψ e he) (hτ e he)).2 hf hψp hτp)
    hbase hnonneg hsupp hw

/-! ### Section 3.3: Concrete Instantiation (`V = Fin 2`, `Real.sigmoid`) -/

/-- Concrete two-agent instantiation of structural criticality on `V = Fin 2` with
`E = {(0, 1), (1, 0)}`, `i = 0`, `pi_link _ p b = Real.sigmoid (p + b)`, `(ep₀, tr₀) = (1, 1 / 2)`,
and `(Δ_ep, Δ_tr) = (1_{(0,1)}, 0)`. -/
theorem exampleNodeImportance_stability_and_ratio :
    let E : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    let pi_link : Fin 2 × Fin 2 → ℝ → ℝ → ℝ := fun _ p b ↦ Real.sigmoid (p + b)
    let ep₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let tr₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Δ_ep : Fin 2 × Fin 2 → ℝ := fun e ↦ if e = (0, 1) then 1 else 0
    let Δ_tr : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
    let S := networkStabilityMeasure E (fun ep tr e ↦ pi_link e (ep e) (tr e))
    let c := Real.sigmoid (3 / 2 : ℝ) * (1 - Real.sigmoid (3 / 2 : ℝ))
    let S_deriv := (2 : ℝ)⁻¹ * c
    let I_deriv : ℝ := 1 / 2
    HasDerivAt (fun t : ℝ ↦ S (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr)) S_deriv 0 ∧ 0 < S_deriv ∧
      HasDerivAt (fun t : ℝ ↦ influenceIndex E (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) 0) I_deriv 0 ∧
      0 < I_deriv ∧ 0 < S_deriv / I_deriv ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), S ep₀ tr₀ < S (ep₀ + t • Δ_ep) (tr₀ + t • Δ_tr) := by
  dsimp only
  let E : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
  let pi_link : Fin 2 × Fin 2 → ℝ → ℝ → ℝ := fun _ p b ↦ Real.sigmoid (p + b)
  let ep₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  let tr₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Δ_ep : Fin 2 × Fin 2 → ℝ := fun e ↦ if e = (0, 1) then 1 else 0
  let Δ_tr : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
  let c := Real.sigmoid (3 / 2 : ℝ) * (1 - Real.sigmoid (3 / 2 : ℝ))
  let dπ : Fin 2 × Fin 2 → ℝ := fun _ ↦ c
  have hout : outgoingLinks E 0 = {(0, 1)} := by
    rw [outgoingLinks_def]; ext e
    simp only [E, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
    rintro ⟨rfl | rfl, h1⟩
    · rfl
    · norm_num at h1
  have hEcard : (E.card : ℝ) = 2 := by
    rw [Finset.card_pair (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 0))]; norm_num
  have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have hderiv : ∀ e ∈ outgoingLinks E 0,
      HasFDerivAt (fun p : ℝ × ℝ ↦ pi_link e p.1 p.2)
        (dπ e • ContinuousLinearMap.fst ℝ ℝ ℝ + dπ e • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ep₀ e, tr₀ e) := fun _ _ ↦ by
    have h := (hasFDerivAt_sigmoid_add (1 : ℝ) (1 / 2 : ℝ)).1; rw [h12] at h; exact h
  have hC1 : ∀ e ∈ outgoingLinks E 0, 0 < dπ e ∧ 0 < dπ e := fun _ _ ↦ by
    have hc := (hasFDerivAt_sigmoid_add (1 : ℝ) (1 / 2 : ℝ)).2; rw [h12] at hc; exact ⟨hc, hc⟩
  have hnonneg : ∀ e ∈ outgoingLinks E 0, 0 ≤ Δ_ep e ∧ 0 ≤ Δ_tr e := fun e he ↦ by
    rw [hout, Finset.mem_singleton] at he; subst he; simp [Δ_ep, Δ_tr]
  have hsupp : ∀ e ∈ E, e ∉ outgoingLinks E 0 → Δ_ep e = 0 ∧ Δ_tr e = 0 := fun e _ he ↦ by
    rw [hout, Finset.mem_singleton] at he; simp [Δ_ep, Δ_tr, he]
  have hnontriv : ∃ e₀ ∈ outgoingLinks E 0, 0 < Δ_ep e₀ ∨ 0 < Δ_tr e₀ :=
    ⟨(0, 1), by rw [hout]; exact Finset.mem_singleton_self _, Or.inl (by simp [Δ_ep])⟩
  have hS := hasDerivAt_networkStability_perturbation E 0 pi_link ep₀ tr₀ Δ_ep Δ_tr dπ dπ
    hderiv hC1 hnonneg hsupp hnontriv
  have hev := eventually_lt_networkStability_perturbation E 0 pi_link ep₀ tr₀ Δ_ep Δ_tr dπ dπ
    hderiv hC1 hnonneg hsupp hnontriv
  have hI := hasDerivAt_influenceIndex_perturbation E 0 ep₀ tr₀ Δ_ep Δ_tr
  have hS_eq :
      ((E.card : ℝ)⁻¹) * ∑ e ∈ outgoingLinks E 0, (dπ e * Δ_ep e + dπ e * Δ_tr e) =
        (2 : ℝ)⁻¹ * c := by
    rw [hout, Finset.sum_singleton, hEcard]; simp [dπ, Δ_ep, Δ_tr]
  have hI_eq : ∑ e ∈ outgoingLinks E 0, (Δ_ep e * tr₀ e + ep₀ e * Δ_tr e) = 1 / 2 := by
    rw [hout, Finset.sum_singleton]; simp [Δ_ep, Δ_tr, ep₀, tr₀]
  rw [hS_eq] at hS; rw [hI_eq] at hI
  exact ⟨hS.1, hS.2, hI, by norm_num, div_pos hS.2 (by norm_num), hev⟩

end Papers.arxiv_2601_11566

end
