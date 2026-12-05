module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23669.Defs

/-!
# Strategically Robust Wardrop Equilibria: Existence and Equivalent Game Duality

This module formalizes Section II-B, Section II-C (Proposition 1), and the four-step appendix
proofs of *Strategically Robust Aggregative Games* (`arXiv:2604.23669v1`):

1. **Strong Wasserstein DRO duality at a Dirac center**: weak duality between the worst-case
   expected cost $\bar{J}^i(x^i, \sigma)$ and the dual augmented objective
   $\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$, strict suboptimality of multipliers
   $\lambda^i > M^i = 2 \max_{x^i \in \mathcal{X}^i, \sigma \in \mathcal{X}_\sigma}
   |J^i(x^i, \sigma)| / \varepsilon^p$, joint continuity and convexity of $\tilde{J}_\varepsilon^i$,
   and strong duality with explicit two-point Dirac primal attainment in
   $\mathcal{B}_\varepsilon(\delta_\sigma)$.
2. **Equivalent finite-dimensional convex aggregative game**: verification that the augmented game
   $\mathcal{G}_\varepsilon$ satisfies `IsConvexAggregativeGame` and the equivalence between pure
   strategically robust Wardrop equilibria of $\mathcal{G}$ and standard pure Wardrop equilibria of
   $\mathcal{G}_\varepsilon$.
3. **Existence of pure strategically robust Wardrop equilibria**: convexity and joint continuity of
   the worst-case cost $\bar{J}^i$, Berge regularity of the strategically robust best-response
   correspondences $r_{\mathrm{sr}}^i$ (Step 1), closed-graph regularity of the composite joint
   best-response correspondence $\Omega : \mathcal{X} \to 2^{\mathcal{X}}$ via continuous
   precomposition with the aggregate map $\sigma$ (Steps 2–3), existence of pure strategically
   robust Wardrop equilibria via Kakutani's fixed-point theorem (Step 4), and extension to
   player-specific robustness levels $\varepsilon^i$ and aggregate sets $\mathcal{X}_\sigma^i$.

## Main declarations

- `AggregativeGame.expectedCost_le_augmentedCost`,
  `AggregativeGame.worstCaseCost_le_augmentedCost`,
  `AggregativeGame.augmentedCost_zero_lt_of_dualBound_lt`: weak DRO duality and the compact dual
  multiplier bound $[0, M^i]$.
- `AggregativeGame.continuous_augmentedCost`, `AggregativeGame.convexOn_augmentedCost`: joint
  continuity and convexity of the augmented cost $\tilde{J}_\varepsilon^i$.
- `AggregativeGame.exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost`,
  `AggregativeGame.worstCaseCost_eq_sInf_augmentedCost_Icc`: strong Wasserstein DRO duality at a
  Dirac center with two-point primal attainment.
- `AggregativeGame.isConvexAggregativeGame_augmentedGame`,
  `isStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame_isWardropEquilibrium`:
  equivalence between pure strategically robust Wardrop equilibria of $\mathcal{G}$ and standard
  pure Wardrop equilibria of $\mathcal{G}_\varepsilon$.
- `AggregativeGame.convexOn_worstCaseCost`, `AggregativeGame.continuousOn_worstCaseCost`: convexity
  and joint continuity of the worst-case expected cost $\bar{J}^i(x^i, \sigma)$.
- `AggregativeGame.nonempty_strategicallyRobustBestResponse`,
  `AggregativeGame.isCompact_strategicallyRobustBestResponse`,
  `AggregativeGame.convex_strategicallyRobustBestResponse`,
  `AggregativeGame.hasClosedGraphOn_strategicallyRobustBestResponse`: Step 1 regularity of player
  $i$'s strategically robust best-response correspondence.
- `AggregativeGame.jointStrategicallyRobustBestResponse`,
  `AggregativeGame.nonempty_jointStrategicallyRobustBestResponse`,
  `AggregativeGame.convex_jointStrategicallyRobustBestResponse`,
  `AggregativeGame.hasClosedGraphOn_jointStrategicallyRobustBestResponse`: Steps 2–3 regularity of
  the joint strategically robust best-response correspondence $\Omega$.
- `AggregativeGame.exists_isStrategicallyRobustWardropEquilibrium`,
  `AggregativeGame.IsHeterogeneousStrategicallyRobustWardropEquilibrium`,
  `AggregativeGame.exists_isHeterogeneousStrategicallyRobustWardropEquilibrium`,
  `AggregativeGame.heterogeneousAugmentedGame`,
  `AggregativeGame.isConvexAggregativeGame_heterogeneousAugmentedGame`,
  `AggregativeGame.isHeterogeneousStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame`:
  Step 4 existence of pure strategically robust Wardrop equilibria and equivalent augmented game
  for uniform and player-specific robustness levels.

## Source correspondence

- `chapters/2_theory.tex`,
  `\label{eq:equivalent_game_general}` (Proposition 1, lines 147–174) and
  `chapters/appendix_proofs.tex`, `\label{prop:equivalent_game_general:proof}` (lines 72–75):
  `expectedCost_le_augmentedCost`, `worstCaseCost_le_augmentedCost`,
  `augmentedCost_zero_lt_of_dualBound_lt`, `continuous_augmentedCost`, `convexOn_augmentedCost`,
  `exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost`,
  `worstCaseCost_eq_sInf_augmentedCost_Icc`, `isConvexAggregativeGame_augmentedGame`,
  `isStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame_isWardropEquilibrium`.
- `chapters/2_theory.tex`, `\label{thm:existence}` (Theorem 1, lines 100–104) and
  `chapters/appendix_proofs.tex` (Steps 1–4, lines 1–71):
  `convexOn_worstCaseCost`, `continuousOn_worstCaseCost`,
  `nonempty_strategicallyRobustBestResponse`, `isCompact_strategicallyRobustBestResponse`,
  `convex_strategicallyRobustBestResponse`, `hasClosedGraphOn_strategicallyRobustBestResponse`,
  `jointStrategicallyRobustBestResponse`, `nonempty_jointStrategicallyRobustBestResponse`,
  `convex_jointStrategicallyRobustBestResponse`,
  `hasClosedGraphOn_jointStrategicallyRobustBestResponse`,
  `exists_isStrategicallyRobustWardropEquilibrium`.
- `chapters/2_theory.tex`, `\paragraph*{Uniform robustness levels}` (lines 92–94):
  `IsHeterogeneousStrategicallyRobustWardropEquilibrium`,
  `exists_isHeterogeneousStrategicallyRobustWardropEquilibrium`,
  `heterogeneousDualBound`, `heterogeneousAugmentedActionSet`, `heterogeneousAugmentedCost`,
  `heterogeneousAugmentedGame`, `isConvexAggregativeGame_heterogeneousAugmentedGame`,
  `isHeterogeneousStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_23669

/-! ### 1. Parametric Supremum / Infimum Continuity and Two-Point Dirac Integration Helpers -/

section Helpers

/-- If $K$ is a nonempty compact subset of $E$ and $F : Y \times E \to \mathbb{R}$ is jointly
continuous, then the parametric supremum $y \mapsto \sup_{s \in K} F(y, s)$ is continuous. -/
private lemma continuous_sSup_compact {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) (hK_ne : K.Nonempty) {F : Y × E → ℝ} (hF : Continuous F) :
    Continuous (fun y : Y ↦ sSup ((fun s : E ↦ F (y, s)) '' K)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  let W : Set (Y × E) := {p : Y × E | |F p - F (y₀, p.2)| < ε / 2}
  have hW_open : IsOpen W :=
    isOpen_lt (continuous_abs.comp (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))))
      continuous_const
  have hW_sub : ({y₀} : Set Y) ×ˢ K ⊆ W := by
    rintro ⟨y, s⟩ ⟨hy, _⟩
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    simp [W, hδ]
  obtain ⟨U, V, hU_open, _, hy₀U, hKV, hUVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW_open hW_sub
  have hU_nhds : U ∈ 𝓝 y₀ := hU_open.mem_nhds (hy₀U (Set.mem_singleton y₀))
  filter_upwards [hU_nhds] with y hy
  have hbdd (y' : Y) : BddAbove ((fun s : E ↦ F (y', s)) '' K) :=
    (hK.image (hF.comp (continuous_const.prodMk continuous_id))).bddAbove
  have hle₁ : sSup ((fun s : E ↦ F (y, s)) '' K) ≤
      sSup ((fun s : E ↦ F (y₀, s)) '' K) + ε / 2 := by
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hmem : (y, s) ∈ W := hUVW ⟨hy, hKV hs⟩
    have habs : F (y, s) - F (y₀, s) ≤ ε / 2 := (abs_lt.mp hmem).2.le
    have hsup : F (y₀, s) ≤ sSup ((fun s' : E ↦ F (y₀, s')) '' K) :=
      le_csSup (hbdd y₀) (Set.mem_image_of_mem _ hs)
    linarith
  have hle₂ : sSup ((fun s : E ↦ F (y₀, s)) '' K) ≤
      sSup ((fun s : E ↦ F (y, s)) '' K) + ε / 2 := by
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hmem : (y, s) ∈ W := hUVW ⟨hy, hKV hs⟩
    have habs : -(ε / 2) ≤ F (y, s) - F (y₀, s) := (abs_lt.mp hmem).1.le
    have hsup : F (y, s) ≤ sSup ((fun s' : E ↦ F (y, s')) '' K) :=
      le_csSup (hbdd y) (Set.mem_image_of_mem _ hs)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- If $K$ is a nonempty compact subset of $E$ and $F : Y \times E \to \mathbb{R}$ is jointly
continuous, then the parametric infimum $y \mapsto \inf_{s \in K} F(y, s)$ is continuous. -/
private lemma continuous_sInf_compact {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) (hK_ne : K.Nonempty) {F : Y × E → ℝ} (hF : Continuous F) :
    Continuous (fun y : Y ↦ sInf ((fun s : E ↦ F (y, s)) '' K)) := by
  have heq : (fun y : Y ↦ sInf ((fun s : E ↦ F (y, s)) '' K)) =
      fun y : Y ↦ -sSup ((fun s : E ↦ -F (y, s)) '' K) := by
    ext y
    have hcont_y : Continuous (fun s : E ↦ F (y, s)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    have hbdd_below : BddBelow ((fun s : E ↦ F (y, s)) '' K) :=
      (hK.image hcont_y).bddBelow
    have hbdd_above : BddAbove ((fun s : E ↦ -F (y, s)) '' K) :=
      (hK.image hcont_y.neg).bddAbove
    refine le_antisymm ?_ ?_
    · rw [le_neg]
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [neg_le_neg_iff]
      exact csInf_le hbdd_below (Set.mem_image_of_mem _ hs)
    · refine le_csInf (hK_ne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [neg_le]
      exact le_csSup hbdd_above (Set.mem_image_of_mem _ hs)
  rw [heq]
  exact (continuous_sSup_compact hK hK_ne hF.neg).neg

/-- Slice continuity in the first argument for a function continuous on a product set. -/
private lemma continuousOn_fst_of_continuousOn_prod {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : Set X} {T : Set Y} {f : X × Y → Z} (hf : ContinuousOn f (S ×ˢ T))
    {y : Y} (hy : y ∈ T) :
    ContinuousOn (fun x : X ↦ f (x, y)) S :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, hy⟩

/-- Swapped-argument continuity for a function continuous on a product set. -/
private lemma continuousOn_swap_of_continuousOn_prod {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : Set X} {T : Set Y} {f : X × Y → Z} (hf : ContinuousOn f (S ×ˢ T)) :
    ContinuousOn (fun p : Y × X ↦ f (p.2, p.1)) (T ×ˢ S) :=
  hf.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- Bochner integral of a continuous function against a two-point Dirac convex combination
$(1 - \theta)\delta_{\sigma_1} + \theta \delta_{\sigma_2}$ for $\theta \in [0, 1]$. -/
private lemma integral_twoPointDirac {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {σ₁ σ₂ : E} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {f : E → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(ENNReal.ofReal (1 - θ) • Measure.dirac σ₁ + ENNReal.ofReal θ • Measure.dirac σ₂) =
      (1 - θ) * f σ₁ + θ * f σ₂ := by
  have hint₁ : Integrable f (Measure.dirac σ₁) :=
    integrable_of_mem_probMeasuresOn isCompact_singleton
      (dirac_mem_probMeasuresOn (Set.mem_singleton σ₁)) hf
  have hint₂ : Integrable f (Measure.dirac σ₂) :=
    integrable_of_mem_probMeasuresOn isCompact_singleton
      (dirac_mem_probMeasuresOn (Set.mem_singleton σ₂)) hf
  have hsmul₁ : Integrable f (ENNReal.ofReal (1 - θ) • Measure.dirac σ₁) :=
    hint₁.smul_measure ENNReal.ofReal_ne_top
  have hsmul₂ : Integrable f (ENNReal.ofReal θ • Measure.dirac σ₂) :=
    hint₂.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hsmul₁ hsmul₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ₁),
    ENNReal.toReal_ofReal hθ₀, smul_eq_mul, smul_eq_mul]

end Helpers

namespace AggregativeGame

variable {N : ℕ} {E : Type*}

/-! ### 2. Strong Wasserstein DRO Duality at a Dirac Center -/

section DRODuality

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weak Wasserstein DRO duality (pointwise in $\mu$)**: for any multiplier $\lambda \ge 0$ and
any distribution $\mu \in \mathcal{B}_\varepsilon(\delta_\sigma)$ ($p \ge 1$, $\varepsilon \ge 0$),
player $i$'s expected cost under $\mu$ is at most the dual augmented objective
$\tilde{J}_\varepsilon^i((x^i, \lambda), \sigma)$. -/
theorem expectedCost_le_augmentedCost [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompact Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    (i : Fin N) (x_i : E) {lam : ℝ} (hlam : 0 ≤ lam) {σ : E}
    {μ : Measure E} (hμ : μ ∈ ambiguitySet Xσ p ε σ) :
    G.expectedCost i x_i μ ≤ G.augmentedCost Xσ p ε i (x_i, lam) σ := by
  obtain ⟨hμ_prob, hint_le⟩ := (mem_ambiguitySet_iff_integral_le hXσ hp hε).mp hμ
  have : IsProbabilityMeasure μ := hμ_prob.1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let g : E → ℝ := fun σ_hat ↦ G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p
  have hg_cont : Continuous g :=
    (hG.continuous_cost_right i x_i).sub
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
        fun _ ↦ Or.inr hp_pos.le))
  have hbdd_g : BddAbove (g '' Xσ) := (hXσ.image hg_cont).bddAbove
  have hdist_cont : Continuous (fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p) :=
    (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hint_cost : Integrable (G.cost i x_i) μ :=
    integrable_of_mem_probMeasuresOn hXσ hμ_prob (hG.continuous_cost_right i x_i)
  have hint_dist : Integrable (fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p) μ :=
    integrable_of_mem_probMeasuresOn hXσ hμ_prob hdist_cont
  have hint_rhs : Integrable (fun σ_hat : E ↦ sSup (g '' Xσ) + lam * ‖σ_hat - σ‖ ^ p) μ :=
    (integrable_const (sSup (g '' Xσ))).add (hint_dist.const_mul lam)
  have hae : ∀ᵐ σ_hat ∂μ, σ_hat ∈ Xσ := ae_iff.mpr hμ_prob.2
  have hbound : ∀ᵐ σ_hat ∂μ, G.cost i x_i σ_hat ≤ sSup (g '' Xσ) + lam * ‖σ_hat - σ‖ ^ p := by
    filter_upwards [hae] with σ_hat hσ_hat
    have hsup : g σ_hat ≤ sSup (g '' Xσ) := le_csSup hbdd_g (Set.mem_image_of_mem g hσ_hat)
    have hrev : ‖σ - σ_hat‖ = ‖σ_hat - σ‖ := norm_sub_rev σ σ_hat
    dsimp only [g] at hsup
    rw [hrev] at hsup
    linarith
  have hmul_le : lam * ∫ σ_hat, ‖σ_hat - σ‖ ^ p ∂μ ≤ lam * (ε ^ p) :=
    mul_le_mul_of_nonneg_left hint_le hlam
  calc G.expectedCost i x_i μ
      ≤ ∫ σ_hat, (sSup (g '' Xσ) + lam * ‖σ_hat - σ‖ ^ p) ∂μ :=
        integral_mono_ae hint_cost hint_rhs hbound
    _ = (∫ _, sSup (g '' Xσ) ∂μ) + ∫ σ_hat, lam * ‖σ_hat - σ‖ ^ p ∂μ :=
        integral_add (integrable_const _) (hint_dist.const_mul lam)
    _ = sSup (g '' Xσ) + lam * ∫ σ_hat, ‖σ_hat - σ‖ ^ p ∂μ := by
        simp [integral_const_mul]
    _ ≤ sSup (g '' Xσ) + lam * (ε ^ p) := by linarith
    _ = G.augmentedCost Xσ p ε i (x_i, lam) σ := rfl

/-- **Weak Wasserstein DRO duality**: for any $\sigma \in \mathcal{X}_\sigma$ and multiplier
$\lambda \ge 0$, the worst-case expected cost $\bar{J}^i(x^i, \sigma)$ is at most
$\tilde{J}_\varepsilon^i((x^i, \lambda), \sigma)$. -/
theorem worstCaseCost_le_augmentedCost [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompact Xσ) {σ : E} (hσ : σ ∈ Xσ)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) (i : Fin N) (x_i : E) {lam : ℝ} (hlam : 0 ≤ lam) :
    G.worstCaseCost Xσ p ε i x_i σ ≤ G.augmentedCost Xσ p ε i (x_i, lam) σ := by
  rw [worstCaseCost_def]
  refine csSup_le ((ambiguitySet_nonempty hσ p ε).image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact G.expectedCost_le_augmentedCost hG hXσ hp hε i x_i hlam hμ

/-- **Strict suboptimality above the dual multiplier bound $M^i$**: for $x^i \in \mathcal{X}^i$,
$\sigma \in \mathcal{X}_\sigma$, $\varepsilon > 0$, and $\lambda > M^i$, the dual objective at
$\lambda$ strictly exceeds its value at $\lambda = 0$. Consequently, any dual minimizer over
$[0, \infty)$ must lie in the compact interval $[0, M^i]$. -/
theorem augmentedCost_zero_lt_of_dualBound_lt (G : AggregativeGame N E)
    (hG : IsConvexAggregativeGame G) {Xσ : Set E} (hXσ : IsCompactAggregateSpace G Xσ)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) (i : Fin N)
    {x_i : E} (hx_i : x_i ∈ G.actionSet i) {σ : E} (hσ : σ ∈ Xσ)
    {lam : ℝ} (hlam : G.dualBound Xσ p ε i < lam) :
    G.augmentedCost Xσ p ε i (x_i, 0) σ < G.augmentedCost Xσ p ε i (x_i, lam) σ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hXσ_ne : Xσ.Nonempty := ⟨σ, hσ⟩
  let C : ℝ := sSup ((fun q : E × E ↦ |G.cost i q.1 q.2|) '' (G.actionSet i ×ˢ Xσ))
  have hcomp_prod : IsCompact (G.actionSet i ×ˢ Xσ) :=
    (hG.actionSet_compact i).prod hXσ.isCompact
  have hbdd_C : BddAbove ((fun q : E × E ↦ |G.cost i q.1 q.2|) '' (G.actionSet i ×ˢ Xσ)) :=
    (hcomp_prod.image (continuous_abs.comp (hG.cost_continuous i))).bddAbove
  have habs_le_C (σ_hat : E) (hσ_hat : σ_hat ∈ Xσ) : |G.cost i x_i σ_hat| ≤ C :=
    le_csSup hbdd_C (Set.mem_image_of_mem _ (Set.mk_mem_prod hx_i hσ_hat))
  have hzero_le_C : G.augmentedCost Xσ p ε i (x_i, 0) σ ≤ C := by
    rw [augmentedCost_def]
    simp only [zero_mul, sub_zero, add_zero]
    refine csSup_le (hXσ_ne.image _) ?_
    rintro _ ⟨σ_hat, hσ_hat, rfl⟩
    exact (le_abs_self _).trans (habs_le_C σ_hat hσ_hat)
  let g_lam : E → ℝ := fun σ_hat ↦ G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p
  have hg_cont : Continuous g_lam :=
    (hG.continuous_cost_right i x_i).sub
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
        fun _ ↦ Or.inr hp_pos.le))
  have hbdd_glam : BddAbove (g_lam '' Xσ) := (hXσ.isCompact.image hg_cont).bddAbove
  have hcost_σ_ge : -C ≤ g_lam σ := by
    have h1 : -C ≤ G.cost i x_i σ := neg_le_of_abs_le (habs_le_C σ hσ)
    have h2 : g_lam σ = G.cost i x_i σ := by
      dsimp only [g_lam]
      rw [sub_self, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero, sub_zero]
    linarith
  have hsup_ge : -C ≤ sSup (g_lam '' Xσ) :=
    hcost_σ_ge.trans (le_csSup hbdd_glam (Set.mem_image_of_mem g_lam hσ))
  have h2C_lt : 2 * C < lam * (ε ^ p) :=
    (div_lt_iff₀ hεp_pos).mp hlam
  rw [augmentedCost_def]
  change G.augmentedCost Xσ p ε i (x_i, 0) σ < sSup (g_lam '' Xσ) + lam * (ε ^ p)
  linarith

/-- Joint continuity of the augmented cost function
$((x^i, \lambda^i), \sigma) \mapsto \tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$. -/
theorem continuous_augmentedCost (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompact Xσ) (hXσ_ne : Xσ.Nonempty) {p : ℝ} (hp : 1 ≤ p)
    (ε : ℝ) (i : Fin N) :
    Continuous (fun q : (E × ℝ) × E ↦ G.augmentedCost Xσ p ε i q.1 q.2) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let F : ((E × ℝ) × E) × E → ℝ :=
    fun r ↦ G.cost i r.1.1.1 r.2 - r.1.1.2 * ‖r.1.2 - r.2‖ ^ p
  have hF_cont : Continuous F := by
    refine ((hG.cost_continuous i).comp
      ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).sub ?_
    refine (continuous_snd.comp (continuous_fst.comp continuous_fst)).mul ?_
    exact ((continuous_snd.comp continuous_fst).sub continuous_snd).norm.rpow_const
      fun _ ↦ Or.inr hp_pos.le
  exact (continuous_sSup_compact hXσ hXσ_ne hF_cont).add
    ((continuous_snd.comp continuous_fst).mul continuous_const)

/-- For fixed $\sigma \in E$, the augmented cost $(x^i, \lambda^i) \mapsto
\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ is convex on
$\mathcal{X}^i \times \mathbb{R}$. -/
theorem convexOn_augmentedCost_univ (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompact Xσ) (hXσ_ne : Xσ.Nonempty) {p : ℝ} (hp : 1 ≤ p)
    (ε : ℝ) (i : Fin N) (σ : E) :
    ConvexOn ℝ (G.actionSet i ×ˢ (Set.univ : Set ℝ))
      (fun z : E × ℝ ↦ G.augmentedCost Xσ p ε i z σ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨(hG.actionSet_convex i).prod convex_univ, ?_⟩
  rintro ⟨x₁, lam₁⟩ ⟨hx₁, -⟩ ⟨x₂, lam₂⟩ ⟨hx₂, -⟩ a b ha hb hab
  let g (z : E × ℝ) (σ_hat : E) : ℝ := G.cost i z.1 σ_hat - z.2 * ‖σ - σ_hat‖ ^ p
  have hg_bdd (z : E × ℝ) : BddAbove (g z '' Xσ) := by
    have hcont : Continuous (g z) :=
      (hG.continuous_cost_right i z.1).sub (continuous_const.mul
        ((continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr hp_pos.le))
    exact (hXσ.image hcont).bddAbove
  have hsup_le : sSup (g (a • (x₁, lam₁) + b • (x₂, lam₂)) '' Xσ) ≤
      a * sSup (g (x₁, lam₁) '' Xσ) + b * sSup (g (x₂, lam₂) '' Xσ) := by
    refine csSup_le (hXσ_ne.image _) ?_
    rintro _ ⟨σ_hat, hσ_hat, rfl⟩
    have hconv_cost := (hG.cost_convex i σ_hat).2 hx₁ hx₂ ha hb hab
    have hsup₁ : g (x₁, lam₁) σ_hat ≤ sSup (g (x₁, lam₁) '' Xσ) :=
      le_csSup (hg_bdd (x₁, lam₁)) (Set.mem_image_of_mem _ hσ_hat)
    have hsup₂ : g (x₂, lam₂) σ_hat ≤ sSup (g (x₂, lam₂) '' Xσ) :=
      le_csSup (hg_bdd (x₂, lam₂)) (Set.mem_image_of_mem _ hσ_hat)
    have hmul₁ := mul_le_mul_of_nonneg_left hsup₁ ha
    have hmul₂ := mul_le_mul_of_nonneg_left hsup₂ hb
    dsimp only [g, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
    linarith
  simp only [augmentedCost_def, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  change sSup (g (a • (x₁, lam₁) + b • (x₂, lam₂)) '' Xσ) + (a * lam₁ + b * lam₂) * ε ^ p ≤
    a * (sSup (g (x₁, lam₁) '' Xσ) + lam₁ * ε ^ p) +
      b * (sSup (g (x₂, lam₂) '' Xσ) + lam₂ * ε ^ p)
  linarith

/-- For fixed $\sigma \in E$, the augmented cost $(x^i, \lambda^i) \mapsto
\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ is convex on player $i$'s augmented action set
$\tilde{\mathcal{X}}_\varepsilon^i = \mathcal{X}^i \times [0, M^i]$. -/
theorem convexOn_augmentedCost (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompact Xσ) (hXσ_ne : Xσ.Nonempty) {p : ℝ} (hp : 1 ≤ p)
    (ε : ℝ) (i : Fin N) (σ : E) :
    ConvexOn ℝ (G.augmentedActionSet Xσ p ε i)
      (fun z : E × ℝ ↦ G.augmentedCost Xσ p ε i z σ) :=
  (G.convexOn_augmentedCost_univ hG hXσ hXσ_ne hp ε i σ).subset
    (Set.prod_mono_right (Set.subset_univ _)) ((hG.actionSet_convex i).prod (convex_Icc _ _))

/-- **Strong Wasserstein DRO duality at a Dirac center with primal attainment**: for every
$x^i \in \mathcal{X}^i$, $\sigma \in \mathcal{X}_\sigma$, $p \ge 1$, and $\varepsilon > 0$, there
exists an optimal dual multiplier $\lambda \in [0, M^i]$ that minimizes
$\lambda' \mapsto \tilde{J}_\varepsilon^i((x^i, \lambda'), \sigma)$ over all $\lambda' \ge 0$ and
a probability distribution $\mu \in \mathcal{B}_\varepsilon(\delta_\sigma)$ (realized as a Dirac
measure or a two-point Dirac mixture on $\mathcal{X}_\sigma$) such that
$\mathbb{E}^{\hat\sigma \sim \mu}[J^i(x^i, \hat\sigma)] =
\bar{J}^i(x^i, \sigma) = \tilde{J}_\varepsilon^i((x^i, \lambda), \sigma)$. -/
theorem exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (i : Fin N) {x_i : E} (hx_i : x_i ∈ G.actionSet i) {σ : E} (hσ : σ ∈ Xσ) :
    ∃ lam ∈ Set.Icc 0 (G.dualBound Xσ p ε i),
      (∀ lam' : ℝ, 0 ≤ lam' →
        G.augmentedCost Xσ p ε i (x_i, lam) σ ≤ G.augmentedCost Xσ p ε i (x_i, lam') σ) ∧
      (∃ μ ∈ ambiguitySet Xσ p ε σ,
        G.expectedCost i x_i μ = G.augmentedCost Xσ p ε i (x_i, lam) σ) ∧
      G.worstCaseCost Xσ p ε i x_i σ = G.augmentedCost Xσ p ε i (x_i, lam) σ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hXσ_ne : Xσ.Nonempty := ⟨σ, hσ⟩
  have hM_nonneg : 0 ≤ G.dualBound Xσ p ε i := G.dualBound_nonneg hG hXσ p hε i
  let Φ (lam : ℝ) : ℝ := G.augmentedCost Xσ p ε i (x_i, lam) σ
  let h (lam : ℝ) : ℝ :=
    sSup ((fun σ_hat : E ↦ G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p) '' Xσ)
  have hΦ_eq (lam : ℝ) : Φ lam = h lam + lam * (ε ^ p) := rfl
  have hΦ_cont : Continuous Φ :=
    (G.continuous_augmentedCost hG hXσ.isCompact hXσ_ne hp ε i).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hh_cont : Continuous h := by
    have heq : h = fun lam ↦ Φ lam - lam * (ε ^ p) := funext fun lam ↦ by simp [hΦ_eq]
    exact heq ▸ hΦ_cont.sub (continuous_id.mul continuous_const)
  obtain ⟨lam_star, hlam_star_mem, hlam_star_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hM_nonneg) hΦ_cont.continuousOn
  have hlam_star_global (lam' : ℝ) (hlam' : 0 ≤ lam') : Φ lam_star ≤ Φ lam' := by
    by_cases hle : lam' ≤ G.dualBound Xσ p ε i
    · exact isMinOn_iff.mp hlam_star_min lam' ⟨hlam', hle⟩
    · push Not at hle
      have h1 : Φ lam_star ≤ Φ 0 := isMinOn_iff.mp hlam_star_min 0 ⟨le_rfl, hM_nonneg⟩
      exact h1.trans (G.augmentedCost_zero_lt_of_dualBound_lt hG hXσ hp hε i hx_i hσ hle).le
  have hdist_cont : Continuous (fun σ_hat : E ↦ ‖σ - σ_hat‖ ^ p) :=
    (continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hpair_cont : Continuous (fun q : ℝ × E ↦ G.cost i x_i q.2 - q.1 * ‖σ - q.2‖ ^ p) :=
    ((hG.continuous_cost_right i x_i).comp continuous_snd).sub
      (continuous_fst.mul (hdist_cont.comp continuous_snd))
  have hinner_cont (lam : ℝ) :
      Continuous (fun σ_hat : E ↦ G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p) :=
    (hG.continuous_cost_right i x_i).sub (continuous_const.mul hdist_cont)
  have hinner_le_h (lam : ℝ) {σ_hat : E} (hσ_hat : σ_hat ∈ Xσ) :
      G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p ≤ h lam :=
    le_csSup (hXσ.isCompact.image (hinner_cont lam)).bddAbove (Set.mem_image_of_mem _ hσ_hat)
  have hex_max (lam : ℝ) :
      ∃ σ_hat ∈ Xσ, G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p = h lam := by
    obtain ⟨σ_m, hσ_m_mem, hσ_m_max⟩ :=
      hXσ.isCompact.exists_isMaxOn hXσ_ne (hinner_cont lam).continuousOn
    refine ⟨σ_m, hσ_m_mem, le_antisymm (hinner_le_h lam hσ_m_mem) (csSup_le (hXσ_ne.image _) ?_)⟩
    rintro _ ⟨s, hs, rfl⟩
    exact isMaxOn_iff.mp hσ_m_max s hs
  let lam_pos (n : ℕ) : ℝ := lam_star + 1 / ((n : ℝ) + 1)
  choose σ_pos hσ_pos_mem hσ_pos_eq using fun n : ℕ ↦ hex_max (lam_pos n)
  have hσ_pos_dist (n : ℕ) : ‖σ - σ_pos n‖ ^ p ≤ ε ^ p := by
    have hδ_pos : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hΦ_le : Φ lam_star ≤ Φ (lam_pos n) :=
      hlam_star_global (lam_pos n) (by linarith [hlam_star_mem.1])
    have hle_star := hinner_le_h lam_star (hσ_pos_mem n)
    have hmul_le : (1 / ((n : ℝ) + 1)) * ‖σ - σ_pos n‖ ^ p ≤ (1 / ((n : ℝ) + 1)) * (ε ^ p) := by
      have h1 := hσ_pos_eq n
      dsimp only [lam_pos] at h1 hΦ_le
      rw [hΦ_eq, hΦ_eq] at hΦ_le
      linarith
    exact le_of_mul_le_mul_left hmul_le hδ_pos
  obtain ⟨σ_plus, hσ_plus_mem, ψ_pos, hψ_pos_mono, hψ_pos_lim⟩ :=
    hXσ.isCompact.tendsto_subseq hσ_pos_mem
  have hlam_pos_lim : Tendsto (fun n ↦ lam_pos (ψ_pos n)) atTop (𝓝 lam_star) := by
    simpa [lam_pos] using (tendsto_const_nhds (x := lam_star)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_pos_mono.tendsto_atTop)
  have hσ_plus_dist : ‖σ - σ_plus‖ ^ p ≤ ε ^ p :=
    le_of_tendsto' ((hdist_cont.tendsto σ_plus).comp hψ_pos_lim) fun n ↦ hσ_pos_dist (ψ_pos n)
  have hσ_plus_eq : G.cost i x_i σ_plus - lam_star * ‖σ - σ_plus‖ ^ p = h lam_star := by
    have h1 := (hpair_cont.tendsto (lam_star, σ_plus)).comp
      (hlam_pos_lim.prodMk_nhds hψ_pos_lim)
    have h2 := (hh_cont.tendsto lam_star).comp hlam_pos_lim
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hσ_pos_eq (ψ_pos n)).symm)
  have hfinish (μ : Measure E) (hμ_amb : μ ∈ ambiguitySet Xσ p ε σ)
      (hμ_eq : G.expectedCost i x_i μ = Φ lam_star) :
      G.worstCaseCost Xσ p ε i x_i σ = Φ lam_star := by
    refine le_antisymm
      (G.worstCaseCost_le_augmentedCost hG hXσ.isCompact hσ hp hε.le i x_i hlam_star_mem.1) ?_
    rw [← hμ_eq, worstCaseCost_def]
    have hbdd_amb : BddAbove (G.expectedCost i x_i '' ambiguitySet Xσ p ε σ) :=
      ⟨Φ 0, by rintro _ ⟨ν, hν, rfl⟩; exact
        G.expectedCost_le_augmentedCost hG hXσ.isCompact hp hε.le i x_i le_rfl hν⟩
    exact le_csSup hbdd_amb (Set.mem_image_of_mem _ hμ_amb)
  rcases eq_or_lt_of_le hlam_star_mem.1 with hlam_zero | hlam_pos
  · have hlam_eq : lam_star = 0 := hlam_zero.symm
    have hμ_amb : Measure.dirac σ_plus ∈ ambiguitySet Xσ p ε σ := by
      rw [mem_ambiguitySet_iff_integral_le hXσ.isCompact hp hε.le]
      refine ⟨dirac_mem_probMeasuresOn hσ_plus_mem, ?_⟩
      rwa [integral_dirac, norm_sub_rev]
    have hμ_eq : G.expectedCost i x_i (Measure.dirac σ_plus) = Φ lam_star := by
      rw [expectedCost_dirac, hΦ_eq, hlam_eq]
      rw [hlam_eq] at hσ_plus_eq
      linarith [hσ_plus_eq]
    exact ⟨lam_star, hlam_star_mem, hlam_star_global, ⟨Measure.dirac σ_plus, hμ_amb, hμ_eq⟩,
      hfinish (Measure.dirac σ_plus) hμ_amb hμ_eq⟩
  · let lam_neg (n : ℕ) : ℝ := lam_star - lam_star * (1 / ((n : ℝ) + 1 + 1))
    choose σ_neg hσ_neg_mem hσ_neg_eq using fun n : ℕ ↦ hex_max (lam_neg n)
    have hσ_neg_dist (n : ℕ) : ε ^ p ≤ ‖σ - σ_neg n‖ ^ p := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
      have hinv_le : 1 / ((n : ℝ) + 1 + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn_pos.le
      have hδ_pos : 0 < lam_star * (1 / ((n : ℝ) + 1 + 1)) :=
        mul_pos hlam_pos (one_div_pos.mpr hn_pos)
      have hΦ_le : Φ lam_star ≤ Φ (lam_neg n) :=
        hlam_star_global (lam_neg n) (by dsimp only [lam_neg]; nlinarith)
      have hle_star := hinner_le_h lam_star (hσ_neg_mem n)
      have hmul_le :
          (lam_star * (1 / ((n : ℝ) + 1 + 1))) * (ε ^ p) ≤
            (lam_star * (1 / ((n : ℝ) + 1 + 1))) * ‖σ - σ_neg n‖ ^ p := by
        have h1 := hσ_neg_eq n
        dsimp only [lam_neg] at h1 hΦ_le
        rw [hΦ_eq, hΦ_eq] at hΦ_le
        linarith
      exact le_of_mul_le_mul_left hmul_le hδ_pos
    obtain ⟨σ_minus, hσ_minus_mem, ψ_neg, hψ_neg_mono, hψ_neg_lim⟩ :=
      hXσ.isCompact.tendsto_subseq hσ_neg_mem
    have hlam_neg_lim : Tendsto (fun n ↦ lam_neg (ψ_neg n)) atTop (𝓝 lam_star) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ ↦ 1 / ((ψ_neg n : ℝ) + 1 + 1)) atTop (𝓝 0) := by
        simpa [Nat.cast_add, Function.comp_def] using h1.comp hψ_neg_mono.tendsto_atTop
      simpa [lam_neg] using
        (tendsto_const_nhds (x := lam_star)).sub ((tendsto_const_nhds (x := lam_star)).mul h2)
    have hσ_minus_dist : ε ^ p ≤ ‖σ - σ_minus‖ ^ p :=
      ge_of_tendsto' ((hdist_cont.tendsto σ_minus).comp hψ_neg_lim) fun n ↦ hσ_neg_dist (ψ_neg n)
    have hσ_minus_eq : G.cost i x_i σ_minus - lam_star * ‖σ - σ_minus‖ ^ p = h lam_star := by
      have h1 := (hpair_cont.tendsto (lam_star, σ_minus)).comp
        (hlam_neg_lim.prodMk_nhds hψ_neg_lim)
      have h2 := (hh_cont.tendsto lam_star).comp hlam_neg_lim
      exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hσ_neg_eq (ψ_neg n)).symm)
    let d_plus : ℝ := ‖σ - σ_plus‖ ^ p
    let d_minus : ℝ := ‖σ - σ_minus‖ ^ p
    let θ : ℝ := if d_minus = d_plus then 0 else (ε ^ p - d_plus) / (d_minus - d_plus)
    have hθ₀ : 0 ≤ θ := by
      dsimp only [θ]; split_ifs
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hσ_plus_dist)
          (sub_nonneg.mpr (hσ_plus_dist.trans hσ_minus_dist))
    have hθ₁ : θ ≤ 1 := by
      dsimp only [θ]; split_ifs
      · exact zero_le_one
      · exact div_le_one_of_le₀ (sub_le_sub_right hσ_minus_dist d_plus)
          (sub_nonneg.mpr (hσ_plus_dist.trans hσ_minus_dist))
    have hθ_conv : (1 - θ) * d_plus + θ * d_minus = ε ^ p := by
      dsimp only [θ]; split_ifs with heq
      · dsimp only [d_plus, d_minus] at heq ⊢
        linarith [hσ_plus_dist, hσ_minus_dist, heq]
      · have hcalc : (1 - (ε ^ p - d_plus) / (d_minus - d_plus)) * d_plus +
            ((ε ^ p - d_plus) / (d_minus - d_plus)) * d_minus =
            d_plus + ((ε ^ p - d_plus) / (d_minus - d_plus)) * (d_minus - d_plus) := by ring
        rw [hcalc, div_mul_cancel₀ _ (sub_ne_zero.mpr heq), add_sub_cancel]
    let μ : Measure E :=
      ENNReal.ofReal (1 - θ) • Measure.dirac σ_plus + ENNReal.ofReal θ • Measure.dirac σ_minus
    have hμ_amb : μ ∈ ambiguitySet Xσ p ε σ := by
      rw [mem_ambiguitySet_iff_integral_le hXσ.isCompact hp hε.le]
      refine ⟨twoPointDirac_mem_probMeasuresOn hσ_plus_mem hσ_minus_mem hθ₀ hθ₁, ?_⟩
      have hcont_r : Continuous (fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p) :=
        (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
      rw [integral_twoPointDirac hθ₀ hθ₁ hcont_r, norm_sub_rev σ_plus σ, norm_sub_rev σ_minus σ]
      exact hθ_conv.le
    have hμ_eq : G.expectedCost i x_i μ = Φ lam_star := by
      have hcost_plus : G.cost i x_i σ_plus = h lam_star + lam_star * d_plus := by
        dsimp only [d_plus]; linarith [hσ_plus_eq]
      have hcost_minus : G.cost i x_i σ_minus = h lam_star + lam_star * d_minus := by
        dsimp only [d_minus]; linarith [hσ_minus_eq]
      rw [expectedCost_def, integral_twoPointDirac hθ₀ hθ₁ (hG.continuous_cost_right i x_i),
        hΦ_eq, hcost_plus, hcost_minus, ← hθ_conv]
      ring
    exact ⟨lam_star, hlam_star_mem, hlam_star_global, ⟨μ, hμ_amb, hμ_eq⟩,
      hfinish μ hμ_amb hμ_eq⟩

/-- **Strong Wasserstein DRO duality formula**: for $x^i \in \mathcal{X}^i$,
$\sigma \in \mathcal{X}_\sigma$, $p \ge 1$, and $\varepsilon > 0$, player $i$'s worst-case expected
cost $\bar{J}^i(x^i, \sigma)$ equals the infimum of the augmented cost
$\tilde{J}_\varepsilon^i((x^i, \lambda), \sigma)$ over $\lambda \in [0, M^i]$. -/
theorem worstCaseCost_eq_sInf_augmentedCost_Icc
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (i : Fin N) {x_i : E} (hx_i : x_i ∈ G.actionSet i) {σ : E} (hσ : σ ∈ Xσ) :
    G.worstCaseCost Xσ p ε i x_i σ =
      sInf ((fun lam : ℝ ↦ G.augmentedCost Xσ p ε i (x_i, lam) σ) ''
        Set.Icc 0 (G.dualBound Xσ p ε i)) := by
  obtain ⟨lam_star, hlam_star_mem, -, -, hworst_eq⟩ :=
    G.exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost hG hXσ hp hε i hx_i hσ
  have hIcc_ne : (Set.Icc 0 (G.dualBound Xσ p ε i)).Nonempty := ⟨lam_star, hlam_star_mem⟩
  have hbdd_below :
      BddBelow ((fun lam : ℝ ↦ G.augmentedCost Xσ p ε i (x_i, lam) σ) ''
        Set.Icc 0 (G.dualBound Xσ p ε i)) := by
    refine ⟨G.worstCaseCost Xσ p ε i x_i σ, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact G.worstCaseCost_le_augmentedCost hG hXσ.isCompact hσ hp hε.le i x_i hlam.1
  refine le_antisymm ?_ ?_
  · refine le_csInf (hIcc_ne.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact G.worstCaseCost_le_augmentedCost hG hXσ.isCompact hσ hp hε.le i x_i hlam.1
  · rw [hworst_eq]
    exact csInf_le hbdd_below (Set.mem_image_of_mem _ hlam_star_mem)

end DRODuality

/-! ### 3. Equivalent Convex Aggregative Game $\mathcal{G}_\varepsilon$ -/

section EquivalentGame

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When $\mathcal{G}$ is a convex aggregative game, $\mathcal{X}_\sigma$ satisfies
`IsCompactAggregateSpace`, $p \ge 1$, and $\varepsilon > 0$, the augmented game
$\mathcal{G}_\varepsilon$ is itself a convex aggregative game (`IsConvexAggregativeGame`). -/
theorem isConvexAggregativeGame_augmentedGame (G : AggregativeGame N E)
    (hG : IsConvexAggregativeGame G) {Xσ : Set E} (hXσ : IsCompactAggregateSpace G Xσ)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    IsConvexAggregativeGame (G.augmentedGame Xσ p ε) where
  actionSet_nonempty i :=
    (hG.actionSet_nonempty i).prod (Set.nonempty_Icc.mpr (G.dualBound_nonneg hG hXσ p hε i))
  actionSet_compact i := (hG.actionSet_compact i).prod isCompact_Icc
  actionSet_convex i := (hG.actionSet_convex i).prod (convex_Icc _ _)
  cost_convex i σ_pair :=
    G.convexOn_augmentedCost hG hXσ.isCompact (hXσ.nonempty hG) hp ε i σ_pair.1
  aggregate_continuousOn := by
    have hproj : Continuous (fun z : Fin N → E × ℝ ↦ fun i : Fin N ↦ (z i).1) :=
      continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
    have hmaps : Set.MapsTo (fun z : Fin N → E × ℝ ↦ fun i : Fin N ↦ (z i).1)
        (G.augmentedGame Xσ p ε).jointActionSet G.jointActionSet :=
      fun z hz i hi ↦ (hz i hi).1
    exact (hG.aggregate_continuousOn.comp hproj.continuousOn hmaps).prodMk continuousOn_const
  cost_continuous i :=
    (G.continuous_augmentedCost hG hXσ.isCompact (hXσ.nonempty hG) hp ε i).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- **Equivalent convex aggregative game characterization of strategically robust Wardrop
equilibria**: for a convex aggregative game $\mathcal{G}$, compact aggregate space
$\mathcal{X}_\sigma$, $p \ge 1$, and $\varepsilon > 0$, an action profile
$x_W = (x_W^1, \ldots, x_W^N)$ is a pure strategically robust Wardrop equilibrium of $\mathcal{G}$
if and only if there exist dual multipliers $\lambda^i \in [0, M^i]$ ($i \in \{1, \ldots, N\}$) such
that $((x_W^1, \lambda^1), \ldots, (x_W^N, \lambda^N))$ is a standard pure Wardrop equilibrium of
the augmented convex aggregative game $\mathcal{G}_\varepsilon$. -/
theorem isStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame_isWardropEquilibrium
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) (xW : Fin N → E) :
    G.IsStrategicallyRobustWardropEquilibrium Xσ p ε xW ↔
      ∃ lam : Fin N → ℝ,
        (∀ i : Fin N, lam i ∈ Set.Icc 0 (G.dualBound Xσ p ε i)) ∧
        (G.augmentedGame Xσ p ε).IsWardropEquilibrium (fun i ↦ (xW i, lam i)) := by
  constructor
  · rintro ⟨hxW_mem, hxW_min⟩
    have hσ : G.aggregate xW ∈ Xσ := hXσ.aggregate_mem hxW_mem
    choose lam hlam_mem _ _ hworst_eq using fun i : Fin N ↦
      G.exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost hG hXσ hp hε i
        (mem_jointActionSet_iff.mp hxW_mem i) hσ
    refine ⟨lam, hlam_mem, ?_, ?_⟩
    · rw [mem_jointActionSet_iff]
      intro i
      exact ⟨mem_jointActionSet_iff.mp hxW_mem i, hlam_mem i⟩
    · intro i z_i hz_i
      simp only [augmentedGame_cost, augmentedGame_aggregate]
      rw [← hworst_eq i]
      exact (hxW_min i z_i.1 hz_i.1).trans
        (G.worstCaseCost_le_augmentedCost hG hXσ.isCompact hσ hp hε.le i z_i.1 hz_i.2.1)
  · rintro ⟨lam, hlam_mem, haug_mem, haug_min⟩
    have hxW_mem : xW ∈ G.jointActionSet :=
      mem_jointActionSet_iff.mpr fun i ↦ (mem_jointActionSet_iff.mp haug_mem i).1
    have hσ : G.aggregate xW ∈ Xσ := hXσ.aggregate_mem hxW_mem
    refine ⟨hxW_mem, fun i x_i hx_i ↦ ?_⟩
    obtain ⟨lam', hlam'_mem, -, -, hworst_eq'⟩ :=
      G.exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost hG hXσ hp hε i hx_i hσ
    have h1 : G.worstCaseCost Xσ p ε i (xW i) (G.aggregate xW) ≤
        G.augmentedCost Xσ p ε i (xW i, lam i) (G.aggregate xW) :=
      G.worstCaseCost_le_augmentedCost hG hXσ.isCompact hσ hp hε.le i (xW i) (hlam_mem i).1
    have h2 : G.augmentedCost Xσ p ε i (xW i, lam i) (G.aggregate xW) ≤
        G.augmentedCost Xσ p ε i (x_i, lam') (G.aggregate xW) :=
      haug_min i (x_i, lam') ⟨hx_i, hlam'_mem⟩
    exact h1.trans (h2.trans hworst_eq'.symm.le)

end EquivalentGame

/-! ### 4. Existence of Pure Strategically Robust Wardrop Equilibria (Steps 1–4) -/

section Existence

variable [NormedAddCommGroup E] [MeasurableSpace E]

/-- Every action in player $i$'s strategically robust best response
$r_{\mathrm{sr}}^i(\sigma)$ belongs to $\mathcal{X}^i$. -/
lemma strategicallyRobustBestResponse_subset_actionSet
    (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) (σ : E) :
    G.strategicallyRobustBestResponse Xσ p ε i σ ⊆ G.actionSet i :=
  fun _ hx ↦ hx.1

/-- **Step 3**: the joint strategically robust best-response correspondence
$\Omega : \mathcal{X} \to 2^{\mathcal{X}}$ defined by
$\Omega(x) := \{(r^1, \ldots, r^N) : r^i \in r_{\mathrm{sr}}^i(\sigma(x)) \;\forall i\}$. -/
def jointStrategicallyRobustBestResponse (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ)
    (x : Fin N → E) : Set (Fin N → E) :=
  Set.pi Set.univ (fun i ↦ G.strategicallyRobustBestResponse Xσ p ε i (G.aggregate x))

lemma jointStrategicallyRobustBestResponse_def (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ)
    (x : Fin N → E) :
    G.jointStrategicallyRobustBestResponse Xσ p ε x =
      Set.pi Set.univ (fun i ↦ G.strategicallyRobustBestResponse Xσ p ε i (G.aggregate x)) :=
  rfl

@[simp, grind =]
lemma mem_jointStrategicallyRobustBestResponse_iff {G : AggregativeGame N E} {Xσ : Set E}
    {p ε : ℝ} {x r : Fin N → E} :
    r ∈ G.jointStrategicallyRobustBestResponse Xσ p ε x ↔
      ∀ i : Fin N, r i ∈ G.strategicallyRobustBestResponse Xσ p ε i (G.aggregate x) := by
  simp [jointStrategicallyRobustBestResponse]

/-- Fixed points $x \in \Omega(x)$ of the joint strategically robust best-response correspondence
coincide with pure strategically robust Wardrop equilibria. -/
theorem fixedPoint_jointStrategicallyRobustBestResponse_iff (G : AggregativeGame N E)
    (Xσ : Set E) (p ε : ℝ) (x : Fin N → E) :
    x ∈ G.jointStrategicallyRobustBestResponse Xσ p ε x ↔
      G.IsStrategicallyRobustWardropEquilibrium Xσ p ε x := by
  rw [mem_jointStrategicallyRobustBestResponse_iff,
    isStrategicallyRobustWardropEquilibrium_iff_mem_strategicallyRobustBestResponse]

/-- For every profile $x$, $\Omega(x)$ is contained in the joint action space $\mathcal{X}$. -/
theorem jointStrategicallyRobustBestResponse_subset_jointActionSet (G : AggregativeGame N E)
    (Xσ : Set E) (p ε : ℝ) (x : Fin N → E) :
    G.jointStrategicallyRobustBestResponse Xσ p ε x ⊆ G.jointActionSet :=
  fun _ hr i hi ↦ (hr i hi).1

variable [NormedSpace ℝ E]

/-- For fixed $\sigma \in \mathcal{X}_\sigma$, player $i$'s worst-case expected cost
$x^i \mapsto \bar{J}^i(x^i, \sigma)$ is convex on $\mathcal{X}^i$. -/
theorem convexOn_worstCaseCost [BorelSpace E] [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompact Xσ) {σ : E} (hσ : σ ∈ Xσ) (p ε : ℝ) (i : Fin N) :
    ConvexOn ℝ (G.actionSet i) (fun x_i : E ↦ G.worstCaseCost Xσ p ε i x_i σ) := by
  refine ⟨hG.actionSet_convex i, ?_⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hbdd (x : E) : BddAbove (G.expectedCost i x '' ambiguitySet Xσ p ε σ) := by
    refine ⟨sSup ((G.cost i x) '' Xσ), ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact G.expectedCost_le_sSup hG hXσ i x hμ.1
  dsimp only
  rw [worstCaseCost_def]
  refine csSup_le ((ambiguitySet_nonempty hσ p ε).image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hint (x : E) : Integrable (G.cost i x) μ :=
    integrable_of_mem_probMeasuresOn hXσ hμ.1 (hG.continuous_cost_right i x)
  have hpt : ∀ σ_hat : E, G.cost i (a • x₁ + b • x₂) σ_hat ≤
      a * G.cost i x₁ σ_hat + b * G.cost i x₂ σ_hat :=
    fun σ_hat ↦ (hG.cost_convex i σ_hat).2 hx₁ hx₂ ha hb hab
  have hint_le : G.expectedCost i (a • x₁ + b • x₂) μ ≤
      a * G.expectedCost i x₁ μ + b * G.expectedCost i x₂ μ := by
    calc G.expectedCost i (a • x₁ + b • x₂) μ
        ≤ ∫ σ_hat, (a * G.cost i x₁ σ_hat + b * G.cost i x₂ σ_hat) ∂μ :=
          integral_mono (hint _) ((hint x₁).const_mul a |>.add ((hint x₂).const_mul b)) hpt
      _ = (∫ σ_hat, a * G.cost i x₁ σ_hat ∂μ) + ∫ σ_hat, b * G.cost i x₂ σ_hat ∂μ :=
          integral_add ((hint x₁).const_mul a) ((hint x₂).const_mul b)
      _ = a * G.expectedCost i x₁ μ + b * G.expectedCost i x₂ μ := by
          simp [expectedCost_def, integral_const_mul]
  have h1 : G.expectedCost i x₁ μ ≤ G.worstCaseCost Xσ p ε i x₁ σ :=
    le_csSup (hbdd x₁) (Set.mem_image_of_mem _ hμ)
  have h2 : G.expectedCost i x₂ μ ≤ G.worstCaseCost Xσ p ε i x₂ σ :=
    le_csSup (hbdd x₂) (Set.mem_image_of_mem _ hμ)
  have hmul₁ : a * G.expectedCost i x₁ μ ≤ a * G.worstCaseCost Xσ p ε i x₁ σ :=
    mul_le_mul_of_nonneg_left h1 ha
  have hmul₂ : b * G.expectedCost i x₂ μ ≤ b * G.worstCaseCost Xσ p ε i x₂ σ :=
    mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]
  linarith

/-- Joint continuity of player $i$'s worst-case expected cost
$(x^i, \sigma) \mapsto \bar{J}^i(x^i, \sigma)$ on $\mathcal{X}^i \times \mathcal{X}_\sigma$. -/
theorem continuousOn_worstCaseCost [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) (i : Fin N) :
    ContinuousOn (fun q : E × E ↦ G.worstCaseCost Xσ p ε i q.1 q.2)
      (G.actionSet i ×ˢ Xσ) := by
  rcases eq_or_lt_of_le hε with hε_zero | hε_pos
  · subst hε_zero
    refine (hG.cost_continuous i).continuousOn.congr ?_
    rintro ⟨x_i, σ⟩ ⟨-, hσ⟩
    exact G.worstCaseCost_zero hσ hp i x_i
  · have hIcc_ne : (Set.Icc 0 (G.dualBound Xσ p ε i)).Nonempty :=
      Set.nonempty_Icc.mpr (G.dualBound_nonneg hG hXσ p hε_pos i)
    have hF_cont : Continuous (fun r : (E × E) × ℝ ↦
        G.augmentedCost Xσ p ε i (r.1.1, r.2) r.1.2) :=
      (G.continuous_augmentedCost hG hXσ.isCompact (hXσ.nonempty hG) hp ε i).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))
    have hsInf_cont : Continuous (fun q : E × E ↦
        sInf ((fun lam : ℝ ↦ G.augmentedCost Xσ p ε i (q.1, lam) q.2) ''
          Set.Icc 0 (G.dualBound Xσ p ε i))) :=
      continuous_sInf_compact isCompact_Icc hIcc_ne hF_cont
    refine hsInf_cont.continuousOn.congr ?_
    rintro ⟨x_i, σ⟩ ⟨hx_i, hσ⟩
    exact G.worstCaseCost_eq_sInf_augmentedCost_Icc hG hXσ hp hε_pos i hx_i hσ

/-- **Step 1 (nonemptiness)**: for every $\sigma \in \mathcal{X}_\sigma$, player $i$'s
strategically robust best-response set $r_{\mathrm{sr}}^i(\sigma)$ is nonempty. -/
theorem nonempty_strategicallyRobustBestResponse [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    (i : Fin N) {σ : E} (hσ : σ ∈ Xσ) :
    (G.strategicallyRobustBestResponse Xσ p ε i σ).Nonempty := by
  rw [strategicallyRobustBestResponse_eq_argmaxOn]
  exact GameTheory.nonempty_argmaxOn (hG.actionSet_nonempty i) (hG.actionSet_compact i)
    (continuousOn_fst_of_continuousOn_prod (G.continuousOn_worstCaseCost hG hXσ hp hε i).neg hσ)

/-- **Step 1 (compactness)**: for every $\sigma \in \mathcal{X}_\sigma$, player $i$'s
strategically robust best-response set $r_{\mathrm{sr}}^i(\sigma)$ is compact. -/
theorem isCompact_strategicallyRobustBestResponse [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    (i : Fin N) {σ : E} (hσ : σ ∈ Xσ) :
    IsCompact (G.strategicallyRobustBestResponse Xσ p ε i σ) := by
  rw [strategicallyRobustBestResponse_eq_argmaxOn]
  exact GameTheory.isCompact_argmaxOn (hG.actionSet_compact i)
    (continuousOn_fst_of_continuousOn_prod (G.continuousOn_worstCaseCost hG hXσ hp hε i).neg hσ)

/-- **Step 1 (convexity)**: for every $\sigma \in \mathcal{X}_\sigma$, player $i$'s strategically
robust best-response set $r_{\mathrm{sr}}^i(\sigma)$ is convex. -/
theorem convex_strategicallyRobustBestResponse [BorelSpace E] [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompact Xσ) (p ε : ℝ) (i : Fin N) {σ : E} (hσ : σ ∈ Xσ) :
    Convex ℝ (G.strategicallyRobustBestResponse Xσ p ε i σ) := by
  rw [strategicallyRobustBestResponse_eq_argmaxOn]
  exact GameTheory.convex_argmaxOn
    (G.convexOn_worstCaseCost hG hXσ hσ p ε i).neg.quasiconcaveOn

/-- **Step 1 (closed graph / Berge upper hemicontinuity)**: player $i$'s strategically robust
best-response correspondence $r_{\mathrm{sr}}^i$ has a closed graph on
$\mathcal{X}_\sigma \times \mathcal{X}^i$. -/
theorem hasClosedGraphOn_strategicallyRobustBestResponse [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (G : AggregativeGame N E)
    (hG : IsConvexAggregativeGame G) {Xσ : Set E} (hXσ : IsCompactAggregateSpace G Xσ)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) (i : Fin N) :
    GameTheory.HasClosedGraphOn Xσ (G.actionSet i)
      (G.strategicallyRobustBestResponse Xσ p ε i) := by
  rw [strategicallyRobustBestResponse_eq_argmaxOn]
  exact GameTheory.hasClosedGraphOn_argmaxOn
    (continuousOn_swap_of_continuousOn_prod (G.continuousOn_worstCaseCost hG hXσ hp hε i).neg)

/-- **Step 3 (nonemptiness)**: for every feasible profile $x \in \mathcal{X}$, the joint
strategically robust best-response set $\Omega(x)$ is nonempty. -/
theorem nonempty_jointStrategicallyRobustBestResponse [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Set E} (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    {x : Fin N → E} (hx : x ∈ G.jointActionSet) :
    (G.jointStrategicallyRobustBestResponse Xσ p ε x).Nonempty := by
  classical
  have hne (i : Fin N) :
      (G.strategicallyRobustBestResponse Xσ p ε i (G.aggregate x)).Nonempty :=
    G.nonempty_strategicallyRobustBestResponse hG hXσ hp hε i (hXσ.aggregate_mem hx)
  exact ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩

/-- **Step 3 (convexity)**: for every feasible profile $x \in \mathcal{X}$, the joint strategically
robust best-response set $\Omega(x)$ is convex. -/
theorem convex_jointStrategicallyRobustBestResponse [BorelSpace E] [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) (p ε : ℝ) {x : Fin N → E} (hx : x ∈ G.jointActionSet) :
    Convex ℝ (G.jointStrategicallyRobustBestResponse Xσ p ε x) :=
  convex_pi fun i _ ↦
    G.convex_strategicallyRobustBestResponse hG hXσ.isCompact p ε i (hXσ.aggregate_mem hx)

/-- **Steps 2–3 (closed graph of $\Omega$)**: the joint strategically robust best-response
correspondence $\Omega$ has a closed graph on $\mathcal{X} \times \mathcal{X}$. -/
theorem hasClosedGraphOn_jointStrategicallyRobustBestResponse [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (G : AggregativeGame N E)
    (hG : IsConvexAggregativeGame G) {Xσ : Set E} (hXσ : IsCompactAggregateSpace G Xσ)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    GameTheory.HasClosedGraphOn G.jointActionSet G.jointActionSet
      (G.jointStrategicallyRobustBestResponse Xσ p ε) :=
  GameTheory.HasClosedGraphOn.pi fun i ↦
    (G.hasClosedGraphOn_strategicallyRobustBestResponse hG hXσ hp hε i).comp_continuousOn
      hG.aggregate_continuousOn fun _ hx ↦ hXσ.aggregate_mem hx

/-- **Existence of pure strategically robust Wardrop equilibria**: in any finite-dimensional real
normed space $E$, every convex aggregative game $\mathcal{G}$ with a compact aggregate space
$\mathcal{X}_\sigma$, Wasserstein exponent $p \ge 1$, and robustness level $\varepsilon \ge 0$
admits a pure strategically robust Wardrop equilibrium. -/
theorem exists_isStrategicallyRobustWardropEquilibrium [FiniteDimensional ℝ E] [BorelSpace E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    ∃ xW : Fin N → E, G.IsStrategicallyRobustWardropEquilibrium Xσ p ε xW := by
  obtain ⟨xW, -, hxW_fix⟩ :=
    GameTheory.kakutani_fixed_point hG.jointActionSet_nonempty hG.jointActionSet_compact
      hG.jointActionSet_convex
      (fun x _ ↦ G.jointStrategicallyRobustBestResponse_subset_jointActionSet Xσ p ε x)
      (fun _ hx ↦ G.nonempty_jointStrategicallyRobustBestResponse hG hXσ hp hε hx)
      (fun _ hx ↦ G.convex_jointStrategicallyRobustBestResponse hG hXσ p ε hx)
      (G.hasClosedGraphOn_jointStrategicallyRobustBestResponse hG hXσ hp hε)
  exact ⟨xW, (G.fixedPoint_jointStrategicallyRobustBestResponse_iff Xσ p ε xW).mp hxW_fix⟩

/-! ### 5. Extension to Player-Specific Robustness Levels and Aggregate Sets -/

omit [NormedSpace ℝ E] in
/-- Pure strategically robust Wardrop equilibrium with player-specific aggregate sets
$\mathcal{X}_\sigma^i$ and player-specific robustness levels $\varepsilon^i \ge 0$: an action
profile $x_W \in \mathcal{X}^1 \times \cdots \times \mathcal{X}^N$ such that each player $i$
minimizes their worst-case expected cost over $\mathcal{B}_{\varepsilon^i}(\delta_{\sigma(x_W)})
\subseteq \mathcal{P}(\mathcal{X}_\sigma^i)$. -/
def IsHeterogeneousStrategicallyRobustWardropEquilibrium (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) (xW : Fin N → E) : Prop :=
  xW ∈ G.jointActionSet ∧
    ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
      G.worstCaseCost (Xσ i) p (ε i) i (xW i) (G.aggregate xW) ≤
        G.worstCaseCost (Xσ i) p (ε i) i x_i (G.aggregate xW)

omit [NormedSpace ℝ E] in
lemma isHeterogeneousStrategicallyRobustWardropEquilibrium_def (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) (xW : Fin N → E) :
    G.IsHeterogeneousStrategicallyRobustWardropEquilibrium Xσ p ε xW ↔
      xW ∈ G.jointActionSet ∧
        ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
          G.worstCaseCost (Xσ i) p (ε i) i (xW i) (G.aggregate xW) ≤
            G.worstCaseCost (Xσ i) p (ε i) i x_i (G.aggregate xW) :=
  Iff.rfl

omit [NormedSpace ℝ E] in
/-- When all players share a uniform aggregate set $\mathcal{X}_\sigma$ and uniform robustness
level $\varepsilon$, `IsHeterogeneousStrategicallyRobustWardropEquilibrium` reduces to
`IsStrategicallyRobustWardropEquilibrium`. -/
@[simp]
lemma isHeterogeneousStrategicallyRobustWardropEquilibrium_const_iff (G : AggregativeGame N E)
    (Xσ : Set E) (p ε : ℝ) (xW : Fin N → E) :
    G.IsHeterogeneousStrategicallyRobustWardropEquilibrium (fun _ ↦ Xσ) p (fun _ ↦ ε) xW ↔
      G.IsStrategicallyRobustWardropEquilibrium Xσ p ε xW :=
  Iff.rfl

/-- **Existence of pure strategically robust Wardrop equilibria with player-specific robustness
levels and aggregate sets**: for any convex aggregative game $\mathcal{G}$ in a finite-dimensional
real normed space $E$, compact aggregate spaces $\mathcal{X}_\sigma^i$, $p \ge 1$, and robustness
levels $\varepsilon^i \ge 0$, a pure strategically robust Wardrop equilibrium exists. -/
theorem exists_isHeterogeneousStrategicallyRobustWardropEquilibrium [FiniteDimensional ℝ E]
    [BorelSpace E] (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G)
    {Xσ : Fin N → Set E} (hXσ : ∀ i : Fin N, IsCompactAggregateSpace G (Xσ i))
    {p : ℝ} (hp : 1 ≤ p) {ε : Fin N → ℝ} (hε : ∀ i : Fin N, 0 ≤ ε i) :
    ∃ xW : Fin N → E, G.IsHeterogeneousStrategicallyRobustWardropEquilibrium Xσ p ε xW := by
  let Ω (x : Fin N → E) : Set (Fin N → E) :=
    Set.pi Set.univ
      (fun i ↦ G.strategicallyRobustBestResponse (Xσ i) p (ε i) i (G.aggregate x))
  have hΩ_sub (x : Fin N → E) (_ : x ∈ G.jointActionSet) : Ω x ⊆ G.jointActionSet :=
    fun _ hr i hi ↦ (hr i hi).1
  have hΩ_ne (x : Fin N → E) (hx : x ∈ G.jointActionSet) : (Ω x).Nonempty := by
    classical
    have hne (i : Fin N) :
        (G.strategicallyRobustBestResponse (Xσ i) p (ε i) i (G.aggregate x)).Nonempty :=
      G.nonempty_strategicallyRobustBestResponse hG (hXσ i) hp (hε i) i
        ((hXσ i).aggregate_mem hx)
    exact ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩
  have hΩ_conv (x : Fin N → E) (hx : x ∈ G.jointActionSet) : Convex ℝ (Ω x) :=
    convex_pi fun i _ ↦
      G.convex_strategicallyRobustBestResponse hG (hXσ i).isCompact p (ε i) i
        ((hXσ i).aggregate_mem hx)
  have hΩ_closed : GameTheory.HasClosedGraphOn G.jointActionSet G.jointActionSet Ω :=
    GameTheory.HasClosedGraphOn.pi fun i ↦
      (G.hasClosedGraphOn_strategicallyRobustBestResponse hG (hXσ i) hp (hε i) i).comp_continuousOn
        hG.aggregate_continuousOn fun _ hx ↦ (hXσ i).aggregate_mem hx
  obtain ⟨xW, hxW_mem, hxW_fix⟩ :=
    GameTheory.kakutani_fixed_point hG.jointActionSet_nonempty hG.jointActionSet_compact
      hG.jointActionSet_convex hΩ_sub hΩ_ne hΩ_conv hΩ_closed
  refine ⟨xW, hxW_mem, fun i x_i hx_i ↦ ?_⟩
  exact (hxW_fix i (Set.mem_univ i)).2 x_i hx_i

end Existence

section HeterogeneousEquivalentGame

/-- Player-specific dual multiplier upper bound
$M^i := 2 \max_{x^i \in \mathcal{X}^i, \sigma \in \mathcal{X}_\sigma^i}
|J^i(x^i, \sigma)| / (\varepsilon^i)^p$. -/
def heterogeneousDualBound (G : AggregativeGame N E) (Xσ : Fin N → Set E) (p : ℝ)
    (ε : Fin N → ℝ) (i : Fin N) : ℝ :=
  G.dualBound (Xσ i) p (ε i) i

lemma heterogeneousDualBound_def (G : AggregativeGame N E) (Xσ : Fin N → Set E) (p : ℝ)
    (ε : Fin N → ℝ) (i : Fin N) :
    G.heterogeneousDualBound Xσ p ε i = G.dualBound (Xσ i) p (ε i) i :=
  rfl

@[simp]
lemma heterogeneousDualBound_const (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ)
    (i : Fin N) :
    G.heterogeneousDualBound (fun _ ↦ Xσ) p (fun _ ↦ ε) i = G.dualBound Xσ p ε i :=
  rfl

/-- Player-specific augmented action set
$\tilde{\mathcal{X}}_{\varepsilon^i}^i := \mathcal{X}^i \times [0, M^i]$ when aggregate sets and
robustness levels depend on player $i$. -/
def heterogeneousAugmentedActionSet (G : AggregativeGame N E) (Xσ : Fin N → Set E) (p : ℝ)
    (ε : Fin N → ℝ) (i : Fin N) : Set (E × ℝ) :=
  G.augmentedActionSet (Xσ i) p (ε i) i

lemma heterogeneousAugmentedActionSet_def (G : AggregativeGame N E) (Xσ : Fin N → Set E) (p : ℝ)
    (ε : Fin N → ℝ) (i : Fin N) :
    G.heterogeneousAugmentedActionSet Xσ p ε i = G.augmentedActionSet (Xσ i) p (ε i) i :=
  rfl

@[simp, grind =]
lemma mem_heterogeneousAugmentedActionSet_iff {G : AggregativeGame N E} {Xσ : Fin N → Set E}
    {p : ℝ} {ε : Fin N → ℝ} {i : Fin N} {z : E × ℝ} :
    z ∈ G.heterogeneousAugmentedActionSet Xσ p ε i ↔
      z.1 ∈ G.actionSet i ∧ z.2 ∈ Set.Icc 0 (G.heterogeneousDualBound Xσ p ε i) :=
  Iff.rfl

/-- Player-specific augmented cost function
$\tilde{J}_{\varepsilon^i}^i((x^i, \lambda^i), \sigma)$ over $\mathcal{X}_\sigma^i$. -/
def heterogeneousAugmentedCost [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) (i : Fin N) (z : E × ℝ) (σ : E) : ℝ :=
  G.augmentedCost (Xσ i) p (ε i) i z σ

lemma heterogeneousAugmentedCost_def [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) (i : Fin N) (z : E × ℝ) (σ : E) :
    G.heterogeneousAugmentedCost Xσ p ε i z σ = G.augmentedCost (Xσ i) p (ε i) i z σ :=
  rfl

/-- Equivalent finite-dimensional convex aggregative game $\mathcal{G}_{\{\varepsilon^i\}}$ for
player-specific aggregate sets $\mathcal{X}_\sigma^i$ and robustness levels $\varepsilon^i > 0$. -/
def heterogeneousAugmentedGame [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) : AggregativeGame N (E × ℝ) where
  actionSet := G.heterogeneousAugmentedActionSet Xσ p ε
  aggregate := fun z ↦ (G.aggregate (fun i ↦ (z i).1), 0)
  cost := fun i z σ_pair ↦ G.heterogeneousAugmentedCost Xσ p ε i z σ_pair.1

@[simp]
lemma heterogeneousAugmentedGame_actionSet [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) (i : Fin N) :
    (G.heterogeneousAugmentedGame Xσ p ε).actionSet i =
      G.heterogeneousAugmentedActionSet Xσ p ε i :=
  rfl

@[simp]
lemma heterogeneousAugmentedGame_aggregate [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) (z : Fin N → E × ℝ) :
    (G.heterogeneousAugmentedGame Xσ p ε).aggregate z = (G.aggregate (fun i ↦ (z i).1), 0) :=
  rfl

@[simp]
lemma heterogeneousAugmentedGame_cost [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Fin N → Set E) (p : ℝ) (ε : Fin N → ℝ) (i : Fin N) (z σ_pair : E × ℝ) :
    (G.heterogeneousAugmentedGame Xσ p ε).cost i z σ_pair =
      G.heterogeneousAugmentedCost Xσ p ε i z σ_pair.1 :=
  rfl

/-- When all players share $\mathcal{X}_\sigma$ and $\varepsilon$, `heterogeneousAugmentedGame`
reduces to `augmentedGame`. -/
@[simp]
lemma heterogeneousAugmentedGame_const [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε : ℝ) :
    G.heterogeneousAugmentedGame (fun _ ↦ Xσ) p (fun _ ↦ ε) = G.augmentedGame Xσ p ε :=
  rfl

/-- Under `IsConvexAggregativeGame` and player-specific `IsCompactAggregateSpace` with $p \ge 1$
and $\varepsilon^i > 0$, `G.heterogeneousAugmentedGame Xσ p ε` satisfies
`IsConvexAggregativeGame`. -/
theorem isConvexAggregativeGame_heterogeneousAugmentedGame [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Fin N → Set E}
    (hXσ : ∀ i : Fin N, IsCompactAggregateSpace G (Xσ i)) {p : ℝ} (hp : 1 ≤ p)
    {ε : Fin N → ℝ} (hε : ∀ i : Fin N, 0 < ε i) :
    IsConvexAggregativeGame (G.heterogeneousAugmentedGame Xσ p ε) where
  actionSet_nonempty i :=
    (hG.actionSet_nonempty i).prod
      (Set.nonempty_Icc.mpr (G.dualBound_nonneg hG (hXσ i) p (hε i) i))
  actionSet_compact i := (hG.actionSet_compact i).prod isCompact_Icc
  actionSet_convex i := (hG.actionSet_convex i).prod (convex_Icc _ _)
  cost_convex i σ_pair :=
    G.convexOn_augmentedCost hG (hXσ i).isCompact ((hXσ i).nonempty hG) hp (ε i) i σ_pair.1
  aggregate_continuousOn := by
    have hproj : Continuous (fun z : Fin N → E × ℝ ↦ fun i : Fin N ↦ (z i).1) :=
      continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
    have hmaps : Set.MapsTo (fun z : Fin N → E × ℝ ↦ fun i : Fin N ↦ (z i).1)
        (G.heterogeneousAugmentedGame Xσ p ε).jointActionSet G.jointActionSet :=
      fun z hz i hi ↦ (hz i hi).1
    exact (hG.aggregate_continuousOn.comp hproj.continuousOn hmaps).prodMk continuousOn_const
  cost_continuous i :=
    (G.continuous_augmentedCost hG (hXσ i).isCompact ((hXσ i).nonempty hG) hp (ε i) i).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- **Equivalent convex aggregative game characterization for player-specific robustness levels and
aggregate sets**: $x_W$ is a pure heterogeneous strategically robust Wardrop equilibrium of
$\mathcal{G}$ if and only if there exist dual multipliers $\lambda^i \in [0, M^i]$ such that
$((x_W^1, \lambda^1), \ldots, (x_W^N, \lambda^N))$ is a standard pure Wardrop equilibrium of
`G.heterogeneousAugmentedGame Xσ p ε`. -/
theorem isHeterogeneousStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Fin N → Set E}
    (hXσ : ∀ i : Fin N, IsCompactAggregateSpace G (Xσ i)) {p : ℝ} (hp : 1 ≤ p)
    {ε : Fin N → ℝ} (hε : ∀ i : Fin N, 0 < ε i) (xW : Fin N → E) :
    G.IsHeterogeneousStrategicallyRobustWardropEquilibrium Xσ p ε xW ↔
      ∃ lam : Fin N → ℝ,
        (∀ i : Fin N, lam i ∈ Set.Icc 0 (G.heterogeneousDualBound Xσ p ε i)) ∧
        (G.heterogeneousAugmentedGame Xσ p ε).IsWardropEquilibrium (fun i ↦ (xW i, lam i)) := by
  constructor
  · rintro ⟨hxW_mem, hxW_min⟩
    have hσ (i : Fin N) : G.aggregate xW ∈ Xσ i := (hXσ i).aggregate_mem hxW_mem
    choose lam hlam_mem _ _ hworst_eq using fun i : Fin N ↦
      G.exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost hG (hXσ i) hp (hε i) i
        (mem_jointActionSet_iff.mp hxW_mem i) (hσ i)
    refine ⟨lam, hlam_mem, ?_, ?_⟩
    · rw [mem_jointActionSet_iff]
      intro i
      exact ⟨mem_jointActionSet_iff.mp hxW_mem i, hlam_mem i⟩
    · intro i z_i hz_i
      simp only [heterogeneousAugmentedGame_cost, heterogeneousAugmentedGame_aggregate,
        heterogeneousAugmentedCost_def]
      rw [← hworst_eq i]
      exact (hxW_min i z_i.1 hz_i.1).trans
        (G.worstCaseCost_le_augmentedCost hG (hXσ i).isCompact (hσ i) hp (hε i).le i
          z_i.1 hz_i.2.1)
  · rintro ⟨lam, hlam_mem, haug_mem, haug_min⟩
    have hxW_mem : xW ∈ G.jointActionSet :=
      mem_jointActionSet_iff.mpr fun i ↦ (mem_jointActionSet_iff.mp haug_mem i).1
    have hσ (i : Fin N) : G.aggregate xW ∈ Xσ i := (hXσ i).aggregate_mem hxW_mem
    refine ⟨hxW_mem, fun i x_i hx_i ↦ ?_⟩
    obtain ⟨lam', hlam'_mem, -, -, hworst_eq'⟩ :=
      G.exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost hG (hXσ i) hp (hε i) i
        hx_i (hσ i)
    have h1 : G.worstCaseCost (Xσ i) p (ε i) i (xW i) (G.aggregate xW) ≤
        G.augmentedCost (Xσ i) p (ε i) i (xW i, lam i) (G.aggregate xW) :=
      G.worstCaseCost_le_augmentedCost hG (hXσ i).isCompact (hσ i) hp (hε i).le i
        (xW i) (hlam_mem i).1
    have h2 : G.augmentedCost (Xσ i) p (ε i) i (xW i, lam i) (G.aggregate xW) ≤
        G.augmentedCost (Xσ i) p (ε i) i (x_i, lam') (G.aggregate xW) :=
      haug_min i (x_i, lam') ⟨hx_i, hlam'_mem⟩
    exact h1.trans (h2.trans hworst_eq'.symm.le)

end HeterogeneousEquivalentGame

end AggregativeGame

end Papers.arxiv_2604_23669

end

end
