module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Papers.arxiv_2605_12063.LikelihoodRatios
import Papers.arxiv_2605_12063.HellmanCoverConverse
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sion

/-!
# Four-Step Sion Minimax Equality and Main Converse Lower Bound

This module formalizes Lemma 2, its four-step Sion minimax proof in
Section V, and the general converse lower bound of Theorem 1 for arbitrary non-empty closed
convex hypothesis sets $\mathcal{P}_0, \mathcal{P}_1 \subseteq \Delta(\mathcal{X})$ (including
boundary distributions with zeros and infinite likelihood ratios) under standard Lean axioms.

## Main declarations
* `posSimplex`, `convex_posSimplex`, `posSimplex_nonempty`, `mem_posSimplex_iff_forall_pos`:
  the positive-expectation sub-simplices $\Delta_0(\mathcal{X})$ and $\Delta_1(\mathcal{X})$
  (`posSimplex P0` and `posSimplex P1`).
* `advGamma_eq_iSup_posSimplex`, `gammaHC_eq_iSup_posSimplex`: `[0, ∞]`-valued domain-reduction
  identities reducing $\gamma$ and $\gamma_{\mathrm{HC}}(p, q)$ to suprema over
  `posSimplex P1` and `posSimplex P0`.
* `sion_step1_posSimplex`, `sion_step2_posSimplex`, `sion_step3_posSimplex`: the three main
  minimax-swap steps in `ℝ≥0∞`.
* `minimax_gammaRatio`, `gammaBar_eq_advGamma`: Lemma 2, establishing
  $\bar{\gamma}(\mathcal{P}_0, \mathcal{P}_1) =
  \gamma(\mathcal{P}_0, \mathcal{P}_1)$ unconditionally in `ℝ≥0∞`.
* `minimaxRisk_lower_bound`, `minimaxRisk_lower_bound_real`: Theorem 1 converse lower bound,
  showing $P_e^*(S) \ge (1 + \sqrt{\gamma^{S-1}})^{-1}$ for all
  $S \ge 1$.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section III (`\label{thm:error_characterisation}`, lines 240–248):
    `minimaxRisk_lower_bound`, `minimaxRisk_lower_bound_real`.
  - Section V (`\label{sec:converse}`, Lemma 2 `\label{lm:minimax}`,
    Theorem 3 `\label{thm:sion_minimax}`, lines 484–598): `posSimplex`,
    `advGamma_eq_iSup_posSimplex`, `gammaHC_eq_iSup_posSimplex`, `sion_step1_posSimplex`,
    `sion_step2_posSimplex`, `sion_step3_posSimplex`, `Sion.minimax'` (`Mathlib.Topology.Sion`),
    `minimax_gammaRatio`,
    `gammaBar_eq_advGamma`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Positive-Expectation Sub-Simplices `Δ₀(X)` and `Δ₁(X)` -/

/-- For a set `P` of distributions on `X`, `posSimplex P` is the subset of `Δ(X)` whose expectation
under `P` is uniformly bounded away from zero (`Δ₀(X) = posSimplex P0` and
`Δ₁(X) = posSimplex P1`). -/
def posSimplex {X : Type*} [Fintype X] (P : Set (X → ℝ)) : Set (X → ℝ) :=
  {f ∈ probSimplex X | ∃ c > 0, ∀ r ∈ P, c ≤ distExpect r f}

theorem posSimplex_def {X : Type*} [Fintype X] (P : Set (X → ℝ)) :
    posSimplex P = {f ∈ probSimplex X | ∃ c > 0, ∀ r ∈ P, c ≤ distExpect r f} := by rfl

/-- Every element of `posSimplex P` lies in `probSimplex X`. -/
theorem posSimplex_subset_probSimplex {X : Type*} [Fintype X] (P : Set (X → ℝ)) :
    posSimplex P ⊆ probSimplex X := fun _ hf ↦ hf.1

/-- `posSimplex P` is convex over `ℝ`. -/
theorem convex_posSimplex {X : Type*} [Fintype X] (P : Set (X → ℝ)) :
    Convex ℝ (posSimplex P) := by
  rintro f₁ ⟨hf₁_prob, c₁, hc₁, hf₁⟩ f₂ ⟨hf₂_prob, c₂, hc₂, hf₂⟩ a b ha hb hab
  refine ⟨convex_probSimplex X hf₁_prob hf₂_prob ha hb hab, min c₁ c₂, lt_min hc₁ hc₂,
    fun r hr ↦ ?_⟩
  rw [distExpect_add, distExpect_smul, distExpect_smul]
  have h1 : a * min c₁ c₂ ≤ a * distExpect r f₁ :=
    mul_le_mul_of_nonneg_left ((min_le_left c₁ c₂).trans (hf₁ r hr)) ha
  have h2 : b * min c₁ c₂ ≤ b * distExpect r f₂ :=
    mul_le_mul_of_nonneg_left ((min_le_right c₁ c₂).trans (hf₂ r hr)) hb
  calc
    min c₁ c₂ = (a + b) * min c₁ c₂ := by rw [hab, one_mul]
    _ = a * min c₁ c₂ + b * min c₁ c₂ := add_mul a b (min c₁ c₂)
    _ ≤ a * distExpect r f₁ + b * distExpect r f₂ := add_le_add h1 h2

/-- On a non-empty alphabet `X`, `posSimplex P` is non-empty whenever `P ⊆ Δ(X)` (witnessed by the
uniform distribution `(card X)⁻¹`). -/
theorem posSimplex_nonempty {X : Type*} [Fintype X] [Nonempty X] {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) : (posSimplex P).Nonempty := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ (Fintype.card X : ℝ)⁻¹, uniformDist_mem_probSimplex.1,
    (Fintype.card X : ℝ)⁻¹, inv_pos.mpr hcard, fun r hr ↦ ?_⟩
  rw [distExpect_const (hP hr)]

/-- On a compact hypothesis set `P`, `f ∈ posSimplex P` if and only if `f ∈ Δ(X)` and
`0 < distExpect r f` for all `r ∈ P`. -/
theorem mem_posSimplex_iff_forall_pos {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) {f : X → ℝ} :
    f ∈ posSimplex P ↔ f ∈ probSimplex X ∧ ∀ r ∈ P, 0 < distExpect r f := by
  refine ⟨fun ⟨hf, c, hc, hall⟩ ↦ ⟨hf, fun r hr ↦ lt_of_lt_of_le hc (hall r hr)⟩,
    fun ⟨hf, hall⟩ ↦ ?_⟩
  obtain ⟨r₀, hr₀, hmin⟩ :=
    hP.isCompact.exists_isMinOn hP.nonempty (continuous_distExpect_left f).continuousOn
  exact ⟨hf, distExpect r₀ f, hall r₀ hr₀, fun r hr ↦ hmin hr⟩

private theorem distExpect_pos_of_mem_posSimplex {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    {f r : X → ℝ} (hf : f ∈ posSimplex P) (hr : r ∈ P) : 0 < distExpect r f := by
  rcases hf with ⟨_, c, hc, hall⟩
  exact lt_of_lt_of_le hc (hall r hr)

private theorem ennrealExpect_ne_zero_of_mem_posSimplex {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    {f r : X → ℝ} (hf : f ∈ posSimplex P) (hr : r ∈ P) : ennrealExpect r f ≠ 0 := by
  rw [ennrealExpect_def]
  exact (ENNReal.ofReal_pos.mpr (distExpect_pos_of_mem_posSimplex hf hr)).ne'

/-! ### Section 2: Domain-Reduction Identities on `ℝ≥0∞` -/

private theorem half_smul_mem_validWeightPairs {X : Type*} [Fintype X]
    {f g : X → ℝ} (hf : f ∈ probSimplex X) (hg : g ∈ probSimplex X) :
    ((1 / 2 : ℝ) • f, (1 / 2 : ℝ) • g) ∈ validWeightPairs X := by
  rw [mem_validWeightPairs_iff]
  refine ⟨fun x ↦ mul_nonneg (by norm_num) (hf.nonneg x),
    fun x ↦ mul_nonneg (by norm_num) (hg.nonneg x), fun x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]; linarith [hf.le_one x, hg.le_one x]

/-- Domain reduction: for hypothesis sets `P₀, P₁ ⊆ Δ(X)`, `advGamma P0 P1` coincides with the
supremum over `f ∈ posSimplex P1` and `g ∈ posSimplex P0`. -/
theorem advGamma_eq_iSup_posSimplex {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    advGamma P0 P1 =
      ⨆ f ∈ posSimplex P1, ⨆ g ∈ posSimplex P0, ⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio f g p q := by
  refine le_antisymm ?_ ?_
  · rw [advGamma_def]
    refine iSup₂_le fun fg hfg ↦ ?_
    rw [mem_validWeightPairs_iff] at hfg
    rcases hfg with ⟨hf₁_nn, hg₁_nn, _⟩
    by_cases hq_pos : ∀ q ∈ P1, 0 < distExpect q fg.1
    · by_cases hp_pos : ∀ p ∈ P0, 0 < distExpect p fg.2
      · rcases hP1.nonempty with ⟨q₀, hq₀⟩
        rcases hP0.nonempty with ⟨p₀, hp₀⟩
        have hs₁_pos : 0 < ∑ x, fg.1 x := by
          by_contra hnot
          have hs0 : ∑ x, fg.1 x = 0 :=
            le_antisymm (not_lt.mp hnot) (sum_nonneg fun x _ ↦ hf₁_nn x)
          have hf0 : fg.1 = 0 := by
            ext x
            exact le_antisymm
              ((single_le_sum (fun y _ ↦ hf₁_nn y) (mem_univ x)).trans hs0.le) (hf₁_nn x)
          have h0 := hq_pos q₀ hq₀; rw [hf0, distExpect_zero] at h0; exact lt_irrefl 0 h0
        have hs₂_pos : 0 < ∑ x, fg.2 x := by
          by_contra hnot
          have hs0 : ∑ x, fg.2 x = 0 :=
            le_antisymm (not_lt.mp hnot) (sum_nonneg fun x _ ↦ hg₁_nn x)
          have hg0 : fg.2 = 0 := by
            ext x
            exact le_antisymm
              ((single_le_sum (fun y _ ↦ hg₁_nn y) (mem_univ x)).trans hs0.le) (hg₁_nn x)
          have h0 := hp_pos p₀ hp₀; rw [hg0, distExpect_zero] at h0; exact lt_irrefl 0 h0
        let f : X → ℝ := (∑ x, fg.1 x)⁻¹ • fg.1
        let g : X → ℝ := (∑ x, fg.2 x)⁻¹ • fg.2
        have hf_prob : f ∈ probSimplex X := by
          rw [mem_probSimplex_iff, isProbDist_iff]
          refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hs₁_pos.le) (hf₁_nn x), ?_⟩
          simp only [f, Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hs₁_pos.ne']
        have hg_prob : g ∈ probSimplex X := by
          rw [mem_probSimplex_iff, isProbDist_iff]
          refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hs₂_pos.le) (hg₁_nn x), ?_⟩
          simp only [g, Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hs₂_pos.ne']
        have hf_pos : f ∈ posSimplex P1 := by
          rw [mem_posSimplex_iff_forall_pos hP1]
          refine ⟨hf_prob, fun q hq ↦ ?_⟩
          dsimp [f]; rw [distExpect_smul]; exact mul_pos (inv_pos.mpr hs₁_pos) (hq_pos q hq)
        have hg_pos : g ∈ posSimplex P0 := by
          rw [mem_posSimplex_iff_forall_pos hP0]
          refine ⟨hg_prob, fun p hp ↦ ?_⟩
          dsimp [g]; rw [distExpect_smul]; exact mul_pos (inv_pos.mpr hs₂_pos) (hp_pos p hp)
        refine le_iSup₂_of_le f hf_pos (le_iSup₂_of_le g hg_pos ?_)
        rw [gammaObj_def]
        refine le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
        dsimp [f, g]
        rw [gammaRatio_smul (inv_pos.mpr hs₁_pos) (inv_pos.mpr hs₂_pos)]
        exact (biInf_le _ hp).trans (biInf_le _ hq)
      · push Not at hp_pos
        rcases hp_pos with ⟨p₀, hp₀, hp₀_le⟩
        rcases hP1.nonempty with ⟨q₀, hq₀⟩
        have hzero : ennrealExpect p₀ fg.2 = 0 := by
          rw [ennrealExpect_def]; exact ENNReal.ofReal_eq_zero.mpr hp₀_le
        have hobj0 : gammaObj P0 P1 fg.1 fg.2 ≤ 0 := by
          rw [gammaObj_def]
          calc
            (⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio fg.1 fg.2 p q) ≤ gammaRatio fg.1 fg.2 p₀ q₀ :=
              (biInf_le _ hp₀).trans (biInf_le _ hq₀)
            _ = 0 := by simp [gammaRatio_def, hzero]
        exact hobj0.trans zero_le
    · push Not at hq_pos
      rcases hq_pos with ⟨q₀, hq₀, hq₀_le⟩
      rcases hP0.nonempty with ⟨p₀, hp₀⟩
      have hzero : ennrealExpect q₀ fg.1 = 0 := by
        rw [ennrealExpect_def]; exact ENNReal.ofReal_eq_zero.mpr hq₀_le
      have hobj0 : gammaObj P0 P1 fg.1 fg.2 ≤ 0 := by
        rw [gammaObj_def]
        calc
          (⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio fg.1 fg.2 p q) ≤ gammaRatio fg.1 fg.2 p₀ q₀ :=
            (biInf_le _ hp₀).trans (biInf_le _ hq₀)
          _ = 0 := by simp [gammaRatio_def, hzero]
      exact hobj0.trans zero_le
  · refine iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ ?_
    let fg : (X → ℝ) × (X → ℝ) := ((1 / 2 : ℝ) • f, (1 / 2 : ℝ) • g)
    have hfg : fg ∈ validWeightPairs X := half_smul_mem_validWeightPairs hf.1 hg.1
    rw [advGamma_def]
    refine le_iSup₂_of_le fg hfg ?_
    rw [gammaObj_def]
    refine le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
    dsimp [fg]
    rw [gammaRatio_smul (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (biInf_le _ hp).trans (biInf_le _ hq)

/-- For any hypothesis sets `P₀, P₁ ⊆ Δ(X)` and any pair `p ∈ P₀`, `q ∈ P₁`, `gammaHC p q` equals
the supremum of `gammaRatio f g p q` over `f ∈ posSimplex P1` and `g ∈ posSimplex P0`. -/
theorem gammaHC_eq_iSup_posSimplex {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {p q : X → ℝ} (hp : p ∈ P0) (hq : q ∈ P1) :
    gammaHC p q = ⨆ f ∈ posSimplex P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q := by
  have hp_prob : IsProbDist p := hP0.isProbDist hp
  have hq_prob : IsProbDist q := hP1.isProbDist hq
  have : Nonempty X := hp_prob.nonempty
  refine le_antisymm ?_ ?_
  · classical
    obtain ⟨xPlus, _, hxPlus⟩ :=
      exists_max_image univ (extLikelihoodRatio p q) univ_nonempty
    obtain ⟨xMinus, _, hxMinus⟩ :=
      exists_max_image univ (extLikelihoodRatio q p) univ_nonempty
    have hsup1 : (⨆ x : X, extLikelihoodRatio p q x) = extLikelihoodRatio p q xPlus :=
      le_antisymm (iSup_le fun y ↦ hxPlus y (mem_univ y)) (le_iSup _ xPlus)
    have hsup2 : (⨆ x : X, extLikelihoodRatio q p x) = extLikelihoodRatio q p xMinus :=
      le_antisymm (iSup_le fun y ↦ hxMinus y (mem_univ y)) (le_iSup _ xMinus)
    have hL₁_ge1 : 1 ≤ extLikelihoodRatio p q xPlus :=
      hsup1 ▸ one_le_iSup_extLikelihoodRatio hp_prob hq_prob
    have hL₂_ge1 : 1 ≤ extLikelihoodRatio q p xMinus :=
      hsup2 ▸ one_le_iSup_extLikelihoodRatio hq_prob hp_prob
    have hq_xPlus_pos : 0 < q xPlus := by
      by_contra hnot
      rw [extLikelihoodRatio_def, le_antisymm (not_lt.mp hnot) (hq_prob.nonneg xPlus),
        ENNReal.ofReal_zero, ENNReal.zero_div] at hL₁_ge1
      exact not_le_of_gt zero_lt_one hL₁_ge1
    have hp_xMinus_pos : 0 < p xMinus := by
      by_contra hnot
      rw [extLikelihoodRatio_def, le_antisymm (not_lt.mp hnot) (hp_prob.nonneg xMinus),
        ENNReal.ofReal_zero, ENNReal.zero_div] at hL₂_ge1
      exact not_le_of_gt zero_lt_one hL₂_ge1
    let cX : ℝ := (Fintype.card X : ℝ)⁻¹
    have hcX_pos : 0 < cX := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    let u : X → ℝ := fun _ ↦ cX
    have hu_prob : u ∈ probSimplex X := uniformDist_mem_probSimplex.1
    let dirac : X → X → ℝ := fun z x ↦ if x = z then 1 else 0
    have hdirac_prob : ∀ z : X, dirac z ∈ probSimplex X := fun z ↦ by
      rw [mem_probSimplex_iff, isProbDist_iff]
      refine ⟨fun x ↦ by dsimp [dirac]; split_ifs <;> norm_num, by simp [dirac]⟩
    have hdirac_exp : ∀ (r : X → ℝ) (z : X), distExpect r (dirac z) = r z := fun r z ↦ by
      simp [distExpect_def, dirac]
    let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
    have hε_lt1 : ∀ n : ℕ, ε n < 1 := fun n ↦
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let fSeq : ℕ → X → ℝ := fun n ↦ (1 - ε n) • dirac xPlus + ε n • u
    let gSeq : ℕ → X → ℝ := fun n ↦ (1 - ε n) • dirac xMinus + ε n • u
    have h_pert_mem : ∀ (P : Set (X → ℝ)) (hP_sub : P ⊆ probSimplex X) (z : X) (n : ℕ),
        (1 - ε n) • dirac z + ε n • u ∈ posSimplex P := by
      intro P hP_sub z n
      have hprob : (1 - ε n) • dirac z + ε n • u ∈ probSimplex X :=
        convex_probSimplex X (hdirac_prob z) hu_prob
          (sub_nonneg.mpr (hε_lt1 n).le) (hε_pos n).le (sub_add_cancel 1 (ε n))
      refine ⟨hprob, ε n * cX, mul_pos (hε_pos n) hcX_pos, fun r hr ↦ ?_⟩
      rw [distExpect_add, distExpect_smul, distExpect_smul, hdirac_exp,
        distExpect_const (hP_sub hr)]
      linarith [mul_nonneg (sub_nonneg.mpr (hε_lt1 n).le) ((hP_sub hr).nonneg z)]
    have h_exp_tendsto : ∀ (r : X → ℝ) (hr_prob : IsProbDist r) (z : X),
        Tendsto (fun n ↦ ennrealExpect r ((1 - ε n) • dirac z + ε n • u)) atTop
          (𝓝 (ENNReal.ofReal (r z))) := by
      intro r hr_prob z
      have hreal : Tendsto (fun n ↦ distExpect r ((1 - ε n) • dirac z + ε n • u)) atTop
          (𝓝 (r z)) := by
        have h_eq : (fun n ↦ distExpect r ((1 - ε n) • dirac z + ε n • u)) =
            fun n ↦ (1 - ε n) * r z + ε n * cX := by
          ext n
          rw [distExpect_add, distExpect_smul, distExpect_smul, hdirac_exp,
            distExpect_const hr_prob]
        rw [h_eq]
        have hlim : (1 - (0 : ℝ)) * r z + 0 * cX = r z := by ring
        conv_rhs => rw [← hlim]
        exact ((tendsto_const_nhds.sub hε_tendsto).mul tendsto_const_nhds).add
          (hε_tendsto.mul tendsto_const_nhds)
      simp_rw [ennrealExpect_def]
      exact (ENNReal.continuous_ofReal.tendsto (r z)).comp hreal
    have h_fac1 : Tendsto (fun n ↦ ennrealExpect q (fSeq n) / ennrealExpect p (fSeq n)) atTop
        (𝓝 (extLikelihoodRatio p q xPlus)) := by
      rw [extLikelihoodRatio_def]
      exact ENNReal.Tendsto.div (h_exp_tendsto q hq_prob xPlus)
        (Or.inl (ENNReal.ofReal_pos.mpr hq_xPlus_pos).ne')
        (h_exp_tendsto p hp_prob xPlus) (Or.inl ENNReal.ofReal_ne_top)
    have h_fac2 : Tendsto (fun n ↦ ennrealExpect p (gSeq n) / ennrealExpect q (gSeq n)) atTop
        (𝓝 (extLikelihoodRatio q p xMinus)) := by
      rw [extLikelihoodRatio_def]
      exact ENNReal.Tendsto.div (h_exp_tendsto p hp_prob xMinus)
        (Or.inl (ENNReal.ofReal_pos.mpr hp_xMinus_pos).ne')
        (h_exp_tendsto q hq_prob xMinus) (Or.inl ENNReal.ofReal_ne_top)
    have h_lim : Tendsto (fun n ↦ gammaRatio (fSeq n) (gSeq n) p q) atTop (𝓝 (gammaHC p q)) := by
      have h_eq : (fun n ↦ gammaRatio (fSeq n) (gSeq n) p q) =
          fun n ↦ (ennrealExpect q (fSeq n) / ennrealExpect p (fSeq n)) *
            (ennrealExpect p (gSeq n) / ennrealExpect q (gSeq n)) := by
        ext n; exact gammaRatio_eq_mul_lr (fSeq n) (gSeq n) p q
      rw [h_eq, gammaHC_def, hsup1, hsup2]
      exact ENNReal.Tendsto.mul h_fac1
        (Or.inl (lt_of_lt_of_le zero_lt_one hL₁_ge1).ne')
        h_fac2
        (Or.inl (lt_of_lt_of_le zero_lt_one hL₂_ge1).ne')
    refine le_of_tendsto h_lim (Filter.Eventually.of_forall fun n ↦ ?_)
    exact le_iSup₂_of_le (fSeq n) (h_pert_mem P1 hP1.subset_probSimplex xPlus n)
      (le_iSup₂_of_le (gSeq n) (h_pert_mem P0 hP0.subset_probSimplex xMinus n) le_rfl)
  · refine iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ ?_
    have hfg : ((1 / 2 : ℝ) • f, (1 / 2 : ℝ) • g) ∈ validWeightPairs X :=
      half_smul_mem_validWeightPairs hf.1 hg.1
    rw [← gammaRatio_smul (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) f g p q]
    exact gammaRatio_le_gammaHC hp_prob.nonneg hq_prob.nonneg hfg

/-! ### Section 3: Continuity, Quasiconvexity, Quasiconcavity, and Sion Swaps in `ℝ≥0∞` -/

private theorem continuous_ennrealExpect_left {X : Type*} [Fintype X] (f : X → ℝ) :
    Continuous fun p : X → ℝ ↦ ennrealExpect p f := by
  simp_rw [ennrealExpect_def]
  exact ENNReal.continuous_ofReal.comp (continuous_distExpect_left f)

private theorem continuous_ennrealExpect_right {X : Type*} [Fintype X] (p : X → ℝ) :
    Continuous fun f : X → ℝ ↦ ennrealExpect p f := by
  simp_rw [ennrealExpect_def]
  exact ENNReal.continuous_ofReal.comp (continuous_distExpect_right p)

private theorem continuousOn_ennreal_div {α : Type*} [TopologicalSpace α] {s : Set α}
    {u v : α → ℝ≥0∞} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hu_ne0 : ∀ x ∈ s, u x ≠ 0) (hu_top : ∀ x ∈ s, u x ≠ ⊤) :
    ContinuousOn (fun x ↦ u x / v x) s := fun x hx ↦
  ENNReal.Tendsto.div (hu x hx) (Or.inl (hu_ne0 x hx)) (hv x hx) (Or.inr (hu_top x hx))

private theorem continuousOn_gammaRatio_p {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {f g q : X → ℝ} (hf : f ∈ posSimplex P1) (hg : g ∈ posSimplex P0) (hq : q ∈ P1) :
    ContinuousOn (fun p ↦ gammaRatio f g p q) P0 := by
  simp_rw [gammaRatio_def]
  refine continuousOn_ennreal_div
    ((continuous_const.ennreal_mul (continuous_ennrealExpect_left g)
      (fun p ↦ Or.inr (ennrealExpect_ne_top p g))
      (fun _ ↦ Or.inr (ennrealExpect_ne_top q f)))).continuousOn
    ((continuous_const.ennreal_mul (continuous_ennrealExpect_left f)
      (fun p ↦ Or.inr (ennrealExpect_ne_top p f))
      (fun _ ↦ Or.inr (ennrealExpect_ne_top q g)))).continuousOn
    (fun p hp ↦ mul_ne_zero (ennrealExpect_ne_zero_of_mem_posSimplex hf hq)
      (ennrealExpect_ne_zero_of_mem_posSimplex hg hp))
    (fun p _ ↦ ENNReal.mul_ne_top (ennrealExpect_ne_top q f) (ennrealExpect_ne_top p g))

private theorem continuousOn_gammaRatio_q {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {f g p : X → ℝ} (hf : f ∈ posSimplex P1) (hg : g ∈ posSimplex P0) (hp : p ∈ P0) :
    ContinuousOn (fun q ↦ gammaRatio f g p q) P1 := by
  simp_rw [gammaRatio_def]
  refine continuousOn_ennreal_div
    (((continuous_ennrealExpect_left f).ennreal_mul continuous_const
      (fun _ ↦ Or.inr (ennrealExpect_ne_top p g))
      (fun q ↦ Or.inr (ennrealExpect_ne_top q f)))).continuousOn
    (((continuous_ennrealExpect_left g).ennreal_mul continuous_const
      (fun _ ↦ Or.inr (ennrealExpect_ne_top p f))
      (fun q ↦ Or.inr (ennrealExpect_ne_top q g)))).continuousOn
    (fun q hq ↦ mul_ne_zero (ennrealExpect_ne_zero_of_mem_posSimplex hf hq)
      (ennrealExpect_ne_zero_of_mem_posSimplex hg hp))
    (fun q _ ↦ ENNReal.mul_ne_top (ennrealExpect_ne_top q f) (ennrealExpect_ne_top p g))

private theorem continuousOn_gammaRatio_g {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {f p q : X → ℝ} (hf : f ∈ posSimplex P1) (hp : p ∈ P0) (hq : q ∈ P1) :
    ContinuousOn (fun g ↦ gammaRatio f g p q) (posSimplex P0) := by
  simp_rw [gammaRatio_def]
  refine continuousOn_ennreal_div
    ((continuous_const.ennreal_mul (continuous_ennrealExpect_right p)
      (fun g ↦ Or.inr (ennrealExpect_ne_top p g))
      (fun _ ↦ Or.inr (ennrealExpect_ne_top q f)))).continuousOn
    (((continuous_ennrealExpect_right q).ennreal_mul continuous_const
      (fun _ ↦ Or.inr (ennrealExpect_ne_top p f))
      (fun g ↦ Or.inr (ennrealExpect_ne_top q g)))).continuousOn
    (fun g hg ↦ mul_ne_zero (ennrealExpect_ne_zero_of_mem_posSimplex hf hq)
      (ennrealExpect_ne_zero_of_mem_posSimplex hg hp))
    (fun g _ ↦ ENNReal.mul_ne_top (ennrealExpect_ne_top q f) (ennrealExpect_ne_top p g))

private theorem quasiconvexOn_ennreal_linear_div {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {u v : E → ℝ}
    (hu : ∀ x y : E, ∀ a b : ℝ, u (a • x + b • y) = a * u x + b * u y)
    (hv : ∀ x y : E, ∀ a b : ℝ, v (a • x + b • y) = a * v x + b * v y)
    (hu_nn : ∀ x ∈ s, 0 ≤ u x) (hv_nn : ∀ x ∈ s, 0 ≤ v x) :
    QuasiconvexOn ℝ s (fun x ↦ ENNReal.ofReal (u x) / ENNReal.ofReal (v x)) := by
  intro r x hx y hy a b ha hb hab
  have hmem : a • x + b • y ∈ s := hs hx.1 hy.1 ha hb hab
  refine ⟨hmem, ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  by_cases hr : r = ⊤
  · rw [hr]; exact le_top
  · let c : ℝ := r.toReal
    have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
    have hr_eq : r = ENNReal.ofReal c := (ENNReal.ofReal_toReal hr).symm
    have h_iff : ∀ z ∈ s, ENNReal.ofReal (u z) / ENNReal.ofReal (v z) ≤ r ↔ u z ≤ c * v z := by
      intro z hz; rw [hr_eq]
      by_cases hv0 : v z = 0
      · by_cases hu0 : u z = 0
        · simp [hu0, hv0]
        · have hupos : 0 < u z := lt_of_le_of_ne (hu_nn z hz) (Ne.symm hu0)
          rw [hv0, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr hupos).ne', mul_zero]
          exact ⟨fun htop ↦ False.elim (ENNReal.ofReal_ne_top (top_unique htop)),
            fun hle ↦ False.elim (not_lt_of_ge hle hupos)⟩
      · have hvpos : 0 < v z := lt_of_le_of_ne (hv_nn z hz) (Ne.symm hv0)
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hvpos).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hc_nn,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_nn hvpos.le)]
    have hx_le : u x ≤ c * v x := (h_iff x hx.1).mp hx.2
    have hy_le : u y ≤ c * v y := (h_iff y hy.1).mp hy.2
    exact (h_iff _ hmem).mpr (by rw [hu x y a b, hv x y a b]; nlinarith)

private theorem quasiconcaveOn_ennreal_linear_div {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {u v : E → ℝ}
    (hu : ∀ x y : E, ∀ a b : ℝ, u (a • x + b • y) = a * u x + b * u y)
    (hv : ∀ x y : E, ∀ a b : ℝ, v (a • x + b • y) = a * v x + b * v y)
    (hu_pos : ∀ x ∈ s, 0 < u x) (hv_nn : ∀ x ∈ s, 0 ≤ v x) :
    QuasiconcaveOn ℝ s (fun x ↦ ENNReal.ofReal (u x) / ENNReal.ofReal (v x)) := by
  intro r x hx y hy a b ha hb hab
  have hmem : a • x + b • y ∈ s := hs hx.1 hy.1 ha hb hab
  refine ⟨hmem, ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  by_cases hr0 : r = 0
  · rw [hr0]; exact zero_le
  · by_cases hr_top : r = ⊤
    · rw [hr_top] at hx hy ⊢
      have hv_zero : ∀ z ∈ s, ⊤ ≤ ENNReal.ofReal (u z) / ENNReal.ofReal (v z) → v z = 0 := by
        intro z hz htop
        by_contra hvz
        have hvpos : 0 < v z := lt_of_le_of_ne (hv_nn z hz) (Ne.symm hvz)
        rw [← ENNReal.ofReal_div_of_pos hvpos] at htop
        exact ENNReal.ofReal_ne_top (top_unique htop)
      have hv_comb : v (a • x + b • y) = 0 := by
        rw [hv x y a b, hv_zero x hx.1 hx.2, hv_zero y hy.1 hy.2]
        ring
      rw [hv_comb, ENNReal.ofReal_zero,
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hu_pos _ hmem)).ne']
    · let c : ℝ := r.toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hr0 hr_top
      have hr_eq : r = ENNReal.ofReal c := (ENNReal.ofReal_toReal hr_top).symm
      have h_iff : ∀ z ∈ s, r ≤ ENNReal.ofReal (u z) / ENNReal.ofReal (v z) ↔ c * v z ≤ u z := by
        intro z hz
        rw [hr_eq]
        by_cases hv0 : v z = 0
        · rw [hv0, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hu_pos z hz)).ne', mul_zero]
          exact ⟨fun _ ↦ (hu_pos z hz).le, fun _ ↦ le_top⟩
        · have hvpos : 0 < v z := lt_of_le_of_ne (hv_nn z hz) (Ne.symm hv0)
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hvpos).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hc_pos.le,
            ENNReal.ofReal_le_ofReal_iff (hu_pos z hz).le]
      have hx_le : c * v x ≤ u x := (h_iff x hx.1).mp hx.2
      have hy_le : c * v y ≤ u y := (h_iff y hy.1).mp hy.2
      exact (h_iff _ hmem).mpr (by rw [hu x y a b, hv x y a b]; nlinarith)

private theorem quasiconvexOn_mono_comp {E β γ : Type*} [AddCommGroup E] [Module ℝ E]
    [LinearOrder β] [Preorder γ] {s : Set E} {φ : E → β} {ψ : β → γ}
    (hφ : QuasiconvexOn ℝ s φ) (hψ : Monotone ψ) :
    QuasiconvexOn ℝ s (fun x ↦ ψ (φ x)) := by
  intro r x hx y hy a b ha hb hab
  rcases le_total (φ x) (φ y) with hxy | hyx
  · have hstep := hφ (φ y) ⟨hx.1, hxy⟩ ⟨hy.1, le_rfl⟩ ha hb hab
    exact ⟨hstep.1, (hψ hstep.2).trans hy.2⟩
  · have hstep := hφ (φ x) ⟨hx.1, le_rfl⟩ ⟨hy.1, hyx⟩ ha hb hab
    exact ⟨hstep.1, (hψ hstep.2).trans hx.2⟩

private theorem quasiconcaveOn_mono_comp {E β γ : Type*} [AddCommGroup E] [Module ℝ E]
    [LinearOrder β] [Preorder γ] {s : Set E} {φ : E → β} {ψ : β → γ}
    (hφ : QuasiconcaveOn ℝ s φ) (hψ : Monotone ψ) :
    QuasiconcaveOn ℝ s (fun x ↦ ψ (φ x)) := by
  intro r x hx y hy a b ha hb hab
  rcases le_total (φ x) (φ y) with hxy | hyx
  · have hstep := hφ (φ x) ⟨hx.1, le_rfl⟩ ⟨hy.1, hxy⟩ ha hb hab
    exact ⟨hstep.1, hx.2.trans (hψ hstep.2)⟩
  · have hstep := hφ (φ y) ⟨hx.1, hyx⟩ ⟨hy.1, le_rfl⟩ ha hb hab
    exact ⟨hstep.1, hy.2.trans (hψ hstep.2)⟩

private theorem quasiconvexOn_biSup {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Set ι} {f : ι → E → ℝ≥0∞}
    (hf : ∀ i ∈ t, QuasiconvexOn ℝ s (f i)) : QuasiconvexOn ℝ s (fun x ↦ ⨆ i ∈ t, f i x) := by
  intro r x hx y hy a b ha hb hab
  refine ⟨hs hx.1 hy.1 ha hb hab, iSup₂_le fun i hi ↦ ?_⟩
  exact (hf i hi r ⟨hx.1, (le_iSup₂_of_le i hi le_rfl).trans hx.2⟩
    ⟨hy.1, (le_iSup₂_of_le i hi le_rfl).trans hy.2⟩ ha hb hab).2

private theorem quasiconcaveOn_biInf {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Set ι} {f : ι → E → ℝ≥0∞}
    (hf : ∀ i ∈ t, QuasiconcaveOn ℝ s (f i)) : QuasiconcaveOn ℝ s (fun x ↦ ⨅ i ∈ t, f i x) := by
  intro r x hx y hy a b ha hb hab
  refine ⟨hs hx.1 hy.1 ha hb hab, le_iInf₂ fun i hi ↦ ?_⟩
  exact (hf i hi r ⟨hx.1, hx.2.trans (iInf₂_le i hi)⟩
    ⟨hy.1, hy.2.trans (iInf₂_le i hi)⟩ ha hb hab).2

private theorem quasiconvexOn_congr {E β : Type*} [AddCommGroup E] [Module ℝ E] [Preorder β]
    {s : Set E} {f₁ f₂ : E → β} (hf : QuasiconvexOn ℝ s f₁) (heq : ∀ x ∈ s, f₁ x = f₂ x) :
    QuasiconvexOn ℝ s f₂ := fun r ↦ by
  have hset : {x ∈ s | f₂ x ≤ r} = {x ∈ s | f₁ x ≤ r} := by
    ext x; simp only [Set.mem_sep_iff]; exact and_congr_right fun hx ↦ by rw [heq x hx]
  rw [hset]; exact hf r

private theorem quasiconcaveOn_congr {E β : Type*} [AddCommGroup E] [Module ℝ E] [Preorder β]
    {s : Set E} {f₁ f₂ : E → β} (hf : QuasiconcaveOn ℝ s f₁) (heq : ∀ x ∈ s, f₁ x = f₂ x) :
    QuasiconcaveOn ℝ s f₂ := fun r ↦ by
  have hset : {x ∈ s | r ≤ f₂ x} = {x ∈ s | r ≤ f₁ x} := by
    ext x; simp only [Set.mem_sep_iff]; exact and_congr_right fun hx ↦ by rw [heq x hx]
  rw [hset]; exact hf r

private theorem lowerSemicontinuousOn_congr {E β : Type*} [TopologicalSpace E] [Preorder β]
    {s : Set E} {f₁ f₂ : E → β} (hf : LowerSemicontinuousOn f₁ s)
    (heq : ∀ x ∈ s, f₁ x = f₂ x) : LowerSemicontinuousOn f₂ s := by
  intro x hx r hr
  rw [← heq x hx] at hr
  filter_upwards [hf x hx r hr, self_mem_nhdsWithin] with y hy hys
  rwa [← heq y hys]

private theorem upperSemicontinuousOn_congr {E β : Type*} [TopologicalSpace E] [Preorder β]
    {s : Set E} {f₁ f₂ : E → β} (hf : UpperSemicontinuousOn f₁ s)
    (heq : ∀ x ∈ s, f₁ x = f₂ x) : UpperSemicontinuousOn f₂ s :=
  lowerSemicontinuousOn_congr (β := βᵒᵈ) hf heq

private theorem qconv_gammaRatio_p {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) {f g : X → ℝ} (hf : f ∈ posSimplex P1) (hg : g ∈ posSimplex P0)
    (q : X → ℝ) : QuasiconvexOn ℝ P0 (fun p ↦ gammaRatio f g p q) := by
  have hbase : QuasiconvexOn ℝ P0 (fun p ↦ ennrealExpect p g / ennrealExpect p f) := by
    simp_rw [ennrealExpect_def]
    exact quasiconvexOn_ennreal_linear_div hP0.convex
      (fun x y a b ↦ by rw [distExpect_add_left, distExpect_smul_left, distExpect_smul_left])
      (fun x y a b ↦ by rw [distExpect_add_left, distExpect_smul_left, distExpect_smul_left])
      (fun p hp ↦ distExpect_nonneg (hP0.isProbDist hp).nonneg hg.1.nonneg)
      (fun p hp ↦ distExpect_nonneg (hP0.isProbDist hp).nonneg hf.1.nonneg)
  have hcomp := quasiconvexOn_mono_comp hbase
    (fun z₁ z₂ hz ↦ mul_le_mul' (le_refl (ennrealExpect q f / ennrealExpect q g)) hz)
  exact quasiconvexOn_congr hcomp fun p _ ↦ (gammaRatio_eq_mul_hyp f g p q).symm

private theorem qconv_gammaRatio_q {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP1 : IsHypothesisSet P1) {f g : X → ℝ} (hf : f ∈ posSimplex P1) (hg : g ∈ posSimplex P0)
    (p : X → ℝ) : QuasiconvexOn ℝ P1 (fun q ↦ gammaRatio f g p q) := by
  have hbase : QuasiconvexOn ℝ P1 (fun q ↦ ennrealExpect q f / ennrealExpect q g) := by
    simp_rw [ennrealExpect_def]
    exact quasiconvexOn_ennreal_linear_div hP1.convex
      (fun x y a b ↦ by rw [distExpect_add_left, distExpect_smul_left, distExpect_smul_left])
      (fun x y a b ↦ by rw [distExpect_add_left, distExpect_smul_left, distExpect_smul_left])
      (fun q hq ↦ distExpect_nonneg (hP1.isProbDist hq).nonneg hf.1.nonneg)
      (fun q hq ↦ distExpect_nonneg (hP1.isProbDist hq).nonneg hg.1.nonneg)
  have hcomp := quasiconvexOn_mono_comp hbase
    (fun z₁ z₂ hz ↦ mul_le_mul' hz (le_refl (ennrealExpect p g / ennrealExpect p f)))
  exact quasiconvexOn_congr hcomp fun q _ ↦ (gammaRatio_eq_mul_hyp f g p q).symm

private theorem qconc_gammaRatio_g {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP1 : IsHypothesisSet P1) {p q : X → ℝ} (hp : p ∈ P0) (hq : q ∈ P1) (f : X → ℝ) :
    QuasiconcaveOn ℝ (posSimplex P0) (fun g ↦ gammaRatio f g p q) := by
  have hbase : QuasiconcaveOn ℝ (posSimplex P0)
      (fun g ↦ ennrealExpect p g / ennrealExpect q g) := by
    simp_rw [ennrealExpect_def]
    exact quasiconcaveOn_ennreal_linear_div (convex_posSimplex P0)
      (fun x y a b ↦ by rw [distExpect_add, distExpect_smul, distExpect_smul])
      (fun x y a b ↦ by rw [distExpect_add, distExpect_smul, distExpect_smul])
      (fun g hg ↦ distExpect_pos_of_mem_posSimplex hg hp)
      (fun g hg ↦ distExpect_nonneg (hP1.isProbDist hq).nonneg hg.1.nonneg)
  have hcomp := quasiconcaveOn_mono_comp hbase
    (fun z₁ z₂ hz ↦ mul_le_mul' (le_refl (ennrealExpect q f / ennrealExpect p f)) hz)
  exact quasiconcaveOn_congr hcomp fun g _ ↦ (gammaRatio_eq_mul_lr f g p q).symm

private theorem exists_min_q_gammaRatio {X : Type*} [Fintype X] {P1 : Set (X → ℝ)}
    (hP1 : IsHypothesisSet P1) {f g : X → ℝ} (hf : f ∈ posSimplex P1) :
    ∃ qStar ∈ P1, ∀ p : X → ℝ,
      (⨅ q ∈ P1, gammaRatio f g p q) = gammaRatio f g p qStar := by
  let γ₁ : (X → ℝ) → ℝ≥0∞ := fun q ↦ ennrealExpect q f / ennrealExpect q g
  have hcont : ContinuousOn γ₁ P1 :=
    continuousOn_ennreal_div (continuous_ennrealExpect_left f).continuousOn
      (continuous_ennrealExpect_left g).continuousOn
      (fun q hq ↦ ennrealExpect_ne_zero_of_mem_posSimplex hf hq)
      (fun q _ ↦ ennrealExpect_ne_top q f)
  obtain ⟨qStar, hqStar, hmin⟩ := hP1.isCompact.exists_isMinOn hP1.nonempty hcont
  refine ⟨qStar, hqStar, fun p ↦ le_antisymm (biInf_le _ hqStar) (le_iInf₂ fun q hq ↦ ?_)⟩
  rw [gammaRatio_eq_mul_hyp f g p qStar, gammaRatio_eq_mul_hyp f g p q]
  exact mul_le_mul' (hmin hq) le_rfl

private theorem lsc_inf_q_in_p {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP1 : IsHypothesisSet P1) {f g : X → ℝ} (hf : f ∈ posSimplex P1) (hg : g ∈ posSimplex P0) :
    LowerSemicontinuousOn (fun p ↦ ⨅ q ∈ P1, gammaRatio f g p q) P0 := by
  obtain ⟨qStar, hqStar, h_eq⟩ := exists_min_q_gammaRatio hP1 (g := g) hf
  exact lowerSemicontinuousOn_congr
    (continuousOn_gammaRatio_p hf hg hqStar).lowerSemicontinuousOn fun p _ ↦ (h_eq p).symm

private theorem qconv_inf_q_in_p {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {f g : X → ℝ} (hf : f ∈ posSimplex P1) (hg : g ∈ posSimplex P0) :
    QuasiconvexOn ℝ P0 (fun p ↦ ⨅ q ∈ P1, gammaRatio f g p q) := by
  obtain ⟨qStar, _, h_eq⟩ := exists_min_q_gammaRatio hP1 (g := g) hf
  exact quasiconvexOn_congr (qconv_gammaRatio_p hP0 hf hg qStar) fun p _ ↦ (h_eq p).symm

private theorem sup_g_gammaRatio_eq_mul {X : Type*} [Fintype X] {P0 : Set (X → ℝ)}
    (f p q : X → ℝ) :
    (⨆ g ∈ posSimplex P0, gammaRatio f g p q) =
      (ennrealExpect q f / ennrealExpect p f) *
        (⨆ g ∈ posSimplex P0, ennrealExpect p g / ennrealExpect q g) := by
  calc
    (⨆ g ∈ posSimplex P0, gammaRatio f g p q)
      = ⨆ g ∈ posSimplex P0,
          (ennrealExpect q f / ennrealExpect p f) * (ennrealExpect p g / ennrealExpect q g) :=
        iSup_congr fun g ↦ iSup_congr fun _ ↦ gammaRatio_eq_mul_lr f g p q
    _ = (ennrealExpect q f / ennrealExpect p f) *
          (⨆ g ∈ posSimplex P0, ennrealExpect p g / ennrealExpect q g) := by
        rw [ENNReal.mul_iSup]
        exact iSup_congr fun _ ↦ (ENNReal.mul_iSup _ _).symm

private theorem usc_sup_g_in_f {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {p q : X → ℝ} (hq : q ∈ P1) :
    UpperSemicontinuousOn (fun f ↦ ⨆ g ∈ posSimplex P0, gammaRatio f g p q) (posSimplex P1) := by
  let M : ℝ≥0∞ := ⨆ g ∈ posSimplex P0, ennrealExpect p g / ennrealExpect q g
  have h_eq : ∀ f ∈ posSimplex P1,
      (⨆ g ∈ posSimplex P0, gammaRatio f g p q) =
        (ennrealExpect q f / ennrealExpect p f) * M :=
    fun f _ ↦ sup_g_gammaRatio_eq_mul f p q
  by_cases hM_top : M = ⊤
  · refine upperSemicontinuousOn_congr (f₁ := fun _ ↦ (⊤ : ℝ≥0∞))
      continuousOn_const.upperSemicontinuousOn fun f hf ↦ ?_
    rw [h_eq f hf, hM_top]
    have hpos : ennrealExpect q f / ennrealExpect p f ≠ 0 := by
      rw [div_eq_mul_inv]
      exact mul_ne_zero (ennrealExpect_ne_zero_of_mem_posSimplex hf hq)
        (ENNReal.inv_ne_zero.mpr (ennrealExpect_ne_top p f))
    exact (ENNReal.mul_top hpos).symm
  · have hcont_ratio : ContinuousOn (fun f ↦ ennrealExpect q f / ennrealExpect p f)
        (posSimplex P1) :=
      continuousOn_ennreal_div (continuous_ennrealExpect_right q).continuousOn
        (continuous_ennrealExpect_right p).continuousOn
        (fun f hf ↦ ennrealExpect_ne_zero_of_mem_posSimplex hf hq)
        (fun f _ ↦ ennrealExpect_ne_top q f)
    have hcont_mul : ContinuousOn (fun f ↦ (ennrealExpect q f / ennrealExpect p f) * M)
        (posSimplex P1) :=
      (ENNReal.continuous_mul_const hM_top).comp_continuousOn hcont_ratio
    exact upperSemicontinuousOn_congr hcont_mul.upperSemicontinuousOn
      fun f hf ↦ (h_eq f hf).symm

private theorem qconc_sup_g_in_f {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) {p q : X → ℝ} (hp : p ∈ P0) (hq : q ∈ P1) :
    QuasiconcaveOn ℝ (posSimplex P1) (fun f ↦ ⨆ g ∈ posSimplex P0, gammaRatio f g p q) := by
  let M : ℝ≥0∞ := ⨆ g ∈ posSimplex P0, ennrealExpect p g / ennrealExpect q g
  have hbase : QuasiconcaveOn ℝ (posSimplex P1)
      (fun f ↦ ennrealExpect q f / ennrealExpect p f) := by
    simp_rw [ennrealExpect_def]
    exact quasiconcaveOn_ennreal_linear_div (convex_posSimplex P1)
      (fun x y a b ↦ by rw [distExpect_add, distExpect_smul, distExpect_smul])
      (fun x y a b ↦ by rw [distExpect_add, distExpect_smul, distExpect_smul])
      (fun f hf ↦ distExpect_pos_of_mem_posSimplex hf hq)
      (fun f hf ↦ distExpect_nonneg (hP0.isProbDist hp).nonneg hf.1.nonneg)
  have hcomp := quasiconcaveOn_mono_comp hbase (fun z₁ z₂ hz ↦ mul_le_mul' hz (le_refl M))
  exact quasiconcaveOn_congr hcomp fun f _ ↦ (sup_g_gammaRatio_eq_mul f p q).symm

private theorem sion_swap_q_g {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP1 : IsHypothesisSet P1) {f p : X → ℝ} (hf : f ∈ posSimplex P1) (hp : p ∈ P0) :
    (⨅ q ∈ P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q) =
      ⨆ g ∈ posSimplex P0, ⨅ q ∈ P1, gammaRatio f g p q :=
  Sion.minimax' (β := ℝ≥0∞) hP1.nonempty hP1.convex hP1.isCompact
    (fun _ hg ↦ (continuousOn_gammaRatio_q hf hg hp).lowerSemicontinuousOn)
    (fun _ hg ↦ qconv_gammaRatio_q hP1 hf hg p)
    (convex_posSimplex P0)
    (fun _ hq ↦ (continuousOn_gammaRatio_g hf hp hq).upperSemicontinuousOn)
    (fun _ hq ↦ qconc_gammaRatio_g hP1 hp hq f)

/-- First minimax swap step: swapping `sup_{g ∈ Δ₀(X)}` and `min_{p ∈ P₀}` in `ℝ≥0∞`. -/
theorem sion_step1_posSimplex {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    (⨆ f ∈ posSimplex P1, ⨆ g ∈ posSimplex P0, ⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio f g p q) =
      ⨆ f ∈ posSimplex P1, ⨅ p ∈ P0, ⨆ g ∈ posSimplex P0, ⨅ q ∈ P1, gammaRatio f g p q := by
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ ?_
  symm
  exact Sion.minimax' (β := ℝ≥0∞) hP0.nonempty hP0.convex hP0.isCompact
    (fun _ hg ↦ lsc_inf_q_in_p hP1 hf hg)
    (fun _ hg ↦ qconv_inf_q_in_p hP0 hP1 hf hg)
    (convex_posSimplex P0)
    (fun _ hp ↦ upperSemicontinuousOn_biInf fun _ hq ↦
      (continuousOn_gammaRatio_g hf hp hq).upperSemicontinuousOn)
    (fun _ hp ↦ quasiconcaveOn_biInf (convex_posSimplex P0) fun _ hq ↦
      qconc_gammaRatio_g hP1 hp hq f)

/-- Second minimax swap step: swapping `sup_{f ∈ Δ₁(X)}` with `min_{p ∈ P₀}` and then
`sup_{g ∈ Δ₀(X)}` with `min_{q ∈ P₁}` in `ℝ≥0∞`. -/
theorem sion_step2_posSimplex {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    (⨆ f ∈ posSimplex P1, ⨅ p ∈ P0, ⨆ g ∈ posSimplex P0, ⨅ q ∈ P1, gammaRatio f g p q) =
      ⨅ p ∈ P0, ⨆ f ∈ posSimplex P1, ⨅ q ∈ P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q := by
  have h_swap :
      (⨅ p ∈ P0, ⨆ f ∈ posSimplex P1, ⨆ g ∈ posSimplex P0, ⨅ q ∈ P1, gammaRatio f g p q) =
        ⨆ f ∈ posSimplex P1, ⨅ p ∈ P0, ⨆ g ∈ posSimplex P0, ⨅ q ∈ P1, gammaRatio f g p q := by
    refine Sion.minimax' (β := ℝ≥0∞) hP0.nonempty hP0.convex hP0.isCompact
      (fun _ hf ↦ lowerSemicontinuousOn_biSup fun _ hg ↦ lsc_inf_q_in_p hP1 hf hg)
      (fun _ hf ↦ quasiconvexOn_biSup hP0.convex fun _ hg ↦ qconv_inf_q_in_p hP0 hP1 hf hg)
      (convex_posSimplex P1)
      (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have husc : UpperSemicontinuousOn
          (fun f ↦ ⨅ q ∈ P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q) (posSimplex P1) :=
        upperSemicontinuousOn_biInf fun _ hq ↦ usc_sup_g_in_f hq
      exact upperSemicontinuousOn_congr husc fun _ hf ↦ sion_swap_q_g hP1 hf hp
    · have hqconc : QuasiconcaveOn ℝ (posSimplex P1)
          (fun f ↦ ⨅ q ∈ P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q) :=
        quasiconcaveOn_biInf (convex_posSimplex P1) fun _ hq ↦ qconc_sup_g_in_f hP0 hp hq
      exact quasiconcaveOn_congr hqconc fun _ hf ↦ sion_swap_q_g hP1 hf hp
  rw [← h_swap]
  exact iInf_congr fun p ↦ iInf_congr fun hp ↦ iSup_congr fun f ↦ iSup_congr fun hf ↦
    (sion_swap_q_g hP1 hf hp).symm

/-- Third minimax swap step: swapping `sup_{f ∈ Δ₁(X)}` and `min_{q ∈ P₁}` in `ℝ≥0∞`. -/
theorem sion_step3_posSimplex {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    (⨅ p ∈ P0, ⨆ f ∈ posSimplex P1, ⨅ q ∈ P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q) =
      ⨅ p ∈ P0, ⨅ q ∈ P1, ⨆ f ∈ posSimplex P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q := by
  refine iInf_congr fun p ↦ iInf_congr fun hp ↦ ?_
  symm
  exact Sion.minimax' (β := ℝ≥0∞) hP1.nonempty hP1.convex hP1.isCompact
    (fun _ hf ↦ lowerSemicontinuousOn_biSup fun _ hg ↦
      (continuousOn_gammaRatio_q hf hg hp).lowerSemicontinuousOn)
    (fun _ hf ↦ quasiconvexOn_biSup hP1.convex fun _ hg ↦ qconv_gammaRatio_q hP1 hf hg p)
    (convex_posSimplex P1)
    (fun _ hq ↦ usc_sup_g_in_f hq)
    (fun _ hq ↦ qconc_sup_g_in_f hP0 hp hq)

/-! ### Section 4: Lemma 2 (`gammaBar = advGamma`) and Theorem 1 Converse Lower Bound -/

/-- Equality `\bar{\gamma}(\mathcal{P}_0, \mathcal{P}_1) = \gamma(\mathcal{P}_0, \mathcal{P}_1)`
in `ℝ≥0∞` for arbitrary hypothesis sets `P₀, P₁ ⊆ Δ(X)`. -/
theorem gammaBar_eq_advGamma {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    gammaBar P0 P1 = advGamma P0 P1 := by
  symm
  calc
    advGamma P0 P1
      = ⨆ f ∈ posSimplex P1, ⨆ g ∈ posSimplex P0, ⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio f g p q :=
        advGamma_eq_iSup_posSimplex hP0 hP1
    _ = ⨆ f ∈ posSimplex P1, ⨅ p ∈ P0, ⨆ g ∈ posSimplex P0, ⨅ q ∈ P1, gammaRatio f g p q :=
        sion_step1_posSimplex hP0 hP1
    _ = ⨅ p ∈ P0, ⨆ f ∈ posSimplex P1, ⨅ q ∈ P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q :=
        sion_step2_posSimplex hP0 hP1
    _ = ⨅ p ∈ P0, ⨅ q ∈ P1, ⨆ f ∈ posSimplex P1, ⨆ g ∈ posSimplex P0, gammaRatio f g p q :=
        sion_step3_posSimplex hP0 hP1
    _ = ⨅ p ∈ P0, ⨅ q ∈ P1, gammaHC p q :=
        iInf_congr fun p ↦ iInf_congr fun hp ↦ iInf_congr fun q ↦ iInf_congr fun hq ↦
          (gammaHC_eq_iSup_posSimplex hP0 hP1 hp hq).symm
    _ = gammaBar P0 P1 := (gammaBar_def P0 P1).symm

/-- Minimax equality for `gammaRatio` in `ℝ≥0∞` over hypothesis sets `P₀, P₁` and valid weight
pairs `validWeightPairs X`. -/
theorem minimax_gammaRatio {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    (⨅ p ∈ P0, ⨅ q ∈ P1, ⨆ fg ∈ validWeightPairs X, gammaRatio fg.1 fg.2 p q) =
      ⨆ fg ∈ validWeightPairs X, ⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio fg.1 fg.2 p q := by
  rw [← gammaBar_eq_iInf_iSup_gammaRatio hP0.subset_probSimplex hP1.subset_probSimplex,
    gammaBar_eq_advGamma hP0 hP1, advGamma_def]
  simp_rw [gammaObj_def]

/-- General finite-memory converse lower bound: for any hypothesis sets `P₀, P₁ ⊆ Δ(X)` and
`S ≥ 1`, `((1 + (advGamma P0 P1) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal ≤ minimaxRisk P0 P1 S`. -/
theorem minimaxRisk_lower_bound {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {S : ℕ} (hS : 0 < S) :
    ((1 + (advGamma P0 P1) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal ≤ minimaxRisk P0 P1 S := by
  rw [← gammaBar_eq_advGamma hP0 hP1]
  exact hellmanCover_converse_minimaxRisk hP0 hP1 hS

/-- Finite-`γ` real companion to `minimaxRisk_lower_bound`: when `advGamma P0 P1 ≠ ⊤`,
`1 / (1 + √((advGamma P0 P1).toReal ^ (S - 1))) ≤ minimaxRisk P0 P1 S`. -/
theorem minimaxRisk_lower_bound_real {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) {S : ℕ} (hS : 0 < S)
    (hfin : advGamma P0 P1 ≠ ⊤) :
    1 / (1 + Real.sqrt ((advGamma P0 P1).toReal ^ (S - 1))) ≤ minimaxRisk P0 P1 S := by
  rw [← inv_one_add_rpow_toReal_eq_sqrt hfin S]
  exact minimaxRisk_lower_bound hP0 hP1 hS

end Papers.arxiv_2605_12063

end
