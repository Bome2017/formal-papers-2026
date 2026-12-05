module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2606_04416.SimplexUniform

import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Population Design Sensitivity, Optimal Directions, and Criterion Margins

Formalization of the population design sensitivity $\widetilde{\Gamma}(\lambda)$, the optimal
population design sensitivity $\Gamma^\star$, the optimizer set $\mathcal{M}$, and the standardized
population criterion $\Psi(\lambda, \Gamma)$ together with its endpoint and off-root margins from
Section 4.3 and Appendix B of Bekerman, Mehta, Hasson, Robinson, Small, and Fogarty
(`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Population design sensitivity** (`popGap`, `existsUnique_popDesignSensitivity`,
  `popDesignSensitivity`, `popDesignSensitivity_mem_Icc`, `popGap_popDesignSensitivity_eq_zero`,
  `popDesignSensitivity_mem_Ioo`, `lt_popDesignSensitivity_iff_pos`,
  `popDesignSensitivity_lt_iff_neg`, `continuousOn_popDesignSensitivity`): existence, uniqueness,
  sign characterization, and continuity on $\Delta_+$ under Assumption `(A1)(iii)–(v)`.
- **Optimal design sensitivity and optimizer set** (`maxDesignSensitivity`, `optimalDirections`,
  `optimalDirections_nonempty`, `isClosed_optimalDirections`, `isCompact_optimalDirections`,
  `maxDesignSensitivity_mem_Ioo`, `exists_gap_on_infDist_ge`): attainment of
  $\Gamma^\star = \max_{\lambda \in \Delta_+} \widetilde{\Gamma}(\lambda) \in (\Gamma_L, \Gamma_U)$
  and uniform suboptimality gap outside $\varepsilon$-neighborhoods of $\mathcal{M}$.
- **Population criterion and margins** (`popCriterion`, `continuousOn_popCriterion`,
  `popCriterion_eq_zero_iff`, `popCriterion_pos_iff_lt`, `popCriterion_neg_iff_gt`,
  `exists_endpoint_margins_pos`, `exists_offRoot_margin_pos`, `designSensitivity_binary_witness`):
  continuity and sign equivalence for $\Psi(\lambda, \Gamma)$, positivity of endpoint margins
  $\eta_L, \eta_U > 0$ and off-root separation margins $\delta_\varepsilon > 0$, and an explicit
  binary non-vacuity witness on $\Delta_+ \subset \mathbb{R}^2$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 4.3 and Appendix B:
  - Lines 1237--1305, 1440--1465: `popGap`, `popDesignSensitivity`,
    `existsUnique_popDesignSensitivity`, `continuousOn_popDesignSensitivity`,
    `maxDesignSensitivity`, `optimalDirections`.
  - Lines 1468--1475, 1724--1745, 1861--1884: `popCriterion`, `exists_endpoint_margins_pos`,
    `exists_offRoot_margin_pos`, `exists_gap_on_infDist_ge`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### 1. Existence, Uniqueness, and Continuity of Population Design Sensitivity -/

section PopulationDesignSensitivity

/-- Population mean gap $g(\lambda, \Gamma) := \theta(\lambda) - \mu_\Gamma(\lambda)$. -/
def popGap {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) : ℝ :=
  θ w - μ w Γ

/-- Definitional unfolding of `popGap`. -/
theorem popGap_def {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    popGap θ μ w Γ = θ w - μ w Γ :=
  rfl

/-- Evaluation lemma for `popGap`. -/
@[simp, grind =]
theorem popGap_apply {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    popGap θ μ w Γ = θ w - μ w Γ :=
  rfl

/-- Under continuity, strict antitonicity, and opposite endpoint signs of `popGap`, for every
$w \in \Delta_+$ there exists a unique $\widetilde{\Gamma} \in [\Gamma_L, \Gamma_U]$ satisfying
$g(w, \widetilde{\Gamma}) = 0$. -/
theorem existsUnique_popDesignSensitivity {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    ∃! Γtilde ∈ Set.Icc Γ_L Γ_U, popGap θ μ w Γtilde = 0 := by
  have hcont_w : ContinuousOn (popGap θ μ w) (Set.Icc Γ_L Γ_U) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun Γ hΓmem ↦ ⟨hw, hΓmem⟩
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-popGap θ μ w Γ_L) (-popGap θ μ w Γ_U) :=
    ⟨neg_nonpos.mpr (hL w hw).le, neg_nonneg.mpr (hU w hw).le⟩
  obtain ⟨Γtilde, hΓmem, hneg0⟩ :=
    intermediate_value_Icc hΓ.le hcont_w.neg hmem0
  have hzero : popGap θ μ w Γtilde = 0 := neg_eq_zero.mp hneg0
  refine ⟨Γtilde, ⟨hΓmem, hzero⟩, fun Γ' ⟨hΓ'mem, hΓ'zero⟩ ↦ ?_⟩
  exact (hanti w hw).injOn hΓ'mem hΓmem (hΓ'zero.trans hzero.symm)

/-- Population design sensitivity $\widetilde{\Gamma}(\lambda)$, chosen as the unique root of
$g(\lambda, \Gamma) = 0$ in $[\Gamma_L, \Gamma_U]$ when one exists and defaulting to $\Gamma_L$
otherwise. -/
noncomputable def popDesignSensitivity {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (Γ_L Γ_U : ℝ)
    (w : EuclideanSpace ℝ (Fin K)) : ℝ :=
  @dite ℝ (∃ Γ ∈ Set.Icc Γ_L Γ_U, popGap θ μ w Γ = 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ Γ_L)

/-- Definitional unfolding of `popDesignSensitivity`. -/
theorem popDesignSensitivity_def {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (Γ_L Γ_U : ℝ)
    (w : EuclideanSpace ℝ (Fin K)) :
    popDesignSensitivity θ μ Γ_L Γ_U w =
      @dite ℝ (∃ Γ ∈ Set.Icc Γ_L Γ_U, popGap θ μ w Γ = 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ Γ_L) :=
  rfl

/-- For any $w \in \mathbb{R}^K$, `popDesignSensitivity θ μ Γ_L Γ_U w` lies in
`Set.Icc Γ_L Γ_U` whenever `Γ_L ≤ Γ_U`. -/
theorem popDesignSensitivity_mem_Icc {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U)
    (w : EuclideanSpace ℝ (Fin K)) :
    popDesignSensitivity θ μ Γ_L Γ_U w ∈ Set.Icc Γ_L Γ_U := by
  classical
  rw [popDesignSensitivity_def]
  by_cases h : ∃ Γ ∈ Set.Icc Γ_L Γ_U, popGap θ μ w Γ = 0
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h).1
  · rw [dite_eq_right h]
    exact left_mem_Icc.mpr hΓ

/-- Under continuity, strict antitonicity, and opposite endpoint signs,
`popDesignSensitivity θ μ Γ_L Γ_U w` is a root of `popGap θ μ w` for every $w \in \Delta_+$. -/
theorem popGap_popDesignSensitivity_eq_zero {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    popGap θ μ w (popDesignSensitivity θ μ Γ_L Γ_U w) = 0 := by
  obtain ⟨Γtilde, ⟨hΓmem, hzero⟩, _⟩ :=
    existsUnique_popDesignSensitivity hΓ hcont hanti hL hU hw
  have hex : ∃ Γ ∈ Set.Icc Γ_L Γ_U, popGap θ μ w Γ = 0 := ⟨Γtilde, hΓmem, hzero⟩
  rw [popDesignSensitivity_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Under continuity, strict antitonicity, and opposite endpoint signs,
`popDesignSensitivity θ μ Γ_L Γ_U w` lies in the open interval `Set.Ioo Γ_L Γ_U` for every
$w \in \Delta_+$. -/
theorem popDesignSensitivity_mem_Ioo {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    popDesignSensitivity θ μ Γ_L Γ_U w ∈ Set.Ioo Γ_L Γ_U := by
  have hIcc := popDesignSensitivity_mem_Icc θ μ hΓ.le w
  have hzero := popGap_popDesignSensitivity_eq_zero hΓ hcont hanti hL hU hw
  have hneL : Γ_L ≠ popDesignSensitivity θ μ Γ_L Γ_U w := by
    intro h
    rw [← h] at hzero
    linarith [hL w hw]
  have hneU : popDesignSensitivity θ μ Γ_L Γ_U w ≠ Γ_U := by
    intro h
    rw [h] at hzero
    linarith [hU w hw]
  exact ⟨lt_of_le_of_ne hIcc.1 hneL, lt_of_le_of_ne hIcc.2 hneU⟩

/-- Uniqueness characterization: if `popGap θ μ w` is strictly antitone on `Set.Icc Γ_L Γ_U` and
vanishes at `Γ ∈ Set.Icc Γ_L Γ_U`, then `popDesignSensitivity θ μ Γ_L Γ_U w = Γ`. -/
theorem popDesignSensitivity_eq_of_eq_zero {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} {w : EuclideanSpace ℝ (Fin K)}
    (hanti : StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    {Γ : ℝ} (hΓ : Γ ∈ Set.Icc Γ_L Γ_U) (hzero : popGap θ μ w Γ = 0) :
    popDesignSensitivity θ μ Γ_L Γ_U w = Γ := by
  have hex : ∃ Γ' ∈ Set.Icc Γ_L Γ_U, popGap θ μ w Γ' = 0 := ⟨Γ, hΓ, hzero⟩
  rw [popDesignSensitivity_def, dite_eq_left hex]
  exact hanti.injOn (Classical.choose_spec hex).1 hΓ
    ((Classical.choose_spec hex).2.trans hzero.symm)

/-- For $\Gamma \in [\Gamma_L, \Gamma_U]$, $\Gamma < \widetilde{\Gamma}(w)$ if and only if
$g(w, \Gamma) > 0$. -/
theorem lt_popDesignSensitivity_iff_pos {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓmem : Γ ∈ Set.Icc Γ_L Γ_U) :
    Γ < popDesignSensitivity θ μ Γ_L Γ_U w ↔ 0 < popGap θ μ w Γ := by
  set Γtilde := popDesignSensitivity θ μ Γ_L Γ_U w
  have hΓtilde_mem : Γtilde ∈ Set.Icc Γ_L Γ_U := popDesignSensitivity_mem_Icc θ μ hΓ.le w
  have hzero : popGap θ μ w Γtilde = 0 :=
    popGap_popDesignSensitivity_eq_zero hΓ hcont hanti hL hU hw
  constructor
  · intro hlt
    have hgt : popGap θ μ w Γtilde < popGap θ μ w Γ := hanti w hw hΓmem hΓtilde_mem hlt
    linarith
  · intro hpos
    rcases lt_trichotomy Γ Γtilde with hlt | rfl | hgt
    · exact hlt
    · linarith
    · have hneg : popGap θ μ w Γ < popGap θ μ w Γtilde := hanti w hw hΓtilde_mem hΓmem hgt
      linarith

/-- For $\Gamma \in [\Gamma_L, \Gamma_U]$, $\widetilde{\Gamma}(w) < \Gamma$ if and only if
$g(w, \Gamma) < 0$. -/
theorem popDesignSensitivity_lt_iff_neg {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓmem : Γ ∈ Set.Icc Γ_L Γ_U) :
    popDesignSensitivity θ μ Γ_L Γ_U w < Γ ↔ popGap θ μ w Γ < 0 := by
  set Γtilde := popDesignSensitivity θ μ Γ_L Γ_U w
  have hΓtilde_mem : Γtilde ∈ Set.Icc Γ_L Γ_U := popDesignSensitivity_mem_Icc θ μ hΓ.le w
  have hzero : popGap θ μ w Γtilde = 0 :=
    popGap_popDesignSensitivity_eq_zero hΓ hcont hanti hL hU hw
  constructor
  · intro hlt
    have hlt' : popGap θ μ w Γ < popGap θ μ w Γtilde := hanti w hw hΓtilde_mem hΓmem hlt
    linarith
  · intro hneg
    rcases lt_trichotomy Γtilde Γ with hlt | rfl | hgt
    · exact hlt
    · linarith
    · have hpos : popGap θ μ w Γtilde < popGap θ μ w Γ := hanti w hw hΓmem hΓtilde_mem hgt
      linarith

/-- Continuity of the population design sensitivity $\widetilde{\Gamma}$ on `probSimplex K`. -/
theorem continuousOn_popDesignSensitivity {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0) :
    ContinuousOn (popDesignSensitivity θ μ Γ_L Γ_U) (probSimplex K) := by
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ u ∈ probSimplex K,
      dist u w < ((n : ℝ) + 1)⁻¹ ∧
        ε ≤ dist (popDesignSensitivity θ μ Γ_L Γ_U u) (popDesignSensitivity θ μ Γ_L Γ_U w) :=
    fun n ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity)
  let u : ℕ → EuclideanSpace ℝ (Fin K) := fun n ↦ Classical.choose (hseq n)
  have hu_mem : ∀ n, u n ∈ probSimplex K := fun n ↦ (Classical.choose_spec (hseq n)).1
  have hu_dist : ∀ n, dist (u n) w < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ (Classical.choose_spec (hseq n)).2.1
  have hu_far : ∀ n,
      ε ≤ dist (popDesignSensitivity θ μ Γ_L Γ_U (u n)) (popDesignSensitivity θ μ Γ_L Γ_U w) :=
    fun n ↦ (Classical.choose_spec (hseq n)).2.2
  have hu_tendsto : Tendsto u atTop (nhds w) := by
    rw [Metric.tendsto_atTop]
    intro τ hτ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hτ
    rw [one_div] at hN
    refine ⟨N, fun n hn ↦ (hu_dist n).trans_le ?_⟩
    have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    exact (inv_anti₀ (by positivity) h1).trans hN.le
  obtain ⟨Γbar, hΓbar_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq
      (fun n ↦ popDesignSensitivity_mem_Icc θ μ hΓ.le (u n))
  have hpair_tendsto :
      Tendsto (fun m ↦ (u (φ m), popDesignSensitivity θ μ Γ_L Γ_U (u (φ m))))
        atTop (nhds (w, Γbar)) :=
    (hu_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tendsto
  have hgap_tendsto :
      Tendsto (fun m ↦ popGap θ μ (u (φ m)) (popDesignSensitivity θ μ Γ_L Γ_U (u (φ m))))
        atTop (nhds (popGap θ μ w Γbar)) :=
    (hcont (w, Γbar) ⟨hw, hΓbar_mem⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hpair_tendsto, Eventually.of_forall fun m ↦
        ⟨hu_mem (φ m), popDesignSensitivity_mem_Icc θ μ hΓ.le (u (φ m))⟩⟩)
  have hgap_zero_seq :
      (fun m ↦ popGap θ μ (u (φ m)) (popDesignSensitivity θ μ Γ_L Γ_U (u (φ m)))) = fun _ ↦ 0 :=
    funext fun m ↦ popGap_popDesignSensitivity_eq_zero hΓ hcont hanti hL hU (hu_mem (φ m))
  have hgap_w_zero : popGap θ μ w Γbar = 0 :=
    tendsto_nhds_unique (hgap_zero_seq ▸ hgap_tendsto) tendsto_const_nhds
  have hΓbar_eq : Γbar = popDesignSensitivity θ μ Γ_L Γ_U w :=
    (popDesignSensitivity_eq_of_eq_zero (hanti w hw) hΓbar_mem hgap_w_zero).symm
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hΓbar_eq ▸ hφ_tendsto) ε hε
  exact (hu_far (φ M)).not_gt (hM M le_rfl)

end PopulationDesignSensitivity

/-! ### 2. Optimal Design Sensitivity, Optimizer Set, and Criterion Margins -/

section OptimalDesignAndMargins

/-- Optimal population design sensitivity $\Gamma^\star := \sup_{\lambda \in \Delta_+}
\widetilde{\Gamma}(\lambda)$. -/
noncomputable def maxDesignSensitivity {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (Γ_L Γ_U : ℝ) : ℝ :=
  sSup (popDesignSensitivity θ μ Γ_L Γ_U '' probSimplex K)

/-- Definitional unfolding of `maxDesignSensitivity`. -/
theorem maxDesignSensitivity_def {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (Γ_L Γ_U : ℝ) :
    maxDesignSensitivity θ μ Γ_L Γ_U =
      sSup (popDesignSensitivity θ μ Γ_L Γ_U '' probSimplex K) :=
  rfl

/-- Set of population-optimal linear combinations $\mathcal{M} := \arg\max_{\lambda \in \Delta_+}
\widetilde{\Gamma}(\lambda)$. -/
noncomputable def optimalDirections {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (Γ_L Γ_U : ℝ) :
    Set (EuclideanSpace ℝ (Fin K)) :=
  { w ∈ probSimplex K |
    popDesignSensitivity θ μ Γ_L Γ_U w = maxDesignSensitivity θ μ Γ_L Γ_U }

/-- Definitional unfolding of `optimalDirections`. -/
theorem optimalDirections_def {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (Γ_L Γ_U : ℝ) :
    optimalDirections θ μ Γ_L Γ_U =
      { w ∈ probSimplex K |
        popDesignSensitivity θ μ Γ_L Γ_U w = maxDesignSensitivity θ μ Γ_L Γ_U } :=
  rfl

/-- Membership characterization for `optimalDirections`. -/
@[simp, grind =]
theorem mem_optimalDirections_iff {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ}
    {w : EuclideanSpace ℝ (Fin K)} :
    w ∈ optimalDirections θ μ Γ_L Γ_U ↔
      w ∈ probSimplex K ∧
        popDesignSensitivity θ μ Γ_L Γ_U w = maxDesignSensitivity θ μ Γ_L Γ_U :=
  Iff.rfl

/-- Every optimal direction lies in `probSimplex K`. -/
theorem optimalDirections_subset_probSimplex {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (Γ_L Γ_U : ℝ) :
    optimalDirections θ μ Γ_L Γ_U ⊆ probSimplex K :=
  fun _ hw ↦ hw.1

/-- For every $w \in \Delta_+$, $\widetilde{\Gamma}(w) \le \Gamma^\star$. -/
theorem popDesignSensitivity_le_maxDesignSensitivity {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    popDesignSensitivity θ μ Γ_L Γ_U w ≤ maxDesignSensitivity θ μ Γ_L Γ_U := by
  have hcont_tilde := continuousOn_popDesignSensitivity hΓ hcont hanti hL hU
  have hbdd : BddAbove (popDesignSensitivity θ μ Γ_L Γ_U '' probSimplex K) :=
    (isCompact_probSimplex K).bddAbove_image hcont_tilde
  exact le_csSup hbdd ⟨w, hw, rfl⟩

/-- For `0 < K`, the optimizer set `optimalDirections` is nonempty. -/
theorem optimalDirections_nonempty {K : ℕ} (hK : 0 < K)
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0) :
    (optimalDirections θ μ Γ_L Γ_U).Nonempty := by
  have hcont_tilde := continuousOn_popDesignSensitivity hΓ hcont hanti hL hU
  obtain ⟨wStar, hwStar, hmax⟩ :=
    (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK) hcont_tilde
  refine ⟨wStar, hwStar, le_antisymm ?_ ?_⟩
  · exact popDesignSensitivity_le_maxDesignSensitivity hΓ hcont hanti hL hU hwStar
  · exact csSup_le ((probSimplex_nonempty hK).image _) fun y ⟨w, hw, hy⟩ ↦ hy ▸ hmax hw

/-- Closedness of the optimizer set `optimalDirections`. -/
theorem isClosed_optimalDirections {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0) :
    IsClosed (optimalDirections θ μ Γ_L Γ_U) := by
  have hcont_tilde := continuousOn_popDesignSensitivity hΓ hcont hanti hL hU
  exact hcont_tilde.preimage_isClosed_of_isClosed (isClosed_probSimplex K) isClosed_singleton

/-- Compactness of the optimizer set `optimalDirections`. -/
theorem isCompact_optimalDirections {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0) :
    IsCompact (optimalDirections θ μ Γ_L Γ_U) :=
  (isCompact_probSimplex K).of_isClosed_subset
    (isClosed_optimalDirections hΓ hcont hanti hL hU)
    (optimalDirections_subset_probSimplex θ μ Γ_L Γ_U)

/-- For `0 < K`, the optimal population design sensitivity $\Gamma^\star$ lies in the open interval
$(\Gamma_L, \Gamma_U)$. -/
theorem maxDesignSensitivity_mem_Ioo {K : ℕ} (hK : 0 < K)
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0) :
    maxDesignSensitivity θ μ Γ_L Γ_U ∈ Set.Ioo Γ_L Γ_U := by
  obtain ⟨wStar, hwStar, heq⟩ := optimalDirections_nonempty hK hΓ hcont hanti hL hU
  rw [← heq]
  exact popDesignSensitivity_mem_Ioo hΓ hcont hanti hL hU hwStar

/-- Uniform design-sensitivity gap on $\{ w \in \Delta_+ \mid \mathrm{dist}(w, \mathcal{M}) \ge
\varepsilon \}$ when that set is nonempty. -/
theorem exists_gap_on_infDist_ge {K : ℕ} {θ : EuclideanSpace ℝ (Fin K) → ℝ}
    {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {ε : ℝ} (hε : 0 < ε)
    (hne :
      { w ∈ probSimplex K | ε ≤ Metric.infDist w (optimalDirections θ μ Γ_L Γ_U) }.Nonempty) :
    ∃ κ > 0, ∀ w ∈ probSimplex K,
      ε ≤ Metric.infDist w (optimalDirections θ μ Γ_L Γ_U) →
        popDesignSensitivity θ μ Γ_L Γ_U w ≤ maxDesignSensitivity θ μ Γ_L Γ_U - κ := by
  set M := optimalDirections θ μ Γ_L Γ_U
  set A : Set (EuclideanSpace ℝ (Fin K)) := { w ∈ probSimplex K | ε ≤ Metric.infDist w M }
  have hcont_tilde := continuousOn_popDesignSensitivity hΓ hcont hanti hL hU
  have hMne : M.Nonempty := by
    obtain ⟨w₀, hw₀, _⟩ := hne
    obtain ⟨wStar, hwStar, hmax⟩ :=
      (isCompact_probSimplex K).exists_isMaxOn ⟨w₀, hw₀⟩ hcont_tilde
    refine ⟨wStar, hwStar, le_antisymm
      (popDesignSensitivity_le_maxDesignSensitivity hΓ hcont hanti hL hU hwStar)
      (csSup_le ⟨_, ⟨w₀, hw₀, rfl⟩⟩ fun y ⟨w, hw, hy⟩ ↦ hy ▸ hmax hw)⟩
  have hMclosed : IsClosed M := isClosed_optimalDirections hΓ hcont hanti hL hU
  have hAclosed : IsClosed A :=
    (isClosed_probSimplex K).inter (isClosed_Ici.preimage (Metric.continuous_infDist_pt M))
  have hAcompact : IsCompact A :=
    (isCompact_probSimplex K).of_isClosed_subset hAclosed (fun _ hw ↦ hw.1)
  obtain ⟨w₁, hw₁, hmax⟩ :=
    hAcompact.exists_isMaxOn hne (hcont_tilde.mono (fun _ hw ↦ hw.1))
  have hdist_pos : 0 < Metric.infDist w₁ M := lt_of_lt_of_le hε hw₁.2
  have hw₁_notMem : w₁ ∉ M := by
    rw [← hMclosed.closure_eq]
    exact (Metric.infDist_pos_iff_notMem_closure hMne).mpr hdist_pos
  have hne_max : popDesignSensitivity θ μ Γ_L Γ_U w₁ ≠ maxDesignSensitivity θ μ Γ_L Γ_U :=
    fun heq ↦ hw₁_notMem ⟨hw₁.1, heq⟩
  have hlt_max : popDesignSensitivity θ μ Γ_L Γ_U w₁ < maxDesignSensitivity θ μ Γ_L Γ_U :=
    lt_of_le_of_ne
      (popDesignSensitivity_le_maxDesignSensitivity hΓ hcont hanti hL hU hw₁.1) hne_max
  refine ⟨maxDesignSensitivity θ μ Γ_L Γ_U - popDesignSensitivity θ μ Γ_L Γ_U w₁,
    sub_pos.mpr hlt_max, fun w hw hdist ↦ ?_⟩
  have hle : popDesignSensitivity θ μ Γ_L Γ_U w ≤ popDesignSensitivity θ μ Γ_L Γ_U w₁ :=
    hmax ⟨hw, hdist⟩
  linarith

/-- Limiting standardized population criterion
$\Psi(\lambda, \Gamma) := \frac{\theta(\lambda) - \mu_\Gamma(\lambda)}
{\sqrt{\nu_\Gamma^2(\lambda)}}$. -/
noncomputable def popCriterion {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) : ℝ :=
  (θ w - μ w Γ) / √(νSq w Γ)

/-- Definitional unfolding of `popCriterion`. -/
theorem popCriterion_def {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    popCriterion θ μ νSq w Γ = (θ w - μ w Γ) / √(νSq w Γ) :=
  rfl

/-- Evaluation lemma for `popCriterion`. -/
@[simp, grind =]
theorem popCriterion_apply {K : ℕ} (θ : EuclideanSpace ℝ (Fin K) → ℝ)
    (μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    popCriterion θ μ νSq w Γ = (θ w - μ w Γ) / √(νSq w Γ) :=
  rfl

/-- Continuity of `popCriterion` on `probSimplex K ×ˢ Set.Icc Γ_L Γ_U` whenever `popGap` and `νSq`
are continuous and `νSq` is strictly positive on that product. -/
theorem continuousOn_popCriterion {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ}
    (hgap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_pos : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, 0 < νSq w Γ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popCriterion θ μ νSq p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) :=
  hgap.div hν.sqrt fun p hp ↦ (Real.sqrt_pos.mpr (hν_pos p.1 hp.1 p.2 hp.2)).ne'

/-- For $w \in \Delta_+$ and $\Gamma \in [\Gamma_L, \Gamma_U]$ with $\nu_\Gamma^2(w) > 0$,
$\Psi(w, \Gamma) = 0$ if and only if $\Gamma = \widetilde{\Gamma}(w)$. -/
theorem popCriterion_eq_zero_iff {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hgap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓmem : Γ ∈ Set.Icc Γ_L Γ_U) (hν_pos : 0 < νSq w Γ) :
    popCriterion θ μ νSq w Γ = 0 ↔ Γ = popDesignSensitivity θ μ Γ_L Γ_U w := by
  have hsqrt : √(νSq w Γ) ≠ 0 := (Real.sqrt_pos.mpr hν_pos).ne'
  rw [popCriterion_apply, ← popGap_apply θ μ w Γ, div_eq_zero_iff, or_iff_left hsqrt]
  constructor
  · intro hzero
    exact (popDesignSensitivity_eq_of_eq_zero (hanti w hw) hΓmem hzero).symm
  · rintro rfl
    exact popGap_popDesignSensitivity_eq_zero hΓ hgap hanti hL hU hw

/-- For $w \in \Delta_+$ and $\Gamma \in [\Gamma_L, \Gamma_U]$ with $\nu_\Gamma^2(w) > 0$,
$\Psi(w, \Gamma) > 0$ if and only if $\Gamma < \widetilde{\Gamma}(w)$. -/
theorem popCriterion_pos_iff_lt {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hgap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓmem : Γ ∈ Set.Icc Γ_L Γ_U) (hν_pos : 0 < νSq w Γ) :
    0 < popCriterion θ μ νSq w Γ ↔ Γ < popDesignSensitivity θ μ Γ_L Γ_U w := by
  have hsqrt : 0 < √(νSq w Γ) := Real.sqrt_pos.mpr hν_pos
  rw [popCriterion_apply, ← popGap_apply θ μ w Γ, lt_div_iff₀ hsqrt, zero_mul]
  exact (lt_popDesignSensitivity_iff_pos hΓ hgap hanti hL hU hw hΓmem).symm

/-- For $w \in \Delta_+$ and $\Gamma \in [\Gamma_L, \Gamma_U]$ with $\nu_\Gamma^2(w) > 0$,
$\Psi(w, \Gamma) < 0$ if and only if $\widetilde{\Gamma}(w) < \Gamma$. -/
theorem popCriterion_neg_iff_gt {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hgap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓmem : Γ ∈ Set.Icc Γ_L Γ_U) (hν_pos : 0 < νSq w Γ) :
    popCriterion θ μ νSq w Γ < 0 ↔ popDesignSensitivity θ μ Γ_L Γ_U w < Γ := by
  have hsqrt : 0 < √(νSq w Γ) := Real.sqrt_pos.mpr hν_pos
  rw [popCriterion_apply, ← popGap_apply θ μ w Γ, div_lt_iff₀ hsqrt, zero_mul]
  exact (popDesignSensitivity_lt_iff_neg hΓ hgap hanti hL hU hw hΓmem).symm

/-- Existence of strictly positive endpoint margins $\eta_L, \eta_U > 0$ such that
$\Psi(\lambda, \Gamma_L) \ge \eta_L$ and $\Psi(\lambda, \Gamma_U) \le -\eta_U$ for all
$\lambda \in \Delta_+$. -/
theorem exists_endpoint_margins_pos {K : ℕ} (hK : 0 < K)
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U)
    (hgap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_pos : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, 0 < νSq w Γ)
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0) :
    ∃ η_L > 0, ∃ η_U > 0,
      (∀ w ∈ probSimplex K, η_L ≤ popCriterion θ μ νSq w Γ_L) ∧
      (∀ w ∈ probSimplex K, popCriterion θ μ νSq w Γ_U ≤ -η_U) := by
  have hcont_crit := continuousOn_popCriterion hgap hν hν_pos
  have hcontL : ContinuousOn (fun w ↦ popCriterion θ μ νSq w Γ_L) (probSimplex K) :=
    hcont_crit.comp (continuousOn_id.prodMk continuousOn_const)
      fun w hw ↦ ⟨hw, left_mem_Icc.mpr hΓ⟩
  have hcontU : ContinuousOn (fun w ↦ popCriterion θ μ νSq w Γ_U) (probSimplex K) :=
    hcont_crit.comp (continuousOn_id.prodMk continuousOn_const)
      fun w hw ↦ ⟨hw, right_mem_Icc.mpr hΓ⟩
  obtain ⟨w_L, hw_L, hmin⟩ :=
    (isCompact_probSimplex K).exists_isMinOn (probSimplex_nonempty hK) hcontL
  obtain ⟨w_U, hw_U, hmax⟩ :=
    (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK) hcontU
  have hηL_pos : 0 < popCriterion θ μ νSq w_L Γ_L := by
    rw [popCriterion_apply, ← popGap_apply θ μ w_L Γ_L]
    exact div_pos (hL w_L hw_L)
      (Real.sqrt_pos.mpr (hν_pos w_L hw_L Γ_L (left_mem_Icc.mpr hΓ)))
  have hηU_neg : popCriterion θ μ νSq w_U Γ_U < 0 := by
    rw [popCriterion_apply, ← popGap_apply θ μ w_U Γ_U]
    exact div_neg_of_neg_of_pos (hU w_U hw_U)
      (Real.sqrt_pos.mpr (hν_pos w_U hw_U Γ_U (right_mem_Icc.mpr hΓ)))
  refine ⟨popCriterion θ μ νSq w_L Γ_L, hηL_pos, -popCriterion θ μ νSq w_U Γ_U,
    neg_pos.mpr hηU_neg, fun w hw ↦ hmin hw, fun w hw ↦ ?_⟩
  simpa using hmax hw

/-- Off-root separation margin: for any $\varepsilon > 0$, if $\{ (\lambda, \Gamma) \in
\Delta_+ \times [\Gamma_L, \Gamma_U] \mid |\Gamma - \widetilde{\Gamma}(\lambda)| \ge \varepsilon
\}$ is nonempty, there exists $\delta_\varepsilon > 0$ such that $|\Psi(\lambda, \Gamma)| \ge
\delta_\varepsilon$ on that set. -/
theorem exists_offRoot_margin_pos {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (hgap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U))
    (hL : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L)
    (hU : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0)
    (hν : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_pos : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, 0 < νSq w Γ)
    {ε : ℝ} (hε : 0 < ε)
    (hne : { p : EuclideanSpace ℝ (Fin K) × ℝ |
      p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U ∧
        ε ≤ |p.2 - popDesignSensitivity θ μ Γ_L Γ_U p.1| }.Nonempty) :
    ∃ δ_ε > 0, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      ε ≤ |Γ - popDesignSensitivity θ μ Γ_L Γ_U w| → δ_ε ≤ |popCriterion θ μ νSq w Γ| := by
  let B : Set (EuclideanSpace ℝ (Fin K) × ℝ) :=
    { p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U |
      ε ≤ |p.2 - popDesignSensitivity θ μ Γ_L Γ_U p.1| }
  have hcont_tilde := continuousOn_popDesignSensitivity hΓ hgap hanti hL hU
  have hcont_crit := continuousOn_popCriterion hgap hν hν_pos
  have hD_closed : IsClosed (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) :=
    (isClosed_probSimplex K).prod isClosed_Icc
  have hD_compact : IsCompact (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) :=
    (isCompact_probSimplex K).prod isCompact_Icc
  have hcont_diff :
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |p.2 - popDesignSensitivity θ μ Γ_L Γ_U p.1|)
        (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) :=
    (continuousOn_snd.sub (hcont_tilde.comp continuousOn_fst
      (fun (p : EuclideanSpace ℝ (Fin K) × ℝ) (hp : p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U) ↦
        hp.1))).abs
  have hB_closed : IsClosed B := hcont_diff.preimage_isClosed_of_isClosed hD_closed isClosed_Ici
  have hB_compact : IsCompact B := hD_compact.of_isClosed_subset hB_closed (fun _ hp ↦ hp.1)
  obtain ⟨p₀, hp₀, hmin⟩ :=
    hB_compact.exists_isMinOn hne (hcont_crit.abs.mono (fun _ hp ↦ hp.1))
  have hne_root : p₀.2 ≠ popDesignSensitivity θ μ Γ_L Γ_U p₀.1 := by
    intro heq
    have h0 : |p₀.2 - popDesignSensitivity θ μ Γ_L Γ_U p₀.1| = 0 := by simp [heq]
    linarith [hp₀.2]
  have hcrit_eq := popCriterion_eq_zero_iff hΓ hgap hanti hL hU hp₀.1.1 hp₀.1.2
    (hν_pos p₀.1 hp₀.1.1 p₀.2 hp₀.1.2)
  refine ⟨|popCriterion θ μ νSq p₀.1 p₀.2|, abs_pos.mpr (mt hcrit_eq.mp hne_root),
    fun w hw Γ hΓmem hsep ↦ ?_⟩
  exact hmin (show (w, Γ) ∈ B from ⟨⟨hw, hΓmem⟩, hsep⟩)

/-- Joint non-vacuity witness on `K = 2` with $[\Gamma_L, \Gamma_U] = [1, 2]$: the population gap
`popGap` and variance `νSq` satisfy all regularity, strict monotonicity, endpoint sign, and
positivity assumptions, attaining $\Gamma^\star = 5 / 3 \in (1, 2)$ uniquely at $\mathbf{e}_2$
with nonempty separation sets for both `exists_gap_on_infDist_ge` and
`exists_offRoot_margin_pos`. -/
theorem designSensitivity_binary_witness :
    let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0 + 2 * w 1
    let μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ Γ ↦ 3 * (Γ - 1)
    let νSq : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
    (1 : ℝ) < 2 ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ popGap θ μ p.1 p.2)
        (probSimplex 2 ×ˢ Set.Icc 1 2) ∧
      (∀ w ∈ probSimplex 2, StrictAntiOn (popGap θ μ w) (Set.Icc 1 2)) ∧
      (∀ w ∈ probSimplex 2, 0 < popGap θ μ w 1) ∧
      (∀ w ∈ probSimplex 2, popGap θ μ w 2 < 0) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ νSq p.1 p.2)
        (probSimplex 2 ×ˢ Set.Icc 1 2) ∧
      (∀ w ∈ probSimplex 2, ∀ Γ ∈ Set.Icc (1 : ℝ) 2, 0 < νSq w Γ) ∧
      maxDesignSensitivity θ μ 1 2 = 5 / 3 ∧
      { w ∈ probSimplex 2 |
        1 ≤ Metric.infDist w (optimalDirections θ μ 1 2) }.Nonempty ∧
      { p : EuclideanSpace ℝ (Fin 2) × ℝ |
        p ∈ probSimplex 2 ×ˢ Set.Icc (1 : ℝ) 2 ∧
          (1 / 3 : ℝ) ≤ |p.2 - popDesignSensitivity θ μ 1 2 p.1| }.Nonempty := by
  intro θ μ νSq
  have hΓ : (1 : ℝ) < 2 := by norm_num
  have hgap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ popGap θ μ p.1 p.2)
      (probSimplex 2 ×ˢ Set.Icc 1 2) :=
    (((EuclideanSpace.proj 0).continuous.comp continuous_fst |>.add
      (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_fst))).sub
      (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn
  have hanti : ∀ w ∈ probSimplex 2, StrictAntiOn (popGap θ μ w) (Set.Icc 1 2) :=
    fun w _ Γ₁ _ Γ₂ _ hlt ↦ by dsimp [popGap, θ, μ]; linarith
  have hL : ∀ w ∈ probSimplex 2, 0 < popGap θ μ w 1 := fun w hw ↦ by
    have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    dsimp [popGap, θ, μ]; linarith [(mem_probSimplex_iff.mp hw).1 1]
  have hU : ∀ w ∈ probSimplex 2, popGap θ μ w 2 < 0 := fun w hw ↦ by
    have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    dsimp [popGap, θ, μ]; linarith [(mem_probSimplex_iff.mp hw).1 0]
  have hν : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ νSq p.1 p.2)
      (probSimplex 2 ×ˢ Set.Icc 1 2) := continuousOn_const
  have hν_pos : ∀ w ∈ probSimplex 2, ∀ Γ ∈ Set.Icc (1 : ℝ) 2, 0 < νSq w Γ :=
    fun _ _ _ _ ↦ zero_lt_one
  have hval : ∀ w ∈ probSimplex 2,
      popDesignSensitivity θ μ 1 2 w = 1 + (w 0 + 2 * w 1) / 3 := fun w hw ↦ by
    have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
    have h0 := (mem_probSimplex_iff.mp hw).1 0; have h1 := (mem_probSimplex_iff.mp hw).1 1
    refine popDesignSensitivity_eq_of_eq_zero (hanti w hw) ⟨by linarith, by linarith⟩ ?_
    dsimp [popGap, θ, μ]; ring
  let e2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he2_mem : e2 ∈ probSimplex 2 := by
    rw [mem_probSimplex_iff]
    exact ⟨fun k ↦ by fin_cases k <;> simp [e2], by simp [e2]⟩
  have hmax_eq : maxDesignSensitivity θ μ 1 2 = 5 / 3 := by
    refine le_antisymm (csSup_le ((probSimplex_nonempty (by decide)).image _) ?_) ?_
    · rintro y ⟨w, hw, rfl⟩
      rw [hval w hw]
      have hsum := (mem_probSimplex_iff.mp hw).2; rw [Fin.sum_univ_two] at hsum
      linarith [(mem_probSimplex_iff.mp hw).1 0, (mem_probSimplex_iff.mp hw).1 1]
    · have h53 : popDesignSensitivity θ μ 1 2 e2 = 5 / 3 := by
        rw [hval e2 he2_mem]; simp [e2]; norm_num
      exact h53 ▸ popDesignSensitivity_le_maxDesignSensitivity hΓ hgap hanti hL hU he2_mem
  have hM_eq : optimalDirections θ μ 1 2 = {e2} := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
    · rw [mem_optimalDirections_iff, hmax_eq, hval w hw.1] at hw
      have hsum := (mem_probSimplex_iff.mp hw.1).2; rw [Fin.sum_univ_two] at hsum
      have hw1 : w 1 = 1 := by linarith
      have hw0 : w 0 = 0 := by linarith
      rw [Set.mem_singleton_iff]
      ext k; fin_cases k <;> simp [e2, hw0, hw1]
    · rw [mem_optimalDirections_iff, hmax_eq, hval e2 he2_mem]
      exact ⟨he2_mem, by simp [e2]; norm_num⟩
  refine ⟨hΓ, hgap, hanti, hL, hU, hν, hν_pos, hmax_eq, ?_, ?_⟩
  · refine ⟨simplexVertex0 2, simplexVertex0_mem_probSimplex (by decide), ?_⟩
    rw [hM_eq, Metric.infDist_singleton, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hd0 : dist (simplexVertex0 2 0) (e2 0) = 1 := by simp [e2]
    have hd1 : dist (simplexVertex0 2 1) (e2 1) = 1 := by simp [e2]
    rw [hd0, hd1]; norm_num
  · refine ⟨(simplexVertex0 2, 1),
      ⟨simplexVertex0_mem_probSimplex (by decide), ⟨le_rfl, by norm_num⟩⟩, ?_⟩
    rw [hval (simplexVertex0 2) (simplexVertex0_mem_probSimplex (by decide))]
    simp only [simplexVertex0_apply (by decide : 0 < 2)]; norm_num

end OptimalDesignAndMargins

end

end Papers.arxiv_2606_04416
