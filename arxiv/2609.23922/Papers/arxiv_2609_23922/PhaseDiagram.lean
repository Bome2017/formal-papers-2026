module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.BlockSubcritical
public import Papers.arxiv_2609_23922.BlockCriticalSuper
public import Papers.arxiv_2609_23922.DilutionLimits

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-Order Phase Diagram, Exact Constants, Classification, and Diagonal Slice

Formalization of the main phase-diagram theorems (`thm:phase`, `thm:exactconst`, `cor:classify`,
`cor:diagonal`, `thm:phaseg`, `eq:thetacases`, and `rem:kfibre`) from Jae Oh Woo
(*"Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"*,
`arXiv:2609.23922`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23922.quadrant_partition`,
  `Papers.arxiv_2609_23922.phaseExponent_pos`,
  `Papers.arxiv_2609_23922.phaseExponent_branch_lt_iff`,
  `Papers.arxiv_2609_23922.phaseExponent_branch_gt_iff`,
  `Papers.arxiv_2609_23922.phaseExponent_diag_eq`:
  quadrant partition and branch structure of the stability exponent $\Theta_h(\alpha, \beta)$.
* `Papers.arxiv_2609_23922.twoOrderPhaseDiagram_general`,
  `Papers.arxiv_2609_23922.twoOrderPhaseDiagram_int_general`:
  the four-regime $B_h[g]$ phase diagram (`thm:phaseg`) over general abelian groups and `ℤ`.
* `Papers.arxiv_2609_23922.twoOrderPhaseDiagram`,
  `Papers.arxiv_2609_23922.exactConstantsOverInt`:
  the main $B_h$ phase diagram (`thm:phase`) and exact integer constants (`thm:exactconst`).
* `Papers.arxiv_2609_23922.tendsto_extremalListStability_zero_iff`,
  `Papers.arxiv_2609_23922.tendsto_extremalListStabilityZ_zero_iff`:
  complete stability classification $\Phi^{[g]}_{\alpha,\beta,D,h}(C) \to 0 \iff
  \beta \le 1 \land \alpha \ge \beta$ (`cor:classify`).
* `Papers.arxiv_2609_23922.diagonal_subcritical_bounds`,
  `Papers.arxiv_2609_23922.diagonal_critical_shannon`,
  `Papers.arxiv_2609_23922.diagonal_supercritical_limit`,
  `Papers.arxiv_2609_23922.diagonal_phaseDiagram`:
  the diagonal slice $\beta = \alpha$ (`cor:diagonal`).
* `Papers.arxiv_2609_23922.kFibreUnbalancedWeight`,
  `Papers.arxiv_2609_23922.kFibre_unbalanced_tendsto`,
  `Papers.arxiv_2609_23922.kFibre_sInf_ratio_eq`,
  `Papers.arxiv_2609_23922.kFibre_uniform_ratio_eq`,
  `Papers.arxiv_2609_23922.kFibre_uniform_ratio_gt`:
  sharpness of $d_\alpha = |2 - 2^\alpha|$ across fixed-$k$ fibres ($k \ge 2$) and strict
  inequality for equal weights ($k \ge 3$) (`rem:kfibre`).

## Source correspondence

* `\label{thm:phase}`, and `\label{rem:kfibre}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

/-! ### Quadrant Partition and Subcritical Exponent Structure -/

section PhaseDiagramStructure

/-- Partition of the $(\alpha, \beta)$-plane into the four phase-diagram regimes:
subcritical ($\beta < 1$, $\beta \le \alpha$), critical ($\beta = 1$, $1 \le \alpha$),
supercritical ($1 < \beta$, $1 \le \alpha$), and dilution ($\alpha < 1$, $\alpha < \beta$). -/
theorem quadrant_partition (α β : ℝ) :
    (β < 1 ∧ β ≤ α) ∨ (β = 1 ∧ 1 ≤ α) ∨ (1 < β ∧ 1 ≤ α) ∨ (α < 1 ∧ α < β) := by
  by_cases hα1 : α < 1
  · by_cases hβα : β ≤ α
    · exact Or.inl ⟨hβα.trans_lt hα1, hβα⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hα1, not_le.mp hβα⟩))
  · have h1α : 1 ≤ α := not_lt.mp hα1
    rcases lt_trichotomy β 1 with hβ1 | rfl | h1β
    · exact Or.inl ⟨hβ1, hβ1.le.trans h1α⟩
    · exact Or.inr (Or.inl ⟨rfl, h1α⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1β, h1α⟩))

/-- Strict positivity of the subcritical exponent `phaseExponent h α β` whenever `2 ≤ h`,
`0 < β < 1`, and `β ≤ α`. -/
theorem phaseExponent_pos {h : ℕ} (hh : 2 ≤ h) {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) : 0 < phaseExponent h α β := by
  rw [phaseExponent_eq_ite hh hβ0 hβ1 hβα]
  split_ifs with hhα
  · have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hα0 : 0 < α := hβ0.trans_le hβα
    positivity
  · have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hsub : 0 < (h : ℝ) * α - β := by nlinarith
    exact div_pos (sub_pos.mpr hβ1) hsub

/-- Branch comparison (`eq:thetacases`, upper branch): for `2 ≤ h` and `0 < β ≤ α`,
`(1 - β) / (h * α - β) < 1 / (h * α) ↔ 1 < h * α`. -/
theorem phaseExponent_branch_lt_iff {h : ℕ} (hh : 2 ≤ h) {α β : ℝ} (hβ0 : 0 < β) (hβα : β ≤ α) :
    (1 - β) / ((h : ℝ) * α - β) < 1 / ((h : ℝ) * α) ↔ 1 < (h : ℝ) * α := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have ha_pos : 0 < (h : ℝ) * α := by nlinarith
  have hsub_pos : 0 < (h : ℝ) * α - β := by nlinarith
  rw [div_lt_div_iff₀ hsub_pos ha_pos, one_mul]
  constructor
  · intro hlt
    have hprod : 0 < β * ((h : ℝ) * α - 1) := by linarith
    have := pos_of_mul_pos_right hprod hβ0.le
    linarith
  · intro hgt
    have hprod : 0 < β * ((h : ℝ) * α - 1) := mul_pos hβ0 (sub_pos.mpr hgt)
    linarith

/-- Branch comparison (`eq:thetacases`, lower branch): for `2 ≤ h` and `0 < β ≤ α`,
`1 / (h * α) < (1 - β) / (h * α - β) ↔ h * α < 1`. -/
theorem phaseExponent_branch_gt_iff {h : ℕ} (hh : 2 ≤ h) {α β : ℝ} (hβ0 : 0 < β) (hβα : β ≤ α) :
    1 / ((h : ℝ) * α) < (1 - β) / ((h : ℝ) * α - β) ↔ (h : ℝ) * α < 1 := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have ha_pos : 0 < (h : ℝ) * α := by nlinarith
  have hsub_pos : 0 < (h : ℝ) * α - β := by nlinarith
  rw [div_lt_div_iff₀ ha_pos hsub_pos, one_mul]
  constructor
  · intro hlt
    have hprod : 0 < β * (1 - (h : ℝ) * α) := by linarith
    have := pos_of_mul_pos_right hprod hβ0.le
    linarith
  · intro hlt
    have hprod : 0 < β * (1 - (h : ℝ) * α) := mul_pos hβ0 (sub_pos.mpr hlt)
    linarith

/-- Diagonal simplification of the subcritical exponent:
$\Theta_h(\alpha, \alpha) = \min\bigl\{\frac{1}{h\alpha}, \frac{1-\alpha}{(h-1)\alpha}\bigr\}$. -/
theorem phaseExponent_diag_eq (h : ℕ) (α : ℝ) :
    phaseExponent h α α = min (1 / ((h : ℝ) * α)) ((1 - α) / (((h : ℝ) - 1) * α)) := by
  rw [phaseExponent_def]; congr 2; ring

/-- Exchange of the two diagonal branches at $\alpha = 1 / h$. -/
theorem phaseExponent_diag_branch_lt_iff {h : ℕ} (hh : 2 ≤ h) {α : ℝ} (hα0 : 0 < α) :
    (1 - α) / (((h : ℝ) - 1) * α) < 1 / ((h : ℝ) * α) ↔ 1 / (h : ℝ) < α := by
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hcm : ((h : ℝ) - 1) * α = (h : ℝ) * α - α := by ring
  rw [hcm, phaseExponent_branch_lt_iff hh hα0 le_rfl, one_div, inv_lt_iff_one_lt_mul₀' hh_pos]

end PhaseDiagramStructure

/-! ### Nonnegative Floors and Single-Regime Summaries -/

section RegimeAsymptotics

private lemma extremalListStabilityZ_nonneg {g h : ℕ} (hg : 1 ≤ g) {α β D : ℝ}
    (hα : 0 < α) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ extremalListStabilityZ g α β D h C := by
  let p₀ : PMF ℤ := PMF.pure 0
  have hwd₀ : RenyiDeficitWellDefined α h p₀ := by
    rw [renyiDeficitWellDefined_def]
    split_ifs with hα1
    · simp [p₀]
    · rw [multisetLaw_pure, renyiMoment_def]
      refine ne_of_eq_of_ne ((tsum_eq_single (Sym.replicate h (0 : ℤ)) fun u hu ↦ by
        simp [PMF.pure_apply, hu, ENNReal.zero_rpow_of_pos hα]).trans (by simp))
        ENNReal.one_ne_top
  have hsidon₀ : Set.IsAddSidonOfOrder p₀.support h g := by
    rw [PMF.support_pure]; exact Set.subsingleton_singleton.isAddSidonOfOrder hg
  have hdef₀ : listSidonDeficit g α h p₀ ≤ C := by
    rw [(listSidonDeficit_eq_zero_iff hg hα p₀ hwd₀).mpr hsidon₀]; exact hC
  have hbud₀ : renyiEntropy β p₀ ≤ ENNReal.ofReal D := by
    simp [p₀, renyiEntropy_def]
  rw [extremalListStabilityZ_def]
  exact le_csSup ⟨1, fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
    ⟨p₀, hwd₀, hdef₀, hbud₀, (sidonDeletionCost_eq_zero_of_isAddSidonOfOrder hsidon₀).symm⟩

private lemma extremalListStability_nonneg {g h : ℕ} (hg : 1 ≤ g) {α β D : ℝ}
    (hα : 0 < α) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ extremalListStability g α β D h C :=
  (extremalListStabilityZ_nonneg hg hα hC).trans
    (extremalListStabilityZ_le_extremalListStability g α β D h C)

/-- Two-sided polynomial rate over all abelian groups in the subcritical regime
($\beta < 1$, $\alpha \ge \beta$). -/
theorem extremalListStability_subcritical_bounds {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD : 0 < D) :
    ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧
      ∀ C ∈ Set.Ioo 0 C₀,
        c₁ * C ^ phaseExponent h α β ≤ extremalListStability g α β D h C ∧
        extremalListStability g α β D h C ≤ c₂ * C ^ phaseExponent h α β := by
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hlb⟩ :=
    exists_pos_le_extremalListStability_rpow_phaseExponent hh hg hβ0 hβ1 hβα hD
  obtain ⟨c₂, hc₂_pos, hub⟩ :=
    exists_pos_extremalListStability_le_rpow_phaseExponent hh hβ0 hβ1 hβα hD.le
  refine ⟨c₁, max c₁ c₂, min 1 C₁, hc₁_pos, le_max_left _ _, lt_min zero_lt_one hC₁_pos,
    fun C hC ↦ ?_⟩
  have hC_pos : 0 < C := hC.1
  have hC_lt1 : C ≤ 1 := (hC.2.trans_le (min_le_left _ _)).le
  have hC_ltC₁ : C ∈ Set.Ioo 0 C₁ := ⟨hC_pos, hC.2.trans_le (min_le_right _ _)⟩
  have hubC : extremalListStability g α β D h C ≤ max c₁ c₂ * C ^ phaseExponent h α β :=
    (hub hC_pos.le hC_lt1 hg).trans
      (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (Real.rpow_nonneg hC_pos.le _))
  exact ⟨hlb C hC_ltC₁, hubC⟩

/-- Two-sided polynomial rate over `ℤ` in the subcritical regime ($\beta < 1$, $\alpha \ge \beta$).
-/
theorem extremalListStabilityZ_subcritical_bounds {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD : 0 < D) :
    ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧
      ∀ C ∈ Set.Ioo 0 C₀,
        c₁ * C ^ phaseExponent h α β ≤ extremalListStabilityZ g α β D h C ∧
        extremalListStabilityZ g α β D h C ≤ c₂ * C ^ phaseExponent h α β := by
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hlb⟩ :=
    exists_pos_le_extremalListStabilityZ_rpow_phaseExponent hh hg hβ0 hβ1 hβα hD
  obtain ⟨c₂, hc₂_pos, hub⟩ :=
    exists_pos_extremalListStability_le_rpow_phaseExponent hh hβ0 hβ1 hβα hD.le
  refine ⟨c₁, max c₁ c₂, min 1 C₁, hc₁_pos, le_max_left _ _, lt_min zero_lt_one hC₁_pos,
    fun C hC ↦ ?_⟩
  have hC_pos : 0 < C := hC.1
  have hC_lt1 : C ≤ 1 := (hC.2.trans_le (min_le_left _ _)).le
  have hC_ltC₁ : C ∈ Set.Ioo 0 C₁ := ⟨hC_pos, hC.2.trans_le (min_le_right _ _)⟩
  have hubC : extremalListStabilityZ g α β D h C ≤ max c₁ c₂ * C ^ phaseExponent h α β :=
    ((extremalListStabilityZ_le_extremalListStability g α β D h C).trans
      (hub hC_pos.le hC_lt1 hg)).trans
      (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (Real.rpow_nonneg hC_pos.le _))
  exact ⟨hlb C hC_ltC₁, hubC⟩

/-- Combined supercritical summary over all abelian groups ($\alpha \ge 1$, $\beta > 1$): global
floor, matching polynomial approach to the floor, exact limit as $C \to 0^+$, and strict
positivity of $1 - e^{-(\beta - 1)D / \beta}$. -/
theorem extremalListStability_supercritical_summary {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα : 1 ≤ α) (hβ : 1 < β) (hD : 0 < D) :
    (∀ {C : ℝ}, 0 < C →
        1 - Real.exp (-((β - 1) * D / β)) ≤ extremalListStability g α β D h C) ∧
      (∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
        extremalListStability g α β D h C ≤
          1 - Real.exp (-((β - 1) * D / β)) +
            c * C ^ min 1 ((β - 1) / ((h : ℝ) * α - 1))) ∧
      Filter.Tendsto (extremalListStability g α β D h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β)))) ∧
      0 < 1 - Real.exp (-((β - 1) * D / β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hfloor_pos : 0 < 1 - Real.exp (-((β - 1) * D / β)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr
      (div_pos (mul_pos (sub_pos.mpr hβ) hD) hβ0)))
  refine ⟨fun hC ↦ floor_le_extremalListStability_of_one_lt_beta hh hg hα hβ hD hC, ?_,
    tendsto_extremalListStability_of_one_lt_beta hh hg hα hβ hD, hfloor_pos⟩
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_extremalListStability_le_of_one_lt_beta hh hα hβ hD.le
  exact ⟨c, hc_pos, fun hC0 hC1 ↦ hc hC0 hC1 hg⟩

/-- Combined supercritical summary over `ℤ` ($\alpha \ge 1$, $\beta > 1$): global floor,
matching polynomial approach to the floor, exact limit as $C \to 0^+$, and strict positivity of
$1 - e^{-(\beta - 1)D / \beta}$. -/
theorem extremalListStabilityZ_supercritical_summary {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα : 1 ≤ α) (hβ : 1 < β) (hD : 0 < D) :
    (∀ {C : ℝ}, 0 < C →
        1 - Real.exp (-((β - 1) * D / β)) ≤ extremalListStabilityZ g α β D h C) ∧
      (∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
        extremalListStabilityZ g α β D h C ≤
          1 - Real.exp (-((β - 1) * D / β)) +
            c * C ^ min 1 ((β - 1) / ((h : ℝ) * α - 1))) ∧
      Filter.Tendsto (extremalListStabilityZ g α β D h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β)))) ∧
      0 < 1 - Real.exp (-((β - 1) * D / β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hfloor_pos : 0 < 1 - Real.exp (-((β - 1) * D / β)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr
      (div_pos (mul_pos (sub_pos.mpr hβ) hD) hβ0)))
  refine ⟨fun hC ↦ floor_le_extremalListStabilityZ_of_one_lt_beta hh hg hα hβ hD hC, ?_,
    tendsto_extremalListStabilityZ_of_one_lt_beta hh hg hα hβ hD, hfloor_pos⟩
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_extremalListStability_le_of_one_lt_beta hh hα hβ hD.le
  exact ⟨c, hc_pos, fun hC0 hC1 ↦
    (extremalListStabilityZ_le_extremalListStability g α β D h _).trans (hc hC0 hC1 hg)⟩

/-- Exact off-diagonal dilution constant for $g = 1$ ($0 < \alpha < 1$, $\beta > \alpha$),
including the discontinuity jump from $\Phi_{\alpha,\beta,D,h}(0) = 0$ to
$1 - m_\beta(D) \in (0, 1)$. -/
theorem extremalListStability_dilution_exact {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ}
    (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β) :
    (∀ {C : ℝ}, 0 < C → extremalListStability 1 α β D h C = 1 - leastMaxAtom β D) ∧
      extremalListStability 1 α β D h 0 = 0 ∧
      0 < 1 - leastMaxAtom β D ∧ 1 - leastMaxAtom β D < 1 := by
  have hβ0 : 0 < β := hα0.trans hαβ
  have hm := leastMaxAtom_mem_Ioo hβ0 hD
  refine ⟨fun hC ↦ extremalListStability_eq_one_sub_leastMaxAtom hh hD hα0 hα1 hαβ hC,
    extremalListStability_zero_eq le_rfl hα0 hβ0 hD.le hh, by linarith [hm.2], by linarith [hm.1]⟩

end RegimeAsymptotics

/-! ### Main Phase Diagram Theorems, Classification, and Diagonal Slice -/

section MainPhaseDiagramTheorems

/-- Two-order phase diagram for generalized Sidon sets (`thm:phaseg`) over all abelian groups
for any fixed multiplicity `g ≥ 1`, `h ≥ 2`, `D > 0`, and `α, β > 0`. -/
theorem twoOrderPhaseDiagram_general {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {α β D : ℝ}
    (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β) :
    (β < 1 ∧ β ≤ α →
      ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧ ∀ C ∈ Set.Ioo 0 C₀,
        c₁ * C ^ phaseExponent h α β ≤ extremalListStability g α β D h C ∧
        extremalListStability g α β D h C ≤ c₂ * C ^ phaseExponent h α β) ∧
    (β = 1 ∧ 1 ≤ α →
      Filter.Tendsto (fun C ↦ extremalListStability g α 1 D h C * Real.log (1 / C))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) * α - 1) * D))) ∧
    (1 < β ∧ 1 ≤ α →
      (∀ {C : ℝ}, 0 < C →
          1 - Real.exp (-((β - 1) * D / β)) ≤ extremalListStability g α β D h C) ∧
        (∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
          extremalListStability g α β D h C ≤
            1 - Real.exp (-((β - 1) * D / β)) +
              c * C ^ min 1 ((β - 1) / ((h : ℝ) * α - 1))) ∧
        Filter.Tendsto (extremalListStability g α β D h)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β)))) ∧
        0 < 1 - Real.exp (-((β - 1) * D / β))) ∧
    (α < 1 ∧ α < β →
      ∃ c > 0, ∀ C : ℝ, 0 < C → c ≤ extremalListStability g α β D h C) := by
  refine ⟨fun h1 ↦ extremalListStability_subcritical_bounds hh hg hβ h1.1 h1.2 hD,
    fun h2 ↦ tendsto_extremalListStability_mul_log_one hh hg h2.2 hD,
    fun h3 ↦ extremalListStability_supercritical_summary hh hg h3.2 h3.1 hD,
    fun h4 ↦ exists_pos_le_extremalListStability_of_lt_one hh hg hD hα h4.1 h4.2⟩

/-- Two-order phase diagram for generalized Sidon sets (`thm:phaseg`) over `ℤ` for any fixed
multiplicity `g ≥ 1`, `h ≥ 2`, `D > 0`, and `α, β > 0`. -/
theorem twoOrderPhaseDiagram_int_general {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {α β D : ℝ}
    (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β) :
    (β < 1 ∧ β ≤ α →
      ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧ ∀ C ∈ Set.Ioo 0 C₀,
        c₁ * C ^ phaseExponent h α β ≤ extremalListStabilityZ g α β D h C ∧
        extremalListStabilityZ g α β D h C ≤ c₂ * C ^ phaseExponent h α β) ∧
    (β = 1 ∧ 1 ≤ α →
      Filter.Tendsto (fun C ↦ extremalListStabilityZ g α 1 D h C * Real.log (1 / C))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) * α - 1) * D))) ∧
    (1 < β ∧ 1 ≤ α →
      (∀ {C : ℝ}, 0 < C →
          1 - Real.exp (-((β - 1) * D / β)) ≤ extremalListStabilityZ g α β D h C) ∧
        (∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
          extremalListStabilityZ g α β D h C ≤
            1 - Real.exp (-((β - 1) * D / β)) +
              c * C ^ min 1 ((β - 1) / ((h : ℝ) * α - 1))) ∧
        Filter.Tendsto (extremalListStabilityZ g α β D h)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β)))) ∧
        0 < 1 - Real.exp (-((β - 1) * D / β))) ∧
    (α < 1 ∧ α < β →
      ∃ c > 0, ∀ C : ℝ, 0 < C → c ≤ extremalListStabilityZ g α β D h C) := by
  refine ⟨fun h1 ↦ extremalListStabilityZ_subcritical_bounds hh hg hβ h1.1 h1.2 hD,
    fun h2 ↦ tendsto_extremalListStabilityZ_mul_log_one hh hg h2.2 hD,
    fun h3 ↦ extremalListStabilityZ_supercritical_summary hh hg h3.2 h3.1 hD,
    fun h4 ↦ exists_pos_le_extremalListStabilityZ_of_lt_one hh hg hD hα h4.1 h4.2⟩

/-- Two-order phase diagram (`thm:phase`) for $B_h$ sets ($g = 1$), `h ≥ 2`, `D > 0`, and
`α, β > 0`:
1. Subcritical ($\beta < 1$, $\alpha \ge \beta$): polynomial rate
   $\Theta(C^{\Theta_h(\alpha,\beta)})$;
2. Critical ($\beta = 1$, $\alpha \ge 1$): logarithmic rate with exact constant $(h\alpha - 1)D$;
3. Supercritical ($\beta > 1$, $\alpha \ge 1$): exact instability floor
   $1 - e^{-(\beta - 1)D / \beta} > 0$;
4. Dilution ($0 < \alpha < 1$, $\beta > \alpha$): exact constant $1 - m_\beta(D) \in (0, 1)$. -/
theorem twoOrderPhaseDiagram {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hβ : 0 < β) :
    (β < 1 ∧ β ≤ α →
      ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧ ∀ C ∈ Set.Ioo 0 C₀,
        c₁ * C ^ phaseExponent h α β ≤ extremalListStability 1 α β D h C ∧
        extremalListStability 1 α β D h C ≤ c₂ * C ^ phaseExponent h α β) ∧
    (β = 1 ∧ 1 ≤ α →
      Filter.Tendsto (fun C ↦ extremalListStability 1 α 1 D h C * Real.log (1 / C))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) * α - 1) * D))) ∧
    (1 < β ∧ 1 ≤ α →
      (∀ {C : ℝ}, 0 < C →
          1 - Real.exp (-((β - 1) * D / β)) ≤ extremalListStability 1 α β D h C) ∧
        (∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
          extremalListStability 1 α β D h C ≤
            1 - Real.exp (-((β - 1) * D / β)) +
              c * C ^ min 1 ((β - 1) / ((h : ℝ) * α - 1))) ∧
        Filter.Tendsto (extremalListStability 1 α β D h)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β)))) ∧
        0 < 1 - Real.exp (-((β - 1) * D / β))) ∧
    (α < 1 ∧ α < β →
      (∀ {C : ℝ}, 0 < C → extremalListStability 1 α β D h C = 1 - leastMaxAtom β D) ∧
        0 < 1 - leastMaxAtom β D ∧ 1 - leastMaxAtom β D < 1) := by
  obtain ⟨h1, h2, h3, _⟩ := twoOrderPhaseDiagram_general hh le_rfl hD hα hβ
  refine ⟨h1, h2, h3, fun h4 ↦ ?_⟩
  obtain ⟨hc, _, hpos, hlt⟩ := extremalListStability_dilution_exact hh hD hα h4.1 h4.2
  exact ⟨hc, hpos, hlt⟩

/-- Exact constants and polynomial subcritical bounds over the integers (`thm:exactconst`):
for every $h \ge 2$ and $D > 0$, $\Phi^{\mathbb{Z}}$ realizes the same subcritical polynomial rate
($\beta < 1$, $\alpha \ge \beta$), critical logarithmic constant $(h\alpha - 1)D$ ($\beta = 1$,
$\alpha \ge 1$), and supercritical limiting defect $1 - e^{-(\beta - 1)D/\beta}$ ($\beta > 1$,
$\alpha \ge 1$). -/
theorem exactConstantsOverInt {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hβ : 0 < β) :
    (β < 1 ∧ β ≤ α →
      ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧ ∀ C ∈ Set.Ioo 0 C₀,
        c₁ * C ^ phaseExponent h α β ≤ extremalListStabilityZ 1 α β D h C ∧
        extremalListStabilityZ 1 α β D h C ≤ c₂ * C ^ phaseExponent h α β) ∧
    (β = 1 ∧ 1 ≤ α →
      Filter.Tendsto (fun C ↦ extremalListStabilityZ 1 α 1 D h C * Real.log (1 / C))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) * α - 1) * D))) ∧
    (1 < β ∧ 1 ≤ α →
      Filter.Tendsto (extremalListStabilityZ 1 α β D h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β))))) := by
  obtain ⟨h1, h2, h3, _⟩ := twoOrderPhaseDiagram_int_general hh le_rfl hD hα hβ
  exact ⟨h1, h2, fun hcond ↦ (h3 hcond).2.2.1⟩

private lemma tendsto_zero_of_mul_log_inv {f : ℝ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto (fun C ↦ f C * Real.log (1 / C)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Filter.Tendsto (fun C : ℝ ↦ 1 / C)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [one_div] using (tendsto_inv_nhdsGT_zero :
      Filter.Tendsto (fun C : ℝ ↦ C⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
  have hlog : Filter.Tendsto (fun C : ℝ ↦ Real.log (1 / C))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hdiv : Filter.Tendsto (fun C : ℝ ↦ (f C * Real.log (1 / C)) / Real.log (1 / C))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hf.div_atTop hlog
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with C hC
  have hlog_pos : 0 < Real.log (1 / C) := Real.log_pos ((one_lt_div hC.1).mpr hC.2)
  exact mul_div_cancel_right₀ (f C) hlog_pos.ne'

private lemma not_tendsto_zero_of_pos_floor {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ C : ℝ, 0 < C → c ≤ f C) :
    ¬ Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro hlim
  have hpos : ∀ᶠ C : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), C ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  have hlt : ∀ᶠ C : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), f C < c :=
    hlim.eventually (gt_mem_nhds hc)
  obtain ⟨C, hC0, hC_lt⟩ := (hpos.and hlt).exists
  exact not_lt_of_ge (hf C hC0) hC_lt

/-- Complete classification (`cor:classify`): for fixed `h ≥ 2`, `g ≥ 1`, `D > 0`, and
`α, β > 0`, $\Phi^{[g]}_{\alpha,\beta,D,h}(C) \to 0$ as $C \to 0^+$ if and only if
$\beta \le 1$ and $\alpha \ge \beta$. -/
theorem tendsto_extremalListStability_zero_iff {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (extremalListStability g α β D h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
      β ≤ 1 ∧ β ≤ α := by
  obtain ⟨h1, h2, h3, h4⟩ := twoOrderPhaseDiagram_general hh hg hD hα hβ
  constructor
  · intro hlim
    rcases quadrant_partition α β with hreg1 | hreg2 | hreg3 | hreg4
    · exact ⟨hreg1.1.le, hreg1.2⟩
    · exact ⟨hreg2.1.le, hreg2.1.symm ▸ hreg2.2⟩
    · exfalso
      obtain ⟨hfloor, _, _, hfloor_pos⟩ := h3 hreg3
      exact not_tendsto_zero_of_pos_floor hfloor_pos (fun C hC ↦ hfloor hC) hlim
    · exfalso
      obtain ⟨c, hc_pos, hfloor⟩ := h4 hreg4
      exact not_tendsto_zero_of_pos_floor hc_pos hfloor hlim
  · rintro ⟨hβ1, hβα⟩
    rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
    · exact tendsto_zero_of_mul_log_inv (h2 ⟨rfl, hβα⟩)
    · obtain ⟨_, c₂, C₀, _, _, hC₀, hbounds⟩ := h1 ⟨hβ_lt1, hβα⟩
      have hθ_pos : 0 < phaseExponent h α β := phaseExponent_pos hh hβ hβ_lt1 hβα
      have hub : Filter.Tendsto (fun C : ℝ ↦ c₂ * C ^ phaseExponent h α β)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hpow : Filter.Tendsto (fun C : ℝ ↦ C ^ phaseExponent h α β)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hct := (Real.continuous_rpow_const hθ_pos.le).continuousAt (x := 0) |>.tendsto
          rw [Real.zero_rpow hθ_pos.ne'] at hct
          exact hct.mono_left nhdsWithin_le_nhds
        simpa using hpow.const_mul c₂
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
        exact extremalListStability_nonneg hg hα hC.le
      · filter_upwards [Ioo_mem_nhdsGT hC₀] with C hC
        exact (hbounds C hC).2

/-- Complete classification over `ℤ` (`cor:classify` for $\Phi^{\mathbb{Z},[g]}$): for fixed
`h ≥ 2`, `g ≥ 1`, `D > 0`, and `α, β > 0`,
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C) \to 0$ as $C \to 0^+$ if and only if
$\beta \le 1$ and $\alpha \ge \beta$. -/
theorem tendsto_extremalListStabilityZ_zero_iff {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (extremalListStabilityZ g α β D h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
      β ≤ 1 ∧ β ≤ α := by
  obtain ⟨h1, h2, h3, h4⟩ := twoOrderPhaseDiagram_int_general hh hg hD hα hβ
  constructor
  · intro hlim
    rcases quadrant_partition α β with hreg1 | hreg2 | hreg3 | hreg4
    · exact ⟨hreg1.1.le, hreg1.2⟩
    · exact ⟨hreg2.1.le, hreg2.1.symm ▸ hreg2.2⟩
    · exfalso
      obtain ⟨hfloor, _, _, hfloor_pos⟩ := h3 hreg3
      exact not_tendsto_zero_of_pos_floor hfloor_pos (fun C hC ↦ hfloor hC) hlim
    · exfalso
      obtain ⟨c, hc_pos, hfloor⟩ := h4 hreg4
      exact not_tendsto_zero_of_pos_floor hc_pos hfloor hlim
  · rintro ⟨hβ1, hβα⟩
    rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
    · exact tendsto_zero_of_mul_log_inv (h2 ⟨rfl, hβα⟩)
    · obtain ⟨_, c₂, C₀, _, _, hC₀, hbounds⟩ := h1 ⟨hβ_lt1, hβα⟩
      have hθ_pos : 0 < phaseExponent h α β := phaseExponent_pos hh hβ hβ_lt1 hβα
      have hub : Filter.Tendsto (fun C : ℝ ↦ c₂ * C ^ phaseExponent h α β)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hpow : Filter.Tendsto (fun C : ℝ ↦ C ^ phaseExponent h α β)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hct := (Real.continuous_rpow_const hθ_pos.le).continuousAt (x := 0) |>.tendsto
          rw [Real.zero_rpow hθ_pos.ne'] at hct
          exact hct.mono_left nhdsWithin_le_nhds
        simpa using hpow.const_mul c₂
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
        exact extremalListStabilityZ_nonneg hg hα hC.le
      · filter_upwards [Ioo_mem_nhdsGT hC₀] with C hC
        exact (hbounds C hC).2

/-- Diagonal specialization (`cor:diagonal`, Part 1): for `h ≥ 2`, `D > 0`, and `0 < α < 1`,
$\Phi_{\alpha,\alpha,D,h}(C) \asymp C^{\theta_h(\alpha)}$ with
$\theta_h(\alpha) = \min\bigl\{\frac{1}{h\alpha}, \frac{1-\alpha}{(h-1)\alpha}\bigr\}$. -/
theorem diagonal_subcritical_bounds {h : ℕ} (hh : 2 ≤ h) {α D : ℝ} (hD : 0 < D)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧ ∀ C ∈ Set.Ioo 0 C₀,
      c₁ * C ^ min (1 / ((h : ℝ) * α)) ((1 - α) / (((h : ℝ) - 1) * α)) ≤
        extremalListStability 1 α α D h C ∧
      extremalListStability 1 α α D h C ≤
        c₂ * C ^ min (1 / ((h : ℝ) * α)) ((1 - α) / (((h : ℝ) - 1) * α)) := by
  simpa only [← phaseExponent_diag_eq h α] using
    extremalListStability_subcritical_bounds hh le_rfl hα0 hα1 le_rfl hD

/-- Diagonal specialization (`cor:diagonal`, Part 2): at $\beta = \alpha = 1$,
$\Phi_{1,1,D,h}(C) \log(1/C) \to (h - 1)D$ as $C \to 0^+$. -/
theorem diagonal_critical_shannon {h : ℕ} (hh : 2 ≤ h) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto (fun C ↦ extremalListStability 1 1 1 D h C * Real.log (1 / C))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) - 1) * D)) := by
  simpa using tendsto_extremalListStability_mul_log_one hh le_rfl (le_rfl : (1 : ℝ) ≤ 1) hD

/-- Diagonal specialization (`cor:diagonal`, Part 3): for `h ≥ 2`, `D > 0`, and `1 < α`,
$\Phi_{\alpha,\alpha,D,h}(C) \to 1 - e^{-(\alpha - 1)D / \alpha} > 0$ as $C \to 0^+$. -/
theorem diagonal_supercritical_limit {h : ℕ} (hh : 2 ≤ h) {α D : ℝ} (hD : 0 < D) (hα : 1 < α) :
    Filter.Tendsto (extremalListStability 1 α α D h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((α - 1) * D / α)))) ∧
      0 < 1 - Real.exp (-((α - 1) * D / α)) := by
  have hsup := extremalListStability_supercritical_summary hh le_rfl hα.le hα hD
  exact ⟨hsup.2.2.1, hsup.2.2.2⟩

/-- Bundled diagonal slice (`cor:diagonal`): for `h ≥ 2`, `D > 0`, and `α > 0`, covering
$0 < \alpha < 1$, $\alpha = 1$, and $\alpha > 1$. -/
theorem diagonal_phaseDiagram {h : ℕ} (hh : 2 ≤ h) {α D : ℝ} (hD : 0 < D) (hα0 : 0 < α) :
    (α < 1 →
      ∃ c₁ c₂ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C₀ ∧ ∀ C ∈ Set.Ioo 0 C₀,
        c₁ * C ^ min (1 / ((h : ℝ) * α)) ((1 - α) / (((h : ℝ) - 1) * α)) ≤
          extremalListStability 1 α α D h C ∧
        extremalListStability 1 α α D h C ≤
          c₂ * C ^ min (1 / ((h : ℝ) * α)) ((1 - α) / (((h : ℝ) - 1) * α))) ∧
    (α = 1 →
      Filter.Tendsto (fun C ↦ extremalListStability 1 1 1 D h C * Real.log (1 / C))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) - 1) * D))) ∧
    (1 < α →
      Filter.Tendsto (extremalListStability 1 α α D h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((α - 1) * D / α)))) ∧
        0 < 1 - Real.exp (-((α - 1) * D / α))) :=
  ⟨fun hα1 ↦ diagonal_subcritical_bounds hh hD hα0 hα1,
   fun hα1 ↦ hα1 ▸ diagonal_critical_shannon hh hD,
   fun h1α ↦ diagonal_supercritical_limit hh hD h1α⟩

end MainPhaseDiagramTheorems

/-! ### Fixed-Cardinality Fibres and Equal-Weight Comparison (`rem:kfibre`) -/

section FibreProfileRemarks

/-- Unbalanced $k$-element fibre weight profile ($k \ge 2$) from `rem:kfibre`:
two heavy atoms of weight $(1 - (k - 2)\varepsilon)/2$ and $k - 2$ light atoms of weight
$\varepsilon$. -/
noncomputable def kFibreUnbalancedWeight (k : ℕ) (ε : ℝ) (i : Fin k) : ℝ :=
  if i.val < 2 then (1 - ((k - 2 : ℕ) : ℝ) * ε) / 2 else ε

/-- Definitional unfolding of `kFibreUnbalancedWeight`. -/
theorem kFibreUnbalancedWeight_def (k : ℕ) (ε : ℝ) (i : Fin k) :
    kFibreUnbalancedWeight k ε i =
      if i.val < 2 then (1 - ((k - 2 : ℕ) : ℝ) * ε) / 2 else ε := by rfl

private lemma fin_card_filter_lt' {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ i.val < m)).card = m := by
  have hbij : Finset.univ.filter (fun i : Fin k ↦ i.val < m) =
      (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma excessFibrePowerSum_unit_of_antitone {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hanti : Antitone w) {α : ℝ} (hα : 0 < α) :
    excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 =
      ∑ i : Fin k, if 1 ≤ i.val then w i ^ α else 0 := by
  let π : Fin k → Unit := fun _ ↦ ()
  let r : { x : Fin k // 0 < w x } → ℕ := fun x ↦ x.1.val
  have hr : Function.Injective r := fun _ _ h ↦ Subtype.ext (Fin.ext h)
  have hrk : ∀ u : { x : Fin k // 0 < w x }, fibreRank w π r u = u.1.val := by
    intro u
    rw [fibreRank_eq_on_fibre w π r ⟨u.1, rfl, u.2⟩, weightDescRank_def]
    let P := { y : Fin k // π y = () ∧ 0 < w y }
    let v : P → ℝ := fun x ↦ w x.1
    let rP : P → ℕ := fun x ↦ r ⟨x.1, x.2.2⟩
    let x₀ : P := ⟨u.1, rfl, u.2⟩
    have hlt_iff : ∀ y : P, weightDescLt v rP y x₀ ↔ y.1.val < u.1.val := by
      intro y
      rw [weightDescLt_def]
      constructor
      · rintro (hlt | ⟨_, hr_lt⟩)
        · by_contra! hle
          exact not_le_of_gt hlt (hanti hle)
        · exact hr_lt
      · intro hlt
        rcases lt_or_eq_of_le (hanti (Fin.mk_le_mk.mpr hlt.le)) with hgt | heq
        · exact Or.inl hgt
        · exact Or.inr ⟨heq.symm, hlt⟩
    have heqv : { y : P // weightDescLt v rP y x₀ } ≃ Fin u.1.val :=
      { toFun := fun y ↦ ⟨y.1.1.val, (hlt_iff y.1).mp y.2⟩
        invFun := fun j ↦ ⟨⟨⟨j.1, j.2.trans u.1.isLt⟩, rfl, hw _⟩, (hlt_iff _).mpr j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Fin.ext rfl }
    exact (Nat.card_congr heqv).trans (Nat.card_fin u.1.val)
  rw [← tsum_excessFibrePowerSum_eq_tsum_subtype (fun i ↦ (hw i).le)
    (hasSum_fintype w).summable π hα (hasSum_fintype _).summable 1 r hr]
  let e : { u : { x : Fin k // 0 < w x } // 1 ≤ fibreRank w π r u } ≃
      { i : Fin k // 1 ≤ i.val } :=
    { toFun := fun u ↦ ⟨u.1.1, hrk u.1 ▸ u.2⟩
      invFun := fun i ↦ ⟨⟨i.1, hw i.1⟩, (hrk ⟨i.1, hw i.1⟩).symm ▸ i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htsum :
      (∑' u : { u : { x : Fin k // 0 < w x } // 1 ≤ fibreRank w π r u }, w u.1.1 ^ α) =
        ∑' i : { i : Fin k // 1 ≤ i.val }, w i.1 ^ α :=
    e.tsum_eq (fun i ↦ w i.1 ^ α)
  rw [htsum, tsum_fintype]
  classical
  have hsub : (∑ i : { i : Fin k // 1 ≤ i.val }, w i.1 ^ α) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 1 ≤ i.val), w i ^ α := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin k ↦ 1 ≤ i.val))
      (by simp) (fun i ↦ w i ^ α)]
  rw [hsub, Finset.sum_filter]

private lemma excessFibrePowerSum_unit_pos {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 < α) :
    0 < excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 := by
  let π : Fin k → Unit := fun _ ↦ ()
  let r : { x : Fin k // 0 < w x } → ℕ := fun x ↦ x.1.val
  have hr : Function.Injective r := fun _ _ h ↦ Subtype.ext (Fin.ext h)
  rw [← tsum_excessFibrePowerSum_eq_tsum_subtype (fun i ↦ (hw i).le)
    (hasSum_fintype w).summable π hα (hasSum_fintype _).summable 1 r hr]
  let P := { y : Fin k // π y = () ∧ 0 < w y }
  let rP : P → ℕ := fun y ↦ r ⟨y.1, y.2.2⟩
  have hrP : Function.Injective rP := fun _ _ h ↦ Subtype.ext (Fin.ext h)
  have hfinP : ∀ x : P, { y : P | w x.1 ≤ w y.1 }.Finite := fun _ ↦ Set.toFinite _
  let x₀ : P := ⟨⟨0, by omega⟩, rfl, hw _⟩
  let x₁ : P := ⟨⟨1, hk⟩, rfl, hw _⟩
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have := congrArg (fun p : P ↦ p.1.val) h
    norm_num [x₀, x₁] at this
  have hneq_rk : weightDescRank (fun y : P ↦ w y.1) rP x₀ ≠
      weightDescRank (fun y : P ↦ w y.1) rP x₁ :=
    (weightDescRank_injective hfinP hrP).ne hne
  have hle1 : ∃ u : { x : Fin k // 0 < w x }, 1 ≤ fibreRank w π r u := by
    by_cases h0 : weightDescRank (fun y : P ↦ w y.1) rP x₀ = 0
    · refine ⟨⟨x₁.1, x₁.2.2⟩, ?_⟩
      rw [fibreRank_eq_on_fibre w π r x₁]
      exact Nat.pos_of_ne_zero fun h1 ↦ hneq_rk (h0.trans h1.symm)
    · refine ⟨⟨x₀.1, x₀.2.2⟩, ?_⟩
      rw [fibreRank_eq_on_fibre w π r x₀]
      exact Nat.pos_of_ne_zero h0
  obtain ⟨u, hu⟩ := hle1
  have hu_pos : 0 < w u.1 ^ α := Real.rpow_pos_of_pos (hw u.1) α
  rw [tsum_fintype]
  exact hu_pos.trans_le (Finset.single_le_sum
    (f := fun v : { x : { y : Fin k // 0 < w y } // 1 ≤ fibreRank w π r x } ↦ w v.1.1 ^ α)
    (fun v _ ↦ Real.rpow_nonneg (hw v.1.1).le α) (Finset.mem_univ ⟨u, hu⟩))

private lemma kFibreUnbalancedWeight_formulas {k : ℕ} (hk : 2 ≤ k) {ε α : ℝ}
    (hε0 : 0 < ε) (hεk : ε < 1 / (k : ℝ)) (hα0 : 0 < α) :
    (∀ i : Fin k, 0 < kFibreUnbalancedWeight k ε i) ∧
    (∑ i : Fin k, kFibreUnbalancedWeight k ε i = 1) ∧
    excessFibrePowerSum (kFibreUnbalancedWeight k ε) (fun _ : Fin k ↦ ()) α 1 =
      ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α + ((k - 2 : ℕ) : ℝ) * ε ^ α ∧
    (∑ i : Fin k, kFibreUnbalancedWeight k ε i ^ α) =
      2 * ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α + ((k - 2 : ℕ) : ℝ) * ε ^ α := by
  have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk]; norm_num
  have hkε : (k : ℝ) * ε < 1 :=
    (lt_div_iff₀' (Nat.cast_pos.mpr (by omega : 0 < k))).mp hεk
  have hlt_heavy : ε < (1 - ((k - 2 : ℕ) : ℝ) * ε) / 2 := by rw [hk_cast]; linarith
  have hheavy_pos : 0 < (1 - ((k - 2 : ℕ) : ℝ) * ε) / 2 := hε0.trans hlt_heavy
  have hw_pos : ∀ i : Fin k, 0 < kFibreUnbalancedWeight k ε i := fun i ↦ by
    rw [kFibreUnbalancedWeight_def]; split_ifs <;> assumption
  have hanti : Antitone (kFibreUnbalancedWeight k ε) := by
    intro i j hij
    rw [kFibreUnbalancedWeight_def, kFibreUnbalancedWeight_def]
    have hij_val : i.val ≤ j.val := hij
    split_ifs with hj hi hi
    · exact le_rfl
    · exact False.elim (hi (Nat.lt_of_le_of_lt hij_val hj))
    · exact hlt_heavy.le
    · exact le_rfl
  have hsum_gen : ∀ a b : ℝ, (∑ i : Fin k, if i.val < 2 then a else b) =
      2 * a + ((k - 2 : ℕ) : ℝ) * b := by
    intro a b
    have hsplit : ∀ i : Fin k, (if i.val < 2 then a else b) =
        b + if i.val < 2 then a - b else 0 := fun i ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hfilt : (∑ i : Fin k, if i.val < 2 then a - b else 0) = 2 * (a - b) := by
      have hite : ∀ i : Fin k, (if i.val < 2 then a - b else 0) =
          if i ∈ Finset.univ.filter (fun x : Fin k ↦ x.val < 2) then a - b else 0 :=
        fun i ↦ by simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        fin_card_filter_lt' hk, nsmul_eq_mul]
      norm_num
    rw [hfilt, hk_cast]
    ring
  have hsum_one : ∑ i : Fin k, kFibreUnbalancedWeight k ε i = 1 := by
    simp_rw [kFibreUnbalancedWeight_def, hsum_gen, hk_cast]
    ring
  have hsum_pow : (∑ i : Fin k, kFibreUnbalancedWeight k ε i ^ α) =
      2 * ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α + ((k - 2 : ℕ) : ℝ) * ε ^ α := by
    have hpt : ∀ i : Fin k, kFibreUnbalancedWeight k ε i ^ α =
        if i.val < 2 then ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α else ε ^ α := fun i ↦ by
      rw [kFibreUnbalancedWeight_def]; split_ifs <;> rfl
    simp_rw [hpt, hsum_gen]
  have hexcess : excessFibrePowerSum (kFibreUnbalancedWeight k ε) (fun _ : Fin k ↦ ()) α 1 =
      ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α + ((k - 2 : ℕ) : ℝ) * ε ^ α := by
    rw [excessFibrePowerSum_unit_of_antitone hw_pos hanti hα0]
    let i₀ : Fin k := ⟨0, by omega⟩
    have hi₀ : kFibreUnbalancedWeight k ε i₀ ^ α =
        ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α := by
      rw [kFibreUnbalancedWeight_def, ite_eq_left (by simp [i₀] : i₀.val < 2)]
    have hsplit_zero : ∀ i : Fin k,
        kFibreUnbalancedWeight k ε i ^ α =
          (if i = i₀ then kFibreUnbalancedWeight k ε i₀ ^ α else 0) +
            (if 1 ≤ i.val then kFibreUnbalancedWeight k ε i ^ α else 0) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [i₀]
      · have hge1 : 1 ≤ i.val := Nat.pos_of_ne_zero fun hz ↦ hi (Fin.ext hz)
        simp [hi, hge1]
    have hfull := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsplit_zero i
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hfull
    simp only [Finset.mem_univ, ↓reduceIte] at hfull
    linarith [hsum_pow]
  exact ⟨hw_pos, hsum_one, hexcess, hsum_pow⟩

/-- Fixed-$k$ unbalanced fibre profile (`rem:kfibre`): for every `2 ≤ k`, `0 < α`, and `α ≠ 1`,
as `ε → 0⁺`, the `g = 1` coarsening defect ratio of `kFibreUnbalancedWeight k ε` tends to
`|2 - 2 ^ α|`. -/
theorem kFibre_unbalanced_tendsto {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α) (_hα1 : α ≠ 1) :
    (∀ ε ∈ Set.Ioo 0 (1 / (k : ℝ)),
      (∀ i : Fin k, 0 < kFibreUnbalancedWeight k ε i) ∧
      (∑ i : Fin k, kFibreUnbalancedWeight k ε i = 1) ∧
      0 < excessFibrePowerSum (kFibreUnbalancedWeight k ε) (fun _ : Fin k ↦ ()) α 1) ∧
    Filter.Tendsto
      (fun ε : ℝ ↦
        |∑ i : Fin k, kFibreUnbalancedWeight k ε i ^ α -
            (∑ i : Fin k, kFibreUnbalancedWeight k ε i) ^ α| /
          excessFibrePowerSum (kFibreUnbalancedWeight k ε) (fun _ : Fin k ↦ ()) α 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |(2 : ℝ) - (2 : ℝ) ^ α|) := by
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨hw_pos, hsum1, _, _⟩ := kFibreUnbalancedWeight_formulas hk hε.1 hε.2 hα0
    exact ⟨hw_pos, hsum1, excessFibrePowerSum_unit_pos hk hw_pos hα0⟩
  · let den : ℝ → ℝ := fun ε ↦
      ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α + ((k - 2 : ℕ) : ℝ) * ε ^ α
    let num : ℝ → ℝ := fun ε ↦
      |2 * ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α + ((k - 2 : ℕ) : ℝ) * ε ^ α - 1|
    have hlim_half : Filter.Tendsto
        (fun ε : ℝ ↦ ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) ^ α)) := by
      have hlin : Filter.Tendsto (fun ε : ℝ ↦ (1 - ((k - 2 : ℕ) : ℝ) * ε) / 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
        have ht : Filter.Tendsto (fun ε : ℝ ↦ (1 - ((k - 2 : ℕ) : ℝ) * ε) / 2)
            (nhds 0) (nhds ((1 - ((k - 2 : ℕ) : ℝ) * 0) / 2)) :=
          ((continuous_const.sub (continuous_const.mul continuous_id)).div_const
            2).continuousAt.tendsto
        simpa using ht.mono_left nhdsWithin_le_nhds
      exact (ContinuousAt.rpow_const (f := fun x : ℝ ↦ x) continuousAt_id
        (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))).tendsto.comp hlin
    have hlim_eps : Filter.Tendsto (fun ε : ℝ ↦ ((k - 2 : ℕ) : ℝ) * ε ^ α)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hct := (Real.continuous_rpow_const hα0.le).continuousAt (x := 0) |>.tendsto
        rw [Real.zero_rpow hα0.ne'] at hct
        exact hct.mono_left nhdsWithin_le_nhds
      simpa using hpow.const_mul ((k - 2 : ℕ) : ℝ)
    have hden_lim : Filter.Tendsto den (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) ^ α)) := by
      simpa [den] using hlim_half.add hlim_eps
    have hnum_lim : Filter.Tendsto num (nhdsWithin 0 (Set.Ioi 0))
        (nhds |2 * (1 / 2 : ℝ) ^ α - 1|) := by
      have hlin : Filter.Tendsto
          (fun ε : ℝ ↦ 2 * ((1 - ((k - 2 : ℕ) : ℝ) * ε) / 2) ^ α +
            ((k - 2 : ℕ) : ℝ) * ε ^ α - 1)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (1 / 2 : ℝ) ^ α - 1)) := by
        simpa using ((hlim_half.const_mul 2).add hlim_eps).sub tendsto_const_nhds
      exact continuous_abs.continuousAt.tendsto.comp hlin
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hratio_eq : |2 * (1 / 2 : ℝ) ^ α - 1| / (1 / 2 : ℝ) ^ α =
        |(2 : ℝ) - (2 : ℝ) ^ α| := by
      have h2inv : (1 / 2 : ℝ) ^ α = ((2 : ℝ) ^ α)⁻¹ := by
        rw [one_div, Real.inv_rpow zero_le_two]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
      rw [h2inv, div_inv_eq_mul]
      calc |2 * ((2 : ℝ) ^ α)⁻¹ - 1| * (2 : ℝ) ^ α
          = |2 * ((2 : ℝ) ^ α)⁻¹ - 1| * |(2 : ℝ) ^ α| := by rw [abs_of_pos h2pos]
        _ = |(2 * ((2 : ℝ) ^ α)⁻¹ - 1) * (2 : ℝ) ^ α| := (abs_mul _ _).symm
        _ = |(2 : ℝ) - (2 : ℝ) ^ α| := by
          rw [sub_mul, mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one, one_mul]
    have hlim_ratio : Filter.Tendsto (fun ε : ℝ ↦ num ε / den ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |(2 : ℝ) - (2 : ℝ) ^ α|) :=
      hratio_eq ▸ hnum_lim.div hden_lim hhalf_pos.ne'
    refine hlim_ratio.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < k)))]
      with ε hε
    obtain ⟨_, hsum1, hexcess, hpow⟩ := kFibreUnbalancedWeight_formulas hk hε.1 hε.2 hα0
    dsimp only [num, den]
    rw [hsum1, Real.one_rpow, hpow, hexcess]

/-- Infimum over all $k$-element positive probability fibres (`rem:kfibre`): for every `2 ≤ k`,
`0 < α`, and `α ≠ 1`, the infimum of the `g = 1` coarsening defect ratio over positive weights
`w : Fin k → ℝ` summing to `1` equals `|2 - 2 ^ α|`. -/
theorem kFibre_sInf_ratio_eq {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    sInf { r : ℝ | ∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      r = |∑ i : Fin k, w i ^ α - (∑ i : Fin k, w i) ^ α| /
        excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 } =
      |(2 : ℝ) - (2 : ℝ) ^ α| := by
  let S : Set ℝ := { r : ℝ | ∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    r = |∑ i : Fin k, w i ^ α - (∑ i : Fin k, w i) ^ α| /
      excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 }
  have hne : S.Nonempty := by
    let ε₀ : ℝ := 1 / (2 * (k : ℝ))
    have hε₀_mem : ε₀ ∈ Set.Ioo 0 (1 / (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      refine ⟨by positivity, ?_⟩
      exact div_lt_div_of_pos_left zero_lt_one hk_pos (by linarith)
    obtain ⟨hw_pos, hsum1, _⟩ := (kFibre_unbalanced_tendsto hk hα0 hα1).1 ε₀ hε₀_mem
    exact ⟨_, kFibreUnbalancedWeight k ε₀, hw_pos, hsum1, rfl⟩
  have hlb : ∀ r ∈ S, |(2 : ℝ) - (2 : ℝ) ^ α| ≤ r := by
    rintro r ⟨w, hw_pos, _, rfl⟩
    let π : Fin k → Unit := fun _ ↦ ()
    let lab : Fin k → Fin 1 := fun _ ↦ 0
    have hex_pos : 0 < excessFibrePowerSum w π α 1 :=
      excessFibrePowerSum_unit_pos hk hw_pos hα0
    have hci := coarse_ineq w hw_pos (hasSum_fintype w).summable π hα0 hα1
      (hasSum_fintype _).summable lab
    have htsum_w : (∑' i : Fin k, w i ^ α) = ∑ i : Fin k, w i ^ α := tsum_fintype _
    have htsum_zc : (∑' zc : Unit × Fin 1,
        (∑' u : { u : Fin k // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α) =
        (∑ i : Fin k, w i) ^ α := by
      rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_one]
      congr 1
      let e : { u : Fin k // π u = () ∧ lab u = 0 } ≃ Fin k :=
        { toFun := fun u ↦ u.1
          invFun := fun i ↦ ⟨i, rfl, rfl⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (e.tsum_eq w).trans (tsum_fintype w)
    rw [htsum_w, htsum_zc] at hci
    exact (le_div_iff₀ hex_pos).mpr hci
  refine le_antisymm ?_ (le_csInf hne hlb)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  obtain ⟨hmem, htend⟩ := kFibre_unbalanced_tendsto hk hα0 hα1
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem_nhds : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε ∈ Set.Ioo 0 (1 / (k : ℝ)) :=
    Ioo_mem_nhdsGT (one_div_pos.mpr hk_pos_real)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε ∈ Set.Ioo 0 (1 / (k : ℝ)) ∧
        |∑ i : Fin k, kFibreUnbalancedWeight k ε i ^ α -
            (∑ i : Fin k, kFibreUnbalancedWeight k ε i) ^ α| /
          excessFibrePowerSum (kFibreUnbalancedWeight k ε) (fun _ : Fin k ↦ ()) α 1 < y :=
    hmem_nhds.and (htend.eventually (gt_mem_nhds hy))
  obtain ⟨ε, hε, hr_lt⟩ := hev.exists
  obtain ⟨hw_pos, hsum1, _⟩ := hmem ε hε
  exact (csInf_le ⟨|(2 : ℝ) - (2 : ℝ) ^ α|, hlb⟩
    ⟨kFibreUnbalancedWeight k ε, hw_pos, hsum1, rfl⟩).trans hr_lt.le

/-- Equal-weight $k$-element fibre ratio (`rem:kfibre`): for `w i = 1 / k` (`2 ≤ k`, `0 < α`),
the `g = 1` coarsening defect ratio equals `|k - k ^ α| / (k - 1)`. -/
theorem kFibre_uniform_ratio_eq {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α) :
    let w : Fin k → ℝ := fun _ ↦ 1 / (k : ℝ)
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      0 < excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 ∧
      |∑ i : Fin k, w i ^ α - (∑ i : Fin k, w i) ^ α| /
          excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 =
        |(k : ℝ) - (k : ℝ) ^ α| / ((k : ℝ) - 1) := by
  intro w
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hw_pos : ∀ i : Fin k, 0 < w i := fun _ ↦ one_div_pos.mpr hk_pos
  have hsum1 : ∑ i : Fin k, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hk_pos.ne']
  have hanti : Antitone w := fun _ _ _ ↦ le_rfl
  have hex_pos : 0 < excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 :=
    excessFibrePowerSum_unit_pos hk hw_pos hα0
  have hex_eq : excessFibrePowerSum w (fun _ : Fin k ↦ ()) α 1 =
      ((k : ℝ) - 1) * (1 / (k : ℝ)) ^ α := by
    rw [excessFibrePowerSum_unit_of_antitone hw_pos hanti hα0]
    have hsplit : (∑ i : Fin k, if 1 ≤ i.val then w i ^ α else 0) =
        ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) ^ α := by
      have hite : ∀ i : Fin k, (if 1 ≤ i.val then w i ^ α else 0) =
          if i ∈ Finset.univ.filter (fun x : Fin k ↦ 1 ≤ x.val) then (1 / (k : ℝ)) ^ α else 0 :=
        fun i ↦ by simp [w]
      have hcard : (Finset.univ.filter (fun x : Fin k ↦ 1 ≤ x.val)).card = k - 1 := by
        have hcomp : Finset.univ.filter (fun x : Fin k ↦ 1 ≤ x.val) =
            Finset.univ.erase (⟨0, by omega⟩ : Fin k) := by
          ext x
          simp [Nat.one_le_iff_ne_zero, Fin.ext_iff]
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hsplit, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hsum_pow : (∑ i : Fin k, w i ^ α) = (k : ℝ) * (1 / (k : ℝ)) ^ α := by
    simp [w, Finset.sum_const, nsmul_eq_mul]
  have hk_rpow_pos : (0 : ℝ) < (k : ℝ) ^ α := Real.rpow_pos_of_pos hk_pos α
  have hk_inv_eq : (1 / (k : ℝ)) ^ α = ((k : ℝ) ^ α)⁻¹ := by
    rw [one_div, Real.inv_rpow hk_pos.le]
  refine ⟨hw_pos, hsum1, hex_pos, ?_⟩
  rw [hsum1, Real.one_rpow, hsum_pow, hex_eq, hk_inv_eq]
  have hnum_eq : |(k : ℝ) - (k : ℝ) ^ α| * ((k : ℝ) ^ α)⁻¹ =
      |(k : ℝ) * ((k : ℝ) ^ α)⁻¹ - 1| := by
    calc |(k : ℝ) - (k : ℝ) ^ α| * ((k : ℝ) ^ α)⁻¹
        = |(k : ℝ) - (k : ℝ) ^ α| * |((k : ℝ) ^ α)⁻¹| := by
          rw [abs_of_pos (inv_pos.mpr hk_rpow_pos)]
      _ = |((k : ℝ) - (k : ℝ) ^ α) * ((k : ℝ) ^ α)⁻¹| := (abs_mul _ _).symm
      _ = |(k : ℝ) * ((k : ℝ) ^ α)⁻¹ - 1| := by
          rw [sub_mul, mul_inv_cancel₀ hk_rpow_pos.ne']
  rw [← hnum_eq, mul_div_mul_right _ _ (inv_ne_zero hk_rpow_pos.ne')]

/-- Strict gap for equal weights (`rem:kfibre`): for `3 ≤ k`, `0 < α`, and `α ≠ 1`,
`|2 - 2 ^ α| < |k - k ^ α| / (k - 1)`. -/
theorem kFibre_uniform_ratio_gt {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    |(2 : ℝ) - (2 : ℝ) ^ α| < |(k : ℝ) - (k : ℝ) ^ α| / ((k : ℝ) - 1) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let θ : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have hθ0 : 0 < θ := div_pos (by linarith) hk_sub_pos
  have h1θ0 : 0 < 1 - θ := by
    have h1θ : 1 - θ = 1 / ((k : ℝ) - 1) := by dsimp [θ]; field_simp [hk_sub_pos.ne']; ring
    rw [h1θ]; exact one_div_pos.mpr hk_sub_pos
  have hsumθ : θ + (1 - θ) = 1 := by ring
  have hne1k : (1 : ℝ) ≠ k := by linarith
  have hcomb : θ • (1 : ℝ) + (1 - θ) • (k : ℝ) = 2 := by
    rw [smul_eq_mul, smul_eq_mul]; dsimp [θ]; field_simp [hk_sub_pos.ne']; ring
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have h2lt : (2 : ℝ) ^ α < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    have hklt : (k : ℝ) ^ α < k := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < k) hlt
    rw [abs_of_pos (sub_pos.mpr h2lt), abs_of_pos (sub_pos.mpr hklt), lt_div_iff₀ hk_sub_pos]
    have hsc := (Real.strictConcaveOn_rpow hα0 hlt).2 (Set.mem_Ici.mpr zero_le_one)
      (Set.mem_Ici.mpr (Nat.cast_nonneg k)) hne1k hθ0 h1θ0 hsumθ
    dsimp only at hsc
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.one_rpow, mul_one] at hsc
    have hsc_mul : ((k : ℝ) - 2) + (k : ℝ) ^ α < ((k : ℝ) - 1) * (2 : ℝ) ^ α := by
      have hmul := mul_lt_mul_of_pos_left hsc hk_sub_pos
      have hlhs : ((k : ℝ) - 1) * (θ * 1 + (1 - θ) * (k : ℝ) ^ α) =
          ((k : ℝ) - 2) + (k : ℝ) ^ α := by
        dsimp [θ]; field_simp [hk_sub_pos.ne']; ring
      linarith
    linarith
  · have h2gt : 2 < (2 : ℝ) ^ α := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt
    have hkgt : (k : ℝ) < (k : ℝ) ^ α := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < k) hgt
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2gt), abs_sub_comm (k : ℝ),
      abs_of_pos (sub_pos.mpr hkgt), lt_div_iff₀ hk_sub_pos]
    have hsc := (strictConvexOn_rpow hgt).2 (Set.mem_Ici.mpr zero_le_one)
      (Set.mem_Ici.mpr (Nat.cast_nonneg k)) hne1k hθ0 h1θ0 hsumθ
    dsimp only at hsc
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.one_rpow, mul_one] at hsc
    have hsc_mul : ((k : ℝ) - 1) * (2 : ℝ) ^ α < ((k : ℝ) - 2) + (k : ℝ) ^ α := by
      have hmul := mul_lt_mul_of_pos_left hsc hk_sub_pos
      have hrhs : ((k : ℝ) - 1) * (θ * 1 + (1 - θ) * (k : ℝ) ^ α) =
          ((k : ℝ) - 2) + (k : ℝ) ^ α := by
        dsimp [θ]; field_simp [hk_sub_pos.ne']; ring
      linarith
    linarith

end FibreProfileRemarks

end Papers.arxiv_2609_23922
end
