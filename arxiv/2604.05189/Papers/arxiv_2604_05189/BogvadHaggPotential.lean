module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05189.GrowthEstimate
public import Papers.arxiv_2604_05189.PotentialCompactness
public import Papers.arxiv_2604_05189.RieszMass

import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm

/-!
# The Bøgvad–Hägg Potential and Measure on Planar Voronoi Diagrams

For a finite set of distinct poles $S = \{z_1, \dots, z_b\} \subset \mathbb{C}$, this module
formalizes the Bøgvad–Hägg potential $\Xi_S : \mathbb{C} \to \mathbb{R}$ and its distributional
Riesz measure $\mu_S = (2\pi)^{-1} \Delta \Xi_S$ under standard Lean axioms:

- **Bøgvad–Hägg potential (`bogvadHaggPotential`)**: defined off $S$ by
  $(|S| - 1)^{-1} (-\log \psi_S(z) + \log \prod_{w \in S} |z - w|)$ and extended continuously
  across each pole $z \in S$ by
  $(|S| - 1)^{-1} \sum_{\zeta \in S \setminus \{z\}} \log |z - \zeta|$, together with the
  reciprocal-distance maximum formula, polynomial specialization for monic separable denominators
  $B$ (`S = poleSet B`), closed and open Voronoi cell representations, and the global
  positive-supremum identity
  $\Xi_S(z) = (|S| - 1)^{-1} \log \max_{w \in S} \prod_{\zeta \in S \setminus \{w\}} |z - \zeta|$.
- **Continuity, subharmonicity, and cell harmonicity**: global continuity on $\mathbb{C}$,
  plurisubharmonicity (subharmonicity) on $\mathbb{C}$ for $|S| \ge 2$, the circle-average
  sub-mean-value inequality, harmonicity on every open Voronoi cell and cell interior, and
  harmonicity on the complement $V_S^c$ of the Voronoi diagram.
- **Cocompact logarithmic asymptotics**: $\Xi_S(z) - \log |z| \to 0$ as $|z| \to \infty$ (and hence
  $\Xi_S(z) - \log |z| = O(1)$) for $|S| \ge 2$.
- **Bøgvad–Hägg measure (`bogvadHaggMeasure`)**: defined as `rieszMeasure (bogvadHaggPotential S)`,
  establishing the distributional Laplacian pairing $(2\pi)^{-1} \Delta \Xi_S = \mu_S$, vanishing on
  $V_S^c$, support containment $\mathrm{supp}\,\mu_S \subseteq V_S$, and unit total mass
  $\mu_S(\mathbb{C}) = 1$ for $|S| \ge 2$, plus the explicit two-pole benchmark $S = \{-1, 1\}$.

## Main declarations

- `Papers.arxiv_2604_05189.bogvadHaggPotential`,
  `Papers.arxiv_2604_05189.bogvadHaggPotential_eq_sup'_inv_of_notMem`,
  `Papers.arxiv_2604_05189.bogvadHaggPotential_poleSet_of_eval_ne_zero`,
  `Papers.arxiv_2604_05189.bogvadHaggPotential_eq_of_mem_voronoiCell`,
  `Papers.arxiv_2604_05189.bogvadHaggPotential_eq_of_mem_openVoronoiCell`,
  `Papers.arxiv_2604_05189.bogvadHaggPotential_eq_log_sup'`: definition and algebraic/cell
  representations of the Bøgvad–Hägg potential $\Xi_S$.
- `Papers.arxiv_2604_05189.continuous_bogvadHaggPotential`,
  `Papers.arxiv_2604_05189.isPlurisubharmonicOn_bogvadHaggPotential`,
  `Papers.arxiv_2604_05189.bogvadHaggPotential_le_circleAverage`,
  `Papers.arxiv_2604_05189.harmonicOnNhd_bogvadHaggPotential_openVoronoiCell`,
  `Papers.arxiv_2604_05189.harmonicOnNhd_bogvadHaggPotential_interior_voronoiCell`,
  `Papers.arxiv_2604_05189.harmonicOnNhd_bogvadHaggPotential_compl_voronoiDiagram`: continuity,
  subharmonicity, sub-mean-value property, and harmonicity on Voronoi cells.
- `Papers.arxiv_2604_05189.tendsto_bogvadHaggPotential_sub_log_norm_cocompact`,
  `Papers.arxiv_2604_05189.isBigO_bogvadHaggPotential_sub_log_norm_one`: cocompact asymptotics of
  $\Xi_S(z) - \log |z|$ as $|z| \to \infty$.
- `Papers.arxiv_2604_05189.bogvadHaggMeasure`,
  `Papers.arxiv_2604_05189.isDistributionalRieszMeasure_bogvadHaggMeasure`,
  `Papers.arxiv_2604_05189.integral_bogvadHaggPotential_mul_laplacian`,
  `Papers.arxiv_2604_05189.bogvadHaggMeasure_compl_voronoiDiagram_eq_zero`,
  `Papers.arxiv_2604_05189.support_bogvadHaggMeasure_subset_voronoiDiagram`,
  `Papers.arxiv_2604_05189.isProbabilityMeasure_bogvadHaggMeasure`,
  `Papers.arxiv_2604_05189.bogvadHaggMeasure_univ`,
  `Papers.arxiv_2604_05189.proposition_bogvadHagg`: Riesz measure properties and the combined
  Bøgvad–Hägg potential and measure theorem.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`),
Subsection 2.5 (`\label{sub:sec2_BH}`).

- Equation `\eqref{defXi}` and open-cell expansion: `bogvadHaggPotential`,
  `bogvadHaggPotential_eq_sup'_inv_of_notMem`, `bogvadHaggPotential_poleSet_of_eval_ne_zero`,
  `bogvadHaggPotential_poleSet_eq_sup'_inv_of_eval_ne_zero`,
  `bogvadHaggPotential_eq_of_mem_voronoiCell`, `bogvadHaggPotential_eq_of_mem_openVoronoiCell`,
  `bogvadHaggPotential_eq_log_sup'`.
- Proposition 4 (`\label{prop0}`) and Equation `\eqref{zcma1}`: `continuous_bogvadHaggPotential`,
  `isPlurisubharmonicOn_bogvadHaggPotential`, `bogvadHaggPotential_le_circleAverage`,
  `harmonicOnNhd_bogvadHaggPotential_openVoronoiCell`,
  `harmonicOnNhd_bogvadHaggPotential_interior_voronoiCell`,
  `harmonicOnNhd_bogvadHaggPotential_compl_voronoiDiagram`, `bogvadHaggMeasure`,
  `isDistributionalRieszMeasure_bogvadHaggMeasure`, `integral_bogvadHaggPotential_mul_laplacian`,
  `bogvadHaggMeasure_compl_voronoiDiagram_eq_zero`,
  `support_bogvadHaggMeasure_subset_voronoiDiagram`, `isProbabilityMeasure_bogvadHaggMeasure`,
  `bogvadHaggMeasure_univ`, `proposition_bogvadHagg`.
- Remark 5 (`\Xi(z) = \log |z| + O(1)` and total mass $1$):
  `tendsto_bogvadHaggPotential_sub_log_norm_cocompact`,
  `isBigO_bogvadHaggPotential_sub_log_norm_one`.

-/

@[expose] public section

open Filter MeasureTheory Metric Polynomial Set
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2604_05189

/-! ### 1. The Bøgvad–Hägg Potential and Cell Identities -/

/-- The Bøgvad–Hägg potential $\Xi_S : \mathbb{C} \to \mathbb{R}$ associated with a finite pole set
$S \subset \mathbb{C}$, defined off $S$ by
$(|S| - 1)^{-1} (-\log \psi_S(z) + \log \prod_{w \in S} |z - w|)$ and extended across each pole
$z \in S$ by $(|S| - 1)^{-1} \sum_{\zeta \in S \setminus \{z\}} \log |z - \zeta|$. -/
noncomputable def bogvadHaggPotential (S : Finset ℂ) (z : ℂ) : ℝ :=
  if z ∈ S then
    ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase z, Real.log ‖z - ζ‖
  else
    ((S.card : ℝ) - 1)⁻¹ *
      (-Real.log (poleDist S z) + Real.log ‖∏ w ∈ S, (z - w)‖)

/-- Definitional equality for `bogvadHaggPotential`. -/
theorem bogvadHaggPotential_def (S : Finset ℂ) (z : ℂ) :
    bogvadHaggPotential S z =
      if z ∈ S then
        ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase z, Real.log ‖z - ζ‖
      else
        ((S.card : ℝ) - 1)⁻¹ *
          (-Real.log (poleDist S z) + Real.log ‖∏ w ∈ S, (z - w)‖) :=
  rfl

/-- Formula for `bogvadHaggPotential S z` at a pole $z \in S$. -/
theorem bogvadHaggPotential_of_mem {S : Finset ℂ} {z : ℂ} (hz : z ∈ S) :
    bogvadHaggPotential S z = ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase z, Real.log ‖z - ζ‖ := by
  rw [bogvadHaggPotential_def]
  split_ifs
  rfl

/-- Formula for `bogvadHaggPotential S z` away from the pole set ($z \notin S$). -/
theorem bogvadHaggPotential_of_notMem {S : Finset ℂ} {z : ℂ} (hz : z ∉ S) :
    bogvadHaggPotential S z =
      ((S.card : ℝ) - 1)⁻¹ *
        (-Real.log (poleDist S z) + Real.log ‖∏ w ∈ S, (z - w)‖) := by
  rw [bogvadHaggPotential_def]
  split_ifs
  rfl

@[simp, grind =]
theorem bogvadHaggPotential_empty (z : ℂ) : bogvadHaggPotential ∅ z = 0 := by
  simp [bogvadHaggPotential_def]

@[simp, grind =]
theorem bogvadHaggPotential_singleton (w z : ℂ) : bogvadHaggPotential {w} z = 0 := by
  by_cases hz : z ∈ ({w} : Finset ℂ) <;> simp [bogvadHaggPotential_def, hz]

/-- Maximum-of-reciprocal-distances formula for `bogvadHaggPotential S z` at $z \notin S$ for any
nonempty finite pole set $S \subset \mathbb{C}$:
$\Xi_S(z) = (|S| - 1)^{-1} (\max_{w \in S} \log(|z - w|^{-1}) + \log \prod_{w \in S} |z - w|)$. -/
theorem bogvadHaggPotential_eq_sup'_inv_of_notMem {S : Finset ℂ} (hS : S.Nonempty) {z : ℂ}
    (hz : z ∉ S) :
    bogvadHaggPotential S z =
      ((S.card : ℝ) - 1)⁻¹ *
        ((S.sup' hS fun w ↦ Real.log (‖z - w‖⁻¹)) + Real.log ‖∏ w ∈ S, (z - w)‖) := by
  rw [bogvadHaggPotential_of_notMem hz]
  congr 2
  have hp_pos : 0 < poleDist S z := (poleDist_pos_iff hS).2 hz
  apply le_antisymm
  · obtain ⟨w₀, hw₀S, hw₀⟩ := exists_mem_norm_sub_eq_poleDist hS z
    have hlog : -Real.log (poleDist S z) = Real.log (‖z - w₀‖⁻¹) := by
      rw [← hw₀, Real.log_inv]
    rw [hlog]
    exact Finset.le_sup' (fun w ↦ Real.log (‖z - w‖⁻¹)) hw₀S
  · refine Finset.sup'_le hS _ fun w hw ↦ ?_
    rw [Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hp_pos (poleDist_le_norm_sub hw)

/-- Polynomial specialization of `bogvadHaggPotential` for a monic separable polynomial
$B \in \mathbb{C}[X]$ at any point $z \in \mathbb{C}$ with $B(z) \ne 0$. -/
theorem bogvadHaggPotential_poleSet_of_eval_ne_zero {B : Polynomial ℂ} (hmonic : B.Monic)
    (hsep : B.Separable) {z : ℂ} (hz : B.eval z ≠ 0) :
    bogvadHaggPotential (poleSet B) z =
      ((B.natDegree : ℝ) - 1)⁻¹ *
        (-Real.log (poleDist (poleSet B) z) + Real.log ‖B.eval z‖) := by
  have hz_notMem : z ∉ poleSet B := by
    rw [mem_poleSet_iff hmonic.ne_zero]
    exact hz
  have heval : B.eval z = ∏ w ∈ poleSet B, (z - w) := by
    conv_lhs => rw [eq_prod_poleSet hmonic hsep]
    simp [Polynomial.eval_prod]
  rw [bogvadHaggPotential_of_notMem hz_notMem, card_poleSet_eq_natDegree hmonic hsep, heval]

/-- Polynomial specialization of the reciprocal-distance maximum formula for `bogvadHaggPotential`
for a monic separable polynomial $B \in \mathbb{C}[X]$ with nonempty pole set at $B(z) \ne 0$. -/
theorem bogvadHaggPotential_poleSet_eq_sup'_inv_of_eval_ne_zero {B : Polynomial ℂ}
    (hmonic : B.Monic) (hsep : B.Separable) (hS : (poleSet B).Nonempty) {z : ℂ}
    (hz : B.eval z ≠ 0) :
    bogvadHaggPotential (poleSet B) z =
      ((B.natDegree : ℝ) - 1)⁻¹ *
        (((poleSet B).sup' hS fun w ↦ Real.log (‖z - w‖⁻¹)) + Real.log ‖B.eval z‖) := by
  have hz_notMem : z ∉ poleSet B := by
    rw [mem_poleSet_iff hmonic.ne_zero]
    exact hz
  have heval : B.eval z = ∏ w ∈ poleSet B, (z - w) := by
    conv_lhs => rw [eq_prod_poleSet hmonic hsep]
    simp [Polynomial.eval_prod]
  rw [bogvadHaggPotential_eq_sup'_inv_of_notMem hS hz_notMem,
    card_poleSet_eq_natDegree hmonic hsep, heval]

private lemma log_norm_prod_eq_sum_log {T : Finset ℂ} {z : ℂ} (hT : ∀ ζ ∈ T, z ≠ ζ) :
    Real.log ‖∏ ζ ∈ T, (z - ζ)‖ = ∑ ζ ∈ T, Real.log ‖z - ζ‖ := by
  rw [norm_prod, Real.log_prod]
  intro ζ hζ
  exact (norm_pos_iff.2 (sub_ne_zero.2 (hT ζ hζ))).ne'

/-- On the closed Voronoi cell of any pole $w \in S$, the Bøgvad–Hägg potential simplifies to
$\Xi_S(z) = (|S| - 1)^{-1} \sum_{\zeta \in S \setminus \{w\}} \log |z - \zeta|$. -/
theorem bogvadHaggPotential_eq_of_mem_voronoiCell {S : Finset ℂ} {w z : ℂ} (hw : w ∈ S)
    (hz : z ∈ Metric.voronoiCell (S : Set ℂ) w) :
    bogvadHaggPotential S z = ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase w, Real.log ‖z - ζ‖ := by
  have hp_eq : poleDist S z = ‖z - w‖ := (mem_voronoiCell_iff_poleDist_eq hw).1 hz
  by_cases hzS : z ∈ S
  · have hp0 : poleDist S z = 0 := (poleDist_eq_zero_iff ⟨w, hw⟩).2 hzS
    have hzw : z = w := sub_eq_zero.1 (norm_eq_zero.1 (hp_eq.symm.trans hp0))
    subst hzw
    exact bogvadHaggPotential_of_mem hw
  · rw [bogvadHaggPotential_of_notMem hzS, hp_eq]
    have hzw_pos : 0 < ‖z - w‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hzS (h ▸ hw))
    have herase_ne : ∀ ζ ∈ S.erase w, z ≠ ζ :=
      fun ζ hζ h ↦ hzS (h ▸ Finset.mem_of_mem_erase hζ)
    have herase_pos : 0 < ‖∏ ζ ∈ S.erase w, (z - ζ)‖ := by
      rw [norm_prod]
      exact Finset.prod_pos fun ζ hζ ↦ norm_pos_iff.2 (sub_ne_zero.2 (herase_ne ζ hζ))
    have hprod : ‖∏ u ∈ S, (z - u)‖ = ‖z - w‖ * ‖∏ ζ ∈ S.erase w, (z - ζ)‖ := by
      rw [← Finset.mul_prod_erase S (fun u ↦ z - u) hw, norm_mul]
    rw [hprod, Real.log_mul hzw_pos.ne' herase_pos.ne', log_norm_prod_eq_sum_log herase_ne]
    ring

/-- On the open Voronoi cell of any pole $w \in S$, the Bøgvad–Hägg potential equals
$(|S| - 1)^{-1} \sum_{\zeta \in S \setminus \{w\}} \log |z - \zeta|$. -/
theorem bogvadHaggPotential_eq_of_mem_openVoronoiCell {S : Finset ℂ} {w z : ℂ} (hw : w ∈ S)
    (hz : z ∈ Metric.openVoronoiCell (S : Set ℂ) w) :
    bogvadHaggPotential S z = ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase w, Real.log ‖z - ζ‖ :=
  bogvadHaggPotential_eq_of_mem_voronoiCell hw
    (Metric.openVoronoiCell_subset_voronoiCell (S : Set ℂ) w hz)

/-- For every nonempty finite pole set $S \subset \mathbb{C}$ and every $z \in \mathbb{C}$, the
maximum of the erased-product moduli
$\max_{w \in S} \prod_{\zeta \in S \setminus \{w\}} |z - \zeta|$ is strictly positive. -/
theorem sup'_norm_prod_erase_pos {S : Finset ℂ} (hS : S.Nonempty) (z : ℂ) :
    0 < S.sup' hS fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖ := by
  by_cases hz : z ∈ S
  · refine lt_of_lt_of_le ?_
      (Finset.le_sup' (fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) hz)
    rw [norm_prod]
    exact Finset.prod_pos fun ζ hζ ↦
      norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hζ).symm)
  · obtain ⟨w, hw⟩ := hS
    refine lt_of_lt_of_le ?_
      (Finset.le_sup' (fun u ↦ ‖∏ ζ ∈ S.erase u, (z - ζ)‖) hw)
    rw [norm_prod]
    exact Finset.prod_pos fun ζ hζ ↦
      norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz (h ▸ Finset.mem_of_mem_erase hζ))

/-- Global positive-supremum identity for `bogvadHaggPotential` across the entire complex plane
(including poles and Voronoi edges): for any nonempty $S \subset \mathbb{C}$ and all
$z \in \mathbb{C}$,
$\Xi_S(z) = (|S| - 1)^{-1} \log \max_{w \in S} \prod_{\zeta \in S \setminus \{w\}} |z - \zeta|$. -/
theorem bogvadHaggPotential_eq_log_sup' {S : Finset ℂ} (hS : S.Nonempty) (z : ℂ) :
    bogvadHaggPotential S z =
      ((S.card : ℝ) - 1)⁻¹ * Real.log (S.sup' hS fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) := by
  by_cases hz : z ∈ S
  · have hsup : (S.sup' hS fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) =
        ‖∏ ζ ∈ S.erase z, (z - ζ)‖ := by
      apply le_antisymm
      · refine Finset.sup'_le hS _ fun w hw ↦ ?_
        by_cases hwz : w = z
        · subst hwz; exact le_rfl
        · have h0 : ∏ ζ ∈ S.erase w, (z - ζ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hwz, hz⟩) (sub_self z)
          rw [h0, norm_zero]
          exact norm_nonneg _
      · exact Finset.le_sup' (fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) hz
    rw [bogvadHaggPotential_of_mem hz, hsup,
      log_norm_prod_eq_sum_log fun ζ hζ ↦ (Finset.ne_of_mem_erase hζ).symm]
  · obtain ⟨w₀, hw₀S, hw₀⟩ := exists_mem_norm_sub_eq_poleDist hS z
    have hzv : z ∈ Metric.voronoiCell (S : Set ℂ) w₀ :=
      (mem_voronoiCell_iff_poleDist_eq hw₀S).2 hw₀.symm
    have hw₀_pos : 0 < ‖z - w₀‖ := hw₀.symm ▸ (poleDist_pos_iff hS).2 hz
    have hsup : (S.sup' hS fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) =
        ‖∏ ζ ∈ S.erase w₀, (z - ζ)‖ := by
      apply le_antisymm
      · refine Finset.sup'_le hS _ fun w hw ↦ ?_
        have hle_norm : ‖z - w₀‖ ≤ ‖z - w‖ := hw₀.trans_le (poleDist_le_norm_sub hw)
        have hmul_eq : ‖z - w‖ * ‖∏ ζ ∈ S.erase w, (z - ζ)‖ =
            ‖z - w₀‖ * ‖∏ ζ ∈ S.erase w₀, (z - ζ)‖ := by
          rw [← norm_mul, Finset.mul_prod_erase S (fun u ↦ z - u) hw,
            ← norm_mul, Finset.mul_prod_erase S (fun u ↦ z - u) hw₀S]
        refine le_of_mul_le_mul_left ?_ hw₀_pos
        calc ‖z - w₀‖ * ‖∏ ζ ∈ S.erase w, (z - ζ)‖
            ≤ ‖z - w‖ * ‖∏ ζ ∈ S.erase w, (z - ζ)‖ :=
              mul_le_mul_of_nonneg_right hle_norm (norm_nonneg _)
          _ = ‖z - w₀‖ * ‖∏ ζ ∈ S.erase w₀, (z - ζ)‖ := hmul_eq
      · exact Finset.le_sup' (fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) hw₀S
    rw [bogvadHaggPotential_eq_of_mem_voronoiCell hw₀S hzv, hsup,
      log_norm_prod_eq_sum_log fun ζ hζ ↦ by rintro rfl; exact hz (Finset.mem_of_mem_erase hζ)]

/-! ### 2. Continuity, Subharmonicity, and Cell Harmonicity -/

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {T : Finset ι} (hT : T.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ T, Continuous (f i)) :
    Continuous (fun x ↦ T.sup' hT fun i ↦ f i x) := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    have heq : (fun x ↦ ({a} : Finset ι).sup' (Finset.singleton_nonempty a) fun i ↦ f i x) =
        f a := funext fun x ↦ Finset.sup'_singleton (f := fun i ↦ f i x)
    rw [heq]
    exact hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have h2 : Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun i ↦ f i x) =
        fun x ↦ max (f a x) (s.sup' hs fun i ↦ f i x) :=
      funext fun x ↦ Finset.sup'_cons hs (fun i ↦ f i x)
    rw [heq]
    exact h1.max h2

private lemma differentiable_finset_prod_sub (T : Finset ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ ζ ∈ T, (z - ζ)) := by
  induction T using Finset.cons_induction with
  | empty =>
    have heq : (fun z : ℂ ↦ ∏ ζ ∈ (∅ : Finset ℂ), (z - ζ)) = fun _ ↦ 1 :=
      funext fun _ ↦ Finset.prod_empty
    rw [heq]
    exact differentiable_const (1 : ℂ)
  | cons a s ha ih =>
    intro z
    have heq : (fun y : ℂ ↦ ∏ ζ ∈ Finset.cons a s ha, (y - ζ)) =
        fun y ↦ (y - a) * ∏ ζ ∈ s, (y - ζ) :=
      funext fun _ ↦ Finset.prod_cons ha
    rw [heq]
    exact (differentiableAt_id.fun_sub (differentiableAt_const a)).fun_mul (ih z)

/-- The Bøgvad–Hägg potential `bogvadHaggPotential S` is continuous on all of $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_bogvadHaggPotential (S : Finset ℂ) :
    Continuous (bogvadHaggPotential S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : bogvadHaggPotential ∅ = fun _ ↦ 0 := funext bogvadHaggPotential_empty
    rw [h0]
    exact continuous_const
  · have hsup_cont : Continuous (fun z : ℂ ↦ S.sup' hS fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) := by
      refine continuous_finset_sup' hS fun w _ ↦ ?_
      exact (differentiable_finset_prod_sub (S.erase w)).continuous.norm
    have hlog_cont :
        Continuous (fun z : ℂ ↦ Real.log (S.sup' hS fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖)) :=
      hsup_cont.log fun z ↦ (sup'_norm_prod_erase_pos hS z).ne'
    have heq : bogvadHaggPotential S =
        fun z ↦ ((S.card : ℝ) - 1)⁻¹ *
          Real.log (S.sup' hS fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) :=
      funext (bogvadHaggPotential_eq_log_sup' hS)
    rw [heq]
    exact continuous_const.mul hlog_cont

/-- The Bøgvad–Hägg potential `bogvadHaggPotential S` is locally integrable on $\mathbb{C}$ with
respect to planar Lebesgue measure. -/
theorem locallyIntegrable_bogvadHaggPotential (S : Finset ℂ) :
    LocallyIntegrable (bogvadHaggPotential S) volume :=
  (continuous_bogvadHaggPotential S).locallyIntegrable

private lemma isPlurisubharmonicOn_finset_sup' {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {T : Finset ι} (hT : T.Nonempty) {u : ι → V → EReal}
    {U : Set V} (hu : ∀ i ∈ T, Complex.IsPlurisubharmonicOn (u i) U) :
    Complex.IsPlurisubharmonicOn (fun z ↦ T.sup' hT fun i ↦ u i z) U := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact (hu a (Finset.mem_singleton_self a)).congr fun z _ ↦
      (Finset.sup'_singleton (f := fun i ↦ u i z)).symm
  | cons a s ha hs ih =>
    have h1 := hu a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)
    refine (h1.sup h2).congr fun z _ ↦ ?_
    rw [Pi.sup_apply, Finset.sup'_cons hs]

/-- Whenever $S \subset \mathbb{C}$ has at least two poles ($2 \le |S|$), the Bøgvad–Hägg potential
`bogvadHaggPotential S` is plurisubharmonic (subharmonic) on all of $\mathbb{C}$. -/
theorem isPlurisubharmonicOn_bogvadHaggPotential {S : Finset ℂ} (hS : 2 ≤ S.card) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (bogvadHaggPotential S z : EReal)) Set.univ := by
  have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hpsh_sup : Complex.IsPlurisubharmonicOn
      (fun z : ℂ ↦ S.sup' hS_ne fun w ↦
        ENNReal.log (ENNReal.ofReal ‖∏ ζ ∈ S.erase w, (z - ζ)‖)) Set.univ := by
    refine isPlurisubharmonicOn_finset_sup' hS_ne fun w _ ↦ ?_
    exact Complex.isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (differentiable_finset_prod_sub (S.erase w)).differentiableOn
  have hpsh_log : Complex.IsPlurisubharmonicOn
      (fun z : ℂ ↦ (Real.log (S.sup' hS_ne fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) : EReal))
      Set.univ := by
    refine hpsh_sup.congr fun z _ ↦ ?_
    dsimp only
    let f : ℂ → ℝ := fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖
    have hpos : 0 < S.sup' hS_ne f := sup'_norm_prod_erase_pos hS_ne z
    change (S.sup' hS_ne fun w ↦ ENNReal.log (ENNReal.ofReal (f w))) =
      (Real.log (S.sup' hS_ne f) : EReal)
    rw [← ENNReal.log_ofReal_of_pos hpos]
    apply le_antisymm
    · refine Finset.sup'_le hS_ne _ fun w hw ↦ ?_
      exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (Finset.le_sup' f hw))
    · obtain ⟨w₀, hw₀S, hw₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne f
      rw [hw₀_eq]
      exact Finset.le_sup' (fun w ↦ ENNReal.log (ENNReal.ofReal (f w))) hw₀S
  have hc_nonneg : 0 ≤ ((S.card : ℝ) - 1)⁻¹ := by
    have h2 : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
    exact inv_nonneg.2 (by linarith)
  refine (hpsh_log.const_mul hc_nonneg).congr fun z _ ↦ ?_
  dsimp only
  rw [← EReal.coe_mul, ← bogvadHaggPotential_eq_log_sup' hS_ne z]

/-- Sub-mean-value inequality for the Bøgvad–Hägg potential: for $|S| \ge 2$, every center
$z_0 \in \mathbb{C}$, and every radius $\rho > 0$,
$\Xi_S(z_0) \le \mathrm{circleAverage}(\Xi_S, z_0, \rho)$. -/
theorem bogvadHaggPotential_le_circleAverage {S : Finset ℂ} (hS : 2 ≤ S.card) (z₀ : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    bogvadHaggPotential S z₀ ≤ Real.circleAverage (bogvadHaggPotential S) z₀ ρ := by
  have hle := (isPlurisubharmonicOn_bogvadHaggPotential hS).le_circleAverage_of_pos
    (continuous_bogvadHaggPotential S).continuousOn (mem_univ z₀) (v := (1 : ℂ)) hρ (subset_univ _)
  have hfn : (fun ζ : ℂ ↦ bogvadHaggPotential S (z₀ + ζ • (1 : ℂ))) =
      fun ζ : ℂ ↦ bogvadHaggPotential S (ζ + z₀) := by
    ext ζ
    simp [add_comm]
  rwa [hfn, Real.circleAverage_map_add_const] at hle

private lemma harmonicAt_finset_sum {ι : Type*} (T : Finset ι) {f : ι → ℂ → ℝ}
    {z : ℂ} (hf : ∀ i ∈ T, InnerProductSpace.HarmonicAt (f i) z) :
    InnerProductSpace.HarmonicAt (fun y ↦ ∑ i ∈ T, f i y) z := by
  induction T using Finset.cons_induction with
  | empty =>
    have heq : (fun y : ℂ ↦ ∑ i ∈ (∅ : Finset ι), f i y) = fun _ ↦ 0 :=
      funext fun _ ↦ Finset.sum_empty
    rw [heq]
    exact InnerProductSpace.harmonicAt_const (0 : ℝ)
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun y : ℂ ↦ ∑ i ∈ Finset.cons a s ha, f i y) =
        f a + fun y ↦ ∑ i ∈ s, f i y :=
      funext fun _ ↦ Finset.sum_cons ha
    rw [heq]
    exact h1.add h2

/-- On every open Voronoi cell of a pole $w \in S$, the Bøgvad–Hägg potential
`bogvadHaggPotential S` is harmonic. -/
theorem harmonicOnNhd_bogvadHaggPotential_openVoronoiCell {S : Finset ℂ} {w : ℂ} (hw : w ∈ S) :
    InnerProductSpace.HarmonicOnNhd (bogvadHaggPotential S)
      (Metric.openVoronoiCell (S : Set ℂ) w) := by
  intro z hz
  have hsum : InnerProductSpace.HarmonicAt (fun y : ℂ ↦ ∑ ζ ∈ S.erase w, Real.log ‖y - ζ‖) z := by
    refine harmonicAt_finset_sum (S.erase w) fun ζ hζ ↦ ?_
    obtain ⟨hne, hζS⟩ := Finset.mem_erase.1 hζ
    exact TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex
      (mem_openVoronoiCell_imp_ne hz hζS hne)
  have hscaled : InnerProductSpace.HarmonicAt
      (fun y : ℂ ↦ ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase w, Real.log ‖y - ζ‖) z := by
    have heq : (fun y : ℂ ↦ ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase w, Real.log ‖y - ζ‖) =
        ((S.card : ℝ) - 1)⁻¹ • fun y : ℂ ↦ ∑ ζ ∈ S.erase w, Real.log ‖y - ζ‖ :=
      funext fun _ ↦ (smul_eq_mul _ _).symm
    rw [heq]
    exact hsum.const_smul
  have hev : (fun y : ℂ ↦ ((S.card : ℝ) - 1)⁻¹ * ∑ ζ ∈ S.erase w, Real.log ‖y - ζ‖) =ᶠ[𝓝 z]
      bogvadHaggPotential S := by
    filter_upwards [(isOpen_openVoronoiCell_finset S w).mem_nhds hz] with y hy
    exact (bogvadHaggPotential_eq_of_mem_openVoronoiCell hw hy).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).1 hscaled

/-- On the topological interior of every closed Voronoi cell of a pole $w \in S$, the Bøgvad–Hägg
potential `bogvadHaggPotential S` is harmonic. -/
theorem harmonicOnNhd_bogvadHaggPotential_interior_voronoiCell {S : Finset ℂ} {w : ℂ}
    (hw : w ∈ S) :
    InnerProductSpace.HarmonicOnNhd (bogvadHaggPotential S)
      (interior (Metric.voronoiCell (S : Set ℂ) w)) := by
  rw [interior_voronoiCell_eq_openVoronoiCell]
  exact harmonicOnNhd_bogvadHaggPotential_openVoronoiCell hw

/-- For any nonempty finite pole set $S \subset \mathbb{C}$, `bogvadHaggPotential S` is harmonic on
the complement `(voronoiDiagram S)ᶜ` of the Voronoi diagram. -/
theorem harmonicOnNhd_bogvadHaggPotential_compl_voronoiDiagram {S : Finset ℂ}
    (hS : S.Nonempty) :
    InnerProductSpace.HarmonicOnNhd (bogvadHaggPotential S) (voronoiDiagram S)ᶜ := by
  rw [compl_voronoiDiagram_eq_biUnion_openVoronoiCell hS]
  intro z hz
  rw [mem_iUnion₂] at hz
  obtain ⟨w, hwS, hzw⟩ := hz
  exact harmonicOnNhd_bogvadHaggPotential_openVoronoiCell hwS z hzw

/-! ### 3. Cocompact Logarithmic Asymptotics at Infinity -/

private lemma tendsto_log_norm_sub_sub_log_norm_cocompact (w : ℂ) :
    Tendsto (fun z : ℂ ↦ Real.log ‖z - w‖ - Real.log ‖z‖) (cocompact ℂ) (𝓝 0) := by
  have hwz : Tendsto (fun z : ℂ ↦ w / z) (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_div] using tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  have hnorm : Tendsto (fun z : ℂ ↦ ‖(1 : ℂ) - w / z‖) (cocompact ℂ) (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).sub hwz).norm
    rwa [sub_zero, norm_one] at h1
  have hlog : Tendsto (fun z : ℂ ↦ Real.log ‖(1 : ℂ) - w / z‖) (cocompact ℂ) (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
  refine hlog.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖w‖] with z hz
  have hz_pos : 0 < ‖z‖ := (norm_nonneg w).trans_lt hz
  have hz_ne : z ≠ 0 := norm_pos_iff.1 hz_pos
  have hzw_ne : z - w ≠ 0 := sub_ne_zero.2 fun h ↦ hz.ne' (congrArg norm h)
  have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.2 hzw_ne
  have hdiv : (1 : ℂ) - w / z = (z - w) / z := by
    rw [sub_div, div_self hz_ne]
  rw [hdiv, norm_div, Real.log_div hzw_pos.ne' hz_pos.ne']

private lemma tendsto_finset_sum_zero {α ι : Type*} (T : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} (hf : ∀ i ∈ T, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ T, f i x) l (𝓝 0) := by
  induction T using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sum_empty] using tendsto_const_nhds
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    exact hsum.congr fun x ↦ (Finset.sum_cons ha).symm

/-- Cocompact logarithmic asymptotic of the Bøgvad–Hägg potential: whenever $2 \le |S|$,
$\Xi_S(z) - \log \lVert z \rVert \to 0$ as $z \to \infty$ in `cocompact ℂ`. -/
theorem tendsto_bogvadHaggPotential_sub_log_norm_cocompact {S : Finset ℂ} (hS : 2 ≤ S.card) :
    Tendsto (fun z : ℂ ↦ bogvadHaggPotential S z - Real.log ‖z‖) (cocompact ℂ) (𝓝 0) := by
  have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hcard_ge : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
  have hden_ne : (S.card : ℝ) - 1 ≠ 0 := by linarith
  have hp_lim := tendsto_log_poleDist_sub_log_norm_cocompact hS_ne
  have hsum_lim :
      Tendsto (fun z : ℂ ↦ ∑ w ∈ S, (Real.log ‖z - w‖ - Real.log ‖z‖)) (cocompact ℂ) (𝓝 0) :=
    tendsto_finset_sum_zero S fun w _ ↦ tendsto_log_norm_sub_sub_log_norm_cocompact w
  have hcomb : Tendsto (fun z : ℂ ↦ ((S.card : ℝ) - 1)⁻¹ *
      (-(Real.log (poleDist S z) - Real.log ‖z‖) +
        ∑ w ∈ S, (Real.log ‖z - w‖ - Real.log ‖z‖))) (cocompact ℂ) (𝓝 0) := by
    simpa using (hp_lim.neg.add hsum_lim).const_mul (((S.card : ℝ) - 1)⁻¹)
  refine hcomb.congr' ?_
  let R : ℝ := (S.sup' hS_ne fun w ↦ ‖w‖) + 1
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  have hz_not_pole : ∀ w ∈ S, z ≠ w := by
    intro w hw hzw
    subst hzw
    have hle : ‖z‖ ≤ S.sup' hS_ne fun u ↦ ‖u‖ := Finset.le_sup' (fun u ↦ ‖u‖) hw
    linarith
  have hzS : z ∉ S := fun h ↦ hz_not_pole z h rfl
  rw [bogvadHaggPotential_of_notMem hzS, log_norm_prod_eq_sum_log hz_not_pole,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [hden_ne]
  ring

/-- Big-$O$ cocompact asymptotic of the Bøgvad–Hägg potential: for $2 \le |S|$,
$\Xi_S(z) - \log \lVert z \rVert = O(1)$ as $z \to \infty$. -/
theorem isBigO_bogvadHaggPotential_sub_log_norm_one {S : Finset ℂ} (hS : 2 ≤ S.card) :
    Asymptotics.IsBigO (cocompact ℂ)
      (fun z : ℂ ↦ bogvadHaggPotential S z - Real.log ‖z‖) (fun _ : ℂ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hlim := (tendsto_bogvadHaggPotential_sub_log_norm_cocompact hS).norm
  rw [norm_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with z hz
  simpa using hz.le

/-! ### 4. The Bøgvad–Hägg Measure and Combined Proposition -/

/-- The Bøgvad–Hägg measure $\mu_S = (2\pi)^{-1} \Delta \Xi_S$ on $\mathbb{C}$ associated with a
finite pole set $S \subset \mathbb{C}$, defined as the distributional Riesz measure of
`bogvadHaggPotential S`. -/
noncomputable def bogvadHaggMeasure (S : Finset ℂ) : MeasureTheory.Measure ℂ :=
  rieszMeasure (bogvadHaggPotential S)

/-- Definitional equality for `bogvadHaggMeasure`. -/
theorem bogvadHaggMeasure_def (S : Finset ℂ) :
    bogvadHaggMeasure S = rieszMeasure (bogvadHaggPotential S) :=
  rfl

/-- Every `bogvadHaggMeasure S` is a regular Borel measure on $\mathbb{C}$. -/
instance regular_bogvadHaggMeasure (S : Finset ℂ) : (bogvadHaggMeasure S).Regular := by
  rw [bogvadHaggMeasure_def]
  infer_instance

/-- Every `bogvadHaggMeasure S` is a locally finite Borel measure on $\mathbb{C}$. -/
instance isLocallyFiniteMeasure_bogvadHaggMeasure (S : Finset ℂ) :
    IsLocallyFiniteMeasure (bogvadHaggMeasure S) :=
  inferInstance

/-- For $2 \le |S|$, `bogvadHaggMeasure S` is the distributional Riesz measure
$(2\pi)^{-1} \Delta \Xi_S$ of `bogvadHaggPotential S`. -/
theorem isDistributionalRieszMeasure_bogvadHaggMeasure {S : Finset ℂ} (hS : 2 ≤ S.card) :
    IsDistributionalRieszMeasure (bogvadHaggPotential S) (bogvadHaggMeasure S) := by
  rw [bogvadHaggMeasure_def]
  exact isDistributionalRieszMeasure_rieszMeasure (continuous_bogvadHaggPotential S)
    (isPlurisubharmonicOn_bogvadHaggPotential hS)

/-- Distributional Laplacian pairing for `bogvadHaggMeasure S`: for $2 \le |S|$ and every smooth
compactly supported test function $\varphi$ on $\mathbb{C}$,
$(2\pi)^{-1} \int_{\mathbb{C}} \Xi_S(z) \Delta \varphi(z)\,dz = \int_{\mathbb{C}} \varphi\,d\mu_S$.
-/
theorem integral_bogvadHaggPotential_mul_laplacian {S : Finset ℂ} (hS : 2 ≤ S.card)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    (2 * Real.pi)⁻¹ * ∫ z, bogvadHaggPotential S z * Δ (φ : ℂ → ℝ) z =
      ∫ z, φ z ∂(bogvadHaggMeasure S) :=
  (isDistributionalRieszMeasure_iff.1 (isDistributionalRieszMeasure_bogvadHaggMeasure hS)).2.2 φ

/-- For $2 \le |S|$, `bogvadHaggMeasure S` assigns zero mass to the complement of the Voronoi
diagram $V_S$. -/
theorem bogvadHaggMeasure_compl_voronoiDiagram_eq_zero {S : Finset ℂ} (hS : 2 ≤ S.card) :
    bogvadHaggMeasure S (voronoiDiagram S)ᶜ = 0 := by
  have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
  rw [bogvadHaggMeasure_def]
  exact (rieszMeasure_eq_zero_of_harmonicOnNhd (continuous_bogvadHaggPotential S)
    (isPlurisubharmonicOn_bogvadHaggPotential hS) (isClosed_voronoiDiagram S).isOpen_compl
    (harmonicOnNhd_bogvadHaggPotential_compl_voronoiDiagram hS_ne)).1

/-- For $2 \le |S|$ and any pole $w \in S$, `bogvadHaggMeasure S` vanishes on the open Voronoi cell
of $w$. -/
theorem bogvadHaggMeasure_openVoronoiCell_eq_zero {S : Finset ℂ} (hS : 2 ≤ S.card) {w : ℂ}
    (hw : w ∈ S) :
    bogvadHaggMeasure S (Metric.openVoronoiCell (S : Set ℂ) w) = 0 := by
  rw [bogvadHaggMeasure_def]
  exact (rieszMeasure_eq_zero_of_harmonicOnNhd (continuous_bogvadHaggPotential S)
    (isPlurisubharmonicOn_bogvadHaggPotential hS) (isOpen_openVoronoiCell_finset S w)
    (harmonicOnNhd_bogvadHaggPotential_openVoronoiCell hw)).1

/-- For $2 \le |S|$, the topological support of `bogvadHaggMeasure S` is contained in the Voronoi
diagram $V_S$. -/
theorem support_bogvadHaggMeasure_subset_voronoiDiagram {S : Finset ℂ} (hS : 2 ≤ S.card) :
    (bogvadHaggMeasure S).support ⊆ voronoiDiagram S := by
  have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
  rw [bogvadHaggMeasure_def, ← compl_compl (voronoiDiagram S)]
  exact (rieszMeasure_eq_zero_of_harmonicOnNhd (continuous_bogvadHaggPotential S)
    (isPlurisubharmonicOn_bogvadHaggPotential hS) (isClosed_voronoiDiagram S).isOpen_compl
    (harmonicOnNhd_bogvadHaggPotential_compl_voronoiDiagram hS_ne)).2

/-- Whenever $2 \le |S|$, the Bøgvad–Hägg measure `bogvadHaggMeasure S` is a Borel probability
measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_bogvadHaggMeasure {S : Finset ℂ} (hS : 2 ≤ S.card) :
    IsProbabilityMeasure (bogvadHaggMeasure S) := by
  rw [bogvadHaggMeasure_def]
  exact isProbabilityMeasure_rieszMeasure_of_sub_log_norm_tendsto
    (continuous_bogvadHaggPotential S)
    (isPlurisubharmonicOn_bogvadHaggPotential hS)
    (tendsto_bogvadHaggPotential_sub_log_norm_cocompact hS)

/-- Whenever $2 \le |S|$, the Bøgvad–Hägg measure `bogvadHaggMeasure S` has total mass $1$ on
$\mathbb{C}$. -/
theorem bogvadHaggMeasure_univ {S : Finset ℂ} (hS : 2 ≤ S.card) :
    bogvadHaggMeasure S Set.univ = 1 :=
  (isProbabilityMeasure_bogvadHaggMeasure hS).measure_univ

/-- Whenever $2 \le |S|$, `bogvadHaggMeasure S` is a finite Borel measure on $\mathbb{C}$. -/
theorem isFiniteMeasure_bogvadHaggMeasure {S : Finset ℂ} (hS : 2 ≤ S.card) :
    IsFiniteMeasure (bogvadHaggMeasure S) :=
  ⟨by rw [bogvadHaggMeasure_univ hS]; exact ENNReal.one_lt_top⟩

/-- Every `bogvadHaggMeasure S` (for any finite $S \subset \mathbb{C}$, including $|S| \le 1$) is a
finite Borel measure on $\mathbb{C}$. -/
instance instIsFiniteMeasureBogvadHaggMeasure (S : Finset ℂ) :
    IsFiniteMeasure (bogvadHaggMeasure S) := by
  by_cases hS : 2 ≤ S.card
  · exact isFiniteMeasure_bogvadHaggMeasure hS
  · have hpot_zero : bogvadHaggPotential S = fun _ ↦ 0 := by
      ext z
      have hle : S.card ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [Finset.card_eq_zero.1 h0, bogvadHaggPotential_empty]
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (Nat.le_antisymm hle hpos)
        rw [bogvadHaggPotential_singleton]
    have hmass : rieszMeasure (fun _ : ℂ ↦ (0 : ℝ)) Set.univ = ENNReal.ofReal 0 :=
      (rieszMeasure_univ_of_sub_log_norm_tendsto_zero (α := 0) continuous_const
        (Complex.isPlurisubharmonicOn_coe_const 0 Set.univ) (by simp)).2
    refine ⟨?_⟩
    rw [bogvadHaggMeasure_def, hpot_zero, hmass, ENNReal.ofReal_zero]
    exact ENNReal.zero_lt_top

/-- Combined fundamental properties of the Bøgvad–Hägg potential $\Xi_S$ and its Riesz measure
$\mu_S = (2\pi)^{-1} \Delta \Xi_S$ for any finite pole set $S \subset \mathbb{C}$ with $|S| \ge 2$:
$\Xi_S$ is continuous and plurisubharmonic on $\mathbb{C}$, harmonic on the interior of every
Voronoi cell of $S$, and $\mu_S$ is its distributional Riesz measure, a probability measure on
$\mathbb{C}$ supported on the Voronoi diagram $V_S$. -/
theorem proposition_bogvadHagg {S : Finset ℂ} (hS : 2 ≤ S.card) :
    Continuous (bogvadHaggPotential S) ∧
      Complex.IsPlurisubharmonicOn (fun z ↦ (bogvadHaggPotential S z : EReal)) Set.univ ∧
      (∀ w ∈ S, InnerProductSpace.HarmonicOnNhd (bogvadHaggPotential S)
        (interior (Metric.voronoiCell (S : Set ℂ) w))) ∧
      IsDistributionalRieszMeasure (bogvadHaggPotential S) (bogvadHaggMeasure S) ∧
      IsProbabilityMeasure (bogvadHaggMeasure S) ∧
      (bogvadHaggMeasure S).support ⊆ voronoiDiagram S :=
  ⟨continuous_bogvadHaggPotential S,
    isPlurisubharmonicOn_bogvadHaggPotential hS,
    fun _ hw ↦ harmonicOnNhd_bogvadHaggPotential_interior_voronoiCell hw,
    isDistributionalRieszMeasure_bogvadHaggMeasure hS,
    isProbabilityMeasure_bogvadHaggMeasure hS,
    support_bogvadHaggMeasure_subset_voronoiDiagram hS⟩

/-! ### 5. Explicit Two-Pole Benchmark ($S = \{-1, 1\}$) -/

/-- For the canonical two-pole configuration $S = \{-1, 1\} \subset \mathbb{C}$, the Bøgvad–Hägg
potential equals $\log \max(\lVert z + 1 \rVert, \lVert z - 1 \rVert)$ at every point
$z \in \mathbb{C}$. -/
theorem bogvadHaggPotential_pair_neg_one_one (z : ℂ) :
    bogvadHaggPotential ({-1, 1} : Finset ℂ) z = Real.log (max ‖z + 1‖ ‖z - 1‖) := by
  let S : Finset ℂ := {-1, 1}
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hS_ne : S.Nonempty := ⟨-1, by simp [S]⟩
  have hcard : S.card = 2 := Finset.card_pair hne
  have herase_neg : S.erase (-1 : ℂ) = {1} := by
    ext u
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
  have herase_pos : S.erase (1 : ℂ) = {-1} := by
    ext u
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
  have hsup : (S.sup' hS_ne fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) = max ‖z + 1‖ ‖z - 1‖ := by
    apply le_antisymm
    · refine Finset.sup'_le hS_ne _ fun w hw ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rw [herase_neg, Finset.prod_singleton]
        exact le_max_right _ _
      · rw [herase_pos, Finset.prod_singleton, sub_neg_eq_add]
        exact le_max_left _ _
    · refine max_le ?_ ?_
      · have hmem : (1 : ℂ) ∈ S := by simp [S]
        have hle := Finset.le_sup' (fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) hmem
        simpa only [herase_pos, Finset.prod_singleton, sub_neg_eq_add] using hle
      · have hmem : (-1 : ℂ) ∈ S := by simp [S]
        have hle := Finset.le_sup' (fun w ↦ ‖∏ ζ ∈ S.erase w, (z - ζ)‖) hmem
        simpa only [herase_neg, Finset.prod_singleton] using hle
  change bogvadHaggPotential S z = _
  rw [bogvadHaggPotential_eq_log_sup' hS_ne z, hcard, hsup]
  norm_num

/-- For the two-pole configuration $\{-1, 1\} \subset \mathbb{C}$, `bogvadHaggMeasure {-1, 1}` is a
probability measure whose support lies on the imaginary axis
$\{z \in \mathbb{C} : \mathrm{Re}(z) = 0\}$. -/
theorem isProbabilityMeasure_and_support_bogvadHaggMeasure_pair_neg_one_one :
    IsProbabilityMeasure (bogvadHaggMeasure ({-1, 1} : Finset ℂ)) ∧
      (bogvadHaggMeasure ({-1, 1} : Finset ℂ)).support ⊆ {z : ℂ | z.re = 0} := by
  have hcard : 2 ≤ ({-1, 1} : Finset ℂ).card := by
    rw [Finset.card_pair (by norm_num : (-1 : ℂ) ≠ 1)]
  exact ⟨isProbabilityMeasure_bogvadHaggMeasure hcard,
    (support_bogvadHaggMeasure_subset_voronoiDiagram hcard).trans
      voronoiDiagram_pair_neg_one_one.subset⟩

end Papers.arxiv_2604_05189

end
