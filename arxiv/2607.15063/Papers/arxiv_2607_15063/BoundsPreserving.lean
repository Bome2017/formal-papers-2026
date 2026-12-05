module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Huang, Eric Chung, Wing Tat Leung,
   "An Adaptive and Physics-Preserving Multiscale Method for Two-Phase Flow Simulations in
   High-Contrast Heterogeneous Porous Media", arXiv:2607.15063,
   https://arxiv.org/abs/2607.15063. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15063.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Bounds-Preserving Saturation Property and CFL Conditions for P-IMPES

This module formalizes Section 4.2 (`main.tex:686–865`) and the Lemma 4.3 Step 2 CFL
convex-combination nonnegativity (`main.tex:1163`) for the fine-scale and multiscale P-IMPES
schemes under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15063.p0_exists_fracFlow_le_linear`,
  `Papers.arxiv_2607_15063.p0_peacemanSink_upper_bound`,
  `Papers.arxiv_2607_15063.p0_peacemanSink_two_sided_bound`: cellwise `P0Space` wrappers for
  Lemmas 4.1 and 4.2 (repaired).
* `Papers.arxiv_2607_15063.pimpesSatUpdate_sat_eq_phaseFlux`,
  `Papers.arxiv_2607_15063.porosity_mul_sat_sub_pimpesSatUpdate_eq`,
  `Papers.arxiv_2607_15063.pimpesSatUpdate_sat_eq_phaseFlux_uniform`: effective phase-flux
  update decompositions `(4.4)`–`(4.5)` for both wetting and non-wetting phases.
* `Papers.arxiv_2607_15063.outflowDirs`, `Papers.arxiv_2607_15063.signChangingOutflowDirs`,
  `Papers.arxiv_2607_15063.pimpesSatUpdate_sat_ge_outflow_lower`: outgoing/incoming edge
  splitting and inflow-dropping lower bound.
* `Papers.arxiv_2607_15063.theorem41_signChanging_cfl`,
  `Papers.arxiv_2607_15063.theorem41_exists_signChanging_cfl`,
  `Papers.arxiv_2607_15063.theorem41_boundsPreserving`,
  `Papers.arxiv_2607_15063.theorem41_peaceman_boundsPreserving`: Theorem 4.1 bounds-preserving
  property for both phases under sign-changing and unconditional CFL restrictions.
* `Papers.arxiv_2607_15063.maxPhaseOutflowFlux`,
  `Papers.arxiv_2607_15063.maxScaledOutflowFlux`,
  `Papers.arxiv_2607_15063.boundsPreserving_of_phaseFluxCFL`,
  `Papers.arxiv_2607_15063.boundsPreserving_of_scaledPhaseFluxCFL`,
  `Papers.arxiv_2607_15063.lipProdFracFlow`, `Papers.arxiv_2607_15063.convCapCFLNumber`,
  `Papers.arxiv_2607_15063.zeroCap_convexComb_coeffs_nonneg_of_cfl`: Remark phase-flux CFL
  forms, numerical convective-capillary CFL $\theta_{\mathrm{cfl}}$, and Lemma 4.3 Step 2
  convex-combination nonnegativity.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 4.2 (lines 686–865):
  Lemmas 4.1–4.2, equations `(4.4)`–`(4.5)`, Theorem 4.1, and the CFL Remark.
* `main.tex`, Section 4.3 (line 1163): zero-capillary CFL
  convex-combination coefficient nonnegativity in Lemma 4.3 Step 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_15063

open FiniteElement.MixedCEM

/-! ### 1. Cellwise Lemmas 4.1–4.2 on `P0Space` and Saturation Helpers -/

/-- Positive lower bounds on both phase saturations force $S_\alpha \in (0, 1)$ for both
phases. -/
theorem sat_mem_Ioo_of_st_pos_le {St : Phase → ℝ} {s : ℝ}
    (hSt : ∀ α : Phase, 0 < St α ∧ St α ≤ α.sat s) :
    s ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ α : Phase, α.sat s ∈ Set.Ioo (0 : ℝ) 1 := by
  have hw := hSt .wetting
  have hn := hSt .nonwetting
  simp only [Phase.sat_wetting, Phase.sat_nonwetting] at hw hn
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hw.1 hw.2, by linarith⟩
  exact ⟨hs, fun α ↦ (Phase.sat_mem_Ioo_iff α s).mpr hs⟩

/-- Cellwise saturation lower bounds `0 < St α ≤ α.sat (Sw i j)` imply `Sw i j ∈ (0, 1)` on every
fine cell. -/
theorem p0_mem_Ioo_of_st_pos_le {G : NestedGrid2D} {St : Phase → ℝ}
    {Sw : P0Space G.fineN1 G.fineN2}
    (hSt : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < St α ∧ St α ≤ α.sat (Sw i j)) :
    (∀ i j, Sw i j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
        α.sat (Sw i j) ∈ Set.Ioo (0 : ℝ) 1) :=
  ⟨fun i j ↦ (sat_mem_Ioo_of_st_pos_le fun α ↦ hSt α i j).1,
   fun α i j ↦ (sat_mem_Ioo_of_st_pos_le fun β ↦ hSt β i j).2 α⟩

/-- Cellwise linear upper bound on fractional flow (Lemma 4.1) using `F.linearFracFlowBound α`. -/
theorem p0_fracFlow_le_linearFracFlowBound (G : NestedGrid2D) (F : TwoPhaseFluid) (α : Phase)
    {Sw : P0Space G.fineN1 G.fineN2} (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    F.fracFlow α (Sw i j) ≤ F.linearFracFlowBound α * α.sat (Sw i j) :=
  F.fracFlow_le_linearFracFlowBound_mul_sat α (hSw i j)

/-- Lemma 4.1 lifted uniformly to `P0Space`: for each phase $\alpha$, there exists $l_\alpha > 0$
such that $f_\alpha(S_w|_{K^h}) \le l_\alpha S_\alpha|_{K^h}$ on every fine cell for every
saturation field in $[0, 1]$. -/
theorem p0_exists_fracFlow_le_linear (G : NestedGrid2D) (F : TwoPhaseFluid) (α : Phase) :
    ∃ l > 0, ∀ (Sw : P0Space G.fineN1 G.fineN2),
      (∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (i : Fin G.fineN1) (j : Fin G.fineN2), F.fracFlow α (Sw i j) ≤ l * α.sat (Sw i j) :=
  ⟨F.linearFracFlowBound α, F.linearFracFlowBound_pos α,
    fun _ hSw i j ↦ F.fracFlow_le_linearFracFlowBound_mul_sat α (hSw i j)⟩

/-- Upwind-edge linear upper bound on fractional flow when `Sw` lies in `[0, 1]`. -/
theorem upwindWetSat_fracFlow_le_linear (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    {Sw : P0Space G.fineN1 G.fineN2} (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    F.fracFlow α (upwindWetSat G uPhase α Sw i j d) ≤
      F.linearFracFlowBound α * α.sat (upwindWetSat G uPhase α Sw i j d) :=
  F.fracFlow_le_linearFracFlowBound_mul_sat α (upwindWetSat_mem_Icc uPhase α hSw i j d)

/-- Lemma 4.2 (repaired upper bound) on `P0Space`: for any bounded nonpositive total sink `Ft ≤ 0`
with `|Ft i j| ≤ M` (`M > 0`), there exists `l₂ > 0` such that the Peaceman production sink
satisfies `F_α ≤ 0`, `|F_α| ≤ l₂ S_α`, and `-l₂ S_α ≤ F_α` on every fine cell. -/
theorem p0_peacemanSink_upper_bound (G : NestedGrid2D) (F : TwoPhaseFluid) (α : Phase)
    {Ft Sw : P0Space G.fineN1 G.fineN2} {M : ℝ}
    (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1)
    (hSink : ∀ i j, Ft i j ≤ 0) (hM : 0 < M) (hFt : ∀ i j, |Ft i j| ≤ M) :
    ∃ l₂ > 0, ∀ (i : Fin G.fineN1) (j : Fin G.fineN2),
      F.peacemanSink α (Ft i j) (Sw i j) ≤ 0 ∧
      |F.peacemanSink α (Ft i j) (Sw i j)| ≤ l₂ * α.sat (Sw i j) ∧
      -l₂ * α.sat (Sw i j) ≤ F.peacemanSink α (Ft i j) (Sw i j) := by
  refine ⟨F.linearFracFlowBound α * M, mul_pos (F.linearFracFlowBound_pos α) hM, fun i j ↦ ?_⟩
  refine ⟨?_, F.abs_peacemanSink_le α (hFt i j) (hSw i j),
    F.neg_mul_le_peacemanSink α (hFt i j) (hSw i j)⟩
  rw [TwoPhaseFluid.peacemanSink_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (F.fracFlow_nonneg α (Sw i j)) (hSink i j)

/-- Lemma 4.2 (repaired two-sided bound) on `P0Space`: when `Ft i j ≤ -c₀ < 0` and
`0 < F.fracFlow α Sw₀` at `α.sat Sw₀ = St`, there exist `l₁, l₂ > 0` such that
`l₁ S_α ≤ |F_α| ≤ l₂ S_α` on every fine cell satisfying `St ≤ α.sat (Sw i j)`. -/
theorem p0_peacemanSink_two_sided_bound (G : NestedGrid2D) (F : TwoPhaseFluid) (α : Phase)
    {Ft Sw : P0Space G.fineN1 G.fineN2} {c₀ St Sw₀ : ℝ}
    (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1)
    (hc₀ : 0 < c₀) (hFt : ∀ i j, Ft i j ≤ -c₀)
    (hSw₀ : α.sat Sw₀ = St) (hf₀ : 0 < F.fracFlow α Sw₀)
    (hSt : ∀ i j, St ≤ α.sat (Sw i j)) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∀ (i : Fin G.fineN1) (j : Fin G.fineN2),
      l₁ * α.sat (Sw i j) ≤ |F.peacemanSink α (Ft i j) (Sw i j)| ∧
      |F.peacemanSink α (Ft i j) (Sw i j)| ≤ l₂ * α.sat (Sw i j) := by
  set f := fun p : Fin G.fineN1 × Fin G.fineN2 ↦ |Ft p.1 p.2|
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hc₀_le_M : c₀ ≤ M := by
    let p₀ : Fin G.fineN1 × Fin G.fineN2 := (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩)
    have h0 := hFt p₀.1 p₀.2
    have habs : c₀ ≤ f p₀ := by dsimp [f]; rw [abs_of_neg (by linarith)]; linarith
    exact habs.trans (Finset.le_sup' f (Finset.mem_univ p₀))
  refine ⟨F.fracFlow α Sw₀ * c₀, mul_pos hf₀ hc₀,
    F.linearFracFlowBound α * M,
    mul_pos (F.linearFracFlowBound_pos α) (hc₀.trans_le hc₀_le_M), fun i j ↦ ⟨?_,
      F.abs_peacemanSink_le α (Finset.le_sup' f (Finset.mem_univ (i, j))) (hSw i j)⟩⟩
  have habs_Ft : c₀ ≤ |Ft i j| := by
    rw [abs_of_neg (by linarith [hFt i j])]; linarith [hFt i j]
  have hsat : α.sat (Sw i j) ≤ 1 :=
    ((Phase.sat_nonneg_and_le_one_iff α (Sw i j)).mpr (hSw i j)).2
  have hmono : F.fracFlow α Sw₀ ≤ F.fracFlow α (Sw i j) :=
    F.fracFlow_mono_of_sat_le α (by linarith [hSw₀, hSt i j])
  rw [TwoPhaseFluid.peacemanSink_apply, abs_mul,
    abs_of_nonneg (F.fracFlow_nonneg α (Sw i j))]
  calc (F.fracFlow α Sw₀ * c₀) * α.sat (Sw i j)
      ≤ F.fracFlow α Sw₀ * c₀ := by nlinarith [mul_pos hf₀ hc₀]
    _ ≤ F.fracFlow α (Sw i j) * |Ft i j| :=
        mul_le_mul hmono habs_Ft hc₀.le (F.fracFlow_nonneg α (Sw i j))

/-- Unconditional lower bound for any Peaceman source/sink field across `Sw i j ∈ [0, 1]`, valid
on both production (`Ft ≤ 0`) and injection (`Ft ≥ 0`) cells. -/
theorem p0_peacemanSourceOrSink_lower_bound (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Ft : P0Space G.fineN1 G.fineN2) {Sw : P0Space G.fineN1 G.fineN2}
    (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1) :
    let l₂ : ℝ := max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ |Ft p.1 p.2|)
    0 ≤ l₂ ∧ ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      -l₂ * α.sat (Sw i j) ≤ F.peacemanSink α (Ft i j) (Sw i j) := by
  set f := fun p : Fin G.fineN1 × Fin G.fineN2 ↦ |Ft p.1 p.2|
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  set Lmax : ℝ := max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting)
  have hLmax_nn : 0 ≤ Lmax := (F.linearFracFlowBound_pos .wetting).le.trans (le_max_left _ _)
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans
      (Finset.le_sup' f (Finset.mem_univ (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩)))
  refine ⟨mul_nonneg hLmax_nn hM_nn, fun α i j ↦ ?_⟩
  have hneg : -(F.linearFracFlowBound α * M) * α.sat (Sw i j) ≤
      F.peacemanSink α (Ft i j) (Sw i j) :=
    F.neg_mul_le_peacemanSink α (Finset.le_sup' f (Finset.mem_univ (i, j))) (hSw i j)
  have hLα : F.linearFracFlowBound α ≤ Lmax := by
    cases α <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hsat_nn : 0 ≤ α.sat (Sw i j) :=
    ((Phase.sat_nonneg_and_le_one_iff α (Sw i j)).mpr (hSw i j)).1
  have hmul : F.linearFracFlowBound α * M ≤ Lmax * M :=
    mul_le_mul_of_nonneg_right hLα hM_nn
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hmul) hsat_nn).trans hneg

/-! ### 2. Effective Phase Velocity and Update Decompositions `(4.4)`–`(4.5)` -/

@[simp] theorem effPhaseOutwardFlux_wetting (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    effPhaseOutwardFlux G F uPhase .wetting Sw ut ξc i j d =
      cellOutwardFlux ut i j d -
        F.fracFlow .nonwetting (upwindWetSat G uPhase .nonwetting Sw i j d) *
          cellOutwardFlux ξc i j d := by
  simp [effPhaseOutwardFlux_def]

@[simp] theorem effPhaseOutwardFlux_nonwetting (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    effPhaseOutwardFlux G F uPhase .nonwetting Sw ut ξc i j d =
      cellOutwardFlux ut i j d +
        F.fracFlow .wetting (upwindWetSat G uPhase .wetting Sw i j d) *
          cellOutwardFlux ξc i j d := by
  simp [effPhaseOutwardFlux_def]

/-- Uniform bound on effective phase edge normal fluxes via the global $L^\infty$ velocity norms
of `ut` and `ξc`. -/
theorem abs_effPhaseOutwardFlux_le (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    |effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d| ≤ linfVelNorm G ut + linfVelNorm G ξc := by
  rw [effPhaseOutwardFlux_def]
  have hf_nn := F.fracFlow_nonneg α.other (upwindWetSat G uPhase α.other Sw i j d)
  have hf_le := F.fracFlow_le_one α.other (upwindWetSat G uPhase α.other Sw i j d)
  calc |cellOutwardFlux ut i j d -
          α.sign * F.fracFlow α.other (upwindWetSat G uPhase α.other Sw i j d) *
            cellOutwardFlux ξc i j d|
      ≤ |cellOutwardFlux ut i j d| +
          |α.sign * F.fracFlow α.other (upwindWetSat G uPhase α.other Sw i j d) *
            cellOutwardFlux ξc i j d| := abs_sub _ _
    _ = |cellOutwardFlux ut i j d| +
          F.fracFlow α.other (upwindWetSat G uPhase α.other Sw i j d) *
            |cellOutwardFlux ξc i j d| := by
        rw [abs_mul, abs_mul, Phase.abs_sign, one_mul, abs_of_nonneg hf_nn]
    _ ≤ linfVelNorm G ut + 1 * linfVelNorm G ξc :=
        add_le_add (abs_cellOutwardFlux_le_linfVelNorm G ut i j d)
          (mul_le_mul hf_le (abs_cellOutwardFlux_le_linfVelNorm G ξc i j d)
            (abs_nonneg _) zero_le_one)
    _ = linfVelNorm G ut + linfVelNorm G ξc := by ring

/-- Edge-length to cell-area ratio bound `|F| / |K^h| ≤ 1 / h_min` on arbitrary rectangular
fine cells. -/
theorem edgeLength_div_cellArea_le_inv_fineMinWidth (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    edgeLength G i j d / G.cellArea i j ≤ 1 / G.fineMinWidth := by
  rw [G.cellArea_def]
  cases d
  · rw [edgeLength_west, div_mul_eq_div_div, div_right_comm, div_self (G.fineWidth2_pos j).ne']
    exact div_le_div_of_nonneg_left zero_le_one G.fineMinWidth_pos (G.fineMinWidth_le_width1 i)
  · rw [edgeLength_east, div_mul_eq_div_div, div_right_comm, div_self (G.fineWidth2_pos j).ne']
    exact div_le_div_of_nonneg_left zero_le_one G.fineMinWidth_pos (G.fineMinWidth_le_width1 i)
  · rw [edgeLength_south, mul_comm (G.fineWidth1 i), div_mul_eq_div_div, div_right_comm,
      div_self (G.fineWidth1_pos i).ne']
    exact div_le_div_of_nonneg_left zero_le_one G.fineMinWidth_pos (G.fineMinWidth_le_width2 j)
  · rw [edgeLength_north, mul_comm (G.fineWidth1 i), div_mul_eq_div_div, div_right_comm,
      div_self (G.fineWidth1_pos i).ne']
    exact div_le_div_of_nonneg_left zero_le_one G.fineMinWidth_pos (G.fineMinWidth_le_width2 j)

private lemma pimpesNonwetSatUpdate_eq_pimpesPhaseSatUpdate_of_cellCons (G : NestedGrid2D)
    (F : TwoPhaseFluid) (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2)
    (hcons : betaTotal G F uPhase ut (cellIndicator i j) Sw =
      l2PressureFormOn G G.fullCells Ft (cellIndicator i j))
    (hFsum : Fw i j + Fn i j = Ft i j) :
    1 - pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j =
      pimpesPhaseSatUpdate G F uPhase .nonwetting Δt Fn Sw ut ξc i j := by
  rw [pimpesSatUpdate_apply, pimpesPhaseSatUpdate_apply, Phase.sat_nonwetting,
    Phase.sign_nonwetting, l2PressureFormOn_fullCells_cellIndicator,
    l2PressureFormOn_fullCells_cellIndicator]
  rw [betaTotal_def, l2PressureFormOn_fullCells_cellIndicator] at hcons
  have hFcell : G.cellArea i j * Fw i j + G.cellArea i j * Fn i j = G.cellArea i j * Ft i j := by
    rw [← mul_add, hFsum]
  linear_combination (Δt / (F.porosity * G.cellArea i j)) * (hcons - hFcell)

/-- Phasewise update decomposition `(4.5)` for both wetting and non-wetting saturations
`α.sat (pimpesSatUpdate ... i j)` under fine-grid total mass conservation `(3.7)` and
`Fw + Fn = Ft`. -/
theorem pimpesSatUpdate_sat_eq_phaseFlux (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft)
    (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) =
      α.sat (Sw i j) +
        (Δt / F.porosity) * (match α with | .wetting => Fw i j | .nonwetting => Fn i j) -
        (Δt / (F.porosity * G.cellArea i j)) *
          ∑ d : Dir2D, edgeLength G i j d *
            F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
  cases α
  · rw [Phase.sat_wetting, pimpesSatUpdate_def]
    exact pimpesPhaseSatUpdate_eq_effPhaseOutwardFlux G F uPhase .wetting Δt Fw Sw ut ξc i j
  · rw [Phase.sat_nonwetting,
      pimpesNonwetSatUpdate_eq_pimpesPhaseSatUpdate_of_cellCons
        G F uPhase Δt Fw Fn Ft Sw ut ξc i j
        (htot (cellIndicator i j)) (congrFun (congrFun hFsum i) j)]
    exact pimpesPhaseSatUpdate_eq_effPhaseOutwardFlux G F uPhase .nonwetting Δt Fn Sw ut ξc i j

/-- Equation `(4.4)` (`main.tex:731–740`) for both phases under fine-grid total mass conservation
`(3.7)`. -/
theorem porosity_mul_sat_sub_pimpesSatUpdate_eq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft)
    (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    F.porosity * (α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) - α.sat (Sw i j)) =
      Δt * (match α with | .wetting => Fw i j | .nonwetting => Fn i j) +
        (Δt / G.cellArea i j) *
          ∑ d : Dir2D, edgeLength G i j d *
            F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            (α.sign * F.fracFlow α.other (upwindWetSat G uPhase α.other Sw i j d) *
              cellOutwardFlux ξc i j d - cellOutwardFlux ut i j d) := by
  have hφ : F.porosity ≠ 0 := F.porosity_pos.ne'
  have hA : G.cellArea i j ≠ 0 := (G.cellArea_pos i j).ne'
  rw [pimpesSatUpdate_sat_eq_phaseFlux G F uPhase Δt Fw Fn Ft Sw ut ξc htot hFsum α i j]
  have hsign : (∑ d : Dir2D, edgeLength G i j d *
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) =
      -(∑ d : Dir2D, edgeLength G i j d *
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        (α.sign * F.fracFlow α.other (upwindWetSat G uPhase α.other Sw i j d) *
          cellOutwardFlux ξc i j d - cellOutwardFlux ut i j d)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [effPhaseOutwardFlux_def]; ring
  rw [hsign]
  field_simp [hφ, hA]
  ring

/-- Uniform square fine-grid specialization of `(4.5)` (`main.tex:751–764`), where
`edgeLength G i j d / G.cellArea i j = 1 / h`. -/
theorem pimpesSatUpdate_sat_eq_phaseFlux_uniform (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt h : ℝ)
    (hw1 : G.fineWidth1 = fun _ ↦ h) (hw2 : G.fineWidth2 = fun _ ↦ h)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft)
    (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) =
      α.sat (Sw i j) +
        (Δt / F.porosity) * (match α with | .wetting => Fw i j | .nonwetting => Fn i j) -
        (Δt / (F.porosity * h)) *
          ∑ d : Dir2D,
            F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
  have hh : h ≠ 0 := by have hp := G.fineWidth1_pos i; rw [hw1] at hp; exact hp.ne'
  have hφ : F.porosity ≠ 0 := F.porosity_pos.ne'
  have hA : G.cellArea i j = h * h := by rw [G.cellArea_def, hw1, hw2]
  have hedge : ∀ d : Dir2D, edgeLength G i j d = h := fun d ↦ by cases d <;> simp [hw1, hw2]
  rw [pimpesSatUpdate_sat_eq_phaseFlux G F uPhase Δt Fw Fn Ft Sw ut ξc htot hFsum α i j, hA]
  have hpull : (∑ d : Dir2D, edgeLength G i j d *
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) =
      h * ∑ d : Dir2D,
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [hedge d]; ring
  rw [hpull]
  field_simp [hφ, hh]

/-! ### 3. Outgoing/Incoming Edge Splitting and Lower Bound (`main.tex:767–787`) -/

/-- Outgoing fine-edge set
$\partial K_{\alpha,n+1}^{h,+} = \{F \subset \partial K^h :
(\mathbf{v}_\alpha^{H,n+1}\cdot \mathbf{n})|_F \ge 0\}$ (`main.tex:768–774`). -/
def outflowDirs (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) : Finset Dir2D :=
  Finset.univ.filter (fun d ↦ 0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)

theorem outflowDirs_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    outflowDirs G F uPhase α Sw ut ξc i j =
      Finset.univ.filter (fun d ↦ 0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) := by
  rfl

@[simp] theorem mem_outflowDirs_iff (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    d ∈ outflowDirs G F uPhase α Sw ut ξc i j ↔
      0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
  simp [outflowDirs_def]

/-- Outgoing edges whose upwind selector switched sign between `uPhase α` at step `n` and
`effPhaseOutwardFlux` at step `n+1`. -/
def signChangingOutflowDirs (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) : Finset Dir2D :=
  (outflowDirs G F uPhase α Sw ut ξc i j).filter
    (fun d ↦ ¬ upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d)

theorem signChangingOutflowDirs_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    signChangingOutflowDirs G F uPhase α Sw ut ξc i j =
      (outflowDirs G F uPhase α Sw ut ξc i j).filter
        (fun d ↦ ¬ upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d) := by
  rfl

@[simp] theorem mem_signChangingOutflowDirs_iff (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    d ∈ signChangingOutflowDirs G F uPhase α Sw ut ξc i j ↔
      0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d ∧
        ¬ upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d := by
  simp [signChangingOutflowDirs_def]

/-- Exact equivalence between the outgoing-edge flux sum and the positive-part sum over all
four boundary directions. -/
theorem sum_outflowDirs_edgeFlux_eq_sum_max (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
        edgeLength G i j d *
          F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) =
      ∑ d : Dir2D,
        edgeLength G i j d *
          max (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d ↦ 0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)]
  have hleft : (∑ d ∈ Finset.univ.filter
        (fun d ↦ 0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d),
      edgeLength G i j d * max (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) 0) =
      ∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
        edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
    rw [outflowDirs_def]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [max_eq_left (mul_nonneg (F.fracFlow_nonneg _ _) hd), mul_assoc]
  have hright : (∑ d ∈ Finset.univ.filter
        (fun d ↦ ¬ 0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d),
      edgeLength G i j d * max (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) 0) = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hd
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (F.fracFlow_nonneg _ _) hd.le), mul_zero]
  rw [hleft, hright, add_zero]

/-- Inflow-dropping lower bound (`main.tex:777–786`): dropping incoming edges
(`effPhaseOutwardFlux < 0`) yields a sharp cellwise lower bound for both phases under `0 ≤ Δt`,
total mass conservation `(3.7)`, and `Fw + Fn = Ft`. -/
theorem pimpesSatUpdate_sat_ge_outflow_lower (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft)
    (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    α.sat (Sw i j) +
        (Δt / F.porosity) * (match α with | .wetting => Fw i j | .nonwetting => Fn i j) -
        (Δt / (F.porosity * G.cellArea i j)) *
          ∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
            edgeLength G i j d *
              F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d ≤
      α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) := by
  rw [pimpesSatUpdate_sat_eq_phaseFlux G F uPhase Δt Fw Fn Ft Sw ut ξc htot hFsum α i j]
  have hcoef : 0 ≤ Δt / (F.porosity * G.cellArea i j) :=
    div_nonneg hΔt (mul_pos F.porosity_pos (G.cellArea_pos i j)).le
  have hsum_le : (∑ d : Dir2D,
        edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
      ∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
        edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
    rw [outflowDirs_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun d ↦ 0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)]
    have hin : (∑ d ∈ Finset.univ.filter
          (fun d ↦ ¬ 0 ≤ effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d),
        edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤ 0 := by
      refine Finset.sum_nonpos fun d hd ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hd
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (edgeLength_nonneg G i j d) (F.fracFlow_nonneg _ _)) hd.le
    linarith
  nlinarith

/-! ### 4. Theorem 4.1: Bounds-Preserving Property for Both Phases (`main.tex:707–826`) -/

private lemma sat_mem_Ioo_of_both_pos {s : ℝ}
    (hw : 0 < Phase.wetting.sat s) (hn : 0 < Phase.nonwetting.sat s) :
    ∀ α : Phase, α.sat s ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [Phase.sat_wetting, Phase.sat_nonwetting] at hw hn
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw, by linarith⟩
  exact fun α ↦ (Phase.sat_mem_Ioo_iff α s).mpr hs

private lemma dir2D_card_le_four (S : Finset Dir2D) : (S.card : ℝ) ≤ 4 := by
  exact_mod_cast
    (Finset.card_le_univ S).trans_eq (by decide : (Finset.univ : Finset Dir2D).card = 4)

private lemma inv_cellArea_mul_sum_edgeLength_le (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (S : Finset Dir2D) {w : Dir2D → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ d ∈ S, 0 ≤ w d ∧ w d ≤ B) :
    (1 / G.cellArea i j) * (∑ d ∈ S, edgeLength G i j d * w d) ≤ (4 / G.fineMinWidth) * B := by
  have hmin_nn := G.fineMinWidth_pos.le
  rw [Finset.mul_sum]
  calc (∑ d ∈ S, (1 / G.cellArea i j) * (edgeLength G i j d * w d))
      = ∑ d ∈ S, (edgeLength G i j d / G.cellArea i j) * w d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_; ring
    _ ≤ ∑ _d ∈ S, (1 / G.fineMinWidth) * B := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        exact mul_le_mul (edgeLength_div_cellArea_le_inv_fineMinWidth G i j d) (hw d hd).2
          (hw d hd).1 (div_nonneg zero_le_one hmin_nn)
    _ = (S.card : ℝ) * ((1 / G.fineMinWidth) * B) := by simp
    _ ≤ 4 * ((1 / G.fineMinWidth) * B) :=
        mul_le_mul_of_nonneg_right (dir2D_card_le_four S)
          (mul_nonneg (div_nonneg zero_le_one hmin_nn) hB)
    _ = (4 / G.fineMinWidth) * B := by ring

private lemma div_porosity_cellArea_eq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Δt : ℝ) (i : Fin G.fineN1) (j : Fin G.fineN2) (x : ℝ) :
    (Δt / (F.porosity * G.cellArea i j)) * x =
      (Δt / F.porosity) * ((1 / G.cellArea i j) * x) := by
  field_simp [F.porosity_pos.ne', (G.cellArea_pos i j).ne']

private lemma sum_signChanging_split_bound (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1) {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (i : Fin G.fineN1) (j : Fin G.fineN2)
    (hsc : ∀ d ∈ signChangingOutflowDirs G F uPhase α Sw ut ξc i j,
      |effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d| ≤ ε₂) :
    (1 / G.cellArea i j) *
        (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
          edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
      (4 / G.fineMinWidth) *
          (max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting) *
            (linfVelNorm G ut + linfVelNorm G ξc)) * α.sat (Sw i j) +
        (4 / G.fineMinWidth) * ε₂ := by
  set Vmax : ℝ := linfVelNorm G ut + linfVelNorm G ξc
  set Lmax : ℝ := max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting)
  have hVmax_nn : 0 ≤ Vmax := add_nonneg (linfVelNorm_nonneg G ut) (linfVelNorm_nonneg G ξc)
  have hLmax_nn : 0 ≤ Lmax := (F.linearFracFlowBound_pos .wetting).le.trans (le_max_left _ _)
  have hLα : F.linearFracFlowBound α ≤ Lmax := by
    cases α <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hsat_nn : 0 ≤ α.sat (Sw i j) :=
    ((Phase.sat_nonneg_and_le_one_iff α (Sw i j)).mpr (hSw i j)).1
  have hsum_eq :
      (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
        edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) =
      (∑ d ∈ (outflowDirs G F uPhase α Sw ut ξc i j).filter
          (fun d ↦ upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d),
        edgeLength G i j d * (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)) +
      (∑ d ∈ signChangingOutflowDirs G F uPhase α Sw ut ξc i j,
        edgeLength G i j d * (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)) := by
    rw [signChangingOutflowDirs_def,
      ← Finset.sum_filter_add_sum_filter_not (outflowDirs G F uPhase α Sw ut ξc i j)
        (fun d ↦ upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d)]
    congr 1 <;> refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hnonSC := inv_cellArea_mul_sum_edgeLength_le G i j
    ((outflowDirs G F uPhase α Sw ut ξc i j).filter
      (fun d ↦ upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d))
    (w := fun d ↦ F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
      effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)
    (mul_nonneg (mul_nonneg hLmax_nn hVmax_nn) hsat_nn) fun d hd ↦ by
      simp only [Finset.mem_filter, mem_outflowDirs_iff] at hd
      have hup : upwindWetSat G uPhase α Sw i j d = Sw i j := by
        rw [upwindWetSat_def, ite_eq_left_iff.mpr fun hn ↦ absurd hd.2 hn]
      have hf : F.fracFlow α (upwindWetSat G uPhase α Sw i j d) ≤ Lmax * α.sat (Sw i j) := by
        rw [hup]
        exact (F.fracFlow_le_linearFracFlowBound_mul_sat α (hSw i j)).trans
          (mul_le_mul_of_nonneg_right hLα hsat_nn)
      have hv : effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d ≤ Vmax :=
        (le_abs_self _).trans (abs_effPhaseOutwardFlux_le G F uPhase α Sw ut ξc i j d)
      refine ⟨mul_nonneg (F.fracFlow_nonneg _ _) hd.1, ?_⟩
      calc F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d
          ≤ (Lmax * α.sat (Sw i j)) * Vmax := mul_le_mul hf hv hd.1 (mul_nonneg hLmax_nn hsat_nn)
        _ = (Lmax * Vmax) * α.sat (Sw i j) := by ring
  have hSC := inv_cellArea_mul_sum_edgeLength_le G i j
    (signChangingOutflowDirs G F uPhase α Sw ut ξc i j)
    (w := fun d ↦ F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
      effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)
    hε₂ fun d hd ↦ by
      have hv : effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d ≤ ε₂ :=
        (le_abs_self _).trans (hsc d hd)
      rw [mem_signChangingOutflowDirs_iff] at hd
      refine ⟨mul_nonneg (F.fracFlow_nonneg _ _) hd.1, ?_⟩
      calc F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d
          ≤ 1 * ε₂ := mul_le_mul (F.fracFlow_le_one _ _) hv hd.1 zero_le_one
        _ = ε₂ := one_mul _
  rw [hsum_eq, mul_add]
  linarith

/-- Explicit time-step ratio bound $\varepsilon_1 > 0$ for the sign-changing edge formulation of
Theorem 4.1 (`main.tex:797–808`). -/
def signChangingCflTimeRatio (G : NestedGrid2D) (F : TwoPhaseFluid) (l₂ : ℝ)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : ℝ :=
  F.porosity /
    (2 * (l₂ * G.fineMinWidth +
      4 * max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting) *
        (linfVelNorm G ut + linfVelNorm G ξc) + 1))

theorem signChangingCflTimeRatio_def (G : NestedGrid2D) (F : TwoPhaseFluid) (l₂ : ℝ)
    (ut ξc : RT0Space G.fineN1 G.fineN2) :
    signChangingCflTimeRatio G F l₂ ut ξc =
      F.porosity /
        (2 * (l₂ * G.fineMinWidth +
          4 * max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting) *
            (linfVelNorm G ut + linfVelNorm G ξc) + 1)) := by rfl

theorem signChangingCflTimeRatio_pos (G : NestedGrid2D) (F : TwoPhaseFluid) {l₂ : ℝ}
    (hl₂ : 0 ≤ l₂) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    0 < signChangingCflTimeRatio G F l₂ ut ξc := by
  rw [signChangingCflTimeRatio_def]
  have hLmax : 0 < max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting) :=
    (F.linearFracFlowBound_pos .wetting).trans_le (le_max_left _ _)
  have hVmax : 0 ≤ linfVelNorm G ut + linfVelNorm G ξc :=
    add_nonneg (linfVelNorm_nonneg G ut) (linfVelNorm_nonneg G ξc)
  have hmin := G.fineMinWidth_pos.le
  exact div_pos F.porosity_pos (by positivity)

/-- Explicit edge-flux bound $\varepsilon_2 > 0$ on sign-changing outflow edges for Theorem 4.1
(`main.tex:801–808`). -/
def signChangingCflFluxBound (G : NestedGrid2D) (F : TwoPhaseFluid) (l₂ : ℝ)
    (St : Phase → ℝ) (ut ξc : RT0Space G.fineN1 G.fineN2) : ℝ :=
  (F.porosity * min (St .wetting) (St .nonwetting)) /
    (16 * signChangingCflTimeRatio G F l₂ ut ξc)

theorem signChangingCflFluxBound_def (G : NestedGrid2D) (F : TwoPhaseFluid) (l₂ : ℝ)
    (St : Phase → ℝ) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    signChangingCflFluxBound G F l₂ St ut ξc =
      (F.porosity * min (St .wetting) (St .nonwetting)) /
        (16 * signChangingCflTimeRatio G F l₂ ut ξc) := by rfl

theorem signChangingCflFluxBound_pos (G : NestedGrid2D) (F : TwoPhaseFluid) {l₂ : ℝ}
    (hl₂ : 0 ≤ l₂) {St : Phase → ℝ} (hSt : ∀ α, 0 < St α)
    (ut ξc : RT0Space G.fineN1 G.fineN2) :
    0 < signChangingCflFluxBound G F l₂ St ut ξc := by
  rw [signChangingCflFluxBound_def]
  exact div_pos (mul_pos F.porosity_pos (lt_min (hSt .wetting) (hSt .nonwetting)))
    (mul_pos (by norm_num) (signChangingCflTimeRatio_pos G F hl₂ ut ξc))

/-- Theorem 4.1(a) (explicit sign-changing edge CFL form, `main.tex:788–825`): under
`Δt / h_min ≤ ε₁` and `|v_α^{H,n+1} · n| ≤ ε₂` on sign-changing outflow edges, together with
sink lower bound `F_α ≥ -l₂ S_α`, both updated phase saturations satisfy
`α.sat (S_next i j) ≥ (1 / 4) * St α > 0` and lie in `(0, 1)`. -/
theorem theorem41_signChanging_cfl (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt l₂ : ℝ} (hΔt : 0 ≤ Δt) (hl₂ : 0 ≤ l₂)
    (St : Phase → ℝ) (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSt : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < St α ∧ St α ≤ α.sat (Sw i j))
    (hSink : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      -l₂ * α.sat (Sw i j) ≤ match α with | .wetting => Fw i j | .nonwetting => Fn i j)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft)
    (hcfl₁ : Δt / G.fineMinWidth ≤ signChangingCflTimeRatio G F l₂ ut ξc)
    (hcfl₂ : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      ∀ d ∈ signChangingOutflowDirs G F uPhase α Sw ut ξc i j,
        |effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d| ≤
          signChangingCflFluxBound G F l₂ St ut ξc) :
    ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      (1 / 4 : ℝ) * St α ≤ α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∧
        α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∈ Set.Ioo (0 : ℝ) 1 := by
  set ε₁ : ℝ := signChangingCflTimeRatio G F l₂ ut ξc
  set ε₂ : ℝ := signChangingCflFluxBound G F l₂ St ut ξc
  set Vmax : ℝ := linfVelNorm G ut + linfVelNorm G ξc
  set Lmax : ℝ := max (F.linearFracFlowBound .wetting) (F.linearFracFlowBound .nonwetting)
  set Stmin : ℝ := min (St .wetting) (St .nonwetting)
  have hε₁_pos := signChangingCflTimeRatio_pos G F hl₂ ut ξc
  have hε₂_pos := signChangingCflFluxBound_pos G F hl₂
    (fun α ↦ (hSt α ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩).1) ut ξc
  have hSw_Icc : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1 :=
    fun i j ↦ Set.Ioo_subset_Icc_self ((p0_mem_Ioo_of_st_pos_le hSt).1 i j)
  have hLmax_nn : 0 ≤ Lmax := (F.linearFracFlowBound_pos .wetting).le.trans (le_max_left _ _)
  have hVmax_nn : 0 ≤ Vmax := add_nonneg (linfVelNorm_nonneg G ut) (linfVelNorm_nonneg G ξc)
  have hmin_pos := G.fineMinWidth_pos
  have hφ_pos := F.porosity_pos
  have hden_pos : 0 < l₂ * G.fineMinWidth + 4 * Lmax * Vmax + 1 := by positivity
  have hlow_phase : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      (1 / 4 : ℝ) * St α ≤ α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) := by
    intro α i j
    have hdrop := pimpesSatUpdate_sat_ge_outflow_lower G F uPhase hΔt Fw Fn Ft Sw ut ξc htot hFsum
      α i j
    rw [div_porosity_cellArea_eq] at hdrop
    have hout := sum_signChanging_split_bound G F uPhase α Sw ut ξc hSw_Icc hε₂_pos.le i j
      (hcfl₂ α i j)
    have hsat_nn : 0 ≤ α.sat (Sw i j) :=
      ((Phase.sat_nonneg_and_le_one_iff α (Sw i j)).mpr (hSw_Icc i j)).1
    have h1 : (Δt / F.porosity) * (l₂ + (4 / G.fineMinWidth) * (Lmax * Vmax)) ≤ 1 / 2 := by
      rw [show (Δt / F.porosity) * (l₂ + (4 / G.fineMinWidth) * (Lmax * Vmax)) =
          (Δt / G.fineMinWidth) * ((l₂ * G.fineMinWidth + 4 * Lmax * Vmax) / F.porosity) by
        field_simp [hφ_pos.ne', hmin_pos.ne']]
      calc (Δt / G.fineMinWidth) * ((l₂ * G.fineMinWidth + 4 * Lmax * Vmax) / F.porosity)
          ≤ ε₁ * ((l₂ * G.fineMinWidth + 4 * Lmax * Vmax) / F.porosity) :=
            mul_le_mul_of_nonneg_right hcfl₁ (by positivity)
        _ = (l₂ * G.fineMinWidth + 4 * Lmax * Vmax) /
              (2 * (l₂ * G.fineMinWidth + 4 * Lmax * Vmax + 1)) := by
            dsimp only [ε₁, Lmax, Vmax]; rw [signChangingCflTimeRatio_def]
            field_simp [hφ_pos.ne', hden_pos.ne']
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (Δt / F.porosity) * ((4 / G.fineMinWidth) * ε₂) ≤ (1 / 4 : ℝ) * St α := by
      have hε₂_eq : ε₁ * ((4 * ε₂) / F.porosity) = Stmin / 4 := by
        dsimp only [ε₂]; rw [signChangingCflFluxBound_def]
        field_simp [hφ_pos.ne', hε₁_pos.ne']; ring
      have hSt_min : Stmin ≤ St α := by
        cases α <;> [exact min_le_left _ _; exact min_le_right _ _]
      rw [show (Δt / F.porosity) * ((4 / G.fineMinWidth) * ε₂) =
          (Δt / G.fineMinWidth) * ((4 * ε₂) / F.porosity) by ring]
      calc (Δt / G.fineMinWidth) * ((4 * ε₂) / F.porosity)
          ≤ ε₁ * ((4 * ε₂) / F.porosity) := mul_le_mul_of_nonneg_right hcfl₁ (by positivity)
        _ = Stmin / 4 := hε₂_eq
        _ ≤ (1 / 4 : ℝ) * St α := by linarith
    have hdt_nn : 0 ≤ Δt / F.porosity := div_nonneg hΔt hφ_pos.le
    have hsink_i := mul_le_mul_of_nonneg_left (hSink α i j) hdt_nn
    have hout_i := mul_le_mul_of_nonneg_left hout hdt_nn
    have hst_i := (hSt α i j).2
    have hmul_sw : (1 / 2 : ℝ) * α.sat (Sw i j) ≤
        (1 - (Δt / F.porosity) * (l₂ + (4 / G.fineMinWidth) * (Lmax * Vmax))) * α.sat (Sw i j) :=
      mul_le_mul_of_nonneg_right (by linarith) hsat_nn
    linarith
  exact fun α i j ↦ ⟨hlow_phase α i j, sat_mem_Ioo_of_both_pos
    (lt_of_lt_of_le (mul_pos (by norm_num) (hSt .wetting i j).1) (hlow_phase .wetting i j))
    (lt_of_lt_of_le (mul_pos (by norm_num) (hSt .nonwetting i j).1) (hlow_phase .nonwetting i j))
    α⟩

/-- Existential sign-changing CFL version of Theorem 4.1 (`main.tex:797–825`). -/
theorem theorem41_exists_signChanging_cfl (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {l₂ : ℝ} (hl₂ : 0 ≤ l₂)
    (St : Phase → ℝ) (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSt : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < St α ∧ St α ≤ α.sat (Sw i j))
    (hSink : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      -l₂ * α.sat (Sw i j) ≤ match α with | .wetting => Fw i j | .nonwetting => Fn i j)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft) :
    ∃ ε₁ > 0, ∃ ε₂ > 0, ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (Δt : ℝ), 0 ≤ Δt → Δt / G.fineMinWidth ≤ ε₁ →
        (∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
          ∀ d ∈ signChangingOutflowDirs G F uPhase α Sw ut ξc i j,
            |effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d| ≤ ε₂) →
        ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
          η * St α ≤ α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∧
            α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨signChangingCflTimeRatio G F l₂ ut ξc, signChangingCflTimeRatio_pos G F hl₂ ut ξc,
    signChangingCflFluxBound G F l₂ St ut ξc,
    signChangingCflFluxBound_pos G F hl₂
      (fun α ↦ (hSt α ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩).1) ut ξc,
    (1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩,
    fun _ hΔt hc₁ hc₂ ↦ theorem41_signChanging_cfl G F uPhase hΔt hl₂ St Fw Fn Ft Sw ut ξc
      hSt hSink htot hFsum hc₁ hc₂⟩

/-- Explicit time-step ratio threshold $\delta > 0$ for the unconditional Theorem 4.1
bounds-preserving property. -/
def cflTimeStepThreshold (G : NestedGrid2D) (F : TwoPhaseFluid) (St : Phase → ℝ)
    (Fw Fn : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) : ℝ :=
  let FnegMax := max
    (Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fw p.1 p.2) 0))
    (Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fn p.1 p.2) 0))
  (F.porosity * min (St .wetting) (St .nonwetting)) /
    (FnegMax * G.fineMinWidth + 4 * (linfVelNorm G ut + linfVelNorm G ξc) + 1)

theorem cflTimeStepThreshold_def (G : NestedGrid2D) (F : TwoPhaseFluid) (St : Phase → ℝ)
    (Fw Fn : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    cflTimeStepThreshold G F St Fw Fn ut ξc =
      (F.porosity * min (St .wetting) (St .nonwetting)) /
        (max
          (Finset.univ.sup' Finset.univ_nonempty
            (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fw p.1 p.2) 0))
          (Finset.univ.sup' Finset.univ_nonempty
            (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fn p.1 p.2) 0)) *
          G.fineMinWidth + 4 * (linfVelNorm G ut + linfVelNorm G ξc) + 1) := by rfl

theorem cflTimeStepThreshold_pos (G : NestedGrid2D) (F : TwoPhaseFluid) {St : Phase → ℝ}
    (hSt : ∀ α, 0 < St α) (Fw Fn : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) :
    0 < cflTimeStepThreshold G F St Fw Fn ut ξc := by
  rw [cflTimeStepThreshold_def]
  set fw := fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fw p.1 p.2) 0
  have hF0 : 0 ≤ max (Finset.univ.sup' Finset.univ_nonempty fw)
      (Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fn p.1 p.2) 0)) :=
    (le_max_right (-Fw ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩) 0).trans
      ((Finset.le_sup' fw (Finset.mem_univ (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩))).trans
        (le_max_left _ _))
  have hV : 0 ≤ linfVelNorm G ut + linfVelNorm G ξc :=
    add_nonneg (linfVelNorm_nonneg G ut) (linfVelNorm_nonneg G ξc)
  have hmin := G.fineMinWidth_pos.le
  exact div_pos (mul_pos F.porosity_pos (lt_min (hSt .wetting) (hSt .nonwetting))) (by positivity)

/-- Theorem 4.1(b) (clean existential statement, `main.tex:707–719`): if
`0 < St α ≤ α.sat (Sw i j)` for both phases, `ut` satisfies fine-grid total mass conservation
`(3.7)`, and `Fw + Fn = Ft`, then there exists `δ > 0` such that whenever `0 ≤ Δt` and
`Δt / G.fineMinWidth < δ`, `α.sat (S_next i j) ∈ Set.Ioo 0 1` on every fine cell and for both
phases. -/
theorem theorem41_boundsPreserving (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (St : Phase → ℝ)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSt : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < St α ∧ St α ≤ α.sat (Sw i j))
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft) :
    ∃ δ > 0, ∀ (Δt : ℝ), 0 ≤ Δt → Δt / G.fineMinWidth < δ →
      ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
        α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∈ Set.Ioo (0 : ℝ) 1 := by
  set fw := fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fw p.1 p.2) 0
  set fn := fun p : Fin G.fineN1 × Fin G.fineN2 ↦ max (-Fn p.1 p.2) 0
  set FnegMax : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fw)
    (Finset.univ.sup' Finset.univ_nonempty fn)
  set Vmax : ℝ := linfVelNorm G ut + linfVelNorm G ξc
  set Stmin : ℝ := min (St .wetting) (St .nonwetting)
  set δ : ℝ := cflTimeStepThreshold G F St Fw Fn ut ξc
  refine ⟨δ, cflTimeStepThreshold_pos G F
    (fun α ↦ (hSt α ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩).1) Fw Fn ut ξc, fun Δt hΔt hlt ↦ ?_⟩
  have hF0 : 0 ≤ FnegMax := (le_max_right (-Fw ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩) 0).trans
    ((Finset.le_sup' fw (Finset.mem_univ (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩))).trans
      (le_max_left _ _))
  have hV0 : 0 ≤ Vmax := add_nonneg (linfVelNorm_nonneg G ut) (linfVelNorm_nonneg G ξc)
  have hmin_pos := G.fineMinWidth_pos
  have hφ_pos := F.porosity_pos
  have hden_pos : 0 < FnegMax * G.fineMinWidth + 4 * Vmax + 1 := by positivity
  have hF_low : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      -FnegMax ≤ match α with | .wetting => Fw i j | .nonwetting => Fn i j := by
    intro α i j; cases α
    · rw [neg_le]
      exact (le_max_left (-Fw i j) 0).trans
        ((Finset.le_sup' fw (Finset.mem_univ (i, j))).trans (le_max_left _ _))
    · rw [neg_le]
      exact (le_max_left (-Fn i j) 0).trans
        ((Finset.le_sup' fn (Finset.mem_univ (i, j))).trans (le_max_right _ _))
  have hpos_phase : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) := by
    intro α i j
    have hdrop := pimpesSatUpdate_sat_ge_outflow_lower G F uPhase hΔt Fw Fn Ft Sw ut ξc htot hFsum
      α i j
    rw [div_porosity_cellArea_eq] at hdrop
    have hout_le := inv_cellArea_mul_sum_edgeLength_le G i j
      (outflowDirs G F uPhase α Sw ut ξc i j)
      (w := fun d ↦ F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)
      hV0 fun d hd ↦ by
        rw [mem_outflowDirs_iff] at hd
        have hv := (le_abs_self _).trans (abs_effPhaseOutwardFlux_le G F uPhase α Sw ut ξc i j d)
        exact ⟨mul_nonneg (F.fracFlow_nonneg _ _) hd,
          (mul_le_mul (F.fracFlow_le_one _ _) hv hd zero_le_one).trans_eq (one_mul _)⟩
    have hdt_nn : 0 ≤ Δt / F.porosity := div_nonneg hΔt hφ_pos.le
    have hSt_min : Stmin ≤ St α := by
      cases α <;> [exact min_le_left _ _; exact min_le_right _ _]
    have hsink_i := mul_le_mul_of_nonneg_left (hF_low α i j) hdt_nn
    have hout_i : (Δt / F.porosity) * ((1 / G.cellArea i j) *
          ∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
            edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
        (Δt / F.porosity) * ((4 / G.fineMinWidth) * Vmax) := by
      refine mul_le_mul_of_nonneg_left ?_ hdt_nn
      simpa only [mul_assoc] using hout_le
    have hst_i := (hSt α i j).2
    have hlt_min : (Δt / F.porosity) * (FnegMax + (4 / G.fineMinWidth) * Vmax) < Stmin := by
      rw [show (Δt / F.porosity) * (FnegMax + (4 / G.fineMinWidth) * Vmax) =
          (Δt / G.fineMinWidth) * ((FnegMax * G.fineMinWidth + 4 * Vmax) / F.porosity) by
        field_simp [hφ_pos.ne', hmin_pos.ne']]
      calc (Δt / G.fineMinWidth) * ((FnegMax * G.fineMinWidth + 4 * Vmax) / F.porosity)
          ≤ (Δt / G.fineMinWidth) * ((FnegMax * G.fineMinWidth + 4 * Vmax + 1) / F.porosity) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith) hφ_pos.le) (div_nonneg hΔt hmin_pos.le)
        _ < δ * ((FnegMax * G.fineMinWidth + 4 * Vmax + 1) / F.porosity) :=
            mul_lt_mul_of_pos_right hlt (by positivity)
        _ = Stmin := by
            have hδ_eq : δ =
                (F.porosity * Stmin) / (FnegMax * G.fineMinWidth + 4 * Vmax + 1) := by
              rw [show δ = cflTimeStepThreshold G F St Fw Fn ut ξc from rfl,
                cflTimeStepThreshold_def]
            rw [hδ_eq]
            field_simp [hφ_pos.ne', hden_pos.ne']
    linarith
  exact fun α i j ↦
    sat_mem_Ioo_of_both_pos (hpos_phase .wetting i j) (hpos_phase .nonwetting i j) α

/-- Mesh-size (`Δt / G.fineMeshSize`) version of Theorem 4.1 (`main.tex:714–718`). -/
theorem theorem41_boundsPreserving_meshSize (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (St : Phase → ℝ)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSt : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < St α ∧ St α ≤ α.sat (Sw i j))
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft) :
    ∃ δ > 0, ∀ (Δt : ℝ), 0 < Δt / G.fineMeshSize → Δt / G.fineMeshSize < δ →
      ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
        α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨δ₀, hδ₀, hmain⟩ := theorem41_boundsPreserving G F uPhase St Fw Fn Ft Sw ut ξc
    hSt htot hFsum
  refine ⟨δ₀ * (G.fineMinWidth / G.fineMeshSize),
    mul_pos hδ₀ (div_pos G.fineMinWidth_pos G.fineMeshSize_pos),
    fun Δt hpos hlt α i j ↦ ?_⟩
  have hΔt : 0 ≤ Δt := by
    nlinarith [div_mul_cancel₀ Δt G.fineMeshSize_pos.ne', G.fineMeshSize_pos]
  have hmin_lt : Δt / G.fineMinWidth < δ₀ := by
    rw [show Δt / G.fineMinWidth = (Δt / G.fineMeshSize) * (G.fineMeshSize / G.fineMinWidth) by
      field_simp [G.fineMinWidth_pos.ne', G.fineMeshSize_pos.ne']]
    exact (mul_lt_mul_of_pos_right hlt (div_pos G.fineMeshSize_pos G.fineMinWidth_pos)).trans_eq
      (by field_simp [G.fineMinWidth_pos.ne', G.fineMeshSize_pos.ne'])
  exact hmain Δt hΔt hmin_lt α i j

/-- Theorem 4.1 specialized to Peaceman phase sinks/sources `F_α = f_α(S_w) F_t`. -/
theorem theorem41_peaceman_boundsPreserving (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (St : Phase → ℝ)
    (Ft Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSt : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < St α ∧ St α ≤ α.sat (Sw i j))
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q) :
    let Fw : P0Space G.fineN1 G.fineN2 := fun i j ↦ F.peacemanSink .wetting (Ft i j) (Sw i j)
    ∃ δ > 0, ∀ (Δt : ℝ), 0 ≤ Δt → Δt / G.fineMinWidth < δ →
      ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
        α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∈ Set.Ioo (0 : ℝ) 1 := by
  let Fw : P0Space G.fineN1 G.fineN2 := fun i j ↦ F.peacemanSink .wetting (Ft i j) (Sw i j)
  let Fn : P0Space G.fineN1 G.fineN2 := fun i j ↦ F.peacemanSink .nonwetting (Ft i j) (Sw i j)
  have hsum : Fw + Fn = Ft := by
    funext i j
    simpa [Fw, Fn, Pi.add_apply, Phase.sum_phase] using F.sum_peacemanSink (Ft i j) (Sw i j)
  exact theorem41_boundsPreserving G F uPhase St Fw Fn Ft Sw ut ξc hSt htot hsum

/-! ### 5. Phase-Flux and Convective-Capillary CFL $\theta_{\mathrm{cfl}}$ (`main.tex:829–863`) -/

/-- Phase-flux outflow maximum
$E_\alpha^{n+1} = \max_{K^h \in \mathcal{T}_h} \sum_{F \subset \partial K^h}
(f_\alpha(S_{w,\alpha}^{*,H,n}) \mathbf{v}_\alpha^{H,n+1} \cdot \mathbf{n})^+$
(`main.tex:836–843`). -/
def maxPhaseOutflowFlux (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin G.fineN1 × Fin G.fineN2 ↦
      ∑ d : Dir2D,
        max (F.fracFlow α (upwindWetSat G uPhase α Sw p.1 p.2 d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0)

theorem maxPhaseOutflowFlux_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    maxPhaseOutflowFlux G F uPhase α Sw ut ξc =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin G.fineN1 × Fin G.fineN2 ↦
          ∑ d : Dir2D,
            max (F.fracFlow α (upwindWetSat G uPhase α Sw p.1 p.2 d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0) := by rfl

theorem maxPhaseOutflowFlux_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    0 ≤ maxPhaseOutflowFlux G F uPhase α Sw ut ξc := by
  rw [maxPhaseOutflowFlux_def]
  let g := fun p : Fin G.fineN1 × Fin G.fineN2 ↦
    ∑ d : Dir2D, max (F.fracFlow α (upwindWetSat G uPhase α Sw p.1 p.2 d) *
      effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0
  exact (Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0).trans
    (Finset.le_sup' g (Finset.mem_univ (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩)))

/-- Cellwise upper bound on the outgoing edge-flux sum in terms of `maxPhaseOutflowFlux`. -/
theorem sum_outflowDirs_le_maxPhaseOutflowFlux (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (1 / G.cellArea i j) *
        (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
          edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
      (1 / G.fineMinWidth) * maxPhaseOutflowFlux G F uPhase α Sw ut ξc := by
  let g := fun p : Fin G.fineN1 × Fin G.fineN2 ↦
    ∑ d : Dir2D, max (F.fracFlow α (upwindWetSat G uPhase α Sw p.1 p.2 d) *
      effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0
  have hout_eq :
      (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
      maxPhaseOutflowFlux G F uPhase α Sw ut ξc := by
    calc (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
            F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)
        = ∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
            max (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) 0 := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [mem_outflowDirs_iff] at hd
          exact (max_eq_left (mul_nonneg (F.fracFlow_nonneg _ _) hd)).symm
      _ ≤ g (i, j) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ le_max_right _ 0
      _ ≤ maxPhaseOutflowFlux G F uPhase α Sw ut ξc := by
          rw [maxPhaseOutflowFlux_def]; exact Finset.le_sup' g (Finset.mem_univ (i, j))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
    ((by rw [← Finset.mul_sum] : (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
      (1 / G.fineMinWidth) * (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)) = _).trans_le
      (mul_le_mul_of_nonneg_left hout_eq (div_nonneg zero_le_one G.fineMinWidth_pos.le)))
  rw [mem_outflowDirs_iff] at hd
  rw [show (1 / G.cellArea i j) * (edgeLength G i j d *
      F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
      effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) =
      (edgeLength G i j d / G.cellArea i j) * (F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) by ring]
  exact mul_le_mul_of_nonneg_right (edgeLength_div_cellArea_le_inv_fineMinWidth G i j d)
    (mul_nonneg (F.fracFlow_nonneg _ _) hd)

private lemma cell_sat_pos_of_phaseFluxCFL (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt Stmin Csink Emax Fα sNext : ℝ}
    (hΔt : 0 ≤ Δt) (hStmin : 0 < Stmin)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (hSw_low : Stmin ≤ α.sat (Sw i j)) (hSink : -Csink * α.sat (Sw i j) ≤ Fα)
    (hEα : maxPhaseOutflowFlux G F uPhase α Sw ut ξc ≤ Emax)
    (hcfl : Emax * (Δt / G.fineMinWidth) + Csink * Stmin * Δt < F.porosity * Stmin)
    (hdrop : α.sat (Sw i j) + (Δt / F.porosity) * Fα -
        (Δt / F.porosity) * ((1 / G.cellArea i j) *
          ∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
            edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤ sNext) :
    0 < sNext := by
  have hEterm : 0 ≤ Emax * (Δt / G.fineMinWidth) :=
    mul_nonneg ((maxPhaseOutflowFlux_nonneg G F uPhase α Sw ut ξc).trans hEα)
      (div_nonneg hΔt G.fineMinWidth_pos.le)
  have hCsink_dt : Csink * Δt ≤ F.porosity :=
    (lt_of_mul_lt_mul_right (by linarith : Csink * Δt * Stmin < F.porosity * Stmin)
      hStmin.le).le
  have hcoef_nn : 0 ≤ 1 - (Δt / F.porosity) * Csink := by
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_one F.porosity_pos]; linarith
  have hdt_nn : 0 ≤ Δt / F.porosity := div_nonneg hΔt F.porosity_pos.le
  have hlow_sw : (1 - (Δt / F.porosity) * Csink) * Stmin ≤
      α.sat (Sw i j) + (Δt / F.porosity) * Fα := by
    have h1 := mul_le_mul_of_nonneg_left hSink hdt_nn
    have h2 := mul_le_mul_of_nonneg_left hSw_low hcoef_nn
    have h3 : (1 - (Δt / F.porosity) * Csink) * α.sat (Sw i j) =
        α.sat (Sw i j) + (Δt / F.porosity) * (-Csink * α.sat (Sw i j)) := by ring
    linarith
  have hout := sum_outflowDirs_le_maxPhaseOutflowFlux G F uPhase α Sw ut ξc i j
  have hout_Emax : (Δt / F.porosity) * ((1 / G.cellArea i j) *
        ∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
          edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
      (Emax * (Δt / G.fineMinWidth)) / F.porosity := by
    calc (Δt / F.porosity) * ((1 / G.cellArea i j) * _)
        ≤ (Δt / F.porosity) * ((1 / G.fineMinWidth) * Emax) :=
          mul_le_mul_of_nonneg_left (hout.trans (mul_le_mul_of_nonneg_left hEα
            (div_nonneg zero_le_one G.fineMinWidth_pos.le))) hdt_nn
      _ = (Emax * (Δt / G.fineMinWidth)) / F.porosity := by ring
  have hnum_pos : 0 < (F.porosity * Stmin -
        (Emax * (Δt / G.fineMinWidth) + Csink * Stmin * Δt)) / F.porosity :=
    div_pos (sub_pos.mpr hcfl) F.porosity_pos
  have hid : (1 - (Δt / F.porosity) * Csink) * Stmin -
        (Emax * (Δt / G.fineMinWidth)) / F.porosity =
      (F.porosity * Stmin - (Emax * (Δt / G.fineMinWidth) + Csink * Stmin * Δt)) /
        F.porosity := by
    field_simp [F.porosity_pos.ne']; ring
  linarith

/-- Sharp phase-flux CFL theorem (`main.tex:830–843`):
$\max_{\alpha} E_\alpha^{n+1} \frac{\Delta t}{h_{\min}} + C_{\mathrm{sink}} S_{t,\min} \Delta t
< \phi S_{t,\min}$ guarantees $S_\alpha^{H,n+1} \in (0, 1)$ for both phases on every fine cell. -/
theorem boundsPreserving_of_phaseFluxCFL (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt Stmin Csink : ℝ}
    (hΔt : 0 ≤ Δt) (hStmin : 0 < Stmin)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSw_low : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2), Stmin ≤ α.sat (Sw i j))
    (hSink : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      -Csink * α.sat (Sw i j) ≤ match α with | .wetting => Fw i j | .nonwetting => Fn i j)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft)
    (hcfl : max (maxPhaseOutflowFlux G F uPhase .wetting Sw ut ξc)
        (maxPhaseOutflowFlux G F uPhase .nonwetting Sw ut ξc) * (Δt / G.fineMinWidth) +
      Csink * Stmin * Δt < F.porosity * Stmin) :
    ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∈ Set.Ioo (0 : ℝ) 1 := by
  set Emax : ℝ := max (maxPhaseOutflowFlux G F uPhase .wetting Sw ut ξc)
    (maxPhaseOutflowFlux G F uPhase .nonwetting Sw ut ξc)
  have hpos_phase : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) := by
    intro α i j
    have hdrop := pimpesSatUpdate_sat_ge_outflow_lower G F uPhase hΔt Fw Fn Ft Sw ut ξc htot hFsum
      α i j
    rw [div_porosity_cellArea_eq] at hdrop
    have hEα : maxPhaseOutflowFlux G F uPhase α Sw ut ξc ≤ Emax := by
      cases α <;> [exact le_max_left _ _; exact le_max_right _ _]
    exact cell_sat_pos_of_phaseFluxCFL G F uPhase hΔt hStmin Sw ut ξc α i j
      (hSw_low α i j) (hSink α i j) hEα hcfl hdrop
  exact fun α i j ↦
    sat_mem_Ioo_of_both_pos (hpos_phase .wetting i j) (hpos_phase .nonwetting i j) α

/-- Scaled outflow flux $\widetilde{E}_\alpha^{n+1} = l_\alpha \max_{K^h}
\sum_{F \subset \partial K^h} (\mathbf{v}_\alpha^{H,n+1} \cdot \mathbf{n})^+$ used in the
$S_{t\alpha}$-independent phase-flux CFL condition on non-sign-changing outflow stencils
(`main.tex:832`). -/
def maxScaledOutflowFlux (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) : ℝ :=
  F.linearFracFlowBound α *
    Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin G.fineN1 × Fin G.fineN2 ↦
        ∑ d : Dir2D, max (effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0)

theorem maxScaledOutflowFlux_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    maxScaledOutflowFlux G F uPhase α Sw ut ξc =
      F.linearFracFlowBound α *
        Finset.univ.sup' Finset.univ_nonempty
          (fun p : Fin G.fineN1 × Fin G.fineN2 ↦
            ∑ d : Dir2D, max (effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0) := by rfl

theorem maxScaledOutflowFlux_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    0 ≤ maxScaledOutflowFlux G F uPhase α Sw ut ξc := by
  rw [maxScaledOutflowFlux_def]
  let g := fun p : Fin G.fineN1 × Fin G.fineN2 ↦
    ∑ d : Dir2D, max (effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0
  exact mul_nonneg (F.linearFracFlowBound_pos α).le
    ((Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0).trans
      (Finset.le_sup' g (Finset.mem_univ (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩))))

/-- $S_t$-independent phase-flux CFL theorem (`main.tex:832`) on non-sign-changing outflow
stencils: $\max_\alpha \widetilde{E}_\alpha^{n+1} \frac{\Delta t}{h_{\min}} + l_2 \Delta t < \phi$
implies $S_\alpha^{H,n+1} \in (0, 1)$ for both phases. -/
theorem boundsPreserving_of_scaledPhaseFluxCFL (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt l₂ : ℝ} (hΔt : 0 ≤ Δt)
    (Fw Fn Ft Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (hSw : ∀ i j, Sw i j ∈ Set.Ioo (0 : ℝ) 1)
    (hSink : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      -l₂ * α.sat (Sw i j) ≤ match α with | .wetting => Fw i j | .nonwetting => Fn i j)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)
    (hFsum : Fw + Fn = Ft)
    (hnoSC : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      ∀ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
        upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d)
    (hcfl : max (maxScaledOutflowFlux G F uPhase .wetting Sw ut ξc)
        (maxScaledOutflowFlux G F uPhase .nonwetting Sw ut ξc) * (Δt / G.fineMinWidth) +
      l₂ * Δt < F.porosity) :
    ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) ∈ Set.Ioo (0 : ℝ) 1 := by
  set Emax : ℝ := max (maxScaledOutflowFlux G F uPhase .wetting Sw ut ξc)
    (maxScaledOutflowFlux G F uPhase .nonwetting Sw ut ξc)
  have hpos_phase : ∀ (α : Phase) (i : Fin G.fineN1) (j : Fin G.fineN2),
      0 < α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) := by
    intro α i j
    have hdrop := pimpesSatUpdate_sat_ge_outflow_lower G F uPhase hΔt Fw Fn Ft Sw ut ξc htot hFsum
      α i j
    rw [div_porosity_cellArea_eq] at hdrop
    have hSw_Icc : Sw i j ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hSw i j)
    have hsat_pos : 0 < α.sat (Sw i j) := ((Phase.sat_mem_Ioo_iff α (Sw i j)).mpr (hSw i j)).1
    let g := fun p : Fin G.fineN1 × Fin G.fineN2 ↦
      ∑ d : Dir2D, max (effPhaseOutwardFlux G F uPhase α Sw ut ξc p.1 p.2 d) 0
    have hout : (1 / G.cellArea i j) *
          (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
            edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
        (1 / G.fineMinWidth) * maxScaledOutflowFlux G F uPhase α Sw ut ξc * α.sat (Sw i j) := by
      have hterm : ∀ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
          (1 / G.cellArea i j) * (edgeLength G i j d *
            F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) ≤
          ((1 / G.fineMinWidth) * (F.linearFracFlowBound α * α.sat (Sw i j))) *
            max (effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) 0 := by
        intro d hd
        have hsc := hnoSC α i j d hd
        rw [mem_outflowDirs_iff] at hd
        have hup : upwindWetSat G uPhase α Sw i j d = Sw i j := by
          rw [upwindWetSat_def, ite_eq_left_iff.mpr fun hn ↦ absurd hsc hn]
        have hf : F.fracFlow α (upwindWetSat G uPhase α Sw i j d) ≤
            F.linearFracFlowBound α * α.sat (Sw i j) := by
          rw [hup]; exact F.fracFlow_le_linearFracFlowBound_mul_sat α hSw_Icc
        rw [show (1 / G.cellArea i j) * (edgeLength G i j d *
            F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) =
            ((edgeLength G i j d / G.cellArea i j) *
              F.fracFlow α (upwindWetSat G uPhase α Sw i j d)) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d by ring, max_eq_left hd]
        exact mul_le_mul (mul_le_mul (edgeLength_div_cellArea_le_inv_fineMinWidth G i j d) hf
          (F.fracFlow_nonneg _ _) (div_nonneg zero_le_one G.fineMinWidth_pos.le)) le_rfl hd
          (mul_nonneg (div_nonneg zero_le_one G.fineMinWidth_pos.le)
            (mul_nonneg (F.linearFracFlowBound_pos α).le hsat_pos.le))
      have hsum_le : (∑ d ∈ outflowDirs G F uPhase α Sw ut ξc i j,
            max (effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) 0) ≤
          Finset.univ.sup' Finset.univ_nonempty g :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ le_max_right _ 0).trans (Finset.le_sup' g (Finset.mem_univ (i, j)))
      have hLsat_nn : 0 ≤ (1 / G.fineMinWidth) * (F.linearFracFlowBound α * α.sat (Sw i j)) :=
        mul_nonneg (div_nonneg zero_le_one G.fineMinWidth_pos.le)
          (mul_nonneg (F.linearFracFlowBound_pos α).le hsat_pos.le)
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_le hLsat_nn).trans_eq
        (by rw [maxScaledOutflowFlux_def]; ring)
    have hEα : maxScaledOutflowFlux G F uPhase α Sw ut ξc ≤ Emax := by
      cases α <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hdt_nn : 0 ≤ Δt / F.porosity := div_nonneg hΔt F.porosity_pos.le
    have h1 : (Δt / F.porosity) * ((1 / G.fineMinWidth) *
          maxScaledOutflowFlux G F uPhase α Sw ut ξc * α.sat (Sw i j)) ≤
        ((Emax * (Δt / G.fineMinWidth)) / F.porosity) * α.sat (Sw i j) := by
      rw [show (Δt / F.porosity) * ((1 / G.fineMinWidth) *
          maxScaledOutflowFlux G F uPhase α Sw ut ξc * α.sat (Sw i j)) =
          (maxScaledOutflowFlux G F uPhase α Sw ut ξc * (Δt / G.fineMinWidth) / F.porosity) *
            α.sat (Sw i j) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hEα (div_nonneg hΔt G.fineMinWidth_pos.le))
        F.porosity_pos.le) hsat_pos.le
    have hpos_coef : 0 < (F.porosity - (Emax * (Δt / G.fineMinWidth) + l₂ * Δt)) / F.porosity :=
      div_pos (sub_pos.mpr hcfl) F.porosity_pos
    have hsink_i := mul_le_mul_of_nonneg_left (hSink α i j) hdt_nn
    have hout_i := mul_le_mul_of_nonneg_left hout hdt_nn
    have hbound : ((F.porosity - (Emax * (Δt / G.fineMinWidth) + l₂ * Δt)) / F.porosity) *
          α.sat (Sw i j) ≤ α.sat (pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j) := by
      rw [show (F.porosity - (Emax * (Δt / G.fineMinWidth) + l₂ * Δt)) / F.porosity =
        1 - (Emax * (Δt / G.fineMinWidth)) / F.porosity - (Δt / F.porosity) * l₂ by
        field_simp [F.porosity_pos.ne']; ring]
      linarith
    exact (mul_pos hpos_coef hsat_pos).trans_le hbound
  exact fun α i j ↦
    sat_mem_Ioo_of_both_pos (hpos_phase .wetting i j) (hpos_phase .nonwetting i j) α

/-- Lipschitz constant for the capillary product fractional flow $f_w f_n$ on $[0, 1]$: since
$f_n = 1 - f_w$ and $|1 - 2 f_w| \le 1$, $|(f_w f_n)'| \le |f_w'| \le L_f$. -/
def lipProdFracFlow (F : TwoPhaseFluid) : ℝ := F.lipFracFlow

theorem lipProdFracFlow_def (F : TwoPhaseFluid) : lipProdFracFlow F = F.lipFracFlow := by rfl

theorem lipProdFracFlow_pos (F : TwoPhaseFluid) : 0 < lipProdFracFlow F := F.lipFracFlow_pos

theorem lipProdFracFlow_nonneg (F : TwoPhaseFluid) : 0 ≤ lipProdFracFlow F := F.lipFracFlow_nonneg

/-- Pointwise derivative for the capillary product $f_w f_n$. -/
theorem hasDerivAt_prodFracFlow (F : TwoPhaseFluid) (s : ℝ) :
    HasDerivAt (fun x ↦ F.fracFlow .wetting x * F.fracFlow .nonwetting x)
      (F.dfW s * (1 - 2 * F.fracFlow .wetting s)) s := by
  have hfn : F.fracFlow .nonwetting = fun x ↦ 1 - F.fracFlow .wetting x := by
    funext x; simpa [Phase.other_wetting] using F.fracFlow_other .wetting x
  have h1 := F.hasDerivAt_fracFlow_wetting s
  have h2 : HasDerivAt (fun x ↦ 1 - F.fracFlow .wetting x) (-F.dfW s) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub h1 using 1
    ring
  rw [hfn]
  convert h1.mul h2 using 1
  ring

private theorem abs_dfW_le_lipFracFlow (F : TwoPhaseFluid) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |F.dfW s| ≤ F.lipFracFlow := by
  have hd := (hasDerivAt_iff_tendsto_slope_zero).mp (F.hasDerivAt_fracFlow_wetting s)
  rcases lt_or_eq_of_le hs.2 with hs_lt | hs_eq
  · have hlim : Filter.Tendsto
        (fun t : ℝ ↦ |t⁻¹ • (F.fracFlow .wetting (s + t) - F.fracFlow .wetting s)|)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds |F.dfW s|) :=
      continuous_abs.continuousAt.tendsto.comp
        (hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |t⁻¹ • (F.fracFlow .wetting (s + t) - F.fracFlow .wetting s)| ≤ F.lipFracFlow := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs_lt)] with t ht
      have hst : s + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
      have hlip := F.abs_fracFlow_sub_le .wetting hst hs
      rw [show (s + t) - s = t by ring, abs_of_pos ht.1] at hlip
      rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht.1, inv_mul_eq_div, div_le_iff₀ ht.1]
      exact hlip
    exact le_of_tendsto hlim hle
  · subst hs_eq
    have hlim : Filter.Tendsto
        (fun t : ℝ ↦ |t⁻¹ • (F.fracFlow .wetting (1 + t) - F.fracFlow .wetting 1)|)
        (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds |F.dfW 1|) :=
      continuous_abs.continuousAt.tendsto.comp
        (hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx))
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
        |t⁻¹ • (F.fracFlow .wetting (1 + t) - F.fracFlow .wetting 1)| ≤ F.lipFracFlow := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
      have hst : 1 + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlip := F.abs_fracFlow_sub_le .wetting hst hs
      have ht_pos : 0 < -t := neg_pos.mpr ht.2
      rw [show (1 + t) - 1 = t by ring, abs_of_neg ht.2] at hlip
      rw [smul_eq_mul, abs_mul, abs_inv, abs_of_neg ht.2, inv_mul_eq_div, div_le_iff₀ ht_pos]
      exact hlip
    exact le_of_tendsto hlim hle

/-- Lipschitz bound on $[0, 1]$ for the capillary product $f_w f_n$ with constant
`lipProdFracFlow F`. -/
theorem abs_prodFracFlow_sub_le (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |F.fracFlow .wetting a * F.fracFlow .nonwetting a -
        F.fracFlow .wetting b * F.fracFlow .nonwetting b| ≤
      lipProdFracFlow F * |a - b| := by
  have ha' := F.fracFlow_other .wetting a
  have hb' := F.fracFlow_other .wetting b
  rw [Phase.other_wetting] at ha' hb'
  have hid : F.fracFlow .wetting a * F.fracFlow .nonwetting a -
        F.fracFlow .wetting b * F.fracFlow .nonwetting b =
      (F.fracFlow .wetting a - F.fracFlow .wetting b) *
        (1 - F.fracFlow .wetting a - F.fracFlow .wetting b) := by
    rw [ha', hb']; ring
  have hbd : |1 - F.fracFlow .wetting a - F.fracFlow .wetting b| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [F.fracFlow_le_one .wetting a, F.fracFlow_le_one .wetting b],
      by linarith [F.fracFlow_nonneg .wetting a, F.fracFlow_nonneg .wetting b]⟩
  rw [hid, abs_mul, lipProdFracFlow_def]
  calc |F.fracFlow .wetting a - F.fracFlow .wetting b| *
        |1 - F.fracFlow .wetting a - F.fracFlow .wetting b|
      ≤ (F.lipFracFlow * |a - b|) * 1 :=
        mul_le_mul (F.abs_fracFlow_sub_le .wetting ha hb) hbd (abs_nonneg _)
          (mul_nonneg F.lipFracFlow_nonneg (abs_nonneg _))
    _ = F.lipFracFlow * |a - b| := mul_one _

/-- Derivative $L^\infty([0, 1])$ bound `|(f_w f_n)'(s)| ≤ lipProdFracFlow F` on `[0, 1]`. -/
theorem abs_deriv_prodFracFlow_le (F : TwoPhaseFluid) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |F.dfW s * (1 - 2 * F.fracFlow .wetting s)| ≤ lipProdFracFlow F := by
  have hbd : |1 - 2 * F.fracFlow .wetting s| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [F.fracFlow_le_one .wetting s], by linarith [F.fracFlow_nonneg .wetting s]⟩
  rw [abs_mul, lipProdFracFlow_def]
  exact (mul_le_mul (abs_dfW_le_lipFracFlow F hs) hbd (abs_nonneg _)
    F.lipFracFlow_nonneg).trans_eq (mul_one _)

/-- Numerical convective-capillary CFL number
$\theta_{\mathrm{cfl}} = \frac{\Delta t}{\phi h_{\min}}
(\|\mathbf{u}_t\|_{L^\infty(\Omega)} L_f + \|\boldsymbol{\xi}_c\|_{L^\infty(\Omega)} L_{f,wn})$
(`main.tex:849–860`). -/
def convCapCFLNumber (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : ℝ :=
  (Δt / (F.porosity * G.fineMinWidth)) *
    (linfVelNorm G ut * F.lipFracFlow + linfVelNorm G ξc * lipProdFracFlow F)

theorem convCapCFLNumber_def (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (ut ξc : RT0Space G.fineN1 G.fineN2) :
    convCapCFLNumber G F Δt ut ξc =
      (Δt / (F.porosity * G.fineMinWidth)) *
        (linfVelNorm G ut * F.lipFracFlow + linfVelNorm G ξc * lipProdFracFlow F) := by rfl

theorem convCapCFLNumber_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : 0 ≤ convCapCFLNumber G F Δt ut ξc := by
  rw [convCapCFLNumber_def]
  exact mul_nonneg (div_nonneg hΔt (mul_pos F.porosity_pos G.fineMinWidth_pos).le)
    (add_nonneg (mul_nonneg (linfVelNorm_nonneg G ut) F.lipFracFlow_nonneg)
      (mul_nonneg (linfVelNorm_nonneg G ξc) (lipProdFracFlow_nonneg F)))

theorem convCapCFLNumber_mono_dt (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt₁ Δt₂ : ℝ}
    (h12 : Δt₁ ≤ Δt₂) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    convCapCFLNumber G F Δt₁ ut ξc ≤ convCapCFLNumber G F Δt₂ ut ξc := by
  rw [convCapCFLNumber_def, convCapCFLNumber_def]
  have hvel := add_nonneg (mul_nonneg (linfVelNorm_nonneg G ut) F.lipFracFlow_nonneg)
    (mul_nonneg (linfVelNorm_nonneg G ξc) (lipProdFracFlow_nonneg F))
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h12 (mul_pos F.porosity_pos G.fineMinWidth_pos).le) hvel

@[simp] theorem convCapCFLNumber_zero_dt (G : NestedGrid2D) (F : TwoPhaseFluid)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : convCapCFLNumber G F 0 ut ξc = 0 := by
  simp [convCapCFLNumber_def]

@[simp] theorem convCapCFLNumber_zero_cap (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (ut : RT0Space G.fineN1 G.fineN2) :
    convCapCFLNumber G F Δt ut 0 =
      (Δt / (F.porosity * G.fineMinWidth)) * (linfVelNorm G ut * F.lipFracFlow) := by
  simp [convCapCFLNumber_def]

/-- In the zero-capillary case (`ξc = 0`), `4 * convCapCFLNumber G F Δt ut 0 ≤ 1` guarantees
nonnegativity of every coefficient in the Lemma 4.3 Step 2 convex-combination identity
(`main.tex:1150–1164`). -/
theorem zeroCap_convexComb_coeffs_nonneg_of_cfl (G : NestedGrid2D) (F : TwoPhaseFluid)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (ut : RT0Space G.fineN1 G.fineN2)
    (S₁ S₂ : P0Space G.fineN1 G.fineN2)
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1)
    (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    (hcfl : 4 * convCapCFLNumber G F Δt ut 0 ≤ 1)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (0 ≤ 1 - (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d ∈ Finset.univ.filter (fun d ↦ 0 < cellOutwardFlux ut i j d),
          edgeLength G i j d * cellOutwardFlux ut i j d *
            F.secantFracFlow (S₁ i j) (S₂ i j)) ∧
      (∀ d : Dir2D, cellOutwardFlux ut i j d < 0 →
        0 ≤ (Δt / (F.porosity * G.cellArea i j)) *
          edgeLength G i j d * (-cellOutwardFlux ut i j d) *
            F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d)) := by
  have hθ_nn := F.secantFracFlow_nonneg (hS₁ i j) (hS₂ i j)
  have hθ_le := F.secantFracFlow_le_lipFracFlow (hS₁ i j) (hS₂ i j)
  have hdt_nn : 0 ≤ Δt / F.porosity := div_nonneg hΔt F.porosity_pos.le
  have hself_le := inv_cellArea_mul_sum_edgeLength_le G i j
    (Finset.univ.filter (fun d ↦ 0 < cellOutwardFlux ut i j d))
    (w := fun d ↦ cellOutwardFlux ut i j d * F.secantFracFlow (S₁ i j) (S₂ i j))
    (mul_nonneg (linfVelNorm_nonneg G ut) F.lipFracFlow_nonneg) fun d hd ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have hu := (le_abs_self _).trans (abs_cellOutwardFlux_le_linfVelNorm G ut i j d)
      exact ⟨mul_nonneg hd.le hθ_nn, mul_le_mul hu hθ_le hθ_nn (linfVelNorm_nonneg G ut)⟩
  have hself : (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d ∈ Finset.univ.filter (fun d ↦ 0 < cellOutwardFlux ut i j d),
          edgeLength G i j d * cellOutwardFlux ut i j d *
            F.secantFracFlow (S₁ i j) (S₂ i j) ≤ 1 := by
    rw [div_porosity_cellArea_eq]
    have hmul : (Δt / F.porosity) * ((1 / G.cellArea i j) *
          ∑ d ∈ Finset.univ.filter (fun d ↦ 0 < cellOutwardFlux ut i j d),
            edgeLength G i j d * (cellOutwardFlux ut i j d *
              F.secantFracFlow (S₁ i j) (S₂ i j))) ≤
        (Δt / F.porosity) * ((4 / G.fineMinWidth) * (linfVelNorm G ut * F.lipFracFlow)) :=
      mul_le_mul_of_nonneg_left hself_le hdt_nn
    rw [show (∑ d ∈ Finset.univ.filter (fun d ↦ 0 < cellOutwardFlux ut i j d),
        edgeLength G i j d * cellOutwardFlux ut i j d * F.secantFracFlow (S₁ i j) (S₂ i j)) =
      ∑ d ∈ Finset.univ.filter (fun d ↦ 0 < cellOutwardFlux ut i j d),
        edgeLength G i j d * (cellOutwardFlux ut i j d *
          F.secantFracFlow (S₁ i j) (S₂ i j)) from Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact hmul.trans ((by rw [convCapCFLNumber_zero_cap]; ring :
      (Δt / F.porosity) * ((4 / G.fineMinWidth) * (linfVelNorm G ut * F.lipFracFlow)) =
        4 * convCapCFLNumber G F Δt ut 0) ▸ hcfl)
  refine ⟨sub_nonneg.mpr hself, fun d hd ↦ ?_⟩
  have hθ_nb : 0 ≤ F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) :=
    F.secantFracFlow_nonneg
      (by rw [neighborVal_apply]; exact hS₁ _ _) (by rw [neighborVal_apply]; exact hS₂ _ _)
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg hΔt (mul_pos F.porosity_pos (G.cellArea_pos i j)).le)
    (edgeLength_nonneg G i j d)) (neg_nonneg.mpr hd.le)) hθ_nb

end Papers.arxiv_2607_15063
