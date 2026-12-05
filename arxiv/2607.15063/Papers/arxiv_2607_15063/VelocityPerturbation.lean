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

public import Papers.arxiv_2607_15063.TransportStability

/-!
# Smooth-Region Velocity Perturbation and Time-Lagged Darcy Velocity Estimates

This module formalizes the smooth-region velocity-perturbation bound and coupled transport
recursion for the explicit upwind Buckley–Leverett operator $\mathcal{L}_u$, together with the
time-lagged fine-scale Darcy velocity sensitivity estimate under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15063.smooth_vel_perturbation_sq`,
  `Papers.arxiv_2607_15063.smooth_vel_perturbation`,
  `Papers.arxiv_2607_15063.smooth_transport_step_recursion`,
  `Papers.arxiv_2607_15063.frontLayerDecomp_step_recursion`: smooth-region velocity perturbation
  estimate `(4.21)` and coupled smooth-region transport recursion `(4.15)`.
* `Papers.arxiv_2607_15063.darcyFormOn_fineZeroCapSolution_eq`,
  `Papers.arxiv_2607_15063.cellFluxInner_self_le_area_mul_sq_linfVelNorm`,
  `Papers.arxiv_2607_15063.weightedVelDiffSq`,
  `Papers.arxiv_2607_15063.weightedVelDiffSq_def`,
  `Papers.arxiv_2607_15063.weightedVelDiffSq_nonneg`,
  `Papers.arxiv_2607_15063.weightedVelDiffSq_eq_sum_invSqrtDiff_sq`,
  `Papers.arxiv_2607_15063.weightedVelDiffSq_le`,
  `Papers.arxiv_2607_15063.time_lagged_fine_vel_bound`,
  `Papers.arxiv_2607_15063.time_lagged_fine_vel_bound_apply`: Galerkin orthogonality identities
  `(4.23)`–`(4.24)`, weighted velocity difference identity `(4.25)`, and time-lagged fine Darcy
  velocity bound.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 4.3, Lemma 4.3 (iii)
  (`(4.15)`, `(4.19)`–`(4.21)`, lines 1016–1028, 1291–1460) and Lemma 4.4 (`(4.22)`–`(4.25)`,
  lines 1466–1513).
-/

public section

noncomputable section

open FiniteElement.MixedCEM

namespace Papers.arxiv_2607_15063

private lemma sum_mul_sq_le_sq_mul_sq_finset {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : 0 ≤ ∑ i ∈ s, (f a * g i - g a * f i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp : (∑ i ∈ s, (f a * g i - g a * f i) ^ 2) =
        f a ^ 2 * (∑ i ∈ s, g i ^ 2) - 2 * f a * g a * (∑ i ∈ s, f i * g i) +
          g a ^ 2 * (∑ i ∈ s, f i ^ 2) := by
      have hterm : ∀ i ∈ s, (f a * g i - g a * f i) ^ 2 =
          f a ^ 2 * g i ^ 2 - 2 * f a * g a * (f i * g i) + g a ^ 2 * f i ^ 2 := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith

private lemma neighborVal_mem_Icc {M₁ M₂ : ℕ} {S : P0Space M₁ M₂}
    (hS : ∀ i j, S i j ∈ Set.Icc (0 : ℝ) 1) (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    neighborVal S i j d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [neighborVal_apply]; exact hS _ _

/-! ### 1. Smooth-Region Velocity Perturbation `(4.21)` and Recursion `(4.15)` -/

/-- **Lemma 4.3 (iii), Step 3** (squared form, `(4.21)`): smooth-region $L^2$ sensitivity of
$\mathcal{L}_u S_w^H$ to total-velocity perturbations under `SameUpwindDirection`. -/
theorem smooth_vel_perturbation_sq (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ) {ζh : ℝ}
    (hζh : 0 ≤ ζh)
    (Fw Ft : P0Space G.fineN1 G.fineN2)
    {uh uH : RT0Space G.fineN1 G.fineN2}
    (huh_div : ∀ i j, RT0Space.divOp G uh i j = Ft i j)
    (huH_div : ∀ i j, RT0Space.divOp G uH i j = Ft i j)
    (hdir : SameUpwindDirection G uh uH)
    {SwH κH : P0Space G.fineN1 G.fineN2}
    (hSwH : ∀ i j, SwH i j ∈ Set.Icc (0 : ℝ) 1)
    (hκH : ∀ i j, 0 < κH i j)
    {G_curr G_next : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hsub : G_next ⊆ G_curr)
    (hclosed_h : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux uh p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hclosed_H : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux uH p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hjump : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      Real.sqrt (max (κH i j) (neighborVal κH i j d)) * |SwH i j - neighborVal SwH i j d| ≤ ζh) :
    l2PressureFormOn G G_next
      (upwindUpdateOp G F Δt Fw uh SwH - upwindUpdateOp G F Δt Fw uH SwH)
      (upwindUpdateOp G F Δt Fw uh SwH - upwindUpdateOp G F Δt Fw uH SwH) ≤
    (smoothVelConst G F ζh * Δt) ^ 2 * darcyNormSqOn G G.fullCells κH (uh - uH) := by
  rw [SameUpwindDirection_def] at hdir
  let eu : RT0Space G.fineN1 G.fineN2 := uh - uH
  let diff : P0Space G.fineN1 G.fineN2 :=
    upwindUpdateOp G F Δt Fw uh SwH - upwindUpdateOp G F Δt Fw uH SwH
  have hφ : 0 < F.porosity := F.porosity_pos
  have hmin : 0 < G.fineMinWidth := G.fineMinWidth_pos
  have hcell : ∀ p ∈ G_next,
      G.cellArea p.1 p.2 * diff p.1 p.2 ^ 2 ≤
        (smoothVelConst G F ζh * Δt) ^ 2 *
          ((κH p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 eu eu) := by
    intro ⟨i, j⟩ hij
    have hA : 0 < G.cellArea i j := G.cellArea_pos i j
    have hdiv_eu : (∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux eu i j d) = 0 := by
      have hdiv0 : RT0Space.divOp G eu i j = 0 := by
        change RT0Space.divOp G (uh - uH) i j = 0
        simp only [map_sub, Pi.sub_apply, huh_div i j, huH_div i j, sub_self]
      rw [sum_edgeLength_mul_cellOutwardFlux, hdiv0, mul_zero]
    have hκ_pos : 0 < κH i j := hκH i j
    have hsκ_pos : 0 < Real.sqrt (κH i j) := Real.sqrt_pos.mpr hκ_pos
    have hcoeff_nn : 0 ≤ F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹ :=
      mul_nonneg (mul_nonneg F.lipFracFlow_nonneg hζh) (inv_nonneg.mpr hsκ_pos.le)
    have hsum_abs_nn : 0 ≤ ∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d| :=
      Finset.sum_nonneg fun d _ ↦ mul_nonneg (edgeLength_nonneg G i j d) (abs_nonneg _)
    have hedge_bound : ∀ d : Dir2D,
        ∃ fUp : ℝ,
          (max (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (SwH i j) +
            min (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d)) -
          (max (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (SwH i j) +
            min (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d)) =
          cellOutwardFlux eu i j d * fUp ∧
          |(fUp - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d| ≤
            (F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹) * |cellOutwardFlux eu i j d| := by
      intro d
      obtain ⟨fUp, hfUp_or, heq⟩ := upwind_flux_sub_eq_of_mul_nonneg
        (cellOutwardFlux uh i j d) (cellOutwardFlux uH i j d)
        (F.fracFlow .wetting (SwH i j)) (F.fracFlow .wetting (neighborVal SwH i j d))
        (hdir i j d)
      have heq' : (max (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (SwH i j) +
            min (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d)) -
          (max (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (SwH i j) +
            min (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d)) =
          cellOutwardFlux eu i j d * fUp := by
        simpa only [eu, cellOutwardFlux_sub] using heq
      refine ⟨fUp, heq', ?_⟩
      rcases hfUp_or with rfl | rfl
      · simp only [sub_self, zero_mul, abs_zero]
        exact mul_nonneg hcoeff_nn (abs_nonneg _)
      · by_cases hnn : 0 ≤ cellOutwardFlux uh i j d ∧ 0 ≤ cellOutwardFlux uH i j d
        · have heq0 : (F.fracFlow .wetting (neighborVal SwH i j d) -
              F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d = 0 := by
            rw [max_eq_left hnn.1, min_eq_right hnn.1,
              max_eq_left hnn.2, min_eq_right hnn.2] at heq'
            simp only [zero_mul, add_zero, ← sub_mul, ← cellOutwardFlux_sub] at heq'
            change cellOutwardFlux eu i j d * F.fracFlow .wetting (SwH i j) =
              cellOutwardFlux eu i j d * F.fracFlow .wetting (neighborVal SwH i j d) at heq'
            linear_combination -heq'
          rw [heq0, abs_zero]
          exact mul_nonneg hcoeff_nn (abs_nonneg _)
        · by_cases hb : isBdryEdge G i j d = true
          · rw [neighborVal_of_isBdryEdge SwH hb, sub_self, zero_mul, abs_zero]
            exact mul_nonneg hcoeff_nn (abs_nonneg _)
          · simp only [Bool.not_eq_true] at hb
            have hnbr_mem : neighborCell G i j d ∈ G_curr := by
              rcases lt_or_ge (cellOutwardFlux uh i j d) 0 with hh | hh
              · exact hclosed_h (i, j) hij d hh
              · rcases lt_or_ge (cellOutwardFlux uH i j d) 0 with hH | hH
                · exact hclosed_H (i, j) hij d hH
                · exact absurd ⟨hh, hH⟩ hnn
            have hj := hjump i j (hsub hij) d hb hnbr_mem
            have hκ_le : Real.sqrt (κH i j) ≤
                Real.sqrt (max (κH i j) (neighborVal κH i j d)) :=
              Real.sqrt_le_sqrt (le_max_left _ _)
            have hmul : Real.sqrt (κH i j) * |neighborVal SwH i j d - SwH i j| ≤ ζh := by
              rw [abs_sub_comm]
              exact (mul_le_mul_of_nonneg_right hκ_le (abs_nonneg _)).trans hj
            have hjump_div : |neighborVal SwH i j d - SwH i j| ≤ ζh * (Real.sqrt (κH i j))⁻¹ := by
              rw [← div_eq_mul_inv]
              exact (le_div_iff₀' hsκ_pos).mpr hmul
            have hlip := F.abs_fracFlow_sub_le .wetting
              (neighborVal_mem_Icc hSwH i j d) (hSwH i j)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            calc |F.fracFlow .wetting (neighborVal SwH i j d) - F.fracFlow .wetting (SwH i j)|
                ≤ F.lipFracFlow * |neighborVal SwH i j d - SwH i j| := hlip
              _ ≤ F.lipFracFlow * (ζh * (Real.sqrt (κH i j))⁻¹) :=
                  mul_le_mul_of_nonneg_left hjump_div F.lipFracFlow_nonneg
              _ = F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹ := by ring
    choose fUp hfUp_eq hfUp_bound using hedge_bound
    have hdiff_eq : diff i j = -(Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d *
          (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d := by
      dsimp only [diff]
      simp only [Pi.sub_apply, upwindUpdateOp_apply]
      have hsub_sum :
          (∑ d : Dir2D, edgeLength G i j d *
            (max (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (SwH i j) +
              min (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d))) -
          (∑ d : Dir2D, edgeLength G i j d *
            (max (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (SwH i j) +
              min (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d))) =
          ∑ d : Dir2D, edgeLength G i j d *
            (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d := by
        have hzero : (∑ d : Dir2D, edgeLength G i j d *
            F.fracFlow .wetting (SwH i j) * cellOutwardFlux eu i j d) = 0 := by
          have hpull : (∑ d : Dir2D, edgeLength G i j d *
                F.fracFlow .wetting (SwH i j) * cellOutwardFlux eu i j d) =
              F.fracFlow .wetting (SwH i j) *
                ∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux eu i j d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
          rw [hpull, hdiv_eu, mul_zero]
        have hsub1 :
            (∑ d : Dir2D, edgeLength G i j d *
              (max (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (SwH i j) +
                min (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d))) -
            (∑ d : Dir2D, edgeLength G i j d *
              (max (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (SwH i j) +
                min (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (neighborVal SwH i j d))) =
            ∑ d : Dir2D, edgeLength G i j d * (cellOutwardFlux eu i j d * fUp d) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← mul_sub, hfUp_eq d]
        rw [hsub1, ← sub_zero (∑ d : Dir2D, _), ← hzero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      linear_combination -(Δt / (F.porosity * G.cellArea i j)) * hsub_sum
    have habs_sum :
        |∑ d : Dir2D, edgeLength G i j d *
          (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d| ≤
        (F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹) *
          ∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d| := by
      calc |∑ d : Dir2D, edgeLength G i j d *
              (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d|
          ≤ ∑ d : Dir2D, |edgeLength G i j d *
              (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ d : Dir2D, edgeLength G i j d *
              |(fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d| := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [mul_assoc, abs_mul, abs_of_nonneg (edgeLength_nonneg G i j d)]
        _ ≤ ∑ d : Dir2D, edgeLength G i j d *
              ((F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹) * |cellOutwardFlux eu i j d|) :=
            Finset.sum_le_sum fun d _ ↦
              mul_le_mul_of_nonneg_left (hfUp_bound d) (edgeLength_nonneg G i j d)
        _ = (F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹) *
              ∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    have hcs_edge :
        (∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d|) ^ 2 ≤
          24 * (G.fineMeshSize / G.fineMinWidth) * cellFluxInner G i j eu eu := by
      have h1 : (∑ d : Dir2D, Real.sqrt (edgeLength G i j d) *
            (Real.sqrt (edgeLength G i j d) * |cellOutwardFlux eu i j d|)) =
          ∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d| := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (edgeLength_nonneg G i j d)]
      have h2 : (∑ d : Dir2D, Real.sqrt (edgeLength G i j d) ^ 2) =
          ∑ d : Dir2D, edgeLength G i j d :=
        Finset.sum_congr rfl fun d _ ↦ Real.sq_sqrt (edgeLength_nonneg G i j d)
      have h3 : (∑ d : Dir2D,
            (Real.sqrt (edgeLength G i j d) * |cellOutwardFlux eu i j d|) ^ 2) =
          ∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux eu i j d ^ 2 := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (edgeLength_nonneg G i j d), sq_abs]
      have hcs := sum_mul_sq_le_sq_mul_sq_finset Finset.univ
        (fun d : Dir2D ↦ Real.sqrt (edgeLength G i j d))
        (fun d : Dir2D ↦ Real.sqrt (edgeLength G i j d) * |cellOutwardFlux eu i j d|)
      rw [h1, h2, h3] at hcs
      have hlen_le : (∑ d : Dir2D, edgeLength G i j d) ≤ 4 * G.fineMeshSize := by
        rw [sum_edgeLength]
        linarith [G.fineWidth1_le_fineMeshSize i, G.fineWidth2_le_fineMeshSize j]
      have htrace : (∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux eu i j d ^ 2) ≤
          6 / G.fineMinWidth * cellFluxInner G i j eu eu := by
        have hexp : (∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux eu i j d ^ 2) =
            G.fineWidth2 j * (eu.xFlux i.castSucc j ^ 2 + eu.xFlux i.succ j ^ 2) +
              G.fineWidth1 i * (eu.yFlux i j.castSucc ^ 2 + eu.yFlux i j.succ ^ 2) := by
          rw [Dir2D.sum_dir2D]
          simp only [edgeLength_west, edgeLength_east, edgeLength_south, edgeLength_north,
            cellOutwardFlux_west, cellOutwardFlux_east, cellOutwardFlux_south,
            cellOutwardFlux_north, neg_sq]
          ring
        rw [hexp]
        exact cellEdgeFluxSq_le_six_div_width_mul_cellFluxInner G i j eu
      have hsum_sq_nn : 0 ≤ ∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux eu i j d ^ 2 :=
        Finset.sum_nonneg fun d _ ↦ mul_nonneg (edgeLength_nonneg G i j d) (sq_nonneg _)
      calc (∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d|) ^ 2
          ≤ (∑ d : Dir2D, edgeLength G i j d) *
              (∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux eu i j d ^ 2) := hcs
        _ ≤ (4 * G.fineMeshSize) * (6 / G.fineMinWidth * cellFluxInner G i j eu eu) :=
            mul_le_mul hlen_le htrace hsum_sq_nn
              (mul_nonneg (by norm_num) G.fineMeshSize_pos.le)
        _ = 24 * (G.fineMeshSize / G.fineMinWidth) * cellFluxInner G i j eu eu := by ring
    have harea_ge : G.fineMinWidth ^ 2 ≤ G.cellArea i j := by
      rw [G.cellArea_def, sq]
      exact mul_le_mul (G.fineMinWidth_le_width1 i) (G.fineMinWidth_le_width2 j)
        hmin.le (G.fineWidth1_pos i).le
    have hinv_area : (G.cellArea i j)⁻¹ ≤ (G.fineMinWidth ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hmin) harea_ge
    have hsq_sum :
        (∑ d : Dir2D, edgeLength G i j d *
          (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d) ^ 2 ≤
        (F.lipFracFlow * ζh) ^ 2 * (κH i j)⁻¹ *
          (24 * (G.fineMeshSize / G.fineMinWidth) * cellFluxInner G i j eu eu) := by
      have habs_sq : (∑ d : Dir2D, edgeLength G i j d *
            (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d) ^ 2 ≤
          ((F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹) *
            ∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
      have hsq_inv : ((Real.sqrt (κH i j))⁻¹) ^ 2 = (κH i j)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hκ_pos.le]
      calc (∑ d : Dir2D, edgeLength G i j d *
              (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d) ^ 2
          ≤ ((F.lipFracFlow * ζh * (Real.sqrt (κH i j))⁻¹) *
              ∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d|) ^ 2 := habs_sq
        _ = (F.lipFracFlow * ζh) ^ 2 * ((Real.sqrt (κH i j))⁻¹) ^ 2 *
              (∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d|) ^ 2 := by ring
        _ = (F.lipFracFlow * ζh) ^ 2 * (κH i j)⁻¹ *
              (∑ d : Dir2D, edgeLength G i j d * |cellOutwardFlux eu i j d|) ^ 2 := by rw [hsq_inv]
        _ ≤ (F.lipFracFlow * ζh) ^ 2 * (κH i j)⁻¹ *
              (24 * (G.fineMeshSize / G.fineMinWidth) * cellFluxInner G i j eu eu) :=
            mul_le_mul_of_nonneg_left hcs_edge
              (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hκ_pos.le))
    have hsqrt_mesh : Real.sqrt (24 * (G.fineMeshSize / G.fineMinWidth)) ^ 2 =
        24 * (G.fineMeshSize / G.fineMinWidth) :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (div_nonneg G.fineMeshSize_pos.le hmin.le))
    have hconst_sq :
        (Δt / (F.porosity * G.fineMinWidth)) ^ 2 * (F.lipFracFlow * ζh) ^ 2 *
          (24 * (G.fineMeshSize / G.fineMinWidth)) =
        (smoothVelConst G F ζh * Δt) ^ 2 := by
      simp only [smoothVelConst_def, mul_pow, div_pow, inv_pow, hsqrt_mesh]
      field_simp [hφ.ne', hmin.ne']
    have hpref : G.cellArea i j * (Δt / (F.porosity * G.cellArea i j)) ^ 2 ≤
        (Δt / (F.porosity * G.fineMinWidth)) ^ 2 := by
      have heq1 : G.cellArea i j * (Δt / (F.porosity * G.cellArea i j)) ^ 2 =
          (Δt / F.porosity) ^ 2 * (G.cellArea i j)⁻¹ := by
        field_simp [hφ.ne', hA.ne']
      have heq2 : (Δt / (F.porosity * G.fineMinWidth)) ^ 2 =
          (Δt / F.porosity) ^ 2 * (G.fineMinWidth ^ 2)⁻¹ := by
        field_simp [hφ.ne', hmin.ne']
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hinv_area (sq_nonneg _)
    calc G.cellArea i j * diff i j ^ 2
        = (G.cellArea i j * (Δt / (F.porosity * G.cellArea i j)) ^ 2) *
            (∑ d : Dir2D, edgeLength G i j d *
              (fUp d - F.fracFlow .wetting (SwH i j)) * cellOutwardFlux eu i j d) ^ 2 := by
          rw [hdiff_eq]; ring
      _ ≤ (Δt / (F.porosity * G.fineMinWidth)) ^ 2 *
            ((F.lipFracFlow * ζh) ^ 2 * (κH i j)⁻¹ *
              (24 * (G.fineMeshSize / G.fineMinWidth) * cellFluxInner G i j eu eu)) :=
          mul_le_mul hpref hsq_sum (sq_nonneg _) (sq_nonneg _)
      _ = ((Δt / (F.porosity * G.fineMinWidth)) ^ 2 * (F.lipFracFlow * ζh) ^ 2 *
            (24 * (G.fineMeshSize / G.fineMinWidth))) *
            ((κH i j)⁻¹ * cellFluxInner G i j eu eu) := by ring
      _ = (smoothVelConst G F ζh * Δt) ^ 2 *
            ((κH i j)⁻¹ * cellFluxInner G i j eu eu) := by rw [hconst_sq]
  rw [l2PressureFormOn_def, darcyNormSqOn_eq, darcyFormOn_def]
  calc (∑ p ∈ G_next, G.cellArea p.1 p.2 * diff p.1 p.2 * diff p.1 p.2)
      = ∑ p ∈ G_next, G.cellArea p.1 p.2 * diff p.1 p.2 ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ ∑ p ∈ G_next, (smoothVelConst G F ζh * Δt) ^ 2 *
          ((κH p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 eu eu) := Finset.sum_le_sum hcell
    _ = (smoothVelConst G F ζh * Δt) ^ 2 *
          ∑ p ∈ G_next, (κH p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 eu eu :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (smoothVelConst G F ζh * Δt) ^ 2 *
          ∑ p ∈ G.fullCells, (κH p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 eu eu :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (by rw [G.fullCells_eq_univ]; exact Finset.subset_univ _)
            fun p _ _ ↦ mul_nonneg (inv_nonneg.mpr (hκH p.1 p.2).le)
              (cellFluxInner_self_nonneg G p.1 p.2 eu))
          (sq_nonneg _)

/-- **Lemma 4.3 (iii), Step 3** (`(4.21)`): smooth-region $L^2$ velocity perturbation bound
$\|\mathcal{L}_{u_h} S_w^H - \mathcal{L}_{u_H} S_w^H\|_{2,\mathcal{G}_h^{n+1}} \le
C_{\mathrm{v}} \Delta t \|u_h - u_H\|_{a_n^H(\Omega)}$. -/
theorem smooth_vel_perturbation (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt ζh : ℝ}
    (hΔt : 0 ≤ Δt) (hζh : 0 ≤ ζh)
    (Fw Ft : P0Space G.fineN1 G.fineN2)
    {uh uH : RT0Space G.fineN1 G.fineN2}
    (huh_div : ∀ i j, RT0Space.divOp G uh i j = Ft i j)
    (huH_div : ∀ i j, RT0Space.divOp G uH i j = Ft i j)
    (hdir : SameUpwindDirection G uh uH)
    {SwH κH : P0Space G.fineN1 G.fineN2}
    (hSwH : ∀ i j, SwH i j ∈ Set.Icc (0 : ℝ) 1)
    (hκH : ∀ i j, 0 < κH i j)
    {G_curr G_next : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hsub : G_next ⊆ G_curr)
    (hclosed_h : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux uh p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hclosed_H : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux uH p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hjump : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      Real.sqrt (max (κH i j) (neighborVal κH i j d)) * |SwH i j - neighborVal SwH i j d| ≤ ζh) :
    l2PressureNormOn G G_next
      (upwindUpdateOp G F Δt Fw uh SwH - upwindUpdateOp G F Δt Fw uH SwH) ≤
    smoothVelConst G F ζh * Δt * darcyNormOn G G.fullCells κH (uh - uH) := by
  have hsq := smooth_vel_perturbation_sq G F Δt hζh Fw Ft huh_div huH_div hdir
    hSwH hκH hsub hclosed_h hclosed_H hjump
  have hc_nn : 0 ≤ smoothVelConst G F ζh * Δt :=
    mul_nonneg (smoothVelConst_nonneg G F hζh) hΔt
  rw [l2PressureNormOn_def]
  calc Real.sqrt (l2PressureFormOn G G_next _ _)
      ≤ Real.sqrt ((smoothVelConst G F ζh * Δt) ^ 2 *
          darcyNormSqOn G G.fullCells κH (uh - uH)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((smoothVelConst G F ζh * Δt) ^ 2) *
          Real.sqrt (darcyNormSqOn G G.fullCells κH (uh - uH)) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = smoothVelConst G F ζh * Δt * darcyNormOn G G.fullCells κH (uh - uH) := by
        rw [Real.sqrt_sq hc_nn, ← darcyNormOn_def]

/-- **Lemma 4.3 (iii), Step 4** (`(4.15)`): coupled smooth-region transport error recursion
$E_G^{n+1} \le (1 + C_{\mathrm{st}} \Delta t) E_G^n +
C_{\mathrm{v}} \Delta t \|u_t^{h,n+1} - u_t^{H,n+1}\|_{a_n^H(\Omega)}$. -/
theorem smooth_transport_step_recursion (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt κmin ζh : ℝ}
    (hΔt : 0 ≤ Δt) (hκmin : 0 < κmin) (hζh : 0 ≤ ζh)
    (Fw Ft : P0Space G.fineN1 G.fineN2)
    {uh uH : RT0Space G.fineN1 G.fineN2}
    (huh_noflow : uh ∈ globalNoFlowSubmodule G)
    (huh_div : ∀ i j, RT0Space.divOp G uh i j = Ft i j)
    (huH_div : ∀ i j, RT0Space.divOp G uH i j = Ft i j)
    (hcfl : UpwindCFLCondition G F Δt uh)
    (hdir : SameUpwindDirection G uh uH)
    {Sw_h Sw_H κh κH : P0Space G.fineN1 G.fineN2}
    (hSw_h : ∀ i j, Sw_h i j ∈ Set.Icc (0 : ℝ) 1)
    (hSw_H : ∀ i j, Sw_H i j ∈ Set.Icc (0 : ℝ) 1)
    (hκh : ∀ i j, κmin ≤ κh i j)
    (hκH : ∀ i j, κmin ≤ κH i j)
    {G_curr G_next : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hsub : G_next ⊆ G_curr)
    (hclosed_h : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux uh p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hclosed_H : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux uH p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hjump : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      Real.sqrt (max (κh i j) (neighborVal κh i j d)) * |Sw_h i j - neighborVal Sw_h i j d| +
        Real.sqrt (max (κH i j) (neighborVal κH i j d)) * |Sw_H i j - neighborVal Sw_H i j d| ≤
        ζh) :
    l2PressureNormOn G G_next
      (upwindUpdateOp G F Δt Fw uh Sw_h - upwindUpdateOp G F Δt Fw uH Sw_H) ≤
    (1 + smoothStabConst G F κmin ζh Ft uh * Δt) * l2PressureNormOn G G_curr (Sw_h - Sw_H) +
      smoothVelConst G F ζh * Δt * darcyNormOn G G.fullCells κH (uh - uH) := by
  have hsplit : upwindUpdateOp G F Δt Fw uh Sw_h - upwindUpdateOp G F Δt Fw uH Sw_H =
      (upwindUpdateOp G F Δt Fw uh Sw_h - upwindUpdateOp G F Δt Fw uh Sw_H) +
        (upwindUpdateOp G F Δt Fw uh Sw_H - upwindUpdateOp G F Δt Fw uH Sw_H) := by
    funext i j; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsplit]
  have h1 := smooth_upwind_stability_weighted G F hΔt hκmin hζh Fw Ft
    huh_noflow huh_div hcfl hSw_h hSw_H hκh hκH hsub hclosed_h hjump
  have hjump_H : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      Real.sqrt (max (κH i j) (neighborVal κH i j d)) * |Sw_H i j - neighborVal Sw_H i j d| ≤
        ζh := by
    intro i j hij d hbdry hnbr
    have hj := hjump i j hij d hbdry hnbr
    have hnn : 0 ≤ Real.sqrt (max (κh i j) (neighborVal κh i j d)) *
        |Sw_h i j - neighborVal Sw_h i j d| :=
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    linarith
  have h2 := smooth_vel_perturbation G F hΔt hζh Fw Ft huh_div huH_div hdir hSw_H
    (fun i j ↦ hκmin.trans_le (hκH i j)) hsub hclosed_h hclosed_H hjump_H
  exact (l2PressureNormOn_add_le G G_next _ _).trans (add_le_add h1 h2)

/-- **Lemma 4.3 (iii)** (`(4.15)`) specialized to a `FrontLayerDecomp` from step `n` to `n + 1`. -/
theorem frontLayerDecomp_step_recursion {G : NestedGrid2D} {Nsteps : ℕ}
    (D : FrontLayerDecomp G Nsteps) (n : Fin Nsteps) (F : TwoPhaseFluid) {Δt κmin : ℝ}
    (hΔt : 0 ≤ Δt) (hκmin : 0 < κmin)
    (Fw Ft : P0Space G.fineN1 G.fineN2)
    {uh uH : RT0Space G.fineN1 G.fineN2}
    (huh_noflow : uh ∈ globalNoFlowSubmodule G)
    (huh_div : ∀ i j, RT0Space.divOp G uh i j = Ft i j)
    (huH_div : ∀ i j, RT0Space.divOp G uH i j = Ft i j)
    (hcfl : UpwindCFLCondition G F Δt uh)
    (hdir : SameUpwindDirection G uh uH)
    {Sw_h Sw_H κh κH : P0Space G.fineN1 G.fineN2}
    (hSw_h : ∀ i j, Sw_h i j ∈ Set.Icc (0 : ℝ) 1)
    (hSw_H : ∀ i j, Sw_H i j ∈ Set.Icc (0 : ℝ) 1)
    (hκh : ∀ i j, κmin ≤ κh i j)
    (hκH : ∀ i j, κmin ≤ κH i j)
    (hsub : D.smoothCells n.succ ⊆ D.smoothCells n.castSucc)
    (hclosed_h : ∀ p ∈ D.smoothCells n.succ, ∀ d : Dir2D,
      cellOutwardFlux uh p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ D.smoothCells n.castSucc)
    (hclosed_H : ∀ p ∈ D.smoothCells n.succ, ∀ d : Dir2D,
      cellOutwardFlux uH p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ D.smoothCells n.castSucc)
    (hjump : ∀ i j, (i, j) ∈ D.smoothCells n.castSucc → ∀ d : Dir2D,
      isBdryEdge G i j d = false → neighborCell G i j d ∈ D.smoothCells n.castSucc →
      Real.sqrt (max (κh i j) (neighborVal κh i j d)) * |Sw_h i j - neighborVal Sw_h i j d| +
        Real.sqrt (max (κH i j) (neighborVal κH i j d)) * |Sw_H i j - neighborVal Sw_H i j d| ≤
        D.ζh) :
    l2PressureNormOn G (D.smoothCells n.succ)
      (upwindUpdateOp G F Δt Fw uh Sw_h - upwindUpdateOp G F Δt Fw uH Sw_H) ≤
    (1 + smoothStabConst G F κmin D.ζh Ft uh * Δt) *
        l2PressureNormOn G (D.smoothCells n.castSucc) (Sw_h - Sw_H) +
      smoothVelConst G F D.ζh * Δt * darcyNormOn G G.fullCells κH (uh - uH) :=
  smooth_transport_step_recursion G F hΔt hκmin D.ζh_nonneg Fw Ft huh_noflow huh_div huH_div
    hcfl hdir hSw_h hSw_H hκh hκH hsub hclosed_h hclosed_H hjump

/-! ### 2. Lemma 4.4: Time-Lagged Fine Velocity Perturbation Bound `(4.22)`–`(4.25)` -/

/-- Mixed-variational Galerkin orthogonality `(4.23)`–`(4.24)` for two zero-capillary fine-grid
Darcy solutions sharing the same source term `Ft`. -/
theorem darcyFormOn_fineZeroCapSolution_eq (G : NestedGrid2D)
    {κ₁ κ₂ Ft : P0Space G.fineN1 G.fineN2}
    {u₁ u₂ : RT0Space G.fineN1 G.fineN2} {p₁ p₂ : P0Space G.fineN1 G.fineN2}
    (hsol₁ : IsFineZeroCapSolution G κ₁ Ft u₁ p₁)
    (hsol₂ : IsFineZeroCapSolution G κ₂ Ft u₂ p₂) :
    darcyFormOn G G.fullCells κ₁ u₁ u₂ = darcyNormSqOn G G.fullCells κ₁ u₁ := by
  rw [isFineZeroCapSolution_iff] at hsol₁ hsol₂
  have heq₁ : darcyFormOn G G.fullCells κ₁ u₁ u₂ = bFormOn G G.fullCells u₂ p₁ :=
    sub_eq_zero.mp (hsol₁.2.2.1 u₂ hsol₂.1)
  have heq₂ : darcyFormOn G G.fullCells κ₁ u₁ u₁ = bFormOn G G.fullCells u₁ p₁ :=
    sub_eq_zero.mp (hsol₁.2.2.1 u₁ hsol₁.1)
  rw [darcyNormSqOn_eq, heq₁, heq₂, hsol₂.2.2.2 p₁, hsol₁.2.2.2 p₁]

/-- Sharp elementwise $L^2(K^h)$ velocity bound $\|u\|_{L^2(K^h)}^2 \le |K^h| \|u\|_{L^\infty}^2$
with exact unit constant from the Simpson–midpoint identity. -/
theorem cellFluxInner_self_le_area_mul_sq_linfVelNorm (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u u ≤ G.cellArea i j * linfVelNorm G u ^ 2 := by
  let a0 := u.xFlux i.castSucc j
  let a1 := u.xFlux i.succ j
  let b0 := u.yFlux i j.castSucc
  let b1 := u.yFlux i j.succ
  let Mx := max (a0 ^ 2) (a1 ^ 2)
  let My := max (b0 ^ 2) (b1 ^ 2)
  have hx : a0 ^ 2 + a1 ^ 2 + 4 * ((a0 + a1) / 2) ^ 2 ≤ 6 * Mx := by
    have ha0 : a0 ^ 2 ≤ Mx := le_max_left _ _
    have ha1 : a1 ^ 2 ≤ Mx := le_max_right _ _
    have hmid : 4 * ((a0 + a1) / 2) ^ 2 ≤ 2 * (a0 ^ 2 + a1 ^ 2) := by
      nlinarith [sq_nonneg (a0 - a1)]
    linarith
  have hy : b0 ^ 2 + b1 ^ 2 + 4 * ((b0 + b1) / 2) ^ 2 ≤ 6 * My := by
    have hb0 : b0 ^ 2 ≤ My := le_max_left _ _
    have hb1 : b1 ^ 2 ≤ My := le_max_right _ _
    have hmid : 4 * ((b0 + b1) / 2) ^ 2 ≤ 2 * (b0 ^ 2 + b1 ^ 2) := by
      nlinarith [sq_nonneg (b0 - b1)]
    linarith
  have hcorner : Mx + My = cellCornerVelNorm u i j ^ 2 := by
    rw [cellCornerVelNorm_def, Real.sq_sqrt (add_nonneg (le_max_of_le_left (sq_nonneg _))
      (le_max_of_le_left (sq_nonneg _)))]
  have hle_linf : cellCornerVelNorm u i j ^ 2 ≤ linfVelNorm G u ^ 2 :=
    pow_le_pow_left₀ (cellCornerVelNorm_nonneg u i j) (cellCornerVelNorm_le_linfVelNorm G u i j) 2
  rw [cellFluxInner_self_eq_simpson]
  have hA_nn : 0 ≤ G.cellArea i j / 6 := div_nonneg (G.cellArea_pos i j).le (by norm_num)
  calc G.cellArea i j / 6 *
        (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
          4 * ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2 +
          u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 +
          4 * ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2)
      ≤ G.cellArea i j / 6 * (6 * Mx + 6 * My) :=
        mul_le_mul_of_nonneg_left (by linarith [hx, hy]) hA_nn
    _ = G.cellArea i j * (Mx + My) := by ring
    _ = G.cellArea i j * cellCornerVelNorm u i j ^ 2 := by rw [hcorner]
    _ ≤ G.cellArea i j * linfVelNorm G u ^ 2 :=
        mul_le_mul_of_nonneg_left hle_linf (G.cellArea_pos i j).le

private lemma abs_cellFluxInner_le_area_mul_sq (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) {u v : RT0Space G.fineN1 G.fineN2} {U : ℝ}
    (hu : linfVelNorm G u ≤ U) (hv : linfVelNorm G v ≤ U) :
    |cellFluxInner G i j u v| ≤ G.cellArea i j * U ^ 2 := by
  have hcs := abs_l2FluxFormOn_le_mul_l2FluxNormOn G {(i, j)} u v
  rw [l2FluxFormOn_def, Finset.sum_singleton] at hcs
  rw [l2FluxNormOn_def, l2FluxNormOn_def, l2FluxNormSqOn_eq, l2FluxNormSqOn_eq,
    l2FluxFormOn_def, l2FluxFormOn_def, Finset.sum_singleton, Finset.sum_singleton] at hcs
  have hu_le : cellFluxInner G i j u u ≤ G.cellArea i j * U ^ 2 :=
    (cellFluxInner_self_le_area_mul_sq_linfVelNorm G i j u).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfVelNorm_nonneg G u) hu 2)
        (G.cellArea_pos i j).le)
  have hv_le : cellFluxInner G i j v v ≤ G.cellArea i j * U ^ 2 :=
    (cellFluxInner_self_le_area_mul_sq_linfVelNorm G i j v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfVelNorm_nonneg G v) hv 2)
        (G.cellArea_pos i j).le)
  have hAU_nn : 0 ≤ G.cellArea i j * U ^ 2 := mul_nonneg (G.cellArea_pos i j).le (sq_nonneg U)
  calc |cellFluxInner G i j u v|
      ≤ Real.sqrt (cellFluxInner G i j u u) * Real.sqrt (cellFluxInner G i j v v) := hcs
    _ ≤ Real.sqrt (G.cellArea i j * U ^ 2) * Real.sqrt (G.cellArea i j * U ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hu_le) (Real.sqrt_le_sqrt hv_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = G.cellArea i j * U ^ 2 := Real.mul_self_sqrt hAU_nn

/-- Weighted squared velocity difference
$\|\kappa_1^{-1/2} u_1 - \kappa_2^{-1/2} u_2\|_{L^2(\Omega)}^2$ in `(4.22)` and `(4.25)`. -/
def weightedVelDiffSq (G : NestedGrid2D) (κ₁ κ₂ : P0Space G.fineN1 G.fineN2)
    (u₁ u₂ : RT0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ p ∈ G.fullCells,
    ((κ₁ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 u₁ u₁ -
      2 * ((Real.sqrt (κ₁ p.1 p.2))⁻¹ * (Real.sqrt (κ₂ p.1 p.2))⁻¹) *
        cellFluxInner G p.1 p.2 u₁ u₂ +
      (κ₂ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 u₂ u₂)

theorem weightedVelDiffSq_def (G : NestedGrid2D) (κ₁ κ₂ : P0Space G.fineN1 G.fineN2)
    (u₁ u₂ : RT0Space G.fineN1 G.fineN2) :
    weightedVelDiffSq G κ₁ κ₂ u₁ u₂ =
      ∑ p ∈ G.fullCells,
        ((κ₁ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 u₁ u₁ -
          2 * ((Real.sqrt (κ₁ p.1 p.2))⁻¹ * (Real.sqrt (κ₂ p.1 p.2))⁻¹) *
            cellFluxInner G p.1 p.2 u₁ u₂ +
          (κ₂ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 u₂ u₂) := by rfl

private lemma weightedVelDiffSq_cell_eq (G : NestedGrid2D)
    {κ₁ κ₂ : P0Space G.fineN1 G.fineN2}
    (hκ₁ : ∀ i j, 0 < κ₁ i j) (hκ₂ : ∀ i j, 0 < κ₂ i j)
    (u₁ u₂ : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (κ₁ i j)⁻¹ * cellFluxInner G i j u₁ u₁ -
        2 * ((Real.sqrt (κ₁ i j))⁻¹ * (Real.sqrt (κ₂ i j))⁻¹) *
          cellFluxInner G i j u₁ u₂ +
        (κ₂ i j)⁻¹ * cellFluxInner G i j u₂ u₂ =
      cellFluxInner G i j
        ((Real.sqrt (κ₁ i j))⁻¹ • u₁ - (Real.sqrt (κ₂ i j))⁻¹ • u₂)
        ((Real.sqrt (κ₁ i j))⁻¹ • u₁ - (Real.sqrt (κ₂ i j))⁻¹ • u₂) := by
  have hk1 : (κ₁ i j)⁻¹ = (Real.sqrt (κ₁ i j))⁻¹ * (Real.sqrt (κ₁ i j))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hκ₁ i j).le]
  have hk2 : (κ₂ i j)⁻¹ = (Real.sqrt (κ₂ i j))⁻¹ * (Real.sqrt (κ₂ i j))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hκ₂ i j).le]
  rw [cellFluxInner_sub_left, cellFluxInner_sub_right, cellFluxInner_sub_right,
    cellFluxInner_smul_left, cellFluxInner_smul_left, cellFluxInner_smul_left,
    cellFluxInner_smul_left, cellFluxInner_smul_right, cellFluxInner_smul_right,
    cellFluxInner_smul_right, cellFluxInner_smul_right, cellFluxInner_symm G i j u₂ u₁,
    hk1, hk2]
  ring

theorem weightedVelDiffSq_nonneg (G : NestedGrid2D)
    {κ₁ κ₂ : P0Space G.fineN1 G.fineN2}
    (hκ₁ : ∀ i j, 0 < κ₁ i j) (hκ₂ : ∀ i j, 0 < κ₂ i j)
    (u₁ u₂ : RT0Space G.fineN1 G.fineN2) :
    0 ≤ weightedVelDiffSq G κ₁ κ₂ u₁ u₂ := by
  rw [weightedVelDiffSq_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [weightedVelDiffSq_cell_eq G hκ₁ hκ₂ u₁ u₂ p.1 p.2]
  exact cellFluxInner_self_nonneg G p.1 p.2 _

/-- Exact algebraic weighted-difference identity `(4.25)` (`main.tex:1507`) for two fine-grid
zero-capillary Darcy velocity solutions. -/
theorem weightedVelDiffSq_eq_sum_invSqrtDiff_sq (G : NestedGrid2D)
    {κi κn Ft : P0Space G.fineN1 G.fineN2}
    (hκi : ∀ i j, 0 ≤ κi i j) (hκn : ∀ i j, 0 ≤ κn i j)
    {uh_i uh_n : RT0Space G.fineN1 G.fineN2} {pw_i pw_n : P0Space G.fineN1 G.fineN2}
    (hsol_i : IsFineZeroCapSolution G κi Ft uh_i pw_i)
    (hsol_n : IsFineZeroCapSolution G κn Ft uh_n pw_n) :
    weightedVelDiffSq G κn κi uh_n uh_i =
      ∑ p ∈ G.fullCells,
        ((Real.sqrt (κn p.1 p.2))⁻¹ - (Real.sqrt (κi p.1 p.2))⁻¹) ^ 2 *
          cellFluxInner G p.1 p.2 uh_n uh_i := by
  have horth_n := darcyFormOn_fineZeroCapSolution_eq G hsol_n hsol_i
  have horth_i := darcyFormOn_fineZeroCapSolution_eq G hsol_i hsol_n
  rw [darcyNormSqOn_eq, darcyFormOn_def, darcyFormOn_def] at horth_n horth_i
  have h1 : (∑ p ∈ G.fullCells, (κn p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_n uh_n) =
      ∑ p ∈ G.fullCells, (κn p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_n uh_i := horth_n.symm
  have h2 : (∑ p ∈ G.fullCells, (κi p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_i uh_i) =
      ∑ p ∈ G.fullCells, (κi p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_n uh_i := by
    rw [← horth_i]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [cellFluxInner_symm]
  rw [weightedVelDiffSq_def]
  have hsplit :
      (∑ p ∈ G.fullCells,
        ((κn p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_n uh_n -
          2 * ((Real.sqrt (κn p.1 p.2))⁻¹ * (Real.sqrt (κi p.1 p.2))⁻¹) *
            cellFluxInner G p.1 p.2 uh_n uh_i +
          (κi p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_i uh_i)) =
      (∑ p ∈ G.fullCells, (κn p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_n uh_n) -
        (∑ p ∈ G.fullCells, 2 * ((Real.sqrt (κn p.1 p.2))⁻¹ * (Real.sqrt (κi p.1 p.2))⁻¹) *
          cellFluxInner G p.1 p.2 uh_n uh_i) +
        (∑ p ∈ G.fullCells, (κi p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 uh_i uh_i) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hkn : (κn p.1 p.2)⁻¹ = (Real.sqrt (κn p.1 p.2))⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (hκn p.1 p.2)]
  have hki : (κi p.1 p.2)⁻¹ = (Real.sqrt (κi p.1 p.2))⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (hκi p.1 p.2)]
  rw [hkn, hki]
  ring

/-- Weighted velocity difference bound `(4.25)` (`main.tex:1508`):
$\|\kappa_n^{-1/2} u_t^{h,n+1} - \kappa_i^{-1/2} u_t^{h,i+1}\|_{L^2(\Omega)} \le
U \|\kappa_i^{-1/2} - \kappa_n^{-1/2}\|_{L^2(\Omega)}$. -/
theorem weightedVelDiffSq_le (G : NestedGrid2D)
    {κi κn Ft : P0Space G.fineN1 G.fineN2}
    (hκi : ∀ i j, 0 < κi i j) (hκn : ∀ i j, 0 < κn i j)
    {uh_i uh_n : RT0Space G.fineN1 G.fineN2} {pw_i pw_n : P0Space G.fineN1 G.fineN2}
    (hsol_i : IsFineZeroCapSolution G κi Ft uh_i pw_i)
    (hsol_n : IsFineZeroCapSolution G κn Ft uh_n pw_n)
    {U : ℝ} (hUi : linfVelNorm G uh_i ≤ U) (hUn : linfVelNorm G uh_n ≤ U) :
    weightedVelDiffSq G κn κi uh_n uh_i ≤
      U ^ 2 * l2PressureFormOn G G.fullCells (invSqrtDiff G κi κn) (invSqrtDiff G κi κn) := by
  rw [weightedVelDiffSq_eq_sum_invSqrtDiff_sq G (fun i j ↦ (hκi i j).le) (fun i j ↦ (hκn i j).le)
    hsol_i hsol_n, l2PressureFormOn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hcs := abs_cellFluxInner_le_area_mul_sq G p.1 p.2 hUn hUi
  have hinner_le : cellFluxInner G p.1 p.2 uh_n uh_i ≤ G.cellArea p.1 p.2 * U ^ 2 :=
    (le_abs_self _).trans hcs
  have hsq_eq : ((Real.sqrt (κn p.1 p.2))⁻¹ - (Real.sqrt (κi p.1 p.2))⁻¹) ^ 2 =
      invSqrtDiff G κi κn p.1 p.2 * invSqrtDiff G κi κn p.1 p.2 := by
    rw [invSqrtDiff_apply]; ring
  calc ((Real.sqrt (κn p.1 p.2))⁻¹ - (Real.sqrt (κi p.1 p.2))⁻¹) ^ 2 *
        cellFluxInner G p.1 p.2 uh_n uh_i
      ≤ ((Real.sqrt (κn p.1 p.2))⁻¹ - (Real.sqrt (κi p.1 p.2))⁻¹) ^ 2 *
          (G.cellArea p.1 p.2 * U ^ 2) :=
        mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)
    _ = U ^ 2 * (G.cellArea p.1 p.2 * invSqrtDiff G κi κn p.1 p.2 *
          invSqrtDiff G κi κn p.1 p.2) := by
        rw [hsq_eq]; ring

private lemma darcyNormOn_sub_le_sqrt_weightedVelDiffSq_add (G : NestedGrid2D)
    {κi κn : P0Space G.fineN1 G.fineN2}
    (hκi : ∀ i j, 0 < κi i j) (hκn : ∀ i j, 0 < κn i j)
    (uh_i uh_n : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G G.fullCells κn (uh_n - uh_i) ≤
      Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i) +
        Real.sqrt (∑ p ∈ G.fullCells,
          ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
            cellFluxInner G p.1 p.2 uh_i uh_i) := by
  let x : Fin G.fineN1 × Fin G.fineN2 → RT0Space G.fineN1 G.fineN2 := fun p ↦
    (Real.sqrt (κn p.1 p.2))⁻¹ • uh_n - (Real.sqrt (κi p.1 p.2))⁻¹ • uh_i
  let y : Fin G.fineN1 × Fin G.fineN2 → RT0Space G.fineN1 G.fineN2 := fun p ↦
    ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) • uh_i
  have hxy : ∀ p : Fin G.fineN1 × Fin G.fineN2,
      x p + y p = (Real.sqrt (κn p.1 p.2))⁻¹ • (uh_n - uh_i) := by
    intro ⟨i, j⟩
    dsimp only [x, y]
    rw [sub_smul, smul_sub]
    abel
  have hsum_x : (∑ p ∈ G.fullCells, cellFluxInner G p.1 p.2 (x p) (x p)) =
      weightedVelDiffSq G κn κi uh_n uh_i := by
    rw [weightedVelDiffSq_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (weightedVelDiffSq_cell_eq G hκn hκi uh_n uh_i p.1 p.2).symm
  have hsum_y : (∑ p ∈ G.fullCells, cellFluxInner G p.1 p.2 (y p) (y p)) =
      ∑ p ∈ G.fullCells,
        ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
          cellFluxInner G p.1 p.2 uh_i uh_i := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [y]
    rw [cellFluxInner_smul_left, cellFluxInner_smul_right]
    ring
  have hsum_xy : (∑ p ∈ G.fullCells, cellFluxInner G p.1 p.2 (x p + y p) (x p + y p)) =
      darcyNormSqOn G G.fullCells κn (uh_n - uh_i) := by
    rw [darcyNormSqOn_eq, darcyFormOn_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hxy p, cellFluxInner_smul_left, cellFluxInner_smul_right, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt (hκn p.1 p.2).le]
  let a : Fin G.fineN1 × Fin G.fineN2 → ℝ := fun p ↦
    Real.sqrt (cellFluxInner G p.1 p.2 (x p) (x p))
  let b : Fin G.fineN1 × Fin G.fineN2 → ℝ := fun p ↦
    Real.sqrt (cellFluxInner G p.1 p.2 (y p) (y p))
  have ha_sq : (∑ p ∈ G.fullCells, a p ^ 2) = weightedVelDiffSq G κn κi uh_n uh_i := by
    rw [← hsum_x]
    exact Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (cellFluxInner_self_nonneg G p.1 p.2 (x p))
  have hb_sq : (∑ p ∈ G.fullCells, b p ^ 2) =
      ∑ p ∈ G.fullCells,
        ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
          cellFluxInner G p.1 p.2 uh_i uh_i := by
    rw [← hsum_y]
    exact Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (cellFluxInner_self_nonneg G p.1 p.2 (y p))
  have hA_nn : 0 ≤ weightedVelDiffSq G κn κi uh_n uh_i :=
    weightedVelDiffSq_nonneg G hκn hκi uh_n uh_i
  have hB_nn : 0 ≤ ∑ p ∈ G.fullCells,
      ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
        cellFluxInner G p.1 p.2 uh_i uh_i :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _) (cellFluxInner_self_nonneg G p.1 p.2 uh_i)
  have hcs_sum : (∑ p ∈ G.fullCells, a p * b p) ≤
      Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i) *
        Real.sqrt (∑ p ∈ G.fullCells,
          ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
            cellFluxInner G p.1 p.2 uh_i uh_i) := by
    have hcs := sum_mul_sq_le_sq_mul_sq_finset G.fullCells a b
    rw [ha_sq, hb_sq] at hcs
    have hsum_nn : 0 ≤ ∑ p ∈ G.fullCells, a p * b p :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc ∑ p ∈ G.fullCells, a p * b p
        = Real.sqrt ((∑ p ∈ G.fullCells, a p * b p) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i *
            ∑ p ∈ G.fullCells,
              ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
                cellFluxInner G p.1 p.2 uh_i uh_i) := Real.sqrt_le_sqrt hcs
      _ = _ := Real.sqrt_mul hA_nn _
  have hcell_cs : ∀ p ∈ G.fullCells,
      cellFluxInner G p.1 p.2 (x p + y p) (x p + y p) ≤ a p ^ 2 + 2 * (a p * b p) + b p ^ 2 := by
    intro p _
    have hcs1 := abs_l2FluxFormOn_le_mul_l2FluxNormOn G {p} (x p) (y p)
    rw [l2FluxFormOn_def, Finset.sum_singleton, l2FluxNormOn_def, l2FluxNormOn_def,
      l2FluxNormSqOn_eq, l2FluxNormSqOn_eq, l2FluxFormOn_def, l2FluxFormOn_def,
      Finset.sum_singleton, Finset.sum_singleton] at hcs1
    have hle : cellFluxInner G p.1 p.2 (x p) (y p) ≤ a p * b p := (le_abs_self _).trans hcs1
    have ha2 : a p ^ 2 = cellFluxInner G p.1 p.2 (x p) (x p) :=
      Real.sq_sqrt (cellFluxInner_self_nonneg G p.1 p.2 (x p))
    have hb2 : b p ^ 2 = cellFluxInner G p.1 p.2 (y p) (y p) :=
      Real.sq_sqrt (cellFluxInner_self_nonneg G p.1 p.2 (y p))
    rw [cellFluxInner_add_left, cellFluxInner_add_right, cellFluxInner_add_right,
      cellFluxInner_symm G p.1 p.2 (y p) (x p), ha2, hb2]
    linarith
  have hsq_exp :
      (Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i) +
        Real.sqrt (∑ p ∈ G.fullCells,
          ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
            cellFluxInner G p.1 p.2 uh_i uh_i)) ^ 2 =
      weightedVelDiffSq G κn κi uh_n uh_i +
        2 * (Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i) *
          Real.sqrt (∑ p ∈ G.fullCells,
            ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
              cellFluxInner G p.1 p.2 uh_i uh_i)) +
        ∑ p ∈ G.fullCells,
          ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
            cellFluxInner G p.1 p.2 uh_i uh_i := by
    rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn, mul_assoc]
  have htot_sq : darcyNormSqOn G G.fullCells κn (uh_n - uh_i) ≤
      (Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i) +
        Real.sqrt (∑ p ∈ G.fullCells,
          ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
            cellFluxInner G p.1 p.2 uh_i uh_i)) ^ 2 := by
    rw [← hsum_xy, hsq_exp]
    calc (∑ p ∈ G.fullCells, cellFluxInner G p.1 p.2 (x p + y p) (x p + y p))
        ≤ ∑ p ∈ G.fullCells, (a p ^ 2 + 2 * (a p * b p) + b p ^ 2) :=
          Finset.sum_le_sum hcell_cs
      _ = (∑ p ∈ G.fullCells, a p ^ 2) + 2 * (∑ p ∈ G.fullCells, a p * b p) +
            (∑ p ∈ G.fullCells, b p ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
          rw [ha_sq, hb_sq]
          linarith [hcs_sum]
  rw [darcyNormOn_def]
  calc Real.sqrt (darcyNormSqOn G G.fullCells κn (uh_n - uh_i))
      ≤ Real.sqrt ((Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i) +
          Real.sqrt (∑ p ∈ G.fullCells,
            ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
              cellFluxInner G p.1 p.2 uh_i uh_i)) ^ 2) := Real.sqrt_le_sqrt htot_sq
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Lemma 4.4** (`main.tex:1466–1513`): time-lagged fine-grid Darcy velocity perturbation bound
$\|\mathbf{u}_t^{h,n+1} - \mathbf{u}_t^{h,i+1}\|_{a_n} \le
2 U \|\kappa_i^{-1/2} - \kappa_n^{-1/2}\|_{L^2(\Omega)}$. -/
theorem time_lagged_fine_vel_bound (G : NestedGrid2D)
    {κi κn Ft : P0Space G.fineN1 G.fineN2}
    (hκi : ∀ i j, 0 < κi i j) (hκn : ∀ i j, 0 < κn i j)
    {uh_i uh_n : RT0Space G.fineN1 G.fineN2} {pw_i pw_n : P0Space G.fineN1 G.fineN2}
    (hsol_i : IsFineZeroCapSolution G κi Ft uh_i pw_i)
    (hsol_n : IsFineZeroCapSolution G κn Ft uh_n pw_n)
    {U : ℝ} (hUi : linfVelNorm G uh_i ≤ U) (hUn : linfVelNorm G uh_n ≤ U) :
    darcyNormOn G G.fullCells κn (uh_n - uh_i) ≤
      2 * U * l2PressureNormOn G G.fullCells (invSqrtDiff G κi κn) := by
  have hU : 0 ≤ U := (linfVelNorm_nonneg G uh_i).trans hUi
  have htri := darcyNormOn_sub_le_sqrt_weightedVelDiffSq_add G hκi hκn uh_i uh_n
  have hw := weightedVelDiffSq_le G hκi hκn hsol_i hsol_n hUi hUn
  have hterm1 : Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i) ≤
      U * l2PressureNormOn G G.fullCells (invSqrtDiff G κi κn) := by
    calc Real.sqrt (weightedVelDiffSq G κn κi uh_n uh_i)
        ≤ Real.sqrt (U ^ 2 * l2PressureFormOn G G.fullCells
            (invSqrtDiff G κi κn) (invSqrtDiff G κi κn)) := Real.sqrt_le_sqrt hw
      _ = Real.sqrt (U ^ 2) *
            Real.sqrt (l2PressureFormOn G G.fullCells
              (invSqrtDiff G κi κn) (invSqrtDiff G κi κn)) := Real.sqrt_mul (sq_nonneg U) _
      _ = U * l2PressureNormOn G G.fullCells (invSqrtDiff G κi κn) := by
          rw [Real.sqrt_sq hU, ← l2PressureNormOn_def]
  have hsum2_le :
      (∑ p ∈ G.fullCells,
        ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
          cellFluxInner G p.1 p.2 uh_i uh_i) ≤
      U ^ 2 * l2PressureFormOn G G.fullCells (invSqrtDiff G κi κn) (invSqrtDiff G κi κn) := by
    rw [l2PressureFormOn_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hui_le : cellFluxInner G p.1 p.2 uh_i uh_i ≤ G.cellArea p.1 p.2 * U ^ 2 :=
      (cellFluxInner_self_le_area_mul_sq_linfVelNorm G p.1 p.2 uh_i).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfVelNorm_nonneg G uh_i) hUi 2)
          (G.cellArea_pos p.1 p.2).le)
    have hsq_eq : ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 =
        invSqrtDiff G κi κn p.1 p.2 * invSqrtDiff G κi κn p.1 p.2 := by
      rw [invSqrtDiff_apply]; ring
    calc ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
          cellFluxInner G p.1 p.2 uh_i uh_i
        ≤ ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
            (G.cellArea p.1 p.2 * U ^ 2) :=
          mul_le_mul_of_nonneg_left hui_le (sq_nonneg _)
      _ = U ^ 2 * (G.cellArea p.1 p.2 * invSqrtDiff G κi κn p.1 p.2 *
            invSqrtDiff G κi κn p.1 p.2) := by
          rw [hsq_eq]; ring
  have hterm2 :
      Real.sqrt (∑ p ∈ G.fullCells,
        ((Real.sqrt (κi p.1 p.2))⁻¹ - (Real.sqrt (κn p.1 p.2))⁻¹) ^ 2 *
          cellFluxInner G p.1 p.2 uh_i uh_i) ≤
      U * l2PressureNormOn G G.fullCells (invSqrtDiff G κi κn) := by
    calc Real.sqrt (∑ p ∈ G.fullCells, _)
        ≤ Real.sqrt (U ^ 2 * l2PressureFormOn G G.fullCells
            (invSqrtDiff G κi κn) (invSqrtDiff G κi κn)) := Real.sqrt_le_sqrt hsum2_le
      _ = Real.sqrt (U ^ 2) *
            Real.sqrt (l2PressureFormOn G G.fullCells
              (invSqrtDiff G κi κn) (invSqrtDiff G κi κn)) := Real.sqrt_mul (sq_nonneg U) _
      _ = U * l2PressureNormOn G G.fullCells (invSqrtDiff G κi κn) := by
          rw [Real.sqrt_sq hU, ← l2PressureNormOn_def]
  linarith

/-- **Lemma 4.4** (`main.tex:1466–1513`) with explicit inverse-square-root difference function. -/
theorem time_lagged_fine_vel_bound_apply (G : NestedGrid2D)
    {κi κn Ft : P0Space G.fineN1 G.fineN2}
    (hκi : ∀ i j, 0 < κi i j) (hκn : ∀ i j, 0 < κn i j)
    {uh_i uh_n : RT0Space G.fineN1 G.fineN2} {pw_i pw_n : P0Space G.fineN1 G.fineN2}
    (hsol_i : IsFineZeroCapSolution G κi Ft uh_i pw_i)
    (hsol_n : IsFineZeroCapSolution G κn Ft uh_n pw_n)
    {U : ℝ} (hUi : linfVelNorm G uh_i ≤ U) (hUn : linfVelNorm G uh_n ≤ U) :
    darcyNormOn G G.fullCells κn (uh_n - uh_i) ≤
      2 * U * l2PressureNormOn G G.fullCells
        (fun i j ↦ (Real.sqrt (κi i j))⁻¹ - (Real.sqrt (κn i j))⁻¹) := by
  simpa only [← invSqrtDiff_def] using
    time_lagged_fine_vel_bound G hκi hκn hsol_i hsol_n hUi hUn

end Papers.arxiv_2607_15063
