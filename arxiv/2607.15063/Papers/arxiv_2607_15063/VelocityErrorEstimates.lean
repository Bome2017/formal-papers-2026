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

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.OversampledConvergence
public import Papers.arxiv_2607_15063.PostprocessingMatrix
public import Papers.arxiv_2607_15063.VelocityPerturbation

/-!
# Selective Postprocessing and Multiscale Velocity Error Estimates

This module formalizes the selective coarse-block postprocessing Darcy error estimates
`(4.28)`–`(4.29)`, the repaired mobility-coupled multiscale velocity estimate (Lemma 4.5),
and the repaired adaptive multiscale velocity estimate (Theorem 4.2) under standard Lean axioms.

## Main declarations

* `markedCoarseSet_const_phase_eq`, `darcyNormOn_selectivePostprocessVel_sub_le`,
  `darcyNormOn_selectivePostprocessVel_sub_le_l2`, `darcyNormOn_auxMixed_sub_enriched_le`,
  `darcyNormOn_auxMixed_sub_enriched_le_l2`: selective postprocessing `(4.28)`–`(4.29)`.
* `abs_darcyFormOn_effPerm_sub_le`, `repaired_lemma45`, `repaired_lemma45_l2`:
  effective-permeability Darcy-form perturbation and repaired Lemma 4.5.
* `mobRatioScale`, `thm42AdaptiveConst`, `thm42CoarseConst`, `thm42SatConst`,
  `darcyNormOn_effPerm_le_mobRatioScale`, `adaptiveIndicator_effPerm_le`,
  `repaired_theorem42`, `repaired_theorem42_l2`, `repaired_theorem42_of_tol`:
  mobility-ratio norm equivalence, adaptive indicator bound, and repaired Theorem 4.2.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 4.3:
  selective postprocessing estimates `(4.28)`–`(4.29)`, Lemma 4.5, and Theorem 4.2.
-/

public section

noncomputable section

open FiniteElement.MixedCEM

namespace Papers.arxiv_2607_15063

private lemma darcyNormOn_neg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T κ (-u) = darcyNormOn G T κ u := by
  rw [darcyNormOn_def, darcyNormOn_def, darcyNormSqOn_eq, darcyNormSqOn_eq,
    darcyFormOn_neg_left, darcyFormOn_neg_right, neg_neg]

private lemma darcyNormOn_sub_comm (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T κ (u - v) = darcyNormOn G T κ (v - u) := by
  rw [← neg_sub v u, darcyNormOn_neg]

private lemma eq_zero_of_sFormOn_fullCells_eq_zero {G : NestedGrid2D}
    {w q : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j)
    (hz : sFormOn G w G.fullCells q q = 0) : q = 0 := by
  have hnn : ∀ c ∈ G.fullCells, 0 ≤ G.cellArea c.1 c.2 * w c.1 c.2 * q c.1 c.2 * q c.1 c.2 :=
    fun c _ ↦ by
      rw [mul_assoc (G.cellArea c.1 c.2 * w c.1 c.2), ← sq]
      exact mul_nonneg (mul_nonneg (G.cellArea_pos c.1 c.2).le (hw c.1 c.2).le) (sq_nonneg _)
  rw [sFormOn_def, Finset.sum_eq_zero_iff_of_nonneg hnn] at hz
  funext i j
  have h0 := hz (i, j) (by rw [G.fullCells_eq_univ]; exact Finset.mem_univ _)
  have hpos := mul_pos (G.cellArea_pos i j) (hw i j)
  exact (pow_eq_zero_iff two_ne_zero).1 (by nlinarith : q i j ^ 2 = 0)

private lemma darcyFormOn_sum_left_aux {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2)
    (s : Finset ι) (f : ι → RT0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ (∑ k ∈ s, f k) v = ∑ k ∈ s, darcyFormOn G T κ (f k) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [darcyFormOn_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, darcyFormOn_add_left, ih, Finset.sum_insert ha]

private lemma darcyNormSqOn_sum_coarsePatchBubble {G : NestedGrid2D}
    (κ : P0Space G.fineN1 G.fineN2) (M : Finset (Fin G.coarseN1 × Fin G.coarseN2))
    (f : Fin G.coarseN1 × Fin G.coarseN2 → RT0Space G.fineN1 G.fineN2)
    (hf : ∀ K ∈ M, f K ∈ patchBubbleSubmodule G (G.coarseRect K.1 K.2)) :
    darcyNormSqOn G G.fullCells κ (∑ K ∈ M, f K) =
      ∑ K ∈ M, darcyNormSqOn G (G.coarseRect K.1 K.2).cells κ (f K) := by
  rw [darcyNormSqOn_eq, darcyFormOn_sum_left_aux]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [darcyFormOn_symm, darcyFormOn_sum_left_aux, Finset.sum_eq_single K]
  · rw [darcyNormSqOn_eq, darcyFormOn_eq_of_mem_patchBubble_left
      (by rw [G.fullCells_eq_univ]; exact Finset.subset_univ _) κ (hf K hK) (f K)]
  · intro C hC hne; rw [darcyFormOn_def]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p ∈ (G.coarseRect C.1 C.2).cells
    · rw [cellFluxInner_eq_zero_of_not_mem_patchBubble_right (f C) (hf K hK)
        (Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hne) hp), mul_zero]
    · rw [cellFluxInner_eq_zero_of_not_mem_patchBubble_left (hf C hC) (f K) hp, mul_zero]
  · exact fun hnot ↦ absurd hK hnot

private lemma fineZeroCap_eq_mixedDarcyVel {G : NestedGrid2D} {κ Ft : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) {uh : RT0Space G.fineN1 G.fineN2} {ph : P0Space G.fineN1 G.fineN2}
    (hfine : IsFineZeroCapSolution G κ Ft uh ph) : uh = mixedDarcyVel G G.fullRect κ Ft := by
  rw [isFineZeroCapSolution_iff] at hfine
  exact (eq_mixedDarcy_of_equations hκ Ft (mem_globalNoFlowSubmodule_iff_patchBubble.1 hfine.1)
    (by rw [mem_zeroMeanSubmodule_iff, rectPressureSubmodule_fullRect]
        exact ⟨Submodule.mem_top, hfine.2.1⟩)
    (fun v hv ↦ by
      rw [G.fullRect_cells]; exact hfine.2.2.1 v (mem_globalNoFlowSubmodule_iff_patchBubble.2 hv))
    (fun q _ ↦ by rw [G.fullRect_cells]; exact hfine.2.2.2 q)).1

/-! ### 1. Selective Postprocessing Error `(4.28)`–`(4.29)` -/

/-- Under a common upwind direction across both phases, a coarse block `K` is marked for selective
postprocessing if and only if `localResidualField` is nonzero on some fine cell in `K`. -/
theorem markedCoarseSet_const_phase_eq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uDir : RT0Space G.fineN1 G.fineN2) (Sw Ft : P0Space G.fineN1 G.fineN2)
    (uHat : RT0Space G.fineN1 G.fineN2) (K : Fin G.coarseN1 × Fin G.coarseN2) :
    K ∈ markedCoarseSet G F (fun _ ↦ uDir) Sw Ft uHat ↔
      ∃ p ∈ (G.coarseRect K.1 K.2).cells, localResidualField G uHat Ft p.1 p.2 ≠ 0 := by
  rw [mem_markedCoarseSet_iff]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [fineResidual_const_phase_eq, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.cellArea_pos p.1 p.2).ne', h⟩⟩

/-- **Selective postprocessing Darcy error estimate** (`(4.28)` repaired): for any multiscale
velocity `ums ∈ divOrthSubmodule` satisfying auxiliary-space conservation,
$\|\mathbf{u}_{t,p} - \mathbf{u}_{\mathrm{ms}}\|_a \le
\frac{H}{\sqrt{2\Lambda}} \|\kappa^{-1/2} F_t\|_{L^2(\Omega)}$. -/
theorem darcyNormOn_selectivePostprocessVel_sub_le (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uDir : RT0Space G.fineN1 G.fineN2) (Sw Ft : P0Space G.fineN1 G.fineN2)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {ums : RT0Space G.fineN1 G.fineN2}
    (hums_div : ums ∈ divOrthSubmodule G κ (auxWeight G κ) Jcount)
    (hums_bal : ∀ r ∈ auxPressureSubmodule G κ (auxWeight G κ) Jcount,
      bFormOn G G.fullCells ums r = l2PressureFormOn G G.fullCells Ft r) :
    darcyNormOn G G.fullCells κ
        (selectivePostprocessVel G F (fun _ ↦ uDir) Sw Ft κ ums - ums) ≤
      G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount) *
        κInvL2Norm G κ Ft := by
  let w := auxWeight G κ; let Λ := spectralGap G κ w Jcount
  let M := markedCoarseSet G F (fun _ ↦ uDir) Sw Ft ums
  let q : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * localResidualField G ums Ft i j
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ; have hΛ : 0 < Λ := spectralGap_pos hκ hw hJ
  have hsForm_q : ∀ T r, sFormOn G w T q r = l2PressureFormOn G T (localResidualField G ums Ft) r :=
    fun T r ↦ by
      rw [sFormOn_def, l2PressureFormOn_def]
      exact Finset.sum_congr rfl fun c _ ↦ by dsimp only [q]; field_simp [(hw c.1 c.2).ne']
  have hq_orth : ∀ r ∈ auxPressureSubmodule G κ w Jcount, sFormOn G w G.fullCells q r = 0 := by
    intro r hr; rw [hsForm_q, show l2PressureFormOn G G.fullCells (localResidualField G ums Ft) r =
        l2PressureFormOn G G.fullCells Ft r - bFormOn G G.fullCells ums r by
      rw [l2PressureFormOn_def, l2PressureFormOn_def, bFormOn_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [localResidualField_apply]; ring,
      hums_bal r hr, sub_self]
  have hq_sProj : sProj G κ w Jcount q = 0 := by
    have h0 := sFormOn_sub_sProj_eq_zero hκ hw q (sProj_mem_auxPressure G κ w Jcount q)
    rw [sFormOn_sub_left, hq_orth _ (sProj_mem_auxPressure G κ w Jcount q), zero_sub,
      neg_eq_zero] at h0
    exact eq_zero_of_sFormOn_fullCells_eq_zero hw h0
  have hcorr_sq : ∀ K : Fin G.coarseN1 × Fin G.coarseN2,
      darcyNormSqOn G (G.coarseRect K.1 K.2).cells κ (localPostprocessCorr G κ ums Ft K.1 K.2) ≤
        Λ⁻¹ * sFormOn G w (G.coarseRect K.1 K.2).cells q q := fun K ↦ by
    have hle_n : darcyNormOn G (G.coarseRect K.1 K.2).cells κ
        (localPostprocessCorr G κ ums Ft K.1 K.2) ≤
        darcyNormOn G (G.coarseRect K.1 K.2).cells κ (localSpectralLift G K.1 K.2 κ w Jcount q) :=
      localPostprocessCorr_def G κ ums Ft K.1 K.2 ▸ darcyNormOn_mixedDarcyVel_le_of_bFormOn_eq hκ _
        (localSpectralLift_mem_patchBubble G K.1 K.2 κ w Jcount q) fun r _ ↦ by
          rw [bFormOn_localSpectralLift_of_sProj_eq_zero K.1 K.2 hκ hw hJ hq_sProj r, hsForm_q]
    have hle_sq : darcyNormSqOn G (G.coarseRect K.1 K.2).cells κ
          (localPostprocessCorr G κ ums Ft K.1 K.2) ≤
        darcyNormSqOn G (G.coarseRect K.1 K.2).cells κ (localSpectralLift G K.1 K.2 κ w Jcount q) :=
      by rw [darcyNormSqOn_eq, darcyNormSqOn_eq, ← sq_darcyNormOn G _ hκ, ← sq_darcyNormOn G _ hκ]
         exact pow_le_pow_left₀ (darcyNormOn_nonneg _ _ _ _) hle_n 2
    exact hle_sq.trans (darcyNormSqOn_localSpectralLift_le K.1 K.2 hκ hw hJ hΛ
      (fun m hm ↦ spectralGap_le_localEigenval κ w Jcount K.1 K.2 hm) hq_sProj)
  have hsum_sq : darcyNormSqOn G G.fullCells κ
      (selectivePostprocessVel G F (fun _ ↦ uDir) Sw Ft κ ums - ums) ≤
      Λ⁻¹ * sFormOn G w G.fullCells q q := by
    rw [selectivePostprocessVel_def, add_sub_cancel_left, darcyNormSqOn_sum_coarsePatchBubble κ M _
      (fun K _ ↦ localPostprocessCorr_mem_patchBubble G κ ums Ft K.1 K.2)]
    exact (Finset.sum_le_sum fun K _ ↦ hcorr_sq K).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M) fun K _ _ ↦
        mul_nonneg (inv_nonneg.mpr hΛ.le)
          (sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) _ q)).trans_eq
        (by rw [← Finset.mul_sum, sFormOn_fullCells_eq_sum_coarseRect]))
  let Fw : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * Ft i j
  let d : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G ums i j
  have hs_q_le : sFormOn G w G.fullCells q q ≤ sFormOn G w G.fullCells Fw Fw := by
    have hpyth : sFormOn G w G.fullCells Fw Fw =
        sFormOn G w G.fullCells d d + sFormOn G w G.fullCells q q := by
      rw [show Fw = d + q by funext i j; simp only [Fw, d, q, Pi.add_apply,
            localResidualField_apply]; ring,
        sFormOn_add_left, sFormOn_add_right, sFormOn_add_right, sFormOn_symm G w G.fullCells d q,
        hq_orth d ((mem_divOrthSubmodule_iff_inv_mul_divOp_mem hκ hw).1 hums_div).2]; ring
    linarith [sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) G.fullCells d]
  have hs_Fw_le : sFormOn G w G.fullCells Fw Fw ≤
      (G.coarseMeshSize ^ 2 / 2) * κInvL2Norm G κ Ft ^ 2 := by
    rw [sFormOn_def, sq_κInvL2Norm G (fun i j ↦ (hκ i j).le) Ft, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hH2 := sq_pos_of_pos G.coarseMeshSize_pos
    have hinv_le : (w c.1 c.2)⁻¹ ≤ G.coarseMeshSize ^ 2 / 2 * (κ c.1 c.2)⁻¹ :=
      (inv_anti₀ (mul_pos (div_pos zero_lt_two hH2) (hκ c.1 c.2))
        (two_div_coarseMeshSize_sq_mul_le_auxWeight G (hκ c.1 c.2).le)).trans_eq
        (by field_simp [hH2.ne', (hκ c.1 c.2).ne'])
    rw [show G.cellArea c.1 c.2 * w c.1 c.2 * Fw c.1 c.2 * Fw c.1 c.2 =
        G.cellArea c.1 c.2 * (Ft c.1 c.2) ^ 2 * (w c.1 c.2)⁻¹ by
      dsimp only [Fw]; field_simp [(hw c.1 c.2).ne']]
    exact (mul_le_mul_of_nonneg_left hinv_le
      (mul_nonneg (G.cellArea_pos c.1 c.2).le (sq_nonneg _))).trans_eq (by ring)
  refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _))
    (κInvL2Norm_nonneg G κ Ft))
  rw [sq_darcyNormOn G G.fullCells hκ, ← darcyNormSqOn_eq]
  refine (hsum_sq.trans (mul_le_mul_of_nonneg_left (hs_q_le.trans hs_Fw_le)
    (inv_nonneg.mpr hΛ.le))).trans_eq ?_
  change _ = (G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ Ft) ^ 2
  rw [mul_pow, div_pow, Real.sq_sqrt (mul_pos zero_lt_two hΛ).le]; field_simp [hΛ.ne']

/-- $L^2(\Omega)$-source form of `(4.28)` for `0 < κmin ≤ κ`. -/
theorem darcyNormOn_selectivePostprocessVel_sub_le_l2 (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uDir : RT0Space G.fineN1 G.fineN2) (Sw Ft : P0Space G.fineN1 G.fineN2)
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {ums : RT0Space G.fineN1 G.fineN2}
    (hums_div : ums ∈ divOrthSubmodule G κ (auxWeight G κ) Jcount)
    (hums_bal : ∀ r ∈ auxPressureSubmodule G κ (auxWeight G κ) Jcount,
      bFormOn G G.fullCells ums r = l2PressureFormOn G G.fullCells Ft r) :
    darcyNormOn G G.fullCells κ
        (selectivePostprocessVel G F (fun _ ↦ uDir) Sw Ft κ ums - ums) ≤
      G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft := by
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  exact (darcyNormOn_selectivePostprocessVel_sub_le G F uDir Sw Ft hκ hJ hums_div hums_bal).trans
    ((mul_le_mul_of_nonneg_left (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos hκmin Ft)
      (div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _))).trans_eq (by ring))

section AuxMixedEnriched

variable {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : TwoPhaseFluid)
  (uDir : RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
  {κ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
  (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (hκmax_pos : 0 < κmax)
  (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
  {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
  (hinf : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
      (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
        (spectralGap G κ (auxWeight G κ) Jcount) / (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2)
  (hloc : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
      oversamplingLocScale G κmin κmax (spectralGap G κ (auxWeight G κ) Jcount) ≤
    G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount))
  {Ft : P0Space G.fineN1 G.fineN2} (hFt : rectIntegral G G.fullRect Ft = 0)
  {uh : RT0Space G.fineN1 G.fineN2} {ph : P0Space G.fineN1 G.fineN2}
  (hfine : IsFineZeroCapSolution G κ Ft uh ph)
  {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
  (hsol : IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount)
    κ (auxWeight G κ) Jcount Ft ums pms)

include hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf hloc hFt hfine hsol

private lemma darcyNormOn_fine_sub_selectivePostprocessVel_le :
    darcyNormOn G G.fullCells κ
        (uh - selectivePostprocessVel G F (fun _ ↦ uDir) Sw Ft κ ums) ≤
      (1 + (Real.sqrt 2)⁻¹) *
        (G.coarseMeshSize / Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount)) *
        κInvL2Norm G κ Ft := by
  let w := auxWeight G κ; let Λ := spectralGap G κ w Jcount
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hΛ : 0 < Λ := spectralGap_pos hκ hw hJ
  have hsol_u := hsol; rw [isMixedCemGalerkinSol_iff] at hsol_u
  let utp := selectivePostprocessVel G F (fun _ ↦ uDir) Sw Ft κ ums
  have htri : darcyNormOn G G.fullCells κ (uh - utp) ≤
      darcyNormOn G G.fullCells κ (uh - ums) + darcyNormOn G G.fullCells κ (utp - ums) := by
    rw [show uh - utp = (uh - ums) + -(utp - ums) by abel]
    exact (darcyNormOn_add_le G G.fullCells hκ _ _).trans_eq (by rw [darcyNormOn_neg])
  have hcem : darcyNormOn G G.fullCells κ (uh - ums) ≤
      G.coarseMeshSize / Real.sqrt Λ * κInvL2Norm G κ Ft := by
    rw [fineZeroCap_eq_mixedDarcyVel hκ hfine]
    exact darcyNormOn_sub_oversampledCem_le hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf hloc hFt hsol
  have hpost : darcyNormOn G G.fullCells κ (utp - ums) ≤
      G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ Ft :=
    darcyNormOn_selectivePostprocessVel_sub_le G F uDir Sw Ft hκ hJ
      (oversampledCemSubmodule_le_divOrthSubmodule ℓ hκ hw hJ hsol_u.1) hsol_u.2.2.2.2
  refine htri.trans ((add_le_add hcem hpost).trans_eq ?_)
  change _ = (1 + (Real.sqrt 2)⁻¹) * (G.coarseMeshSize / Real.sqrt Λ) * κInvL2Norm G κ Ft
  rw [Real.sqrt_mul zero_le_two Λ]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hΛ).ne']

variable {A : Finset (Fin G.coarseN1 × Fin G.coarseN2)}
  (hmark : markedCoarseSet G F (fun _ ↦ uDir) Sw Ft ums ⊆ A)
  {utH : RT0Space G.fineN1 G.fineN2} {pwH : P0Space G.fineN1 G.fineN2}
  (henr : IsEnrichedMultiscaleSolution G
    (enrichedVelSubmodule G (oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount) A)
    κ Ft utH pwH)

include hmark henr

/-- **Auxiliary-permeability enriched multiscale Darcy error** (`(4.29)` repaired):
$\|\mathbf{u}_h - \tilde{\mathbf{u}}_t^H\|_a \le
(1 + 2^{-1/2})(H / \sqrt{\Lambda}) \|\kappa^{-1/2} F_t\|_{L^2(\Omega)}$. -/
theorem darcyNormOn_auxMixed_sub_enriched_le :
    darcyNormOn G G.fullCells κ (uh - utH) ≤
      (1 + (Real.sqrt 2)⁻¹) *
        (G.coarseMeshSize / Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount)) *
        κInvL2Norm G κ Ft := by
  let w := auxWeight G κ
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hVms_nf := (oversampledCemSubmodule_le_divOrthSubmodule ℓ hκ (auxWeight_pos G hκ) hJ).trans
    (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount)
  have hsol_u := hsol; rw [isMixedCemGalerkinSol_iff] at hsol_u
  exact (darcyNormOn_fine_sub_enriched_le (enrichedVelSubmodule_le_globalNoFlow hVms_nf A) hκ
    hfine henr
    (selectivePostprocessVel_mem_enrichedVelSubmodule F (fun _ ↦ uDir) Sw Ft κ hsol_u.1 hmark)
    (bFormOn_selectivePostprocessVel_eq F uDir Sw Ft hκ fun I J ↦
      hsol_u.2.2.2.2 _ (coarseIndicator_mem_auxPressureSubmodule G I J κ w (hJ I J)))).trans
    (darcyNormOn_fine_sub_selectivePostprocessVel_le hℓ F uDir Sw hκmin_pos hκmin hκmax_pos hκmax
      hJ hinf hloc hFt hfine hsol)

/-- $L^2(\Omega)$-source form of `(4.29)` with explicit $\kappa_{\min}^{-1/2}$ scaling. -/
theorem darcyNormOn_auxMixed_sub_enriched_le_l2 :
    darcyNormOn G G.fullCells κ (uh - utH) ≤
      (1 + (Real.sqrt 2)⁻¹) *
        (G.coarseMeshSize / Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount)) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft :=
  (darcyNormOn_auxMixed_sub_enriched_le hℓ F uDir Sw hκmin_pos hκmin hκmax_pos hκmax hJ hinf hloc
    hFt hfine hsol hmark henr).trans
    ((mul_le_mul_of_nonneg_left (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos hκmin Ft)
      (mul_nonneg (by positivity)
        (div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _)))).trans_eq
      (by ring))

end AuxMixedEnriched

/-! ### 2. Effective-Permeability Perturbation, Mobility Scaling, and Adaptive Indicator -/

/-- Effective-permeability Darcy-form perturbation bound:
$|a_{\kappa(S_1)}(u_1, v) - a_{\kappa(S_2)}(u_1, v)| \le
(L_{\lambda_t} / \lambda_{\min}) \|u_1\|_{L^\infty}
\|\kappa(S_2)^{-1/2} (S_1 - S_2)\|_{L^2} \|v\|_{a_{\kappa(S_2)}}$. -/
theorem abs_darcyFormOn_effPerm_sub_le (G : NestedGrid2D) (F : TwoPhaseFluid)
    {K S₁ S₂ : P0Space G.fineN1 G.fineN2} (hK : ∀ i j, 0 < K i j)
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1) (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    (u₁ v : RT0Space G.fineN1 G.fineN2) :
    |darcyFormOn G G.fullCells (effPerm G F K S₁) u₁ v -
        darcyFormOn G G.fullCells (effPerm G F K S₂) u₁ v| ≤
      (F.lipTotalMob / F.mobMin) * linfVelNorm G u₁ *
        κInvL2Norm G (effPerm G F K S₂) (S₁ - S₂) *
        darcyNormOn G G.fullCells (effPerm G F K S₂) v := by
  let κ₁ := effPerm G F K S₁; let κ₂ := effPerm G F K S₂
  have hκ₂ : ∀ i j, 0 < κ₂ i j := effPerm_pos F hK S₂
  let a : Fin G.fineN1 × Fin G.fineN2 → ℝ := fun p ↦
    Real.sqrt (G.cellArea p.1 p.2 * (κ₂ p.1 p.2)⁻¹ * ((S₁ - S₂) p.1 p.2) ^ 2)
  let b : Fin G.fineN1 × Fin G.fineN2 → ℝ := fun p ↦
    Real.sqrt ((κ₂ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 v v)
  have hcell : ∀ p ∈ G.fullCells,
      |((κ₁ p.1 p.2)⁻¹ - (κ₂ p.1 p.2)⁻¹) * cellFluxInner G p.1 p.2 u₁ v| ≤
        (F.lipTotalMob / F.mobMin) * linfVelNorm G u₁ * (a p * b p) := by
    intro ⟨i, j⟩ _; have hκ2ij := hκ₂ i j
    have hinv_abs : |(κ₁ i j)⁻¹ - (κ₂ i j)⁻¹| ≤
        (F.lipTotalMob / F.mobMin) * |(S₁ - S₂) i j| * (κ₂ i j)⁻¹ := by
      rw [show (κ₁ i j)⁻¹ - (κ₂ i j)⁻¹ =
          ((F.totalMob (S₂ i j) - F.totalMob (S₁ i j)) / F.totalMob (S₁ i j)) * (κ₂ i j)⁻¹ by
        simp only [κ₁, κ₂, effPerm_apply]
        field_simp [(F.totalMob_pos _).ne', (F.totalMob_pos _).ne', (hK i j).ne'],
        abs_mul, abs_of_pos (inv_pos.mpr hκ2ij)]
      have hrel := F.abs_totalMob_rel_sub_le (hS₂ i j) (hS₁ i j); rw [abs_sub_comm] at hrel
      exact mul_le_mul_of_nonneg_right hrel (inv_nonneg.mpr hκ2ij.le)
    have hcs_cell : |cellFluxInner G i j u₁ v| ≤
        Real.sqrt (G.cellArea i j) * linfVelNorm G u₁ * Real.sqrt (cellFluxInner G i j v v) := by
      have hcs1 := abs_l2FluxFormOn_le_mul_l2FluxNormOn G {(i, j)} u₁ v
      rw [l2FluxFormOn_def, Finset.sum_singleton, l2FluxNormOn_def, l2FluxNormOn_def,
        l2FluxNormSqOn_eq, l2FluxNormSqOn_eq, l2FluxFormOn_def, l2FluxFormOn_def,
        Finset.sum_singleton, Finset.sum_singleton] at hcs1
      exact hcs1.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt
        (cellFluxInner_self_le_area_mul_sq_linfVelNorm G i j u₁)).trans_eq
        (by rw [Real.sqrt_mul (G.cellArea_pos i j).le, Real.sqrt_sq (linfVelNorm_nonneg G u₁)]))
        (Real.sqrt_nonneg _))
    have hab_eq : a (i, j) * b (i, j) = |(S₁ - S₂) i j| * (κ₂ i j)⁻¹ *
        (Real.sqrt (G.cellArea i j) * Real.sqrt (cellFluxInner G i j v v)) := by
      dsimp only [a, b]
      rw [Real.sqrt_mul (mul_nonneg (G.cellArea_pos i j).le (inv_nonneg.mpr hκ2ij.le)),
        Real.sqrt_mul (G.cellArea_pos i j).le, Real.sqrt_sq_eq_abs,
        Real.sqrt_mul (inv_nonneg.mpr hκ2ij.le)]
      calc _ = |(S₁ - S₂) i j| * (Real.sqrt (κ₂ i j)⁻¹ * Real.sqrt (κ₂ i j)⁻¹) *
              (Real.sqrt (G.cellArea i j) * Real.sqrt (cellFluxInner G i j v v)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (inv_nonneg.mpr hκ2ij.le)]
    rw [abs_mul]
    exact (mul_le_mul hinv_abs hcs_cell (abs_nonneg _)
      (mul_nonneg (mul_nonneg (div_nonneg F.lipTotalMob_nonneg F.mobMin_pos.le) (abs_nonneg _))
        (inv_nonneg.mpr hκ2ij.le))).trans_eq (by rw [hab_eq]; ring)
  have hcs_sum : (∑ p ∈ G.fullCells, a p * b p) ≤
      κInvL2Norm G κ₂ (S₁ - S₂) * darcyNormOn G G.fullCells κ₂ v := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G.fullCells a b
    rw [show (∑ p ∈ G.fullCells, a p ^ 2) = κInvL2Norm G κ₂ (S₁ - S₂) ^ 2 by
      rw [sq_κInvL2Norm G (fun i j ↦ (hκ₂ i j).le)]
      exact Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (mul_nonneg (mul_nonneg
        (G.cellArea_pos p.1 p.2).le (inv_nonneg.mpr (hκ₂ p.1 p.2).le)) (sq_nonneg _)),
      show (∑ p ∈ G.fullCells, b p ^ 2) = darcyNormOn G G.fullCells κ₂ v ^ 2 by
      rw [sq_darcyNormOn G G.fullCells hκ₂, darcyFormOn_def]
      exact Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (mul_nonneg
        (inv_nonneg.mpr (hκ₂ p.1 p.2).le)
        (cellFluxInner_self_nonneg G p.1 p.2 v)), ← mul_pow] at hcs
    exact le_of_sq_le_sq hcs (mul_nonneg (κInvL2Norm_nonneg G κ₂ _) (darcyNormOn_nonneg _ _ _ _))
  rw [show darcyFormOn G G.fullCells κ₁ u₁ v - darcyFormOn G G.fullCells κ₂ u₁ v =
      ∑ p ∈ G.fullCells, ((κ₁ p.1 p.2)⁻¹ - (κ₂ p.1 p.2)⁻¹) * cellFluxInner G p.1 p.2 u₁ v by
    rw [darcyFormOn_def, darcyFormOn_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans_eq
    (Finset.mul_sum _ _ _).symm)).trans ((mul_le_mul_of_nonneg_left hcs_sum
      (mul_nonneg (div_nonneg F.lipTotalMob_nonneg F.mobMin_pos.le)
        (linfVelNorm_nonneg G u₁))).trans_eq (by ring))

private lemma darcyNormOn_fine_sub_aux_le (G : NestedGrid2D) (F : TwoPhaseFluid)
    {K S₁ S₂ Ft : P0Space G.fineN1 G.fineN2} (hK : ∀ i j, 0 < K i j)
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1) (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    {u₁ u₂ : RT0Space G.fineN1 G.fineN2} {p₁ p₂ : P0Space G.fineN1 G.fineN2}
    (hsol₁ : IsFineZeroCapSolution G (effPerm G F K S₁) Ft u₁ p₁)
    (hsol₂ : IsFineZeroCapSolution G (effPerm G F K S₂) Ft u₂ p₂)
    {U : ℝ} (hU : linfVelNorm G u₁ ≤ U) :
    darcyNormOn G G.fullCells (effPerm G F K S₂) (u₁ - u₂) ≤
      (F.lipTotalMob / F.mobMin) * U * κInvL2Norm G (effPerm G F K S₂) (S₁ - S₂) := by
  let κ₁ := effPerm G F K S₁; let κ₂ := effPerm G F K S₂; let v := u₁ - u₂
  have hκ₂ : ∀ i j, 0 < κ₂ i j := effPerm_pos F hK S₂
  rw [isFineZeroCapSolution_iff] at hsol₁ hsol₂
  have hv_mem := (globalNoFlowSubmodule G).sub_mem hsol₁.1 hsol₂.1
  have hbv : ∀ q, bFormOn G G.fullCells v q = 0 := fun q ↦ by
    rw [bFormOn_sub_left, hsol₁.2.2.2 q, hsol₂.2.2.2 q, sub_self]
  have h1 := hsol₁.2.2.1 v hv_mem; rw [hbv p₁, sub_zero] at h1
  have h2 := hsol₂.2.2.1 v hv_mem; rw [hbv p₂, sub_zero] at h2
  have hlip_nn : 0 ≤ F.lipTotalMob / F.mobMin := div_nonneg F.lipTotalMob_nonneg F.mobMin_pos.le
  have hbound : darcyNormOn G G.fullCells κ₂ v ^ 2 ≤
      ((F.lipTotalMob / F.mobMin) * U * κInvL2Norm G κ₂ (S₁ - S₂)) *
        darcyNormOn G G.fullCells κ₂ v := by
    rw [sq_darcyNormOn G G.fullCells hκ₂ v, darcyFormOn_sub_left, h2, sub_zero,
      show darcyFormOn G G.fullCells κ₂ u₁ v =
        -(darcyFormOn G G.fullCells κ₁ u₁ v - darcyFormOn G G.fullCells κ₂ u₁ v) by linarith]
    exact (neg_le_abs _).trans ((abs_darcyFormOn_effPerm_sub_le G F hK hS₁ hS₂ u₁ v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hU hlip_nn) (κInvL2Norm_nonneg G κ₂ _))
        (darcyNormOn_nonneg _ _ _ _)))
  by_cases h0 : darcyNormOn G G.fullCells κ₂ v = 0
  · rw [h0]; exact mul_nonneg (mul_nonneg hlip_nn ((linfVelNorm_nonneg G u₁).trans hU))
      (κInvL2Norm_nonneg G κ₂ _)
  · have := lt_of_le_of_ne (darcyNormOn_nonneg G G.fullCells κ₂ v) (Ne.symm h0); nlinarith

/-- Mobility-ratio Darcy norm equivalence constant $\sqrt{\lambda_{\max} / \lambda_{\min}}$. -/
def mobRatioScale (F : TwoPhaseFluid) : ℝ := Real.sqrt (F.mobMax / F.mobMin)
theorem mobRatioScale_def (F : TwoPhaseFluid) :
    mobRatioScale F = Real.sqrt (F.mobMax / F.mobMin) := by rfl
theorem one_le_mobRatioScale (F : TwoPhaseFluid) : 1 ≤ mobRatioScale F := by
  rw [mobRatioScale_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt ((one_le_div F.mobMin_pos).2 F.mobMin_le_mobMax)
theorem mobRatioScale_pos (F : TwoPhaseFluid) : 0 < mobRatioScale F :=
  lt_of_lt_of_le zero_lt_one (one_le_mobRatioScale F)
theorem mobRatioScale_nonneg (F : TwoPhaseFluid) : 0 ≤ mobRatioScale F := (mobRatioScale_pos F).le

/-- Adaptive-indicator constant $4 \sqrt{\lambda_{\max} / \lambda_{\min}}$ in Theorem 4.2. -/
def thm42AdaptiveConst (F : TwoPhaseFluid) : ℝ := 4 * mobRatioScale F
theorem thm42AdaptiveConst_def (F : TwoPhaseFluid) :
    thm42AdaptiveConst F = 4 * mobRatioScale F := by rfl
theorem thm42AdaptiveConst_nonneg (F : TwoPhaseFluid) : 0 ≤ thm42AdaptiveConst F :=
  mul_nonneg (by norm_num) (mobRatioScale_nonneg F)

/-- Coarse-mesh constant $2 \sqrt{\lambda_{\max}/\lambda_{\min}} (1 + 2^{-1/2})$ in Theorem 4.2. -/
def thm42CoarseConst (F : TwoPhaseFluid) : ℝ := 2 * mobRatioScale F * (1 + (Real.sqrt 2)⁻¹)
theorem thm42CoarseConst_def (F : TwoPhaseFluid) :
    thm42CoarseConst F = 2 * mobRatioScale F * (1 + (Real.sqrt 2)⁻¹) := by rfl
theorem thm42CoarseConst_nonneg (F : TwoPhaseFluid) : 0 ≤ thm42CoarseConst F :=
  mul_nonneg (mul_nonneg zero_le_two (mobRatioScale_nonneg F)) (by positivity)

/-- Saturation constant $4 \sqrt{\lambda_{\max}/\lambda_{\min}} (L_{\lambda_t}/\lambda_{\min})$. -/
def thm42SatConst (F : TwoPhaseFluid) : ℝ := 4 * mobRatioScale F * (F.lipTotalMob / F.mobMin)
theorem thm42SatConst_def (F : TwoPhaseFluid) :
    thm42SatConst F = 4 * mobRatioScale F * (F.lipTotalMob / F.mobMin) := by rfl
theorem thm42SatConst_nonneg (F : TwoPhaseFluid) : 0 ≤ thm42SatConst F :=
  mul_nonneg (mul_nonneg (by norm_num) (mobRatioScale_nonneg F))
    (div_nonneg F.lipTotalMob_nonneg F.mobMin_pos.le)

/-- Uniform mobility-ratio Darcy norm equivalence between two saturations `S₁, S₂ ∈ [0, 1]`. -/
theorem darcyNormOn_effPerm_le_mobRatioScale (G : NestedGrid2D) (F : TwoPhaseFluid)
    {K S₁ S₂ : P0Space G.fineN1 G.fineN2} (hK : ∀ i j, 0 < K i j)
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1) (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (v : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T (effPerm G F K S₂) v ≤
      mobRatioScale F * darcyNormOn G T (effPerm G F K S₁) v := by
  have hsq : darcyNormSqOn G T (effPerm G F K S₂) v ≤
      (F.mobMax / F.mobMin) * darcyNormSqOn G T (effPerm G F K S₁) v := by
    rw [darcyNormSqOn_eq, darcyNormSqOn_eq, darcyFormOn_def, darcyFormOn_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hinv_le : (effPerm G F K S₂ p.1 p.2)⁻¹ ≤
        (F.mobMax / F.mobMin) * (effPerm G F K S₁ p.1 p.2)⁻¹ := by
      rw [show (effPerm G F K S₂ p.1 p.2)⁻¹ =
          (F.totalMob (S₁ p.1 p.2) / F.totalMob (S₂ p.1 p.2)) * (effPerm G F K S₁ p.1 p.2)⁻¹ by
        simp only [effPerm_apply]
        field_simp [(F.totalMob_pos _).ne', (F.totalMob_pos _).ne', (hK p.1 p.2).ne']]
      exact mul_le_mul_of_nonneg_right (F.totalMob_div_le (hS₁ p.1 p.2) (hS₂ p.1 p.2))
        (inv_nonneg.mpr (effPerm_pos F hK S₁ p.1 p.2).le)
    exact (mul_le_mul_of_nonneg_right hinv_le (cellFluxInner_self_nonneg G p.1 p.2 v)).trans_eq
      (by ring)
  rw [darcyNormOn_def, darcyNormOn_def, mobRatioScale_def,
    ← Real.sqrt_mul (div_nonneg F.mobMax_pos.le F.mobMin_pos.le)]
  exact Real.sqrt_le_sqrt hsq

/-- Saturation-difference upper bound on the adaptive indicator $\eta(\kappa(S_1), \kappa(S_2))$
with exact constant $(L_{\lambda_t} / (2 \lambda_{\min})) \kappa_{\min}^{-1/2}$. -/
theorem adaptiveIndicator_effPerm_le (G : NestedGrid2D) (F : TwoPhaseFluid)
    {K S₁ S₂ : P0Space G.fineN1 G.fineN2} (hK : ∀ i j, 0 < K i j)
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1) (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκ₁ : ∀ i j, κmin ≤ effPerm G F K S₁ i j) (hκ₂ : ∀ i j, κmin ≤ effPerm G F K S₂ i j) :
    adaptiveIndicator G (effPerm G F K S₁) (effPerm G F K S₂) ≤
      (F.lipTotalMob / (2 * F.mobMin)) * (Real.sqrt κmin)⁻¹ *
        l2PressureNormOn G G.fullCells (S₁ - S₂) := by
  let c : ℝ := (F.lipTotalMob / (2 * F.mobMin)) * (Real.sqrt κmin)⁻¹
  have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg F.lipTotalMob_nonneg
    (mul_nonneg zero_le_two F.mobMin_pos.le)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hpt : ∀ i j,
      |invSqrtDiff G (effPerm G F K S₁) (effPerm G F K S₂) i j| ≤ c * |(S₁ - S₂) i j| := by
    intro i j
    set ta := F.totalMob (S₁ i j); set tb := F.totalMob (S₂ i j); set kij := K i j
    set κ₁ := effPerm G F K S₁ i j; set κ₂ := effPerm G F K S₂ i j
    have hta : 0 < ta := F.totalMob_pos _; have htb : 0 < tb := F.totalMob_pos _
    have hk : 0 < kij := hK i j; have hκ₁p : 0 < κ₁ := effPerm_pos F hK S₁ i j
    have hκ₂p : 0 < κ₂ := effPerm_pos F hK S₂ i j
    have hsta := Real.sqrt_pos.mpr hta; have hstb := Real.sqrt_pos.mpr htb
    have hsκ₁ := Real.sqrt_pos.mpr hκ₁p; have hsκ₂ := Real.sqrt_pos.mpr hκ₂p
    have hsκm := Real.sqrt_pos.mpr hκmin_pos
    have hconj : (Real.sqrt κ₁)⁻¹ - (Real.sqrt κ₂)⁻¹ =
        (tb - ta) / (Real.sqrt ta * Real.sqrt tb * (Real.sqrt κ₁ + Real.sqrt κ₂)) := by
      have hnum : (Real.sqrt κ₂ - Real.sqrt κ₁) * (Real.sqrt κ₁ + Real.sqrt κ₂) = (tb - ta) * kij :=
        by have h1 := (Real.sq_sqrt hκ₁p.le).trans (effPerm_apply G F K S₁ i j)
           have h2 := (Real.sq_sqrt hκ₂p.le).trans (effPerm_apply G F K S₂ i j); nlinarith
      have hden : Real.sqrt κ₁ * Real.sqrt κ₂ = Real.sqrt ta * Real.sqrt tb * kij := by
        rw [show κ₁ = ta * kij from effPerm_apply G F K S₁ i j, Real.sqrt_mul hta.le,
          show κ₂ = tb * kij from effPerm_apply G F K S₂ i j, Real.sqrt_mul htb.le]
        calc _ = Real.sqrt ta * Real.sqrt tb * (Real.sqrt kij * Real.sqrt kij) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hk.le]
      rw [inv_sub_inv hsκ₁.ne' hsκ₂.ne',
        ← mul_div_mul_right (Real.sqrt κ₂ - Real.sqrt κ₁) _ (add_pos hsκ₁ hsκ₂).ne', hnum, hden]
      field_simp [hsta.ne', hstb.ne', hk.ne', (add_pos hsκ₁ hsκ₂).ne']
    have hden_ge : 2 * F.mobMin * Real.sqrt κmin ≤
        Real.sqrt ta * Real.sqrt tb * (Real.sqrt κ₁ + Real.sqrt κ₂) := by
      have hprod : F.mobMin ≤ Real.sqrt ta * Real.sqrt tb := by
        rw [← Real.mul_self_sqrt F.mobMin_pos.le]
        exact mul_le_mul (Real.sqrt_le_sqrt (F.mobMin_le_totalMob _))
          (Real.sqrt_le_sqrt (F.mobMin_le_totalMob _)) (Real.sqrt_nonneg _) hsta.le
      exact (show 2 * F.mobMin * Real.sqrt κmin = F.mobMin * (2 * Real.sqrt κmin) by ring) ▸
        mul_le_mul hprod (by linarith [Real.sqrt_le_sqrt (hκ₁ i j), Real.sqrt_le_sqrt (hκ₂ i j)])
          (mul_nonneg zero_le_two hsκm.le) (mul_pos hsta hstb).le
    have hnum_le : |tb - ta| ≤ F.lipTotalMob * |(S₁ - S₂) i j| := by
      simpa only [Pi.sub_apply, abs_sub_comm] using F.abs_totalMob_sub_le (hS₂ i j) (hS₁ i j)
    rw [invSqrtDiff_apply, hconj, abs_div,
      abs_of_pos (mul_pos (mul_pos hsta hstb) (add_pos hsκ₁ hsκ₂))]
    exact (div_le_div₀ (mul_nonneg F.lipTotalMob_nonneg (abs_nonneg _)) hnum_le
      (mul_pos (mul_pos zero_lt_two F.mobMin_pos) hsκm) hden_ge).trans_eq
      (by dsimp only [c]; field_simp [F.mobMin_pos.ne', hsκm.ne'])
  have hsq : l2PressureFormOn G G.fullCells
        (invSqrtDiff G (effPerm G F K S₁) (effPerm G F K S₂))
        (invSqrtDiff G (effPerm G F K S₁) (effPerm G F K S₂)) ≤
      c ^ 2 * l2PressureFormOn G G.fullCells (S₁ - S₂) (S₁ - S₂) := by
    rw [l2PressureFormOn_def, l2PressureFormOn_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hpt_sq : invSqrtDiff G (effPerm G F K S₁) (effPerm G F K S₂) p.1 p.2 ^ 2 ≤
        c ^ 2 * (S₁ - S₂) p.1 p.2 ^ 2 := by
      rw [← sq_abs (invSqrtDiff G _ _ p.1 p.2), ← sq_abs ((S₁ - S₂) p.1 p.2), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt p.1 p.2) 2
    exact (show G.cellArea p.1 p.2 * invSqrtDiff G _ _ p.1 p.2 * invSqrtDiff G _ _ p.1 p.2 =
        G.cellArea p.1 p.2 * invSqrtDiff G _ _ p.1 p.2 ^ 2 by ring) ▸
      (mul_le_mul_of_nonneg_left hpt_sq (G.cellArea_pos p.1 p.2).le).trans_eq (by ring)
  rw [adaptiveIndicator_def, ← invSqrtDiff_def, l2PressureNormOn_def, l2PressureNormOn_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn])

/-! ### 3. Repaired Lemma 4.5 and Repaired Theorem 4.2 -/

section MultiscaleVelocityBounds

variable {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : TwoPhaseFluid)
  (uDir : RT0Space G.fineN1 G.fineN2) {K Sw_h_i Sw_H_i Ft : P0Space G.fineN1 G.fineN2}
  (hK : ∀ i j, 0 < K i j) {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
  (hκmin_iH : ∀ p ∈ G.fullCells, κmin ≤ effPerm G F K Sw_H_i p.1 p.2) (hκmax_pos : 0 < κmax)
  (hκmax : ∀ p ∈ G.fullCells, effPerm G F K Sw_H_i p.1 p.2 ≤ κmax)
  {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
  (hinf : oversamplingDecayFactor G (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount) ℓ *
      (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount) / (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2)
  (hloc : oversamplingDecayFactor G (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount) ℓ *
      oversamplingLocScale G κmin κmax (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount) ≤ G.coarseMeshSize / Real.sqrt (2 *
      spectralGap G (effPerm G F K Sw_H_i) (auxWeight G (effPerm G F K Sw_H_i)) Jcount))
  (hFt : rectIntegral G G.fullRect Ft = 0) (hSw_h_i : ∀ i j, Sw_h_i i j ∈ Set.Icc (0 : ℝ) 1)
  (hSw_H_i : ∀ i j, Sw_H_i i j ∈ Set.Icc (0 : ℝ) 1)
  {uh_i : RT0Space G.fineN1 G.fineN2} {pw_i : P0Space G.fineN1 G.fineN2}
  (hfine_i : IsFineZeroCapSolution G (effPerm G F K Sw_h_i) Ft uh_i pw_i)
  {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
  (hsol : IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ (effPerm G F K Sw_H_i)
      (auxWeight G (effPerm G F K Sw_H_i)) Jcount)
    (effPerm G F K Sw_H_i) (auxWeight G (effPerm G F K Sw_H_i)) Jcount Ft ums pms)
  {A_i : Finset (Fin G.coarseN1 × Fin G.coarseN2)}
  (hmark : markedCoarseSet G F (fun _ ↦ uDir) Sw_H_i Ft ums ⊆ A_i)
  {U : ℝ} (hUi : linfVelNorm G uh_i ≤ U)

include hℓ hK hκmin_pos hκmin_iH hκmax_pos hκmax hJ hinf hloc hFt hSw_h_i hSw_H_i hfine_i hsol
  hmark hUi

/-- **Repaired Lemma 4.5** (permeability-weighted source form): at an update step `i`, the
Darcy-norm error between `uh_i` and `utH_i` splits additively into `(4.29)` and saturation error. -/
theorem repaired_lemma45 {utH_i : RT0Space G.fineN1 G.fineN2} {pwH_i : P0Space G.fineN1 G.fineN2}
    (henr : IsEnrichedMultiscaleSolution G (enrichedVelSubmodule G (oversampledCemSubmodule G ℓ
        (effPerm G F K Sw_H_i) (auxWeight G (effPerm G F K Sw_H_i)) Jcount) A_i)
      (effPerm G F K Sw_H_i) Ft utH_i pwH_i) :
    darcyNormOn G G.fullCells (effPerm G F K Sw_H_i) (uh_i - utH_i) ≤
      (1 + (Real.sqrt 2)⁻¹) * (G.coarseMeshSize / Real.sqrt (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount)) * κInvL2Norm G (effPerm G F K Sw_H_i) Ft +
      (F.lipTotalMob / F.mobMin) * U * κInvL2Norm G (effPerm G F K Sw_H_i) (Sw_h_i - Sw_H_i) := by
  let κiH := effPerm G F K Sw_H_i; have hκiH := effPerm_pos F hK Sw_H_i
  obtain ⟨⟨uAux, _⟩, haux, _⟩ := exists_unique_fineZeroCapSolution hκiH hFt
  have htri := (show uh_i - utH_i = (uAux - utH_i) + (uh_i - uAux) by abel) ▸
    darcyNormOn_add_le G G.fullCells hκiH (uAux - utH_i) (uh_i - uAux)
  exact htri.trans (add_le_add (darcyNormOn_auxMixed_sub_enriched_le hℓ F uDir Sw_H_i hκmin_pos
      hκmin_iH hκmax_pos hκmax hJ hinf hloc hFt haux hsol hmark henr)
    (darcyNormOn_fine_sub_aux_le G F hK hSw_h_i hSw_H_i hfine_i haux hUi))

/-- **Repaired Lemma 4.5** ($L^2(\Omega)$ form with explicit $\kappa_{\min}^{-1/2}$ scaling). -/
theorem repaired_lemma45_l2 {utH_i : RT0Space G.fineN1 G.fineN2}
    {pwH_i : P0Space G.fineN1 G.fineN2}
    (henr : IsEnrichedMultiscaleSolution G (enrichedVelSubmodule G (oversampledCemSubmodule G ℓ
        (effPerm G F K Sw_H_i) (auxWeight G (effPerm G F K Sw_H_i)) Jcount) A_i)
      (effPerm G F K Sw_H_i) Ft utH_i pwH_i) :
    darcyNormOn G G.fullCells (effPerm G F K Sw_H_i) (uh_i - utH_i) ≤
      (1 + (Real.sqrt 2)⁻¹) * (G.coarseMeshSize / Real.sqrt (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount)) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
      (F.lipTotalMob / F.mobMin) * U * (Real.sqrt κmin)⁻¹ *
        l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i) :=
  (repaired_lemma45 hℓ F uDir hK hκmin_pos hκmin_iH hκmax_pos hκmax hJ hinf hloc hFt hSw_h_i
    hSw_H_i hfine_i hsol hmark hUi henr).trans (add_le_add
    ((mul_le_mul_of_nonneg_left (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos hκmin_iH Ft)
      (mul_nonneg (by positivity)
        (div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _)))).trans_eq
      (by ring))
    ((mul_le_mul_of_nonneg_left (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos hκmin_iH (Sw_h_i - Sw_H_i))
      (mul_nonneg (div_nonneg F.lipTotalMob_nonneg F.mobMin_pos.le)
        ((linfVelNorm_nonneg G uh_i).trans hUi))).trans_eq (by ring)))

variable {Sw_h_n Sw_H_n : P0Space G.fineN1 G.fineN2}
  (hκmin_i : ∀ i j, κmin ≤ effPerm G F K Sw_h_i i j)
  (hκmin_n : ∀ i j, κmin ≤ effPerm G F K Sw_h_n i j)
  (hκmin_nH : ∀ i j, κmin ≤ effPerm G F K Sw_H_n i j)
  (hSw_h_n : ∀ i j, Sw_h_n i j ∈ Set.Icc (0 : ℝ) 1)
  (hSw_H_n : ∀ i j, Sw_H_n i j ∈ Set.Icc (0 : ℝ) 1)
  {uh_n : RT0Space G.fineN1 G.fineN2} {pw_n : P0Space G.fineN1 G.fineN2}
  (hfine_n : IsFineZeroCapSolution G (effPerm G F K Sw_h_n) Ft uh_n pw_n)
  {A_n : Finset (Fin G.coarseN1 × Fin G.coarseN2)} (hA_sub : A_i ⊆ A_n)
  {utH_n : RT0Space G.fineN1 G.fineN2} {pwH_n : P0Space G.fineN1 G.fineN2}
  (henr_n : IsEnrichedMultiscaleSolution G (enrichedVelSubmodule G (oversampledCemSubmodule G ℓ
      (effPerm G F K Sw_H_i) (auxWeight G (effPerm G F K Sw_H_i)) Jcount) A_n)
    (effPerm G F K Sw_H_n) Ft utH_n pwH_n) (hUn : linfVelNorm G uh_n ≤ U)

include hκmin_i hκmin_n hκmin_nH hSw_h_n hSw_H_n hfine_n hA_sub henr_n hUn

/-- **Repaired Theorem 4.2**: adaptive multiscale velocity error at step `n ≥ i` reusing the
CEM basis built at update step `i` with nested enriched postprocessing sets `A_i ⊆ A_n`. -/
theorem repaired_theorem42 :
    darcyNormOn G G.fullCells (effPerm G F K Sw_H_n) (uh_n - utH_n) ≤
      thm42AdaptiveConst F * U * adaptiveIndicator G (effPerm G F K Sw_H_i) (effPerm G F K Sw_H_n) +
      thm42CoarseConst F * (G.coarseMeshSize / Real.sqrt (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount)) * κInvL2Norm G (effPerm G F K Sw_H_i) Ft +
      thm42SatConst F * (Real.sqrt κmin)⁻¹ * U *
        (l2PressureNormOn G G.fullCells (Sw_h_n - Sw_H_n) +
          l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i)) := by
  let κ_i := effPerm G F K Sw_h_i; let κ_iH := effPerm G F K Sw_H_i
  let κ_n := effPerm G F K Sw_h_n; let κ_nH := effPerm G F K Sw_H_n
  have hκ_i := effPerm_pos F hK Sw_h_i; have hκ_iH := effPerm_pos F hK Sw_H_i
  have hκ_n := effPerm_pos F hK Sw_h_n; have hκ_nH := effPerm_pos F hK Sw_H_n
  have hU_nn : 0 ≤ U := (linfVelNorm_nonneg G uh_i).trans hUi
  have hM_ge := one_le_mobRatioScale F; have hM_nn := mobRatioScale_nonneg F
  have hlip_nn : 0 ≤ F.lipTotalMob / F.mobMin := div_nonneg F.lipTotalMob_nonneg F.mobMin_pos.le
  have hsκ_nn : 0 ≤ (Real.sqrt κmin)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨⟨uAux_n, _⟩, haux_n, _⟩ := exists_unique_fineZeroCapSolution hκ_nH hFt
  obtain ⟨⟨uAux_i, _⟩, haux_i, _⟩ := exists_unique_fineZeroCapSolution hκ_iH hFt
  have hVms_nf := (oversampledCemSubmodule_le_divOrthSubmodule ℓ hκ_iH
    (auxWeight_pos G hκ_iH) hJ).trans (divOrthSubmodule_le_globalNoFlowSubmodule G κ_iH _ Jcount)
  have hsol_u := hsol; rw [isMixedCemGalerkinSol_iff] at hsol_u
  let utp := selectivePostprocessVel G F (fun _ ↦ uDir) Sw_H_i Ft κ_iH ums
  have hopt_n := darcyNormOn_fine_sub_enriched_le (enrichedVelSubmodule_le_globalNoFlow hVms_nf A_n)
    hκ_nH haux_n henr_n
    (selectivePostprocessVel_mem_enrichedVelSubmodule F _ Sw_H_i Ft κ_iH hsol_u.1
      (hmark.trans hA_sub))
    (bFormOn_selectivePostprocessVel_eq F uDir Sw_H_i Ft hκ_iH fun I J ↦
      hsol_u.2.2.2.2 _ (coarseIndicator_mem_auxPressureSubmodule G I J κ_iH _ (hJ I J)))
  have htri_main : darcyNormOn G G.fullCells κ_nH (uh_n - utH_n) ≤
      2 * darcyNormOn G G.fullCells κ_nH (uh_n - uAux_n) +
        darcyNormOn G G.fullCells κ_nH (uh_n - uh_i) +
        darcyNormOn G G.fullCells κ_nH (uh_i - uAux_i) +
        darcyNormOn G G.fullCells κ_nH (uAux_i - utp) := by
    have h1 := (show uh_n - utH_n = (uh_n - uAux_n) + (uAux_n - utH_n) by abel) ▸
      darcyNormOn_add_le G G.fullCells hκ_nH (uh_n - uAux_n) (uAux_n - utH_n)
    have h2 := (show uAux_n - utp = (uAux_n - uh_n) + (uh_n - utp) by abel) ▸
      darcyNormOn_add_le G G.fullCells hκ_nH (uAux_n - uh_n) (uh_n - utp)
    have h3 := (show uh_n - utp = (uh_n - uh_i) + (uh_i - utp) by abel) ▸
      darcyNormOn_add_le G G.fullCells hκ_nH (uh_n - uh_i) (uh_i - utp)
    have h4 := (show uh_i - utp = (uh_i - uAux_i) + (uAux_i - utp) by abel) ▸
      darcyNormOn_add_le G G.fullCells hκ_nH (uh_i - uAux_i) (uAux_i - utp)
    rw [darcyNormOn_sub_comm G G.fullCells κ_nH uAux_n uh_n] at h2; linarith
  have haux_n_d : darcyNormOn G G.fullCells κ_nH (uh_n - uAux_n) ≤
      (F.lipTotalMob / F.mobMin) * (Real.sqrt κmin)⁻¹ * U *
        l2PressureNormOn G G.fullCells (Sw_h_n - Sw_H_n) :=
    (darcyNormOn_fine_sub_aux_le G F hK hSw_h_n hSw_H_n hfine_n haux_n hUn).trans
      ((mul_le_mul_of_nonneg_left (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos
        (fun p _ ↦ hκmin_nH p.1 p.2) _) (mul_nonneg hlip_nn hU_nn)).trans_eq (by ring))
  have haux_i_d : darcyNormOn G G.fullCells κ_nH (uh_i - uAux_i) ≤
      mobRatioScale F * (F.lipTotalMob / F.mobMin) * (Real.sqrt κmin)⁻¹ * U *
        l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i) :=
    (darcyNormOn_effPerm_le_mobRatioScale G F hK hSw_H_i hSw_H_n G.fullCells _).trans
      ((mul_le_mul_of_nonneg_left ((darcyNormOn_fine_sub_aux_le G F hK hSw_h_i hSw_H_i hfine_i
        haux_i hUi).trans (mul_le_mul_of_nonneg_left
        (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos hκmin_iH _) (mul_nonneg hlip_nn hU_nn)))
        hM_nn).trans_eq (by ring))
  have hutp_d : darcyNormOn G G.fullCells κ_nH (uAux_i - utp) ≤
      mobRatioScale F * ((1 + (Real.sqrt 2)⁻¹) *
        (G.coarseMeshSize / Real.sqrt (spectralGap G κ_iH (auxWeight G κ_iH) Jcount)) *
        κInvL2Norm G κ_iH Ft) :=
    (darcyNormOn_effPerm_le_mobRatioScale G F hK hSw_H_i hSw_H_n G.fullCells _).trans
      (mul_le_mul_of_nonneg_left (darcyNormOn_fine_sub_selectivePostprocessVel_le hℓ F uDir Sw_H_i
        hκmin_pos hκmin_iH hκmax_pos hκmax hJ hinf hloc hFt haux_i hsol) hM_nn)
  have hfine_d : darcyNormOn G G.fullCells κ_nH (uh_n - uh_i) ≤
      2 * mobRatioScale F * U * adaptiveIndicator G κ_iH κ_nH +
        mobRatioScale F * (F.lipTotalMob / F.mobMin) * (Real.sqrt κmin)⁻¹ * U *
          (l2PressureNormOn G G.fullCells (Sw_h_n - Sw_H_n) +
            l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i)) := by
    have hl44 := time_lagged_fine_vel_bound_apply G hκ_i hκ_n hfine_i hfine_n hUi hUn
    rw [← adaptiveIndicator_def] at hl44
    have htri1 := adaptiveIndicator_triangle G κ_i κ_iH κ_n
    have htri2 := adaptiveIndicator_triangle G κ_iH κ_nH κ_n
    rw [adaptiveIndicator_comm G κ_nH κ_n] at htri2
    have hi := adaptiveIndicator_effPerm_le G F hK hSw_h_i hSw_H_i hκmin_pos hκmin_i
      (fun i j ↦ hκmin_iH (i, j) (by simp))
    have hn := adaptiveIndicator_effPerm_le G F hK hSw_h_n hSw_H_n hκmin_pos hκmin_n hκmin_nH
    exact (((darcyNormOn_effPerm_le_mobRatioScale G F hK hSw_h_n hSw_H_n G.fullCells _).trans
      (mul_le_mul_of_nonneg_left hl44 hM_nn)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (show adaptiveIndicator G κ_i κ_n ≤
          adaptiveIndicator G κ_iH κ_nH + (F.lipTotalMob / (2 * F.mobMin)) * (Real.sqrt κmin)⁻¹ *
            (l2PressureNormOn G G.fullCells (Sw_h_n - Sw_H_n) +
              l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i)) by linarith)
        (mul_nonneg (mul_nonneg zero_le_two hM_nn) hU_nn)).trans_eq (by ring))
  have ht1 : 0 ≤ U * adaptiveIndicator G κ_iH κ_nH :=
    mul_nonneg hU_nn (adaptiveIndicator_nonneg _ _ _)
  have ht2 : 0 ≤ (1 + (Real.sqrt 2)⁻¹) * (G.coarseMeshSize / Real.sqrt (spectralGap G κ_iH
      (auxWeight G κ_iH) Jcount)) * κInvL2Norm G κ_iH Ft :=
    mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _)))
      (κInvL2Norm_nonneg G κ_iH Ft)
  have ht3n : 0 ≤ (F.lipTotalMob / F.mobMin) * (Real.sqrt κmin)⁻¹ * U *
      l2PressureNormOn G G.fullCells (Sw_h_n - Sw_H_n) :=
    mul_nonneg (mul_nonneg (mul_nonneg hlip_nn hsκ_nn) hU_nn) (l2PressureNormOn_nonneg _ _ _)
  have ht3i : 0 ≤ (F.lipTotalMob / F.mobMin) * (Real.sqrt κmin)⁻¹ * U *
      l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i) :=
    mul_nonneg (mul_nonneg (mul_nonneg hlip_nn hsκ_nn) hU_nn) (l2PressureNormOn_nonneg _ _ _)
  rw [thm42AdaptiveConst_def, thm42CoarseConst_def, thm42SatConst_def]; nlinarith

/-- **Repaired Theorem 4.2** ($L^2(\Omega)$-source form). -/
theorem repaired_theorem42_l2 :
    darcyNormOn G G.fullCells (effPerm G F K Sw_H_n) (uh_n - utH_n) ≤
      thm42AdaptiveConst F * U * adaptiveIndicator G (effPerm G F K Sw_H_i) (effPerm G F K Sw_H_n) +
      thm42CoarseConst F * (G.coarseMeshSize / Real.sqrt (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount)) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
      thm42SatConst F * (Real.sqrt κmin)⁻¹ * U *
        (l2PressureNormOn G G.fullCells (Sw_h_n - Sw_H_n) +
          l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i)) := by
  have h1 := repaired_theorem42 hℓ F uDir hK hκmin_pos hκmin_iH hκmax_pos hκmax hJ hinf hloc hFt
    hSw_h_i hSw_H_i hfine_i hsol hmark hUi hκmin_i hκmin_n hκmin_nH hSw_h_n hSw_H_n hfine_n hA_sub
    henr_n hUn
  have hterm := mul_le_mul_of_nonneg_left (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos hκmin_iH Ft)
    (mul_nonneg (thm42CoarseConst_nonneg F)
      (div_nonneg G.coarseMeshSize_pos.le
        (Real.sqrt_nonneg (spectralGap G (effPerm G F K Sw_H_i)
          (auxWeight G (effPerm G F K Sw_H_i)) Jcount))))
  rw [← mul_assoc] at hterm; linarith

/-- **Repaired Theorem 4.2** specialized to an adaptive tolerance `adaptiveIndicator ≤ ε`. -/
theorem repaired_theorem42_of_tol {ε : ℝ}
    (htol : adaptiveIndicator G (effPerm G F K Sw_H_i) (effPerm G F K Sw_H_n) ≤ ε) :
    darcyNormOn G G.fullCells (effPerm G F K Sw_H_n) (uh_n - utH_n) ≤
      thm42AdaptiveConst F * U * ε +
      thm42CoarseConst F * (G.coarseMeshSize / Real.sqrt (spectralGap G (effPerm G F K Sw_H_i)
        (auxWeight G (effPerm G F K Sw_H_i)) Jcount)) * κInvL2Norm G (effPerm G F K Sw_H_i) Ft +
      thm42SatConst F * (Real.sqrt κmin)⁻¹ * U *
        (l2PressureNormOn G G.fullCells (Sw_h_n - Sw_H_n) +
          l2PressureNormOn G G.fullCells (Sw_h_i - Sw_H_i)) := by
  have h1 := repaired_theorem42 hℓ F uDir hK hκmin_pos hκmin_iH hκmax_pos hκmax hJ hinf hloc hFt
    hSw_h_i hSw_H_i hfine_i hsol hmark hUi hκmin_i hκmin_n hκmin_nH hSw_h_n hSw_H_n hfine_n hA_sub
    henr_n hUn
  have htol' := mul_le_mul_of_nonneg_left htol
    (mul_nonneg (thm42AdaptiveConst_nonneg F) ((linfVelNorm_nonneg G uh_i).trans hUi))
  linarith

end MultiscaleVelocityBounds

end Papers.arxiv_2607_15063
