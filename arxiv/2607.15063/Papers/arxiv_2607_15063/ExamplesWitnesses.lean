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

public import Papers.arxiv_2607_15063.BoundsPreserving
public import Papers.arxiv_2607_15063.ConservationUnbiased
public import Papers.arxiv_2607_15063.VelocityErrorEstimates
import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 5 Benchmark Witnesses and Case-1 Counterexamples to Printed Estimates

Constructs Section 5 Hoteit–Firoozabadi benchmark instances on a `2 × 2` coarse (`4 × 4` fine)
grid on $[0, 1]^2$, proves unconditional joint non-vacuity witnesses for Theorem 4.1, Repaired
Lemma 4.5, and Repaired Theorem 4.2, and establishes explicit Case-1 counterexamples refuting the
literal printed statements of Lemma 4.2, unweighted postprocessing `(4.28)`, and Theorem 4.3
without the outer $+\delta_h^{1/2}$ front-layer term under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Sections 4.2–4.3 and 5:
  Lemma 4.2, Theorem 4.1, `(4.28)`, Lemma 4.5, Theorem 4.2, Theorem 4.3, and Examples 5.1–5.2.
-/

public section

noncomputable section

open FiniteElement.MixedCEM

namespace Papers.arxiv_2607_15063

/-! ### 1. Section 5 Benchmark Grid, High-Contrast Permeability, Source, and Saturations -/

/-- Section 5 benchmark two-level nested grid on $[0, 1]^2$ with `2 × 2` coarse blocks and
`2 × 2` fine subcells per coarse block (`4 × 4` uniform fine mesh of width `1 / 4`). -/
def sec5Grid : NestedGrid2D :=
  { coarseN1 := 2, coarseN1_pos := by decide, coarseN2 := 2, coarseN2_pos := by decide,
    subN1 := 2, subN1_pos := by decide, subN2 := 2, subN2_pos := by decide,
    fineWidth1 := fun _ ↦ 1 / 4, fineWidth1_pos := fun _ ↦ by norm_num,
    fineWidth2 := fun _ ↦ 1 / 4, fineWidth2_pos := fun _ ↦ by norm_num,
    isDirichlet := fun _ _ ↦ false }

@[simp] theorem sec5Grid_coarseN1 : sec5Grid.coarseN1 = 2 := by rfl
@[simp] theorem sec5Grid_coarseN2 : sec5Grid.coarseN2 = 2 := by rfl
@[simp] theorem sec5Grid_subN1 : sec5Grid.subN1 = 2 := by rfl
@[simp] theorem sec5Grid_subN2 : sec5Grid.subN2 = 2 := by rfl
@[simp] theorem sec5Grid_fineN1 : sec5Grid.fineN1 = 4 := by rfl
@[simp] theorem sec5Grid_fineN2 : sec5Grid.fineN2 = 4 := by rfl
@[simp] theorem sec5Grid_fineWidth1 : ∀ i, sec5Grid.fineWidth1 i = 1 / 4 := fun _ ↦ by rfl
@[simp] theorem sec5Grid_fineWidth2 : ∀ j, sec5Grid.fineWidth2 j = 1 / 4 := fun _ ↦ by rfl
@[simp] theorem sec5Grid_cellArea (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2) :
    sec5Grid.cellArea i j = 1 / 16 := by rw [sec5Grid.cellArea_def]; norm_num

/-- High-contrast heterogeneous channel permeability field (`100` in channel row `j = 1` vs `1`
in the surrounding matrix, contrast `100`). -/
def sec5Perm : PermeabilityField sec5Grid :=
  { K := fun _ j ↦ if j.1 = 1 then 100 else 1, Kmin := 1, Kmax := 100, Kmin_pos := by norm_num,
    Kmin_le := fun _ j ↦ by split_ifs <;> norm_num,
    le_Kmax := fun _ j ↦ by split_ifs <;> norm_num }

@[simp] theorem sec5Perm_K : ∀ i j, sec5Perm.K i j = if j.1 = 1 then 100 else 1 := fun _ _ ↦ by rfl
@[simp] theorem sec5Perm_Kmin : sec5Perm.Kmin = 1 := by rfl
@[simp] theorem sec5Perm_Kmax : sec5Perm.Kmax = 100 := by rfl

theorem sec5Perm_heterogeneous : sec5Perm.K ⟨0, by decide⟩ ⟨1, by decide⟩ = 100 ∧
    sec5Perm.K ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by simp

/-- Nonzero zero-mean injection/production source on `sec5Grid` (`+1` in the bottom-left fine
cell `(0, 0)` and `-1` in the top-right fine cell `(3, 3)`). -/
def sec5Ft : P0Space sec5Grid.fineN1 sec5Grid.fineN2 :=
  fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 3 ∧ j.1 = 3 then -1 else 0

theorem sec5Ft_def : sec5Ft =
    fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 3 ∧ j.1 = 3 then -1 else 0 := by rfl

@[simp] theorem sec5Ft_apply (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2) :
    sec5Ft i j = if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 3 ∧ j.1 = 3 then -1 else 0 := by rfl

theorem sec5Ft_ne_zero : sec5Ft ≠ 0 := fun h0 ↦ by
  have hv := congrFun (congrFun h0 ⟨0, by decide⟩) ⟨0, by decide⟩; simp at hv

private lemma sum_sec5_prod (f : Fin sec5Grid.fineN1 × Fin sec5Grid.fineN2 → ℝ) :
    (∑ p : Fin sec5Grid.fineN1 × Fin sec5Grid.fineN2, f p) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        f (⟨i.1, sec5Grid_fineN1.symm ▸ i.2⟩, ⟨j.1, sec5Grid_fineN2.symm ▸ j.2⟩) := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_equiv (finCongr sec5Grid_fineN1) _ _ fun i ↦
    Fintype.sum_equiv (finCongr sec5Grid_fineN2) _ _ fun j ↦ rfl

theorem sec5Ft_integral_eq_zero : rectIntegral sec5Grid sec5Grid.fullRect sec5Ft = 0 := by
  rw [rectIntegral_def, sec5Grid.fullRect_cells, sec5Grid.fullCells_eq_univ, sum_sec5_prod]
  simp only [Fin.sum_univ_four, sec5Grid_cellArea, sec5Ft_apply]; norm_num

/-- Nontrivial spatially varying initial wetting saturation `sec5Sw0` taking values `1 / 4` and
`3 / 4` strictly inside `(0, 1)`. -/
def sec5Sw0 : P0Space sec5Grid.fineN1 sec5Grid.fineN2 :=
  fun i _ ↦ if i.1 < 2 then 1 / 4 else 3 / 4

theorem sec5Sw0_def : sec5Sw0 = fun i _ ↦ if i.1 < 2 then 1 / 4 else 3 / 4 := by rfl

@[simp] theorem sec5Sw0_apply (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2) :
    sec5Sw0 i j = if i.1 < 2 then 1 / 4 else 3 / 4 := by rfl

theorem sec5Sw0_mem_Ioo (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2) :
    sec5Sw0 i j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [sec5Sw0_apply]; split_ifs <;> constructor <;> norm_num

/-! ### 2. Unconditional Joint Non-Vacuity Witnesses (Theorem 4.1, Lemma 4.5, Theorem 4.2) -/

private lemma sec5_capillary_vel_ne_zero
    {κ : P0Space sec5Grid.fineN1 sec5Grid.fineN2} {ξc : RT0Space sec5Grid.fineN1 sec5Grid.fineN2}
    (hcap : IsCapillaryVelStep sec5Grid (globalNoFlowSubmodule sec5Grid) κ
      (fun i j ↦ hoteitCapillaryPressure (1 / 1000) (sec5Perm.K i j)
        ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 6) (sec5Sw0 i j)) 0 ξc) :
    ξc ≠ 0 := by
  let pcField : P0Space sec5Grid.fineN1 sec5Grid.fineN2 := fun i j ↦
    hoteitCapillaryPressure (1 / 1000) (sec5Perm.K i j)
      ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 6) (sec5Sw0 i j)
  let w : RT0Space sec5Grid.fineN1 sec5Grid.fineN2 :=
    { xFlux := fun i j ↦ if i.1 = 2 ∧ j.1 = 0 then 1 else 0, yFlux := fun _ _ ↦ 0 }
  have hw_mem : w ∈ globalNoFlowSubmodule sec5Grid := by
    rw [mem_globalNoFlowSubmodule_iff]
    refine ⟨fun i j hij ↦ ?_, fun _ _ hij ↦ absurd rfl hij⟩
    dsimp [w] at hij; split_ifs at hij with h
    · rw [h.1]; decide
    · exact absurd rfl hij
  intro hξ0; have h1 := ((isCapillaryVelStep_iff ..).1 hcap).2 w hw_mem
  rw [hξ0, darcyFormOn_zero_left, bdryDirichletForm_zero_right, sub_zero] at h1
  have hb : bFormOn sec5Grid sec5Grid.fullCells w pcField =
      (1 / 4 : ℝ) * (pcField ⟨1, by decide⟩ ⟨0, by decide⟩ -
        pcField ⟨2, by decide⟩ ⟨0, by decide⟩) := by
    rw [bFormOn_def, sec5Grid.fullCells_eq_univ, sum_sec5_prod]
    simp only [Fin.sum_univ_four, sec5Grid_cellArea, RT0Space.divOp_apply,
      sec5Grid_fineWidth1, sec5Grid_fineWidth2, Fin.val_succ, Fin.val_castSucc, w]; norm_num; ring
  have hpc_lt : pcField ⟨2, by decide⟩ ⟨0, by decide⟩ <
      pcField ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    dsimp [pcField]
    simp only [sec5Perm_K, sec5Sw0_apply, hoteitCapillaryPressure_apply, effSatW_apply]; norm_num
    linarith [Real.log_lt_log (by norm_num) (show ((1 / 4 - (10 : ℝ)⁻¹ ^ 6) /
      (1 - (10 : ℝ)⁻¹ ^ 6 - (10 : ℝ)⁻¹ ^ 6)) <
      ((3 / 4 - (10 : ℝ)⁻¹ ^ 6) / (1 - (10 : ℝ)⁻¹ ^ 6 - (10 : ℝ)⁻¹ ^ 6)) by norm_num)]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hpc_lt.ne') (hb ▸ h1.symm)

/-- **Theorem 4.1 Joint Non-Vacuity Witness** on `sec5Grid`, `sec5HoteitFluid`, `sec5Ft`,
and `sec5Sw0` with nonzero fine-scale Darcy velocity `ut` and nonzero Hoteit–Firoozabadi
capillary velocity `ξc`. -/
theorem sec5_theorem41_nonvacuous_witness :
    ∃ (uPhase : Phase → RT0Space sec5Grid.fineN1 sec5Grid.fineN2)
      (St : Phase → ℝ) (ut ξc : RT0Space sec5Grid.fineN1 sec5Grid.fineN2),
      ut ≠ 0 ∧ ξc ≠ 0 ∧
      (∀ (α : Phase) (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2),
        0 < St α ∧ St α ≤ α.sat (sec5Sw0 i j)) ∧
      (∀ q : P0Space sec5Grid.fineN1 sec5Grid.fineN2,
        betaTotal sec5Grid sec5HoteitFluid uPhase ut q sec5Sw0 =
          l2PressureFormOn sec5Grid sec5Grid.fullCells sec5Ft q) ∧
      let Fw : P0Space sec5Grid.fineN1 sec5Grid.fineN2 :=
        fun i j ↦ sec5HoteitFluid.peacemanSink .wetting (sec5Ft i j) (sec5Sw0 i j)
      ∃ δ > 0, ∀ (Δt : ℝ), 0 ≤ Δt → Δt / sec5Grid.fineMinWidth < δ →
        ∀ (α : Phase) (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2),
          α.sat (pimpesSatUpdate sec5Grid sec5HoteitFluid uPhase Δt Fw sec5Sw0 ut ξc i j) ∈
            Set.Ioo (0 : ℝ) 1 := by
  let κ₀ := effPerm sec5Grid sec5HoteitFluid sec5Perm.K sec5Sw0
  have hκ₀ : ∀ i j, 0 < κ₀ i j := effPerm_pos sec5HoteitFluid sec5Perm.K_pos sec5Sw0
  obtain ⟨⟨ut, pw⟩, hfine, _⟩ := exists_unique_fineZeroCapSolution hκ₀ sec5Ft_integral_eq_zero
  obtain ⟨ξc, hcap, _⟩ := exists_unique_capillaryVelStep
    (pcField := fun i j ↦ hoteitCapillaryPressure (1 / 1000) (sec5Perm.K i j)
      ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 6) (sec5Sw0 i j))
    (le_refl (globalNoFlowSubmodule sec5Grid)) hκ₀ 0
  have hfine' := (isFineZeroCapSolution_iff ..).1 hfine
  have hut_ne : ut ≠ 0 := fun hut0 ↦ by
    have hdiv := divOp_eq_of_bFormOn_eq ut sec5Ft hfine'.2.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [hut0, map_zero, Pi.zero_apply, Pi.zero_apply, sec5Ft_apply] at hdiv; norm_num at hdiv
  let St : Phase → ℝ := fun _ ↦ 1 / 4
  have hSt : ∀ (α : Phase) (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2),
      0 < St α ∧ St α ≤ α.sat (sec5Sw0 i j) := fun α i j ↦ ⟨by norm_num, by
    cases α <;> simp only [St, Phase.sat_wetting, Phase.sat_nonwetting, sec5Sw0_apply] <;>
      split_ifs <;> norm_num⟩
  have htot : ∀ q : P0Space sec5Grid.fineN1 sec5Grid.fineN2,
      betaTotal sec5Grid sec5HoteitFluid (fun _ ↦ ut) ut q sec5Sw0 =
        l2PressureFormOn sec5Grid sec5Grid.fullCells sec5Ft q := fun q ↦ by
    rw [betaTotal_const_phase_eq_bFormOn]; exact hfine'.2.2.2 q
  exact ⟨fun _ ↦ ut, St, ut, ξc, hut_ne, sec5_capillary_vel_ne_zero hcap, hSt, htot,
    theorem41_peaceman_boundsPreserving _ _ _ _ _ _ _ _ hSt htot⟩

private lemma exists_unique_enrichedMultiscaleSolution_full {G : NestedGrid2D}
    (F : TwoPhaseFluid) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ₀ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ₀ p.1 p.2) (hκmax_pos : 0 < κmax)
    (hκmax : ∀ p ∈ G.fullCells, κ₀ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hinf : oversamplingDecayFactor G (spectralGap G κ₀ (auxWeight G κ₀) Jcount) ℓ *
        (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
          (spectralGap G κ₀ (auxWeight G κ₀) Jcount) /
          (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2)
    (Sw₀ Ft : P0Space G.fineN1 G.fineN2)
    {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ κ₀ (auxWeight G κ₀) Jcount)
      κ₀ (auxWeight G κ₀) Jcount Ft ums pms)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) :
    ∃! sol : RT0Space G.fineN1 G.fineN2 × P0Space G.fineN1 G.fineN2,
      IsEnrichedMultiscaleSolution G
        (enrichedVelSubmodule G (oversampledCemSubmodule G ℓ κ₀ (auxWeight G κ₀) Jcount)
          Finset.univ) κ Ft sol.1 sol.2 := by
  let w₀ := auxWeight G κ₀
  let Vms := oversampledCemSubmodule G ℓ κ₀ w₀ Jcount
  let Vtilde := enrichedVelSubmodule G Vms Finset.univ
  have hκ₀ : ∀ i j, 0 < κ₀ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hVtilde : Vtilde ≤ globalNoFlowSubmodule G := enrichedVelSubmodule_le_globalNoFlow
    ((oversampledCemSubmodule_le_divOrthSubmodule ℓ hκ₀ (auxWeight_pos G hκ₀) hJ).trans
      (divOrthSubmodule_le_globalNoFlowSubmodule G κ₀ w₀ Jcount)) _
  have hsol_u := (isMixedCemGalerkinSol_iff ..).1 hsol
  let uFeas := selectivePostprocessVel G F (fun _ ↦ ums) Sw₀ Ft κ₀ ums
  have huFeas_mem := selectivePostprocessVel_mem_enrichedVelSubmodule
    F (fun _ ↦ ums) Sw₀ Ft κ₀ hsol_u.1 (Finset.subset_univ _)
  have huFeas_div := bFormOn_selectivePostprocessVel_eq F ums Sw₀ Ft hκ₀ fun I J ↦
    hsol_u.2.2.2.2 _ (coarseIndicator_mem_auxPressureSubmodule G I J κ₀ w₀ (hJ I J))
  have hsurj : ∀ p ∈ zeroMeanSubmodule G G.fullRect,
      (∀ w ∈ Vtilde, bFormOn G G.fullCells w p = 0) → p = 0 := by
    intro p hp hb
    have hp_const : ∀ x : Fin G.coarseN1 × Fin G.coarseN2,
        ∀ c ∈ (G.coarseRect x.1 x.2).cells, p c.1 c.2 = rectMean G (G.coarseRect x.1 x.2) p := by
      intro x c hc
      have hzm0 : zeroMeanProj G (G.coarseRect x.1 x.2) p = 0 :=
        zeroMeanProj_eq_zero_of_forall_bFormOn_eq_zero fun v hv ↦ by
          rw [← bFormOn_eq_of_mem_patchBubble
            (fun _ _ ↦ G.fullCells_eq_univ ▸ Finset.mem_univ _) hv]
          exact hb v (patchBubble_le_enrichedVelSubmodule G Vms (Finset.mem_univ x) hv)
      have hval := congrFun (congrFun hzm0 c.1) c.2
      rw [zeroMeanProj_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hc h)] at hval
      exact sub_eq_zero.1 hval
    have hp_eq : p = ∑ x : Fin G.coarseN1 × Fin G.coarseN2,
        rectMean G (G.coarseRect x.1 x.2) p • coarseIndicator G x.1 x.2 := by
      ext i j; rw [Finset.sum_apply, Finset.sum_apply]
      let x₀ := (G.coarseColOfFine i, G.coarseRowOfFine j)
      have hx₀ : (i, j) ∈ (G.coarseRect x₀.1 x₀.2).cells := G.mem_coarseRect_coarseOfFine i j
      rw [Finset.sum_eq_single x₀]
      · simp [Pi.smul_apply, smul_eq_mul, coarseIndicator_apply, hx₀, hp_const x₀ (i, j) hx₀]
      · intro x _ hne; simp [Pi.smul_apply, smul_eq_mul, coarseIndicator_apply,
          Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hne.symm) hx₀]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hp_aux : p ∈ auxPressureSubmodule G κ₀ w₀ Jcount := by
      rw [hp_eq]
      exact Submodule.sum_mem _ fun x _ ↦ (auxPressureSubmodule G κ₀ w₀ Jcount).smul_mem _
        (coarseIndicator_mem_auxPressureSubmodule G x.1 x.2 κ₀ w₀ (hJ x.1 x.2))
    obtain ⟨⟨u_p, _⟩, hsol_p, _⟩ := exists_unique_oversampledCemGalerkinSol hℓ hκmin_pos hκmin
      hκmax_pos hκmax hJ hinf (mem_zeroMeanSubmodule_iff.1 hp).2
    have hsol_pu := (isMixedCemGalerkinSol_iff ..).1 hsol_p
    have hl2_0 : l2PressureFormOn G G.fullRect.cells p p = 0 := by
      rw [G.fullRect_cells, ← hsol_pu.2.2.2.2 p hp_aux]
      exact hb u_p (le_enrichedVelSubmodule G Vms Finset.univ hsol_pu.1)
    exact (l2PressureFormOn_eq_zero_iff_of_mem_rectPressure
      (mem_zeroMeanSubmodule_iff.1 hp).1).1 hl2_0
  exact exists_unique_enrichedMultiscaleSolution hVtilde hκ huFeas_mem huFeas_div hsurj

/-- **Repaired Lemma 4.5 & Repaired Theorem 4.2 Joint Non-Vacuity Witness** on `sec5Grid`,
`sec5HoteitFluid`, and `sec5Perm`, constructed unconditionally via `exists_oversamplingLevel`,
`exists_unique_oversampledCemGalerkinSol`, `exists_unique_enrichedMultiscaleSolution`, and
`exists_unique_fineZeroCapSolution`. -/
theorem sec5_repaired_theorem42_nonvacuous_witness :
    let κmin : ℝ := sec5HoteitFluid.mobMin * sec5Perm.Kmin
    let Jcount : Fin sec5Grid.coarseN1 → Fin sec5Grid.coarseN2 → ℕ := fun _ _ ↦ 1
    let Sw_H_i : P0Space _ _ := fun i _ ↦ if i.1 < 2 then 1 / 5 else 4 / 5
    let Sw_h_n : P0Space _ _ := fun i _ ↦ if i.1 < 2 then 1 / 3 else 2 / 3
    let Sw_H_n : P0Space _ _ := fun i _ ↦ if i.1 < 2 then 3 / 10 else 7 / 10
    let κiH := effPerm sec5Grid sec5HoteitFluid sec5Perm.K Sw_H_i
    let κnH := effPerm sec5Grid sec5HoteitFluid sec5Perm.K Sw_H_n
    let wiH := auxWeight sec5Grid κiH
    ∃ (ℓ : ℕ) (ums : RT0Space sec5Grid.fineN1 sec5Grid.fineN2)
      (pms : P0Space sec5Grid.fineN1 sec5Grid.fineN2)
      (uh_i : RT0Space _ _) (pw_i : P0Space _ _) (utH_i : RT0Space _ _) (pwH_i : P0Space _ _)
      (uh_n : RT0Space _ _) (pw_n : P0Space _ _) (utH_n : RT0Space _ _) (pwH_n : P0Space _ _)
      (U ε : ℝ),
      1 ≤ ℓ ∧ uh_i ≠ 0 ∧ uh_n ≠ 0 ∧ 0 < U ∧ 0 < ε ∧
      IsFineZeroCapSolution sec5Grid (effPerm sec5Grid sec5HoteitFluid sec5Perm.K sec5Sw0)
        sec5Ft uh_i pw_i ∧
      IsMixedCemGalerkinSol sec5Grid (oversampledCemSubmodule sec5Grid ℓ κiH wiH Jcount)
        κiH wiH Jcount sec5Ft ums pms ∧
      IsEnrichedMultiscaleSolution sec5Grid (enrichedVelSubmodule sec5Grid
        (oversampledCemSubmodule sec5Grid ℓ κiH wiH Jcount) Finset.univ) κiH sec5Ft utH_i pwH_i ∧
      IsFineZeroCapSolution sec5Grid (effPerm sec5Grid sec5HoteitFluid sec5Perm.K Sw_h_n)
        sec5Ft uh_n pw_n ∧
      IsEnrichedMultiscaleSolution sec5Grid (enrichedVelSubmodule sec5Grid
        (oversampledCemSubmodule sec5Grid ℓ κiH wiH Jcount) Finset.univ) κnH sec5Ft utH_n pwH_n ∧
      darcyNormOn sec5Grid sec5Grid.fullCells κiH (uh_i - utH_i) ≤
        (1 + (Real.sqrt 2)⁻¹) *
          (sec5Grid.coarseMeshSize / Real.sqrt (spectralGap sec5Grid κiH wiH Jcount)) *
          (Real.sqrt κmin)⁻¹ * l2PressureNormOn sec5Grid sec5Grid.fullCells sec5Ft +
        (sec5HoteitFluid.lipTotalMob / sec5HoteitFluid.mobMin) * U * (Real.sqrt κmin)⁻¹ *
          l2PressureNormOn sec5Grid sec5Grid.fullCells (sec5Sw0 - Sw_H_i) ∧
      darcyNormOn sec5Grid sec5Grid.fullCells κnH (uh_n - utH_n) ≤
        thm42AdaptiveConst sec5HoteitFluid * U * ε +
        thm42CoarseConst sec5HoteitFluid *
          (sec5Grid.coarseMeshSize / Real.sqrt (spectralGap sec5Grid κiH wiH Jcount)) *
          κInvL2Norm sec5Grid κiH sec5Ft +
        thm42SatConst sec5HoteitFluid * (Real.sqrt κmin)⁻¹ * U *
          (l2PressureNormOn sec5Grid sec5Grid.fullCells (Sw_h_n - Sw_H_n) +
            l2PressureNormOn sec5Grid sec5Grid.fullCells (sec5Sw0 - Sw_H_i)) := by
  intro κmin Jcount Sw_H_i Sw_h_n Sw_H_n κiH κnH wiH
  let κmax : ℝ := sec5HoteitFluid.mobMax * sec5Perm.Kmax
  have hκmin_pos : 0 < κmin := mul_pos sec5HoteitFluid.mobMin_pos sec5Perm.Kmin_pos
  have hκmax_pos : 0 < κmax := mul_pos sec5HoteitFluid.mobMax_pos sec5Perm.Kmax_pos
  have hJ : ∀ I J, 1 ≤ Jcount I J := fun _ _ ↦ le_rfl
  have hIcc : ∀ a b : ℝ, 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 →
      ∀ (i : Fin sec5Grid.fineN1) (_ : Fin sec5Grid.fineN2),
        (if i.1 < 2 then a else b) ∈ Set.Icc (0 : ℝ) 1 :=
    fun a b ha hb i _ ↦ by split_ifs <;> [exact ha; exact hb]
  have hSw0 : ∀ i j, sec5Sw0 i j ∈ Set.Icc (0 : ℝ) 1 :=
    fun i j ↦ Set.Ioo_subset_Icc_self (sec5Sw0_mem_Ioo i j)
  have hSwHi := hIcc (1 / 5) (4 / 5) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hSwhn := hIcc (1 / 3) (2 / 3) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hSwHn := hIcc (3 / 10) (7 / 10) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hκiH_pos := effPerm_pos sec5HoteitFluid sec5Perm.K_pos Sw_H_i
  have hκnH_pos := effPerm_pos sec5HoteitFluid sec5Perm.K_pos Sw_H_n
  have hκmin_eff : ∀ S : P0Space sec5Grid.fineN1 sec5Grid.fineN2,
      (∀ i j, S i j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i j, κmin ≤ effPerm sec5Grid sec5HoteitFluid sec5Perm.K S i j :=
    fun S hS i j ↦ (effPerm_bounds sec5Grid sec5HoteitFluid sec5Perm hS i j).1
  have hκiH_min : ∀ p ∈ sec5Grid.fullCells, κmin ≤ κiH p.1 p.2 :=
    fun p _ ↦ hκmin_eff Sw_H_i hSwHi p.1 p.2
  have hκiH_max : ∀ p ∈ sec5Grid.fullCells, κiH p.1 p.2 ≤ κmax :=
    fun p _ ↦ (effPerm_bounds sec5Grid sec5HoteitFluid sec5Perm hSwHi p.1 p.2).2
  obtain ⟨ℓ, hℓ, hbounds⟩ := exists_oversamplingLevel sec5Grid hκmin_pos hκmax_pos
    (spectralGap_pos hκiH_pos (auxWeight_pos sec5Grid hκiH_pos) hJ)
  obtain ⟨hinf, hloc⟩ := hbounds ℓ le_rfl
  obtain ⟨⟨ums, pms⟩, hsol, _⟩ := exists_unique_oversampledCemGalerkinSol hℓ hκmin_pos
    hκiH_min hκmax_pos hκiH_max hJ hinf sec5Ft_integral_eq_zero
  obtain ⟨⟨uh_i, pw_i⟩, hfine_i, _⟩ := exists_unique_fineZeroCapSolution
    (effPerm_pos sec5HoteitFluid sec5Perm.K_pos sec5Sw0) sec5Ft_integral_eq_zero
  obtain ⟨⟨uh_n, pw_n⟩, hfine_n, _⟩ := exists_unique_fineZeroCapSolution
    (effPerm_pos sec5HoteitFluid sec5Perm.K_pos Sw_h_n) sec5Ft_integral_eq_zero
  obtain ⟨⟨utH_i, pwH_i⟩, henr_i, _⟩ := exists_unique_enrichedMultiscaleSolution_full
    sec5HoteitFluid hℓ hκmin_pos hκiH_min hκmax_pos hκiH_max hJ hinf Sw_H_i sec5Ft hsol hκiH_pos
  obtain ⟨⟨utH_n, pwH_n⟩, henr_n, _⟩ := exists_unique_enrichedMultiscaleSolution_full
    sec5HoteitFluid hℓ hκmin_pos hκiH_min hκmax_pos hκiH_max hJ hinf Sw_H_i sec5Ft hsol hκnH_pos
  have huh_ne : ∀ (u : RT0Space sec5Grid.fineN1 sec5Grid.fineN2) (p κ : P0Space _ _),
      IsFineZeroCapSolution sec5Grid κ sec5Ft u p → u ≠ 0 := fun u p κ hf h0 ↦ by
    have hd := divOp_eq_of_bFormOn_eq u sec5Ft
      ((isFineZeroCapSolution_iff ..).1 hf).2.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [h0, map_zero, Pi.zero_apply, Pi.zero_apply, sec5Ft_apply] at hd; norm_num at hd
  have huh_i_ne := huh_ne uh_i pw_i _ hfine_i; have huh_n_ne := huh_ne uh_n pw_n _ hfine_n
  let U := max (linfVelNorm sec5Grid uh_i) (linfVelNorm sec5Grid uh_n)
  have hUi := le_max_left (linfVelNorm sec5Grid uh_i) (linfVelNorm sec5Grid uh_n)
  have hUn := le_max_right (linfVelNorm sec5Grid uh_i) (linfVelNorm sec5Grid uh_n)
  have hU_pos : 0 < U := by
    have hda := darcyNormSqOn_pos_of_mem_patchBubble
      (effPerm_pos sec5HoteitFluid sec5Perm.K_pos sec5Sw0)
      (mem_globalNoFlowSubmodule_iff_patchBubble.1 ((isFineZeroCapSolution_iff ..).1 hfine_i).1)
      huh_i_ne
    by_contra hle; push Not at hle
    have hlinf0 := le_antisymm (hUi.trans hle) (linfVelNorm_nonneg sec5Grid uh_i)
    refine hda.ne' (darcyNormSqOn_eq _ _ _ _ ▸ darcyFormOn_def _ _ _ _ _ ▸
      sec5Grid.fullRect_cells ▸ Finset.sum_eq_zero fun p _ ↦ ?_)
    have hle_c := cellFluxInner_self_le_area_mul_sq_linfVelNorm sec5Grid p.1 p.2 uh_i
    rw [hlinf0, sq, mul_zero, mul_zero] at hle_c
    rw [le_antisymm hle_c (cellFluxInner_self_nonneg sec5Grid p.1 p.2 uh_i), mul_zero]
  let ε := adaptiveIndicator sec5Grid κiH κnH + 1 / 10
  have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num)
    (le_add_of_nonneg_left (adaptiveIndicator_nonneg sec5Grid κiH κnH))
  exact ⟨ℓ, ums, pms, uh_i, pw_i, utH_i, pwH_i, uh_n, pw_n, utH_n, pwH_n, U, ε,
    hℓ, huh_i_ne, huh_n_ne, hU_pos, hε_pos, hfine_i, hsol, henr_i, hfine_n, henr_n,
    repaired_lemma45_l2 (A_i := Finset.univ) hℓ sec5HoteitFluid ums sec5Perm.K_pos hκmin_pos
      hκiH_min hκmax_pos hκiH_max hJ hinf hloc sec5Ft_integral_eq_zero hSw0 hSwHi hfine_i hsol
      (Finset.subset_univ _) hUi henr_i,
    repaired_theorem42_of_tol (A_i := Finset.univ) hℓ sec5HoteitFluid ums sec5Perm.K_pos
      hκmin_pos hκiH_min hκmax_pos hκiH_max hJ hinf hloc sec5Ft_integral_eq_zero hSw0 hSwHi
      hfine_i hsol (Finset.subset_univ _) hUi (hκmin_eff sec5Sw0 hSw0)
      (hκmin_eff Sw_h_n hSwhn) (hκmin_eff Sw_H_n hSwHn) hSwhn hSwHn hfine_n Finset.Subset.rfl
      henr_n hUn (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1 / 10))⟩

/-! ### 3. Case-1 Counterexamples for Literal Printed Paper Claims -/

/-- **Case-1 Disproof of Literal Lemma 4.2**: re-exports and lifts the bare nonpositive sink
refutation `not_lemma42_bare_nonpos_sink` and Hoteit–Firoozabadi quadratic Corey Peaceman-sink
refutation `not_lemma42_lower_bound_sec5HoteitFluid` to `P0Space` fields on `sec5Grid`. -/
theorem sec5_lemma42_counterexamples :
    (((0 : ℝ) ≤ 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        ¬ ∃ l₁ > (0 : ℝ), l₁ * (1 / 2) ≤ |(0 : ℝ)|) ∧
      ((-1 : ℝ) ≤ 0 ∧ ¬ ∃ l₂ > (0 : ℝ), ∀ Sα ∈ Set.Ioo (0 : ℝ) 1, |(-1 : ℝ)| ≤ l₂ * Sα)) ∧
    (¬ ∃ l₁ > 0, ∀ Sw ∈ Set.Ioo (0 : ℝ) 1,
      l₁ * Sw ≤ |sec5HoteitFluid.peacemanSink .wetting (-1) Sw|) ∧
    (¬ ∃ l₁ > 0, ∀ Sw : P0Space sec5Grid.fineN1 sec5Grid.fineN2,
      (∀ i j, Sw i j ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ i j, l₁ * Sw i j ≤ |sec5HoteitFluid.peacemanSink .wetting (-1) (Sw i j)|) :=
  ⟨not_lemma42_bare_nonpos_sink, not_lemma42_lower_bound_sec5HoteitFluid, fun ⟨l₁, hl₁, hg⟩ ↦
    not_lemma42_lower_bound_sec5HoteitFluid ⟨l₁, hl₁, fun sw hsw ↦
      hg (fun _ _ ↦ sw) (fun _ _ ↦ hsw) ⟨0, by decide⟩ ⟨0, by decide⟩⟩⟩

/-- Uniform reference saturation `Sw ≡ 1 / 2` on `sec5Grid`. -/
def sec5HalfSat : P0Space sec5Grid.fineN1 sec5Grid.fineN2 := fun _ _ ↦ 1 / 2

@[simp] theorem sec5HalfSat_apply : ∀ i j, sec5HalfSat i j = 1 / 2 := fun _ _ ↦ by rfl

/-- Nonzero source on `sec5Grid` having zero integral on every coarse cell (`+1` at `(0, 0)`,
`-1` at `(1, 0)`, `0` elsewhere). -/
def sec5CoarseZeroMeanFt : P0Space sec5Grid.fineN1 sec5Grid.fineN2 :=
  fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0

@[simp] theorem sec5CoarseZeroMeanFt_apply (i : Fin sec5Grid.fineN1) (j : Fin sec5Grid.fineN2) :
    sec5CoarseZeroMeanFt i j = if i.1 = 0 ∧ j.1 = 0 then 1
      else if i.1 = 1 ∧ j.1 = 0 then -1 else 0 := by rfl

theorem sec5CoarseZeroMeanFt_ne_zero : sec5CoarseZeroMeanFt ≠ 0 := fun h0 ↦ by
  have hv := congrFun (congrFun h0 ⟨0, by decide⟩) ⟨0, by decide⟩; simp at hv

theorem sec5CoarseZeroMeanFt_coarse_integral (I : Fin sec5Grid.coarseN1)
    (J : Fin sec5Grid.coarseN2) :
    rectIntegral sec5Grid (sec5Grid.coarseRect I J) sec5CoarseZeroMeanFt = 0 := by
  have hcells : (sec5Grid.coarseRect I J).cells =
      Finset.univ.filter (· ∈ (sec5Grid.coarseRect I J).cells) := (Finset.filter_univ_mem _).symm
  rw [rectIntegral_def, hcells, Finset.sum_filter, sum_sec5_prod]
  fin_cases I <;> fin_cases J <;> simp only [FineSubRect.mem_cells_iff, sec5Grid.coarseRect_i0,
    sec5Grid.coarseRect_i1, sec5Grid.coarseRect_j0, sec5Grid.coarseRect_j1, sec5Grid_subN1,
    sec5Grid_subN2, sec5Grid_cellArea, sec5CoarseZeroMeanFt_apply, Fin.sum_univ_four] <;> norm_num

private lemma darcyNormOn_smul_perm {G : NestedGrid2D} (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    {κ : P0Space G.fineN1 G.fineN2} {c : ℝ} (hc : 0 < c) (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T (fun i j ↦ c * κ i j) u = (Real.sqrt c)⁻¹ * darcyNormOn G T κ u := by
  rw [darcyNormOn_def, darcyNormOn_def, darcyNormSqOn_eq, darcyNormSqOn_eq, show
    darcyFormOn G T (fun i j ↦ c * κ i j) u u = c⁻¹ * darcyFormOn G T κ u u from by
      rw [darcyFormOn_def, darcyFormOn_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_inv, mul_assoc],
    Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv]

private lemma mixedDarcyVel_smul_perm {G : NestedGrid2D} (S : FineSubRect G)
    {κ f : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hf : rectIntegral G S f = 0)
    {c : ℝ} (hc : 0 < c) : mixedDarcyVel G S (fun i j ↦ c * κ i j) f = mixedDarcyVel G S κ f := by
  refine (eq_mixedDarcy_of_equations (fun i j ↦ mul_pos hc (hκ i j)) f
    (mixedDarcyVel_mem_patchBubble G S κ f)
    ((zeroMeanSubmodule G S).smul_mem c⁻¹ (mixedDarcyPress_mem_zeroMean G S κ f))
    (fun v hv ↦ ?_) (fun q _ ↦ bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hf q)).1.symm
  rw [show darcyFormOn G S.cells (fun i j ↦ c * κ i j) (mixedDarcyVel G S κ f) v =
      c⁻¹ * darcyFormOn G S.cells κ (mixedDarcyVel G S κ f) v from by
    rw [darcyFormOn_def, darcyFormOn_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_inv, mul_assoc]]
  rw [bFormOn_smul_right, sub_eq_zero.1 (darcyFormOn_mixedDarcyVel_eq hκ f hv), sub_self]

private lemma l2PressureFormOn_coarseIndicator_eq_rectIntegral {G : NestedGrid2D}
    (Ft : P0Space G.fineN1 G.fineN2) (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    l2PressureFormOn G G.fullCells Ft (coarseIndicator G I J) =
      rectIntegral G (G.coarseRect I J) Ft := by
  rw [l2PressureFormOn_def, rectIntegral_def, G.fullCells_eq_univ,
    ← Finset.sum_subset (Finset.subset_univ (G.coarseRect I J).cells)]
  · exact Finset.sum_congr rfl fun c hc ↦ by simp [coarseIndicator_apply, hc]
  · intro c _ hnot; simp [coarseIndicator_apply, hnot]

/-- **Case-1 Disproof of Unweighted Postprocessing `(4.28)`**: on `sec5Grid` (`2 × 2` coarse,
`4 × 4` fine) with `sec5HoteitFluid`, `Sw ≡ 1 / 2`, `sec5CoarseZeroMeanFt` (so `ums = 0` lies in
`oversampledCemSubmodule` and `divOrthSubmodule` and satisfies coarse-block mass conservation), and
uniform permeability `K₀ c := fun _ _ ↦ c` (`c > 0`), for every `C : ℝ` there exist `c > 0` and
`ℓ ≥ 1` such that `darcyNormOn sec5Grid sec5Grid.fullCells κ_c (selectivePostprocessVel ... 0 - 0)
> C * sec5Grid.coarseMeshSize * l2PressureNormOn sec5Grid sec5Grid.fullCells Ft`. -/
theorem not_unweighted_postprocessing_bound :
    let Jcount : Fin sec5Grid.coarseN1 → Fin sec5Grid.coarseN2 → ℕ := fun _ _ ↦ 1
    ∀ C : ℝ, ∃ c > (0 : ℝ), ∃ ℓ ≥ 1,
      let κ := effPerm sec5Grid sec5HoteitFluid (fun _ _ ↦ c) sec5HalfSat
      (0 : RT0Space sec5Grid.fineN1 sec5Grid.fineN2) ∈
        oversampledCemSubmodule sec5Grid ℓ κ (auxWeight sec5Grid κ) Jcount ∧
      (0 : RT0Space sec5Grid.fineN1 sec5Grid.fineN2) ∈
        divOrthSubmodule sec5Grid κ (auxWeight sec5Grid κ) Jcount ∧
      (∀ I J, bFormOn sec5Grid sec5Grid.fullCells 0 (coarseIndicator sec5Grid I J) =
        l2PressureFormOn sec5Grid sec5Grid.fullCells sec5CoarseZeroMeanFt
          (coarseIndicator sec5Grid I J)) ∧
      darcyNormOn sec5Grid sec5Grid.fullCells κ
          (selectivePostprocessVel sec5Grid sec5HoteitFluid (fun _ ↦ 0)
            sec5HalfSat sec5CoarseZeroMeanFt κ 0 - 0) >
        C * sec5Grid.coarseMeshSize *
          l2PressureNormOn sec5Grid sec5Grid.fullCells sec5CoarseZeroMeanFt := by
  intro Jcount C
  let κ₁ := effPerm sec5Grid sec5HoteitFluid (fun _ _ ↦ (1 : ℝ)) sec5HalfSat
  have hκ₁ := effPerm_pos sec5HoteitFluid (fun _ _ ↦ zero_lt_one) sec5HalfSat
  let u₁ := selectivePostprocessVel sec5Grid sec5HoteitFluid (fun _ ↦ 0)
    sec5HalfSat sec5CoarseZeroMeanFt κ₁ 0
  have hu₁_mem : u₁ ∈ globalNoFlowSubmodule sec5Grid := by
    dsimp only [u₁]; rw [selectivePostprocessVel_def]
    exact (globalNoFlowSubmodule sec5Grid).add_mem (globalNoFlowSubmodule sec5Grid).zero_mem
      (Submodule.sum_mem _ fun K _ ↦ patchBubbleSubmodule_le_globalNoFlowSubmodule sec5Grid
        (sec5Grid.coarseRect K.1 K.2)
        (localPostprocessCorr_mem_patchBubble sec5Grid κ₁ 0 sec5CoarseZeroMeanFt K.1 K.2))
  have hbal : ∀ I J, bFormOn sec5Grid sec5Grid.fullCells 0 (coarseIndicator sec5Grid I J) =
      l2PressureFormOn sec5Grid sec5Grid.fullCells sec5CoarseZeroMeanFt
        (coarseIndicator sec5Grid I J) := fun I J ↦ by
    rw [bFormOn_zero_left, l2PressureFormOn_coarseIndicator_eq_rectIntegral,
      sec5CoarseZeroMeanFt_coarse_integral]
  have hu₁_ne : u₁ ≠ 0 := fun hu0 ↦ by
    have hdiv := selectivePostprocessVel_divOp_eq sec5HoteitFluid 0 sec5HalfSat
      sec5CoarseZeroMeanFt hκ₁ hbal ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [show selectivePostprocessVel sec5Grid sec5HoteitFluid (fun _ ↦ 0) sec5HalfSat
      sec5CoarseZeroMeanFt κ₁ 0 = u₁ from rfl, hu0, map_zero] at hdiv
    simp [sec5CoarseZeroMeanFt_apply] at hdiv
  have hd_pos : 0 < darcyNormOn sec5Grid sec5Grid.fullCells κ₁ u₁ := by
    rw [darcyNormOn_def, Real.sqrt_pos, ← sec5Grid.fullRect_cells]
    exact darcyNormSqOn_pos_of_mem_patchBubble hκ₁
      (mem_globalNoFlowSubmodule_iff_patchBubble.1 hu₁_mem) hu₁_ne
  have hFt_pos : 0 < l2PressureNormOn sec5Grid sec5Grid.fullCells sec5CoarseZeroMeanFt := by
    refine lt_of_le_of_ne (l2PressureNormOn_nonneg _ _ _) fun h0 ↦ sec5CoarseZeroMeanFt_ne_zero ?_
    exact (l2PressureFormOn_eq_zero_iff_of_mem_rectPressure (by
      rw [rectPressureSubmodule_fullRect]; exact Submodule.mem_top)).1
      (by rw [sec5Grid.fullRect_cells, ← sq_l2PressureNormOn, ← h0]; ring)
  let d := darcyNormOn sec5Grid sec5Grid.fullCells κ₁ u₁
  let B := max C 1 * sec5Grid.coarseMeshSize *
    l2PressureNormOn sec5Grid sec5Grid.fullCells sec5CoarseZeroMeanFt
  have hB_pos : 0 < B := mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
    sec5Grid.coarseMeshSize_pos) hFt_pos
  let c := (d / (2 * B)) ^ 2; have hc_pos : 0 < c := by positivity
  let κ := effPerm sec5Grid sec5HoteitFluid (fun _ _ ↦ c) sec5HalfSat
  have hκ_pos := effPerm_pos sec5HoteitFluid (fun _ _ ↦ hc_pos) sec5HalfSat
  obtain ⟨ℓ, hℓ, _⟩ := exists_oversamplingLevel sec5Grid
    (mul_pos sec5HoteitFluid.mobMin_pos hc_pos) (mul_pos sec5HoteitFluid.mobMax_pos hc_pos)
    (spectralGap_pos hκ_pos (auxWeight_pos sec5Grid hκ_pos) (fun _ _ ↦ le_rfl))
  refine ⟨c, hc_pos, ℓ, hℓ, Submodule.zero_mem _, Submodule.zero_mem _, hbal, ?_⟩
  have hκ_eq : κ = fun i j ↦ c * κ₁ i j := by funext i j; simp only [κ, κ₁, effPerm_apply]; ring
  have hpost_eq : selectivePostprocessVel sec5Grid sec5HoteitFluid (fun _ ↦ 0)
      sec5HalfSat sec5CoarseZeroMeanFt κ 0 = u₁ := by
    dsimp only [u₁]; rw [selectivePostprocessVel_def, selectivePostprocessVel_def, hκ_eq]
    congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [localPostprocessCorr_def, localPostprocessCorr_def, show localResidualField sec5Grid 0
      sec5CoarseZeroMeanFt = sec5CoarseZeroMeanFt from by funext i j; simp]
    exact mixedDarcyVel_smul_perm (sec5Grid.coarseRect K.1 K.2) hκ₁
      (sec5CoarseZeroMeanFt_coarse_integral K.1 K.2) hc_pos
  have hval : (Real.sqrt c)⁻¹ * d = 2 * B := by
    rw [Real.sqrt_sq (by positivity), inv_div]; exact div_mul_cancel₀ (2 * B) hd_pos.ne'
  have hCB : C * sec5Grid.coarseMeshSize *
      l2PressureNormOn sec5Grid sec5Grid.fullCells sec5CoarseZeroMeanFt ≤ B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1)
      sec5Grid.coarseMeshSize_pos.le) hFt_pos.le
  rw [show selectivePostprocessVel sec5Grid sec5HoteitFluid (fun _ ↦ 0) sec5HalfSat
      sec5CoarseZeroMeanFt κ 0 - 0 = u₁ from by rw [sub_zero, hpost_eq],
    show effPerm sec5Grid sec5HoteitFluid (fun _ _ ↦ c) sec5HalfSat = fun i j ↦ c * κ₁ i j
      from hκ_eq,
    darcyNormOn_smul_perm sec5Grid.fullCells hc_pos u₁]
  linarith

private def pointSmoothCells (G : NestedGrid2D) : Fin 2 → Finset (Fin G.fineN1 × Fin G.fineN2) :=
  fun _ ↦ G.fullCells.erase (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩)

private def pointFrontSat (G : NestedGrid2D) : Fin 2 → P0Space G.fineN1 G.fineN2 :=
  fun n i j ↦ if n = 1 ∧ i.1 = 0 ∧ j.1 = 0 then 1 else 0

private lemma pointFront_props (G : NestedGrid2D) {δh : ℝ}
    (harea : G.cellArea ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩ = δh) :
    let Gcells := pointSmoothCells G; let Sw_h := pointFrontSat G
    (∀ n i j, Sw_h n i j ∈ Set.Icc (0 : ℝ) 1) ∧ Sw_h 0 = 0 ∧
    (∀ n, ∑ p ∈ G.fullCells \ Gcells n, G.cellArea p.1 p.2 = δh) ∧
    l2PressureNormOn G (Gcells 1) (Sw_h 1 - 0) = 0 ∧
    l2PressureNormOn G (G.fullCells \ Gcells 1) (Sw_h 1 - 0) = Real.sqrt δh ∧
    l2PressureNormOn G G.fullCells (Sw_h 1 - 0) = Real.sqrt δh := by
  let p₀ : Fin G.fineN1 × Fin G.fineN2 := (⟨0, G.fineN1_pos⟩, ⟨0, G.fineN2_pos⟩)
  let Gcells := pointSmoothCells G; let Sw_h := pointFrontSat G
  have hfront : ∀ n, G.fullCells \ Gcells n = {p₀} := fun n ↦ by
    dsimp only [Gcells, pointSmoothCells]; rw [G.fullCells_eq_univ, Finset.erase_eq]
    exact Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr (Finset.mem_univ p₀))
  have hzero : ∀ p : Fin G.fineN1 × Fin G.fineN2, p ≠ p₀ → (Sw_h 1 - 0) p.1 p.2 = 0 :=
    fun p hne ↦ by
      have hnot : ¬ (p.1.1 = 0 ∧ p.2.1 = 0) :=
        fun ⟨h1, h2⟩ ↦ hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp [Sw_h, pointFrontSat, hnot]
  have hone : (Sw_h 1 - 0) p₀.1 p₀.2 = 1 := by simp [Sw_h, pointFrontSat, p₀]
  refine ⟨fun n i j ↦ by dsimp [Sw_h, pointFrontSat]; split_ifs <;> norm_num,
    by ext i j; simp [pointFrontSat], fun n ↦ by rw [hfront n, Finset.sum_singleton, harea],
    by rw [l2PressureNormOn_def, l2PressureFormOn_def, Finset.sum_eq_zero fun p hp ↦ by
        rw [hzero p (Finset.ne_of_mem_erase hp), mul_zero], Real.sqrt_zero],
    by rw [l2PressureNormOn_def, l2PressureFormOn_def, hfront 1, Finset.sum_singleton,
        hone, mul_one, mul_one, harea], ?_⟩
  rw [l2PressureNormOn_def, l2PressureFormOn_def, G.fullCells_eq_univ, Finset.sum_eq_single p₀]
  · rw [hone, mul_one, mul_one, harea]
  · intro p _ hne; rw [hzero p hne, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ p₀) h

/-- **Case-1 Disproof of Un-repaired Theorem 4.3 Without Outer `+\delta_h^{1/2}`**: for ANY
`C₁' > 0`, `A_vel ≥ 0`, `C_δ ≥ 0`, and `δh > 0`, there exist `G : NestedGrid2D`, `Nsteps = 1`,
`Δt > 0`, `Sw_h`, `Sw_H` in `[0, 1]` with `Sw_h 0 = Sw_H 0`, smooth cell sets `Gcells` with front
area `∑ p ∈ G.fullCells \ Gcells n, G.cellArea p.1 p.2 ≤ δh`, and `E_G` satisfying the Grönwall
bound `E_G 1 ≤ ((Real.exp (C₁' * Δt) - 1) / C₁') * (A_vel + C_δ * Real.sqrt δh)`, yet the
front-layer saturation error equals `Real.sqrt δh` and
`l2PressureNormOn G G.fullCells (Sw_h 1 - Sw_H 1) >
  ((Real.exp (C₁' * Δt) - 1) / C₁') * (A_vel + C_δ * Real.sqrt δh)`. -/
theorem not_unrepaired_theorem43_without_outer_sqrt_delta
    {C₁' A_vel C_δ δh : ℝ} (hC₁ : 0 < C₁') (hA : 0 ≤ A_vel) (hCδ : 0 ≤ C_δ) (hδh : 0 < δh) :
    ∃ (G : NestedGrid2D) (Nsteps : ℕ) (Δt : ℝ)
      (Sw_h Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2)
      (Gcells : Fin (Nsteps + 1) → Finset (Fin G.fineN1 × Fin G.fineN2))
      (E_G : Fin (Nsteps + 1) → ℝ),
      Nsteps = 1 ∧ 0 < Δt ∧
      (∀ n i j, Sw_h n i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n i j, Sw_H n i j ∈ Set.Icc (0 : ℝ) 1) ∧
      Sw_h 0 = Sw_H 0 ∧
      (∀ n, ∑ p ∈ G.fullCells \ Gcells n, G.cellArea p.1 p.2 ≤ δh) ∧
      (∀ n, E_G n = l2PressureNormOn G (Gcells n) (Sw_h n - Sw_H n)) ∧
      E_G 1 ≤ ((Real.exp (C₁' * Δt) - 1) / C₁') * (A_vel + C_δ * Real.sqrt δh) ∧
      l2PressureNormOn G (G.fullCells \ Gcells 1) (Sw_h 1 - Sw_H 1) = Real.sqrt δh ∧
      l2PressureNormOn G G.fullCells (Sw_h 1 - Sw_H 1) >
        ((Real.exp (C₁' * Δt) - 1) / C₁') * (A_vel + C_δ * Real.sqrt δh) := by
  let G : NestedGrid2D :=
    { coarseN1 := 2, coarseN1_pos := by decide, coarseN2 := 2, coarseN2_pos := by decide,
      subN1 := 2, subN1_pos := by decide, subN2 := 2, subN2_pos := by decide,
      fineWidth1 := fun _ ↦ Real.sqrt δh, fineWidth1_pos := fun _ ↦ Real.sqrt_pos.mpr hδh,
      fineWidth2 := fun _ ↦ Real.sqrt δh, fineWidth2_pos := fun _ ↦ Real.sqrt_pos.mpr hδh,
      isDirichlet := fun _ _ ↦ false }
  obtain ⟨hIcc, hinit, harea_eq, hEG1, hfront_eq, hfull_eq⟩ :=
    pointFront_props G (G.cellArea_def _ _ ▸ Real.mul_self_sqrt hδh.le)
  let B := A_vel + C_δ * Real.sqrt δh; have hs_pos : 0 < Real.sqrt δh := Real.sqrt_pos.mpr hδh
  let Δt := Real.log (1 + C₁' * Real.sqrt δh / (B + 1)) / C₁'
  have hexp_eq : (Real.exp (C₁' * Δt) - 1) / C₁' = Real.sqrt δh / (B + 1) := by
    rw [show C₁' * Δt = Real.log (1 + C₁' * Real.sqrt δh / (B + 1)) from by
        dsimp only [Δt]; field_simp [hC₁.ne'],
      Real.exp_log (by positivity)]; field_simp [hC₁.ne']; ring
  refine ⟨G, 1, Δt, pointFrontSat G, 0, pointSmoothCells G,
    fun n ↦ l2PressureNormOn G (pointSmoothCells G n) (pointFrontSat G n - 0), rfl,
    div_pos (Real.log_pos (lt_add_of_pos_right 1 (by positivity))) hC₁, hIcc,
    fun _ _ _ ↦ by norm_num, hinit, fun n ↦ (harea_eq n).le, fun _ ↦ rfl,
    by dsimp only; rw [hEG1, hexp_eq]; positivity, hfront_eq, ?_⟩
  change ((Real.exp (C₁' * Δt) - 1) / C₁') * B <
    l2PressureNormOn G G.fullCells (pointFrontSat G 1 - 0)
  rw [hfull_eq, hexp_eq]
  calc (Real.sqrt δh / (B + 1)) * B = Real.sqrt δh * (B / (B + 1)) := by ring
    _ < Real.sqrt δh * 1 :=
      mul_lt_mul_of_pos_left ((div_lt_one (by linarith [show 0 ≤ B from by positivity])).2
        (by linarith)) hs_pos
    _ = Real.sqrt δh := mul_one _

/-- Explicit `sec5Grid` realization (`δh = 1 / 16`) where for any arbitrarily small `Δt > 0`,
the front-layer saturation error equals `Real.sqrt (1 / 16)` while the smooth-region error
vanishes. -/
theorem sec5_frontLayer_sqrt_delta_realization :
    ∃ (Gcells : Fin 2 → Finset (Fin sec5Grid.fineN1 × Fin sec5Grid.fineN2))
      (Sw_h Sw_H : Fin 2 → P0Space sec5Grid.fineN1 sec5Grid.fineN2),
      (∀ n, ∑ p ∈ sec5Grid.fullCells \ Gcells n, sec5Grid.cellArea p.1 p.2 = 1 / 16) ∧
      (∀ n i j, Sw_h n i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n i j, Sw_H n i j ∈ Set.Icc (0 : ℝ) 1) ∧
      Sw_h 0 = Sw_H 0 ∧
      ∀ Δt > (0 : ℝ),
        l2PressureNormOn sec5Grid (Gcells 1) (Sw_h 1 - Sw_H 1) = 0 ∧
        l2PressureNormOn sec5Grid (sec5Grid.fullCells \ Gcells 1) (Sw_h 1 - Sw_H 1) =
          Real.sqrt (1 / 16) := by
  obtain ⟨hIcc, hinit, harea_eq, hsmooth, hfront, _⟩ :=
    pointFront_props sec5Grid (sec5Grid_cellArea _ _)
  exact ⟨pointSmoothCells sec5Grid, pointFrontSat sec5Grid, 0, harea_eq, hIcc,
    fun _ _ _ ↦ by norm_num, hinit, fun _ _ ↦ ⟨hsmooth, hfront⟩⟩

end Papers.arxiv_2607_15063
