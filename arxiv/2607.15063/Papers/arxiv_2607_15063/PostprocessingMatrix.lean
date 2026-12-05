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

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.SpectralFortin
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2607_15063.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Local Postprocessing, Enriched Darcy Well-Posedness, and Matrix–Vector Equivalence

This module formalizes initial-time/zero-capillary reductions, residual-driven selective
coarse-block postprocessing, enriched mixed Darcy well-posedness and optimality, and matrix–vector
discretization equivalences for the multiscale P-IMPES scheme under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15063.betaPhase_initial_uniform`,
  `Papers.arxiv_2607_15063.betaCap_initial_uniform`,
  `Papers.arxiv_2607_15063.finePIMPES_zero_cap_isFineZeroCapSolution`,
  `Papers.arxiv_2607_15063.postprocessedStep_zero_cap_isEnrichedMultiscaleSolution`:
  initial-time uniform-saturation and zero-capillary reductions.
* `Papers.arxiv_2607_15063.localResidualField`,
  `Papers.arxiv_2607_15063.localPostprocessCorr`,
  `Papers.arxiv_2607_15063.selectivePostprocessVel`,
  `Papers.arxiv_2607_15063.bFormOn_selectivePostprocessVel_eq`,
  `Papers.arxiv_2607_15063.exists_unique_enrichedMultiscaleSolution`,
  `Papers.arxiv_2607_15063.darcyNormOn_fine_sub_enriched_le`:
  selective coarse-block postprocessing, enriched Darcy well-posedness, and Darcy optimality.
* `Papers.arxiv_2607_15063.CellIdx`, `Papers.arxiv_2607_15063.EdgeIdx`,
  `Papers.arxiv_2607_15063.velMapMatrix`, `Papers.arxiv_2607_15063.pressMapMatrix`,
  `Papers.arxiv_2607_15063.isCapillaryVelStep_iff_matrixEq`,
  `Papers.arxiv_2607_15063.isMultiscaleStep_iff_matrixEq`,
  `Papers.arxiv_2607_15063.isMultiscaleStep_iff_lagrangeMatrixEq`,
  `Papers.arxiv_2607_15063.pimpesSatUpdate_iff_matrixEq`:
  fine-grid bases, multiscale mapping matrices, and variational–algebraic equivalences.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Sections 2.2, 3, and 4.3
  (lines 198–203, 386–615, 870–883).
-/

public section

noncomputable section

open FiniteElement.MixedCEM
open scoped Matrix

namespace Papers.arxiv_2607_15063

/-! ### 1. Initial-Time & Zero-Capillary Reductions -/

/-- Explicit cellwise divergence-integral form of `betaPhase` at uniform saturation
$S_w^0 \equiv s_0$. -/
theorem betaPhase_initial_uniform (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) (s₀ : ℝ) :
    betaPhase G F uPhase α v q (fun _ _ ↦ s₀) =
      ∑ p ∈ G.fullCells,
        G.cellArea p.1 p.2 * F.fracFlow α s₀ * q p.1 p.2 * RT0Space.divOp G v p.1 p.2 := by
  rw [betaPhase_const_sat, bFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Explicit cellwise divergence-integral form of `betaCap` at uniform saturation
$S_w^0 \equiv s_0$. -/
theorem betaCap_initial_uniform (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) (s₀ : ℝ) :
    betaCap G F uPhase v q (fun _ _ ↦ s₀) =
      ∑ p ∈ G.fullCells,
        G.cellArea p.1 p.2 * (F.fracFlow .wetting s₀ * F.fracFlow .nonwetting s₀) *
          q p.1 p.2 * RT0Space.divOp G v p.1 p.2 := by
  rw [betaCap_const_sat, bFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Under zero capillary pressure and homogeneous Dirichlet/no-flow boundary conditions, the
capillary velocity in `FinePIMPESSystem` vanishes identically whenever `K > 0`. -/
theorem finePIMPES_zero_cap_ξc_eq_zero {G : NestedGrid2D} {F : TwoPhaseFluid}
    {K : P0Space G.fineN1 G.fineN2} (hK : ∀ i j, 0 < K i j)
    {Fsrc : Phase → P0Space G.fineN1 G.fineN2} {Δt : ℝ}
    {uPhaseOld : Phase → RT0Space G.fineN1 G.fineN2}
    {SwOld SwNew SnNew pwNew pnNew : P0Space G.fineN1 G.fineN2}
    {utNew ξcNew : RT0Space G.fineN1 G.fineN2}
    (hsys : FinePIMPESSystem G F (globalNoFlowSubmodule G) K (fun _ ↦ 0) 0 0 Fsrc Δt
      uPhaseOld SwOld SwNew SnNew pwNew pnNew utNew ξcNew) :
    ξcNew = 0 := by
  have h0 : darcyNormSqOn G G.fullRect.cells (effPerm G F K SwOld) ξcNew = 0 := by
    rw [darcyNormSqOn_eq, G.fullRect_cells]
    simpa [show (fun (_ : Fin G.fineN1) (_ : Fin G.fineN2) ↦ (0 : ℝ)) = 0 from rfl] using
      hsys.eq_cap_vel ξcNew hsys.ξc_mem
  by_contra hne
  exact (darcyNormSqOn_pos_of_mem_patchBubble (effPerm_pos F hK SwOld)
    (mem_globalNoFlowSubmodule_iff_patchBubble.1 hsys.ξc_mem) hne).ne' h0

/-- Zero-capillary reduction of the fine-scale P-IMPES system to `IsFineZeroCapSolution`. -/
theorem finePIMPES_zero_cap_isFineZeroCapSolution {G : NestedGrid2D} {F : TwoPhaseFluid}
    {K : P0Space G.fineN1 G.fineN2} {Fsrc : Phase → P0Space G.fineN1 G.fineN2} {Δt : ℝ}
    {uDir : RT0Space G.fineN1 G.fineN2}
    {SwOld SwNew SnNew pwNew pnNew : P0Space G.fineN1 G.fineN2}
    {utNew : RT0Space G.fineN1 G.fineN2}
    (hsys : FinePIMPESSystem G F (globalNoFlowSubmodule G) K (fun _ ↦ 0) 0 0 Fsrc Δt
      (fun _ ↦ uDir) SwOld SwNew SnNew pwNew pnNew utNew 0)
    (hpw_mean : rectIntegral G G.fullRect pwNew = 0) :
    IsFineZeroCapSolution G (effPerm G F K SwOld) (Fsrc .wetting + Fsrc .nonwetting)
      utNew pwNew := by
  rw [isFineZeroCapSolution_iff]
  refine ⟨hsys.ut_mem, hpw_mean, fun v hv ↦ ?_, fun q ↦ ?_⟩
  · simpa only [capCouplingFormOn_zero_left, bdryDirichletForm_zero_right, sub_zero] using
      hsys.eq_darcy v hv
  · simpa only [betaTotal_const_phase_eq_bFormOn] using hsys.eq_mass_total q

/-- Zero-capillary reduction of a postprocessed multiscale P-IMPES step to
`IsEnrichedMultiscaleSolution`. -/
theorem postprocessedStep_zero_cap_isEnrichedMultiscaleSolution {G : NestedGrid2D}
    {F : TwoPhaseFluid} {Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    {κH Sw Ft : P0Space G.fineN1 G.fineN2} {uDir ut : RT0Space G.fineN1 G.fineN2}
    {pw : P0Space G.fineN1 G.fineN2}
    (hstep : IsPostprocessedStep G F Vtilde κH Sw Ft (fun _ ↦ uDir) 0 0 ut pw) :
    IsEnrichedMultiscaleSolution G Vtilde κH Ft ut pw := by
  rw [isPostprocessedStep_iff] at hstep; rw [isEnrichedMultiscaleSolution_iff]
  rcases hstep with ⟨hut, hmean, hdarcy, hmass⟩
  refine ⟨hut, hmean, fun w hw ↦ ?_, fun q ↦ ?_⟩
  · simpa only [capCouplingFormOn_zero_left, bdryDirichletForm_zero_right, sub_zero] using
      hdarcy w hw
  · simpa only [betaTotal_const_phase_eq_bFormOn] using hmass q

/-! ### 2. Local Residual-Driven Postprocessing & Enriched Variational Well-Posedness -/

/-- Compatibility identity $\sum_{K^h \subset K} R_{K^h} = 0$ on every coarse block `K` whose
indicator belongs to `Qms`. -/
theorem sum_fineResidual_coarseRect_eq_zero_of_multiscaleStep {G : NestedGrid2D}
    {F : TwoPhaseFluid} {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    {Qms : Submodule ℝ (P0Space G.fineN1 G.fineN2)} {κ Sw Ft : P0Space G.fineN1 G.fineN2}
    {uPhase : Phase → RT0Space G.fineN1 G.fineN2}
    {pwB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ}
    {ξc uHat : RT0Space G.fineN1 G.fineN2} {pHat : P0Space G.fineN1 G.fineN2}
    (hstep : IsMultiscaleStep G F Vms Qms κ Sw Ft uPhase pwB ξc uHat pHat)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2) (hInd : coarseIndicator G I J ∈ Qms) :
    (∑ p ∈ (G.coarseRect I J).cells, fineResidual G F uPhase Sw Ft uHat p.1 p.2) = 0 := by
  rw [isMultiscaleStep_iff] at hstep
  refine sum_fineResidual_coarseRect_eq_zero G F uPhase Sw Ft uHat I J ?_
  rw [← show coarseIndicator G I J = restrictPressure G (G.coarseRect I J) (fun _ _ ↦ 1) from
    by ext i j; simp [coarseIndicator_apply]]
  exact hstep.2.2.2.2 (coarseIndicator G I J) hInd

/-- Specialization of coarse-block residual compatibility to `auxPressureSubmodule`. -/
theorem sum_fineResidual_coarseRect_eq_zero_of_auxPressure {G : NestedGrid2D}
    {F : TwoPhaseFluid} {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    {κ₀ w κ Sw Ft : P0Space G.fineN1 G.fineN2}
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    {uPhase : Phase → RT0Space G.fineN1 G.fineN2}
    {pwB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ}
    {ξc uHat : RT0Space G.fineN1 G.fineN2} {pHat : P0Space G.fineN1 G.fineN2}
    (hstep : IsMultiscaleStep G F Vms (auxPressureSubmodule G κ₀ w Jcount) κ Sw Ft
      uPhase pwB ξc uHat pHat)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2) (hJ : 1 ≤ Jcount I J) :
    (∑ p ∈ (G.coarseRect I J).cells, fineResidual G F uPhase Sw Ft uHat p.1 p.2) = 0 :=
  sum_fineResidual_coarseRect_eq_zero_of_multiscaleStep hstep I J
    (coarseIndicator_mem_auxPressureSubmodule G I J κ₀ w hJ)

/-- Cellwise divergence residual $F_t - \nabla \cdot \widehat{\mathbf{u}}_t \in Q_h$. -/
def localResidualField (G : NestedGrid2D) (uHat : RT0Space G.fineN1 G.fineN2)
    (Ft : P0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ Ft i j - RT0Space.divOp G uHat i j

theorem localResidualField_def (G : NestedGrid2D) (uHat : RT0Space G.fineN1 G.fineN2)
    (Ft : P0Space G.fineN1 G.fineN2) :
    localResidualField G uHat Ft = fun i j ↦ Ft i j - RT0Space.divOp G uHat i j := by rfl

@[simp] theorem localResidualField_apply (G : NestedGrid2D) (uHat : RT0Space G.fineN1 G.fineN2)
    (Ft : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    localResidualField G uHat Ft i j = Ft i j - RT0Space.divOp G uHat i j := by rfl

/-- Under a common upwind direction across both phases, `fineResidual` equals cell area times
`localResidualField`. -/
theorem fineResidual_const_phase_eq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uDir uHat : RT0Space G.fineN1 G.fineN2) (Sw Ft : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    fineResidual G F (fun _ ↦ uDir) Sw Ft uHat i j =
      G.cellArea i j * localResidualField G uHat Ft i j := by
  rw [fineResidual_apply, betaTotal_const_phase_eq_bFormOn,
    l2PressureFormOn_fullCells_cellIndicator, bFormOn_fullCells_cellIndicator,
    localResidualField_apply]; ring

/-- Local coarse-block mixed Darcy bubble correction $\delta\mathbf{u}_{I,J} \in V_{h,0}(K_{I,J})$
eliminating `localResidualField` inside coarse block `(I, J)`. -/
def localPostprocessCorr (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2)
    (uHat : RT0Space G.fineN1 G.fineN2) (Ft : P0Space G.fineN1 G.fineN2)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2) : RT0Space G.fineN1 G.fineN2 :=
  mixedDarcyVel G (G.coarseRect I J) κ (localResidualField G uHat Ft)

theorem localPostprocessCorr_def (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2)
    (uHat : RT0Space G.fineN1 G.fineN2) (Ft : P0Space G.fineN1 G.fineN2)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    localPostprocessCorr G κ uHat Ft I J =
      mixedDarcyVel G (G.coarseRect I J) κ (localResidualField G uHat Ft) := by rfl

theorem localPostprocessCorr_mem_patchBubble (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2)
    (uHat : RT0Space G.fineN1 G.fineN2) (Ft : P0Space G.fineN1 G.fineN2)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    localPostprocessCorr G κ uHat Ft I J ∈ patchBubbleSubmodule G (G.coarseRect I J) :=
  mixedDarcyVel_mem_patchBubble G (G.coarseRect I J) κ (localResidualField G uHat Ft)

/-- Global selectively postprocessed velocity obtained by adding local bubble corrections only on
marked coarse blocks `K ∈ markedCoarseSet`. -/
def selectivePostprocessVel (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft κ : P0Space G.fineN1 G.fineN2) (uHat : RT0Space G.fineN1 G.fineN2) :
    RT0Space G.fineN1 G.fineN2 :=
  uHat + ∑ K ∈ markedCoarseSet G F uPhase Sw Ft uHat, localPostprocessCorr G κ uHat Ft K.1 K.2

theorem selectivePostprocessVel_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft κ : P0Space G.fineN1 G.fineN2) (uHat : RT0Space G.fineN1 G.fineN2) :
    selectivePostprocessVel G F uPhase Sw Ft κ uHat =
      uHat + ∑ K ∈ markedCoarseSet G F uPhase Sw Ft uHat,
        localPostprocessCorr G κ uHat Ft K.1 K.2 := by rfl

/-- Coarse-cell compatibility of `localResidualField`: whenever `uHat` satisfies coarse-block
conservation against `coarseIndicator G I J`, `localResidualField` has zero integral on
`K_{I,J}`. -/
theorem rectIntegral_localResidualField_eq_zero {G : NestedGrid2D}
    {uHat : RT0Space G.fineN1 G.fineN2} {Ft : P0Space G.fineN1 G.fineN2}
    {I : Fin G.coarseN1} {J : Fin G.coarseN2}
    (hbal : bFormOn G G.fullCells uHat (coarseIndicator G I J) =
      l2PressureFormOn G G.fullCells Ft (coarseIndicator G I J)) :
    rectIntegral G (G.coarseRect I J) (localResidualField G uHat Ft) = 0 := by
  have hsum : ∀ f : P0Space G.fineN1 G.fineN2,
      (∑ p ∈ (G.coarseRect I J).cells, G.cellArea p.1 p.2 * f p.1 p.2) =
        ∑ p ∈ G.fullCells, G.cellArea p.1 p.2 * f p.1 p.2 * coarseIndicator G I J p.1 p.2 :=
    fun f ↦ by
      rw [G.fullCells_eq_univ]
      have hterm : ∀ p : Fin G.fineN1 × Fin G.fineN2,
          G.cellArea p.1 p.2 * f p.1 p.2 * coarseIndicator G I J p.1 p.2 =
            if p ∈ (G.coarseRect I J).cells then G.cellArea p.1 p.2 * f p.1 p.2 else 0 :=
        fun p ↦ by rw [coarseIndicator_apply]; split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [rectIntegral_def]; simp only [localResidualField_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsum Ft, hsum (RT0Space.divOp G uHat), ← l2PressureFormOn_def, ← bFormOn_def, hbal, sub_self]

/-- Selective postprocessing stays inside the selectively enriched velocity space whenever
`markedCoarseSet ⊆ A`. -/
theorem selectivePostprocessVel_mem_enrichedVelSubmodule {G : NestedGrid2D} (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw Ft κ : P0Space G.fineN1 G.fineN2)
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} {uHat : RT0Space G.fineN1 G.fineN2}
    {A : Finset (Fin G.coarseN1 × Fin G.coarseN2)}
    (huHat : uHat ∈ Vms) (hsub : markedCoarseSet G F uPhase Sw Ft uHat ⊆ A) :
    selectivePostprocessVel G F uPhase Sw Ft κ uHat ∈ enrichedVelSubmodule G Vms A := by
  rw [selectivePostprocessVel_def]
  refine (enrichedVelSubmodule G Vms A).add_mem (le_enrichedVelSubmodule G Vms A huHat) ?_
  exact Submodule.sum_mem _ fun K hK ↦ patchBubble_le_enrichedVelSubmodule G Vms (hsub hK)
    (localPostprocessCorr_mem_patchBubble G κ uHat Ft K.1 K.2)

private lemma cellOutwardFlux_eq_zero_of_not_mem_patchBubble {G : NestedGrid2D}
    {S : FineSubRect G} {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S)
    {p : Fin G.fineN1 × Fin G.fineN2} (hp : p ∉ S.cells) (d : Dir2D) :
    cellOutwardFlux v p.1 p.2 d = 0 := by
  simp only [FineSubRect.mem_cells_iff, not_and, not_lt] at hp
  rw [mem_patchBubbleSubmodule_iff] at hv
  cases d
  · simp only [cellOutwardFlux_west, neg_eq_zero]; by_contra h
    obtain ⟨a, b, _, _⟩ := hv.1 _ _ h; simp only [Fin.val_castSucc] at a b; omega
  · simp only [cellOutwardFlux_east]; by_contra h
    obtain ⟨a, b, _, _⟩ := hv.1 _ _ h; simp only [Fin.val_succ] at a b; omega
  · simp only [cellOutwardFlux_south, neg_eq_zero]; by_contra h
    obtain ⟨_, _, c, d⟩ := hv.2 _ _ h; simp only [Fin.val_castSucc] at c d; omega
  · simp only [cellOutwardFlux_north]; by_contra h
    obtain ⟨_, _, c, d⟩ := hv.2 _ _ h; simp only [Fin.val_succ] at c d; omega

/-- On every unmarked coarse block `K ∉ markedCoarseSet`, all normal fluxes on fine cells of `K`
are left identically unchanged by selective postprocessing. -/
theorem selectivePostprocessVel_eq_on_unmarked {G : NestedGrid2D} (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw Ft κ : P0Space G.fineN1 G.fineN2)
    (uHat : RT0Space G.fineN1 G.fineN2) {K : Fin G.coarseN1 × Fin G.coarseN2}
    (hK : K ∉ markedCoarseSet G F uPhase Sw Ft uHat)
    {p : Fin G.fineN1 × Fin G.fineN2} (hp : p ∈ (G.coarseRect K.1 K.2).cells) (d : Dir2D) :
    cellOutwardFlux (selectivePostprocessVel G F uPhase Sw Ft κ uHat) p.1 p.2 d =
      cellOutwardFlux uHat p.1 p.2 d := by
  let outLin : RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ cellOutwardFlux v p.1 p.2 d
      map_add' := fun u v ↦ cellOutwardFlux_add u v p.1 p.2 d
      map_smul' := fun c v ↦ cellOutwardFlux_smul c v p.1 p.2 d }
  rw [selectivePostprocessVel_def, cellOutwardFlux_add]
  change cellOutwardFlux uHat p.1 p.2 d +
    outLin (∑ C ∈ markedCoarseSet G F uPhase Sw Ft uHat, localPostprocessCorr G κ uHat Ft C.1 C.2) =
    cellOutwardFlux uHat p.1 p.2 d
  rw [map_sum, Finset.sum_eq_zero fun C hC ↦ cellOutwardFlux_eq_zero_of_not_mem_patchBubble
    (localPostprocessCorr_mem_patchBubble G κ uHat Ft C.1 C.2)
    (Finset.disjoint_left.1
      (G.coarseRect_cells_disjoint fun heq ↦ hK (by subst heq; exact hC)) hp) d,
    add_zero]

/-- Exact fine-cell divergence recovery $\nabla \cdot \mathbf{u}_{t,p} = F_t$ everywhere on the
fine mesh after selective postprocessing. -/
theorem selectivePostprocessVel_divOp_eq {G : NestedGrid2D} (F : TwoPhaseFluid)
    (uDir : RT0Space G.fineN1 G.fineN2) (Sw Ft : P0Space G.fineN1 G.fineN2)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {uHat : RT0Space G.fineN1 G.fineN2}
    (hbal : ∀ I J, bFormOn G G.fullCells uHat (coarseIndicator G I J) =
      l2PressureFormOn G G.fullCells Ft (coarseIndicator G I J))
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    RT0Space.divOp G (selectivePostprocessVel G F (fun _ ↦ uDir) Sw Ft κ uHat) i j = Ft i j := by
  let K₀ := (G.coarseColOfFine i, G.coarseRowOfFine j)
  have hmem₀ : (i, j) ∈ (G.coarseRect K₀.1 K₀.2).cells := G.mem_coarseRect_coarseOfFine i j
  rw [selectivePostprocessVel_def, map_add, map_sum, Pi.add_apply, Pi.add_apply,
    Finset.sum_apply, Finset.sum_apply]
  have hother : ∀ K ∈ markedCoarseSet G F (fun _ ↦ uDir) Sw Ft uHat, K ≠ K₀ →
      RT0Space.divOp G (localPostprocessCorr G κ uHat Ft K.1 K.2) i j = 0 := fun K _ hne ↦
    divOp_eq_zero_of_not_mem_patchBubble
      (localPostprocessCorr_mem_patchBubble G κ uHat Ft K.1 K.2)
      (Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hne.symm) hmem₀)
  by_cases hmark : K₀ ∈ markedCoarseSet G F (fun _ ↦ uDir) Sw Ft uHat
  · rw [Finset.sum_eq_single K₀ hother (fun hn ↦ absurd hmark hn), localPostprocessCorr_def,
      divOp_mixedDarcyVel_eq_of_zeroMean hκ
        (rectIntegral_localResidualField_eq_zero (hbal K₀.1 K₀.2)) hmem₀,
      localResidualField_apply]; ring
  · have hsum0 : (∑ K ∈ markedCoarseSet G F (fun _ ↦ uDir) Sw Ft uHat,
        RT0Space.divOp G (localPostprocessCorr G κ uHat Ft K.1 K.2) i j) = 0 :=
      Finset.sum_eq_zero fun K hK ↦ hother K hK fun heq ↦ hmark (heq ▸ hK)
    rw [hsum0, add_zero]; rw [mem_markedCoarseSet_iff] at hmark; push Not at hmark
    have hres0 := hmark (i, j) hmem₀
    rw [fineResidual_const_phase_eq, localResidualField_apply] at hres0
    linarith [(mul_eq_zero.1 hres0).resolve_left (G.cellArea_pos i j).ne']

/-- Fine-grid mass conservation $b(\mathbf{u}_{t,p}, q) = (F_t, q)$ for all fine pressures
$q \in Q_h$ after selective postprocessing. -/
theorem bFormOn_selectivePostprocessVel_eq {G : NestedGrid2D} (F : TwoPhaseFluid)
    (uDir : RT0Space G.fineN1 G.fineN2) (Sw Ft : P0Space G.fineN1 G.fineN2)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {uHat : RT0Space G.fineN1 G.fineN2}
    (hbal : ∀ I J, bFormOn G G.fullCells uHat (coarseIndicator G I J) =
      l2PressureFormOn G G.fullCells Ft (coarseIndicator G I J))
    (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G G.fullCells (selectivePostprocessVel G F (fun _ ↦ uDir) Sw Ft κ uHat) q =
      l2PressureFormOn G G.fullCells Ft q := by
  rw [bFormOn_def, l2PressureFormOn_def]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [selectivePostprocessVel_divOp_eq F uDir Sw Ft hκ hbal p.1 p.2]

private lemma divOp_mem_zeroMean_of_mem_globalNoFlow {G : NestedGrid2D}
    {w : RT0Space G.fineN1 G.fineN2} (hw : w ∈ globalNoFlowSubmodule G) :
    RT0Space.divOp G w ∈ zeroMeanSubmodule G G.fullRect := by
  rw [mem_zeroMeanSubmodule_iff, rectPressureSubmodule_fullRect]
  refine ⟨Submodule.mem_top, ?_⟩
  rw [rectIntegral_eq_l2PressureFormOn_const, G.fullRect_cells, l2PressureFormOn_def]
  change (∑ c ∈ G.fullCells,
    G.cellArea c.1 c.2 * RT0Space.divOp G w c.1 c.2 * (fun _ _ ↦ (1 : ℝ)) c.1 c.2) = 0
  rw [← bFormOn_def G G.fullCells w (fun _ _ ↦ 1), ← G.fullRect_cells]
  exact bFormOn_const_eq_zero_of_mem_patchBubble (mem_globalNoFlowSubmodule_iff_patchBubble.1 hw) 1

private noncomputable def darcySubDualEquiv {G : NestedGrid2D}
    {V : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} (hV : V ≤ globalNoFlowSubmodule G)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) :
    ↥V ≃ₗ[ℝ] Module.Dual ℝ ↥V :=
  let darcyV : ↥V →ₗ[ℝ] Module.Dual ℝ ↥V :=
    { toFun := fun u ↦
        { toFun := fun v ↦ darcyFormOn G G.fullCells κ u.1 v.1
          map_add' := fun _ _ ↦ darcyFormOn_add_right G G.fullCells κ u.1 _ _
          map_smul' := fun c _ ↦ darcyFormOn_smul_right G G.fullCells κ c u.1 _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ darcyFormOn_add_left G G.fullCells κ _ _ _
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ darcyFormOn_smul_left G G.fullCells κ c _ _ }
  have hinj : Function.Injective darcyV := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have htest : darcyNormSqOn G G.fullRect.cells κ u.1 = 0 := by
      rw [darcyNormSqOn_eq, G.fullRect_cells]
      exact LinearMap.congr_fun (LinearMap.mem_ker.1 hu) u
    by_contra hne
    exact (darcyNormSqOn_pos_of_mem_patchBubble hκ
      (mem_globalNoFlowSubmodule_iff_patchBubble.1 (hV u.2))
      (fun h0 ↦ hne (Subtype.ext h0))).ne' htest
  LinearEquiv.ofBijective darcyV ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj⟩

/-- Unconditional velocity uniqueness for `IsEnrichedMultiscaleSolution` whenever
`Vtilde ≤ globalNoFlowSubmodule G` and `κ > 0`. -/
theorem enrichedMultiscaleSolution_vel_unique {G : NestedGrid2D}
    {Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    (hVtilde : Vtilde ≤ globalNoFlowSubmodule G)
    {κ Ft : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {u₁ u₂ : RT0Space G.fineN1 G.fineN2} {p₁ p₂ : P0Space G.fineN1 G.fineN2}
    (h1 : IsEnrichedMultiscaleSolution G Vtilde κ Ft u₁ p₁)
    (h2 : IsEnrichedMultiscaleSolution G Vtilde κ Ft u₂ p₂) :
    u₁ = u₂ := by
  rw [isEnrichedMultiscaleSolution_iff] at h1 h2
  have hdiff_mem : u₁ - u₂ ∈ Vtilde := Vtilde.sub_mem h1.1 h2.1
  have h0 : darcyNormSqOn G G.fullRect.cells κ (u₁ - u₂) = 0 := by
    rw [darcyNormSqOn_eq, G.fullRect_cells, darcyFormOn_sub_left]
    have hb1 : bFormOn G G.fullCells (u₁ - u₂) p₁ = 0 := by
      rw [bFormOn_sub_left, h1.2.2.2 p₁, h2.2.2.2 p₁, sub_self]
    have hb2 : bFormOn G G.fullCells (u₁ - u₂) p₂ = 0 := by
      rw [bFormOn_sub_left, h1.2.2.2 p₂, h2.2.2.2 p₂, sub_self]
    linarith [h1.2.2.1 (u₁ - u₂) hdiff_mem, h2.2.2.1 (u₁ - u₂) hdiff_mem]
  by_contra hne
  exact (darcyNormSqOn_pos_of_mem_patchBubble hκ
    (mem_globalNoFlowSubmodule_iff_patchBubble.1 (hVtilde hdiff_mem))
    (sub_ne_zero.2 hne)).ne' h0

/-- Existence of `(utH, pwH)` solving `IsEnrichedMultiscaleSolution` given any feasible velocity
`uFeas ∈ Vtilde` conserving fine-grid mass. -/
theorem exists_enrichedMultiscaleSolution {G : NestedGrid2D}
    {Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    (hVtilde : Vtilde ≤ globalNoFlowSubmodule G)
    {κ Ft : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {uFeas : RT0Space G.fineN1 G.fineN2} (huFeas_mem : uFeas ∈ Vtilde)
    (huFeas_div : ∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells uFeas q = l2PressureFormOn G G.fullCells Ft q) :
    ∃ utH pwH, IsEnrichedMultiscaleSolution G Vtilde κ Ft utH pwH := by
  let Q0 := zeroMeanSubmodule G G.fullRect
  let divMap : ↥Vtilde →ₗ[ℝ] ↥Q0 :=
    { toFun := fun w ↦ ⟨RT0Space.divOp G w.1, divOp_mem_zeroMean_of_mem_globalNoFlow (hVtilde w.2)⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (RT0Space.divOp G) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (RT0Space.divOp G) c u.1) }
  let V0 : Submodule ℝ ↥Vtilde := LinearMap.ker divMap
  have hV0_le : V0.map Vtilde.subtype ≤ globalNoFlowSubmodule G :=
    fun _ ⟨w, _, hw⟩ ↦ hw ▸ hVtilde w.2
  let darcyV0Equiv := darcySubDualEquiv hV0_le hκ
  let rhsV0 : Module.Dual ℝ ↥(V0.map Vtilde.subtype) :=
    { toFun := fun v ↦ darcyFormOn G G.fullCells κ uFeas v.1
      map_add' := fun _ _ ↦ darcyFormOn_add_right G G.fullCells κ uFeas _ _
      map_smul' := fun c _ ↦ darcyFormOn_smul_right G G.fullCells κ c uFeas _ }
  let u0 := darcyV0Equiv.symm rhsV0
  have hu0_v : u0.1 ∈ Vtilde := (Submodule.map_subtype_le Vtilde V0) u0.2
  have hu0_ker : ⟨u0.1, hu0_v⟩ ∈ V0 := by
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.1 u0.2
    exact (show (⟨u0.1, hu0_v⟩ : ↥Vtilde) = w from Subtype.ext hweq.symm) ▸ hw
  let utH := uFeas - u0.1
  have hu0_div : RT0Space.divOp G u0.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hu0_ker)
  have hutH_b : ∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells utH q = l2PressureFormOn G G.fullCells Ft q := fun q ↦ by
    rw [bFormOn_sub_left, huFeas_div q]
    have hb0 : bFormOn G G.fullCells u0.1 q = 0 := by rw [bFormOn_def, hu0_div]; simp
    rw [hb0, sub_zero]
  let L : ↥Vtilde →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ darcyFormOn G G.fullCells κ utH w.1
      map_add' := fun _ _ ↦ darcyFormOn_add_right G G.fullCells κ utH _ _
      map_smul' := fun c _ ↦ darcyFormOn_smul_right G G.fullCells κ c utH _ }
  have hker_le : LinearMap.ker divMap ≤ LinearMap.ker L := fun w hw ↦ by
    rw [LinearMap.mem_ker]; change darcyFormOn G G.fullCells κ (uFeas - u0.1) w.1 = 0
    have hw_map : w.1 ∈ V0.map Vtilde.subtype := Submodule.mem_map.2 ⟨w, hw, rfl⟩
    have hcongr := LinearMap.congr_fun (darcyV0Equiv.apply_symm_apply rhsV0) ⟨w.1, hw_map⟩
    change darcyFormOn G G.fullCells κ u0.1 w.1 = darcyFormOn G G.fullCells κ uFeas w.1 at hcongr
    rw [darcyFormOn_sub_left, hcongr, sub_self]
  let Lrange := ((LinearMap.ker divMap).liftQ L hker_le).comp
    divMap.quotKerEquivRange.symm.toLinearMap
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range divMap).subtype
    (LinearMap.ker_eq_bot.2 (Submodule.injective_subtype _))
  let l2Map : ↥Q0 →ₗ[ℝ] Module.Dual ℝ ↥Q0 :=
    { toFun := fun p ↦
        { toFun := fun q ↦ l2PressureFormOn G G.fullCells q.1 p.1
          map_add' := fun _ _ ↦ l2PressureFormOn_add_left G G.fullCells _ _ p.1
          map_smul' := fun c _ ↦ l2PressureFormOn_smul_left G G.fullCells c _ p.1 }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ l2PressureFormOn_add_right G G.fullCells _ _ _
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦
        l2PressureFormOn_smul_right G G.fullCells c _ _ }
  have hl2_inj : Function.Injective l2Map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro p hp
    have htest : l2PressureFormOn G G.fullRect.cells p.1 p.1 = 0 := by
      rw [G.fullRect_cells]; exact LinearMap.congr_fun (LinearMap.mem_ker.1 hp) p
    exact Subtype.ext ((l2PressureFormOn_eq_zero_iff_of_mem_rectPressure
      (zeroMeanSubmodule_le_rectPressureSubmodule G G.fullRect p.2)).1 htest)
  let l2Equiv : ↥Q0 ≃ₗ[ℝ] Module.Dual ℝ ↥Q0 :=
    LinearEquiv.ofBijective l2Map ⟨hl2_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1
        hl2_inj⟩
  let pwH := l2Equiv.symm (Lrange.comp R)
  refine ⟨utH, pwH.1, ?_⟩; rw [isEnrichedMultiscaleSolution_iff]
  refine ⟨Vtilde.sub_mem huFeas_mem hu0_v, (mem_zeroMeanSubmodule_iff.1 pwH.2).2, fun w hw ↦ ?_,
    hutH_b⟩
  have hcongr := LinearMap.congr_fun (l2Equiv.apply_symm_apply (Lrange.comp R)) (divMap ⟨w, hw⟩)
  change l2PressureFormOn G G.fullCells (RT0Space.divOp G w) pwH.1 =
    Lrange (R (divMap ⟨w, hw⟩)) at hcongr
  have hR_eq : R (divMap ⟨w, hw⟩) = ⟨divMap ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ :=
    LinearMap.congr_fun hR ⟨divMap ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩
  have hLr_eq : Lrange ⟨divMap ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ = darcyFormOn G G.fullCells κ utH w := by
    dsimp [Lrange]
    have hq : divMap.quotKerEquivRange.symm ⟨divMap ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ =
        Submodule.Quotient.mk ⟨w, hw⟩ := by
      apply divMap.quotKerEquivRange.injective; rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hq]; rfl
  rw [bFormOn_def, ← l2PressureFormOn_def, hcongr, hR_eq, hLr_eq, sub_self]

/-- Velocity uniqueness and pressure existence for `IsEnrichedMultiscaleSolution` given any
mass-conserving feasible velocity `uFeas ∈ Vtilde`. -/
theorem exists_unique_enrichedMultiscaleSolution_vel {G : NestedGrid2D}
    {Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    (hVtilde : Vtilde ≤ globalNoFlowSubmodule G)
    {κ Ft : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {uFeas : RT0Space G.fineN1 G.fineN2} (huFeas_mem : uFeas ∈ Vtilde)
    (huFeas_div : ∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells uFeas q = l2PressureFormOn G G.fullCells Ft q) :
    ∃! utH, ∃ pwH, IsEnrichedMultiscaleSolution G Vtilde κ Ft utH pwH := by
  obtain ⟨utH, pwH, hsol⟩ := exists_enrichedMultiscaleSolution hVtilde hκ huFeas_mem huFeas_div
  exact ⟨utH, ⟨pwH, hsol⟩, fun u' ⟨p', hsol'⟩ ↦
    enrichedMultiscaleSolution_vel_unique hVtilde hκ hsol' hsol⟩

/-- Full velocity–pressure existence and uniqueness for `IsEnrichedMultiscaleSolution` when the
enriched velocity space `Vtilde` has trivial `b`-annihilator in `zeroMeanSubmodule`. -/
theorem exists_unique_enrichedMultiscaleSolution {G : NestedGrid2D}
    {Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    (hVtilde : Vtilde ≤ globalNoFlowSubmodule G)
    {κ Ft : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {uFeas : RT0Space G.fineN1 G.fineN2} (huFeas_mem : uFeas ∈ Vtilde)
    (huFeas_div : ∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells uFeas q = l2PressureFormOn G G.fullCells Ft q)
    (hsurj : ∀ p ∈ zeroMeanSubmodule G G.fullRect,
      (∀ w ∈ Vtilde, bFormOn G G.fullCells w p = 0) → p = 0) :
    ∃! sol : RT0Space G.fineN1 G.fineN2 × P0Space G.fineN1 G.fineN2,
      IsEnrichedMultiscaleSolution G Vtilde κ Ft sol.1 sol.2 := by
  obtain ⟨utH, pwH, hsol⟩ := exists_enrichedMultiscaleSolution hVtilde hκ huFeas_mem huFeas_div
  have hsol_unp := hsol; rw [isEnrichedMultiscaleSolution_iff] at hsol_unp
  refine ⟨(utH, pwH), hsol, ?_⟩
  rintro ⟨u', p'⟩ hsol'
  have hu : u' = utH := enrichedMultiscaleSolution_vel_unique hVtilde hκ hsol' hsol
  rw [isEnrichedMultiscaleSolution_iff] at hsol'
  have hp_mem : p' - pwH ∈ zeroMeanSubmodule G G.fullRect := by
    rw [mem_zeroMeanSubmodule_iff, rectPressureSubmodule_fullRect]
    exact ⟨Submodule.mem_top, by rw [rectIntegral_sub, hsol'.2.1, hsol_unp.2.1, sub_self]⟩
  have hp_zero : p' - pwH = 0 := hsurj (p' - pwH) hp_mem fun w hw ↦ by
    rw [bFormOn_sub_right]
    have h1 := hsol'.2.2.1 w hw; have h2 := hsol_unp.2.2.1 w hw; rw [hu] at h1; linarith
  exact Prod.ext hu (sub_eq_zero.1 hp_zero)

/-- Existence and uniqueness of `IsFineZeroCapSolution` for `κ > 0` and zero-mean source `Ft`. -/
theorem exists_unique_fineZeroCapSolution {G : NestedGrid2D}
    {κ Ft : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hFt : rectIntegral G G.fullRect Ft = 0) :
    ∃! sol : RT0Space G.fineN1 G.fineN2 × P0Space G.fineN1 G.fineN2,
      IsFineZeroCapSolution G κ Ft sol.1 sol.2 := by
  have huFeas_mem : rightInverseOp G G.fullRect Ft ∈ globalNoFlowSubmodule G := by
    rw [mem_globalNoFlowSubmodule_iff_patchBubble]; exact rightInverseOp_mem_patchBubble G _ Ft
  have huFeas_div : ∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells (rightInverseOp G G.fullRect Ft) q =
        l2PressureFormOn G G.fullCells Ft q := fun q ↦ by
    rw [← G.fullRect_cells]; exact bFormOn_rightInverseOp_of_zeroMean hFt q
  have hsurj : ∀ p ∈ zeroMeanSubmodule G G.fullRect,
      (∀ w ∈ globalNoFlowSubmodule G, bFormOn G G.fullCells w p = 0) → p = 0 := by
    intro p hp hb; rw [← zeroMeanProj_eq_self hp]
    refine zeroMeanProj_eq_zero_of_forall_bFormOn_eq_zero fun v hv ↦ ?_
    rw [G.fullRect_cells]; exact hb v (mem_globalNoFlowSubmodule_iff_patchBubble.2 hv)
  simpa only [isFineZeroCapSolution_iff, isEnrichedMultiscaleSolution_iff] using
    exists_unique_enrichedMultiscaleSolution (le_refl (globalNoFlowSubmodule G)) hκ
      huFeas_mem huFeas_div hsurj

/-- Constrained Darcy best-approximation optimality of the enriched multiscale velocity: among all
mass-conserving velocities `w ∈ Vtilde`, `uH` minimizes `darcyNormOn G G.fullCells κ (uh - w)`. -/
theorem darcyNormOn_fine_sub_enriched_le {G : NestedGrid2D}
    {Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    (hVtilde : Vtilde ≤ globalNoFlowSubmodule G)
    {κ Ft : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {uh uH w : RT0Space G.fineN1 G.fineN2} {ph pH : P0Space G.fineN1 G.fineN2}
    (hfine : IsFineZeroCapSolution G κ Ft uh ph)
    (henr : IsEnrichedMultiscaleSolution G Vtilde κ Ft uH pH)
    (hw_mem : w ∈ Vtilde)
    (hw_div : ∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells w q = l2PressureFormOn G G.fullCells Ft q) :
    darcyNormOn G G.fullCells κ (uh - uH) ≤ darcyNormOn G G.fullCells κ (uh - w) := by
  rw [isFineZeroCapSolution_iff] at hfine; rw [isEnrichedMultiscaleSolution_iff] at henr
  have hdiff_mem : uH - w ∈ Vtilde := Vtilde.sub_mem henr.1 hw_mem
  have horth : darcyFormOn G G.fullCells κ (uh - uH) (uH - w) = 0 := by
    have hb1 : bFormOn G G.fullCells (uH - w) ph = 0 := by
      rw [bFormOn_sub_left, henr.2.2.2 ph, hw_div ph, sub_self]
    have hb2 : bFormOn G G.fullCells (uH - w) pH = 0 := by
      rw [bFormOn_sub_left, henr.2.2.2 pH, hw_div pH, sub_self]
    rw [darcyFormOn_sub_left]; linarith [hfine.2.2.1 (uH - w) (hVtilde hdiff_mem),
      henr.2.2.1 (uH - w) hdiff_mem]
  have hpyth : darcyNormSqOn G G.fullCells κ (uh - w) =
      darcyNormSqOn G G.fullCells κ (uh - uH) + darcyNormSqOn G G.fullCells κ (uH - w) := by
    conv_lhs => rw [show uh - w = (uh - uH) + (uH - w) by abel]
    rw [darcyNormSqOn_eq, darcyFormOn_add_left, darcyFormOn_add_right, darcyFormOn_add_right,
      darcyFormOn_symm G G.fullCells κ (uH - w) (uh - uH), horth,
      ← darcyNormSqOn_eq, ← darcyNormSqOn_eq]; ring
  have hnn : 0 ≤ darcyNormSqOn G G.fullCells κ (uH - w) := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G G.fullCells hκ (uH - w)
  rw [darcyNormOn_def, darcyNormOn_def]; exact Real.sqrt_le_sqrt (by linarith)

/-! ### 3. Matrix–Vector Discretization Equivalence -/

/-- Fine-grid pressure cell index type. -/
abbrev CellIdx (G : NestedGrid2D) : Type := Fin G.fineN1 × Fin G.fineN2

/-- Fine-grid normal-flux edge index type (vertical edges `inl` and horizontal edges `inr`). -/
abbrev EdgeIdx (G : NestedGrid2D) : Type :=
  (Fin (G.fineN1 + 1) × Fin G.fineN2) ⊕ (Fin G.fineN1 × Fin (G.fineN2 + 1))

/-- Standard fine-grid $\mathrm{RT}_0$ edge basis function $\phi_e \in V_h$. -/
def fineVelBasis (G : NestedGrid2D) (e : EdgeIdx G) : RT0Space G.fineN1 G.fineN2 :=
  match e with
  | .inl p => { xFlux := fun i j ↦ if i = p.1 ∧ j = p.2 then 1 else 0, yFlux := fun _ _ ↦ 0 }
  | .inr p => { xFlux := fun _ _ ↦ 0, yFlux := fun i j ↦ if i = p.1 ∧ j = p.2 then 1 else 0 }

/-- Fine-grid normal-flux coordinate of `v ∈ RT0Space` on edge `e`. -/
def fineVelCoord (G : NestedGrid2D) (v : RT0Space G.fineN1 G.fineN2) (e : EdgeIdx G) : ℝ :=
  match e with
  | .inl p => v.xFlux p.1 p.2
  | .inr p => v.yFlux p.1 p.2

/-- Standard fine-grid $\mathbb{P}_0$ cell basis function $q_c = \mathbf{1}_{K^h_c} \in Q_h$. -/
def finePressBasis (G : NestedGrid2D) (c : CellIdx G) : P0Space G.fineN1 G.fineN2 :=
  cellIndicator c.1 c.2

/-- Fine-grid cell value coordinate of `q ∈ P0Space` at cell `c`. -/
def finePressCoord (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) (c : CellIdx G) : ℝ :=
  q c.1 c.2

theorem finePressBasis_def (G : NestedGrid2D) (c : CellIdx G) :
    finePressBasis G c = cellIndicator c.1 c.2 := by rfl

@[simp] theorem finePressBasis_apply (G : NestedGrid2D) (c : CellIdx G)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    finePressBasis G c i j = if i = c.1 ∧ j = c.2 then 1 else 0 :=
  cellIndicator_apply c.1 i c.2 j

@[simp] theorem finePressCoord_apply (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2)
    (c : CellIdx G) : finePressCoord G q c = q c.1 c.2 := by rfl

private lemma xFlux_sum {ι : Type*} {M₁ M₂ : ℕ} (s : Finset ι) (f : ι → RT0Space M₁ M₂)
    (i : Fin (M₁ + 1)) (j : Fin M₂) :
    (∑ k ∈ s, f k).xFlux i j = ∑ k ∈ s, (f k).xFlux i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, RT0Space.add_xFlux, ih, Finset.sum_insert has]

private lemma yFlux_sum {ι : Type*} {M₁ M₂ : ℕ} (s : Finset ι) (f : ι → RT0Space M₁ M₂)
    (i : Fin M₁) (j : Fin (M₂ + 1)) :
    (∑ k ∈ s, f k).yFlux i j = ∑ k ∈ s, (f k).yFlux i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, RT0Space.add_yFlux, ih, Finset.sum_insert has]

/-- Exact expansion of any `RT0Space` velocity field in the fine-grid edge basis. -/
theorem eq_sum_fineVelBasis (G : NestedGrid2D) (v : RT0Space G.fineN1 G.fineN2) :
    v = ∑ e : EdgeIdx G, fineVelCoord G v e • fineVelBasis G e := by
  ext i j
  · rw [xFlux_sum, Fintype.sum_sum_type]
    have h2 : (∑ p : Fin G.fineN1 × Fin (G.fineN2 + 1),
        (fineVelCoord G v (.inr p) • fineVelBasis G (.inr p)).xFlux i j) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [fineVelBasis]
    rw [h2, add_zero, Finset.sum_eq_single (i, j)]
    · simp [fineVelBasis, fineVelCoord]
    · rintro ⟨i', j'⟩ _ hne
      have hnot : ¬ (i = i' ∧ j = j') := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp [fineVelBasis, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [yFlux_sum, Fintype.sum_sum_type]
    have h1 : (∑ p : Fin (G.fineN1 + 1) × Fin G.fineN2,
        (fineVelCoord G v (.inl p) • fineVelBasis G (.inl p)).yFlux i j) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [fineVelBasis]
    rw [h1, zero_add, Finset.sum_eq_single (i, j)]
    · simp [fineVelBasis, fineVelCoord]
    · rintro ⟨i', j'⟩ _ hne
      have hnot : ¬ (i = i' ∧ j = j') := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp [fineVelBasis, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact expansion of any `P0Space` pressure field in the fine-grid cell indicator basis. -/
theorem eq_sum_finePressBasis (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) :
    q = ∑ c : CellIdx G, finePressCoord G q c • finePressBasis G c := by
  funext i j
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (i, j)]
  · simp [finePressBasis_apply, finePressCoord]
  · rintro ⟨i', j'⟩ _ hne
    have hnot : ¬ (i = i' ∧ j = j') := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    simp [finePressBasis_apply, hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Velocity field reconstructed from multiscale basis coordinates `x`. -/
def velOfCoeff {G : NestedGrid2D} {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (x : Fin Nv → ℝ) :
    RT0Space G.fineN1 G.fineN2 :=
  ∑ k : Fin Nv, x k • ψ k

/-- Pressure field reconstructed from multiscale basis coordinates `y`. -/
def pressOfCoeff {G : NestedGrid2D} {Nq : ℕ}
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) (y : Fin Nq → ℝ) :
    P0Space G.fineN1 G.fineN2 :=
  ∑ k : Fin Nq, y k • pBasis k

theorem velOfCoeff_mem_span {G : NestedGrid2D} {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (x : Fin Nv → ℝ) :
    velOfCoeff ψ x ∈ Submodule.span ℝ (Set.range ψ) :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem pressOfCoeff_mem_span {G : NestedGrid2D} {Nq : ℕ}
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) (y : Fin Nq → ℝ) :
    pressOfCoeff pBasis y ∈ Submodule.span ℝ (Set.range pBasis) :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Multiscale velocity mapping matrix $V \in \mathbb{R}^{N_e \times N_v}$. -/
def velMapMatrix (G : NestedGrid2D) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) : Matrix (EdgeIdx G) (Fin Nv) ℝ :=
  fun e k ↦ fineVelCoord G (ψ k) e

/-- Multiscale pressure mapping matrix $P \in \mathbb{R}^{N_f \times N_q}$. -/
def pressMapMatrix (G : NestedGrid2D) {Nq : ℕ}
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) : Matrix (CellIdx G) (Fin Nq) ℝ :=
  fun c k ↦ finePressCoord G (pBasis k) c

/-- Fine-scale Darcy stiffness matrix $A_{ij} = a(\phi_i, \phi_j)$. -/
def matA (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) : Matrix (EdgeIdx G) (EdgeIdx G) ℝ :=
  fun i j ↦ darcyFormOn G G.fullCells κ (fineVelBasis G i) (fineVelBasis G j)

/-- Fine-scale divergence matrix $B_{ij} = b(\phi_i, q_j)$. -/
def matB (G : NestedGrid2D) : Matrix (EdgeIdx G) (CellIdx G) ℝ :=
  fun i j ↦ bFormOn G G.fullCells (fineVelBasis G i) (finePressBasis G j)

/-- Fine-scale upwind phase convective matrix $(B_\alpha)_{ij} = \beta_\alpha(\phi_i, q_j; S_w)$. -/
def matBPhase (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) : Matrix (EdgeIdx G) (CellIdx G) ℝ :=
  fun i j ↦ betaPhase G F uPhase α (fineVelBasis G i) (finePressBasis G j) Sw

/-- Fine-scale upwind capillary matrix $(B_c)_{ij} = \beta_c(\phi_i, q_j; S_w)$. -/
def matBCap (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw : P0Space G.fineN1 G.fineN2) : Matrix (EdgeIdx G) (CellIdx G) ℝ :=
  fun i j ↦ betaCap G F uPhase (fineVelBasis G i) (finePressBasis G j) Sw

/-- Fine-scale capillary coupling matrix $(A_c)_{ij} = a(f_n(S_w) \phi_i, \phi_j)$. -/
def matAc (G : NestedGrid2D) (F : TwoPhaseFluid) (κ Sw : P0Space G.fineN1 G.fineN2) :
    Matrix (EdgeIdx G) (EdgeIdx G) ℝ :=
  fun i j ↦ capCouplingFormOn G G.fullCells F κ Sw (fineVelBasis G i) (fineVelBasis G j)

/-- Fine-scale unit Dirichlet boundary vector $D_i = b_D(\phi_i, 1)$. -/
def vecD (G : NestedGrid2D) : EdgeIdx G → ℝ :=
  fun i ↦ bdryDirichletForm G (fineVelBasis G i) (fun _ _ _ ↦ 1)

/-- Fine-scale general Dirichlet boundary vector $(D(p^B))_i = b_D(\phi_i, p^B)$. -/
def vecDBdry (G : NestedGrid2D) (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    EdgeIdx G → ℝ :=
  fun i ↦ bdryDirichletForm G (fineVelBasis G i) pB

/-- Fine-scale integrated source vector $F_c = (F_{\mathrm{src}}, q_c)$. -/
def vecF (G : NestedGrid2D) (Fsrc : P0Space G.fineN1 G.fineN2) : CellIdx G → ℝ :=
  fun c ↦ l2PressureFormOn G G.fullCells Fsrc (finePressBasis G c)

/-- Projected multiscale Darcy matrix $A^H = V^\top A V$. -/
def matAH (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  (velMapMatrix G ψ)ᵀ * matA G κ * velMapMatrix G ψ

/-- Projected multiscale divergence matrix $B^H = V^\top B P$. -/
def matBH (G : NestedGrid2D) {Nv Nq : ℕ} (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2)
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) : Matrix (Fin Nv) (Fin Nq) ℝ :=
  (velMapMatrix G ψ)ᵀ * matB G * pressMapMatrix G pBasis

/-- Projected multiscale upwind convective matrix $B_\alpha^H = V^\top B_\alpha P$. -/
def matBPhaseH (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) {Nv Nq : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2)
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) : Matrix (Fin Nv) (Fin Nq) ℝ :=
  (velMapMatrix G ψ)ᵀ * matBPhase G F uPhase α Sw * pressMapMatrix G pBasis

/-- Projected multiscale upwind capillary matrix $B_c^H = V^\top B_c P$. -/
def matBCapH (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
    {Nv Nq : ℕ} (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2)
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) : Matrix (Fin Nv) (Fin Nq) ℝ :=
  (velMapMatrix G ψ)ᵀ * matBCap G F uPhase Sw * pressMapMatrix G pBasis

/-- Projected multiscale capillary coupling matrix $A_c^H = V^\top A_c V$. -/
def matAcH (G : NestedGrid2D) (F : TwoPhaseFluid) (κ Sw : P0Space G.fineN1 G.fineN2)
    {Nv : ℕ} (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  (velMapMatrix G ψ)ᵀ * matAc G F κ Sw * velMapMatrix G ψ

/-- Projected multiscale unit Dirichlet boundary vector $D^H = V^\top D$. -/
def vecDH (G : NestedGrid2D) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) : Fin Nv → ℝ :=
  Matrix.mulVec (velMapMatrix G ψ)ᵀ (vecD G)

/-- Projected multiscale general Dirichlet boundary vector $V^\top D(p^B)$. -/
def vecDBdryH (G : NestedGrid2D) (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) : Fin Nv → ℝ :=
  Matrix.mulVec (velMapMatrix G ψ)ᵀ (vecDBdry G pB)

/-- Projected multiscale source vector $\Pi F = P^\top F$. -/
def vecFH (G : NestedGrid2D) {Nq : ℕ} (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2)
    (Fsrc : P0Space G.fineN1 G.fineN2) : Fin Nq → ℝ :=
  Matrix.mulVec (pressMapMatrix G pBasis)ᵀ (vecF G Fsrc)

/-- Pressure-basis integral weight vector $m_l = \int_\Omega p_l\,dx$. -/
def vecMeanWeight (G : NestedGrid2D) {Nq : ℕ}
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) : Fin Nq → ℝ :=
  fun l ↦ rectIntegral G G.fullRect (pBasis l)

private lemma capCouplingFormOn_add_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G G.fullCells F κ Sw (u₁ + u₂) v =
      capCouplingFormOn G G.fullCells F κ Sw u₁ v +
        capCouplingFormOn G G.fullCells F κ Sw u₂ v := by
  simp only [capCouplingFormOn_def, cellFluxInner_add_left, mul_add, Finset.sum_add_distrib]

private lemma capCouplingFormOn_smul_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G G.fullCells F κ Sw (c • u) v =
      c * capCouplingFormOn G G.fullCells F κ Sw u v := by
  simp only [capCouplingFormOn_def, cellFluxInner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma capCouplingFormOn_symm (G : NestedGrid2D) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G G.fullCells F κ Sw u v = capCouplingFormOn G G.fullCells F κ Sw v u := by
  simp only [capCouplingFormOn_def, cellFluxInner_symm]

private lemma capCouplingFormOn_smul_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G G.fullCells F κ Sw u (c • v) =
      c * capCouplingFormOn G G.fullCells F κ Sw u v := by
  rw [capCouplingFormOn_symm, capCouplingFormOn_smul_left, capCouplingFormOn_symm]

private lemma capCouplingFormOn_add_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G G.fullCells F κ Sw u (v₁ + v₂) =
      capCouplingFormOn G G.fullCells F κ Sw u v₁ +
        capCouplingFormOn G G.fullCells F κ Sw u v₂ := by
  rw [capCouplingFormOn_symm, capCouplingFormOn_add_left, capCouplingFormOn_symm G F κ Sw v₁ u,
    capCouplingFormOn_symm G F κ Sw v₂ u]

private lemma betaPhase_smul_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (c : ℝ)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaPhase G F uPhase α (c • v) q Sw = c * betaPhase G F uPhase α v q Sw := by
  simp only [betaPhase_def, cellOutwardFlux_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma betaCap_smul_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (c : ℝ)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase (c • v) q Sw = c * betaCap G F uPhase v q Sw := by
  simp only [betaCap_def, cellOutwardFlux_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma betaCap_add_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v₁ v₂ : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase (v₁ + v₂) q Sw =
      betaCap G F uPhase v₁ q Sw + betaCap G F uPhase v₂ q Sw := by
  simp only [betaCap_def, cellOutwardFlux_add, mul_add, Finset.sum_add_distrib]

private lemma betaCap_smul_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (c : ℝ) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase v (c • q) Sw = c * betaCap G F uPhase v q Sw := by
  simp only [betaCap_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma bdryDirichletForm_smul_left (G : NestedGrid2D) (c : ℝ)
    (v : RT0Space G.fineN1 G.fineN2) (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    bdryDirichletForm G (c • v) pB = c * bdryDirichletForm G v pB := by
  simp only [bdryDirichletForm_def, cellOutwardFlux_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma bdryDirichletForm_const_right (G : NestedGrid2D)
    (v : RT0Space G.fineN1 G.fineN2) (c : ℝ) :
    bdryDirichletForm G v (fun _ _ _ ↦ c) = c * bdryDirichletForm G v (fun _ _ _ ↦ 1) := by
  simp only [bdryDirichletForm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private noncomputable def darcyFormLin (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) :
    RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (darcyFormOn G G.fullCells κ)
    (darcyFormOn_add_left G G.fullCells κ) (darcyFormOn_smul_left G G.fullCells κ)
    (darcyFormOn_add_right G G.fullCells κ) (darcyFormOn_smul_right G G.fullCells κ)

private noncomputable def capCouplingFormLin (G : NestedGrid2D) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) :
    RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (capCouplingFormOn G G.fullCells F κ Sw)
    (capCouplingFormOn_add_left G F κ Sw) (capCouplingFormOn_smul_left G F κ Sw)
    (capCouplingFormOn_add_right G F κ Sw) (capCouplingFormOn_smul_right G F κ Sw)

private noncomputable def bFormLin (G : NestedGrid2D) :
    RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (bFormOn G G.fullCells)
    (bFormOn_add_left G G.fullCells) (bFormOn_smul_left G G.fullCells)
    (bFormOn_add_right G G.fullCells) (bFormOn_smul_right G G.fullCells)

private noncomputable def betaPhaseLin (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) :
    RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v q ↦ betaPhase G F uPhase α v q Sw)
    (fun v₁ v₂ q ↦ betaPhase_add_left G F uPhase α v₁ v₂ q Sw)
    (fun c v q ↦ betaPhase_smul_left G F uPhase α c v q Sw)
    (fun v q₁ q₂ ↦ betaPhase_add_right G F uPhase α v q₁ q₂ Sw)
    (fun c v q ↦ betaPhase_smul_right G F uPhase α v c q Sw)

private noncomputable def betaCapLin (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2) :
    RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v q ↦ betaCap G F uPhase v q Sw)
    (fun v₁ v₂ q ↦ betaCap_add_left G F uPhase v₁ v₂ q Sw)
    (fun c v q ↦ betaCap_smul_left G F uPhase c v q Sw)
    (fun v q₁ q₂ ↦ betaCap_add_right G F uPhase v q₁ q₂ Sw)
    (fun c v q ↦ betaCap_smul_right G F uPhase v c q Sw)

private noncomputable def l2FormLin (G : NestedGrid2D) (Fsrc : P0Space G.fineN1 G.fineN2) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
  { toFun := l2PressureFormOn G G.fullCells Fsrc
    map_add' := fun p q ↦ l2PressureFormOn_add_right G G.fullCells Fsrc p q
    map_smul' := fun c q ↦ l2PressureFormOn_smul_right G G.fullCells c Fsrc q }

private lemma rt0_rt0_proj_apply (G : NestedGrid2D)
    (L : RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (k l : Fin Nv) :
    ((velMapMatrix G ψ)ᵀ * (Matrix.of fun i j ↦ L (fineVelBasis G i) (fineVelBasis G j)) *
        velMapMatrix G ψ) k l = L (ψ k) (ψ l) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, velMapMatrix]
  conv_rhs => rw [eq_sum_fineVelBasis G (ψ k), eq_sum_fineVelBasis G (ψ l)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rt0_p0_proj_apply (G : NestedGrid2D)
    (L : RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ) {Nv Nq : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2)
    (k : Fin Nv) (l : Fin Nq) :
    ((velMapMatrix G ψ)ᵀ * (Matrix.of fun i j ↦ L (fineVelBasis G i) (finePressBasis G j)) *
        pressMapMatrix G pBasis) k l = L (ψ k) (pBasis l) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, velMapMatrix,
    pressMapMatrix]
  conv_rhs => rw [eq_sum_fineVelBasis G (ψ k), eq_sum_finePressBasis G (pBasis l)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecDBdryH_apply (G : NestedGrid2D)
    (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (k : Fin Nv) :
    vecDBdryH G pB ψ k = bdryDirichletForm G (ψ k) pB := by
  let L : RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ bdryDirichletForm G v pB
      map_add' := fun u v ↦ bdryDirichletForm_add_left G u v pB
      map_smul' := fun c v ↦ bdryDirichletForm_smul_left G c v pB }
  rw [vecDBdryH, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.transpose_apply, velMapMatrix, vecDBdry]
  conv_rhs => change L (ψ k); rw [eq_sum_fineVelBasis G (ψ k), map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [L, mul_comm]

private lemma vecDH_apply (G : NestedGrid2D) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (k : Fin Nv) :
    vecDH G ψ k = bdryDirichletForm G (ψ k) (fun _ _ _ ↦ 1) :=
  vecDBdryH_apply G (fun _ _ _ ↦ 1) ψ k

private lemma vecFH_apply (G : NestedGrid2D) {Nq : ℕ}
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2)
    (Fsrc : P0Space G.fineN1 G.fineN2) (l : Fin Nq) :
    vecFH G pBasis Fsrc l = l2PressureFormOn G G.fullCells Fsrc (pBasis l) := by
  rw [vecFH, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.transpose_apply, pressMapMatrix, vecF]
  conv_rhs => change l2FormLin G Fsrc (pBasis l); rw [eq_sum_finePressBasis G (pBasis l), map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [l2FormLin]

private lemma velMapMatrix_transpose_mulVec_matB (G : NestedGrid2D) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (p : P0Space G.fineN1 G.fineN2) (k : Fin Nv) :
    (Matrix.mulVec (velMapMatrix G ψ)ᵀ (Matrix.mulVec (matB G) (finePressCoord G p))) k =
      bFormOn G G.fullCells (ψ k) p := by
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, velMapMatrix, matB]
  conv_rhs =>
    change bFormLin G (ψ k) p
    rw [eq_sum_fineVelBasis G (ψ k), eq_sum_finePressBasis G p]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, bFormLin, LinearMap.mk₂_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma matAH_mulVec_apply (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (x : Fin Nv → ℝ) (k : Fin Nv) :
    (matAH G κ ψ).mulVec x k = darcyFormOn G G.fullCells κ (velOfCoeff ψ x) (ψ k) := by
  rw [Matrix.mulVec_apply_eq_sum, velOfCoeff]
  conv_rhs => change darcyFormLin G κ (∑ l, x l • ψ l) (ψ k); rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmat := rt0_rt0_proj_apply G (darcyFormLin G κ) ψ k l
  change matAH G κ ψ k l = darcyFormOn G G.fullCells κ (ψ k) (ψ l) at hmat
  simp only [darcyFormLin, LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at *
  rw [hmat, darcyFormOn_symm, mul_comm]

private lemma matAcH_mulVec_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (x : Fin Nv → ℝ) (k : Fin Nv) :
    (matAcH G F κ Sw ψ).mulVec x k =
      capCouplingFormOn G G.fullCells F κ Sw (velOfCoeff ψ x) (ψ k) := by
  rw [Matrix.mulVec_apply_eq_sum, velOfCoeff]
  conv_rhs =>
    change capCouplingFormLin G F κ Sw (∑ l, x l • ψ l) (ψ k); rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmat := rt0_rt0_proj_apply G (capCouplingFormLin G F κ Sw) ψ k l
  change matAcH G F κ Sw ψ k l = capCouplingFormOn G G.fullCells F κ Sw (ψ k) (ψ l) at hmat
  simp only [capCouplingFormLin, LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at *
  rw [hmat, capCouplingFormOn_symm, mul_comm]

private lemma matBH_mulVec_apply (G : NestedGrid2D) {Nv Nq : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2)
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) (y : Fin Nq → ℝ) (k : Fin Nv) :
    (matBH G ψ pBasis).mulVec y k = bFormOn G G.fullCells (ψ k) (pressOfCoeff pBasis y) := by
  rw [Matrix.mulVec_apply_eq_sum, pressOfCoeff]
  conv_rhs => change bFormLin G (ψ k) (∑ l, y l • pBasis l); rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmat := rt0_p0_proj_apply G (bFormLin G) ψ pBasis k l
  change matBH G ψ pBasis k l = bFormOn G G.fullCells (ψ k) (pBasis l) at hmat
  simp only [bFormLin, LinearMap.mk₂_apply, map_smul, smul_eq_mul] at *; rw [hmat, mul_comm]

private lemma matBPhaseH_transpose_mulVec_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) {Nv Nq : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2)
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) (x : Fin Nv → ℝ) (l : Fin Nq) :
    Matrix.mulVec (matBPhaseH G F uPhase α Sw ψ pBasis)ᵀ x l =
      betaPhase G F uPhase α (velOfCoeff ψ x) (pBasis l) Sw := by
  rw [Matrix.mulVec_apply_eq_sum, velOfCoeff]
  conv_rhs =>
    change betaPhaseLin G F uPhase α Sw (∑ k, x k • ψ k) (pBasis l)
    rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmat := rt0_p0_proj_apply G (betaPhaseLin G F uPhase α Sw) ψ pBasis k l
  change matBPhaseH G F uPhase α Sw ψ pBasis k l =
    betaPhase G F uPhase α (ψ k) (pBasis l) Sw at hmat
  simp only [betaPhaseLin, LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at *
  rw [Matrix.transpose_apply, hmat, mul_comm]

private lemma rectIntegral_pressOfCoeff (G : NestedGrid2D) {Nq : ℕ}
    (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2) (y : Fin Nq → ℝ) :
    rectIntegral G G.fullRect (pressOfCoeff pBasis y) =
      dotProduct (vecMeanWeight G pBasis) y := by
  rw [pressOfCoeff, dotProduct, rectIntegral_eq_l2PressureFormOn_const, G.fullRect_cells,
    l2PressureFormOn_symm]
  conv_lhs => change l2FormLin G (fun _ _ ↦ 1) (∑ l, y l • pBasis l); rw [map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [l2FormLin, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul,
      l2PressureFormOn_symm, ← G.fullRect_cells, ← rectIntegral_eq_l2PressureFormOn_const,
      vecMeanWeight, mul_comm]

private lemma forall_span_range_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (b : Fin N → E) (f : E →ₗ[ℝ] ℝ) :
    (∀ w ∈ Submodule.span ℝ (Set.range b), f w = 0) ↔ ∀ k : Fin N, f (b k) = 0 :=
  ⟨fun h k ↦ h (b k) (Submodule.subset_span ⟨k, rfl⟩), fun h _ hw ↦ by
    have hle : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact h k
    exact hle hw⟩

/-- General boundary equivalence for Step 1: variational capillary velocity equation on
`span (range ψ)` holds iff the projected matrix equation holds. -/
theorem isCapillaryVelStep_iff_matrixEq_general (G : NestedGrid2D) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (κ pcField : P0Space G.fineN1 G.fineN2)
    (pcBdry : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) (xc : Fin Nv → ℝ) :
    IsCapillaryVelStep G (Submodule.span ℝ (Set.range ψ)) κ pcField pcBdry (velOfCoeff ψ xc) ↔
      (matAH G κ ψ).mulVec xc =
        Matrix.mulVec (velMapMatrix G ψ)ᵀ ((matB G).mulVec (finePressCoord G pcField)) -
          vecDBdryH G pcBdry ψ := by
  let diffLin : RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ darcyFormOn G G.fullCells κ (velOfCoeff ψ xc) w -
        (bFormOn G G.fullCells w pcField - bdryDirichletForm G w pcBdry)
      map_add' := fun _ _ ↦ by
        rw [darcyFormOn_add_right, bFormOn_add_left, bdryDirichletForm_add_left]; ring
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, darcyFormOn_smul_right, bFormOn_smul_left,
          bdryDirichletForm_smul_left]; ring }
  rw [isCapillaryVelStep_iff, and_iff_right (velOfCoeff_mem_span ψ xc)]
  have hiff : (∀ w ∈ Submodule.span ℝ (Set.range ψ),
      darcyFormOn G G.fullCells κ (velOfCoeff ψ xc) w =
        bFormOn G G.fullCells w pcField - bdryDirichletForm G w pcBdry) ↔
      ∀ k : Fin Nv, diffLin (ψ k) = 0 := by
    simpa only [diffLin, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero] using
      forall_span_range_iff ψ diffLin
  rw [hiff, funext_iff]; refine forall_congr' fun k ↦ ?_
  simp only [diffLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, sub_eq_zero,
    matAH_mulVec_apply, velMapMatrix_transpose_mulVec_matB, vecDBdryH_apply]

/-- Constant-boundary Step 1 variational-to-matrix equivalence for `IsCapillaryVelStep`. -/
theorem isCapillaryVelStep_iff_matrixEq (G : NestedGrid2D) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (κ pcField : P0Space G.fineN1 G.fineN2)
    (pwB pnB : ℝ) (xc : Fin Nv → ℝ) :
    IsCapillaryVelStep G (Submodule.span ℝ (Set.range ψ)) κ pcField
        (fun _ _ _ ↦ pnB - pwB) (velOfCoeff ψ xc) ↔
      (matAH G κ ψ).mulVec xc =
        Matrix.mulVec (velMapMatrix G ψ)ᵀ ((matB G).mulVec (finePressCoord G pcField)) -
          (pnB - pwB) • vecDH G ψ := by
  rw [isCapillaryVelStep_iff_matrixEq_general]
  have hD : vecDBdryH G (fun _ _ _ ↦ pnB - pwB) ψ = (pnB - pwB) • vecDH G ψ := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, vecDBdryH_apply, vecDH_apply, bdryDirichletForm_const_right]
  rw [hD]

/-- Step 2 variational-to-matrix equivalence for `IsMultiscaleStep` with zero-mean pressure
constraint. -/
theorem isMultiscaleStep_iff_matrixEq (G : NestedGrid2D) (F : TwoPhaseFluid) {Nv Nq : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2)
    (κ Sw Ft : P0Space G.fineN1 G.fineN2) (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB : ℝ) (xc utVec : Fin Nv → ℝ) (pwVec : Fin Nq → ℝ) :
    IsMultiscaleStep G F (Submodule.span ℝ (Set.range ψ)) (Submodule.span ℝ (Set.range pBasis))
        κ Sw Ft uPhase (fun _ _ _ ↦ pwB) (velOfCoeff ψ xc) (velOfCoeff ψ utVec)
        (pressOfCoeff pBasis pwVec) ↔
      ((matAH G κ ψ).mulVec utVec - (matBH G ψ pBasis).mulVec pwVec =
          (matAcH G F κ Sw ψ).mulVec xc - pwB • vecDH G ψ) ∧
      (-(Matrix.mulVec (matBPhaseH G F uPhase .wetting Sw ψ pBasis +
          matBPhaseH G F uPhase .nonwetting Sw ψ pBasis)ᵀ utVec) = -vecFH G pBasis Ft) ∧
      dotProduct (vecMeanWeight G pBasis) pwVec = 0 := by
  let velLin : RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ (darcyFormOn G G.fullCells κ (velOfCoeff ψ utVec) w -
          bFormOn G G.fullCells w (pressOfCoeff pBasis pwVec)) -
        (capCouplingFormOn G G.fullCells F κ Sw (velOfCoeff ψ xc) w -
          bdryDirichletForm G w (fun _ _ _ ↦ pwB))
      map_add' := fun _ _ ↦ by
        rw [darcyFormOn_add_right, bFormOn_add_left, capCouplingFormOn_add_right,
          bdryDirichletForm_add_left]; ring
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, darcyFormOn_smul_right, bFormOn_smul_left,
          capCouplingFormOn_smul_right, bdryDirichletForm_smul_left]; ring }
  let pressLin : P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦
        betaTotal G F uPhase (velOfCoeff ψ utVec) q Sw - l2PressureFormOn G G.fullCells Ft q
      map_add' := fun _ _ ↦ by rw [betaTotal_add_right, l2PressureFormOn_add_right]; ring
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, betaTotal_def, betaPhase_smul_right,
          l2PressureFormOn_smul_right]; ring }
  rw [isMultiscaleStep_iff, and_iff_right (velOfCoeff_mem_span ψ utVec),
    and_iff_right (pressOfCoeff_mem_span pBasis pwVec), rectIntegral_pressOfCoeff]
  have hv_iff : (∀ w ∈ Submodule.span ℝ (Set.range ψ),
      darcyFormOn G G.fullCells κ (velOfCoeff ψ utVec) w -
          bFormOn G G.fullCells w (pressOfCoeff pBasis pwVec) =
        capCouplingFormOn G G.fullCells F κ Sw (velOfCoeff ψ xc) w -
          bdryDirichletForm G w (fun _ _ _ ↦ pwB)) ↔
      (matAH G κ ψ).mulVec utVec - (matBH G ψ pBasis).mulVec pwVec =
        (matAcH G F κ Sw ψ).mulVec xc - pwB • vecDH G ψ := by
    have h1 := forall_span_range_iff ψ velLin
    simp only [velLin, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero] at h1
    rw [h1, funext_iff]; refine forall_congr' fun k ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matAH_mulVec_apply,
      matBH_mulVec_apply, matAcH_mulVec_apply, vecDH_apply, bdryDirichletForm_const_right]
  have hp_iff : (∀ q ∈ Submodule.span ℝ (Set.range pBasis),
      betaTotal G F uPhase (velOfCoeff ψ utVec) q Sw = l2PressureFormOn G G.fullCells Ft q) ↔
      -(Matrix.mulVec (matBPhaseH G F uPhase .wetting Sw ψ pBasis +
          matBPhaseH G F uPhase .nonwetting Sw ψ pBasis)ᵀ utVec) = -vecFH G pBasis Ft := by
    have h2 := forall_span_range_iff pBasis pressLin
    simp only [pressLin, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero] at h2
    rw [h2, neg_inj, funext_iff]; refine forall_congr' fun l ↦ ?_
    rw [Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply, matBPhaseH_transpose_mulVec_apply,
      matBPhaseH_transpose_mulVec_apply, vecFH_apply, betaTotal_def]
  rw [hv_iff, hp_iff]; tauto

/-- Lagrange-multiplier matrix equivalence for Step 2: when
`span (range ψ) ≤ globalNoFlowSubmodule`, `1 ∈ span (range pBasis)`, and `∫_Ω F_t = 0`, any
Lagrange multiplier enforcing the zero-mean pressure constraint vanishes identically. -/
theorem isMultiscaleStep_iff_lagrangeMatrixEq (G : NestedGrid2D) (F : TwoPhaseFluid) {Nv Nq : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (pBasis : Fin Nq → P0Space G.fineN1 G.fineN2)
    (κ Sw Ft : P0Space G.fineN1 G.fineN2) (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB : ℝ) (xc utVec : Fin Nv → ℝ) (pwVec : Fin Nq → ℝ)
    (hVms : Submodule.span ℝ (Set.range ψ) ≤ globalNoFlowSubmodule G)
    (h1 : (1 : P0Space G.fineN1 G.fineN2) ∈ Submodule.span ℝ (Set.range pBasis))
    (hFt : rectIntegral G G.fullRect Ft = 0) :
    IsMultiscaleStep G F (Submodule.span ℝ (Set.range ψ)) (Submodule.span ℝ (Set.range pBasis))
        κ Sw Ft uPhase (fun _ _ _ ↦ pwB) (velOfCoeff ψ xc) (velOfCoeff ψ utVec)
        (pressOfCoeff pBasis pwVec) ↔
      ∃ μ : ℝ,
        ((matAH G κ ψ).mulVec utVec - (matBH G ψ pBasis).mulVec pwVec =
            (matAcH G F κ Sw ψ).mulVec xc - pwB • vecDH G ψ) ∧
        (-(Matrix.mulVec (matBPhaseH G F uPhase .wetting Sw ψ pBasis +
            matBPhaseH G F uPhase .nonwetting Sw ψ pBasis)ᵀ utVec) +
            μ • vecMeanWeight G pBasis = -vecFH G pBasis Ft) ∧
        dotProduct (vecMeanWeight G pBasis) pwVec = 0 := by
  rw [isMultiscaleStep_iff_matrixEq]; constructor
  · rintro ⟨h1eq, h2eq, h3eq⟩; exact ⟨0, h1eq, by simpa using h2eq, h3eq⟩
  · rintro ⟨μ, h1eq, h2eq, h3eq⟩
    obtain ⟨c1, hc1⟩ : ∃ c1 : Fin Nq → ℝ, pressOfCoeff pBasis c1 = 1 :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    have hdot := congrArg (dotProduct c1) h2eq
    have hB0 : dotProduct c1 (Matrix.mulVec (matBPhaseH G F uPhase .wetting Sw ψ pBasis +
          matBPhaseH G F uPhase .nonwetting Sw ψ pBasis)ᵀ utVec) = 0 := by
      rw [dotProduct]
      have hterm : ∀ l : Fin Nq, c1 l *
          (Matrix.mulVec (matBPhaseH G F uPhase .wetting Sw ψ pBasis +
            matBPhaseH G F uPhase .nonwetting Sw ψ pBasis)ᵀ utVec l) =
          betaPhase G F uPhase .wetting (velOfCoeff ψ utVec) (c1 l • pBasis l) Sw +
          betaPhase G F uPhase .nonwetting (velOfCoeff ψ utVec) (c1 l • pBasis l) Sw := fun l ↦ by
        rw [Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply,
          matBPhaseH_transpose_mulVec_apply, matBPhaseH_transpose_mulVec_apply,
          betaPhase_smul_right, betaPhase_smul_right]; ring
      have hsum_α : ∀ α, (∑ l : Fin Nq, betaPhase G F uPhase α (velOfCoeff ψ utVec)
            (c1 l • pBasis l) Sw) =
          betaPhase G F uPhase α (velOfCoeff ψ utVec) (pressOfCoeff pBasis c1) Sw := fun α ↦ by
        rw [pressOfCoeff]; exact (map_sum (betaPhaseLin G F uPhase α Sw (velOfCoeff ψ utVec))
          (fun l ↦ c1 l • pBasis l) Finset.univ).symm
      simp_rw [hterm, Finset.sum_add_distrib, hsum_α, hc1]
      have hut_nf := hVms (velOfCoeff_mem_span ψ utVec)
      have h1fn : (1 : P0Space G.fineN1 G.fineN2) = fun _ _ ↦ 1 := rfl
      rw [h1fn, betaPhase_const_eq_zero_of_mem_globalNoFlow F uPhase .wetting hut_nf Sw 1,
        betaPhase_const_eq_zero_of_mem_globalNoFlow F uPhase .nonwetting hut_nf Sw 1, add_zero]
    have hF0 : dotProduct c1 (vecFH G pBasis Ft) = 0 := by
      rw [dotProduct]; simp_rw [vecFH_apply, ← l2PressureFormOn_smul_right]
      have hsum_f : (∑ x : Fin Nq, l2PressureFormOn G G.fullCells Ft (c1 x • pBasis x)) =
          l2PressureFormOn G G.fullCells Ft (pressOfCoeff pBasis c1) := by
        rw [pressOfCoeff]; exact (map_sum (l2FormLin G Ft) (fun l ↦ c1 l • pBasis l)
          Finset.univ).symm
      rw [hsum_f, hc1, ← G.fullRect_cells]
      exact (rectIntegral_eq_l2PressureFormOn_const G G.fullRect Ft).symm.trans hFt
    have hm_pos : 0 < dotProduct c1 (vecMeanWeight G pBasis) := by
      rw [dotProduct_comm, ← rectIntegral_pressOfCoeff, hc1]
      have h1fn : (1 : P0Space G.fineN1 G.fineN2) = fun _ _ ↦ 1 := rfl
      rw [h1fn, rectIntegral_const, mul_one, ← rectArea_def]; exact rectArea_pos G G.fullRect
    rw [dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_neg, hB0, hF0,
      neg_zero, zero_add, smul_eq_mul] at hdot
    rw [(mul_eq_zero.1 hdot).resolve_right hm_pos.ne', zero_smul, add_zero] at h2eq
    exact ⟨h1eq, h2eq, h3eq⟩

private lemma matBPhase_transpose_mulVec_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) (c : CellIdx G) :
    Matrix.mulVec (matBPhase G F uPhase α Sw)ᵀ (fineVelCoord G u) c =
      betaPhase G F uPhase α u (cellIndicator c.1 c.2) Sw := by
  rw [Matrix.mulVec_apply_eq_sum]
  conv_rhs =>
    change betaPhaseLin G F uPhase α Sw u (cellIndicator c.1 c.2)
    rw [eq_sum_fineVelBasis G u, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [Matrix.transpose_apply, matBPhase, finePressBasis, betaPhaseLin,
      LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]

private lemma matBCap_transpose_mulVec_velMap (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
    {Nv : ℕ} (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (xc : Fin Nv → ℝ) (c : CellIdx G) :
    Matrix.mulVec (matBCap G F uPhase Sw)ᵀ ((velMapMatrix G ψ).mulVec xc) c =
      betaCap G F uPhase (velOfCoeff ψ xc) (cellIndicator c.1 c.2) Sw := by
  have hcoord : (velMapMatrix G ψ).mulVec xc = fineVelCoord G (velOfCoeff ψ xc) := by
    funext e; rw [Matrix.mulVec_apply_eq_sum, velOfCoeff]
    cases e <;> simp only [fineVelCoord, xFlux_sum, yFlux_sum, RT0Space.smul_xFlux,
      RT0Space.smul_yFlux, velMapMatrix] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcoord, Matrix.mulVec_apply_eq_sum]
  conv_rhs =>
    change betaCapLin G F uPhase Sw (velOfCoeff ψ xc) (cellIndicator c.1 c.2)
    rw [eq_sum_fineVelBasis G (velOfCoeff ψ xc), map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [Matrix.transpose_apply, matBCap, finePressBasis, betaCapLin,
      LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- Step 3 cellwise-to-matrix equivalence for the explicit wetting saturation update weighted by
fine cell areas $|K^h_c|$. -/
theorem pimpesSatUpdate_iff_matrixEq (G : NestedGrid2D) (F : TwoPhaseFluid) {Nv : ℕ}
    (ψ : Fin Nv → RT0Space G.fineN1 G.fineN2) (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (Fw SwOld SwNew : P0Space G.fineN1 G.fineN2)
    (ut : RT0Space G.fineN1 G.fineN2) (xc : Fin Nv → ℝ) :
    SwNew = pimpesSatUpdate G F uPhase Δt Fw SwOld ut (velOfCoeff ψ xc) ↔
      ∀ c : CellIdx G,
        G.cellArea c.1 c.2 * (F.porosity * ((SwNew c.1 c.2 - SwOld c.1 c.2) / Δt)) =
          (-(Matrix.mulVec (matBPhase G F uPhase .wetting SwOld)ᵀ (fineVelCoord G ut)) +
            Matrix.mulVec (matBCap G F uPhase SwOld)ᵀ ((velMapMatrix G ψ).mulVec xc) +
            vecF G Fw) c := by
  have hφ : F.porosity ≠ 0 := F.porosity_pos.ne'
  constructor
  · intro heq ⟨i, j⟩
    have hA : G.cellArea i j ≠ 0 := (G.cellArea_pos i j).ne'
    have hij := congrFun (congrFun heq i) j; rw [pimpesSatUpdate_apply] at hij
    simp only [Pi.add_apply, Pi.neg_apply, matBPhase_transpose_mulVec_apply,
      matBCap_transpose_mulVec_velMap, vecF, finePressBasis]
    rw [hij]; field_simp [hA, hφ, hΔt]; ring
  · intro hmat; funext i j
    have hA : G.cellArea i j ≠ 0 := (G.cellArea_pos i j).ne'
    have hc := hmat (i, j)
    simp only [Pi.add_apply, Pi.neg_apply, matBPhase_transpose_mulVec_apply,
      matBCap_transpose_mulVec_velMap, vecF, finePressBasis] at hc
    rw [pimpesSatUpdate_apply]
    have hlin : F.porosity * G.cellArea i j * (SwNew i j - SwOld i j) =
        Δt * (l2PressureFormOn G G.fullCells Fw (cellIndicator i j) -
          betaPhase G F uPhase .wetting ut (cellIndicator i j) SwOld +
          betaCap G F uPhase (velOfCoeff ψ xc) (cellIndicator i j) SwOld) := by
      have h1 : G.cellArea i j * (F.porosity * (SwNew i j - SwOld i j)) / Δt =
          l2PressureFormOn G G.fullCells Fw (cellIndicator i j) -
            betaPhase G F uPhase .wetting ut (cellIndicator i j) SwOld +
            betaCap G F uPhase (velOfCoeff ψ xc) (cellIndicator i j) SwOld := by
        rw [show G.cellArea i j * (F.porosity * (SwNew i j - SwOld i j)) / Δt =
          G.cellArea i j * (F.porosity * ((SwNew i j - SwOld i j) / Δt)) by ring, hc]; ring
      have h2 := congrArg (· * Δt) h1; rw [div_mul_cancel₀ _ hΔt] at h2
      linarith
    apply mul_left_cancel₀ (mul_ne_zero hφ hA)
    calc F.porosity * G.cellArea i j * SwNew i j
        = F.porosity * G.cellArea i j * SwOld i j +
            F.porosity * G.cellArea i j * (SwNew i j - SwOld i j) := by ring
      _ = _ := by rw [hlin]; field_simp [hφ, hA]

end Papers.arxiv_2607_15063
