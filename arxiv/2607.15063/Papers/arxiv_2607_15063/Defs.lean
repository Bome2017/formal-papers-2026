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

public import Papers.arxiv_2607_15063.GridOps

/-!
# Fine-Grid and Multiscale P-IMPES Discretizations, Upwind Fluxes, and Front-Layer Operators

This module formalizes the spatial and temporal discretization operators for the
physics-preserving IMPES (P-IMPES) scheme and adaptive mixed CEM-GMsFEM on two-level nested
Cartesian grids under standard Lean axioms, building on the permeability, edge-flux, and norm
primitives in `Papers.arxiv_2607_15063.GridOps`.

## Main declarations

* `Papers.arxiv_2607_15063.cellIndicator`, `Papers.arxiv_2607_15063.reconstructPhaseVel`,
  `Papers.arxiv_2607_15063.upwindWetSat`, `Papers.arxiv_2607_15063.betaPhase`,
  `Papers.arxiv_2607_15063.betaCap`, `Papers.arxiv_2607_15063.betaTotal`: cell indicator
  functions, reconstructed phase velocities, upwind wetting saturation, and upwind
  transport/capillary bilinear forms.
* `Papers.arxiv_2607_15063.FinePIMPESSystem`, `Papers.arxiv_2607_15063.IsCapillaryVelStep`,
  `Papers.arxiv_2607_15063.IsMultiscaleStep`, `Papers.arxiv_2607_15063.fineResidual`,
  `Papers.arxiv_2607_15063.markedCoarseSet`, `Papers.arxiv_2607_15063.enrichedVelSubmodule`,
  `Papers.arxiv_2607_15063.IsPostprocessedStep`, `Papers.arxiv_2607_15063.pimpesSatUpdate`:
  fine-scale and general-subspace multiscale P-IMPES step equations, residual-driven selective
  coarse marking, enriched velocity spaces, and explicit cellwise saturation updates.
* `Papers.arxiv_2607_15063.IsFineZeroCapSolution`,
  `Papers.arxiv_2607_15063.IsEnrichedMultiscaleSolution`,
  `Papers.arxiv_2607_15063.upwindUpdateOp`, `Papers.arxiv_2607_15063.SameUpwindDirection`,
  `Papers.arxiv_2607_15063.UpwindStencilClosed`, `Papers.arxiv_2607_15063.FrontLayerDecomp`:
  reduced zero-capillary Darcy systems, explicit Buckley–Leverett upwind operator $\mathcal{L}_u$,
  same-direction flux-difference identity, and front-layer decomposition structure.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 2.2 (lines 155–203):
  fine-scale P-IMPES system `(2.3)`–`(2.8)` and upwind numerical flux forms `(2.9)`–`(2.10)`.
* `main.tex`, Section 3 (lines 360–531): multiscale P-IMPES
  steps `(3.1)`–`(3.5)`, fine-grid mass residual, marked coarse set, and postprocessed system
  `(3.6)`–`(3.7)`.
* `main.tex`, Sections 4.1–4.3 (lines 648–677, 728–764,
  870–977, 1296–1335): phase-flux update representation `(4.4)`–`(4.5)`, reduced Darcy systems
  `(4.6)`–`(4.9)`, same-direction condition `(4.10)`, front-layer modulus `(4.11)`, and upwind
  operator `(4.12)`.
-/

public section

noncomputable section

open FiniteElement.MixedCEM

namespace Papers.arxiv_2607_15063

/-! ### 1. Reconstructed Phase Velocities, Upwind Forms, and P-IMPES Step Equations -/

/-- Indicator function $\mathbf{1}_{K^h_{i,j}} \in Q_h$ of fine cell `(i, j)`. -/
def cellIndicator {M₁ M₂ : ℕ} (i : Fin M₁) (j : Fin M₂) : P0Space M₁ M₂ :=
  fun i' j' ↦ if i' = i ∧ j' = j then 1 else 0

theorem cellIndicator_def {M₁ M₂ : ℕ} (i : Fin M₁) (j : Fin M₂) :
    cellIndicator i j = fun i' j' ↦ if i' = i ∧ j' = j then 1 else 0 := by rfl

@[simp] theorem cellIndicator_apply {M₁ M₂ : ℕ} (i i' : Fin M₁) (j j' : Fin M₂) :
    cellIndicator i j i' j' = if i' = i ∧ j' = j then 1 else 0 := by rfl

theorem l2PressureFormOn_fullCells_cellIndicator (G : NestedGrid2D)
    (p : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    l2PressureFormOn G G.fullCells p (cellIndicator i j) = G.cellArea i j * p i j := by
  rw [l2PressureFormOn_def, G.fullCells_eq_univ, Finset.sum_eq_single (i, j)]
  · simp
  · rintro ⟨i', j'⟩ _ hne
    have hnot : ¬ (i' = i ∧ j' = j) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem l2PressureFormOn_univ_cellIndicator (G : NestedGrid2D)
    (p : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    l2PressureFormOn G Finset.univ p (cellIndicator i j) = G.cellArea i j * p i j := by
  simpa only [NestedGrid2D.fullCells_eq_univ] using
    l2PressureFormOn_fullCells_cellIndicator G p i j

theorem bFormOn_fullCells_cellIndicator (G : NestedGrid2D)
    (v : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    bFormOn G G.fullCells v (cellIndicator i j) = G.cellArea i j * RT0Space.divOp G v i j := by
  rw [bFormOn_def, G.fullCells_eq_univ, Finset.sum_eq_single (i, j)]
  · simp
  · rintro ⟨i', j'⟩ _ hne
    have hnot : ¬ (i' = i ∧ j' = j) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem bFormOn_univ_cellIndicator (G : NestedGrid2D)
    (v : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    bFormOn G Finset.univ v (cellIndicator i j) = G.cellArea i j * RT0Space.divOp G v i j := by
  simpa only [NestedGrid2D.fullCells_eq_univ] using
    bFormOn_fullCells_cellIndicator G v i j

private def vertEdgeAvg (G : NestedGrid2D) (g : P0Space G.fineN1 G.fineN2)
    (i : Fin (G.fineN1 + 1)) (j : Fin G.fineN2) : ℝ :=
  if i.1 = 0 then g ⟨0, G.fineN1_pos⟩ j
  else if h1 : i.1 < G.fineN1 then
    (g ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) h1⟩ j + g ⟨i.1, h1⟩ j) / 2
  else g ⟨G.fineN1 - 1, Nat.sub_lt G.fineN1_pos Nat.one_pos⟩ j

private def horizEdgeAvg (G : NestedGrid2D) (g : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin (G.fineN2 + 1)) : ℝ :=
  if j.1 = 0 then g i ⟨0, G.fineN2_pos⟩
  else if h1 : j.1 < G.fineN2 then
    (g i ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) h1⟩ + g i ⟨j.1, h1⟩) / 2
  else g i ⟨G.fineN2 - 1, Nat.sub_lt G.fineN2_pos Nat.one_pos⟩

private lemma vertEdgeAvg_add (G : NestedGrid2D) (g₁ g₂ : P0Space G.fineN1 G.fineN2)
    (i : Fin (G.fineN1 + 1)) (j : Fin G.fineN2) :
    vertEdgeAvg G (g₁ + g₂) i j = vertEdgeAvg G g₁ i j + vertEdgeAvg G g₂ i j := by
  dsimp only [vertEdgeAvg, Pi.add_apply]; split_ifs <;> ring

private lemma horizEdgeAvg_add (G : NestedGrid2D) (g₁ g₂ : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin (G.fineN2 + 1)) :
    horizEdgeAvg G (g₁ + g₂) i j = horizEdgeAvg G g₁ i j + horizEdgeAvg G g₂ i j := by
  dsimp only [horizEdgeAvg, Pi.add_apply]; split_ifs <;> ring

private lemma vertEdgeAvg_const (G : NestedGrid2D) (c : ℝ)
    (i : Fin (G.fineN1 + 1)) (j : Fin G.fineN2) :
    vertEdgeAvg G (fun _ _ ↦ c) i j = c := by
  dsimp only [vertEdgeAvg]; split_ifs <;> ring

private lemma horizEdgeAvg_const (G : NestedGrid2D) (c : ℝ)
    (i : Fin G.fineN1) (j : Fin (G.fineN2 + 1)) :
    horizEdgeAvg G (fun _ _ ↦ c) i j = c := by
  dsimp only [horizEdgeAvg]; split_ifs <;> ring

/-- Reconstructed $\mathrm{RT}_0$ normal-flux field $\{\mathbf{u}_\alpha \cdot \mathbf{n}\}_e$ of
phase $\alpha$ obtained by averaging the cellwise phase-velocity law
$\mathbf{u}_\alpha = f_\alpha(S_w)\mathbf{u}_t -
  \sigma_\alpha f_w(S_w) f_n(S_w)\boldsymbol{\xi}_c$
across each fine-grid edge. -/
def reconstructPhaseVel (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (α : Phase) : RT0Space G.fineN1 G.fineN2 where
  xFlux i j :=
    vertEdgeAvg G (fun r s ↦ F.fracFlow α (Sw r s)) i j * ut.xFlux i j -
      α.sign * vertEdgeAvg G
        (fun r s ↦ F.fracFlow .wetting (Sw r s) * F.fracFlow .nonwetting (Sw r s)) i j *
        ξc.xFlux i j
  yFlux i j :=
    horizEdgeAvg G (fun r s ↦ F.fracFlow α (Sw r s)) i j * ut.yFlux i j -
      α.sign * horizEdgeAvg G
        (fun r s ↦ F.fracFlow .wetting (Sw r s) * F.fracFlow .nonwetting (Sw r s)) i j *
        ξc.yFlux i j

/-- Reconstructed phase velocities sum identically to total velocity $\mathbf{u}_t$ on every
fine edge. -/
@[simp] theorem reconstructPhaseVel_wetting_add_nonwetting (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    reconstructPhaseVel G F Sw ut ξc .wetting +
      reconstructPhaseVel G F Sw ut ξc .nonwetting = ut := by
  have hf : (fun r s ↦ F.fracFlow .wetting (Sw r s)) +
      (fun r s ↦ F.fracFlow .nonwetting (Sw r s)) = fun _ _ ↦ (1 : ℝ) := by
    funext r s; exact F.fracFlow_wetting_add_nonwetting (Sw r s)
  ext i j
  · simp only [RT0Space.add_xFlux, reconstructPhaseVel, Phase.sign_wetting, Phase.sign_nonwetting]
    have hsum := vertEdgeAvg_add G (fun r s ↦ F.fracFlow .wetting (Sw r s))
      (fun r s ↦ F.fracFlow .nonwetting (Sw r s)) i j
    rw [hf, vertEdgeAvg_const] at hsum
    linarith [congrArg (· * ut.xFlux i j) hsum]
  · simp only [RT0Space.add_yFlux, reconstructPhaseVel, Phase.sign_wetting, Phase.sign_nonwetting]
    have hsum := horizEdgeAvg_add G (fun r s ↦ F.fracFlow .wetting (Sw r s))
      (fun r s ↦ F.fracFlow .nonwetting (Sw r s)) i j
    rw [hf, horizEdgeAvg_const] at hsum
    linarith [congrArg (· * ut.yFlux i j) hsum]

@[simp] theorem swapPhases_reconstructPhaseVel (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) (α : Phase) :
    reconstructPhaseVel G F.swapPhases (fun i j ↦ 1 - Sw i j) ut (-ξc) α =
      reconstructPhaseVel G F Sw ut ξc α.other := by
  have hf : (fun r s ↦ F.swapPhases.fracFlow α (1 - Sw r s)) =
      fun r s ↦ F.fracFlow α.other (Sw r s) := funext fun r ↦ funext fun s ↦
    F.swapPhases_fracFlow α (Sw r s)
  have hprod : (fun r s ↦ F.swapPhases.fracFlow .wetting (1 - Sw r s) *
        F.swapPhases.fracFlow .nonwetting (1 - Sw r s)) =
      fun r s ↦ F.fracFlow .wetting (Sw r s) * F.fracFlow .nonwetting (Sw r s) := by
    funext r s; rw [F.swapPhases_fracFlow, F.swapPhases_fracFlow, Phase.other_wetting,
      Phase.other_nonwetting, mul_comm]
  ext i j <;> simp only [reconstructPhaseVel, hf, hprod, RT0Space.neg_xFlux, RT0Space.neg_yFlux,
    Phase.sign_other] <;> ring

theorem reconstructPhaseVel_mem_globalNoFlow {G : NestedGrid2D} (F : TwoPhaseFluid)
    (Sw : P0Space G.fineN1 G.fineN2) {ut ξc : RT0Space G.fineN1 G.fineN2}
    (hut : ut ∈ globalNoFlowSubmodule G) (hξc : ξc ∈ globalNoFlowSubmodule G) (α : Phase) :
    reconstructPhaseVel G F Sw ut ξc α ∈ globalNoFlowSubmodule G := by
  rw [mem_globalNoFlowSubmodule_iff] at hut hξc ⊢
  refine ⟨fun i j hne ↦ ?_, fun i j hne ↦ ?_⟩
  · by_contra hnot
    have h1 : ut.xFlux i j = 0 := by_contra fun h ↦ hnot (hut.1 i j h)
    have h2 : ξc.xFlux i j = 0 := by_contra fun h ↦ hnot (hξc.1 i j h)
    exact hne (by simp [reconstructPhaseVel, h1, h2])
  · by_contra hnot
    have h1 : ut.yFlux i j = 0 := by_contra fun h ↦ hnot (hut.2 i j h)
    have h2 : ξc.yFlux i j = 0 := by_contra fun h ↦ hnot (hξc.2 i j h)
    exact hne (by simp [reconstructPhaseVel, h1, h2])

/-- Canonical upwind side selector on edge `d`, breaking zero-flux ties consistently with the
ambient axis orientation so every shared interior edge has a single-valued upwind saturation. -/
def upwindSelfCond (flux : ℝ) (d : Dir2D) : Prop :=
  match d with | .east | .north => 0 ≤ flux | .west | .south => 0 < flux

instance instDecidableUpwindSelfCond (flux : ℝ) (d : Dir2D) :
    Decidable (upwindSelfCond flux d) := by
  cases d
  · exact inferInstanceAs (Decidable (0 < flux))
  · exact inferInstanceAs (Decidable (0 ≤ flux))
  · exact inferInstanceAs (Decidable (0 < flux))
  · exact inferInstanceAs (Decidable (0 ≤ flux))

theorem upwindSelfCond_of_pos {flux : ℝ} (h : 0 < flux) (d : Dir2D) :
    upwindSelfCond flux d := by cases d <;> dsimp only [upwindSelfCond] <;> linarith

theorem not_upwindSelfCond_of_neg {flux : ℝ} (h : flux < 0) (d : Dir2D) :
    ¬ upwindSelfCond flux d := by cases d <;> dsimp only [upwindSelfCond] <;> linarith

theorem upwindSelfCond_neg_opposite (flux : ℝ) (d : Dir2D) :
    upwindSelfCond (-flux) d.opposite ↔ ¬ upwindSelfCond flux d := by
  cases d <;> simp only [Dir2D.opposite_west, Dir2D.opposite_east, Dir2D.opposite_south,
    Dir2D.opposite_north, upwindSelfCond, not_lt, not_le] <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Upwind wetting saturation $S_{w,\alpha}^{*,h}|_e$ on edge `d` of fine cell `(i, j)` induced by
phase normal-flux field `uPhase α`. On outer boundary inflow edges $\Gamma_{\mathrm{in}}$,
`neighborVal` clamps to `Sw i j` matching $S_{w,\alpha}^{*,h}|_e = S_w^h|_{K^h}$. -/
def upwindWetSat (G : NestedGrid2D) (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (α : Phase) (Sw : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) : ℝ :=
  if upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d then Sw i j
  else neighborVal Sw i j d

theorem upwindWetSat_def (G : NestedGrid2D) (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (α : Phase) (Sw : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    upwindWetSat G uPhase α Sw i j d =
      if upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d then Sw i j
      else neighborVal Sw i j d := by rfl

/-- Upwind saturation $S_\alpha^{*,h}|_e$ of phase $\alpha$ on edge `d` of cell `(i, j)`. -/
def upwindPhaseSat (G : NestedGrid2D) (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (α : Phase) (Sw : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) : ℝ :=
  α.sat (upwindWetSat G uPhase α Sw i j d)

@[simp] theorem one_sub_upwindPhaseSat_nonwetting (G : NestedGrid2D)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    1 - upwindPhaseSat G uPhase .nonwetting Sw i j d =
      upwindWetSat G uPhase .nonwetting Sw i j d := by simp [upwindPhaseSat]

theorem upwindWetSat_of_flux_pos {G : NestedGrid2D}
    {uPhase : Phase → RT0Space G.fineN1 G.fineN2} {α : Phase}
    (Sw : P0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2} {d : Dir2D}
    (h : 0 < cellOutwardFlux (uPhase α) i j d) : upwindWetSat G uPhase α Sw i j d = Sw i j := by
  rw [upwindWetSat_def, ite_eq_left_iff.mpr fun hn ↦ absurd (upwindSelfCond_of_pos h d) hn]

theorem upwindWetSat_of_flux_neg {G : NestedGrid2D}
    {uPhase : Phase → RT0Space G.fineN1 G.fineN2} {α : Phase}
    (Sw : P0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2} {d : Dir2D}
    (h : cellOutwardFlux (uPhase α) i j d < 0) :
    upwindWetSat G uPhase α Sw i j d = neighborVal Sw i j d := by
  rw [upwindWetSat_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_upwindSelfCond_of_neg h d)]

theorem upwindWetSat_of_isBdryEdge {G : NestedGrid2D}
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2} {d : Dir2D}
    (h : isBdryEdge G i j d = true) : upwindWetSat G uPhase α Sw i j d = Sw i j := by
  rw [upwindWetSat_def, neighborVal_of_isBdryEdge Sw h, ite_id]

/-- Single-valuedness of `upwindWetSat` across every shared interior fine edge. -/
theorem upwindWetSat_neighborCell_opposite {G : NestedGrid2D}
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2} {d : Dir2D}
    (h : isBdryEdge G i j d = false) :
    upwindWetSat G uPhase α Sw (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite =
      upwindWetSat G uPhase α Sw i j d := by
  rw [upwindWetSat_def, upwindWetSat_def, cellOutwardFlux_neighborCell_opposite (uPhase α) h]
  have hnb := neighborCell_opposite_of_not_bdry h
  have hval : neighborVal Sw (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite =
      Sw i j := by
    rw [neighborVal_apply]
    change Sw (neighborCell G (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite).1
      (neighborCell G (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite).2 = Sw i j
    rw [hnb]
  rw [hval]
  by_cases hc : upwindSelfCond (cellOutwardFlux (uPhase α) i j d) d
  · have hnc : ¬ upwindSelfCond (-cellOutwardFlux (uPhase α) i j d) d.opposite := by
      rw [upwindSelfCond_neg_opposite]; exact not_not.mpr hc
    simp [hc, hnc]
  · have hpc : upwindSelfCond (-cellOutwardFlux (uPhase α) i j d) d.opposite :=
      (upwindSelfCond_neg_opposite _ _).mpr hc
    simp only [hc, ↓reduceIte, hpc, neighborVal_eq_neighborCell]

@[simp] theorem upwindWetSat_const (G : NestedGrid2D)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (s₀ : ℝ)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    upwindWetSat G uPhase α (fun _ _ ↦ s₀) i j d = s₀ := by
  simp [upwindWetSat_def, neighborVal_apply]

theorem upwindWetSat_mem_Icc {G : NestedGrid2D}
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    {Sw : P0Space G.fineN1 G.fineN2} {a b : ℝ} (hSw : ∀ i j, Sw i j ∈ Set.Icc a b)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    upwindWetSat G uPhase α Sw i j d ∈ Set.Icc a b := by
  rw [upwindWetSat_def, neighborVal_apply]; split_ifs <;> exact hSw _ _

@[simp] theorem swapPhases_upwindWetSat (G : NestedGrid2D)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    upwindWetSat G (fun β ↦ uPhase β.other) α (fun r s ↦ 1 - Sw r s) i j d =
      1 - upwindWetSat G uPhase α.other Sw i j d := by
  rw [upwindWetSat_def, upwindWetSat_def]; split_ifs <;> simp [neighborVal_apply]

/-- Upwind convective bilinear form $\beta_\alpha(v, q; S_w) = \sum_{K^h} \int_{\partial K^h}
f_\alpha(S_{w,\alpha}^{*,h}) (v \cdot \mathbf{n}) q$ (`(2.9)`). -/
def betaPhase (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ i : Fin G.fineN1, ∑ j : Fin G.fineN2,
    q i j * ∑ d : Dir2D,
      edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        cellOutwardFlux v i j d

theorem betaPhase_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaPhase G F uPhase α v q Sw =
      ∑ i : Fin G.fineN1, ∑ j : Fin G.fineN2,
        q i j * ∑ d : Dir2D,
          edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            cellOutwardFlux v i j d := by rfl

/-- Upwind capillary bilinear form $\beta_c(v, q; S_w) = \sum_{K^h} \int_{\partial K^h}
f_n(S_{w,n}^{*,h}) f_w(S_{w,w}^{*,h}) (v \cdot \mathbf{n}) q$ (`(2.10)`). -/
def betaCap (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ i : Fin G.fineN1, ∑ j : Fin G.fineN2,
    q i j * ∑ d : Dir2D,
      edgeLength G i j d *
        (F.fracFlow .nonwetting (upwindWetSat G uPhase .nonwetting Sw i j d) *
          F.fracFlow .wetting (upwindWetSat G uPhase .wetting Sw i j d)) *
        cellOutwardFlux v i j d

theorem betaCap_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase v q Sw =
      ∑ i : Fin G.fineN1, ∑ j : Fin G.fineN2,
        q i j * ∑ d : Dir2D,
          edgeLength G i j d *
            (F.fracFlow .nonwetting (upwindWetSat G uPhase .nonwetting Sw i j d) *
              F.fracFlow .wetting (upwindWetSat G uPhase .wetting Sw i j d)) *
            cellOutwardFlux v i j d := by rfl

/-- Total upwind flux bilinear form $\beta_t = \beta_w + \beta_n$. -/
def betaTotal (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) : ℝ :=
  betaPhase G F uPhase .wetting v q Sw + betaPhase G F uPhase .nonwetting v q Sw

theorem betaTotal_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaTotal G F uPhase v q Sw =
      betaPhase G F uPhase .wetting v q Sw + betaPhase G F uPhase .nonwetting v q Sw := by rfl

theorem sum_betaPhase (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    (∑ α : Phase, betaPhase G F uPhase α v q Sw) = betaTotal G F uPhase v q Sw := by
  rw [Phase.sum_phase, betaTotal_def]

@[simp] theorem betaPhase_zero_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (q Sw : P0Space G.fineN1 G.fineN2) : betaPhase G F uPhase α 0 q Sw = 0 := by
  simp [betaPhase_def]

@[simp] theorem betaPhase_zero_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2) :
    betaPhase G F uPhase α v 0 Sw = 0 := by simp [betaPhase_def]

theorem betaPhase_add_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v₁ v₂ : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaPhase G F uPhase α (v₁ + v₂) q Sw =
      betaPhase G F uPhase α v₁ q Sw + betaPhase G F uPhase α v₂ q Sw := by
  simp only [betaPhase_def, cellOutwardFlux_add, mul_add, Finset.sum_add_distrib]

theorem betaPhase_add_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (q₁ q₂ Sw : P0Space G.fineN1 G.fineN2) :
    betaPhase G F uPhase α v (q₁ + q₂) Sw =
      betaPhase G F uPhase α v q₁ Sw + betaPhase G F uPhase α v q₂ Sw := by
  simp only [betaPhase_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem betaPhase_smul_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (c : ℝ) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaPhase G F uPhase α v (c • q) Sw = c * betaPhase G F uPhase α v q Sw := by
  simp only [betaPhase_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem betaTotal_add_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q₁ q₂ Sw : P0Space G.fineN1 G.fineN2) :
    betaTotal G F uPhase v (q₁ + q₂) Sw =
      betaTotal G F uPhase v q₁ Sw + betaTotal G F uPhase v q₂ Sw := by
  simp only [betaTotal_def, betaPhase_add_right]; ring

@[simp] theorem betaCap_zero_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase 0 q Sw = 0 := by simp [betaCap_def]

@[simp] theorem betaCap_zero_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase v 0 Sw = 0 := by simp [betaCap_def]

theorem betaCap_neg_left (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase (-v) q Sw = -betaCap G F uPhase v q Sw := by
  simp only [betaCap_def, cellOutwardFlux_neg, mul_neg, Finset.sum_neg_distrib]

theorem betaCap_add_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q₁ q₂ Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase v (q₁ + q₂) Sw =
      betaCap G F uPhase v q₁ Sw + betaCap G F uPhase v q₂ Sw := by
  simp only [betaCap_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem betaPhase_cellIndicator (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    betaPhase G F uPhase α v (cellIndicator i j) Sw =
      ∑ d : Dir2D, edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        cellOutwardFlux v i j d := by
  rw [betaPhase_def, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem betaCap_cellIndicator (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (Sw : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    betaCap G F uPhase v (cellIndicator i j) Sw =
      ∑ d : Dir2D, edgeLength G i j d *
        (F.fracFlow .nonwetting (upwindWetSat G uPhase .nonwetting Sw i j d) *
          F.fracFlow .wetting (upwindWetSat G uPhase .wetting Sw i j d)) *
        cellOutwardFlux v i j d := by
  rw [betaCap_def, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Global conservation of `betaPhase` against constant test functions for homogeneous no-flow
velocities. -/
theorem betaPhase_const_eq_zero_of_mem_globalNoFlow {G : NestedGrid2D} (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ globalNoFlowSubmodule G)
    (Sw : P0Space G.fineN1 G.fineN2) (c : ℝ) :
    betaPhase G F uPhase α v (fun _ _ ↦ c) Sw = 0 := by
  rw [betaPhase_def]
  simp_rw [← Finset.mul_sum]
  rw [sum_edgeLength_mul_weight_mul_cellOutwardFlux_eq_zero hv
    (fun i j d ↦ F.fracFlow α (upwindWetSat G uPhase α Sw i j d))
    (fun i j d hb ↦ by rw [upwindWetSat_neighborCell_opposite uPhase α Sw hb]), mul_zero]

/-- Global conservation of `betaCap` against constant test functions for homogeneous no-flow
velocities. -/
theorem betaCap_const_eq_zero_of_mem_globalNoFlow {G : NestedGrid2D} (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ globalNoFlowSubmodule G)
    (Sw : P0Space G.fineN1 G.fineN2) (c : ℝ) :
    betaCap G F uPhase v (fun _ _ ↦ c) Sw = 0 := by
  rw [betaCap_def]
  simp_rw [← Finset.mul_sum]
  rw [sum_edgeLength_mul_weight_mul_cellOutwardFlux_eq_zero hv
    (fun i j d ↦ F.fracFlow .nonwetting (upwindWetSat G uPhase .nonwetting Sw i j d) *
      F.fracFlow .wetting (upwindWetSat G uPhase .wetting Sw i j d))
    (fun i j d hb ↦ by
      rw [upwindWetSat_neighborCell_opposite uPhase .nonwetting Sw hb,
        upwindWetSat_neighborCell_opposite uPhase .wetting Sw hb]), mul_zero]

/-- Initial-time / spatially-uniform saturation reduction of `betaPhase` (`main.tex` L200). -/
theorem betaPhase_const_sat (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) (s₀ : ℝ) :
    betaPhase G F uPhase α v q (fun _ _ ↦ s₀) =
      F.fracFlow α s₀ * bFormOn G G.fullCells v q := by
  rw [betaPhase_def, bFormOn_def, G.fullCells_eq_univ, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [upwindWetSat_const]
  have hdiv := sum_edgeLength_mul_cellOutwardFlux G v i j
  have hpull : (∑ d : Dir2D, edgeLength G i j d * F.fracFlow α s₀ * cellOutwardFlux v i j d) =
      F.fracFlow α s₀ * ∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux v i j d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hpull, hdiv]; ring

/-- Initial-time / spatially-uniform saturation reduction of `betaCap` (`main.tex` L201). -/
theorem betaCap_const_sat (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) (s₀ : ℝ) :
    betaCap G F uPhase v q (fun _ _ ↦ s₀) =
      (F.fracFlow .wetting s₀ * F.fracFlow .nonwetting s₀) * bFormOn G G.fullCells v q := by
  rw [betaCap_def, bFormOn_def, G.fullCells_eq_univ, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [upwindWetSat_const]
  have hdiv := sum_edgeLength_mul_cellOutwardFlux G v i j
  have hpull : (∑ d : Dir2D, edgeLength G i j d *
        (F.fracFlow .nonwetting s₀ * F.fracFlow .wetting s₀) * cellOutwardFlux v i j d) =
      (F.fracFlow .wetting s₀ * F.fracFlow .nonwetting s₀) *
        ∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux v i j d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hpull, hdiv]; ring

/-- When both phases share a common upwind-direction velocity `uDir` (as in zero-capillary
Buckley–Leverett flow), `betaTotal` reduces identically to `bFormOn G G.fullCells v q`. -/
theorem betaTotal_const_phase_eq_bFormOn (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uDir v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaTotal G F (fun _ ↦ uDir) v q Sw = bFormOn G G.fullCells v q := by
  rw [betaTotal_def, betaPhase_def, betaPhase_def, ← Finset.sum_add_distrib,
    bFormOn_def, G.fullCells_eq_univ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hsum : (∑ d : Dir2D,
      (edgeLength G i j d *
          F.fracFlow .wetting (upwindWetSat G (fun _ ↦ uDir) .wetting Sw i j d) *
          cellOutwardFlux v i j d +
        edgeLength G i j d *
          F.fracFlow .nonwetting (upwindWetSat G (fun _ ↦ uDir) .nonwetting Sw i j d) *
          cellOutwardFlux v i j d)) =
      ∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux v i j d := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have heq : upwindWetSat G (fun _ ↦ uDir) .nonwetting Sw i j d =
        upwindWetSat G (fun _ ↦ uDir) .wetting Sw i j d := rfl
    rw [heq]
    linear_combination edgeLength G i j d * cellOutwardFlux v i j d *
      F.fracFlow_wetting_add_nonwetting (upwindWetSat G (fun _ ↦ uDir) .wetting Sw i j d)
  rw [hsum, sum_edgeLength_mul_cellOutwardFlux]; ring

@[simp] theorem swapPhases_betaPhase (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaPhase G F.swapPhases (fun β ↦ uPhase β.other) α v q (fun i j ↦ 1 - Sw i j) =
      betaPhase G F uPhase α.other v q Sw := by
  simp only [betaPhase_def, swapPhases_upwindWetSat, F.swapPhases_fracFlow]

@[simp] theorem swapPhases_betaCap (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F.swapPhases (fun β ↦ uPhase β.other) v q (fun i j ↦ 1 - Sw i j) =
      betaCap G F uPhase v q Sw := by
  simp only [betaCap_def, swapPhases_upwindWetSat, F.swapPhases_fracFlow,
    Phase.other_wetting, Phase.other_nonwetting]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun d _ ↦ by ring

@[simp] theorem swapPhases_betaTotal (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaTotal G F.swapPhases (fun β ↦ uPhase β.other) v q (fun i j ↦ 1 - Sw i j) =
      betaTotal G F uPhase v q Sw := by
  rw [betaTotal_def, swapPhases_betaPhase, swapPhases_betaPhase, Phase.other_wetting,
    Phase.other_nonwetting, add_comm, ← betaTotal_def]

/-- Weighted capillary coupling form $a_n(f_n(S_w)\boldsymbol{\xi}_c, v) =
\int_T \kappa^{-1} f_n(S_w) \boldsymbol{\xi}_c \cdot v \, dx$ appearing in `(2.3)`, `(3.2)`, and
`(3.6)`. -/
def capCouplingFormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (F : TwoPhaseFluid) (κ Sw : P0Space G.fineN1 G.fineN2)
    (ξc v : RT0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ p ∈ T, (κ p.1 p.2)⁻¹ * F.fracFlow .nonwetting (Sw p.1 p.2) *
    cellFluxInner G p.1 p.2 ξc v

theorem capCouplingFormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (F : TwoPhaseFluid) (κ Sw : P0Space G.fineN1 G.fineN2)
    (ξc v : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G T F κ Sw ξc v =
      ∑ p ∈ T, (κ p.1 p.2)⁻¹ * F.fracFlow .nonwetting (Sw p.1 p.2) *
        cellFluxInner G p.1 p.2 ξc v := by rfl

@[simp] theorem capCouplingFormOn_zero_left (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G T F κ Sw 0 v = 0 := by simp [capCouplingFormOn_def]

@[simp] theorem capCouplingFormOn_zero_right (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (ξc : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G T F κ Sw ξc 0 = 0 := by simp [capCouplingFormOn_def]

/-- Phase-swap identity for `capCouplingFormOn` under $(S_w, \boldsymbol{\xi}_c) \mapsto
(1 - S_w, -\boldsymbol{\xi}_c)$, bridging the wetting and non-wetting momentum equations. -/
theorem swapPhases_capCouplingFormOn (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (F : TwoPhaseFluid)
    (κ Sw : P0Space G.fineN1 G.fineN2) (ξc v : RT0Space G.fineN1 G.fineN2) :
    capCouplingFormOn G T F.swapPhases κ (fun i j ↦ 1 - Sw i j) (-ξc) v =
      capCouplingFormOn G T F κ Sw ξc v - darcyFormOn G T κ ξc v := by
  rw [capCouplingFormOn_def, capCouplingFormOn_def, darcyFormOn_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [F.swapPhases_fracFlow, Phase.other_nonwetting, cellFluxInner_neg_left]
  linear_combination -(κ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 ξc v *
    F.fracFlow_wetting_add_nonwetting (Sw p.1 p.2)

/-- Fine-scale P-IMPES discrete equation system `(2.3)`–`(2.8)` over velocity space `Vh` and
fine pressure space `P0Space`. -/
structure FinePIMPESSystem (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Vh : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (K : P0Space G.fineN1 G.fineN2) (pc : ℝ → ℝ)
    (pwB pnB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (Fsrc : Phase → P0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (uPhaseOld : Phase → RT0Space G.fineN1 G.fineN2)
    (SwOld SwNew SnNew pwNew pnNew : P0Space G.fineN1 G.fineN2)
    (utNew ξcNew : RT0Space G.fineN1 G.fineN2) : Prop where
  ut_mem : utNew ∈ Vh
  ξc_mem : ξcNew ∈ Vh
  eq_darcy : ∀ v ∈ Vh,
    darcyFormOn G G.fullCells (effPerm G F K SwOld) utNew v -
      bFormOn G G.fullCells v pwNew =
    capCouplingFormOn G G.fullCells F (effPerm G F K SwOld) SwOld ξcNew v -
      bdryDirichletForm G v pwB
  eq_mass_total : ∀ q : P0Space G.fineN1 G.fineN2,
    betaTotal G F uPhaseOld utNew q SwOld =
      l2PressureFormOn G G.fullCells (Fsrc .wetting + Fsrc .nonwetting) q
  eq_sat : ∀ (α : Phase) (q : P0Space G.fineN1 G.fineN2),
    l2PressureFormOn G G.fullCells
      (fun i j ↦ F.porosity *
        ((match α with | .wetting => SwNew i j | .nonwetting => SnNew i j) -
          α.sat (SwOld i j)) / Δt) q +
      betaPhase G F uPhaseOld α utNew q SwOld =
    l2PressureFormOn G G.fullCells (Fsrc α) q +
      α.sign * betaCap G F uPhaseOld ξcNew q SwOld
  eq_cap_vel : ∀ v ∈ Vh,
    darcyFormOn G G.fullCells (effPerm G F K SwOld) ξcNew v =
      bFormOn G G.fullCells v (fun i j ↦ pc (SwOld i j)) -
        bdryDirichletForm G v (pnB - pwB)
  eq_sat_sum : ∀ q : P0Space G.fineN1 G.fineN2,
    l2PressureFormOn G G.fullCells (SnNew + SwNew) q =
      l2PressureFormOn G G.fullCells (fun _ _ ↦ 1) q
  eq_press_diff : ∀ q : P0Space G.fineN1 G.fineN2,
    l2PressureFormOn G G.fullCells (pnNew - pwNew) q =
      l2PressureFormOn G G.fullCells (fun i j ↦ pc (SwOld i j)) q

/-- Step 1 of the multiscale P-IMPES scheme (`(3.1)`): multiscale capillary velocity
$\boldsymbol{\xi}_c^{H,n+1} \in V_{\mathrm{ms}}$. -/
def IsCapillaryVelStep (G : NestedGrid2D)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (κ pcField : P0Space G.fineN1 G.fineN2)
    (pcBdry : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc : RT0Space G.fineN1 G.fineN2) : Prop :=
  ξc ∈ Vms ∧
    ∀ w ∈ Vms, darcyFormOn G G.fullCells κ ξc w =
      bFormOn G G.fullCells w pcField - bdryDirichletForm G w pcBdry

@[simp] theorem isCapillaryVelStep_iff (G : NestedGrid2D)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (κ pcField : P0Space G.fineN1 G.fineN2)
    (pcBdry : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc : RT0Space G.fineN1 G.fineN2) :
    IsCapillaryVelStep G Vms κ pcField pcBdry ξc ↔
      ξc ∈ Vms ∧ ∀ w ∈ Vms, darcyFormOn G G.fullCells κ ξc w =
        bFormOn G G.fullCells w pcField - bdryDirichletForm G w pcBdry := Iff.rfl

/-- Step 2 of the multiscale P-IMPES scheme before postprocessing (`(3.2)`–`(3.3)` with zero-mean
pressure constraint $\int_\Omega p_w^{H,n+1} = 0$). -/
def IsMultiscaleStep (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (Qms : Submodule ℝ (P0Space G.fineN1 G.fineN2))
    (κ Sw Ft : P0Space G.fineN1 G.fineN2)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc ut : RT0Space G.fineN1 G.fineN2)
    (pw : P0Space G.fineN1 G.fineN2) : Prop :=
  ut ∈ Vms ∧ pw ∈ Qms ∧ rectIntegral G G.fullRect pw = 0 ∧
    (∀ w ∈ Vms, darcyFormOn G G.fullCells κ ut w - bFormOn G G.fullCells w pw =
      capCouplingFormOn G G.fullCells F κ Sw ξc w - bdryDirichletForm G w pwB) ∧
    (∀ q ∈ Qms, betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)

@[simp] theorem isMultiscaleStep_iff (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (Qms : Submodule ℝ (P0Space G.fineN1 G.fineN2))
    (κ Sw Ft : P0Space G.fineN1 G.fineN2)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc ut : RT0Space G.fineN1 G.fineN2)
    (pw : P0Space G.fineN1 G.fineN2) :
    IsMultiscaleStep G F Vms Qms κ Sw Ft uPhase pwB ξc ut pw ↔
      ut ∈ Vms ∧ pw ∈ Qms ∧ rectIntegral G G.fullRect pw = 0 ∧
        (∀ w ∈ Vms, darcyFormOn G G.fullCells κ ut w - bFormOn G G.fullCells w pw =
          capCouplingFormOn G G.fullCells F κ Sw ξc w - bdryDirichletForm G w pwB) ∧
        (∀ q ∈ Qms, betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q) := Iff.rfl

/-- Fine-element mass residual
$R_{K^h}^{n+1} = (F_t, \mathbf{1}_{K^h}) - \sum_\alpha \beta_\alpha(\widehat{\mathbf{u}}_t,
\mathbf{1}_{K^h}; S_w)$ (`main.tex` L393–402). -/
def fineResidual (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft : P0Space G.fineN1 G.fineN2) (uHat : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) : ℝ :=
  l2PressureFormOn G G.fullCells Ft (cellIndicator i j) -
    betaTotal G F uPhase uHat (cellIndicator i j) Sw

theorem fineResidual_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft : P0Space G.fineN1 G.fineN2) (uHat : RT0Space G.fineN1 G.fineN2) :
    fineResidual G F uPhase Sw Ft uHat = fun i j ↦
      l2PressureFormOn G G.fullCells Ft (cellIndicator i j) -
        betaTotal G F uPhase uHat (cellIndicator i j) Sw := by rfl

@[simp] theorem fineResidual_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft : P0Space G.fineN1 G.fineN2) (uHat : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    fineResidual G F uPhase Sw Ft uHat i j =
      l2PressureFormOn G G.fullCells Ft (cellIndicator i j) -
        betaTotal G F uPhase uHat (cellIndicator i j) Sw := by rfl

/-- Marked coarse-element set $\mathcal{T}_{H,\mathrm{pt}}^{n+1} = \{K \in \mathcal{T}_H :
\exists K^h \subset K,\; R_{K^h}^{n+1} \neq 0\}$ (`main.tex` L405–410). -/
def markedCoarseSet (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft : P0Space G.fineN1 G.fineN2)
    (uHat : RT0Space G.fineN1 G.fineN2) : Finset (Fin G.coarseN1 × Fin G.coarseN2) := by
  classical
  exact Finset.univ.filter fun K ↦
    ∃ p ∈ (G.coarseRect K.1 K.2).cells, fineResidual G F uPhase Sw Ft uHat p.1 p.2 ≠ 0

@[simp] theorem mem_markedCoarseSet_iff (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft : P0Space G.fineN1 G.fineN2) (uHat : RT0Space G.fineN1 G.fineN2)
    (K : Fin G.coarseN1 × Fin G.coarseN2) :
    K ∈ markedCoarseSet G F uPhase Sw Ft uHat ↔
      ∃ p ∈ (G.coarseRect K.1 K.2).cells, fineResidual G F uPhase Sw Ft uHat p.1 p.2 ≠ 0 := by
  classical
  simp [markedCoarseSet]

/-- Compatibility identity $\sum_{K^h \subset K} R_{K^h}^{n+1} = 0$ on any coarse element `K`
whose indicator belongs to `Qms` (`main.tex` L451–456). -/
theorem sum_fineResidual_coarseRect_eq_zero (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (Sw Ft : P0Space G.fineN1 G.fineN2) (uHat : RT0Space G.fineN1 G.fineN2)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (hbal : betaTotal G F uPhase uHat (restrictPressure G (G.coarseRect I J) (fun _ _ ↦ 1)) Sw =
      l2PressureFormOn G G.fullCells Ft
        (restrictPressure G (G.coarseRect I J) (fun _ _ ↦ 1))) :
    (∑ p ∈ (G.coarseRect I J).cells, fineResidual G F uPhase Sw Ft uHat p.1 p.2) = 0 := by
  have hind : (∑ p ∈ (G.coarseRect I J).cells, cellIndicator p.1 p.2) =
      restrictPressure G (G.coarseRect I J) (fun _ _ ↦ 1) := by
    funext i j
    rw [Finset.sum_apply, Finset.sum_apply, restrictPressure_apply]
    by_cases hij : (i, j) ∈ (G.coarseRect I J).cells
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, Finset.sum_eq_single (i, j)]
      · simp
      · rintro ⟨i', j'⟩ _ hne
        simp only [cellIndicator_apply, ite_eq_right_iff, and_imp]
        intro h1 h2
        exact absurd (Prod.ext h1.symm h2.symm) hne
      · intro h; exact absurd hij h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [cellIndicator_apply, ite_eq_right_iff, and_imp]
      intro h1 h2; subst h1 h2; exact absurd hp hij
  have hL : (∑ p ∈ (G.coarseRect I J).cells,
        l2PressureFormOn G G.fullCells Ft (cellIndicator p.1 p.2)) =
      l2PressureFormOn G G.fullCells Ft
        (restrictPressure G (G.coarseRect I J) (fun _ _ ↦ 1)) := by
    rw [← hind]
    induction (G.coarseRect I J).cells using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, l2PressureFormOn_add_right, ih]
  have hB : (∑ p ∈ (G.coarseRect I J).cells,
        betaTotal G F uPhase uHat (cellIndicator p.1 p.2) Sw) =
      betaTotal G F uPhase uHat
        (restrictPressure G (G.coarseRect I J) (fun _ _ ↦ 1)) Sw := by
    rw [← hind]
    induction (G.coarseRect I J).cells using Finset.cons_induction with
    | empty => simp [betaTotal_def]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, betaTotal_add_right, ih]
  simp only [fineResidual_apply, Finset.sum_sub_distrib, hL, hB, hbal, sub_self]

/-- Selectively enriched multiscale velocity space
$\widetilde{V}_{\mathrm{ms}} = V_{\mathrm{ms}} + \sum_{K \in \mathcal{A}} V_{h,0}(K)$
(`main.tex` L468–474). -/
def enrichedVelSubmodule (G : NestedGrid2D)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (A : Finset (Fin G.coarseN1 × Fin G.coarseN2)) :
    Submodule ℝ (RT0Space G.fineN1 G.fineN2) :=
  Vms ⊔ A.sup (fun K ↦ patchBubbleSubmodule G (G.coarseRect K.1 K.2))

theorem le_enrichedVelSubmodule (G : NestedGrid2D)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (A : Finset (Fin G.coarseN1 × Fin G.coarseN2)) :
    Vms ≤ enrichedVelSubmodule G Vms A := le_sup_left

theorem patchBubble_le_enrichedVelSubmodule (G : NestedGrid2D)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    {A : Finset (Fin G.coarseN1 × Fin G.coarseN2)}
    {K : Fin G.coarseN1 × Fin G.coarseN2} (hK : K ∈ A) :
    patchBubbleSubmodule G (G.coarseRect K.1 K.2) ≤ enrichedVelSubmodule G Vms A :=
  le_trans (Finset.le_sup (f := fun C : Fin G.coarseN1 × Fin G.coarseN2 ↦
    patchBubbleSubmodule G (G.coarseRect C.1 C.2)) hK) le_sup_right

theorem enrichedVelSubmodule_le_globalNoFlow {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    (hVms : Vms ≤ globalNoFlowSubmodule G)
    (A : Finset (Fin G.coarseN1 × Fin G.coarseN2)) :
    enrichedVelSubmodule G Vms A ≤ globalNoFlowSubmodule G :=
  sup_le hVms (Finset.sup_le fun K _ ↦
    patchBubbleSubmodule_le_globalNoFlowSubmodule G (G.coarseRect K.1 K.2))

/-- Postprocessed multiscale P-IMPES velocity–pressure step (`(3.6)`–`(3.7)` with zero-mean
pressure normalization). -/
def IsPostprocessedStep (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (κ Sw Ft : P0Space G.fineN1 G.fineN2)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc ut : RT0Space G.fineN1 G.fineN2)
    (pw : P0Space G.fineN1 G.fineN2) : Prop :=
  ut ∈ Vtilde ∧ rectIntegral G G.fullRect pw = 0 ∧
    (∀ w ∈ Vtilde, darcyFormOn G G.fullCells κ ut w - bFormOn G G.fullCells w pw =
      capCouplingFormOn G G.fullCells F κ Sw ξc w - bdryDirichletForm G w pwB) ∧
    (∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q)

@[simp] theorem isPostprocessedStep_iff (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (κ Sw Ft : P0Space G.fineN1 G.fineN2)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc ut : RT0Space G.fineN1 G.fineN2) (pw : P0Space G.fineN1 G.fineN2) :
    IsPostprocessedStep G F Vtilde κ Sw Ft uPhase pwB ξc ut pw ↔
      ut ∈ Vtilde ∧ rectIntegral G G.fullRect pw = 0 ∧
        (∀ w ∈ Vtilde, darcyFormOn G G.fullCells κ ut w - bFormOn G G.fullCells w pw =
          capCouplingFormOn G G.fullCells F κ Sw ξc w - bdryDirichletForm G w pwB) ∧
        (∀ q : P0Space G.fineN1 G.fineN2,
          betaTotal G F uPhase ut q Sw = l2PressureFormOn G G.fullCells Ft q) := Iff.rfl

/-- Explicit cellwise P-IMPES saturation update for phase $\alpha$ (`(2.5)`, `(3.4)`,
`(4.2)`–`(4.3)`). -/
def pimpesPhaseSatUpdate (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (Δt : ℝ)
    (Fα Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ α.sat (Sw i j) +
    (Δt / (F.porosity * G.cellArea i j)) *
      (l2PressureFormOn G G.fullCells Fα (cellIndicator i j) -
        betaPhase G F uPhase α ut (cellIndicator i j) Sw +
        α.sign * betaCap G F uPhase ξc (cellIndicator i j) Sw)

theorem pimpesPhaseSatUpdate_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (Δt : ℝ)
    (Fα Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) :
    pimpesPhaseSatUpdate G F uPhase α Δt Fα Sw ut ξc =
      fun i j ↦ α.sat (Sw i j) +
        (Δt / (F.porosity * G.cellArea i j)) *
          (l2PressureFormOn G G.fullCells Fα (cellIndicator i j) -
            betaPhase G F uPhase α ut (cellIndicator i j) Sw +
            α.sign * betaCap G F uPhase ξc (cellIndicator i j) Sw) := by rfl

@[simp] theorem pimpesPhaseSatUpdate_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (Δt : ℝ)
    (Fα Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    pimpesPhaseSatUpdate G F uPhase α Δt Fα Sw ut ξc i j =
      α.sat (Sw i j) +
        (Δt / (F.porosity * G.cellArea i j)) *
          (l2PressureFormOn G G.fullCells Fα (cellIndicator i j) -
            betaPhase G F uPhase α ut (cellIndicator i j) Sw +
            α.sign * betaCap G F uPhase ξc (cellIndicator i j) Sw) := by rfl

/-- Step 3 wetting-phase saturation update $S_w^{H,n+1}$ (`(3.4)`). -/
def pimpesSatUpdate (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  pimpesPhaseSatUpdate G F uPhase .wetting Δt Fw Sw ut ξc

theorem pimpesSatUpdate_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) :
    pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc =
      pimpesPhaseSatUpdate G F uPhase .wetting Δt Fw Sw ut ξc := by rfl

@[simp] theorem pimpesSatUpdate_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j =
      Sw i j +
        (Δt / (F.porosity * G.cellArea i j)) *
          (l2PressureFormOn G G.fullCells Fw (cellIndicator i j) -
            betaPhase G F uPhase .wetting ut (cellIndicator i j) Sw +
            betaCap G F uPhase ξc (cellIndicator i j) Sw) := by
  simp [pimpesSatUpdate_def, pimpesPhaseSatUpdate_apply]

/-- Step 3 algebraic non-wetting saturation update $S_n^{H,n+1} = 1 - S_w^{H,n+1}$ (`(3.5)`). -/
def pimpesNonwetSatUpdate (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ 1 - pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j

@[simp] theorem pimpesNonwetSatUpdate_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fw Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    pimpesNonwetSatUpdate G F uPhase Δt Fw Sw ut ξc i j =
      1 - pimpesSatUpdate G F uPhase Δt Fw Sw ut ξc i j := by rfl

/-- Effective phase outward normal flux
$(\mathbf{v}_\alpha^{H,n+1} \cdot \mathbf{n})|_F = (\mathbf{u}_t^{H,n+1} \cdot \mathbf{n})|_F -
\sigma_\alpha f_{\alpha'}(S_{w,\alpha'}^{*,H,n}) (\boldsymbol{\xi}_c^{H,n+1} \cdot \mathbf{n})|_F$
appearing in `(4.4)`–`(4.5)` (`main.tex` L743–748, 839–845). -/
def effPhaseOutwardFlux (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) : ℝ :=
  cellOutwardFlux ut i j d -
    α.sign * F.fracFlow α.other (upwindWetSat G uPhase α.other Sw i j d) *
      cellOutwardFlux ξc i j d

theorem effPhaseOutwardFlux_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase)
    (Sw : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d =
      cellOutwardFlux ut i j d -
        α.sign * F.fracFlow α.other (upwindWetSat G uPhase α.other Sw i j d) *
          cellOutwardFlux ξc i j d := by rfl

/-- Exact phase-flux representation `(4.5)` of `pimpesPhaseSatUpdate` via
`effPhaseOutwardFlux`. -/
theorem pimpesPhaseSatUpdate_eq_effPhaseOutwardFlux (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (Δt : ℝ)
    (Fα Sw : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    pimpesPhaseSatUpdate G F uPhase α Δt Fα Sw ut ξc i j =
      α.sat (Sw i j) + (Δt / F.porosity) * Fα i j -
        (Δt / (F.porosity * G.cellArea i j)) *
          ∑ d : Dir2D, edgeLength G i j d *
            F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
            effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
  have hA : G.cellArea i j ≠ 0 := (G.cellArea_pos i j).ne'
  have hφ : F.porosity ≠ 0 := F.porosity_pos.ne'
  rw [pimpesPhaseSatUpdate_apply, l2PressureFormOn_fullCells_cellIndicator,
    betaPhase_cellIndicator, betaCap_cellIndicator]
  have hcap : α.sign *
      (∑ d : Dir2D, edgeLength G i j d *
        (F.fracFlow .nonwetting (upwindWetSat G uPhase .nonwetting Sw i j d) *
          F.fracFlow .wetting (upwindWetSat G uPhase .wetting Sw i j d)) *
        cellOutwardFlux ξc i j d) -
      (∑ d : Dir2D, edgeLength G i j d *
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) * cellOutwardFlux ut i j d) =
      -(∑ d : Dir2D, edgeLength G i j d *
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
        effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    cases α <;> simp only [effPhaseOutwardFlux_def, Phase.sign_wetting, Phase.sign_nonwetting,
      Phase.other_wetting, Phase.other_nonwetting] <;> ring
  have hlin : G.cellArea i j * Fα i j -
      (∑ d : Dir2D, edgeLength G i j d *
        F.fracFlow α (upwindWetSat G uPhase α Sw i j d) * cellOutwardFlux ut i j d) +
      α.sign *
        (∑ d : Dir2D, edgeLength G i j d *
          (F.fracFlow .nonwetting (upwindWetSat G uPhase .nonwetting Sw i j d) *
            F.fracFlow .wetting (upwindWetSat G uPhase .wetting Sw i j d)) *
          cellOutwardFlux ξc i j d) =
      G.cellArea i j * Fα i j -
        ∑ d : Dir2D, edgeLength G i j d *
          F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by linarith
  rw [hlin]
  calc α.sat (Sw i j) + Δt / (F.porosity * G.cellArea i j) * (G.cellArea i j * Fα i j -
        ∑ d : Dir2D, edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
          effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d)
      = α.sat (Sw i j) + Δt / F.porosity * Fα i j -
          Δt / (F.porosity * G.cellArea i j) *
            ∑ d : Dir2D, edgeLength G i j d * F.fracFlow α (upwindWetSat G uPhase α Sw i j d) *
              effPhaseOutwardFlux G F uPhase α Sw ut ξc i j d := by
        field_simp [hA, hφ]; ring

/-! ### 2. Zero-Capillary Systems, Upwind Operator $\mathcal{L}_u$, and Front-Layer Structure -/

/-- Fine-scale zero-capillary Buckley–Leverett mixed Darcy system `(4.6)`–`(4.7)` on
`globalNoFlowSubmodule G × P0Space`. -/
def IsFineZeroCapSolution (G : NestedGrid2D) (κ Ft : P0Space G.fineN1 G.fineN2)
    (ut : RT0Space G.fineN1 G.fineN2) (pw : P0Space G.fineN1 G.fineN2) : Prop :=
  ut ∈ globalNoFlowSubmodule G ∧ rectIntegral G G.fullRect pw = 0 ∧
    (∀ v ∈ globalNoFlowSubmodule G,
      darcyFormOn G G.fullCells κ ut v - bFormOn G G.fullCells v pw = 0) ∧
    (∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells ut q = l2PressureFormOn G G.fullCells Ft q)

@[simp] theorem isFineZeroCapSolution_iff (G : NestedGrid2D) (κ Ft : P0Space G.fineN1 G.fineN2)
    (ut : RT0Space G.fineN1 G.fineN2) (pw : P0Space G.fineN1 G.fineN2) :
    IsFineZeroCapSolution G κ Ft ut pw ↔
      ut ∈ globalNoFlowSubmodule G ∧ rectIntegral G G.fullRect pw = 0 ∧
        (∀ v ∈ globalNoFlowSubmodule G,
          darcyFormOn G G.fullCells κ ut v - bFormOn G G.fullCells v pw = 0) ∧
        (∀ q : P0Space G.fineN1 G.fineN2,
          bFormOn G G.fullCells ut q = l2PressureFormOn G G.fullCells Ft q) := Iff.rfl

/-- Postprocessed zero-capillary multiscale Darcy system `(4.8)`–`(4.9)` over an enriched
subspace `Vtilde ≤ globalNoFlowSubmodule G`. -/
def IsEnrichedMultiscaleSolution (G : NestedGrid2D)
    (Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (κH Ft : P0Space G.fineN1 G.fineN2)
    (utH : RT0Space G.fineN1 G.fineN2) (pwH : P0Space G.fineN1 G.fineN2) : Prop :=
  utH ∈ Vtilde ∧ rectIntegral G G.fullRect pwH = 0 ∧
    (∀ w ∈ Vtilde, darcyFormOn G G.fullCells κH utH w - bFormOn G G.fullCells w pwH = 0) ∧
    (∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells utH q = l2PressureFormOn G G.fullCells Ft q)

@[simp] theorem isEnrichedMultiscaleSolution_iff (G : NestedGrid2D)
    (Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (κH Ft : P0Space G.fineN1 G.fineN2)
    (utH : RT0Space G.fineN1 G.fineN2) (pwH : P0Space G.fineN1 G.fineN2) :
    IsEnrichedMultiscaleSolution G Vtilde κH Ft utH pwH ↔
      utH ∈ Vtilde ∧ rectIntegral G G.fullRect pwH = 0 ∧
        (∀ w ∈ Vtilde, darcyFormOn G G.fullCells κH utH w - bFormOn G G.fullCells w pwH = 0) ∧
        (∀ q : P0Space G.fineN1 G.fineN2,
          bFormOn G G.fullCells utH q = l2PressureFormOn G G.fullCells Ft q) := Iff.rfl

/-- Cellwise divergence compatibility `(4.7)`, `(4.9)`, and `(4.19)` for any solution of
`IsFineZeroCapSolution` or `IsEnrichedMultiscaleSolution`. -/
theorem divOp_eq_of_bFormOn_eq {G : NestedGrid2D} (u : RT0Space G.fineN1 G.fineN2)
    (Ft : P0Space G.fineN1 G.fineN2)
    (hb : ∀ q : P0Space G.fineN1 G.fineN2,
      bFormOn G G.fullCells u q = l2PressureFormOn G G.fullCells Ft q)
    (i : Fin G.fineN1) (j : Fin G.fineN2) : RT0Space.divOp G u i j = Ft i j := by
  have h := hb (cellIndicator i j)
  rw [bFormOn_fullCells_cellIndicator, l2PressureFormOn_fullCells_cellIndicator] at h
  exact mul_left_cancel₀ (G.cellArea_pos i j).ne' h

/-- Explicit Buckley–Leverett upwind saturation update operator $\mathcal{L}_u$ (`(4.12)`). -/
def upwindUpdateOp (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (Fw : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2)
    (S : P0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ S i j -
    (Δt / (F.porosity * G.cellArea i j)) *
      (∑ d : Dir2D, edgeLength G i j d *
        (max (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (S i j) +
          min (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (neighborVal S i j d))) +
    (Δt / (F.porosity * G.cellArea i j)) * (G.cellArea i j * Fw i j)

theorem upwindUpdateOp_def (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (Fw : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2)
    (S : P0Space G.fineN1 G.fineN2) :
    upwindUpdateOp G F Δt Fw u S = fun i j ↦ S i j -
      (Δt / (F.porosity * G.cellArea i j)) *
        (∑ d : Dir2D, edgeLength G i j d *
          (max (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (S i j) +
            min (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (neighborVal S i j d))) +
      (Δt / (F.porosity * G.cellArea i j)) * (G.cellArea i j * Fw i j) := by rfl

@[simp] theorem upwindUpdateOp_apply (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (Fw : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2)
    (S : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    upwindUpdateOp G F Δt Fw u S i j = S i j -
      (Δt / (F.porosity * G.cellArea i j)) *
        (∑ d : Dir2D, edgeLength G i j d *
          (max (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (S i j) +
            min (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (neighborVal S i j d))) +
      (Δt / (F.porosity * G.cellArea i j)) * (G.cellArea i j * Fw i j) := by rfl

private lemma edge_upwind_flux_eq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (u : RT0Space G.fineN1 G.fineN2) (S : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    F.fracFlow .wetting (upwindWetSat G (fun _ ↦ u) .wetting S i j d) *
        cellOutwardFlux u i j d =
      max (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (S i j) +
        min (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (neighborVal S i j d) := by
  set a := cellOutwardFlux u i j d
  rw [upwindWetSat_def]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hnot : ¬ upwindSelfCond a d := not_upwindSelfCond_of_neg ha d
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, max_eq_right ha.le, min_eq_left ha.le]; ring
  · rw [ha]; simp
  · have hpos : upwindSelfCond a d := upwindSelfCond_of_pos ha d
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, max_eq_left ha.le, min_eq_right ha.le]; ring

/-- Under zero capillary velocity (`ξc = 0`), the P-IMPES wetting saturation update `(3.4)` agrees
identically with the explicit upwind advection operator `upwindUpdateOp` (`(4.12)`). -/
theorem pimpesSatUpdate_zero_cap_eq_upwindUpdateOp (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Δt : ℝ) (Fw Sw : P0Space G.fineN1 G.fineN2) (ut : RT0Space G.fineN1 G.fineN2) :
    pimpesSatUpdate G F (fun _ ↦ ut) Δt Fw Sw ut 0 = upwindUpdateOp G F Δt Fw ut Sw := by
  funext i j
  rw [pimpesSatUpdate_apply, upwindUpdateOp_apply, l2PressureFormOn_fullCells_cellIndicator,
    betaPhase_cellIndicator, betaCap_zero_left, add_zero]
  have hsum : (∑ d : Dir2D, edgeLength G i j d *
        F.fracFlow .wetting (upwindWetSat G (fun _ ↦ ut) .wetting Sw i j d) *
        cellOutwardFlux ut i j d) =
      ∑ d : Dir2D, edgeLength G i j d *
        (max (cellOutwardFlux ut i j d) 0 * F.fracFlow .wetting (Sw i j) +
          min (cellOutwardFlux ut i j d) 0 * F.fracFlow .wetting (neighborVal Sw i j d)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_assoc, edge_upwind_flux_eq]
  rw [hsum]; ring

/-- Same-direction condition `(4.10)`: fine-scale and multiscale total velocities determine
compatible normal-flux signs `(u_h · n)(u_H · n) ≥ 0` on every fine cell edge. -/
def SameUpwindDirection (G : NestedGrid2D) (uh uH : RT0Space G.fineN1 G.fineN2) : Prop :=
  ∀ (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D),
    0 ≤ cellOutwardFlux uh i j d * cellOutwardFlux uH i j d

theorem SameUpwindDirection_def (G : NestedGrid2D) (uh uH : RT0Space G.fineN1 G.fineN2) :
    SameUpwindDirection G uh uH =
      (∀ i j d, 0 ≤ cellOutwardFlux uh i j d * cellOutwardFlux uH i j d) := by rfl

/-- Exact algebraic sign decomposition underlying `(4.10)` → `(4.20)`: whenever `a * b ≥ 0`,
both fluxes select a single common upwind saturation `S_up` (even when one flux vanishes!). -/
theorem upwind_flux_sub_eq_of_mul_nonneg (a b fK fN : ℝ) (hab : 0 ≤ a * b) :
    ∃ fUp, (fUp = fK ∨ fUp = fN) ∧
      (max a 0 * fK + min a 0 * fN) - (max b 0 * fK + min b 0 * fN) = (a - b) * fUp := by
  by_cases hnn : 0 ≤ a ∧ 0 ≤ b
  · refine ⟨fK, Or.inl rfl, ?_⟩
    rw [max_eq_left hnn.1, min_eq_right hnn.1, max_eq_left hnn.2, min_eq_right hnn.2]; ring
  · have hnp : a ≤ 0 ∧ b ≤ 0 := by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · exact ⟨ha, hb⟩
      · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonpos_of_nonneg ha hb) hab) with
          rfl | rfl
        · exfalso; exact hnn ⟨le_rfl, hb⟩
        · exact ⟨ha, le_rfl⟩
      · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha hb) hab) with
          rfl | rfl
        · exact ⟨le_rfl, hb⟩
        · exfalso; exact hnn ⟨ha, le_rfl⟩
      · exfalso; exact hnn ⟨ha, hb⟩
    refine ⟨fN, Or.inr rfl, ?_⟩
    rw [max_eq_right hnp.1, min_eq_left hnp.1, max_eq_right hnp.2, min_eq_left hnp.2]; ring

/-- Edgewise upwind saturation witness chosen simultaneously for `uh` and `uH` under
`SameUpwindDirection G uh uH` (`main.tex` `(4.20)`, L1308–1320). -/
def commonUpwindSat (G : NestedGrid2D) (uh uH : RT0Space G.fineN1 G.fineN2)
    (S : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) : ℝ :=
  if 0 ≤ cellOutwardFlux uh i j d ∧ 0 ≤ cellOutwardFlux uH i j d then S i j
  else neighborVal S i j d

/-- Exact upwind flux-difference identity `(4.20)` under `SameUpwindDirection`
(`main.tex` L1312). -/
theorem upwindUpdateOp_sub_of_sameUpwindDirection (G : NestedGrid2D) (F : TwoPhaseFluid)
    (Δt : ℝ) (Fw S : P0Space G.fineN1 G.fineN2)
    {uh uH : RT0Space G.fineN1 G.fineN2} (hdir : SameUpwindDirection G uh uH)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    upwindUpdateOp G F Δt Fw uh S i j - upwindUpdateOp G F Δt Fw uH S i j =
      -(Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d * F.fracFlow .wetting (commonUpwindSat G uh uH S i j d) *
          cellOutwardFlux (uh - uH) i j d := by
  have hsum : (∑ d : Dir2D, edgeLength G i j d *
        (max (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (S i j) +
          min (cellOutwardFlux uh i j d) 0 * F.fracFlow .wetting (neighborVal S i j d))) -
      (∑ d : Dir2D, edgeLength G i j d *
        (max (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (S i j) +
          min (cellOutwardFlux uH i j d) 0 * F.fracFlow .wetting (neighborVal S i j d))) =
      ∑ d : Dir2D, edgeLength G i j d * F.fracFlow .wetting (commonUpwindSat G uh uH S i j d) *
        cellOutwardFlux (uh - uH) i j d := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [cellOutwardFlux_sub, commonUpwindSat]
    have hab := hdir i j d
    by_cases hnn : 0 ≤ cellOutwardFlux uh i j d ∧ 0 ≤ cellOutwardFlux uH i j d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnn h, max_eq_left hnn.1, min_eq_right hnn.1,
        max_eq_left hnn.2, min_eq_right hnn.2]; ring
    · have hnp : cellOutwardFlux uh i j d ≤ 0 ∧ cellOutwardFlux uH i j d ≤ 0 := by
        rcases le_total (cellOutwardFlux uh i j d) 0 with ha | ha <;>
          rcases le_total (cellOutwardFlux uH i j d) 0 with hb | hb
        · exact ⟨ha, hb⟩
        · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonpos_of_nonneg ha hb) hab) with
            ha0 | hb0
          · exfalso; exact hnn ⟨le_of_eq ha0.symm, hb⟩
          · exact ⟨ha, le_of_eq hb0⟩
        · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha hb) hab) with
            ha0 | hb0
          · exact ⟨le_of_eq ha0, hb⟩
          · exfalso; exact hnn ⟨ha, le_of_eq hb0.symm⟩
        · exfalso; exact hnn ⟨ha, hb⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnn, max_eq_right hnp.1, min_eq_left hnp.1,
        max_eq_right hnp.2, min_eq_left hnp.2]; ring
  rw [upwindUpdateOp_apply, upwindUpdateOp_apply]
  linear_combination -(Δt / (F.porosity * G.cellArea i j)) * hsum

/-- Front-layer area bound $\sum_{c \in \mathcal{B}} |K^h_c| \le \delta_h$. -/
def frontAreaBound (G : NestedGrid2D) (B : Finset (Fin G.fineN1 × Fin G.fineN2)) : ℝ :=
  ∑ p ∈ B, G.cellArea p.1 p.2

/-- Edgewise permeability weight $\omega_F = \max(\kappa|_{K^h}, \kappa|_{K^{h,1}})$ (`main.tex`
L948–950). -/
def edgeMaxPerm (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) : ℝ :=
  max (κ i j) (neighborVal κ i j d)

/-- Smooth-region weighted jump modulus bound (`main.tex` eq. `(4.11)`, L928–951) on cell set
`Gset`. -/
def HasSmoothJumpModulus (G : NestedGrid2D) (κh κH Sh SH : P0Space G.fineN1 G.fineN2)
    (Gset : Finset (Fin G.fineN1 × Fin G.fineN2)) (ζh : ℝ) : Prop :=
  ∀ i j, (i, j) ∈ Gset → ∀ d : Dir2D, isBdryEdge G i j d = false →
    neighborCell G i j d ∈ Gset →
      Real.sqrt (edgeMaxPerm G κh i j d) * |Sh i j - neighborVal Sh i j d| +
        Real.sqrt (edgeMaxPerm G κH i j d) * |SH i j - neighborVal SH i j d| ≤ ζh

/-- Upwind stencil closure property (`main.tex` L956–959): every cell in `Gnext` and every
incoming upwind neighbor across an interior edge with `(u · n) < 0` lies in `Gcurr`. -/
def UpwindStencilClosed (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (Gcurr Gnext : Finset (Fin G.fineN1 × Fin G.fineN2)) : Prop :=
  Gnext ⊆ Gcurr ∧
    ∀ p ∈ Gnext, ∀ d : Dir2D, cellOutwardFlux u p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ Gcurr

/-- Front-layer decomposition $\mathcal{T}_h = \mathcal{G}_h^n \sqcup \mathcal{B}_h^n$ over
$0 \le n \le N$ time levels (`main.tex` L906–960). -/
structure FrontLayerDecomp (G : NestedGrid2D) (Nsteps : ℕ) where
  /-- Smooth-region fine cells $\mathcal{G}_h^n$ at step `n`. -/
  smoothCells : Fin (Nsteps + 1) → Finset (Fin G.fineN1 × Fin G.fineN2)
  /-- Upper bound $\delta_h \ge 0$ on the front-layer area. -/
  δh : ℝ
  /-- Smooth-region jump modulus bound $\zeta_h \ge 0$. -/
  ζh : ℝ
  δh_nonneg : 0 ≤ δh
  ζh_nonneg : 0 ≤ ζh
  /-- Front-layer area bound $|\Omega_{\mathcal{B}}^n| \le \delta_h$. -/
  front_area_le : ∀ n : Fin (Nsteps + 1),
    frontAreaBound G (G.fullCells \ smoothCells n) ≤ δh

/-- Front-layer cell set $\mathcal{B}_h^n = \mathcal{T}_h \setminus \mathcal{G}_h^n$. -/
def FrontLayerDecomp.frontCells {G : NestedGrid2D} {Nsteps : ℕ}
    (D : FrontLayerDecomp G Nsteps) (n : Fin (Nsteps + 1)) :
    Finset (Fin G.fineN1 × Fin G.fineN2) :=
  G.fullCells \ D.smoothCells n

theorem FrontLayerDecomp.disjoint_smooth_front {G : NestedGrid2D} {Nsteps : ℕ}
    (D : FrontLayerDecomp G Nsteps) (n : Fin (Nsteps + 1)) :
    Disjoint (D.smoothCells n) (D.frontCells n) := by
  rw [FrontLayerDecomp.frontCells]; exact disjoint_sdiff_self_right

theorem FrontLayerDecomp.union_smooth_front {G : NestedGrid2D} {Nsteps : ℕ}
    (D : FrontLayerDecomp G Nsteps) (n : Fin (Nsteps + 1)) :
    D.smoothCells n ∪ D.frontCells n = G.fullCells := by
  rw [FrontLayerDecomp.frontCells, G.fullCells_eq_univ, Finset.union_sdiff_of_subset]
  exact Finset.subset_univ _

end Papers.arxiv_2607_15063
