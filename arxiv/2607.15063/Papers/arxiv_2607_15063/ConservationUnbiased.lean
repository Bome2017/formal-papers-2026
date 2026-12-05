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

public import Papers.arxiv_2607_15063.PostprocessingMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Local Mass Conservation and Unbiased Phase-Swap Property

This module formalizes Section 4.1 of `arXiv:2607.15063v1`: local and global two-phase discrete
mass conservation and exact unbiasedness of the multiscale P-IMPES scheme under phase swapping,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15063.SatisfiesPhaseMassEq`,
  `Papers.arxiv_2607_15063.satisfiesPhaseMassEq_iff_eq_pimpesPhaseSatUpdate`,
  `Papers.arxiv_2607_15063.pimpesSatUpdate_satisfies_wetting_massEq`,
  `Papers.arxiv_2607_15063.pimpesNonwetSatUpdate_satisfies_nonwetting_massEq`,
  `Papers.arxiv_2607_15063.sum_sat_eq_one_of_both_phase_massEq`,
  `Papers.arxiv_2607_15063.sum_sat_eq_one_of_trajectory`,
  `Papers.arxiv_2607_15063.global_phase_mass_balance`:
  local and global two-phase discrete mass conservation.
* `Papers.arxiv_2607_15063.capillaryVelStep_unique`,
  `Papers.arxiv_2607_15063.exists_unique_capillaryVelStep`,
  `Papers.arxiv_2607_15063.capillaryVelStep_swapPhases_iff`,
  `Papers.arxiv_2607_15063.postprocessedStep_swapPhases_iff`,
  `Papers.arxiv_2607_15063.multiscaleStep_swapPhases_iff`,
  `Papers.arxiv_2607_15063.satUpdate_unbiased_swapPhases`:
  capillary-velocity well-posedness and exact phase-swap unbiasedness.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 4.1
  (lines 634–678).
-/

public section

noncomputable section

open FiniteElement.MixedCEM

namespace Papers.arxiv_2607_15063

/-! ### 4. Section 4.1: Local Mass Conservation and Unbiased Property -/

/-! #### 4.1(i). Local and Global Two-Phase Mass Conservation -/

private lemma betaCap_smul_right (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) (c : ℝ) (q Sw : P0Space G.fineN1 G.fineN2) :
    betaCap G F uPhase v (c • q) Sw = c * betaCap G F uPhase v q Sw := by
  simp only [betaCap_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Discrete weak mass-conservation equation for phase $\alpha$ over all $q \in Q_h$. -/
def SatisfiesPhaseMassEq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (Δt : ℝ)
    (Fα SwOld SαNew : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) : Prop :=
  ∀ q : P0Space G.fineN1 G.fineN2,
    l2PressureFormOn G G.fullCells
        (fun i j ↦ F.porosity * (SαNew i j - α.sat (SwOld i j)) / Δt) q +
      betaPhase G F uPhase α ut q SwOld =
    l2PressureFormOn G G.fullCells Fα q + α.sign * betaCap G F uPhase ξc q SwOld

@[simp] theorem satisfiesPhaseMassEq_iff (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) (Δt : ℝ)
    (Fα SwOld SαNew : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2) :
    SatisfiesPhaseMassEq G F uPhase α Δt Fα SwOld SαNew ut ξc ↔
      ∀ q : P0Space G.fineN1 G.fineN2,
        l2PressureFormOn G G.fullCells
            (fun i j ↦ F.porosity * (SαNew i j - α.sat (SwOld i j)) / Δt) q +
          betaPhase G F uPhase α ut q SwOld =
        l2PressureFormOn G G.fullCells Fα q + α.sign * betaCap G F uPhase ξc q SwOld := Iff.rfl

/-- Characterization of `SatisfiesPhaseMassEq`: for nonzero `Δt`, `SαNew` solves the weak phase
mass equation iff `SαNew = pimpesPhaseSatUpdate ...`. -/
theorem satisfiesPhaseMassEq_iff_eq_pimpesPhaseSatUpdate (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (α : Phase) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (Fα SwOld SαNew : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    SatisfiesPhaseMassEq G F uPhase α Δt Fα SwOld SαNew ut ξc ↔
      SαNew = pimpesPhaseSatUpdate G F uPhase α Δt Fα SwOld ut ξc := by
  have hφ : F.porosity ≠ 0 := F.porosity_pos.ne'
  constructor
  · intro hmass; funext i j
    have hA : G.cellArea i j ≠ 0 := (G.cellArea_pos i j).ne'
    have hc := hmass (cellIndicator i j)
    rw [l2PressureFormOn_fullCells_cellIndicator] at hc; rw [pimpesPhaseSatUpdate_apply]
    have h1 : G.cellArea i j * (F.porosity * (SαNew i j - α.sat (SwOld i j)) / Δt) =
        l2PressureFormOn G G.fullCells Fα (cellIndicator i j) -
          betaPhase G F uPhase α ut (cellIndicator i j) SwOld +
          α.sign * betaCap G F uPhase ξc (cellIndicator i j) SwOld := by linarith
    have h2 := congrArg (· * Δt) h1
    rw [show G.cellArea i j * (F.porosity * (SαNew i j - α.sat (SwOld i j)) / Δt) * Δt =
      F.porosity * G.cellArea i j * (SαNew i j - α.sat (SwOld i j)) by field_simp [hΔt]] at h2
    have hsub : SαNew i j - α.sat (SwOld i j) =
        (Δt / (F.porosity * G.cellArea i j)) *
          (l2PressureFormOn G G.fullCells Fα (cellIndicator i j) -
            betaPhase G F uPhase α ut (cellIndicator i j) SwOld +
            α.sign * betaCap G F uPhase ξc (cellIndicator i j) SwOld) := by
      apply mul_left_cancel₀ (mul_ne_zero hφ hA); rw [h2]; field_simp [hφ, hA]
    linarith
  · intro heq q
    let lhsFn : P0Space G.fineN1 G.fineN2 :=
      fun i j ↦ F.porosity * (SαNew i j - α.sat (SwOld i j)) / Δt
    let errLin : P0Space G.fineN1 G.fineN2 →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦
          l2PressureFormOn G G.fullCells lhsFn q + betaPhase G F uPhase α ut q SwOld -
            (l2PressureFormOn G G.fullCells Fα q + α.sign * betaCap G F uPhase ξc q SwOld)
        map_add' := fun _ _ ↦ by
          rw [l2PressureFormOn_add_right, betaPhase_add_right, l2PressureFormOn_add_right,
            betaCap_add_right]; ring
        map_smul' := fun _ _ ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, l2PressureFormOn_smul_right,
            betaPhase_smul_right, betaCap_smul_right]; ring }
    suffices h0 : errLin q = 0 by
      simpa only [errLin, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero] using h0
    rw [eq_sum_finePressBasis G q, map_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hA : G.cellArea c.1 c.2 ≠ 0 := (G.cellArea_pos c.1 c.2).ne'
    have hij := congrFun (congrFun heq c.1) c.2; rw [pimpesPhaseSatUpdate_apply] at hij
    have hcell : errLin (finePressBasis G c) = 0 := by
      rw [finePressBasis_def]
      simp only [errLin, LinearMap.coe_mk, AddHom.coe_mk,
        l2PressureFormOn_fullCells_cellIndicator, lhsFn]
      rw [hij, l2PressureFormOn_fullCells_cellIndicator]; field_simp [hA, hφ, hΔt]; ring
    rw [hcell, mul_zero]

/-- The explicit wetting-phase update `pimpesSatUpdate` satisfies the weak wetting-phase mass
conservation equation over all fine pressures. -/
theorem pimpesSatUpdate_satisfies_wetting_massEq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (Fw SwOld : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    SatisfiesPhaseMassEq G F uPhase .wetting Δt Fw SwOld
      (pimpesSatUpdate G F uPhase Δt Fw SwOld ut ξc) ut ξc :=
  (satisfiesPhaseMassEq_iff_eq_pimpesPhaseSatUpdate G F uPhase .wetting hΔt Fw SwOld _ ut ξc).2
    (pimpesSatUpdate_def G F uPhase Δt Fw SwOld ut ξc)

/-- Under fine-grid total mass conservation, $S_n^{n+1} = 1 - S_w^{n+1}$ automatically satisfies
the weak non-wetting mass equation and agrees with `pimpesPhaseSatUpdate ... .nonwetting`. -/
theorem pimpesNonwetSatUpdate_satisfies_nonwetting_massEq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (Fw Fn SwOld : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q SwOld = l2PressureFormOn G G.fullCells (Fw + Fn) q) :
    SatisfiesPhaseMassEq G F uPhase .nonwetting Δt Fn SwOld
        (pimpesNonwetSatUpdate G F uPhase Δt Fw SwOld ut ξc) ut ξc ∧
      pimpesNonwetSatUpdate G F uPhase Δt Fw SwOld ut ξc =
        pimpesPhaseSatUpdate G F uPhase .nonwetting Δt Fn SwOld ut ξc := by
  have hmass_n : SatisfiesPhaseMassEq G F uPhase .nonwetting Δt Fn SwOld
      (pimpesNonwetSatUpdate G F uPhase Δt Fw SwOld ut ξc) ut ξc := fun q ↦ by
    have hw := pimpesSatUpdate_satisfies_wetting_massEq G F uPhase hΔt Fw SwOld ut ξc q
    have htotal := htot q; rw [betaTotal_def, l2PressureFormOn_add_left] at htotal
    have hneg : (fun i j ↦ F.porosity *
          (pimpesNonwetSatUpdate G F uPhase Δt Fw SwOld ut ξc i j -
            Phase.nonwetting.sat (SwOld i j)) / Δt) =
        -(fun i j ↦ F.porosity *
          (pimpesSatUpdate G F uPhase Δt Fw SwOld ut ξc i j -
            Phase.wetting.sat (SwOld i j)) / Δt) := by
      funext i j; simp only [Pi.neg_apply, pimpesNonwetSatUpdate_apply, Phase.sat_nonwetting,
        Phase.sat_wetting]; ring
    rw [hneg, l2PressureFormOn_neg_left, Phase.sign_nonwetting]
    simp only [Phase.sign_wetting, one_mul] at hw; linarith
  exact ⟨hmass_n,
    (satisfiesPhaseMassEq_iff_eq_pimpesPhaseSatUpdate G F uPhase .nonwetting hΔt Fn SwOld _ ut
      ξc).1 hmass_n⟩

/-- Conversely, any pair `(SwNew, SnNew)` solving both weak phase mass equations under fine-grid
total conservation and `Δt ≠ 0` satisfies `SwNew + SnNew = 1` cellwise. -/
theorem sum_sat_eq_one_of_both_phase_massEq (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (Fw Fn SwOld SwNew SnNew : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q SwOld = l2PressureFormOn G G.fullCells (Fw + Fn) q)
    (hw : SatisfiesPhaseMassEq G F uPhase .wetting Δt Fw SwOld SwNew ut ξc)
    (hn : SatisfiesPhaseMassEq G F uPhase .nonwetting Δt Fn SwOld SnNew ut ξc) :
    SwNew + SnNew = 1 := by
  have hφ : F.porosity ≠ 0 := F.porosity_pos.ne'; funext i j
  have hA : G.cellArea i j ≠ 0 := (G.cellArea_pos i j).ne'
  have h1 := hw (cellIndicator i j); have h2 := hn (cellIndicator i j)
  have h3 := htot (cellIndicator i j); rw [betaTotal_def, l2PressureFormOn_add_left] at h3
  rw [l2PressureFormOn_fullCells_cellIndicator, Phase.sat_wetting, Phase.sign_wetting] at h1
  rw [l2PressureFormOn_fullCells_cellIndicator, Phase.sat_nonwetting, Phase.sign_nonwetting] at h2
  have hsum : G.cellArea i j * (F.porosity * (SwNew i j + SnNew i j - 1) / Δt) = 0 := by
    have hlin : G.cellArea i j * (F.porosity * (SwNew i j - SwOld i j) / Δt) +
        G.cellArea i j * (F.porosity * (SnNew i j - (1 - SwOld i j)) / Δt) = 0 := by linarith
    convert hlin using 1; ring
  have hsub := (mul_eq_zero.1 ((div_eq_zero_iff.1
    ((mul_eq_zero.1 hsum).resolve_left hA)).resolve_right hΔt)).resolve_left hφ
  simp only [Pi.add_apply, Pi.one_apply]; linarith

/-- Inductive trajectory conservation: if `Sw 0 + Sn 0 = 1` and both phase saturations satisfy
the weak phase mass equations at every step under fine-grid total conservation, then
`Sw n + Sn n = 1` for all `n : ℕ`. -/
theorem sum_sat_eq_one_of_trajectory (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : ℕ → Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℕ → ℝ) (hΔt : ∀ n, Δt n ≠ 0)
    (Fw Fn : ℕ → P0Space G.fineN1 G.fineN2) (ut ξc : ℕ → RT0Space G.fineN1 G.fineN2)
    (Sw Sn : ℕ → P0Space G.fineN1 G.fineN2) (hinit : Sw 0 + Sn 0 = 1)
    (htot : ∀ n (q : P0Space G.fineN1 G.fineN2),
      betaTotal G F (uPhase n) (ut n) q (Sw n) = l2PressureFormOn G G.fullCells (Fw n + Fn n) q)
    (hw : ∀ n (q : P0Space G.fineN1 G.fineN2),
      l2PressureFormOn G G.fullCells
          (fun i j ↦ F.porosity * (Sw (n + 1) i j - Sw n i j) / Δt n) q +
        betaPhase G F (uPhase n) .wetting (ut n) q (Sw n) =
      l2PressureFormOn G G.fullCells (Fw n) q + betaCap G F (uPhase n) (ξc n) q (Sw n))
    (hn : ∀ n (q : P0Space G.fineN1 G.fineN2),
      l2PressureFormOn G G.fullCells
          (fun i j ↦ F.porosity * (Sn (n + 1) i j - Sn n i j) / Δt n) q +
        betaPhase G F (uPhase n) .nonwetting (ut n) q (Sw n) =
      l2PressureFormOn G G.fullCells (Fn n) q - betaCap G F (uPhase n) (ξc n) q (Sw n)) :
    ∀ n : ℕ, Sw n + Sn n = 1 := by
  intro n; induction n with
  | zero => exact hinit
  | succ k ih =>
    have hSn : ∀ i j, Sn k i j = 1 - Sw k i j := fun i j ↦ by
      have h := congrFun (congrFun ih i) j; simp only [Pi.add_apply, Pi.one_apply] at h; linarith
    refine sum_sat_eq_one_of_both_phase_massEq G F (uPhase k) (hΔt k) (Fw k) (Fn k)
      (Sw k) (Sw (k + 1)) (Sn (k + 1)) (ut k) (ξc k) (htot k) ?_ ?_
    · intro q; simpa only [Phase.sat_wetting, Phase.sign_wetting, one_mul] using hw k q
    · intro q; have hq := hn k q
      have hfn : (fun i j ↦ F.porosity * (Sn (k + 1) i j - Sn k i j) / Δt k) =
          fun i j ↦ F.porosity * (Sn (k + 1) i j - Phase.nonwetting.sat (Sw k i j)) / Δt k := by
        funext i j; rw [Phase.sat_nonwetting, hSn i j]
      rw [hfn] at hq
      simpa only [Phase.sign_nonwetting, neg_one_mul, ← sub_eq_add_neg] using hq

/-- Global integral mass balance for phase $\alpha$: testing `SatisfiesPhaseMassEq` with `q = 1`
under homogeneous no-flow velocities cancels all interior and boundary flux terms. -/
theorem global_phase_mass_balance {G : NestedGrid2D} {F : TwoPhaseFluid}
    {uPhase : Phase → RT0Space G.fineN1 G.fineN2} {α : Phase} {Δt : ℝ}
    {Fα SwOld SαNew : P0Space G.fineN1 G.fineN2} {ut ξc : RT0Space G.fineN1 G.fineN2}
    (hmass : SatisfiesPhaseMassEq G F uPhase α Δt Fα SwOld SαNew ut ξc)
    (hut : ut ∈ globalNoFlowSubmodule G) (hξc : ξc ∈ globalNoFlowSubmodule G) :
    rectIntegral G G.fullRect (fun i j ↦ F.porosity * (SαNew i j - α.sat (SwOld i j)) / Δt) =
      rectIntegral G G.fullRect Fα := by
  have h1 := hmass (fun _ _ ↦ 1)
  rw [betaPhase_const_eq_zero_of_mem_globalNoFlow F uPhase α hut SwOld 1,
    betaCap_const_eq_zero_of_mem_globalNoFlow F uPhase hξc SwOld 1, add_zero, mul_zero, add_zero,
    ← G.fullRect_cells, ← rectIntegral_eq_l2PressureFormOn_const,
    ← rectIntegral_eq_l2PressureFormOn_const] at h1
  exact h1

/-! #### 4.1(ii). Unbiased Phase-Swap Property -/

private lemma bdryDirichletForm_smul_left (G : NestedGrid2D) (c : ℝ)
    (v : RT0Space G.fineN1 G.fineN2) (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    bdryDirichletForm G (c • v) pB = c * bdryDirichletForm G v pB := by
  simp only [bdryDirichletForm_def, cellOutwardFlux_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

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

/-- Uniqueness of the multiscale capillary velocity solving `IsCapillaryVelStep` when
`Vms ≤ globalNoFlowSubmodule G` and `κ > 0`. -/
theorem capillaryVelStep_unique {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} (hVms : Vms ≤ globalNoFlowSubmodule G)
    {κ pcField : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {pcBdry : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ}
    {ξc₁ ξc₂ : RT0Space G.fineN1 G.fineN2}
    (h1 : IsCapillaryVelStep G Vms κ pcField pcBdry ξc₁)
    (h2 : IsCapillaryVelStep G Vms κ pcField pcBdry ξc₂) :
    ξc₁ = ξc₂ := by
  rw [isCapillaryVelStep_iff] at h1 h2
  have hdiff_mem : ξc₁ - ξc₂ ∈ Vms := Vms.sub_mem h1.1 h2.1
  have h0 : darcyNormSqOn G G.fullRect.cells κ (ξc₁ - ξc₂) = 0 := by
    rw [darcyNormSqOn_eq, G.fullRect_cells, darcyFormOn_sub_left,
      h1.2 (ξc₁ - ξc₂) hdiff_mem, h2.2 (ξc₁ - ξc₂) hdiff_mem, sub_self]
  by_contra hne
  exact (darcyNormSqOn_pos_of_mem_patchBubble hκ
    (mem_globalNoFlowSubmodule_iff_patchBubble.1 (hVms hdiff_mem))
    (sub_ne_zero.2 hne)).ne' h0

/-- Existence and uniqueness of the multiscale capillary velocity solving `IsCapillaryVelStep`
when `Vms ≤ globalNoFlowSubmodule G` and `κ > 0`. -/
theorem exists_unique_capillaryVelStep {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} (hVms : Vms ≤ globalNoFlowSubmodule G)
    {κ pcField : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (pcBdry : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    ∃! ξc, IsCapillaryVelStep G Vms κ pcField pcBdry ξc := by
  let darcyEquiv := darcySubDualEquiv hVms hκ
  let rhs : Module.Dual ℝ ↥Vms :=
    { toFun := fun w ↦ bFormOn G G.fullCells w.1 pcField - bdryDirichletForm G w.1 pcBdry
      map_add' := fun _ _ ↦ by
        rw [Submodule.coe_add, bFormOn_add_left, bdryDirichletForm_add_left]; ring
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, SetLike.val_smul, bFormOn_smul_left,
          bdryDirichletForm_smul_left]; ring }
  let ξc := darcyEquiv.symm rhs
  have hsol : IsCapillaryVelStep G Vms κ pcField pcBdry ξc.1 := by
    rw [isCapillaryVelStep_iff]
    exact ⟨ξc.2, fun w hw ↦ LinearMap.congr_fun (darcyEquiv.apply_symm_apply rhs) ⟨w, hw⟩⟩
  exact ⟨ξc.1, hsol, fun _ hξ' ↦ capillaryVelStep_unique hVms hκ hξ' hsol⟩

/-- Exact phase-swap invariance of the capillary velocity equation under
$(p_c, p_n^B - p_w^B, \boldsymbol{\xi}_c) \mapsto (-p_c, p_w^B - p_n^B, -\boldsymbol{\xi}_c)$. -/
theorem capillaryVelStep_swapPhases_iff (G : NestedGrid2D)
    (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)) (κ pcField : P0Space G.fineN1 G.fineN2)
    (pwB pnB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) (ξc : RT0Space G.fineN1 G.fineN2) :
    IsCapillaryVelStep G Vms κ pcField (pnB - pwB) ξc ↔
      IsCapillaryVelStep G Vms κ (-pcField) (pwB - pnB) (-ξc) := by
  simp only [isCapillaryVelStep_iff, Submodule.neg_mem_iff]
  refine and_congr Iff.rfl (forall₂_congr fun w _ ↦ ?_)
  rw [darcyFormOn_neg_left, bFormOn_neg_right, bdryDirichletForm_sub_right,
    bdryDirichletForm_sub_right]
  constructor <;> intro h <;> linarith

/-- When `pw` has zero global mean, shifting by `zeroMeanProj G G.fullRect pcField` agrees with
`pw + pcField - mean(pw + pcField)`. -/
theorem add_zeroMeanProj_eq_sub_mean_of_zeroMean (G : NestedGrid2D)
    {pw : P0Space G.fineN1 G.fineN2} (hpw : rectIntegral G G.fullRect pw = 0)
    (pcField : P0Space G.fineN1 G.fineN2) :
    pw + zeroMeanProj G G.fullRect pcField =
      fun i j ↦ pw i j + pcField i j - rectMean G G.fullRect (pw + pcField) := by
  funext i j; rw [Pi.add_apply]
  change pw i j + zeroMeanProj G G.fullRect pcField i j = _
  rw [zeroMeanProj_apply, G.fullRect_cells, G.fullCells_eq_univ,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h), rectMean_add,
    rectMean_def G G.fullRect pw, rectMean_def G G.fullRect pcField, hpw, zero_div, zero_add]; ring

private lemma darcy_eq_swapPhases_iff {G : NestedGrid2D} (F : TwoPhaseFluid)
    {V : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} (hV : V ≤ globalNoFlowSubmodule G)
    {κ Sw pcField : P0Space G.fineN1 G.fineN2}
    {pwB pnB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ}
    {ξc ut : RT0Space G.fineN1 G.fineN2} {pw : P0Space G.fineN1 G.fineN2}
    (hcap : IsCapillaryVelStep G V κ pcField (pnB - pwB) ξc) {w : RT0Space G.fineN1 G.fineN2}
    (hw : w ∈ V) :
    (darcyFormOn G G.fullCells κ ut w - bFormOn G G.fullCells w pw =
        capCouplingFormOn G G.fullCells F κ Sw ξc w - bdryDirichletForm G w pwB) ↔
      (darcyFormOn G G.fullCells κ ut w -
          bFormOn G G.fullCells w (pw + zeroMeanProj G G.fullRect pcField) =
        capCouplingFormOn G G.fullCells F.swapPhases κ (fun i j ↦ 1 - Sw i j) (-ξc) w -
          bdryDirichletForm G w pnB) := by
  rw [isCapillaryVelStep_iff] at hcap
  have hb_zm : bFormOn G G.fullCells w (zeroMeanProj G G.fullRect pcField) =
      bFormOn G G.fullCells w pcField := by
    rw [← G.fullRect_cells]
    exact bFormOn_zeroMeanProj_of_mem_patchBubble
      (mem_globalNoFlowSubmodule_iff_patchBubble.1 (hV hw)) pcField
  have hcw := hcap.2 w hw
  rw [bFormOn_add_right, hb_zm, swapPhases_capCouplingFormOn, hcw, bdryDirichletForm_sub_right]
  constructor <;> intro h <;> linarith

/-- Exact phase-swap invariance of the postprocessed multiscale Darcy step. -/
theorem postprocessedStep_swapPhases_iff {G : NestedGrid2D} (F : TwoPhaseFluid)
    {Vtilde : Submodule ℝ (RT0Space G.fineN1 G.fineN2)}
    (hVtilde : Vtilde ≤ globalNoFlowSubmodule G)
    (κ Sw Fw Fn pcField : P0Space G.fineN1 G.fineN2)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB pnB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc ut : RT0Space G.fineN1 G.fineN2) (pw : P0Space G.fineN1 G.fineN2)
    (hcap : IsCapillaryVelStep G Vtilde κ pcField (pnB - pwB) ξc) :
    IsPostprocessedStep G F Vtilde κ Sw (Fw + Fn) uPhase pwB ξc ut pw ↔
      IsPostprocessedStep G F.swapPhases Vtilde κ (fun i j ↦ 1 - Sw i j) (Fn + Fw)
        (fun β ↦ uPhase β.other) pnB (-ξc) ut (pw + zeroMeanProj G G.fullRect pcField) := by
  simp only [isPostprocessedStep_iff, swapPhases_betaTotal, add_comm Fn Fw]
  have hzm : rectIntegral G G.fullRect (zeroMeanProj G G.fullRect pcField) = 0 :=
    (mem_zeroMeanSubmodule_iff.1 (zeroMeanProj_mem G G.fullRect pcField)).2
  rw [rectIntegral_add, hzm, add_zero]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall₂_congr fun w hw ↦ darcy_eq_swapPhases_iff F hVtilde hcap hw) Iff.rfl))

/-- Exact phase-swap invariance of the multiscale Darcy step before postprocessing when
`pcField ∈ Qms`, `1 ∈ Qms`, and `Vms ≤ globalNoFlowSubmodule G`. -/
theorem multiscaleStep_swapPhases_iff {G : NestedGrid2D} (F : TwoPhaseFluid)
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} (hVms : Vms ≤ globalNoFlowSubmodule G)
    {Qms : Submodule ℝ (P0Space G.fineN1 G.fineN2)}
    (κ Sw Fw Fn pcField : P0Space G.fineN1 G.fineN2)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    (pwB pnB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (ξc ut : RT0Space G.fineN1 G.fineN2) (pw : P0Space G.fineN1 G.fineN2)
    (hcap : IsCapillaryVelStep G Vms κ pcField (pnB - pwB) ξc)
    (hpc_mem : pcField ∈ Qms) (h1_mem : (1 : P0Space G.fineN1 G.fineN2) ∈ Qms) :
    IsMultiscaleStep G F Vms Qms κ Sw (Fw + Fn) uPhase pwB ξc ut pw ↔
      IsMultiscaleStep G F.swapPhases Vms Qms κ (fun i j ↦ 1 - Sw i j) (Fn + Fw)
        (fun β ↦ uPhase β.other) pnB (-ξc) ut (pw + zeroMeanProj G G.fullRect pcField) := by
  have hzm_mem : zeroMeanProj G G.fullRect pcField ∈ Qms := by
    rw [zeroMeanProj_eq_restrictPressure_sub,
      restrictPressure_eq_self (by rw [rectPressureSubmodule_fullRect]; exact Submodule.mem_top)]
    exact Qms.sub_mem hpc_mem (Qms.smul_mem _ h1_mem)
  have hmem_iff : pw ∈ Qms ↔ pw + zeroMeanProj G G.fullRect pcField ∈ Qms :=
    ⟨fun h ↦ Qms.add_mem h hzm_mem, fun h ↦ by
      have hsub := Qms.sub_mem h hzm_mem; simpa only [add_sub_cancel_right] using hsub⟩
  simp only [isMultiscaleStep_iff, swapPhases_betaTotal, add_comm Fn Fw]
  have hzm : rectIntegral G G.fullRect (zeroMeanProj G G.fullRect pcField) = 0 :=
    (mem_zeroMeanSubmodule_iff.1 (zeroMeanProj_mem G G.fullRect pcField)).2
  rw [rectIntegral_add, hzm, add_zero]
  exact and_congr Iff.rfl (and_congr hmem_iff (and_congr Iff.rfl (and_congr
    (forall₂_congr fun w hw ↦ darcy_eq_swapPhases_iff F hVms hcap hw) Iff.rfl)))

/-- Updating the wetting saturation on the phase-swapped problem agrees identically with the
direct non-wetting phase update `pimpesPhaseSatUpdate`. -/
theorem swapPhases_pimpesSatUpdate_eq_nonwetting (G : NestedGrid2D) (F : TwoPhaseFluid)
    (uPhase : Phase → RT0Space G.fineN1 G.fineN2) (Δt : ℝ)
    (Fn SwOld : P0Space G.fineN1 G.fineN2) (ut ξc : RT0Space G.fineN1 G.fineN2) :
    pimpesSatUpdate G F.swapPhases (fun β ↦ uPhase β.other) Δt Fn (fun i j ↦ 1 - SwOld i j)
        ut (-ξc) =
      pimpesPhaseSatUpdate G F uPhase .nonwetting Δt Fn SwOld ut ξc := by
  funext i j
  rw [pimpesSatUpdate_apply, pimpesPhaseSatUpdate_apply, Phase.sat_nonwetting,
    Phase.sign_nonwetting, swapPhases_betaPhase, Phase.other_wetting, swapPhases_betaCap,
    betaCap_neg_left, F.swapPhases_porosity]; ring

/-- Complete unbiasedness of the P-IMPES update under phase swapping: solving the scheme with the
non-wetting phase as primary variable produces the exact same `(SnNew, SwNew)`, swapped
reconstructed phase velocities `(u_w, u_n) ↦ (u_n, u_w)`, and identical effective permeability and
adaptive CEM indicator. -/
theorem satUpdate_unbiased_swapPhases (G : NestedGrid2D) (F : TwoPhaseFluid)
    (K : P0Space G.fineN1 G.fineN2) (uPhase : Phase → RT0Space G.fineN1 G.fineN2)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (Fw Fn SwRef SwOld : P0Space G.fineN1 G.fineN2)
    (ut ξc : RT0Space G.fineN1 G.fineN2)
    (htot : ∀ q : P0Space G.fineN1 G.fineN2,
      betaTotal G F uPhase ut q SwOld = l2PressureFormOn G G.fullCells (Fw + Fn) q) :
    let SwNew := pimpesSatUpdate G F uPhase Δt Fw SwOld ut ξc
    let SnNew := pimpesNonwetSatUpdate G F uPhase Δt Fw SwOld ut ξc
    let SnSwap := pimpesSatUpdate G F.swapPhases (fun β ↦ uPhase β.other) Δt Fn
      (fun i j ↦ 1 - SwOld i j) ut (-ξc)
    let SwSwap := pimpesNonwetSatUpdate G F.swapPhases (fun β ↦ uPhase β.other) Δt Fn
      (fun i j ↦ 1 - SwOld i j) ut (-ξc)
    SnSwap = SnNew ∧
      SwSwap = SwNew ∧
      (∀ α : Phase, reconstructPhaseVel G F.swapPhases (fun i j ↦ 1 - SwOld i j) ut (-ξc) α =
        reconstructPhaseVel G F SwOld ut ξc α.other) ∧
      effPerm G F.swapPhases K (fun i j ↦ 1 - SwNew i j) = effPerm G F K SwNew ∧
      adaptiveIndicator G (effPerm G F.swapPhases K (fun i j ↦ 1 - SwRef i j))
          (effPerm G F.swapPhases K (fun i j ↦ 1 - SwNew i j)) =
        adaptiveIndicator G (effPerm G F K SwRef) (effPerm G F K SwNew) := by
  dsimp only
  have hSn : pimpesSatUpdate G F.swapPhases (fun β ↦ uPhase β.other) Δt Fn
      (fun i j ↦ 1 - SwOld i j) ut (-ξc) =
      pimpesNonwetSatUpdate G F uPhase Δt Fw SwOld ut ξc := by
    rw [swapPhases_pimpesSatUpdate_eq_nonwetting,
      ← (pimpesNonwetSatUpdate_satisfies_nonwetting_massEq G F uPhase hΔt Fw Fn SwOld ut ξc
        htot).2]
  refine ⟨hSn, ?_, fun α ↦ swapPhases_reconstructPhaseVel G F SwOld ut ξc α,
    swapPhases_effPerm G F K _, ?_⟩
  · funext i j; rw [pimpesNonwetSatUpdate_apply, hSn, pimpesNonwetSatUpdate_apply]; ring
  · rw [swapPhases_effPerm, swapPhases_effPerm]

end Papers.arxiv_2607_15063
