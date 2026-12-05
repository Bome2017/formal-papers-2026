module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Assumptions for SMART-MPC

This module defines the continuous-time two-timescale plant, global Picard-Lindelöf ODE flow
construction, zero-order-hold sampled-data discretization, reduced-order MPC feasible set and
optimizer dynamics, Assumptions 1–4, the maximal feasible level `gammaMax`, the composite Lyapunov
function `V`, stability predicates, and shared analytic helpers (smoothness quadratic remainder and
`2×2` Sylvester criterion) for `arXiv:2606.24641`.

## Main declarations

- `Papers.arxiv_2606_24641.sublevelSet`, `Papers.arxiv_2606_24641.gammaMax`
- `Papers.arxiv_2606_24641.PlantDynamics`, `Papers.arxiv_2606_24641.IsPlantFlow`,
  `Papers.arxiv_2606_24641.plantFlow`, `Papers.arxiv_2606_24641.plantFlow_def`,
  `Papers.arxiv_2606_24641.PlantDynamics.ofUniv`,
  `Papers.arxiv_2606_24641.isPlantFlow_plantFlow`,
  `Papers.arxiv_2606_24641.isPlantFlow_ofUniv`,
  `Papers.arxiv_2606_24641.isPlantFlow_of_convex_closed`,
  `Papers.arxiv_2606_24641.plantFlow_unique`,
  `Papers.arxiv_2606_24641.sampledSlow`, `Papers.arxiv_2606_24641.sampledFast`
- `Papers.arxiv_2606_24641.PlantSlowness`, `Papers.arxiv_2606_24641.FastSubsystemAssumption`
- `Papers.arxiv_2606_24641.MPCOptimizerSystem`, `Papers.arxiv_2606_24641.feasSet`,
  `Papers.arxiv_2606_24641.MPCOptimizerAssumption`,
  `Papers.arxiv_2606_24641.ReducedStabilityAssumption`
- `Papers.arxiv_2606_24641.interconnectedStep`, `Papers.arxiv_2606_24641.interconnectedTraj`,
  `Papers.arxiv_2606_24641.compositeLyap`, `Papers.arxiv_2606_24641.IsExpStableIn`
- `Papers.arxiv_2606_24641.abs_sub_le_of_fderiv_lipschitz_min`,
  `Papers.arxiv_2606_24641.quadForm_ge_of_sylvester_pos`,
  `Papers.arxiv_2606_24641.norm_toLp_two_le_add`,
  `Papers.arxiv_2606_24641.norm_fst_le_toLp_two`,
  `Papers.arxiv_2606_24641.norm_snd_le_toLp_two`

## Source correspondence

- `1st_sbm_arxiv_subopt_mpc.tex` Sections 2, 3.1, 3.2:
  - Notation (`\Omega_V(\gamma)`): `sublevelSet`, `gammaMax`
  - Equations `(1)`–`(4)`:
    `PlantDynamics`, `IsPlantFlow`, `plantFlow`, `PlantDynamics.ofUniv`,
    `isPlantFlow_plantFlow`, `isPlantFlow_ofUniv`, `isPlantFlow_of_convex_closed`,
    `plantFlow_unique`, `sampledSlow`, `sampledFast`
  - Assumption 1: `PlantSlowness`
  - Assumption 2: `FastSubsystemAssumption`
  - Equations `(8)`–`(11)`, `(12)`:
    `reducedField`, `MPCOptimizerSystem`, `feasSet`, `interconnectedStep`, `interconnectedTraj`
  - Assumption 3: `MPCOptimizerAssumption`
  - Assumption 4: `ReducedStabilityAssumption`
  - Equations `(15)`–`(16)`:
    `gammaMax`, `compositeLyap`

## Formalization notes

None in this module; see `Papers/arxiv_2606_24641/README.md` (`## Formalization Notes`) for
downstream statement notes.
-/

public section

open Filter MeasureTheory Metric PaperLib Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_24641

/-! ### 1. Sublevel Sets and Maximal Level Parameter -/

section SublevelSets

/-- Closed sublevel set `{x ∈ X₀ | V x ≤ γ}` of a scalar function `V` on `X₀`. -/
@[expose] def sublevelSet {X : Type*} (X₀ : Set X) (V : X → ℝ) (γ : ℝ) : Set X :=
  {x ∈ X₀ | V x ≤ γ}

/-- Definitional equality for `sublevelSet`. -/
theorem sublevelSet_def {X : Type*} (X₀ : Set X) (V : X → ℝ) (γ : ℝ) :
    sublevelSet X₀ V γ = {x ∈ X₀ | V x ≤ γ} := rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {X : Type*} {X₀ : Set X} {V : X → ℝ} {γ : ℝ} {x : X} :
    x ∈ sublevelSet X₀ V γ ↔ x ∈ X₀ ∧ V x ≤ γ := Iff.rfl

/-- Sublevel sets are monotone in the level parameter `γ`. -/
theorem sublevelSet_mono {X : Type*} (X₀ : Set X) (V : X → ℝ) {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    sublevelSet X₀ V γ₁ ⊆ sublevelSet X₀ V γ₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans h⟩

/-- Maximal level `γ_max := sup {γ ≥ 0 | Ω_W(γ) ⊆ feasSet}` in `ℝ≥0∞`, avoiding real-valued
unboundedness truncation when `feasSet = Set.univ`. -/
@[expose] noncomputable def gammaMax {E : Type*} (W : E → ℝ) (feasSet : Set E) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {γ : ℝ | 0 ≤ γ ∧ sublevelSet Set.univ W γ ⊆ feasSet})

/-- Definitional equality for `gammaMax`. -/
theorem gammaMax_def {E : Type*} (W : E → ℝ) (feasSet : Set E) :
    gammaMax W feasSet =
      sSup (ENNReal.ofReal '' {γ : ℝ | 0 ≤ γ ∧ sublevelSet Set.univ W γ ⊆ feasSet}) := rfl

/-- Any level strictly below `gammaMax` lies strictly below an admissible sublevel in `feasSet`. -/
theorem exists_gt_sublevelSet_subset_of_lt_gammaMax {E : Type*} {W : E → ℝ} {feasSet : Set E}
    {γ : ℝ} (hγ : ENNReal.ofReal γ < gammaMax W feasSet) :
    ∃ γ' : ℝ, γ < γ' ∧ sublevelSet Set.univ W γ' ⊆ feasSet := by
  obtain ⟨_, ⟨γ', ⟨_, hsub⟩, rfl⟩, hlt⟩ := lt_sSup_iff.mp hγ
  have hlt' : γ < γ' := by
    by_contra hle
    exact (ENNReal.ofReal_le_ofReal (not_lt.mp hle)).not_gt hlt
  exact ⟨γ', hlt', hsub⟩

/-- In particular, every `γ` strictly below `gammaMax` satisfies `Ω_W(γ) ⊆ feasSet`. -/
theorem sublevelSet_subset_of_lt_gammaMax {E : Type*} {W : E → ℝ} {feasSet : Set E}
    {γ : ℝ} (hγ : ENNReal.ofReal γ < gammaMax W feasSet) :
    sublevelSet Set.univ W γ ⊆ feasSet := by
  obtain ⟨γ', hlt, hsub⟩ := exists_gt_sublevelSet_subset_of_lt_gammaMax hγ
  exact (sublevelSet_mono Set.univ W hlt.le).trans hsub

/-- Sufficient condition for `ENNReal.ofReal γ < gammaMax W feasSet`. -/
theorem lt_gammaMax_of_exists_gt {E : Type*} {W : E → ℝ} {feasSet : Set E}
    {γ γ' : ℝ} (hγ : 0 ≤ γ) (hlt : γ < γ') (hsub : sublevelSet Set.univ W γ' ⊆ feasSet) :
    ENNReal.ofReal γ < gammaMax W feasSet := by
  refine lt_of_lt_of_le ?_ (le_sSup (Set.mem_image_of_mem ENNReal.ofReal ⟨hγ.trans hlt.le, hsub⟩))
  exact (ENNReal.ofReal_lt_ofReal_iff (hγ.trans_lt hlt)).mpr hlt

end SublevelSets

/-! ### 2. Continuous-Time Plant, Sampled-Data Flow, and Assumptions 1–2 -/

section PlantAndFast

/-- Continuous-time feedback-interconnected plant `(ẋ^c, ε ξ̇^c) = (fc(x^c, ξ^c, u^c),
gc(x^c, ξ^c, u^c))` with state/input domains and continuous-time solution flow `flow ε x ξ u s`. -/
structure PlantDynamics (E F U : Type*) where
  /-- State domain `X ⊆ E` for the target dynamics. -/
  domX : Set E
  /-- State domain `Ξ ⊆ F` for the extra dynamics. -/
  domXi : Set F
  /-- Control input domain `U ⊆ U_space`. -/
  domU : Set U
  /-- Target continuous-time vector field `f^c(x, ξ, u)`. -/
  fc : E → F → U → E
  /-- Extra continuous-time vector field `g^c(x, ξ, u)`. -/
  gc : E → F → U → F
  /-- Continuous-time solution map `φ^ε(x, ξ, u, s)` for constant input `u`. -/
  flow : ℝ → E → F → U → ℝ → E × F

/-- Forward-invariant continuous-time solution specification for `PlantDynamics`: for every
`ε > 0` and `(x, ξ, u) ∈ X × Ξ × U`, `flow ε x ξ u` starts at `(x, ξ)`, stays in `X × Ξ` for
`s ≥ 0`, and solves `(ẋ^c, ξ̇^c) = (f^c, ε⁻¹ g^c)` on `[0, ∞)`. -/
structure IsPlantFlow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U) : Prop where
  /-- Initial condition `φ^ε(x, ξ, u, 0) = (x, ξ)`. -/
  flow_zero : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi →
    ∀ ⦃u : U⦄, u ∈ P.domU → P.flow ε x ξ u 0 = (x, ξ)
  /-- Forward invariance of `X × Ξ` for `s ≥ 0`. -/
  flow_mem : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi →
    ∀ ⦃u : U⦄, u ∈ P.domU → ∀ ⦃s : ℝ⦄, 0 ≤ s →
      (P.flow ε x ξ u s).1 ∈ P.domX ∧ (P.flow ε x ξ u s).2 ∈ P.domXi
  /-- Continuity of the trajectory on `[0, ∞)`. -/
  flow_continuousOn : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi →
    ∀ ⦃u : U⦄, u ∈ P.domU → ContinuousOn (P.flow ε x ξ u) (Set.Ici 0)
  /-- Differential equation `(ẋ^c, ξ̇^c) = (f^c, ε⁻¹ • g^c)` on `[0, ∞)`. -/
  flow_hasDerivWithinAt : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi →
    ∀ ⦃u : U⦄, u ∈ P.domU → ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (P.flow ε x ξ u)
        (P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u,
          ε⁻¹ • P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u)
        (Set.Ici 0) s

/-- Global Picard-Lindelöf solution flow `φ^ε(x, ξ, u, s)` of the continuous-time two-timescale
plant `(ẋ^c, ξ̇^c) = (f^c(x^c, ξ^c, u), ε⁻¹ g^c(x^c, ξ^c, u))` starting at `(x, ξ)` at time `0`. -/
@[expose] noncomputable def plantFlow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (fc : E → F → U → E) (gc : E → F → U → F)
    (ε : ℝ) (x : E) (ξ : F) (u : U) (s : ℝ) : E × F :=
  ODE.nonautFlowGlobal (fun _ p ↦ (fc p.1 p.2 u, ε⁻¹ • gc p.1 p.2 u)) 0 (x, ξ) s

/-- Definitional equality for `plantFlow`. -/
theorem plantFlow_def {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (fc : E → F → U → E) (gc : E → F → U → F)
    (ε : ℝ) (x : E) (ξ : F) (u : U) (s : ℝ) :
    plantFlow fc gc ε x ξ u s =
      ODE.nonautFlowGlobal (fun _ p ↦ (fc p.1 p.2 u, ε⁻¹ • gc p.1 p.2 u)) 0 (x, ξ) s := rfl

/-- Full-space `PlantDynamics` on `Set.univ × Set.univ` equipped with the canonical global
Picard-Lindelöf flow `plantFlow fc gc`. -/
@[expose] noncomputable def PlantDynamics.ofUniv {E F U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (domU : Set U)
    (fc : E → F → U → E) (gc : E → F → U → F) : PlantDynamics E F U :=
  { domX := Set.univ, domXi := Set.univ, domU := domU, fc := fc, gc := gc,
    flow := plantFlow fc gc }

/-- State domain `domX` of `PlantDynamics.ofUniv`. -/
@[simp]
theorem PlantDynamics.ofUniv_domX {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (domU : Set U) (fc : E → F → U → E)
    (gc : E → F → U → F) :
    (PlantDynamics.ofUniv domU fc gc).domX = Set.univ := rfl

/-- Extra state domain `domXi` of `PlantDynamics.ofUniv`. -/
@[simp]
theorem PlantDynamics.ofUniv_domXi {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (domU : Set U) (fc : E → F → U → E)
    (gc : E → F → U → F) :
    (PlantDynamics.ofUniv domU fc gc).domXi = Set.univ := rfl

/-- Control input domain `domU` of `PlantDynamics.ofUniv`. -/
@[simp]
theorem PlantDynamics.ofUniv_domU {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (domU : Set U) (fc : E → F → U → E)
    (gc : E → F → U → F) :
    (PlantDynamics.ofUniv domU fc gc).domU = domU := rfl

/-- Slow continuous-time vector field `fc` of `PlantDynamics.ofUniv`. -/
@[simp]
theorem PlantDynamics.ofUniv_fc {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (domU : Set U) (fc : E → F → U → E)
    (gc : E → F → U → F) :
    (PlantDynamics.ofUniv domU fc gc).fc = fc := rfl

/-- Fast continuous-time vector field `gc` of `PlantDynamics.ofUniv`. -/
@[simp]
theorem PlantDynamics.ofUniv_gc {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (domU : Set U) (fc : E → F → U → E)
    (gc : E → F → U → F) :
    (PlantDynamics.ofUniv domU fc gc).gc = gc := rfl

/-- Continuous-time solution flow `flow` of `PlantDynamics.ofUniv`. -/
@[simp]
theorem PlantDynamics.ofUniv_flow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (domU : Set U) (fc : E → F → U → E)
    (gc : E → F → U → F) :
    (PlantDynamics.ofUniv domU fc gc).flow = plantFlow fc gc := rfl

private lemma norm_toLp2_prod_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p q : E × F) :
    ‖WithLp.toLp 2 (p.1 - q.1, p.2 - q.2)‖ ≤ 2 * ‖p - q‖ := by
  have hsq : ‖WithLp.toLp 2 (p.1 - q.1, p.2 - q.2)‖ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg (p.1 - q.1), norm_nonneg (p.2 - q.2)]
  have h1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have h2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  linarith

private lemma coupledField_cont_lip {E F U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {fc : E → F → U → E} {gc : E → F → U → F}
    {L_fc L_gc ε : ℝ} (hε : 0 < ε) (u : U)
    (hfc : ∀ x x' : E, ∀ ξ ξ' : F,
      ‖fc x ξ u - fc x' ξ' u‖ ≤ L_fc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hgc : ∀ x x' : E, ∀ ξ ξ' : F,
      ‖gc x ξ u - gc x' ξ' u‖ ≤ L_gc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖) :
    Continuous (Function.uncurry
      (fun (_ : ℝ) (p : E × F) ↦ (fc p.1 p.2 u, ε⁻¹ • gc p.1 p.2 u))) ∧
    ∀ (_ : ℝ) (p q : E × F),
      ‖(fc p.1 p.2 u, ε⁻¹ • gc p.1 p.2 u) - (fc q.1 q.2 u, ε⁻¹ • gc q.1 q.2 u)‖ ≤
        (2 * (max L_fc 0 + ε⁻¹ * max L_gc 0)) * ‖p - q‖ := by
  set K : ℝ := 2 * (max L_fc 0 + ε⁻¹ * max L_gc 0)
  have hK_nonneg : 0 ≤ K := by positivity
  have hlip : ∀ p q : E × F,
      ‖(fc p.1 p.2 u, ε⁻¹ • gc p.1 p.2 u) - (fc q.1 q.2 u, ε⁻¹ • gc q.1 q.2 u)‖ ≤
        K * ‖p - q‖ := by
    intro p q
    have hprod := norm_toLp2_prod_le p q
    have h1 : ‖fc p.1 p.2 u - fc q.1 q.2 u‖ ≤ K * ‖p - q‖ := by
      calc ‖fc p.1 p.2 u - fc q.1 q.2 u‖
        _ ≤ L_fc * ‖WithLp.toLp 2 (p.1 - q.1, p.2 - q.2)‖ := hfc p.1 q.1 p.2 q.2
        _ ≤ max L_fc 0 * ‖WithLp.toLp 2 (p.1 - q.1, p.2 - q.2)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max L_fc 0 * (2 * ‖p - q‖) :=
            mul_le_mul_of_nonneg_left hprod (le_max_right _ _)
        _ ≤ K * ‖p - q‖ := by
            have hnonneg : 0 ≤ ε⁻¹ * max L_gc 0 := by positivity
            nlinarith [norm_nonneg (p - q)]
    have h2 : ‖ε⁻¹ • gc p.1 p.2 u - ε⁻¹ • gc q.1 q.2 u‖ ≤ K * ‖p - q‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
      calc ε⁻¹ * ‖gc p.1 p.2 u - gc q.1 q.2 u‖
        _ ≤ ε⁻¹ * (L_gc * ‖WithLp.toLp 2 (p.1 - q.1, p.2 - q.2)‖) :=
            mul_le_mul_of_nonneg_left (hgc p.1 q.1 p.2 q.2) (inv_pos.mpr hε).le
        _ ≤ ε⁻¹ * (max L_gc 0 * ‖WithLp.toLp 2 (p.1 - q.1, p.2 - q.2)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (inv_pos.mpr hε).le
        _ ≤ ε⁻¹ * (max L_gc 0 * (2 * ‖p - q‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod (le_max_right _ _))
              (inv_pos.mpr hε).le
        _ ≤ K * ‖p - q‖ := by
            have hnonneg : 0 ≤ max L_fc 0 := le_max_right _ _
            nlinarith [norm_nonneg (p - q)]
    rw [Prod.norm_def]
    exact max_le h1 h2
  refine ⟨?_, fun _ p q ↦ hlip p q⟩
  have hlipW : LipschitzWith ⟨K, hK_nonneg⟩
      (fun p : E × F ↦ (fc p.1 p.2 u, ε⁻¹ • gc p.1 p.2 u)) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip p q
  exact hlipW.continuous.comp continuous_snd

/-- Global Picard-Lindelöf flow construction for `IsPlantFlow` on complete spaces `E × F` under
global Lipschitz bounds on `(fc, gc)` and forward invariance of `domX × domXi`. -/
theorem isPlantFlow_plantFlow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {domX : Set E} {domXi : Set F} {domU : Set U} {fc : E → F → U → E}
    {gc : E → F → U → F} {L_fc L_gc : ℝ}
    (hfc_lip : ∀ u ∈ domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖fc x ξ u - fc x' ξ' u‖ ≤ L_fc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hgc_lip : ∀ u ∈ domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖gc x ξ u - gc x' ξ' u‖ ≤ L_gc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hinv : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, x ∈ domX → ∀ ⦃ξ : F⦄, ξ ∈ domXi →
      ∀ ⦃u : U⦄, u ∈ domU → ∀ ⦃s : ℝ⦄, 0 ≤ s →
        (plantFlow fc gc ε x ξ u s).1 ∈ domX ∧ (plantFlow fc gc ε x ξ u s).2 ∈ domXi) :
    IsPlantFlow
      { domX := domX, domXi := domXi, domU := domU, fc := fc, gc := gc,
        flow := plantFlow fc gc } where
  flow_zero := fun _ _ _ _ _ _ _ _ ↦ by dsimp only; exact ODE.nonautFlowGlobal_init _ 0 _
  flow_mem := hinv
  flow_continuousOn := fun ε hε x _ ξ _ u hu s _ ↦ by
    obtain ⟨hcont, hlip⟩ := coupledField_cont_lip hε u (hfc_lip u hu) (hgc_lip u hu)
    exact (ODE.hasDerivAt_nonautFlowGlobal hcont hlip 0 (x, ξ)
      s).continuousAt.continuousWithinAt
  flow_hasDerivWithinAt := fun ε hε x _ ξ _ u hu s _ ↦ by
    obtain ⟨hcont, hlip⟩ := coupledField_cont_lip hε u (hfc_lip u hu) (hgc_lip u hu)
    exact (ODE.hasDerivAt_nonautFlowGlobal hcont hlip 0 (x, ξ) s).hasDerivWithinAt

private noncomputable def convexProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (u : H) : H :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv u)

private lemma convexProj_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (u : H) :
    convexProj hne hclosed hconv u ∈ K ∧
      ‖u - convexProj hne hclosed hconv u‖ = ⨅ w : K, ‖u - w‖ :=
  Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv u)

private lemma convexProj_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (u : H) {w : H} (hw : w ∈ K) :
    ‖u - convexProj hne hclosed hconv u‖ ≤ ‖u - w‖ := by
  rw [(convexProj_spec hne hclosed hconv u).2]
  exact ciInf_le (f := fun w' : K ↦ ‖u - w'‖) ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w, hw⟩

private lemma convexProj_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {u : H} (hu : u ∈ K) :
    convexProj hne hclosed hconv u = u := by
  have hle := convexProj_dist_le hne hclosed hconv u hu
  rw [sub_self, norm_zero] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

private lemma convexProj_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (u₁ u₂ : H) :
    ‖convexProj hne hclosed hconv u₁ - convexProj hne hclosed hconv u₂‖ ≤ ‖u₁ - u₂‖ := by
  set v₁ := convexProj hne hclosed hconv u₁
  set v₂ := convexProj hne hclosed hconv u₂
  obtain ⟨hv₁, hmin₁⟩ := convexProj_spec hne hclosed hconv u₁
  obtain ⟨hv₂, hmin₂⟩ := convexProj_spec hne hclosed hconv u₂
  have hi₁ : ⟪u₁ - v₁, v₂ - v₁⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hv₁).mp hmin₁ v₂ hv₂
  have hi₂ : ⟪u₂ - v₂, v₁ - v₂⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hv₂).mp hmin₂ v₁ hv₁
  rcases eq_or_lt_of_le (norm_nonneg (v₁ - v₂)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hneg : -⟪u₁ - v₁, v₁ - v₂⟫_ℝ = ⟪u₁ - v₁, v₂ - v₁⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hlin : ⟪v₁ - v₂, v₁ - v₂⟫_ℝ =
        ⟪u₁ - u₂, v₁ - v₂⟫_ℝ - ⟪u₁ - v₁, v₁ - v₂⟫_ℝ + ⟪u₂ - v₂, v₁ - v₂⟫_ℝ := by
      calc ⟪v₁ - v₂, v₁ - v₂⟫_ℝ
        _ = ⟪(u₁ - u₂) - (u₁ - v₁) + (u₂ - v₂), v₁ - v₂⟫_ℝ := by congr 1; abel
        _ = ⟪u₁ - u₂, v₁ - v₂⟫_ℝ - ⟪u₁ - v₁, v₁ - v₂⟫_ℝ + ⟪u₂ - v₂, v₁ - v₂⟫_ℝ := by
            rw [inner_add_left, inner_sub_left]
    have hsq : ‖v₁ - v₂‖ * ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := by
      calc ‖v₁ - v₂‖ * ‖v₁ - v₂‖
        _ = ⟪v₁ - v₂, v₁ - v₂⟫_ℝ := (real_inner_self_eq_norm_mul_norm (v₁ - v₂)).symm
        _ ≤ ⟪u₁ - u₂, v₁ - v₂⟫_ℝ := by linarith
        _ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := real_inner_le_norm _ _
    exact le_of_mul_le_mul_right hsq hpos

/-- Existence of an `IsPlantFlow` on nonempty closed convex state domains `domX × domXi` in
Hilbert spaces `E × F` when `(fc, gc)` is Lipschitz on `domX × domXi` and `domX × domXi` is
forward invariant under the metric-projected flow. -/
theorem isPlantFlow_of_convex_closed {E F U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {domX : Set E} {domXi : Set F} {domU : Set U}
    (hX_ne : domX.Nonempty) (hX_closed : IsClosed domX) (hX_conv : Convex ℝ domX)
    (hXi_ne : domXi.Nonempty) (hXi_closed : IsClosed domXi) (hXi_conv : Convex ℝ domXi)
    {fc : E → F → U → E} {gc : E → F → U → F} {L_fc L_gc : ℝ}
    (hfc_lip : ∀ u ∈ domU, ∀ x ∈ domX, ∀ x' ∈ domX, ∀ ξ ∈ domXi, ∀ ξ' ∈ domXi,
      ‖fc x ξ u - fc x' ξ' u‖ ≤ L_fc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hgc_lip : ∀ u ∈ domU, ∀ x ∈ domX, ∀ x' ∈ domX, ∀ ξ ∈ domXi, ∀ ξ' ∈ domXi,
      ‖gc x ξ u - gc x' ξ' u‖ ≤ L_gc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hinv : ∀ (πX : E → E) (πXi : F → F),
      (∀ x : E, πX x ∈ domX ∧ ∀ w ∈ domX, ‖x - πX x‖ ≤ ‖x - w‖) →
      (∀ ξ : F, πXi ξ ∈ domXi ∧ ∀ η ∈ domXi, ‖ξ - πXi ξ‖ ≤ ‖ξ - η‖) →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, x ∈ domX → ∀ ⦃ξ : F⦄, ξ ∈ domXi →
        ∀ ⦃u : U⦄, u ∈ domU → ∀ ⦃s : ℝ⦄, 0 ≤ s →
          (plantFlow (fun x' ξ' u' ↦ fc (πX x') (πXi ξ') u')
            (fun x' ξ' u' ↦ gc (πX x') (πXi ξ') u') ε x ξ u s).1 ∈ domX ∧
          (plantFlow (fun x' ξ' u' ↦ fc (πX x') (πXi ξ') u')
            (fun x' ξ' u' ↦ gc (πX x') (πXi ξ') u') ε x ξ u s).2 ∈ domXi) :
    ∃ flow : ℝ → E → F → U → ℝ → E × F,
      IsPlantFlow
        { domX := domX, domXi := domXi, domU := domU, fc := fc, gc := gc, flow := flow } := by
  let πX : E → E := convexProj hX_ne hX_closed hX_conv
  let πXi : F → F := convexProj hXi_ne hXi_closed hXi_conv
  let fc_proj : E → F → U → E := fun x ξ u ↦ fc (πX x) (πXi ξ) u
  let gc_proj : E → F → U → F := fun x ξ u ↦ gc (πX x) (πXi ξ) u
  have hproj_norm : ∀ x x' : E, ∀ ξ ξ' : F,
      ‖WithLp.toLp 2 (πX x - πX x', πXi ξ - πXi ξ')‖ ≤
        ‖WithLp.toLp 2 (x - x', ξ - ξ')‖ := by
    intro x x' ξ ξ'
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    have hx := convexProj_lipschitz hX_ne hX_closed hX_conv x x'
    have hξ := convexProj_lipschitz hXi_ne hXi_closed hXi_conv ξ ξ'
    gcongr
  have hfc_proj_lip : ∀ u ∈ domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖fc_proj x ξ u - fc_proj x' ξ' u‖ ≤
        max L_fc 0 * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖ := by
    intro u hu x x' ξ ξ'
    calc ‖fc (πX x) (πXi ξ) u - fc (πX x') (πXi ξ') u‖
      _ ≤ L_fc * ‖WithLp.toLp 2 (πX x - πX x', πXi ξ - πXi ξ')‖ :=
          hfc_lip u hu (πX x) (convexProj_spec hX_ne hX_closed hX_conv x).1
            (πX x') (convexProj_spec hX_ne hX_closed hX_conv x').1
            (πXi ξ) (convexProj_spec hXi_ne hXi_closed hXi_conv ξ).1
            (πXi ξ') (convexProj_spec hXi_ne hXi_closed hXi_conv ξ').1
      _ ≤ max L_fc 0 * ‖WithLp.toLp 2 (πX x - πX x', πXi ξ - πXi ξ')‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max L_fc 0 * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖ :=
          mul_le_mul_of_nonneg_left (hproj_norm x x' ξ ξ') (le_max_right _ _)
  have hgc_proj_lip : ∀ u ∈ domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖gc_proj x ξ u - gc_proj x' ξ' u‖ ≤
        max L_gc 0 * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖ := by
    intro u hu x x' ξ ξ'
    calc ‖gc (πX x) (πXi ξ) u - gc (πX x') (πXi ξ') u‖
      _ ≤ L_gc * ‖WithLp.toLp 2 (πX x - πX x', πXi ξ - πXi ξ')‖ :=
          hgc_lip u hu (πX x) (convexProj_spec hX_ne hX_closed hX_conv x).1
            (πX x') (convexProj_spec hX_ne hX_closed hX_conv x').1
            (πXi ξ) (convexProj_spec hXi_ne hXi_closed hXi_conv ξ).1
            (πXi ξ') (convexProj_spec hXi_ne hXi_closed hXi_conv ξ').1
      _ ≤ max L_gc 0 * ‖WithLp.toLp 2 (πX x - πX x', πXi ξ - πXi ξ')‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max L_gc 0 * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖ :=
          mul_le_mul_of_nonneg_left (hproj_norm x x' ξ ξ') (le_max_right _ _)
  have hinv_proj := hinv πX πXi
    (fun x ↦ ⟨(convexProj_spec hX_ne hX_closed hX_conv x).1,
      fun w hw ↦ convexProj_dist_le hX_ne hX_closed hX_conv x hw⟩)
    (fun ξ ↦ ⟨(convexProj_spec hXi_ne hXi_closed hXi_conv ξ).1,
      fun η hη ↦ convexProj_dist_le hXi_ne hXi_closed hXi_conv ξ hη⟩)
  have hFlow_proj := isPlantFlow_plantFlow hfc_proj_lip hgc_proj_lip hinv_proj
  refine ⟨plantFlow fc_proj gc_proj,
    { flow_zero := hFlow_proj.flow_zero,
      flow_mem := hFlow_proj.flow_mem,
      flow_continuousOn := hFlow_proj.flow_continuousOn,
      flow_hasDerivWithinAt := fun ε hε x hx ξ hξ u hu s hs ↦ ?_ }⟩
  have hmem : (plantFlow fc_proj gc_proj ε x ξ u s).1 ∈ domX ∧
      (plantFlow fc_proj gc_proj ε x ξ u s).2 ∈ domXi :=
    hFlow_proj.flow_mem hε hx hξ hu hs
  have hderiv := hFlow_proj.flow_hasDerivWithinAt hε hx hξ hu s hs
  dsimp only [fc_proj, gc_proj, πX, πXi] at hderiv
  rw [convexProj_eq_self hX_ne hX_closed hX_conv hmem.1,
    convexProj_eq_self hXi_ne hXi_closed hXi_conv hmem.2] at hderiv
  exact hderiv

/-- Uniqueness on `[0, ∞)` of any `IsPlantFlow P` matching `plantFlow P.fc P.gc` when `P.fc`
and `P.gc` are globally Lipschitz on `E × F` for `u ∈ P.domU`. -/
theorem plantFlow_unique {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) {L_fc L_gc : ℝ}
    (hfc_lip : ∀ u ∈ P.domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖P.fc x ξ u - P.fc x' ξ' u‖ ≤ L_fc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hgc_lip : ∀ u ∈ P.domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖P.gc x ξ u - P.gc x' ξ' u‖ ≤ L_gc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ P.domX) {ξ : F} (hξ : ξ ∈ P.domXi)
    {u : U} (hu : u ∈ P.domU) :
    Set.EqOn (P.flow ε x ξ u) (plantFlow P.fc P.gc ε x ξ u) (Set.Ici 0) := by
  intro s hs
  have hs0 : (0 : ℝ) ≤ s := hs
  obtain ⟨hcont, hlip⟩ := coupledField_cont_lip hε u (hfc_lip u hu) (hgc_lip u hu)
  have heq_on := ODE.eq_nonautFlow_of_hasDerivWithinAt (a := 0) (b := s) (t₀ := 0)
    ⟨le_rfl, hs0⟩ hcont.continuousOn (fun τ _ p q ↦ hlip τ p q)
    ((hFlow.flow_continuousOn hε hx hξ hu).mono Set.Icc_subset_Ici_self)
    (hFlow.flow_zero hε hx hξ hu)
    (fun τ hτ ↦ (hFlow.flow_hasDerivWithinAt hε hx hξ hu τ (Set.Icc_subset_Ici_self hτ)).mono
      Set.Icc_subset_Ici_self)
  have hglob := ODE.nonautFlowGlobal_eq_nonautFlow (a := 0) (b := s) (t₀ := 0) (t := s)
    ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hcont.continuousOn (fun τ _ p q ↦ hlip τ p q) (x, ξ)
  exact (heq_on ⟨hs0, le_rfl⟩).trans hglob.symm

/-- Zero-order-hold sampled slow dynamics `f(x, ξ, u, δ)`. -/
@[expose] noncomputable def sampledSlow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (ξ : F) (u : U) (δ : ℝ) : E :=
  x + ∫ s in (0 : ℝ)..δ, P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u

/-- Definitional equality for `sampledSlow`. -/
theorem sampledSlow_def {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (ξ : F) (u : U) (δ : ℝ) :
    sampledSlow P ε x ξ u δ =
      x + ∫ s in (0 : ℝ)..δ, P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u := rfl

/-- Zero-order-hold sampled fast dynamics `g^ε(x, ξ, u, δ)`. -/
@[expose] noncomputable def sampledFast {E F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (ξ : F) (u : U) (δ : ℝ) : F :=
  ξ + ∫ s in (0 : ℝ)..δ, ε⁻¹ • P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u

/-- Definitional equality for `sampledFast`. -/
theorem sampledFast_def {E F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (ξ : F) (u : U) (δ : ℝ) :
    sampledFast P ε x ξ u δ =
      ξ + ∫ s in (0 : ℝ)..δ, ε⁻¹ • P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u := rfl

/-- **Assumption 1 (`ass:slowness`)**: global Lipschitz continuity of `f^c` and `g^c` on
`X × Ξ × U` with respect to the stacked Euclidean product norm. -/
structure PlantSlowness {E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup U] (P : PlantDynamics E F U) where
  /-- Lipschitz constant `L_{f^c} > 0` for the slow continuous-time field `f^c`. -/
  L_fc : ℝ
  /-- Lipschitz constant `L_{g^c} > 0` for the fast continuous-time field `g^c`. -/
  L_gc : ℝ
  L_fc_pos : 0 < L_fc
  L_gc_pos : 0 < L_gc
  /-- Lipschitz bound for `f^c` on `X × Ξ × U`. -/
  fc_lipschitz : ∀ ⦃x x' : E⦄, x ∈ P.domX → x' ∈ P.domX →
    ∀ ⦃ξ ξ' : F⦄, ξ ∈ P.domXi → ξ' ∈ P.domXi → ∀ ⦃u u' : U⦄, u ∈ P.domU → u' ∈ P.domU →
      ‖P.fc x ξ u - P.fc x' ξ' u'‖ ≤
        L_fc * ‖WithLp.toLp 2 (x - x', WithLp.toLp 2 (ξ - ξ', u - u'))‖
  /-- Lipschitz bound for `g^c` on `X × Ξ × U`. -/
  gc_lipschitz : ∀ ⦃x x' : E⦄, x ∈ P.domX → x' ∈ P.domX →
    ∀ ⦃ξ ξ' : F⦄, ξ ∈ P.domXi → ξ' ∈ P.domXi → ∀ ⦃u u' : U⦄, u ∈ P.domU → u' ∈ P.domU →
      ‖P.gc x ξ u - P.gc x' ξ' u'‖ ≤
        L_gc * ‖WithLp.toLp 2 (x - x', WithLp.toLp 2 (ξ - ξ', u - u'))‖

/-- Unconditional `IsPlantFlow` on the full space `PlantDynamics.ofUniv domU fc gc` under
`PlantSlowness`. -/
theorem isPlantFlow_ofUniv {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup U] {domU : Set U} {fc : E → F → U → E} {gc : E → F → U → F}
    (hLip : PlantSlowness (PlantDynamics.ofUniv domU fc gc)) :
    IsPlantFlow (PlantDynamics.ofUniv domU fc gc) := by
  refine isPlantFlow_plantFlow (domX := Set.univ) (domXi := Set.univ) (domU := domU)
    (fc := fc) (gc := gc) (L_fc := hLip.L_fc) (L_gc := hLip.L_gc)
    (fun u hu x x' ξ ξ' ↦ ?_) (fun u hu x x' ξ ξ' ↦ ?_)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)
  · have h := hLip.fc_lipschitz (Set.mem_univ x) (Set.mem_univ x')
      (Set.mem_univ ξ) (Set.mem_univ ξ') hu hu
    have hnorm : ‖WithLp.toLp 2 (x - x', WithLp.toLp 2 (ξ - ξ', u - u))‖ =
        ‖WithLp.toLp 2 (x - x', ξ - ξ')‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [WithLp.prod_norm_sq_eq_of_L2]
    exact h.trans_eq (by rw [hnorm])
  · have h := hLip.gc_lipschitz (Set.mem_univ x) (Set.mem_univ x')
      (Set.mem_univ ξ) (Set.mem_univ ξ') hu hu
    have hnorm : ‖WithLp.toLp 2 (x - x', WithLp.toLp 2 (ξ - ξ', u - u))‖ =
        ‖WithLp.toLp 2 (x - x', ξ - ξ')‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [WithLp.prod_norm_sq_eq_of_L2]
    exact h.trans_eq (by rw [hnorm])

/-- **Assumption 2 (`ass:ges_fast`)**: existence of a Lipschitz steady-state manifold
`ξ^{eq} : X × U → Ξ` for `g^c(x, ·, u) = 0` and a smooth quadratic Lyapunov function `G` on `F`
establishing uniform global exponential stability of the frozen-`(x, u)` fast dynamics. -/
structure FastSubsystemAssumption {E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup U] (P : PlantDynamics E F U) where
  /-- Parametric equilibrium manifold `ξ^{eq}(x, u)`. -/
  xiEq : E → U → F
  /-- Lipschitz constant `L_ξ > 0` of `ξ^{eq}` on `X × U`. -/
  L_xi : ℝ
  L_xi_pos : 0 < L_xi
  xiEq_mem : ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃u : U⦄, u ∈ P.domU → xiEq x u ∈ P.domXi
  xiEq_lipschitz : ∀ ⦃x x' : E⦄, x ∈ P.domX → x' ∈ P.domX →
    ∀ ⦃u u' : U⦄, u ∈ P.domU → u' ∈ P.domU →
      ‖xiEq x u - xiEq x' u'‖ ≤ L_xi * ‖WithLp.toLp 2 (x - x', u - u')‖
  /-- Equilibrium condition `g^c(x, ξ^{eq}(x, u), u) = 0`. -/
  xiEq_root : ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃u : U⦄, u ∈ P.domU → P.gc x (xiEq x u) u = 0
  /-- Fast subsystem Lyapunov function `G : F → ℝ_+`. -/
  G : F → ℝ
  /-- Gradient map `∇G : F → F`. -/
  G_grad : F → F
  /-- Quadratic lower-bound constant `a₁ > 0` for `G`. -/
  a₁ : ℝ
  /-- Quadratic upper-bound constant `a₂ > 0` for `G`. -/
  a₂ : ℝ
  /-- Lie-derivative descent constant `a₃ > 0` for `G`. -/
  a₃ : ℝ
  /-- Lipschitz constant `a₄ > 0` for `∇G`. -/
  a₄ : ℝ
  a₁_pos : 0 < a₁
  a₂_pos : 0 < a₂
  a₃_pos : 0 < a₃
  a₄_pos : 0 < a₄
  G_nonneg : ∀ η : F, 0 ≤ G η
  G_hasDeriv : ∀ η : F, HasFDerivAt G (innerSL ℝ (G_grad η)) η
  G_grad_lip : ∀ η η' : F, ‖G_grad η - G_grad η'‖ ≤ a₄ * ‖η - η'‖
  G_bounds : ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi → ∀ ⦃u : U⦄, u ∈ P.domU →
    a₁ * ‖ξ - xiEq x u‖ ^ 2 ≤ G (ξ - xiEq x u) ∧ G (ξ - xiEq x u) ≤ a₂ * ‖ξ - xiEq x u‖ ^ 2
  G_descent : ∀ ⦃x : E⦄, x ∈ P.domX → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi → ∀ ⦃u : U⦄, u ∈ P.domU →
    ⟪G_grad (ξ - xiEq x u), P.gc x ξ u⟫_ℝ ≤ -a₃ * ‖ξ - xiEq x u‖ ^ 2

/-- Reduced-order continuous-time vector field `f_R^c(x, u) := f^c(x, ξ^{eq}(x, u), u)`. -/
@[expose] def reducedField {E F U : Type*} (P : PlantDynamics E F U) (xiEq : E → U → F)
    (x : E) (u : U) : E :=
  P.fc x (xiEq x u) u

/-- Definitional equality for `reducedField`. -/
theorem reducedField_def {E F U : Type*} (P : PlantDynamics E F U) (xiEq : E → U → F) :
    reducedField P xiEq = fun x u ↦ P.fc x (xiEq x u) u := rfl

/-- Evaluation formula for `reducedField`. -/
@[simp, grind =]
theorem reducedField_apply {E F U : Type*} (P : PlantDynamics E F U) (xiEq : E → U → F)
    (x : E) (u : U) :
    reducedField P xiEq x u = P.fc x (xiEq x u) u := rfl

end PlantAndFast

/-! ### 3. Reduced-Order MPC, Optimizer Dynamics, and Assumptions 3–4 -/

section MPCAndReduced

/-- Suboptimal reduced-order MPC optimizer dynamics `z^{t+1} = A(z^t, x^t)`, `u^t = Π(z^t)`
paired with the finite-horizon optimal control problem constraint sets and prediction model. -/
structure MPCOptimizerSystem (E U Z : Type*) where
  /-- State constraint set `X ⊆ X_dom` in the MPC problem. -/
  stateSet : Set E
  /-- Input constraint set `U ⊆ U_dom` in the MPC problem. -/
  inputSet : Set U
  /-- Terminal constraint set `X_f ⊆ X_dom` in the MPC problem. -/
  terminalSet : Set E
  /-- Optimizer state domain `Z ⊆ Z_space`. -/
  domZ : Set Z
  /-- Prediction horizon `T : ℕ`. -/
  horizon : ℕ
  /-- Discrete-time reduced prediction model `F_{MPC}^R(x, u)`. -/
  redModel : E → U → E
  /-- Stage cost `ℓ(x, u)`. -/
  stageCost : E → U → ℝ
  /-- Terminal cost `ℓ_T(x)`. -/
  termCost : E → ℝ
  /-- Suboptimal optimizer update map `A(z, x)`. -/
  alg : Z → E → Z
  /-- Control extraction map `Π(z)`. -/
  proj : Z → U

/-- Feasible initial target-state set `X_T` for the horizon-`T` reduced-order MPC problem. -/
@[expose] def feasSet {E U Z : Type*} (M : MPCOptimizerSystem E U Z) : Set E :=
  {x ∈ M.stateSet | ∃ u : ℕ → U,
    (∀ k < M.horizon, u k ∈ M.inputSet ∧
      Dynamics.stateRollout (fun _ ↦ M.redModel) x u k ∈ M.stateSet) ∧
    Dynamics.stateRollout (fun _ ↦ M.redModel) x u M.horizon ∈ M.terminalSet}

/-- Definitional equality for `feasSet`. -/
theorem feasSet_def {E U Z : Type*} (M : MPCOptimizerSystem E U Z) :
    feasSet M = {x ∈ M.stateSet | ∃ u : ℕ → U,
      (∀ k < M.horizon, u k ∈ M.inputSet ∧
        Dynamics.stateRollout (fun _ ↦ M.redModel) x u k ∈ M.stateSet) ∧
      Dynamics.stateRollout (fun _ ↦ M.redModel) x u M.horizon ∈ M.terminalSet} := rfl

/-- Membership characterization for `feasSet`. -/
@[simp, grind =]
theorem mem_feasSet_iff {E U Z : Type*} {M : MPCOptimizerSystem E U Z} {x : E} :
    x ∈ feasSet M ↔ x ∈ M.stateSet ∧ ∃ u : ℕ → U,
      (∀ k < M.horizon, u k ∈ M.inputSet ∧
        Dynamics.stateRollout (fun _ ↦ M.redModel) x u k ∈ M.stateSet) ∧
      Dynamics.stateRollout (fun _ ↦ M.redModel) x u M.horizon ∈ M.terminalSet := Iff.rfl

/-- **Assumption 3 (`ass:ges_MPC`)**: Lipschitz optimal optimizer equilibrium map `z⋆ : X_T → Z`,
Lipschitz `A` and `Π`, and Lyapunov function `L : Z → ℝ_+` establishing global exponential stability
of `z⋆(x)` for frozen `x ∈ X_T`. -/
structure MPCOptimizerAssumption {E F U Z : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (P : PlantDynamics E F U) (M : MPCOptimizerSystem E U Z) where
  stateSet_subset : M.stateSet ⊆ P.domX
  proj_mem : ∀ ⦃z : Z⦄, z ∈ M.domZ → M.proj z ∈ P.domU
  alg_mem : ∀ ⦃z : Z⦄, z ∈ M.domZ → ∀ ⦃x : E⦄, x ∈ feasSet M → M.alg z x ∈ M.domZ
  /-- Optimal optimizer equilibrium map `z⋆(x)`. -/
  zStar : E → Z
  zStar_mem : ∀ ⦃x : E⦄, x ∈ feasSet M → zStar x ∈ M.domZ
  /-- Fixed point property `z⋆(x) = A(z⋆(x), x)`. -/
  zStar_fixed : ∀ ⦃x : E⦄, x ∈ feasSet M → zStar x = M.alg (zStar x) x
  /-- Optimizer Lyapunov function `L : Z → ℝ_+`. -/
  L : Z → ℝ
  /-- Gradient map `∇L : Z → Z`. -/
  L_grad : Z → Z
  /-- Quadratic lower-bound constant `d₁ > 0` for `L`. -/
  d₁ : ℝ
  /-- Quadratic upper-bound constant `d₂ > 0` for `L`. -/
  d₂ : ℝ
  /-- Descent constant `d₃ > 0` for `L`. -/
  d₃ : ℝ
  /-- Lipschitz constant `d₄ > 0` for `∇L`. -/
  d₄ : ℝ
  /-- Lipschitz constant `L_{z⋆} > 0` for `z⋆`. -/
  L_zStar : ℝ
  /-- Lipschitz constant `L_A > 0` for the optimizer step `A`. -/
  L_alg : ℝ
  /-- Lipschitz constant `L_Π > 0` for the projection `Π`. -/
  L_proj : ℝ
  d₁_pos : 0 < d₁
  d₂_pos : 0 < d₂
  d₃_pos : 0 < d₃
  d₄_pos : 0 < d₄
  L_zStar_pos : 0 < L_zStar
  L_alg_pos : 0 < L_alg
  L_proj_pos : 0 < L_proj
  L_nonneg : ∀ ζ : Z, 0 ≤ L ζ
  L_hasDeriv : ∀ ζ : Z, HasFDerivAt L (innerSL ℝ (L_grad ζ)) ζ
  L_grad_lip : ∀ ζ ζ' : Z, ‖L_grad ζ - L_grad ζ'‖ ≤ d₄ * ‖ζ - ζ'‖
  L_bounds : ∀ ⦃z : Z⦄, z ∈ M.domZ → ∀ ⦃x : E⦄, x ∈ feasSet M →
    d₁ * ‖z - zStar x‖ ^ 2 ≤ L (z - zStar x) ∧ L (z - zStar x) ≤ d₂ * ‖z - zStar x‖ ^ 2
  L_descent : ∀ ⦃z : Z⦄, z ∈ M.domZ → ∀ ⦃x : E⦄, x ∈ feasSet M →
    L (M.alg z x - zStar x) - L (z - zStar x) ≤ -d₃ * ‖z - zStar x‖ ^ 2
  zStar_lipschitz : ∀ ⦃x x' : E⦄, x ∈ feasSet M → x' ∈ feasSet M →
    ‖zStar x - zStar x'‖ ≤ L_zStar * ‖x - x'‖
  alg_lipschitz : ∀ ⦃z z' : Z⦄, z ∈ M.domZ → z' ∈ M.domZ →
    ∀ ⦃x x' : E⦄, x ∈ feasSet M → x' ∈ feasSet M →
      ‖M.alg z x - M.alg z' x'‖ ≤ L_alg * ‖WithLp.toLp 2 (z - z', x - x')‖
  proj_lipschitz : ∀ ⦃z z' : Z⦄, z ∈ M.domZ → z' ∈ M.domZ →
    ‖M.proj z - M.proj z'‖ ≤ L_proj * ‖z - z'‖

/-- **Assumption 4 (`ass:red_ges`)**: existence of an equilibrium `x⋆ ∈ X_T` for the reduced-order
optimal closed-loop continuous-time dynamics and a smooth Lyapunov function `W : E → ℝ_+` with
`c₄`-Lipschitz gradient satisfying quadratic bounds and Lie-derivative decrease on `X_T`. -/
structure ReducedStabilityAssumption {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (P : PlantDynamics E F U) (M : MPCOptimizerSystem E U Z)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M) where
  /-- Target equilibrium point `x⋆ ∈ X_T`. -/
  xStar : E
  xStar_mem : xStar ∈ feasSet M
  /-- Reduced closed-loop equilibrium `f_R^c(x⋆, Π(z⋆(x⋆))) = 0`. -/
  xStar_eq : reducedField P hFast.xiEq xStar (M.proj (hMPC.zStar xStar)) = 0
  /-- Reduced-system Lyapunov function `W : E → ℝ_+`. -/
  W : E → ℝ
  /-- Gradient map `∇W : E → E`. -/
  W_grad : E → E
  /-- Quadratic lower-bound constant `c₁ > 0` for `W`. -/
  c₁ : ℝ
  /-- Quadratic upper-bound constant `c₂ > 0` for `W`. -/
  c₂ : ℝ
  /-- Lie-derivative descent constant `c₃ > 0` for `W`. -/
  c₃ : ℝ
  /-- Lipschitz constant `c₄ > 0` for `∇W`. -/
  c₄ : ℝ
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  c₃_pos : 0 < c₃
  c₄_pos : 0 < c₄
  W_nonneg : ∀ x : E, 0 ≤ W x
  W_hasDeriv : ∀ x : E, HasFDerivAt W (innerSL ℝ (W_grad x)) x
  W_grad_lip : ∀ x x' : E, ‖W_grad x - W_grad x'‖ ≤ c₄ * ‖x - x'‖
  W_bounds : ∀ ⦃x : E⦄, x ∈ feasSet M →
    c₁ * ‖x - xStar‖ ^ 2 ≤ W x ∧ W x ≤ c₂ * ‖x - xStar‖ ^ 2
  W_descent : ∀ ⦃x : E⦄, x ∈ feasSet M →
    ⟪W_grad x, reducedField P hFast.xiEq x (M.proj (hMPC.zStar x))⟫_ℝ ≤ -c₃ * ‖x - xStar‖ ^ 2

end MPCAndReduced

/-! ### 4. Closed-Loop System, Composite Lyapunov, and Stability Predicates -/

section ClosedLoop

/-- One-step map of the interconnected sampled-data plant and MPC optimizer. -/
@[expose] noncomputable def interconnectedStep {E F U Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U)
    (M : MPCOptimizerSystem E U Z) (ε δ : ℝ) (s : E × F × Z) : E × F × Z :=
  (sampledSlow P ε s.1 s.2.1 (M.proj s.2.2) δ,
    sampledFast P ε s.1 s.2.1 (M.proj s.2.2) δ,
    M.alg s.2.2 s.1)

/-- Definitional equality for `interconnectedStep`. -/
theorem interconnectedStep_def {E F U Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U)
    (M : MPCOptimizerSystem E U Z) (ε δ : ℝ) (s : E × F × Z) :
    interconnectedStep P M ε δ s =
      (sampledSlow P ε s.1 s.2.1 (M.proj s.2.2) δ,
        sampledFast P ε s.1 s.2.1 (M.proj s.2.2) δ,
        M.alg s.2.2 s.1) := rfl

/-- Evaluation lemma for `interconnectedStep`. -/
@[simp, grind =]
theorem interconnectedStep_apply {E F U Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U)
    (M : MPCOptimizerSystem E U Z) (ε δ : ℝ) (x : E) (ξ : F) (z : Z) :
    interconnectedStep P M ε δ (x, ξ, z) =
      (sampledSlow P ε x ξ (M.proj z) δ,
        sampledFast P ε x ξ (M.proj z) δ,
        M.alg z x) := rfl

/-- Discrete-time trajectory of `interconnectedStep` from initial state `(x₀, ξ₀, z₀)`. -/
@[expose] noncomputable def interconnectedTraj {E F U Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U)
    (M : MPCOptimizerSystem E U Z) (ε δ : ℝ) (s₀ : E × F × Z) : ℕ → E × F × Z :=
  Dynamics.stateRollout (fun _ s _ ↦ interconnectedStep P M ε δ s) s₀ (fun _ ↦ ())

/-- Definitional equality for `interconnectedTraj`. -/
theorem interconnectedTraj_def {E F U Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U)
    (M : MPCOptimizerSystem E U Z) (ε δ : ℝ) (s₀ : E × F × Z) :
    interconnectedTraj P M ε δ s₀ =
      Dynamics.stateRollout (fun _ s _ ↦ interconnectedStep P M ε δ s) s₀ (fun _ ↦ ()) := rfl

@[simp]
theorem interconnectedTraj_zero {E F U Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U)
    (M : MPCOptimizerSystem E U Z) (ε δ : ℝ) (s₀ : E × F × Z) :
    interconnectedTraj P M ε δ s₀ 0 = s₀ := rfl

@[simp]
theorem interconnectedTraj_succ {E F U Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : PlantDynamics E F U)
    (M : MPCOptimizerSystem E U Z) (ε δ : ℝ) (s₀ : E × F × Z) (t : ℕ) :
    interconnectedTraj P M ε δ s₀ (t + 1) =
      interconnectedStep P M ε δ (interconnectedTraj P M ε δ s₀ t) := rfl

/-- Composite Lyapunov function `V(x, ξ, z) := W(x) + G(ξ - ξ^{eq}(x, Π(z))) + κ L(z - z⋆(x))`. -/
@[expose] def compositeLyap {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC) (κ : ℝ) (s : E × F × Z) : ℝ :=
  hRed.W s.1 + hFast.G (s.2.1 - hFast.xiEq s.1 (M.proj s.2.2)) +
    κ * hMPC.L (s.2.2 - hMPC.zStar s.1)

/-- Definitional equality for `compositeLyap`. -/
theorem compositeLyap_def {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC) (κ : ℝ) :
    compositeLyap hRed κ = fun s ↦ hRed.W s.1 +
      hFast.G (s.2.1 - hFast.xiEq s.1 (M.proj s.2.2)) + κ * hMPC.L (s.2.2 - hMPC.zStar s.1) :=
  rfl

@[simp, grind =]
theorem compositeLyap_apply {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC) (κ : ℝ) (x : E) (ξ : F) (z : Z) :
    compositeLyap hRed κ (x, ξ, z) =
      hRed.W x + hFast.G (ξ - hFast.xiEq x (M.proj z)) + κ * hMPC.L (z - hMPC.zStar x) := rfl

/-- Discrete-time exponential stability of an equilibrium `sStar` within a forward-invariant set
`Ω` for step map `step : S → S`: `sStar` is fixed, `Ω` is positive invariant, and trajectories in
`Ω` satisfy `‖traj t - sStar‖ ≤ M * ρ ^ t * ‖s₀ - sStar‖` with `0 ≤ ρ < 1`. -/
@[expose] def IsExpStableIn {S : Type*} [NormedAddCommGroup S] (step : S → S) (Ω : Set S)
    (sStar : S) : Prop :=
  step sStar = sStar ∧
  (∀ s ∈ Ω, step s ∈ Ω) ∧
  ∃ M_bound > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ s₀ ∈ Ω, ∀ t : ℕ,
      ‖Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) t - sStar‖ ≤
        M_bound * ρ ^ t * ‖s₀ - sStar‖

/-- Definitional equality for `IsExpStableIn`. -/
theorem isExpStableIn_def {S : Type*} [NormedAddCommGroup S] (step : S → S) (Ω : Set S)
    (sStar : S) :
    IsExpStableIn step Ω sStar =
      (step sStar = sStar ∧ (∀ s ∈ Ω, step s ∈ Ω) ∧
        ∃ M_bound > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
          ∀ s₀ ∈ Ω, ∀ t : ℕ,
            ‖Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) t - sStar‖ ≤
              M_bound * ρ ^ t * ‖s₀ - sStar‖) := rfl

@[simp, grind =]
theorem isExpStableIn_iff {S : Type*} [NormedAddCommGroup S] {step : S → S} {Ω : Set S}
    {sStar : S} :
    IsExpStableIn step Ω sStar ↔
      step sStar = sStar ∧ (∀ s ∈ Ω, step s ∈ Ω) ∧
        ∃ M_bound > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
          ∀ s₀ ∈ Ω, ∀ t : ℕ,
            ‖Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) t - sStar‖ ≤
              M_bound * ρ ^ t * ‖s₀ - sStar‖ := Iff.rfl

end ClosedLoop

/-! ### 5. Shared Analytic Helpers (FTC Flow Identities, Smoothness Bound, 2×2 Sylvester) -/

section SharedHelpers

/-- Continuity of `P.fc` and `P.gc` along a plant flow follows from `PlantSlowness` and
`IsPlantFlow`, yielding the integral equation `(eq:slow_definition)` from `P.flow`. -/
theorem sampledSlow_eq_flow_fst {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ P.domX) {ξ : F} (hξ : ξ ∈ P.domXi)
    {u : U} (hu : u ∈ P.domU) {δ : ℝ} (hδ : 0 ≤ δ) :
    sampledSlow P ε x ξ u δ = (P.flow ε x ξ u δ).1 := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      (P.flow ε x ξ u s).1 ∈ P.domX ∧ (P.flow ε x ξ u s).2 ∈ P.domXi :=
    fun s hs ↦ hFlow.flow_mem hε hx hξ hu hs.1
  have hcont_flow : ContinuousOn (fun s ↦ P.flow ε x ξ u s) (Set.Icc 0 δ) :=
    (hFlow.flow_continuousOn hε hx hξ hu).mono Set.Icc_subset_Ici_self
  have hcont_fc : ContinuousOn (fun s ↦ P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u)
      (Set.Icc 0 δ) := by
    rw [Metric.continuousOn_iff]
    intro s hs e he
    have hLpos : 0 < hLip.L_fc := hLip.L_fc_pos
    obtain ⟨d, hd, hball⟩ := Metric.continuousOn_iff.mp hcont_flow s hs (e / (2 * hLip.L_fc))
      (by positivity)
    refine ⟨d, hd, fun t ht htd ↦ ?_⟩
    have hlip := hLip.fc_lipschitz (hmem t ht).1 (hmem s hs).1 (hmem t ht).2 (hmem s hs).2 hu hu
    have hdist := hball t ht htd
    rw [Prod.dist_eq] at hdist
    have h1 : ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ < e / (2 * hLip.L_fc) := by
      simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hdist
    have h2 : ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ < e / (2 * hLip.L_fc) := by
      simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hdist
    have hnorm_le : ‖WithLp.toLp 2 ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1,
        WithLp.toLp 2 ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2, (0 : U)))‖ ≤
        ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
          ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [norm_nonneg ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1),
        norm_nonneg ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2)]
    rw [sub_self] at hlip
    rw [dist_eq_norm]
    calc ‖P.fc (P.flow ε x ξ u t).1 (P.flow ε x ξ u t).2 u -
            P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u‖
      _ ≤ hLip.L_fc * (‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
            ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖) :=
          hlip.trans (mul_le_mul_of_nonneg_left hnorm_le hLpos.le)
      _ < hLip.L_fc * (e / (2 * hLip.L_fc) + e / (2 * hLip.L_fc)) :=
          mul_lt_mul_of_pos_left (add_lt_add h1 h2) hLpos
      _ = e := by field_simp [hLpos.ne']; ring
  have hint : IntervalIntegrable
      (fun s ↦ P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u) volume 0 δ :=
    hcont_fc.intervalIntegrable_of_Icc hδ
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      HasDerivWithinAt (fun t ↦ (P.flow ε x ξ u t).1)
        (P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u) (Set.Ioi s) s := fun s hs ↦
    ((ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt s
      (hFlow.flow_hasDerivWithinAt hε hx hξ hu s hs.1.le)).mono fun _ ht ↦
        Set.mem_Ici.mpr (hs.1.le.trans (Set.mem_Ioi.mp ht).le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hδ
    (continuous_fst.comp_continuousOn hcont_flow) hderiv hint
  have hf0 : (P.flow ε x ξ u 0).1 = x := by rw [hFlow.flow_zero hε hx hξ hu]
  rw [sampledSlow_def, hftc]
  dsimp only [Function.comp_def]
  rw [hf0]
  abel

/-- Continuity of `P.gc` along a plant flow gives
`sampledFast P ε x ξ u δ = (P.flow ε x ξ u δ).2`. -/
theorem sampledFast_eq_flow_snd {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ P.domX) {ξ : F} (hξ : ξ ∈ P.domXi)
    {u : U} (hu : u ∈ P.domU) {δ : ℝ} (hδ : 0 ≤ δ) :
    sampledFast P ε x ξ u δ = (P.flow ε x ξ u δ).2 := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      (P.flow ε x ξ u s).1 ∈ P.domX ∧ (P.flow ε x ξ u s).2 ∈ P.domXi :=
    fun s hs ↦ hFlow.flow_mem hε hx hξ hu hs.1
  have hcont_flow : ContinuousOn (fun s ↦ P.flow ε x ξ u s) (Set.Icc 0 δ) :=
    (hFlow.flow_continuousOn hε hx hξ hu).mono Set.Icc_subset_Ici_self
  have hcont_gc : ContinuousOn
      (fun s ↦ ε⁻¹ • P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u) (Set.Icc 0 δ) := by
    refine ContinuousOn.smul continuousOn_const ?_
    rw [Metric.continuousOn_iff]
    intro s hs e he
    have hLpos : 0 < hLip.L_gc := hLip.L_gc_pos
    obtain ⟨d, hd, hball⟩ := Metric.continuousOn_iff.mp hcont_flow s hs (e / (2 * hLip.L_gc))
      (by positivity)
    refine ⟨d, hd, fun t ht htd ↦ ?_⟩
    have hlip := hLip.gc_lipschitz (hmem t ht).1 (hmem s hs).1 (hmem t ht).2 (hmem s hs).2 hu hu
    have hdist := hball t ht htd
    rw [Prod.dist_eq] at hdist
    have h1 : ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ < e / (2 * hLip.L_gc) := by
      simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hdist
    have h2 : ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ < e / (2 * hLip.L_gc) := by
      simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hdist
    have hnorm_le : ‖WithLp.toLp 2 ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1,
        WithLp.toLp 2 ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2, (0 : U)))‖ ≤
        ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
          ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [norm_nonneg ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1),
        norm_nonneg ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2)]
    rw [sub_self] at hlip
    rw [dist_eq_norm]
    calc ‖P.gc (P.flow ε x ξ u t).1 (P.flow ε x ξ u t).2 u -
            P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u‖
      _ ≤ hLip.L_gc * (‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
            ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖) :=
          hlip.trans (mul_le_mul_of_nonneg_left hnorm_le hLpos.le)
      _ < hLip.L_gc * (e / (2 * hLip.L_gc) + e / (2 * hLip.L_gc)) :=
          mul_lt_mul_of_pos_left (add_lt_add h1 h2) hLpos
      _ = e := by field_simp [hLpos.ne']; ring
  have hint : IntervalIntegrable
      (fun s ↦ ε⁻¹ • P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u) volume 0 δ :=
    hcont_gc.intervalIntegrable_of_Icc hδ
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      HasDerivWithinAt (fun t ↦ (P.flow ε x ξ u t).2)
        (ε⁻¹ • P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u) (Set.Ioi s) s := fun s hs ↦
    ((ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt s
      (hFlow.flow_hasDerivWithinAt hε hx hξ hu s hs.1.le)).mono fun _ ht ↦
        Set.mem_Ici.mpr (hs.1.le.trans (Set.mem_Ioi.mp ht).le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hδ
    (continuous_snd.comp_continuousOn hcont_flow) hderiv hint
  have hf0 : (P.flow ε x ξ u 0).2 = ξ := by rw [hFlow.flow_zero hε hx hξ hu]
  rw [sampledFast_def, hftc]
  dsimp only [Function.comp_def]
  rw [hf0]
  abel

/-- If `U : H → ℝ` is nonnegative with `U xStar = 0` and has `L_grad`-Lipschitz gradient `g`,
then `g xStar = 0` and `|U x - U y| ≤ (L_grad / 2) * ‖x - y‖ * (‖x - xStar‖ + ‖y - xStar‖)`. -/
theorem abs_sub_le_of_fderiv_lipschitz_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : H → ℝ} {g : H → H} {xStar : H} {L_grad : ℝ}
    (hL : 0 ≤ L_grad) (hU_nonneg : ∀ x : H, 0 ≤ U x) (hU0 : U xStar = 0)
    (hU_deriv : ∀ x : H, HasFDerivAt U (innerSL ℝ (g x)) x)
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L_grad * ‖x - y‖) (x y : H) :
    g xStar = 0 ∧ |U x - U y| ≤ (L_grad / 2) * ‖x - y‖ * (‖x - xStar‖ + ‖y - xStar‖) := by
  have hg0 : g xStar = 0 := by
    have hinner0 : ∀ v : H, ⟪g xStar, v⟫_ℝ = 0 := fun v ↦ by
      have hline : ∀ w : H, 0 ≤ ⟪g xStar, w⟫_ℝ := fun w ↦ by
        have hdw : HasDerivAt (fun t : ℝ ↦ U (xStar + t • w)) ⟪g xStar, w⟫_ℝ 0 := by
          have hline0 : HasDerivAt (fun t : ℝ ↦ xStar + t • w) w 0 := by
            simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add xStar
          have hcomp := (hU_deriv (xStar + (0 : ℝ) • w)).comp_hasDerivAt 0 hline0
          rw [zero_smul, add_zero, innerSL_apply_apply] at hcomp
          exact hcomp
        have htend := hasDerivAt_iff_tendsto_slope_zero.mp hdw
        have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (U (xStar + t • w) - U xStar) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [hU0, sub_zero, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr ht.le) (hU_nonneg _)
        have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h
        have htend' : Tendsto (fun t : ℝ ↦ t⁻¹ • (U (xStar + t • w) - U xStar))
            (𝓝[>] 0) (𝓝 ⟪g xStar, w⟫_ℝ) := by
          simpa using htend.mono_left hle
        exact ge_of_tendsto htend' hnonneg
      have h1 := hline v
      have h2 : 0 ≤ -⟪g xStar, v⟫_ℝ := by simpa [inner_neg_right] using hline (-v)
      linarith
    exact inner_self_eq_zero.mp (hinner0 (g xStar))
  refine ⟨hg0, ?_⟩
  let d : H := x - y
  let φ : ℝ → ℝ := fun t ↦ U (y + t • d) - U y
  let B : ℝ → ℝ := fun t ↦
    L_grad * ‖d‖ * (‖y - xStar‖ * t + (‖x - xStar‖ - ‖y - xStar‖) * (t ^ 2 / 2))
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ ⟪g (y + t • d), d⟫_ℝ t := fun t _ ↦ by
    have hline_t : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add y
    have h1 : HasDerivAt (fun s : ℝ ↦ U (y + s • d)) ⟪g (y + t • d), d⟫_ℝ t := by
      have hc := (hU_deriv (y + t • d)).comp_hasDerivAt t hline_t
      rw [innerSL_apply_apply] at hc
      exact hc
    exact h1.sub_const (U y)
  have hB_deriv : ∀ t : ℝ,
      HasDerivAt B (L_grad * ‖d‖ * ((1 - t) * ‖y - xStar‖ + t * ‖x - xStar‖)) t := fun t ↦ by
    have hlin1 : HasDerivAt (fun s : ℝ ↦ ‖y - xStar‖ * s) (‖y - xStar‖ * 1) t :=
      (hasDerivAt_id t).const_mul ‖y - xStar‖
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 * t) / 2) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hquad : HasDerivAt (fun s : ℝ ↦ (‖x - xStar‖ - ‖y - xStar‖) * (s ^ 2 / 2))
        ((‖x - xStar‖ - ‖y - xStar‖) * ((2 * t) / 2)) t :=
      hsq.const_mul _
    refine ((hlin1.add hquad).const_mul (L_grad * ‖d‖)).congr_deriv ?_
    ring
  have habs_line : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |⟪g (y + t • d), d⟫_ℝ| ≤ L_grad * ‖d‖ * ((1 - t) * ‖y - xStar‖ + t * ‖x - xStar‖) := by
    intro t ht
    have hpt : y + t • d - xStar = (1 - t) • (y - xStar) + t • (x - xStar) := by
      dsimp [d]; rw [smul_sub, sub_smul, one_smul, smul_sub, smul_sub]; abel
    have hgn : ‖g (y + t • d)‖ ≤ L_grad * ((1 - t) * ‖y - xStar‖ + t * ‖x - xStar‖) := by
      calc ‖g (y + t • d)‖
        _ = ‖g (y + t • d) - g xStar‖ := by rw [hg0, sub_zero]
        _ ≤ L_grad * ‖y + t • d - xStar‖ := hg_lip _ _
        _ ≤ L_grad * (‖(1 - t) • (y - xStar)‖ + ‖t • (x - xStar)‖) := by
            rw [hpt]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hL
        _ = L_grad * ((1 - t) * ‖y - xStar‖ + t * ‖x - xStar‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
    calc |⟪g (y + t • d), d⟫_ℝ|
      _ ≤ ‖g (y + t • d)‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (L_grad * ((1 - t) * ‖y - xStar‖ + t * ‖x - xStar‖)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right hgn (norm_nonneg d)
      _ = L_grad * ‖d‖ * ((1 - t) * ‖y - xStar‖ + t * ‖x - xStar‖) := by ring
  have hmono_sub : MonotoneOn (fun t ↦ B t - φ t) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hB_deriv t).sub (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).sub
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hd := ((hB_deriv t).sub (hφ_deriv t (interior_subset ht))).deriv
        dsimp only [Pi.sub_def] at hd
        rw [hd]
        linarith [(abs_le.mp (habs_line t (interior_subset ht))).2]
  have hmono_add : MonotoneOn (fun t ↦ B t + φ t) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hB_deriv t).add (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).add
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hd := ((hB_deriv t).add (hφ_deriv t (interior_subset ht))).deriv
        dsimp only [Pi.add_def] at hd
        rw [hd]
        linarith [(abs_le.mp (habs_line t (interior_subset ht))).1]
  have hle1 := hmono_sub (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hle2 := hmono_add (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hB0 : B 0 = 0 := by simp [B]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = U x - U y := by simp [φ, d]
  have hB1 : B 1 = (L_grad / 2) * ‖d‖ * (‖x - xStar‖ + ‖y - xStar‖) := by dsimp [B]; ring
  dsimp only at hle1 hle2
  rw [hB0, hφ0, sub_zero, hB1, hφ1] at hle1
  rw [hB0, hφ0, add_zero, hB1, hφ1] at hle2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two-by-two Sylvester positive-definiteness lower bound: if `0 < a` and `b ^ 2 < a * d`, then
there exists `λ > 0` (explicitly `λ = (a * d - b ^ 2) / (a + d)`) such that
`λ * (u ^ 2 + v ^ 2) ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2` for all `u, v : ℝ`. -/
theorem quadForm_ge_of_sylvester_pos {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    ∃ lam > 0, ∀ u v : ℝ, lam * (u ^ 2 + v ^ 2) ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 := by
  have hd : 0 < d := by nlinarith [sq_nonneg b]
  have had : 0 < a + d := add_pos ha hd
  let lam : ℝ := (a * d - b ^ 2) / (a + d)
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hdet) had
  refine ⟨lam, hlam_pos, fun u v ↦ ?_⟩
  have h1 : lam < a := by
    rw [div_lt_iff₀ had]
    nlinarith [sq_nonneg b]
  have h_eq : (a - lam) * (a * u ^ 2 + 2 * b * u * v + d * v ^ 2 - lam * (u ^ 2 + v ^ 2)) =
      ((a - lam) * u + b * v) ^ 2 + ((a - lam) * (d - lam) - b ^ 2) * v ^ 2 := by
    ring
  have hcoeff : (a - lam) * (d - lam) - b ^ 2 = lam ^ 2 := by
    dsimp [lam]
    field_simp [had.ne']
    ring
  rw [hcoeff] at h_eq
  have hrhs_nonneg : 0 ≤ ((a - lam) * u + b * v) ^ 2 + lam ^ 2 * v ^ 2 := by positivity
  have hmul_nonneg :
      0 ≤ (a - lam) * (a * u ^ 2 + 2 * b * u * v + d * v ^ 2 - lam * (u ^ 2 + v ^ 2)) :=
    h_eq ▸ hrhs_nonneg
  have hdiff_nonneg : 0 ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 - lam * (u ^ 2 + v ^ 2) :=
    nonneg_of_mul_nonneg_right hmul_nonneg (sub_pos.mpr h1)
  linarith

/-- Triangle upper bound for the Euclidean `WithLp 2` product norm. -/
theorem norm_toLp_two_le_add {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- First component norm is bounded by the `WithLp 2` product norm. -/
theorem norm_fst_le_toLp_two {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) :
    ‖a‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [sq_nonneg ‖b‖]

/-- Second component norm is bounded by the `WithLp 2` product norm. -/
theorem norm_snd_le_toLp_two {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) :
    ‖b‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [sq_nonneg ‖a‖]

end SharedHelpers

end Papers.arxiv_2606_24641
